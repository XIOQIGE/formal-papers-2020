module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niel de Beaudrap, Aleks Kissinger,
   Konstantinos Meichanetzidis, "Tensor Network Rewriting Strategies for Satisfiability and
   Counting", arXiv:2004.06455, https://arxiv.org/abs/2004.06455, DOI:
   https://doi.org/10.4204/EPTCS.340.3. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Resolution
public import Papers.arxiv_2004_06455.Encoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# `#2SAT` Variable Elimination and Propositional Resolution (§4.2)

This module formalizes §4.2 (`zh-sat.tex:785–839`) of `arXiv:2004.06455`:
* Generator normalization (`eq:2sat-gen`, `zh-sat.tex:794–796`): binary `OR`-constraint
  `binaryOrEffect` and conversion `toTwoSATDiagram` compiling any `2-CNF` (`∀ c ∈ φ, c.length ≤ 2`)
  strictly into `UsesOnlyTwoSATGenerators` (`⟨Z, binary H(0), NOT⟩`).
* **Theorem 4.1 (`thm_sharpsat_rule`, `eq:sharp2sat-rule`, `zh-sat.tex:801–824`)**: exact matrix
  and `NatZHDiagram` / `ZHDiagram ℂ` equality of `sharp2satLHS m n` and `sharp2satRHS m n` for all
  `m, n ≥ 0` over every commutative semiring `S`, together with `twoSatRHS m n` (`2sat-rule.tikz`).
* Propositional resolution (`propositional_resolution_iff`, `clause_resolvent_sound` via
  `Cslib.Logic.PL.Clause.resolvent`, and `propositional_resolution_fiber_card` for `H(2)` fiber
  multiplicity, `zh-sat.tex:828–835`).
-/

public section

namespace Papers.arxiv_2004_06455

open Cslib.Logic.PL

/-! ### §4.2 `#2SAT` Binary `H(0)` Generators (`eq:2sat-gen`, `zh-sat.tex:794–796`) -/

private theorem sum_zSpider_ket (S : Type*) [CommSemiring S] {k : ℕ}
    (f : (Fin k → Bool) → S) (y : Fin 0 → Bool) :
    (∑ w : Fin k → Bool, f w * QubitMatrix.zSpiderMat S 0 k w y) =
      f (fun _ ↦ false) + f (fun _ ↦ true) := by
  simp only [QubitMatrix.zSpiderMat_apply, IsEmpty.forall_iff, and_true, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_bool]
  have hcol : ∀ b : Bool,
      (∑ w : Fin k → Bool, f w * if ∀ i : Fin k, w i = b then 1 else 0) =
        f (fun _ ↦ b) := by
    intro b
    rw [Finset.sum_eq_single (fun _ ↦ b)]
    · simp
    · intro w _ hw
      have hne : ¬ ∀ i : Fin k, w i = b := fun h ↦ hw (funext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcol false, hcol true, add_comm]

/-- Scalar `1` diagram built strictly from `⟨Z, binary H(0), NOT⟩` (`0box-loop` at `m = 0`). -/
def twoSatScalarOne : NatZHDiagram 0 0 :=
  NatZHDiagram.comp (NatZHDiagram.hBox 0 2 0) (NatZHDiagram.zSpider 0 2)

theorem usesOnlyTwoSATGenerators_twoSatScalarOne :
    twoSatScalarOne.UsesOnlyTwoSATGenerators := by
  simp [twoSatScalarOne]

@[simp]
theorem eval_twoSatScalarOne (S : Type*) [CommSemiring S] (x y : Fin 0 → Bool) :
    twoSatScalarOne.eval S x y = 1 := by
  simp only [twoSatScalarOne, NatZHDiagram.eval_comp, QubitMatrix.comp_apply,
    NatZHDiagram.eval_hBox, NatZHDiagram.eval_zSpider]
  rw [sum_zSpider_ket]
  simp [QubitMatrix.hBoxMat_apply]

/-- Computational basis ket `|0⟩` built strictly from `⟨Z, binary H(0)⟩`
(`0box-loop` at `m = 1`). -/
def twoSatKetZero : NatZHDiagram 0 1 :=
  NatZHDiagram.comp
    (NatZHDiagram.tensor NatZHDiagram.idWire (NatZHDiagram.hBox 0 2 0))
    (NatZHDiagram.zSpider 0 3)

theorem usesOnlyTwoSATGenerators_twoSatKetZero :
    twoSatKetZero.UsesOnlyTwoSATGenerators := by
  simp [twoSatKetZero]

theorem eval_twoSatKetZero (S : Type*) [CommSemiring S] :
    twoSatKetZero.eval S = (NatZHDiagram.hBox 0 0 1).eval S := by
  ext x y
  simp only [twoSatKetZero, NatZHDiagram.eval_comp, QubitMatrix.comp_apply,
    NatZHDiagram.eval_tensor, NatZHDiagram.eval_idWire, NatZHDiagram.eval_hBox,
    NatZHDiagram.eval_zSpider]
  rw [sum_zSpider_ket]
  simp only [QubitMatrix.tensor_apply, QubitMatrix.idWireMat_apply, QubitMatrix.hBoxMat_apply,
    splitLeft_apply, splitRight_apply, Fin.forall_fin_one]
  cases hx : x 0 <;> simp [hx]

/-- Computational basis bra `⟨0|` built strictly from `⟨Z, binary H(0)⟩`. -/
def twoSatBraZero : NatZHDiagram 1 0 :=
  NatZHDiagram.comp (NatZHDiagram.hBox 0 2 0) (NatZHDiagram.zSpider 1 2)

theorem usesOnlyTwoSATGenerators_twoSatBraZero :
    twoSatBraZero.UsesOnlyTwoSATGenerators := by
  simp [twoSatBraZero]

theorem eval_twoSatBraZero (S : Type*) [CommSemiring S] :
    twoSatBraZero.eval S = (NatZHDiagram.hBox 0 1 0).eval S := by
  ext x y
  simp only [twoSatBraZero, NatZHDiagram.eval_comp, QubitMatrix.comp_apply,
    NatZHDiagram.eval_hBox, NatZHDiagram.eval_zSpider, QubitMatrix.hBoxMat_apply,
    QubitMatrix.zSpiderMat_apply, Nat.cast_zero, IsEmpty.forall_iff, true_and, Fin.forall_fin_one,
    Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_bool]
  have hcol : ∀ b : Bool,
      (∑ w : Fin 2 → Bool,
        (if ∀ i : Fin 2, w i = true then (0 : S) else 1) *
        if (∀ i : Fin 2, w i = b) ∧ y 0 = b then 1 else 0) =
      if y 0 = b then (if b = true then 0 else 1) else 0 := by
    intro b
    rw [Finset.sum_eq_single (fun _ ↦ b)]
    · cases b <;> cases y 0 <;> simp
    · intro w _ hw
      have hne : ¬ ((∀ i : Fin 2, w i = b) ∧ y 0 = b) := fun h ↦ hw (funext h.1)
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcol false, hcol true]
  cases y 0 <;> simp

/-- Scalar `0` diagram `⟨0| ∘ NOT ∘ |0⟩` built strictly from `⟨Z, binary H(0), NOT⟩`. -/
def twoSatScalarZero : NatZHDiagram 0 0 :=
  NatZHDiagram.comp twoSatBraZero (NatZHDiagram.comp NatZHDiagram.notGate twoSatKetZero)

theorem usesOnlyTwoSATGenerators_twoSatScalarZero :
    twoSatScalarZero.UsesOnlyTwoSATGenerators := by
  simp [twoSatScalarZero, usesOnlyTwoSATGenerators_twoSatBraZero,
    usesOnlyTwoSATGenerators_twoSatKetZero]

theorem eval_twoSatScalarZero (S : Type*) [CommSemiring S] :
    twoSatScalarZero.eval S = (NatZHDiagram.hBox 0 0 0).eval S := by
  ext x y
  simp only [twoSatScalarZero, NatZHDiagram.eval_comp, eval_twoSatBraZero, eval_twoSatKetZero,
    QubitMatrix.comp_apply, NatZHDiagram.eval_hBox, NatZHDiagram.eval_notGate,
    QubitMatrix.hBoxMat_apply, QubitMatrix.notMat_apply, Nat.cast_zero, IsEmpty.forall_iff,
    and_self, ↓reduceIte, Fin.forall_fin_one]
  have h1 : ∀ f : (Fin 1 → Bool) → S,
      ∑ u : Fin 1 → Bool, f u = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun c ↦ f (fun _ ↦ c))
      (fun u ↦ by congr 1; funext i; fin_cases i; rfl), Fintype.sum_bool, add_comm]
  simp_rw [h1]
  simp

/-- Binary postselected `OR`-constraint (`eq:2sat-gen`, `zh-sat.tex:795`,
`2OR-box-postsel-gray1.tikz = H-zero-noout-2.tikz`). -/
def binaryOrEffect : NatZHDiagram 2 0 :=
  NatZHDiagram.comp (NatZHDiagram.hBox 0 2 0)
    (NatZHDiagram.tensor NatZHDiagram.notGate NatZHDiagram.notGate)

theorem usesOnlyTwoSATGenerators_binaryOrEffect :
    binaryOrEffect.UsesOnlyTwoSATGenerators := by
  simp [binaryOrEffect]

theorem eval_binaryOrEffect (S : Type*) [CommSemiring S] (x : Fin 0 → Bool) (y : Fin 2 → Bool) :
    binaryOrEffect.eval S x y = if (y 0 || y 1) = true then 1 else 0 := by
  simp only [binaryOrEffect, NatZHDiagram.eval_comp, QubitMatrix.comp_apply,
    NatZHDiagram.eval_hBox, NatZHDiagram.eval_tensor, NatZHDiagram.eval_notGate,
    QubitMatrix.hBoxMat_apply, QubitMatrix.tensor_apply, QubitMatrix.notMat_apply, Nat.cast_zero,
    IsEmpty.forall_iff, true_and, splitLeft_apply, splitRight_apply]
  let z0 : Fin 2 → Bool := ![!y 0, !y 1]
  rw [Finset.sum_eq_single z0]
  · have hcast0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
    have hnat0 : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := rfl
    simp only [hcast0, hnat0, Fin.forall_fin_two, z0]
    cases y 0 <;> cases y 1 <;> simp
  · intro z _ hz
    have hcast0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
    have hnat0 : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := rfl
    simp only [hcast0, hnat0]
    by_cases h0 : z 0 = !y 0 <;> by_cases h1 : z 1 = !y 1
    · exfalso
      apply hz
      funext i; fin_cases i
      · exact h0
      · exact h1
    · simp [h1]
    · simp [h0]
    · simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Replace every `H(0)`-box of arity `< 2` with its exact `⟨Z, binary H(0), NOT⟩` realization,
compiling any `HasAtMostBinaryHZero` diagram into `UsesOnlyTwoSATGenerators`. -/
def toTwoSATDiagram : {m n : ℕ} → NatZHDiagram m n → NatZHDiagram m n
  | _, _, .zSpider m n => .zSpider m n
  | _, _, .hBox a m n =>
    match a, m, n with
    | 0, 0, 0 => twoSatScalarZero
    | 0, 0, 1 => twoSatKetZero
    | 0, 1, 0 => twoSatBraZero
    | a, m, n => .hBox a m n
  | _, _, .notGate => .notGate
  | _, _, .idWire => .idWire
  | _, _, .cup => .cup
  | _, _, .cap => .cap
  | _, _, .swap => .swap
  | _, _, .comp d₂ d₁ => .comp (toTwoSATDiagram d₂) (toTwoSATDiagram d₁)
  | _, _, .tensor d₁ d₂ => .tensor (toTwoSATDiagram d₁) (toTwoSATDiagram d₂)

theorem eval_toTwoSATDiagram (S : Type*) [CommSemiring S] {m n : ℕ} (d : NatZHDiagram m n) :
    (toTwoSATDiagram d).eval S = d.eval S := by
  induction d with
  | zSpider _ _ | notGate | idWire | cup | cap | swap => rfl
  | hBox a m n =>
    rcases a with _ | a
    · rcases m with _ | _ | m
      · rcases n with _ | _ | n
        · exact eval_twoSatScalarZero S
        · exact eval_twoSatKetZero S
        · rfl
      · rcases n with _ | n
        · exact eval_twoSatBraZero S
        · rfl
      · rfl
    · rfl
  | comp _ _ ih₂ ih₁ => simp [toTwoSATDiagram, ih₂, ih₁]
  | tensor _ _ ih₁ ih₂ => simp [toTwoSATDiagram, ih₁, ih₂]

theorem usesOnlyTwoSATGenerators_toTwoSATDiagram {m n : ℕ} {d : NatZHDiagram m n}
    (h : HasAtMostBinaryHZero d) :
    (toTwoSATDiagram d).UsesOnlyTwoSATGenerators := by
  induction d with
  | zSpider _ _ | notGate | idWire | cup | cap | swap => simp [toTwoSATDiagram]
  | hBox a m n =>
    rw [hasAtMostBinaryHZero_hBox] at h
    obtain ⟨rfl, hle⟩ := h
    rcases m with _ | _ | m
    · rcases n with _ | _ | n
      · exact usesOnlyTwoSATGenerators_twoSatScalarZero
      · exact usesOnlyTwoSATGenerators_twoSatKetZero
      · have hn : n = 0 := by omega
        subst hn; simp [toTwoSATDiagram]
    · rcases n with _ | n
      · exact usesOnlyTwoSATGenerators_twoSatBraZero
      · have hn : n = 0 := by omega
        subst hn; simp [toTwoSATDiagram]
    · have hm : m = 0 ∧ n = 0 := by omega
      rcases hm with ⟨rfl, rfl⟩
      simp [toTwoSATDiagram]
  | comp _ _ ih₂ ih₁ =>
    rw [hasAtMostBinaryHZero_comp] at h
    simp [toTwoSATDiagram, ih₂ h.1, ih₁ h.2]
  | tensor _ _ ih₁ ih₂ =>
    rw [hasAtMostBinaryHZero_tensor] at h
    simp [toTwoSATDiagram, ih₁ h.1, ih₂ h.2]

/-- Closed `⟨Z, binary H(0), NOT⟩` diagram encoding a `#2SAT` / `2SAT` instance `φ`
(`eq:2sat-gen`, `zh-sat.tex:791–796`). -/
def twoSatToNatZH {n : ℕ} (φ : CNF (Fin n)) : NatZHDiagram 0 0 :=
  toTwoSATDiagram (cnfToNatZH φ)

/-- Every `2-CNF` formula (`∀ c ∈ φ, c.length ≤ 2`) compiles strictly into the `#2SAT` generator
fragment `⟨Z, binary H(0), NOT⟩` and evaluates to `(sharpSatCount φ : S)` over every commutative
semiring `S`. -/
theorem twoSatToNatZH_spec (S : Type*) [CommSemiring S] {n : ℕ} (φ : CNF (Fin n))
    (h2 : ∀ c ∈ φ, c.length ≤ 2) :
    (twoSatToNatZH φ).UsesOnlyTwoSATGenerators ∧
    (twoSatToNatZH φ).eval S (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) =
      (sharpSatCount φ : S) := by
  refine ⟨usesOnlyTwoSATGenerators_toTwoSATDiagram (hasAtMostBinaryHZero_cnfToNatZH h2), ?_⟩
  rw [twoSatToNatZH, eval_toTwoSATDiagram, thm_zh_sat_rep]

/-! ### §4.2 Theorem 4.1 (`thm:sharpsat-rule`, `eq:sharp2sat-rule`, `zh-sat.tex:801–835`) -/

/-- Parallel bundle of `k` naked binary `H(0)`-boxes (`hBox 0 1 1`). -/
def hBoxZeroBundle : (k : ℕ) → NatZHDiagram k k
  | 0 => twoSatScalarOne
  | k + 1 => NatZHDiagram.tensor (hBoxZeroBundle k) (NatZHDiagram.hBox 0 1 1)

/-- Parallel bundle of `k` bottom-negated binary `H(0)`-boxes (`hBox 0 1 1 ∘ notGate`). -/
def negHBoxZeroBundle : (k : ℕ) → NatZHDiagram k k
  | 0 => twoSatScalarOne
  | k + 1 =>
    NatZHDiagram.tensor (negHBoxZeroBundle k)
      (NatZHDiagram.comp (NatZHDiagram.hBox 0 1 1) NatZHDiagram.notGate)

theorem usesOnlyTwoSATGenerators_hBoxZeroBundle (k : ℕ) :
    (hBoxZeroBundle k).UsesOnlyTwoSATGenerators := by
  induction k with
  | zero => exact usesOnlyTwoSATGenerators_twoSatScalarOne
  | succ k ih => simp [hBoxZeroBundle, ih]

theorem usesOnlyTwoSATGenerators_negHBoxZeroBundle (k : ℕ) :
    (negHBoxZeroBundle k).UsesOnlyTwoSATGenerators := by
  induction k with
  | zero => exact usesOnlyTwoSATGenerators_twoSatScalarOne
  | succ k ih => simp [negHBoxZeroBundle, ih]

theorem eval_hBoxZeroBundle (S : Type*) [CommSemiring S] (k : ℕ) (x y : Fin k → Bool) :
    (hBoxZeroBundle k).eval S x y =
      if ∀ i : Fin k, ¬ (x i = true ∧ y i = true) then 1 else 0 := by
  induction k with
  | zero => simp [hBoxZeroBundle]
  | succ k ih =>
    simp only [hBoxZeroBundle, NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply, ih,
      NatZHDiagram.eval_hBox, QubitMatrix.hBoxMat_apply, Nat.cast_zero, Fin.forall_fin_succ']
    have hx_last : splitRight (m := k) (n := 1) x = fun _ ↦ x (Fin.last k) := by
      funext j; fin_cases j
      rw [splitRight_apply]; exact congrArg x (Fin.ext (by simp))
    have hy_last : splitRight (m := k) (n := 1) y = fun _ ↦ y (Fin.last k) := by
      funext j; fin_cases j
      rw [splitRight_apply]; exact congrArg y (Fin.ext (by simp))
    have hx_init : splitLeft (m := k) (n := 1) x = fun i ↦ x i.castSucc :=
      funext fun i ↦ by rw [splitLeft_apply]; rfl
    have hy_init : splitLeft (m := k) (n := 1) y = fun i ↦ y i.castSucc :=
      funext fun i ↦ by rw [splitLeft_apply]; rfl
    rw [hx_last, hy_last, hx_init, hy_init]
    cases x (Fin.last k) <;> cases y (Fin.last k) <;>
      by_cases hi : ∀ i : Fin k, ¬ (x i.castSucc = true ∧ y i.castSucc = true) <;>
      simp [hi]

theorem eval_negHBoxZeroBundle (S : Type*) [CommSemiring S] (k : ℕ) (x y : Fin k → Bool) :
    (negHBoxZeroBundle k).eval S x y =
      if ∀ i : Fin k, ¬ (x i = true ∧ y i = false) then 1 else 0 := by
  induction k with
  | zero => simp [negHBoxZeroBundle]
  | succ k ih =>
    have hunit : ∀ u v : Fin 1 → Bool,
        (NatZHDiagram.comp (NatZHDiagram.hBox 0 1 1) NatZHDiagram.notGate).eval S u v =
          if ¬ (u 0 = true ∧ v 0 = false) then 1 else 0 := by
      intro u v
      simp only [NatZHDiagram.eval_comp, QubitMatrix.comp_apply, NatZHDiagram.eval_hBox,
        NatZHDiagram.eval_notGate, QubitMatrix.hBoxMat_apply, QubitMatrix.notMat_apply,
        Nat.cast_zero, Fin.forall_fin_one]
      rw [Finset.sum_eq_single (fun _ ↦ !v 0)]
      · cases u 0 <;> cases v 0 <;> simp
      · intro w _ hw
        have hne : w 0 ≠ !v 0 := fun h ↦ hw (funext fun i ↦ by fin_cases i; exact h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [negHBoxZeroBundle, NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply, ih, hunit,
      Fin.forall_fin_succ']
    have hx_last : splitRight (m := k) (n := 1) x 0 = x (Fin.last k) := by
      rw [splitRight_apply]; exact congrArg x (Fin.ext (by simp))
    have hy_last : splitRight (m := k) (n := 1) y 0 = y (Fin.last k) := by
      rw [splitRight_apply]; exact congrArg y (Fin.ext (by simp))
    have hx_init : splitLeft (m := k) (n := 1) x = fun i ↦ x i.castSucc :=
      funext fun i ↦ by rw [splitLeft_apply]; rfl
    have hy_init : splitLeft (m := k) (n := 1) y = fun i ↦ y i.castSucc :=
      funext fun i ↦ by rw [splitLeft_apply]; rfl
    rw [hx_last, hy_last, hx_init, hy_init]
    cases x (Fin.last k) <;> cases y (Fin.last k) <;>
      by_cases hi : ∀ i : Fin k, ¬ (x i.castSucc = true ∧ y i.castSucc = false) <;>
      simp [hi]

/-- Left-hand side of Theorem 4.1 (`sharp2sat-rule.tikz`, `zh-sat.tex:804`):
central variable white dot `Z(m, n)` connected to `m` bottom external wires through binary
`H(0)`-boxes and `n` top external wires through negated binary `H(0)`-boxes. -/
def sharp2satLHS (m n : ℕ) : NatZHDiagram m n :=
  NatZHDiagram.comp (negHBoxZeroBundle n)
    (NatZHDiagram.comp (NatZHDiagram.zSpider m n) (hBoxZeroBundle m))

theorem usesOnlyTwoSATGenerators_sharp2satLHS (m n : ℕ) :
    (sharp2satLHS m n).UsesOnlyTwoSATGenerators := by
  simp [sharp2satLHS, usesOnlyTwoSATGenerators_negHBoxZeroBundle,
    usesOnlyTwoSATGenerators_hBoxZeroBundle]

/-- Exact matrix entries of `sharp2satLHS m n` (`zh-sat.tex:809`): `2` in the top-left corner
(`u = 0, v = 0`), `1` in the rest of the first row and column, and `0` elsewhere. -/
theorem eval_sharp2satLHS (S : Type*) [CommSemiring S] (m n : ℕ)
    (u : Fin n → Bool) (v : Fin m → Bool) :
    (sharp2satLHS m n).eval S u v =
      if (∀ a : Fin n, u a = false) ∧ (∀ b : Fin m, v b = false) then 2
      else if (∀ a : Fin n, u a = false) ∨ (∀ b : Fin m, v b = false) then 1
      else 0 := by
  simp only [sharp2satLHS, NatZHDiagram.eval_comp, QubitMatrix.comp_apply,
    eval_negHBoxZeroBundle, NatZHDiagram.eval_zSpider, eval_hBoxZeroBundle,
    QubitMatrix.zSpiderMat_apply]
  have hinner : ∀ z : Fin n → Bool,
      (∑ w : Fin m → Bool,
        (∑ b : Bool, if (∀ i : Fin n, z i = b) ∧ (∀ j : Fin m, w j = b) then (1 : S) else 0) *
        if ∀ b : Fin m, ¬ (w b = true ∧ v b = true) then 1 else 0) =
      ∑ b : Bool,
        if (∀ i : Fin n, z i = b) ∧ (∀ j : Fin m, ¬ (b = true ∧ v j = true)) then 1 else 0 := by
    intro z
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (fun _ ↦ b)]
    · have hw_triv : ∀ j : Fin m, (fun _ : Fin m ↦ b) j = b := fun _ ↦ rfl
      by_cases hz : ∀ i : Fin n, z i = b <;>
        by_cases hv : ∀ j : Fin m, ¬ (b = true ∧ v j = true)
      · rw [ite_eq_left ⟨hz, hw_triv⟩, ite_eq_left hv, ite_eq_left ⟨hz, hv⟩, mul_one]
      · rw [ite_eq_left ⟨hz, hw_triv⟩, ite_eq_right hv, mul_zero,
          ite_eq_right (fun h ↦ hv h.2)]
      · rw [ite_eq_right (fun h : (∀ i, z i = b) ∧ _ ↦ hz h.1), zero_mul,
          ite_eq_right (fun h ↦ hz h.1)]
      · rw [ite_eq_right (fun h : (∀ i, z i = b) ∧ _ ↦ hz h.1), zero_mul,
          ite_eq_right (fun h ↦ hz h.1)]
    · intro w _ hw
      have hne : ¬ ((∀ i : Fin n, z i = b) ∧ (∀ j : Fin m, w j = b)) :=
        fun h ↦ hw (funext h.2)
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_bool]
  have hout : ∀ b : Bool,
      (∑ z : Fin n → Bool,
        (if ∀ a : Fin n, ¬ (u a = true ∧ z a = false) then (1 : S) else 0) *
        if (∀ i : Fin n, z i = b) ∧ (∀ j : Fin m, ¬ (b = true ∧ v j = true)) then 1 else 0) =
      if (∀ a : Fin n, ¬ (u a = true ∧ b = false)) ∧
         (∀ j : Fin m, ¬ (b = true ∧ v j = true)) then 1 else 0 := by
    intro b
    rw [Finset.sum_eq_single (fun _ ↦ b)]
    · have hz_triv : ∀ i : Fin n, (fun _ : Fin n ↦ b) i = b := fun _ ↦ rfl
      by_cases hu : ∀ a : Fin n, ¬ (u a = true ∧ b = false) <;>
        by_cases hv : ∀ j : Fin m, ¬ (b = true ∧ v j = true)
      · rw [ite_eq_left hu, ite_eq_left ⟨hz_triv, hv⟩, ite_eq_left ⟨hu, hv⟩, mul_one]
      · rw [ite_eq_right (fun h : (∀ i, _ = b) ∧ _ ↦ hv h.2), mul_zero,
          ite_eq_right (fun h ↦ hv h.2)]
      · rw [ite_eq_right hu, zero_mul, ite_eq_right (fun h ↦ hu h.1)]
      · rw [ite_eq_right hu, zero_mul, ite_eq_right (fun h ↦ hu h.1)]
    · intro z _ hz
      have hne : ¬ ((∀ i : Fin n, z i = b) ∧ (∀ j : Fin m, ¬ (b = true ∧ v j = true))) :=
        fun h ↦ hz (funext h.1)
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hout false, hout true]
  by_cases hu : ∀ a : Fin n, u a = false <;>
    by_cases hv : ∀ b : Fin m, v b = false <;>
    simp [Bool.not_eq_true, hu, hv, one_add_one_eq_two]

/-- Complete bipartite `2-CNF` of all `m * n` negative binary clauses `(¬v_b ∨ ¬u_a)` representing
the `K_{n, m}` binary `H(0)`-boxes on the RHS of `sharp2sat-rule.tikz` and `2sat-rule.tikz`. -/
def bipartiteResolventCNF (m n : ℕ) : CNF (Fin (m + n)) :=
  (List.finRange m).flatMap fun b ↦
    (List.finRange n).map fun a ↦ [(Fin.castAdd n b, false), (Fin.natAdd m a, false)]

private theorem length_mem_bipartiteResolventCNF {m n : ℕ} {c : Clause (Fin (m + n))}
    (hc : c ∈ bipartiteResolventCNF m n) : c.length ≤ 2 := by
  simp only [bipartiteResolventCNF, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨_, _, _, _, rfl⟩ := hc
  simp

private theorem eval_bipartiteResolventCNF {m n : ℕ} (w : Fin (m + n) → Bool) :
    (bipartiteResolventCNF m n).eval w = true ↔
      (∀ a : Fin n, splitRight (m := m) (n := n) w a = false) ∨
      (∀ b : Fin m, splitLeft (m := m) (n := n) w b = false) := by
  have hmem : (bipartiteResolventCNF m n).eval w = true ↔
      ∀ b : Fin m, ∀ a : Fin n,
        ¬ (splitLeft (m := m) (n := n) w b = true ∧ splitRight (m := m) (n := n) w a = true) := by
    simp only [CNF.eval, List.all_eq_true, bipartiteResolventCNF, List.mem_flatMap,
      List.mem_finRange, true_and, List.mem_map]
    constructor
    · intro h b a
      have hba := h [(Fin.castAdd n b, false), (Fin.natAdd m a, false)] ⟨b, a, rfl⟩
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval] at hba
      simp only [splitLeft_apply, splitRight_apply]
      cases hb : w (Fin.castAdd n b) <;> cases ha : w (Fin.natAdd m a) <;> simp_all
    · rintro h _ ⟨b, a, rfl⟩
      have hba := h b a
      simp only [splitLeft_apply, splitRight_apply] at hba
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval]
      cases hb : w (Fin.castAdd n b) <;> cases ha : w (Fin.natAdd m a) <;> simp_all
  rw [hmem]
  constructor
  · intro h
    by_cases hb : ∀ b : Fin m, splitLeft (m := m) (n := n) w b = false
    · exact Or.inr hb
    · refine Or.inl fun a ↦ ?_
      obtain ⟨b₀, hb₀⟩ : ∃ b : Fin m, splitLeft (m := m) (n := n) w b = true := by
        simpa [Bool.not_eq_false] using hb
      cases ha : splitRight (m := m) (n := n) w a
      · rfl
      · exact absurd ⟨hb₀, ha⟩ (h b₀ a)
  · rintro (ha | hb) b a ⟨h1, h2⟩
    · exact Bool.false_ne_true ((ha a).symm.trans h2)
    · exact Bool.false_ne_true ((hb b).symm.trans h1)

/-- Cap off the left `m` wires with `Z(1, 0)` while passing the right `n` wires through as
outputs. -/
def capLeftIdRight (m : ℕ) : (n : ℕ) → NatZHDiagram (m + n) n
  | 0 => zCapWires m
  | n + 1 =>
    NatZHDiagram.tensor (m₁ := m + n) (n₁ := n) (m₂ := 1) (n₂ := 1)
      (capLeftIdRight m n) NatZHDiagram.idWire

private theorem hasAtMostBinaryHZero_capLeftIdRight (m n : ℕ) :
    HasAtMostBinaryHZero (capLeftIdRight m n) := by
  induction n with
  | zero => exact hasAtMostBinaryHZero_zCapWires m
  | succ n ih => simp [capLeftIdRight, ih]

theorem eval_capLeftIdRight (S : Type*) [CommSemiring S] (m n : ℕ)
    (u : Fin n → Bool) (w : Fin (m + n) → Bool) :
    (capLeftIdRight m n).eval S u w =
      if splitRight (m := m) (n := n) w = u then 1 else 0 := by
  induction n with
  | zero =>
    have hu : splitRight (m := m) (n := 0) w = u := funext fun i ↦ Fin.elim0 i
    simp [capLeftIdRight, eval_zCapWires, hu]
  | succ n ih =>
    simp only [capLeftIdRight, NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply, ih,
      NatZHDiagram.eval_idWire, QubitMatrix.idWireMat_apply]
    have hiff : (splitRight (m := m) (n := n) (splitLeft (m := m + n) (n := 1) w) =
          splitLeft (m := n) (n := 1) u ∧
        splitRight (m := n) (n := 1) u 0 = splitRight (m := m + n) (n := 1) w 0) ↔
        splitRight (m := m) (n := n + 1) w = u := by
      constructor
      · rintro ⟨h1, h2⟩
        funext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · have hw : Fin.natAdd m (Fin.last n) = Fin.natAdd (m + n) (0 : Fin 1) :=
            Fin.ext (by simp)
          have hu' : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
          simp only [splitRight_apply] at h2 ⊢
          rw [hw, hu']
          exact h2.symm
        · have hi := congrFun h1 i
          simp only [splitRight_apply, splitLeft_apply] at hi ⊢
          have hw : Fin.castAdd 1 (Fin.natAdd m i) = Fin.natAdd m i.castSucc :=
            Fin.ext (by simp)
          have hu' : Fin.castAdd 1 i = i.castSucc := rfl
          rw [hw, hu'] at hi
          exact hi
      · intro h
        refine ⟨funext fun i ↦ ?_, ?_⟩
        · have hi := congrFun h i.castSucc
          simp only [splitRight_apply, splitLeft_apply] at hi ⊢
          have hw : Fin.castAdd 1 (Fin.natAdd m i) = Fin.natAdd m i.castSucc :=
            Fin.ext (by simp)
          rw [hw]
          exact hi
        · have hi := congrFun h (Fin.last n)
          simp only [splitRight_apply] at hi ⊢
          have hw : Fin.natAdd (m + n) (0 : Fin 1) = Fin.natAdd m (Fin.last n) :=
            Fin.ext (by simp)
          have hu' : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext (by simp)
          rw [hw, hu']
          exact hi.symm
    by_cases h1 : splitRight (m := m) (n := n) (splitLeft (m := m + n) (n := 1) w) =
        splitLeft (m := n) (n := 1) u <;>
      by_cases h2 : splitRight (m := n) (n := 1) u 0 = splitRight (m := m + n) (n := 1) w 0
    · have h3 := hiff.mp ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, mul_one]
    · have h3 : splitRight (m := m) (n := n + 1) w ≠ u := fun h ↦ h2 (hiff.mpr h).2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, mul_zero]
    · have h3 : splitRight (m := m) (n := n + 1) w ≠ u := fun h ↦ h1 (hiff.mpr h).1
      rw [ite_eq_right h1, ite_eq_right h3, zero_mul]
    · have h3 : splitRight (m := m) (n := n + 1) w ≠ u := fun h ↦ h1 (hiff.mpr h).1
      rw [ite_eq_right h1, ite_eq_right h3, zero_mul]

/-- Clause of all positive literals `[(0, true), ..., (K - 1, true)]` used to attach `NOT`-dots on
all `K` wires entering an `H(2)`-box (`sharp2sat-rule.tikz`, `2sat-simp.tikz`). -/
def allPosClause (K : ℕ) : Clause (Fin K) :=
  (List.finRange K).map fun i ↦ (i, true)

private theorem eval_allPosClause_eq_false_iff {K : ℕ} (y : Fin K → Bool) :
    (allPosClause K).eval y = false ↔ ∀ i : Fin K, y i = false := by
  simp [allPosClause, Clause.eval, List.any_eq_false, Literal.eval]

/-- Diagonal `NatZHDiagram K K` attaching an all-negated `H(2)`-box across `K` white dots. -/
def negHBoxTwoEffect (K : ℕ) : NatZHDiagram K K :=
  NatZHDiagram.comp
    (NatZHDiagram.tensor (NatZHDiagram.idWires K)
      (NatZHDiagram.hBox 2 (allPosClause K).length 0))
    (extractClauseLits (allPosClause K))

theorem eval_negHBoxTwoEffect (S : Type*) [CommSemiring S] (K : ℕ)
    (x y : Fin K → Bool) :
    (negHBoxTwoEffect K).eval S x y =
      if x = y then (if ∀ i : Fin K, y i = false then 2 else 1) else 0 := by
  simp only [negHBoxTwoEffect, NatZHDiagram.eval_comp, QubitMatrix.comp_apply,
    NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply, NatZHDiagram.eval_idWires,
    NatZHDiagram.eval_hBox, QubitMatrix.hBoxMat_apply, Nat.cast_ofNat, eval_extractClauseLits]
  rw [Finset.sum_eq_single (Fin.append y (clauseWireVals y (allPosClause K)))]
  · simp only [↓reduceIte, mul_one, splitLeft_append, splitRight_append,
      IsEmpty.forall_iff, true_and, forall_clauseWireVals_eq_true_iff,
      eval_allPosClause_eq_false_iff]
    have hxL : splitLeft (m := K) (n := 0) x = x := by
      funext i; rw [splitLeft_apply]; exact congrArg x (Fin.ext (by simp))
    rw [hxL]
    by_cases hxy : x = y <;> by_cases hy0 : ∀ i : Fin K, y i = false <;> simp [hxy, hy0]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Over `BoolSemiring`, the all-negated `H(2)`-box disintegrates into `H(1)` and vanishes
(`2sat-simp.tikz`, `zh-sat.tex:876–878`). -/
theorem eval_negHBoxTwoEffect_boolSemiring (K : ℕ) :
    (negHBoxTwoEffect K).eval BoolSemiring = (NatZHDiagram.idWires K).eval BoolSemiring := by
  ext x y
  rw [eval_negHBoxTwoEffect, NatZHDiagram.eval_idWires]
  by_cases hxy : x = y <;> by_cases hy0 : ∀ i : Fin K, y i = false <;> simp [hxy, hy0]

/-- Shared bipartite core of `sharp2satRHS` and `twoSatRHS`: introduces `n` fresh top white-dot
wires alongside the `m` bottom wires and applies all `m * n` binary `H(0)`-boxes. -/
def bipartiteResolventCore (m n : ℕ) : NatZHDiagram m (m + n) :=
  NatZHDiagram.comp
    (cnfEffect (bipartiteResolventCNF m n))
    (NatZHDiagram.tensor (m₁ := m) (n₁ := m) (m₂ := 0) (n₂ := n)
      (NatZHDiagram.idWires m) (zStateWires n))

/-- Right-hand side of Theorem 4.1 (`sharp2sat-rule.tikz`, `zh-sat.tex:804`):
complete bipartite `K_{n, m}` of binary `H(0)`-boxes between `m` bottom white dots and `n` top
white dots, together with an all-negated `(m + n)`-legged `H(2)`-box. -/
def sharp2satRHS (m n : ℕ) : NatZHDiagram m n :=
  NatZHDiagram.comp
    (capLeftIdRight m n)
    (NatZHDiagram.comp (negHBoxTwoEffect (m + n)) (bipartiteResolventCore m n))

/-- Right-hand side of the Boolean `2SAT` rule (`2sat-rule.tikz`, `eq:2sat-rule`,
`zh-sat.tex:880–882`): complete bipartite `K_{n, m}` of binary `H(0)`-boxes without `H(2)`,
compiled strictly into `⟨Z, binary H(0), NOT⟩`. -/
def twoSatRHS (m n : ℕ) : NatZHDiagram m n :=
  toTwoSATDiagram (NatZHDiagram.comp (capLeftIdRight m n) (bipartiteResolventCore m n))

/-- `twoSatRHS m n` uses strictly binary `H(0)`-boxes (`zh-sat.tex:901, 958`). -/
theorem usesOnlyTwoSATGenerators_twoSatRHS (m n : ℕ) :
    (twoSatRHS m n).UsesOnlyTwoSATGenerators := by
  apply usesOnlyTwoSATGenerators_toTwoSATDiagram
  simp [bipartiteResolventCore, hasAtMostBinaryHZero_capLeftIdRight,
    hasAtMostBinaryHZero_cnfEffect fun _ hc ↦ length_mem_bipartiteResolventCNF hc,
    hasAtMostBinaryHZero_idWires, hasAtMostBinaryHZero_zStateWires]

private theorem eval_bipartiteResolventCore (S : Type*) [CommSemiring S] (m n : ℕ)
    (w : Fin (m + n) → Bool) (v : Fin m → Bool) :
    (bipartiteResolventCore m n).eval S w v =
      if splitLeft (m := m) (n := n) w = v ∧
        ((∀ a : Fin n, splitRight (m := m) (n := n) w a = false) ∨
         (∀ b : Fin m, v b = false)) then 1 else 0 := by
  simp only [bipartiteResolventCore, NatZHDiagram.eval_comp, QubitMatrix.comp_apply,
    eval_cnfEffect, NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply, NatZHDiagram.eval_idWires,
    eval_zStateWires, mul_one]
  have hvL : splitLeft (m := m) (n := 0) v = v := by
    funext i; rw [splitLeft_apply]; exact congrArg v (Fin.ext (by simp))
  rw [hvL, Finset.sum_eq_single w]
  · simp only [true_and, eval_bipartiteResolventCNF]
    by_cases hwv : splitLeft (m := m) (n := n) w = v
    · rw [hwv]; simp
    · simp [hwv]
  · intro z _ hzw
    have hne : ¬ (w = z ∧ (bipartiteResolventCNF m n).eval z = true) := fun h ↦ hzw h.1.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact matrix entries of `twoSatRHS m n` over any commutative semiring `S`. -/
theorem eval_twoSatRHS (S : Type*) [CommSemiring S] (m n : ℕ)
    (u : Fin n → Bool) (v : Fin m → Bool) :
    (twoSatRHS m n).eval S u v =
      if (∀ a : Fin n, u a = false) ∨ (∀ b : Fin m, v b = false) then 1 else 0 := by
  unfold twoSatRHS
  rw [eval_toTwoSATDiagram]
  simp only [NatZHDiagram.eval_comp, QubitMatrix.comp_apply, eval_capLeftIdRight,
    eval_bipartiteResolventCore]
  rw [Finset.sum_eq_single (Fin.append v u)]
  · simp [splitLeft_append, splitRight_append]
  · intro x _ hxw
    by_cases h1 : splitRight (m := m) (n := n) x = u
    · have h2 : splitLeft (m := m) (n := n) x ≠ v := by
        intro hL
        apply hxw
        rw [← hL, ← h1, append_splitLeft_splitRight]
      simp [h1, h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Theorem 4.1 (`thm:sharpsat-rule`, `eq:sharp2sat-rule`, `zh-sat.tex:801–824`)**:
`sharp2satLHS m n` and `sharp2satRHS m n` have identical matrices for all `m, n ≥ 0` over every
commutative semiring `S`. -/
theorem thm_sharpsat_rule (S : Type*) [CommSemiring S] (m n : ℕ) :
    (sharp2satLHS m n).eval S = (sharp2satRHS m n).eval S := by
  ext u v
  rw [eval_sharp2satLHS]
  simp only [sharp2satRHS, NatZHDiagram.eval_comp, QubitMatrix.comp_apply, eval_capLeftIdRight,
    eval_negHBoxTwoEffect, eval_bipartiteResolventCore]
  have hinner : ∀ x : Fin (m + n) → Bool,
      (∑ z : Fin (m + n) → Bool,
        (if x = z then if ∀ i : Fin (m + n), z i = false then (2 : S) else 1 else 0) *
        if splitLeft (m := m) (n := n) z = v ∧
          ((∀ a : Fin n, splitRight (m := m) (n := n) z a = false) ∨
           (∀ b : Fin m, v b = false)) then 1 else 0) =
      if splitLeft (m := m) (n := n) x = v ∧
        ((∀ a : Fin n, splitRight (m := m) (n := n) x a = false) ∨
         (∀ b : Fin m, v b = false)) then
        (if ∀ i : Fin (m + n), x i = false then 2 else 1)
      else 0 := by
    intro x
    rw [Finset.sum_eq_single x]
    · by_cases hx : splitLeft (m := m) (n := n) x = v ∧
          ((∀ a : Fin n, splitRight (m := m) (n := n) x a = false) ∨
           (∀ b : Fin m, v b = false)) <;> simp [hx]
    · intro z _ hzx; simp [Ne.symm hzx]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_eq_single (Fin.append v u)]
  · simp only [splitLeft_append, splitRight_append, ↓reduceIte, true_and, one_mul]
    have hw0_zero : (∀ i : Fin (m + n), Fin.append v u i = false) ↔
        (∀ a : Fin n, u a = false) ∧ (∀ b : Fin m, v b = false) := by
      constructor
      · intro h
        exact ⟨fun a ↦ by simpa using h (Fin.natAdd m a),
          fun b ↦ by simpa using h (Fin.castAdd n b)⟩
      · rintro ⟨hu, hv⟩ i
        refine Fin.addCases (fun b ↦ ?_) (fun a ↦ ?_) i
        · simp [hv b]
        · simp [hu a]
    simp only [hw0_zero]
    by_cases hu : ∀ a : Fin n, u a = false <;>
      by_cases hv : ∀ b : Fin m, v b = false <;> simp [hu, hv]
  · intro x _ hxw
    by_cases h1 : splitRight (m := m) (n := n) x = u
    · have h2 : splitLeft (m := m) (n := n) x ≠ v := by
        intro hL
        apply hxw
        rw [← hL, ← h1, append_splitLeft_splitRight]
      simp [h1, h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Theorem 4.1 over `ZHDiagram ℂ` (`zh-sat.tex:801–806`): `(sharp2satLHS m n).toZHDiagram` and
`(sharp2satRHS m n).toZHDiagram` evaluate to identical `2^n × 2^m` complex matrices. -/
theorem thm_sharpsat_rule_zh (m n : ℕ) :
    (sharp2satLHS m n).toZHDiagram.eval = (sharp2satRHS m n).toZHDiagram.eval :=
  (eval_nat_eq_iff_toZHDiagram_eval_eq _ _).mp (thm_sharpsat_rule ℕ m n)

/-- Propositional resolution implication (`eq:resolution`, `zh-sat.tex:828–831`), together with
exact existential elimination equivalence (`zh-sat.tex:832`). -/
theorem propositional_resolution_iff {m n : ℕ} (y : Fin m → Bool) (z : Fin n → Bool) :
    (∃ x : Bool, (∀ i : Fin m, (x || y i) = true) ∧ (∀ j : Fin n, (!x || z j) = true)) ↔
      (∀ i : Fin m, ∀ j : Fin n, (y i || z j) = true) := by
  constructor
  · rintro ⟨(_ | _), ⟨hy, hz⟩⟩ i j
    · have hi := hy i; simp at hi; simp [hi]
    · have hj := hz j; simp at hj; simp [hj]
  · intro h
    by_cases hy : ∀ i : Fin m, y i = true
    · exact ⟨false, fun i ↦ by simp [hy i], fun _ ↦ rfl⟩
    · refine ⟨true, fun _ ↦ rfl, fun j ↦ ?_⟩
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, y i = false := by simpa [Bool.not_eq_true] using hy
      have hij := h i₀ j
      simpa [hi₀] using hij

/-- Upstream bridge to `Cslib.Logic.PL.Clause.resolvent`: every satisfying assignment of `c₁` and
`c₂` satisfies their resolvent `c₁.resolvent c₂ v`. -/
theorem clause_resolvent_sound {V : Type*} [DecidableEq V] {σ : V → Bool}
    {c₁ c₂ : Clause V} (v : V) (h₁ : c₁.eval σ = true) (h₂ : c₂.eval σ = true) :
    (c₁.resolvent c₂ v).eval σ = true :=
  Clause.eval_resolvent v h₁ h₂

/-- Exact `H(2)` fiber-multiplicity theorem (`zh-sat.tex:834–835`):
the number of assignments `x ∈ Bool` satisfying `(∀ i, x ∨ y_i) ∧ (∀ j, ¬x ∨ z_j)` equals `2` when
all `y_i` and `z_j` are `true`, `1` when `∀ i j, y_i ∨ z_j` holds with at least one `false`, and
`0` otherwise. -/
theorem propositional_resolution_fiber_card {m n : ℕ} (y : Fin m → Bool) (z : Fin n → Bool) :
    (Finset.univ.filter fun x : Bool ↦
      (∀ i : Fin m, (x || y i) = true) ∧ (∀ j : Fin n, (!x || z j) = true)).card =
      if (∀ i : Fin m, y i = true) ∧ (∀ j : Fin n, z j = true) then 2
      else if ∀ i : Fin m, ∀ j : Fin n, (y i || z j) = true then 1
      else 0 := by
  classical
  have hcard : ∀ (p : Bool → Prop) [DecidablePred p],
      (Finset.univ.filter p).card = (if p false then 1 else 0) + (if p true then 1 else 0) := by
    intro p _
    rw [Finset.card_filter, Fintype.sum_bool]
    by_cases hf : p false <;> by_cases ht : p true <;> simp [hf, ht, add_comm]
  rw [hcard]
  simp only [Bool.false_or, Bool.not_false, Bool.true_or, implies_true, and_true,
    Bool.not_true, true_and]
  by_cases hy : ∀ i : Fin m, y i = true <;> by_cases hz : ∀ j : Fin n, z j = true
  · rw [ite_eq_left hy, ite_eq_left hz, ite_eq_left ⟨hy, hz⟩]
  · have hres : ∀ i : Fin m, ∀ j : Fin n, (y i || z j) = true := fun i _ ↦ by simp [hy i]
    rw [ite_eq_left hy, ite_eq_right hz, ite_eq_right (fun h ↦ hz h.2), ite_eq_left hres]
  · have hres : ∀ i : Fin m, ∀ j : Fin n, (y i || z j) = true := fun _ j ↦ by simp [hz j]
    rw [ite_eq_right hy, ite_eq_left hz, ite_eq_right (fun h ↦ hy h.1), ite_eq_left hres]
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, y i = false := by simpa [Bool.not_eq_true] using hy
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, z j = false := by simpa [Bool.not_eq_true] using hz
    have hres : ¬ ∀ i : Fin m, ∀ j : Fin n, (y i || z j) = true := by
      intro h; have := h i₀ j₀; simp [hi₀, hj₀] at this
    rw [ite_eq_right hy, ite_eq_right hz, ite_eq_right (fun h ↦ hy h.1), ite_eq_right hres]

end Papers.arxiv_2004_06455
