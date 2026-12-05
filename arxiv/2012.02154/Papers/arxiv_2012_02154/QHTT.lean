module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kartik Singhal, "Quantum Hoare Type
   Theory", arXiv:2012.02154, https://arxiv.org/abs/2012.02154. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02154.QuantumLogic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Hoare Type Theory: Primitives, Monad, Syntax, and Soundness (`arXiv:2012.02154`)

This module formalizes the core calculus of Quantum Hoare Type Theory (QHTT) from Kartik Singhal,
*Quantum Hoare Type Theory* (`arXiv:2012.02154`, §3.1–§3.2 and Appendices A–B):

* §3.1 (`main.tex:499-542`) and App. B.4 (`main.tex:790-807`): primitive quantum commands (`init`,
  `meas`, single- and two-qubit `apply`, plus ghost-controlled unitaries `ctrl1On`), their exact
  strongest-postcondition theorems (`initIso_strongestPost`, `measPurify_strongestPost`,
  `unitaryImage_place1_stateEq1`, `unitaryImage_place2_stateEq2`), and the Deferred Measurement
  equivalence (`deferred_measurement_equiv`) linking ghost-purified measurement with projective
  Born-rule collapse and classical control.
* §3.1–§3.2 (`main.tex:313, 502-595`): the Quantum Hoare state monad `QST` and ghost-quantified
  Hoare type `GhostQST`, with return, bind, rule of consequence, classical `if-then-else`,
  disjoint-register framing, and monad laws.
* §3.2 and App. A–B (`main.tex:543-595, 746-808`): QHTT type grammar `QTyp`, type-formation
  judgment `ValidType` (`ty-Unit`..`ty-Hoare`), gate grammar `QGate1`/`QGate2`, computation syntax
  `QComp`, inductive statics `QCompTyping` (`comp-Return`, `comp-Consq`, `comp-HoareE`,
  `cmd-Init`, `cmd-Meas`, `cmd-Unitary`), and type soundness (`qcomp_type_soundness`).

## Main definitions

* `Papers.arxiv_2012_02154.place1`, `place2`, `stateEq1`, `stateEq2`: single- and two-qubit
  gate placement and state-equality predicates.
* `Papers.arxiv_2012_02154.initIso`, `measPurify`, `ctrl1Gate`, `ctrl1On`: linear-isometric
  semantics of qubit initialization, ghost-purified measurement, and controlled unitaries.
* `Papers.arxiv_2012_02154.QST`, `GhostQST`: the Quantum Hoare Type monad and its
  ghost-quantified form.
* `Papers.arxiv_2012_02154.QTyp`, `ValidType`, `QGate1`, `QGate2`, `QComp`, `QCompTyping`:
  QHTT syntax and static typing rules (Appendices A–B).

## Main results

* `Papers.arxiv_2012_02154.stateEq1_inf_stateEq1_eq_stateEq2`:
  `(q₁ =_q ψ) ∧ (q₂ =_q φ) = ((q₁, q₂) =_q ψ ⊗ φ)` for distinct qubits `q₁ ≠ q₂`.
* `Papers.arxiv_2012_02154.initIso_strongestPost`, `measPurify_strongestPost`: exact strongest
  postconditions for `init` (`cmd-Init`) and `meas` (`cmd-Meas`).
* `Papers.arxiv_2012_02154.deferred_measurement_equiv`: exact agreement of Born probabilities
  and conditional post-measurement states between ghost-purified `meas` + controlled gate and
  projective collapse + classical branching.
* `Papers.arxiv_2012_02154.QST.bind_ret_left`, `QST.bind_ret_right`, `QST.bind_assoc`: monad
  laws for `QST`.
* `Papers.arxiv_2012_02154.qcomp_type_soundness`: every well-typed QHTT computation preserves
  norm and maps states in its precondition subspace into its postcondition subspace.
-/

public section

namespace Papers.arxiv_2012_02154

open Matrix Finset Cslib.Quantum
open scoped Kronecker

/-! ### Single- and Two-Qubit Placement and State Predicates -/

section OneTwoQubit

variable {V : Type*}

/-- Embedding of two distinct qubits `q₁ ≠ q₂` as a `Fin 2`-indexed register. -/
def pair2Emb (q₁ q₂ : V) (h : q₁ ≠ q₂) : Fin 2 ↪ V where
  toFun i := if i = 0 then q₁ else q₂
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h
    · exact absurd hij.symm h
    · rfl

@[simp] theorem pair2Emb_zero (q₁ q₂ : V) (h : q₁ ≠ q₂) : pair2Emb q₁ q₂ h 0 = q₁ := by
  rfl

@[simp] theorem pair2Emb_one (q₁ q₂ : V) (h : q₁ ≠ q₂) : pair2Emb q₁ q₂ h 1 = q₂ := by
  rfl

/-- Reindexing a single-qubit state `ℂ²` to `QState Unit`. -/
noncomputable def unit1State (ψ : EuclideanSpace ℂ Bool) : QState Unit :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.funUnique Unit Bool).symm ψ

@[simp] theorem unit1State_apply (ψ : EuclideanSpace ℂ Bool) (b : Unit → Bool) :
    (unit1State ψ).ofLp b = ψ.ofLp (b ()) := by
  rfl

theorem norm_unit1State (ψ : EuclideanSpace ℂ Bool) : ‖unit1State ψ‖ = ‖ψ‖ :=
  LinearIsometryEquiv.norm_map _ ψ

theorem unit1State_ket (b : Bool) : unit1State (ket b) = ket (fun _ : Unit => b) := by
  ext f
  rw [unit1State_apply, ket_apply, ket_apply]
  have hiff : (f () = b) ↔ (f = fun _ => b) :=
    ⟨fun h => funext fun _ => h, fun h => congrFun h ()⟩
  exact if_congr hiff rfl rfl

/-- Reindexing a two-qubit state `ℂ^{Bool × Bool}` to `QState (Fin 2)`. -/
noncomputable def unit2State (ψ : EuclideanSpace ℂ (Bool × Bool)) : QState (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finTwoArrowEquiv Bool).symm ψ

@[simp] theorem unit2State_apply (ψ : EuclideanSpace ℂ (Bool × Bool)) (b : Fin 2 → Bool) :
    (unit2State ψ).ofLp b = ψ.ofLp (b 0, b 1) := by
  rfl

theorem norm_unit2State (ψ : EuclideanSpace ℂ (Bool × Bool)) : ‖unit2State ψ‖ = ‖ψ‖ :=
  LinearIsometryEquiv.norm_map _ ψ

/-- Reindexing a single-qubit unitary `unitaryGroup Bool ℂ` to `unitaryGroup (Unit → Bool) ℂ`. -/
noncomputable def unit1Gate (U : unitaryGroup Bool ℂ) : unitaryGroup (Unit → Bool) ℂ :=
  ⟨(U : Matrix Bool Bool ℂ).submatrix (Equiv.funUnique Unit Bool) (Equiv.funUnique Unit Bool),
    submatrix_equiv_mem_unitary.mpr U.2⟩

theorem unit1Gate_apply (U : unitaryGroup Bool ℂ) (y x : Unit → Bool) :
    (unit1Gate U : Matrix (Unit → Bool) (Unit → Bool) ℂ) y x =
      (U : Matrix Bool Bool ℂ) (y ()) (x ()) := by
  rfl

theorem unitaryEquiv_unit1Gate (U : unitaryGroup Bool ℂ) (ψ : EuclideanSpace ℂ Bool) :
    unitaryEquiv (unit1Gate U) (unit1State ψ) = unit1State (unitaryEquiv U ψ) := by
  ext b
  simp only [unitaryEquiv_apply, unit1Gate_apply, unit1State_apply, mulVec, dotProduct]
  exact Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ _ (fun _ => rfl)

/-- Reindexing a two-qubit unitary `unitaryGroup (Bool × Bool) ℂ` to
`unitaryGroup (Fin 2 → Bool) ℂ`. -/
noncomputable def unit2Gate (U : unitaryGroup (Bool × Bool) ℂ) : unitaryGroup (Fin 2 → Bool) ℂ :=
  ⟨(U : Matrix (Bool × Bool) (Bool × Bool) ℂ).submatrix
      (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool),
    submatrix_equiv_mem_unitary.mpr U.2⟩

theorem unit2Gate_apply (U : unitaryGroup (Bool × Bool) ℂ) (y x : Fin 2 → Bool) :
    (unit2Gate U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) (y 0, y 1) (x 0, x 1) := by
  rfl

theorem unitaryEquiv_unit2Gate (U : unitaryGroup (Bool × Bool) ℂ)
    (ψ : EuclideanSpace ℂ (Bool × Bool)) :
    unitaryEquiv (unit2Gate U) (unit2State ψ) = unit2State (unitaryEquiv U ψ) := by
  ext b
  simp only [unitaryEquiv_apply, unit2Gate_apply, unit2State_apply, mulVec, dotProduct]
  exact Fintype.sum_equiv (finTwoArrowEquiv Bool) _ _ (fun _ => rfl)

/-- Single-qubit state equality `q =_q ψ` (`main.tex:462`). -/
noncomputable def stateEq1 [DecidableEq V] (q : V) (ψ : EuclideanSpace ℂ Bool) :
    QProp V :=
  stateEq (singleEmb q) (unit1State ψ)

/-- Two-qubit state equality `(q₁, q₂) =_q ψ` for distinct qubits `q₁ ≠ q₂` (`main.tex:465`). -/
noncomputable def stateEq2 [DecidableEq V] (q₁ q₂ : V) (h : q₁ ≠ q₂)
    (ψ : EuclideanSpace ℂ (Bool × Bool)) : QProp V :=
  stateEq (pair2Emb q₁ q₂ h) (unit2State ψ)

/-- Placing a single-qubit unitary `U` on qubit `q : V` (`U on q`, `main.tex:805-807`). -/
noncomputable def place1 [Fintype V] [DecidableEq V] (q : V) (U : unitaryGroup Bool ℂ) :
    unitaryGroup (V → Bool) ℂ :=
  placeOn (singleEmb q) (unit1Gate U)

/-- Placing a two-qubit unitary `U` on distinct qubits `q₁, q₂ : V` (`U on (q₁, q₂)`,
`main.tex:531-536`). -/
noncomputable def place2 [Fintype V] [DecidableEq V] (q₁ q₂ : V) (h : q₁ ≠ q₂)
    (U : unitaryGroup (Bool × Bool) ℂ) : unitaryGroup (V → Bool) ℂ :=
  placeOn (pair2Emb q₁ q₂ h) (unit2Gate U)

/-- Membership characterization for single-qubit state equality `stateEq1`. -/
theorem mem_stateEq1_iff [DecidableEq V] (q : V) (ψ : EuclideanSpace ℂ Bool)
    (Ψ : QState V) :
    Ψ ∈ stateEq1 q ψ ↔ Ψ ∈ stateEq (singleEmb q) (unit1State ψ) := Iff.rfl

/-- Membership characterization for two-qubit state equality `stateEq2`. -/
theorem mem_stateEq2_iff [DecidableEq V] (q₁ q₂ : V) (h : q₁ ≠ q₂)
    (ψ : EuclideanSpace ℂ (Bool × Bool)) (Ψ : QState V) :
    Ψ ∈ stateEq2 q₁ q₂ h ψ ↔ Ψ ∈ stateEq (pair2Emb q₁ q₂ h) (unit2State ψ) := Iff.rfl

/-- Matrix entries of `place1 q U`. -/
theorem place1_apply [Fintype V] [DecidableEq V] (q : V) (U : unitaryGroup Bool ℂ)
    (y x : V → Bool) :
    (place1 q U : Matrix (V → Bool) (V → Bool) ℂ) y x =
      if ∀ v, v ≠ q → y v = x v then (U : Matrix Bool Bool ℂ) (y q) (x q) else 0 := by
  rw [place1, placeOn_apply, unit1Gate_apply]
  have hiff : (∀ v, (¬∃ i : Unit, singleEmb q i = v) → y v = x v) ↔ (∀ v, v ≠ q → y v = x v) := by
    constructor
    · intro h v hv
      exact h v (fun ⟨_, h0⟩ => hv (by simpa [singleEmb_apply] using h0.symm))
    · intro h v hv
      exact h v (fun h0 => hv ⟨(), by simp [singleEmb_apply, h0]⟩)
  exact if_congr hiff (by simp [singleEmb_apply]) rfl

/-- Placing the identity gate on qubit `q` yields the identity unitary on `V`. -/
theorem place1_one [Fintype V] [DecidableEq V] (q : V) :
    place1 q 1 = 1 := by
  ext y x
  rw [place1_apply, OneMemClass.coe_one, OneMemClass.coe_one, Matrix.one_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · have hcase : (∀ v, v ≠ q → y v = x v) → y q ≠ x q := fun hall hq => by
      apply h
      funext v
      by_cases hv : v = q
      · subst hv; exact hq
      · exact hall v hv
    by_cases hall : ∀ v, v ≠ q → y v = x v
    · simp [hcase hall, h]
    · simp [hall, h]

/-- Placing a product of single-qubit gates on `q` composes as multiplication in `unitaryGroup`. -/
theorem place1_mul [Fintype V] [DecidableEq V] (q : V) (U W : unitaryGroup Bool ℂ) :
    place1 q (U * W) = place1 q U * place1 q W := by
  rw [place1, place1, place1, ← map_mul]
  congr 1

/-- Matrix entries of `place2 q₁ q₂ h U`. -/
theorem place2_apply [Fintype V] [DecidableEq V] (q₁ q₂ : V) (h : q₁ ≠ q₂)
    (U : unitaryGroup (Bool × Bool) ℂ) (y x : V → Bool) :
    (place2 q₁ q₂ h U : Matrix (V → Bool) (V → Bool) ℂ) y x =
      if ∀ v, v ≠ q₁ → v ≠ q₂ → y v = x v then
        (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) (y q₁, y q₂) (x q₁, x q₂)
      else 0 := by
  rw [place2, placeOn_apply, unit2Gate_apply]
  have hiff : (∀ v, (¬∃ i : Fin 2, pair2Emb q₁ q₂ h i = v) → y v = x v) ↔
      (∀ v, v ≠ q₁ → v ≠ q₂ → y v = x v) := by
    constructor
    · intro hall v hv1 hv2
      refine hall v ?_
      rintro ⟨i, hi⟩
      fin_cases i
      · exact hv1 (by simpa [pair2Emb_zero] using hi.symm)
      · exact hv2 (by simpa [pair2Emb_one] using hi.symm)
    · intro hall v hv
      exact hall v (fun h1 => hv ⟨0, by simp [pair2Emb_zero, h1]⟩)
        (fun h2 => hv ⟨1, by simp [pair2Emb_one, h2]⟩)
  by_cases h1 : ∀ v, (¬∃ i : Fin 2, pair2Emb q₁ q₂ h i = v) → y v = x v
  · have h2 : ∀ v, v ≠ q₁ → v ≠ q₂ → y v = x v := hiff.mp h1
    simp only [eq_true h1, eq_true h2, ↓reduceIte, Function.comp_apply, pair2Emb_zero, pair2Emb_one]
  · have h2 : ¬∀ v, v ≠ q₁ → v ≠ q₂ → y v = x v := fun hm => h1 (hiff.mpr hm)
    simp only [eq_false h1, eq_false h2, ↓reduceIte]

/-- Quantum Frame Law for `place1`: a single-qubit unitary on `q ∉ range X` preserves
`memSubspace X P`. -/
theorem unitaryImage_place1_memSubspace_disjoint {ι : Type*} [Fintype ι]
    [Fintype V] [DecidableEq V] (X : ι ↪ V) (q : V) (hq : q ∉ Set.range X)
    (U : unitaryGroup Bool ℂ) (P : QProp ι) :
    unitaryImage (place1 q U) (memSubspace X P) = memSubspace X P := by
  classical
  refine unitaryImage_placeOn_memSubspace_disjoint X (singleEmb q) ?_ (unit1Gate U) P
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨_, h⟩
  simp only [singleEmb_apply] at h
  exact hq ⟨i, h.symm⟩

/-- Quantum Frame Law for `place2`: a two-qubit unitary on `q₁, q₂ ∉ range X` preserves
`memSubspace X P`. -/
theorem unitaryImage_place2_memSubspace_disjoint {ι : Type*} [Fintype ι]
    [Fintype V] [DecidableEq V] (X : ι ↪ V) (q₁ q₂ : V) (h : q₁ ≠ q₂)
    (hq₁ : q₁ ∉ Set.range X) (hq₂ : q₂ ∉ Set.range X)
    (U : unitaryGroup (Bool × Bool) ℂ) (P : QProp ι) :
    unitaryImage (place2 q₁ q₂ h U) (memSubspace X P) = memSubspace X P := by
  classical
  refine unitaryImage_placeOn_memSubspace_disjoint X (pair2Emb q₁ q₂ h) ?_ (unit2Gate U) P
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  fin_cases j
  · exact hq₁ ⟨i, hj.symm⟩
  · exact hq₂ ⟨i, hj.symm⟩

/-- Action of `place1 q U` on `stateEq1 q ψ`. -/
theorem unitaryImage_place1_stateEq1 [Fintype V] [DecidableEq V] (q : V)
    (U : unitaryGroup Bool ℂ) (ψ : EuclideanSpace ℂ Bool) :
    unitaryImage (place1 q U) (stateEq1 q ψ) = stateEq1 q (unitaryEquiv U ψ) := by
  rw [place1, stateEq1, stateEq1, unitaryImage_placeOn_stateEq, unitaryEquiv_unit1Gate]

/-- Action of `place2 q₁ q₂ h U` on `stateEq2 q₁ q₂ h ψ`. -/
theorem unitaryImage_place2_stateEq2 [Fintype V] [DecidableEq V] (q₁ q₂ : V) (h : q₁ ≠ q₂)
    (U : unitaryGroup (Bool × Bool) ℂ) (ψ : EuclideanSpace ℂ (Bool × Bool)) :
    unitaryImage (place2 q₁ q₂ h U) (stateEq2 q₁ q₂ h ψ) =
      stateEq2 q₁ q₂ h (unitaryEquiv U ψ) := by
  rw [place2, stateEq2, stateEq2, unitaryImage_placeOn_stateEq, unitaryEquiv_unit2Gate]

/-- Frame preservation of `stateEq1 q₁ ψ` under `place1 q₂ U` when `q₁ ≠ q₂`. -/
theorem unitaryImage_place1_stateEq1_ne [Fintype V] [DecidableEq V] {q₁ q₂ : V} (h : q₁ ≠ q₂)
    (U : unitaryGroup Bool ℂ) (ψ : EuclideanSpace ℂ Bool) :
    unitaryImage (place1 q₂ U) (stateEq1 q₁ ψ) = stateEq1 q₁ ψ :=
  unitaryImage_placeOn_stateEq_disjoint (singleEmb q₁) (singleEmb q₂)
    (disjoint_range_singleEmb h) (unit1Gate U) (unit1State ψ)

/-- Any state in `stateEq1 q (ket b)` satisfies Unruh's classicality predicate `class(q)`. -/
theorem isClassicalOn_of_mem_stateEq1_ket [Fintype V] [DecidableEq V] {q : V} {b : Bool}
    {Ψ : QState V} (hΨ : Ψ ∈ stateEq1 q (ket b)) :
    IsClassicalOn (singleEmb q) Ψ := by
  rw [mem_stateEq1_iff, unit1State_ket] at hΨ
  exact isClassicalOn_of_mem_stateEq_ket (fun _ => b) hΨ

/-- Explicit action of a placed single-qubit unitary `place1 q U` on any state `Ψ : QState V`. -/
theorem unitaryEquiv_place1_apply [Fintype V] [DecidableEq V] (q : V)
    (U : unitaryGroup Bool ℂ) (Ψ : QState V) (y : V → Bool) :
    (unitaryEquiv (place1 q U) Ψ).ofLp y =
      (U : Matrix Bool Bool ℂ) (y q) false * Ψ.ofLp (Function.update y q false) +
        (U : Matrix Bool Bool ℂ) (y q) true * Ψ.ofLp (Function.update y q true) := by
  simp only [unitaryEquiv_apply, mulVec, dotProduct]
  have hsum :
      (∑ x : V → Bool, (place1 q U : Matrix (V → Bool) (V → Bool) ℂ) y x * Ψ.ofLp x) =
        ∑ x ∈ ({Function.update y q false, Function.update y q true} : Finset (V → Bool)),
          (place1 q U : Matrix (V → Bool) (V → Bool) ℂ) y x * Ψ.ofLp x := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    rw [place1_apply]
    have hne : ¬∀ v, v ≠ q → y v = x v := by
      intro hall
      apply hx
      have hupd : x = Function.update y q (x q) := by
        funext v
        by_cases hv : v = q
        · subst hv; simp
        · simp only [Function.update_of_ne hv]
          exact (hall v hv).symm
      cases hxq : x q
      · rw [hxq] at hupd; simp [hupd]
      · rw [hxq] at hupd; simp [hupd]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul]
  rw [hsum]
  have hne_upd : Function.update y q false ≠ Function.update y q true := by
    intro h
    have := congrFun h q
    simp at this
  rw [Finset.sum_pair hne_upd, place1_apply, place1_apply]
  have hf : ∀ v, v ≠ q → y v = Function.update y q false v := fun v hv => by simp [hv]
  have ht : ∀ v, v ≠ q → y v = Function.update y q true v := fun v hv => by simp [hv]
  rw [ite_eq_left_iff.mpr (fun h => absurd hf h), ite_eq_left_iff.mpr (fun h => absurd ht h)]
  simp

/-- Explicit action of `CX` placed on distinct qubits `q₁, q₂` (`main.tex:406-414`). -/
theorem unitaryEquiv_place2_gateCX_apply [Fintype V] [DecidableEq V] (q₁ q₂ : V) (h : q₁ ≠ q₂)
    (Ψ : QState V) (y : V → Bool) :
    (unitaryEquiv (place2 q₁ q₂ h gateCX) Ψ).ofLp y =
      Ψ.ofLp (Function.update y q₂ (y q₂ ^^ y q₁)) := by
  simp only [unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single (Function.update y q₂ (y q₂ ^^ y q₁))]
  · rw [place2_apply]
    have hagree : ∀ v, v ≠ q₁ → v ≠ q₂ → y v = Function.update y q₂ (y q₂ ^^ y q₁) v :=
      fun v _ hv2 => by simp [hv2]
    rw [ite_eq_left_iff.mpr (fun h' => absurd hagree h'), gateCX_coe]
    simp [Function.update_of_ne h, Gate.cnotMatrix_apply]
  · intro x _ hx
    rw [place2_apply]
    by_cases hagree : ∀ v, v ≠ q₁ → v ≠ q₂ → y v = x v
    · rw [ite_eq_left_iff.mpr (fun h' => absurd hagree h'), gateCX_coe, Gate.cnotMatrix_apply]
      have hcond : ¬(y q₁ = x q₁ ∧ y q₂ = (x q₂ ^^ x q₁)) := by
        rintro ⟨h1, h2⟩
        apply hx
        funext v
        by_cases hv2 : v = q₂
        · subst hv2
          simp only [Function.update_self, h1, h2]
          cases x q₁ <;> cases x v <;> rfl
        · simp only [Function.update_of_ne hv2]
          by_cases hv1 : v = q₁
          · subst hv1; exact h1.symm
          · exact (hagree v hv1 hv2).symm
      simp [hcond]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hagree), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Explicit action of `CZ` placed on distinct qubits `q₁, q₂` (`main.tex:415-423`). -/
theorem unitaryEquiv_place2_gateCZ_apply [Fintype V] [DecidableEq V] (q₁ q₂ : V) (h : q₁ ≠ q₂)
    (Ψ : QState V) (y : V → Bool) :
    (unitaryEquiv (place2 q₁ q₂ h gateCZ) Ψ).ofLp y =
      (if y q₁ && y q₂ then -1 else 1) * Ψ.ofLp y := by
  simp only [unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · rw [place2_apply]
    have hagree : ∀ v, v ≠ q₁ → v ≠ q₂ → y v = y v := fun _ _ _ => rfl
    rw [ite_eq_left_iff.mpr (fun h' => absurd hagree h'), gateCZ_coe]
    simp [czMatrix_apply]
  · intro x _ hx
    rw [place2_apply]
    by_cases hagree : ∀ v, v ≠ q₁ → v ≠ q₂ → y v = x v
    · rw [ite_eq_left_iff.mpr (fun h' => absurd hagree h'), gateCZ_coe, czMatrix_apply]
      have hne : (y q₁, y q₂) ≠ (x q₁, x q₂) := by
        intro heq
        apply hx
        funext v
        by_cases hv1 : v = q₁
        · subst hv1; exact (Prod.mk.inj heq).1.symm
        · by_cases hv2 : v = q₂
          · subst hv2; exact (Prod.mk.inj heq).2.symm
          · exact (hagree v hv1 hv2).symm
      simp [hne]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hagree), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Disjoint state-equality conjunction (`main.tex:624`)**: for distinct qubits `q₁ ≠ q₂` and
nonzero states `ψ, φ ∈ ℂ²`, `(q₁ =_q ψ) ∧ (q₂ =_q φ) = ((q₁, q₂) =_q ψ ⊗ φ)`. -/
theorem stateEq1_inf_stateEq1_eq_stateEq2 [Finite V] [DecidableEq V] {q₁ q₂ : V} (h : q₁ ≠ q₂)
    {ψ φ : EuclideanSpace ℂ Bool} (hψ : ψ ≠ 0) :
    stateEq1 q₁ ψ ⊓ stateEq1 q₂ φ = stateEq2 q₁ q₂ h (prodState ψ φ) := by
  let _ : Fintype V := Fintype.ofFinite V
  apply le_antisymm
  · intro Ψ ⟨h1, h2⟩
    have h1' : Ψ ∈ stateEq (singleEmb q₁) (unit1State ψ) := h1
    have h2' : Ψ ∈ stateEq (singleEmb q₂) (unit1State φ) := h2
    rw [mem_stateEq_iff] at h1' h2'
    obtain ⟨χ₁, hχ₁⟩ := h1'
    obtain ⟨χ₂, hχ₂⟩ := h2'
    have hexψ : ∃ b₁ : Bool, ψ.ofLp b₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hψ (by ext b; exact hall b)
    obtain ⟨b₁, hb₁⟩ := hexψ
    change Ψ ∈ stateEq (pair2Emb q₁ q₂ h) (unit2State (prodState ψ φ))
    rw [mem_stateEq_iff]
    refine ⟨WithLp.toLp 2 fun r =>
      (ψ.ofLp b₁)⁻¹ * χ₂.ofLp (fun v =>
        if hv : v.1 = q₁ then b₁
        else r ⟨v.1, by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hv (by simpa [pair2Emb_zero] using hi.symm)
          · exact v.2 ⟨(), by simpa [pair2Emb_one, singleEmb_apply] using hi⟩⟩), ?_⟩
    ext x
    rw [embedProd_apply]
    simp only [unit2State_apply, Function.comp_apply, pair2Emb_zero, pair2Emb_one, prodState_apply]
    let x' : V → Bool := Function.update x q₁ b₁
    have hx1 := congrArg (fun v => v.ofLp x) hχ₁
    have hx'1 := congrArg (fun v => v.ofLp x') hχ₁
    have hx'2 := congrArg (fun v => v.ofLp x') hχ₂
    rw [embedProd_apply] at hx1 hx'1 hx'2
    simp only [unit1State_apply, Function.comp_apply, singleEmb_apply] at hx1 hx'1 hx'2
    have hcomp1 : (fun v : {v : V // ¬∃ i : Unit, singleEmb q₁ i = v} => x' v.1) =
        (fun v : {v : V // ¬∃ i : Unit, singleEmb q₁ i = v} => x v.1) := by
      funext ⟨v, hv⟩
      have hvq : v ≠ q₁ := fun h0 => hv ⟨(), by simp [singleEmb_apply, h0]⟩
      simp [x', hvq]
    have hcomp2 : (fun v : {v : V // ¬∃ i : Unit, singleEmb q₂ i = v} => x' v.1) =
        (fun v : {v : V // ¬∃ i : Unit, singleEmb q₂ i = v} =>
          if v.1 = q₁ then b₁ else x v.1) := by
      funext ⟨v, _⟩
      by_cases hv : v = q₁
      · subst hv; simp [x']
      · simp [x', hv]
    have hq2' : x' q₂ = x q₂ := Function.update_of_ne h.symm b₁ x
    rw [hcomp1] at hx'1
    rw [hcomp2, hq2'] at hx'2
    have hxq1 : x' q₁ = b₁ := Function.update_self q₁ b₁ x
    rw [hxq1] at hx'1
    have hχ₁_eq : χ₁.ofLp (fun v => x v.1) =
        (ψ.ofLp b₁)⁻¹ * (φ.ofLp (x q₂) *
          χ₂.ofLp (fun v => if v.1 = q₁ then b₁ else x v.1)) := by
      calc χ₁.ofLp (fun v => x v.1)
          = (ψ.ofLp b₁)⁻¹ * (ψ.ofLp b₁ * χ₁.ofLp (fun v => x v.1)) := by
              rw [inv_mul_cancel_left₀ hb₁]
        _ = (ψ.ofLp b₁)⁻¹ * Ψ.ofLp x' := by rw [← hx'1]
        _ = (ψ.ofLp b₁)⁻¹ * (φ.ofLp (x q₂) *
              χ₂.ofLp (fun v => if v.1 = q₁ then b₁ else x v.1)) := by rw [hx'2]
    rw [hx1, hχ₁_eq]
    have hif : (fun v : {v : V // ¬∃ i : Unit, singleEmb q₂ i = v} =>
        if hv : v.1 = q₁ then b₁ else x v.1) =
        (fun v : {v : V // ¬∃ i : Unit, singleEmb q₂ i = v} =>
        if v.1 = q₁ then b₁ else x v.1) := rfl
    change ψ.ofLp (x q₁) * ((ψ.ofLp b₁)⁻¹ * (φ.ofLp (x q₂) *
        χ₂.ofLp (fun v => if v.1 = q₁ then b₁ else x v.1))) =
      ψ.ofLp (x q₁) * φ.ofLp (x q₂) * ((ψ.ofLp b₁)⁻¹ *
        χ₂.ofLp (fun v => if v.1 = q₁ then b₁ else x v.1))
    ring
  · intro Ψ hΨ
    have hΨ' : Ψ ∈ stateEq (pair2Emb q₁ q₂ h) (unit2State (prodState ψ φ)) := hΨ
    rw [mem_stateEq_iff] at hΨ'
    obtain ⟨χ, rfl⟩ := hΨ'
    refine ⟨?_, ?_⟩
    · change _ ∈ stateEq (singleEmb q₁) (unit1State ψ)
      rw [mem_stateEq_iff]
      refine ⟨WithLp.toLp 2 fun r =>
        φ.ofLp (r ⟨q₂, fun ⟨_, h0⟩ => h (by simpa [singleEmb_apply] using h0)⟩) *
          χ.ofLp (fun v => r ⟨v.1, fun ⟨_, h0⟩ => v.2 ⟨0, by
            simpa [pair2Emb_zero, singleEmb_apply] using h0⟩⟩), ?_⟩
      ext x
      rw [embedProd_apply, embedProd_apply]
      simp only [unit2State_apply, unit1State_apply, Function.comp_apply, pair2Emb_zero,
        pair2Emb_one, singleEmb_apply, prodState_apply]
      ring
    · change _ ∈ stateEq (singleEmb q₂) (unit1State φ)
      rw [mem_stateEq_iff]
      refine ⟨WithLp.toLp 2 fun r =>
        ψ.ofLp (r ⟨q₁, fun ⟨_, h0⟩ => h (by simpa [singleEmb_apply] using h0.symm)⟩) *
          χ.ofLp (fun v => r ⟨v.1, fun ⟨_, h0⟩ => v.2 ⟨1, by
            simpa [pair2Emb_one, singleEmb_apply] using h0⟩⟩), ?_⟩
      ext x
      rw [embedProd_apply, embedProd_apply]
      simp only [unit2State_apply, unit1State_apply, Function.comp_apply, pair2Emb_zero,
        pair2Emb_one, singleEmb_apply, prodState_apply]
      ring

end OneTwoQubit

/-! ### Section 3.1: Primitive Quantum Operations (`init`, `meas`, `ctrl1On`) -/

section SubstGhost

variable {V : Type*} [DecidableEq V]

/-- Register embedding replacing measured qubit `q` with fresh entangled ghost `Sum.inr ()`
(`e_x ⊗ ℋ[V \ q]`, `main.tex:523, 801`). -/
def substGhostEmb (q : V) : V ↪ V ⊕ Unit where
  toFun v := if v = q then Sum.inr () else Sum.inl v
  inj' := by
    intro u v h
    by_cases hu : u = q <;> by_cases hv : v = q
    · exact hu.trans hv.symm
    · simp only [hu, hv, ↓reduceIte] at h
      exact absurd h Sum.inr_ne_inl
    · simp only [hu, hv, ↓reduceIte] at h
      exact absurd h Sum.inl_ne_inr
    · simp only [hu, hv, ↓reduceIte] at h
      exact Sum.inl.inj h

@[simp] theorem substGhostEmb_self (q : V) : substGhostEmb q q = Sum.inr () := by
  change (if q = q then Sum.inr () else Sum.inl q) = Sum.inr ()
  simp

theorem substGhostEmb_of_ne {q v : V} (hv : v ≠ q) : substGhostEmb q v = Sum.inl v := by
  change (if v = q then Sum.inr () else Sum.inl v) = Sum.inl v
  simp [hv]

end SubstGhost

section Primitives

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Initialization isometry (`cmd-Init`, `main.tex:506-515, 794-796`)**: allocates a fresh qubit
`Sum.inr ()` initialized to computational basis state `|b⟩` while leaving existing qubits `V`
unchanged. -/
noncomputable def initIso (b : Bool) : QState V →ₗᵢ[ℂ] QState (V ⊕ Unit) where
  toLinearMap :=
    { toFun := fun Ψ => addGhost Ψ (unit1State (ket b))
      map_add' := fun Ψ Φ => by
        ext z
        simp only [WithLp.ofLp_add, Pi.add_apply, addGhost_apply]
        ring
      map_smul' := fun c Ψ => by
        ext z
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, addGhost_apply, RingHom.id_apply]
        ring }
  norm_map' := fun Ψ => by
    change ‖addGhost Ψ (unit1State (ket b))‖ = ‖Ψ‖
    rw [norm_addGhost, norm_unit1State, norm_ket, mul_one]

theorem initIso_apply (b : Bool) (Ψ : QState V) (z : V ⊕ Unit → Bool) :
    (initIso b Ψ).ofLp z = Ψ.ofLp (z ∘ Sum.inl) * (if z (Sum.inr ()) = b then 1 else 0) := by
  change (addGhost Ψ (unit1State (ket b))).ofLp z = _
  rw [addGhost_apply, unit1State_apply, ket_apply]
  rfl

/-- **Strongest Postcondition of Initialization (`cmd-Init`, `main.tex:506-508, 794-796`)**:
`init b` maps precondition subspace `P` onto `(V ∈_q P) ∧ (q_new =_q |b⟩)`. -/
theorem initIso_strongestPost (b : Bool) (P : QProp V) :
    P.map (initIso b).toLinearMap =
      memSubspace Function.Embedding.inl P ⊓ stateEq1 (Sum.inr ()) (ket b) := by
  apply le_antisymm
  · rintro _ ⟨Ψ, hΨ, rfl⟩
    refine ⟨?_, ?_⟩
    · change initIso b Ψ ∈ memSubspace Function.Embedding.inl P
      rw [mem_memSubspace_iff]
      intro r
      have hslice : regSlice (Function.Embedding.inl : V ↪ V ⊕ Unit) r (initIso b Ψ) =
          (if r ⟨Sum.inr (), by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h⟩ = b
            then (1 : ℂ) else 0) • Ψ := by
        ext x
        rw [regSlice_apply, initIso_apply]
        have hinl : (splitRegEquiv (Function.Embedding.inl : V ↪ V ⊕ Unit)).symm (x, r) ∘
            Sum.inl = x := by
          funext v
          exact splitRegEquiv_symm_apply_wire Function.Embedding.inl x r v
        have hinr : (splitRegEquiv (Function.Embedding.inl : V ↪ V ⊕ Unit)).symm (x, r)
            (Sum.inr ()) = r ⟨Sum.inr (), by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h⟩ :=
          splitRegEquiv_symm_apply_of_not Function.Embedding.inl x r (Sum.inr ())
            (by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h)
        rw [hinl, hinr, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [hslice]
      exact P.smul_mem _ hΨ
    · change initIso b Ψ ∈ stateEq (singleEmb (Sum.inr ())) (unit1State (ket b))
      rw [mem_stateEq_iff]
      refine ⟨WithLp.toLp 2 fun r =>
        Ψ.ofLp (fun v => r ⟨Sum.inl v, by
          rintro ⟨_, h⟩
          simp only [singleEmb_apply] at h
          exact Sum.inr_ne_inl h⟩), ?_⟩
      ext z
      rw [initIso_apply, embedProd_apply]
      simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, ket_apply]
      exact mul_comm _ _
  · intro Φ ⟨hP, hq⟩
    have hq' : Φ ∈ stateEq (singleEmb (Sum.inr ())) (unit1State (ket b)) := hq
    rw [mem_stateEq_iff] at hq'
    obtain ⟨χ, hχ⟩ := hq'
    let r₀ : {v : V ⊕ Unit // ¬∃ i : V, Function.Embedding.inl i = v} → Bool := fun _ => b
    refine ⟨regSlice Function.Embedding.inl r₀ Φ, (mem_memSubspace_iff _ _ _).mp hP r₀, ?_⟩
    ext z
    change (initIso b (regSlice Function.Embedding.inl r₀ Φ)).ofLp z = Φ.ofLp z
    rw [initIso_apply, regSlice_apply, hχ, embedProd_apply, embedProd_apply]
    simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, ket_apply]
    have hr₀ : ((splitRegEquiv (Function.Embedding.inl : V ↪ V ⊕ Unit)).symm (z ∘ Sum.inl, r₀))
        (Sum.inr ()) = b :=
      splitRegEquiv_symm_apply_of_not Function.Embedding.inl (z ∘ Sum.inl) r₀ (Sum.inr ())
        (by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h)
    rw [hr₀, ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul]
    by_cases hz : z (Sum.inr ()) = b
    · simp only [hz, ↓reduceIte, one_mul, mul_one]
      refine congrArg χ.ofLp (funext fun ⟨v, hv⟩ => ?_)
      cases v with
      | inl w =>
        exact splitRegEquiv_symm_apply_wire Function.Embedding.inl (z ∘ Sum.inl) r₀ w
      | inr u =>
        cases u
        exact absurd ⟨(), by simp [singleEmb_apply]⟩ hv
    · simp [hz]

/-- Small-footprint specification of `init b`: postcondition `q =_q |b⟩` holds from `⊤`
(`main.tex:506-508`). -/
theorem initIso_mem_stateEq1 (b : Bool) (Ψ : QState V) :
    initIso b Ψ ∈ stateEq1 (Sum.inr ()) (ket b) :=
  ((initIso_strongestPost b ⊤).le ⟨Ψ, Submodule.mem_top, rfl⟩).2

/-- **Purified measurement isometry (`cmd-Meas`, `main.tex:520-526, 799-801`)**: transfers the
quantum state of measured qubit `q` into a fresh entangled ghost `e_x = Sum.inr ()` and resets
`q` (`Sum.inl q`) to the classical state `|0⟩`. -/
noncomputable def measPurify (q : V) : QState V →ₗᵢ[ℂ] QState (V ⊕ Unit) where
  toLinearMap :=
    { toFun := fun Ψ => embedProd (substGhostEmb q) Ψ (ket (fun _ => false))
      map_add' := fun Ψ Φ => by
        ext z
        simp only [WithLp.ofLp_add, Pi.add_apply, embedProd_apply]
        ring
      map_smul' := fun c Ψ => by
        ext z
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, embedProd_apply, RingHom.id_apply]
        ring }
  norm_map' := fun Ψ => by
    change ‖embedProd (substGhostEmb q) Ψ (ket (fun _ => false))‖ = ‖Ψ‖
    rw [norm_embedProd, norm_ket, mul_one]

theorem measPurify_apply (q : V) (Ψ : QState V) (z : V ⊕ Unit → Bool) :
    (measPurify q Ψ).ofLp z =
      if z (Sum.inl q) = false then Ψ.ofLp (z ∘ substGhostEmb q) else 0 := by
  change (embedProd (substGhostEmb q) Ψ (ket (fun _ => false))).ofLp z = _
  rw [embedProd_apply, ket_apply]
  have hiff : ((fun v : {v : V ⊕ Unit // ¬∃ i, substGhostEmb q i = v} => z v.1) =
      fun _ => false) ↔ z (Sum.inl q) = false := by
    constructor
    · intro h
      have hnv : ¬∃ i, substGhostEmb q i = Sum.inl q := by
        rintro ⟨i, hi⟩
        by_cases hiq : i = q
        · subst hiq; rw [substGhostEmb_self] at hi; exact Sum.inr_ne_inl hi
        · rw [substGhostEmb_of_ne hiq] at hi; exact hiq (Sum.inl.inj hi)
      exact congrFun h ⟨Sum.inl q, hnv⟩
    · intro h
      funext ⟨v, hv⟩
      cases v with
      | inr u =>
        cases u
        exact absurd ⟨q, substGhostEmb_self q⟩ hv
      | inl w =>
        by_cases hwq : w = q
        · subst hwq; exact h
        · exact absurd ⟨w, substGhostEmb_of_ne hwq⟩ hv
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

/-- **Strongest Postcondition of Measurement (`cmd-Meas`, `main.tex:522-523, 799-801`)**:
`meas q` maps precondition subspace `P` onto `((e_x ⊗ ℋ[V \ q]) ∈_q P) ∧ (q =_q |0⟩)`. -/
theorem measPurify_strongestPost (q : V) (P : QProp V) :
    P.map (measPurify q).toLinearMap =
      memSubspace (substGhostEmb q) P ⊓ stateEq1 (Sum.inl q) ket0 := by
  apply le_antisymm
  · rintro _ ⟨Ψ, hΨ, rfl⟩
    refine ⟨?_, ?_⟩
    · change measPurify q Ψ ∈ memSubspace (substGhostEmb q) P
      rw [mem_memSubspace_iff]
      intro r
      change regSlice (substGhostEmb q) r
        (embedProd (substGhostEmb q) Ψ (ket (fun _ => false))) ∈ P
      rw [regSlice_embedProd]
      exact P.smul_mem _ hΨ
    · change measPurify q Ψ ∈ stateEq (singleEmb (Sum.inl q)) (unit1State ket0)
      rw [mem_stateEq_iff]
      refine ⟨WithLp.toLp 2 fun r =>
        Ψ.ofLp (fun v => r ⟨substGhostEmb q v, by
          rintro ⟨_, h⟩
          simp only [singleEmb_apply] at h
          by_cases hv : v = q
          · subst hv; rw [substGhostEmb_self] at h; exact Sum.inl_ne_inr h
          · rw [substGhostEmb_of_ne hv] at h; exact hv (Sum.inl.inj h).symm⟩), ?_⟩
      ext z
      rw [measPurify_apply, embedProd_apply]
      simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, ket0_apply]
      split_ifs
      · simp; rfl
      · simp
  · intro Φ ⟨hP, hq⟩
    let r₀ : {v : V ⊕ Unit // ¬∃ i, substGhostEmb q i = v} → Bool := fun _ => false
    refine ⟨regSlice (substGhostEmb q) r₀ Φ, (mem_memSubspace_iff _ _ _).mp hP r₀, ?_⟩
    have hq' : Φ ∈ stateEq (singleEmb (Sum.inl q)) (unit1State ket0) := hq
    rw [mem_stateEq_iff] at hq'
    obtain ⟨χ, hχ⟩ := hq'
    ext z
    change (measPurify q (regSlice (substGhostEmb q) r₀ Φ)).ofLp z = Φ.ofLp z
    rw [measPurify_apply, regSlice_apply, hχ, embedProd_apply, embedProd_apply]
    simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, ket0_apply]
    by_cases hz : z (Sum.inl q) = false
    · simp only [hz, ↓reduceIte, one_mul]
      have hnv : ¬∃ i, substGhostEmb q i = Sum.inl q := by
        rintro ⟨i, hi⟩
        by_cases hiq : i = q
        · subst hiq; rw [substGhostEmb_self] at hi; exact Sum.inr_ne_inl hi
        · rw [substGhostEmb_of_ne hiq] at hi; exact hiq (Sum.inl.inj hi)
      have hsymm_q : (splitRegEquiv (substGhostEmb q)).symm (z ∘ substGhostEmb q, r₀)
          (Sum.inl q) = false :=
        splitRegEquiv_symm_apply_of_not (substGhostEmb q) (z ∘ substGhostEmb q) r₀
          (Sum.inl q) hnv
      rw [hsymm_q, ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul]
      refine congrArg χ.ofLp (funext fun ⟨v, hv⟩ => ?_)
      cases v with
      | inr u =>
        cases u
        simpa [substGhostEmb_self] using
          splitRegEquiv_symm_apply_wire (substGhostEmb q) (z ∘ substGhostEmb q) r₀ q
      | inl w =>
        have hwq : w ≠ q := fun h => hv ⟨(), by simp [singleEmb_apply, h]⟩
        simpa [substGhostEmb_of_ne hwq] using
          splitRegEquiv_symm_apply_wire (substGhostEmb q) (z ∘ substGhostEmb q) r₀ w
    · simp [hz]

/-- Measured qubit `q` satisfies Unruh's `class(q)` predicate after `measPurify q`
(`main.tex:523`). -/
theorem measPurify_isClassical (q : V) (Ψ : QState V) :
    IsClassicalOn (singleEmb (Sum.inl q)) (measPurify q Ψ) :=
  isClassicalOn_of_mem_stateEq1_ket
    ((measPurify_strongestPost q ⊤).le ⟨Ψ, Submodule.mem_top, rfl⟩).2

/-- Exact QHTT `meas` postcondition (`main.tex:522-523`): if `(q ⊗ ℋ[V \ q]) =_q ψ`, then
`class(q) ∧ (e_x ⊗ ℋ[V \ q]) =_q ψ`. -/
theorem measPurify_spec_state (q : V) {ψ Ψ : QState V} (h : Ψ ∈ stateSpan {ψ}) :
    IsClassicalOn (singleEmb (Sum.inl q)) (measPurify q Ψ) ∧
      measPurify q Ψ ∈ stateEq (substGhostEmb q) ψ := by
  refine ⟨measPurify_isClassical q Ψ, ?_⟩
  rw [stateEq_eq_memSubspace]
  exact ((measPurify_strongestPost q (stateSpan {ψ})).le ⟨Ψ, h, rfl⟩).1

/-- Two-qubit controlled gate applying `U₀` when control is `false` and `U₁` when control is
`true`. -/
noncomputable def ctrl1Gate (U₀ U₁ : unitaryGroup Bool ℂ) : unitaryGroup (Bool × Bool) ℂ :=
  ⟨Matrix.of fun p q =>
    if p.1 = q.1 then
      (if p.1 then (U₁ : Matrix Bool Bool ℂ) else (U₀ : Matrix Bool Bool ℂ)) p.2 q.2
    else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have h0 : (U₀ : Matrix Bool Bool ℂ) * star (U₀ : Matrix Bool Bool ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U₀.2
    have h1 : (U₁ : Matrix Bool Bool ℂ) * star (U₁ : Matrix Bool Bool ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U₁.2
    ext ⟨a, b⟩ ⟨a', b'⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases a <;> cases a'
    · have h0' := congrFun (congrFun h0 b) b'
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool] at h0'
      simpa [Matrix.star_apply] using h0'
    · simp
    · simp
    · have h1' := congrFun (congrFun h1 b) b'
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool] at h1'
      simpa [Matrix.star_apply] using h1'⟩

theorem ctrl1Gate_apply (U₀ U₁ : unitaryGroup Bool ℂ) (p q : Bool × Bool) :
    (ctrl1Gate U₀ U₁ : Matrix (Bool × Bool) (Bool × Bool) ℂ) p q =
      if p.1 = q.1 then
        (if p.1 then (U₁ : Matrix Bool Bool ℂ) else (U₀ : Matrix Bool Bool ℂ)) p.2 q.2
      else 0 := by
  rfl

/-- **Classically / ghost-controlled single-qubit unitary (`main.tex:650-652, 666`)**: applies
`U₀` to target qubit `t` when control qubit `c` is `false`, and `U₁` when `c` is `true`. -/
noncomputable def ctrl1On (c t : V) (h : c ≠ t) (U₀ U₁ : unitaryGroup Bool ℂ) :
    unitaryGroup (V → Bool) ℂ :=
  place2 c t h (ctrl1Gate U₀ U₁)

theorem unitaryEquiv_ctrl1On_apply (c t : V) (h : c ≠ t) (U₀ U₁ : unitaryGroup Bool ℂ)
    (Ψ : QState V) (y : V → Bool) :
    (unitaryEquiv (ctrl1On c t h U₀ U₁) Ψ).ofLp y =
      (if y c then (U₁ : Matrix Bool Bool ℂ) else (U₀ : Matrix Bool Bool ℂ)) (y t) false *
          Ψ.ofLp (Function.update y t false) +
        (if y c then (U₁ : Matrix Bool Bool ℂ) else (U₀ : Matrix Bool Bool ℂ)) (y t) true *
          Ψ.ofLp (Function.update y t true) := by
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ctrl1On]
  have hsum :
      (∑ x : V → Bool, (place2 c t h (ctrl1Gate U₀ U₁) : Matrix _ _ ℂ) y x * Ψ.ofLp x) =
        ∑ x ∈ ({Function.update y t false, Function.update y t true} : Finset (V → Bool)),
          (place2 c t h (ctrl1Gate U₀ U₁) : Matrix _ _ ℂ) y x * Ψ.ofLp x := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    rw [place2_apply, ctrl1Gate_apply]
    by_cases hagree : ∀ v, v ≠ c → v ≠ t → y v = x v
    · rw [ite_eq_left_iff.mpr (fun h' => absurd hagree h')]
      have hne_c : y c ≠ x c := by
        intro hc
        apply hx
        have hupd : x = Function.update y t (x t) := by
          funext v
          by_cases hvt : v = t
          · subst hvt; simp
          · simp only [Function.update_of_ne hvt]
            by_cases hvc : v = c
            · subst hvc; exact hc.symm
            · exact (hagree v hvc hvt).symm
        cases hxt : x t
        · rw [hxt] at hupd; simp [hupd]
        · rw [hxt] at hupd; simp [hupd]
      simp [hne_c]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hagree), zero_mul]
  rw [hsum]
  have hne_upd : Function.update y t false ≠ Function.update y t true := by
    intro heq
    have := congrFun heq t
    simp at this
  rw [Finset.sum_pair hne_upd, place2_apply, place2_apply, ctrl1Gate_apply, ctrl1Gate_apply]
  have hf : ∀ v, v ≠ c → v ≠ t → y v = Function.update y t false v := fun v _ hvt => by simp [hvt]
  have ht : ∀ v, v ≠ c → v ≠ t → y v = Function.update y t true v := fun v _ hvt => by simp [hvt]
  rw [ite_eq_left_iff.mpr (fun h' => absurd hf h'), ite_eq_left_iff.mpr (fun h' => absurd ht h')]
  simp [Function.update_of_ne h]

/-- **Deferred Measurement Equivalence (`main.tex:650-652, 678`)**:
measuring qubit `q` into entangled ghost `e_x = Sum.inr ()` followed by the ghost-controlled gate
`ctrl1On e_x (inl t) U₀ U₁` produces:
1. the exact same Born outcome probability for every bit `b : Bool` as measuring `q` directly;
2. on every branch `e_x = b`, the exact same unnormalized conditional state on `V \ {q}` as
   conditioning `Ψ` on `q = b` and then applying the classical branch gate `if b then U₁ else U₀`
   to target qubit `t`. -/
theorem deferred_measurement_equiv (q t : V) (hqt : q ≠ t) (U₀ U₁ : unitaryGroup Bool ℂ)
    (Ψ : QState V) (b : Bool) :
    let hct : (Sum.inr () : V ⊕ Unit) ≠ Sum.inl t := Sum.inr_ne_inl
    let Φ : QState (V ⊕ Unit) :=
      unitaryEquiv (ctrl1On (Sum.inr ()) (Sum.inl t) hct U₀ U₁) (measPurify q Ψ)
    let tRest : {v : V // v ≠ q} := ⟨t, hqt.symm⟩
    let branchState (r : {v : V // v ≠ q} → Bool) : V → Bool :=
      fun v => if hv : v = q then b else r ⟨v, hv⟩
    let postPurified : QState {v : V // v ≠ q} :=
      WithLp.toLp 2 fun r => Φ.ofLp (Sum.elim (fun v => if hv : v = q then false else r ⟨v, hv⟩)
        (fun _ => b))
    let condOrig : QState {v : V // v ≠ q} :=
      WithLp.toLp 2 fun r => Ψ.ofLp (branchState r)
    postPurified = unitaryEquiv (place1 tRest (if b then U₁ else U₀)) condOrig ∧
      ‖postPurified‖ ^ 2 = ‖condOrig‖ ^ 2 := by
  intro hct Φ tRest branchState postPurified condOrig
  have heq : postPurified = unitaryEquiv (place1 tRest (if b then U₁ else U₀)) condOrig := by
    ext r
    change Φ.ofLp (Sum.elim (fun v => if hv : v = q then false else r ⟨v, hv⟩) (fun _ => b)) = _
    rw [unitaryEquiv_ctrl1On_apply, unitaryEquiv_place1_apply]
    simp only [Sum.elim_inr, Sum.elim_inl, hqt.symm, ↓reduceDIte]
    have hupd (bit : Bool) :
        (measPurify q Ψ).ofLp
          (Function.update (Sum.elim (fun v => if hv : v = q then false else r ⟨v, hv⟩)
            (fun _ => b)) (Sum.inl t) bit) =
          Ψ.ofLp (branchState (Function.update r tRest bit)) := by
      rw [measPurify_apply]
      have hq_false : Function.update
          (Sum.elim (fun v => if hv : v = q then false else r ⟨v, hv⟩) (fun _ : Unit => b))
          (Sum.inl t) bit (Sum.inl q) = false := by
        rw [Function.update_of_ne (fun h => hqt (Sum.inl.inj h))]
        simp
      rw [ite_eq_left_iff.mpr (fun h => absurd hq_false h)]
      refine congrArg Ψ.ofLp (funext fun v => ?_)
      by_cases hvq : v = q
      · subst hvq
        simp only [Function.comp_apply, substGhostEmb_self, branchState, ↓reduceDIte]
        rw [Function.update_of_ne hct]
        rfl
      · simp only [Function.comp_apply, substGhostEmb_of_ne hvq, branchState, hvq, ↓reduceDIte]
        by_cases hvt : v = t
        · subst hvt
          simp [tRest]
        · have hne_inl : (Sum.inl v : V ⊕ Unit) ≠ Sum.inl t := fun h => hvt (Sum.inl.inj h)
          have hne_sub : (⟨v, hvq⟩ : {v : V // v ≠ q}) ≠ tRest :=
            fun h => hvt (congrArg Subtype.val h)
          simp [hne_inl, hne_sub, hvq]
    rw [hupd false, hupd true]
    cases b <;> rfl
  refine ⟨heq, ?_⟩
  rw [heq, LinearIsometryEquiv.norm_map]

end Primitives

/-! ### Section 3.1–3.2: The Quantum Hoare Monad `QST` -/

/-- **Quantum Hoare Type `QST` (`main.tex:313, 502-540`)**: a norm-preserving quantum computation
transforming register space `V` to `V'` and returning classical/handle value `α`, statically
certified to map states in precondition subspace `P` into postcondition subspace `Q val`. -/
@[ext]
structure QST (V V' : Type*) [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (α : Type*) (P : QProp V) (Q : α → QProp V') where
  /-- Returned classical value or qubit reference(s). -/
  val : α
  /-- Underlying norm-preserving quantum evolution (linear isometry). -/
  eval : QState V →ₗᵢ[ℂ] QState V'
  /-- Verified Hoare specification: every input state in `P` evolves into `Q val`. -/
  spec : ∀ Ψ, Ψ ∈ P → eval Ψ ∈ Q val

namespace QST

variable {V V' V'' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  [Fintype V''] [DecidableEq V'']

/-- Monadic return (`comp-Return`, `main.tex:781`). -/
noncomputable def ret {α : Type*} {P : QProp V} {Q : α → QProp V}
    (a : α) (h : P ≤ Q a) : QST V V α P Q where
  val := a
  eval := LinearIsometry.id
  spec _ hΨ := h hΨ

/-- Monadic sequential bind (`comp-HoareE`, `main.tex:785`). -/
noncomputable def bind {α β : Type*} {P : QProp V} {M : α → QProp V'} {Q : β → QProp V''}
    (c : QST V V' α P M) (k : (a : α) → QST V' V'' β (M a) Q) : QST V V'' β P Q where
  val := (k c.val).val
  eval := (k c.val).eval.comp c.eval
  spec Ψ hΨ := (k c.val).spec (c.eval Ψ) (c.spec Ψ hΨ)

/-- Rule of consequence (`comp-Consq`, `main.tex:781`). -/
noncomputable def conseq {α : Type*} {P P' : QProp V} {Q Q' : α → QProp V'}
    (hP : P' ≤ P) (c : QST V V' α P Q) (hQ : ∀ a, Q a ≤ Q' a) : QST V V' α P' Q' where
  val := c.val
  eval := c.eval
  spec Ψ hΨ := hQ c.val (c.spec Ψ (hP hΨ))

/-- Classical conditional `if b then c₁ else c₂` (`main.tex:561`). -/
noncomputable def ite {α : Type*} {P : QProp V} {Q : Bool → α → QProp V'}
    (b : Bool) (c₁ : QST V V' α P (Q true)) (c₂ : QST V V' α P (Q false)) :
    QST V V' α P (Q b) :=
  match b with
  | true => c₁
  | false => c₂

/-- Primitive qubit initialization command (`init b`, `main.tex:506-508`, `cmd-Init`). -/
noncomputable def init (b : Bool) (P : QProp V) :
    QST V (V ⊕ Unit) (V ⊕ Unit) P
      (fun _ => memSubspace Function.Embedding.inl P ⊓ stateEq1 (Sum.inr ()) (ket b)) where
  val := Sum.inr ()
  eval := initIso b
  spec Ψ hΨ := (initIso_strongestPost b P).le ⟨Ψ, hΨ, rfl⟩

/-- Primitive unitary application command (`apply U to X`, `main.tex:531-536`, `cmd-Unitary`). -/
noncomputable def apply {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι ↪ V)
    (U : unitaryGroup (ι → Bool) ℂ) (P : QProp V) :
    QST V V Unit P (fun _ => unitaryImage (placeOn X U) P) where
  val := ()
  eval := (unitaryEquiv (placeOn X U)).toLinearIsometry
  spec Ψ hΨ := (unitaryEquiv_mem_unitaryImage_iff (placeOn X U) P Ψ).mpr hΨ

/-- Single-qubit gate application command (`apply U to q`, `main.tex:805`). -/
noncomputable def apply1 (q : V) (U : unitaryGroup Bool ℂ) (P : QProp V) :
    QST V V Unit P (fun _ => unitaryImage (place1 q U) P) :=
  apply (singleEmb q) (unit1Gate U) P

/-- Two-qubit gate application command (`apply U to (q₁, q₂)`, `main.tex:531-536`). -/
noncomputable def apply2 (q₁ q₂ : V) (h : q₁ ≠ q₂) (U : unitaryGroup (Bool × Bool) ℂ)
    (P : QProp V) :
    QST V V Unit P (fun _ => unitaryImage (place2 q₁ q₂ h U) P) :=
  apply (pair2Emb q₁ q₂ h) (unit2Gate U) P

/-- Primitive measurement command (`meas q`, `main.tex:520-526`, `cmd-Meas`), returning the fresh
entangled ghost handle `e_x = Sum.inr ()` and establishing both `(e_x ⊗ ℋ[V \ q]) ∈_q P` and
`q =_q |0⟩` (hence `class(q)`). -/
noncomputable def meas (q : V) (P : QProp V) :
    QST V (V ⊕ Unit) (V ⊕ Unit) P
      (fun _ => memSubspace (substGhostEmb q) P ⊓ stateEq1 (Sum.inl q) ket0) where
  val := Sum.inr ()
  eval := measPurify q
  spec Ψ hΨ := (measPurify_strongestPost q P).le ⟨Ψ, hΨ, rfl⟩

/-- Ghost-controlled single-qubit gate (`ctrl1On c t h U₀ U₁`). -/
noncomputable def ctrl1 (c t : V) (h : c ≠ t) (U₀ U₁ : unitaryGroup Bool ℂ) (P : QProp V) :
    QST V V Unit P (fun _ => unitaryImage (ctrl1On c t h U₀ U₁) P) where
  val := ()
  eval := (unitaryEquiv (ctrl1On c t h U₀ U₁)).toLinearIsometry
  spec Ψ hΨ := (unitaryEquiv_mem_unitaryImage_iff (ctrl1On c t h U₀ U₁) P Ψ).mpr hΨ

/-- Semantics of `QST.ret`: identity isometry. -/
theorem ret_eval {α : Type*} {P : QProp V} {Q : α → QProp V} (a : α) (h : P ≤ Q a) :
    (QST.ret a h).eval = LinearIsometry.id := by rfl

/-- Returned value of `QST.ret`. -/
theorem ret_val {α : Type*} {P : QProp V} {Q : α → QProp V} (a : α) (h : P ≤ Q a) :
    (QST.ret a h).val = a := by rfl

/-- Semantics of `QST.bind`: composition of isometries. -/
theorem bind_eval {α β : Type*} {P : QProp V} {M : α → QProp V'} {Q : β → QProp V''}
    (c : QST V V' α P M) (k : (a : α) → QST V' V'' β (M a) Q) :
    (QST.bind c k).eval = (k c.val).eval.comp c.eval := by rfl

/-- Semantics of `QST.conseq`: unchanged isometry. -/
theorem conseq_eval {α : Type*} {P P' : QProp V} {Q Q' : α → QProp V'}
    (hP : P' ≤ P) (c : QST V V' α P Q) (hQ : ∀ a, Q a ≤ Q' a) :
    (QST.conseq hP c hQ).eval = c.eval := by rfl

/-- Returned value of `QST.conseq`: unchanged value. -/
theorem conseq_val {α : Type*} {P P' : QProp V} {Q Q' : α → QProp V'}
    (hP : P' ≤ P) (c : QST V V' α P Q) (hQ : ∀ a, Q a ≤ Q' a) :
    (QST.conseq hP c hQ).val = c.val := by rfl

/-- Semantics of `QST.ite true`. -/
theorem ite_true_eval {α : Type*} {P : QProp V} {Q : Bool → α → QProp V'}
    (c₁ : QST V V' α P (Q true)) (c₂ : QST V V' α P (Q false)) :
    (QST.ite true c₁ c₂).eval = c₁.eval := by rfl

/-- Semantics of `QST.ite false`. -/
theorem ite_false_eval {α : Type*} {P : QProp V} {Q : Bool → α → QProp V'}
    (c₁ : QST V V' α P (Q true)) (c₂ : QST V V' α P (Q false)) :
    (QST.ite false c₁ c₂).eval = c₂.eval := by rfl

/-- Returned handle of `QST.init b P` is the newly allocated wire `Sum.inr ()`. -/
theorem init_val (b : Bool) (P : QProp V) :
    (QST.init b P).val = Sum.inr () := by rfl

/-- Semantics of `QST.init b P` is `initIso b`. -/
theorem init_eval (b : Bool) (P : QProp V) :
    (QST.init b P).eval = initIso b := by rfl

/-- Semantics of `QST.apply1 q U P` is `unitaryEquiv (place1 q U)`. -/
theorem apply1_eval (q : V) (U : unitaryGroup Bool ℂ) (P : QProp V) :
    (QST.apply1 q U P).eval = (unitaryEquiv (place1 q U)).toLinearIsometry := by rfl

/-- Semantics of `QST.apply2 q₁ q₂ h U P` is `unitaryEquiv (place2 q₁ q₂ h U)`. -/
theorem apply2_eval (q₁ q₂ : V) (h : q₁ ≠ q₂) (U : unitaryGroup (Bool × Bool) ℂ) (P : QProp V) :
    (QST.apply2 q₁ q₂ h U P).eval = (unitaryEquiv (place2 q₁ q₂ h U)).toLinearIsometry := by rfl

/-- Left identity monad law for `QST` (`main.tex:303`). -/
theorem bind_ret_left {α β : Type*} {P : QProp V} {M : α → QProp V} {Q : β → QProp V'}
    (a : α) (h : P ≤ M a) (k : (x : α) → QST V V' β (M x) Q) :
    (QST.bind (QST.ret a h) k).eval = (k a).eval ∧
      (QST.bind (QST.ret a h) k).val = (k a).val := by
  exact ⟨rfl, rfl⟩

/-- Right identity monad law for `QST` (`main.tex:303`). -/
theorem bind_ret_right {α : Type*} {P : QProp V} {Q : α → QProp V'}
    (c : QST V V' α P Q) :
    QST.bind c (fun a => QST.ret a le_rfl) = c := by
  ext <;> rfl

/-- Associativity monad law for `QST` (`main.tex:303`). -/
theorem bind_assoc {V₃ : Type*} [Fintype V₃] [DecidableEq V₃] {α β γ : Type*}
    {P : QProp V} {M : α → QProp V'} {N : β → QProp V''} {Q : γ → QProp V₃}
    (c : QST V V' α P M) (k : (a : α) → QST V' V'' β (M a) N)
    (l : (b : β) → QST V'' V₃ γ (N b) Q) :
    QST.bind (QST.bind c k) l = QST.bind c (fun a => QST.bind (k a) l) := by
  ext <;> rfl

end QST

/-- Ghost-quantified Quantum Hoare Type `{Γ} QST (x : α) (requires P) (ensures Q)`
(`main.tex:549`): a single ghost-erased quantum evolution satisfying the specification for every
ghost assignment `δ : Δ`. -/
@[ext]
structure GhostQST (Δ : Type*) (V V' : Type*) [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] (α : Type*) (P : Δ → QProp V) (Q : Δ → α → QProp V') where
  /-- Ghost-erased returned value/handles. -/
  val : α
  /-- Ghost-erased norm-preserving quantum evolution (independent of `δ : Δ`). -/
  eval : QState V →ₗᵢ[ℂ] QState V'
  /-- Uniform Hoare specification over all ghost assignments `δ : Δ`. -/
  spec : ∀ δ Ψ, Ψ ∈ P δ → eval Ψ ∈ Q δ val

/-- Instantiating a `GhostQST` at a specific ghost value `δ : Δ`. -/
noncomputable def GhostQST.inst {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] {Δ : Type*} {α : Type*}
    {P : Δ → QProp V} {Q : Δ → α → QProp V'}
    (c : GhostQST Δ V V' α P Q) (δ : Δ) : QST V V' α (P δ) (Q δ) where
  val := c.val
  eval := c.eval
  spec Ψ hΨ := c.spec δ Ψ hΨ

/-! ### Section 3.2 & Appendices A–B: Formal QHTT Grammar, Statics, and Soundness -/

/-- QHTT type grammar (`app:grammar`, `main.tex:547-549, 749, 762`): programming types (`unit`,
`bit`, `qbit`, `prop`, `pi`, `pair`, `hoare`) and specification-only types (`vector`, `complex`,
`unitary`). -/
inductive QTyp : Type
  | unit
  | bit
  | qbit
  | prop
  | vector
  | complex
  | unitary
  | pi (dom cod : QTyp)
  | pair (fst snd : QTyp)
  | hoare (ret : QTyp)
  deriving DecidableEq

/-- Valid type formation judgment `Γ ⊢ A type` (`ty-Unit`..`ty-Hoare`, `main.tex:762`),
identifying the valid programming/Hoare types (excluding spec-only `vector` and `complex`,
`main.tex:549`). -/
inductive ValidType : QTyp → Prop
  | tyUnit : ValidType .unit
  | tyBit : ValidType .bit
  | tyQbit : ValidType .qbit
  | tyProp : ValidType .prop
  | tyUnitary : ValidType .unitary
  | tyPi {A B : QTyp} : ValidType A → ValidType B → ValidType (.pi A B)
  | tyPair {A B : QTyp} : ValidType A → ValidType B → ValidType (.pair A B)
  | tyHoare {A : QTyp} : ValidType A → ValidType (.hoare A)

/-- Table 1 primitive unitary gate names (`app:grammar`, `table:gates`, `main.tex:374-427, 753`). -/
inductive QGate1 : Type
  | I | X | Y | Z | H
  deriving DecidableEq

/-- Table 1 two-qubit unitary gate names (`table:gates`, `main.tex:406-423`). -/
inductive QGate2 : Type
  | CX | CZ
  deriving DecidableEq

/-- Semantic interpretation of a single-qubit gate name. -/
noncomputable def QGate1.denote : QGate1 → unitaryGroup Bool ℂ
  | .I => gateI
  | .X => gateX
  | .Y => gateY
  | .Z => gateZ
  | .H => gateH

/-- Denotation of `QGate1.I`. -/
@[simp] theorem QGate1.denote_I : QGate1.I.denote = gateI := by rfl

/-- Denotation of `QGate1.X`. -/
@[simp] theorem QGate1.denote_X : QGate1.X.denote = gateX := by rfl

/-- Denotation of `QGate1.Y`. -/
@[simp] theorem QGate1.denote_Y : QGate1.Y.denote = gateY := by rfl

/-- Denotation of `QGate1.Z`. -/
@[simp] theorem QGate1.denote_Z : QGate1.Z.denote = gateZ := by rfl

/-- Denotation of `QGate1.H`. -/
@[simp] theorem QGate1.denote_H : QGate1.H.denote = gateH := by rfl

/-- Semantic interpretation of a two-qubit gate name. -/
noncomputable def QGate2.denote : QGate2 → unitaryGroup (Bool × Bool) ℂ
  | .CX => gateCX
  | .CZ => gateCZ

/-- Denotation of `QGate2.CX`. -/
@[simp] theorem QGate2.denote_CX : QGate2.CX.denote = gateCX := by rfl

/-- Denotation of `QGate2.CZ`. -/
@[simp] theorem QGate2.denote_CZ : QGate2.CZ.denote = gateCZ := by rfl

/-- Canonical register extension equivalence `Fin n ⊕ Unit ≃ Fin (n + 1)` mapping existing qubits
to `Fin.castSucc` and the newly allocated qubit / ghost to `Fin.last n`. -/
def finSuccRegEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ => Fin.last n)
  invFun i := if h : i.val < n then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
  left_inv := by
    rintro (i | ⟨⟩)
    · simp [i.isLt]
    · simp
  right_inv := by
    intro i
    by_cases h : i.val < n
    · simp [h]
    · have hi : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
      simp [hi]

/-- `finSuccRegEquiv n` sends `Sum.inl i` to `i.castSucc`. -/
@[simp] theorem finSuccRegEquiv_inl (n : ℕ) (i : Fin n) :
    finSuccRegEquiv n (Sum.inl i) = i.castSucc := by rfl

/-- `finSuccRegEquiv n` sends `Sum.inr ()` to `Fin.last n`. -/
@[simp] theorem finSuccRegEquiv_inr (n : ℕ) :
    finSuccRegEquiv n (Sum.inr ()) = Fin.last n := by rfl

/-- Lifting a `QState (Fin n ⊕ Unit)` along `finSuccRegEquiv n` to `QState (Fin (n + 1))`. -/
noncomputable def reindexFinSucc (n : ℕ) : QState (Fin n ⊕ Unit) ≃ₗᵢ[ℂ] QState (Fin (n + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.arrowCongr (finSuccRegEquiv n) (Equiv.refl Bool))

/-- Amplitude evaluation of `reindexFinSucc n Ψ` on `x : Fin (n + 1) → Bool`. -/
theorem reindexFinSucc_apply (n : ℕ) (Ψ : QState (Fin n ⊕ Unit)) (x : Fin (n + 1) → Bool) :
    (reindexFinSucc n Ψ).ofLp x = Ψ.ofLp (x ∘ finSuccRegEquiv n) := by
  simp [reindexFinSucc, LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

/-- Lifting a `QProp (Fin n ⊕ Unit)` along `finSuccRegEquiv n` to `QProp (Fin (n + 1))`. -/
noncomputable def mapFinSuccProp (n : ℕ) (P : QProp (Fin n ⊕ Unit)) : QProp (Fin (n + 1)) :=
  P.map (reindexFinSucc n).toLinearMap

/-- Membership characterization for `mapFinSuccProp n P`. -/
theorem mem_mapFinSuccProp_iff (n : ℕ) (P : QProp (Fin n ⊕ Unit)) (Φ : QState (Fin (n + 1))) :
    Φ ∈ mapFinSuccProp n P ↔ ∃ Ψ ∈ P, reindexFinSucc n Ψ = Φ := Iff.rfl

/-- Deeply embedded QHTT computation syntax (`Comp` and `Cmd`, `main.tex:559-561, 592, 752-754`)
indexed by initial and final register sizes `n, m : ℕ` (over `Fin n` qubits). -/
inductive QComp : ℕ → ℕ → Type
  | ret {n : ℕ} : QComp n n
  | init {n : ℕ} (b : Bool) : QComp n (n + 1)
  | apply1 {n : ℕ} (g : QGate1) (q : Fin n) : QComp n n
  | apply2 {n : ℕ} (g : QGate2) (q₁ q₂ : Fin n) (h : q₁ ≠ q₂) : QComp n n
  | ctrl1 {n : ℕ} (c t : Fin n) (h : c ≠ t) (g₀ g₁ : QGate1) : QComp n n
  | meas {n : ℕ} (q : Fin n) : QComp n (n + 1)
  | ite {n m : ℕ} (b : Bool) (e₁ e₂ : QComp n m) : QComp n m
  | seq {n m k : ℕ} (e₁ : QComp n m) (e₂ : QComp m k) : QComp n k

/-- Denotational linear-isometric semantics of a QHTT computation on `Cslib.Quantum.Qubits`. -/
noncomputable def QComp.eval : {n m : ℕ} → QComp n m → (QState (Fin n) →ₗᵢ[ℂ] QState (Fin m))
  | _, _, .ret => LinearIsometry.id
  | n, _, .init b => (reindexFinSucc n).toLinearIsometry.comp (initIso b)
  | _, _, .apply1 g q => (unitaryEquiv (place1 q g.denote)).toLinearIsometry
  | _, _, .apply2 g q₁ q₂ h => (unitaryEquiv (place2 q₁ q₂ h g.denote)).toLinearIsometry
  | _, _, .ctrl1 c t h g₀ g₁ =>
      (unitaryEquiv (ctrl1On c t h g₀.denote g₁.denote)).toLinearIsometry
  | n, _, .meas q => (reindexFinSucc n).toLinearIsometry.comp (measPurify q)
  | _, _, .ite b e₁ e₂ => if b then QComp.eval e₁ else QComp.eval e₂
  | _, _, .seq e₁ e₂ => (QComp.eval e₂).comp (QComp.eval e₁)

/-- Inductive QHTT computation typing judgment `P ⊢ E : {Q}` (`app:rules`, `main.tex:779-807`),
covering `comp-Return`, `comp-Consq`, `comp-HoareE` (sequencing), `cmd-Init`, `cmd-Meas`,
`cmd-Unitary` (1-qubit, 2-qubit, and controlled), and classical `if-then-else`. -/
inductive QCompTyping : {n m : ℕ} → QProp (Fin n) → QComp n m → QProp (Fin m) → Prop
  | compReturn {n : ℕ} (P : QProp (Fin n)) :
      QCompTyping P .ret P
  | compConsq {n m : ℕ} {P P' : QProp (Fin n)} {Q Q' : QProp (Fin m)} {e : QComp n m} :
      P' ≤ P → QCompTyping P e Q → Q ≤ Q' → QCompTyping P' e Q'
  | compHoareE {n m k : ℕ} {P : QProp (Fin n)} {M : QProp (Fin m)} {Q : QProp (Fin k)}
      {e₁ : QComp n m} {e₂ : QComp m k} :
      QCompTyping P e₁ M → QCompTyping M e₂ Q → QCompTyping P (.seq e₁ e₂) Q
  | cmdInit {n : ℕ} (b : Bool) (P : QProp (Fin n)) :
      QCompTyping P (.init b)
        (mapFinSuccProp n (memSubspace Function.Embedding.inl P ⊓ stateEq1 (Sum.inr ()) (ket b)))
  | cmdUnitary1 {n : ℕ} (g : QGate1) (q : Fin n) (P : QProp (Fin n)) :
      QCompTyping P (.apply1 g q) (unitaryImage (place1 q g.denote) P)
  | cmdUnitary2 {n : ℕ} (g : QGate2) (q₁ q₂ : Fin n) (h : q₁ ≠ q₂) (P : QProp (Fin n)) :
      QCompTyping P (.apply2 g q₁ q₂ h) (unitaryImage (place2 q₁ q₂ h g.denote) P)
  | cmdCtrl1 {n : ℕ} (c t : Fin n) (h : c ≠ t) (g₀ g₁ : QGate1) (P : QProp (Fin n)) :
      QCompTyping P (.ctrl1 c t h g₀ g₁) (unitaryImage (ctrl1On c t h g₀.denote g₁.denote) P)
  | cmdMeas {n : ℕ} (q : Fin n) (P : QProp (Fin n)) :
      QCompTyping P (.meas q)
        (mapFinSuccProp n (memSubspace (substGhostEmb q) P ⊓ stateEq1 (Sum.inl q) ket0))
  | cmdIte {n m : ℕ} {P : QProp (Fin n)} {Q : QProp (Fin m)} {e₁ e₂ : QComp n m} (b : Bool) :
      (b = true → QCompTyping P e₁ Q) →
      (b = false → QCompTyping P e₂ Q) →
      QCompTyping P (.ite b e₁ e₂) Q

/-- **Type Soundness of QHTT (`main.tex:193, 724, 779-807`)**: every syntactically well-typed QHTT
computation `P ⊢ E : {Q}` is norm-preserving and maps every quantum state `Ψ ∈ P` into `Q`. -/
theorem qcomp_type_soundness {n m : ℕ} {P : QProp (Fin n)} {Q : QProp (Fin m)} {e : QComp n m}
    (ht : QCompTyping P e Q) :
    ∀ Ψ : QState (Fin n), Ψ ∈ P → e.eval Ψ ∈ Q ∧ ‖e.eval Ψ‖ = ‖Ψ‖ := by
  intro Ψ hΨ
  refine ⟨?_, e.eval.norm_map Ψ⟩
  induction ht with
  | compReturn _ =>
    simpa [QComp.eval] using hΨ
  | compConsq hP _ hQ ih =>
    exact hQ (ih Ψ (hP hΨ))
  | compHoareE _ _ ih₁ ih₂ =>
    simpa [QComp.eval] using ih₂ _ (ih₁ Ψ hΨ)
  | cmdInit b P =>
    simp only [QComp.eval, LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry]
    exact ⟨initIso b Ψ, (initIso_strongestPost b P).le ⟨Ψ, hΨ, rfl⟩, rfl⟩
  | cmdUnitary1 g q P =>
    simp only [QComp.eval]
    exact (unitaryEquiv_mem_unitaryImage_iff (place1 q g.denote) P Ψ).mpr hΨ
  | cmdUnitary2 g q₁ q₂ h P =>
    simp only [QComp.eval]
    exact (unitaryEquiv_mem_unitaryImage_iff (place2 q₁ q₂ h g.denote) P Ψ).mpr hΨ
  | cmdCtrl1 c t h g₀ g₁ P =>
    simp only [QComp.eval]
    exact (unitaryEquiv_mem_unitaryImage_iff (ctrl1On c t h g₀.denote g₁.denote) P Ψ).mpr hΨ
  | cmdMeas q P =>
    simp only [QComp.eval, LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry]
    exact ⟨measPurify q Ψ, (measPurify_strongestPost q P).le ⟨Ψ, hΨ, rfl⟩, rfl⟩
  | cmdIte b _ _ ih₁ ih₂ =>
    cases b
    · simpa [QComp.eval] using ih₂ rfl Ψ hΨ
    · simpa [QComp.eval] using ih₁ rfl Ψ hΨ

/-- Compiling any well-typed syntactic `QComp` into a certified `QST` computation. -/
noncomputable def QCompTyping.toQST {n m : ℕ} {P : QProp (Fin n)} {Q : QProp (Fin m)}
    {e : QComp n m} (ht : QCompTyping P e Q) : QST (Fin n) (Fin m) Unit P (fun _ => Q) where
  val := ()
  eval := e.eval
  spec Ψ hΨ := (qcomp_type_soundness ht Ψ hΨ).1

end Papers.arxiv_2012_02154
