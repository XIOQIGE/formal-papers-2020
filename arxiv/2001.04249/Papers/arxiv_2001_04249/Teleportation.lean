module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Haider, Syed Asad Raza Kazmi, "An
   extended quantum process algebra (eQPAlg) approach for distributed quantum systems",
   arXiv:2001.04249, https://arxiv.org/abs/2001.04249. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Teleportation
public import Papers.arxiv_2001_04249.Semantics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Analysis of Quantum Teleportation in eQPAlg

Formalizes Section 4 (Formal Analysis of Quantum Teleportation, `main.tex:420-532`) of Haider &
Kazmi, *An Extended Quantum Process Algebra (eQPAlg) Approach For Distributed Quantum Systems*
(`arXiv:2001.04249`).

## Main definitions

- `buildEPRState`, `buildEPRProc`: pure-state construction and eQPAlg program for `BuildEPR`
  (`main.tex:488-503`).
- `paperTeleportInput`, `paperAliceUnitary`, `paperTeleportState`, `bobSequentialCorrection`:
  state-vector semantics matching the literal qubit binding `x = |φ₀⟩, y = |ψ⟩` of `P^{Alice}`
  (`main.tex:448-464`) and the sequential correction `Z[r].X[s].|φ₁⟩` of `Q^{Bob}`
  (`main.tex:471-481`).
- `aliceProc`, `bobProc`, `qcomProc`, `teleportProc`: syntactic eQPAlg processes
  (`main.tex:448-531`).
- `teleportSpec`: formal input-output specification of single-qubit teleportation
  (`main.tex:437-445`).

## Main results

- `buildEPRState_eq_bell`, `buildEPRProc_exec`: `BuildEPR` prepares the exact Bell state
  `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` both algebraically and in `eqpalgLTS`.
- `teleportation_correct`, `teleportation_entangled_correct`: 1:1 standard teleportation
  correctness directly reusing `Cslib.Quantum.teleportation` and
  `Cslib.Quantum.teleportation_entangled`.
- `paperTeleportation_correct`: exact teleportation correctness for the paper's literal
  `P^{Alice}` / `Q^{Bob}` ordering (`CNOT[φ₀, ψ]; H[φ₀]` followed by `Z[r]` then `X[s]`).
- `qcomProc_teleport_exec`: end-to-end 8-step operational execution of
  `QCOM = (P^{Alice} ∥ Q^{Bob}) \ {g₁, g₂}` in `eqpalgLTS` recovering `|ψ⟩⟨ψ|` on Bob's qubit
  `z` for every unit qubit `ψ` and every measurement outcome `(b₁, b₂) ∈ Bool × Bool`.
- `teleportSpec_implementable`: the teleportation specification is implementable.
-/

public section

namespace Papers.arxiv_2001_04249

open Matrix Finset Cslib Cslib.Quantum Cslib.Quantum.Gate
open scoped Kronecker

/-! ### `BuildEPR` Program and Correctness (`main.tex:488-503`) -/

/-- State produced by `BuildEPR`: apply `H ⊗ I` to `|0⟩ ⊗ |0⟩`, then `CNOT` (`main.tex:494-498`). -/
noncomputable def buildEPRState : EuclideanSpace ℂ (Bool × Bool) :=
  unitaryEquiv ⟨cnotMatrix, cnotMatrix_mem_unitaryGroup⟩
    (unitaryEquiv (onFirst ⟨hadamardMatrix, hadamardMatrix_mem_unitaryGroup⟩)
      (prodState ket0 ket0))

/-- `BuildEPR` prepares the exact EPR/Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` (`main.tex:498,503`). -/
theorem buildEPRState_eq_bell : buildEPRState = bell := by
  ext ⟨a, b⟩
  rw [buildEPRState, unitaryEquiv_apply, cnotMatrix_mulVec, unitaryEquiv_apply, coe_onFirst,
    kronecker_one_mulVec_apply, hadamardMatrix_mulVec]
  cases a <;> cases b <;> simp [prodState_apply, ket_apply, bell_apply]

/-- Density-matrix form of `BuildEPR`:
`CNOT (H ⊗ I) (|0⟩⟨0| ⊗ |0⟩⟨0|) (H ⊗ I)† CNOT† = |Φ⁺⟩⟨Φ⁺|`. -/
theorem buildEPR_density_eq :
    cnotMatrix *
        ((hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (pureState ket0 ⊗ₖ pureState ket0) *
          (hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ) *
      cnotMatrixᴴ = pureState bell := by
  rw [← pureState_prodState, conj_pureState, conj_pureState, ← buildEPRState_eq_bell]
  congr 1
  ext ⟨a, b⟩
  simp only [buildEPRState, unitaryEquiv_apply, coe_onFirst]

/-- Syntactic eQPAlg process for `BuildEPR` on qubits `a, b` (`main.tex:488-502`). -/
def buildEPRProc {Gate Var ProcName : Type*} (a b : Var) : Process Gate Var ProcName :=
  .pref (.unit1 .hadamard a) (.pref (.unit2 .cnot a b) .endProc)

/-- Operational execution of `BuildEPR` in `eqpalgLTS`: starting from `|0⟩_a⟨0| ⊗ |0⟩_b⟨0|` on
register `{a, b}` (`a ≠ b`), `buildEPRProc a b` transitions via `[H[a], CNOT[a, b]]` to `.endProc`
holding the exact Bell state `|Φ⁺⟩⟨Φ⁺|`. -/
theorem buildEPRProc_exec {Gate Var ProcName : Type*} [DecidableEq Var]
    (defs : ProcEnv Gate Var ProcName) {a b : Var} (hab : a ≠ b) :
    let q : Finset Var := {a, b}
    let ha : a ∈ q := Finset.mem_insert_self a {b}
    let hb : b ∈ q := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    let e2 : (↑q → Bool) ≃ Bool × Bool :=
      { toFun := fun f => (f ⟨a, ha⟩, f ⟨b, hb⟩)
        invFun := fun p w => if w.1 = a then p.1 else p.2
        left_inv := fun f => by
          funext ⟨w, hw⟩
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · simp
          · have hwb : w = b := Finset.mem_singleton.mp hw'
            subst hwb; simp [hab.symm]
        right_inv := fun ⟨x, y⟩ => by simp [hab.symm] }
    let C0 : QuantumContext Var :=
      { declVars := q
        qvars := q
        qvars_subset := Finset.Subset.refl q
        state := (pureState ket0 ⊗ₖ pureState ket0).reindex e2.symm e2.symm
        isDensity := isDensityMatrix_reindex e2.symm
          (isDensityMatrix_kronecker isDensityMatrix_ket0 isDensityMatrix_ket0)
        classicalEnv := fun _ => none }
    ∃ C_final : QuantumContext Var,
      (eqpalgLTS defs).MTr ⟨buildEPRProc a b, C0⟩
        [.unitary1 .hadamard a, .unitary2 .cnot a b] ⟨.endProc, C_final⟩ ∧
      ∃ hq : C_final.qvars = q,
        (hq ▸ C_final.state).reindex e2 e2 = pureState bell := by
  intro q ha hb e2 C0
  let C1 := C0.applyU1 ha .hadamard
  let C2 := C1.applyU2 ha hb hab .cnot
  refine ⟨C2, ?_, rfl, ?_⟩
  · exact LTS.MTr.stepL (Tr.unit1 ha) (LTS.MTr.single _ (Tr.unit2 ha hb hab))
  · have hH : (applyGate1 ha hadamardMatrix).reindex e2 e2 =
        hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      simp only [reindex_apply, submatrix_apply, applyGate1_apply, kroneckerMap_apply,
        Matrix.one_apply]
      have hs : ∀ x y : Bool,
          (splitOneEquiv ha (e2.symm (x, y))).1 = x ∧
            (splitOneEquiv ha (e2.symm (x, y))).2 = fun _ => y := fun x y => by
        refine ⟨by simp [e2], ?_⟩
        funext ⟨w, hw⟩
        have h1 := Finset.mem_erase.mp hw
        have hwb : w = b := by
          rcases Finset.mem_insert.mp h1.2 with rfl | h2
          · exact (h1.1 rfl).elim
          · exact Finset.mem_singleton.mp h2
        subst hwb
        simp [e2, hab.symm]
      rw [(hs x₁ y₁).1, (hs x₂ y₂).1, (hs x₁ y₁).2, (hs x₂ y₂).2]
      have hne : Nonempty (↑(q.erase a) : Type _) :=
        ⟨⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩⟩⟩
      have hfun : ((fun _ : ↑(q.erase a) => y₁) = (fun _ : ↑(q.erase a) => y₂)) ↔ y₁ = y₂ :=
        ⟨fun h => congrFun h hne.some, fun h => h ▸ rfl⟩
      simp [hfun]
    have hC : (applyGate2 ha hb hab cnotMatrix).reindex e2 e2 = cnotMatrix := by
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      simp only [reindex_apply, submatrix_apply, applyGate2_apply, Matrix.one_apply]
      have hs : ∀ x y : Bool,
          (splitTwoEquiv ha hb hab (e2.symm (x, y))).1 = (x, y) := fun x y => by
        simp [e2, hab.symm]
      have hemp : ∀ f g : ↑((q.erase a).erase b) → Bool, f = g := fun f g => by
        funext ⟨w, hw⟩
        have h1 := Finset.mem_erase.mp hw
        have h2 := Finset.mem_erase.mp h1.2
        rcases Finset.mem_insert.mp h2.2 with rfl | h3
        · exact (h2.1 rfl).elim
        · exact (h1.1 (Finset.mem_singleton.mp h3)).elim
      rw [hs x₁ y₁, hs x₂ y₂, hemp ((splitTwoEquiv ha hb hab) (e2.symm (x₁, y₁))).2
        ((splitTwoEquiv ha hb hab) (e2.symm (x₂, y₂))).2]
      simp
    have hrmul : ∀ A B : Matrix (↑q → Bool) (↑q → Bool) ℂ,
        (A * B).reindex e2 e2 = A.reindex e2 e2 * B.reindex e2 e2 := fun A B => by
      ext i j
      simp only [Matrix.mul_apply, reindex_apply, submatrix_apply]
      exact (Equiv.sum_comp e2.symm (fun k => A (e2.symm i) k * B k (e2.symm j))).symm
    have hrct : ∀ A : Matrix (↑q → Bool) (↑q → Bool) ℂ,
        Aᴴ.reindex e2 e2 = (A.reindex e2 e2)ᴴ := fun A => by
      ext i j; simp [reindex_apply, submatrix_apply, conjTranspose_apply]
    change (applyGate2 ha hb hab Gate2Op.cnot.toMatrix *
        (applyGate1 ha Gate1Op.hadamard.toMatrix * C0.state *
          (applyGate1 ha Gate1Op.hadamard.toMatrix)ᴴ) *
        (applyGate2 ha hb hab Gate2Op.cnot.toMatrix)ᴴ).reindex e2 e2 = pureState bell
    simp only [Gate1Op.toMatrix_hadamard, Gate2Op.toMatrix_cnot]
    rw [hrmul, hrmul, hrct, hC, hrmul, hrmul, hrct, hH]
    simpa [C0] using buildEPR_density_eq

/-! ### Standard Teleportation (1:1 Reuse of `Cslib.Quantum.teleportation`, `main.tex:420-445`) -/

/-- Single-qubit quantum teleportation (`main.tex:420-445,531`): directly reusing
`Cslib.Quantum.teleportation` (`CslibFrontier.Computability.Circuit.Quantum.Teleportation`). -/
theorem teleportation_correct (ψ : EuclideanSpace ℂ Bool) (hψ : ‖ψ‖ = 1) :
    (measure (teleportState ψ) ((norm_teleportState ψ).trans hψ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype (Bool × Bool) ∧
      ∀ a b : Bool,
        unitaryEquiv (teleportCorrection a b) (postMeasure (a, b) (teleportState ψ)) = ψ :=
  Cslib.Quantum.teleportation ψ hψ

/-- Entangled-state teleportation: directly reusing `Cslib.Quantum.teleportation_entangled`. -/
theorem teleportation_entangled_correct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ψ : EuclideanSpace ℂ (ι × Bool)) (hΨ : ‖Ψ‖ = 1) :
    (measure (teleportEntangledState Ψ) ((norm_teleportEntangledState Ψ).trans hΨ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype (Bool × Bool) ∧
      ∀ a b : Bool,
        unitaryEquiv (onSecond (teleportCorrection a b))
          (postMeasure (a, b) (teleportEntangledState Ψ)) = Ψ :=
  Cslib.Quantum.teleportation_entangled Ψ hΨ

/-! ### Literal `P^{Alice}` / `Q^{Bob}` Qubit Ordering (`main.tex:448-487`) -/

/-- Initial three-qubit state ordered as `((φ₀, ψ), φ₁)` matching `P^{Alice}`'s binding
`x = |φ₀⟩, y = |ψ⟩` (`main.tex:452`) and `Q^{Bob}`'s `z = |φ₁⟩` (`main.tex:475`). -/
noncomputable def paperTeleportInput (ψ : EuclideanSpace ℂ Bool) :
    EuclideanSpace ℂ ((Bool × Bool) × Bool) :=
  WithLp.toLp 2 fun p => bell.ofLp (p.1.1, p.2) * ψ.ofLp p.1.2

@[simp] theorem paperTeleportInput_apply (ψ : EuclideanSpace ℂ Bool) (a b c : Bool) :
    (paperTeleportInput ψ).ofLp ((a, b), c) = bell.ofLp (a, c) * ψ.ofLp b := by rfl

/-- `paperTeleportInput ψ` preserves the norm of `ψ`. -/
theorem norm_paperTeleportInput (ψ : EuclideanSpace ℂ Bool) :
    ‖paperTeleportInput ψ‖ = ‖ψ‖ := by
  let e : ((Bool × Bool) × Bool) ≃ Bool × (Bool × Bool) :=
    { toFun := fun ⟨⟨a, b⟩, c⟩ => (b, (a, c))
      invFun := fun ⟨b, ⟨a, c⟩⟩ => ((a, b), c)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have hEq : paperTeleportInput ψ =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm (prodState ψ bell) := by
    ext ⟨⟨a, b⟩, c⟩
    change bell.ofLp (a, c) * ψ.ofLp b = (prodState ψ bell).ofLp (b, (a, c))
    rw [prodState_apply, mul_comm]
  rw [hEq, LinearIsometryEquiv.norm_map, norm_prodState, norm_bell, mul_one]

/-- Alice's unitary `(H ⊗ I ⊗ I) · (CNOT ⊗ I)` acting on `(x, y)` and trivially on `z`
(`main.tex:454-456`). -/
noncomputable def paperAliceUnitary : unitaryGroup ((Bool × Bool) × Bool) ℂ :=
  onFirst (onFirst ⟨hadamardMatrix, hadamardMatrix_mem_unitaryGroup⟩) *
    onFirst ⟨cnotMatrix, cnotMatrix_mem_unitaryGroup⟩

/-- Pre-measurement joint state after `P^{Alice}` applies `CNOT[x, y]` (`CNOT[φ₀, ψ]`) and `H[x]`
(`H[φ₀]`) (`main.tex:454-456`). -/
noncomputable def paperTeleportState (ψ : EuclideanSpace ℂ Bool) :
    EuclideanSpace ℂ ((Bool × Bool) × Bool) :=
  unitaryEquiv paperAliceUnitary (paperTeleportInput ψ)

/-- `paperTeleportState ψ` preserves the norm of `ψ`. -/
theorem norm_paperTeleportState (ψ : EuclideanSpace ℂ Bool) :
    ‖paperTeleportState ψ‖ = ‖ψ‖ := by
  rw [paperTeleportState, LinearIsometryEquiv.norm_map, norm_paperTeleportInput]

/-- Exact amplitudes of `paperTeleportState ψ`: at `((r, s), c)`, the amplitude is
`(1/2) (-1)^{r · c} ψ_{c ⊕ s}`. -/
theorem paperTeleportState_apply (ψ : EuclideanSpace ℂ Bool) (r s c : Bool) :
    (paperTeleportState ψ).ofLp ((r, s), c) =
      (1 / 2 : ℂ) * ((if r && c then -1 else 1) * ψ.ofLp (c ^^ s)) := by
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hU : ∀ v : (Bool × Bool) × Bool → ℂ,
      ((paperAliceUnitary :
        Matrix ((Bool × Bool) × Bool) ((Bool × Bool) × Bool) ℂ) *ᵥ v) ((r, s), c) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (v ((false, s), c) + (if r then -1 else 1) * v ((true, !s), c)) := fun v => by
    simp only [paperAliceUnitary, Submonoid.coe_mul, coe_onFirst, ← mulVec_mulVec,
      kronecker_one_mulVec_apply, hadamardMatrix_mulVec, cnotMatrix_mulVec, Bool.bne_false,
      Bool.bne_true]
  rw [paperTeleportState, unitaryEquiv_apply, hU, paperTeleportInput_apply,
    paperTeleportInput_apply, ← hs, bell_apply, bell_apply]
  cases r <;> cases s <;> cases c <;> simp <;> ring

/-- Bob's sequential correction `Z[r].X[s]` (`main.tex:477`): applies `Z^r` first and `X^s`
second (matrix product `X^s * Z^r`). -/
noncomputable def bobSequentialCorrection (r s : Bool) : unitaryGroup Bool ℂ :=
  (if s then ⟨pauliX, pauliX_mem_unitaryGroup⟩ else 1) *
    (if r then ⟨pauliZ, pauliZ_mem_unitaryGroup⟩ else 1)

/-- Action of `bobSequentialCorrection r s` on any qubit vector `v`. -/
theorem bobSequentialCorrection_mulVec (r s : Bool) (v : Bool → ℂ) (c : Bool) :
    ((bobSequentialCorrection r s : Matrix Bool Bool ℂ) *ᵥ v) c =
      (if r && (c ^^ s) then -1 else 1) * v (c ^^ s) := by
  cases r <;> cases s <;> cases c <;> simp [bobSequentialCorrection, ← mulVec_mulVec]

/-- Applying `bobSequentialCorrection r s` to Bob's conditional state recovers `(1/2) ψ` with zero
global phase error across all four outcomes `(r, s)`. -/
theorem bobSequentialCorrection_condState (ψ : EuclideanSpace ℂ Bool) (r s : Bool) :
    unitaryEquiv (bobSequentialCorrection r s) (condState (r, s) (paperTeleportState ψ)) =
      (1 / 2 : ℂ) • ψ := by
  ext c
  rw [unitaryEquiv_apply, bobSequentialCorrection_mulVec, condState_apply,
    paperTeleportState_apply]
  cases r <;> cases s <;> cases c <;> simp

/-- Norm of Bob's conditional state is `‖ψ‖ / 2`. -/
theorem norm_condState_paperTeleportState (ψ : EuclideanSpace ℂ Bool) (r s : Bool) :
    ‖condState (r, s) (paperTeleportState ψ)‖ = ‖ψ‖ / 2 := by
  rw [← LinearIsometryEquiv.norm_map (unitaryEquiv (bobSequentialCorrection r s)),
    bobSequentialCorrection_condState, norm_smul, norm_div, norm_one, RCLike.norm_ofNat]
  ring

/-- Correctness of the paper's literal `P^{Alice}` / `Q^{Bob}` teleportation protocol
(`main.tex:448-487`): Alice's measurement outcome `(r, s)` is uniform on `Bool × Bool`, and for
every `(r, s)` Bob's sequential correction `Z[r].X[s]` (`X^s * Z^r`) recovers `ψ` exactly. -/
theorem paperTeleportation_correct (ψ : EuclideanSpace ℂ Bool) (hψ : ‖ψ‖ = 1) :
    (measure (paperTeleportState ψ) ((norm_paperTeleportState ψ).trans hψ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype (Bool × Bool) ∧
      ∀ r s : Bool,
        unitaryEquiv (bobSequentialCorrection r s)
          (postMeasure (r, s) (paperTeleportState ψ)) = ψ := by
  refine ⟨?_, ?_⟩
  · ext ⟨r, s⟩
    rw [measure_map_fst_apply _ ((norm_paperTeleportState ψ).trans hψ),
      norm_condState_paperTeleportState, hψ,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
      show ((1 : ℝ) / 2) ^ 2 = (4 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · intro r s
    rw [postMeasure_def, LinearIsometryEquiv.map_smul, bobSequentialCorrection_condState,
      norm_condState_paperTeleportState, hψ, smul_smul]
    norm_num

/-! ### Syntactic eQPAlg Teleportation Programs & End-to-End LTS Execution (`main.tex:448-531`) -/

/-- Syntactic eQPAlg process `P^{Alice}` (`main.tex:448-464`): applies `CNOT[x, y]`, `H[x]`,
measures `x` into `p` and `y` into `q`, and sends the two classical bits over `g₁, g₂`. -/
def aliceProc {Gate Var ProcName : Type*} (g₁ g₂ : Gate) (x y p q : Var) :
    Process Gate Var ProcName :=
  .pref (.unit2 .cnot x y)
    (.pref (.unit1 .hadamard x)
      (.pref (.measure .compBasis x (some p))
        (.pref (.measure .compBasis y (some q))
          (.pref (.com (.cOut g₁ (.var p)))
            (.pref (.com (.cOut g₂ (.var q))) .nil)))))

/-- Syntactic eQPAlg process `Q^{Bob}` (`main.tex:471-481`): receives two classical bits `r, s`
over `g₁, g₂` and applies `Z[r]` then `X[s]` to qubit `z`. -/
def bobProc {Gate Var ProcName : Type*} (g₁ g₂ : Gate) (z r s : Var) :
    Process Gate Var ProcName :=
  .pref (.com (.cIn g₁ r))
    (.pref (.com (.cIn g₂ s))
      (.pref (.condUnit1 r .pauliZ z)
        (.pref (.condUnit1 s .pauliX z) .nil)))

/-- Syntactic eQPAlg process `QCOM = (P^{Alice} ∥ Q^{Bob}) \ {g₁, g₂}` (`main.tex:510-516`). -/
def qcomProc {Gate Var ProcName : Type*} (g₁ g₂ : Gate) (x y z p q r s : Var) :
    Process Gate Var ProcName :=
  .restrict (.par (aliceProc g₁ g₂ x y p q) (bobProc g₁ g₂ z r s)) [g₁, g₂]

/-- Syntactic eQPAlg process `Teleport` (`main.tex:518-530`): prepares the EPR pair on `(x, z)`
and then executes `QCOM`. -/
def teleportProc {Gate Var ProcName : Type*} (g₁ g₂ : Gate) (x y z p q r s : Var) :
    Process Gate Var ProcName :=
  .seq (buildEPRProc x z) (qcomProc g₁ g₂ x y z p q r s)

/-- End-to-end operational execution of `QCOM = (P^{Alice} ∥ Q^{Bob}) \ {g₁, g₂}` in `eqpalgLTS`
(`main.tex:448-531`): for any unit qubit `ψ`, distinct quantum variables `x, y, z`, classical
variables `p, q, r, s` (with `r, s` disjoint from `{x, y, z}` and `p ≠ q`, `q ≠ r`, `r ≠ s`), and
any measurement outcome pair `(b₁, b₂) : Bool × Bool`, `qcomProc` executes Alice's `CNOT[x, y]`,
`H[x]`, two projective measurements, two classical `C-COM` (`τ`) transfers, and Bob's `Z[r]` and
`X[s]` corrections, terminating with Bob's reduced qubit state equal to `|ψ⟩⟨ψ|`. -/
theorem qcomProc_teleport_exec {Gate Var ProcName : Type*} [DecidableEq Var]
    (defs : ProcEnv Gate Var ProcName) (g₁ g₂ : Gate)
    {x y z p q r s : Var}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hpq : p ≠ q) (hqr : q ≠ r) (hrs : r ≠ s)
    (hrx : r ≠ x) (hry : r ≠ y) (hrz : r ≠ z)
    (hsx : s ≠ x) (hsy : s ≠ y) (hsz : s ≠ z)
    (ψ : EuclideanSpace ℂ Bool) (hψ : ‖ψ‖ = 1) (b₁ b₂ : Bool) :
    let qreg : Finset Var := {x, y, z}
    let dvars : Finset Var := {x, y, z, p, q, r, s}
    let hx : x ∈ qreg := by simp [qreg]
    let hy : y ∈ qreg := by simp [qreg]
    let hz : z ∈ qreg := by simp [qreg]
    let e3 : (↑qreg → Bool) ≃ (Bool × Bool) × Bool :=
      { toFun := fun f => ((f ⟨x, hx⟩, f ⟨y, hy⟩), f ⟨z, hz⟩)
        invFun := fun t w =>
          if w.1 = x then t.1.1 else if w.1 = y then t.1.2 else t.2
        left_inv := fun f => by
          funext ⟨w, hw⟩
          rcases Finset.mem_insert.mp hw with rfl | hw1
          · simp
          · rcases Finset.mem_insert.mp hw1 with rfl | hw2
            · simp [hxy.symm]
            · have hwz : w = z := Finset.mem_singleton.mp hw2
              subst hwz; simp [hxz.symm, hyz.symm]
        right_inv := fun ⟨⟨a, b⟩, c⟩ => by simp [hxy.symm, hxz.symm, hyz.symm] }
    let C0 : QuantumContext Var :=
      { declVars := dvars
        qvars := qreg
        qvars_subset := by
          intro w hw
          simp only [qreg, dvars, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases hw with rfl | rfl | rfl <;> tauto
        state := (pureState (paperTeleportInput ψ)).reindex e3.symm e3.symm
        isDensity := isDensityMatrix_reindex e3.symm
          (isDensityMatrix_pureState ((norm_paperTeleportInput ψ).trans hψ))
        classicalEnv := fun _ => none }
    ∃ C_final : QuantumContext Var,
      (eqpalgLTS defs).MTr ⟨qcomProc g₁ g₂ x y z p q r s, C0⟩
        [ .unitary2 .cnot x y,
          .unitary1 .hadamard x,
          .measure x b₁,
          .measure y b₂,
          .tau,
          .tau,
          .unitary1 (if b₁ then .pauliZ else .id) z,
          .unitary1 (if b₂ then .pauliX else .id) z ]
        ⟨.restrict (.par .nil .nil) [g₁, g₂], C_final⟩ ∧
      C_final.classicalEnv r = some (if b₁ then 1 else 0) ∧
      C_final.classicalEnv s = some (if b₂ then 1 else 0) ∧
      ∃ hq : C_final.qvars = qreg,
        reducedQubit hz (hq ▸ C_final.state) = pureState ψ := by
  intro qreg dvars hx hy hz e3 C0
  -- Helper lemmas for moving matrix operations across `e3`
  have hrmul : ∀ A B : Matrix (↑qreg → Bool) (↑qreg → Bool) ℂ,
      (A * B).reindex e3 e3 = A.reindex e3 e3 * B.reindex e3 e3 := fun A B => by
    ext i j
    simp only [Matrix.mul_apply, reindex_apply, submatrix_apply]
    exact (Equiv.sum_comp e3.symm (fun k => A (e3.symm i) k * B k (e3.symm j))).symm
  have hrct : ∀ A : Matrix (↑qreg → Bool) (↑qreg → Bool) ℂ,
      Aᴴ.reindex e3 e3 = (A.reindex e3 e3)ᴴ := fun A => by
    ext i j; simp [reindex_apply, submatrix_apply, conjTranspose_apply]
  have hrtr : ∀ A : Matrix (↑qreg → Bool) (↑qreg → Bool) ℂ,
      A.trace = (A.reindex e3 e3).trace := fun A => by
    rw [Matrix.trace, Matrix.trace]
    simpa [Matrix.diag_apply, reindex_apply, submatrix_apply] using
      (Equiv.sum_comp e3.symm (fun i => A i i)).symm
  have hU_cnot : (applyGate2 hx hy hxy cnotMatrix).reindex e3 e3 =
      ((onFirst (κ := Bool) ⟨cnotMatrix, cnotMatrix_mem_unitaryGroup⟩ :
          unitaryGroup ((Bool × Bool) × Bool) ℂ) :
        Matrix ((Bool × Bool) × Bool) ((Bool × Bool) × Bool) ℂ) := by
    ext ⟨⟨a₁, b₁'⟩, c₁⟩ ⟨⟨a₂, b₂'⟩, c₂⟩
    simp only [coe_onFirst, reindex_apply, submatrix_apply, applyGate2_apply, kroneckerMap_apply,
      Matrix.one_apply]
    have hs : ∀ a b c : Bool,
        (splitTwoEquiv hx hy hxy (e3.symm ((a, b), c))).1 = (a, b) ∧
          (splitTwoEquiv hx hy hxy (e3.symm ((a, b), c))).2 = fun _ => c := fun a b c => by
      refine ⟨by simp [e3, hxy.symm], ?_⟩
      funext ⟨w, hw⟩
      have h1 := Finset.mem_erase.mp hw
      have h2 := Finset.mem_erase.mp h1.2
      have hwz : w = z := by
        simp only [qreg, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2.2 with rfl | rfl | rfl
        · exact (h2.1 rfl).elim
        · exact (h1.1 rfl).elim
        · rfl
      subst hwz
      simp [e3, hxz.symm, hyz.symm]
    rw [(hs a₁ b₁' c₁).1, (hs a₂ b₂' c₂).1, (hs a₁ b₁' c₁).2, (hs a₂ b₂' c₂).2]
    have hne : Nonempty (↑((qreg.erase x).erase y) : Type _) :=
      ⟨⟨z, Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hxz.symm, hz⟩⟩⟩⟩
    have hfun : ((fun _ : ↑((qreg.erase x).erase y) => c₁) =
        (fun _ : ↑((qreg.erase x).erase y) => c₂)) ↔ c₁ = c₂ :=
      ⟨fun h => congrFun h hne.some, fun h => h ▸ rfl⟩
    simp [hfun]
  have hU_onX : ∀ M : Matrix Bool Bool ℂ,
      (applyGate1 hx M).reindex e3 e3 =
        (M ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ (1 : Matrix Bool Bool ℂ) := fun M => by
    ext ⟨⟨a₁, b₁'⟩, c₁⟩ ⟨⟨a₂, b₂'⟩, c₂⟩
    simp only [reindex_apply, submatrix_apply, applyGate1_apply, kroneckerMap_apply,
      Matrix.one_apply]
    have hs1 : ∀ a b c : Bool, (splitOneEquiv hx (e3.symm ((a, b), c))).1 = a := fun a b c => by
      simp [e3]
    have hs2 : ∀ a₁ b₁' c₁ a₂ b₂' c₂ : Bool,
        ((splitOneEquiv hx (e3.symm ((a₁, b₁'), c₁))).2 =
          (splitOneEquiv hx (e3.symm ((a₂, b₂'), c₂))).2) ↔ (b₁' = b₂' ∧ c₁ = c₂) := by
      intro a₁ b₁' c₁ a₂ b₂' c₂
      constructor
      · intro h
        have hy' : y ∈ qreg.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
        have hz' : z ∈ qreg.erase x := Finset.mem_erase.mpr ⟨hxz.symm, hz⟩
        have h1 : b₁' = b₂' := by simpa [e3, hxy.symm] using congrFun h ⟨y, hy'⟩
        have h2 : c₁ = c₂ := by simpa [e3, hxz.symm, hyz.symm] using congrFun h ⟨z, hz'⟩
        exact ⟨h1, h2⟩
      · rintro ⟨rfl, rfl⟩
        funext ⟨w, hw⟩
        have h1 := Finset.mem_erase.mp hw
        simp only [qreg, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1.2 with rfl | rfl | rfl
        · exact (h1.1 rfl).elim
        · simp [e3, hxy.symm]
        · simp [e3, hxz.symm, hyz.symm]
    rw [hs1, hs1]
    simp only [hs2]
    by_cases hb : b₁' = b₂' <;> by_cases hc : c₁ = c₂ <;> simp [hb, hc]
  have hU_onY : ∀ M : Matrix Bool Bool ℂ,
      (applyGate1 hy M).reindex e3 e3 =
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ M) ⊗ₖ (1 : Matrix Bool Bool ℂ) := fun M => by
    ext ⟨⟨a₁, b₁'⟩, c₁⟩ ⟨⟨a₂, b₂'⟩, c₂⟩
    simp only [reindex_apply, submatrix_apply, applyGate1_apply, kroneckerMap_apply,
      Matrix.one_apply]
    have hs1 : ∀ a b c : Bool, (splitOneEquiv hy (e3.symm ((a, b), c))).1 = b := fun a b c => by
      simp [e3, hxy.symm]
    have hs2 : ∀ a₁ b₁' c₁ a₂ b₂' c₂ : Bool,
        ((splitOneEquiv hy (e3.symm ((a₁, b₁'), c₁))).2 =
          (splitOneEquiv hy (e3.symm ((a₂, b₂'), c₂))).2) ↔ (a₁ = a₂ ∧ c₁ = c₂) := by
      intro a₁ b₁' c₁ a₂ b₂' c₂
      constructor
      · intro h
        have hx' : x ∈ qreg.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
        have hz' : z ∈ qreg.erase y := Finset.mem_erase.mpr ⟨hyz.symm, hz⟩
        have h1 : a₁ = a₂ := by simpa [e3] using congrFun h ⟨x, hx'⟩
        have h2 : c₁ = c₂ := by simpa [e3, hxz.symm, hyz.symm] using congrFun h ⟨z, hz'⟩
        exact ⟨h1, h2⟩
      · rintro ⟨rfl, rfl⟩
        funext ⟨w, hw⟩
        have h1 := Finset.mem_erase.mp hw
        simp only [qreg, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1.2 with rfl | rfl | rfl
        · simp [e3]
        · exact (h1.1 rfl).elim
        · simp [e3, hxz.symm, hyz.symm]
    rw [hs1, hs1]
    simp only [hs2]
    by_cases ha : a₁ = a₂ <;> by_cases hc : c₁ = c₂ <;> simp [ha, hc]
  have hU_onZ : ∀ M : Matrix Bool Bool ℂ,
      (applyGate1 hz M).reindex e3 e3 =
        (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ M := fun M => by
    ext ⟨⟨a₁, b₁'⟩, c₁⟩ ⟨⟨a₂, b₂'⟩, c₂⟩
    simp only [reindex_apply, submatrix_apply, applyGate1_apply, kroneckerMap_apply,
      Matrix.one_apply]
    have hs1 : ∀ a b c : Bool, (splitOneEquiv hz (e3.symm ((a, b), c))).1 = c := fun a b c => by
      simp [e3, hxz.symm, hyz.symm]
    have hs2 : ∀ a₁ b₁' c₁ a₂ b₂' c₂ : Bool,
        ((splitOneEquiv hz (e3.symm ((a₁, b₁'), c₁))).2 =
          (splitOneEquiv hz (e3.symm ((a₂, b₂'), c₂))).2) ↔ ((a₁, b₁') = (a₂, b₂')) := by
      intro a₁ b₁' c₁ a₂ b₂' c₂
      constructor
      · intro h
        have hx' : x ∈ qreg.erase z := Finset.mem_erase.mpr ⟨hxz, hx⟩
        have hy' : y ∈ qreg.erase z := Finset.mem_erase.mpr ⟨hyz, hy⟩
        have h1 : a₁ = a₂ := by simpa [e3] using congrFun h ⟨x, hx'⟩
        have h2 : b₁' = b₂' := by simpa [e3, hxy.symm] using congrFun h ⟨y, hy'⟩
        exact Prod.ext h1 h2
      · intro h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        funext ⟨w, hw⟩
        have h1 := Finset.mem_erase.mp hw
        simp only [qreg, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1.2 with rfl | rfl | rfl
        · simp [e3]
        · simp [e3, hxy.symm]
        · exact (h1.1 rfl).elim
    rw [hs1, hs1]
    simp only [hs2]
    by_cases hab : (a₁, b₁') = (a₂, b₂') <;> simp [hab]
  -- Step 1 & 2: Alice applies CNOT[x, y] and H[x], producing `paperTeleportState ψ`
  let C1 := C0.applyU2 hx hy hxy .cnot
  let C2 := C1.applyU1 hx .hadamard
  have hC2_state : C2.state.reindex e3 e3 = pureState (paperTeleportState ψ) := by
    change (applyGate1 hx Gate1Op.hadamard.toMatrix *
        (applyGate2 hx hy hxy Gate2Op.cnot.toMatrix * C0.state *
          (applyGate2 hx hy hxy Gate2Op.cnot.toMatrix)ᴴ) *
        (applyGate1 hx Gate1Op.hadamard.toMatrix)ᴴ).reindex e3 e3 =
      pureState (paperTeleportState ψ)
    simp only [Gate1Op.toMatrix_hadamard, Gate2Op.toMatrix_cnot]
    rw [hrmul, hrmul, hrct, hU_onX, hrmul, hrmul, hrct, hU_cnot]
    have hC0 : C0.state.reindex e3 e3 = pureState (paperTeleportInput ψ) := by simp [C0]
    rw [hC0]
    have hT : (hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ (1 : Matrix Bool Bool ℂ) *
        ((onFirst (κ := Bool) ⟨cnotMatrix, cnotMatrix_mem_unitaryGroup⟩ :
            unitaryGroup ((Bool × Bool) × Bool) ℂ) :
          Matrix ((Bool × Bool) × Bool) ((Bool × Bool) × Bool) ℂ) =
        (paperAliceUnitary :
          Matrix ((Bool × Bool) × Bool) ((Bool × Bool) × Bool) ℂ) := by
      simp [paperAliceUnitary, coe_onFirst]
    have hAssoc :
        ∀ (A B ρ : Matrix ((Bool × Bool) × Bool) ((Bool × Bool) × Bool) ℂ),
          A * (B * ρ * Bᴴ) * Aᴴ = (A * B) * ρ * (A * B)ᴴ := fun A B ρ => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (A * B * ρ),
        ← conjTranspose_mul]
    rw [hAssoc, hT, conj_pureState]
    rfl
  -- Step 3: Alice measures qubit x, obtaining b₁ with probability 1/2 > 0
  let ρ₂ : Matrix (↑qreg → Bool) (↑qreg → Bool) ℂ := C2.state
  have hρ₂_eq : ρ₂.reindex e3 e3 = pureState (paperTeleportState ψ) := hC2_state
  let v3 : EuclideanSpace ℂ ((Bool × Bool) × Bool) :=
    WithLp.toLp 2 fun t => if t.1.1 = b₁ then (paperTeleportState ψ).ofLp t else 0
  have hP1_unnorm : (projectQubitUnnorm hx ρ₂ b₁).reindex e3 e3 = pureState v3 := by
    rw [projectQubitUnnorm_eq, hrmul, hrmul, hrct, hU_onX, hρ₂_eq, conj_pureState]
    congr 1
    ext ⟨⟨a, b⟩, c⟩
    simp only [v3, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b₁ (fun a' _ ha' => by simp [Ne.symm ha']) (by simp)]
    rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [Ne.symm hb']) (by simp)]
    rw [Finset.sum_eq_single c (fun c' _ hc' => by simp [Ne.symm hc']) (by simp)]
    by_cases ha : a = b₁
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  have hprob1 : measureQubitProb hx ρ₂ b₁ = (2 : ℝ)⁻¹ := by
    have htr : (projectQubitUnnorm hx ρ₂ b₁).trace = (2 : ℂ)⁻¹ := by
      rw [hrtr, hP1_unnorm, trace_pureState, EuclideanSpace.norm_sq_eq]
      have hsum : ∑ t : (Bool × Bool) × Bool, ‖v3.ofLp t‖ ^ 2 = (2 : ℝ)⁻¹ := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [v3, paperTeleportState_apply]
        rw [Finset.sum_eq_single b₁ (fun a' _ ha' => by simp [ha']) (by simp)]
        have hinner : ∀ s : Bool,
            ∑ c : Bool, ‖(1 / 2 : ℂ) * ((if b₁ && c then -1 else 1) * ψ.ofLp (c ^^ s))‖ ^ 2 =
              (4 : ℝ)⁻¹ := fun s => by
          have hnorm_psi : ‖ψ.ofLp false‖ ^ 2 + ‖ψ.ofLp true‖ ^ 2 = 1 := by
            have := EuclideanSpace.norm_sq_eq ψ
            rw [hψ, one_pow, Fintype.sum_bool] at this
            linarith
          rw [Fintype.sum_bool]
          cases b₁ <;> cases s <;> simp <;> ring_nf <;> linarith
        simp only [↓reduceIte, hinner, Fintype.sum_bool]
        norm_num
      rw [hsum]
      norm_num
    rw [measureQubitProb_eq, htr]
    norm_num
  have hpos1 : 0 < measureQubitProb hx C2.state b₁ := by
    change 0 < measureQubitProb hx ρ₂ b₁
    rw [hprob1]; norm_num
  let C3 := C2.measureQubit hx b₁ hpos1 (some p)
  have hC3_state : C3.state.reindex e3 e3 = (2 : ℂ) • pureState v3 := by
    change (projectQubit hx ρ₂ b₁).reindex e3 e3 = (2 : ℂ) • pureState v3
    rw [projectQubit_eq, hprob1, inv_inv]
    rw [show ((((2 : ℝ) : ℂ) • projectQubitUnnorm hx ρ₂ b₁).reindex e3 e3) =
        ((2 : ℝ) : ℂ) • (projectQubitUnnorm hx ρ₂ b₁).reindex e3 e3 by
          ext i j; simp [reindex_apply, submatrix_apply], hP1_unnorm]
    norm_num
  -- Step 4: Alice measures qubit y, obtaining b₂ with probability 1/2 > 0
  let ρ₃ : Matrix (↑qreg → Bool) (↑qreg → Bool) ℂ := C3.state
  have hρ₃_eq : ρ₃.reindex e3 e3 = (2 : ℂ) • pureState v3 := hC3_state
  let v4 : EuclideanSpace ℂ ((Bool × Bool) × Bool) :=
    WithLp.toLp 2 fun t =>
      if t.1.1 = b₁ ∧ t.1.2 = b₂ then (paperTeleportState ψ).ofLp t else 0
  have hP2_unnorm : (projectQubitUnnorm hy ρ₃ b₂).reindex e3 e3 = (2 : ℂ) • pureState v4 := by
    rw [projectQubitUnnorm_eq, hrmul, hrmul, hrct, hU_onY, hρ₃_eq, Matrix.mul_smul,
      Matrix.smul_mul, conj_pureState]
    congr 2
    ext ⟨⟨a, b⟩, c⟩
    simp only [v4, v3, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a (fun a' _ ha' => by simp [Ne.symm ha']) (by simp)]
    rw [Finset.sum_eq_single b₂ (fun b' _ hb' => by simp [Ne.symm hb']) (by simp)]
    rw [Finset.sum_eq_single c (fun c' _ hc' => by simp [Ne.symm hc']) (by simp)]
    by_cases ha : a = b₁ <;> by_cases hb : b = b₂
    · simp [ha, hb]
    · simp [ha, hb, Ne.symm hb]
    · simp [ha, hb]
    · simp [ha, hb]
  have hprob2 : measureQubitProb hy ρ₃ b₂ = (2 : ℝ)⁻¹ := by
    have htr : (projectQubitUnnorm hy ρ₃ b₂).trace = (2 : ℂ)⁻¹ := by
      rw [hrtr, hP2_unnorm, trace_smul, smul_eq_mul, trace_pureState, EuclideanSpace.norm_sq_eq]
      have hsum : ∑ t : (Bool × Bool) × Bool, ‖v4.ofLp t‖ ^ 2 = (4 : ℝ)⁻¹ := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [v4, paperTeleportState_apply]
        rw [Finset.sum_eq_single b₁ (fun a' _ ha' => by simp [ha']) (by simp)]
        rw [Finset.sum_eq_single b₂ (fun b' _ hb' => by simp [hb']) (by simp)]
        have hnorm_psi : ‖ψ.ofLp false‖ ^ 2 + ‖ψ.ofLp true‖ ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq ψ
          rw [hψ, one_pow, Fintype.sum_bool] at this
          linarith
        rw [Fintype.sum_bool]
        cases b₁ <;> cases b₂ <;> simp <;> ring_nf <;> linarith
      rw [hsum]
      norm_num
    rw [measureQubitProb_eq, htr]
    norm_num
  have hpos2 : 0 < measureQubitProb hy C3.state b₂ := by
    change 0 < measureQubitProb hy ρ₃ b₂
    rw [hprob2]; norm_num
  let C4 := C3.measureQubit hy b₂ hpos2 (some q)
  have hC4_state : C4.state.reindex e3 e3 =
      pureState (prodState (prodState (ket b₁) (ket b₂))
        (postMeasure (b₁, b₂) (paperTeleportState ψ))) := by
    have h2v4 : (4 : ℂ) • pureState v4 =
        pureState (prodState (prodState (ket b₁) (ket b₂))
          (postMeasure (b₁, b₂) (paperTeleportState ψ))) := by
      have hv4_eq : ((2 : ℝ) : ℂ) • v4 =
          prodState (prodState (ket b₁) (ket b₂))
            (postMeasure (b₁, b₂) (paperTeleportState ψ)) := by
        ext ⟨⟨a, b⟩, c⟩
        simp only [PiLp.smul_apply, smul_eq_mul, v4, prodState_apply, ket_apply, postMeasure_def,
          norm_condState_paperTeleportState, hψ, condState_apply]
        by_cases ha : a = b₁ <;> by_cases hb : b = b₂
        · subst ha hb; simp
        · simp [ha, hb]
        · simp [ha]
        · simp [ha]
      rw [← hv4_eq, pureState_smul]
      norm_num
    change (projectQubit hy ρ₃ b₂).reindex e3 e3 = _
    rw [projectQubit_eq, hprob2, inv_inv]
    rw [show ((((2 : ℝ) : ℂ) • projectQubitUnnorm hy ρ₃ b₂).reindex e3 e3) =
        ((2 : ℝ) : ℂ) • (projectQubitUnnorm hy ρ₃ b₂).reindex e3 e3 by
          ext i j; simp [reindex_apply, submatrix_apply], hP2_unnorm, smul_smul]
    convert h2v4 using 2
    norm_num
  -- Steps 5 & 6: Classical communication C-COM transfers p -> r over g₁ and q -> s over g₂
  let n₁ : ℕ := if b₁ then 1 else 0
  let n₂ : ℕ := if b₂ then 1 else 0
  let C5 := C4.updateClassical r n₁
  let C6 := C5.updateClassical s n₂
  have hC3_env : C3.classicalEnv = Function.update C2.classicalEnv p (some n₁) :=
    QuantumContext.measureQubit_classicalEnv_some C2 hx b₁ hpos1 p
  have hC4_env : C4.classicalEnv = Function.update C3.classicalEnv q (some n₂) :=
    QuantumContext.measureQubit_classicalEnv_some C3 hy b₂ hpos2 q
  have hC5_env : C5.classicalEnv = Function.update C4.classicalEnv r (some n₁) :=
    QuantumContext.updateClassical_classicalEnv C4 r n₁
  have hC6_env : C6.classicalEnv = Function.update C5.classicalEnv s (some n₂) :=
    QuantumContext.updateClassical_classicalEnv C5 s n₂
  have hp_val : C4.classicalEnv p = some n₁ := by
    rw [hC4_env, hC3_env]
    simp [Function.update, hpq]
  have hq_val : C5.classicalEnv q = some n₂ := by
    rw [hC5_env, hC4_env]
    simp [Function.update, hqr]
  have hr_decl : r ∈ C4.declVars := by change r ∈ dvars; simp [dvars]
  have hr_notq : r ∉ C4.qvars := by change r ∉ qreg; simp [qreg, hrx, hry, hrz]
  have hs_decl : s ∈ C5.declVars := by change s ∈ dvars; simp [dvars]
  have hs_notq : s ∉ C5.qvars := by change s ∉ qreg; simp [qreg, hsx, hsy, hsz]
  have hr_env6 : C6.classicalEnv r = some n₁ := by
    rw [hC6_env, hC5_env]
    simp [Function.update, hrs]
  have hs_env6 : C6.classicalEnv s = some n₂ := by
    rw [hC6_env]
    simp [Function.update]
  -- Steps 7 & 8: Bob applies Z[r](z) and X[s](z)
  let uZ : Gate1Op := if b₁ then .pauliZ else .id
  let uX : Gate1Op := if b₂ then .pauliX else .id
  let C7 := C6.applyU1 hz uZ
  let C8 := C7.applyU1 hz uX
  have hbob7 : Tr defs ⟨.pref (.condUnit1 r .pauliZ z) (.pref (.condUnit1 s .pauliX z) .nil), C6⟩
      (.unitary1 uZ z) ⟨.pref (.condUnit1 s .pauliX z) .nil, C7⟩ := by
    cases b₁ with
    | false => exact Tr.condUnit1Zero (by simpa [n₁] using hr_env6) hz
    | true => exact Tr.condUnit1One (by simpa [n₁] using hr_env6) hz
  have hs_env7 : C7.classicalEnv s = some n₂ := hs_env6
  have hbob8 : Tr defs ⟨.pref (.condUnit1 s .pauliX z) .nil, C7⟩
      (.unitary1 uX z) ⟨.nil, C8⟩ := by
    cases b₂ with
    | false => exact Tr.condUnit1Zero (by simpa [n₂] using hs_env7) hz
    | true => exact Tr.condUnit1One (by simpa [n₂] using hs_env7) hz
  -- Build the 8-step LTS execution trace
  have htr1 : (eqpalgLTS defs).Tr ⟨qcomProc g₁ g₂ x y z p q r s, C0⟩
      (.unitary2 .cnot x y)
      ⟨.restrict (.par
        (.pref (.unit1 .hadamard x)
          (.pref (.measure .compBasis x (some p))
            (.pref (.measure .compBasis y (some q))
              (.pref (.com (.cOut g₁ (.var p)))
                (.pref (.com (.cOut g₂ (.var q))) .nil)))))
        (bobProc g₁ g₂ z r s)) [g₁, g₂], C1⟩ :=
    Tr.restrict (Tr.parL (Tr.unit2 hx hy hxy)) (by simp)
  have htr2 : (eqpalgLTS defs).Tr _ (.unitary1 .hadamard x)
      ⟨.restrict (.par
        (.pref (.measure .compBasis x (some p))
          (.pref (.measure .compBasis y (some q))
            (.pref (.com (.cOut g₁ (.var p)))
              (.pref (.com (.cOut g₂ (.var q))) .nil))))
        (bobProc g₁ g₂ z r s)) [g₁, g₂], C2⟩ :=
    Tr.restrict (Tr.parL (Tr.unit1 hx)) (by simp)
  have htr3 : (eqpalgLTS defs).Tr _ (.measure x b₁)
      ⟨.restrict (.par
        (.pref (.measure .compBasis y (some q))
          (.pref (.com (.cOut g₁ (.var p)))
            (.pref (.com (.cOut g₂ (.var q))) .nil)))
        (bobProc g₁ g₂ z r s)) [g₁, g₂], C3⟩ :=
    Tr.restrict (Tr.parL (Tr.measure hx hpos1)) (by simp)
  have htr4 : (eqpalgLTS defs).Tr _ (.measure y b₂)
      ⟨.restrict (.par
        (.pref (.com (.cOut g₁ (.var p)))
          (.pref (.com (.cOut g₂ (.var q))) .nil))
        (bobProc g₁ g₂ z r s)) [g₁, g₂], C4⟩ :=
    Tr.restrict (Tr.parL (Tr.measure hy hpos2)) (by simp)
  have htr5 : (eqpalgLTS defs).Tr
      ⟨.restrict (.par
        (.pref (.com (.cOut g₁ (.var p)))
          (.pref (.com (.cOut g₂ (.var q))) .nil))
        (bobProc g₁ g₂ z r s)) [g₁, g₂], C4⟩
      .tau
      ⟨.restrict (.par
        (.pref (.com (.cOut g₂ (.var q))) .nil)
        (.pref (.com (.cIn g₂ s))
          (.pref (.condUnit1 r .pauliZ z)
            (.pref (.condUnit1 s .pauliX z) .nil)))) [g₁, g₂], C5⟩ :=
    Tr.restrict
      (Tr.cComR (Tr.cOut (ClassicalExpr.eval_var C4.classicalEnv p ▸ hp_val))
        (Tr.cIn hr_decl hr_notq))
      (by simp)
  have htr6 : (eqpalgLTS defs).Tr
      ⟨.restrict (.par
        (.pref (.com (.cOut g₂ (.var q))) .nil)
        (.pref (.com (.cIn g₂ s))
          (.pref (.condUnit1 r .pauliZ z)
            (.pref (.condUnit1 s .pauliX z) .nil)))) [g₁, g₂], C5⟩
      .tau
      ⟨.restrict (.par .nil
        (.pref (.condUnit1 r .pauliZ z)
          (.pref (.condUnit1 s .pauliX z) .nil))) [g₁, g₂], C6⟩ :=
    Tr.restrict
      (Tr.cComR (Tr.cOut (ClassicalExpr.eval_var C5.classicalEnv q ▸ hq_val))
        (Tr.cIn hs_decl hs_notq))
      (by simp)
  have htr7 : (eqpalgLTS defs).Tr _ (.unitary1 uZ z)
      ⟨.restrict (.par .nil (.pref (.condUnit1 s .pauliX z) .nil)) [g₁, g₂], C7⟩ :=
    Tr.restrict (Tr.parR hbob7) (by simp)
  have htr8 : (eqpalgLTS defs).Tr _ (.unitary1 uX z)
      ⟨.restrict (.par .nil .nil) [g₁, g₂], C8⟩ :=
    Tr.restrict (Tr.parR hbob8) (by simp)
  have hmtr : (eqpalgLTS defs).MTr ⟨qcomProc g₁ g₂ x y z p q r s, C0⟩
      [ .unitary2 .cnot x y, .unitary1 .hadamard x, .measure x b₁, .measure y b₂,
        .tau, .tau, .unitary1 uZ z, .unitary1 uX z ]
      ⟨.restrict (.par .nil .nil) [g₁, g₂], C8⟩ :=
    .stepL htr1 (.stepL htr2 (.stepL htr3 (.stepL htr4
      (.stepL htr5 (.stepL htr6 (.stepL htr7 (.single _ htr8)))))))
  -- Final quantum state: `|b₁⟩⟨b₁| ⊗ |b₂⟩⟨b₂| ⊗ |ψ⟩⟨ψ|`, so Bob's reduced state is `|ψ⟩⟨ψ|`
  let ρ₄ : Matrix (↑qreg → Bool) (↑qreg → Bool) ℂ := C4.state
  have hρ₄_eq : ρ₄.reindex e3 e3 =
      pureState (prodState (prodState (ket b₁) (ket b₂))
        (postMeasure (b₁, b₂) (paperTeleportState ψ))) := hC4_state
  let ρ₈ : Matrix (↑qreg → Bool) (↑qreg → Bool) ℂ := C8.state
  have hC8_state : ρ₈.reindex e3 e3 =
      pureState (prodState (prodState (ket b₁) (ket b₂)) ψ) := by
    have hprod_corr :
        uX.toMatrix * uZ.toMatrix = (bobSequentialCorrection b₁ b₂ : Matrix Bool Bool ℂ) := by
      cases b₁ <;> cases b₂ <;> simp [uX, uZ, bobSequentialCorrection]
    change (applyGate1 hz uX.toMatrix *
        (applyGate1 hz uZ.toMatrix * ρ₄ * (applyGate1 hz uZ.toMatrix)ᴴ) *
        (applyGate1 hz uX.toMatrix)ᴴ).reindex e3 e3 = _
    rw [hrmul, hrmul, hrct, hU_onZ, hrmul, hrmul, hrct, hU_onZ, hρ₄_eq]
    have hAssoc :
        ∀ (A B ρ : Matrix ((Bool × Bool) × Bool) ((Bool × Bool) × Bool) ℂ),
          A * (B * ρ * Bᴴ) * Aᴴ = (A * B) * ρ * (A * B)ᴴ := fun A B ρ => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (A * B * ρ),
        ← conjTranspose_mul]
    rw [hAssoc, ← mul_kronecker_mul, one_mul, hprod_corr, conj_pureState]
    congr 1
    ext ⟨⟨a, b⟩, c⟩
    rw [kronecker_mulVec_prodState, one_mulVec]
    have hcorr := congrArg (fun v : EuclideanSpace ℂ Bool => v.ofLp c)
      ((paperTeleportation_correct ψ hψ).2 b₁ b₂)
    rw [unitaryEquiv_apply] at hcorr
    simpa [prodState_apply] using
      congrArg ((prodState (ket b₁) (ket b₂)).ofLp (a, b) * ·) hcorr
  refine ⟨C8, hmtr, hr_env6, hs_env6, rfl, ?_⟩
  -- Extract Bob's reduced density matrix at qubit `z`
  let eRest : (↑(qreg.erase z) → Bool) ≃ Bool × Bool :=
    { toFun := fun f =>
        (f ⟨x, Finset.mem_erase.mpr ⟨hxz, hx⟩⟩, f ⟨y, Finset.mem_erase.mpr ⟨hyz, hy⟩⟩)
      invFun := fun p w => if w.1 = x then p.1 else p.2
      left_inv := fun f => by
        funext ⟨w, hw⟩
        have h1 := Finset.mem_erase.mp hw
        simp only [qreg, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1.2 with rfl | rfl | rfl
        · simp
        · simp [hxy.symm]
        · exact (h1.1 rfl).elim
      right_inv := fun ⟨a, b⟩ => by simp [hxy.symm] }
  have hred : reducedQubit hz ρ₈ =
      partialTraceLeft (pureState (prodState (prodState (ket b₁) (ket b₂)) ψ)) := by
    ext c₁ c₂
    simp only [reducedQubit_apply, partialTraceLeft_apply, ← hC8_state, reindex_apply,
      submatrix_apply]
    refine (Finset.sum_congr rfl fun g _ => ?_).trans
      (Equiv.sum_comp eRest (fun ab => ρ₈ (e3.symm (ab, c₁)) (e3.symm (ab, c₂))))
    have hmap : ∀ c : Bool, (splitOneEquiv hz).symm (c, g) = e3.symm (eRest g, c) := fun c => by
      funext ⟨w, hw⟩
      simp only [qreg, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · simp [e3, eRest, hxz]
      · simp [e3, eRest, hxy.symm, hyz]
      · simp [e3, hxz.symm, hyz.symm]
    rw [hmap c₁, hmap c₂]
  change reducedQubit hz ρ₈ = pureState ψ
  rw [hred, pureState_prodState, partialTraceLeft_kronecker, trace_pureState, norm_prodState,
    norm_ket, norm_ket]
  simp

/-! ### Teleportation Specification Implementability (`main.tex:437-445`) -/

/-- Formal input-output specification of single-qubit teleportation (`main.tex:437-445`):
for every unit qubit `ψ`, Bob's output state on every 2-bit classical message `(r, s)` recovers
`ψ`. -/
def teleportSpec : Specification { ψ : EuclideanSpace ℂ Bool // ‖ψ‖ = 1 } where
  rel s s' := s'.1 = s.1

/-- The teleportation protocol (`paperTeleportState` + `bobSequentialCorrection`) implements
`teleportSpec` for every classical outcome `(r, s)` (`main.tex:437-445,531`). -/
theorem teleportSpec_implementable : teleportSpec.Implementable := by
  refine (implementable_iff_exists_program teleportSpec).mpr ?_
  refine ⟨⟨fun s =>
      ⟨unitaryEquiv (bobSequentialCorrection false false)
          (postMeasure (false, false) (paperTeleportState s.1)),
       by rw [(paperTeleportation_correct s.1 s.2).2 false false]; exact s.2⟩⟩, ?_⟩
  rw [Program.satisfies_iff]
  intro s
  exact (paperTeleportation_correct s.1 s.2).2 false false

end Papers.arxiv_2001_04249
