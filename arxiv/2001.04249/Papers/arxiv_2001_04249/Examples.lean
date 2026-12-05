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

public import Papers.arxiv_2001_04249.DistributedSystems
public import Papers.arxiv_2001_04249.Semantics
public import Papers.arxiv_2001_04249.Teleportation
import Mathlib.Tactic.NormNum

/-!
# Section 5.4 Examples (Theorems `T₁`, `T₂`, `T₃`) and Non-Vacuity Witnesses

Formalizes Section 5.4 (Examples, `main.tex:624-706`) of Haider & Kazmi,
*An Extended Quantum Process Algebra (eQPAlg) Approach For Distributed Quantum Systems*
(`arXiv:2001.04249`), together with concrete unconditional non-degenerate joint-hypothesis
witnesses for all headline theorems.

## Main results

- `theorem_T1` (Theorem 4, `main.tex:630-648`): quantum communication
  `R \ C →[τ] (P'{x/y} ∥ Q') \ g, C` leaving context `C` unchanged.
- `theorem_T2` (Theorem 5, `main.tex:649-677`): quantum communication followed by Hadamard gate
  `Q₁ \ C →[τ] (H[x].P₁'{x/y} ∥ Q') \ g, C →[H[x]] (P₁'{x/y} ∥ Q') \ g, C'`, transforming
  `|1⟩_x⟨1| ⊗ ρ'` into `|-⟩_x⟨-| ⊗ ρ'`.
- `theorem_T3` (Theorem 6, `main.tex:678-706`): quantum communication followed by `CNOT[x, z]`
  `Q₂ \ C →[τ] (CNOT[x,z].P₂'{x/y} ∥ Q') \ g, C →[CNOT[x,z]] (P₂'{x/y} ∥ Q') \ g, C'`,
  transforming separable `|-⟩_x⟨-| ⊗ |1⟩_z⟨1| ⊗ γ'` into entangled `|α₁₁⟩_{xz}⟨α₁₁| ⊗ γ'`.
- `witness_T1`, `witness_T2`, `witness_T3`, `witness_teleport_complex_qubit`,
  `witness_strictCCom_blocked`: concrete unconditional non-degenerate intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2001_04249

open Matrix Finset Cslib Cslib.Quantum Cslib.Quantum.Gate
open scoped Kronecker

/-! ### Theorem 4 (`T₁`, `main.tex:630-648`) -/

/-- Theorem 4 (`T₁`, `main.tex:630-648`): for `P = g?y.P'`, `Q = g!x.Q'`, and
`R = (P ∥ Q) \ {g}`, when `y ∈ Var(s)`, `x ∈ q`, and `x ∉ qv(g?y.P')`, the system performs
silent quantum synchronization `R \ C →[τ] (P'{x/y} ∥ Q') \ {g}, C` with context `C`
completely unchanged. -/
theorem theorem_T1 {Gate Var ProcName : Type*} [DecidableEq Var]
    (defs : ProcEnv Gate Var ProcName) (g : Gate) (x y : Var)
    (P' Q' : Process Gate Var ProcName) (C : QuantumContext Var)
    (hy_decl : y ∈ C.declVars) (hx_q : x ∈ C.qvars)
    (hx_fresh : x ∉ (Process.pref (.com (.qIn g y)) P').freeQVars) :
    let P : Process Gate Var ProcName := .pref (.com (.qIn g y)) P'
    let Q : Process Gate Var ProcName := .pref (.com (.qOut g x)) Q'
    let R : Process Gate Var ProcName := .restrict (.par P Q) [g]
    (eqpalgLTS defs).Tr ⟨R, C⟩ .tau ⟨.restrict (.par (P'.substVar y x) Q') [g], C⟩ ∧
      (eqpalgLTS defs).MTr ⟨R, C⟩ [.tau] ⟨.restrict (.par (P'.substVar y x) Q') [g], C⟩ := by
  have hx_decl : x ∈ C.declVars := C.qvars_subset hx_q
  have htr : (eqpalgLTS defs).Tr
      ⟨.restrict (.par (.pref (.com (.qIn g y)) P') (.pref (.com (.qOut g x)) Q')) [g], C⟩
      .tau
      ⟨.restrict (.par (P'.substVar y x) Q') [g], C⟩ :=
    Tr.restrict
      (Tr.qComL (Tr.qIn2 hy_decl hx_q hx_fresh) (Tr.qOut hx_decl hx_q))
      (by simp)
  exact ⟨htr, LTS.MTr.single _ htr⟩

/-! ### Theorem 5 (`T₂`, `main.tex:649-677`) -/

/-- Theorem 5 (`T₂`, `main.tex:649-677`): for `P₁ = g?y.H[y].P₁'`, `Q = g!x.Q'`,
`Q₁ = (P₁ ∥ Q) \ {g}`, and `ρ = |1⟩_x⟨1| ⊗ ρ'`, the system performs
`Q₁ \ C →[τ] (H[x].P₁'{x/y} ∥ Q') \ {g}, C →[H[x]] (P₁'{x/y} ∥ Q') \ {g}, C'`
with new quantum state `|-⟩_x⟨-| ⊗ ρ'`. -/
theorem theorem_T2 {Gate Var ProcName : Type*} [DecidableEq Var]
    (defs : ProcEnv Gate Var ProcName) (g : Gate) (x y : Var)
    (P₁' Q' : Process Gate Var ProcName) (C : QuantumContext Var)
    (hy_decl : y ∈ C.declVars) (hx_q : x ∈ C.qvars)
    (hx_fresh :
      x ∉ (Process.pref (.com (.qIn g y)) (.pref (.unit1 .hadamard y) P₁')).freeQVars)
    (ρ' : Matrix (↑(C.qvars.erase x) → Bool) (↑(C.qvars.erase x) → Bool) ℂ)
    (hstate : C.state = embedState1 hx_q (pureState ket1) ρ') :
    let P₁ : Process Gate Var ProcName := .pref (.com (.qIn g y)) (.pref (.unit1 .hadamard y) P₁')
    let Q : Process Gate Var ProcName := .pref (.com (.qOut g x)) Q'
    let Q₁ : Process Gate Var ProcName := .restrict (.par P₁ Q) [g]
    let mid : Process Gate Var ProcName :=
      .restrict (.par (.pref (.unit1 .hadamard x) (P₁'.substVar y x)) Q') [g]
    ∃ C' : QuantumContext Var,
      (eqpalgLTS defs).Tr ⟨Q₁, C⟩ .tau ⟨mid, C⟩ ∧
      (eqpalgLTS defs).Tr ⟨mid, C⟩ (.unitary1 .hadamard x)
        ⟨.restrict (.par (P₁'.substVar y x) Q') [g], C'⟩ ∧
      (eqpalgLTS defs).MTr ⟨Q₁, C⟩ [.tau, .unitary1 .hadamard x]
        ⟨.restrict (.par (P₁'.substVar y x) Q') [g], C'⟩ ∧
      ∃ hq : C'.qvars = C.qvars,
        hq ▸ C'.state = embedState1 hx_q (pureState ketMinus) ρ' := by
  intro P₁ Q Q₁ mid
  have h1_raw := (theorem_T1 defs g x y (.pref (.unit1 .hadamard y) P₁') Q' C
    hy_decl hx_q hx_fresh).1
  have hsub : (Process.pref (.unit1 .hadamard y) P₁').substVar y x =
      .pref (.unit1 .hadamard x) (P₁'.substVar y x) := by
    simp
  have h1 : (eqpalgLTS defs).Tr ⟨Q₁, C⟩ .tau ⟨mid, C⟩ := by
    simpa only [Q₁, P₁, Q, mid, hsub] using h1_raw
  let C' := C.applyU1 hx_q .hadamard
  have h2 : (eqpalgLTS defs).Tr ⟨mid, C⟩ (.unitary1 .hadamard x)
      ⟨.restrict (.par (P₁'.substVar y x) Q') [g], C'⟩ :=
    Tr.restrict (Tr.parL (Tr.unit1 hx_q)) (by simp)
  refine ⟨C', h1, h2, LTS.MTr.stepL h1 (LTS.MTr.single _ h2), rfl, ?_⟩
  simp only [C', QuantumContext.applyU1_state, Gate1Op.toMatrix_hadamard, hstate]
  rw [applyGate1_conj_embedState1, hadamardMatrix_conj_ket1]

/-! ### Theorem 6 (`T₃`, `main.tex:678-706`) -/

/-- Theorem 6 (`T₃`, `main.tex:678-706`): for `P₂ = g?y.CNOT[y, z].P₂'`, `Q = g!x.Q'`,
`Q₂ = (P₂ ∥ Q) \ {g}`, and `γ = |-⟩_x⟨-| ⊗ |1⟩_z⟨1| ⊗ γ'` (`x ≠ z`, `y ≠ z`), the system
performs
`Q₂ \ C →[τ] (CNOT[x, z].P₂'{x/y} ∥ Q') \ {g}, C →[CNOT[x, z]] (P₂'{x/y} ∥ Q') \ {g}, C'`
transforming the separable two-qubit state `|-⟩ ⊗ |1⟩` on `(x, z)` into the entangled Bell state
`|α₁₁⟩_{xz}⟨α₁₁| ⊗ γ'`. -/
theorem theorem_T3 {Gate Var ProcName : Type*} [DecidableEq Var]
    (defs : ProcEnv Gate Var ProcName) (g : Gate) (x y z : Var)
    (P₂' Q' : Process Gate Var ProcName) (C : QuantumContext Var)
    (hy_decl : y ∈ C.declVars) (hx_q : x ∈ C.qvars) (hz_q : z ∈ C.qvars)
    (hxz : x ≠ z) (hyz : y ≠ z)
    (hx_fresh :
      x ∉ (Process.pref (.com (.qIn g y)) (.pref (.unit2 .cnot y z) P₂')).freeQVars)
    (γ' : Matrix (↑((C.qvars.erase x).erase z) → Bool) (↑((C.qvars.erase x).erase z) → Bool) ℂ)
    (hstate : C.state = embedState2 hx_q hz_q hxz (pureState ketMinus ⊗ₖ pureState ket1) γ') :
    let P₂ : Process Gate Var ProcName := .pref (.com (.qIn g y)) (.pref (.unit2 .cnot y z) P₂')
    let Q : Process Gate Var ProcName := .pref (.com (.qOut g x)) Q'
    let Q₂ : Process Gate Var ProcName := .restrict (.par P₂ Q) [g]
    let mid : Process Gate Var ProcName :=
      .restrict (.par (.pref (.unit2 .cnot x z) (P₂'.substVar y x)) Q') [g]
    ∃ C' : QuantumContext Var,
      (eqpalgLTS defs).Tr ⟨Q₂, C⟩ .tau ⟨mid, C⟩ ∧
      (eqpalgLTS defs).Tr ⟨mid, C⟩ (.unitary2 .cnot x z)
        ⟨.restrict (.par (P₂'.substVar y x) Q') [g], C'⟩ ∧
      (eqpalgLTS defs).MTr ⟨Q₂, C⟩ [.tau, .unitary2 .cnot x z]
        ⟨.restrict (.par (P₂'.substVar y x) Q') [g], C'⟩ ∧
      (∃ hq : C'.qvars = C.qvars,
        hq ▸ C'.state = embedState2 hx_q hz_q hxz (pureState ketAlpha11) γ') ∧
      IsSeparablePure (prodState ketMinus ket1) ∧
      ¬ IsSeparablePure ketAlpha11 := by
  intro P₂ Q Q₂ mid
  have h1_raw := (theorem_T1 defs g x y (.pref (.unit2 .cnot y z) P₂') Q' C
    hy_decl hx_q hx_fresh).1
  have hsub : (Process.pref (.unit2 .cnot y z) P₂').substVar y x =
      .pref (.unit2 .cnot x z) (P₂'.substVar y x) := by
    simp [hyz.symm]
  have h1 : (eqpalgLTS defs).Tr ⟨Q₂, C⟩ .tau ⟨mid, C⟩ := by
    simpa only [Q₂, P₂, Q, mid, hsub] using h1_raw
  let C' := C.applyU2 hx_q hz_q hxz .cnot
  have h2 : (eqpalgLTS defs).Tr ⟨mid, C⟩ (.unitary2 .cnot x z)
      ⟨.restrict (.par (P₂'.substVar y x) Q') [g], C'⟩ :=
    Tr.restrict (Tr.parL (Tr.unit2 hx_q hz_q hxz)) (by simp)
  refine ⟨C', h1, h2, LTS.MTr.stepL h1 (LTS.MTr.single _ h2), ⟨rfl, ?_⟩,
    isSeparablePure_ketMinus_ket1, ketAlpha11_not_separable⟩
  simp only [C', QuantumContext.applyU2_state, Gate2Op.toMatrix_cnot, hstate]
  rw [applyGate2_conj_embedState2, cnotMatrix_conj_ketMinus_ket1]

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

private noncomputable def finsetSingletonEquiv {s : Finset ℕ} {x : ℕ} (hs : s = {x}) :
    (↑s → Bool) ≃ Bool where
  toFun f := f ⟨x, by simp [hs]⟩
  invFun b _ := b
  left_inv f := by
    funext ⟨w, hw⟩
    have hwx : w = x := by simpa [hs] using hw
    subst hwx; rfl
  right_inv _ := rfl

private theorem erase_pair_eq_singleton {a b : ℕ} (hab : a ≠ b) :
    (({a, b} : Finset ℕ).erase a) = {b} := by
  ext w
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hna, rfl | rfl⟩
    · exact (hna rfl).elim
    · rfl
  · rintro rfl
    exact ⟨hab.symm, Or.inr rfl⟩

private theorem erase_triple_eq_singleton {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((({a, b, c} : Finset ℕ).erase a).erase b) = {c} := by
  ext w
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hnb, hna, rfl | rfl | rfl⟩
    · exact (hna rfl).elim
    · exact (hnb rfl).elim
    · rfl
  · rintro rfl
    exact ⟨hbc.symm, hac.symm, Or.inr (Or.inr rfl)⟩

/-- Unconditional non-degenerate witness for `theorem_T1` on a 2-qubit register `{0, 1}` with
receiver variable `2` and channel `0`. -/
theorem witness_T1 :
    ∃ (C : QuantumContext ℕ),
      (eqpalgLTS (Gate := ℕ) (Var := ℕ) (ProcName := ℕ) (fun _ => none)).Tr
        ⟨.restrict (.par (.pref (.com (.qIn 0 2)) .nil) (.pref (.com (.qOut 0 0)) .nil)) [0], C⟩
        .tau
        ⟨.restrict (.par (Process.substVar 2 0 .nil) .nil) [0], C⟩ := by
  let q : Finset ℕ := {0, 1}
  have h0 : (0 : ℕ) ∈ q := by decide
  have he : q.erase 0 = {1} := erase_pair_eq_singleton (by decide)
  let e1 : (↑(q.erase 0) → Bool) ≃ Bool := finsetSingletonEquiv he
  let ρrest : Matrix (↑(q.erase 0) → Bool) (↑(q.erase 0) → Bool) ℂ :=
    (pureState ketPlus).reindex e1.symm e1.symm
  let C : QuantumContext ℕ :=
    { declVars := {0, 1, 2}
      qvars := q
      qvars_subset := by decide
      state := embedState1 h0 (pureState ket1) ρrest
      isDensity := isDensityMatrix_embedState1 h0 isDensityMatrix_ket1
        (isDensityMatrix_reindex e1.symm (isDensityMatrix_pureState norm_ketPlus))
      classicalEnv := fun _ => none }
  refine ⟨C, (theorem_T1 (fun _ => none) 0 0 2 .nil .nil C (by simp [C]) h0 ?_).1⟩
  simp

/-- Unconditional non-degenerate witness for `theorem_T2` on a 2-qubit register `{0, 1}` with
spectator qubit `1` in superposition `|+⟩` and qubit `0` transforming from `|1⟩` to `|-⟩`. -/
theorem witness_T2 :
    ∃ (C C' : QuantumContext ℕ) (h0 : 0 ∈ C.qvars) (hq : C'.qvars = C.qvars)
      (ρ' : Matrix (↑(C.qvars.erase 0) → Bool) (↑(C.qvars.erase 0) → Bool) ℂ),
      IsDensityMatrix ρ' ∧
      C.state = embedState1 h0 (pureState ket1) ρ' ∧
      (eqpalgLTS (Gate := ℕ) (Var := ℕ) (ProcName := ℕ) (fun _ => none)).MTr
        ⟨.restrict (.par (.pref (.com (.qIn 0 2)) (.pref (.unit1 .hadamard 2) .nil))
            (.pref (.com (.qOut 0 0)) .nil)) [0], C⟩
        [.tau, .unitary1 .hadamard 0]
        ⟨.restrict (.par (Process.substVar 2 0 .nil) .nil) [0], C'⟩ ∧
      hq ▸ C'.state = embedState1 h0 (pureState ketMinus) ρ' := by
  let q : Finset ℕ := {0, 1}
  have h0 : (0 : ℕ) ∈ q := by decide
  have he : q.erase 0 = {1} := erase_pair_eq_singleton (by decide)
  let e1 : (↑(q.erase 0) → Bool) ≃ Bool := finsetSingletonEquiv he
  let ρ' : Matrix (↑(q.erase 0) → Bool) (↑(q.erase 0) → Bool) ℂ :=
    (pureState ketPlus).reindex e1.symm e1.symm
  have hρ' : IsDensityMatrix ρ' :=
    isDensityMatrix_reindex e1.symm (isDensityMatrix_pureState norm_ketPlus)
  let C : QuantumContext ℕ :=
    { declVars := {0, 1, 2}
      qvars := q
      qvars_subset := by decide
      state := embedState1 h0 (pureState ket1) ρ'
      isDensity := isDensityMatrix_embedState1 h0 isDensityMatrix_ket1 hρ'
      classicalEnv := fun _ => none }
  have hfresh :
      (0 : ℕ) ∉ (Process.pref (.com (.qIn (0 : ℕ) (2 : ℕ)))
        (.pref (.unit1 .hadamard 2) (.nil : Process ℕ ℕ ℕ))).freeQVars := by
    simp
  obtain ⟨C', _, _, hmtr, hq, hst⟩ :=
    theorem_T2 (fun _ => none) 0 0 2 .nil .nil C (by simp [C]) h0 hfresh ρ' rfl
  exact ⟨C, C', h0, hq, ρ', hρ', rfl, hmtr, hst⟩

/-- Unconditional non-degenerate witness for `theorem_T3` on a 3-qubit register `{0, 1, 2}` with
spectator qubit `2` in superposition `|+⟩`, transforming separable `|-⟩_0 ⊗ |1⟩_1` into the
entangled Bell state `|α₁₁⟩_{01}`. -/
theorem witness_T3 :
    ∃ (C C' : QuantumContext ℕ) (h0 : 0 ∈ C.qvars) (h1 : 1 ∈ C.qvars) (hq : C'.qvars = C.qvars)
      (γ' : Matrix (↑((C.qvars.erase 0).erase 1) → Bool)
        (↑((C.qvars.erase 0).erase 1) → Bool) ℂ),
      IsDensityMatrix γ' ∧
      C.state = embedState2 h0 h1 (by decide) (pureState ketMinus ⊗ₖ pureState ket1) γ' ∧
      (eqpalgLTS (Gate := ℕ) (Var := ℕ) (ProcName := ℕ) (fun _ => none)).MTr
        ⟨.restrict (.par (.pref (.com (.qIn 0 3)) (.pref (.unit2 .cnot 3 1) .nil))
            (.pref (.com (.qOut 0 0)) .nil)) [0], C⟩
        [.tau, .unitary2 .cnot 0 1]
        ⟨.restrict (.par (Process.substVar 3 0 .nil) .nil) [0], C'⟩ ∧
      hq ▸ C'.state = embedState2 h0 h1 (by decide) (pureState ketAlpha11) γ' := by
  let q : Finset ℕ := {0, 1, 2}
  have h0 : (0 : ℕ) ∈ q := by decide
  have h1 : (1 : ℕ) ∈ q := by decide
  have he : (q.erase 0).erase 1 = {2} :=
    erase_triple_eq_singleton (by decide) (by decide) (by decide)
  let e1 : (↑((q.erase 0).erase 1) → Bool) ≃ Bool := finsetSingletonEquiv he
  let γ' : Matrix (↑((q.erase 0).erase 1) → Bool) (↑((q.erase 0).erase 1) → Bool) ℂ :=
    (pureState ketPlus).reindex e1.symm e1.symm
  have hγ' : IsDensityMatrix γ' :=
    isDensityMatrix_reindex e1.symm (isDensityMatrix_pureState norm_ketPlus)
  let C : QuantumContext ℕ :=
    { declVars := {0, 1, 2, 3}
      qvars := q
      qvars_subset := by decide
      state := embedState2 h0 h1 (by decide) (pureState ketMinus ⊗ₖ pureState ket1) γ'
      isDensity := isDensityMatrix_embedState2 h0 h1 (by decide)
        (isDensityMatrix_kronecker isDensityMatrix_ketMinus isDensityMatrix_ket1) hγ'
      classicalEnv := fun _ => none }
  have hfresh :
      (0 : ℕ) ∉ (Process.pref (.com (.qIn (0 : ℕ) (3 : ℕ)))
        (.pref (.unit2 .cnot 3 1) (.nil : Process ℕ ℕ ℕ))).freeQVars := by
    simp
  obtain ⟨C', _, _, hmtr, ⟨hq, hst⟩, _, _⟩ :=
    theorem_T3 (fun _ => none) 0 0 3 1 .nil .nil C
      (by simp [C]) h0 h1 (by decide) (by decide) hfresh γ' rfl
  exact ⟨C, C', h0, h1, hq, γ', hγ', rfl, hmtr, hst⟩

/-- Non-trivial complex superposition qubit `(3/5)|0⟩ + (4/5)i|1⟩` used as a non-degenerate
teleportation witness. -/
noncomputable def witnessComplexQubit : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b => if b then (4 / 5 : ℂ) * Complex.I else (3 / 5 : ℂ)

/-- `witnessComplexQubit` has unit norm `‖(3/5)|0⟩ + (4/5)i|1⟩‖ = 1`. -/
theorem norm_witnessComplexQubit : ‖witnessComplexQubit‖ = 1 := by
  have hsq : ‖witnessComplexQubit‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp [witnessComplexQubit, Complex.norm_I]
    norm_num
  nlinarith [norm_nonneg witnessComplexQubit]

/-- Unconditional non-degenerate witness for `qcomProc_teleport_exec`: teleports the genuinely
complex superposition `(3/5)|0⟩ + (4/5)i|1⟩` across every Bell measurement outcome `(b₁, b₂)`. -/
theorem witness_teleport_complex_qubit (b₁ b₂ : Bool) :
    ∃ C_final : QuantumContext ℕ,
      C_final.classicalEnv 5 = some (if b₁ then 1 else 0) ∧
      C_final.classicalEnv 6 = some (if b₂ then 1 else 0) ∧
      ∃ hq : C_final.qvars = ({0, 1, 2} : Finset ℕ),
        reducedQubit (by decide : (2 : ℕ) ∈ ({0, 1, 2} : Finset ℕ)) (hq ▸ C_final.state) =
          pureState witnessComplexQubit := by
  obtain ⟨C_final, _, hr, hs, hq, hred⟩ :=
    qcomProc_teleport_exec (Gate := ℕ) (Var := ℕ) (ProcName := ℕ) (fun _ => none) 0 1
      (x := 0) (y := 1) (z := 2) (p := 3) (q := 4) (r := 5) (s := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      witnessComplexQubit norm_witnessComplexQubit b₁ b₂
  exact ⟨C_final, hr, hs, hq, hred⟩

/-- Unconditional concrete witness for the `C-COM` Formalization Note: when `f(1) = none` and
`v = 1`, literal unchanged-context `StrictCComStep` cannot fire, whereas `Tr.cComL` succeeds and
updates `f(1) = some 1` without altering the quantum state. -/
theorem witness_strictCCom_blocked :
    ∃ (C : QuantumContext ℕ),
      ¬ StrictCComStep (Gate := ℕ) (Var := ℕ) (ProcName := ℕ) (fun _ => none)
          (.pref (.com (.cIn 0 1)) .nil) (.pref (.com (.cOut 0 (.val 1))) .nil) .nil .nil C ∧
      (eqpalgLTS (Gate := ℕ) (Var := ℕ) (ProcName := ℕ) (fun _ => none)).Tr
        ⟨.par (.pref (.com (.cIn 0 1)) .nil) (.pref (.com (.cOut 0 (.val 1))) .nil), C⟩
        .tau
        ⟨.par .nil .nil, C.updateClassical 1 1⟩ := by
  let e0 : (↑({0} : Finset ℕ) → Bool) ≃ Bool := finsetSingletonEquiv rfl
  let C : QuantumContext ℕ :=
    { declVars := {0, 1}
      qvars := {0}
      qvars_subset := by decide
      state := (pureState ketPlus).reindex e0.symm e0.symm
      isDensity := isDensityMatrix_reindex e0.symm (isDensityMatrix_pureState norm_ketPlus)
      classicalEnv := fun _ => none }
  refine ⟨C,
    strictCCom_blocked_when_env_differs (fun _ => none) 0 1 1 .nil .nil C (by simp [C]),
    Tr.cComL (Tr.cIn (by decide) (by decide)) (Tr.cOut (by simp))⟩

end Papers.arxiv_2001_04249
