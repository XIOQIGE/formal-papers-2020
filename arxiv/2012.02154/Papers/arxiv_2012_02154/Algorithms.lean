module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kartik Singhal, "Quantum Hoare Type
   Theory", arXiv:2012.02154v1, https://arxiv.org/abs/2012.02154v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.DeutschJozsa
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Register
public import Papers.arxiv_2012_02154.QHTT
import Papers.arxiv_2012_02154.Examples
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verified QHTT Algorithms: Deutsch's Algorithm and Fair Coin Toss (`arXiv:2012.02154`)

This module formalizes and verifies the remaining quantum programming examples from §3.3.4
(`fig:deutsch`, `main.tex:680-700`) and §4 (`main.tex:702-709`) of Kartik Singhal, *Quantum Hoare
Type Theory* (`arXiv:2012.02154`):

1. **Deutsch's algorithm** (§3.3.4, `fig:deutsch`, `main.tex:680-700`): higher-order black-box
   oracle specification `IsDeutschOracle`, canonical XOR oracle `deutschOracle`, verified QHTT
   program `deutschQST` distinguishing constant (`a =_q |0⟩`) vs balanced (`a =_q |1⟩`) functions,
   a sharpness counterexample (`deutsch_basis_subspace_spec_insufficient`) showing why relative-
   phase coherence is required in the oracle specification, and recall of
   `Cslib.Quantum.deutschJozsa_regProb_eq_bitVal`.
2. **Fair coin toss and uniformity** (§4, `main.tex:706-709`): `coinTossQST`, uniform Born
   measurement `coinToss_measure_uniform`, purified-measurement `uniformWithGhost` satisfaction
   `coinToss_purified_uniformWithGhost`, and sharpness distinction `ketPlus_pureState_ne_maxMixed`.

## Main definitions

* `Papers.arxiv_2012_02154.deutschOracleMatrix`, `deutschOracle`, `IsDeutschOracle`,
  `deutschQST`: higher-order Deutsch's algorithm and its canonical XOR oracle.
* `Papers.arxiv_2012_02154.coinTossQST`: fair quantum coin toss.

## Main results

* `Papers.arxiv_2012_02154.isDeutschOracle_deutschOracle`, `deutschOracle_on_plus_minus`:
  canonical oracle soundness and phase-kickback identity.
* `Papers.arxiv_2012_02154.deutschQST_constant`, `deutschQST_balanced`,
  `deutsch_basis_subspace_spec_insufficient`, `deutsch_cslib_recall`: Deutsch's algorithm
  verification, specification sharpness, and upstream query-complexity recall.
* `Papers.arxiv_2012_02154.coinToss_measure_uniform`, `coinToss_purified_uniformWithGhost`,
  `ketPlus_pureState_ne_maxMixed`: coin-toss uniformity analysis and coherence sharpness.
-/

public section

namespace Papers.arxiv_2012_02154

open Matrix Finset Cslib.Quantum
open scoped Kronecker

/-! ### Section 3.3.4: Deutsch's Algorithm (`fig:deutsch`, `main.tex:680-700`) -/

section DeutschAlgorithm

/-- Canonical unitary XOR oracle `U_f : |x, y⟩ ↦ |x, y ⊕ f(x)⟩` for any `f : Bool → Bool`
(`fig:deutsch`, `main.tex:681, 692-694`). -/
noncomputable def deutschOracleMatrix (f : Bool → Bool) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun p q => if p.1 = q.1 ∧ p.2 = (q.2 ^^ f q.1) then 1 else 0

/-- The canonical Deutsch XOR oracle matrix `deutschOracleMatrix f` is Hermitian. -/
theorem deutschOracleMatrix_isHermitian (f : Bool → Bool) :
    (deutschOracleMatrix f).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases f false <;> cases f true <;>
    simp [conjTranspose_apply, deutschOracleMatrix]

/-- The canonical Deutsch XOR oracle matrix `deutschOracleMatrix f` is an involution. -/
theorem deutschOracleMatrix_mul_self (f : Bool → Bool) :
    deutschOracleMatrix f * deutschOracleMatrix f = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases hf0 : f false <;> cases hf1 : f true <;>
    simp [Matrix.mul_apply, deutschOracleMatrix, Fintype.sum_prod_type, hf0, hf1]

/-- Unitary group element for the canonical Deutsch XOR oracle `U_f` (`main.tex:681`). -/
noncomputable def deutschOracle (f : Bool → Bool) : unitaryGroup (Bool × Bool) ℂ :=
  ⟨deutschOracleMatrix f,
    (deutschOracleMatrix_isHermitian f).mem_unitaryGroup_of_mul_self
      (deutschOracleMatrix_mul_self f)⟩

/-- Higher-order QHTT oracle specification (`main.tex:681`): a black-box unitary `U` realizes
`f : Bool → Bool` iff it acts on computational-basis states as `|x, y⟩ ↦ θ |x, y ⊕ f(x)⟩` for
a single global phase `θ ∈ ℂ` (`‖θ‖ = 1`). -/
def IsDeutschOracle (f : Bool → Bool) (U : unitaryGroup (Bool × Bool) ℂ) : Prop :=
  ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ x y : Bool, unitaryEquiv U (ket (x, y)) = θ • ket (x, y ^^ f x)

/-- The canonical XOR oracle `deutschOracle f` satisfies `IsDeutschOracle f`. -/
theorem isDeutschOracle_deutschOracle (f : Bool → Bool) :
    IsDeutschOracle f (deutschOracle f) := by
  refine ⟨1, norm_one, fun x y => ?_⟩
  ext ⟨a, b⟩
  simp only [unitaryEquiv_apply, mulVec, dotProduct, deutschOracle, deutschOracleMatrix, ket_apply,
    one_smul]
  rw [Finset.sum_eq_single (x, y)]
  · cases a <;> cases b <;> cases x <;> cases y <;> cases f false <;> cases f true <;> simp
  · intro p _ hp; simp [hp]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Phase-kickback action of any black-box Deutsch oracle** on `|+⟩ ⊗ |-⟩`:
`U_f (|+⟩ ⊗ |-⟩) = θ (-1)^{f(0)} • (H |f(0) ⊕ f(1)⟩ ⊗ |-⟩)` (`main.tex:683`). -/
theorem deutschOracle_on_plus_minus {f : Bool → Bool} {U : unitaryGroup (Bool × Bool) ℂ}
    (hU : IsDeutschOracle f U) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      unitaryEquiv (onFirst gateH) (unitaryEquiv U (prodState ketPlus ketMinus)) =
        c • prodState (ket (f false ^^ f true)) ketMinus := by
  obtain ⟨θ, hθ, hket⟩ := hU
  have hlin : prodState ketPlus ketMinus =
      (1 / 2 : ℂ) • (ket (false, false) - ket (false, true) +
        ket (true, false) - ket (true, true)) := by
    have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext ⟨a, b⟩
    simp only [prodState_apply, ketPlus_apply, ketMinus_apply, WithLp.ofLp_smul, WithLp.ofLp_add,
      WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, ket_apply, smul_eq_mul]
    cases a <;> cases b <;> simp [hs]
  refine ⟨if f false then -θ else θ, by cases f false <;> simp [hθ], ?_⟩
  rw [hlin, map_smul, map_sub, map_add, map_sub, hket, hket, hket, hket,
    map_smul, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul]
  ext ⟨a, b⟩
  simp only [unitaryEquiv_apply, coe_onFirst, gateH_coe, kronecker_one_mulVec_apply,
    Gate.hadamardMatrix_mulVec, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, ket_apply, prodState_apply,
    ketMinus_apply]
  cases a <;> cases b <;> cases f false <;> cases f true <;> simp <;> ring

/-- **Higher-order QHTT Deutsch's algorithm (`fig:deutsch`, `main.tex:680-700`)**: takes any
black-box unitary oracle `U` satisfying `IsDeutschOracle f U` (without inspecting `f`), prepares
`|0⟩` and `|1⟩`, applies `H ⊗ H`, applies `U`, and applies `H` to the first qubit, statically
certifying `a =_q |f(0) ⊕ f(1)⟩`. -/
noncomputable def deutschQST {V : Type*} [Fintype V] [DecidableEq V]
    (f : Bool → Bool) (U : unitaryGroup (Bool × Bool) ℂ) (hU : IsDeutschOracle f U) :
    QST V ((V ⊕ Unit) ⊕ Unit) (((V ⊕ Unit) ⊕ Unit) × ((V ⊕ Unit) ⊕ Unit)) ⊤
      (fun ab => stateEq1 ab.1 (ket (f false ^^ f true))) := by
  let step1 := QST.init false (⊤ : QProp V)
  let step2 := QST.apply1 (Sum.inr () : V ⊕ Unit) gateH
    (memSubspace Function.Embedding.inl ⊤ ⊓ stateEq1 (Sum.inr ()) ket0)
  have hstep2 : unitaryImage (place1 (Sum.inr () : V ⊕ Unit) gateH)
      (memSubspace Function.Embedding.inl ⊤ ⊓ stateEq1 (Sum.inr ()) ket0) ≤
      stateEq1 (Sum.inr ()) ketPlus := by
    rw [memSubspace_top, top_inf_eq, unitaryImage_place1_stateEq1, gateH_ket0]
  let step3 := QST.init true (stateEq1 (Sum.inr () : V ⊕ Unit) ketPlus)
  let step4 := QST.apply1 (Sum.inr () : (V ⊕ Unit) ⊕ Unit) gateH
    (memSubspace Function.Embedding.inl (stateEq1 (Sum.inr ()) ketPlus) ⊓
      stateEq1 (Sum.inr ()) ket1)
  have hstep4 : unitaryImage (place1 (Sum.inr () : (V ⊕ Unit) ⊕ Unit) gateH)
      (memSubspace Function.Embedding.inl (stateEq1 (Sum.inr ()) ketPlus) ⊓
        stateEq1 (Sum.inr ()) ket1) ≤
      stateEq2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr
        (prodState ketPlus ketMinus) := by
    rw [← stateEq1_inf_stateEq1_eq_stateEq2 Sum.inl_ne_inr ketPlus_ne_zero]
    rw [unitaryImage_inf, unitaryImage_place1_stateEq1, gateH_ket1]
    refine inf_le_inf ?_ le_rfl
    have hle := memSubspace_inl_stateEq1 (Sum.inr () : V ⊕ Unit) ketPlus
    calc unitaryImage (place1 (Sum.inr () : (V ⊕ Unit) ⊕ Unit) gateH)
          (memSubspace Function.Embedding.inl (stateEq1 (Sum.inr ()) ketPlus))
        ≤ unitaryImage (place1 (Sum.inr () : (V ⊕ Unit) ⊕ Unit) gateH)
            (stateEq1 (Sum.inl (Sum.inr ())) ketPlus) := unitaryImage_mono _ hle
      _ = stateEq1 (Sum.inl (Sum.inr ())) ketPlus :=
            unitaryImage_place1_stateEq1_ne Sum.inl_ne_inr gateH ketPlus
  let step5 := QST.apply2 (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) (Sum.inr ())
    Sum.inl_ne_inr U
    (stateEq2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr (prodState ketPlus ketMinus))
  let step6 := QST.apply1 (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) gateH
    (unitaryImage (place2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr U)
      (stateEq2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr (prodState ketPlus ketMinus)))
  have hstep6 :
      unitaryImage (place1 (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) gateH)
        (unitaryImage (place2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr U)
          (stateEq2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr
            (prodState ketPlus ketMinus))) ≤
      stateEq1 (Sum.inl (Sum.inr ())) (ket (f false ^^ f true)) := by
    rw [unitaryImage_place2_stateEq2]
    have hp1 : place1 (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) gateH =
        place2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr (onFirst gateH) := by
      ext y x
      rw [place1_apply, place2_apply, coe_onFirst, kroneckerMap_apply, Matrix.one_apply]
      by_cases h1 : ∀ v, v ≠ (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) → y v = x v
      · have h2 : ∀ v, v ≠ (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) → v ≠ Sum.inr () →
            y v = x v := fun v hv _ => h1 v hv
        have hr : y (Sum.inr ()) = x (Sum.inr ()) := h1 (Sum.inr ()) Sum.inr_ne_inl
        simp only [eq_true h1, eq_true h2, ↓reduceIte, hr, mul_one]
      · by_cases h2 : ∀ v, v ≠ (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) → v ≠ Sum.inr () →
            y v = x v
        · have hr : y (Sum.inr ()) ≠ x (Sum.inr ()) := by
            intro heq
            apply h1
            intro v hv
            by_cases hvr : v = Sum.inr ()
            · subst hvr; exact heq
            · exact h2 v hv hvr
          simp only [eq_false h1, eq_true h2, ↓reduceIte, hr, mul_zero]
        · simp only [eq_false h1, eq_false h2, ↓reduceIte]
    rw [hp1, unitaryImage_place2_stateEq2]
    obtain ⟨c, _, hc⟩ := deutschOracle_on_plus_minus hU
    rw [hc]
    have hsmul : stateEq2 (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) (Sum.inr ()) Sum.inl_ne_inr
        (c • prodState (ket (f false ^^ f true)) ketMinus) ≤
        stateEq2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr
          (prodState (ket (f false ^^ f true)) ketMinus) := by
      intro Ψ hΨ
      rw [mem_stateEq2_iff, mem_stateEq_iff] at hΨ ⊢
      obtain ⟨χ, rfl⟩ := hΨ
      refine ⟨c • χ, ?_⟩
      ext z
      rw [embedProd_apply, embedProd_apply]
      simp only [unit2State_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      ring
    refine hsmul.trans ?_
    rw [← stateEq1_inf_stateEq1_eq_stateEq2 Sum.inl_ne_inr
      (by intro h0; have := congrArg (fun v => v.ofLp (f false ^^ f true)) h0; simp at this)]
    exact inf_le_left
  exact QST.bind step1 fun _ =>
    QST.bind (QST.conseq le_rfl step2 (fun _ => hstep2)) fun _ =>
    QST.bind step3 fun _ =>
    QST.bind (QST.conseq le_rfl step4 (fun _ => hstep4)) fun _ =>
    QST.bind step5 fun _ =>
    QST.bind (QST.conseq le_rfl step6 (fun _ => hstep6)) fun _ =>
    QST.ret (Sum.inl (Sum.inr ()), Sum.inr ()) le_rfl

/-- **Deutsch's algorithm on constant functions (`main.tex:683`)**: when `f false = f true`, the
first output qubit satisfies `a =_q |0⟩`. -/
theorem deutschQST_constant {V : Type*} [Fintype V] [DecidableEq V]
    {f : Bool → Bool} (hconst : f false = f true)
    (U : unitaryGroup (Bool × Bool) ℂ) (hU : IsDeutschOracle f U) (Ψ : QState V) :
    (deutschQST f U hU).eval Ψ ∈ stateEq1 (deutschQST f U hU).val.1 ket0 := by
  have h := (deutschQST f U hU).spec Ψ Submodule.mem_top
  simpa [hconst] using h

/-- **Deutsch's algorithm on balanced functions (`main.tex:683`)**: when `f false ≠ f true`, the
first output qubit satisfies `a =_q |1⟩`. -/
theorem deutschQST_balanced {V : Type*} [Fintype V] [DecidableEq V]
    {f : Bool → Bool} (hbal : f false ≠ f true)
    (U : unitaryGroup (Bool × Bool) ℂ) (hU : IsDeutschOracle f U) (Ψ : QState V) :
    (deutschQST f U hU).eval Ψ ∈ stateEq1 (deutschQST f U hU).val.1 ket1 := by
  have h := (deutschQST f U hU).spec Ψ Submodule.mem_top
  have hxor : (f false ^^ f true) = true := by
    cases hf0 : f false <;> cases hf1 : f true <;> simp_all
  simpa [hxor] using h

/-- **Sharpness of the higher-order oracle specification (`main.tex:681`)**:
requiring only four separate subspace triples `∀ x y, U |x, y⟩ ∈ span {|x, y ⊕ f(x)⟩}` (which
permits basis-dependent relative phases) is strictly too weak for Deutsch's algorithm: for the
constant function `f = fun _ => false`, the unitary `U = Z ⊗ I` satisfies all four basis-state
subspace triples yet causes Deutsch's circuit `(H ⊗ I) U (|+⟩ ⊗ |-⟩)` to output `|1⟩ ⊗ |-⟩`
instead of `|0⟩ ⊗ |-⟩`. -/
theorem deutsch_basis_subspace_spec_insufficient :
    let f : Bool → Bool := fun _ => false
    let U : unitaryGroup (Bool × Bool) ℂ := onFirst gateZ
    (∀ x y : Bool, unitaryEquiv U (ket (x, y)) ∈
        Submodule.span ℂ ({ket (x, y ^^ f x)} : Set (EuclideanSpace ℂ (Bool × Bool)))) ∧
      unitaryEquiv (onFirst gateH) (unitaryEquiv U (prodState ketPlus ketMinus)) =
        prodState ket1 ketMinus := by
  intro f U
  constructor
  · intro x y
    rw [Submodule.mem_span_singleton]
    refine ⟨if x then -1 else 1, ?_⟩
    ext ⟨a, b⟩
    simp only [U, f, unitaryEquiv_apply, coe_onFirst, gateZ_coe, kronecker_one_mulVec_apply,
      pauliZ_mulVec, ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Bool.bne_false]
    cases x <;> cases y <;> cases a <;> cases b <;> simp
  · have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext ⟨a, b⟩
    simp only [U, unitaryEquiv_apply, coe_onFirst, gateH_coe, gateZ_coe,
      kronecker_one_mulVec_apply, Gate.hadamardMatrix_mulVec, pauliZ_mulVec,
      prodState_apply, ketPlus_apply, ketMinus_apply, ket1_apply]
    cases a <;> cases b <;> simp [hs] <;> ring

/-- Direct recall of upstream `Cslib.Quantum.deutschJozsa_regProb_eq_bitVal` specialized to
1-bit Deutsch (`N = 2`, `K = Unit`). -/
theorem deutsch_cslib_recall (e : Fin 2 ≃ (Unit → Bool)) {F : (Fin 2 → Bool) → Bool}
    (hF : Cslib.QueryComplexity.SolvesDeutschJozsa F) {x : Fin 2 → Bool}
    (hx : (∃ c, x = fun _ => c) ∨ Cslib.BitString.IsBalanced x) :
    Cslib.Quantum.regProb
      (Cslib.Quantum.run (Cslib.Quantum.bernsteinVazirani e)
        (Cslib.Quantum.bernsteinVaziraniInit e) x 1) (e.symm 0) =
      Cslib.BitString.bitVal ℝ (F x) :=
  Cslib.Quantum.deutschJozsa_regProb_eq_bitVal e hF hx

end DeutschAlgorithm

/-! ### Section 4: Fair Coin Toss and Uniformity Limitation (`main.tex:706-709`) -/

section CoinToss

/-- **Fair quantum coin toss (`main.tex:706-708`)**: initializes a qubit to `|0⟩` and applies `H`,
statically certifying `q =_q |+⟩`. -/
noncomputable def coinTossQST {V : Type*} [Fintype V] [DecidableEq V] :
    QST V (V ⊕ Unit) (V ⊕ Unit) ⊤ (fun q => stateEq1 q ketPlus) :=
  QST.bind (QST.init false (⊤ : QProp V)) fun _ =>
    QST.bind (QST.conseq le_rfl (QST.apply1 (Sum.inr () : V ⊕ Unit) gateH _) (fun _ => by
      rw [memSubspace_top, top_inf_eq, unitaryImage_place1_stateEq1, gateH_ket0])) fun _ =>
    QST.ret (Sum.inr ()) le_rfl

/-- Measuring `|+⟩` in the computational basis produces the exact uniform distribution on `Bool`
(`main.tex:706`). -/
theorem coinToss_measure_uniform :
    measure ketPlus norm_ketPlus = Cslib.Probability.PMF.uniformOfFintype Bool := by
  ext b
  rw [measure_apply, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool]
  simp [ketPlus_apply]

/-- After isometric measurement purification (`CX` copying `|+⟩` into a fresh entangled ghost
qubit `e` initialized to `|0⟩`), the joint state `(q, e)` is `|β₀₀⟩`, which satisfies Unruh's
`uniform(q)` predicate (`uniformWithGhost`, `main.tex:474, 706`). -/
theorem coinToss_purified_uniformWithGhost :
    unit2State (unitaryEquiv gateCX (prodState ketPlus ket0)) ∈
      uniformWithGhost (singleEmb (0 : Fin 2)) (singleEmb (1 : Fin 2))
        (disjoint_range_singleEmb (by decide : (0 : Fin 2) ≠ 1)) := by
  rw [gateCX_ketPlus_ket0, mem_uniformWithGhost_iff, mem_stateEq_iff]
  refine ⟨WithLp.toLp 2 fun _ => 1, ?_⟩
  ext x
  rw [unit2State_apply, embedProd_apply, maxEntangledReg_apply]
  have hcomp : ((x ∘ pairEmb (singleEmb (0 : Fin 2)) (singleEmb (1 : Fin 2))
      (disjoint_range_singleEmb (by decide : (0 : Fin 2) ≠ 1))) ∘ Sum.inl,
      (x ∘ pairEmb (singleEmb (0 : Fin 2)) (singleEmb (1 : Fin 2))
        (disjoint_range_singleEmb (by decide : (0 : Fin 2) ≠ 1))) ∘ Sum.inr) =
      (fun _ => x 0, fun _ => x 1) := by
    ext <;> simp
  rw [hcomp, bell00_apply, maxEntangled_apply]
  have hiff : ((fun _ : Unit => x 0) = (fun _ : Unit => x 1)) ↔ x 0 = x 1 := by
    constructor
    · intro h; exact congrFun h ()
    · intro h; funext _; exact h
  rw [if_congr hiff.symm rfl rfl]
  simp

/-- **Sharpness remark (`main.tex:474, 706`)**: before measurement decoherence, the pure coherent
superposition `|+⟩` has density matrix `|+⟩⟨+| ≠ (1/2) I` (off-diagonal coherence `1/2 ≠ 0`),
distinguishing `q =_q |+⟩` from the maximally mixed uniform state characterized by Unruh's
entangled-ghost predicate `uniform(q)`. -/
theorem ketPlus_pureState_ne_maxMixed :
    pureState ketPlus ≠ ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) := by
  intro h
  have h01 := congrFun (congrFun h false) true
  simp only [pureState_apply, ketPlus_apply, Matrix.smul_apply, Matrix.one_apply,
    Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_zero, Complex.star_def,
    Complex.conj_ofReal] at h01
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hsq] at h01
  norm_num at h01

end CoinToss

end Papers.arxiv_2012_02154
