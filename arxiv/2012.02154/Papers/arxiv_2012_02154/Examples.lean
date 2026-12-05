module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kartik Singhal, "Quantum Hoare Type
   Theory", arXiv:2012.02154, https://arxiv.org/abs/2012.02154. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Teleportation
public import Papers.arxiv_2012_02154.QHTT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verified QHTT Examples: Bell States and Quantum Teleportation (`arXiv:2012.02154`)

This module formalizes and verifies the Bell-state and quantum teleportation examples from §3.3.1–
§3.3.3 (`main.tex:600-679`) of Kartik Singhal, *Quantum Hoare Type Theory* (`arXiv:2012.02154`),
both in our QHTT monad `QST` / syntactic typing calculus `QCompTyping` and linked to upstream
`Cslib.Quantum` circuit and measurement theorems (Deutsch's algorithm and the coin-toss analysis
live in `Papers.arxiv_2012_02154.Algorithms`):

1. **Bell state preparation** (§3.3.1, `fig:bell00`, `main.tex:600-625`): `bell00QST` in any
   ambient register context `V`, syntactic derivation `bell00Comp_typing`, and 2-gate
   `Cslib.Quantum.Circuit` verification `bell00Circuit_run`.
2. **Quantum teleportation** (§3.3.2, `fig:teleport`, `main.tex:626-653`): `teleportQST`
   composing `bell00QST`, `CX`, `H`, ghost-purified `meas`, and ghost-controlled `X`/`Z`,
   certified for arbitrary unknown qubit `ψ` (`b =_q ψ ∧ class(q) ∧ class(a)`) and for half of an
   arbitrary entangled state `Ψ` (`teleportQST_entangled`), plus Born-rule recalls of
   `Cslib.Quantum.teleportation` and `Cslib.Quantum.teleportation_entangled`.
3. **Modular teleportation with classical control** (§3.3.3, `main.tex:654-679`): `aliceQST`
   (with entangled ghost `e`, certifying the exact 3-qubit state `Cslib.Quantum.teleportState ψ` on
   `(e_x, e_y, e)` plus `class(q)` and `class(a)`), `bobQST` (with classical `if-then-else`), and
   compositional verification `modularTeleport_correct`.

## Main definitions

* `Papers.arxiv_2012_02154.bell00QST`, `bell00Comp`, `bell00Circuit`: Bell-pair preparation.
* `Papers.arxiv_2012_02154.teleportIso`, `teleportQST`: monolithic QHTT teleportation.
* `Papers.arxiv_2012_02154.tripleEmb`, `unit3State`, `aliceIso`, `aliceQST`, `bobQST`: modular
  Alice and Bob teleportation components.

## Main results

* `Papers.arxiv_2012_02154.bell00Comp_typing`, `bell00Circuit_run`: Bell-pair derivations.
* `Papers.arxiv_2012_02154.teleportIso_apply`, `teleportQST_classical`, `teleportQST_entangled`:
  QHTT teleportation correctness (pure and entangled) and classicality of consumed qubits.
* `Papers.arxiv_2012_02154.aliceIso_spec`, `modularTeleport_correct`: compositional modular
  teleportation proved directly from the `bell00QST`, `aliceQST`, and `bobQST` specifications.
-/

public section

namespace Papers.arxiv_2012_02154

open Matrix Finset Cslib.Quantum
open scoped Kronecker

/-! ### Helper Lemmas on Embedding Composition and State Preservation -/

/-- Lifting a single-qubit state predicate `stateEq1 q ψ` along `Function.Embedding.inl` implies
`stateEq1 (Sum.inl q) ψ` in the extended register `V ⊕ Unit`. -/
theorem memSubspace_inl_stateEq1 {V : Type*} [Fintype V] [DecidableEq V]
    (q : V) (ψ : EuclideanSpace ℂ Bool) :
    memSubspace (Function.Embedding.inl : V ↪ V ⊕ Unit) (stateEq1 q ψ) ≤
      stateEq1 (Sum.inl q : V ⊕ Unit) ψ := by
  intro Ψ hΨ
  rw [mem_memSubspace_iff] at hΨ
  rw [mem_stateEq1_iff, stateEq_eq_memSubspace, mem_memSubspace_iff]
  intro r
  let r_unit : {v : V ⊕ Unit // ¬∃ i : V, Function.Embedding.inl i = v} → Bool :=
    fun v => r ⟨v.1, by
      rintro ⟨_, h⟩
      simp only [singleEmb_apply] at h
      exact v.2 ⟨q, h⟩⟩
  let r_V : {v : V // ¬∃ i : Unit, singleEmb q i = v} → Bool :=
    fun v => r ⟨Sum.inl v.1, by
      rintro ⟨_, h⟩
      simp only [singleEmb_apply] at h
      exact v.2 ⟨(), by simp [singleEmb_apply, Sum.inl.inj h]⟩⟩
  have h1 := hΨ r_unit
  rw [mem_stateEq1_iff, stateEq_eq_memSubspace, mem_memSubspace_iff] at h1
  have h2 := h1 r_V
  have hslice_eq : regSlice (singleEmb (Sum.inl q : V ⊕ Unit)) r Ψ =
      regSlice (singleEmb q) r_V (regSlice Function.Embedding.inl r_unit Ψ) := by
    ext b
    rw [regSlice_apply, regSlice_apply, regSlice_apply]
    refine congrArg Ψ.ofLp (funext fun v => ?_)
    cases v with
    | inr u =>
      cases u
      have hnv1 : ¬∃ i : Unit, singleEmb (Sum.inl q : V ⊕ Unit) i = Sum.inr () := by
        rintro ⟨_, h⟩; simp only [singleEmb_apply] at h; exact Sum.inl_ne_inr h
      have hnv2 : ¬∃ i : V, Function.Embedding.inl i = (Sum.inr () : V ⊕ Unit) := by
        rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
      rw [splitRegEquiv_symm_apply_of_not _ _ _ _ hnv1,
        splitRegEquiv_symm_apply_of_not _ _ _ _ hnv2]
    | inl w =>
      have hw := splitRegEquiv_symm_apply_wire (Function.Embedding.inl : V ↪ V ⊕ Unit)
        ((splitRegEquiv (singleEmb q)).symm (b, r_V)) r_unit w
      simp only [Function.Embedding.inl_apply] at hw
      rw [hw]
      by_cases hwq : w = q
      · subst hwq
        have h1w := splitRegEquiv_symm_apply_wire (singleEmb (Sum.inl w : V ⊕ Unit)) b r ()
        have h2w := splitRegEquiv_symm_apply_wire (singleEmb w) b r_V ()
        simp only [singleEmb_apply] at h1w h2w
        rw [h1w, h2w]
      · have hnv1 : ¬∃ i : Unit, singleEmb (Sum.inl q : V ⊕ Unit) i = Sum.inl w := by
          rintro ⟨_, h⟩; simp only [singleEmb_apply] at h; exact hwq (Sum.inl.inj h).symm
        have hnv2 : ¬∃ i : Unit, singleEmb q i = w := by
          rintro ⟨_, h⟩; simp only [singleEmb_apply] at h; exact hwq h.symm
        rw [splitRegEquiv_symm_apply_of_not _ _ _ _ hnv1,
          splitRegEquiv_symm_apply_of_not _ _ _ _ hnv2]
  rwa [hslice_eq]

/-- The Hadamard basis state `|+⟩` is nonzero. -/
theorem ketPlus_ne_zero : ketPlus ≠ 0 := by
  intro h
  have h0 := congrArg (fun v => v.ofLp false) h
  rw [ketPlus_apply, WithLp.ofLp_zero, Pi.zero_apply] at h0
  exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (Complex.ofReal_eq_zero.mp h0)

/-! ### Section 3.3.1: Bell State Preparation (`fig:bell00`, `main.tex:600-625`) -/

section BellState

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **QHTT Bell state preparation (`main.tex:600-625`)**: works in any ambient register context
`V` preserving an arbitrary framed precondition `P : QProp V`, allocates two fresh qubits
`(a, b)`, applies `H` to `a` and `CX` to `(a, b)`, and statically certifies `(a, b) =_q |β₀₀⟩`. -/
noncomputable def bell00QST (P : QProp V) :
    QST V ((V ⊕ Unit) ⊕ Unit) (((V ⊕ Unit) ⊕ Unit) × ((V ⊕ Unit) ⊕ Unit)) P
      (fun _ =>
        memSubspace (Function.Embedding.inl.trans Function.Embedding.inl) P ⊓
          stateEq2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr bell00) := by
  -- Step 1: `a ← init 0` (`⊤` ⇝ `P_framed ∧ a =_q |0⟩`)
  let step1 := QST.init false P
  -- Step 2: `apply H to a` (`a =_q |0⟩` ⇝ `a =_q |+⟩`, framing `P`)
  let step2 := QST.apply1 (Sum.inr () : V ⊕ Unit) gateH
    (memSubspace Function.Embedding.inl P ⊓ stateEq1 (Sum.inr ()) ket0)
  have hstep2 : unitaryImage (place1 (Sum.inr () : V ⊕ Unit) gateH)
      (memSubspace Function.Embedding.inl P ⊓ stateEq1 (Sum.inr ()) ket0) ≤
      memSubspace Function.Embedding.inl P ⊓ stateEq1 (Sum.inr ()) ketPlus := by
    rw [unitaryImage_inf, unitaryImage_place1_stateEq1, gateH_ket0,
      unitaryImage_place1_memSubspace_disjoint]
    rintro ⟨_, h⟩
    exact Sum.inl_ne_inr h
  -- Step 3: `b ← init 0` (`a =_q |+⟩` ⇝ `a =_q |+⟩ ∧ b =_q |0⟩` ⇔ `(a, b) =_q |+⟩ ⊗ |0⟩`)
  let step3 := QST.init false (memSubspace Function.Embedding.inl P ⊓ stateEq1 (Sum.inr ()) ketPlus)
  have hstep3 :
      memSubspace Function.Embedding.inl
          (memSubspace Function.Embedding.inl P ⊓ stateEq1 (Sum.inr ()) ketPlus) ⊓
        stateEq1 (Sum.inr () : (V ⊕ Unit) ⊕ Unit) ket0 ≤
      memSubspace (Function.Embedding.inl.trans Function.Embedding.inl) P ⊓
        stateEq2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr (prodState ketPlus ket0) := by
    intro Ψ ⟨hleft, hb⟩
    rw [memSubspace_inf] at hleft
    refine ⟨?_, ?_⟩
    · have hP : Ψ ∈ memSubspace Function.Embedding.inl (memSubspace Function.Embedding.inl P) :=
        hleft.1
      rw [SetLike.mem_coe, mem_memSubspace_iff]
      rw [mem_memSubspace_iff] at hP
      intro r
      let r1 : {v : (V ⊕ Unit) ⊕ Unit // ¬∃ i : V ⊕ Unit, Function.Embedding.inl i = v} → Bool :=
        fun v => r ⟨v.1, by rintro ⟨w, hw⟩; exact v.2 ⟨Sum.inl w, hw⟩⟩
      let r2 : {v : V ⊕ Unit // ¬∃ i : V, Function.Embedding.inl i = v} → Bool :=
        fun v => r ⟨Sum.inl v.1, by rintro ⟨w, hw⟩; exact v.2 ⟨w, Sum.inl.inj hw⟩⟩
      have h1 := (mem_memSubspace_iff _ _ _).mp (hP r1) r2
      have hslice : regSlice (Function.Embedding.inl.trans Function.Embedding.inl) r Ψ =
          regSlice Function.Embedding.inl r2 (regSlice Function.Embedding.inl r1 Ψ) := by
        ext x
        rw [regSlice_apply, regSlice_apply, regSlice_apply]
        refine congrArg Ψ.ofLp (funext fun z => ?_)
        cases z with
        | inr u =>
          cases u
          have hn1 : ¬∃ w : V, (Function.Embedding.inl.trans Function.Embedding.inl) w =
              (Sum.inr () : (V ⊕ Unit) ⊕ Unit) := by
            rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
          have hn2 : ¬∃ w : V ⊕ Unit, Function.Embedding.inl w =
              (Sum.inr () : (V ⊕ Unit) ⊕ Unit) := by
            rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
          rw [splitRegEquiv_symm_apply_of_not _ _ _ _ hn1,
            splitRegEquiv_symm_apply_of_not _ _ _ _ hn2]
        | inl z1 =>
          have hz := splitRegEquiv_symm_apply_wire
            (Function.Embedding.inl : V ⊕ Unit ↪ (V ⊕ Unit) ⊕ Unit)
            ((splitRegEquiv Function.Embedding.inl).symm (x, r2)) r1 z1
          simp only [Function.Embedding.inl_apply] at hz
          rw [hz]
          cases z1 with
          | inr u =>
            cases u
            have hn1 : ¬∃ w : V, (Function.Embedding.inl.trans Function.Embedding.inl) w =
                (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) := by
              rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Sum.inl.inj h)
            have hn2 : ¬∃ w : V, Function.Embedding.inl w = (Sum.inr () : V ⊕ Unit) := by
              rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
            rw [splitRegEquiv_symm_apply_of_not _ _ _ _ hn1,
              splitRegEquiv_symm_apply_of_not _ _ _ _ hn2]
          | inl w =>
            have h1w := splitRegEquiv_symm_apply_wire
              (Function.Embedding.inl.trans Function.Embedding.inl : V ↪ (V ⊕ Unit) ⊕ Unit) x r w
            have h2w := splitRegEquiv_symm_apply_wire (Function.Embedding.inl : V ↪ V ⊕ Unit)
              x r2 w
            exact h1w.trans h2w.symm
      rwa [hslice]
    · rw [← stateEq1_inf_stateEq1_eq_stateEq2 Sum.inl_ne_inr ketPlus_ne_zero]
      exact ⟨memSubspace_inl_stateEq1 (Sum.inr ()) ketPlus hleft.2, hb⟩
  -- Step 4: `apply CX to (a, b)` (`(a, b) =_q |+⟩ ⊗ |0⟩` ⇝ `(a, b) =_q |β₀₀⟩`)
  let step4 := QST.apply2 (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) (Sum.inr ())
    Sum.inl_ne_inr gateCX
    (memSubspace (Function.Embedding.inl.trans Function.Embedding.inl) P ⊓
      stateEq2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr (prodState ketPlus ket0))
  have hstep4 :
      unitaryImage (place2 (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) (Sum.inr ())
          Sum.inl_ne_inr gateCX)
        (memSubspace (Function.Embedding.inl.trans Function.Embedding.inl) P ⊓
          stateEq2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr (prodState ketPlus ket0)) ≤
      memSubspace (Function.Embedding.inl.trans Function.Embedding.inl) P ⊓
        stateEq2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr bell00 := by
    rw [unitaryImage_inf, unitaryImage_place2_stateEq2, gateCX_ketPlus_ket0,
      unitaryImage_place2_memSubspace_disjoint]
    · rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Sum.inl.inj h)
    · rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
  exact QST.bind step1 fun _ =>
    QST.bind (QST.conseq le_rfl step2 (fun _ => hstep2)) fun _ =>
    QST.bind (QST.conseq le_rfl step3 (fun _ => hstep3)) fun _ =>
    QST.bind (QST.conseq le_rfl step4 (fun _ => hstep4)) fun _ =>
    QST.ret (Sum.inl (Sum.inr ()), Sum.inr ()) le_rfl

/-- Explicit amplitude formula for `bell00QST`: appends `|β₀₀⟩` to any input `Ψ : QState V`. -/
theorem bell00QST_eval_apply (P : QProp V) (Ψ : QState V) (z : (V ⊕ Unit) ⊕ Unit → Bool) :
    ((bell00QST P).eval Ψ).ofLp z =
      Ψ.ofLp (fun v => z (Sum.inl (Sum.inl v))) *
        bell00.ofLp (z (Sum.inl (Sum.inr ())), z (Sum.inr ())) := by
  have hev : (bell00QST P).eval Ψ =
      unitaryEquiv (place2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr gateCX)
        (initIso false (unitaryEquiv (place1 (Sum.inr ()) gateH) (initIso false Ψ))) := by
    simp only [bell00QST, QST.bind_eval, QST.conseq_eval, QST.init_eval, QST.apply1_eval,
      QST.apply2_eval, QST.ret_eval, LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometry.id_apply, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [hev, unitaryEquiv_place2_gateCX_apply, initIso_apply, unitaryEquiv_place1_apply,
    initIso_apply, initIso_apply]
  have h1 : ∀ v : V, Function.update z (Sum.inr ())
      (z (Sum.inr ()) ^^ z (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl v)) =
      z (Sum.inl (Sum.inl v)) := fun v => by
    rw [Function.update_of_ne Sum.inl_ne_inr]
  have h2 : Function.update z (Sum.inr ())
      (z (Sum.inr ()) ^^ z (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) =
      z (Sum.inl (Sum.inr ())) := by
    rw [Function.update_of_ne Sum.inl_ne_inr]
  have h3 : Function.update z (Sum.inr ())
      (z (Sum.inr ()) ^^ z (Sum.inl (Sum.inr ()))) (Sum.inr ()) =
      (z (Sum.inr ()) ^^ z (Sum.inl (Sum.inr ()))) :=
    Function.update_self _ _ _
  have h4 : (fun v : V => (Function.update (Function.update z (Sum.inr ())
      (z (Sum.inr ()) ^^ z (Sum.inl (Sum.inr ()))) ∘ Sum.inl) (Sum.inr ()) false) (Sum.inl v)) =
      fun v => z (Sum.inl (Sum.inl v)) := by
    funext v
    rw [Function.update_of_ne Sum.inl_ne_inr]
    exact h1 v
  have h5 : (fun v : V => (Function.update (Function.update z (Sum.inr ())
      (z (Sum.inr ()) ^^ z (Sum.inl (Sum.inr ()))) ∘ Sum.inl) (Sum.inr ()) true) (Sum.inl v)) =
      fun v => z (Sum.inl (Sum.inl v)) := by
    funext v
    rw [Function.update_of_ne Sum.inl_ne_inr]
    exact h1 v
  simp only [Function.comp_apply, h2, h3, gateH_coe, Gate.hadamardMatrix, bell00_apply]
  change (((if z (Sum.inl (Sum.inr ())) && false then -1 else 1) *
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        (Ψ.ofLp (fun v => (Function.update (Function.update z (Sum.inr ())
          (z (Sum.inr ()) ^^ z (Sum.inl (Sum.inr ()))) ∘ Sum.inl) (Sum.inr ()) false) (Sum.inl v)) *
          (if Function.update (Function.update z (Sum.inr ())
            (z (Sum.inr ()) ^^ z (Sum.inl (Sum.inr ()))) ∘ Sum.inl)
            (Sum.inr ()) false (Sum.inr ()) = false then 1 else 0)) +
      ((if z (Sum.inl (Sum.inr ())) && true then -1 else 1) *
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        (Ψ.ofLp (fun v => (Function.update (Function.update z (Sum.inr ())
          (z (Sum.inr ()) ^^ z (Sum.inl (Sum.inr ()))) ∘ Sum.inl) (Sum.inr ()) true) (Sum.inl v)) *
          (if Function.update (Function.update z (Sum.inr ())
            (z (Sum.inr ()) ^^ z (Sum.inl (Sum.inr ()))) ∘ Sum.inl)
            (Sum.inr ()) true (Sum.inr ()) = false then 1 else 0))) *
      (if (z (Sum.inr ()) ^^ z (Sum.inl (Sum.inr ()))) = false then 1 else 0) = _
  rw [h4, h5]
  simp only [Function.update_self, ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, add_zero]
  cases z (Sum.inl (Sum.inr ())) <;> cases z (Sum.inr ()) <;> simp <;> ring

end BellState

/-- Deeply embedded syntactic QHTT program for Bell-state preparation (`fig:bell00`,
`main.tex:600-625`): `init 0; apply H 0; init 0; apply CX (0, 1)`. -/
def bell00Comp : QComp 0 2 :=
  QComp.seq (QComp.init false) <|
  QComp.seq (QComp.apply1 .H 0) <|
  QComp.seq (QComp.init false) <|
  QComp.apply2 .CX 0 1 (by decide)

/-- Syntactic QHTT typing proof `⊤ ⊢ bell00Comp : {(0, 1) =_q |β₀₀⟩}` (`main.tex:620-624`). -/
theorem bell00Comp_typing :
    QCompTyping (⊤ : QProp (Fin 0)) bell00Comp (stateEq2 (0 : Fin 2) 1 (by decide) bell00) := by
  have h1 : mapFinSuccProp 0
      (memSubspace Function.Embedding.inl (⊤ : QProp (Fin 0)) ⊓
        stateEq1 (Sum.inr () : Fin 0 ⊕ Unit) ket0) ≤
      stateEq1 (0 : Fin 1) ket0 := by
    intro Φ hΦ
    rw [mem_mapFinSuccProp_iff] at hΦ
    obtain ⟨Ψ, ⟨_, hq⟩, rfl⟩ := hΦ
    rw [mem_stateEq1_iff, mem_stateEq_iff]
    rw [SetLike.mem_coe, mem_stateEq1_iff, mem_stateEq_iff] at hq
    obtain ⟨χ, rfl⟩ := hq
    refine ⟨WithLp.toLp 2 fun _ => χ.ofLp (fun ⟨v, hv⟩ =>
      match v, hv with
      | Sum.inl i, _ => Fin.elim0 i
      | Sum.inr (), hv => absurd ⟨(), by simp [singleEmb_apply]⟩ hv), ?_⟩
    ext x
    rw [reindexFinSucc_apply, embedProd_apply, embedProd_apply]
    simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, ket0_apply,
      finSuccRegEquiv_inr, Fin.last_zero]
    congr 1
    refine congrArg χ.ofLp (funext fun ⟨v, hv⟩ => ?_)
    cases v with
    | inl i => exact Fin.elim0 i
    | inr u => cases u; exact absurd ⟨(), by simp [singleEmb_apply]⟩ hv
  have h2 : unitaryImage (place1 (0 : Fin 1) QGate1.H.denote) (stateEq1 (0 : Fin 1) ket0) ≤
      stateEq1 (0 : Fin 1) ketPlus := by
    rw [QGate1.denote_H, unitaryImage_place1_stateEq1, gateH_ket0]
  have h3 : mapFinSuccProp 1
      (memSubspace Function.Embedding.inl (stateEq1 (0 : Fin 1) ketPlus) ⊓
        stateEq1 (Sum.inr () : Fin 1 ⊕ Unit) ket0) ≤
      stateEq2 (0 : Fin 2) 1 (by decide) (prodState ketPlus ket0) := by
    rw [← stateEq1_inf_stateEq1_eq_stateEq2 (by decide : (0 : Fin 2) ≠ 1) ketPlus_ne_zero]
    intro Φ hΦ
    rw [mem_mapFinSuccProp_iff] at hΦ
    obtain ⟨Ψ, ⟨hP, hq⟩, rfl⟩ := hΦ
    have ha := memSubspace_inl_stateEq1 (0 : Fin 1) ketPlus hP
    rw [mem_stateEq1_iff, mem_stateEq_iff] at ha
    rw [SetLike.mem_coe, mem_stateEq1_iff, mem_stateEq_iff] at hq
    obtain ⟨χa, hχa⟩ := ha
    obtain ⟨χb, hχb⟩ := hq
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, mem_stateEq1_iff, mem_stateEq_iff]
      refine ⟨WithLp.toLp 2 fun r => χa.ofLp (fun v => r ⟨finSuccRegEquiv 1 v.1, by
        rintro ⟨_, hv⟩
        simp only [singleEmb_apply] at hv
        cases hv1 : v.1 with
        | inl i =>
          have hi0 : i = 0 := Fin.eq_zero i
          subst hi0
          exact v.2 ⟨(), by simp [singleEmb_apply, hv1]⟩
        | inr u =>
          cases u
          rw [hv1, finSuccRegEquiv_inr] at hv
          exact absurd hv (by decide)⟩), ?_⟩
      ext x
      rw [reindexFinSucc_apply, hχa, embedProd_apply, embedProd_apply]
      simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, finSuccRegEquiv_inl]
      rfl
    · rw [SetLike.mem_coe, mem_stateEq1_iff, mem_stateEq_iff]
      refine ⟨WithLp.toLp 2 fun r => χb.ofLp (fun v => r ⟨finSuccRegEquiv 1 v.1, by
        rintro ⟨_, hv⟩
        simp only [singleEmb_apply] at hv
        cases hv1 : v.1 with
        | inr u =>
          cases u
          exact v.2 ⟨(), by simp [singleEmb_apply, hv1]⟩
        | inl i =>
          have hi0 : i = 0 := Fin.eq_zero i
          subst hi0
          rw [hv1, finSuccRegEquiv_inl] at hv
          exact absurd hv (by decide)⟩), ?_⟩
      ext x
      rw [reindexFinSucc_apply, hχb, embedProd_apply, embedProd_apply]
      simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, finSuccRegEquiv_inr]
      rfl
  have h4 : unitaryImage (place2 (0 : Fin 2) 1 (by decide) QGate2.CX.denote)
      (stateEq2 (0 : Fin 2) 1 (by decide) (prodState ketPlus ket0)) ≤
      stateEq2 (0 : Fin 2) 1 (by decide) bell00 := by
    rw [QGate2.denote_CX, unitaryImage_place2_stateEq2, gateCX_ketPlus_ket0]
  exact QCompTyping.compHoareE
    (QCompTyping.compConsq le_rfl (QCompTyping.cmdInit false ⊤) h1)
    (QCompTyping.compHoareE
      (QCompTyping.compConsq le_rfl (QCompTyping.cmdUnitary1 .H 0 _) h2)
      (QCompTyping.compHoareE
        (QCompTyping.compConsq le_rfl (QCompTyping.cmdInit false _) h3)
        (QCompTyping.compConsq le_rfl (QCompTyping.cmdUnitary2 .CX 0 1 (by decide) _) h4)))

/-- The 2-gate `Cslib.Quantum.Circuit 2` corresponding to Figure 1 (`fig:bell00`,
`main.tex:604-616`): Hadamard on wire `0` followed by `CNOT` on wires `(0, 1)`. -/
noncomputable def bell00Circuit : Circuit 2 :=
  [⟨1, Gate.hadamard, ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩⟩,
   ⟨2, Gate.cnot, Function.Embedding.refl (Fin 2)⟩]

/-- Running Figure 1's circuit (`bell00Circuit`) on `|00⟩` produces `|β₀₀⟩` (`main.tex:602-616`). -/
theorem bell00Circuit_run :
    bell00Circuit.run (fun _ => false) = unit2State bell00 := by
  ext y
  simp only [bell00Circuit, Circuit.run, Circuit.eval_cons, Circuit.eval_nil,
    PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, unit2State_apply, bell00_apply]
  have hcnot : ∀ x : Fin 2 → Bool,
      (PlacedGate.matrix ⟨2, Gate.cnot, Function.Embedding.refl (Fin 2)⟩ : Matrix _ _ ℂ) y x =
        if y = Function.update x 1 (x 1 ^^ x 0) then 1 else 0 := fun x => by
    rw [PlacedGate.matrix_apply, ite_eq_left_iff.mpr (fun h => absurd (fun j hj =>
      absurd ⟨j, rfl⟩ hj) h)]
    exact Gate.cnot_apply y x
  simp only [hcnot, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Function.update y 1 (y 1 ^^ y 0))]
  · have hy : y = Function.update (Function.update y 1 (y 1 ^^ y 0)) 1
        ((Function.update y 1 (y 1 ^^ y 0)) 1 ^^ (Function.update y 1 (y 1 ^^ y 0)) 0) := by
      funext i
      fin_cases i
      · simp
      · simp only [Fin.mk_one, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        cases y 0 <;> cases y 1 <;> rfl
    rw [ite_eq_left_iff.mpr (fun h => absurd hy h)]
    have hH : ∀ x : Fin 2 → Bool,
        ((⟨1, Gate.hadamard, ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩⟩ :
            PlacedGate 2).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
          (Function.update y 1 (y 1 ^^ y 0)) x =
        if (Function.update y 1 (y 1 ^^ y 0)) 1 = x 1 then
          (if (Function.update y 1 (y 1 ^^ y 0)) 0 && x 0 then -1 else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := fun x => by
      rw [PlacedGate.matrix_apply]
      have hiff : (∀ j : Fin 2,
          (¬∃ i : Fin 1,
            (⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 2) i = j) →
          Function.update y 1 (y 1 ^^ y 0) j = x j) ↔
          Function.update y 1 (y 1 ^^ y 0) 1 = x 1 := by
        constructor
        · intro h
          refine h 1 ?_
          rintro ⟨_, hi⟩
          change (0 : Fin 2) = 1 at hi
          exact absurd hi (by decide)
        · intro h j hj
          fin_cases j
          · exact absurd ⟨0, rfl⟩ hj
          · exact h
      by_cases h1 : ∀ j : Fin 2,
          (¬∃ i : Fin 1,
            (⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 2) i = j) →
          Function.update y 1 (y 1 ^^ y 0) j = x j
      · have h2 := hiff.mp h1
        simp only [eq_true h1, eq_true h2, ↓reduceIte, Gate.hadamard_apply]
        rfl
      · have h2 : ¬Function.update y 1 (y 1 ^^ y 0) 1 = x 1 := fun hm => h1 (hiff.mpr hm)
        simp only [eq_false h1, eq_false h2, ↓reduceIte]
    simp only [hH, ket_apply]
    rw [Finset.sum_eq_single (fun _ : Fin 2 => false)]
    · simp only [↓reduceIte, mul_one, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      cases y 0 <;> cases y 1 <;> simp
    · intro x _ hx; simp [hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro x _ hx
    have hne : y ≠ Function.update x 1 (x 1 ^^ x 0) := by
      intro hy
      apply hx
      funext i
      fin_cases i
      · have h0 := congrFun hy 0; simpa using h0.symm
      · have h0 := congrFun hy 0
        have h1 := congrFun hy 1
        simp only [Fin.mk_one, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0 h1 ⊢
        rw [h0, h1]
        cases x 0 <;> cases x 1 <;> rfl
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-! ### Section 3.3.2: Quantum Teleportation (`fig:teleport`, `main.tex:626-653`) -/

section Teleportation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Register type after quantum teleportation starting from ambient register `V`:
adds Bell pair `(a, b)` and measurement ghosts `(e_x, e_y)`. -/
abbrev TeleReg (V : Type*) := ((((V ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit)

/-- Lift an original qubit `v : V` into `TeleReg V`. -/
abbrev teleOrig (v : V) : TeleReg V := Sum.inl (Sum.inl (Sum.inl (Sum.inl v)))

/-- Alice's Bell half `a` in `TeleReg V`. -/
abbrev teleA (V : Type*) : TeleReg V := Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))

/-- Bob's Bell half (output qubit `b`) in `TeleReg V`. -/
abbrev teleB (V : Type*) : TeleReg V := Sum.inl (Sum.inl (Sum.inr ()))

/-- First measurement ghost `e_x` (replacing `q`) in `TeleReg V`. -/
abbrev teleEx (V : Type*) : TeleReg V := Sum.inl (Sum.inr ())

/-- Second measurement ghost `e_y` (replacing `a`) in `TeleReg V`. -/
abbrev teleEy (V : Type*) : TeleReg V := Sum.inr ()

/-- Raw teleportation isometry (`fig:teleport`, `main.tex:629-652`) starting from ambient register
`V` with input qubit `q : V`:
1. Call `bell00QST` to prepare `(a, b) =_q |β₀₀⟩`;
2. `apply CX to (q, a)`;
3. `apply H to q`;
4. `e_x ← meas q`;
5. `e_y ← meas a`;
6. `ctrl1 e_y b I X` (controlled-`X` on `b` from `e_y`);
7. `ctrl1 e_x b I Z` (controlled-`Z` on `b` from `e_x`). -/
noncomputable def teleportIso (q : V) : QState V →ₗᵢ[ℂ] QState (TeleReg V) :=
  let s1 := (bell00QST (⊤ : QProp V)).eval
  let q1 : (V ⊕ Unit) ⊕ Unit := Sum.inl (Sum.inl q)
  let a1 : (V ⊕ Unit) ⊕ Unit := Sum.inl (Sum.inr ())
  let s2 :=
    (unitaryEquiv (place2 q1 a1 (fun h => Sum.inl_ne_inr (Sum.inl.inj h)) gateCX)).toLinearIsometry
  let s3 := (unitaryEquiv (place1 q1 gateH)).toLinearIsometry
  let s4 := measPurify q1
  let s5 := measPurify (Sum.inl a1 : ((V ⊕ Unit) ⊕ Unit) ⊕ Unit)
  let s6 :=
    (unitaryEquiv (ctrl1On (teleEy V) (teleB V) Sum.inr_ne_inl gateI gateX)).toLinearIsometry
  let s7 := (unitaryEquiv (ctrl1On (teleEx V) (teleB V)
    (fun h => Sum.inr_ne_inl (Sum.inl.inj h)) gateI gateZ)).toLinearIsometry
  s7.comp (s6.comp (s5.comp (s4.comp (s3.comp (s2.comp s1)))))

/-- **Exact amplitude theorem for `teleportIso`**: for ANY ambient state `Ψ : QState V`,
`teleportIso q Ψ` transfers the exact quantum state of `q` (including all entanglement with
`V \ {q}`) into Bob's qubit `b = teleB V`, leaving `q` and `a` in `|0⟩` and the measurement
ghosts `(e_x, e_y)` in `|+⟩ ⊗ |+⟩`! -/
theorem teleportIso_apply (q : V) (Ψ : QState V) (z : TeleReg V → Bool) :
    (teleportIso q Ψ).ofLp z =
      (if z (teleOrig q) = false ∧ z (teleA V) = false then
        (1 / 2 : ℂ) * Ψ.ofLp (fun v => if v = q then z (teleB V) else z (teleOrig v))
      else 0) := by
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstep :
      (teleportIso q Ψ).ofLp z =
        (if z (teleEx V) then (pauliZ : Matrix Bool Bool ℂ) else (1 : Matrix Bool Bool ℂ))
            (z (teleB V)) false *
          ((if z (teleEy V) then (pauliX : Matrix Bool Bool ℂ) else (1 : Matrix Bool Bool ℂ))
              false false *
            (if z (teleA V) = false then
              if z (teleOrig q) = false then
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                  (Ψ.ofLp (fun v => if v = q then false else z (teleOrig v)) *
                      bell00.ofLp (z (teleEy V), false) +
                    (if z (teleEx V) then -1 else 1) *
                      (Ψ.ofLp (fun v => if v = q then true else z (teleOrig v)) *
                        bell00.ofLp (!z (teleEy V), false)))
              else 0
            else 0) +
          (if z (teleEy V) then (pauliX : Matrix Bool Bool ℂ) else (1 : Matrix Bool Bool ℂ))
              false true *
            (if z (teleA V) = false then
              if z (teleOrig q) = false then
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                  (Ψ.ofLp (fun v => if v = q then false else z (teleOrig v)) *
                      bell00.ofLp (z (teleEy V), true) +
                    (if z (teleEx V) then -1 else 1) *
                      (Ψ.ofLp (fun v => if v = q then true else z (teleOrig v)) *
                        bell00.ofLp (!z (teleEy V), true)))
              else 0
            else 0)) +
        (if z (teleEx V) then (pauliZ : Matrix Bool Bool ℂ) else (1 : Matrix Bool Bool ℂ))
            (z (teleB V)) true *
          ((if z (teleEy V) then (pauliX : Matrix Bool Bool ℂ) else (1 : Matrix Bool Bool ℂ))
              true false *
            (if z (teleA V) = false then
              if z (teleOrig q) = false then
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                  (Ψ.ofLp (fun v => if v = q then false else z (teleOrig v)) *
                      bell00.ofLp (z (teleEy V), false) +
                    (if z (teleEx V) then -1 else 1) *
                      (Ψ.ofLp (fun v => if v = q then true else z (teleOrig v)) *
                        bell00.ofLp (!z (teleEy V), false)))
              else 0
            else 0) +
          (if z (teleEy V) then (pauliX : Matrix Bool Bool ℂ) else (1 : Matrix Bool Bool ℂ))
              true true *
            (if z (teleA V) = false then
              if z (teleOrig q) = false then
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                  (Ψ.ofLp (fun v => if v = q then false else z (teleOrig v)) *
                      bell00.ofLp (z (teleEy V), true) +
                    (if z (teleEx V) then -1 else 1) *
                      (Ψ.ofLp (fun v => if v = q then true else z (teleOrig v)) *
                        bell00.ofLp (!z (teleEy V), true)))
              else 0
            else 0)) := by
    have hcore (w : TeleReg V → Bool) :
        (measPurify (Sum.inl (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit))
          (measPurify (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit)
            (unitaryEquiv (place1 (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit) gateH)
              (unitaryEquiv (place2 (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit)
                  (Sum.inl (Sum.inr ())) (fun h => Sum.inl_ne_inr (Sum.inl.inj h)) gateCX)
                ((bell00QST (⊤ : QProp V)).eval Ψ))))).ofLp w =
          if w (teleA V) = false then
            if w (teleOrig q) = false then
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (Ψ.ofLp (fun v => if v = q then false else w (teleOrig v)) *
                    bell00.ofLp (w (teleEy V), w (teleB V)) +
                  (if w (teleEx V) then -1 else 1) *
                    (Ψ.ofLp (fun v => if v = q then true else w (teleOrig v)) *
                      bell00.ofLp (!w (teleEy V), w (teleB V))))
            else 0
          else 0 := by
      rw [measPurify_apply]
      by_cases hA : w (teleA V) = false
      · simp only [hA, ↓reduceIte]
        rw [measPurify_apply]
        have hq_eq : (w ∘ substGhostEmb (Sum.inl (Sum.inl (Sum.inr ()))))
            (Sum.inl (Sum.inl (Sum.inl q))) = w (teleOrig q) := by
          simp only [Function.comp_apply, substGhostEmb_of_ne (fun h =>
            Sum.inl_ne_inr (Sum.inl.inj (Sum.inl.inj h)))]
        rw [hq_eq]
        by_cases hQ : w (teleOrig q) = false
        · simp only [hQ, ↓reduceIte]
          rw [unitaryEquiv_place1_apply, unitaryEquiv_place2_gateCX_apply,
            unitaryEquiv_place2_gateCX_apply, bell00QST_eval_apply, bell00QST_eval_apply]
          have hq_ex : ((w ∘ substGhostEmb (Sum.inl (Sum.inl (Sum.inr ())))) ∘
              substGhostEmb (Sum.inl (Sum.inl q))) (Sum.inl (Sum.inl q)) = w (teleEx V) := by
            simp only [Function.comp_apply, substGhostEmb_self,
              substGhostEmb_of_ne (Sum.inr_ne_inl :
                (Sum.inr () : ((V ⊕ Unit) ⊕ Unit) ⊕ Unit) ≠ _)]
          have ha_ey : ((w ∘ substGhostEmb (Sum.inl (Sum.inl (Sum.inr ())))) ∘
              substGhostEmb (Sum.inl (Sum.inl q))) (Sum.inl (Sum.inr ())) = w (teleEy V) := by
            simp only [Function.comp_apply, substGhostEmb_of_ne (fun h =>
              Sum.inr_ne_inl (Sum.inl.inj h)), substGhostEmb_self]
          have hb_b : ((w ∘ substGhostEmb (Sum.inl (Sum.inl (Sum.inr ())))) ∘
              substGhostEmb (Sum.inl (Sum.inl q))) (Sum.inr ()) = w (teleB V) := by
            simp only [Function.comp_apply, substGhostEmb_of_ne Sum.inr_ne_inl,
              substGhostEmb_of_ne (fun h => Sum.inr_ne_inl (Sum.inl.inj h))]
          have hv_upd (bit : Bool) :
              (fun v : V => Function.update
                (Function.update ((w ∘ substGhostEmb (Sum.inl (Sum.inl (Sum.inr ())))) ∘
                  substGhostEmb (Sum.inl (Sum.inl q))) (Sum.inl (Sum.inl q)) bit)
                (Sum.inl (Sum.inr ()))
                (Function.update ((w ∘ substGhostEmb (Sum.inl (Sum.inl (Sum.inr ())))) ∘
                  substGhostEmb (Sum.inl (Sum.inl q))) (Sum.inl (Sum.inl q)) bit
                  (Sum.inl (Sum.inr ())) ^^
                  Function.update ((w ∘ substGhostEmb (Sum.inl (Sum.inl (Sum.inr ())))) ∘
                    substGhostEmb (Sum.inl (Sum.inl q))) (Sum.inl (Sum.inl q)) bit
                    (Sum.inl (Sum.inl q)))
                (Sum.inl (Sum.inl v))) =
              fun v => if v = q then bit else w (teleOrig v) := by
            funext v
            rw [Function.update_of_ne (fun h => Sum.inl_ne_inr (Sum.inl.inj h))]
            by_cases hvq : v = q
            · subst hvq; simp
            · rw [Function.update_of_ne (fun h => hvq (Sum.inl.inj (Sum.inl.inj h)))]
              simp only [Function.comp_apply, hvq, ↓reduceIte,
                substGhostEmb_of_ne (fun h => hvq (Sum.inl.inj (Sum.inl.inj h))),
                substGhostEmb_of_ne (fun h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inl.inj h)))]
          rw [hq_ex, hv_upd false, hv_upd true]
          simp only [Function.update_self, Function.update_of_ne (fun h =>
            Sum.inr_ne_inl (Sum.inl.inj h)), Function.update_of_ne Sum.inr_ne_inl, ha_ey, hb_b,
            Bool.bne_false, Bool.bne_true, gateH_coe, Gate.hadamardMatrix]
          cases w (teleEx V) <;> simp <;> ring
        · simp [hQ]
      · simp [hA]
    change (unitaryEquiv (ctrl1On (teleEx V) (teleB V)
      (fun h => Sum.inr_ne_inl (Sum.inl.inj h)) gateI gateZ)
      (unitaryEquiv (ctrl1On (teleEy V) (teleB V) Sum.inr_ne_inl gateI gateX)
        (measPurify (Sum.inl (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit))
          (measPurify (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit)
            (unitaryEquiv (place1 (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit) gateH)
              (unitaryEquiv (place2 (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit)
                  (Sum.inl (Sum.inr ())) (fun h => Sum.inl_ne_inr (Sum.inl.inj h)) gateCX)
                ((bell00QST (⊤ : QProp V)).eval Ψ))))))).ofLp z = _
    rw [unitaryEquiv_ctrl1On_apply, unitaryEquiv_ctrl1On_apply, unitaryEquiv_ctrl1On_apply,
      hcore, hcore, hcore, hcore]
    have hne_ex : teleEx V ≠ teleB V := fun h => Sum.inr_ne_inl (Sum.inl.inj h)
    have hne_ey : teleEy V ≠ teleB V := Sum.inr_ne_inl
    have hne_a : teleA V ≠ teleB V := fun h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inl.inj h))
    have hne_orig (v : V) : teleOrig v ≠ teleB V :=
      fun h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inl.inj h))
    simp only [Function.update_self, Function.update_of_ne hne_ex, Function.update_of_ne hne_ey,
      Function.update_of_ne hne_a, Function.update_of_ne (hne_orig _), gateI_coe, gateX_coe,
      gateZ_coe]
  rw [hstep]
  by_cases hA : z (teleA V) = false <;> by_cases hQ : z (teleOrig q) = false
  · simp only [hA, hQ, ↓reduceIte, and_self, bell00_apply]
    cases hx : z (teleEx V) <;> cases hy : z (teleEy V) <;> cases hb : z (teleB V) <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, pauliX_apply, pauliZ_apply,
        Matrix.one_apply, Bool.not_false, Bool.not_true, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, neg_one_mul] <;>
      · rw [← hs]
        ring
  · simp [hA, hQ]
  · simp [hA, hQ]
  · simp [hA, hQ]

/-- **QHTT Quantum Teleportation (`fig:teleport`, `main.tex:626-653`)**: a single ghost-quantified
`GhostQST` program over unknown qubit state `ψ ∈ ℂ²` that starts from `q =_q ψ` (in any ambient
register `V`) and statically certifies:
* Bob's output qubit holds `ψ`: `b =_q ψ`;
* Alice's input qubit `q` is classical (consumed): `q =_q |0⟩` (hence `class(q)`);
* Alice's Bell half `a` is classical (consumed): `a =_q |0⟩` (hence `class(a)`). -/
noncomputable def teleportQST (q : V) :
    GhostQST (EuclideanSpace ℂ Bool) V (TeleReg V) (TeleReg V)
      (fun ψ => stateEq1 q ψ)
      (fun ψ b => stateEq1 b ψ ⊓ stateEq1 (teleOrig q) ket0 ⊓ stateEq1 (teleA V) ket0) where
  val := teleB V
  eval := teleportIso q
  spec ψ Ψ hΨ := by
    rw [mem_stateEq1_iff, mem_stateEq_iff] at hΨ
    obtain ⟨χ, hχ⟩ := hΨ
    have hamp (z : TeleReg V → Bool) :
        (teleportIso q Ψ).ofLp z =
          (if z (teleOrig q) = false ∧ z (teleA V) = false then
            (1 / 2 : ℂ) * ψ.ofLp (z (teleB V)) *
              χ.ofLp (fun v => z (teleOrig v.1))
          else 0) := by
      rw [teleportIso_apply, hχ, embedProd_apply]
      simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, ↓reduceIte]
      have hrest : (fun v : {v : V // ¬∃ i : Unit, singleEmb q i = v} =>
          if v.1 = q then z (teleB V) else z (teleOrig v.1)) =
          fun v => z (teleOrig v.1) := by
        funext ⟨v, hv⟩
        have hvq : v ≠ q := fun h0 => hv ⟨(), by simp [singleEmb_apply, h0]⟩
        simp [hvq]
      rw [hrest]
      split_ifs <;> ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, mem_stateEq1_iff, mem_stateEq_iff]
      refine ⟨WithLp.toLp 2 fun r =>
        if r ⟨teleOrig q, by rintro ⟨_, h⟩; simp [singleEmb_apply] at h⟩ = false ∧
           r ⟨teleA V, by rintro ⟨_, h⟩; simp [singleEmb_apply] at h⟩ = false then
          (1 / 2 : ℂ) * χ.ofLp (fun v => r ⟨teleOrig v.1, by
            rintro ⟨_, h⟩; simp [singleEmb_apply] at h⟩)
        else 0, ?_⟩
      ext z
      rw [hamp, embedProd_apply]
      simp only [unit1State_apply, Function.comp_apply, singleEmb_apply]
      split_ifs <;> ring
    · rw [SetLike.mem_coe, mem_stateEq1_iff, mem_stateEq_iff]
      refine ⟨WithLp.toLp 2 fun r =>
        if r ⟨teleA V, by rintro ⟨_, h⟩; simp [singleEmb_apply] at h⟩ = false then
          (1 / 2 : ℂ) *
            ψ.ofLp (r ⟨teleB V, by rintro ⟨_, h⟩; simp [singleEmb_apply] at h⟩) *
            χ.ofLp (fun v => r ⟨teleOrig v.1, by
              rintro ⟨_, h⟩
              simp only [singleEmb_apply] at h
              exact v.2 ⟨(), by
                simp [singleEmb_apply, Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))]⟩⟩)
        else 0, ?_⟩
      ext z
      rw [hamp, embedProd_apply]
      simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, ket0_apply]
      by_cases hQ : z (teleOrig q) = false <;> by_cases hA : z (teleA V) = false <;> simp [hQ, hA]
    · rw [SetLike.mem_coe, mem_stateEq1_iff, mem_stateEq_iff]
      refine ⟨WithLp.toLp 2 fun r =>
        if r ⟨teleOrig q, by rintro ⟨_, h⟩; simp [singleEmb_apply] at h⟩ = false
        then
          (1 / 2 : ℂ) *
            ψ.ofLp (r ⟨teleB V, by rintro ⟨_, h⟩; simp [singleEmb_apply] at h⟩) *
            χ.ofLp (fun v => r ⟨teleOrig v.1, by
              rintro ⟨_, h⟩; simp [singleEmb_apply] at h⟩)
        else 0, ?_⟩
      ext z
      rw [hamp, embedProd_apply]
      simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, ket0_apply]
      by_cases hQ : z (teleOrig q) = false <;> by_cases hA : z (teleA V) = false <;> simp [hQ, hA]

/-- Corollary (`main.tex:646`): after `teleportQST`, both consumed qubits `q` and `a` satisfy
Unruh's `class(q)` and `class(a)` predicates. -/
theorem teleportQST_classical (q : V) (ψ : EuclideanSpace ℂ Bool) {Ψ : QState V}
    (hΨ : Ψ ∈ stateEq1 q ψ) :
    (teleportQST q).eval Ψ ∈ stateEq1 (teleB V) ψ ∧
      IsClassicalOn (singleEmb (teleOrig q)) ((teleportQST q).eval Ψ) ∧
      IsClassicalOn (singleEmb (teleA V)) ((teleportQST q).eval Ψ) := by
  have h := (teleportQST q).spec ψ Ψ hΨ
  exact ⟨h.1.1, isClassicalOn_of_mem_stateEq1_ket h.1.2, isClassicalOn_of_mem_stateEq1_ket h.2⟩

/-- **Entangled QHTT teleportation (`main.tex:467, 626-653`)**: if input qubit `q` is entangled
with an external reference/ghost qubit `r ≠ q` in any bipartite state `Φ ∈ ℂ^{Bool × Bool}`,
then the exact same `teleportIso q` transfers the entangled pair `(r, q) =_q Φ` to `(r, b) =_q Φ`
while making `q` and `a` classical. -/
theorem teleportQST_entangled {r q : V} (hrq : r ≠ q) (Φ : EuclideanSpace ℂ (Bool × Bool))
    {Ψ : QState V} (hΨ : Ψ ∈ stateEq2 r q hrq Φ) :
    teleportIso q Ψ ∈
      stateEq2 (teleOrig r) (teleB V)
        (fun h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inl.inj h))) Φ := by
  rw [mem_stateEq2_iff, mem_stateEq_iff] at hΨ ⊢
  obtain ⟨χ, hχ⟩ := hΨ
  refine ⟨WithLp.toLp 2 fun s =>
    if s ⟨teleOrig q, by
        rintro ⟨i, hi⟩
        fin_cases i
        · simp only [Fin.mk_zero, pair2Emb_zero] at hi
          exact hrq (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hi))))
        · simp only [Fin.mk_one, pair2Emb_one] at hi
          exact Sum.inr_ne_inl (Sum.inl.inj (Sum.inl.inj hi))⟩ = false ∧
       s ⟨teleA V, by
        rintro ⟨i, hi⟩
        fin_cases i
        · simp only [Fin.mk_zero, pair2Emb_zero] at hi
          exact Sum.inl_ne_inr (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hi)))
        · simp only [Fin.mk_one, pair2Emb_one] at hi
          exact Sum.inr_ne_inl (Sum.inl.inj (Sum.inl.inj hi))⟩ = false then
      (1 / 2 : ℂ) * χ.ofLp (fun v => s ⟨teleOrig v.1, by
        rintro ⟨i, hi⟩
        fin_cases i
        · simp only [Fin.mk_zero, pair2Emb_zero] at hi
          exact v.2 ⟨0, by
            simp [pair2Emb_zero, Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hi)))]⟩
        · simp only [Fin.mk_one, pair2Emb_one] at hi
          exact Sum.inr_ne_inl (Sum.inl.inj (Sum.inl.inj hi))⟩)
    else 0, ?_⟩
  ext z
  rw [teleportIso_apply, hχ, embedProd_apply, embedProd_apply]
  simp only [unit2State_apply, Function.comp_apply, pair2Emb_zero, pair2Emb_one, hrq, ↓reduceIte]
  have hrest : (fun v : {v : V // ¬∃ i : Fin 2, pair2Emb r q hrq i = v} =>
      if v.1 = q then z (teleB V) else z (teleOrig v.1)) =
      fun v => z (teleOrig v.1) := by
    funext ⟨v, hv⟩
    have hvq : v ≠ q := fun h0 => hv ⟨1, by simp [pair2Emb_one, h0]⟩
    simp [hvq]
  rw [hrest]
  split_ifs <;> ring

end Teleportation

/-- Direct recall of upstream `Cslib.Quantum.teleportation` (`main.tex:626-653`): Born-rule
uniformity of Alice's measurement outcomes and exact post-measurement recovery by Bob's
correction `Z^a X^b`. -/
theorem teleportation_born_recall (ψ : EuclideanSpace ℂ Bool) (hψ : ‖ψ‖ = 1) :
    (measure (teleportState ψ) ((norm_teleportState ψ).trans hψ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype (Bool × Bool) ∧
      ∀ a b : Bool,
        unitaryEquiv (teleportCorrection a b) (postMeasure (a, b) (teleportState ψ)) = ψ :=
  Cslib.Quantum.teleportation ψ hψ

/-- Direct recall of upstream `Cslib.Quantum.teleportation_entangled` (`main.tex:467, 656-679`):
teleporting one half of an arbitrary entangled state `Ψ ∈ ℂ^{ι × Bool}`. -/
theorem teleportation_entangled_born_recall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ψ : EuclideanSpace ℂ (ι × Bool)) (hΨ : ‖Ψ‖ = 1) :
    (measure (teleportEntangledState Ψ)
        ((norm_teleportEntangledState Ψ).trans hΨ)).map Prod.fst =
      Cslib.Probability.PMF.uniformOfFintype (Bool × Bool) ∧
    ∀ a b : Bool,
      unitaryEquiv (onSecond (teleportCorrection a b))
        (postMeasure (a, b) (teleportEntangledState Ψ)) = Ψ :=
  Cslib.Quantum.teleportation_entangled Ψ hΨ

/-! ### Section 3.3.3: Modular Teleportation with Classical Control (`main.tex:654-679`) -/

/-- Embed three distinct qubits `(a, b, c)` into an ambient register `V`. -/
def tripleEmb {V : Type*} (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ V where
  toFun
    | 0 => a
    | 1 => b
    | 2 => c
  inj' i j h := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- The 0th image of `tripleEmb a b c` is `a`. -/
theorem tripleEmb_zero {V : Type*} (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tripleEmb a b c hab hac hbc 0 = a := by rfl

/-- The 1st image of `tripleEmb a b c` is `b`. -/
theorem tripleEmb_one {V : Type*} (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tripleEmb a b c hab hac hbc 1 = b := by rfl

/-- The 2nd image of `tripleEmb a b c` is `c`. -/
theorem tripleEmb_two {V : Type*} (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tripleEmb a b c hab hac hbc 2 = c := by rfl

/-- Identify a 3-qubit state `φ ∈ ℂ^{(Bool × Bool) × Bool}` (such as `Cslib.Quantum.teleportState`)
with a register state `QState (Fin 3)`. -/
def unit3State (φ : EuclideanSpace ℂ ((Bool × Bool) × Bool)) : QState (Fin 3) :=
  WithLp.toLp 2 fun x => φ.ofLp ((x 0, x 1), x 2)

/-- Evaluation of `unit3State φ` on a 3-bit assignment. -/
theorem unit3State_apply (φ : EuclideanSpace ℂ ((Bool × Bool) × Bool)) (x : Fin 3 → Bool) :
    (unit3State φ).ofLp x = φ.ofLp ((x 0, x 1), x 2) := by rfl

section ModularTeleportation

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem teleportCorrection_eq (x y : Bool) :
    teleportCorrection x y = (if x then gateZ else 1) * (if y then gateX else 1) := by
  apply Subtype.ext
  ext c d
  have h := teleportCorrection_mulVec x y (Pi.single d 1) c
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [h]
  cases x <;> cases y <;> cases c <;> cases d <;>
    simp [Submonoid.coe_mul, gateZ_coe, gateX_coe, Matrix.mul_apply]

/-- **Bob's modular teleportation circuit (`main.tex:660, 666, 670, 676`)**: uses classical
`if-then-else` control (`QST.ite`) to apply `X` if `y = true` and then `Z` if `x = true` on qubit
`b`, statically transforming `b =_q φ` into `b =_q (Z^x X^y) φ`. -/
noncomputable def bobQST (b : V) (x y : Bool) :
    GhostQST (EuclideanSpace ℂ Bool) V V Unit
      (fun φ => stateEq1 b φ)
      (fun φ _ => stateEq1 b (unitaryEquiv (teleportCorrection x y) φ)) where
  val := ()
  eval :=
    let stepY : QST V V Unit ⊤ (fun _ => ⊤) :=
      QST.ite (Q := fun _ _ => ⊤) y
        (QST.conseq le_rfl (QST.apply1 b gateX ⊤) (fun _ => le_top))
        (QST.ret () le_rfl)
    let stepX : QST V V Unit ⊤ (fun _ => ⊤) :=
      QST.ite (Q := fun _ _ => ⊤) x
        (QST.conseq le_rfl (QST.apply1 b gateZ ⊤) (fun _ => le_top))
        (QST.ret () le_rfl)
    (QST.bind stepY (fun _ => stepX)).eval
  spec φ Ψ hΨ := by
    have hev :
        (QST.bind
          (QST.ite (Q := fun _ _ => ⊤) y
            (QST.conseq le_rfl (QST.apply1 b gateX (⊤ : QProp V)) (fun _ => le_top))
            (QST.ret () le_rfl))
          (fun _ =>
            QST.ite (Q := fun _ _ => ⊤) x
              (QST.conseq le_rfl (QST.apply1 b gateZ (⊤ : QProp V)) (fun _ => le_top))
              (QST.ret () le_rfl))).eval Ψ =
        unitaryEquiv (place1 b (teleportCorrection x y)) Ψ := by
      rw [teleportCorrection_eq]
      cases x <;> cases y
      · simp only [QST.bind_eval, QST.ite_false_eval, QST.ret_eval, LinearIsometry.coe_comp,
          Function.comp_apply, LinearIsometry.id_apply, Bool.false_eq_true, ↓reduceIte, mul_one,
          place1_one, unitaryEquiv_one]
      · simp only [QST.bind_eval, QST.ite_true_eval, QST.ite_false_eval, QST.conseq_eval,
          QST.apply1_eval, QST.ret_eval, LinearIsometry.coe_comp, Function.comp_apply,
          LinearIsometry.id_apply, LinearIsometryEquiv.coe_toLinearIsometry, Bool.false_eq_true,
          ↓reduceIte, one_mul]
      · simp only [QST.bind_eval, QST.ite_true_eval, QST.ite_false_eval, QST.conseq_eval,
          QST.apply1_eval, QST.ret_eval, LinearIsometry.coe_comp, Function.comp_apply,
          LinearIsometry.id_apply, LinearIsometryEquiv.coe_toLinearIsometry, Bool.false_eq_true,
          ↓reduceIte, mul_one]
      · simp only [QST.bind_eval, QST.ite_true_eval, QST.conseq_eval, QST.apply1_eval,
          LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
          ↓reduceIte]
        rw [← unitaryEquiv_mul, ← place1_mul]
    rw [hev, ← unitaryImage_place1_stateEq1]
    exact (unitaryEquiv_mem_unitaryImage_iff (place1 b (teleportCorrection x y))
      (stateEq1 b φ) Ψ).mpr hΨ

/-- **Alice's modular teleportation circuit (`main.tex:658, 664, 668, 674`)**: takes Alice's two
qubits `(q, a)` with `q =_q ψ` and `(a, e) =_q |β₀₀⟩` (where `e` is an entangled ghost variable
representing Bob's remote qubit), applies `CX(q, a)`, `H(q)`, `meas q → e_x`, and `meas a → e_y`,
establishing `class(q)`, `class(a)`, and the exact Bell-measurement joint state on `(e_x, e_y, e)`
matching `Cslib.Quantum.teleportState ψ`. -/
noncomputable def aliceIso (q a : V) (hqa : q ≠ a) : QState V →ₗᵢ[ℂ] QState ((V ⊕ Unit) ⊕ Unit) :=
  let s1 := (unitaryEquiv (place2 q a hqa gateCX)).toLinearIsometry
  let s2 := (unitaryEquiv (place1 q gateH)).toLinearIsometry
  let s3 := measPurify q
  let s4 := measPurify (Sum.inl a : V ⊕ Unit)
  s4.comp (s3.comp (s2.comp s1))

/-- **Alice's modular QHTT specification (`main.tex:658, 664, 674`)**:
given `q =_q ψ ∧ (a, e) =_q |β₀₀⟩` for distinct `q, a, e : V`, Alice's circuit establishes:
1. `(e_x, e_y, e) =_q teleportState ψ` (exact 3-qubit Bell-measurement state on Alice's measurement
   ghosts and Bob's remote qubit `e`);
2. `q =_q |0⟩` (hence `class(q)`);
3. `a =_q |0⟩` (hence `class(a)`). -/
theorem aliceIso_spec {q a e : V} (hqa : q ≠ a) (hqe : q ≠ e) (hae : a ≠ e)
    (ψ : EuclideanSpace ℂ Bool) {Ψ : QState V}
    (hq : Ψ ∈ stateEq1 q ψ) (hbell : Ψ ∈ stateEq2 a e hae bell00) :
    aliceIso q a hqa Ψ ∈
        stateEq (tripleEmb (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) (Sum.inr ())
          (Sum.inl (Sum.inl e)) Sum.inl_ne_inr (fun h => Sum.inr_ne_inl (Sum.inl.inj h))
          Sum.inr_ne_inl) (unit3State (teleportState ψ)) ∧
      aliceIso q a hqa Ψ ∈ stateEq1 (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit) ket0 ∧
      aliceIso q a hqa Ψ ∈ stateEq1 (Sum.inl (Sum.inl a) : (V ⊕ Unit) ⊕ Unit) ket0 := by
  rw [mem_stateEq1_iff, mem_stateEq_iff] at hq
  rw [mem_stateEq2_iff, mem_stateEq_iff] at hbell
  obtain ⟨χ₁, hχ₁⟩ := hq
  obtain ⟨χ₂, hχ₂⟩ := hbell
  let χ₃_fn : (V → Bool) → ℂ := fun u =>
    ((Real.sqrt 2 : ℝ) : ℂ) *
      χ₁.ofLp (fun v => if v.1 = a ∨ v.1 = e then false else u v.1)
  have hχ₃_indep : ∀ u₁ u₂ : V → Bool,
      (∀ v, v ≠ q → v ≠ a → v ≠ e → u₁ v = u₂ v) → χ₃_fn u₁ = χ₃_fn u₂ := by
    intro u₁ u₂ hu
    dsimp only [χ₃_fn]
    congr 1
    refine congrArg χ₁.ofLp (funext fun ⟨v, hv⟩ => ?_)
    have hvq : v ≠ q := fun h => hv ⟨(), by simp [singleEmb_apply, h]⟩
    by_cases hvae : v = a ∨ v = e
    · simp [hvae]
    · push Not at hvae
      simp [hvae.1, hvae.2, hu v hvq hvae.1 hvae.2]
  have hΨ_factor : ∀ z : V → Bool,
      Ψ.ofLp z = ψ.ofLp (z q) * bell00.ofLp (z a, z e) * χ₃_fn z := by
    intro z
    let z₀ : V → Bool := fun v => if v = a ∨ v = e then false else z v
    have hz₀_q : z₀ q = z q := by simp [z₀, hqa, hqe]
    have hz₀_a : z₀ a = false := by simp [z₀]
    have hz₀_e : z₀ e = false := by simp [z₀]
    have hz₀_ae : Ψ.ofLp z₀ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        χ₂.ofLp (fun v => z v.1) := by
      rw [hχ₂, embedProd_apply]
      simp only [unit2State_apply, Function.comp_apply, pair2Emb_zero, pair2Emb_one,
        hz₀_a, hz₀_e, bell00_apply, ↓reduceIte]
      congr 1
      refine congrArg χ₂.ofLp (funext fun ⟨v, hv⟩ => ?_)
      have hva : v ≠ a := fun h => hv ⟨0, by simp [pair2Emb_zero, h]⟩
      have hve : v ≠ e := fun h => hv ⟨1, by simp [pair2Emb_one, h]⟩
      simp [z₀, hva, hve]
    have hz₀_q_eq : Ψ.ofLp z₀ = ψ.ofLp (z q) *
        χ₁.ofLp (fun v => if v.1 = a ∨ v.1 = e then false else z v.1) := by
      rw [hχ₁, embedProd_apply]
      simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, hz₀_q]
      rfl
    have hχ₂_eq : χ₂.ofLp (fun v => z v.1) = ψ.ofLp (z q) * χ₃_fn z := by
      have hmul : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
        simp
      have h1 := congrArg (fun c : ℂ => ((Real.sqrt 2 : ℝ) : ℂ) * c) hz₀_ae
      rw [← mul_assoc, hmul, one_mul, hz₀_q_eq] at h1
      dsimp only [χ₃_fn]
      linear_combination -h1
    rw [hχ₂, embedProd_apply]
    simp only [unit2State_apply, Function.comp_apply, pair2Emb_zero, pair2Emb_one]
    rw [hχ₂_eq]
    ring
  -- Exact amplitude formula for `aliceIso q a hqa Ψ`
  have halice_amp : ∀ w : (V ⊕ Unit) ⊕ Unit → Bool,
      (aliceIso q a hqa Ψ).ofLp w =
        if w (Sum.inl (Sum.inl q)) = false ∧ w (Sum.inl (Sum.inl a)) = false then
          (teleportState ψ).ofLp
              ((w (Sum.inl (Sum.inr ())), w (Sum.inr ())), w (Sum.inl (Sum.inl e))) *
            χ₃_fn (fun v => w (Sum.inl (Sum.inl v)))
        else 0 := by
    intro w
    change (measPurify (Sum.inl a) (measPurify q
      (unitaryEquiv (place1 q gateH) (unitaryEquiv (place2 q a hqa gateCX) Ψ)))).ofLp w = _
    rw [measPurify_apply]
    by_cases hA : w (Sum.inl (Sum.inl a)) = false
    · rw [ite_eq_left_iff.mpr (fun h => absurd hA h), measPurify_apply]
      have hsub_q : (w ∘ substGhostEmb (Sum.inl a)) (Sum.inl q) = w (Sum.inl (Sum.inl q)) := by
        simp [Function.comp_apply, substGhostEmb_of_ne (fun h => hqa (Sum.inl.inj h))]
      rw [hsub_q]
      by_cases hQ : w (Sum.inl (Sum.inl q)) = false
      · simp only [hQ, hA, and_self, ↓reduceIte]
        rw [unitaryEquiv_place1_apply, unitaryEquiv_place2_gateCX_apply,
          unitaryEquiv_place2_gateCX_apply, hΨ_factor, hΨ_factor]
        set w₂ : V → Bool := (w ∘ substGhostEmb (Sum.inl a)) ∘ substGhostEmb q
        have hw₂_q : w₂ q = w (Sum.inl (Sum.inr ())) := by
          simp [w₂, Function.comp_apply, substGhostEmb_self,
            substGhostEmb_of_ne (Sum.inr_ne_inl : (Sum.inr () : V ⊕ Unit) ≠ _)]
        have hw₂_a : w₂ a = w (Sum.inr ()) := by
          simp [w₂, Function.comp_apply, substGhostEmb_of_ne hqa.symm, substGhostEmb_self]
        have hw₂_e : w₂ e = w (Sum.inl (Sum.inl e)) := by
          simp [w₂, Function.comp_apply, substGhostEmb_of_ne hqe.symm,
            substGhostEmb_of_ne (fun h => hae.symm (Sum.inl.inj h))]
        have hind (bit : Bool) :
            χ₃_fn (Function.update (Function.update w₂ q bit) a
                (Function.update w₂ q bit a ^^ Function.update w₂ q bit q)) =
              χ₃_fn (fun v => w (Sum.inl (Sum.inl v))) :=
          hχ₃_indep
            (Function.update (Function.update w₂ q bit) a
              (Function.update w₂ q bit a ^^ Function.update w₂ q bit q))
            (fun v => w (Sum.inl (Sum.inl v)))
            (fun v hvq hva _ => by
              rw [Function.update_of_ne hva, Function.update_of_ne hvq]
              simp [w₂, Function.comp_apply, substGhostEmb_of_ne hvq,
                substGhostEmb_of_ne (fun h => hva (Sum.inl.inj h))])
        rw [hind false, hind true]
        simp only [Function.update_self, Function.update_of_ne hqa, Function.update_of_ne hqa.symm,
          Function.update_of_ne hqe.symm, Function.update_of_ne hae.symm,
          hw₂_q, hw₂_a, hw₂_e, Bool.bne_false, Bool.bne_true, gateH_coe, Gate.hadamardMatrix,
          teleportState_apply, bell00_apply]
        have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
          norm_num
        cases w (Sum.inl (Sum.inr ())) <;> cases w (Sum.inr ()) <;>
          cases w (Sum.inl (Sum.inl e)) <;>
          simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.and_false,
            Bool.and_true, Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
            one_mul, neg_one_mul] <;>
          · rw [← hs]; ring
      · simp [hQ]
    · simp [hA]
  refine ⟨?_, ?_, ?_⟩
  · -- Conjunct 1: `(e_x, e_y, e) =_q teleportState ψ`
    rw [mem_stateEq_iff]
    let emb : Fin 3 ↪ (V ⊕ Unit) ⊕ Unit :=
      tripleEmb (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl e))
        Sum.inl_ne_inr (fun h => Sum.inr_ne_inl (Sum.inl.inj h)) Sum.inr_ne_inl
    have hq_not : ¬∃ i : Fin 3, emb i = Sum.inl (Sum.inl q) := by
      rintro ⟨i, hi⟩
      fin_cases i
      · exact Sum.inr_ne_inl (Sum.inl.inj hi)
      · exact Sum.inr_ne_inl hi
      · exact hqe.symm (Sum.inl.inj (Sum.inl.inj hi))
    have ha_not : ¬∃ i : Fin 3, emb i = Sum.inl (Sum.inl a) := by
      rintro ⟨i, hi⟩
      fin_cases i
      · exact Sum.inr_ne_inl (Sum.inl.inj hi)
      · exact Sum.inr_ne_inl hi
      · exact hae.symm (Sum.inl.inj (Sum.inl.inj hi))
    refine ⟨WithLp.toLp 2 fun r =>
      if r ⟨Sum.inl (Sum.inl q), hq_not⟩ = false ∧ r ⟨Sum.inl (Sum.inl a), ha_not⟩ = false then
        χ₃_fn (fun v => if hve : v = e then false else r ⟨Sum.inl (Sum.inl v), by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact Sum.inr_ne_inl (Sum.inl.inj hi)
          · exact Sum.inr_ne_inl hi
          · exact hve (Sum.inl.inj (Sum.inl.inj hi)).symm⟩)
      else 0, ?_⟩
    ext w
    rw [halice_amp, embedProd_apply]
    simp only [unit3State_apply, Function.comp_apply, tripleEmb_zero, tripleEmb_one,
      tripleEmb_two]
    have hχeq : χ₃_fn (fun v => if hve : v = e then false else w (Sum.inl (Sum.inl v))) =
        χ₃_fn (fun v => w (Sum.inl (Sum.inl v))) :=
      hχ₃_indep (fun v => if hve : v = e then false else w (Sum.inl (Sum.inl v)))
        (fun v => w (Sum.inl (Sum.inl v))) (fun v _ _ hve => by simp [hve])
    by_cases hQA : w (Sum.inl (Sum.inl q)) = false ∧ w (Sum.inl (Sum.inl a)) = false
    · simp only [hQA]
      exact congrArg (_ * ·) hχeq.symm
    · simp only [hQA, ↓reduceIte, mul_zero]
  · -- Conjunct 2: `q =_q |0⟩`
    rw [mem_stateEq1_iff, mem_stateEq_iff]
    have ha_not : ¬∃ i : Unit, singleEmb (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit) i =
        Sum.inl (Sum.inl a) := by
      rintro ⟨_, h⟩; simp only [singleEmb_apply] at h; exact hqa (Sum.inl.inj (Sum.inl.inj h))
    have hex_not : ¬∃ i : Unit, singleEmb (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit) i =
        Sum.inl (Sum.inr ()) := by
      rintro ⟨_, h⟩; simp only [singleEmb_apply] at h; exact Sum.inl_ne_inr (Sum.inl.inj h)
    have hey_not : ¬∃ i : Unit, singleEmb (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit) i =
        Sum.inr () := by
      rintro ⟨_, h⟩; simp only [singleEmb_apply] at h; exact Sum.inl_ne_inr h
    have he_not : ¬∃ i : Unit, singleEmb (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit) i =
        Sum.inl (Sum.inl e) := by
      rintro ⟨_, h⟩; simp only [singleEmb_apply] at h; exact hqe (Sum.inl.inj (Sum.inl.inj h))
    refine ⟨WithLp.toLp 2 fun r =>
      if r ⟨Sum.inl (Sum.inl a), ha_not⟩ = false then
        (teleportState ψ).ofLp ((r ⟨Sum.inl (Sum.inr ()), hex_not⟩, r ⟨Sum.inr (), hey_not⟩),
          r ⟨Sum.inl (Sum.inl e), he_not⟩) *
        χ₃_fn (fun v => if hvq : v = q then false else r ⟨Sum.inl (Sum.inl v), by
          rintro ⟨_, h⟩; simp only [singleEmb_apply] at h
          exact hvq (Sum.inl.inj (Sum.inl.inj h)).symm⟩)
      else 0, ?_⟩
    ext w
    rw [halice_amp, embedProd_apply]
    simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, ket0_apply]
    have hχeq : χ₃_fn (fun v => if hvq : v = q then false else w (Sum.inl (Sum.inl v))) =
        χ₃_fn (fun v => w (Sum.inl (Sum.inl v))) :=
      hχ₃_indep (fun v => if hvq : v = q then false else w (Sum.inl (Sum.inl v)))
        (fun v => w (Sum.inl (Sum.inl v))) (fun v hvq _ _ => by simp [hvq])
    by_cases hQ : w (Sum.inl (Sum.inl q)) = false <;>
      by_cases hA : w (Sum.inl (Sum.inl a)) = false
    · simp only [hQ, hA, and_self, ↓reduceIte, one_mul]
      exact congrArg (_ * ·) hχeq.symm
    · simp [hQ, hA]
    · simp [hQ, hA]
    · simp [hQ, hA]
  · -- Conjunct 3: `a =_q |0⟩`
    rw [mem_stateEq1_iff, mem_stateEq_iff]
    have hq_not : ¬∃ i : Unit, singleEmb (Sum.inl (Sum.inl a) : (V ⊕ Unit) ⊕ Unit) i =
        Sum.inl (Sum.inl q) := by
      rintro ⟨_, h⟩; simp only [singleEmb_apply] at h; exact hqa.symm (Sum.inl.inj (Sum.inl.inj h))
    have hex_not : ¬∃ i : Unit, singleEmb (Sum.inl (Sum.inl a) : (V ⊕ Unit) ⊕ Unit) i =
        Sum.inl (Sum.inr ()) := by
      rintro ⟨_, h⟩; simp only [singleEmb_apply] at h; exact Sum.inl_ne_inr (Sum.inl.inj h)
    have hey_not : ¬∃ i : Unit, singleEmb (Sum.inl (Sum.inl a) : (V ⊕ Unit) ⊕ Unit) i =
        Sum.inr () := by
      rintro ⟨_, h⟩; simp only [singleEmb_apply] at h; exact Sum.inl_ne_inr h
    have he_not : ¬∃ i : Unit, singleEmb (Sum.inl (Sum.inl a) : (V ⊕ Unit) ⊕ Unit) i =
        Sum.inl (Sum.inl e) := by
      rintro ⟨_, h⟩; simp only [singleEmb_apply] at h; exact hae (Sum.inl.inj (Sum.inl.inj h))
    refine ⟨WithLp.toLp 2 fun r =>
      if r ⟨Sum.inl (Sum.inl q), hq_not⟩ = false then
        (teleportState ψ).ofLp ((r ⟨Sum.inl (Sum.inr ()), hex_not⟩, r ⟨Sum.inr (), hey_not⟩),
          r ⟨Sum.inl (Sum.inl e), he_not⟩) *
        χ₃_fn (fun v => if hva : v = a then false else r ⟨Sum.inl (Sum.inl v), by
          rintro ⟨_, h⟩; simp only [singleEmb_apply] at h
          exact hva (Sum.inl.inj (Sum.inl.inj h)).symm⟩)
      else 0, ?_⟩
    ext w
    rw [halice_amp, embedProd_apply]
    simp only [unit1State_apply, Function.comp_apply, singleEmb_apply, ket0_apply]
    have hχeq : χ₃_fn (fun v => if hva : v = a then false else w (Sum.inl (Sum.inl v))) =
        χ₃_fn (fun v => w (Sum.inl (Sum.inl v))) :=
      hχ₃_indep (fun v => if hva : v = a then false else w (Sum.inl (Sum.inl v)))
        (fun v => w (Sum.inl (Sum.inl v))) (fun v _ hva _ => by simp [hva])
    by_cases hQ : w (Sum.inl (Sum.inl q)) = false <;>
      by_cases hA : w (Sum.inl (Sum.inl a)) = false
    · simp only [hQ, hA, and_self, ↓reduceIte, one_mul]
      exact congrArg (_ * ·) hχeq.symm
    · simp [hQ, hA]
    · simp [hQ, hA]
    · simp [hQ, hA]

/-- **Alice's modular QHTT program (`main.tex:658, 664, 674`)**: packages `aliceIso` as a
`GhostQST` computation with precondition `q =_q ψ ∧ (a, e) =_q |β₀₀⟩` (entangled ghost `e`) and
postcondition certifying `(e_x, e_y, e) =_q teleportState ψ`, `q =_q |0⟩`, and `a =_q |0⟩`. -/
noncomputable def aliceQST (q a e : V) (hqa : q ≠ a) (hqe : q ≠ e) (hae : a ≠ e) :
    GhostQST (EuclideanSpace ℂ Bool) V ((V ⊕ Unit) ⊕ Unit)
      (((V ⊕ Unit) ⊕ Unit) × ((V ⊕ Unit) ⊕ Unit))
      (fun ψ => stateEq1 q ψ ⊓ stateEq2 a e hae bell00)
      (fun ψ _ =>
        stateEq (tripleEmb (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) (Sum.inr ())
            (Sum.inl (Sum.inl e)) Sum.inl_ne_inr
            (fun h => Sum.inr_ne_inl (Sum.inl.inj h)) Sum.inr_ne_inl)
          (unit3State (teleportState ψ)) ⊓
          stateEq1 (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit) ket0 ⊓
          stateEq1 (Sum.inl (Sum.inl a) : (V ⊕ Unit) ⊕ Unit) ket0) where
  val := (Sum.inl (Sum.inr ()), Sum.inr ())
  eval := aliceIso q a hqa
  spec ψ Ψ hΨ := by
    have h := aliceIso_spec hqa hqe hae ψ hΨ.1 hΨ.2
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- Output of Alice's modular teleportation step composed with `bell00QST` (`main.tex:662, 672`). -/
noncomputable def modularAliceState (q : V) (P : QProp V) (Ψ : QState V) : QState (TeleReg V) :=
  (aliceQST (Sum.inl (Sum.inl q)) (Sum.inl (Sum.inr ())) (Sum.inr ())
    (fun h => Sum.inl_ne_inr (Sum.inl.inj h)) Sum.inl_ne_inr Sum.inl_ne_inr).eval
    ((bell00QST P).eval Ψ)

/-- Bob's post-correction branch state in modular teleportation for classical bits `(x, y)`
(`main.tex:662, 672, 678`). -/
noncomputable def modularBobBranch (q : V) (P : QProp V) (x y : Bool) (Ψ : QState V) :
    QState ((V ⊕ Unit) ⊕ Unit) :=
  (bobQST (Sum.inr () : (V ⊕ Unit) ⊕ Unit) x y).eval
    (WithLp.toLp 2 fun w =>
      (modularAliceState q P Ψ).ofLp (Sum.elim (Sum.elim w (fun _ => x)) (fun _ => y)))

/-- **Compositional Modular Teleportation (`main.tex:662, 672, 678`)**:
composing `bell00QST`, `aliceQST` (binding Alice's ghost `e` to Bob's qubit `b`), and Bob's
classical-control `bobQST x y` on every measurement branch `(x, y)` yields purely from the
component QHTT specifications:
1. on every outcome `(x, y) : Bool × Bool`, Bob's branch state after `bobQST x y` lies in
   `stateEq1 b ψ` (exact recovery of `ψ`);
2. both Alice's qubits `q` and `a` satisfy `class(q)` and `class(a)`. -/
theorem modularTeleport_correct (q : V) (ψ : EuclideanSpace ℂ Bool) (hψ : ‖ψ‖ = 1)
    {Ψ : QState V} (hΨ : Ψ ∈ stateEq1 q ψ) (x y : Bool) :
    modularBobBranch q (stateEq1 q ψ) x y Ψ ∈ stateEq1 (Sum.inr () : (V ⊕ Unit) ⊕ Unit) ψ ∧
      IsClassicalOn (singleEmb (teleOrig q)) (modularAliceState q (stateEq1 q ψ) Ψ) ∧
      IsClassicalOn (singleEmb (teleA V)) (modularAliceState q (stateEq1 q ψ) Ψ) := by
  let stepBell : QState ((V ⊕ Unit) ⊕ Unit) := (bell00QST (stateEq1 q ψ)).eval Ψ
  let hqa : (Sum.inl (Sum.inl q) : (V ⊕ Unit) ⊕ Unit) ≠ Sum.inl (Sum.inr ()) :=
    fun h => Sum.inl_ne_inr (Sum.inl.inj h)
  let stepAlice : QState (TeleReg V) := modularAliceState q (stateEq1 q ψ) Ψ
  let branchAlice : QState ((V ⊕ Unit) ⊕ Unit) :=
    WithLp.toLp 2 fun w =>
      stepAlice.ofLp (Sum.elim (Sum.elim w (fun _ => x)) (fun _ => y))
  let stepBob : QState ((V ⊕ Unit) ⊕ Unit) := modularBobBranch q (stateEq1 q ψ) x y Ψ
  -- Step 1: apply `bell00QST`'s specification
  have hbell_spec : stepBell ∈
      stateEq2 (Sum.inl (Sum.inr ())) (Sum.inr ()) Sum.inl_ne_inr bell00 :=
    ((bell00QST (stateEq1 q ψ)).spec Ψ hΨ).2
  have hq_spec : stepBell ∈ stateEq1 (Sum.inl (Sum.inl q)) ψ := by
    have hP : stepBell ∈
        memSubspace (Function.Embedding.inl.trans Function.Embedding.inl) (stateEq1 q ψ) :=
      ((bell00QST (stateEq1 q ψ)).spec Ψ hΨ).1
    have h1 := memSubspace_inl_stateEq1 q ψ
    have h2 : stepBell ∈ memSubspace Function.Embedding.inl
        (memSubspace Function.Embedding.inl (stateEq1 q ψ)) := by
      rw [mem_memSubspace_iff] at hP ⊢
      intro r1
      rw [mem_memSubspace_iff]
      intro r2
      let r : {v : (V ⊕ Unit) ⊕ Unit //
          ¬∃ i : V, (Function.Embedding.inl.trans Function.Embedding.inl) i = v} → Bool :=
        fun ⟨v, hv⟩ =>
          match v, hv with
          | Sum.inr (), _ => r1 ⟨Sum.inr (), by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h⟩
          | Sum.inl (Sum.inr ()), _ => r2 ⟨Sum.inr (), by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h⟩
          | Sum.inl (Sum.inl w), hv => absurd ⟨w, rfl⟩ hv
      have hslice :
          regSlice Function.Embedding.inl r2 (regSlice Function.Embedding.inl r1 stepBell) =
          regSlice (Function.Embedding.inl.trans Function.Embedding.inl) r stepBell := by
        ext u
        rw [regSlice_apply, regSlice_apply, regSlice_apply]
        refine congrArg stepBell.ofLp (funext fun z => ?_)
        cases z with
        | inr unitVal =>
          cases unitVal
          have hn1 : ¬∃ w : V ⊕ Unit, Function.Embedding.inl w =
              (Sum.inr () : (V ⊕ Unit) ⊕ Unit) := by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
          have hn2 : ¬∃ w : V, (Function.Embedding.inl.trans Function.Embedding.inl) w =
              (Sum.inr () : (V ⊕ Unit) ⊕ Unit) := by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
          rw [splitRegEquiv_symm_apply_of_not _ _ _ _ hn1,
            splitRegEquiv_symm_apply_of_not _ _ _ _ hn2]
        | inl z1 =>
          have hz := splitRegEquiv_symm_apply_wire
            (Function.Embedding.inl : V ⊕ Unit ↪ (V ⊕ Unit) ⊕ Unit)
            ((splitRegEquiv Function.Embedding.inl).symm (u, r2)) r1 z1
          simp only [Function.Embedding.inl_apply] at hz
          rw [hz]
          cases z1 with
          | inr unitVal =>
            cases unitVal
            have hn1 : ¬∃ w : V, Function.Embedding.inl w = (Sum.inr () : V ⊕ Unit) := by
              rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
            have hn2 : ¬∃ w : V, (Function.Embedding.inl.trans Function.Embedding.inl) w =
                (Sum.inl (Sum.inr ()) : (V ⊕ Unit) ⊕ Unit) := by
              rintro ⟨_, h⟩; exact Sum.inl_ne_inr (Sum.inl.inj h)
            rw [splitRegEquiv_symm_apply_of_not _ _ _ _ hn1,
              splitRegEquiv_symm_apply_of_not _ _ _ _ hn2]
          | inl w =>
            have hw1 := splitRegEquiv_symm_apply_wire (Function.Embedding.inl : V ↪ V ⊕ Unit)
              u r2 w
            have hw2 := splitRegEquiv_symm_apply_wire
              (Function.Embedding.inl.trans Function.Embedding.inl : V ↪ (V ⊕ Unit) ⊕ Unit) u r w
            exact hw1.trans hw2.symm
      rw [hslice]
      exact hP r
    exact memSubspace_inl_stateEq1 (Sum.inl q) ψ
      (memSubspace_mono Function.Embedding.inl h1 h2)
  -- Step 2: apply `aliceQST`'s specification (purely compositional!)
  have halice := (aliceQST (Sum.inl (Sum.inl q)) (Sum.inl (Sum.inr ())) (Sum.inr ())
    hqa Sum.inl_ne_inr Sum.inl_ne_inr).spec ψ stepBell ⟨hq_spec, hbell_spec⟩
  -- Step 3: deduce `branchAlice ∈ stateEq1 b (postMeasure (x, y) (teleportState ψ))` directly
  -- from `aliceQST`'s 3-qubit postcondition `(e_x, e_y, e) =_q teleportState ψ`
  have hbranch_mem : branchAlice ∈
      stateEq1 (Sum.inr () : (V ⊕ Unit) ⊕ Unit) (postMeasure (x, y) (teleportState ψ)) := by
    have htri := halice.1.1
    rw [SetLike.mem_coe, mem_stateEq_iff] at htri
    obtain ⟨χ, hχ⟩ := htri
    rw [mem_stateEq1_iff, mem_stateEq_iff]
    refine ⟨WithLp.toLp 2 fun r =>
      (1 / 2 : ℂ) * χ.ofLp (fun ⟨v, hv⟩ =>
        match v, hv with
        | Sum.inr (), hv => absurd ⟨1, by simp [tripleEmb_one]⟩ hv
        | Sum.inl (Sum.inr ()), hv => absurd ⟨0, by simp [tripleEmb_zero]⟩ hv
        | Sum.inl (Sum.inl u), hv => r ⟨u, by
            rintro ⟨_, hu⟩
            simp only [singleEmb_apply] at hu
            exact hv ⟨2, by simp [tripleEmb_two, hu]⟩⟩), ?_⟩
    ext w
    rw [embedProd_apply]
    change stepAlice.ofLp (Sum.elim (Sum.elim w (fun _ => x)) (fun _ => y)) = _
    dsimp only [stepAlice, modularAliceState]
    rw [hχ, embedProd_apply]
    simp only [unit3State_apply, unit1State_apply, Function.comp_apply, tripleEmb_zero,
      tripleEmb_one, tripleEmb_two, singleEmb_apply, Sum.elim_inl, Sum.elim_inr,
      postMeasure_def, norm_condState_teleportState, hψ, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, condState_apply]
    have hχ_match :
        χ.ofLp (fun v => Sum.elim (Sum.elim w (fun _ => x)) (fun _ => y) v.1) =
        χ.ofLp (fun ⟨v, hv⟩ =>
          match v, hv with
          | Sum.inr (), hv => absurd ⟨1, by simp [tripleEmb_one]⟩ hv
          | Sum.inl (Sum.inr ()), hv => absurd ⟨0, by simp [tripleEmb_zero]⟩ hv
          | Sum.inl (Sum.inl u), _ => w u) := by
      refine congrArg χ.ofLp (funext fun ⟨v, hv⟩ => ?_)
      cases v with
      | inr unitVal =>
        cases unitVal
        exact absurd ⟨1, by simp [tripleEmb_one]⟩ hv
      | inl v1 =>
        cases v1 with
        | inr unitVal =>
          cases unitVal
          exact absurd ⟨0, by simp [tripleEmb_zero]⟩ hv
        | inl u => rfl
    rw [hχ_match]
    norm_num
    ring
  -- Step 4: apply `bobQST`'s specification + `Cslib.Quantum.teleportCorrection_postMeasure`
  have hbob : stepBob ∈ stateEq1 (Sum.inr () : (V ⊕ Unit) ⊕ Unit) ψ := by
    have hb := (bobQST (Sum.inr () : (V ⊕ Unit) ⊕ Unit) x y).spec
      (postMeasure (x, y) (teleportState ψ)) branchAlice hbranch_mem
    rwa [teleportCorrection_postMeasure ψ hψ x y] at hb
  -- Step 5: classicality of `q` and `a` directly from `aliceQST`'s specification
  exact ⟨hbob, isClassicalOn_of_mem_stateEq1_ket halice.1.2,
    isClassicalOn_of_mem_stateEq1_ket halice.2⟩

end ModularTeleportation

end Papers.arxiv_2012_02154
