module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "Quantum Algorithm
   for Simulating Hamiltonian Dynamics with an Off-diagonal Series Expansion", arXiv:2006.02539,
   https://arxiv.org/abs/2006.02539, DOI: https://doi.org/10.22331/q-2021-04-08-426. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2006_02539.StatePrep

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.BigOperators

/-!
# Explicit Quantum Circuits for `e^{-i Δt D₀}`, `U_ph`, and `U_Δ`

This module formalizes Appendices B, C, and D.5 of Kalev & Hen (`arXiv:2006.02539`) using
`Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.Gate.controlled`, and
`Cslib.Quantum.pauliZPow` from `CslibFrontier`:

* **Appendix B (`app:UD0`, Eqs. (39)–(41), Fig. 4)**: product decomposition
  `e^{-i Δt ∑ J_i Z_i} = ∏ e^{-i Δt J_i Z_i}`, explicit diagonal action of `e^{-i θ Z^b}`, and
  the literal `(m + 1)`-qubit `Cslib.Quantum.Circuit` (`pauliZExpCircuit`) with `2m` CNOT gates
  and 1 single-qubit `Z`-rotation implementing `e^{-i θ Z^{⊗m}}` on `|z⟩|0⟩`.
* **Appendix C (`app:Uph`, Eqs. (42)–(43), Fig. 5)**: single-qubit phase gates
  `R_j = diag(1, e^{-2π i / 2^{b-j}})`, literal `(b + 1)`-qubit `Cslib.Quantum.Circuit`
  (`uPhCircuit`) with `b` controlled phase gates computing
  `|x⟩|1⟩ ↦ e^{-2π i · equivFin(x) / 2^b} |x⟩|1⟩`, `b`-bit approximation error bound `≤ 2π / 2^b`,
  and a compiling counterexample (`uPh_missing_scale_counterexample`) to lines 636 & 645 omitting
  the `2^{-b}` factor.
* **Appendix D.5 (`fig:UDelta`, lines 810–833)**: reversible circuit `U_Δ` built from `U_p`,
  `U_{ΔE}`, and `U_+` computing the telescoping diagonal energy differences
  `ΔE_{z_1}, …, ΔE_{z_q}` along a walk.

## Main definitions

* `Papers.arxiv_2006_02539.rzGate`, `cnotWire`, `ancWire`, `pauliZExpCircuit`:
  Appendix B `2m`-CNOT + 1-`R_z` circuit for `e^{-i θ Z^{⊗m}}`.
* `Papers.arxiv_2006_02539.phaseRotGate`, `uPhCircuit`: Appendix C `b`-gate phase circuit.
* `Papers.arxiv_2006_02539.uDeltaStep`, `uDeltaExec`: Appendix D.5 reversible energy-difference
  circuit `U_Δ`.

## Main results

* `exp_diagPauliSum_eq_prod`, `exp_pauliZPow_eq_diagonal`: Appendix B Eqs. (40)–(41).
* `pauliZExpCircuit_length`, `pauliZExpCircuit_eval_ket`: `2m + 1`-gate circuit correctness.
* `uPhCircuit_length`, `uPhCircuit_eval_ket`, `uPh_approx_error_le`,
  `uPh_missing_scale_counterexample`: Appendix C circuit correctness, error bound,
  and counterexample.
* `uDeltaStep_bijective`, `uDeltaExec_correct`: reversibility and exactness of `U_Δ`.
-/

public section

namespace Papers.arxiv_2006_02539

open Matrix Finset BigOperators Cslib.Quantum Cslib.BitString

/-! ### Appendix B: Diagonal Pauli-`Z` sum exponential and `2m`-CNOT circuit (Fig. 4) -/

/-- Exact matrix exponential of a single Pauli-`Z` string `e^{-i θ Z^b}` (Appendix B, Eq. (41)):
diagonal with entries `e^{-i θ (-1)^{b · z}}`. -/
theorem exp_pauliZPow_eq_diagonal {n : ℕ} (b : Fin n → Bool) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • pauliZPow b) =
      Matrix.diagonal fun z : Fin n → Bool ↦
        Complex.exp (-Complex.I * (θ : ℂ) * (signVal (b ⬝ᵥ z) : ℂ)) := by
  let v : (Fin n → Bool) → ℂ := fun z ↦ -Complex.I * (θ : ℂ) * (signVal (b ⬝ᵥ z) : ℂ)
  have hdiag : (-Complex.I * (θ : ℂ)) • pauliZPow b = Matrix.diagonal v := by
    ext y z
    by_cases hyz : y = z
    · subst hyz; simp [pauliZPow_apply, v]
    · simp [pauliZPow_apply, hyz]
  rw [hdiag, Matrix.exp_diagonal]
  congr 1
  funext z
  have hexp_v : NormedSpace.exp v z = ∑' k : ℕ, ((k.factorial : ℚ)⁻¹ : ℚ) • (v ^ k) z := by
    rw [congrFun (NormedSpace.exp_eq_tsum_rat (𝔸 := (Fin n → Bool) → ℂ)) v]
    have hs : Summable fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ : ℚ) • v ^ k := by
      rw [Pi.summable]
      intro w
      refine (NormedSpace.expSeries_div_summable (v w)).congr fun k ↦ ?_
      simp [Pi.smul_apply, Pi.pow_apply, Rat.smul_def, div_eq_inv_mul]
    have heval := hs.hasSum.map (AddMonoidHom.mk' (fun f : (Fin n → Bool) → ℂ ↦ f z)
      (fun _ _ ↦ rfl)) (continuous_apply z)
    exact heval.tsum_eq.symm
  rw [hexp_v, Complex.exp_eq_exp_ℂ, congrFun (NormedSpace.exp_eq_tsum_rat (𝔸 := ℂ)) (v z)]
  refine tsum_congr fun k ↦ ?_
  simp [Pi.pow_apply]

/-- Product factorization of `e^{-i Δt D₀}` for `D₀ = ∑_{i=1}^L J_i Z^{b_i}`
(Appendix B, Eqs. (39)–(40)). -/
theorem exp_diagPauliSum_eq_prod {n L : ℕ} (J : Fin L → ℝ) (b : Fin L → (Fin n → Bool)) (Δt : ℝ) :
    NormedSpace.exp ((-Complex.I * (Δt : ℂ)) •
        ∑ i : Fin L, (J i : ℂ) • pauliZPow (b i)) =
      Finset.univ.noncommProd
        (fun i : Fin L ↦ NormedSpace.exp ((-Complex.I * ((Δt * J i : ℝ) : ℂ)) • pauliZPow (b i)))
        (fun i _ j _ _ ↦ by
          have hcomm : Commute ((-Complex.I * ((Δt * J i : ℝ) : ℂ)) • pauliZPow (b i))
              ((-Complex.I * ((Δt * J j : ℝ) : ℂ)) • pauliZPow (b j)) := by
            refine (Commute.smul_left (Commute.smul_right ?_ _) _)
            change pauliZPow (b i) * pauliZPow (b j) = pauliZPow (b j) * pauliZPow (b i)
            rw [pauliZPow_mul, pauliZPow_mul, add_comm]
          change NormedSpace.exp _ * NormedSpace.exp _ = NormedSpace.exp _ * NormedSpace.exp _
          rw [← Matrix.exp_add_of_commute _ _ hcomm, ← Matrix.exp_add_of_commute _ _ hcomm.symm,
            add_comm]) := by
  have hsmul : (-Complex.I * (Δt : ℂ)) • ∑ i : Fin L, (J i : ℂ) • pauliZPow (b i) =
      ∑ i : Fin L, (-Complex.I * ((Δt * J i : ℝ) : ℂ)) • pauliZPow (b i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    congr 1
    push_cast; ring
  rw [hsmul]
  refine Matrix.exp_sum_of_commute Finset.univ
    (fun i : Fin L ↦ (-Complex.I * ((Δt * J i : ℝ) : ℂ)) • pauliZPow (b i)) ?_
  intro i _ j _ _
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  change pauliZPow (b i) * pauliZPow (b j) = pauliZPow (b j) * pauliZPow (b i)
  rw [pauliZPow_mul, pauliZPow_mul, add_comm]

/-- Single-qubit `Z`-rotation gate `e^{-i θ Z} = diag(e^{-i θ}, e^{+i θ})` (Appendix B, Fig. 4). -/
noncomputable def rzGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun x : Fin 1 → Bool ↦
      Complex.exp (-Complex.I * (θ : ℂ) * (signVal (x 0) : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with x
    simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have h0 : -Complex.I * (θ : ℂ) * (signVal (x 0) : ℂ) +
        starRingEnd ℂ (-Complex.I * (θ : ℂ) * (signVal (x 0) : ℂ)) = 0 := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [h0, Complex.exp_zero]⟩

/-- Wire embedding `(control := i.castSucc, target := Fin.last m)` for a 2-qubit gate on
`m + 1` qubits (Appendices B & C, Figs. 4–5). -/
def cnotWire {m : ℕ} (i : Fin m) : Fin 2 ↪ Fin (m + 1) :=
  ⟨fun k ↦ if k = 0 then i.castSucc else Fin.last m, by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · change i.castSucc = Fin.last m at h
      exact absurd h (Fin.castSucc_ne_last i)
    · change Fin.last m = i.castSucc at h
      exact absurd h.symm (Fin.castSucc_ne_last i)
    · rfl⟩

/-- Wire embedding `0 ↦ Fin.last m` targeting the ancilla qubit of an `(m + 1)`-qubit circuit. -/
def ancWire (m : ℕ) : Fin 1 ↪ Fin (m + 1) :=
  ⟨fun _ ↦ Fin.last m, fun a b _ ↦ Subsingleton.elim a b⟩

/-- CNOT ladder on `m + 1` qubits applying `CNOT(i, anc)` for `i = 0, …, m - 1` (Appendix B). -/
noncomputable def cnotLadder (m : ℕ) : Circuit (m + 1) :=
  (List.finRange m).map fun i ↦ PlacedGate.mk 2 Gate.cnot (cnotWire i)

/-- Explicit `(m + 1)`-qubit circuit implementing `e^{-i θ Z^{⊗m}}` on `|z⟩|0⟩` using `2m` CNOT
gates and 1 single-qubit `Z`-rotation (Appendix B, Fig. 4). -/
noncomputable def pauliZExpCircuit (m : ℕ) (θ : ℝ) : Circuit (m + 1) :=
  cnotLadder m ++ [PlacedGate.mk 1 (rzGate θ) (ancWire m)] ++ (cnotLadder m).reverse

/-- Gate count of `pauliZExpCircuit m θ` is exactly `2m + 1` (`2m` CNOTs + 1 `Z`-rotation;
Appendix B, line 621). -/
theorem pauliZExpCircuit_length (m : ℕ) (θ : ℝ) :
    (pauliZExpCircuit m θ).length = 2 * m + 1 := by
  simp [pauliZExpCircuit, cnotLadder]
  omega

/-- Action of a single `CNOT(i, anc)` on a computational basis state `|x⟩`. -/
private theorem eval_cnot_wire_ket {m : ℕ} (i : Fin m) (x : Fin (m + 1) → Bool) :
    (PlacedGate.mk 2 Gate.cnot (cnotWire i)).eval (ket x) =
      ket (Function.update x (Fin.last m) (x (Fin.last m) ^^ x i.castSucc)) := by
  unfold Gate.cnot Gate.ofInvolutive
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj0 : j = i.castSucc
  · subst hj0
    have h0 : cnotWire i 0 = i.castSucc := rfl
    rw [← h0, splitEquiv_symm_apply_wire]
    change Function.update (x ∘ cnotWire i) 1 ((x ∘ cnotWire i) 1 ^^ (x ∘ cnotWire i) 0) 0 = _
    have hne : (0 : Fin 2) ≠ 1 := by decide
    rw [Function.update_of_ne hne, Function.comp_apply, h0,
      Function.update_of_ne (Fin.castSucc_ne_last i)]
  · by_cases hj1 : j = Fin.last m
    · subst hj1
      have h1 : cnotWire i 1 = Fin.last m := rfl
      rw [← h1, splitEquiv_symm_apply_wire]
      change Function.update (x ∘ cnotWire i) 1 ((x ∘ cnotWire i) 1 ^^ (x ∘ cnotWire i) 0) 1 = _
      have h0 : cnotWire i 0 = i.castSucc := rfl
      rw [Function.update_self, Function.comp_apply, Function.comp_apply, h1, h0,
        Function.update_self]
    · have hnot : ¬ ∃ k : Fin 2, cnotWire i k = j := by
        rintro ⟨k, hk⟩
        fin_cases k
        · exact hj0 hk.symm
        · exact hj1 hk.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
        Function.update_of_ne hj1]

/-- Action of `rzGate θ` on the ancilla qubit `Fin.last m` of `|x⟩`. -/
private theorem eval_rzGate_anc_ket {m : ℕ} (θ : ℝ) (x : Fin (m + 1) → Bool) :
    (PlacedGate.mk 1 (rzGate θ) (ancWire m)).eval (ket x) =
      Complex.exp (-Complex.I * (θ : ℂ) * (signVal (x (Fin.last m)) : ℂ)) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket_apply]
  have hoff_iff : (∀ j : Fin (m + 1), (¬ ∃ i : Fin 1, ancWire m i = j) → y j = x j) ↔
      ∀ j : Fin (m + 1), j ≠ Fin.last m → y j = x j := by
    constructor
    · intro h j hj; exact h j (fun ⟨_, hi⟩ ↦ hj hi.symm)
    · intro h j hj; exact h j (fun heq ↦ hj ⟨0, heq.symm⟩)
  by_cases hyx : y = x
  · subst hyx
    have hall : ∀ j : Fin (m + 1), (¬ ∃ i : Fin 1, ancWire m i = j) → y j = y j := fun _ _ ↦ rfl
    rw [ite_eq_left hall, ite_eq_left rfl, mul_one]
    simp [rzGate, ancWire]
    rfl
  · rw [ite_eq_right hyx, mul_zero]
    by_cases hall : ∀ j : Fin (m + 1), (¬ ∃ i : Fin 1, ancWire m i = j) → y j = x j
    · rw [ite_eq_left hall]
      have hne_last : y (Fin.last m) ≠ x (Fin.last m) := fun hlast ↦ hyx (funext fun j ↦ by
        by_cases hj : j = Fin.last m
        · subst hj; exact hlast
        · exact (hoff_iff.mp hall) j hj)
      have hcomp_ne : y ∘ ancWire m ≠ x ∘ ancWire m := fun hc ↦
        hne_last (congrFun hc 0)
      simp [rzGate, Matrix.diagonal_apply_ne _ hcomp_ne]
    · rw [ite_eq_right hall]

/-- Action of a list of `CNOT(i, anc)` gates on `Fin.snoc z b`: XORs all listed bits into `b`. -/
private theorem eval_cnot_list_ket {m : ℕ} (l : List (Fin m)) (z : Fin m → Bool) (b : Bool) :
    Circuit.eval (l.map fun i ↦ PlacedGate.mk 2 Gate.cnot (cnotWire i))
        (ket (Fin.snoc (α := fun _ ↦ Bool) z b)) =
      ket (Fin.snoc (α := fun _ ↦ Bool) z (l.foldl (fun acc i ↦ acc ^^ z i) b)) := by
  induction l generalizing b with
  | nil => simp [Circuit.eval_nil]
  | cons i tl ih =>
    rw [List.map_cons, Circuit.eval_cons, eval_cnot_wire_ket]
    have hupd : Function.update (Fin.snoc (α := fun _ ↦ Bool) z b) (Fin.last m)
        ((Fin.snoc (α := fun _ ↦ Bool) z b) (Fin.last m) ^^
          (Fin.snoc (α := fun _ ↦ Bool) z b) i.castSucc) =
        Fin.snoc (α := fun _ ↦ Bool) z (b ^^ z i) := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [Function.update_self]
      · intro k; simp
    rw [hupd, List.foldl_cons]
    exact ih (b ^^ z i)

/-- Folding XOR over `l.reverse` equals folding XOR over `l`
(commutativity/associativity of XOR). -/
private theorem foldl_xor_reverse {α : Type*} (f : α → Bool) (l : List α) (b : Bool) :
    l.reverse.foldl (fun acc x ↦ acc ^^ f x) b = l.foldl (fun acc x ↦ acc ^^ f x) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a tl ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, ih]
    clear ih
    induction tl generalizing b with
    | nil => simp
    | cons c tl' ih' =>
      simp only [List.foldl_cons]
      rw [Bool.xor_right_comm]
      exact ih' _

/-- Folding XOR over `List.finRange m` computes `(fun _ ↦ true) ⬝ᵥ z` in `Bool`. -/
private theorem foldl_xor_finRange {m : ℕ} (z : Fin m → Bool) :
    (List.finRange m).foldl (fun acc i ↦ acc ^^ z i) false =
      ((fun _ : Fin m ↦ true) ⬝ᵥ z) := by
  have hgen : ∀ (l : List (Fin m)) (b : Bool),
      l.foldl (fun acc i ↦ acc ^^ z i) b = b + (l.map z).sum := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons a tl ih =>
      intro b
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      have hadd_xor : ∀ u v : Bool, u + v = (u ^^ v) := fun u v ↦ by cases u <;> cases v <;> rfl
      rw [← hadd_xor, add_assoc]
  have hfalse : ∀ a : Bool, false + a = a := fun a ↦ by cases a <;> rfl
  rw [hgen, hfalse]
  change ((List.finRange m).map z).sum = ∑ i : Fin m, true * z i
  have htm : ∀ a : Bool, true * a = a := fun a ↦ by cases a <;> rfl
  simp_rw [htm]
  rw [Fin.sum_univ_def]

/-- Exact correctness of the Appendix B circuit `pauliZExpCircuit m θ` (Fig. 4, Eq. (41)):
on `|z⟩|0⟩`, it applies `e^{-i θ (-1)^{∑ z_l}}` and returns the ancilla cleanly to `|0⟩`. -/
theorem pauliZExpCircuit_eval_ket (m : ℕ) (θ : ℝ) (z : Fin m → Bool) :
    (pauliZExpCircuit m θ).eval (ket (Fin.snoc z false)) =
      Complex.exp (-Complex.I * (θ : ℂ) * (signVal ((fun _ : Fin m ↦ true) ⬝ᵥ z) : ℂ)) •
        ket (Fin.snoc z false) := by
  unfold pauliZExpCircuit cnotLadder
  rw [Circuit.eval_append, Circuit.eval_append, eval_cnot_list_ket, Circuit.eval_cons,
    Circuit.eval_nil, eval_rzGate_anc_ket, map_smul, ← List.map_reverse, eval_cnot_list_ket]
  have hrev := foldl_xor_reverse z (List.finRange m)
    ((List.finRange m).foldl (fun acc i ↦ acc ^^ z i) false)
  have hanc : ((List.finRange m).reverse.foldl (fun acc i ↦ acc ^^ z i)
      ((List.finRange m).foldl (fun acc i ↦ acc ^^ z i) false)) = false := by
    rw [hrev]
    have hshift : ∀ (l : List (Fin m)) (b : Bool),
        l.foldl (fun acc i ↦ acc ^^ z i) b = (b ^^ l.foldl (fun acc i ↦ acc ^^ z i) false) := by
      intro l
      induction l with
      | nil => intro b; simp
      | cons a tl ih =>
        intro b
        rw [List.foldl_cons, List.foldl_cons, ih (b ^^ z a), ih (false ^^ z a), Bool.false_xor,
          Bool.xor_assoc]
    rw [hshift, Bool.xor_self]
  rw [hanc, Fin.snoc_last, foldl_xor_finRange]

/-! ### Appendix C: Controlled-phase circuit `U_ph`, approximation error, and counterexample -/

/-- Single-qubit phase gate `R_j = diag(1, e^{-2π i / 2^{b - j}})` (Appendix C, Eq. (42)). -/
noncomputable def phaseRotGate (b : ℕ) (j : Fin b) : Gate 1 :=
  ⟨Matrix.diagonal fun x : Fin 1 → Bool ↦
      if x 0 then Complex.exp (-2 * Real.pi * Complex.I / ((2 : ℂ) ^ (b - j.1))) else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with x
    by_cases hx : x 0
    · simp only [Pi.star_apply, hx, ↓reduceIte, Complex.star_def, ← Complex.exp_conj,
        ← Complex.exp_add]
      have h0 : -2 * (Real.pi : ℂ) * Complex.I / (2 : ℂ) ^ (b - j.1) +
          starRingEnd ℂ (-2 * (Real.pi : ℂ) * Complex.I / (2 : ℂ) ^ (b - j.1)) = 0 := by
        simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
        ring
      rw [h0, Complex.exp_zero]
    · simp [hx]⟩

/-- Explicit `(b + 1)`-qubit circuit `U_ph` applying `controlled (R_j)` from control bit `j`
to the target qubit `|1⟩` for `j = 0, …, b - 1` (Appendix C, Fig. 5). -/
noncomputable def uPhCircuit (b : ℕ) : Circuit (b + 1) :=
  (List.finRange b).map fun j ↦ PlacedGate.mk 2 (Gate.controlled (phaseRotGate b j)) (cnotWire j)

/-- `uPhCircuit b` uses exactly `b` controlled single-qubit rotations (Appendix C, Fig. 5). -/
theorem uPhCircuit_length (b : ℕ) : (uPhCircuit b).length = b := by
  simp [uPhCircuit]

/-- Action of a single `controlled (phaseRotGate b j)` on `|Fin.snoc x true⟩`. -/
private theorem eval_ctrlPhaseRot_ket {b : ℕ} (j : Fin b) (x : Fin b → Bool) :
    (PlacedGate.mk 2 (Gate.controlled (phaseRotGate b j)) (cnotWire j)).eval
        (ket (Fin.snoc x true)) =
      (if x j then Complex.exp (-2 * Real.pi * Complex.I / ((2 : ℂ) ^ (b - j.1))) else 1) •
        ket (Fin.snoc x true) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket_apply]
  have hw0 : cnotWire j 0 = j.castSucc := rfl
  have hw1 : cnotWire j 1 = Fin.last b := rfl
  by_cases hy : y = Fin.snoc (α := fun _ ↦ Bool) x true
  · subst hy
    have hall : ∀ k : Fin (b + 1), (¬ ∃ r : Fin 2, cnotWire j r = k) →
        Fin.snoc (α := fun _ ↦ Bool) x true k = Fin.snoc (α := fun _ ↦ Bool) x true k :=
      fun _ _ ↦ rfl
    rw [ite_eq_left hall, ite_eq_left rfl, mul_one, Gate.controlled_apply]
    simp only [Function.comp_apply, hw0, hw1, Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]
    by_cases hxj : x j
    · simp [hxj, phaseRotGate]
    · simp [hxj]
  · rw [ite_eq_right hy, mul_zero]
    by_cases hall : ∀ k : Fin (b + 1), (¬ ∃ r : Fin 2, cnotWire j r = k) →
        y k = Fin.snoc (α := fun _ ↦ Bool) x true k
    · rw [ite_eq_left hall, Gate.controlled_apply]
      simp only [Function.comp_apply, hw0, hw1, Fin.snoc_castSucc, Fin.snoc_last]
      have hne_wire : y j.castSucc ≠ x j ∨ y (Fin.last b) ≠ true := by
        by_contra hboth
        push Not at hboth
        apply hy
        funext k
        by_cases hk0 : k = j.castSucc
        · subst hk0; simpa using hboth.1
        · by_cases hk1 : k = Fin.last b
          · subst hk1; simpa using hboth.2
          · refine hall k ?_
            rintro ⟨r, hr⟩
            fin_cases r
            · exact hk0 hr.symm
            · exact hk1 hr.symm
      rcases hne_wire with h0 | h1
      · simp [h0]
      · by_cases h0 : y j.castSucc = x j
        · simp only [h0, ↓reduceIte]
          by_cases hxj : x j
          · simp only [hxj, ↓reduceIte, phaseRotGate]
            have hne_f : (fun _ : Fin 1 ↦ y (Fin.last b)) ≠ (fun _ : Fin 1 ↦ true) :=
              fun heq ↦ h1 (congrFun heq 0)
            exact Matrix.diagonal_apply_ne _ hne_f
          · simp [hxj, h1]
        · simp [h0]
    · rw [ite_eq_right hall]

/-- Exact evaluation of `uPhCircuit b` on `|x⟩|1⟩` (repaired Appendix C, Eq. (43)):
applies `e^{-2π i · equivFin(x) / 2^b}` (with the `2^{-b}` scaling factor!). -/
theorem uPhCircuit_eval_ket (b : ℕ) (x : Fin b → Bool) :
    (uPhCircuit b).eval (ket (Fin.snoc x true)) =
      Complex.exp (-Complex.I *
        ((2 * Real.pi * ((equivFin b x : ℕ) : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)) •
        ket (Fin.snoc x true) := by
  have hlist : ∀ l : List (Fin b),
      Circuit.eval
          (l.map fun j ↦ PlacedGate.mk 2 (Gate.controlled (phaseRotGate b j)) (cnotWire j))
          (ket (Fin.snoc (α := fun _ ↦ Bool) x true)) =
        (l.map fun j ↦
          if x j then Complex.exp (-2 * Real.pi * Complex.I / ((2 : ℂ) ^ (b - j.1))) else 1).prod •
          ket (Fin.snoc (α := fun _ ↦ Bool) x true) := by
    intro l
    induction l with
    | nil => simp [Circuit.eval_nil]
    | cons j tl ih =>
      rw [List.map_cons, Circuit.eval_cons, eval_ctrlPhaseRot_ket, map_smul, ih, smul_smul,
        List.map_cons, List.prod_cons, mul_comm]
  unfold uPhCircuit
  rw [hlist]
  congr 1
  have hprod_eq :
      ((List.finRange b).map fun j ↦
        if x j then Complex.exp (-2 * Real.pi * Complex.I / ((2 : ℂ) ^ (b - j.1))) else 1).prod =
      ∏ j : Fin b,
        Complex.exp (if x j then -2 * Real.pi * Complex.I / ((2 : ℂ) ^ (b - j.1)) else 0) := by
    rw [← Fin.prod_univ_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hxj : x j <;> simp [hxj]
  rw [hprod_eq, ← Complex.exp_sum]
  congr 1
  rw [val_equivFin_eq_sum]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (2 : ℂ) ^ j.1 * (2 : ℂ) ^ (b - j.1) = (2 : ℂ) ^ b := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt j.2)]
  have h2b : (2 : ℂ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2bj : (2 : ℂ) ^ (b - j.1) ≠ 0 := pow_ne_zero _ (by norm_num)
  cases hxj : x j
  · simp
  · simp only [Bool.toNat_true, Nat.cast_one, one_mul, ↓reduceIte]
    field_simp [h2b, h2bj]
    rw [← hpow]
    ring

/-- Counterexample for `main.tex` Appendix C lines 636 and 645:
for `b = 1` and `x = fun _ ↦ true` (`tilde{φ} = 1`), the literal formula `e^{-i 2π tilde{φ}}`
in lines 636 & 645 equals `1`, whereas `uPhCircuit 1` applies `e^{-i π} = -1 ≠ 1`. -/
theorem uPh_missing_scale_counterexample :
    let x : Fin 1 → Bool := fun _ ↦ true
    let tildePhi : ℕ := (equivFin 1 x : ℕ)
    tildePhi = 1 ∧
      Complex.exp (-Complex.I * (2 * Real.pi * (tildePhi : ℝ) : ℂ)) = 1 ∧
      (uPhCircuit 1).eval (ket (Fin.snoc x true)) = (-1 : ℂ) • ket (Fin.snoc x true) ∧
      Complex.exp (-Complex.I * (2 * Real.pi * (tildePhi : ℝ) : ℂ)) ≠ (-1 : ℂ) := by
  let x : Fin 1 → Bool := fun _ ↦ true
  have hphi : (equivFin 1 x : ℕ) = 1 := by
    rw [val_equivFin_eq_sum]; simp [x]
  have hlit : Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℕ) : ℝ) : ℂ)) = 1 := by
    rw [show -Complex.I * (2 * (Real.pi : ℂ) * ((1 : ℕ) : ℝ)) = -(2 * Real.pi * Complex.I) by
      simp; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hcirc : (uPhCircuit 1).eval (ket (Fin.snoc x true)) = (-1 : ℂ) • ket (Fin.snoc x true) := by
    rw [uPhCircuit_eval_ket, hphi]
    congr 1
    rw [show -Complex.I * ((2 * Real.pi * ((1 : ℕ) : ℝ) / (2 : ℝ) ^ 1 : ℝ) : ℂ) =
      -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg,
      inv_one]
  refine ⟨hphi, ?_, hcirc, ?_⟩
  · rw [hphi]; exact hlit
  · rw [hphi, hlit]; norm_num

/-- `b`-bit phase approximation bound for `U_ph` (Appendix C, line 636):
rounding `φ ∈ [0, 2π)` to `k = ⌈2^b φ / (2π)⌉` incurs phase error `≤ 2π / 2^b`. -/
theorem uPh_approx_error_le (b : ℕ) {φ : ℝ} (hφ0 : 0 ≤ φ) :
    let k : ℕ := Nat.ceil ((2 : ℝ) ^ b * (φ / (2 * Real.pi)))
    |2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ b - φ| ≤ 2 * Real.pi / (2 : ℝ) ^ b ∧
      ‖Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * (φ : ℂ))‖ ≤ 2 * Real.pi / (2 : ℝ) ^ b := by
  intro k
  have hpi : 0 < 2 * Real.pi := by positivity
  have h2b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have harg_nn : 0 ≤ (2 : ℝ) ^ b * (φ / (2 * Real.pi)) := by positivity
  have hk_ge : (2 : ℝ) ^ b * (φ / (2 * Real.pi)) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < (2 : ℝ) ^ b * (φ / (2 * Real.pi)) + 1 := Nat.ceil_lt_add_one harg_nn
  have hangle : |2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ b - φ| ≤ 2 * Real.pi / (2 : ℝ) ^ b := by
    have hlo : 0 ≤ 2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ b - φ := by
      have h1 := mul_le_mul_of_nonneg_left hk_ge (le_of_lt (div_pos hpi h2b))
      have hcancel : (2 * Real.pi / (2 : ℝ) ^ b) * ((2 : ℝ) ^ b * (φ / (2 * Real.pi))) = φ := by
        field_simp [ne_of_gt hpi, ne_of_gt h2b]
      linarith [show (2 * Real.pi / (2 : ℝ) ^ b) * (k : ℝ) =
        2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ b by ring]
    have hhi : 2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ b - φ ≤ 2 * Real.pi / (2 : ℝ) ^ b := by
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hk_lt) (le_of_lt (div_pos hpi h2b))
      have hcancel : (2 * Real.pi / (2 : ℝ) ^ b) * ((2 : ℝ) ^ b * (φ / (2 * Real.pi)) + 1) =
          φ + 2 * Real.pi / (2 : ℝ) ^ b := by
        field_simp [ne_of_gt hpi, ne_of_gt h2b]
      linarith [show (2 * Real.pi / (2 : ℝ) ^ b) * (k : ℝ) =
        2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ b by ring]
    rw [abs_of_nonneg hlo]
    exact hhi
  refine ⟨hangle, ?_⟩
  -- Use `‖e^{-i a} - e^{-i b}‖ ≤ |a - b|`.
  set a : ℝ := 2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ b
  have hexp_diff :
      ‖Complex.exp (-Complex.I * (a : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))‖ ≤ |a - φ| := by
    have hfac : Complex.exp (-Complex.I * (a : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ)) =
        Complex.exp (-Complex.I * (φ : ℂ)) *
          (Complex.exp (Complex.I * ((φ - a : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfac, norm_mul]
    have hunit : ‖Complex.exp (-Complex.I * (φ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul, mul_comm Complex.I]
    have hbound : ‖Complex.exp (((φ - a : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |φ - a| := by
      set t : ℝ := φ - a
      have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * (Real.sin (t / 2)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.mul_re,
          Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
          Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
          Complex.cos_ofReal_im, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero]
        have hcos := Real.cos_two_mul' (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2] at hcos
        have hsc := Real.sin_sq_add_cos_sq (t / 2)
        have hsc_t := Real.sin_sq_add_cos_sq t
        nlinarith
      have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
      have hle_sq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
        rw [hsq]
        have h1 : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := sq_le_sq.mpr hsin
        have h2 : |t| ^ 2 = 4 * (t / 2) ^ 2 := by rw [sq_abs]; ring
        linarith
      nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]
    simpa [abs_sub_comm] using hbound
  exact hexp_diff.trans hangle

/-! ### Appendix D.5: Reversible energy-difference register circuit `U_Δ` (Fig. 7) -/

/-- Single step `m` of the reversible `U_Δ` circuit (Appendix D.5, Fig. 7):
applies `U_p` (advancing `z ↦ σ_{i_m} z`), `U_{ΔE}` (adding `E_{z_m} - E_{z_{m-1}}` into
register `m`), and (for `m + 1 < Q`) `U_+` (adding register `m` into register `m + 1`). -/
def uDeltaStep {ι : Type*} {M Q : ℕ} (H : PMRHamiltonian ι M) (x : Fin Q → Fin (M + 1))
    (m : Fin Q) : ι × (Fin Q → ℝ) → ι × (Fin Q → ℝ) :=
  fun ⟨z, regs⟩ ↦
    let z' : ι :=
      match x m with
      | ⟨0, _⟩ => z
      | ⟨i + 1, hi⟩ => H.perm ⟨i, Nat.lt_of_succ_lt_succ hi⟩ z
    let dE : ℝ := H.diagEnergy z' - H.diagEnergy z
    let regs₁ : Fin Q → ℝ := Function.update regs m (regs m + dE)
    let regs₂ : Fin Q → ℝ :=
      if hm : m.1 + 1 < Q then
        Function.update regs₁ ⟨m.1 + 1, hm⟩ (regs₁ ⟨m.1 + 1, hm⟩ + regs₁ m)
      else regs₁
    (z', regs₂)

/-- Every step of `U_Δ` is a bijection on `ι × (Fin Q → ℝ)` (reversible permutation gate). -/
theorem uDeltaStep_bijective {ι : Type*} {M Q : ℕ} (H : PMRHamiltonian ι M)
    (x : Fin Q → Fin (M + 1)) (m : Fin Q) :
    Function.Bijective (uDeltaStep H x m) := by
  let σ : Equiv.Perm ι :=
    match x m with
    | ⟨0, _⟩ => 1
    | ⟨i + 1, hi⟩ => H.perm ⟨i, Nat.lt_of_succ_lt_succ hi⟩
  have hz'_eq : ∀ z : ι,
      (match x m with
        | ⟨0, _⟩ => z
        | ⟨i + 1, hi⟩ => H.perm ⟨i, Nat.lt_of_succ_lt_succ hi⟩ z) = σ z := fun z ↦ by
    dsimp only [σ]
    cases x m with
    | mk v hv => cases v <;> rfl
  let invStep : ι × (Fin Q → ℝ) → ι × (Fin Q → ℝ) := fun ⟨z', regs₂⟩ ↦
    let z : ι := σ⁻¹ z'
    let dE : ℝ := H.diagEnergy z' - H.diagEnergy z
    let regs₁ : Fin Q → ℝ :=
      if hm : m.1 + 1 < Q then
        Function.update regs₂ ⟨m.1 + 1, hm⟩ (regs₂ ⟨m.1 + 1, hm⟩ - regs₂ m)
      else regs₂
    let regs : Fin Q → ℝ := Function.update regs₁ m (regs₁ m - dE)
    (z, regs)
  refine Function.bijective_iff_has_inverse.mpr ⟨invStep, ?_, ?_⟩
  · intro ⟨z, regs⟩
    unfold uDeltaStep
    dsimp only [invStep]
    rw [hz'_eq z]
    have hinv_z : σ⁻¹ (σ z) = z := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    refine Prod.ext hinv_z ?_
    rw [hinv_z]
    funext j
    by_cases hm : m.1 + 1 < Q
    · simp only [hm, ↓reduceDIte]
      have hne : (⟨m.1 + 1, hm⟩ : Fin Q) ≠ m := by
        intro h; have := congrArg Fin.val h; simp at this
      by_cases hjm : j = m
      · subst hjm; simp [Function.update_self, Function.update_of_ne hne.symm]
      · by_cases hjm1 : j = ⟨m.1 + 1, hm⟩
        · subst hjm1; simp [Function.update_self, Function.update_of_ne hne,
            Function.update_of_ne hne.symm]
        · simp [Function.update_of_ne hjm1, Function.update_of_ne hjm]
    · simp only [hm, ↓reduceDIte]
      by_cases hjm : j = m
      · subst hjm; simp [Function.update_self]
      · simp [Function.update_of_ne hjm]
  · intro ⟨z', regs₂⟩
    unfold uDeltaStep
    dsimp only [invStep]
    rw [hz'_eq (σ⁻¹ z')]
    have hfwd_z : σ (σ⁻¹ z') = z' := by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    refine Prod.ext hfwd_z ?_
    rw [hfwd_z]
    funext j
    by_cases hm : m.1 + 1 < Q
    · simp only [hm, ↓reduceDIte]
      have hne : (⟨m.1 + 1, hm⟩ : Fin Q) ≠ m := by
        intro h; have := congrArg Fin.val h; simp at this
      by_cases hjm : j = m
      · subst hjm; simp [Function.update_self, Function.update_of_ne hne.symm]
      · by_cases hjm1 : j = ⟨m.1 + 1, hm⟩
        · subst hjm1; simp [Function.update_self, Function.update_of_ne hne,
            Function.update_of_ne hne.symm]
        · simp [Function.update_of_ne hjm1]
    · simp only [hm, ↓reduceDIte]
      by_cases hjm : j = m
      · subst hjm; simp [Function.update_self]
      · simp [Function.update_of_ne hjm]

/-- Execute the first `k` steps (`0 ≤ k ≤ Q`) of the `U_Δ` circuit (Appendix D.5, Fig. 7). -/
def uDeltaPrefix {ι : Type*} {M Q : ℕ} (H : PMRHamiltonian ι M) (x : Fin Q → Fin (M + 1)) :
    ∀ k : ℕ, k ≤ Q → ι × (Fin Q → ℝ) → ι × (Fin Q → ℝ)
  | 0, _, s => s
  | k + 1, hk, s => uDeltaStep H x ⟨k, hk⟩ (uDeltaPrefix H x k (Nat.le_of_succ_le hk) s)

/-- Exact correctness of the `U_Δ` circuit (Appendix D.5, Fig. 7):
starting from `|i_q⟩|z⟩|0⟩^{⊗Q}`, executing all `Q` steps produces final system state
`P_{i_q}|z⟩`, and every register `j` with `j < q` holds the exact telescoping energy difference
`ΔE_{z_{j+1}} = E_{z_{j+1}} - E_z` (`H.walkEnergyDiffs seq z ⟨j + 1, _⟩`). -/
theorem uDeltaPrefix_correct {ι : Type*} {M Q q : ℕ} (H : PMRHamiltonian ι M)
    (hq : q ≤ Q) (seq : Fin q → Fin M) (z : ι) :
    let x := encodeSeq hq seq
    let res := uDeltaPrefix H x Q le_rfl (z, 0)
    res.1 = H.permSeq seq z ∧
      ∀ (j : Fin Q) (hj : j.1 < q),
        res.2 j = H.walkEnergyDiffs seq z ⟨j.1 + 1, by omega⟩ := by
  let x := encodeSeq hq seq
  let stateAt : ℕ → ι := fun k ↦
    H.walkState seq z ⟨min k q, Nat.lt_succ_of_le (Nat.min_le_right k q)⟩
  have hstep_state : ∀ (k : ℕ) (hk : k < Q),
      (match x ⟨k, hk⟩ with
        | ⟨0, _⟩ => stateAt k
        | ⟨i + 1, hi⟩ => H.perm ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (stateAt k)) = stateAt (k + 1) := by
    intro k hk
    by_cases hkq : k < q
    · have hx : x ⟨k, hk⟩ = (seq ⟨k, hkq⟩).succ := encodeSeq_apply_lt hq seq ⟨k, hk⟩ hkq
      rw [hx]
      dsimp only [Fin.succ, stateAt]
      have hmin0 : min k q = k := Nat.min_eq_left (le_of_lt hkq)
      have hmin1 : min (k + 1) q = k + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hkq)
      have hcast0 : (⟨min k q, Nat.lt_succ_of_le (Nat.min_le_right k q)⟩ : Fin (q + 1)) =
          (⟨k, hkq⟩ : Fin q).castSucc := Fin.ext hmin0
      have hcast1 : (⟨min (k + 1) q,
            Nat.lt_succ_of_le (Nat.min_le_right (k + 1) q)⟩ : Fin (q + 1)) =
          (⟨k, hkq⟩ : Fin q).succ := Fin.ext hmin1
      rw [hcast0, hcast1, H.walkState_succ]
    · have hx : x ⟨k, hk⟩ = 0 := encodeSeq_apply_ge hq seq ⟨k, hk⟩ hkq
      rw [hx]
      change stateAt k = stateAt (k + 1)
      dsimp only [stateAt]
      apply congrArg (H.walkState seq z)
      exact Fin.ext (by simp [Nat.min_eq_right (by omega : q ≤ k),
        Nat.min_eq_right (by omega : q ≤ k + 1)])
  have hinv : ∀ (k : ℕ) (hk : k ≤ Q),
      let r := uDeltaPrefix H x k hk (z, 0)
      r.1 = stateAt k ∧
        (∀ j : Fin Q, j.1 < k → r.2 j = H.diagEnergy (stateAt (j.1 + 1)) - H.diagEnergy z) ∧
        (∀ hk' : k < Q, r.2 ⟨k, hk'⟩ = H.diagEnergy (stateAt k) - H.diagEnergy z) ∧
        (∀ j : Fin Q, k < j.1 → r.2 j = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp [uDeltaPrefix, stateAt], fun j hj ↦ by omega,
        fun hk' ↦ by simp [uDeltaPrefix, stateAt], fun j _ ↦ rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hz, hprev, hcur, hafter⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only [uDeltaPrefix, uDeltaStep]
      rw [hz, hstep_state k hk]
      have hcur_k : (uDeltaPrefix H x k (Nat.le_of_succ_le hk) (z, 0)).2 ⟨k, hk⟩ =
          H.diagEnergy (stateAt k) - H.diagEnergy z := hcur hk
      have hnew_k : (uDeltaPrefix H x k (Nat.le_of_succ_le hk) (z, 0)).2 ⟨k, hk⟩ +
          (H.diagEnergy (stateAt (k + 1)) - H.diagEnergy (stateAt k)) =
          H.diagEnergy (stateAt (k + 1)) - H.diagEnergy z := by rw [hcur_k]; ring
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hjk : j.1 = k
        · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
          subst hj_eq
          by_cases hk1 : k + 1 < Q
          · simp [hk1, Function.update_self, hnew_k]
          · simp [hk1, Function.update_self, hnew_k]
        · have hjlt : j.1 < k := by omega
          have hne_k : j ≠ ⟨k, hk⟩ := fun h ↦ hjk (congrArg Fin.val h)
          by_cases hk1 : k + 1 < Q
          · have hne_k1 : j ≠ ⟨k + 1, hk1⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp [hk1, Function.update_of_ne hne_k1, Function.update_of_ne hne_k, hprev j hjlt]
          · simp [hk1, Function.update_of_ne hne_k, hprev j hjlt]
      · intro hk1
        have h0 := hafter ⟨k + 1, hk1⟩ (Nat.lt_succ_self k)
        simp [hk1, Function.update_self, h0, hnew_k]
      · intro j hj
        have hne_k : j ≠ ⟨k, hk⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        by_cases hk1 : k + 1 < Q
        · have hne_k1 : j ≠ ⟨k + 1, hk1⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp [hk1, Function.update_of_ne hne_k1, Function.update_of_ne hne_k,
            hafter j (by omega)]
        · simp [hk1, Function.update_of_ne hne_k, hafter j (by omega)]
  obtain ⟨hz, hregs, _, _⟩ := hinv Q le_rfl
  refine ⟨?_, ?_⟩
  · rw [hz]
    dsimp only [stateAt]
    have hlast : (⟨min Q q, Nat.lt_succ_of_le (Nat.min_le_right Q q)⟩ : Fin (q + 1)) =
        Fin.last q := Fin.ext (Nat.min_eq_right hq)
    rw [hlast, H.walkState_last]
  · intro j hj
    rw [hregs j j.2, H.walkEnergyDiffs_apply]
    dsimp only [stateAt]
    congr 1
    apply congrArg H.diagEnergy
    apply congrArg (H.walkState seq z)
    exact Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt hj))

end Papers.arxiv_2006_02539
