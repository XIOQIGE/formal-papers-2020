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

public import Papers.arxiv_2004_04170.InjectZ
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Inject-Select(Q/P)`, `Inject-Select*(Q/P)`, Basis Changes, and Table 1 (§2.1–2.3)

This module constructs and verifies the parallel Clifford basis-change circuits `C_X = H^{⊗ n}`
and `C_Y = (SH)^{⊗ n}`, the general conjugation theorem `basisConj_eval_ket`, the subroutines
`Inject-Select(Q)`, `Inject-Select(P)`, `Inject-Select*(Q)`, `Inject-Select*(P)` (Eq. (10) and
Section 2.2), their externally controlled Section 2.1–2.3 variants
(`ctrlInjectSelectQStarCircuit`, `ctrlInjectSelectQ1StarCircuit`, `ctrlInjectSelectPStarCircuit`),
and Rows 3–6 of Table 1.

## Main definitions

* `Papers.arxiv_2004_04170.basisXCircuit`, `basisYCircuit`: parallel `H^{⊗ n}` and `(SH)^{⊗ n}`.
* `Papers.arxiv_2004_04170.injectSelectQCircuit`, `injectSelectPCircuit`: Eq. (10).
* `Papers.arxiv_2004_04170.injectSelectQStarCircuit`, `injectSelectPStarCircuit`: §2.2.
* `Papers.arxiv_2004_04170.ctrlInjectSelectQStarCircuit`, `ctrlInjectSelectQ1StarCircuit`,
  `ctrlInjectSelectPStarCircuit`: controlled §2.1–2.3 subroutines.

## Main results

* `Papers.arxiv_2004_04170.basisConj_eval_ket`: general parallel basis-change conjugation.
* `Papers.arxiv_2004_04170.injectSelectQStarCircuit_eval_ket`,
  `Papers.arxiv_2004_04170.injectSelectPStarCircuit_eval_ket`: §2.2 equivalences.
* `Papers.arxiv_2004_04170.table1_injectSelectQ`, `table1_injectSelectQStar`,
  `table1_injectSelectP`, `table1_injectSelectPStar`: Rows 3–6 of Table 1.
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset

/-! ### Parallel Clifford basis changes `C_X = H^{⊗ n}` and `C_Y = (SH)^{⊗ n}` (§2.2) -/

/-- Single-qubit basis change `B_X = H` (`B_X Z B_X† = X`, Clifford-count `1`, depth `1`). -/
def gateBXCircuit : LayeredCircuit 1 :=
  LayeredCircuit.single1 .gH rfl 0

/-- Single-qubit basis change `B_Y = S H` (`B_Y Z B_Y† = Y`, Clifford-count `2`, depth `2`). -/
def gateBYCircuit : LayeredCircuit 1 :=
  LayeredCircuit.single1 .gH rfl 0 ++ LayeredCircuit.single1 .gS rfl 0

/-- Single-wire embedding of system qubit `j` inside `k_aux + ⌈log₂ n⌉ + n` wires. -/
def sysWireEmb (k_aux n : ℕ) (j : Fin n) :
    Fin 1 ↪ Fin (k_aux + Nat.clog 2 n + n) :=
  ⟨fun _ ↦ injectSysEmb k_aux n j, fun a b _ ↦ Fin.ext (by omega)⟩

/-- List of pairwise-disjoint 1-qubit embeddings covering the `n` system wires. -/
def sysSingleEmbs (k_aux n : ℕ) : List (Fin 1 ↪ Fin (k_aux + Nat.clog 2 n + n)) :=
  (List.finRange n).map (sysWireEmb k_aux n)

/-- Pairwise disjointness of `sysSingleEmbs k_aux n`. -/
theorem sysSingleEmbs_disjoint (k_aux n : ℕ) :
    (sysSingleEmbs k_aux n).Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j := by
  rw [sysSingleEmbs, List.pairwise_map]
  refine (List.nodup_finRange n).imp fun {j₁ j₂} hne _ _ h ↦
    hne ((injectSysEmb k_aux n).injective h)

/-- Parallel Clifford basis change `C_X = H^{⊗ n}` acting on the `n` system wires of
`(k_aux + ⌈log₂ n⌉ + n)` qubits: `T`-count `0`, Clifford-count `n`, Clifford-depth `≤ 1`. -/
def basisXCircuit (k_aux n : ℕ) : LayeredCircuit (k_aux + Nat.clog 2 n + n) :=
  LayeredCircuit.parCopies gateBXCircuit (sysSingleEmbs k_aux n) (sysSingleEmbs_disjoint k_aux n)

/-- Parallel Clifford basis change `C_Y = (SH)^{⊗ n}` acting on the `n` system wires of
`(k_aux + ⌈log₂ n⌉ + n)` qubits: `T`-count `0`, Clifford-count `2n`, Clifford-depth `≤ 2`. -/
def basisYCircuit (k_aux n : ℕ) : LayeredCircuit (k_aux + Nat.clog 2 n + n) :=
  LayeredCircuit.parCopies gateBYCircuit (sysSingleEmbs k_aux n) (sysSingleEmbs_disjoint k_aux n)

/-- `basisXCircuit` has `T`-count `0`. -/
@[simp] theorem basisXCircuit_tCount (k_aux n : ℕ) : (basisXCircuit k_aux n).tCount = 0 := by
  simp [basisXCircuit, LayeredCircuit.tCount_parCopies, gateBXCircuit]

/-- `basisXCircuit` has `T`-depth `0`. -/
@[simp] theorem basisXCircuit_tDepth (k_aux n : ℕ) : (basisXCircuit k_aux n).tDepth = 0 := by
  have h := LayeredCircuit.tDepth_parCopies_le gateBXCircuit
    (sysSingleEmbs k_aux n) (sysSingleEmbs_disjoint k_aux n)
  have h0 : gateBXCircuit.tDepth = 0 := by simp [gateBXCircuit]
  rw [h0] at h; exact Nat.eq_zero_of_le_zero h

/-- `basisXCircuit` has Clifford-count `n`. -/
theorem basisXCircuit_cliffordCount (k_aux n : ℕ) : (basisXCircuit k_aux n).cliffordCount = n := by
  simp [basisXCircuit, LayeredCircuit.cliffordCount_parCopies, sysSingleEmbs, gateBXCircuit]

/-- `basisXCircuit` has Clifford-depth at most `1`. -/
theorem basisXCircuit_cliffordDepth_le (k_aux n : ℕ) :
    (basisXCircuit k_aux n).cliffordDepth ≤ 1 := by
  have h := LayeredCircuit.cliffordDepth_parCopies_le gateBXCircuit
    (sysSingleEmbs k_aux n) (sysSingleEmbs_disjoint k_aux n)
  have h1 : gateBXCircuit.cliffordDepth = 1 := by simp [gateBXCircuit]
  rwa [h1] at h

/-- `basisYCircuit` has `T`-count `0`. -/
@[simp] theorem basisYCircuit_tCount (k_aux n : ℕ) : (basisYCircuit k_aux n).tCount = 0 := by
  simp [basisYCircuit, LayeredCircuit.tCount_parCopies, gateBYCircuit]

/-- `basisYCircuit` has `T`-depth `0`. -/
@[simp] theorem basisYCircuit_tDepth (k_aux n : ℕ) : (basisYCircuit k_aux n).tDepth = 0 := by
  have h := LayeredCircuit.tDepth_parCopies_le gateBYCircuit
    (sysSingleEmbs k_aux n) (sysSingleEmbs_disjoint k_aux n)
  have h0 : gateBYCircuit.tDepth = 0 := by simp [gateBYCircuit]
  rw [h0] at h; exact Nat.eq_zero_of_le_zero h

/-- `basisYCircuit` has Clifford-count `2n`. -/
theorem basisYCircuit_cliffordCount (k_aux n : ℕ) :
    (basisYCircuit k_aux n).cliffordCount = 2 * n := by
  simp [basisYCircuit, LayeredCircuit.cliffordCount_parCopies, sysSingleEmbs, gateBYCircuit]
  omega

/-- `basisYCircuit` has Clifford-depth at most `2`. -/
theorem basisYCircuit_cliffordDepth_le (k_aux n : ℕ) :
    (basisYCircuit k_aux n).cliffordDepth ≤ 2 := by
  have h := LayeredCircuit.cliffordDepth_parCopies_le gateBYCircuit
    (sysSingleEmbs k_aux n) (sysSingleEmbs_disjoint k_aux n)
  have h2 : gateBYCircuit.cliffordDepth = 2 := by simp [gateBYCircuit]
  rwa [h2] at h

private lemma gateBXCircuit_matrix : gateBXCircuit.matrix = Gate.hadamard := by
  apply Subtype.ext; ext y x
  rw [gateBXCircuit, matrix_single1 .gH rfl 0, ElemGate.toGate_gH,
    ite_eq_left (fun j hj ↦ absurd (Fin.eq_zero j) hj)]
  have hy : (fun _ : Fin 1 ↦ y 0) = y := funext fun i ↦ by rw [Fin.eq_zero i]
  have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [hy, hx]

private lemma gateBX_conj_Z :
    gateBXCircuit.matrix * Gate.pauliZ * gateBXCircuit.matrix⁻¹ = Gate.not := by
  have hHinv : Gate.hadamard⁻¹ = Gate.hadamard :=
    inv_eq_of_mul_eq_one_right Gate.hadamard_mul_self
  rw [gateBXCircuit_matrix, hHinv]
  exact hadamard_mul_pauliZ_mul_hadamard

private lemma gateBY_conj_Z :
    gateBYCircuit.matrix * Gate.pauliZ * gateBYCircuit.matrix⁻¹ = pauliY := by
  have hBY : gateBYCircuit.matrix = phaseS * Gate.hadamard := by
    rw [gateBYCircuit, LayeredCircuit.matrix_append]
    have hS : (LayeredCircuit.single1 .gS rfl 0).matrix = phaseS := by
      apply Subtype.ext; ext y x
      rw [matrix_single1 .gS rfl 0, ElemGate.toGate_gS,
        ite_eq_left (fun j hj ↦ absurd (Fin.eq_zero j) hj)]
      have hy : (fun _ : Fin 1 ↦ y 0) = y := funext fun i ↦ by rw [Fin.eq_zero i]
      have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by rw [Fin.eq_zero i]
      rw [hy, hx]
    rw [hS, ← gateBXCircuit, gateBXCircuit_matrix]
  have hHinv : Gate.hadamard⁻¹ = Gate.hadamard :=
    inv_eq_of_mul_eq_one_right Gate.hadamard_mul_self
  rw [hBY, _root_.mul_inv_rev, hHinv, ← phaseSdg_eq_inv]
  exact basisY_mul_pauliZ_mul_inv

/-- General basis-change conjugation theorem (§2.2): if `C` preserves prefix `(a, ctrl)` and acts
on the `n` system qubits as `Z_x` (when `active = true`) or `I` (when `active = false`), then
`(parCopies B)† ++ C ++ (parCopies B)` acts on `|a, ctrl, φ⟩` as `(B Z B†)_x` (when `active = true`)
or `I` (when `active = false`). -/
theorem basisConj_eval_ket {k_aux n : ℕ} (B : LayeredCircuit 1)
    (C : LayeredCircuit (k_aux + Nat.clog 2 n + n))
    (a : Fin k_aux → Bool) (ctrl : Fin (Nat.clog 2 n) → Bool) (x : Fin n) (active : Bool)
    (hC : ∀ ψ : Fin n → Bool,
      C.eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if active && ψ x then (-1 : ℂ) else 1) • ket (Fin.append (Fin.append a ctrl) ψ))
    (φ : Fin n → Bool) :
    ((LayeredCircuit.parCopies B (sysSingleEmbs k_aux n) (sysSingleEmbs_disjoint k_aux n)).dagger ++
      C ++
      LayeredCircuit.parCopies B (sysSingleEmbs k_aux n) (sysSingleEmbs_disjoint k_aux n)).eval
        (ket (Fin.append (Fin.append a ctrl) φ)) =
      let G : Gate 1 := if active then B.matrix * Gate.pauliZ * B.matrix⁻¹ else 1
      G.1 (fun _ ↦ false) (fun _ ↦ φ x) •
        ket (Fin.append (Fin.append a ctrl) (Function.update φ x false)) +
      G.1 (fun _ ↦ true) (fun _ ↦ φ x) •
        ket (Fin.append (Fin.append a ctrl) (Function.update φ x true)) := by
  let parB := LayeredCircuit.parCopies B (sysSingleEmbs k_aux n) (sysSingleEmbs_disjoint k_aux n)
  let ex : Fin 1 ↪ Fin (k_aux + Nat.clog 2 n + n) := sysWireEmb k_aux n x
  have hex_apply : ∀ i : Fin 1, ex i = injectSysEmb k_aux n x := fun _ ↦ rfl
  let prefixOf : (Fin (k_aux + Nat.clog 2 n + n) → Bool) → (Fin (k_aux + Nat.clog 2 n) → Bool) :=
    fun z i ↦ z (Fin.castAdd n i)
  let sysOf : (Fin (k_aux + Nat.clog 2 n + n) → Bool) → (Fin n → Bool) :=
    fun z j ↦ z (Fin.natAdd (k_aux + Nat.clog 2 n) j)
  let U_diag : unitaryGroup (Fin (k_aux + Nat.clog 2 n + n) → Bool) ℂ :=
    if active then place ex Gate.pauliZ else 1
  have hsys_val : ∀ ψ : Fin n → Bool,
      Fin.append (Fin.append a ctrl) ψ (injectSysEmb k_aux n x) = ψ x := by
    intro ψ
    rw [finAppend_of_ge _ _ _ (by rw [injectSysEmb_val]; omega)]
    congr 1; exact Fin.ext (by dsimp only; rw [injectSysEmb_val]; omega)
  have hC_eq_U : ∀ ψ : Fin n → Bool,
      C.eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        unitaryEquiv U_diag (ket (Fin.append (Fin.append a ctrl) ψ)) := by
    intro ψ
    rw [hC ψ]; ext y
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, unitaryEquiv_apply,
      mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    cases active
    · simp [U_diag, Matrix.one_apply]
    · simp only [Bool.true_and, U_diag, ↓reduceIte, place_apply, Gate.pauliZ_apply]
      have hiff : ((∀ j, (¬∃ i : Fin 1, ex i = j) →
          y j = Fin.append (Fin.append a ctrl) ψ j) ∧
          y (ex 0) = Fin.append (Fin.append a ctrl) ψ (ex 0)) ↔
          y = Fin.append (Fin.append a ctrl) ψ := by
        constructor
        · intro ⟨h1, h2⟩; funext j
          by_cases hj : j = injectSysEmb k_aux n x
          · subst hj; exact h2
          · exact h1 j fun ⟨i, hi⟩ ↦ hj ((hex_apply i).symm.trans hi).symm
        · intro h; subst h; exact ⟨fun _ _ ↦ rfl, rfl⟩
      have h1 : (y ∘ ex) 0 = y (ex 0) := rfl
      have h2 : (Fin.append (Fin.append a ctrl) ψ ∘ ex) 0 =
          Fin.append (Fin.append a ctrl) ψ (ex 0) := rfl
      rw [h1, h2, ← ite_and, if_congr hiff rfl rfl]
      by_cases hy : y = Fin.append (Fin.append a ctrl) ψ
      · subst hy; rw [ite_eq_left rfl, ite_eq_left rfl, hex_apply, hsys_val]
      · rw [ite_eq_right hy, ite_eq_right hy]
  have hsupp : ∀ z : Fin (k_aux + Nat.clog 2 n + n) → Bool,
      prefixOf z ≠ Fin.append a ctrl →
      (parB.dagger.eval (ket (Fin.append (Fin.append a ctrl) φ))).ofLp z = 0 := by
    intro z hne
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_dagger]
    have hinv : parB.matrix⁻¹.1 z (Fin.append (Fin.append a ctrl) φ) =
        star (parB.matrix.1 (Fin.append (Fin.append a ctrl) φ) z) := by
      have h1 : (parB.matrix⁻¹).1 = star parB.matrix.1 := rfl
      rw [h1, Matrix.star_apply]
    rw [hinv, LayeredCircuit.matrix_parCopies_apply]
    have hnot : ¬∀ j, (∀ e ∈ sysSingleEmbs k_aux n, ∀ i, e i ≠ j) →
        Fin.append (Fin.append a ctrl) φ j = z j := by
      intro hall; apply hne; funext i
      have hi : ∀ e ∈ sysSingleEmbs k_aux n, ∀ u, e u ≠ Fin.castAdd n i := by
        intro e he u heq
        rw [sysSingleEmbs, List.mem_map] at he; rcases he with ⟨j, _, rfl⟩
        have hv := congrArg Fin.val heq
        change (injectSysEmb k_aux n j).val = (Fin.castAdd n i).val at hv
        rw [injectSysEmb_val, Fin.val_castAdd] at hv; omega
      have h := hall (Fin.castAdd n i) hi
      rw [Fin.append_left] at h; exact h.symm
    rw [ite_eq_right hnot, star_zero]
  have hC_on_vec : C.eval (parB.dagger.eval (ket (Fin.append (Fin.append a ctrl) φ))) =
      unitaryEquiv U_diag (parB.dagger.eval (ket (Fin.append (Fin.append a ctrl) φ))) := by
    let v := parB.dagger.eval (ket (Fin.append (Fin.append a ctrl) φ))
    have hv_sum : v = ∑ ψ : Fin n → Bool,
        v.ofLp (Fin.append (Fin.append a ctrl) ψ) • ket (Fin.append (Fin.append a ctrl) ψ) := by
      ext y
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ket_apply, mul_ite, mul_one, mul_zero]
      by_cases hp : prefixOf y = Fin.append a ctrl
      · have hy : y = Fin.append (Fin.append a ctrl) (sysOf y) := by
          funext w
          by_cases hw : w.val < k_aux + Nat.clog 2 n
          · rw [finAppend_of_lt _ _ w hw, ← congrFun hp ⟨w.val, hw⟩]; rfl
          · rw [finAppend_of_ge _ _ w (by omega)]
            dsimp only [sysOf]; congr 1
            exact Fin.ext (by dsimp only [Fin.val_natAdd]; omega)
        rw [Finset.sum_eq_single (sysOf y)]
        · rw [← hy, ite_eq_left rfl]
        · intro ψ _ hψ
          refine ite_eq_right fun heq ↦ hψ ?_
          funext j
          have := congrFun heq (Fin.natAdd (k_aux + Nat.clog 2 n) j)
          simpa [sysOf, Fin.append_right] using this.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hsupp y hp, Finset.sum_eq_zero]
        intro ψ _
        refine ite_eq_right fun heq ↦ hp ?_
        funext i
        have := congrFun heq (Fin.castAdd n i)
        simpa [prefixOf, Fin.append_left] using this
    change C.eval v = unitaryEquiv U_diag v
    rw [hv_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ by rw [map_smul, map_smul, hC_eq_U ψ]
  simp only [LayeredCircuit.eval_append]
  rw [hC_on_vec]
  have hcomp : ∀ (U V : unitaryGroup (Fin (k_aux + Nat.clog 2 n + n) → Bool) ℂ) (ψ : Qubits _),
      unitaryEquiv U (unitaryEquiv V ψ) = unitaryEquiv (U * V) ψ := by
    intro U V ψ; ext y; simp only [unitaryEquiv_apply]
    change (U.1 *ᵥ (V.1 *ᵥ ψ.ofLp)) y = ((U.1 * V.1) *ᵥ ψ.ofLp) y
    rw [Matrix.mulVec_mulVec]
  rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq_unitaryEquiv,
    LayeredCircuit.matrix_dagger, hcomp, hcomp]
  let G : Gate 1 := if active then B.matrix * Gate.pauliZ * B.matrix⁻¹ else 1
  have hconj_mat : parB.matrix * U_diag * parB.matrix⁻¹ = place ex G := by
    cases active
    · simp [U_diag, G]
    · simp only [U_diag, G, ↓reduceIte]
      have hlist : ∀ (l : List (Fin n)) (hl : l.Nodup),
          let es := l.map (sysWireEmb k_aux n)
          let hpair : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j := by
            rw [List.pairwise_map]
            exact hl.imp fun {j₁ j₂} hne _ _ h ↦ hne ((injectSysEmb k_aux n).injective h)
          (LayeredCircuit.parCopies B es hpair).matrix * place ex Gate.pauliZ *
              (LayeredCircuit.parCopies B es hpair).matrix⁻¹ =
            place ex (if x ∈ l then B.matrix * Gate.pauliZ * B.matrix⁻¹ else Gate.pauliZ) := by
        intro l
        induction l with
        | nil =>
          intro _; simp
        | cons j ls ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          let ej := sysWireEmb k_aux n j
          let es' := ls.map (sysWireEmb k_aux n)
          have hpair' : es'.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j := by
            rw [List.pairwise_map]
            exact hnd.2.imp fun {j₁ j₂} hne _ _ h ↦ hne ((injectSysEmb k_aux n).injective h)
          have hpair_cons : (ej :: es').Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j := by
            refine List.pairwise_cons.mpr ⟨fun e he u v h ↦ ?_, hpair'⟩
            rw [List.mem_map] at he; rcases he with ⟨t, ht, rfl⟩
            exact hnd.1 (((injectSysEmb k_aux n).injective h) ▸ ht)
          have hsplit : (LayeredCircuit.parCopies B (ej :: es') hpair_cons).matrix =
              (LayeredCircuit.parCopies B es' hpair').matrix * (B.mapWires ej).matrix := by
            rw [LayeredCircuit.matrix_parCopies, LayeredCircuit.matrix_parCopies, List.flatMap_cons,
              Circuit.matrix_append, LayeredCircuit.matrix_eq_circuit_matrix,
              LayeredCircuit.toCircuit_mapWires]
          dsimp only
          change (LayeredCircuit.parCopies B (ej :: es') hpair_cons).matrix * _ *
            (LayeredCircuit.parCopies B (ej :: es') hpair_cons).matrix⁻¹ = _
          rw [hsplit, _root_.mul_inv_rev, LayeredCircuit.matrix_mapWires_eq_place]
          have hcomm_j : ∀ (W : Gate 1), j ≠ x →
              place ej B.matrix * place ex W * (place ej B.matrix)⁻¹ = place ex W := by
            intro W hjx
            have hcm : place ej B.matrix * place ex W = place ex W * place ej B.matrix := by
              have hdisj : ∀ a b : Fin 1, ej a ≠ ex b := by
                intro _ _ h; exact hjx ((injectSysEmb k_aux n).injective h)
              have hc := PlacedGate.comm_of_disjoint ⟨1, B.matrix, ej⟩ ⟨1, W, ex⟩ hdisj
              simpa [PlacedGate.matrix] using hc
            rw [hcm]; group
          by_cases hjx : j = x
          · subst hjx
            have hej_eq : ej = ex := rfl
            rw [hej_eq]
            have hcomm_rest : ∀ (W : Gate 1),
                (LayeredCircuit.parCopies B es' hpair').matrix * place ex W *
                  (LayeredCircuit.parCopies B es' hpair').matrix⁻¹ = place ex W := by
              intro W
              have hcm : (LayeredCircuit.parCopies B es' hpair').matrix * place ex W =
                  place ex W * (LayeredCircuit.parCopies B es' hpair').matrix := by
                rw [LayeredCircuit.matrix_parCopies]
                have hsingle : place ex W = Circuit.matrix [⟨1, W, ex⟩] := by
                  simp [Circuit.matrix, PlacedGate.matrix]
                rw [hsingle]
                refine Circuit.comm_of_disjoint _ _ fun g₁ hg₁ g₂ hg₂ u v ↦ ?_
                simp only [List.mem_singleton] at hg₂; subst hg₂
                simp only [List.mem_flatMap, Circuit.mapWires, List.mem_map] at hg₁
                rcases hg₁ with ⟨e', he', ⟨a', _, rfl⟩⟩
                rw [List.mem_map] at he'; rcases he' with ⟨t, ht, rfl⟩
                intro heq; exact hnd.1 (((injectSysEmb k_aux n).injective heq) ▸ ht)
              rw [hcm]; group
            calc
              (LayeredCircuit.parCopies B es' hpair').matrix * place ex B.matrix *
                  place ex Gate.pauliZ *
                  ((place ex B.matrix)⁻¹ * (LayeredCircuit.parCopies B es' hpair').matrix⁻¹)
                = (LayeredCircuit.parCopies B es' hpair').matrix *
                    place ex (B.matrix * Gate.pauliZ * B.matrix⁻¹) *
                    (LayeredCircuit.parCopies B es' hpair').matrix⁻¹ := by
                  rw [map_mul, map_mul, map_inv]; group
              _ = place ex (B.matrix * Gate.pauliZ * B.matrix⁻¹) := hcomm_rest _
              _ = _ := by simp
          · calc
              (LayeredCircuit.parCopies B es' hpair').matrix * place ej B.matrix *
                  place ex Gate.pauliZ *
                  ((place ej B.matrix)⁻¹ * (LayeredCircuit.parCopies B es' hpair').matrix⁻¹)
                = (LayeredCircuit.parCopies B es' hpair').matrix *
                    (place ej B.matrix * place ex Gate.pauliZ * (place ej B.matrix)⁻¹) *
                    (LayeredCircuit.parCopies B es' hpair').matrix⁻¹ := by group
              _ = (LayeredCircuit.parCopies B es' hpair').matrix * place ex Gate.pauliZ *
                    (LayeredCircuit.parCopies B es' hpair').matrix⁻¹ := by rw [hcomm_j _ hjx]
              _ = place ex (if x ∈ ls then B.matrix * Gate.pauliZ * B.matrix⁻¹ else Gate.pauliZ) :=
                  ih hnd.2
              _ = _ := by
                have hiff : x ∈ j :: ls ↔ x ∈ ls := by simp [Ne.symm hjx]
                rw [if_congr hiff rfl rfl]
      simpa [parB, sysSingleEmbs] using hlist (List.finRange n) (List.nodup_finRange n)
  rw [hconj_mat]
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, place_apply]
  have hiff_b : ∀ b : Bool,
      ((∀ j, (¬∃ i : Fin 1, ex i = j) → y j = Fin.append (Fin.append a ctrl) φ j) ∧
        y (ex 0) = b) ↔
      y = Fin.append (Fin.append a ctrl) (Function.update φ x b) := by
    intro b; constructor
    · intro ⟨h1, h2⟩; funext w
      by_cases hw : w = injectSysEmb k_aux n x
      · subst hw
        have hval := injectSysEmb_val k_aux n x
        rw [finAppend_of_ge _ _ _ (by omega)]
        have hidx : (⟨(injectSysEmb k_aux n x).val - (k_aux + Nat.clog 2 n), by omega⟩ : Fin n) =
            x := Fin.ext (by dsimp only; omega)
        rw [hidx, Function.update_self]; exact h2
      · rw [h1 w (fun ⟨i, hi⟩ ↦ hw ((hex_apply i).symm.trans hi).symm)]
        by_cases hwd : w.val < k_aux + Nat.clog 2 n
        · rw [finAppend_of_lt _ _ w hwd, finAppend_of_lt _ _ w hwd]
        · rw [finAppend_of_ge _ _ w (by omega), finAppend_of_ge _ _ w (by omega)]
          have hne : (⟨w.val - (k_aux + Nat.clog 2 n), by omega⟩ : Fin n) ≠ x := fun h ↦ hw (by
            have hv := congrArg Fin.val h; dsimp only at hv
            exact Fin.ext (by rw [injectSysEmb_val]; omega))
          rw [Function.update_of_ne hne]
    · intro h; subst h
      refine ⟨fun w hw ↦ ?_, ?_⟩
      · by_cases hwd : w.val < k_aux + Nat.clog 2 n
        · rw [finAppend_of_lt _ _ w hwd, finAppend_of_lt _ _ w hwd]
        · rw [finAppend_of_ge _ _ w (by omega), finAppend_of_ge _ _ w (by omega)]
          have hne : (⟨w.val - (k_aux + Nat.clog 2 n), by omega⟩ : Fin n) ≠ x := fun h ↦
            hw ⟨0, by
              have hv := congrArg Fin.val h; dsimp only at hv
              exact Fin.ext (by rw [hex_apply, injectSysEmb_val]; omega)⟩
          rw [Function.update_of_ne hne]
      · have hval := injectSysEmb_val k_aux n x
        rw [hex_apply, finAppend_of_ge _ _ _ (by omega)]
        have hidx : (⟨(injectSysEmb k_aux n x).val - (k_aux + Nat.clog 2 n), by omega⟩ : Fin n) =
            x := Fin.ext (by dsimp only; omega)
        rw [hidx, Function.update_self]
  by_cases hall : ∀ j, (¬∃ i : Fin 1, ex i = j) → y j = Fin.append (Fin.append a ctrl) φ j
  · rw [ite_eq_left hall]
    have hcomp_y : y ∘ ex = fun _ : Fin 1 ↦ y (ex 0) := rfl
    have hcomp_x : Fin.append (Fin.append a ctrl) φ ∘ ex = fun _ : Fin 1 ↦ φ x :=
      funext fun _ ↦ by rw [Function.comp_apply, hex_apply, hsys_val]
    rw [hcomp_y, hcomp_x]
    cases hyx : y (ex 0)
    · have hf : y = Fin.append (Fin.append a ctrl) (Function.update φ x false) :=
        (hiff_b false).mp ⟨hall, hyx⟩
      have ht : y ≠ Fin.append (Fin.append a ctrl) (Function.update φ x true) := fun h ↦ by
        have := ((hiff_b true).mpr h).2; simp [hyx] at this
      rw [ite_eq_left (c := y = Fin.append (Fin.append a ctrl) (Function.update φ x false)) hf,
        ite_eq_right (c := y = Fin.append (Fin.append a ctrl) (Function.update φ x true)) ht]
      simp only [add_zero]; rfl
    · have ht : y = Fin.append (Fin.append a ctrl) (Function.update φ x true) :=
        (hiff_b true).mp ⟨hall, hyx⟩
      have hf : y ≠ Fin.append (Fin.append a ctrl) (Function.update φ x false) := fun h ↦ by
        have := ((hiff_b false).mpr h).2; simp [hyx] at this
      rw [ite_eq_right (c := y = Fin.append (Fin.append a ctrl) (Function.update φ x false)) hf,
        ite_eq_left (c := y = Fin.append (Fin.append a ctrl) (Function.update φ x true)) ht]
      simp only [zero_add]; rfl
  · rw [ite_eq_right hall,
      ite_eq_right (c := y = Fin.append (Fin.append a ctrl) (Function.update φ x false))
        (fun h ↦ hall ((hiff_b false).mpr h).1),
      ite_eq_right (c := y = Fin.append (Fin.append a ctrl) (Function.update φ x true))
        (fun h ↦ hall ((hiff_b true).mpr h).1)]
    simp

/-! ### `Inject-Select(Q/P)` and `Inject-Select*(Q/P)` (Eq. (10), §2.2, §2.3, Table 1) -/

/-- Section 2.1 Eq. (10) `Inject-Select(Q)` on `2 + ⌈log₂ n⌉ + n` qubits
(`0, 1 = P₁`, `2..d+1 = p`, `d+2..d+n+1 = ψ`). -/
def injectSelectQCircuit (n : ℕ) : LayeredCircuit (2 + Nat.clog 2 n + n) :=
  injectMidCircuit 2 n selectQCircuit

/-- Section 2.1 Eq. (10) `Inject-Select(P)` on `1 + ⌈log₂ n⌉ + n` qubits
(`0 = P₂`, `1..d = q`, `d+1..d+n = ψ`). -/
def injectSelectPCircuit (n : ℕ) : LayeredCircuit (1 + Nat.clog 2 n + n) :=
  injectMidCircuit 1 n selectPCircuit

/-- Exact Eq. (10) evaluation of `injectSelectQCircuit n`. -/
theorem injectSelectQCircuit_eval_ket {n : ℕ} (a : Fin 2 → Bool) (p : Fin n) (φ : Fin n → Bool) :
    (injectSelectQCircuit n).eval
      (ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val)) φ)) =
      (selectQGate a).1 (fun _ ↦ false) (fun _ ↦ φ p) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val))
          (Function.update φ p false)) +
      (selectQGate a).1 (fun _ ↦ true) (fun _ ↦ φ p) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val))
          (Function.update φ p true)) :=
  injectMidCircuit_eval_ket selectQCircuit selectQGate selectQCircuit_eval_ket a p φ

/-- Exact Eq. (10) evaluation of `injectSelectPCircuit n`. -/
theorem injectSelectPCircuit_eval_ket {n : ℕ} (b : Bool) (q : Fin n) (φ : Fin n → Bool) :
    (injectSelectPCircuit n).eval
      (ket (Fin.append (Fin.append (fun _ : Fin 1 ↦ b) (natToBits (Nat.clog 2 n) q.val)) φ)) =
      (selectPGate b).1 (fun _ ↦ false) (fun _ ↦ φ q) •
        ket (Fin.append (Fin.append (fun _ : Fin 1 ↦ b) (natToBits (Nat.clog 2 n) q.val))
          (Function.update φ q false)) +
      (selectPGate b).1 (fun _ ↦ true) (fun _ ↦ φ q) •
        ket (Fin.append (Fin.append (fun _ : Fin 1 ↦ b) (natToBits (Nat.clog 2 n) q.val))
          (Function.update φ q true)) :=
  injectMidCircuit_eval_ket selectPCircuit (fun a ↦ selectPGate (a 0)) selectPCircuit_eval_ket
    (fun _ ↦ b) q φ

private def dropAux1Emb (n : ℕ) :
    Fin (1 + Nat.clog 2 n + n) ↪ Fin (2 + Nat.clog 2 n + n) :=
  ⟨fun i ↦ if h : i.val = 0 then ⟨0, by omega⟩ else ⟨i.val + 1, by omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij; dsimp only at hv
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceDIte] at hv; omega
    · simp only [hi, hj, ↓reduceDIte] at hv; omega
    · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext (by omega)⟩

private lemma dropAux1Emb_zero (n : ℕ) : (dropAux1Emb n 0).val = 0 := rfl

private lemma dropAux1Emb_pos (n : ℕ) (i : Fin (1 + Nat.clog 2 n + n)) (hi : i.val ≠ 0) :
    (dropAux1Emb n i).val = i.val + 1 := by
  change (if h : i.val = 0 then (⟨0, _⟩ : Fin _) else ⟨i.val + 1, _⟩).val = i.val + 1
  rw [dite_eq_right hi]

/-- Section 2.2 `Inject-Select*(Q)` on `2 + ⌈log₂ n⌉ + n` qubits:
`Z_0 · Z_1 · (C_Y† · 0-ctrl-Inject*(Z) · C_Y) · (C_X† · 1-ctrl-Inject*(Z) · C_X)`.
Exact `T`-count `16(n - 1)`, exact `T`-depth `16 ⌈log₂ n⌉`, `0` ancillae. -/
def injectSelectQStarCircuit (n : ℕ) : LayeredCircuit (2 + Nat.clog 2 n + n) :=
  let cInjZ := (ctrlInjectZStarCircuit n).mapWires (dropAux1Emb n)
  let x0 : LayeredCircuit (2 + Nat.clog 2 n + n) :=
    LayeredCircuit.single1 .gX rfl ⟨0, by omega⟩
  LayeredCircuit.single1 .gZ rfl ⟨0, by omega⟩ ++
    LayeredCircuit.single1 .gZ rfl ⟨1, by omega⟩ ++
    (basisYCircuit 2 n).dagger ++
    x0 ++ cInjZ ++ x0 ++
    basisYCircuit 2 n ++
    (basisXCircuit 2 n).dagger ++
    cInjZ ++
    basisXCircuit 2 n

/-- Section 2.2 `Inject-Select*(P)` on `1 + ⌈log₂ n⌉ + n` qubits:
`(C_X† · 0-ctrl-Inject*(Z) · C_X) · (C_Y† · 1-ctrl-Inject*(Z) · C_Y)`.
Exact `T`-count `16(n - 1)`, exact `T`-depth `16 ⌈log₂ n⌉`, `0` ancillae. -/
def injectSelectPStarCircuit (n : ℕ) : LayeredCircuit (1 + Nat.clog 2 n + n) :=
  let x0 : LayeredCircuit (1 + Nat.clog 2 n + n) :=
    LayeredCircuit.single1 .gX rfl ⟨0, by omega⟩
  (basisXCircuit 1 n).dagger ++
    x0 ++ ctrlInjectZStarCircuit n ++ x0 ++
    basisXCircuit 1 n ++
    (basisYCircuit 1 n).dagger ++
    ctrlInjectZStarCircuit n ++
    basisYCircuit 1 n

private lemma eval_cInjZ_dropAux1 {n : ℕ} (a : Fin 2 → Bool) (p : Fin n) (φ : Fin n → Bool) :
    ((ctrlInjectZStarCircuit n).mapWires (dropAux1Emb n)).eval
      (ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val)) φ)) =
      (if a 0 && φ p then (-1 : ℂ) else 1) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val)) φ) := by
  have hcomp : Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val)) φ ∘ dropAux1Emb n =
      Fin.append (Fin.append (fun _ : Fin 1 ↦ a 0) (natToBits (Nat.clog 2 n) p.val)) φ := by
    funext i
    rw [Function.comp_apply]
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0
      subst hi
      rw [finAppend_of_lt _ _ _ (by rw [dropAux1Emb_zero]; omega),
        finAppend_of_lt _ _ _ (by dsimp only; rw [dropAux1Emb_zero]; omega),
        finAppend_of_lt _ _ (0 : Fin _) (by dsimp only [Fin.val_zero]; omega),
        finAppend_of_lt _ _ _ (by dsimp only [Fin.val_zero]; omega)]
      rfl
    · by_cases hid : i.val < 1 + Nat.clog 2 n
      · rw [finAppend_of_lt _ _ _ (by rw [dropAux1Emb_pos n i hi0]; omega),
          finAppend_of_ge _ _ _ (by dsimp only; rw [dropAux1Emb_pos n i hi0]; omega),
          finAppend_of_lt _ _ i hid,
          finAppend_of_ge _ _ _ (by dsimp only; omega)]
        congr 1; exact Fin.ext (by dsimp only; rw [dropAux1Emb_pos n i hi0]; omega)
      · rw [finAppend_of_ge _ _ _ (by rw [dropAux1Emb_pos n i hi0]; omega),
          finAppend_of_ge _ _ i (by omega)]
        congr 1; exact Fin.ext (by dsimp only; rw [dropAux1Emb_pos n i hi0]; omega)
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, hcomp]
  have h1 := congrArg (fun ψ : Qubits (1 + Nat.clog 2 n + n) ↦ ψ.ofLp (y ∘ dropAux1Emb n))
    (ctrlInjectZStarCircuit_eval_ket (a 0) p φ)
  rw [LayeredCircuit.eval_ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply] at h1
  rw [h1]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  have hiff : (AgreeOff (dropAux1Emb n) y
      (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val)) φ) ∧
      y ∘ dropAux1Emb n =
        Fin.append (Fin.append (fun _ : Fin 1 ↦ a 0) (natToBits (Nat.clog 2 n) p.val)) φ) ↔
      y = Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val)) φ := by
    constructor
    · intro ⟨hA, hB⟩; funext w
      by_cases hw1 : w.val = 1
      · refine hA w fun i hi ↦ ?_
        have hv := congrArg Fin.val hi
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [dropAux1Emb_zero] at hv; omega
        · rw [dropAux1Emb_pos n i hi0] at hv; omega
      · by_cases hw0 : w.val = 0
        · have h0 := congrFun hB 0
          have he : dropAux1Emb n 0 = w := Fin.ext (by rw [dropAux1Emb_zero]; omega)
          rw [Function.comp_apply, he] at h0
          rw [h0, ← hcomp, Function.comp_apply, he]
        · have hi := congrFun hB ⟨w.val - 1, by omega⟩
          have he : dropAux1Emb n ⟨w.val - 1, by omega⟩ = w :=
            Fin.ext (by rw [dropAux1Emb_pos n _ (by dsimp only; omega)]; dsimp only; omega)
          rw [Function.comp_apply, he] at hi
          rw [hi, ← hcomp, Function.comp_apply, he]
    · intro h; subst h; exact ⟨AgreeOff.refl _ _, hcomp⟩
  by_cases hy : y = Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val)) φ
  · rw [ite_eq_left hy, ite_eq_left (hiff.mpr hy).1, ite_eq_left (hiff.mpr hy).2]
  · rw [ite_eq_right hy, mul_zero]
    by_cases hA : AgreeOff (dropAux1Emb n) y
        (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val)) φ)
    · rw [ite_eq_left hA, ite_eq_right (fun hB ↦ hy (hiff.mp ⟨hA, hB⟩)), mul_zero]
    · rw [ite_eq_right hA]

private lemma append_aux_apply {k_aux n : ℕ} (a : Fin k_aux → Bool)
    (ctrl : Fin (Nat.clog 2 n) → Bool) (ψ : Fin n → Bool) (j : Fin k_aux) :
    Fin.append (Fin.append a ctrl) ψ ⟨j.val, by omega⟩ = a j := by
  rw [finAppend_of_lt _ _ _ (by dsimp only; omega), finAppend_of_lt _ _ _ (by dsimp only; omega)]

private lemma update_aux_append {k_aux n : ℕ} (a : Fin k_aux → Bool)
    (ctrl : Fin (Nat.clog 2 n) → Bool) (ψ : Fin n → Bool) (j : ℕ) (hj : j < k_aux) (b : Bool) :
    Function.update (Fin.append (Fin.append a ctrl) ψ) ⟨j, by omega⟩ b =
      Fin.append (Fin.append (Function.update a ⟨j, hj⟩ b) ctrl) ψ := by
  funext w
  by_cases hwj : w.val = j
  · have h1 : w = ⟨j, by omega⟩ := Fin.ext hwj
    rw [h1, Function.update_self, finAppend_of_lt _ _ _ (by dsimp only; omega),
      finAppend_of_lt _ _ _ (by dsimp only; omega), Function.update_self]
  · have hne : w ≠ ⟨j, by omega⟩ := fun h ↦ hwj (congrArg Fin.val h)
    rw [Function.update_of_ne hne]
    by_cases hwd : w.val < k_aux + Nat.clog 2 n
    · rw [finAppend_of_lt _ _ w hwd, finAppend_of_lt _ _ w hwd]
      by_cases hwk : w.val < k_aux
      · rw [finAppend_of_lt _ _ _ (by dsimp only; exact hwk),
          finAppend_of_lt _ _ _ (by dsimp only; exact hwk)]
        have hnej : (⟨w.val, hwk⟩ : Fin k_aux) ≠ ⟨j, hj⟩ := fun h ↦ hwj (congrArg Fin.val h)
        rw [Function.update_of_ne hnej]
      · rw [finAppend_of_ge _ _ _ (by dsimp only; omega),
          finAppend_of_ge _ _ _ (by dsimp only; omega)]
    · rw [finAppend_of_ge _ _ w (by omega), finAppend_of_ge _ _ w (by omega)]

/-- Section 2.2 exact equivalence: `injectSelectQStarCircuit n` implements the exact same action
as `injectSelectQCircuit n` on every valid index `p : Fin n`. -/
theorem injectSelectQStarCircuit_eval_ket {n : ℕ} (a : Fin 2 → Bool) (p : Fin n)
    (φ : Fin n → Bool) :
    (injectSelectQStarCircuit n).eval
      (ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val)) φ)) =
      (injectSelectQCircuit n).eval
        (ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val)) φ)) := by
  let ctrl := natToBits (Nat.clog 2 n) p.val
  let cInjZ := (ctrlInjectZStarCircuit n).mapWires (dropAux1Emb n)
  let x0 : LayeredCircuit (2 + Nat.clog 2 n + n) := LayeredCircuit.single1 .gX rfl ⟨0, by omega⟩
  have hY_mid : ∀ ψ : Fin n → Bool,
      (x0 ++ cInjZ ++ x0).eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if !a 0 && ψ p then (-1 : ℂ) else 1) • ket (Fin.append (Fin.append a ctrl) ψ) := by
    intro ψ
    have ha0_at : ∀ (a' : Fin 2 → Bool),
        Fin.append (Fin.append a' ctrl) ψ ⟨0, by omega⟩ = a' 0 := fun a' ↦
      append_aux_apply a' ctrl ψ (0 : Fin 2)
    have hupd_a : ∀ (a' : Fin 2 → Bool) (b : Bool),
        Function.update (Fin.append (Fin.append a' ctrl) ψ) ⟨0, by omega⟩ b =
          Fin.append (Fin.append (Function.update a' 0 b) ctrl) ψ :=
      fun a' b ↦ update_aux_append a' ctrl ψ 0 (by omega) b
    simp only [LayeredCircuit.eval_append, x0, eval_single1_pauliX, ha0_at, hupd_a, cInjZ, ctrl,
      eval_cInjZ_dropAux1, map_smul, Function.update_self, Function.update_idem, Bool.not_not]
    rw [Function.update_eq_self]
  let YBlk := (basisYCircuit 2 n).dagger ++ (x0 ++ cInjZ ++ x0) ++ basisYCircuit 2 n
  let XBlk := (basisXCircuit 2 n).dagger ++ cInjZ ++ basisXCircuit 2 n
  have hY_blk : ∀ ψ : Fin n → Bool,
      YBlk.eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if !a 0 then pauliY else (1 : Gate 1)).1 (fun _ ↦ false) (fun _ ↦ ψ p) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ p false)) +
        (if !a 0 then pauliY else (1 : Gate 1)).1 (fun _ ↦ true) (fun _ ↦ ψ p) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ p true)) := by
    intro ψ
    simpa only [YBlk, basisYCircuit, gateBY_conj_Z] using
      basisConj_eval_ket gateBYCircuit (x0 ++ cInjZ ++ x0) a ctrl p (!a 0) hY_mid ψ
  have hX_blk : ∀ ψ : Fin n → Bool,
      XBlk.eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if a 0 then Gate.not else (1 : Gate 1)).1 (fun _ ↦ false) (fun _ ↦ ψ p) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ p false)) +
        (if a 0 then Gate.not else (1 : Gate 1)).1 (fun _ ↦ true) (fun _ ↦ ψ p) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ p true)) := by
    intro ψ
    simpa only [XBlk, basisXCircuit, gateBX_conj_Z] using
      basisConj_eval_ket gateBXCircuit cInjZ a ctrl p (a 0) (eval_cInjZ_dropAux1 a p) ψ
  have hrew : injectSelectQStarCircuit n =
      (LayeredCircuit.single1 .gZ rfl ⟨0, by omega⟩ ++
        LayeredCircuit.single1 .gZ rfl ⟨1, by omega⟩) ++ YBlk ++ XBlk := by
    simp only [injectSelectQStarCircuit, YBlk, XBlk, cInjZ, x0, LayeredCircuit.append_assoc]
  rw [hrew, LayeredCircuit.eval_append (C₂ := XBlk), LayeredCircuit.eval_append (C₂ := YBlk),
    LayeredCircuit.eval_append (C₂ := LayeredCircuit.single1 .gZ rfl ⟨1, by omega⟩),
    eval_single1_pauliZ, map_smul, eval_single1_pauliZ, smul_smul,
    map_smul, hY_blk, map_smul, map_add, map_smul, map_smul, hX_blk, hX_blk,
    injectSelectQCircuit_eval_ket]
  have h0 : Fin.append (Fin.append a ctrl) φ ⟨0, by omega⟩ = a 0 :=
    append_aux_apply a ctrl φ (0 : Fin 2)
  have h1 : Fin.append (Fin.append a ctrl) φ ⟨1, by omega⟩ = a 1 :=
    append_aux_apply a ctrl φ (1 : Fin 2)
  rw [h0, h1, selectQGate_apply, selectQGate_apply]
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases hφp : φ p <;>
    (simp [pauliY_apply, Gate.not_apply, funext_iff, Function.update_idem, Function.update_self];
     rfl)

/-- Section 2.2 exact equivalence: `injectSelectPStarCircuit n` implements the exact same action
as `injectSelectPCircuit n` on every valid index `q : Fin n`. -/
theorem injectSelectPStarCircuit_eval_ket {n : ℕ} (b : Bool) (q : Fin n) (φ : Fin n → Bool) :
    (injectSelectPStarCircuit n).eval
      (ket (Fin.append (Fin.append (fun _ : Fin 1 ↦ b) (natToBits (Nat.clog 2 n) q.val)) φ)) =
      (injectSelectPCircuit n).eval
        (ket (Fin.append (Fin.append (fun _ : Fin 1 ↦ b) (natToBits (Nat.clog 2 n) q.val)) φ)) := by
  let a : Fin 1 → Bool := fun _ ↦ b
  let ctrl := natToBits (Nat.clog 2 n) q.val
  let x0 : LayeredCircuit (1 + Nat.clog 2 n + n) := LayeredCircuit.single1 .gX rfl ⟨0, by omega⟩
  have hX_mid : ∀ ψ : Fin n → Bool,
      (x0 ++ ctrlInjectZStarCircuit n ++ x0).eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if !b && ψ q then (-1 : ℂ) else 1) • ket (Fin.append (Fin.append a ctrl) ψ) := by
    intro ψ
    have hupd : ∀ c : Bool,
        Function.update (Fin.append (Fin.append (fun _ : Fin 1 ↦ c) ctrl) ψ) ⟨0, by omega⟩
          (!Fin.append (Fin.append (fun _ : Fin 1 ↦ c) ctrl) ψ ⟨0, by omega⟩) =
        Fin.append (Fin.append (fun _ : Fin 1 ↦ !c) ctrl) ψ := by
      intro c
      have h0 : Fin.append (Fin.append (fun _ : Fin 1 ↦ c) ctrl) ψ ⟨0, by omega⟩ = c :=
        append_aux_apply (fun _ : Fin 1 ↦ c) ctrl ψ (0 : Fin 1)
      rw [h0, update_aux_append _ ctrl ψ 0 (by omega)]
      congr 2; funext i; rw [Fin.eq_zero i]; rfl
    rw [LayeredCircuit.eval_append, LayeredCircuit.eval_append]
    simp only [x0, eval_single1_pauliX, a, hupd, ctrl, ctrlInjectZStarCircuit_eval_ket, map_smul,
      Bool.not_not]
  let XBlk := (basisXCircuit 1 n).dagger ++ (x0 ++ ctrlInjectZStarCircuit n ++ x0) ++
    basisXCircuit 1 n
  let YBlk := (basisYCircuit 1 n).dagger ++ ctrlInjectZStarCircuit n ++ basisYCircuit 1 n
  have hX_blk : ∀ ψ : Fin n → Bool,
      XBlk.eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if !b then Gate.not else (1 : Gate 1)).1 (fun _ ↦ false) (fun _ ↦ ψ q) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ q false)) +
        (if !b then Gate.not else (1 : Gate 1)).1 (fun _ ↦ true) (fun _ ↦ ψ q) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ q true)) := by
    intro ψ
    simpa only [XBlk, basisXCircuit, gateBX_conj_Z] using
      basisConj_eval_ket gateBXCircuit (x0 ++ ctrlInjectZStarCircuit n ++ x0) a ctrl q (!b) hX_mid ψ
  have hY_blk : ∀ ψ : Fin n → Bool,
      YBlk.eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if b then pauliY else (1 : Gate 1)).1 (fun _ ↦ false) (fun _ ↦ ψ q) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ q false)) +
        (if b then pauliY else (1 : Gate 1)).1 (fun _ ↦ true) (fun _ ↦ ψ q) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ q true)) := by
    intro ψ
    simpa only [YBlk, basisYCircuit, gateBY_conj_Z] using
      basisConj_eval_ket gateBYCircuit (ctrlInjectZStarCircuit n) a ctrl q b
        (ctrlInjectZStarCircuit_eval_ket b q) ψ
  have hrew : injectSelectPStarCircuit n = XBlk ++ YBlk := by
    simp only [injectSelectPStarCircuit, XBlk, YBlk, x0, LayeredCircuit.append_assoc]
  rw [hrew, LayeredCircuit.eval_append (C₂ := YBlk), hX_blk, map_add, map_smul, map_smul,
    hY_blk, hY_blk, injectSelectPCircuit_eval_ket, selectPGate_apply, selectPGate_apply]
  cases b <;> cases hφq : φ q <;>
    (simp [pauliY_apply, Gate.not_apply, funext_iff, Function.update_idem, Function.update_self];
     rfl)

/-! ### Controlled `Inject-Select*(Q)`, `Inject-Select*(Q₁)`, and `Inject-Select*(P)` (§2.1–2.3) -/

/-- Externally controlled 1-bit `Inject-Select*(Q₁)` of Section 2.3 (`Eq. (15)` / `\eqref{hi}`)
on `2 + ⌈log₂ n⌉ + n` qubits (`0 = ctrl`, `1 = P₁`, `2..d+1 = p`, `d+2..d+n+1 = ψ`):
applies `Q_{P₁}` (`+Y` for `P₁ = false`, `-X` for `P₁ = true`) on qubit `p` iff `ctrl = true`,
and identity when `ctrl = false`. Exact `T`-count `16(n - 1) + 14` (`n ≥ 1`), exact `T`-depth
`16 ⌈log₂ n⌉ + 8` (`n ≥ 1`), `0` ancillae. -/
def ctrlInjectSelectQ1StarCircuit (n : ℕ) : LayeredCircuit (2 + Nat.clog 2 n + n) :=
  let x1 : LayeredCircuit (2 + Nat.clog 2 n + n) :=
    LayeredCircuit.single1 .gX rfl ⟨1, by omega⟩
  LayeredCircuit.single2 .gCZ rfl ⟨0, by omega⟩ ⟨1, by omega⟩ (by
      intro h; have := congrArg Fin.val h; simp at this) ++
    (basisYCircuit 2 n).dagger ++
    x1 ++ ctrl2InjectZStarCircuit n ++ x1 ++
    basisYCircuit 2 n ++
    (basisXCircuit 2 n).dagger ++
    ctrl2InjectZStarCircuit n ++
    basisXCircuit 2 n

/-- Exact evaluation of `ctrlInjectSelectQ1StarCircuit n`: applies `selectQ1Gate p₁` to qubit `p`
when `c = true`, and acts as identity when `c = false`. -/
theorem ctrlInjectSelectQ1StarCircuit_eval_ket {n : ℕ} (c p₁ : Bool) (p : Fin n)
    (φ : Fin n → Bool) :
    let a : Fin 2 → Bool := fun i ↦ if i = 0 then c else p₁
    (ctrlInjectSelectQ1StarCircuit n).eval
      (ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val)) φ)) =
      let G : Gate 1 := if c then selectQ1Gate p₁ else 1
      G.1 (fun _ ↦ false) (fun _ ↦ φ p) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val))
          (Function.update φ p false)) +
      G.1 (fun _ ↦ true) (fun _ ↦ φ p) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val))
          (Function.update φ p true)) := by
  intro a
  let ctrl := natToBits (Nat.clog 2 n) p.val
  let x1 : LayeredCircuit (2 + Nat.clog 2 n + n) := LayeredCircuit.single1 .gX rfl ⟨1, by omega⟩
  have hY_mid : ∀ ψ : Fin n → Bool,
      (x1 ++ ctrl2InjectZStarCircuit n ++ x1).eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if c && !p₁ && ψ p then (-1 : ℂ) else 1) • ket (Fin.append (Fin.append a ctrl) ψ) := by
    intro ψ
    have hupd : ∀ b : Bool,
        Function.update (Fin.append (Fin.append (fun i : Fin 2 ↦ if i = 0 then c else b) ctrl) ψ)
          ⟨1, by omega⟩
          (!Fin.append (Fin.append (fun i : Fin 2 ↦ if i = 0 then c else b) ctrl) ψ ⟨1, by omega⟩)
        = Fin.append (Fin.append (fun i : Fin 2 ↦ if i = 0 then c else !b) ctrl) ψ := by
      intro b
      have h1 : Fin.append (Fin.append (fun i : Fin 2 ↦ if i = 0 then c else b) ctrl) ψ
          ⟨1, by omega⟩ = b :=
        append_aux_apply (fun i : Fin 2 ↦ if i = 0 then c else b) ctrl ψ (1 : Fin 2)
      rw [h1, update_aux_append _ ctrl ψ 1 (by omega)]
      congr 2; funext i; fin_cases i <;> rfl
    rw [LayeredCircuit.eval_append, LayeredCircuit.eval_append]
    simp only [x1, eval_single1_pauliX, a, hupd, ctrl, ctrl2InjectZStarCircuit_eval_ket, map_smul,
      Bool.not_not]
    rfl
  let YBlk := (basisYCircuit 2 n).dagger ++ (x1 ++ ctrl2InjectZStarCircuit n ++ x1) ++
    basisYCircuit 2 n
  let XBlk := (basisXCircuit 2 n).dagger ++ ctrl2InjectZStarCircuit n ++ basisXCircuit 2 n
  have hY_blk : ∀ ψ : Fin n → Bool,
      YBlk.eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if c && !p₁ then pauliY else (1 : Gate 1)).1 (fun _ ↦ false) (fun _ ↦ ψ p) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ p false)) +
        (if c && !p₁ then pauliY else (1 : Gate 1)).1 (fun _ ↦ true) (fun _ ↦ ψ p) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ p true)) := by
    intro ψ
    simpa only [YBlk, basisYCircuit, gateBY_conj_Z] using
      basisConj_eval_ket gateBYCircuit (x1 ++ ctrl2InjectZStarCircuit n ++ x1) a ctrl p
        (c && !p₁) hY_mid ψ
  have hX_blk : ∀ ψ : Fin n → Bool,
      XBlk.eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if c && p₁ then Gate.not else (1 : Gate 1)).1 (fun _ ↦ false) (fun _ ↦ ψ p) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ p false)) +
        (if c && p₁ then Gate.not else (1 : Gate 1)).1 (fun _ ↦ true) (fun _ ↦ ψ p) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ p true)) := by
    intro ψ
    have hc2 : ∀ z : Fin n → Bool,
        (ctrl2InjectZStarCircuit n).eval (ket (Fin.append (Fin.append a ctrl) z)) =
          (if c && p₁ && z p then (-1 : ℂ) else 1) • ket (Fin.append (Fin.append a ctrl) z) := by
      intro z; simpa [a] using ctrl2InjectZStarCircuit_eval_ket a p z
    simpa only [XBlk, basisXCircuit, gateBX_conj_Z] using
      basisConj_eval_ket gateBXCircuit (ctrl2InjectZStarCircuit n) a ctrl p (c && p₁) hc2 ψ
  have hrew : ctrlInjectSelectQ1StarCircuit n =
      LayeredCircuit.single2 .gCZ rfl ⟨0, by omega⟩ ⟨1, by omega⟩ (by
        intro h; have := congrArg Fin.val h; simp at this) ++ YBlk ++ XBlk := by
    simp only [ctrlInjectSelectQ1StarCircuit, YBlk, XBlk, x1, LayeredCircuit.append_assoc]
  rw [hrew, LayeredCircuit.eval_append (C₂ := XBlk), LayeredCircuit.eval_append (C₂ := YBlk),
    eval_single2_cz, map_smul, hY_blk, map_smul, map_add, map_smul, map_smul, hX_blk, hX_blk]
  have h0 : Fin.append (Fin.append a ctrl) φ ⟨0, by omega⟩ = c :=
    append_aux_apply a ctrl φ (0 : Fin 2)
  have h1 : Fin.append (Fin.append a ctrl) φ ⟨1, by omega⟩ = p₁ :=
    append_aux_apply a ctrl φ (1 : Fin 2)
  rw [h0, h1]
  cases c <;> cases p₁ <;> cases hφp : φ p <;>
    (simp [selectQ1Gate_apply, pauliY_apply, Gate.not_apply, funext_iff, Function.update_idem,
      Function.update_self]; rfl)

/-- Externally controlled `Inject-Select*(P)` of Section 2.1–2.3 on `2 + ⌈log₂ n⌉ + n` qubits
(`0 = ctrl`, `1 = P₂`, `2..d+1 = q`, `d+2..d+n+1 = ψ`): applies `selectPGate p₂` on qubit `q` iff
`ctrl = true`, and identity otherwise. Exact `T`-count `16(n - 1) + 14` (`n ≥ 1`), exact `T`-depth
`16 ⌈log₂ n⌉ + 8` (`n ≥ 1`), `0` ancillae. -/
def ctrlInjectSelectPStarCircuit (n : ℕ) : LayeredCircuit (2 + Nat.clog 2 n + n) :=
  let x1 : LayeredCircuit (2 + Nat.clog 2 n + n) :=
    LayeredCircuit.single1 .gX rfl ⟨1, by omega⟩
  (basisXCircuit 2 n).dagger ++
    x1 ++ ctrl2InjectZStarCircuit n ++ x1 ++
    basisXCircuit 2 n ++
    (basisYCircuit 2 n).dagger ++
    ctrl2InjectZStarCircuit n ++
    basisYCircuit 2 n

/-- Exact evaluation of `ctrlInjectSelectPStarCircuit n`. -/
theorem ctrlInjectSelectPStarCircuit_eval_ket {n : ℕ} (c p₂ : Bool) (q : Fin n)
    (φ : Fin n → Bool) :
    let a : Fin 2 → Bool := fun i ↦ if i = 0 then c else p₂
    (ctrlInjectSelectPStarCircuit n).eval
      (ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) q.val)) φ)) =
      let G : Gate 1 := if c then selectPGate p₂ else 1
      G.1 (fun _ ↦ false) (fun _ ↦ φ q) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) q.val))
          (Function.update φ q false)) +
      G.1 (fun _ ↦ true) (fun _ ↦ φ q) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) q.val))
          (Function.update φ q true)) := by
  intro a
  let ctrl := natToBits (Nat.clog 2 n) q.val
  let x1 : LayeredCircuit (2 + Nat.clog 2 n + n) := LayeredCircuit.single1 .gX rfl ⟨1, by omega⟩
  have hX_mid : ∀ ψ : Fin n → Bool,
      (x1 ++ ctrl2InjectZStarCircuit n ++ x1).eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if c && !p₂ && ψ q then (-1 : ℂ) else 1) • ket (Fin.append (Fin.append a ctrl) ψ) := by
    intro ψ
    have hupd : ∀ b : Bool,
        Function.update (Fin.append (Fin.append (fun i : Fin 2 ↦ if i = 0 then c else b) ctrl) ψ)
          ⟨1, by omega⟩
          (!Fin.append (Fin.append (fun i : Fin 2 ↦ if i = 0 then c else b) ctrl) ψ ⟨1, by omega⟩)
        = Fin.append (Fin.append (fun i : Fin 2 ↦ if i = 0 then c else !b) ctrl) ψ := by
      intro b
      have h1 : Fin.append (Fin.append (fun i : Fin 2 ↦ if i = 0 then c else b) ctrl) ψ
          ⟨1, by omega⟩ = b :=
        append_aux_apply (fun i : Fin 2 ↦ if i = 0 then c else b) ctrl ψ (1 : Fin 2)
      rw [h1, update_aux_append _ ctrl ψ 1 (by omega)]
      congr 2; funext i; fin_cases i <;> rfl
    rw [LayeredCircuit.eval_append, LayeredCircuit.eval_append]
    simp only [x1, eval_single1_pauliX, a, hupd, ctrl, ctrl2InjectZStarCircuit_eval_ket, map_smul,
      Bool.not_not]
    rfl
  let XBlk := (basisXCircuit 2 n).dagger ++ (x1 ++ ctrl2InjectZStarCircuit n ++ x1) ++
    basisXCircuit 2 n
  let YBlk := (basisYCircuit 2 n).dagger ++ ctrl2InjectZStarCircuit n ++ basisYCircuit 2 n
  have hX_blk : ∀ ψ : Fin n → Bool,
      XBlk.eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if c && !p₂ then Gate.not else (1 : Gate 1)).1 (fun _ ↦ false) (fun _ ↦ ψ q) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ q false)) +
        (if c && !p₂ then Gate.not else (1 : Gate 1)).1 (fun _ ↦ true) (fun _ ↦ ψ q) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ q true)) := by
    intro ψ
    simpa only [XBlk, basisXCircuit, gateBX_conj_Z] using
      basisConj_eval_ket gateBXCircuit (x1 ++ ctrl2InjectZStarCircuit n ++ x1) a ctrl q
        (c && !p₂) hX_mid ψ
  have hY_blk : ∀ ψ : Fin n → Bool,
      YBlk.eval (ket (Fin.append (Fin.append a ctrl) ψ)) =
        (if c && p₂ then pauliY else (1 : Gate 1)).1 (fun _ ↦ false) (fun _ ↦ ψ q) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ q false)) +
        (if c && p₂ then pauliY else (1 : Gate 1)).1 (fun _ ↦ true) (fun _ ↦ ψ q) •
          ket (Fin.append (Fin.append a ctrl) (Function.update ψ q true)) := by
    intro ψ
    have hc2 : ∀ z : Fin n → Bool,
        (ctrl2InjectZStarCircuit n).eval (ket (Fin.append (Fin.append a ctrl) z)) =
          (if c && p₂ && z q then (-1 : ℂ) else 1) • ket (Fin.append (Fin.append a ctrl) z) := by
      intro z; simpa [a] using ctrl2InjectZStarCircuit_eval_ket a q z
    simpa only [YBlk, basisYCircuit, gateBY_conj_Z] using
      basisConj_eval_ket gateBYCircuit (ctrl2InjectZStarCircuit n) a ctrl q (c && p₂) hc2 ψ
  have hrew : ctrlInjectSelectPStarCircuit n = XBlk ++ YBlk := by
    simp only [ctrlInjectSelectPStarCircuit, XBlk, YBlk, x1, LayeredCircuit.append_assoc]
  rw [hrew, LayeredCircuit.eval_append (C₂ := YBlk), hX_blk, map_add, map_smul, map_smul,
    hY_blk, hY_blk]
  cases c <;> cases p₂ <;> cases hφq : φ q <;>
    (simp [selectPGate_apply, pauliY_apply, Gate.not_apply, funext_iff, Function.update_idem,
      Function.update_self]; rfl)

private def dropAux2Emb (n : ℕ) :
    Fin (2 + Nat.clog 2 n + n) ↪ Fin (3 + Nat.clog 2 n + n) :=
  ⟨fun i ↦ if h : i.val < 2 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij; dsimp only at hv
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
    · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext hv
    · simp only [hi, hj, ↓reduceDIte] at hv; omega
    · simp only [hi, hj, ↓reduceDIte] at hv; omega
    · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext (by omega)⟩

private lemma dropAux2Emb_lt (n : ℕ) (i : Fin (2 + Nat.clog 2 n + n)) (hi : i.val < 2) :
    (dropAux2Emb n i).val = i.val := by
  change (if h : i.val < 2 then (⟨i.val, _⟩ : Fin _) else ⟨i.val + 1, _⟩).val = i.val
  rw [dite_eq_left hi]

private lemma dropAux2Emb_ge (n : ℕ) (i : Fin (2 + Nat.clog 2 n + n)) (hi : 2 ≤ i.val) :
    (dropAux2Emb n i).val = i.val + 1 := by
  change (if h : i.val < 2 then (⟨i.val, _⟩ : Fin _) else ⟨i.val + 1, _⟩).val = i.val + 1
  rw [dite_eq_right (by omega)]

/-- Externally controlled 2-bit `Inject-Select*(Q)` (Section 2.1 line 266 + §2.2) on
`3 + ⌈log₂ n⌉ + n` qubits (`0 = ctrl`, `1 = P₁_hi`, `2 = P₁_lo`, `3..d+2 = p`, `d+3..d+n+2 = ψ`):
adds `CZ(0, 2)` before `ctrlInjectSelectQ1StarCircuit` on `(0, 1, p, ψ)`.
Exact `T`-count `16(n - 1) + 14` (`n ≥ 1`), exact `T`-depth `16 ⌈log₂ n⌉ + 8` (`n ≥ 1`). -/
def ctrlInjectSelectQStarCircuit (n : ℕ) : LayeredCircuit (3 + Nat.clog 2 n + n) :=
  LayeredCircuit.single2 .gCZ rfl ⟨0, by omega⟩ ⟨2, by omega⟩ (by
      intro h; have := congrArg Fin.val h; simp at this) ++
    (ctrlInjectSelectQ1StarCircuit n).mapWires (dropAux2Emb n)

/-- Exact evaluation of `ctrlInjectSelectQStarCircuit n`: applies `selectQGate p₁` to qubit `p`
when `c = true`, and acts as identity when `c = false`. -/
theorem ctrlInjectSelectQStarCircuit_eval_ket {n : ℕ} (c : Bool) (p₁ : Fin 2 → Bool) (p : Fin n)
    (φ : Fin n → Bool) :
    let a : Fin 3 → Bool := Fin.append (fun _ : Fin 1 ↦ c) p₁
    (ctrlInjectSelectQStarCircuit n).eval
      (ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val)) φ)) =
      let G : Gate 1 := if c then selectQGate p₁ else 1
      G.1 (fun _ ↦ false) (fun _ ↦ φ p) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val))
          (Function.update φ p false)) +
      G.1 (fun _ ↦ true) (fun _ ↦ φ p) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) p.val))
          (Function.update φ p true)) := by
  intro a
  let ctrl := natToBits (Nat.clog 2 n) p.val
  let a2 : Fin 2 → Bool := fun i ↦ if i = 0 then c else p₁ 0
  have hcomp : ∀ ψ : Fin n → Bool,
      Fin.append (Fin.append a ctrl) ψ ∘ dropAux2Emb n =
        Fin.append (Fin.append a2 ctrl) ψ := by
    intro ψ; funext i
    rw [Function.comp_apply]
    by_cases hi2 : i.val < 2
    · rw [finAppend_of_lt _ _ _ (by rw [dropAux2Emb_lt n i hi2]; omega),
        finAppend_of_lt _ _ _ (by dsimp only; rw [dropAux2Emb_lt n i hi2]; omega),
        finAppend_of_lt _ _ i (by omega),
        finAppend_of_lt _ _ _ (by dsimp only; exact hi2)]
      by_cases hi0 : i.val = 0
      · have hL : (⟨(dropAux2Emb n i).val, by rw [dropAux2Emb_lt n i hi2]; omega⟩ : Fin 3) = 0 :=
          Fin.ext (by dsimp only; rw [dropAux2Emb_lt n i hi2]; exact hi0)
        have hR : (⟨i.val, hi2⟩ : Fin 2) = 0 := Fin.ext hi0
        rw [hL, hR]; rfl
      · have hL : (⟨(dropAux2Emb n i).val, by rw [dropAux2Emb_lt n i hi2]; omega⟩ : Fin 3) = 1 :=
          Fin.ext (by dsimp only; rw [dropAux2Emb_lt n i hi2]; omega)
        have hR : (⟨i.val, hi2⟩ : Fin 2) = 1 := Fin.ext (by dsimp only; omega)
        rw [hL, hR]; rfl
    · by_cases hid : i.val < 2 + Nat.clog 2 n
      · rw [finAppend_of_lt _ _ _ (by rw [dropAux2Emb_ge n i (by omega)]; omega),
          finAppend_of_ge _ _ _ (by dsimp only; rw [dropAux2Emb_ge n i (by omega)]; omega),
          finAppend_of_lt _ _ i hid,
          finAppend_of_ge _ _ _ (by dsimp only; omega)]
        congr 1; exact Fin.ext (by dsimp only; rw [dropAux2Emb_ge n i (by omega)]; omega)
      · rw [finAppend_of_ge _ _ _ (by rw [dropAux2Emb_ge n i (by omega)]; omega),
          finAppend_of_ge _ _ i (by omega)]
        congr 1; exact Fin.ext (by dsimp only; rw [dropAux2Emb_ge n i (by omega)]; omega)
  have hq1_map : ((ctrlInjectSelectQ1StarCircuit n).mapWires (dropAux2Emb n)).eval
      (ket (Fin.append (Fin.append a ctrl) φ)) =
      let G1 : Gate 1 := if c then selectQ1Gate (p₁ 0) else 1
      G1.1 (fun _ ↦ false) (fun _ ↦ φ p) •
        ket (Fin.append (Fin.append a ctrl) (Function.update φ p false)) +
      G1.1 (fun _ ↦ true) (fun _ ↦ φ p) •
        ket (Fin.append (Fin.append a ctrl) (Function.update φ p true)) := by
    ext y
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, hcomp]
    have hq := congrArg (fun ψ : Qubits (2 + Nat.clog 2 n + n) ↦ ψ.ofLp (y ∘ dropAux2Emb n))
      (ctrlInjectSelectQ1StarCircuit_eval_ket c (p₁ 0) p φ)
    rw [LayeredCircuit.eval_ket_apply] at hq
    rw [hq]
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply]
    have hiff : ∀ ψ : Fin n → Bool,
        (AgreeOff (dropAux2Emb n) y (Fin.append (Fin.append a ctrl) φ) ∧
          y ∘ dropAux2Emb n = Fin.append (Fin.append a2 ctrl) ψ) ↔
        y = Fin.append (Fin.append a ctrl) ψ := by
      intro ψ; constructor
      · intro ⟨hA, hB⟩; funext w
        by_cases hw2 : w.val = 2
        · have hnot : ∀ i, dropAux2Emb n i ≠ w := fun i hi ↦ by
            have hv := congrArg Fin.val hi
            by_cases hi2 : i.val < 2
            · rw [dropAux2Emb_lt n i hi2] at hv; omega
            · rw [dropAux2Emb_ge n i (by omega)] at hv; omega
          rw [hA w hnot, finAppend_of_lt _ _ w (by omega), finAppend_of_lt _ _ w (by omega)]
        · by_cases hwlt : w.val < 2
          · have h1 := congrFun hB ⟨w.val, by omega⟩
            have he : dropAux2Emb n ⟨w.val, by omega⟩ = w :=
              Fin.ext (by rw [dropAux2Emb_lt n _ hwlt])
            rw [Function.comp_apply, he] at h1
            rw [h1, ← hcomp ψ, Function.comp_apply, he]
          · have h1 := congrFun hB ⟨w.val - 1, by omega⟩
            have he : dropAux2Emb n ⟨w.val - 1, by omega⟩ = w :=
              Fin.ext (by rw [dropAux2Emb_ge n _ (by dsimp only; omega)]; dsimp only; omega)
            rw [Function.comp_apply, he] at h1
            rw [h1, ← hcomp ψ, Function.comp_apply, he]
      · intro h; subst h
        refine ⟨fun w hw ↦ ?_, hcomp ψ⟩
        have hw2 : w.val = 2 := by
          by_contra hne
          by_cases hlt : w.val < 2
          · apply hw ⟨w.val, by omega⟩
            exact Fin.ext (by rw [dropAux2Emb_lt n _ hlt])
          · apply hw ⟨w.val - 1, by omega⟩
            exact Fin.ext (by rw [dropAux2Emb_ge n _ (by dsimp only; omega)]; dsimp only; omega)
        rw [finAppend_of_lt _ _ w (by omega), finAppend_of_lt _ _ w (by omega)]
    by_cases hA : AgreeOff (dropAux2Emb n) y (Fin.append (Fin.append a ctrl) φ)
    · rw [ite_eq_left hA]
      congr 1
      · by_cases hb :
            y ∘ dropAux2Emb n = Fin.append (Fin.append a2 ctrl) (Function.update φ p false)
        · rw [ite_eq_left hb, ite_eq_left ((hiff _).mp ⟨hA, hb⟩)]
        · rw [ite_eq_right hb, ite_eq_right (fun hy ↦ hb ((hiff _).mpr hy).2)]
      · by_cases hb :
            y ∘ dropAux2Emb n = Fin.append (Fin.append a2 ctrl) (Function.update φ p true)
        · rw [ite_eq_left hb, ite_eq_left ((hiff _).mp ⟨hA, hb⟩)]
        · rw [ite_eq_right hb, ite_eq_right (fun hy ↦ hb ((hiff _).mpr hy).2)]
    · rw [ite_eq_right hA,
        ite_eq_right (fun hy ↦ hA ((hiff _).mpr hy).1),
        ite_eq_right (fun hy ↦ hA ((hiff _).mpr hy).1)]
      simp
  rw [ctrlInjectSelectQStarCircuit, LayeredCircuit.eval_append, eval_single2_cz, map_smul, hq1_map]
  have h0 : Fin.append (Fin.append a ctrl) φ ⟨0, by omega⟩ = c :=
    append_aux_apply a ctrl φ (0 : Fin 3)
  have h2 : Fin.append (Fin.append a ctrl) φ ⟨2, by omega⟩ = p₁ 1 :=
    append_aux_apply a ctrl φ (2 : Fin 3)
  rw [h0, h2]
  cases c
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul]; rfl
  · simp only [Bool.true_and, ↓reduceIte, selectQGate_apply, selectQ1Gate_apply, smul_add,
      smul_smul]
    dsimp only [ctrl]
    cases hp0 : p₁ 0 <;> cases hp1 : p₁ 1 <;> cases hφp : φ p <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, one_mul, mul_one, neg_mul, mul_neg, neg_neg,
        neg_zero, zero_smul, one_smul, add_zero, zero_add]

/-! ### Exact Table 1 Rows 3–6 and Controlled `Inject-Select*` Resource Bounds -/

/-- `T`-count of a single-qubit elementary gate circuit. -/
theorem single1_tCount {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (LayeredCircuit.single1 g hg w).tCount = if g.isT then 1 else 0 :=
  LayeredCircuit.tCount_single1 g hg w

/-- `T`-depth of a single-qubit elementary gate circuit. -/
theorem single1_tDepth {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (LayeredCircuit.single1 g hg w).tDepth = if g.isT then 1 else 0 :=
  LayeredCircuit.tDepth_single1 g hg w

/-- Clifford-count of a single-qubit elementary gate circuit. -/
theorem single1_cliffordCount {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (LayeredCircuit.single1 g hg w).cliffordCount = if g.isT then 0 else 1 :=
  LayeredCircuit.cliffordCount_single1 g hg w

/-- Clifford-depth of a single-qubit elementary gate circuit. -/
theorem single1_cliffordDepth {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (LayeredCircuit.single1 g hg w).cliffordDepth = if g.isT then 0 else 1 :=
  LayeredCircuit.cliffordDepth_single1 g hg w

/-- `T`-count of a two-qubit elementary gate circuit. -/
theorem single2_tCount {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N)
    (hne : w₀ ≠ w₁) : (LayeredCircuit.single2 g hg w₀ w₁ hne).tCount = if g.isT then 1 else 0 :=
  LayeredCircuit.tCount_single2 g hg w₀ w₁ hne

/-- `T`-depth of a two-qubit elementary gate circuit. -/
theorem single2_tDepth {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N)
    (hne : w₀ ≠ w₁) : (LayeredCircuit.single2 g hg w₀ w₁ hne).tDepth = if g.isT then 1 else 0 :=
  LayeredCircuit.tDepth_single2 g hg w₀ w₁ hne

/-- Clifford-count of a two-qubit elementary gate circuit. -/
theorem single2_cliffordCount {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N)
    (hne : w₀ ≠ w₁) :
    (LayeredCircuit.single2 g hg w₀ w₁ hne).cliffordCount = if g.isT then 0 else 1 :=
  LayeredCircuit.cliffordCount_single2 g hg w₀ w₁ hne

/-- Clifford-depth of a two-qubit elementary gate circuit. -/
theorem single2_cliffordDepth {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N)
    (hne : w₀ ≠ w₁) :
    (LayeredCircuit.single2 g hg w₀ w₁ hne).cliffordDepth = if g.isT then 0 else 1 :=
  LayeredCircuit.cliffordDepth_single2 g hg w₀ w₁ hne

/-- Table 1, Row 3 (`Inject-Select(Q)`): `T`-count `≤ 28(n - 1)`, `T`-depth `≤ 32 ⌈log₂ n⌉`,
Clifford-count `≤ 48(n - 1) + 8`, Clifford-depth `≤ (88 + 16 ⌈log₂ n⌉) ⌈log₂ n⌉ + 8`. -/
theorem table1_injectSelectQ (n : ℕ) :
    (injectSelectQCircuit n).tCount ≤ 28 * (n - 1) ∧
    (injectSelectQCircuit n).tDepth ≤ 32 * Nat.clog 2 n ∧
    (injectSelectQCircuit n).cliffordCount ≤ 48 * (n - 1) + 8 ∧
    (injectSelectQCircuit n).cliffordDepth ≤ (88 + 16 * Nat.clog 2 n) * Nat.clog 2 n + 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [injectSelectQCircuit] using injectMidCircuit_tCount_le (k_aux := 2) selectQCircuit
  · simpa [injectSelectQCircuit] using injectMidCircuit_tDepth_le (k_aux := 2) selectQCircuit
  · simpa [injectSelectQCircuit, selectQCircuit_cliffordCount] using
      injectMidCircuit_cliffordCount_le (k_aux := 2) selectQCircuit
  · simpa [injectSelectQCircuit, selectQCircuit_cliffordDepth] using
      injectMidCircuit_cliffordDepth_le (k_aux := 2) selectQCircuit

/-- Table 1, Row 4 (`Inject-Select*(Q)`): exact `T`-count `16(n - 1)`, exact `T`-depth
`16 ⌈log₂ n⌉`, Clifford-count `≤ 88(n - 1) + 6n + 6`, Clifford-depth
`≤ 2(42 + 4 ⌈log₂ n⌉) ⌈log₂ n⌉ + 12`. -/
theorem table1_injectSelectQStar (n : ℕ) :
    (injectSelectQStarCircuit n).tCount = 16 * (n - 1) ∧
    (injectSelectQStarCircuit n).tDepth = 16 * Nat.clog 2 n ∧
    (injectSelectQStarCircuit n).cliffordCount ≤ 88 * (n - 1) + 6 * n + 6 ∧
    (injectSelectQStarCircuit n).cliffordDepth ≤
      2 * ((42 + 4 * Nat.clog 2 n) * Nat.clog 2 n) + 12 := by
  have hc := ctrlInjectZStarCircuit_costs n
  have hbx_c := basisXCircuit_cliffordCount 2 n
  have hby_c := basisYCircuit_cliffordCount 2 n
  have hbx_d := basisXCircuit_cliffordDepth_le 2 n
  have hby_d := basisYCircuit_cliffordDepth_le 2 n
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [injectSelectQStarCircuit, LayeredCircuit.tCount_append, LayeredCircuit.tCount_dagger,
      LayeredCircuit.tCount_mapWires, basisXCircuit_tCount, basisYCircuit_tCount, hc.1,
      single1_tCount, ElemGate.isT_gZ, ElemGate.isT_gX, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [injectSelectQStarCircuit, LayeredCircuit.tDepth_append, LayeredCircuit.tDepth_dagger,
      LayeredCircuit.tDepth_mapWires, basisXCircuit_tDepth, basisYCircuit_tDepth, hc.2.1,
      single1_tDepth, ElemGate.isT_gZ, ElemGate.isT_gX, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [injectSelectQStarCircuit, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_dagger, LayeredCircuit.cliffordCount_mapWires, hbx_c, hby_c,
      single1_cliffordCount, ElemGate.isT_gZ, ElemGate.isT_gX, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [injectSelectQStarCircuit, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_dagger, LayeredCircuit.cliffordDepth_mapWires,
      single1_cliffordDepth, ElemGate.isT_gZ, ElemGate.isT_gX, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Table 1, Row 5 (`Inject-Select(P)`): `T`-count `≤ 28(n - 1)`, `T`-depth `≤ 32 ⌈log₂ n⌉`,
Clifford-count `≤ 48(n - 1) + 6`, Clifford-depth `≤ (88 + 16 ⌈log₂ n⌉) ⌈log₂ n⌉ + 6`. -/
theorem table1_injectSelectP (n : ℕ) :
    (injectSelectPCircuit n).tCount ≤ 28 * (n - 1) ∧
    (injectSelectPCircuit n).tDepth ≤ 32 * Nat.clog 2 n ∧
    (injectSelectPCircuit n).cliffordCount ≤ 48 * (n - 1) + 6 ∧
    (injectSelectPCircuit n).cliffordDepth ≤ (88 + 16 * Nat.clog 2 n) * Nat.clog 2 n + 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [injectSelectPCircuit] using injectMidCircuit_tCount_le (k_aux := 1) selectPCircuit
  · simpa [injectSelectPCircuit] using injectMidCircuit_tDepth_le (k_aux := 1) selectPCircuit
  · simpa [injectSelectPCircuit, selectPCircuit_cliffordCount] using
      injectMidCircuit_cliffordCount_le (k_aux := 1) selectPCircuit
  · simpa [injectSelectPCircuit, selectPCircuit_cliffordDepth] using
      injectMidCircuit_cliffordDepth_le (k_aux := 1) selectPCircuit

/-- Table 1, Row 6 (`Inject-Select*(P)`): exact `T`-count `16(n - 1)`, exact `T`-depth
`16 ⌈log₂ n⌉`, Clifford-count `≤ 88(n - 1) + 6n + 4`, Clifford-depth
`≤ 2(42 + 4 ⌈log₂ n⌉) ⌈log₂ n⌉ + 10`. -/
theorem table1_injectSelectPStar (n : ℕ) :
    (injectSelectPStarCircuit n).tCount = 16 * (n - 1) ∧
    (injectSelectPStarCircuit n).tDepth = 16 * Nat.clog 2 n ∧
    (injectSelectPStarCircuit n).cliffordCount ≤ 88 * (n - 1) + 6 * n + 4 ∧
    (injectSelectPStarCircuit n).cliffordDepth ≤
      2 * ((42 + 4 * Nat.clog 2 n) * Nat.clog 2 n) + 10 := by
  have hc := ctrlInjectZStarCircuit_costs n
  have hbx_c := basisXCircuit_cliffordCount 1 n
  have hby_c := basisYCircuit_cliffordCount 1 n
  have hbx_d := basisXCircuit_cliffordDepth_le 1 n
  have hby_d := basisYCircuit_cliffordDepth_le 1 n
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [injectSelectPStarCircuit, LayeredCircuit.tCount_append, LayeredCircuit.tCount_dagger,
      basisXCircuit_tCount, basisYCircuit_tCount, hc.1, single1_tCount, ElemGate.isT_gX,
      Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [injectSelectPStarCircuit, LayeredCircuit.tDepth_append, LayeredCircuit.tDepth_dagger,
      basisXCircuit_tDepth, basisYCircuit_tDepth, hc.2.1, single1_tDepth, ElemGate.isT_gX,
      Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [injectSelectPStarCircuit, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_dagger, hbx_c, hby_c, single1_cliffordCount, ElemGate.isT_gX,
      Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [injectSelectPStarCircuit, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_dagger, single1_cliffordDepth, ElemGate.isT_gX,
      Bool.false_eq_true, ↓reduceIte]
    omega

/-- Complexity of `ctrlInjectSelectQ1StarCircuit n` (§2.3): exact `T`-count `16(n - 1) + 14`
(`n ≥ 1`), exact `T`-depth `16 ⌈log₂ n⌉ + 8` (`n ≥ 1`), Clifford-count `≤ 88(n - 1) + 6n + 15`,
Clifford-depth `≤ 2(42 + 4 ⌈log₂ n⌉) ⌈log₂ n⌉ + 21`. -/
theorem ctrlInjectSelectQ1StarCircuit_costs (n : ℕ) :
    (0 < n → (ctrlInjectSelectQ1StarCircuit n).tCount = 16 * (n - 1) + 14) ∧
    (0 < n → (ctrlInjectSelectQ1StarCircuit n).tDepth = 16 * Nat.clog 2 n + 8) ∧
    (ctrlInjectSelectQ1StarCircuit n).cliffordCount ≤ 88 * (n - 1) + 6 * n + 15 ∧
    (ctrlInjectSelectQ1StarCircuit n).cliffordDepth ≤
      2 * ((42 + 4 * Nat.clog 2 n) * Nat.clog 2 n) + 21 := by
  have hc := ctrl2InjectZStarCircuit_costs n
  have hbx_c := basisXCircuit_cliffordCount 2 n
  have hby_c := basisYCircuit_cliffordCount 2 n
  have hbx_d := basisXCircuit_cliffordDepth_le 2 n
  have hby_d := basisYCircuit_cliffordDepth_le 2 n
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_, ?_, ?_⟩
  · simp only [ctrlInjectSelectQ1StarCircuit, LayeredCircuit.tCount_append,
      LayeredCircuit.tCount_dagger, basisXCircuit_tCount, basisYCircuit_tCount, hc.1 hn,
      single1_tCount, single2_tCount, ElemGate.isT_gCZ, ElemGate.isT_gX, Bool.false_eq_true,
      ↓reduceIte]
    omega
  · simp only [ctrlInjectSelectQ1StarCircuit, LayeredCircuit.tDepth_append,
      LayeredCircuit.tDepth_dagger, basisXCircuit_tDepth, basisYCircuit_tDepth, hc.2.1 hn,
      single1_tDepth, single2_tDepth, ElemGate.isT_gCZ, ElemGate.isT_gX, Bool.false_eq_true,
      ↓reduceIte]
    omega
  · simp only [ctrlInjectSelectQ1StarCircuit, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_dagger, hbx_c, hby_c, single1_cliffordCount,
      single2_cliffordCount, ElemGate.isT_gCZ, ElemGate.isT_gX, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [ctrlInjectSelectQ1StarCircuit, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_dagger, single1_cliffordDepth, single2_cliffordDepth,
      ElemGate.isT_gCZ, ElemGate.isT_gX, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Complexity of `ctrlInjectSelectPStarCircuit n` (§2.3): exact `T`-count `16(n - 1) + 14`
(`n ≥ 1`), exact `T`-depth `16 ⌈log₂ n⌉ + 8` (`n ≥ 1`), Clifford-count `≤ 88(n - 1) + 6n + 14`,
Clifford-depth `≤ 2(42 + 4 ⌈log₂ n⌉) ⌈log₂ n⌉ + 20`. -/
theorem ctrlInjectSelectPStarCircuit_costs (n : ℕ) :
    (0 < n → (ctrlInjectSelectPStarCircuit n).tCount = 16 * (n - 1) + 14) ∧
    (0 < n → (ctrlInjectSelectPStarCircuit n).tDepth = 16 * Nat.clog 2 n + 8) ∧
    (ctrlInjectSelectPStarCircuit n).cliffordCount ≤ 88 * (n - 1) + 6 * n + 14 ∧
    (ctrlInjectSelectPStarCircuit n).cliffordDepth ≤
      2 * ((42 + 4 * Nat.clog 2 n) * Nat.clog 2 n) + 20 := by
  have hc := ctrl2InjectZStarCircuit_costs n
  have hbx_c := basisXCircuit_cliffordCount 2 n
  have hby_c := basisYCircuit_cliffordCount 2 n
  have hbx_d := basisXCircuit_cliffordDepth_le 2 n
  have hby_d := basisYCircuit_cliffordDepth_le 2 n
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_, ?_, ?_⟩
  · simp only [ctrlInjectSelectPStarCircuit, LayeredCircuit.tCount_append,
      LayeredCircuit.tCount_dagger, basisXCircuit_tCount, basisYCircuit_tCount, hc.1 hn,
      single1_tCount, ElemGate.isT_gX, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [ctrlInjectSelectPStarCircuit, LayeredCircuit.tDepth_append,
      LayeredCircuit.tDepth_dagger, basisXCircuit_tDepth, basisYCircuit_tDepth, hc.2.1 hn,
      single1_tDepth, ElemGate.isT_gX, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [ctrlInjectSelectPStarCircuit, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_dagger, hbx_c, hby_c, single1_cliffordCount, ElemGate.isT_gX,
      Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [ctrlInjectSelectPStarCircuit, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_dagger, single1_cliffordDepth, ElemGate.isT_gX,
      Bool.false_eq_true, ↓reduceIte]
    omega

/-- Complexity of `ctrlInjectSelectQStarCircuit n` (§2.1 line 266 + §2.2): exact `T`-count
`16(n - 1) + 14` (`n ≥ 1`), exact `T`-depth `16 ⌈log₂ n⌉ + 8` (`n ≥ 1`), Clifford-count
`≤ 88(n - 1) + 6n + 16`, Clifford-depth `≤ 2(42 + 4 ⌈log₂ n⌉) ⌈log₂ n⌉ + 22`. -/
theorem ctrlInjectSelectQStarCircuit_costs (n : ℕ) :
    (0 < n → (ctrlInjectSelectQStarCircuit n).tCount = 16 * (n - 1) + 14) ∧
    (0 < n → (ctrlInjectSelectQStarCircuit n).tDepth = 16 * Nat.clog 2 n + 8) ∧
    (ctrlInjectSelectQStarCircuit n).cliffordCount ≤ 88 * (n - 1) + 6 * n + 16 ∧
    (ctrlInjectSelectQStarCircuit n).cliffordDepth ≤
      2 * ((42 + 4 * Nat.clog 2 n) * Nat.clog 2 n) + 22 := by
  have hc := ctrlInjectSelectQ1StarCircuit_costs n
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_, ?_, ?_⟩
  · simp only [ctrlInjectSelectQStarCircuit, LayeredCircuit.tCount_append,
      LayeredCircuit.tCount_mapWires, single2_tCount, ElemGate.isT_gCZ, Bool.false_eq_true,
      ↓reduceIte, hc.1 hn]
    omega
  · simp only [ctrlInjectSelectQStarCircuit, LayeredCircuit.tDepth_append,
      LayeredCircuit.tDepth_mapWires, single2_tDepth, ElemGate.isT_gCZ, Bool.false_eq_true,
      ↓reduceIte, hc.2.1 hn]
    omega
  · simp only [ctrlInjectSelectQStarCircuit, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_mapWires, single2_cliffordCount, ElemGate.isT_gCZ,
      Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [ctrlInjectSelectQStarCircuit, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_mapWires, single2_cliffordDepth, ElemGate.isT_gCZ,
      Bool.false_eq_true, ↓reduceIte]
    omega

end Papers.arxiv_2004_04170
