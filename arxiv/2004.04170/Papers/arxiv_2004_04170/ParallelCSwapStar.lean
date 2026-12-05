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

public import Papers.arxiv_2004_04170.ToggleCSwap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Appendix A.2 Parallelized Phase-Incorrect Controlled-SWAP (`CSWAP*`)

This module implements and verifies the ancilla-free parallelized phase-incorrect controlled-SWAP
gadget of Appendix A.2 of `arXiv:2004.04170` on `m` disjoint qubit pairs (`T`-count `4m`,
`T`-depth `4` for `m ≥ 1`, Clifford-count `≤ 22m`, Clifford-depth `≤ 21 + 2 ⌈log₂ m⌉`).

## Main definitions

* `Papers.arxiv_2004_04170.cswapStarPre`, `cswapStarPost`: target-only halves of `CSWAP*`.
* `Papers.arxiv_2004_04170.parallelCSwapStarCircuit`: parallelized `CSWAP*` gadget.
* `Papers.arxiv_2004_04170.parallelCSwapStarPhase`: exact `±1` basis-state phase factor.

## Main results

* `Papers.arxiv_2004_04170.parallelCSwapStarCircuit_eval_ket`: exact Appendix A.2 action.
* `Papers.arxiv_2004_04170.parallelCSwapStarCircuit_tCount`, `parallelCSwapStarCircuit_tDepth`:
  exact `4m` `T`-count and `4` `T`-depth (`m ≥ 1`).
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset

/-! ### Appendix A.2: Parallelized phase-incorrect controlled-SWAP (`CSWAP*`) -/

private def emb1Of2 : Fin 1 ↪ Fin 2 :=
  ⟨fun _ ↦ 1, fun i j _ ↦ Fin.ext (by omega)⟩

private def emb12Of3 : Fin 2 ↪ Fin 3 :=
  ⟨fun i ↦ if i = 0 then 1 else 2, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Left half of Appendix A.2 `CSWAP*` acting solely on the two target wires `(0, 1)`. -/
def cswapStarPre : LayeredCircuit 2 :=
  LayeredCircuit.single2 .gCNOT rfl 1 0 (by decide) ++
    gateACircuit.mapWires emb1Of2 ++
    LayeredCircuit.single2 .gCNOT rfl 0 1 (by decide) ++
    gateACircuit.mapWires emb1Of2

/-- Right half of Appendix A.2 `CSWAP*` acting solely on the two target wires `(0, 1)`. -/
def cswapStarPost : LayeredCircuit 2 :=
  gateAdgCircuit.mapWires emb1Of2 ++
    LayeredCircuit.single2 .gCNOT rfl 0 1 (by decide) ++
    gateAdgCircuit.mapWires emb1Of2 ++
    LayeredCircuit.single2 .gCNOT rfl 1 0 (by decide)

private lemma cswapStarPre_tCount : cswapStarPre.tCount = 2 := by
  simp [cswapStarPre, gateACircuit_tCount]

private lemma cswapStarPre_tDepth : cswapStarPre.tDepth = 2 := by
  simp [cswapStarPre, gateACircuit_tDepth]

private lemma cswapStarPre_cliffordCount : cswapStarPre.cliffordCount = 10 := by
  simp [cswapStarPre, gateACircuit_cliffordCount]

private lemma cswapStarPre_cliffordDepth : cswapStarPre.cliffordDepth = 10 := by
  simp [cswapStarPre, gateACircuit_cliffordDepth]

private lemma cswapStarPost_tCount : cswapStarPost.tCount = 2 := by
  simp [cswapStarPost, gateAdgCircuit_eq_dagger, gateACircuit_tCount]

private lemma cswapStarPost_tDepth : cswapStarPost.tDepth = 2 := by
  simp [cswapStarPost, gateAdgCircuit_eq_dagger, gateACircuit_tDepth]

private lemma cswapStarPost_cliffordCount : cswapStarPost.cliffordCount = 10 := by
  simp [cswapStarPost, gateAdgCircuit_eq_dagger, gateACircuit_cliffordCount]

private lemma cswapStarPost_cliffordDepth : cswapStarPost.cliffordDepth = 10 := by
  simp [cswapStarPost, gateAdgCircuit_eq_dagger, gateACircuit_cliffordDepth]

private lemma cswapStarCircuit_eq_pre_cnot_post :
    cswapStarCircuit.matrix =
      (cswapStarPre.mapWires emb12Of3 ++
        LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide) ++
        cswapStarPost.mapWires emb12Of3).matrix := by
  have hs10 : (LayeredCircuit.single2 .gCNOT rfl 1 0 (by decide)).mapWires emb12Of3 =
      LayeredCircuit.single2 .gCNOT rfl 2 1 (by decide) :=
    LayeredCircuit.single2_mapWires .gCNOT rfl 1 0 (by decide) emb12Of3
  have hs01 : (LayeredCircuit.single2 .gCNOT rfl 0 1 (by decide)).mapWires emb12Of3 =
      LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide) :=
    LayeredCircuit.single2_mapWires .gCNOT rfl 0 1 (by decide) emb12Of3
  have hcircuit : cswapStarPre.mapWires emb12Of3 ++
      LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide) ++
      cswapStarPost.mapWires emb12Of3 = cswapStarCircuit := by
    rw [cswapStarCircuit_eq (emb1Of2.trans emb12Of3) rfl]
    simp only [cswapStarPre, cswapStarPost, LayeredCircuit.mapWires_append,
      LayeredCircuit.mapWires_mapWires, hs10, hs01, LayeredCircuit.append_assoc]
  rw [hcircuit]

private def pairEmb (m : ℕ) (i : Fin m) : Fin 2 ↪ Fin (1 + 2 * m) :=
  ⟨fun b ↦ if b = 0 then ⟨1 + 2 * i.val, by omega⟩ else ⟨2 + 2 * i.val, by omega⟩,
   fun a b hab ↦ by
    have hv := congrArg Fin.val hab
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero] at hv; omega
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.zero_eta] at hv; omega
    · rfl⟩

private lemma pairEmb_0 (m : ℕ) (i : Fin m) :
    (pairEmb m i 0).val = 1 + 2 * i.val := rfl

private lemma pairEmb_1 (m : ℕ) (i : Fin m) :
    (pairEmb m i 1).val = 2 + 2 * i.val := rfl

private lemma pairEmb_0_eq (m : ℕ) (i : Fin m) :
    pairEmb m i 0 = ⟨1 + 2 * i.val, by omega⟩ := rfl

private lemma pairEmb_1_eq (m : ℕ) (i : Fin m) :
    pairEmb m i 1 = ⟨2 + 2 * i.val, by omega⟩ := rfl

private def pairEmbs (m : ℕ) : List (Fin 2 ↪ Fin (1 + 2 * m)) :=
  (List.finRange m).map (pairEmb m)

private lemma pairEmbs_disjoint (m : ℕ) :
    (pairEmbs m).Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j := by
  rw [pairEmbs, List.pairwise_map]
  refine (List.nodup_finRange m).imp fun {i₁ i₂} hne a b hab ↦ ?_
  have hv := congrArg Fin.val hab
  have hiv : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, pairEmb_0, pairEmb_1] at hv <;> omega

private def bWireEmb (m : ℕ) : Fin (m + 1) ↪ Fin (1 + 2 * m) :=
  ⟨fun i ↦ if h : i.val = 0 then ⟨0, by omega⟩ else ⟨2 * i.val, by omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp [hi, hj] at hv
    · simp [hi, hj] at hv
    · simp [hi, hj] at hv; exact Fin.ext (by omega)⟩

private lemma bWireEmb_0 (m : ℕ) : bWireEmb m 0 = 0 := rfl

private lemma bWireEmb_succ (m : ℕ) (i : Fin m) :
    (bWireEmb m i.succ).val = 2 * (i.val + 1) := by
  change (if h : i.val + 1 = 0 then (⟨0, by omega⟩ : Fin (1 + 2 * m))
    else ⟨2 * (i.val + 1), by omega⟩).val = 2 * (i.val + 1)
  rw [dite_eq_right (Nat.succ_ne_zero _)]

/-- Appendix A.2 parallelized phase-incorrect controlled-SWAP (`CSWAP*`) on `m` disjoint pairs
with shared control wire `0`: `0` ancillae, exact `T`-count `4m`, exact `T`-depth `4` (`m ≥ 1`),
Clifford-count `≤ 22m`, and Clifford-depth `≤ 21 + 2 ⌈log₂ m⌉`. -/
def parallelCSwapStarCircuit (m : ℕ) : LayeredCircuit (1 + 2 * m) :=
  LayeredCircuit.parCopies cswapStarPre (pairEmbs m) (pairEmbs_disjoint m) ++
    (fanoutCnotCircuit m).mapWires (bWireEmb m) ++
    LayeredCircuit.parCopies cswapStarPost (pairEmbs m) (pairEmbs_disjoint m)

/-- `parallelCSwapStarCircuit m` has exact `T`-count `4m`. -/
theorem parallelCSwapStarCircuit_tCount (m : ℕ) :
    (parallelCSwapStarCircuit m).tCount = 4 * m := by
  simp only [parallelCSwapStarCircuit, LayeredCircuit.tCount_append,
    LayeredCircuit.tCount_parCopies, LayeredCircuit.tCount_mapWires, fanoutCnotCircuit_tCount,
    cswapStarPre_tCount, cswapStarPost_tCount, pairEmbs, List.length_map, List.length_finRange]
  omega

/-- `parallelCSwapStarCircuit m` has exact `T`-depth `4` for `m ≥ 1` (and `0` for `m = 0`). -/
theorem parallelCSwapStarCircuit_tDepth (m : ℕ) :
    (parallelCSwapStarCircuit m).tDepth = if m = 0 then 0 else 4 := by
  cases m with
  | zero =>
    simp [parallelCSwapStarCircuit, pairEmbs]
  | succ k =>
    have hcons : ∃ e es, pairEmbs (k + 1) = e :: es := by
      cases h : pairEmbs (k + 1) with
      | nil =>
        have hlen := congrArg List.length h
        simp [pairEmbs] at hlen
      | cons e es => exact ⟨e, es, rfl⟩
    rcases hcons with ⟨e, es, hpe⟩
    have hpre : (LayeredCircuit.parCopies cswapStarPre (pairEmbs (k + 1))
        (pairEmbs_disjoint (k + 1))).tDepth = 2 := by
      have h1 := LayeredCircuit.tDepth_parCopies_of_cons cswapStarPre e es
        (hpe ▸ pairEmbs_disjoint (k + 1))
      simpa [hpe, cswapStarPre_tDepth] using h1
    have hpost : (LayeredCircuit.parCopies cswapStarPost (pairEmbs (k + 1))
        (pairEmbs_disjoint (k + 1))).tDepth = 2 := by
      have h1 := LayeredCircuit.tDepth_parCopies_of_cons cswapStarPost e es
        (hpe ▸ pairEmbs_disjoint (k + 1))
      simpa [hpe, cswapStarPost_tDepth] using h1
    simp [parallelCSwapStarCircuit, hpre, hpost]

/-- `parallelCSwapStarCircuit m` has Clifford-count at most `22m`. -/
theorem parallelCSwapStarCircuit_cliffordCount_le (m : ℕ) :
    (parallelCSwapStarCircuit m).cliffordCount ≤ 22 * m := by
  simp only [parallelCSwapStarCircuit, LayeredCircuit.cliffordCount_append,
    LayeredCircuit.cliffordCount_parCopies, LayeredCircuit.cliffordCount_mapWires,
    fanoutCnotCircuit_cliffordCount, cswapStarPre_cliffordCount, cswapStarPost_cliffordCount,
    pairEmbs, List.length_map, List.length_finRange]
  split_ifs <;> omega

/-- `parallelCSwapStarCircuit m` has Clifford-depth at most `21 + 2 ⌈log₂ m⌉`. -/
theorem parallelCSwapStarCircuit_cliffordDepth_le (m : ℕ) :
    (parallelCSwapStarCircuit m).cliffordDepth ≤ 21 + 2 * Nat.clog 2 m := by
  simp only [parallelCSwapStarCircuit, LayeredCircuit.cliffordDepth_append,
    LayeredCircuit.cliffordDepth_mapWires, fanoutCnotCircuit_cliffordDepth]
  have h1 := LayeredCircuit.cliffordDepth_parCopies_le cswapStarPre
    (pairEmbs m) (pairEmbs_disjoint m)
  have h2 := LayeredCircuit.cliffordDepth_parCopies_le cswapStarPost
    (pairEmbs m) (pairEmbs_disjoint m)
  rw [cswapStarPre_cliffordDepth] at h1
  rw [cswapStarPost_cliffordDepth] at h2
  split_ifs <;> omega

/-- Phase sign `±1` acquired by `parallelCSwapStarCircuit m` on computational basis state `x`. -/
def parallelCSwapStarPhase (m : ℕ) (x : Fin (1 + 2 * m) → Bool) : ℂ :=
  ∏ i : Fin m,
    if x 0 && !x ⟨1 + 2 * i.val, by omega⟩ && !x ⟨2 + 2 * i.val, by omega⟩ then (-1 : ℂ) else 1

/-- `parallelCSwapStarPhase m x` always equals `1` or `-1`. -/
theorem parallelCSwapStarPhase_eq_pm_one (m : ℕ) (x : Fin (1 + 2 * m) → Bool) :
    parallelCSwapStarPhase m x = 1 ∨ parallelCSwapStarPhase m x = -1 := by
  rw [parallelCSwapStarPhase]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction with
  | empty => exact Or.inl rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    split_ifs <;> rcases ih with h | h <;> rw [h] <;> simp

private lemma cnot_same_ctrl_comm {N : ℕ} (c t₁ t₂ : Fin N)
    (h1 : c ≠ t₁) (h2 : c ≠ t₂) (h12 : t₁ ≠ t₂) :
    (LayeredCircuit.single2 .gCNOT rfl c t₁ h1).matrix *
      (LayeredCircuit.single2 .gCNOT rfl c t₂ h2).matrix =
    (LayeredCircuit.single2 .gCNOT rfl c t₂ h2).matrix *
      (LayeredCircuit.single2 .gCNOT rfl c t₁ h1).matrix := by
  apply unitary_eq_of_eval_ket
  intro x
  have hc : ∀ U V : unitaryGroup (Fin N → Bool) ℂ,
      unitaryEquiv (U * V) (ket x) = unitaryEquiv U (unitaryEquiv V (ket x)) := by
    intro U V; ext y; simp only [unitaryEquiv_apply]
    change ((U.1 * V.1) *ᵥ (ket x).ofLp) y = (U.1 *ᵥ (V.1 *ᵥ (ket x).ofLp)) y
    rw [Matrix.mulVec_mulVec]
  rw [hc, hc]
  simp only [← LayeredCircuit.eval_eq_unitaryEquiv, eval_single2_cnot]
  congr 1; funext j
  by_cases hj1 : j = t₁
  · subst hj1; simp [h12, Function.update_of_ne h2]
  · by_cases hj2 : j = t₂
    · subst hj2; simp [h12.symm, Function.update_of_ne h1]
    · simp [hj1, hj2]

private lemma mapWires_comm_of_disjoint {m₁ m₂ N : ℕ} (C₁ : LayeredCircuit m₁)
    (C₂ : LayeredCircuit m₂) (e₁ : Fin m₁ ↪ Fin N) (e₂ : Fin m₂ ↪ Fin N)
    (hdisj : ∀ i j, e₁ i ≠ e₂ j) :
    (C₁.mapWires e₁).matrix * (C₂.mapWires e₂).matrix =
      (C₂.mapWires e₂).matrix * (C₁.mapWires e₁).matrix := by
  rw [LayeredCircuit.matrix_eq_circuit_matrix, LayeredCircuit.matrix_eq_circuit_matrix,
    LayeredCircuit.toCircuit_mapWires, LayeredCircuit.toCircuit_mapWires]
  refine Circuit.comm_of_disjoint _ _ fun g₁ hg₁ g₂ hg₂ i j ↦ ?_
  simp only [Circuit.mapWires, List.mem_map] at hg₁ hg₂
  rcases hg₁ with ⟨a₁, _, rfl⟩
  rcases hg₂ with ⟨a₂, _, rfl⟩
  exact hdisj (a₁.wires i) (a₂.wires j)

private def consCtrlEmb {N : ℕ} (c : Fin N) (e : Fin 2 ↪ Fin N)
    (hc : ∀ i, e i ≠ c) : Fin 3 ↪ Fin N :=
  ⟨fun i ↦ if i = 0 then c else if i = 1 then e 0 else e 1,
   fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] at hij ⊢
    all_goals first
      | exact absurd hij (hc _)
      | exact absurd hij.symm (hc _)
      | exact absurd (e.injective hij) (by decide)⟩

private lemma consCtrlEmb_0 {N : ℕ} (c : Fin N) (e : Fin 2 ↪ Fin N) (hc : ∀ i, e i ≠ c) :
    consCtrlEmb c e hc 0 = c := rfl

private lemma consCtrlEmb_1 {N : ℕ} (c : Fin N) (e : Fin 2 ↪ Fin N) (hc : ∀ i, e i ≠ c) :
    consCtrlEmb c e hc 1 = e 0 := rfl

private lemma consCtrlEmb_2 {N : ℕ} (c : Fin N) (e : Fin 2 ↪ Fin N) (hc : ∀ i, e i ≠ c) :
    consCtrlEmb c e hc 2 = e 1 := rfl

private lemma eval_cswapStar_mapWires {N : ℕ} (e : Fin 3 ↪ Fin N) (x : Fin N → Bool) :
    (cswapStarCircuit.mapWires e).eval (ket x) =
      (if x (e 0) && !x (e 1) && !x (e 2) then (-1 : ℂ) else 1) • ket (cswapStep e x) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, cswapStarCircuit_matrix,
    cswapStarGate_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, Function.comp_apply]
  have hiff : (AgreeOff e y x ∧
      y ∘ e = if x (e 0) then fun i : Fin 3 ↦
        if i = 1 then x (e 2) else if i = 2 then x (e 1) else x (e 0)
      else x ∘ e) ↔ y = cswapStep e x := by
    have h12 : e 1 ≠ e 2 := fun h ↦ by have := e.injective h; simp at this
    have h01 : e 0 ≠ e 1 := fun h ↦ by have := e.injective h; simp at this
    have h02 : e 0 ≠ e 2 := fun h ↦ by have := e.injective h; simp at this
    constructor
    · intro ⟨hA, hB⟩; funext j
      by_cases hj0 : j = e 0
      · subst hj0; have h := congrFun hB 0
        cases hx0 : x (e 0)
        · simpa [cswapStep_of_false e x hx0, hx0] using h
        · simpa [cswapStep_of_true e x hx0, hx0, h01, h02] using h
      · by_cases hj1 : j = e 1
        · subst hj1; have h := congrFun hB 1
          cases hx0 : x (e 0)
          · simpa [cswapStep_of_false e x hx0, hx0] using h
          · simpa [cswapStep_of_true e x hx0, hx0, h12] using h
        · by_cases hj2 : j = e 2
          · subst hj2; have h := congrFun hB 2
            cases hx0 : x (e 0)
            · simpa [cswapStep_of_false e x hx0, hx0] using h
            · simpa [cswapStep_of_true e x hx0, hx0] using h
          · have hnot : ∀ i : Fin 3, e i ≠ j := by
              intro i hi; fin_cases i
              · exact hj0 hi.symm
              · exact hj1 hi.symm
              · exact hj2 hi.symm
            have h := hA j hnot
            cases hx0 : x (e 0)
            · simp [cswapStep_of_false e x hx0, h]
            · simp [cswapStep_of_true e x hx0, hj1, hj2, h]
    · intro h; subst h
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
      · have hj1 : j ≠ e 1 := (hj 1).symm
        have hj2 : j ≠ e 2 := (hj 2).symm
        cases hx0 : x (e 0)
        · simp [cswapStep_of_false e x hx0]
        · simp [cswapStep_of_true e x hx0, hj1, hj2]
      · fin_cases i <;> cases hx0 : x (e 0)
        · simp [cswapStep_of_false e x hx0, hx0]
        · simp [cswapStep_of_true e x hx0, hx0, h01, h02]
        · simp [cswapStep_of_false e x hx0]
        · simp [cswapStep_of_true e x hx0, h12]
        · simp [cswapStep_of_false e x hx0]
        · simp [cswapStep_of_true e x hx0]
  rw [← ite_and, if_congr hiff rfl rfl]
  by_cases hy : y = cswapStep e x
  · rw [ite_eq_left hy, ite_eq_left hy, mul_one]
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]

private def seqCnotCirc {N : ℕ} (c : Fin N) :
    (ps : List (Fin 2 ↪ Fin N)) → (∀ e ∈ ps, ∀ i, e i ≠ c) → LayeredCircuit N
  | [], _ => LayeredCircuit.empty
  | e :: es, hc =>
      LayeredCircuit.single2 .gCNOT rfl c (e 1) (hc e List.mem_cons_self 1).symm ++
        seqCnotCirc c es (fun e' he' ↦ hc e' (List.mem_cons_of_mem _ he'))

private def seqCSwapStarCirc {N : ℕ} (c : Fin N) :
    (ps : List (Fin 2 ↪ Fin N)) → (∀ e ∈ ps, ∀ i, e i ≠ c) → LayeredCircuit N
  | [], _ => LayeredCircuit.empty
  | e :: es, hc =>
      cswapStarCircuit.mapWires (consCtrlEmb c e (hc e List.mem_cons_self)) ++
        seqCSwapStarCirc c es (fun e' he' ↦ hc e' (List.mem_cons_of_mem _ he'))

private lemma par_cswapStar_matrix_eq_seq {N : ℕ} (c : Fin N) (ps : List (Fin 2 ↪ Fin N))
    (hc : ∀ e ∈ ps, ∀ i, e i ≠ c)
    (hpair : ps.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) :
    (LayeredCircuit.parCopies cswapStarPost ps hpair).matrix *
      (seqCnotCirc c ps hc).matrix *
      (LayeredCircuit.parCopies cswapStarPre ps hpair).matrix =
    (seqCSwapStarCirc c ps hc).matrix := by
  induction ps with
  | nil => simp [seqCnotCirc, seqCSwapStarCirc]
  | cons e es ih =>
    have hc_e : ∀ i, e i ≠ c := hc e List.mem_cons_self
    have hc_es : ∀ e' ∈ es, ∀ i, e' i ≠ c := fun e' he' ↦ hc e' (List.mem_cons_of_mem _ he')
    have hpair_cons := List.pairwise_cons.mp hpair
    have hpair_es : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j := hpair_cons.2
    have hpre_split : (LayeredCircuit.parCopies cswapStarPre (e :: es) hpair).matrix =
        (LayeredCircuit.parCopies cswapStarPre es hpair_es).matrix *
          (cswapStarPre.mapWires e).matrix := by
      rw [LayeredCircuit.matrix_parCopies, LayeredCircuit.matrix_parCopies, List.flatMap_cons,
        Circuit.matrix_append, LayeredCircuit.matrix_eq_circuit_matrix,
        LayeredCircuit.toCircuit_mapWires]
    have hpost_split : (LayeredCircuit.parCopies cswapStarPost (e :: es) hpair).matrix =
        (LayeredCircuit.parCopies cswapStarPost es hpair_es).matrix *
          (cswapStarPost.mapWires e).matrix := by
      rw [LayeredCircuit.matrix_parCopies, LayeredCircuit.matrix_parCopies, List.flatMap_cons,
        Circuit.matrix_append, LayeredCircuit.matrix_eq_circuit_matrix,
        LayeredCircuit.toCircuit_mapWires]
    let Mpost_es := (LayeredCircuit.parCopies cswapStarPost es hpair_es).matrix
    let Mpre_es := (LayeredCircuit.parCopies cswapStarPre es hpair_es).matrix
    let Mcnot_e := (LayeredCircuit.single2 .gCNOT rfl c (e 1) (hc_e 1).symm).matrix
    let Mcnot_es := (seqCnotCirc c es hc_es).matrix
    have hcomm_post_cnot : (cswapStarPost.mapWires e).matrix * Mcnot_es =
        Mcnot_es * (cswapStarPost.mapWires e).matrix := by
      have haux : ∀ (l : List (Fin 2 ↪ Fin N)) (hl : ∀ e' ∈ l, ∀ i, e' i ≠ c)
          (hd : ∀ e' ∈ l, ∀ i j, e i ≠ e' j),
          (cswapStarPost.mapWires e).matrix * (seqCnotCirc c l hl).matrix =
          (seqCnotCirc c l hl).matrix * (cswapStarPost.mapWires e).matrix := by
        intro l hl hd
        induction l with
        | nil => simp [seqCnotCirc]
        | cons e' l' ihl =>
          simp only [seqCnotCirc, LayeredCircuit.matrix_append]
          have h1 : (cswapStarPost.mapWires e).matrix *
              (LayeredCircuit.single2 .gCNOT rfl c (e' 1)
                (hl e' List.mem_cons_self 1).symm).matrix =
              (LayeredCircuit.single2 .gCNOT rfl c (e' 1)
                (hl e' List.mem_cons_self 1).symm).matrix *
              (cswapStarPost.mapWires e).matrix := by
            let emb2 : Fin 2 ↪ Fin N :=
              ⟨fun i ↦ if i = 0 then c else e' 1, fun i j hij ↦ by
                fin_cases i <;> fin_cases j <;>
                  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte] at hij ⊢
                · exact absurd hij.symm (hl e' List.mem_cons_self 1)
                · exact absurd hij (hl e' List.mem_cons_self 1)⟩
            have hmw : (LayeredCircuit.single2 .gCNOT rfl 0 1 (by decide)).mapWires emb2 =
                LayeredCircuit.single2 .gCNOT rfl c (e' 1) (hl e' List.mem_cons_self 1).symm :=
              LayeredCircuit.single2_mapWires .gCNOT rfl 0 1 (by decide) emb2
            rw [← hmw]
            refine mapWires_comm_of_disjoint _ _ e emb2 fun i j ↦ ?_
            fin_cases j
            · exact hc_e i
            · exact hd e' List.mem_cons_self i 1
          have h2 := ihl (fun a ha ↦ hl a (List.mem_cons_of_mem _ ha))
            (fun a ha ↦ hd a (List.mem_cons_of_mem _ ha))
          rw [← mul_assoc, h2, mul_assoc, h1, ← mul_assoc]
      exact haux es hc_es hpair_cons.1
    have hcomm_cnot_pre : Mcnot_e * Mpre_es = Mpre_es * Mcnot_e := by
      let emb2 : Fin 2 ↪ Fin N :=
        ⟨fun i ↦ if i = 0 then c else e 1, fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte] at hij ⊢
          · exact absurd hij.symm (hc_e 1)
          · exact absurd hij (hc_e 1)⟩
      have hmw : (LayeredCircuit.single2 .gCNOT rfl 0 1 (by decide)).mapWires emb2 =
          LayeredCircuit.single2 .gCNOT rfl c (e 1) (hc_e 1).symm :=
        LayeredCircuit.single2_mapWires .gCNOT rfl 0 1 (by decide) emb2
      rw [show Mpre_es = Circuit.matrix (es.flatMap fun e' ↦
          Circuit.mapWires e' cswapStarPre.toCircuit) from LayeredCircuit.matrix_parCopies _ _ _]
      rw [show Mcnot_e = ((LayeredCircuit.single2 .gCNOT rfl 0 1 (by decide)).mapWires emb2).matrix
          from congrArg LayeredCircuit.matrix hmw.symm]
      rw [LayeredCircuit.matrix_eq_circuit_matrix, LayeredCircuit.toCircuit_mapWires]
      refine Circuit.comm_of_disjoint _ _ fun g₁ hg₁ g₂ hg₂ i j ↦ ?_
      simp only [Circuit.mapWires, List.mem_map] at hg₁
      rcases hg₁ with ⟨a₁, _, rfl⟩
      simp only [List.mem_flatMap, Circuit.mapWires, List.mem_map] at hg₂
      rcases hg₂ with ⟨e', he', ⟨a₂, _, rfl⟩⟩
      change emb2 (a₁.wires i) ≠ e' (a₂.wires j)
      have ha₁ : a₁.wires i = 0 ∨ a₁.wires i = 1 := by
        have := (a₁.wires i).isLt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ this) with h | h
        · left; exact Fin.ext (by omega)
        · right; exact Fin.ext (by omega)
      rcases ha₁ with h0 | h1
      · rw [h0]; exact (hc_es e' he' (a₂.wires j)).symm
      · rw [h1]; exact hpair_cons.1 e' he' 1 (a₂.wires j)
    have hcomm_post_pre : (cswapStarPost.mapWires e).matrix * Mpre_es =
        Mpre_es * (cswapStarPost.mapWires e).matrix := by
      rw [show Mpre_es = Circuit.matrix (es.flatMap fun e' ↦
          Circuit.mapWires e' cswapStarPre.toCircuit) from LayeredCircuit.matrix_parCopies _ _ _]
      rw [LayeredCircuit.matrix_eq_circuit_matrix, LayeredCircuit.toCircuit_mapWires]
      refine Circuit.comm_of_disjoint _ _ fun g₁ hg₁ g₂ hg₂ i j ↦ ?_
      simp only [Circuit.mapWires, List.mem_map] at hg₁
      rcases hg₁ with ⟨a₁, _, rfl⟩
      simp only [List.mem_flatMap, Circuit.mapWires, List.mem_map] at hg₂
      rcases hg₂ with ⟨e', he', ⟨a₂, _, rfl⟩⟩
      exact hpair_cons.1 e' he' (a₁.wires i) (a₂.wires j)
    have hsingle : (cswapStarCircuit.mapWires (consCtrlEmb c e hc_e)).matrix =
        (cswapStarPost.mapWires e).matrix * Mcnot_e * (cswapStarPre.mapWires e).matrix := by
      have hm := congrArg (place (consCtrlEmb c e hc_e)) cswapStarCircuit_eq_pre_cnot_post
      rw [← LayeredCircuit.matrix_mapWires_eq_place,
        ← LayeredCircuit.matrix_mapWires_eq_place] at hm
      rw [hm]
      simp only [LayeredCircuit.mapWires_append, LayeredCircuit.matrix_append]
      have htr : emb12Of3.trans (consCtrlEmb c e hc_e) = e := by
        ext i; fin_cases i <;> rfl
      have hcomp_pre : (cswapStarPre.mapWires emb12Of3).mapWires (consCtrlEmb c e hc_e) =
          cswapStarPre.mapWires e := by
        rw [LayeredCircuit.mapWires_mapWires, htr]
      have hcomp_post : (cswapStarPost.mapWires emb12Of3).mapWires (consCtrlEmb c e hc_e) =
          cswapStarPost.mapWires e := by
        rw [LayeredCircuit.mapWires_mapWires, htr]
      have hcomp_cnot : (LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide)).mapWires
          (consCtrlEmb c e hc_e) =
          LayeredCircuit.single2 .gCNOT rfl c (e 1) (hc_e 1).symm :=
        LayeredCircuit.single2_mapWires .gCNOT rfl 0 2 (by decide) (consCtrlEmb c e hc_e)
      rw [hcomp_pre, hcomp_post, hcomp_cnot, mul_assoc]
    simp only [seqCnotCirc, seqCSwapStarCirc, LayeredCircuit.matrix_append]
    rw [hpre_split, hpost_split]
    have hih := ih hc_es hpair_es
    change Mpost_es * (cswapStarPost.mapWires e).matrix * (Mcnot_es * Mcnot_e) *
      (Mpre_es * (cswapStarPre.mapWires e).matrix) = _
    calc
      Mpost_es * (cswapStarPost.mapWires e).matrix * (Mcnot_es * Mcnot_e) *
          (Mpre_es * (cswapStarPre.mapWires e).matrix)
        = Mpost_es * ((cswapStarPost.mapWires e).matrix * Mcnot_es) * Mcnot_e *
            Mpre_es * (cswapStarPre.mapWires e).matrix := by group
      _ = Mpost_es * (Mcnot_es * (cswapStarPost.mapWires e).matrix) * Mcnot_e *
            Mpre_es * (cswapStarPre.mapWires e).matrix := by rw [hcomm_post_cnot]
      _ = Mpost_es * Mcnot_es * (cswapStarPost.mapWires e).matrix * (Mcnot_e * Mpre_es) *
            (cswapStarPre.mapWires e).matrix := by group
      _ = Mpost_es * Mcnot_es * ((cswapStarPost.mapWires e).matrix * Mpre_es) *
            Mcnot_e * (cswapStarPre.mapWires e).matrix := by rw [hcomm_cnot_pre]; group
      _ = (Mpost_es * Mcnot_es * Mpre_es) *
            ((cswapStarPost.mapWires e).matrix * Mcnot_e * (cswapStarPre.mapWires e).matrix) := by
          rw [hcomm_post_pre]; group
      _ = _ := by rw [hih, ← hsingle]

/-- Exact Appendix A.2 evaluation theorem: `parallelCSwapStarCircuit m` acts identically to
`toggleParallelCSwapCircuit m` on every computational basis state up to the `±1` sign
`parallelCSwapStarPhase m x`. -/
theorem parallelCSwapStarCircuit_eval_ket (m : ℕ) (x : Fin (1 + 2 * m) → Bool) :
    (parallelCSwapStarCircuit m).eval (ket x) =
      parallelCSwapStarPhase m x • ket (swapPairsBit m x) := by
  have hc_pair : ∀ (k : Fin m) (i : Fin 2), pairEmb m k i ≠ (0 : Fin (1 + 2 * m)) := by
    intro k i h0
    have hv := congrArg Fin.val h0
    fin_cases i
    · rw [Fin.zero_eta, pairEmb_0, Fin.val_zero] at hv; omega
    · rw [Fin.mk_one, pairEmb_1, Fin.val_zero] at hv; omega
  have hc_list : ∀ (l : List (Fin m)), ∀ e ∈ l.map (pairEmb m), ∀ i,
      e i ≠ (0 : Fin (1 + 2 * m)) := by
    intro l e he i
    rcases List.mem_map.mp he with ⟨k, _, rfl⟩
    exact hc_pair k i
  have hc0 : ∀ e ∈ pairEmbs m, ∀ i, e i ≠ (0 : Fin (1 + 2 * m)) :=
    hc_list (List.finRange m)
  let seqCnots : LayeredCircuit (1 + 2 * m) := seqCnotCirc 0 (pairEmbs m) hc0
  have hfan_eq : ((fanoutCnotCircuit m).mapWires (bWireEmb m)).matrix = seqCnots.matrix := by
    apply LayeredCircuit.matrix_eq_of_eval_ket
    intro z
    rw [eval_fanoutCnot_mapWires, ← LayeredCircuit.eval_eq_unitaryEquiv]
    have hseq : ∀ (l : List (Fin m)) (w : Fin (1 + 2 * m) → Bool),
        l.Nodup →
        (seqCnotCirc 0 (l.map (pairEmb m)) (hc_list l)).eval (ket w) =
        ket (fun j ↦ if ∃ k ∈ l, (pairEmb m k) 1 = j then w j ^^ w 0 else w j) := by
      intro l
      induction l with
      | nil =>
        intro w _
        simp [seqCnotCirc]
      | cons a l ih =>
        intro w hnd
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, seqCnotCirc, LayeredCircuit.eval_append, eval_single2_cnot]
        rw [ih _ hnd.2]
        congr 1; funext j
        have ha0 : (pairEmb m a) 1 ≠ 0 := hc_pair a 1
        by_cases hja : j = (pairEmb m a) 1
        · subst hja
          have hnotl : ¬∃ k ∈ l, (pairEmb m k) 1 = (pairEmb m a) 1 := by
            rintro ⟨k, hk, heq⟩
            have hv := congrArg Fin.val heq; rw [pairEmb_1, pairEmb_1] at hv
            have hka : k = a := Fin.ext (by omega)
            exact hnd.1 (hka ▸ hk)
          have hmem : ∃ k ∈ a :: l, (pairEmb m k) 1 = (pairEmb m a) 1 :=
            ⟨a, List.mem_cons_self, rfl⟩
          rw [ite_eq_right hnotl, ite_eq_left hmem, Function.update_self]
        · have hiff : (∃ k ∈ l, (pairEmb m k) 1 = j) ↔ (∃ k ∈ a :: l, (pairEmb m k) 1 = j) := by
            constructor
            · rintro ⟨k, hk, h⟩; exact ⟨k, List.mem_cons_of_mem _ hk, h⟩
            · rintro ⟨k, hk, h⟩
              rcases List.mem_cons.mp hk with rfl | hk'
              · exact absurd h.symm hja
              · exact ⟨k, hk', h⟩
          by_cases hl : ∃ k ∈ l, (pairEmb m k) 1 = j
          · rw [ite_eq_left hl, ite_eq_left (hiff.mp hl)]
            simp [hja, ha0.symm]
          · rw [ite_eq_right hl, ite_eq_right (fun h ↦ hl (hiff.mpr h))]
            simp [hja]
    change _ = (seqCnotCirc 0 ((List.finRange m).map (pairEmb m)) (hc_list (List.finRange m))).eval
      (ket z)
    rw [hseq (List.finRange m) z (List.nodup_finRange m)]
    congr 1; funext j
    have hiff : (∃ i : Fin m, bWireEmb m i.succ = j) ↔
        (∃ k ∈ List.finRange m, (pairEmb m k) 1 = j) := by
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i, List.mem_finRange i, ?_⟩
        rw [← hi]; apply Fin.ext; rw [pairEmb_1, bWireEmb_succ]; omega
      · rintro ⟨k, _, hk⟩
        refine ⟨k, ?_⟩
        rw [← hk]; apply Fin.ext; rw [pairEmb_1, bWireEmb_succ]; omega
    rw [if_congr hiff rfl rfl]
    rfl
  have hmat : (parallelCSwapStarCircuit m).matrix =
      (seqCSwapStarCirc 0 (pairEmbs m) hc0).matrix := by
    rw [parallelCSwapStarCircuit, LayeredCircuit.matrix_append, LayeredCircuit.matrix_append,
      hfan_eq, ← mul_assoc]
    exact par_cswapStar_matrix_eq_seq 0 (pairEmbs m) hc0 (pairEmbs_disjoint m)
  rw [LayeredCircuit.eval_eq_unitaryEquiv, hmat, ← LayeredCircuit.eval_eq_unitaryEquiv]
  have heval_list : ∀ (l : List (Fin m)) (hnd : l.Nodup) (z : Fin (1 + 2 * m) → Bool),
      (seqCSwapStarCirc 0 (l.map (pairEmb m)) (hc_list l)).eval (ket z) =
      (l.map fun k : Fin m ↦
        if z 0 && !z ⟨1 + 2 * k.val, by omega⟩ && !z ⟨2 + 2 * k.val, by omega⟩
        then (-1 : ℂ) else 1).prod •
      ket (fun j ↦ if ∃ k ∈ l, j.val = 1 + 2 * k.val ∨ j.val = 2 + 2 * k.val
        then swapPairsBit m z j else z j) := by
    intro l
    induction l with
    | nil =>
      intro _ z
      simp [seqCSwapStarCirc]
    | cons a l ih =>
      intro hnd z
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, seqCSwapStarCirc, LayeredCircuit.eval_append,
        eval_cswapStar_mapWires, map_smul, List.prod_cons]
      rw [ih hnd.2, smul_smul]
      have hstep_pres : ∀ (k : Fin m), k ∈ l →
          cswapStep (consCtrlEmb 0 (pairEmb m a) (hc_pair a)) z ⟨1 + 2 * k.val, by omega⟩ =
            z ⟨1 + 2 * k.val, by omega⟩ ∧
          cswapStep (consCtrlEmb 0 (pairEmb m a) (hc_pair a)) z ⟨2 + 2 * k.val, by omega⟩ =
            z ⟨2 + 2 * k.val, by omega⟩ := by
        intro k hk
        have hka : k.val ≠ a.val := fun h ↦ hnd.1 (Fin.ext h ▸ hk)
        constructor <;>
        · refine cswapStep_of_not_target _ z _ ?_ ?_
          · intro h; have hv := congrArg Fin.val h
            rw [consCtrlEmb_1, pairEmb_0] at hv; dsimp only at hv; omega
          · intro h; have hv := congrArg Fin.val h
            rw [consCtrlEmb_2, pairEmb_1] at hv; dsimp only at hv; omega
      have hstep_0 : cswapStep (consCtrlEmb 0 (pairEmb m a) (hc_pair a)) z 0 = z 0 := by
        refine cswapStep_of_not_target _ z 0 ?_ ?_
        · intro h; have hv := congrArg Fin.val h
          rw [consCtrlEmb_1, pairEmb_0, Fin.val_zero] at hv; omega
        · intro h; have hv := congrArg Fin.val h
          rw [consCtrlEmb_2, pairEmb_1, Fin.val_zero] at hv; omega
      refine congrArg₂ (· • ·) ?_ (congrArg ket (funext fun j ↦ ?_))
      · refine congrArg₂ (· * ·) (by rfl) ?_
        congr 1
        refine List.map_congr_left fun k hk ↦ ?_
        rw [hstep_0, (hstep_pres k hk).1, (hstep_pres k hk).2]
      · by_cases hja : j.val = 1 + 2 * a.val ∨ j.val = 2 + 2 * a.val
        · have hnotl : ¬∃ k ∈ l, j.val = 1 + 2 * k.val ∨ j.val = 2 + 2 * k.val := by
            rintro ⟨k, hk, h⟩
            have hka : k = a := Fin.ext (by omega)
            exact hnd.1 (hka ▸ hk)
          have hmem : ∃ k ∈ a :: l, j.val = 1 + 2 * k.val ∨ j.val = 2 + 2 * k.val :=
            ⟨a, List.mem_cons_self, hja⟩
          rw [ite_eq_right hnotl, ite_eq_left hmem]
          rcases hja with hj1 | hj2
          · have hj_eq : j = ⟨1 + 2 * a.val, by omega⟩ := Fin.ext hj1
            rw [hj_eq]
            have hne12 : (⟨1 + 2 * a.val, by omega⟩ : Fin (1 + 2 * m)) ≠
                ⟨2 + 2 * a.val, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this
            cases hz0 : z 0
            · have hc : z (consCtrlEmb 0 (pairEmb m a) (hc_pair a) 0) = false := by
                rw [consCtrlEmb_0]; exact hz0
              rw [cswapStep_of_false _ z hc, swapPairsBit_of_ctrl_false m z hz0]
            · have hc : z (consCtrlEmb 0 (pairEmb m a) (hc_pair a) 0) = true := by
                rw [consCtrlEmb_0]; exact hz0
              rw [cswapStep_of_true _ z hc, consCtrlEmb_1, consCtrlEmb_2, pairEmb_0_eq,
                pairEmb_1_eq,
                swapPairsBit_of_ctrl_true_odd m z hz0 ⟨1 + 2 * a.val, by omega⟩ (by omega)]
              simp only [Function.update_of_ne hne12, Function.update_self]
              congr 1; apply Fin.ext; dsimp only; omega
          · have hj_eq : j = ⟨2 + 2 * a.val, by omega⟩ := Fin.ext hj2
            rw [hj_eq]
            cases hz0 : z 0
            · have hc : z (consCtrlEmb 0 (pairEmb m a) (hc_pair a) 0) = false := by
                rw [consCtrlEmb_0]; exact hz0
              rw [cswapStep_of_false _ z hc, swapPairsBit_of_ctrl_false m z hz0]
            · have hc : z (consCtrlEmb 0 (pairEmb m a) (hc_pair a) 0) = true := by
                rw [consCtrlEmb_0]; exact hz0
              rw [cswapStep_of_true _ z hc, consCtrlEmb_1, consCtrlEmb_2, pairEmb_0_eq,
                pairEmb_1_eq,
                swapPairsBit_of_ctrl_true_even m z hz0 ⟨2 + 2 * a.val, by omega⟩ (by omega)
                  (by omega)]
              simp only [Function.update_self]
              congr 1; apply Fin.ext; dsimp only; omega
        · have hiff : (∃ k ∈ l, j.val = 1 + 2 * k.val ∨ j.val = 2 + 2 * k.val) ↔
              (∃ k ∈ a :: l, j.val = 1 + 2 * k.val ∨ j.val = 2 + 2 * k.val) := by
            constructor
            · rintro ⟨k, hk, h⟩; exact ⟨k, List.mem_cons_of_mem _ hk, h⟩
            · rintro ⟨k, hk, h⟩
              rcases List.mem_cons.mp hk with rfl | hk'
              · exact absurd h hja
              · exact ⟨k, hk', h⟩
          by_cases hl : ∃ k ∈ l, j.val = 1 + 2 * k.val ∨ j.val = 2 + 2 * k.val
          · rw [ite_eq_left hl, ite_eq_left (hiff.mp hl)]
            rcases hl with ⟨k, hk, hk1 | hk2⟩
            · have hj_eq : j = ⟨1 + 2 * k.val, by omega⟩ := Fin.ext hk1
              rw [hj_eq]
              cases hz0 : z 0
              · have hs0 : cswapStep (consCtrlEmb 0 (pairEmb m a) (hc_pair a)) z 0 = false := by
                  rw [hstep_0, hz0]
                rw [swapPairsBit_of_ctrl_false m _ hs0, swapPairsBit_of_ctrl_false m z hz0]
                exact (hstep_pres k hk).1
              · have hs0 : cswapStep (consCtrlEmb 0 (pairEmb m a) (hc_pair a)) z 0 = true := by
                  rw [hstep_0, hz0]
                rw [swapPairsBit_of_ctrl_true_odd m _ hs0 ⟨1 + 2 * k.val, by omega⟩ (by omega),
                  swapPairsBit_of_ctrl_true_odd m z hz0 ⟨1 + 2 * k.val, by omega⟩ (by omega)]
                have hfin : (⟨1 + 2 * k.val + 1, by omega⟩ : Fin (1 + 2 * m)) =
                    ⟨2 + 2 * k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hfin]; exact (hstep_pres k hk).2
            · have hj_eq : j = ⟨2 + 2 * k.val, by omega⟩ := Fin.ext hk2
              rw [hj_eq]
              cases hz0 : z 0
              · have hs0 : cswapStep (consCtrlEmb 0 (pairEmb m a) (hc_pair a)) z 0 = false := by
                  rw [hstep_0, hz0]
                rw [swapPairsBit_of_ctrl_false m _ hs0, swapPairsBit_of_ctrl_false m z hz0]
                exact (hstep_pres k hk).2
              · have hs0 : cswapStep (consCtrlEmb 0 (pairEmb m a) (hc_pair a)) z 0 = true := by
                  rw [hstep_0, hz0]
                rw [swapPairsBit_of_ctrl_true_even m _ hs0 ⟨2 + 2 * k.val, by omega⟩ (by omega)
                    (by omega),
                  swapPairsBit_of_ctrl_true_even m z hz0 ⟨2 + 2 * k.val, by omega⟩ (by omega)
                    (by omega)]
                have hfin : (⟨2 + 2 * k.val - 1, by omega⟩ : Fin (1 + 2 * m)) =
                    ⟨1 + 2 * k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hfin]; exact (hstep_pres k hk).1
          · rw [ite_eq_right hl, ite_eq_right (fun h ↦ hl (hiff.mpr h))]
            refine cswapStep_of_not_target _ z j ?_ ?_
            · intro h; have hv := congrArg Fin.val h
              rw [consCtrlEmb_1, pairEmb_0] at hv; exact hja (Or.inl hv)
            · intro h; have hv := congrArg Fin.val h
              rw [consCtrlEmb_2, pairEmb_1] at hv; exact hja (Or.inr hv)
  change (seqCSwapStarCirc 0 ((List.finRange m).map (pairEmb m)) (hc_list (List.finRange m))).eval
    (ket x) = _
  rw [heval_list (List.finRange m) (List.nodup_finRange m) x]
  refine congrArg₂ (· • ·) ?_ (congrArg ket (funext fun j ↦ ?_))
  · rw [parallelCSwapStarPhase]
    have hprod : ((List.finRange m).map fun k : Fin m ↦
        if x 0 && !x ⟨1 + 2 * k.val, by omega⟩ && !x ⟨2 + 2 * k.val, by omega⟩
        then (-1 : ℂ) else 1).prod =
        ∏ k ∈ (List.finRange m).toFinset,
          if x 0 && !x ⟨1 + 2 * k.val, by omega⟩ && !x ⟨2 + 2 * k.val, by omega⟩
          then (-1 : ℂ) else 1 := by
      rw [List.prod_toFinset _ (List.nodup_finRange m)]
    rw [hprod]
    congr 1; ext k; simp
  · by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      simp
    · have hex : ∃ k ∈ List.finRange m, j.val = 1 + 2 * k.val ∨ j.val = 2 + 2 * k.val := by
        refine ⟨⟨(j.val - 1) / 2, by omega⟩, List.mem_finRange _, ?_⟩
        dsimp only; omega
      rw [ite_eq_left hex]


end Papers.arxiv_2004_04170
