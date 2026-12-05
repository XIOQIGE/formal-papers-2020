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

public import Papers.arxiv_2004_04170.QuadraticSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General-`k` Fermionic `Select(H)` Circuit Construction and Exact Costs (§2.3, Eq. (15))

This module constructs the ancilla-free Clifford+`T` circuit `selectKCircuit n k` implementing
`Select(H)` for arbitrary Hermitian even-degree `k`-spin-orbital fermionic Hamiltonians under
the Jordan–Wigner transformation (Section 2.3, Eq. (15) / `\eqref{hi}`), proves its exact
evaluation on every `CanonicalFermionicPauliTerm n k`, and establishes exact `T`-count,
`T`-depth, Clifford-count, and Clifford-depth bounds (including the `k = 2` Footnote 7 and
`k = 4` Eq. (15) specializations).

## Main definitions

* `Papers.arxiv_2004_04170.selectKRegWidth`: selection register width
  `1 + k ⌈log₂ n⌉ + 4 ⌊k / 2⌋ + k`.
* `Papers.arxiv_2004_04170.encodeCanonicalTerm`: selection-register encoding of a
  `CanonicalFermionicPauliTerm n k`.
* `Papers.arxiv_2004_04170.selectKCircuit`: Section 2.3 Eq. (15) ancilla-free Clifford+`T`
  implementation of `Select(H)` on `selectKRegWidth n k + n` qubits.

## Main results

* `Papers.arxiv_2004_04170.selectUnitary_eval_ket_of_single`: basis-state criterion for
  `selectUnitary`.
* `Papers.arxiv_2004_04170.selectKCircuit_eval_canonicalTerm`: exact evaluation on every
  canonical fermionic Pauli term, matching `selectUnitary`.
* `Papers.arxiv_2004_04170.selectKCircuit_costs`, `selectKCircuit_k2_costs`,
  `selectKCircuit_k4_costs`: exact `T`-count, `T`-depth, Clifford-count, and Clifford-depth bounds.
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset

/-! ### General-`k` selection register width, encoding, and wire embeddings (§2.3, Eq. (15)) -/

/-- Selection register width `1 + k ⌈log₂ n⌉ + 4 ⌊k / 2⌋ + k` for general-`k` `Select(H)`
(`sgn`, `k` spin-orbital index registers of width `⌈log₂ n⌉`, `2 ⌊k / 2⌋` Pauli bits, `2 ⌊k / 2⌋`
interaction control bits, and `k` number-operator control bits). -/
def selectKRegWidth (n k : ℕ) : ℕ :=
  1 + k * Nat.clog 2 n + 4 * (k / 2) + k

private def slotIdx {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) (u : ℕ) : ℕ :=
  if h1 : u < 2 * T.r then
    if u % 2 = 0 then (T.intPairs ⟨u / 2, by omega⟩).1.val
    else (T.intPairs ⟨u / 2, by omega⟩).2.val
  else if h2 : u < 2 * T.r + T.w then
    (T.zSites ⟨u - 2 * T.r, by omega⟩).val
  else 0

private lemma slotIdx_lt {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) (hn : 0 < n) (u : ℕ) :
    slotIdx T u < n := by
  unfold slotIdx
  split_ifs with h1 hmod h2
  · exact (T.intPairs ⟨u / 2, by omega⟩).1.isLt
  · exact (T.intPairs ⟨u / 2, by omega⟩).2.isLt
  · exact (T.zSites ⟨u - 2 * T.r, by omega⟩).isLt
  · exact hn

private def slotSite {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) (hn : 0 < n) (u : ℕ) :
    Fin n :=
  ⟨slotIdx T u, slotIdx_lt T hn u⟩

private def slotPauli {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) (u : ℕ) : Bool :=
  if h1 : u < 2 * T.r then
    if u % 2 = 0 then (T.intPaulis ⟨u / 2, by omega⟩).1
    else (T.intPaulis ⟨u / 2, by omega⟩).2
  else false

/-- Selection-register bit-string encoding `|sgn⟩|p₀…p_{k-1}⟩|P₀…⟩|i₀…⟩|n₀…⟩` of a canonical
`k`-spin-orbital fermionic Pauli term `T` (Section 2.3, Eq. (15)). -/
def encodeCanonicalTerm {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) :
    Fin (selectKRegWidth n k) → Bool := fun w ↦
  if h0 : w.val = 0 then T.sgn
  else if h1 : w.val < 1 + k * Nat.clog 2 n then
    let u := (w.val - 1) / Nat.clog 2 n
    let b := (w.val - 1) % Nat.clog 2 n
    natToBits (Nat.clog 2 n) (slotIdx T u) ⟨b, Nat.mod_lt _ (by
      by_contra hd0; have hd : Nat.clog 2 n = 0 := by omega
      rw [hd, mul_zero] at h1; omega)⟩
  else if w.val < 1 + k * Nat.clog 2 n + 2 * (k / 2) then
    slotPauli T (w.val - (1 + k * Nat.clog 2 n))
  else if w.val < 1 + k * Nat.clog 2 n + 4 * (k / 2) then
    decide (w.val - (1 + k * Nat.clog 2 n + 2 * (k / 2)) < 2 * T.r)
  else
    let u := w.val - (1 + k * Nat.clog 2 n + 4 * (k / 2))
    decide (2 * T.r ≤ u ∧ u < 2 * T.r + T.w)

private lemma idx_range_lt {k d u b : ℕ} (hu : u < k) (hb : b < d) :
    1 + u * d + b < 1 + k * d := by
  have h1 : (u + 1) * d ≤ k * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hu)
  rw [Nat.add_mul, one_mul] at h1; omega

private lemma encodeCanonicalTerm_sgn {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) :
    encodeCanonicalTerm T ⟨0, by unfold selectKRegWidth; omega⟩ = T.sgn := by
  simp [encodeCanonicalTerm]

private lemma encodeCanonicalTerm_idx {n k : ℕ} (T : CanonicalFermionicPauliTerm n k)
    (u : ℕ) (hu : u < k) (b : Fin (Nat.clog 2 n)) :
    encodeCanonicalTerm T ⟨1 + u * Nat.clog 2 n + b.val, by
      have := idx_range_lt hu b.isLt; unfold selectKRegWidth; omega⟩ =
      natToBits (Nat.clog 2 n) (slotIdx T u) b := by
  have hd_pos : 0 < Nat.clog 2 n := lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hlt : 1 + u * Nat.clog 2 n + b.val < 1 + k * Nat.clog 2 n := idx_range_lt hu b.isLt
  dsimp only [encodeCanonicalTerm]
  rw [dite_eq_right (by omega), dite_eq_left hlt]
  have hdiv : (1 + u * Nat.clog 2 n + b.val - 1) / Nat.clog 2 n = u := by
    rw [show 1 + u * Nat.clog 2 n + b.val - 1 = b.val + Nat.clog 2 n * u by
      rw [Nat.mul_comm]; omega, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt b.isLt, zero_add]
  have hmod : (1 + u * Nat.clog 2 n + b.val - 1) % Nat.clog 2 n = b.val := by
    rw [show 1 + u * Nat.clog 2 n + b.val - 1 = b.val + Nat.clog 2 n * u by
      rw [Nat.mul_comm]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  rw [hdiv]; congr 1; exact Fin.ext hmod

private lemma encodeCanonicalTerm_pauli {n k : ℕ} (T : CanonicalFermionicPauliTerm n k)
    (u : ℕ) (hu : u < 2 * (k / 2)) :
    encodeCanonicalTerm T ⟨1 + k * Nat.clog 2 n + u, by unfold selectKRegWidth; omega⟩ =
      slotPauli T u := by
  dsimp only [encodeCanonicalTerm]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
  have hsub : 1 + k * Nat.clog 2 n + u - (1 + k * Nat.clog 2 n) = u := by omega
  rw [hsub]

private lemma encodeCanonicalTerm_intCtrl {n k : ℕ} (T : CanonicalFermionicPauliTerm n k)
    (u : ℕ) (hu : u < 2 * (k / 2)) :
    encodeCanonicalTerm T
      ⟨1 + k * Nat.clog 2 n + 2 * (k / 2) + u, by unfold selectKRegWidth; omega⟩ =
      decide (u < 2 * T.r) := by
  dsimp only [encodeCanonicalTerm]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  have hsub : 1 + k * Nat.clog 2 n + 2 * (k / 2) + u - (1 + k * Nat.clog 2 n + 2 * (k / 2)) = u :=
    by omega
  rw [hsub]

private lemma encodeCanonicalTerm_numCtrl {n k : ℕ} (T : CanonicalFermionicPauliTerm n k)
    (u : ℕ) (hu : u < k) :
    encodeCanonicalTerm T
      ⟨1 + k * Nat.clog 2 n + 4 * (k / 2) + u, by unfold selectKRegWidth; omega⟩ =
      decide (2 * T.r ≤ u ∧ u < 2 * T.r + T.w) := by
  dsimp only [encodeCanonicalTerm]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  have hsub : 1 + k * Nat.clog 2 n + 4 * (k / 2) + u - (1 + k * Nat.clog 2 n + 4 * (k / 2)) = u :=
    by omega
  rw [hsub]

private lemma slotIdx_even {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) (m : Fin T.r) :
    slotIdx T (2 * m.val) = (T.intPairs m).1.val := by
  unfold slotIdx; rw [dite_eq_left (by omega), ite_eq_left (by omega)]
  have hm : (⟨2 * m.val / 2, by omega⟩ : Fin T.r) = m := Fin.ext (by dsimp only; omega)
  rw [hm]

private lemma slotIdx_odd {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) (m : Fin T.r) :
    slotIdx T (2 * m.val + 1) = (T.intPairs m).2.val := by
  unfold slotIdx; rw [dite_eq_left (by omega), ite_eq_right (by omega)]
  have hm : (⟨(2 * m.val + 1) / 2, by omega⟩ : Fin T.r) = m := Fin.ext (by dsimp only; omega)
  rw [hm]

private lemma slotIdx_zSite {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) (u : Fin T.w) :
    slotIdx T (2 * T.r + u.val) = (T.zSites u).val := by
  unfold slotIdx; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  have hu : (⟨2 * T.r + u.val - 2 * T.r, by omega⟩ : Fin T.w) = u := Fin.ext (by dsimp only; omega)
  rw [hu]

private lemma slotPauli_even {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) (m : Fin T.r) :
    slotPauli T (2 * m.val) = (T.intPaulis m).1 := by
  unfold slotPauli; rw [dite_eq_left (by omega), ite_eq_left (by omega)]
  have hm : (⟨2 * m.val / 2, by omega⟩ : Fin T.r) = m := Fin.ext (by dsimp only; omega)
  rw [hm]

private lemma slotPauli_odd {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) (m : Fin T.r) :
    slotPauli T (2 * m.val + 1) = (T.intPaulis m).2 := by
  unfold slotPauli; rw [dite_eq_left (by omega), ite_eq_right (by omega)]
  have hm : (⟨(2 * m.val + 1) / 2, by omega⟩ : Fin T.r) = m := Fin.ext (by dsimp only; omega)
  rw [hm]

private def kCtrl1Emb (n k : ℕ) (ctrlWire : ℕ) (hlo : 1 + k * Nat.clog 2 n ≤ ctrlWire)
    (hhi : ctrlWire < selectKRegWidth n k) (u : ℕ) (hu : u < k) :
    Fin (1 + Nat.clog 2 n + n) ↪ Fin (selectKRegWidth n k + n) :=
  ⟨fun i ↦
    if h0 : i.val = 0 then ⟨ctrlWire, by omega⟩
    else if hi : i.val < 1 + Nat.clog 2 n then
      ⟨1 + u * Nat.clog 2 n + (i.val - 1), by
        have := idx_range_lt (d := Nat.clog 2 n) hu (b := i.val - 1) (by omega)
        unfold selectKRegWidth; omega⟩
    else ⟨selectKRegWidth n k + (i.val - 1 - Nat.clog 2 n), by omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij; dsimp only at hv
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · by_cases hj1 : j.val < 1 + Nat.clog 2 n
      · simp only [hi0, hj0, hj1, ↓reduceDIte] at hv
        have := idx_range_lt (d := Nat.clog 2 n) hu (b := j.val - 1) (by omega); omega
      · simp only [hi0, hj0, hj1, ↓reduceDIte] at hv; omega
    · by_cases hi1 : i.val < 1 + Nat.clog 2 n
      · simp only [hi0, hj0, hi1, ↓reduceDIte] at hv
        have := idx_range_lt (d := Nat.clog 2 n) hu (b := i.val - 1) (by omega); omega
      · simp only [hi0, hj0, hi1, ↓reduceDIte] at hv; omega
    · by_cases hi1 : i.val < 1 + Nat.clog 2 n <;> by_cases hj1 : j.val < 1 + Nat.clog 2 n
      · simp only [hi0, hj0, hi1, hj1, ↓reduceDIte] at hv; exact Fin.ext (by omega)
      · simp only [hi0, hj0, hi1, hj1, ↓reduceDIte] at hv
        have := idx_range_lt (d := Nat.clog 2 n) hu (b := i.val - 1) (by omega)
        unfold selectKRegWidth at hv; omega
      · simp only [hi0, hj0, hi1, hj1, ↓reduceDIte] at hv
        have := idx_range_lt (d := Nat.clog 2 n) hu (b := j.val - 1) (by omega)
        unfold selectKRegWidth at hv; omega
      · simp only [hi0, hj0, hi1, hj1, ↓reduceDIte] at hv; exact Fin.ext (by omega)⟩

private def kIntZEmb (n k : ℕ) (u : Fin (2 * (k / 2))) :
    Fin (1 + Nat.clog 2 n + n) ↪ Fin (selectKRegWidth n k + n) :=
  kCtrl1Emb n k (1 + k * Nat.clog 2 n + 2 * (k / 2) + u.val) (by omega)
    (by unfold selectKRegWidth; omega) u.val (by omega)

private def kNumZEmb (n k : ℕ) (u : Fin k) :
    Fin (1 + Nat.clog 2 n + n) ↪ Fin (selectKRegWidth n k + n) :=
  kCtrl1Emb n k (1 + k * Nat.clog 2 n + 4 * (k / 2) + u.val) (by omega)
    (by unfold selectKRegWidth; omega) u.val u.isLt

private def kSel2Emb (n k : ℕ) (u : Fin (2 * (k / 2))) :
    Fin (2 + Nat.clog 2 n + n) ↪ Fin (selectKRegWidth n k + n) :=
  ⟨fun i ↦
    if h0 : i.val = 0 then
      ⟨1 + k * Nat.clog 2 n + 2 * (k / 2) + u.val, by unfold selectKRegWidth; omega⟩
    else if h1 : i.val = 1 then
      ⟨1 + k * Nat.clog 2 n + u.val, by unfold selectKRegWidth; omega⟩
    else if hi : i.val < 2 + Nat.clog 2 n then
      ⟨1 + u.val * Nat.clog 2 n + (i.val - 2), by
        have := idx_range_lt (k := k) (d := Nat.clog 2 n) (u := u.val) (b := i.val - 2)
          (by omega) (by omega)
        unfold selectKRegWidth; omega⟩
    else ⟨selectKRegWidth n k + (i.val - 2 - Nat.clog 2 n), by omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij; dsimp only at hv
    have hu : u.val < k := by omega
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · by_cases hj1 : j.val = 1
      · simp only [hi0, hj1, one_ne_zero, ↓reduceDIte] at hv; omega
      · by_cases hj2 : j.val < 2 + Nat.clog 2 n
        · simp only [hi0, hj0, hj1, hj2, ↓reduceDIte] at hv
          have := idx_range_lt (d := Nat.clog 2 n) hu (b := j.val - 2) (by omega); omega
        · simp only [hi0, hj0, hj1, hj2, ↓reduceDIte] at hv
          unfold selectKRegWidth at hv; omega
    · by_cases hi1 : i.val = 1
      · simp only [hj0, hi1, one_ne_zero, ↓reduceDIte] at hv; omega
      · by_cases hi2 : i.val < 2 + Nat.clog 2 n
        · simp only [hi0, hj0, hi1, hi2, ↓reduceDIte] at hv
          have := idx_range_lt (d := Nat.clog 2 n) hu (b := i.val - 2) (by omega); omega
        · simp only [hi0, hj0, hi1, hi2, ↓reduceDIte] at hv
          unfold selectKRegWidth at hv; omega
    · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
      · exact Fin.ext (by omega)
      · by_cases hj2 : j.val < 2 + Nat.clog 2 n
        · simp only [hj0, hi1, hj1, hj2, one_ne_zero, ↓reduceDIte] at hv
          have := idx_range_lt (d := Nat.clog 2 n) hu (b := j.val - 2) (by omega); omega
        · simp only [hj0, hi1, hj1, hj2, one_ne_zero, ↓reduceDIte] at hv
          unfold selectKRegWidth at hv; omega
      · by_cases hi2 : i.val < 2 + Nat.clog 2 n
        · simp only [hi0, hi1, hj1, hi2, one_ne_zero, ↓reduceDIte] at hv
          have := idx_range_lt (d := Nat.clog 2 n) hu (b := i.val - 2) (by omega); omega
        · simp only [hi0, hi1, hj1, hi2, one_ne_zero, ↓reduceDIte] at hv
          unfold selectKRegWidth at hv; omega
      · by_cases hi2 : i.val < 2 + Nat.clog 2 n <;> by_cases hj2 : j.val < 2 + Nat.clog 2 n
        · simp only [hi0, hj0, hi1, hj1, hi2, hj2, ↓reduceDIte] at hv
          exact Fin.ext (by omega)
        · simp only [hi0, hj0, hi1, hj1, hi2, hj2, ↓reduceDIte] at hv
          have := idx_range_lt (d := Nat.clog 2 n) hu (b := i.val - 2) (by omega)
          unfold selectKRegWidth at hv; omega
        · simp only [hi0, hj0, hi1, hj1, hi2, hj2, ↓reduceDIte] at hv
          have := idx_range_lt (d := Nat.clog 2 n) hu (b := j.val - 2) (by omega)
          unfold selectKRegWidth at hv; omega
        · simp only [hi0, hj0, hi1, hj1, hi2, hj2, ↓reduceDIte] at hv
          exact Fin.ext (by omega)⟩

/-! ### General-`k` `Select(H)` circuit construction (Section 2.3, Eq. (15)) -/

/-- Section 2.3 Eq. (15) / `\eqref{hi}` ancilla-free Clifford+`T` circuit implementing `Select(H)`
for arbitrary Hermitian even-degree `k`-spin-orbital fermionic Hamiltonians on
`selectKRegWidth n k + n` qubits (`0` ancilla qubits). -/
def selectKCircuit (n k : ℕ) : LayeredCircuit (selectKRegWidth n k + n) :=
  let sgnBlock : LayeredCircuit (selectKRegWidth n k + n) :=
    LayeredCircuit.single1 .gZ rfl ⟨0, by unfold selectKRegWidth; omega⟩
  let sdgBlock : LayeredCircuit (selectKRegWidth n k + n) :=
    LayeredCircuit.concat ((List.finRange (k / 2)).map fun m ↦
      LayeredCircuit.single1 .gSdg rfl
        ⟨1 + k * Nat.clog 2 n + 2 * (k / 2) + 2 * m.val, by unfold selectKRegWidth; omega⟩)
  let intZBlock : LayeredCircuit (selectKRegWidth n k + n) :=
    LayeredCircuit.concat ((List.finRange (2 * (k / 2))).map fun u ↦
      (ctrlInjectZStarCircuit n).mapWires (kIntZEmb n k u))
  let intSelBlock : LayeredCircuit (selectKRegWidth n k + n) :=
    LayeredCircuit.concat ((List.finRange (k / 2)).map fun m ↦
      (ctrlInjectSelectQ1StarCircuit n).mapWires (kSel2Emb n k ⟨2 * m.val, by omega⟩) ++
        (ctrlInjectSelectPStarCircuit n).mapWires (kSel2Emb n k ⟨2 * m.val + 1, by omega⟩))
  let numZBlock : LayeredCircuit (selectKRegWidth n k + n) :=
    LayeredCircuit.concat ((List.finRange k).map fun u ↦
      (ctrlInjectZStarCircuit n).mapWires (kNumZEmb n k u))
  sgnBlock ++ sdgBlock ++
    (logDepthLadderCircuit n).mapWires (rightSysEmb (selectKRegWidth n k) n) ++
    intZBlock ++
    ((logDepthLadderCircuit n).dagger).mapWires (rightSysEmb (selectKRegWidth n k) n) ++
    intSelBlock ++
    numZBlock

/-! ### Composition lemmas and `List.finRange` product helpers -/

private lemma comp_kCtrl1Emb {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) (hn : 0 < n)
    (ctrlWire : ℕ) (hlo : 1 + k * Nat.clog 2 n ≤ ctrlWire)
    (hhi : ctrlWire < selectKRegWidth n k) (u : ℕ) (hu : u < k) (ψ : Fin n → Bool) :
    Fin.append (encodeCanonicalTerm T) ψ ∘ kCtrl1Emb n k ctrlWire hlo hhi u hu =
      Fin.append (Fin.append (fun _ : Fin 1 ↦ encodeCanonicalTerm T ⟨ctrlWire, hhi⟩)
        (natToBits (Nat.clog 2 n) (slotSite T hn u).val)) ψ := by
  funext i; rw [Function.comp_apply]
  by_cases hi0 : i.val = 0
  · have hv : (kCtrl1Emb n k ctrlWire hlo hhi u hu i).val = ctrlWire := by
      change (if h0 : i.val = 0 then (⟨ctrlWire, _⟩ : Fin _) else _).val = _; rw [dite_eq_left hi0]
    rw [finAppend_of_lt _ _ _ (by rw [hv]; exact hhi),
      finAppend_of_lt _ _ i (by omega), finAppend_of_lt _ _ _ (by dsimp only; omega)]
    congr 1; exact Fin.ext hv
  · by_cases hi1 : i.val < 1 + Nat.clog 2 n
    · have hv : (kCtrl1Emb n k ctrlWire hlo hhi u hu i).val =
          1 + u * Nat.clog 2 n + (i.val - 1) := by
        change (if h0 : i.val = 0 then _ else if hi : i.val < 1 + Nat.clog 2 n then
          (⟨1 + u * Nat.clog 2 n + (i.val - 1), _⟩ : Fin _) else _).val = _
        rw [dite_eq_right hi0, dite_eq_left hi1]
      have hlt : 1 + u * Nat.clog 2 n + (i.val - 1) < selectKRegWidth n k := by
        have := idx_range_lt (d := Nat.clog 2 n) hu (b := i.val - 1) (by omega)
        unfold selectKRegWidth; omega
      rw [finAppend_of_lt _ _ _ (by rw [hv]; exact hlt),
        finAppend_of_lt _ _ i hi1, finAppend_of_ge _ _ _ (by dsimp only; omega)]
      have heq : (⟨(kCtrl1Emb n k ctrlWire hlo hhi u hu i).val, by rw [hv]; exact hlt⟩ :
          Fin (selectKRegWidth n k)) = ⟨1 + u * Nat.clog 2 n + (i.val - 1), hlt⟩ := Fin.ext hv
      rw [heq]
      exact encodeCanonicalTerm_idx T u hu ⟨i.val - 1, by omega⟩
    · have hv : (kCtrl1Emb n k ctrlWire hlo hhi u hu i).val =
          selectKRegWidth n k + (i.val - 1 - Nat.clog 2 n) := by
        change (if h0 : i.val = 0 then _ else if hi : i.val < 1 + Nat.clog 2 n then _ else
          (⟨selectKRegWidth n k + (i.val - 1 - Nat.clog 2 n), _⟩ : Fin _)).val = _
        rw [dite_eq_right hi0, dite_eq_right hi1]
      rw [finAppend_of_ge _ _ _ (by rw [hv]; omega), finAppend_of_ge _ _ i (by omega)]
      congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)

private lemma comp_kSel2Emb {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) (hn : 0 < n)
    (u : Fin (2 * (k / 2))) (ψ : Fin n → Bool) :
    Fin.append (encodeCanonicalTerm T) ψ ∘ kSel2Emb n k u =
      Fin.append (Fin.append
        (fun j : Fin 2 ↦ if j = 0 then decide (u.val < 2 * T.r) else slotPauli T u.val)
        (natToBits (Nat.clog 2 n) (slotSite T hn u.val).val)) ψ := by
  funext i; rw [Function.comp_apply]
  by_cases hi0 : i.val = 0
  · have hv : (kSel2Emb n k u i).val = 1 + k * Nat.clog 2 n + 2 * (k / 2) + u.val := by
      change (if h0 : i.val = 0 then (⟨1 + k * Nat.clog 2 n + 2 * (k / 2) + u.val, _⟩ : Fin _)
        else _).val = _
      rw [dite_eq_left hi0]
    rw [finAppend_of_lt _ _ _ (by rw [hv]; unfold selectKRegWidth; omega),
      finAppend_of_lt _ _ i (by omega), finAppend_of_lt _ _ _ (by dsimp only; omega)]
    have heq : (⟨(kSel2Emb n k u i).val, by rw [hv]; unfold selectKRegWidth; omega⟩ :
        Fin (selectKRegWidth n k)) =
        ⟨1 + k * Nat.clog 2 n + 2 * (k / 2) + u.val, by unfold selectKRegWidth; omega⟩ :=
      Fin.ext hv
    have h0 : (⟨i.val, by omega⟩ : Fin 2) = 0 := Fin.ext hi0
    rw [heq, encodeCanonicalTerm_intCtrl T u.val u.isLt, ite_eq_left h0]
  · by_cases hi1 : i.val = 1
    · have hv : (kSel2Emb n k u i).val = 1 + k * Nat.clog 2 n + u.val := by
        change (if h0 : i.val = 0 then _ else if h1 : i.val = 1 then
          (⟨1 + k * Nat.clog 2 n + u.val, _⟩ : Fin _) else _).val = _
        rw [dite_eq_right hi0, dite_eq_left hi1]
      rw [finAppend_of_lt _ _ _ (by rw [hv]; unfold selectKRegWidth; omega),
        finAppend_of_lt _ _ i (by omega), finAppend_of_lt _ _ _ (by dsimp only; omega)]
      have heq : (⟨(kSel2Emb n k u i).val, by rw [hv]; unfold selectKRegWidth; omega⟩ :
          Fin (selectKRegWidth n k)) =
          ⟨1 + k * Nat.clog 2 n + u.val, by unfold selectKRegWidth; omega⟩ := Fin.ext hv
      have hne0 : (⟨i.val, by omega⟩ : Fin 2) ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega
      rw [heq, encodeCanonicalTerm_pauli T u.val u.isLt, ite_eq_right hne0]
    · by_cases hi2 : i.val < 2 + Nat.clog 2 n
      · have hv : (kSel2Emb n k u i).val = 1 + u.val * Nat.clog 2 n + (i.val - 2) := by
          change (if h0 : i.val = 0 then _ else if h1 : i.val = 1 then _ else
            if hi : i.val < 2 + Nat.clog 2 n then
              (⟨1 + u.val * Nat.clog 2 n + (i.val - 2), _⟩ : Fin _) else _).val = _
          rw [dite_eq_right hi0, dite_eq_right hi1, dite_eq_left hi2]
        have hlt : 1 + u.val * Nat.clog 2 n + (i.val - 2) < selectKRegWidth n k := by
          have := idx_range_lt (k := k) (d := Nat.clog 2 n) (u := u.val) (b := i.val - 2)
            (by omega) (by omega)
          unfold selectKRegWidth; omega
        rw [finAppend_of_lt _ _ _ (by rw [hv]; exact hlt),
          finAppend_of_lt _ _ i hi2, finAppend_of_ge _ _ _ (by dsimp only; omega)]
        have heq : (⟨(kSel2Emb n k u i).val, by rw [hv]; exact hlt⟩ : Fin (selectKRegWidth n k)) =
            ⟨1 + u.val * Nat.clog 2 n + (i.val - 2), hlt⟩ := Fin.ext hv
        rw [heq]
        exact encodeCanonicalTerm_idx T u.val (by omega) ⟨i.val - 2, by omega⟩
      · have hv : (kSel2Emb n k u i).val = selectKRegWidth n k + (i.val - 2 - Nat.clog 2 n) := by
          change (if h0 : i.val = 0 then _ else if h1 : i.val = 1 then _ else
            if hi : i.val < 2 + Nat.clog 2 n then _ else
              (⟨selectKRegWidth n k + (i.val - 2 - Nat.clog 2 n), _⟩ : Fin _)).val = _
          rw [dite_eq_right hi0, dite_eq_right hi1, dite_eq_right hi2]
        rw [finAppend_of_ge _ _ _ (by rw [hv]; omega), finAppend_of_ge _ _ i (by omega)]
        congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)

private lemma kSel2Emb_sys {n k : ℕ} (u : Fin (2 * (k / 2))) (r : Fin n) :
    kSel2Emb n k u (injectSysEmb 2 n r) = Fin.natAdd (selectKRegWidth n k) r := by
  apply Fin.ext
  have hv := injectSysEmb_val 2 n r
  change (if h0 : (injectSysEmb 2 n r).val = 0 then _ else if h1 : (injectSysEmb 2 n r).val = 1
    then _ else if hi : (injectSysEmb 2 n r).val < 2 + Nat.clog 2 n then _
    else (⟨selectKRegWidth n k + ((injectSysEmb 2 n r).val - 2 - Nat.clog 2 n), _⟩ : Fin _)).val
    = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  dsimp only [Fin.val_natAdd]; omega

private lemma update_append_sys_k {m n : ℕ} (ℓ : Fin m → Bool) (φ : Fin n → Bool) (r : Fin n)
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

private lemma update_inject_sys_k {k_aux n : ℕ} (a : Fin k_aux → Bool)
    (ctrl : Fin (Nat.clog 2 n) → Bool) (φ : Fin n → Bool) (r : Fin n) (b : Bool) :
    Function.update (Fin.append (Fin.append a ctrl) φ) (injectSysEmb k_aux n r) b =
      Fin.append (Fin.append a ctrl) (Function.update φ r b) := by
  have heq : injectSysEmb k_aux n r = Fin.natAdd (k_aux + Nat.clog 2 n) r :=
    Fin.ext (injectSysEmb_val k_aux n r)
  rw [heq, update_append_sys_k]

private lemma prod_finRange_succ (L : ℕ) (f : ℕ → ℂ) :
    ((List.finRange (L + 1)).map fun i : Fin (L + 1) ↦ f i.val).prod =
      ((List.finRange L).map fun i : Fin L ↦ f i.val).prod * f L := by
  rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, List.map_map]
  rfl

private lemma prod_finRange_prefix (M r : ℕ) (hr : r ≤ M) (f : ℕ → ℂ)
    (hf : ∀ i, r ≤ i → f i = 1) :
    ((List.finRange M).map fun i : Fin M ↦ f i.val).prod =
      ((List.finRange r).map fun i : Fin r ↦ f i.val).prod := by
  induction M with
  | zero =>
    have hr0 : r = 0 := by omega
    rw [hr0]
  | succ M ih =>
    by_cases h : r ≤ M
    · rw [prod_finRange_succ, hf M h, mul_one]; exact ih h
    · have hrM : r = M + 1 := by omega
      rw [hrM]

private lemma prod_finRange_two_mul (r : ℕ) (f : ℕ → ℂ) :
    ((List.finRange (2 * r)).map fun i : Fin (2 * r) ↦ f i.val).prod =
      ((List.finRange r).map fun m : Fin r ↦ f (2 * m.val) * f (2 * m.val + 1)).prod := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, prod_finRange_succ, prod_finRange_succ, ih,
      mul_assoc, prod_finRange_succ (f := fun m ↦ f (2 * m) * f (2 * m + 1))]

private lemma prod_finRange_window (M a w : ℕ) (hM : a + w ≤ M) (f : ℕ → ℂ) :
    ((List.finRange M).map fun i : Fin M ↦
      if a ≤ i.val ∧ i.val < a + w then f i.val else 1).prod =
    ((List.finRange w).map fun u : Fin w ↦ f (a + u.val)).prod := by
  rw [prod_finRange_prefix M (a + w) hM
    (fun i ↦ if a ≤ i ∧ i < a + w then f i else 1) (fun i hi ↦ ite_eq_right (by omega))]
  clear hM M
  induction w with
  | zero =>
    simp only [Nat.add_zero, List.finRange_zero, List.map_nil, List.prod_nil]
    refine List.prod_eq_one fun x hx ↦ ?_
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact ite_eq_right (by omega)
  | succ w ih =>
    rw [show a + (w + 1) = (a + w) + 1 by omega,
      prod_finRange_succ (f := fun i ↦ if a ≤ i ∧ i < a + w + 1 then f i else 1),
      ite_eq_left (by omega)]
    have hpre : ((List.finRange (a + w)).map fun i : Fin (a + w) ↦
        if a ≤ i.val ∧ i.val < a + w + 1 then f i.val else 1) =
        ((List.finRange (a + w)).map fun i : Fin (a + w) ↦
          if a ≤ i.val ∧ i.val < a + w then f i.val else 1) := by
      refine List.map_congr_left fun i _ ↦ ?_
      have hi := i.isLt
      by_cases ha : a ≤ i.val
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hpre, ih, prod_finRange_succ (f := fun u ↦ f (a + u))]

/-! ### Exact semantics of `selectKCircuit` on canonical fermionic Pauli terms -/

/-- Exact evaluation of `selectUnitary H` on `|ℓ⟩ ⊗ |φ⟩` given `H ℓ |φ⟩ = α |φ'⟩`. -/
theorem selectUnitary_eval_ket_of_single {m n : ℕ}
    (H : (Fin m → Bool) → unitaryGroup (Fin n → Bool) ℂ)
    (ℓ : Fin m → Bool) (φ φ' : Fin n → Bool) (α : ℂ)
    (h : unitaryEquiv (H ℓ) (ket φ) = α • ket φ') :
    unitaryEquiv (selectUnitary H) (ket (Fin.append ℓ φ)) = α • ket (Fin.append ℓ φ') := by
  ext y
  rw [selectUnitary_eval_ket]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  have h1 := congrArg (fun v : Qubits n ↦ v.ofLp (fun j ↦ y (Fin.natAdd m j))) h
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at h1
  rw [h1]
  have hiff : ((fun i : Fin m ↦ y (Fin.castAdd n i)) = ℓ ∧
      (fun j : Fin n ↦ y (Fin.natAdd m j)) = φ') ↔ y = Fin.append ℓ φ' := by
    constructor
    · intro ⟨hL, hR⟩; funext w
      by_cases hw : w.val < m
      · rw [finAppend_of_lt _ _ w hw]; exact congrFun hL ⟨w.val, hw⟩
      · rw [finAppend_of_ge _ _ w (by omega)]
        have hweq : w = Fin.natAdd m ⟨w.val - m, by omega⟩ :=
          Fin.ext (by dsimp only [Fin.val_natAdd]; omega)
        conv_lhs => rw [hweq]
        exact congrFun hR ⟨w.val - m, by omega⟩
    · intro hy; subst hy
      exact ⟨funext fun i ↦ Fin.append_left _ _ i, funext fun j ↦ Fin.append_right _ _ j⟩
  by_cases hL : (fun i : Fin m ↦ y (Fin.castAdd n i)) = ℓ
  · rw [ite_eq_left hL]
    by_cases hR : (fun j : Fin n ↦ y (Fin.natAdd m j)) = φ'
    · rw [ite_eq_left hR, ite_eq_left (hiff.mp ⟨hL, hR⟩), mul_one]
    · rw [ite_eq_right hR, ite_eq_right (fun hy ↦ hR (hiff.mpr hy).2), mul_zero]
  · rw [ite_eq_right hL, ite_eq_right (fun hy ↦ hL (hiff.mpr hy).1), mul_zero]

private lemma canonicalTerm_toUnitary_eval_ket {n k : ℕ} (T : CanonicalFermionicPauliTerm n k)
    (φ : Fin n → Bool) :
    let flip : Fin n → Bool :=
      fun j ↦ if ∃ m : Fin T.r, j = (T.intPairs m).1 ∨ j = (T.intPairs m).2 then !φ j else φ j
    unitaryEquiv T.toUnitary (ket φ) =
      ((if T.sgn then (-1 : ℂ) else 1) *
       ((List.finRange T.w).map fun u ↦ if flip (T.zSites u) then (-1 : ℂ) else 1).prod *
       ((List.finRange T.r).map fun m ↦
         (if (T.intPaulis m).1 then (if φ (T.intPairs m).1 then -Complex.I else Complex.I) else 1) *
         (if rangeXor φ ((T.intPairs m).1.val + 1) (T.intPairs m).2.val then (-1 : ℂ) else 1) *
         (if (T.intPaulis m).2 then (if φ (T.intPairs m).2 then -Complex.I else Complex.I) else 1)
       ).prod) • ket flip := by
  intro flip
  have hcomp : ∀ (U V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n),
      unitaryEquiv (U * V) ψ = unitaryEquiv U (unitaryEquiv V ψ) := by
    intro U V ψ; ext y; simp only [unitaryEquiv_apply]
    change ((U.1 * V.1) *ᵥ ψ.ofLp) y = (U.1 *ᵥ (V.1 *ᵥ ψ.ofLp)) y
    rw [Matrix.mulVec_mulVec]
  have hevalZ : ∀ (q : Fin n) (z : Fin n → Bool),
      unitaryEquiv (pauliZGate n q) (ket z) = (if z q then (-1 : ℂ) else 1) • ket z := by
    intro q z; ext y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      pauliZGate_val, pauliZMat_apply]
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
  have hzProd_eval : ∀ (l : List (Fin T.w)) (z : Fin n → Bool),
      unitaryEquiv ((l.map fun u ↦ pauliZGate n (T.zSites u)).prod) (ket z) =
        (l.map fun u ↦ if z (T.zSites u) then (-1 : ℂ) else 1).prod • ket z := by
    intro l z; induction l with
    | nil => simp
    | cons u us ih =>
      rw [List.map_cons, List.prod_cons, hcomp, ih, map_smul, hevalZ, smul_smul, List.map_cons,
        List.prod_cons, mul_comm]
  have hpair_eval : ∀ (m : Fin T.r) (z : Fin n → Bool),
      let p := (T.intPairs m).1
      let q := (T.intPairs m).2
      let U1 := if (T.intPaulis m).1 then pauliYGate n p else pauliXGate n p
      let U2 := if (T.intPaulis m).2 then pauliYGate n q else pauliXGate n q
      unitaryEquiv (U1 * zStringGate n p q * U2) (ket z) =
        ((if (T.intPaulis m).1 then (if z p then -Complex.I else Complex.I) else 1) *
         (if rangeXor z (p.val + 1) q.val then (-1 : ℂ) else 1) *
         (if (T.intPaulis m).2 then (if z q then -Complex.I else Complex.I) else 1)) •
        ket (Function.update (Function.update z p (!z p)) q (!z q)) := by
    intro m z p q U1 U2
    have hpq : p < q := T.intPairs_lt m
    have hne : p ≠ q := ne_of_lt hpq
    have hz_eval : ∀ ψ : Fin n → Bool,
        unitaryEquiv (zStringGate n p q) (ket ψ) =
          (if rangeXor ψ (p.val + 1) q.val then (-1 : ℂ) else 1) • ket ψ := by
      intro ψ; ext y
      simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, zStringGate_val, zStringMat_apply, ite_eq_left hpq]
    have hrange : rangeXor (Function.update z q (!z q)) (p.val + 1) q.val =
        rangeXor z (p.val + 1) q.val := by
      have hgen : ∀ t, p.val + 1 + t ≤ q.val →
          rangeXor (Function.update z q (!z q)) (p.val + 1) (p.val + 1 + t) =
            rangeXor z (p.val + 1) (p.val + 1 + t) := by
        intro t; induction t with
        | zero => intro _; simp [rangeXor_self]
        | succ t iht =>
          intro hle
          rw [show p.val + 1 + (t + 1) = (p.val + 1 + t).succ by omega,
            rangeXor_split _ (Nat.le_add_right _ t) (Nat.le_succ _),
            rangeXor_split _ (Nat.le_add_right _ t) (Nat.le_succ _),
            iht (by omega), rangeXor_succ, rangeXor_succ]
          have hlt : p.val + 1 + t < n := lt_of_lt_of_le (by omega) (le_of_lt q.isLt)
          rw [dite_eq_left hlt, dite_eq_left hlt,
            Function.update_of_ne (fun h ↦ by
              have := congrArg Fin.val h; dsimp only at this; omega)]
      have hqeq : p.val + 1 + (q.val - (p.val + 1)) = q.val := by
        have : p.val < q.val := hpq; omega
      simpa only [hqeq] using hgen (q.val - (p.val + 1)) (by omega)
    rw [hcomp, hcomp, hpauli_eval (T.intPaulis m).2 q z, map_smul, map_smul, hz_eval, hrange,
      map_smul, hpauli_eval (T.intPaulis m).1 p, Function.update_of_ne hne,
      (Function.update_comm hne (!z p) (!z q) z).symm, smul_smul, smul_smul]
    congr 1; ring
  have hint_eval : ∀ (l : List (Fin T.r)) (hnd : l.Nodup) (z : Fin n → Bool),
      unitaryEquiv
        ((l.map fun m ↦
          let p := (T.intPairs m).1
          let q := (T.intPairs m).2
          let U1 := if (T.intPaulis m).1 then pauliYGate n p else pauliXGate n p
          let U2 := if (T.intPaulis m).2 then pauliYGate n q else pauliXGate n q
          U1 * zStringGate n p q * U2).prod) (ket z) =
        ((l.map fun m ↦
          (if (T.intPaulis m).1 then
            (if z (T.intPairs m).1 then -Complex.I else Complex.I) else 1) *
          (if rangeXor z ((T.intPairs m).1.val + 1) (T.intPairs m).2.val then (-1 : ℂ) else 1) *
          (if (T.intPaulis m).2 then
            (if z (T.intPairs m).2 then -Complex.I else Complex.I) else 1)).prod) •
        ket (fun j ↦ if ∃ m ∈ l, j = (T.intPairs m).1 ∨ j = (T.intPairs m).2 then !z j else z j) :=
    by
    intro l
    induction l with
    | nil => intro _ z; simp
    | cons a l ih =>
      intro hnd z
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, hcomp, ih hnd.2, map_smul, hpair_eval a, smul_smul,
        List.map_cons, List.prod_cons]
      have hdisj : ∀ m ∈ l,
          (T.intPairs a).1 ≠ (T.intPairs m).1 ∧ (T.intPairs a).1 ≠ (T.intPairs m).2 ∧
          (T.intPairs a).2 ≠ (T.intPairs m).1 ∧ (T.intPairs a).2 ≠ (T.intPairs m).2 ∧
          ∀ j : Fin n, (T.intPairs a).1.val + 1 ≤ j.val → j.val < (T.intPairs a).2.val →
            j ≠ (T.intPairs m).1 ∧ j ≠ (T.intPairs m).2 := by
        intro m hm
        have hne : a ≠ m := fun h ↦ hnd.1 (h ▸ hm)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hch := T.intPairs_chain a m hlt
          have ha := T.intPairs_lt a; have hm' := T.intPairs_lt m
          exact ⟨ne_of_lt (lt_trans ha hch), ne_of_lt (lt_trans ha (lt_trans hch hm')),
            ne_of_lt hch, ne_of_lt (lt_trans hch hm'),
            fun j _ hj2 ↦ ⟨ne_of_lt (lt_trans (show j < (T.intPairs a).2 from hj2) hch),
              ne_of_lt (lt_trans (show j < (T.intPairs a).2 from hj2) (lt_trans hch hm'))⟩⟩
        · have hch := T.intPairs_chain m a hgt
          have ha := T.intPairs_lt a; have hm' := T.intPairs_lt m
          exact ⟨ne_of_gt (lt_trans hm' hch), ne_of_gt hch,
            ne_of_gt (lt_trans hm' (lt_trans hch ha)), ne_of_gt (lt_trans hch ha),
            fun j hj1 _ ↦
              have hj1' : (T.intPairs a).1 < j := by
                change (T.intPairs a).1.val < j.val; omega
              ⟨ne_of_gt (lt_trans hm' (lt_trans hch hj1')), ne_of_gt (lt_trans hch hj1')⟩⟩
      have hnot1 : ¬∃ m ∈ l, (T.intPairs a).1 = (T.intPairs m).1 ∨
          (T.intPairs a).1 = (T.intPairs m).2 := by
        rintro ⟨m, hm, h | h⟩
        · exact (hdisj m hm).1 h
        · exact (hdisj m hm).2.1 h
      have hnot2 : ¬∃ m ∈ l, (T.intPairs a).2 = (T.intPairs m).1 ∨
          (T.intPairs a).2 = (T.intPairs m).2 := by
        rintro ⟨m, hm, h | h⟩
        · exact (hdisj m hm).2.2.1 h
        · exact (hdisj m hm).2.2.2.1 h
      have hrx_same :
          rangeXor (fun j ↦ if ∃ m ∈ l, j = (T.intPairs m).1 ∨ j = (T.intPairs m).2 then !z j
            else z j) ((T.intPairs a).1.val + 1) (T.intPairs a).2.val =
          rangeXor z ((T.intPairs a).1.val + 1) (T.intPairs a).2.val := by
        have hgen : ∀ t, (T.intPairs a).1.val + 1 + t ≤ (T.intPairs a).2.val →
            rangeXor (fun j ↦ if ∃ m ∈ l, j = (T.intPairs m).1 ∨ j = (T.intPairs m).2 then !z j
              else z j) ((T.intPairs a).1.val + 1) ((T.intPairs a).1.val + 1 + t) =
            rangeXor z ((T.intPairs a).1.val + 1) ((T.intPairs a).1.val + 1 + t) := by
          intro t; induction t with
          | zero => intro _; simp [rangeXor_self]
          | succ t iht =>
            intro hle
            rw [show (T.intPairs a).1.val + 1 + (t + 1) = ((T.intPairs a).1.val + 1 + t).succ by
                omega,
              rangeXor_split _ (Nat.le_add_right _ t) (Nat.le_succ _),
              rangeXor_split _ (Nat.le_add_right _ t) (Nat.le_succ _),
              iht (by omega), rangeXor_succ, rangeXor_succ]
            have hlt : (T.intPairs a).1.val + 1 + t < n :=
              lt_of_lt_of_le (by omega) (le_of_lt (T.intPairs a).2.isLt)
            rw [dite_eq_left hlt, dite_eq_left hlt]
            have hnj : ¬∃ m ∈ l, (⟨(T.intPairs a).1.val + 1 + t, hlt⟩ : Fin n) = (T.intPairs m).1 ∨
                (⟨(T.intPairs a).1.val + 1 + t, hlt⟩ : Fin n) = (T.intPairs m).2 := by
              rintro ⟨m, hm, h | h⟩
              · exact ((hdisj m hm).2.2.2.2 ⟨_, hlt⟩ (by dsimp only; omega)
                  (by dsimp only; omega)).1 h
              · exact ((hdisj m hm).2.2.2.2 ⟨_, hlt⟩ (by dsimp only; omega)
                  (by dsimp only; omega)).2 h
            rw [ite_eq_right hnj]
        have hqeq : (T.intPairs a).1.val + 1 + ((T.intPairs a).2.val - ((T.intPairs a).1.val + 1)) =
            (T.intPairs a).2.val := by
          have := T.intPairs_lt a; change (T.intPairs a).1.val < (T.intPairs a).2.val at this; omega
        simpa only [hqeq] using hgen ((T.intPairs a).2.val - ((T.intPairs a).1.val + 1)) (by omega)
      refine congrArg₂ (· • ·) ?_ (congrArg ket (funext fun j ↦ ?_))
      · rw [mul_comm, hrx_same, ite_eq_right hnot1, ite_eq_right hnot2]
      · by_cases h2 : j = (T.intPairs a).2
        · subst h2; simp [hnot2]
        · by_cases h1 : j = (T.intPairs a).1
          · subst h1; simp [h2, hnot1]
          · have hiff : (∃ m ∈ l, j = (T.intPairs m).1 ∨ j = (T.intPairs m).2) ↔
                (∃ m ∈ a :: l, j = (T.intPairs m).1 ∨ j = (T.intPairs m).2) := by
              constructor
              · rintro ⟨m, hm, h⟩; exact ⟨m, List.mem_cons_of_mem _ hm, h⟩
              · rintro ⟨m, hm, h⟩
                rcases List.mem_cons.mp hm with rfl | hm'
                · rcases h with rfl | rfl <;> contradiction
                · exact ⟨m, hm', h⟩
            simp [h1, h2, if_congr hiff rfl rfl]
  have hsign_eval : ∀ ψ : Qubits n,
      unitaryEquiv
        ⟨(if T.sgn then (-1 : ℂ) else 1) • (1 : Matrix _ _ ℂ), by
          rw [Matrix.mem_unitaryGroup_iff]; cases T.sgn <;> simp⟩ ψ =
        (if T.sgn then (-1 : ℂ) else 1) • ψ := by
    intro ψ; ext y
    simp only [unitaryEquiv_apply, Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
  have hflip_eq :
      (fun j ↦ if ∃ m ∈ List.finRange T.r, j = (T.intPairs m).1 ∨ j = (T.intPairs m).2 then !φ j
        else φ j) = flip := by
    funext j
    have hiff : (∃ m ∈ List.finRange T.r, j = (T.intPairs m).1 ∨ j = (T.intPairs m).2) ↔
        (∃ m : Fin T.r, j = (T.intPairs m).1 ∨ j = (T.intPairs m).2) := by simp
    simp only [flip, if_congr hiff rfl rfl]
  rw [CanonicalFermionicPauliTerm.toUnitary_eq, hcomp, hcomp,
    hint_eval (List.finRange T.r) (List.nodup_finRange T.r), hflip_eq,
    map_smul, hzProd_eval, map_smul, map_smul, hsign_eval, smul_smul, smul_smul]
  congr 1; ring

private lemma eval_sdgBlock {n k : ℕ} (T : CanonicalFermionicPauliTerm n k) (φ : Fin n → Bool) :
    (LayeredCircuit.concat ((List.finRange (k / 2)).map fun m ↦
      LayeredCircuit.single1 .gSdg rfl
        ⟨1 + k * Nat.clog 2 n + 2 * (k / 2) + 2 * m.val, by unfold selectKRegWidth; omega⟩)).eval
      (ket (Fin.append (encodeCanonicalTerm T) φ)) =
    ((List.finRange T.r).map fun _ ↦ (-Complex.I : ℂ)).prod •
      ket (Fin.append (encodeCanonicalTerm T) φ) := by
  have hr_le : T.r ≤ k / 2 := by have := T.budget; omega
  have hdiag : ∀ l : List (Fin (k / 2)),
      (LayeredCircuit.concat (l.map fun m ↦
        LayeredCircuit.single1 .gSdg rfl
          ⟨1 + k * Nat.clog 2 n + 2 * (k / 2) + 2 * m.val, by unfold selectKRegWidth; omega⟩)).eval
        (ket (Fin.append (encodeCanonicalTerm T) φ)) =
      (l.map fun m ↦ if m.val < T.r then (-Complex.I : ℂ) else 1).prod •
        ket (Fin.append (encodeCanonicalTerm T) φ) := by
    intro l; induction l with
    | nil => simp
    | cons m ms ih =>
      rw [List.map_cons, LayeredCircuit.eval_concat_cons, eval_single1_phaseSdg]
      have hw : Fin.append (encodeCanonicalTerm T) φ
          ⟨1 + k * Nat.clog 2 n + 2 * (k / 2) + 2 * m.val, by unfold selectKRegWidth; omega⟩ =
          decide (m.val < T.r) := by
        rw [finAppend_of_lt _ _ _ (by dsimp only; unfold selectKRegWidth; omega)]
        have h1 := encodeCanonicalTerm_intCtrl T (2 * m.val) (by omega)
        have h2 : decide (2 * m.val < 2 * T.r) = decide (m.val < T.r) := by
          by_cases hm : m.val < T.r <;>
            simp [hm, show (2 * m.val < 2 * T.r) ↔ m.val < T.r by omega]
        exact h1.trans h2
      rw [hw, map_smul, ih, smul_smul, List.map_cons, List.prod_cons]
      congr 1; by_cases hm : m.val < T.r
      · simp only [hm, decide_true, ↓reduceIte]
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [hdiag]
  congr 1
  rw [prod_finRange_prefix (k / 2) T.r hr_le
    (fun i ↦ if i < T.r then (-Complex.I : ℂ) else 1) (fun i hi ↦ ite_eq_right (by omega))]
  congr 1; refine List.map_congr_left fun m _ ↦ ite_eq_left m.isLt

private lemma eval_intZBlock {n k : ℕ} (hn : 0 < n) (T : CanonicalFermionicPauliTerm n k)
    (φ : Fin n → Bool) :
    (LayeredCircuit.concat ((List.finRange (2 * (k / 2))).map fun u ↦
      (ctrlInjectZStarCircuit n).mapWires (kIntZEmb n k u))).eval
      (ket (Fin.append (encodeCanonicalTerm T) (suffixXor φ))) =
    ((List.finRange T.r).map fun m ↦
      (if φ (T.intPairs m).1 then (-1 : ℂ) else 1) *
      (if rangeXor φ ((T.intPairs m).1.val + 1) (T.intPairs m).2.val then (-1 : ℂ) else 1)).prod •
      ket (Fin.append (encodeCanonicalTerm T) (suffixXor φ)) := by
  have hr_le : 2 * T.r ≤ 2 * (k / 2) := by have := T.budget; omega
  have hstep : ∀ u : Fin (2 * (k / 2)),
      ((ctrlInjectZStarCircuit n).mapWires (kIntZEmb n k u)).eval
        (ket (Fin.append (encodeCanonicalTerm T) (suffixXor φ))) =
      (if decide (u.val < 2 * T.r) && suffixXor φ (slotSite T hn u.val) then (-1 : ℂ) else 1) •
        ket (Fin.append (encodeCanonicalTerm T) (suffixXor φ)) := fun u ↦
    eval_mapWires_diag_ket (ctrlInjectZStarCircuit n) (kIntZEmb n k u) _ _
      (by
        rw [kIntZEmb, comp_kCtrl1Emb, encodeCanonicalTerm_intCtrl T u.val u.isLt]
        exact ctrlInjectZStarCircuit_eval_ket _ _ _)
  have hdiag : ∀ l : List (Fin (2 * (k / 2))),
      (LayeredCircuit.concat (l.map fun u ↦
        (ctrlInjectZStarCircuit n).mapWires (kIntZEmb n k u))).eval
        (ket (Fin.append (encodeCanonicalTerm T) (suffixXor φ))) =
      (l.map fun u ↦ if u.val < 2 * T.r then
        (if suffixXor φ (slotSite T hn u.val) then (-1 : ℂ) else 1) else 1).prod •
        ket (Fin.append (encodeCanonicalTerm T) (suffixXor φ)) := by
    intro l; induction l with
    | nil => simp
    | cons u us ih =>
      rw [List.map_cons, LayeredCircuit.eval_concat_cons, hstep u, map_smul, ih,
        smul_smul, List.map_cons, List.prod_cons]
      congr 1; by_cases hu : u.val < 2 * T.r
      · simp only [hu, decide_true, Bool.true_and, ↓reduceIte]
      · simp only [hu, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [hdiag]
  congr 1
  let fZ : ℕ → ℂ := fun u ↦
    if u < 2 * T.r then (if suffixXor φ (slotSite T hn u) then (-1 : ℂ) else 1) else 1
  change ((List.finRange (2 * (k / 2))).map fun u : Fin (2 * (k / 2)) ↦ fZ u.val).prod = _
  rw [prod_finRange_prefix (2 * (k / 2)) (2 * T.r) hr_le fZ
    (fun u hu ↦ ite_eq_right (by omega)), prod_finRange_two_mul T.r fZ]
  congr 1
  refine List.map_congr_left fun m _ ↦ ?_
  dsimp only [fZ]
  rw [ite_eq_left (c := 2 * m.val < 2 * T.r) (by omega),
    ite_eq_left (c := 2 * m.val + 1 < 2 * T.r) (by omega)]
  have hs0 : slotSite T hn (2 * m.val) = (T.intPairs m).1 := Fin.ext (slotIdx_even T m)
  have hs1 : slotSite T hn (2 * m.val + 1) = (T.intPairs m).2 := Fin.ext (slotIdx_odd T m)
  rw [hs0, hs1]
  have hpq := T.intPairs_lt m
  have hrx : (suffixXor φ (T.intPairs m).1 ^^ suffixXor φ (T.intPairs m).2) =
      (φ (T.intPairs m).1 ^^ rangeXor φ ((T.intPairs m).1.val + 1) (T.intPairs m).2.val) := by
    rw [suffixXor_xor_suffixXor φ (le_of_lt hpq)]
    have hsp := rangeXor_split φ (Nat.le_succ _) (Nat.succ_le_of_lt hpq)
    rw [rangeXor_succ, dite_eq_left (T.intPairs m).1.isLt] at hsp
    exact hsp
  have h1 : (if suffixXor φ (T.intPairs m).1 then (-1 : ℂ) else 1) *
      (if suffixXor φ (T.intPairs m).2 then (-1 : ℂ) else 1) =
      if suffixXor φ (T.intPairs m).1 ^^ suffixXor φ (T.intPairs m).2 then (-1 : ℂ) else 1 := by
    cases suffixXor φ (T.intPairs m).1 <;> cases suffixXor φ (T.intPairs m).2 <;> norm_num
  rw [h1, hrx]
  cases φ (T.intPairs m).1 <;>
    cases rangeXor φ ((T.intPairs m).1.val + 1) (T.intPairs m).2.val <;> norm_num

private lemma eval_intSelStep {n k : ℕ} (hn : 0 < n) (T : CanonicalFermionicPauliTerm n k)
    (m : Fin (k / 2)) (ψ : Fin n → Bool) :
    ((ctrlInjectSelectQ1StarCircuit n).mapWires (kSel2Emb n k ⟨2 * m.val, by omega⟩) ++
      (ctrlInjectSelectPStarCircuit n).mapWires (kSel2Emb n k ⟨2 * m.val + 1, by omega⟩)).eval
      (ket (Fin.append (encodeCanonicalTerm T) ψ)) =
    if hm : m.val < T.r then
      let p := (T.intPairs ⟨m.val, hm⟩).1
      let q := (T.intPairs ⟨m.val, hm⟩).2
      let p1 := (T.intPaulis ⟨m.val, hm⟩).1
      let p2 := (T.intPaulis ⟨m.val, hm⟩).2
      (((if p1 then (-1 : ℂ) else 1) *
        (if p1 then 1 else if ψ p then -Complex.I else Complex.I)) *
       (if p2 then (if ψ q then -Complex.I else Complex.I) else 1)) •
        ket (Fin.append (encodeCanonicalTerm T)
          (Function.update (Function.update ψ p (!ψ p)) q (!ψ q)))
    else ket (Fin.append (encodeCanonicalTerm T) ψ) := by
  let ℓ := encodeCanonicalTerm T
  let u0 : Fin (2 * (k / 2)) := ⟨2 * m.val, by omega⟩
  let u1 : Fin (2 * (k / 2)) := ⟨2 * m.val + 1, by omega⟩
  let c0 : Bool := decide (u0.val < 2 * T.r)
  let c1 : Bool := decide (u1.val < 2 * T.r)
  have hQ : ((ctrlInjectSelectQ1StarCircuit n).mapWires (kSel2Emb n k u0)).eval
      (ket (Fin.append ℓ ψ)) =
      let G : Gate 1 := if c0 then selectQ1Gate (slotPauli T u0.val) else 1
      G.1 (fun _ ↦ false) (fun _ ↦ ψ (slotSite T hn u0.val)) •
        ket (Fin.append ℓ (Function.update ψ (slotSite T hn u0.val) false)) +
      G.1 (fun _ ↦ true) (fun _ ↦ ψ (slotSite T hn u0.val)) •
        ket (Fin.append ℓ (Function.update ψ (slotSite T hn u0.val) true)) := by
    have h1 := eval_mapWires_singleWire_ket (ctrlInjectSelectQ1StarCircuit n) (kSel2Emb n k u0)
      (injectSysEmb 2 n (slotSite T hn u0.val)) (Fin.append ℓ ψ)
      ((if c0 then selectQ1Gate (slotPauli T u0.val) else (1 : Gate 1)).1 (fun _ ↦ false)
        (fun _ ↦ ψ (slotSite T hn u0.val)))
      ((if c0 then selectQ1Gate (slotPauli T u0.val) else (1 : Gate 1)).1 (fun _ ↦ true)
        (fun _ ↦ ψ (slotSite T hn u0.val)))
      (by rw [comp_kSel2Emb T hn u0, update_inject_sys_k, update_inject_sys_k]
          exact ctrlInjectSelectQ1StarCircuit_eval_ket c0 (slotPauli T u0.val)
            (slotSite T hn u0.val) ψ)
    simpa only [kSel2Emb_sys, update_append_sys_k] using h1
  have hP : ∀ χ : Fin n → Bool,
      ((ctrlInjectSelectPStarCircuit n).mapWires (kSel2Emb n k u1)).eval
        (ket (Fin.append ℓ χ)) =
      let G : Gate 1 := if c1 then selectPGate (slotPauli T u1.val) else 1
      G.1 (fun _ ↦ false) (fun _ ↦ χ (slotSite T hn u1.val)) •
        ket (Fin.append ℓ (Function.update χ (slotSite T hn u1.val) false)) +
      G.1 (fun _ ↦ true) (fun _ ↦ χ (slotSite T hn u1.val)) •
        ket (Fin.append ℓ (Function.update χ (slotSite T hn u1.val) true)) := by
    intro χ
    have h1 := eval_mapWires_singleWire_ket (ctrlInjectSelectPStarCircuit n) (kSel2Emb n k u1)
      (injectSysEmb 2 n (slotSite T hn u1.val)) (Fin.append ℓ χ)
      ((if c1 then selectPGate (slotPauli T u1.val) else (1 : Gate 1)).1 (fun _ ↦ false)
        (fun _ ↦ χ (slotSite T hn u1.val)))
      ((if c1 then selectPGate (slotPauli T u1.val) else (1 : Gate 1)).1 (fun _ ↦ true)
        (fun _ ↦ χ (slotSite T hn u1.val)))
      (by rw [comp_kSel2Emb T hn u1, update_inject_sys_k, update_inject_sys_k]
          exact ctrlInjectSelectPStarCircuit_eval_ket c1 (slotPauli T u1.val)
            (slotSite T hn u1.val) χ)
    simpa only [kSel2Emb_sys, update_append_sys_k] using h1
  rw [LayeredCircuit.eval_append, hQ, map_add, map_smul, map_smul, hP, hP]
  by_cases hm : m.val < T.r
  · rw [dite_eq_left hm]
    have hc0 : c0 = true := decide_eq_true_iff.mpr (by dsimp only [u0]; omega)
    have hc1 : c1 = true := decide_eq_true_iff.mpr (by dsimp only [u1]; omega)
    have hs0 : slotSite T hn u0.val = (T.intPairs ⟨m.val, hm⟩).1 :=
      Fin.ext (slotIdx_even T ⟨m.val, hm⟩)
    have hs1 : slotSite T hn u1.val = (T.intPairs ⟨m.val, hm⟩).2 :=
      Fin.ext (slotIdx_odd T ⟨m.val, hm⟩)
    have hp0 : slotPauli T u0.val = (T.intPaulis ⟨m.val, hm⟩).1 :=
      slotPauli_even T ⟨m.val, hm⟩
    have hp1 : slotPauli T u1.val = (T.intPaulis ⟨m.val, hm⟩).2 :=
      slotPauli_odd T ⟨m.val, hm⟩
    have hne : (T.intPairs ⟨m.val, hm⟩).1 ≠ (T.intPairs ⟨m.val, hm⟩).2 :=
      ne_of_lt (T.intPairs_lt ⟨m.val, hm⟩)
    simp only [hc0, hc1, hs0, hs1, hp0, hp1, ↓reduceIte, Function.update_of_ne hne.symm,
      selectQ1Gate_apply, selectPGate_apply]
    cases h1 : (T.intPaulis ⟨m.val, hm⟩).1 <;> cases h2 : (T.intPaulis ⟨m.val, hm⟩).2 <;>
      cases hψp : ψ (T.intPairs ⟨m.val, hm⟩).1 <;> cases hψq : ψ (T.intPairs ⟨m.val, hm⟩).2 <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, zero_mul, zero_smul, add_zero, zero_add, smul_smul] <;>
      (congr 1; apply Complex.ext <;> norm_num)
  · rw [dite_eq_right hm]
    have hc0 : c0 = false := decide_eq_false_iff_not.mpr (by dsimp only [u0]; omega)
    have hc1 : c1 = false := decide_eq_false_iff_not.mpr (by dsimp only [u1]; omega)
    simp only [hc0, hc1, Bool.false_eq_true, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply,
      funext_iff, Fin.forall_fin_one]
    have hupd0 : Function.update ψ (slotSite T hn u0.val) (ψ (slotSite T hn u0.val)) = ψ :=
      Function.update_eq_self _ ψ
    have hupd1 : Function.update ψ (slotSite T hn u1.val) (ψ (slotSite T hn u1.val)) = ψ :=
      Function.update_eq_self _ ψ
    cases hs0b : ψ (slotSite T hn u0.val)
    · rw [hs0b] at hupd0
      simp only [Bool.true_eq_false, ↓reduceIte, zero_smul, one_smul, add_zero, hupd0]
      cases hs1b : ψ (slotSite T hn u1.val)
      · rw [hs1b] at hupd1
        simp only [Bool.true_eq_false, ↓reduceIte, zero_smul, one_smul, add_zero, hupd1]; rfl
      · rw [hs1b] at hupd1
        simp only [Bool.false_eq_true, ↓reduceIte, zero_smul, one_smul, zero_add, hupd1]; rfl
    · rw [hs0b] at hupd0
      simp only [Bool.false_eq_true, ↓reduceIte, zero_smul, one_smul, zero_add, hupd0]
      cases hs1b : ψ (slotSite T hn u1.val)
      · rw [hs1b] at hupd1
        simp only [Bool.true_eq_false, ↓reduceIte, zero_smul, one_smul, add_zero, hupd1]; rfl
      · rw [hs1b] at hupd1
        simp only [Bool.false_eq_true, ↓reduceIte, zero_smul, one_smul, zero_add, hupd1]; rfl

private lemma eval_intSelBlock {n k : ℕ} (hn : 0 < n) (T : CanonicalFermionicPauliTerm n k)
    (φ : Fin n → Bool) :
    let flip : Fin n → Bool :=
      fun j ↦ if ∃ m : Fin T.r, j = (T.intPairs m).1 ∨ j = (T.intPairs m).2 then !φ j else φ j
    (LayeredCircuit.concat ((List.finRange (k / 2)).map fun m ↦
      (ctrlInjectSelectQ1StarCircuit n).mapWires (kSel2Emb n k ⟨2 * m.val, by omega⟩) ++
        (ctrlInjectSelectPStarCircuit n).mapWires (kSel2Emb n k ⟨2 * m.val + 1, by omega⟩))).eval
      (ket (Fin.append (encodeCanonicalTerm T) φ)) =
    ((List.finRange T.r).map fun m ↦
      ((if (T.intPaulis m).1 then (-1 : ℂ) else 1) *
        (if (T.intPaulis m).1 then 1 else if φ (T.intPairs m).1 then -Complex.I else Complex.I)) *
        (if (T.intPaulis m).2 then
          (if φ (T.intPairs m).2 then -Complex.I else Complex.I) else 1)).prod •
    ket (Fin.append (encodeCanonicalTerm T) flip) := by
  intro flip
  let ℓ := encodeCanonicalTerm T
  have hr_le : T.r ≤ k / 2 := by have := T.budget; omega
  have hlist : ∀ (l : List (Fin (k / 2))) (hnd : l.Nodup) (ψ : Fin n → Bool),
      (LayeredCircuit.concat (l.map fun m ↦
        (ctrlInjectSelectQ1StarCircuit n).mapWires (kSel2Emb n k ⟨2 * m.val, by omega⟩) ++
          (ctrlInjectSelectPStarCircuit n).mapWires (kSel2Emb n k ⟨2 * m.val + 1, by omega⟩))).eval
        (ket (Fin.append ℓ ψ)) =
      ((l.map fun m ↦
        if hm : m.val < T.r then
          ((if (T.intPaulis ⟨m.val, hm⟩).1 then (-1 : ℂ) else 1) *
            (if (T.intPaulis ⟨m.val, hm⟩).1 then 1 else
              if ψ (T.intPairs ⟨m.val, hm⟩).1 then -Complex.I else Complex.I)) *
            (if (T.intPaulis ⟨m.val, hm⟩).2 then
              (if ψ (T.intPairs ⟨m.val, hm⟩).2 then -Complex.I else Complex.I) else 1)
        else 1).prod) •
      ket (Fin.append ℓ (fun j ↦
        if ∃ m ∈ l, ∃ hm : m.val < T.r,
          j = (T.intPairs ⟨m.val, hm⟩).1 ∨ j = (T.intPairs ⟨m.val, hm⟩).2 then !ψ j else ψ j)) := by
    intro l; induction l with
    | nil => intro _ ψ; simp
    | cons a l ih =>
      intro hnd ψ
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, LayeredCircuit.eval_concat_cons, eval_intSelStep hn T a ψ]
      by_cases ha : a.val < T.r
      · rw [dite_eq_left ha, map_smul, ih hnd.2, smul_smul, List.map_cons, List.prod_cons,
          dite_eq_left ha]
        let p := (T.intPairs ⟨a.val, ha⟩).1
        let q := (T.intPairs ⟨a.val, ha⟩).2
        have hdisj : ∀ m ∈ l, ∀ hm : m.val < T.r,
            (T.intPairs ⟨m.val, hm⟩).1 ≠ p ∧ (T.intPairs ⟨m.val, hm⟩).1 ≠ q ∧
            (T.intPairs ⟨m.val, hm⟩).2 ≠ p ∧ (T.intPairs ⟨m.val, hm⟩).2 ≠ q := by
          intro m hm hmr
          have hne : (⟨m.val, hmr⟩ : Fin T.r) ≠ ⟨a.val, ha⟩ := fun h ↦
            hnd.1 ((Fin.ext (congrArg (Fin.val (n := T.r)) h) : m = a) ▸ hm)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hch := T.intPairs_chain _ _ hlt
            have h1 := T.intPairs_lt ⟨m.val, hmr⟩; have h2 := T.intPairs_lt ⟨a.val, ha⟩
            exact ⟨ne_of_lt (lt_trans h1 hch), ne_of_lt (lt_trans h1 (lt_trans hch h2)),
              ne_of_lt hch, ne_of_lt (lt_trans hch h2)⟩
          · have hch := T.intPairs_chain _ _ hgt
            have h1 := T.intPairs_lt ⟨m.val, hmr⟩; have h2 := T.intPairs_lt ⟨a.val, ha⟩
            exact ⟨ne_of_gt (lt_trans h2 hch), ne_of_gt hch,
              ne_of_gt (lt_trans h2 (lt_trans hch h1)), ne_of_gt (lt_trans hch h1)⟩
        have hscal :
            (l.map fun m ↦ if hm : m.val < T.r then
              ((if (T.intPaulis ⟨m.val, hm⟩).1 then (-1 : ℂ) else 1) *
                (if (T.intPaulis ⟨m.val, hm⟩).1 then 1 else
                  if Function.update (Function.update ψ p (!ψ p)) q (!ψ q)
                    (T.intPairs ⟨m.val, hm⟩).1
                  then -Complex.I else Complex.I)) *
                (if (T.intPaulis ⟨m.val, hm⟩).2 then
                  if Function.update (Function.update ψ p (!ψ p)) q (!ψ q)
                    (T.intPairs ⟨m.val, hm⟩).2
                  then -Complex.I else Complex.I else 1)
              else 1) =
            (l.map fun m ↦ if hm : m.val < T.r then
              ((if (T.intPaulis ⟨m.val, hm⟩).1 then (-1 : ℂ) else 1) *
                (if (T.intPaulis ⟨m.val, hm⟩).1 then 1 else
                  if ψ (T.intPairs ⟨m.val, hm⟩).1 then -Complex.I else Complex.I)) *
                (if (T.intPaulis ⟨m.val, hm⟩).2 then
                  if ψ (T.intPairs ⟨m.val, hm⟩).2 then -Complex.I else Complex.I else 1)
              else 1) := by
          refine List.map_congr_left fun m hm ↦ ?_
          by_cases hmr : m.val < T.r
          · rw [dite_eq_left hmr, dite_eq_left hmr]
            have hd := hdisj m hm hmr
            rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.1,
              Function.update_of_ne hd.2.2.2, Function.update_of_ne hd.2.2.1]
          · rw [dite_eq_right hmr, dite_eq_right hmr]
        rw [hscal, mul_comm]
        congr 1; congr 1; congr 1; funext j
        by_cases hjq : j = q
        · subst hjq
          have hnot : ¬∃ m ∈ l, ∃ hm : m.val < T.r,
              q = (T.intPairs ⟨m.val, hm⟩).1 ∨ q = (T.intPairs ⟨m.val, hm⟩).2 := by
            rintro ⟨m, hm, hmr, h | h⟩
            · exact (hdisj m hm hmr).2.1 h.symm
            · exact (hdisj m hm hmr).2.2.2 h.symm
          have hyes : ∃ m ∈ a :: l, ∃ hm : m.val < T.r,
              q = (T.intPairs ⟨m.val, hm⟩).1 ∨ q = (T.intPairs ⟨m.val, hm⟩).2 :=
            ⟨a, List.mem_cons_self, ha, Or.inr rfl⟩
          rw [ite_eq_right hnot, ite_eq_left hyes, Function.update_self]
        · by_cases hjp : j = p
          · subst hjp
            have hnot : ¬∃ m ∈ l, ∃ hm : m.val < T.r,
                p = (T.intPairs ⟨m.val, hm⟩).1 ∨ p = (T.intPairs ⟨m.val, hm⟩).2 := by
              rintro ⟨m, hm, hmr, h | h⟩
              · exact (hdisj m hm hmr).1 h.symm
              · exact (hdisj m hm hmr).2.2.1 h.symm
            have hyes : ∃ m ∈ a :: l, ∃ hm : m.val < T.r,
                p = (T.intPairs ⟨m.val, hm⟩).1 ∨ p = (T.intPairs ⟨m.val, hm⟩).2 :=
              ⟨a, List.mem_cons_self, ha, Or.inl rfl⟩
            rw [ite_eq_right hnot, ite_eq_left hyes, Function.update_of_ne hjq,
              Function.update_self]
          · have hiff : (∃ m ∈ l, ∃ hm : m.val < T.r,
                j = (T.intPairs ⟨m.val, hm⟩).1 ∨ j = (T.intPairs ⟨m.val, hm⟩).2) ↔
                (∃ m ∈ a :: l, ∃ hm : m.val < T.r,
                  j = (T.intPairs ⟨m.val, hm⟩).1 ∨ j = (T.intPairs ⟨m.val, hm⟩).2) := by
              constructor
              · rintro ⟨m, hm, h⟩; exact ⟨m, List.mem_cons_of_mem _ hm, h⟩
              · rintro ⟨m, hm, hmr, h⟩
                rcases List.mem_cons.mp hm with rfl | hm'
                · rcases h with rfl | rfl <;> contradiction
                · exact ⟨m, hm', hmr, h⟩
            rw [Function.update_of_ne hjq, Function.update_of_ne hjp, if_congr hiff rfl rfl]
      · rw [dite_eq_right ha, ih hnd.2, List.map_cons, List.prod_cons, dite_eq_right ha, one_mul]
        congr 1; congr 1; congr 1; funext j
        have hiff : (∃ m ∈ l, ∃ hm : m.val < T.r,
            j = (T.intPairs ⟨m.val, hm⟩).1 ∨ j = (T.intPairs ⟨m.val, hm⟩).2) ↔
            (∃ m ∈ a :: l, ∃ hm : m.val < T.r,
              j = (T.intPairs ⟨m.val, hm⟩).1 ∨ j = (T.intPairs ⟨m.val, hm⟩).2) := by
          constructor
          · rintro ⟨m, hm, h⟩; exact ⟨m, List.mem_cons_of_mem _ hm, h⟩
          · rintro ⟨m, hm, hmr, h⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact absurd hmr ha
            · exact ⟨m, hm', hmr, h⟩
        rw [if_congr hiff rfl rfl]
  rw [hlist (List.finRange (k / 2)) (List.nodup_finRange _) φ]
  refine congrArg₂ (· • ·) ?_ (congrArg (fun ψ ↦ ket (Fin.append ℓ ψ)) (funext fun j ↦ ?_))
  · let fS : ℕ → ℂ := fun i ↦ if hm : i < T.r then
      ((if (T.intPaulis ⟨i, hm⟩).1 then (-1 : ℂ) else 1) *
        (if (T.intPaulis ⟨i, hm⟩).1 then 1 else
          if φ (T.intPairs ⟨i, hm⟩).1 then -Complex.I else Complex.I)) *
        (if (T.intPaulis ⟨i, hm⟩).2 then
          (if φ (T.intPairs ⟨i, hm⟩).2 then -Complex.I else Complex.I) else 1)
      else 1
    change ((List.finRange (k / 2)).map fun m : Fin (k / 2) ↦ fS m.val).prod = _
    rw [prod_finRange_prefix (k / 2) T.r hr_le fS (fun i hi ↦ dite_eq_right (by omega))]
    congr 1; refine List.map_congr_left fun m _ ↦ ?_
    dsimp only [fS]; rw [dite_eq_left m.isLt]
  · have hiff : (∃ m ∈ List.finRange (k / 2), ∃ hm : m.val < T.r,
        j = (T.intPairs ⟨m.val, hm⟩).1 ∨ j = (T.intPairs ⟨m.val, hm⟩).2) ↔
        (∃ m : Fin T.r, j = (T.intPairs m).1 ∨ j = (T.intPairs m).2) := by
      constructor
      · rintro ⟨m, _, hm, h⟩; exact ⟨⟨m.val, hm⟩, h⟩
      · rintro ⟨m, h⟩; exact ⟨⟨m.val, by omega⟩, List.mem_finRange _, m.isLt, h⟩
    simp only [flip, if_congr hiff rfl rfl]

private lemma eval_numZBlock {n k : ℕ} (hn : 0 < n) (T : CanonicalFermionicPauliTerm n k)
    (ψ : Fin n → Bool) :
    (LayeredCircuit.concat ((List.finRange k).map fun u ↦
      (ctrlInjectZStarCircuit n).mapWires (kNumZEmb n k u))).eval
      (ket (Fin.append (encodeCanonicalTerm T) ψ)) =
    ((List.finRange T.w).map fun u ↦ if ψ (T.zSites u) then (-1 : ℂ) else 1).prod •
      ket (Fin.append (encodeCanonicalTerm T) ψ) := by
  have hstep : ∀ u : Fin k,
      ((ctrlInjectZStarCircuit n).mapWires (kNumZEmb n k u)).eval
        (ket (Fin.append (encodeCanonicalTerm T) ψ)) =
      (if decide (2 * T.r ≤ u.val ∧ u.val < 2 * T.r + T.w) && ψ (slotSite T hn u.val)
        then (-1 : ℂ) else 1) • ket (Fin.append (encodeCanonicalTerm T) ψ) := fun u ↦
    eval_mapWires_diag_ket (ctrlInjectZStarCircuit n) (kNumZEmb n k u) _ _
      (by
        rw [kNumZEmb, comp_kCtrl1Emb, encodeCanonicalTerm_numCtrl T u.val u.isLt]
        exact ctrlInjectZStarCircuit_eval_ket _ _ _)
  have hdiag : ∀ l : List (Fin k),
      (LayeredCircuit.concat (l.map fun u ↦
        (ctrlInjectZStarCircuit n).mapWires (kNumZEmb n k u))).eval
        (ket (Fin.append (encodeCanonicalTerm T) ψ)) =
      (l.map fun u ↦ if 2 * T.r ≤ u.val ∧ u.val < 2 * T.r + T.w then
        (if ψ (slotSite T hn u.val) then (-1 : ℂ) else 1) else 1).prod •
        ket (Fin.append (encodeCanonicalTerm T) ψ) := by
    intro l; induction l with
    | nil => simp
    | cons u us ih =>
      rw [List.map_cons, LayeredCircuit.eval_concat_cons, hstep u, map_smul, ih,
        smul_smul, List.map_cons, List.prod_cons]
      congr 1; by_cases hu : 2 * T.r ≤ u.val ∧ u.val < 2 * T.r + T.w
      · simp only [hu, and_self, decide_true, Bool.true_and, ↓reduceIte]
      · simp only [hu, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [hdiag]
  congr 1
  rw [prod_finRange_window k (2 * T.r) T.w T.budget
    (fun u ↦ if ψ (slotSite T hn u) then (-1 : ℂ) else 1)]
  congr 1; refine List.map_congr_left fun u _ ↦ ?_
  have hz : slotSite T hn (2 * T.r + u.val) = T.zSites u := Fin.ext (slotIdx_zSite T u)
  rw [hz]

/-- Section 2.3 Eq. (15) correctness theorem: on every canonical `k`-spin-orbital fermionic Pauli
term `T`, `selectKCircuit n k` preserves `|encodeCanonicalTerm T⟩` and applies `T.toUnitary` to
the `n`-qubit system register `|φ⟩`. -/
theorem selectKCircuit_eval_canonicalTerm {n k : ℕ} (hn : 0 < n)
    (T : CanonicalFermionicPauliTerm n k) (φ : Fin n → Bool)
    (H : (Fin (selectKRegWidth n k) → Bool) → unitaryGroup (Fin n → Bool) ℂ)
    (hH : H (encodeCanonicalTerm T) = T.toUnitary) :
    (selectKCircuit n k).eval (ket (Fin.append (encodeCanonicalTerm T) φ)) =
      unitaryEquiv (selectUnitary H) (ket (Fin.append (encodeCanonicalTerm T) φ)) := by
  let ℓ := encodeCanonicalTerm T
  let flip : Fin n → Bool :=
    fun j ↦ if ∃ m : Fin T.r, j = (T.intPairs m).1 ∨ j = (T.intPairs m).2 then !φ j else φ j
  have hsgn_wire : Fin.append (encodeCanonicalTerm T) φ
      ⟨0, by unfold selectKRegWidth; omega⟩ = T.sgn := by
    rw [finAppend_of_lt _ _ _ (by dsimp only; unfold selectKRegWidth; omega)]
    exact encodeCanonicalTerm_sgn T
  rw [selectUnitary_eval_ket_of_single H ℓ φ flip _ (by
    rw [hH]; exact canonicalTerm_toUnitary_eval_ket T φ)]
  simp only [selectKCircuit, LayeredCircuit.eval_append, eval_single1_pauliZ, hsgn_wire,
    map_smul, eval_sdgBlock, eval_ladder_right_ket, eval_intZBlock hn,
    eval_ladder_dagger_right_ket, eval_intSelBlock hn, eval_numZBlock hn, smul_smul]
  congr 1
  have hmerge :
      ∀ l : List (Fin T.r),
        (l.map fun m ↦ ((if (T.intPaulis m).1 then (-1 : ℂ) else 1) *
          (if (T.intPaulis m).1 then 1 else
            if φ (T.intPairs m).1 then -Complex.I else Complex.I)) *
          (if (T.intPaulis m).2 then
            (if φ (T.intPairs m).2 then -Complex.I else Complex.I) else 1)).prod *
        ((l.map fun m ↦
          (if φ (T.intPairs m).1 then (-1 : ℂ) else 1) *
          (if rangeXor φ ((T.intPairs m).1.val + 1) (T.intPairs m).2.val then (-1 : ℂ)
            else 1)).prod *
         (l.map fun _ ↦ (-Complex.I : ℂ)).prod) =
        (l.map fun m ↦
          (if (T.intPaulis m).1 then
            (if φ (T.intPairs m).1 then -Complex.I else Complex.I) else 1) *
          (if rangeXor φ ((T.intPairs m).1.val + 1) (T.intPairs m).2.val then (-1 : ℂ) else 1) *
          (if (T.intPaulis m).2 then
            (if φ (T.intPairs m).2 then -Complex.I else Complex.I) else 1)).prod := by
    intro l; induction l with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons, List.prod_cons]
      have hfactor :
          (((if (T.intPaulis m).1 then (-1 : ℂ) else 1) *
            (if (T.intPaulis m).1 then 1 else
              if φ (T.intPairs m).1 then -Complex.I else Complex.I)) *
            (if (T.intPaulis m).2 then
              (if φ (T.intPairs m).2 then -Complex.I else Complex.I) else 1)) *
          (((if φ (T.intPairs m).1 then (-1 : ℂ) else 1) *
            (if rangeXor φ ((T.intPairs m).1.val + 1) (T.intPairs m).2.val then (-1 : ℂ) else 1)) *
           (-Complex.I)) =
          (if (T.intPaulis m).1 then
            (if φ (T.intPairs m).1 then -Complex.I else Complex.I) else 1) *
          (if rangeXor φ ((T.intPairs m).1.val + 1) (T.intPairs m).2.val then (-1 : ℂ) else 1) *
          (if (T.intPaulis m).2 then
            (if φ (T.intPairs m).2 then -Complex.I else Complex.I) else 1) := by
        cases (T.intPaulis m).1 <;> cases (T.intPaulis m).2 <;>
          cases φ (T.intPairs m).1 <;> cases φ (T.intPairs m).2 <;>
          cases rangeXor φ ((T.intPairs m).1.val + 1) (T.intPairs m).2.val <;>
          (simp only [Bool.false_eq_true, ↓reduceIte]; apply Complex.ext <;> norm_num)
      rw [← ih, ← hfactor]; ring
  rw [← hmerge (List.finRange T.r)]; ring

/-! ### Exact resource counts for general `k`, `k = 2` (Footnote 7), and `k = 4` (Eq. (15)) -/

private lemma sum_map_const_finRange (M c : ℕ) :
    ((List.finRange M).map fun _ : Fin M ↦ c).sum = M * c := by
  have h : ∀ l : List (Fin M), (l.map fun _ ↦ c).sum = l.length * c := by
    intro l; induction l with
    | nil => simp
    | cons _ ls ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, one_mul]
      omega
  rw [h, List.length_finRange]

/-- Exact complexity theorem for `selectKCircuit n k` (§2.3 Eq. (15)):
for `0 < n`:
* exact `T`-count `(48 ⌊k / 2⌋ + 8 k)(n - 1) + 28 ⌊k / 2⌋`,
* exact `T`-depth `(48 ⌊k / 2⌋ + 8 k) ⌈log₂ n⌉ + 16 ⌊k / 2⌋`,
* Clifford-count `≤ (264 ⌊k / 2⌋ + 44 k)(n - 1) + 12 ⌊k / 2⌋ n + 4 n + 32 ⌊k / 2⌋ + k + 1`,
* Clifford-depth
  `≤ (6 ⌊k / 2⌋ + k)(42 + 4 ⌈log₂ n⌉) ⌈log₂ n⌉ + 4 ⌈log₂ n⌉ + 44 ⌊k / 2⌋ + k + 1`,
* `0` ancillae. -/
theorem selectKCircuit_costs (n k : ℕ) :
    (0 < n → (selectKCircuit n k).tCount = (48 * (k / 2) + 8 * k) * (n - 1) + 28 * (k / 2)) ∧
    (0 < n → (selectKCircuit n k).tDepth = (48 * (k / 2) + 8 * k) * Nat.clog 2 n + 16 * (k / 2)) ∧
    (selectKCircuit n k).cliffordCount ≤
      (264 * (k / 2) + 44 * k) * (n - 1) + 12 * (k / 2) * n + 4 * n + 32 * (k / 2) + k + 1 ∧
    (selectKCircuit n k).cliffordDepth ≤
      (6 * (k / 2) + k) * ((42 + 4 * Nat.clog 2 n) * Nat.clog 2 n) +
        4 * Nat.clog 2 n + 44 * (k / 2) + k + 1 := by
  have hz := ctrlInjectZStarCircuit_costs n
  have hq := ctrlInjectSelectQ1StarCircuit_costs n
  have hp := ctrlInjectSelectPStarCircuit_costs n
  have hlc := logDepthLadderCircuit_cliffordCount_le n
  have hld := logDepthLadderCircuit_cliffordDepth_le n
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_, ?_, ?_⟩
  · simp only [selectKCircuit, LayeredCircuit.tCount_append, LayeredCircuit.tCount_mapWires,
      LayeredCircuit.tCount_dagger, LayeredCircuit.tCount_concat, List.map_map, Function.comp_def,
      single1_tCount, ElemGate.isT_gZ, ElemGate.isT_gSdg, Bool.false_eq_true, ↓reduceIte,
      logDepthLadderCircuit_tCount, hz.1, hq.1 hn, hp.1 hn, sum_map_const_finRange]
    ring
  · simp only [selectKCircuit, LayeredCircuit.tDepth_append, LayeredCircuit.tDepth_mapWires,
      LayeredCircuit.tDepth_dagger, LayeredCircuit.tDepth_concat, List.map_map, Function.comp_def,
      single1_tDepth, ElemGate.isT_gZ, ElemGate.isT_gSdg, Bool.false_eq_true, ↓reduceIte,
      logDepthLadderCircuit_tDepth, hz.2.1, hq.2.1 hn, hp.2.1 hn, sum_map_const_finRange]
    ring
  · simp only [selectKCircuit, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_mapWires, LayeredCircuit.cliffordCount_dagger,
      LayeredCircuit.cliffordCount_concat, List.map_map, Function.comp_def,
      single1_cliffordCount, ElemGate.isT_gZ, ElemGate.isT_gSdg, Bool.false_eq_true, ↓reduceIte,
      sum_map_const_finRange]
    have h1 : 2 * (k / 2) * (ctrlInjectZStarCircuit n).cliffordCount ≤
        2 * (k / 2) * (44 * (n - 1) + 1) := Nat.mul_le_mul_left _ hz.2.2.1
    have h2 : (k / 2) * ((ctrlInjectSelectQ1StarCircuit n).cliffordCount +
        (ctrlInjectSelectPStarCircuit n).cliffordCount) ≤
        (k / 2) * (176 * (n - 1) + 12 * n + 29) := Nat.mul_le_mul_left _ (by omega)
    have h3 : k * (ctrlInjectZStarCircuit n).cliffordCount ≤ k * (44 * (n - 1) + 1) :=
      Nat.mul_le_mul_left _ hz.2.2.1
    have hnm1 : n - 1 ≤ n := Nat.sub_le n 1
    have hlin : 1 + (k / 2) * 1 + 2 * (k / 2) * (44 * (n - 1) + 1) +
        (k / 2) * (176 * (n - 1) + 12 * n + 29) + k * (44 * (n - 1) + 1) =
        (264 * (k / 2) + 44 * k) * (n - 1) + 12 * (k / 2) * n + 32 * (k / 2) + k + 1 := by ring
    omega
  · simp only [selectKCircuit, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_mapWires, LayeredCircuit.cliffordDepth_dagger,
      LayeredCircuit.cliffordDepth_concat, List.map_map, Function.comp_def,
      single1_cliffordDepth, ElemGate.isT_gZ, ElemGate.isT_gSdg, Bool.false_eq_true, ↓reduceIte,
      sum_map_const_finRange]
    let D := (42 + 4 * Nat.clog 2 n) * Nat.clog 2 n
    have h1 : 2 * (k / 2) * (ctrlInjectZStarCircuit n).cliffordDepth ≤
        2 * (k / 2) * (D + 1) := Nat.mul_le_mul_left _ hz.2.2.2
    have h2 : (k / 2) * ((ctrlInjectSelectQ1StarCircuit n).cliffordDepth +
        (ctrlInjectSelectPStarCircuit n).cliffordDepth) ≤
        (k / 2) * (4 * D + 41) := Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
    have h3 : k * (ctrlInjectZStarCircuit n).cliffordDepth ≤ k * (D + 1) :=
      Nat.mul_le_mul_left _ hz.2.2.2
    have hlin : 1 + (k / 2) * 1 + 2 * Nat.clog 2 n + 2 * (k / 2) * (D + 1) + 2 * Nat.clog 2 n +
        (k / 2) * (4 * D + 41) + k * (D + 1) =
        (6 * (k / 2) + k) * D + 4 * Nat.clog 2 n + 44 * (k / 2) + k + 1 := by ring
    change _ ≤ (6 * (k / 2) + k) * D + 4 * Nat.clog 2 n + 44 * (k / 2) + k + 1
    omega

/-- Footnote 7 specialization (`k = 2`, covering both the plane-wave dual electronic structure
and planar Fermi–Hubbard Hamiltonians of Ref. [Babbush2018]): exact `T`-count `64(n - 1) + 28`
and exact `T`-depth `64 ⌈log₂ n⌉ + 16` (`n ≥ 1`), `0` ancillae. -/
theorem selectKCircuit_k2_costs (n : ℕ) (hn : 0 < n) :
    (selectKCircuit n 2).tCount = 64 * (n - 1) + 28 ∧
    (selectKCircuit n 2).tDepth = 64 * Nat.clog 2 n + 16 := by
  have hc := selectKCircuit_costs n 2
  exact ⟨by simpa using hc.1 hn, by simpa using hc.2.1 hn⟩

/-- Section 2.3 Eq. (15) specialization (`k = 4`, general quantum chemistry molecular electronic
structure Hamiltonians): exact `T`-count `128(n - 1) + 56` and exact `T`-depth `128 ⌈log₂ n⌉ + 32`
(`n ≥ 1`), `0` ancillae. -/
theorem selectKCircuit_k4_costs (n : ℕ) (hn : 0 < n) :
    (selectKCircuit n 4).tCount = 128 * (n - 1) + 56 ∧
    (selectKCircuit n 4).tDepth = 128 * Nat.clog 2 n + 32 := by
  have hc := selectKCircuit_costs n 4
  exact ⟨by simpa using hc.1 hn, by simpa using hc.2.1 hn⟩

end Papers.arxiv_2004_04170
