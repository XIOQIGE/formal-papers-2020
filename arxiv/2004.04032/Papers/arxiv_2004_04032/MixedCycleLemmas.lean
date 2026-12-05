module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumaira Hafeez, Rashid Farooq, "On energy
   ordering of vertex-disjoint bicyclic sidigraphs", arXiv:2004.04032 (v1),
   https://arxiv.org/abs/2004.04032. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_04032.MixedCycleEnergies

/-!
# Lemmas 3.21–3.26: Mixed-Cycle Diagonal Energy Ordering Across `n mod 3`

This module formalizes Lemmas 3.21–3.26 of Hafeez and Farooq (`arXiv:2004.04032v1`) for pairs
consisting of one even directed cycle and one odd directed cycle of total vertex count `n > 5`
with `Odd n`.

## Main declarations

* **Positive-cycle diagonal ordering (Lemmas 3.21–3.23)**:
  `lemn311`, `lemn312`, `lemn313`, and the vertex-sum counterexample
  `lemn311_ii_b_vertex_sum_gt`.
* **Negative-cycle diagonal ordering (Lemmas 3.24–3.26)**:
  `lemn314`, `lemn315`, `lemn316`.

## Source correspondence

* `main.tex` (Section 3.3, lines 858–1045, `arXiv:2004.04032v1`):
  - Lemma 3.21 (`n ≡ 0 mod 3`, positive): `lemn311`.
  - Lemma 3.22 (`n ≡ 1 mod 3`, positive): `lemn312`.
  - Lemma 3.23 (`n ≡ 2 mod 3`, positive): `lemn313`.
  - Lemma 3.24 (`n ≡ 0 mod 3`, negative): `lemn314`.
  - Lemma 3.25 (`n ≡ 1 mod 3`, negative): `lemn315`.
  - Lemma 3.26 (`n ≡ 2 mod 3`, negative): `lemn316`.

## Formalization notes

* **Lemmas 3.21–3.23 `(ii)(b)`**: the source prints `[n - 3, 5]` as the starting pair when
  `r ≡ 0 (mod 4)` and `n - 3 ≡ 0 (mod 4)`; its vertex sum `(n - 3) + 5 = n + 2` exceeds `n`
  (`lemn311_ii_b_vertex_sum_gt`), and the repaired starting pair is `(n - 3, 3)`.
* **Empty `[2n/3, n - 2]` subintervals for small odd `n`**: when `n = 7` (`lemn312` `(i)(c)` and
  `lemn315` `(i)(c)`), `n = 9` (`lemn314` `(i)(b)`), `n = 11` (`lemn313` `(i)(b),(c)`), or
  `n = 13` (`lemn315` `(i)(b)`), no valid `r ≡ 2` or `r ≡ 0 (mod 4)` lies in `[2n/3, n - 2]`, so
  those subclauses are guarded by the exact arithmetic nonemptiness condition `lo ≤ hi`.
-/

@[expose] public section

namespace Papers.arxiv_2004_04032

section Lemmas321To326

private lemma asc_pos_diag {hi qhi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hle : 2 ≤ hi) (hstep : (hi - 2) % 4 = 0) (hhi : 3 * hi ≤ 2 * n)
    (hq : qhi = n - hi) (hmax : ∀ r, 2 ≤ r → r % 4 = 2 → 3 * r ≤ 2 * n → r ≤ hi) :
    let l := stepAscDiagList 2 n ((hi - 2) / 4 + 1);
    ((l.map mixedPosEnergy).IsChain (· > ·) ∧
      l.head? = some (2, n - 2) ∧ l.getLast? = some (hi, qhi)) ∧
    ∀ r, 2 ≤ r → r % 4 = 2 → 3 * r ≤ 2 * n → (r, n - r) ∈ l := by
  have hc := stepAscDiagList_isChain_mixedPos (r₀ := 2) (n := n) (count := (hi - 2) / 4 + 1)
    hn ho (by decide) (by decide) (fun _ ↦ by omega)
  have hh := stepAscDiagList_head? (r₀ := 2) (n := n) (count := (hi - 2) / 4 + 1) (by omega)
  have hl : (stepAscDiagList 2 n ((hi - 2) / 4 + 1)).getLast? = some (hi, qhi) := by
    rw [stepAscDiagList_getLast? (by omega)]
    exact congrArg some (Prod.ext (by omega) (by omega))
  exact ⟨⟨hc, hh, hl⟩, fun r hr2 hrm hru ↦
    mem_stepAscDiagList_of_mod hle hstep hr2 (hmax r hr2 hrm hru) (by omega)⟩

private lemma desc_pos_mod2_diag_opt {lo hi qlo shi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hhi_mod : hi % 4 = 2) (hhi_le : hi ≤ n - 2) (hstep : (hi - lo) % 4 = 0)
    (hlo_bound : 2 * n ≤ 3 * lo) (hshi : shi = n - hi) (hqlo : qlo = n - lo)
    (hmin : ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → lo ≤ r ∧ r ≤ hi) :
    let l := if lo ≤ hi then stepDescDiagList hi n ((hi - lo) / 4 + 1) else [];
    ((l.map mixedPosEnergy).IsChain (· > ·) ∧
      (lo ≤ hi → l.head? = some (hi, shi) ∧ l.getLast? = some (lo, qlo))) ∧
    ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l := by
  by_cases hle : lo ≤ hi
  · have hc := stepDescDiagList_isChain_mixedPos_mod2 (r₀ := hi) (n := n)
      (count := (hi - lo) / 4 + 1) hn ho hhi_mod hhi_le (fun _ ↦ by omega)
    have hh := stepDescDiagList_head? (r₀ := hi) (n := n) (count := (hi - lo) / 4 + 1) (by omega)
    have hl : (stepDescDiagList hi n ((hi - lo) / 4 + 1)).getLast? = some (lo, qlo) := by
      rw [stepDescDiagList_getLast? (by omega)]
      exact congrArg some (Prod.ext (by omega) (by omega))
    simp only [hle, ↓reduceIte]
    exact ⟨⟨hc, fun _ ↦ ⟨by rw [hh, hshi], hl⟩⟩, fun r hr2 hrl hru ↦
      mem_stepDescDiagList_of_mod hle hstep (hmin r hr2 hrl hru).1 (hmin r hr2 hrl hru).2
        (by omega)⟩
  · simp only [hle, ↓reduceIte, List.map_nil, List.isChain_nil, List.not_mem_nil, true_and]
    exact ⟨False.elim, fun r hr2 hrl hru ↦ absurd ((hmin r hr2 hrl hru).1.trans
      (hmin r hr2 hrl hru).2) hle⟩

private lemma desc_pos_mod2_diag {lo hi qlo shi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hle : lo ≤ hi) (hhi_mod : hi % 4 = 2) (hhi_le : hi ≤ n - 2) (hstep : (hi - lo) % 4 = 0)
    (hlo_bound : 2 * n ≤ 3 * lo) (hshi : shi = n - hi) (hqlo : qlo = n - lo)
    (hmin : ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → lo ≤ r ∧ r ≤ hi) :
    let l := stepDescDiagList hi n ((hi - lo) / 4 + 1);
    ((l.map mixedPosEnergy).IsChain (· > ·) ∧
      l.head? = some (hi, shi) ∧ l.getLast? = some (lo, qlo)) ∧
    ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l := by
  have h := desc_pos_mod2_diag_opt hn ho hhi_mod hhi_le hstep hlo_bound hshi hqlo hmin
  simp only [hle, ↓reduceIte] at h
  exact ⟨⟨h.1.1, h.1.2 trivial⟩, h.2⟩

private lemma desc_pos_mod0_diag {hi shi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hhi_mod : hi % 4 = 0) (hhi_ge : 4 ≤ hi) (hhi_le : hi ≤ n - 2) (hshi : shi = n - hi)
    (hmax : ∀ r, r % 4 = 0 → 4 ≤ r → r ≤ n - 2 → r ≤ hi) :
    let l := stepDescDiagList hi n ((hi - 4) / 4 + 1);
    ((l.map mixedPosEnergy).IsChain (· > ·) ∧
      l.head? = some (hi, shi) ∧ l.getLast? = some (4, n - 4)) ∧
    ∀ r, r % 4 = 0 → 4 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l := by
  have hc := stepDescDiagList_isChain_mixedPos_mod0 (r₀ := hi) (n := n)
    (count := (hi - 4) / 4 + 1) hn ho hhi_mod hhi_le (fun _ ↦ by omega)
  have hh := stepDescDiagList_head? (r₀ := hi) (n := n) (count := (hi - 4) / 4 + 1) (by omega)
  have hl : (stepDescDiagList hi n ((hi - 4) / 4 + 1)).getLast? = some (4, n - 4) := by
    rw [stepDescDiagList_getLast? (by omega)]
    exact congrArg some (Prod.ext (by omega) (by omega))
  exact ⟨⟨hc, by rw [hh, hshi], hl⟩, fun r hr0 hr4 hru ↦
    mem_stepDescDiagList_of_mod hhi_ge (by omega) hr4 (hmax r hr0 hr4 hru) (by omega)⟩

private lemma asc_neg_diag {hi qhi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hle : 4 ≤ hi) (hstep : (hi - 4) % 4 = 0) (hhi : 3 * hi ≤ 2 * n)
    (hq : qhi = n - hi) (hmax : ∀ r, 2 ≤ r → r % 4 = 0 → 3 * r ≤ 2 * n → r ≤ hi) :
    let l := stepAscDiagList 4 n ((hi - 4) / 4 + 1);
    ((l.map mixedNegEnergy).IsChain (· > ·) ∧
      l.head? = some (4, n - 4) ∧ l.getLast? = some (hi, qhi)) ∧
    ∀ r, 2 ≤ r → r % 4 = 0 → 3 * r ≤ 2 * n → (r, n - r) ∈ l := by
  have hc := stepAscDiagList_isChain_mixedNeg (r₀ := 4) (n := n) (count := (hi - 4) / 4 + 1)
    hn ho (by decide) (by decide) (fun _ ↦ by omega)
  have hh := stepAscDiagList_head? (r₀ := 4) (n := n) (count := (hi - 4) / 4 + 1) (by omega)
  have hl : (stepAscDiagList 4 n ((hi - 4) / 4 + 1)).getLast? = some (hi, qhi) := by
    rw [stepAscDiagList_getLast? (by omega)]
    exact congrArg some (Prod.ext (by omega) (by omega))
  exact ⟨⟨hc, hh, hl⟩, fun r hr2 hr0 hru ↦
    mem_stepAscDiagList_of_mod hle hstep (by omega) (hmax r hr2 hr0 hru) (by omega)⟩

private lemma desc_neg_mod0_diag_opt {lo hi qlo shi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hhi_mod : hi % 4 = 0) (hhi_le : hi ≤ n - 2) (hstep : (hi - lo) % 4 = 0)
    (hlo_ge : 4 ≤ lo) (hlo_bound : 2 * n ≤ 3 * lo) (hshi : shi = n - hi) (hqlo : qlo = n - lo)
    (hmin : ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → lo ≤ r ∧ r ≤ hi) :
    let l := if lo ≤ hi then stepDescDiagList hi n ((hi - lo) / 4 + 1) else [];
    ((l.map mixedNegEnergy).IsChain (· > ·) ∧
      (lo ≤ hi → l.head? = some (hi, shi) ∧ l.getLast? = some (lo, qlo))) ∧
    ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l := by
  by_cases hle : lo ≤ hi
  · have hc := stepDescDiagList_isChain_mixedNeg_mod0 (r₀ := hi) (n := n)
      (count := (hi - lo) / 4 + 1) hn ho hhi_mod hhi_le (fun _ ↦ ⟨by omega, by omega⟩)
    have hh := stepDescDiagList_head? (r₀ := hi) (n := n) (count := (hi - lo) / 4 + 1) (by omega)
    have hl : (stepDescDiagList hi n ((hi - lo) / 4 + 1)).getLast? = some (lo, qlo) := by
      rw [stepDescDiagList_getLast? (by omega)]
      exact congrArg some (Prod.ext (by omega) (by omega))
    simp only [hle, ↓reduceIte]
    exact ⟨⟨hc, fun _ ↦ ⟨by rw [hh, hshi], hl⟩⟩, fun r hr0 hrl hru ↦
      mem_stepDescDiagList_of_mod hle hstep (hmin r hr0 hrl hru).1 (hmin r hr0 hrl hru).2
        (by omega)⟩
  · simp only [hle, ↓reduceIte, List.map_nil, List.isChain_nil, List.not_mem_nil, true_and]
    exact ⟨False.elim, fun r hr0 hrl hru ↦ absurd ((hmin r hr0 hrl hru).1.trans
      (hmin r hr0 hrl hru).2) hle⟩

private lemma desc_neg_mod0_diag {lo hi qlo shi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hle : lo ≤ hi) (hhi_mod : hi % 4 = 0) (hhi_le : hi ≤ n - 2) (hstep : (hi - lo) % 4 = 0)
    (hlo_ge : 4 ≤ lo) (hlo_bound : 2 * n ≤ 3 * lo) (hshi : shi = n - hi) (hqlo : qlo = n - lo)
    (hmin : ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → lo ≤ r ∧ r ≤ hi) :
    let l := stepDescDiagList hi n ((hi - lo) / 4 + 1);
    ((l.map mixedNegEnergy).IsChain (· > ·) ∧
      l.head? = some (hi, shi) ∧ l.getLast? = some (lo, qlo)) ∧
    ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l := by
  have h := desc_neg_mod0_diag_opt hn ho hhi_mod hhi_le hstep hlo_ge hlo_bound hshi hqlo hmin
  simp only [hle, ↓reduceIte] at h
  exact ⟨⟨h.1.1, h.1.2 trivial⟩, h.2⟩

private lemma desc_neg_mod2_diag {hi shi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hhi_mod : hi % 4 = 2) (hhi_ge : 2 ≤ hi) (hhi_le : hi ≤ n - 2) (hshi : shi = n - hi)
    (hmax : ∀ r, r % 4 = 2 → 2 ≤ r → r ≤ n - 2 → r ≤ hi) :
    let l := stepDescDiagList hi n ((hi - 2) / 4 + 1);
    ((l.map mixedNegEnergy).IsChain (· > ·) ∧
      l.head? = some (hi, shi) ∧ l.getLast? = some (2, n - 2)) ∧
    ∀ r, r % 4 = 2 → 2 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l := by
  have hc := stepDescDiagList_isChain_mixedNeg_mod2 (r₀ := hi) (n := n)
    (count := (hi - 2) / 4 + 1) hn ho hhi_mod hhi_le (fun _ ↦ by omega)
  have hh := stepDescDiagList_head? (r₀ := hi) (n := n) (count := (hi - 2) / 4 + 1) (by omega)
  have hl : (stepDescDiagList hi n ((hi - 2) / 4 + 1)).getLast? = some (2, n - 2) := by
    rw [stepDescDiagList_getLast? (by omega)]
    exact congrArg some (Prod.ext (by omega) (by omega))
  exact ⟨⟨hc, by rw [hh, hshi], hl⟩, fun r hr2 hrge hru ↦
    mem_stepDescDiagList_of_mod hhi_ge (by omega) hrge (hmax r hr2 hrge hru) (by omega)⟩

private lemma lemn_pos_pack {n hi qhi lo qlo : ℕ} (hn : 5 < n) (ho : Odd n)
    (hle : 2 ≤ hi) (hstep1 : (hi - 2) % 4 = 0) (hhi : 3 * hi ≤ 2 * n)
    (hqhi : qhi = n - hi) (hmax1 : ∀ r, 2 ≤ r → r % 4 = 2 → 3 * r ≤ 2 * n → r ≤ hi)
    (hlo2 : lo % 4 = 2) (hlo_bound : 2 * n ≤ 3 * lo) (hqlo : qlo = n - lo)
    (hmin : ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → lo ≤ r) :
    (let l1 := stepAscDiagList 2 n ((hi - 2) / 4 + 1);
      ((l1.map mixedPosEnergy).IsChain (· > ·) ∧
        l1.head? = some (2, n - 2) ∧ l1.getLast? = some (hi, qhi)) ∧
      ∀ r, 2 ≤ r → r % 4 = 2 → 3 * r ≤ 2 * n → (r, n - r) ∈ l1) ∧
    ((n - 3) % 4 = 2 →
      let l1b := if lo ≤ n - 3 then stepDescDiagList (n - 3) n ((n - 3 - lo) / 4 + 1) else [];
      ((l1b.map mixedPosEnergy).IsChain (· > ·) ∧
        (lo ≤ n - 3 → l1b.head? = some (n - 3, 3) ∧ l1b.getLast? = some (lo, qlo))) ∧
      ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1b) ∧
    ((n - 3) % 4 = 0 →
      let l1c := if lo ≤ n - 5 then stepDescDiagList (n - 5) n ((n - 5 - lo) / 4 + 1) else [];
      ((l1c.map mixedPosEnergy).IsChain (· > ·) ∧
        (lo ≤ n - 5 → l1c.head? = some (n - 5, 5) ∧ l1c.getLast? = some (lo, qlo))) ∧
      ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1c) ∧
    ((n - 3) % 4 = 2 →
      let l2a := stepDescDiagList (n - 5) n ((n - 5 - 4) / 4 + 1);
      ((l2a.map mixedPosEnergy).IsChain (· > ·) ∧
        l2a.head? = some (n - 5, 5) ∧ l2a.getLast? = some (4, n - 4)) ∧
      ∀ r, r % 4 = 0 → 4 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2a) ∧
    ((n - 3) % 4 = 0 →
      let l2b := stepDescDiagList (n - 3) n ((n - 3 - 4) / 4 + 1);
      ((l2b.map mixedPosEnergy).IsChain (· > ·) ∧
        l2b.head? = some (n - 3, 3) ∧ l2b.getLast? = some (4, n - 4)) ∧
      ∀ r, r % 4 = 0 → 4 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2b) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  exact
    ⟨asc_pos_diag hn ho hle hstep1 hhi hqhi hmax1,
     fun hn2 ↦ desc_pos_mod2_diag_opt hn ho hn2 (by omega) (by omega) hlo_bound
       (by omega) hqlo (fun r hr2 hrl hru ↦ ⟨hmin r hr2 hrl hru, by omega⟩),
     fun hn0 ↦ desc_pos_mod2_diag_opt hn ho (by omega) (by omega) (by omega) hlo_bound
       (by omega) hqlo (fun r hr2 hrl hru ↦ ⟨hmin r hr2 hrl hru, by omega⟩),
     fun hn2 ↦ desc_pos_mod0_diag hn ho (by omega) (by omega) (by omega) (by omega)
       (fun r hr0 _ hru ↦ by omega),
     fun hn0 ↦ desc_pos_mod0_diag hn ho hn0 (by omega) (by omega) (by omega)
       (fun r hr0 _ hru ↦ by omega)⟩

private lemma lemn_neg_pack {n hi qhi lo qlo : ℕ} (hn : 5 < n) (ho : Odd n)
    (hle : 4 ≤ hi) (hstep1 : (hi - 4) % 4 = 0) (hhi : 3 * hi ≤ 2 * n)
    (hqhi : qhi = n - hi) (hmax1 : ∀ r, 2 ≤ r → r % 4 = 0 → 3 * r ≤ 2 * n → r ≤ hi)
    (hlo0 : lo % 4 = 0) (hlo_ge : 4 ≤ lo) (hlo_bound : 2 * n ≤ 3 * lo) (hqlo : qlo = n - lo)
    (hmin : ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → lo ≤ r) :
    (let l1 := stepAscDiagList 4 n ((hi - 4) / 4 + 1);
      ((l1.map mixedNegEnergy).IsChain (· > ·) ∧
        l1.head? = some (4, n - 4) ∧ l1.getLast? = some (hi, qhi)) ∧
      ∀ r, 2 ≤ r → r % 4 = 0 → 3 * r ≤ 2 * n → (r, n - r) ∈ l1) ∧
    ((n - 3) % 4 = 2 →
      let l1b := if lo ≤ n - 5 then stepDescDiagList (n - 5) n ((n - 5 - lo) / 4 + 1) else [];
      ((l1b.map mixedNegEnergy).IsChain (· > ·) ∧
        (lo ≤ n - 5 → l1b.head? = some (n - 5, 5) ∧ l1b.getLast? = some (lo, qlo))) ∧
      ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1b) ∧
    ((n - 3) % 4 = 0 →
      let l1c := if lo ≤ n - 3 then stepDescDiagList (n - 3) n ((n - 3 - lo) / 4 + 1) else [];
      ((l1c.map mixedNegEnergy).IsChain (· > ·) ∧
        (lo ≤ n - 3 → l1c.head? = some (n - 3, 3) ∧ l1c.getLast? = some (lo, qlo))) ∧
      ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1c) ∧
    ((n - 3) % 4 = 2 →
      let l2a := stepDescDiagList (n - 3) n ((n - 3 - 2) / 4 + 1);
      ((l2a.map mixedNegEnergy).IsChain (· > ·) ∧
        l2a.head? = some (n - 3, 3) ∧ l2a.getLast? = some (2, n - 2)) ∧
      ∀ r, r % 4 = 2 → 2 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2a) ∧
    ((n - 3) % 4 = 0 →
      let l2b := stepDescDiagList (n - 5) n ((n - 5 - 2) / 4 + 1);
      ((l2b.map mixedNegEnergy).IsChain (· > ·) ∧
        l2b.head? = some (n - 5, 5) ∧ l2b.getLast? = some (2, n - 2)) ∧
      ∀ r, r % 4 = 2 → 2 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2b) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  exact
    ⟨asc_neg_diag hn ho hle hstep1 hhi hqhi hmax1,
     fun hn2 ↦ desc_neg_mod0_diag_opt hn ho (by omega) (by omega) (by omega) hlo_ge hlo_bound
       (by omega) hqlo (fun r hr0 hrl hru ↦ ⟨hmin r hr0 hrl hru, by omega⟩),
     fun hn0 ↦ desc_neg_mod0_diag_opt hn ho hn0 (by omega) (by omega) hlo_ge hlo_bound
       (by omega) hqlo (fun r hr0 hrl hru ↦ ⟨hmin r hr0 hrl hru, by omega⟩),
     fun hn2 ↦ desc_neg_mod2_diag hn ho hn2 (by omega) (by omega) (by omega)
       (fun r hr2 _ hru ↦ by omega),
     fun hn0 ↦ desc_neg_mod2_diag hn ho (by omega) (by omega) (by omega) (by omega)
       (fun r hr2 _ hru ↦ by omega)⟩

/-- Arithmetic witness showing that for `5 < n`, the pair `(n - 3, 5)` has vertex sum
`(n - 3) + 5 = n + 2 > n`, whereas `(n - 3, 3)` satisfies `(n - 3) + 3 = n`. -/
theorem lemn311_ii_b_vertex_sum_gt {n : ℕ} (hn : 5 < n) :
    n < (n - 3) + 5 ∧ (n - 3) + 3 = n := by omega

/-- Positive-cycle diagonal mixed-pair ordering when `5 < n`, `Odd n`, and `n ≡ 0 (mod 3)`, across
`r ≡ 2 (mod 4)` on `[2, 2n/3]` and `[2n/3, n - 2]` and `r ≡ 0 (mod 4)` on `[4, n - 2]`. -/
theorem lemn311 {n : ℕ} (hn : 5 < n) (ho : Odd n) (hm : n % 3 = 0) :
    (let l1 := stepAscDiagList 2 n ((2 * n / 3 - 2) / 4 + 1);
      ((l1.map mixedPosEnergy).IsChain (· > ·) ∧
        l1.head? = some (2, n - 2) ∧ l1.getLast? = some (2 * n / 3, n / 3)) ∧
      ∀ r, 2 ≤ r → r % 4 = 2 → 3 * r ≤ 2 * n → (r, n - r) ∈ l1) ∧
    ((n - 3) % 4 = 2 →
      let l1b := stepDescDiagList (n - 3) n ((n - 3 - 2 * n / 3) / 4 + 1);
      ((l1b.map mixedPosEnergy).IsChain (· > ·) ∧
        l1b.head? = some (n - 3, 3) ∧ l1b.getLast? = some (2 * n / 3, n / 3)) ∧
      ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1b) ∧
    ((n - 3) % 4 = 0 →
      let l1c := stepDescDiagList (n - 5) n ((n - 5 - 2 * n / 3) / 4 + 1);
      ((l1c.map mixedPosEnergy).IsChain (· > ·) ∧
        l1c.head? = some (n - 5, 5) ∧ l1c.getLast? = some (2 * n / 3, n / 3)) ∧
      ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1c) ∧
    ((n - 3) % 4 = 2 →
      let l2a := stepDescDiagList (n - 5) n ((n - 5 - 4) / 4 + 1);
      ((l2a.map mixedPosEnergy).IsChain (· > ·) ∧
        l2a.head? = some (n - 5, 5) ∧ l2a.getLast? = some (4, n - 4)) ∧
      ∀ r, r % 4 = 0 → 4 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2a) ∧
    ((n - 3) % 4 = 0 →
      let l2b := stepDescDiagList (n - 3) n ((n - 3 - 4) / 4 + 1);
      ((l2b.map mixedPosEnergy).IsChain (· > ·) ∧
        l2b.head? = some (n - 3, 3) ∧ l2b.getLast? = some (4, n - 4)) ∧
      ∀ r, r % 4 = 0 → 4 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2b) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have h := lemn_pos_pack (n := n) (hi := 2 * n / 3) (qhi := n / 3) (lo := 2 * n / 3)
    (qlo := n / 3) hn ho (by omega) (by omega) (by omega) (by omega)
    (fun r _ _ hu ↦ by omega) (by omega) (by omega) (by omega) (fun r _ hrl _ ↦ by omega)
  refine ⟨h.1, fun hn2 ↦ ?_, fun hn0 ↦ ?_, h.2.2.2.1, h.2.2.2.2⟩
  · have h1 : 2 * n / 3 ≤ n - 3 := by omega
    have h' := h.2.1 hn2; simp only [h1, ↓reduceIte] at h'
    exact ⟨⟨h'.1.1, h'.1.2 trivial⟩, h'.2⟩
  · have h2 : 2 * n / 3 ≤ n - 5 := by omega
    have h' := h.2.2.1 hn0; simp only [h2, ↓reduceIte] at h'
    exact ⟨⟨h'.1.1, h'.1.2 trivial⟩, h'.2⟩

/-- Positive-cycle diagonal mixed-pair ordering when `5 < n`, `Odd n`, and `n ≡ 1 (mod 3)`
(guarding endpoint projections when `[(2n + 4)/3, hi]` is empty). -/
theorem lemn312 {n : ℕ} (hn : 5 < n) (ho : Odd n) (hm : n % 3 = 1) :
    (let l1 := stepAscDiagList 2 n (((2 * n - 8) / 3 - 2) / 4 + 1);
      ((l1.map mixedPosEnergy).IsChain (· > ·) ∧
        l1.head? = some (2, n - 2) ∧ l1.getLast? = some ((2 * n - 8) / 3, (n + 8) / 3)) ∧
      ∀ r, 2 ≤ r → r % 4 = 2 → 3 * r ≤ 2 * n → (r, n - r) ∈ l1) ∧
    ((n - 3) % 4 = 2 →
      let lo := (2 * n + 4) / 3;
      let l1b := if lo ≤ n - 3 then stepDescDiagList (n - 3) n ((n - 3 - lo) / 4 + 1) else [];
      ((l1b.map mixedPosEnergy).IsChain (· > ·) ∧
        (lo ≤ n - 3 → l1b.head? = some (n - 3, 3) ∧
          l1b.getLast? = some (lo, (n - 4) / 3))) ∧
      ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1b) ∧
    ((n - 3) % 4 = 0 →
      let lo := (2 * n + 4) / 3;
      let l1c := if lo ≤ n - 5 then stepDescDiagList (n - 5) n ((n - 5 - lo) / 4 + 1) else [];
      ((l1c.map mixedPosEnergy).IsChain (· > ·) ∧
        (lo ≤ n - 5 → l1c.head? = some (n - 5, 5) ∧
          l1c.getLast? = some (lo, (n - 4) / 3))) ∧
      ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1c) ∧
    ((n - 3) % 4 = 2 →
      let l2a := stepDescDiagList (n - 5) n ((n - 5 - 4) / 4 + 1);
      ((l2a.map mixedPosEnergy).IsChain (· > ·) ∧
        l2a.head? = some (n - 5, 5) ∧ l2a.getLast? = some (4, n - 4)) ∧
      ∀ r, r % 4 = 0 → 4 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2a) ∧
    ((n - 3) % 4 = 0 →
      let l2b := stepDescDiagList (n - 3) n ((n - 3 - 4) / 4 + 1);
      ((l2b.map mixedPosEnergy).IsChain (· > ·) ∧
        l2b.head? = some (n - 3, 3) ∧ l2b.getLast? = some (4, n - 4)) ∧
      ∀ r, r % 4 = 0 → 4 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2b) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  exact lemn_pos_pack (n := n) (hi := (2 * n - 8) / 3) (qhi := (n + 8) / 3)
    (lo := (2 * n + 4) / 3) (qlo := (n - 4) / 3) hn ho (by omega) (by omega) (by omega)
    (by omega) (fun r _ hm2 hu ↦ by omega) (by omega) (by omega) (by omega)
    (fun r hr2 hrl _ ↦ by omega)

/-- Positive-cycle diagonal mixed-pair ordering when `5 < n`, `Odd n`, and `n ≡ 2 (mod 3)`
(guarding endpoint projections when `[(2n + 8)/3, hi]` is empty). -/
theorem lemn313 {n : ℕ} (hn : 5 < n) (ho : Odd n) (hm : n % 3 = 2) :
    (let l1 := stepAscDiagList 2 n (((2 * n - 4) / 3 - 2) / 4 + 1);
      ((l1.map mixedPosEnergy).IsChain (· > ·) ∧
        l1.head? = some (2, n - 2) ∧ l1.getLast? = some ((2 * n - 4) / 3, (n + 4) / 3)) ∧
      ∀ r, 2 ≤ r → r % 4 = 2 → 3 * r ≤ 2 * n → (r, n - r) ∈ l1) ∧
    ((n - 3) % 4 = 2 →
      let lo := (2 * n + 8) / 3;
      let l1b := if lo ≤ n - 3 then stepDescDiagList (n - 3) n ((n - 3 - lo) / 4 + 1) else [];
      ((l1b.map mixedPosEnergy).IsChain (· > ·) ∧
        (lo ≤ n - 3 → l1b.head? = some (n - 3, 3) ∧
          l1b.getLast? = some (lo, (n - 8) / 3))) ∧
      ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1b) ∧
    ((n - 3) % 4 = 0 →
      let lo := (2 * n + 8) / 3;
      let l1c := if lo ≤ n - 5 then stepDescDiagList (n - 5) n ((n - 5 - lo) / 4 + 1) else [];
      ((l1c.map mixedPosEnergy).IsChain (· > ·) ∧
        (lo ≤ n - 5 → l1c.head? = some (n - 5, 5) ∧
          l1c.getLast? = some (lo, (n - 8) / 3))) ∧
      ∀ r, r % 4 = 2 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1c) ∧
    ((n - 3) % 4 = 2 →
      let l2a := stepDescDiagList (n - 5) n ((n - 5 - 4) / 4 + 1);
      ((l2a.map mixedPosEnergy).IsChain (· > ·) ∧
        l2a.head? = some (n - 5, 5) ∧ l2a.getLast? = some (4, n - 4)) ∧
      ∀ r, r % 4 = 0 → 4 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2a) ∧
    ((n - 3) % 4 = 0 →
      let l2b := stepDescDiagList (n - 3) n ((n - 3 - 4) / 4 + 1);
      ((l2b.map mixedPosEnergy).IsChain (· > ·) ∧
        l2b.head? = some (n - 3, 3) ∧ l2b.getLast? = some (4, n - 4)) ∧
      ∀ r, r % 4 = 0 → 4 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2b) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  exact lemn_pos_pack (n := n) (hi := (2 * n - 4) / 3) (qhi := (n + 4) / 3)
    (lo := (2 * n + 8) / 3) (qlo := (n - 8) / 3) hn ho (by omega) (by omega) (by omega)
    (by omega) (fun r _ hm2 hu ↦ by omega) (by omega) (by omega) (by omega)
    (fun r hr2 hrl _ ↦ by omega)

/-- Negative-cycle diagonal mixed-pair ordering when `5 < n`, `Odd n`, and `n ≡ 0 (mod 3)`, across
`r ≡ 0 (mod 4)` on `[2, 2n/3]` and `[2n/3, n - 2]` and `r ≡ 2 (mod 4)` on `[2, n - 2]`. -/
theorem lemn314 {n : ℕ} (hn : 5 < n) (ho : Odd n) (hm : n % 3 = 0) :
    (let l1 := stepAscDiagList 4 n (((2 * n - 6) / 3 - 4) / 4 + 1);
      ((l1.map mixedNegEnergy).IsChain (· > ·) ∧
        l1.head? = some (4, n - 4) ∧ l1.getLast? = some ((2 * n - 6) / 3, (n + 6) / 3)) ∧
      ∀ r, 2 ≤ r → r % 4 = 0 → 3 * r ≤ 2 * n → (r, n - r) ∈ l1) ∧
    ((n - 3) % 4 = 2 →
      let lo := (2 * n + 6) / 3;
      let l1b := if lo ≤ n - 5 then stepDescDiagList (n - 5) n ((n - 5 - lo) / 4 + 1) else [];
      ((l1b.map mixedNegEnergy).IsChain (· > ·) ∧
        (lo ≤ n - 5 → l1b.head? = some (n - 5, 5) ∧
          l1b.getLast? = some (lo, (n - 6) / 3))) ∧
      ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1b) ∧
    ((n - 3) % 4 = 0 →
      let lo := (2 * n + 6) / 3;
      let l1c := stepDescDiagList (n - 3) n ((n - 3 - lo) / 4 + 1);
      ((l1c.map mixedNegEnergy).IsChain (· > ·) ∧
        l1c.head? = some (n - 3, 3) ∧ l1c.getLast? = some (lo, (n - 6) / 3)) ∧
      ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1c) ∧
    ((n - 3) % 4 = 2 →
      let l2a := stepDescDiagList (n - 3) n ((n - 3 - 2) / 4 + 1);
      ((l2a.map mixedNegEnergy).IsChain (· > ·) ∧
        l2a.head? = some (n - 3, 3) ∧ l2a.getLast? = some (2, n - 2)) ∧
      ∀ r, r % 4 = 2 → 2 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2a) ∧
    ((n - 3) % 4 = 0 →
      let l2b := stepDescDiagList (n - 5) n ((n - 5 - 2) / 4 + 1);
      ((l2b.map mixedNegEnergy).IsChain (· > ·) ∧
        l2b.head? = some (n - 5, 5) ∧ l2b.getLast? = some (2, n - 2)) ∧
      ∀ r, r % 4 = 2 → 2 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2b) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have h := lemn_neg_pack (n := n) (hi := (2 * n - 6) / 3) (qhi := (n + 6) / 3)
    (lo := (2 * n + 6) / 3) (qlo := (n - 6) / 3) hn ho (by omega) (by omega) (by omega)
    (by omega) (fun r _ hm0 hu ↦ by omega) (by omega) (by omega) (by omega) (by omega)
    (fun r hr0 hrl _ ↦ by omega)
  refine ⟨h.1, h.2.1, fun hn0 ↦ ?_, h.2.2.2.1, h.2.2.2.2⟩
  have hle : (2 * n + 6) / 3 ≤ n - 3 := by omega
  have h' := h.2.2.1 hn0; simp only [hle, ↓reduceIte] at h'
  exact ⟨⟨h'.1.1, h'.1.2 trivial⟩, h'.2⟩

/-- Negative-cycle diagonal mixed-pair ordering when `5 < n`, `Odd n`, and `n ≡ 1 (mod 3)`
(guarding endpoint projections when `[(2n + 10)/3, hi]` is empty). -/
theorem lemn315 {n : ℕ} (hn : 5 < n) (ho : Odd n) (hm : n % 3 = 1) :
    (let l1 := stepAscDiagList 4 n (((2 * n - 2) / 3 - 4) / 4 + 1);
      ((l1.map mixedNegEnergy).IsChain (· > ·) ∧
        l1.head? = some (4, n - 4) ∧ l1.getLast? = some ((2 * n - 2) / 3, (n + 2) / 3)) ∧
      ∀ r, 2 ≤ r → r % 4 = 0 → 3 * r ≤ 2 * n → (r, n - r) ∈ l1) ∧
    ((n - 3) % 4 = 2 →
      let lo := (2 * n + 10) / 3;
      let l1b := if lo ≤ n - 5 then stepDescDiagList (n - 5) n ((n - 5 - lo) / 4 + 1) else [];
      ((l1b.map mixedNegEnergy).IsChain (· > ·) ∧
        (lo ≤ n - 5 → l1b.head? = some (n - 5, 5) ∧
          l1b.getLast? = some (lo, (n - 10) / 3))) ∧
      ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1b) ∧
    ((n - 3) % 4 = 0 →
      let lo := (2 * n + 10) / 3;
      let l1c := if lo ≤ n - 3 then stepDescDiagList (n - 3) n ((n - 3 - lo) / 4 + 1) else [];
      ((l1c.map mixedNegEnergy).IsChain (· > ·) ∧
        (lo ≤ n - 3 → l1c.head? = some (n - 3, 3) ∧
          l1c.getLast? = some (lo, (n - 10) / 3))) ∧
      ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1c) ∧
    ((n - 3) % 4 = 2 →
      let l2a := stepDescDiagList (n - 3) n ((n - 3 - 2) / 4 + 1);
      ((l2a.map mixedNegEnergy).IsChain (· > ·) ∧
        l2a.head? = some (n - 3, 3) ∧ l2a.getLast? = some (2, n - 2)) ∧
      ∀ r, r % 4 = 2 → 2 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2a) ∧
    ((n - 3) % 4 = 0 →
      let l2b := stepDescDiagList (n - 5) n ((n - 5 - 2) / 4 + 1);
      ((l2b.map mixedNegEnergy).IsChain (· > ·) ∧
        l2b.head? = some (n - 5, 5) ∧ l2b.getLast? = some (2, n - 2)) ∧
      ∀ r, r % 4 = 2 → 2 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2b) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  exact lemn_neg_pack (n := n) (hi := (2 * n - 2) / 3) (qhi := (n + 2) / 3)
    (lo := (2 * n + 10) / 3) (qlo := (n - 10) / 3) hn ho (by omega) (by omega) (by omega)
    (by omega) (fun r _ hm0 hu ↦ by omega) (by omega) (by omega) (by omega) (by omega)
    (fun r hr0 hrl _ ↦ by omega)

/-- Negative-cycle diagonal mixed-pair ordering when `5 < n`, `Odd n`, and `n ≡ 2 (mod 3)`, across
`r ≡ 0 (mod 4)` on `[2, 2n/3]` and `[2n/3, n - 2]` and `r ≡ 2 (mod 4)` on `[2, n - 2]`. -/
theorem lemn316 {n : ℕ} (hn : 5 < n) (ho : Odd n) (hm : n % 3 = 2) :
    (let l1 := stepAscDiagList 4 n (((2 * n - 10) / 3 - 4) / 4 + 1);
      ((l1.map mixedNegEnergy).IsChain (· > ·) ∧
        l1.head? = some (4, n - 4) ∧ l1.getLast? = some ((2 * n - 10) / 3, (n + 10) / 3)) ∧
      ∀ r, 2 ≤ r → r % 4 = 0 → 3 * r ≤ 2 * n → (r, n - r) ∈ l1) ∧
    ((n - 3) % 4 = 2 →
      let lo := (2 * n + 2) / 3;
      let l1b := stepDescDiagList (n - 5) n ((n - 5 - lo) / 4 + 1);
      ((l1b.map mixedNegEnergy).IsChain (· > ·) ∧
        l1b.head? = some (n - 5, 5) ∧ l1b.getLast? = some (lo, (n - 2) / 3)) ∧
      ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1b) ∧
    ((n - 3) % 4 = 0 →
      let lo := (2 * n + 2) / 3;
      let l1c := stepDescDiagList (n - 3) n ((n - 3 - lo) / 4 + 1);
      ((l1c.map mixedNegEnergy).IsChain (· > ·) ∧
        l1c.head? = some (n - 3, 3) ∧ l1c.getLast? = some (lo, (n - 2) / 3)) ∧
      ∀ r, r % 4 = 0 → 2 * n ≤ 3 * r → r ≤ n - 2 → (r, n - r) ∈ l1c) ∧
    ((n - 3) % 4 = 2 →
      let l2a := stepDescDiagList (n - 3) n ((n - 3 - 2) / 4 + 1);
      ((l2a.map mixedNegEnergy).IsChain (· > ·) ∧
        l2a.head? = some (n - 3, 3) ∧ l2a.getLast? = some (2, n - 2)) ∧
      ∀ r, r % 4 = 2 → 2 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2a) ∧
    ((n - 3) % 4 = 0 →
      let l2b := stepDescDiagList (n - 5) n ((n - 5 - 2) / 4 + 1);
      ((l2b.map mixedNegEnergy).IsChain (· > ·) ∧
        l2b.head? = some (n - 5, 5) ∧ l2b.getLast? = some (2, n - 2)) ∧
      ∀ r, r % 4 = 2 → 2 ≤ r → r ≤ n - 2 → (r, n - r) ∈ l2b) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have h := lemn_neg_pack (n := n) (hi := (2 * n - 10) / 3) (qhi := (n + 10) / 3)
    (lo := (2 * n + 2) / 3) (qlo := (n - 2) / 3) hn ho (by omega) (by omega) (by omega)
    (by omega) (fun r _ hm0 hu ↦ by omega) (by omega) (by omega) (by omega) (by omega)
    (fun r hr0 hrl _ ↦ by omega)
  refine ⟨h.1, fun hn2 ↦ ?_, fun hn0 ↦ ?_, h.2.2.2.1, h.2.2.2.2⟩
  · have h1 : (2 * n + 2) / 3 ≤ n - 5 := by omega
    have h' := h.2.1 hn2; simp only [h1, ↓reduceIte] at h'
    exact ⟨⟨h'.1.1, h'.1.2 trivial⟩, h'.2⟩
  · have h2 : (2 * n + 2) / 3 ≤ n - 3 := by omega
    have h' := h.2.2.1 hn0; simp only [h2, ↓reduceIte] at h'
    exact ⟨⟨h'.1.1, h'.1.2 trivial⟩, h'.2⟩

end Lemmas321To326

end Papers.arxiv_2004_04032
