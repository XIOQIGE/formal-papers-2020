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

public import Papers.arxiv_2004_04032.MixedCycleLemmas

/-!
# Theorem 3.28: Complete Energy Ordering for Mixed Even-Odd Cycle Pairs

This module formalizes Theorem 3.28 of Hafeez and Farooq (`arXiv:2004.04032v1`), providing the
complete strictly/weakly descending energy chains across all 30 branches indexed by
`n mod 3 ∈ {0, 1, 2}`, cycle signs (both positive vs. both negative / mixed odd sign),
`r mod 4 ∈ {0, 2}`, interval `[2, 2n/3]` vs. `[2n/3, n - 2]`, and `(n - 3) mod 4 ∈ {0, 2}`,
together with explicit named-endpoint characterizations and the arithmetic counterexample for
Theorem 3.28 `(3)(i)(a)`.

## Main declarations

* **Complete ordering (all 30 branches)**: `mixed_complete_ordering`.
* **Explicit named-endpoint statements**: `mixed_complete_ordering_explicit_mod0`,
  `mixed_complete_ordering_explicit_mod1`, `mixed_complete_ordering_explicit_mod2`.
* **Arithmetic discrepancy witness**: `mixed_mod3_eq_two_arith_counterexample`.

## Source correspondence

* `main.tex` (Section 3.3, lines 1058–1258, `arXiv:2004.04032v1`):
  - Theorem 3.28 (`(1)`, `(2)`, `(3)`): `mixed_complete_ordering`,
    `mixed_complete_ordering_explicit_mod0`, `mixed_complete_ordering_explicit_mod1`,
    `mixed_complete_ordering_explicit_mod2`.

## Formalization notes

* **Theorem 3.28 `(1)(ii)(b)`, `(2)(ii)(b)`, `(3)(ii)(b)`**: starts at `[n - 3, 5]` (`n + 2 > n`);
  repaired to `(n - 3, 3)` (`lemn311_ii_b_vertex_sum_gt`).
* **Theorem 3.28 `(1)(ii)(a),(b)`, `(2)(ii)(a),(b)`, `(3)(ii)(a),(b)`**: ends with
  `E[4, 3] > E[2, 3]` whereas `E[4, 3] = E[2, 3] = 4` (`mixed_pos_four_three_eq_two_three`), so
  the chains are strictly decreasing through `(4, 3)` and non-increasing after appending `(2, 3)`.
* **Theorem 3.28 `(3)(i)(a)`**: prints `(2n - 26)/3` on the second line instead of `(2n - 28)/3`
  (`mixed_mod3_eq_two_arith_counterexample`).
* **Theorem 3.28 `(1)(i)(d),(e)`**: prints an extra `> E(D_n^s[\boldsymbol{2}, \boldsymbol{2}])`
  which has two even cycles; mixed-cycle chains terminate at `(2, 3)` while
  `mixed_neg_two_three_gt_neg_two_two` separately confirms `E[\boldsymbol{2}, 3] > E[\boldsymbol{2},
  \boldsymbol{2}]`.
-/

@[expose] public section

namespace Papers.arxiv_2004_04032

section Theorem328

private lemma mixed_thm_pack {n phi plo nhi nlo : ℕ} (hn : 5 < n) (ho : Odd n)
    (hphi_mod : phi % 4 = 2) (hphi2 : 2 ≤ phi) (hphi_bound : 3 * phi ≤ 2 * n)
    (hplo_mod : plo % 4 = 2) (hplo_bound : 2 * n ≤ 3 * plo)
    (hnhi_mod : nhi % 4 = 0) (hnhi4 : 4 ≤ nhi) (hnhi_bound : 3 * nhi ≤ 2 * n)
    (hnlo_mod : nlo % 4 = 0) (hnlo4 : 4 ≤ nlo) (hnlo_bound : 2 * n ≤ 3 * nlo) :
    ((mixedPosChainAscLR 2 phi n).map mixedPosEnergy).IsChain (· > ·) ∧
      (mixedPosChainAscLR 2 phi n).head? = some (2, n - 2) ∧
      (mixedPosChainAscLR 2 phi n).getLast? = some (2, 3) ∧
    ((n - 3) % 4 = 2 →
      ((mixedPosChainDescRL plo (n - 3) n).map mixedPosEnergy).IsChain (· > ·) ∧
        (plo ≤ n - 3 → (mixedPosChainDescRL plo (n - 3) n).head? = some (n - 3, 3) ∧
          (mixedPosChainDescRL plo (n - 3) n).getLast? = some (2, 3))) ∧
    ((n - 3) % 4 = 0 →
      ((mixedPosChainDescLR plo (n - 5) n).map mixedPosEnergy).IsChain (· > ·) ∧
        (plo ≤ n - 5 → (mixedPosChainDescLR plo (n - 5) n).head? = some (n - 5, 5) ∧
          (mixedPosChainDescLR plo (n - 5) n).getLast? = some (2, 3))) ∧
    ((n - 3) % 4 = 2 →
      ((mixedNegChainMod2 (n - 3) n).map mixedNegEnergy).IsChain (· > ·) ∧
        (mixedNegChainMod2 (n - 3) n).head? = some (n - 3, 3) ∧
        (mixedNegChainMod2 (n - 3) n).getLast? = some (2, 3)) ∧
    ((n - 3) % 4 = 0 →
      ((mixedNegChainMod2 (n - 5) n).map mixedNegEnergy).IsChain (· > ·) ∧
        (mixedNegChainMod2 (n - 5) n).head? = some (n - 5, 5) ∧
        (mixedNegChainMod2 (n - 5) n).getLast? = some (2, 3)) ∧
    ((n - 3) % 4 = 2 →
      ((mixedPosChainMod0 (n - 5) n).map mixedPosEnergy).IsChain (· > ·) ∧
        ((mixedPosChainMod0 (n - 5) n ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧
        (mixedPosChainMod0 (n - 5) n).head? = some (n - 5, 5) ∧
        (mixedPosChainMod0 (n - 5) n).getLast? = some (4, 3)) ∧
    ((n - 3) % 4 = 0 →
      ((mixedPosChainMod0 (n - 3) n).map mixedPosEnergy).IsChain (· > ·) ∧
        ((mixedPosChainMod0 (n - 3) n ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧
        (mixedPosChainMod0 (n - 3) n).head? = some (n - 3, 3) ∧
        (mixedPosChainMod0 (n - 3) n).getLast? = some (4, 3)) ∧
    ((mixedNegChainAscLR 4 nhi n).map mixedNegEnergy).IsChain (· > ·) ∧
      (mixedNegChainAscLR 4 nhi n).head? = some (4, n - 4) ∧
      (mixedNegChainAscLR 4 nhi n).getLast? = some (2, 3) ∧
    ((n - 3) % 4 = 2 →
      ((mixedNegChainDescLR nlo (n - 5) n).map mixedNegEnergy).IsChain (· > ·) ∧
        (nlo ≤ n - 5 → (mixedNegChainDescLR nlo (n - 5) n).head? = some (n - 5, 5) ∧
          (mixedNegChainDescLR nlo (n - 5) n).getLast? = some (2, 3))) ∧
    ((n - 3) % 4 = 0 →
      ((mixedNegChainDescRL nlo (n - 3) n).map mixedNegEnergy).IsChain (· > ·) ∧
        (nlo ≤ n - 3 → (mixedNegChainDescRL nlo (n - 3) n).head? = some (n - 3, 3) ∧
          (mixedNegChainDescRL nlo (n - 3) n).getLast? = some (2, 3))) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have hn35 : n - (n - 3) = 3 ∧ n - (n - 5) = 5 := ⟨by omega, by omega⟩
  have hp1 := mixedPosChainAscLR_prop (lo := 2) (hi := phi) hn ho (by decide) (by decide)
    hphi2 (by omega) hphi_bound
  have hn1 := mixedNegChainAscLR_prop (lo := 4) (hi := nhi) hn ho (by decide) (by decide)
    hnhi4 (by omega) hnhi_bound
  refine ⟨hp1.1, hp1.2.1, hp1.2.2,
    fun hn2 ↦ ?_, fun hn0 ↦ ?_, fun hn2 ↦ ?_, fun hn0 ↦ ?_,
    fun hn2 ↦ ?_, fun hn0 ↦ ?_, hn1.1, hn1.2.1, hn1.2.2, fun hn2 ↦ ?_, fun hn0 ↦ ?_⟩
  · simpa only [hn35.1] using
      mixedPosChainDescRL_prop hn ho hn2 (by omega) (by omega) hplo_bound
  · have hm : (n - 5) % 4 = 2 := by omega
    simpa only [hn35.2] using
      mixedPosChainDescLR_prop hn ho hm (by omega) (by omega) hplo_bound
  · simpa only [hn35.1] using mixedNegChainMod2_prop hn ho hn2 (by omega)
  · have hm : (n - 5) % 4 = 2 := by omega
    simpa only [hn35.2] using mixedNegChainMod2_prop hn ho hm (by omega)
  · have hm : (n - 5) % 4 = 0 := by omega
    simpa only [hn35.2] using mixedPosChainMod0_prop hn ho hm (by omega) (by omega)
  · simpa only [hn35.1] using mixedPosChainMod0_prop hn ho hn0 (by omega) (by omega)
  · have hm : (n - 5) % 4 = 0 := by omega
    simpa only [hn35.2] using
      mixedNegChainDescLR_prop hn ho hm (by omega) (by omega) hnlo4 hnlo_bound
  · simpa only [hn35.1] using
      mixedNegChainDescRL_prop hn ho hn0 (by omega) (by omega) hnlo4 hnlo_bound

/-- Arithmetic witness showing that when `14 ≤ n` and `n ≡ 2 (mod 3)`, `(2n - 26) % 3 = 2`, whereas
the step-4 decrement from `(2n - 16) / 3` is `(2n - 28) / 3`. -/
theorem mixed_mod3_eq_two_arith_counterexample {n : ℕ} (hn : 14 ≤ n) (hm : n % 3 = 2) :
    (2 * n - 26) % 3 = 2 ∧ (2 * n - 16) / 3 - 4 = (2 * n - 28) / 3 := by omega

/-- Complete mixed-cycle energy ordering: for every odd `5 < n`, covers all 30 branches across
`n mod 3 ∈ {0, 1, 2}`, positive vs. negative cycle signs, `r mod 4 ∈ {0, 2}`, `[2, 2n/3]` vs.
`[2n/3, n - 2]`, and `(n - 3) mod 4 ∈ {0, 2}`. -/
theorem mixed_complete_ordering {n : ℕ} (hn : 5 < n) (ho : Odd n) :
    (n % 3 = 0 →
      let p1a := mixedPosChainAscLR 2 (2 * n / 3) n
      let p1b := mixedPosChainDescRL (2 * n / 3) (n - 3) n
      let p1c := mixedPosChainDescLR (2 * n / 3) (n - 5) n
      let n1d := mixedNegChainMod2 (n - 3) n
      let n1e := mixedNegChainMod2 (n - 5) n
      let p2a := mixedPosChainMod0 (n - 5) n
      let p2b := mixedPosChainMod0 (n - 3) n
      let n2c := mixedNegChainAscLR 4 ((2 * n - 6) / 3) n
      let n2d := mixedNegChainDescLR ((2 * n + 6) / 3) (n - 5) n
      let n2e := mixedNegChainDescRL ((2 * n + 6) / 3) (n - 3) n
      ((p1a.map mixedPosEnergy).IsChain (· > ·) ∧
        p1a.head? = some (2, n - 2) ∧ p1a.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 2 → (p1b.map mixedPosEnergy).IsChain (· > ·) ∧
        p1b.head? = some (n - 3, 3) ∧ p1b.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 0 → (p1c.map mixedPosEnergy).IsChain (· > ·) ∧
        p1c.head? = some (n - 5, 5) ∧ p1c.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 2 → (n1d.map mixedNegEnergy).IsChain (· > ·) ∧
        n1d.head? = some (n - 3, 3) ∧ n1d.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 0 → (n1e.map mixedNegEnergy).IsChain (· > ·) ∧
        n1e.head? = some (n - 5, 5) ∧ n1e.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 2 → (p2a.map mixedPosEnergy).IsChain (· > ·) ∧
        ((p2a ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧
        p2a.head? = some (n - 5, 5) ∧ p2a.getLast? = some (4, 3)) ∧
      ((n - 3) % 4 = 0 → (p2b.map mixedPosEnergy).IsChain (· > ·) ∧
        ((p2b ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧
        p2b.head? = some (n - 3, 3) ∧ p2b.getLast? = some (4, 3)) ∧
      ((n2c.map mixedNegEnergy).IsChain (· > ·) ∧
        n2c.head? = some (4, n - 4) ∧ n2c.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 2 → (n2d.map mixedNegEnergy).IsChain (· > ·) ∧
        ((2 * n + 6) / 3 ≤ n - 5 → n2d.head? = some (n - 5, 5) ∧ n2d.getLast? = some (2, 3))) ∧
      ((n - 3) % 4 = 0 → (n2e.map mixedNegEnergy).IsChain (· > ·) ∧
        n2e.head? = some (n - 3, 3) ∧ n2e.getLast? = some (2, 3))) ∧
    (n % 3 = 1 →
      let p1a := mixedPosChainAscLR 2 ((2 * n - 8) / 3) n
      let p1b := mixedPosChainDescLR ((2 * n + 4) / 3) (n - 3) n
      let p1c := mixedPosChainDescRL ((2 * n + 4) / 3) (n - 5) n
      let n1d := mixedNegChainMod2 (n - 3) n
      let n1e := mixedNegChainMod2 (n - 5) n
      let p2a := mixedPosChainMod0 (n - 5) n
      let p2b := mixedPosChainMod0 (n - 3) n
      let n2c := mixedNegChainAscLR 4 ((2 * n - 2) / 3) n
      let n2d := mixedNegChainDescLR ((2 * n + 10) / 3) (n - 5) n
      let n2e := mixedNegChainDescRL ((2 * n + 10) / 3) (n - 3) n
      ((p1a.map mixedPosEnergy).IsChain (· > ·) ∧
        p1a.head? = some (2, n - 2) ∧ p1a.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 2 → (p1b.map mixedPosEnergy).IsChain (· > ·) ∧
        ((2 * n + 4) / 3 ≤ n - 3 → p1b.head? = some (n - 3, 3) ∧ p1b.getLast? = some (2, 3))) ∧
      ((n - 3) % 4 = 0 → (p1c.map mixedPosEnergy).IsChain (· > ·) ∧
        ((2 * n + 4) / 3 ≤ n - 5 → p1c.head? = some (n - 5, 5) ∧ p1c.getLast? = some (2, 3))) ∧
      ((n - 3) % 4 = 2 → (n1d.map mixedNegEnergy).IsChain (· > ·) ∧
        n1d.head? = some (n - 3, 3) ∧ n1d.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 0 → (n1e.map mixedNegEnergy).IsChain (· > ·) ∧
        n1e.head? = some (n - 5, 5) ∧ n1e.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 2 → (p2a.map mixedPosEnergy).IsChain (· > ·) ∧
        ((p2a ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧
        p2a.head? = some (n - 5, 5) ∧ p2a.getLast? = some (4, 3)) ∧
      ((n - 3) % 4 = 0 → (p2b.map mixedPosEnergy).IsChain (· > ·) ∧
        ((p2b ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧
        p2b.head? = some (n - 3, 3) ∧ p2b.getLast? = some (4, 3)) ∧
      ((n2c.map mixedNegEnergy).IsChain (· > ·) ∧
        n2c.head? = some (4, n - 4) ∧ n2c.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 2 → (n2d.map mixedNegEnergy).IsChain (· > ·) ∧
        ((2 * n + 10) / 3 ≤ n - 5 → n2d.head? = some (n - 5, 5) ∧ n2d.getLast? = some (2, 3))) ∧
      ((n - 3) % 4 = 0 → (n2e.map mixedNegEnergy).IsChain (· > ·) ∧
        ((2 * n + 10) / 3 ≤ n - 3 → n2e.head? = some (n - 3, 3) ∧ n2e.getLast? = some (2, 3)))) ∧
    (n % 3 = 2 →
      let p1a := mixedPosChainAscLR 2 ((2 * n - 4) / 3) n
      let p1b := mixedPosChainDescLR ((2 * n + 8) / 3) (n - 3) n
      let p1c := mixedPosChainDescRL ((2 * n + 8) / 3) (n - 5) n
      let n1d := mixedNegChainMod2 (n - 3) n
      let n1e := mixedNegChainMod2 (n - 5) n
      let p2a := mixedPosChainMod0 (n - 5) n
      let p2b := mixedPosChainMod0 (n - 3) n
      let n2c := mixedNegChainAscLR 4 ((2 * n - 10) / 3) n
      let n2d := mixedNegChainDescLR ((2 * n + 2) / 3) (n - 5) n
      let n2e := mixedNegChainDescRL ((2 * n + 2) / 3) (n - 3) n
      ((p1a.map mixedPosEnergy).IsChain (· > ·) ∧
        p1a.head? = some (2, n - 2) ∧ p1a.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 2 → (p1b.map mixedPosEnergy).IsChain (· > ·) ∧
        ((2 * n + 8) / 3 ≤ n - 3 → p1b.head? = some (n - 3, 3) ∧ p1b.getLast? = some (2, 3))) ∧
      ((n - 3) % 4 = 0 → (p1c.map mixedPosEnergy).IsChain (· > ·) ∧
        ((2 * n + 8) / 3 ≤ n - 5 → p1c.head? = some (n - 5, 5) ∧ p1c.getLast? = some (2, 3))) ∧
      ((n - 3) % 4 = 2 → (n1d.map mixedNegEnergy).IsChain (· > ·) ∧
        n1d.head? = some (n - 3, 3) ∧ n1d.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 0 → (n1e.map mixedNegEnergy).IsChain (· > ·) ∧
        n1e.head? = some (n - 5, 5) ∧ n1e.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 2 → (p2a.map mixedPosEnergy).IsChain (· > ·) ∧
        ((p2a ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧
        p2a.head? = some (n - 5, 5) ∧ p2a.getLast? = some (4, 3)) ∧
      ((n - 3) % 4 = 0 → (p2b.map mixedPosEnergy).IsChain (· > ·) ∧
        ((p2b ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧
        p2b.head? = some (n - 3, 3) ∧ p2b.getLast? = some (4, 3)) ∧
      ((n2c.map mixedNegEnergy).IsChain (· > ·) ∧
        n2c.head? = some (4, n - 4) ∧ n2c.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 2 → (n2d.map mixedNegEnergy).IsChain (· > ·) ∧
        n2d.head? = some (n - 5, 5) ∧ n2d.getLast? = some (2, 3)) ∧
      ((n - 3) % 4 = 0 → (n2e.map mixedNegEnergy).IsChain (· > ·) ∧
        n2e.head? = some (n - 3, 3) ∧ n2e.getLast? = some (2, 3))) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have hn35 : n - (n - 3) = 3 ∧ n - (n - 5) = 5 := ⟨by omega, by omega⟩
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have h := mixed_thm_pack (phi := 2 * n / 3) (plo := 2 * n / 3)
      (nhi := (2 * n - 6) / 3) (nlo := (2 * n + 6) / 3)
      hn ho (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    refine ⟨⟨h1, h2, h3⟩, fun hn2 ↦ ?_, fun hn0 ↦ ?_, h6, h7, h8, h9, ⟨h10, h11, h12⟩, h13,
      fun hn0 ↦ ?_⟩
    · have ha := h4 hn2; exact ⟨ha.1, ha.2 (by omega)⟩
    · have ha := h5 hn0; exact ⟨ha.1, ha.2 (by omega)⟩
    · have ha := h14 hn0; exact ⟨ha.1, ha.2 (by omega)⟩
  · have h := mixed_thm_pack (phi := (2 * n - 8) / 3) (plo := (2 * n + 4) / 3)
      (nhi := (2 * n - 2) / 3) (nlo := (2 * n + 10) / 3)
      hn ho (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    refine ⟨⟨h1, h2, h3⟩, ?_, ?_, h6, h7, h8, h9, ⟨h10, h11, h12⟩, h13, h14⟩
    · intro hn2
      simpa only [hn35.1] using mixedPosChainDescLR_prop (lo := (2 * n + 4) / 3) (hi := n - 3)
        (n := n) hn ho hn2 (by omega) (by omega) (by omega)
    · intro hn0
      simpa only [hn35.2] using mixedPosChainDescRL_prop (lo := (2 * n + 4) / 3) (hi := n - 5)
        (n := n) hn ho (by omega) (by omega) (by omega) (by omega)
  · have h := mixed_thm_pack (phi := (2 * n - 4) / 3) (plo := (2 * n + 8) / 3)
      (nhi := (2 * n - 10) / 3) (nlo := (2 * n + 2) / 3)
      hn ho (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    refine ⟨⟨h1, h2, h3⟩, ?_, ?_, h6, h7, h8, h9, ⟨h10, h11, h12⟩, fun hn2 ↦ ?_, fun hn0 ↦ ?_⟩
    · intro hn2
      simpa only [hn35.1] using mixedPosChainDescLR_prop (lo := (2 * n + 8) / 3) (hi := n - 3)
        (n := n) hn ho hn2 (by omega) (by omega) (by omega)
    · intro hn0
      simpa only [hn35.2] using mixedPosChainDescRL_prop (lo := (2 * n + 8) / 3) (hi := n - 5)
        (n := n) hn ho (by omega) (by omega) (by omega) (by omega)
    · have ha := h13 hn2; exact ⟨ha.1, ha.2 (by omega)⟩
    · have ha := h14 hn0; exact ⟨ha.1, ha.2 (by omega)⟩

private lemma mem_mixedPosTailLR {p q a b : ℕ} (hp_mod : p % 4 = 2) (hq_odd : Odd q) :
    ((p = 6 ∧ a = 2 ∧ b = q) ∨
      (6 ≤ p ∧ a % 4 = 2 ∧ 2 ≤ a ∧ a ≤ p - 4 ∧ b = q) ∨
      (a = 2 ∧ Odd b ∧ 3 ≤ b ∧ b ≤ q - 2)) →
    (a, b) ∈ mixedPosTailLR p q := by
  intro h; rw [mixedPosTailLR_def, List.mem_append]
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨hp6, ha_mod, ha2, ha_hi, rfl⟩ | ⟨rfl, hb_odd, hb3, hb_hi⟩
  · left
    simpa using mem_stepDownFstList_of_mod (hi := 2) (lo := 2) (q := b) (x := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · left
    have hlo : 2 ≤ p - 4 := by omega
    have hcount : (p - 2) / 4 = (p - 4 - 2) / 4 + 1 := by omega
    rw [hcount]
    exact mem_stepDownFstList_of_mod hlo (by omega) ha2 ha_hi (by omega)
  · right
    obtain ⟨t, rfl⟩ := hq_odd; obtain ⟨s, rfl⟩ := hb_odd
    have hlo : 3 ≤ 2 * t + 1 - 2 := by omega
    have hcount : (2 * t + 1 - 3) / 2 = (2 * t + 1 - 2 - 3) / 2 + 1 := by omega
    rw [hcount]
    exact mem_stepDownSndList_of_mod hlo (by omega) hb3 hb_hi (by omega)

private lemma mem_mixedPosTailRL {p q a b : ℕ} (hp_mod : p % 4 = 2) (hq_odd : Odd q) :
    ((Odd b ∧ 3 ≤ b ∧ b ≤ q - 2 ∧ a = p) ∨
      (6 ≤ p ∧ a % 4 = 2 ∧ 2 ≤ a ∧ a ≤ p - 4 ∧ b = 3)) →
    (a, b) ∈ mixedPosTailRL p q := by
  intro h; rw [mixedPosTailRL_def, List.mem_append]
  rcases h with ⟨hb_odd, hb3, hb_hi, rfl⟩ | ⟨hp6, ha_mod, ha2, ha_hi, rfl⟩
  · left
    obtain ⟨t, rfl⟩ := hq_odd; obtain ⟨s, rfl⟩ := hb_odd
    have hlo : 3 ≤ 2 * t + 1 - 2 := by omega
    have hcount : (2 * t + 1 - 3) / 2 = (2 * t + 1 - 2 - 3) / 2 + 1 := by omega
    rw [hcount]
    exact mem_stepDownSndList_of_mod hlo (by omega) hb3 hb_hi (by omega)
  · right
    have hlo : 2 ≤ p - 4 := by omega
    have hcount : (p - 2) / 4 = (p - 4 - 2) / 4 + 1 := by omega
    rw [hcount]
    exact mem_stepDownFstList_of_mod hlo (by omega) ha2 ha_hi (by omega)

private lemma mem_mixedNegTailLR {p q a b : ℕ} (hp_mod : p % 4 = 0) (hq_odd : Odd q) :
    ((8 ≤ p ∧ a % 4 = 0 ∧ 4 ≤ a ∧ a ≤ p - 4 ∧ b = q) ∨
      (a = 4 ∧ Odd b ∧ 3 ≤ b ∧ b ≤ q - 2) ∨
      (a = 2 ∧ b = 3)) →
    (a, b) ∈ mixedNegTailLR p q := by
  intro h; rw [mixedNegTailLR_def, List.mem_append, List.mem_append]
  rcases h with ⟨hp8, ha_mod, ha4, ha_hi, rfl⟩ | ⟨rfl, hb_odd, hb3, hb_hi⟩ | ⟨rfl, rfl⟩
  · left; left
    have hlo : 4 ≤ p - 4 := by omega
    have hcount : (p - 4) / 4 = (p - 4 - 4) / 4 + 1 := by omega
    rw [hcount]
    exact mem_stepDownFstList_of_mod hlo (by omega) ha4 ha_hi (by omega)
  · left; right
    obtain ⟨t, rfl⟩ := hq_odd; obtain ⟨s, rfl⟩ := hb_odd
    have hlo : 3 ≤ 2 * t + 1 - 2 := by omega
    have hcount : (2 * t + 1 - 3) / 2 = (2 * t + 1 - 2 - 3) / 2 + 1 := by omega
    rw [hcount]
    exact mem_stepDownSndList_of_mod hlo (by omega) hb3 hb_hi (by omega)
  · right; simp

private lemma mem_mixedNegTailRL {p q a b : ℕ} (hp_mod : p % 4 = 0) (hq_odd : Odd q) :
    ((Odd b ∧ 3 ≤ b ∧ b ≤ q - 2 ∧ a = p) ∨
      (8 ≤ p ∧ a % 4 = 0 ∧ 4 ≤ a ∧ a ≤ p - 4 ∧ b = 3) ∨
      (a = 2 ∧ b = 3)) →
    (a, b) ∈ mixedNegTailRL p q := by
  intro h; rw [mixedNegTailRL_def, List.mem_append, List.mem_append]
  rcases h with ⟨hb_odd, hb3, hb_hi, rfl⟩ | ⟨hp8, ha_mod, ha4, ha_hi, rfl⟩ | ⟨rfl, rfl⟩
  · left; left
    obtain ⟨t, rfl⟩ := hq_odd; obtain ⟨s, rfl⟩ := hb_odd
    have hlo : 3 ≤ 2 * t + 1 - 2 := by omega
    have hcount : (2 * t + 1 - 3) / 2 = (2 * t + 1 - 2 - 3) / 2 + 1 := by omega
    rw [hcount]
    exact mem_stepDownSndList_of_mod hlo (by omega) hb3 hb_hi (by omega)
  · left; right
    have hlo : 4 ≤ p - 4 := by omega
    have hcount : (p - 4) / 4 = (p - 4 - 4) / 4 + 1 := by omega
    rw [hcount]
    exact mem_stepDownFstList_of_mod hlo (by omega) ha4 ha_hi (by omega)
  · right; simp

private lemma mem_mixedPosChainMod0 {hi n a b : ℕ} (ho : Odd n) (hhi : 4 ≤ hi)
    (hhi_mod : hi % 4 = 0) :
    ((4 ≤ a ∧ a ≤ hi ∧ a % 4 = 0 ∧ b = n - a) ∨
      (a = 4 ∧ Odd b ∧ 3 ≤ b ∧ b ≤ n - 6)) →
    (a, b) ∈ mixedPosChainMod0 hi n := by
  intro h; rw [mixedPosChainMod0_def, List.mem_append]
  rcases h with ⟨ha4, ha_hi, ha_mod, rfl⟩ | ⟨rfl, hb_odd, hb3, hb_hi⟩
  · left; exact mem_stepDescDiagList_of_mod hhi (by omega) ha4 ha_hi (by omega)
  · right
    obtain ⟨m, rfl⟩ := ho; obtain ⟨s, rfl⟩ := hb_odd
    have hno : 2 * m + 1 - 6 ≥ 3 := by omega
    have hcount : (2 * m + 1 - 7) / 2 = (2 * m + 1 - 6 - 3) / 2 + 1 := by omega
    rw [hcount]
    exact mem_stepDownSndList_of_mod hno (by omega) hb3 hb_hi (by omega)

private lemma mem_mixedNegChainMod2 {hi n a b : ℕ} (ho : Odd n) (hhi : 2 ≤ hi)
    (hhi_mod : hi % 4 = 2) :
    ((2 ≤ a ∧ a ≤ hi ∧ a % 4 = 2 ∧ b = n - a) ∨
      (a = 2 ∧ Odd b ∧ 3 ≤ b ∧ b ≤ n - 4)) →
    (a, b) ∈ mixedNegChainMod2 hi n := by
  intro h; rw [mixedNegChainMod2_def, mixedNegTailR_def, List.mem_append]
  rcases h with ⟨ha2, ha_hi, ha_mod, rfl⟩ | ⟨rfl, hb_odd, hb3, hb_hi⟩
  · left; exact mem_stepDescDiagList_of_mod hhi (by omega) ha2 ha_hi (by omega)
  · right
    obtain ⟨m, rfl⟩ := ho; obtain ⟨s, rfl⟩ := hb_odd
    have hno : 2 * m + 1 - 4 ≥ 3 := by omega
    have hcount : (2 * m + 1 - 5) / 2 = (2 * m + 1 - 4 - 3) / 2 + 1 := by omega
    rw [hcount]
    exact mem_stepDownSndList_of_mod hno (by omega) hb3 hb_hi (by omega)

private lemma odd_sub_nat {n r : ℕ} (ho : Odd n) (hr : r % 2 = 0) (hle : r ≤ n) : Odd (n - r) := by
  obtain ⟨m, rfl⟩ := ho; exact ⟨m - r / 2, by omega⟩

private lemma explicit_asc_mem {lo hi n r : ℕ} (hle : lo ≤ hi) (hs : (hi - lo) % 4 = 0)
    (hr1 : lo ≤ r) (hr2 : r ≤ hi) (hrm : (r - lo) % 4 = 0) :
    (r, n - r) ∈ stepAscDiagList lo n ((hi - lo) / 4 + 1) :=
  mem_stepAscDiagList_of_mod hle hs hr1 hr2 hrm

private lemma explicit_desc_mem {lo hi n r q : ℕ} (hle : lo ≤ hi) (hs : (hi - lo) % 4 = 0)
    (hr1 : lo ≤ r) (hr2 : r ≤ hi) (hrm : (hi - r) % 4 = 0) (hq : q = n - r) :
    (r, q) ∈ stepDescDiagList hi n ((hi - lo) / 4 + 1) := by
  subst hq; exact mem_stepDescDiagList_of_mod hle hs hr1 hr2 hrm

/-- Named-endpoint specification for descending-then-left-then-right positive mixed-cycle chain
`mixedPosChainDescLR lo hi n`. -/
def ExplicitPosDescLR (lo hi qlo n : ℕ) : Prop :=
  let c := mixedPosChainDescLR lo hi n
  (c.map mixedPosEnergy).IsChain (· > ·) ∧
    c.head? = some (hi, n - hi) ∧ c.getLast? = some (2, 3) ∧
    (hi - 4, n - (hi - 4)) ∈ c ∧ (lo, qlo) ∈ c ∧ (2, qlo) ∈ c ∧ (2, 3) ∈ c

/-- Named-endpoint specification for descending-then-right-then-left positive mixed-cycle chain
`mixedPosChainDescRL lo hi n`. -/
def ExplicitPosDescRL (lo hi qlo n : ℕ) : Prop :=
  let c := mixedPosChainDescRL lo hi n
  (c.map mixedPosEnergy).IsChain (· > ·) ∧
    c.head? = some (hi, n - hi) ∧ c.getLast? = some (2, 3) ∧
    (hi - 4, n - (hi - 4)) ∈ c ∧ (lo, qlo) ∈ c ∧ (lo, 3) ∈ c ∧ (2, 3) ∈ c

/-- Shared named-endpoint specification for the seven non-pivoting mixed-cycle chains (`n1d`, `n1e`,
`p2a`, `p2b`, `n2c`, `n2d`, `n2e`) in each residue class `n mod 3`. -/
def ExplicitRest (n nhi nlo qnhi qnlo : ℕ) : Prop :=
  let n1d := mixedNegChainMod2 (n - 3) n
  let n1e := mixedNegChainMod2 (n - 5) n
  let p2a := mixedPosChainMod0 (n - 5) n
  let p2b := mixedPosChainMod0 (n - 3) n
  let n2c := mixedNegChainAscLR 4 nhi n
  let n2d := mixedNegChainDescLR nlo (n - 5) n
  let n2e := mixedNegChainDescRL nlo (n - 3) n
  ((n - 3) % 4 = 2 →
    (n1d.map mixedNegEnergy).IsChain (· > ·) ∧
    n1d.head? = some (n - 3, 3) ∧ n1d.getLast? = some (2, 3) ∧
    (n - 7, 7) ∈ n1d ∧ (2, n - 2) ∈ n1d ∧ (2, 3) ∈ n1d) ∧
  ((n - 3) % 4 = 0 →
    (n1e.map mixedNegEnergy).IsChain (· > ·) ∧
    n1e.head? = some (n - 5, 5) ∧ n1e.getLast? = some (2, 3) ∧
    (n - 9, 9) ∈ n1e ∧ (2, n - 2) ∈ n1e ∧ (2, 3) ∈ n1e) ∧
  ((n - 3) % 4 = 2 →
    (p2a.map mixedPosEnergy).IsChain (· > ·) ∧
    ((p2a ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧
    p2a.head? = some (n - 5, 5) ∧ p2a.getLast? = some (4, 3) ∧
    (n - 9, 9) ∈ p2a ∧ (4, n - 4) ∈ p2a ∧ (4, 3) ∈ p2a) ∧
  ((n - 3) % 4 = 0 →
    (p2b.map mixedPosEnergy).IsChain (· > ·) ∧
    ((p2b ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧
    p2b.head? = some (n - 3, 3) ∧ p2b.getLast? = some (4, 3) ∧
    (n - 7, 7) ∈ p2b ∧ (4, n - 4) ∈ p2b ∧ (4, 3) ∈ p2b) ∧
  ((n2c.map mixedNegEnergy).IsChain (· > ·) ∧
    n2c.head? = some (4, n - 4) ∧ n2c.getLast? = some (2, 3) ∧
    (8, n - 8) ∈ n2c ∧ (nhi, qnhi) ∈ n2c ∧ (4, qnhi) ∈ n2c ∧ (2, 3) ∈ n2c) ∧
  ((n - 3) % 4 = 2 →
    (n2d.map mixedNegEnergy).IsChain (· > ·) ∧
    n2d.head? = some (n - 5, 5) ∧ n2d.getLast? = some (2, 3) ∧
    (n - 9, 9) ∈ n2d ∧ (nlo, qnlo) ∈ n2d ∧ (4, qnlo) ∈ n2d ∧ (2, 3) ∈ n2d) ∧
  ((n - 3) % 4 = 0 →
    (n2e.map mixedNegEnergy).IsChain (· > ·) ∧
    n2e.head? = some (n - 3, 3) ∧ n2e.getLast? = some (2, 3) ∧
    (n - 7, 7) ∈ n2e ∧ (nlo, qnlo) ∈ n2e ∧ (nlo, 3) ∈ n2e ∧ (2, 3) ∈ n2e)

private lemma explicit_pos_asc {n phi qphi : ℕ} (hn : 25 ≤ n) (ho : Odd n)
    (hphi_mod : phi % 4 = 2) (hphi6 : 6 ≤ phi) (hphi_bound : 3 * phi ≤ 2 * n)
    (hq : qphi = n - phi) :
    let p1a := mixedPosChainAscLR 2 phi n
    (p1a.map mixedPosEnergy).IsChain (· > ·) ∧
      p1a.head? = some (2, n - 2) ∧ p1a.getLast? = some (2, 3) ∧
      (6, n - 6) ∈ p1a ∧ (phi, qphi) ∈ p1a ∧ (2, qphi) ∈ p1a ∧ (2, 3) ∈ p1a := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have hp := mixedPosChainAscLR_prop (lo := 2) (hi := phi) (by omega) ho (by decide) (by decide)
    (by omega) (by omega) hphi_bound
  have hle : 2 ≤ phi := by omega
  have hodd : Odd (n - phi) := odd_sub_nat ho (by omega) (by omega)
  subst hq
  refine ⟨hp.1, hp.2.1, hp.2.2, ?_, ?_, ?_, List.mem_of_getLast? hp.2.2⟩
  · rw [mixedPosChainAscLR_def]; simp only [hle, ↓reduceIte, List.mem_append]; left
    exact explicit_asc_mem hle (by omega) (by omega) hphi6 (by omega)
  · rw [mixedPosChainAscLR_def]; simp only [hle, ↓reduceIte, List.mem_append]; left
    exact explicit_asc_mem hle (by omega) hle le_rfl (by omega)
  · rw [mixedPosChainAscLR_def]; simp only [hle, ↓reduceIte, List.mem_append]; right
    exact mem_mixedPosTailLR hphi_mod hodd
      (.inr (.inl ⟨hphi6, by decide, by decide, by omega, rfl⟩))

private lemma explicit_pos_desc_lr {n lo hi qlo : ℕ} (hn : 25 ≤ n) (ho : Odd n)
    (hhi_mod : hi % 4 = 2) (hhi_le : hi ≤ n - 3)
    (hlo_mod : lo % 4 = 2) (hlo6 : 6 ≤ lo) (hlo_le : lo + 4 ≤ hi) (hlo_bound : 2 * n ≤ 3 * lo)
    (hq : qlo = n - lo) : ExplicitPosDescLR lo hi qlo n := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have hpr := mixedPosChainDescLR_prop (lo := lo) (hi := hi) (by omega) ho hhi_mod (by omega)
    (by omega) hlo_bound
  have hle : lo ≤ hi := by omega
  have hodd : Odd (n - lo) := odd_sub_nat ho (by omega) (by omega)
  obtain ⟨hh, hl⟩ := hpr.2 hle
  subst hq
  refine ⟨hpr.1, hh, hl, ?_, ?_, ?_, List.mem_of_getLast? hl⟩ <;>
    (rw [mixedPosChainDescLR_def]; simp only [hle, ↓reduceIte, List.mem_append])
  · left; exact explicit_desc_mem hle (by omega) (by omega) (by omega) (by omega) rfl
  · left; exact explicit_desc_mem hle (by omega) le_rfl hle (by omega) rfl
  · right
    exact mem_mixedPosTailLR hlo_mod hodd
      (.inr (.inl ⟨hlo6, by decide, by decide, by omega, rfl⟩))

private lemma explicit_pos_desc_rl {n lo hi qlo : ℕ} (hn : 25 ≤ n) (ho : Odd n)
    (hhi_mod : hi % 4 = 2) (hhi_le : hi ≤ n - 3)
    (hlo_mod : lo % 4 = 2) (hlo_le : lo + 4 ≤ hi) (hlo_bound : 2 * n ≤ 3 * lo)
    (hq : qlo = n - lo) : ExplicitPosDescRL lo hi qlo n := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have hpr := mixedPosChainDescRL_prop (lo := lo) (hi := hi) (by omega) ho hhi_mod (by omega)
    (by omega) hlo_bound
  have hle : lo ≤ hi := by omega
  have hodd : Odd (n - lo) := odd_sub_nat ho (by omega) (by omega)
  obtain ⟨hh, hl⟩ := hpr.2 hle
  subst hq
  refine ⟨hpr.1, hh, hl, ?_, ?_, ?_, List.mem_of_getLast? hl⟩ <;>
    (rw [mixedPosChainDescRL_def]; simp only [hle, ↓reduceIte, List.mem_append])
  · left; exact explicit_desc_mem hle (by omega) (by omega) (by omega) (by omega) rfl
  · left; exact explicit_desc_mem hle (by omega) le_rfl hle (by omega) rfl
  · right
    exact mem_mixedPosTailRL hlo_mod hodd (.inl ⟨by decide, le_rfl, by omega, rfl⟩)

private lemma explicit_neg_mod2_mem {n hi : ℕ} (hn : 25 ≤ n) (ho : Odd n)
    (hhi_mod : hi % 4 = 2) (hhi_ge : 8 ≤ hi) (hhi_le : hi ≤ n - 3) :
    let c := mixedNegChainMod2 hi n
    (c.map mixedNegEnergy).IsChain (· > ·) ∧
      c.head? = some (hi, n - hi) ∧ c.getLast? = some (2, 3) ∧
      (hi - 4, n - (hi - 4)) ∈ c ∧ (2, n - 2) ∈ c ∧ (2, 3) ∈ c := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have hpr := mixedNegChainMod2_prop (hi := hi) (by omega) ho hhi_mod (by omega)
  refine ⟨hpr.1, hpr.2.1, hpr.2.2, ?_, ?_, List.mem_of_getLast? hpr.2.2⟩
  · exact mem_mixedNegChainMod2 ho (by omega) hhi_mod (.inl ⟨by omega, by omega, by omega, rfl⟩)
  · exact mem_mixedNegChainMod2 ho (by omega) hhi_mod (.inl ⟨le_rfl, by omega, by decide, rfl⟩)

private lemma explicit_pos_mod0_mem {n hi : ℕ} (hn : 25 ≤ n) (ho : Odd n)
    (hhi_mod : hi % 4 = 0) (hhi_ge : 8 ≤ hi) (hhi_le : hi ≤ n - 3) :
    let c := mixedPosChainMod0 hi n
    (c.map mixedPosEnergy).IsChain (· > ·) ∧
      ((c ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧
      c.head? = some (hi, n - hi) ∧ c.getLast? = some (4, 3) ∧
      (hi - 4, n - (hi - 4)) ∈ c ∧ (4, n - 4) ∈ c ∧ (4, 3) ∈ c := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have hpr := mixedPosChainMod0_prop (hi := hi) (by omega) ho hhi_mod (by omega) (by omega)
  refine ⟨hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2, ?_, ?_, List.mem_of_getLast? hpr.2.2.2⟩
  · exact mem_mixedPosChainMod0 ho (by omega) hhi_mod (.inl ⟨by omega, by omega, by omega, rfl⟩)
  · exact mem_mixedPosChainMod0 ho (by omega) hhi_mod (.inl ⟨le_rfl, by omega, by decide, rfl⟩)

private lemma explicit_neg_asc {n nhi qnhi : ℕ} (hn : 25 ≤ n) (ho : Odd n)
    (hnhi_mod : nhi % 4 = 0) (hnhi8 : 8 ≤ nhi) (hnhi_bound : 3 * nhi ≤ 2 * n)
    (hq : qnhi = n - nhi) :
    let n2c := mixedNegChainAscLR 4 nhi n
    (n2c.map mixedNegEnergy).IsChain (· > ·) ∧
      n2c.head? = some (4, n - 4) ∧ n2c.getLast? = some (2, 3) ∧
      (8, n - 8) ∈ n2c ∧ (nhi, qnhi) ∈ n2c ∧ (4, qnhi) ∈ n2c ∧ (2, 3) ∈ n2c := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have hpr := mixedNegChainAscLR_prop (lo := 4) (hi := nhi) (by omega) ho (by decide) (by decide)
    (by omega) (by omega) hnhi_bound
  have hle : 4 ≤ nhi := by omega
  have hodd : Odd (n - nhi) := odd_sub_nat ho (by omega) (by omega)
  subst hq
  refine ⟨hpr.1, hpr.2.1, hpr.2.2, ?_, ?_, ?_, List.mem_of_getLast? hpr.2.2⟩
  · rw [mixedNegChainAscLR_def]; simp only [hle, ↓reduceIte, List.mem_append]; left
    exact explicit_asc_mem hle (by omega) (by omega) hnhi8 (by omega)
  · rw [mixedNegChainAscLR_def]; simp only [hle, ↓reduceIte, List.mem_append]; left
    exact explicit_asc_mem hle (by omega) hle le_rfl (by omega)
  · rw [mixedNegChainAscLR_def]; simp only [hle, ↓reduceIte, List.mem_append]; right
    exact mem_mixedNegTailLR hnhi_mod hodd (.inl ⟨hnhi8, by decide, by decide, by omega, rfl⟩)

private lemma explicit_neg_desc_lr {n nlo qnlo : ℕ} (hn : 25 ≤ n) (ho : Odd n)
    (hn2 : (n - 3) % 4 = 2) (hnlo_mod : nlo % 4 = 0) (hnlo8 : 8 ≤ nlo)
    (hnlo_le : nlo + 4 ≤ n - 5) (hnlo_bound : 2 * n ≤ 3 * nlo) (hq : qnlo = n - nlo) :
    let n2d := mixedNegChainDescLR nlo (n - 5) n
    (n2d.map mixedNegEnergy).IsChain (· > ·) ∧
      n2d.head? = some (n - 5, 5) ∧ n2d.getLast? = some (2, 3) ∧
      (n - 9, 9) ∈ n2d ∧ (nlo, qnlo) ∈ n2d ∧ (4, qnlo) ∈ n2d ∧ (2, 3) ∈ n2d := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have hm5 : (n - 5) % 4 = 0 := by omega
  have hpr := mixedNegChainDescLR_prop (lo := nlo) (hi := n - 5) (by omega) ho hm5
    (by omega) (by omega) (by omega) hnlo_bound
  have hle : nlo ≤ n - 5 := by omega
  have hodd : Odd (n - nlo) := odd_sub_nat ho (by omega) (by omega)
  obtain ⟨hh, hl⟩ := hpr.2 hle
  rw [show n - (n - 5) = 5 by omega] at hh
  subst hq
  refine ⟨hpr.1, hh, hl, ?_, ?_, ?_, List.mem_of_getLast? hl⟩ <;>
    (rw [mixedNegChainDescLR_def]; simp only [hle, ↓reduceIte, List.mem_append])
  · left; exact explicit_desc_mem hle (by omega) (by omega) (by omega) (by omega) (by omega)
  · left; exact explicit_desc_mem hle (by omega) le_rfl hle (by omega) rfl
  · right
    exact mem_mixedNegTailLR hnlo_mod hodd (.inl ⟨hnlo8, by decide, by decide, by omega, rfl⟩)

private lemma explicit_neg_desc_rl {n nlo qnlo : ℕ} (hn : 25 ≤ n) (ho : Odd n)
    (hn0 : (n - 3) % 4 = 0) (hnlo_mod : nlo % 4 = 0) (hnlo8 : 8 ≤ nlo)
    (hnlo_le : nlo + 4 ≤ n - 3) (hnlo_bound : 2 * n ≤ 3 * nlo) (hq : qnlo = n - nlo) :
    let n2e := mixedNegChainDescRL nlo (n - 3) n
    (n2e.map mixedNegEnergy).IsChain (· > ·) ∧
      n2e.head? = some (n - 3, 3) ∧ n2e.getLast? = some (2, 3) ∧
      (n - 7, 7) ∈ n2e ∧ (nlo, qnlo) ∈ n2e ∧ (nlo, 3) ∈ n2e ∧ (2, 3) ∈ n2e := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  have hpr := mixedNegChainDescRL_prop (lo := nlo) (hi := n - 3) (by omega) ho hn0
    (by omega) (by omega) (by omega) hnlo_bound
  have hle : nlo ≤ n - 3 := by omega
  have hodd : Odd (n - nlo) := odd_sub_nat ho (by omega) (by omega)
  obtain ⟨hh, hl⟩ := hpr.2 hle
  rw [show n - (n - 3) = 3 by omega] at hh
  subst hq
  refine ⟨hpr.1, hh, hl, ?_, ?_, ?_, List.mem_of_getLast? hl⟩ <;>
    (rw [mixedNegChainDescRL_def]; simp only [hle, ↓reduceIte, List.mem_append])
  · left; exact explicit_desc_mem hle (by omega) (by omega) (by omega) (by omega) (by omega)
  · left; exact explicit_desc_mem hle (by omega) le_rfl hle (by omega) rfl
  · right
    exact mem_mixedNegTailRL hnlo_mod hodd (.inl ⟨by decide, le_rfl, by omega, rfl⟩)

private lemma explicit_rest_prove {n nhi nlo qnhi qnlo : ℕ} (hn : 25 ≤ n) (ho : Odd n)
    (hnhi_mod : nhi % 4 = 0) (hnhi8 : 8 ≤ nhi) (hnhi_bound : 3 * nhi ≤ 2 * n)
    (hnlo_mod : nlo % 4 = 0) (hnlo8 : 8 ≤ nlo)
    (hnlo_le2 : (n - 3) % 4 = 2 → nlo ≤ n - 9) (hnlo_le0 : (n - 3) % 4 = 0 → nlo ≤ n - 7)
    (hnlo_bound : 2 * n ≤ 3 * nlo) (hqnhi : qnhi = n - nhi) (hqnlo : qnlo = n - nlo) :
    ExplicitRest n nhi nlo qnhi qnlo := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  refine ⟨fun hn2 ↦ ?_, fun hn0 ↦ ?_, fun hn2 ↦ ?_, fun hn0 ↦ ?_,
    explicit_neg_asc hn ho hnhi_mod hnhi8 hnhi_bound hqnhi, fun hn2 ↦ ?_, fun hn0 ↦ ?_⟩
  · simpa only [show n - (n - 3) = 3 by omega, show n - (n - 7) = 7 by omega,
      show n - 3 - 4 = n - 7 by omega] using
      explicit_neg_mod2_mem (hi := n - 3) hn ho hn2 (by omega) le_rfl
  · have hm5 : (n - 5) % 4 = 2 := by omega
    simpa only [show n - (n - 5) = 5 by omega, show n - (n - 9) = 9 by omega,
      show n - 5 - 4 = n - 9 by omega] using
      explicit_neg_mod2_mem (hi := n - 5) hn ho hm5 (by omega) (by omega)
  · have hm5 : (n - 5) % 4 = 0 := by omega
    simpa only [show n - (n - 5) = 5 by omega, show n - (n - 9) = 9 by omega,
      show n - 5 - 4 = n - 9 by omega] using
      explicit_pos_mod0_mem (hi := n - 5) hn ho hm5 (by omega) (by omega)
  · simpa only [show n - (n - 3) = 3 by omega, show n - (n - 7) = 7 by omega,
      show n - 3 - 4 = n - 7 by omega] using
      explicit_pos_mod0_mem (hi := n - 3) hn ho hn0 (by omega) le_rfl
  · have := hnlo_le2 hn2
    exact explicit_neg_desc_lr hn ho hn2 hnlo_mod hnlo8 (by omega) hnlo_bound hqnlo
  · have := hnlo_le0 hn0
    exact explicit_neg_desc_rl hn ho hn0 hnlo_mod hnlo8 (by omega) hnlo_bound hqnlo

/-- Explicit named-endpoint characterization of complete mixed-cycle ordering when `n ≡ 0 mod 3`,
`Odd n`, and `27 ≤ n`, verifying strict/weak chain ordering, endpoints, and intermediate pivot pairs
across all ten sub-branches. -/
theorem mixed_complete_ordering_explicit_mod0 {n : ℕ} (hn : 27 ≤ n) (ho : Odd n)
    (hm : n % 3 = 0) :
    let p1a := mixedPosChainAscLR 2 (2 * n / 3) n
    ((p1a.map mixedPosEnergy).IsChain (· > ·) ∧
      p1a.head? = some (2, n - 2) ∧ p1a.getLast? = some (2, 3) ∧
      (6, n - 6) ∈ p1a ∧ (2 * n / 3, n / 3) ∈ p1a ∧ (2, n / 3) ∈ p1a ∧ (2, 3) ∈ p1a) ∧
    ((n - 3) % 4 = 2 → ExplicitPosDescRL (2 * n / 3) (n - 3) (n / 3) n) ∧
    ((n - 3) % 4 = 0 → ExplicitPosDescLR (2 * n / 3) (n - 5) (n / 3) n) ∧
    ExplicitRest n ((2 * n - 6) / 3) ((2 * n + 6) / 3) ((n + 6) / 3) ((n - 6) / 3) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 3 := ⟨n / 6, by omega⟩
  have hk4 : 4 ≤ k := by omega
  have hs : 2 * (6 * k + 3) / 3 = 4 * k + 2 ∧ (6 * k + 3) / 3 = 2 * k + 1 ∧
      (2 * (6 * k + 3) - 6) / 3 = 4 * k ∧ (2 * (6 * k + 3) + 6) / 3 = 4 * k + 4 ∧
      (6 * k + 3 + 6) / 3 = 2 * k + 3 ∧ (6 * k + 3 - 6) / 3 = 2 * k - 1 := by omega
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2]
  refine ⟨explicit_pos_asc (by omega) ho (by omega) (by omega) (by omega) (by omega),
    fun hn2 ↦ explicit_pos_desc_rl (by omega) ho hn2 le_rfl (by omega) (by omega) (by omega)
      (by omega),
    fun hn0 ↦ explicit_pos_desc_lr (by omega) ho (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),
    explicit_rest_prove (by omega) ho (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun hn2 ↦ by omega) (fun hn0 ↦ by omega) (by omega) (by omega) (by omega)⟩

/-- Explicit named-endpoint characterization of complete mixed-cycle ordering when `n ≡ 1 mod 3`,
`Odd n`, and `37 ≤ n`, verifying strict/weak chain ordering, endpoints, and intermediate pivot pairs
across all ten sub-branches. -/
theorem mixed_complete_ordering_explicit_mod1 {n : ℕ} (hn : 37 ≤ n) (ho : Odd n)
    (hm : n % 3 = 1) :
    let p1a := mixedPosChainAscLR 2 ((2 * n - 8) / 3) n
    ((p1a.map mixedPosEnergy).IsChain (· > ·) ∧
      p1a.head? = some (2, n - 2) ∧ p1a.getLast? = some (2, 3) ∧
      (6, n - 6) ∈ p1a ∧ ((2 * n - 8) / 3, (n + 8) / 3) ∈ p1a ∧
      (2, (n + 8) / 3) ∈ p1a ∧ (2, 3) ∈ p1a) ∧
    ((n - 3) % 4 = 2 → ExplicitPosDescLR ((2 * n + 4) / 3) (n - 3) ((n - 4) / 3) n) ∧
    ((n - 3) % 4 = 0 → ExplicitPosDescRL ((2 * n + 4) / 3) (n - 5) ((n - 4) / 3) n) ∧
    ExplicitRest n ((2 * n - 2) / 3) ((2 * n + 10) / 3) ((n + 2) / 3) ((n - 10) / 3) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 1 := ⟨n / 6, by omega⟩
  have hk6 : 6 ≤ k := by omega
  have hs : (2 * (6 * k + 1) - 8) / 3 = 4 * k - 2 ∧ (6 * k + 1 + 8) / 3 = 2 * k + 3 ∧
      (2 * (6 * k + 1) + 4) / 3 = 4 * k + 2 ∧ (6 * k + 1 - 4) / 3 = 2 * k - 1 ∧
      (2 * (6 * k + 1) - 2) / 3 = 4 * k ∧ (2 * (6 * k + 1) + 10) / 3 = 4 * k + 4 ∧
      (6 * k + 1 + 2) / 3 = 2 * k + 1 ∧ (6 * k + 1 - 10) / 3 = 2 * k - 3 := by omega
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2]
  refine ⟨explicit_pos_asc (by omega) ho (by omega) (by omega) (by omega) (by omega),
    fun hn2 ↦ explicit_pos_desc_lr (by omega) ho hn2 le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega),
    fun hn0 ↦ explicit_pos_desc_rl (by omega) ho (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega),
    explicit_rest_prove (by omega) ho (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun hn2 ↦ by omega) (fun hn0 ↦ by omega) (by omega) (by omega) (by omega)⟩

/-- Explicit named-endpoint characterization of complete mixed-cycle ordering when `n ≡ 2 mod 3`,
`Odd n`, and `29 ≤ n`, verifying strict/weak chain ordering, endpoints, and intermediate pivot pairs
across all ten sub-branches. -/
theorem mixed_complete_ordering_explicit_mod2 {n : ℕ} (hn : 29 ≤ n) (ho : Odd n)
    (hm : n % 3 = 2) :
    let p1a := mixedPosChainAscLR 2 ((2 * n - 4) / 3) n
    ((p1a.map mixedPosEnergy).IsChain (· > ·) ∧
      p1a.head? = some (2, n - 2) ∧ p1a.getLast? = some (2, 3) ∧
      (6, n - 6) ∈ p1a ∧ ((2 * n - 4) / 3, (n + 4) / 3) ∈ p1a ∧
      (2, (n + 4) / 3) ∈ p1a ∧ (2, 3) ∈ p1a) ∧
    ((n - 3) % 4 = 2 → ExplicitPosDescLR ((2 * n + 8) / 3) (n - 3) ((n - 8) / 3) n) ∧
    ((n - 3) % 4 = 0 → ExplicitPosDescRL ((2 * n + 8) / 3) (n - 5) ((n - 8) / 3) n) ∧
    ExplicitRest n ((2 * n - 10) / 3) ((2 * n + 2) / 3) ((n + 10) / 3) ((n - 2) / 3) := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp ho
  obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 5 := ⟨n / 6, by omega⟩
  have hk4 : 4 ≤ k := by omega
  have hs : (2 * (6 * k + 5) - 4) / 3 = 4 * k + 2 ∧ (6 * k + 5 + 4) / 3 = 2 * k + 3 ∧
      (2 * (6 * k + 5) + 8) / 3 = 4 * k + 6 ∧ (6 * k + 5 - 8) / 3 = 2 * k - 1 ∧
      (2 * (6 * k + 5) - 10) / 3 = 4 * k ∧ (2 * (6 * k + 5) + 2) / 3 = 4 * k + 4 ∧
      (6 * k + 5 + 10) / 3 = 2 * k + 5 ∧ (6 * k + 5 - 2) / 3 = 2 * k + 1 := by omega
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2]
  refine ⟨explicit_pos_asc (by omega) ho (by omega) (by omega) (by omega) (by omega),
    fun hn2 ↦ explicit_pos_desc_lr (by omega) ho hn2 le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega),
    fun hn0 ↦ explicit_pos_desc_rl (by omega) ho (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega),
    explicit_rest_prove (by omega) ho (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun hn2 ↦ by omega) (fun hn0 ↦ by omega) (by omega) (by omega) (by omega)⟩

end Theorem328

end Papers.arxiv_2004_04032
