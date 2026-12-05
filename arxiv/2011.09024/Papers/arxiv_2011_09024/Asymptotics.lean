module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Conlon, Cosmin Pohoata, and Dmitriy Zakharov, "Random multilinear maps and the Erdős box
problem", arXiv:2011.09024 (v3), https://arxiv.org/abs/2011.09024. Original paper copyright (c)
2020 D. Conlon, C. Pohoata, and D. Zakharov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2011_09024.Construction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Expectation Asymptotics, `s = 1` Counterexample, and Witnesses (`arXiv:2011.09024v3`)

Formalization of the asymptotic expectation ratios, `s = 1` counterexample for the box-tuple
expectation asymptotic, and concrete finite-field witnesses for David Conlon, Cosmin Pohoata, and
Dmitriy Zakharov, *Random multilinear maps and the Erdős box problem*
(`pohoata2021_v3.tex`, `arXiv:2011.09024v3`):

1. **Asymptotic ratios (Claims 2–3, Lemma 1) and `s = 1` counterexample**:
   - `tendsto_expect_card_edgeTuples_ratio`, `tendsto_expect_card_boxTuples_ratio`,
     `tendsto_crux_prefactor`.
   - `expect_card_boxTuples_s_eq_one`, `not_tendsto_expect_card_boxTuples_ratio_s_eq_one`, and
     `not_tendsto_expect_card_boxTuples_ratio_primes_s_eq_one`.
2. **Concrete intended-domain hypergraph witnesses**:
   - `exists_cleanedHypergraph_witness_two_zmod5` (`d = 2, r = 1, s = 2` over `ZMod 5`, `50`
     vertices, at least `92` hyperedges).
   - `exists_cleanedHypergraph_witness_three_zmod3` (`d = 3, r = 1, s = 3` over `ZMod 3`, `81`
     vertices, at least `1229` hyperedges).

## Main declarations

- `Papers.arxiv_2011_09024.tendsto_expect_card_edgeTuples_ratio`,
  `Papers.arxiv_2011_09024.tendsto_expect_card_boxTuples_ratio`,
  `Papers.arxiv_2011_09024.tendsto_crux_prefactor`
- `Papers.arxiv_2011_09024.expect_card_boxTuples_s_eq_one`,
  `Papers.arxiv_2011_09024.not_tendsto_expect_card_boxTuples_ratio_s_eq_one`,
  `Papers.arxiv_2011_09024.not_tendsto_expect_card_boxTuples_ratio_primes_s_eq_one`
- `Papers.arxiv_2011_09024.exists_cleanedHypergraph_witness_two_zmod5`,
  `Papers.arxiv_2011_09024.exists_cleanedHypergraph_witness_three_zmod3`

## Source correspondence

- `pohoata2021_v3.tex` (`arXiv:2011.09024v3`):
  - Section 2.2 (`lines 256–258`, Claim 2): `tendsto_expect_card_edgeTuples_ratio`.
  - Section 2.2 (`lines 265–284`, Claim 3): `tendsto_expect_card_boxTuples_ratio`,
    `expect_card_boxTuples_s_eq_one`, `not_tendsto_expect_card_boxTuples_ratio_s_eq_one`,
    `not_tendsto_expect_card_boxTuples_ratio_primes_s_eq_one`.
  - Section 2.2 (`lines 288–321`, Lemma 1): `tendsto_crux_prefactor`.

## Formalization notes

- Boundary case in Section 2.2 (`lines 265–284`, Claim 3, `arXiv:2011.09024v3`):
  Section 2.2 fixes positive integers `d, r, s ≥ 1` and states `𝔼[|ℱ|] ~ q^(2ds - 2^d r)` as
  `q → ∞`. When `s = 1` (for `d ≥ 1` and `r ≥ 1`), the ambient space `V = 𝔽_q^1` is
  `1`-dimensional and contains no linearly independent pair, so `ℱ` is empty and `𝔼[|ℱ|] = 0`
  identically (`(q^1 - q)^d = 0`), rather than `~ q^(2d - 2^d r)`. Formalized in
  `tendsto_expect_card_boxTuples_ratio` under `s ≥ 2`, with the `s = 1` counterexamples (over all
  `ℕ` and along primes) in `expect_card_boxTuples_s_eq_one`,
  `not_tendsto_expect_card_boxTuples_ratio_s_eq_one`, and
  `not_tendsto_expect_card_boxTuples_ratio_primes_s_eq_one`.
-/

public section

open Finset Filter
open scoped Topology

namespace Papers.arxiv_2011_09024

open TauCeti TauCeti.UniformHypergraph
open scoped Papers.arxiv_2011_09024

/-! ### 1. Asymptotics of Expectations (Claims 2–3 and Lemma 1) -/

section AsymptoticRatios

/-- **Edge-tuple expectation asymptotic (Claim 2)**: for `s ≥ 1`,
`((q ^ s - 1) ^ d / q ^ r) / q ^ (d * s - r) → 1` as `q → ∞`. -/
theorem tendsto_expect_card_edgeTuples_ratio {d r s : ℕ} (hs : 1 ≤ s) :
    Filter.Tendsto
      (fun q : ℕ ↦
        (((q ^ s - 1 : ℕ) : ℝ) ^ d / (q : ℝ) ^ r) / ((q : ℝ) ^ ((d * s : ℤ) - (r : ℤ))))
      Filter.atTop (nhds 1) := by
  have hpow_top : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) ^ s) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop (by omega : s ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hbase : Filter.Tendsto (fun q : ℕ ↦ 1 - ((q : ℝ) ^ s)⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow_top.inv_tendsto_atTop
  have hpow_d : Filter.Tendsto (fun q : ℕ ↦ (1 - ((q : ℝ) ^ s)⁻¹) ^ d) Filter.atTop (nhds 1) := by
    simpa only [one_pow] using hbase.pow d
  refine hpow_d.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with q hq
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hqs_ge : 1 ≤ q ^ s := Nat.one_le_pow s q (by omega)
  rw [Nat.cast_sub hqs_ge, Nat.cast_pow, Nat.cast_one]
  rw [zpow_sub₀ hq0, show (d * s : ℤ) = ((d * s : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, zpow_natCast, div_div_div_cancel_right₀ (pow_ne_zero r hq0),
    mul_comm d s, pow_mul, ← div_pow]
  congr 1
  field_simp [hq0]

/-- **Box-tuple expectation asymptotic (Claim 3, repaired for `s ≥ 2`)**: for `s ≥ 2`,
`(((q ^ s - 1) * (q ^ s - q)) ^ d / q ^ (2 ^ d * r)) / q ^ (2 * d * s - 2 ^ d * r) → 1` as
`q → ∞`. -/
theorem tendsto_expect_card_boxTuples_ratio {d r s : ℕ} (hs : 2 ≤ s) :
    Filter.Tendsto
      (fun q : ℕ ↦
        ((((q ^ s - 1 : ℕ) : ℝ) * ((q ^ s - q : ℕ) : ℝ)) ^ d / (q : ℝ) ^ (2 ^ d * r)) /
          ((q : ℝ) ^ ((2 * d * s : ℤ) - (2 ^ d * r : ℤ))))
      Filter.atTop (nhds 1) := by
  have hs0 : s ≠ 0 := by omega
  have hs1 : s - 1 ≠ 0 := by omega
  have hpow_s : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) ^ s) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop hs0).comp tendsto_natCast_atTop_atTop
  have hpow_s1 : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (s - 1)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop hs1).comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun q : ℕ ↦ 1 - ((q : ℝ) ^ s)⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow_s.inv_tendsto_atTop
  have h2 : Filter.Tendsto (fun q : ℕ ↦ 1 - ((q : ℝ) ^ (s - 1))⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow_s1.inv_tendsto_atTop
  have hprod : Filter.Tendsto
      (fun q : ℕ ↦ ((1 - ((q : ℝ) ^ s)⁻¹) * (1 - ((q : ℝ) ^ (s - 1))⁻¹)) ^ d)
      Filter.atTop (nhds 1) := by
    simpa using (h1.mul h2).pow d
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with q hq
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hqs_ge1 : 1 ≤ q ^ s := Nat.one_le_pow s q (by omega)
  have hqs_geq : q ≤ q ^ s := Nat.le_self_pow hs0 q
  rw [Nat.cast_sub hqs_ge1, Nat.cast_sub hqs_geq, Nat.cast_pow, Nat.cast_one]
  rw [zpow_sub₀ hq0, show (2 * d * s : ℤ) = ((2 * d * s : ℕ) : ℤ) by push_cast; rfl,
    show (2 ^ d * r : ℤ) = ((2 ^ d * r : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, zpow_natCast, div_div_div_cancel_right₀ (pow_ne_zero (2 ^ d * r) hq0)]
  have hqs_split : (q : ℝ) ^ s = (q : ℝ) * (q : ℝ) ^ (s - 1) := by
    conv_lhs => rw [show s = 1 + (s - 1) by omega, pow_add, pow_one]
  have hpow2ds : (q : ℝ) ^ (2 * d * s) = ((q : ℝ) ^ s * (q : ℝ) ^ s) ^ d := by
    rw [← pow_two, ← pow_mul, ← pow_mul, mul_comm s (2 * d), mul_assoc 2 d s]
  rw [hpow2ds, ← div_pow, mul_div_mul_comm]
  congr 1
  congr 1
  · field_simp [hq0]
  · rw [hqs_split]
    field_simp [hq0]

/-- **Lemma 1 prefactor asymptotic**: `(q - 1)⁻¹ ^ d / q⁻¹ ^ d → 1` as `q → ∞`. -/
theorem tendsto_crux_prefactor (d : ℕ) :
    Filter.Tendsto
      (fun q : ℕ ↦ (((q - 1 : ℕ) : ℝ)⁻¹ ^ d) / ((q : ℝ)⁻¹ ^ d))
      Filter.atTop (nhds 1) := by
  have hbase : Filter.Tendsto (fun q : ℕ ↦ (1 - (q : ℝ)⁻¹)⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.sub tendsto_natCast_atTop_atTop.inv_tendsto_atTop).inv₀
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hpow_d : Filter.Tendsto (fun q : ℕ ↦ ((1 - (q : ℝ)⁻¹)⁻¹) ^ d) Filter.atTop (nhds 1) := by
    simpa only [one_pow] using hbase.pow d
  refine hpow_d.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with q hq
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, ← div_pow]
  congr 1
  field_simp [hq0, hq1_ne]

/-- Counterexample lemma at `s = 1`: for any `d ≥ 1`, `r ≥ 1`, and any finite field `F`,
the expected number of ordered boxes `ℱ(T)` over `Fin r → MultilinearMap F (Fin d → Fin 1 → F) F`
is `0`. -/
theorem expect_card_boxTuples_s_eq_one {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    uniformExpect
        (fun T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin 1 → F)) F ↦
          (#(boxTuples T) : ℝ)) = 0 := by
  rw [expect_card_boxTuples (d := d) (r := r) (s := 1) (F := F) hr]
  simp [zero_pow (by omega : d ≠ 0)]

/-- Concrete `s = 1` counterexample to the box-tuple expectation asymptotic (Claim 3): for
`d = 2`, `r = 1`, `s = 1` (satisfying `d * (s - 1) < (2 ^ d - 1) * r`), the uniform expectation
over prime fields `ZMod p` vanishes identically, and the normalized ratio sequence does not tend to
`1`. -/
theorem not_tendsto_expect_card_boxTuples_ratio_s_eq_one :
    (∀ (p : ℕ) [Fact p.Prime],
      uniformExpect
        (fun T : Fin 1 →
            MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin 2 ↦ (Fin 1 → ZMod p)) (ZMod p) ↦
          (#(boxTuples T) : ℝ)) = 0) ∧
      ¬ Filter.Tendsto
        (fun q : ℕ ↦
          ((((q ^ 1 - 1 : ℕ) : ℝ) * ((q ^ 1 - q : ℕ) : ℝ)) ^ 2 / (q : ℝ) ^ (2 ^ 2 * 1)) /
            ((q : ℝ) ^ ((2 * 2 * 1 : ℤ) - (2 ^ 2 * 1 : ℤ))))
        Filter.atTop (nhds 1) := by
  refine ⟨fun p _ ↦ expect_card_boxTuples_s_eq_one (by omega) le_rfl (ZMod p), fun htend ↦ ?_⟩
  have hzero : (fun q : ℕ ↦
      ((((q ^ 1 - 1 : ℕ) : ℝ) * ((q ^ 1 - q : ℕ) : ℝ)) ^ 2 / (q : ℝ) ^ (2 ^ 2 * 1)) /
        ((q : ℝ) ^ ((2 * 2 * 1 : ℤ) - (2 ^ 2 * 1 : ℤ)))) = fun _ ↦ 0 := by
    ext q
    simp
  rw [hzero] at htend
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) htend)

/-- Prime-restricted `s = 1` counterexample to the box-tuple expectation asymptotic (Claim 3):
for every `d ≥ 1` and `r ≥ 1`, the normalized expectation ratio over prime fields `ZMod p` vanishes
identically, and even restricted to prime `q` (`Filter.atTop ⊓ Filter.principal {q : ℕ | q.Prime}`)
the ratio sequence does not tend to `1`. -/
theorem not_tendsto_expect_card_boxTuples_ratio_primes_s_eq_one {d r : ℕ} (hd : 1 ≤ d)
    (hr : 1 ≤ r) :
    (∀ (p : ℕ) [Fact p.Prime],
      uniformExpect
          (fun T : Fin r →
              MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ (Fin 1 → ZMod p)) (ZMod p) ↦
            (#(boxTuples T) : ℝ)) /
        ((p : ℝ) ^ ((2 * d * 1 : ℤ) - (2 ^ d * r : ℤ))) = 0) ∧
      ¬ Filter.Tendsto
        (fun q : ℕ ↦
          ((((q ^ 1 - 1 : ℕ) : ℝ) * ((q ^ 1 - q : ℕ) : ℝ)) ^ d / (q : ℝ) ^ (2 ^ d * r)) /
            ((q : ℝ) ^ ((2 * d * 1 : ℤ) - (2 ^ d * r : ℤ))))
        (Filter.atTop ⊓ Filter.principal {q : ℕ | q.Prime}) (nhds 1) := by
  refine ⟨fun p _ ↦ ?_, fun htend ↦ ?_⟩
  · rw [expect_card_boxTuples_s_eq_one hd hr (ZMod p), zero_div]
  · have hzero : (fun q : ℕ ↦
        ((((q ^ 1 - 1 : ℕ) : ℝ) * ((q ^ 1 - q : ℕ) : ℝ)) ^ d / (q : ℝ) ^ (2 ^ d * r)) /
          ((q : ℝ) ^ ((2 * d * 1 : ℤ) - (2 ^ d * r : ℤ)))) = fun _ ↦ 0 := by
      ext q
      simp [zero_pow (by omega : d ≠ 0)]
    rw [hzero] at htend
    have hfreq : ∃ᶠ q in Filter.atTop, q ∈ {q : ℕ | q.Prime} :=
      Filter.frequently_atTop.mpr Nat.exists_infinite_primes
    have : Filter.NeBot (Filter.atTop ⊓ Filter.principal {q : ℕ | q.Prime}) :=
      Filter.inf_principal_neBot_iff.mpr fun s hs ↦ by
        rcases Filter.frequently_iff.mp hfreq hs with ⟨q, hqs, hqp⟩
        exact ⟨q, hqs, hqp⟩
    exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) htend)

end AsymptoticRatios

/-! ### 2. Concrete Intended-Domain Hypergraph Witnesses -/

section ConcreteWitnesses

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma exists_cleanedHypergraph_expect_lower {d r s : ℕ} (hr : 1 ≤ r)
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F,
      ((Fintype.card F ^ s - 1 : ℕ) : ℝ) ^ d / (Fintype.card F : ℝ) ^ r -
          ((Fintype.card F - 1 : ℕ) : ℝ)⁻¹ ^ d *
            (((Fintype.card F ^ s - 1 : ℕ) : ℝ) *
              ((Fintype.card F ^ s - Fintype.card F : ℕ) : ℝ)) ^ d /
            (Fintype.card F : ℝ) ^ (2 ^ d * r) ≤
        (#(cleanedHypergraph T).edges : ℝ) := by
  let Ω := Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F
  have : Nonempty Ω := ⟨0⟩
  obtain ⟨T, hT⟩ := exists_ge_uniformExpect (fun T : Ω ↦ (#(cleanedHypergraph T).edges : ℝ))
  refine ⟨T, le_trans ?_ hT⟩
  have hcast : ∀ T : Ω, (#(cleanedHypergraph T).edges : ℝ) =
      (#(edgeTuples T) : ℝ) - (#(badEdgeTuples T) : ℝ) := fun T ↦ by
    rw [card_edges_cleanedHypergraph,
      Nat.cast_sub (Finset.card_le_card (badEdgeTuples_subset_edgeTuples T))]
  simp_rw [hcast]
  rw [uniformExpect_sub, expect_card_edgeTuples (d := d) (s := s) (F := F) hr]
  have hbad := expect_card_badEdgeTuples_le (d := d) (r := r) (s := s) (F := F)
  rw [expect_card_boxTuples (d := d) (s := s) (F := F) hr, ← mul_div_assoc] at hbad
  linarith

/-- Concrete non-vacuity witness at `d = 2, r = 1, s = 2` over `ZMod 5` (`50` vertices):
there exists a bilinear form `T` whose cleaned hypergraph `cleanedHypergraph T` is `K_{2, 2}`-free
and has at least `92` hyperedges. -/
theorem exists_cleanedHypergraph_witness_two_zmod5 :
    ∃ T : Fin 1 →
        MultilinearMap (RingHom.id (ZMod 5)) (fun _ : Fin 2 ↦ (Fin 2 → ZMod 5)) (ZMod 5),
      92 ≤ #(cleanedHypergraph T).edges ∧ ¬ (boxHypergraph 2).Embeds (cleanedHypergraph T) := by
  obtain ⟨T, hT⟩ :=
    exists_cleanedHypergraph_expect_lower (d := 2) (r := 1) (s := 2) le_rfl (ZMod 5)
  rw [ZMod.card 5] at hT
  have h92 : (92 : ℝ) ≤ (#(cleanedHypergraph T).edges : ℝ) := by
    have hnum : (92 : ℝ) ≤
        ((5 ^ 2 - 1 : ℕ) : ℝ) ^ 2 / (5 : ℝ) ^ 1 -
          ((5 - 1 : ℕ) : ℝ)⁻¹ ^ 2 * (((5 ^ 2 - 1 : ℕ) : ℝ) * ((5 ^ 2 - 5 : ℕ) : ℝ)) ^ 2 /
            (5 : ℝ) ^ (2 ^ 2 * 1) := by
      norm_num
    exact hnum.trans hT
  exact ⟨T, by exact_mod_cast h92, not_embeds_boxHypergraph_cleanedHypergraph T⟩

/-- Concrete non-vacuity witness at `d = 3, r = 1, s = 3` over `ZMod 3` (`81` vertices):
there exists a trilinear form `T` whose cleaned hypergraph `cleanedHypergraph T` is
`K^{(3)}_{2, 2, 2}`-free and has at least `1229` hyperedges. -/
theorem exists_cleanedHypergraph_witness_three_zmod3 :
    ∃ T : Fin 1 →
        MultilinearMap (RingHom.id (ZMod 3)) (fun _ : Fin 3 ↦ (Fin 3 → ZMod 3)) (ZMod 3),
      1229 ≤ #(cleanedHypergraph T).edges ∧ ¬ (boxHypergraph 3).Embeds (cleanedHypergraph T) := by
  obtain ⟨T, hT⟩ :=
    exists_cleanedHypergraph_expect_lower (d := 3) (r := 1) (s := 3) le_rfl (ZMod 3)
  rw [ZMod.card 3] at hT
  have h1229 : (1229 : ℝ) ≤ (#(cleanedHypergraph T).edges : ℝ) := by
    have hnum : (1229 : ℝ) ≤
        ((3 ^ 3 - 1 : ℕ) : ℝ) ^ 3 / (3 : ℝ) ^ 1 -
          ((3 - 1 : ℕ) : ℝ)⁻¹ ^ 3 * (((3 ^ 3 - 1 : ℕ) : ℝ) * ((3 ^ 3 - 3 : ℕ) : ℝ)) ^ 3 /
            (3 : ℝ) ^ (2 ^ 3 * 1) := by
      norm_num
    exact hnum.trans hT
  exact ⟨T, by exact_mod_cast h1229, not_embeds_boxHypergraph_cleanedHypergraph T⟩

end ConcreteWitnesses

end Papers.arxiv_2011_09024
