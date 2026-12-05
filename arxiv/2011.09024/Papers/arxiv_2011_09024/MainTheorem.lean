module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Conlon, Cosmin Pohoata, and Dmitriy Zakharov, "Random multilinear maps and the Erdős box
problem", arXiv:2011.09024 (v3), https://arxiv.org/abs/2011.09024. Original paper copyright (c)
2020 D. Conlon, C. Pohoata, and D. Zakharov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Papers.arxiv_2011_09024.Construction

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Bertrand

/-!
# Main Lower Bound and Ceiling Corollary for the Erdős Box Problem (`arXiv:2011.09024v3`)

Formalization of the main extremal lower bounds from Sections 1 and 2.2 of David Conlon, Cosmin
Pohoata, and Dmitriy Zakharov, *Random multilinear maps and the Erdős box problem*
(`pohoata2021_v3.tex`, `arXiv:2011.09024v3`):

1. **Prime-power existence, asymptotics, and Main Theorem (Theorem 2)**:
   - `exists_cleanedHypergraph_card_edges_ge`, `singleTuranNumber_boxHypergraph_mul_pow_ge`,
     `singleTuranNumber_boxHypergraph_mono`, `exists_boxFree_prime_subsequence_asymptotic`,
     `exists_le_singleTuranNumber_boxHypergraph`, `rpow_isBigO_singleTuranNumber_boxHypergraph`.
2. **Divisibility obstruction, ceiling corollary (Corollary 1), and `d = 2, 3` cases**:
   - `not_dvd_two_pow_sub_one`, `div_lt_ceil_two_pow_sub_one_div`,
     `deletion_exponent_lt_ceil_exponent`, `mul_ceil_sub_one_lt_two_pow_sub_one`,
     `exists_le_singleTuranNumber_boxHypergraph_ceil`,
     `rpow_isBigO_singleTuranNumber_boxHypergraph_ceil`,
     `rpow_isBigO_singleTuranNumber_boxHypergraph_two`, and
     `rpow_isBigO_singleTuranNumber_boxHypergraph_three`.

## Main declarations

- `Papers.arxiv_2011_09024.exists_cleanedHypergraph_card_edges_ge`,
  `singleTuranNumber_boxHypergraph_mul_pow_ge`, `singleTuranNumber_boxHypergraph_mono`,
  `exists_boxFree_prime_subsequence_asymptotic`, `exists_le_singleTuranNumber_boxHypergraph`,
  `rpow_isBigO_singleTuranNumber_boxHypergraph`
- `Papers.arxiv_2011_09024.not_dvd_two_pow_sub_one`,
  `div_lt_ceil_two_pow_sub_one_div`, `deletion_exponent_lt_ceil_exponent`,
  `mul_ceil_sub_one_lt_two_pow_sub_one`, `exists_le_singleTuranNumber_boxHypergraph_ceil`,
  `rpow_isBigO_singleTuranNumber_boxHypergraph_ceil`,
  `rpow_isBigO_singleTuranNumber_boxHypergraph_two`,
  `rpow_isBigO_singleTuranNumber_boxHypergraph_three`

## Source correspondence

- `pohoata2021_v3.tex` (`arXiv:2011.09024v3`):
  - Section 1 (`lines 141–146`, Theorem 2): `exists_le_singleTuranNumber_boxHypergraph`,
    `rpow_isBigO_singleTuranNumber_boxHypergraph`, `exists_boxFree_prime_subsequence_asymptotic`.
  - Section 1 (`lines 148–163`, Corollary 1): `not_dvd_two_pow_sub_one`,
    `div_lt_ceil_two_pow_sub_one_div`, `deletion_exponent_lt_ceil_exponent`,
    `mul_ceil_sub_one_lt_two_pow_sub_one`, `exists_le_singleTuranNumber_boxHypergraph_ceil`,
    `rpow_isBigO_singleTuranNumber_boxHypergraph_ceil`,
    `rpow_isBigO_singleTuranNumber_boxHypergraph_two`,
    `rpow_isBigO_singleTuranNumber_boxHypergraph_three`.
  - Section 2.2 (`lines 323–337`): `exists_cleanedHypergraph_card_edges_ge`,
    `singleTuranNumber_boxHypergraph_mul_pow_ge`.
-/

public section

namespace Papers.arxiv_2011_09024

open Finset Filter Asymptotics
open TauCeti TauCeti.UniformHypergraph
open scoped Papers.arxiv_2011_09024

/-! ### 1. Prime-Power Existence, Asymptotics, and Main Theorem (Theorem 2) -/

section MainTheorem

/-- First-moment existence over any finite field `F`: there exists an `r`-tuple `T` of multilinear
forms whose box-free hypergraph `cleanedHypergraph T` has at least
`𝔼[|ℰ(T)|] - (|F| - 1)⁻¹ ^ d * 𝔼[|ℱ(T)|]` hyperedges. -/
theorem exists_cleanedHypergraph_card_edges_ge {d r s : ℕ} (hr : 1 ≤ r)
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

/-- Prime-power lower bound on the Turán number of `boxHypergraph d` at `n = d * |F| ^ s`. -/
theorem singleTuranNumber_boxHypergraph_mul_pow_ge {d r s : ℕ} (hr : 1 ≤ r)
    (F : Type*) [Field F] [Fintype F] :
    ((Fintype.card F ^ s - 1 : ℕ) : ℝ) ^ d / (Fintype.card F : ℝ) ^ r -
        ((Fintype.card F - 1 : ℕ) : ℝ)⁻¹ ^ d *
          (((Fintype.card F ^ s - 1 : ℕ) : ℝ) *
            ((Fintype.card F ^ s - Fintype.card F : ℕ) : ℝ)) ^ d /
          (Fintype.card F : ℝ) ^ (2 ^ d * r) ≤
      (singleTuranNumber (boxHypergraph d) (d * Fintype.card F ^ s) : ℝ) := by
  classical
  obtain ⟨T, hT⟩ := exists_cleanedHypergraph_card_edges_ge (d := d) (s := s) hr F
  refine hT.trans ?_
  have hfree := card_edges_le_singleTuranNumber_of_fintype
    (not_embeds_boxHypergraph_cleanedHypergraph T)
  have hcard : Fintype.card (Fin d × (Fin s → F)) = d * Fintype.card F ^ s := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [hcard] at hfree; exact_mod_cast hfree

/-- The Turán number `singleTuranNumber (boxHypergraph d) n` is monotone in `n`. -/
theorem singleTuranNumber_boxHypergraph_mono {d m n : ℕ} (hmn : m ≤ n) :
    singleTuranNumber (boxHypergraph d) m ≤ singleTuranNumber (boxHypergraph d) n := by
  have hnot_empty : ¬ (boxHypergraph d).Embeds (empty d (Fin m)) := by
    rw [boxHypergraph_def, embeds_completeMultipartite_iff]
    rintro ⟨f, -, hf⟩; simpa using hf fun _ ↦ 0
  obtain ⟨H, hH_free, hH_card⟩ := exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty
  let ι : Fin m ↪ Fin n := Fin.castLEEmb hmn
  let H' : UniformHypergraph d (Fin n) :=
    { edges := H.edges.image fun e ↦ e.map ι
      edge_card := fun _ he ↦ by
        rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
        rw [Finset.card_map]; exact H.edge_card e₀ he₀ }
  have hH'_card : #H'.edges = #H.edges := Finset.card_image_of_injective _ (Finset.map_injective ι)
  have hH'_free : ¬ (boxHypergraph d).Embeds H' := by
    rw [boxHypergraph_def, embeds_completeMultipartite_iff] at hH_free ⊢
    rintro ⟨f, hf_inj, hf_edges⟩
    have hlt : ∀ p : Σ _ : Fin d, Fin 2, (f p).val < m := by
      rintro ⟨i, b⟩
      let g : Fin d → Fin 2 := fun k ↦ if k = i then b else 0
      rcases Finset.mem_image.mp (hf_edges g) with ⟨e₀, -, he₀⟩
      have hmem : f ⟨i, b⟩ ∈ e₀.map ι :=
        he₀ ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [g]⟩
      rcases Finset.mem_map.mp hmem with ⟨x, -, hx⟩; exact hx ▸ x.isLt
    let f₀ : (Σ _ : Fin d, Fin 2) → Fin m := fun p ↦ ⟨(f p).val, hlt p⟩
    have hf₀_comp : ∀ p, ι (f₀ p) = f p := fun _ ↦ Fin.ext rfl
    refine hH_free
      ⟨f₀, fun p₁ p₂ h ↦ hf_inj (by rw [← hf₀_comp p₁, ← hf₀_comp p₂, h]), fun g ↦ ?_⟩
    rcases Finset.mem_image.mp (hf_edges g) with ⟨e₀, he₀, hEq⟩
    have hmap_eq : (Finset.univ.image fun i : Fin d ↦ f₀ ⟨i, g i⟩).map ι = e₀.map ι := by
      rw [hEq]; ext y; simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨i, rfl⟩, hy⟩ ↦ ⟨i, hy ▸ hf₀_comp _⟩,
        fun ⟨i, hy⟩ ↦ ⟨f₀ ⟨i, g i⟩, ⟨i, rfl⟩, hy ▸ hf₀_comp _⟩⟩
    rwa [Finset.map_injective ι hmap_eq]
  rw [← hH_card, ← hH'_card]; exact card_edges_le_singleTuranNumber hH'_free

private lemma quantitative_expect_diff_ge {d r s q : ℕ} (hs : 1 ≤ s)
    (hcond : d * (s - 1) < (2 ^ d - 1) * r) (hq : 2 ≤ q) :
    (1 - ((d : ℝ) + (2 : ℝ) ^ d) / (q : ℝ)) * ((q : ℝ) ^ (d * s) / (q : ℝ) ^ r) ≤
      ((q ^ s - 1 : ℕ) : ℝ) ^ d / (q : ℝ) ^ r -
        ((q - 1 : ℕ) : ℝ)⁻¹ ^ d *
          (((q ^ s - 1 : ℕ) : ℝ) * ((q ^ s - q : ℕ) : ℝ)) ^ d / (q : ℝ) ^ (2 ^ d * r) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pow_pos : (0 : ℝ) < (q : ℝ) ^ s := pow_pos hq_pos s
  have hqs_ge : q ≤ q ^ s := Nat.le_self_pow (by omega : s ≠ 0) q
  have h1_le_qs : 1 ≤ q ^ s := le_trans (by omega : 1 ≤ q) hqs_ge
  have hinv_le1 : 1 / (q : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ q)) hq_pos.le
  have h1_sub_le : 1 - 1 / (q : ℝ) ≤ ((q ^ s - 1 : ℕ) : ℝ) / (q : ℝ) ^ s := by
    rw [Nat.cast_sub h1_le_qs, Nat.cast_pow, Nat.cast_one, sub_div, div_self hq_pow_pos.ne']
    have hle : (q : ℝ) ≤ (q : ℝ) ^ s := by exact_mod_cast hqs_ge
    gcongr
  have hbern : 1 - (d : ℝ) / (q : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ d := by
    have h := one_add_mul_le_pow (a := -(1 / (q : ℝ))) (by linarith) d
    rw [show 1 - (d : ℝ) / (q : ℝ) = 1 + (d : ℝ) * -(1 / (q : ℝ)) by ring,
      show 1 - 1 / (q : ℝ) = 1 + -(1 / (q : ℝ)) by ring]; exact h
  have hfirst : (1 - (d : ℝ) / (q : ℝ)) * ((q : ℝ) ^ (d * s) / (q : ℝ) ^ r) ≤
      ((q ^ s - 1 : ℕ) : ℝ) ^ d / (q : ℝ) ^ r := by
    have hpow := hbern.trans (pow_le_pow_left₀ (by linarith) h1_sub_le d)
    refine (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq ?_
    rw [div_pow, ← pow_mul, mul_comm s d]; field_simp [hq_pos.ne']
  have hinv_le : ((q - 1 : ℕ) : ℝ)⁻¹ ≤ 2 / (q : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hq1_pos hq_pos, one_mul]
    exact_mod_cast (by omega : q ≤ 2 * (q - 1))
  have hnum1 : ((q ^ s - 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ s := by exact_mod_cast Nat.sub_le (q ^ s) 1
  have hnum2 : ((q ^ s - q : ℕ) : ℝ) ≤ (q : ℝ) ^ s := by exact_mod_cast Nat.sub_le (q ^ s) q
  have hsecond : ((q - 1 : ℕ) : ℝ)⁻¹ ^ d *
      (((q ^ s - 1 : ℕ) : ℝ) * ((q ^ s - q : ℕ) : ℝ)) ^ d / (q : ℝ) ^ (2 ^ d * r) ≤
      ((2 : ℝ) ^ d / (q : ℝ)) * ((q : ℝ) ^ (d * s) / (q : ℝ) ^ r) := by
    have hgap : 2 * d * s + r + 1 ≤ d * s + 2 ^ d * r + d := by
      have hds : d * (s - 1) + d = d * s := by
        rw [show d * (s - 1) + d = d * (s - 1 + 1) by ring, Nat.sub_add_cancel hs]
      have h2r : (2 ^ d - 1) * r + r = 2 ^ d * r := by
        rw [show (2 ^ d - 1) * r + r = (2 ^ d - 1 + 1) * r by ring,
          Nat.sub_add_cancel Nat.one_le_two_pow]
      have h2ds : 2 * d * s = d * s + d * s := by ring
      omega
    have hpow_step : (q : ℝ) ^ (2 * d * s + r + 1) ≤ (q : ℝ) ^ (d * s + 2 ^ d * r + d) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hgap
    have hmain : ((q - 1 : ℕ) : ℝ)⁻¹ ^ d *
        (((q ^ s - 1 : ℕ) : ℝ) * ((q ^ s - q : ℕ) : ℝ)) ^ d ≤
        (2 / (q : ℝ)) ^ d * ((q : ℝ) ^ s * (q : ℝ) ^ s) ^ d := by gcongr
    have hLHS : (2 / (q : ℝ)) ^ d * ((q : ℝ) ^ s * (q : ℝ) ^ s) ^ d / (q : ℝ) ^ (2 ^ d * r) =
        (2 : ℝ) ^ d * (q : ℝ) ^ (2 * d * s) / ((q : ℝ) ^ d * (q : ℝ) ^ (2 ^ d * r)) := by
      rw [div_pow, ← pow_add, ← pow_mul, show (s + s) * d = 2 * d * s by ring]
      field_simp [hq_pos.ne']
    refine (div_le_div_of_nonneg_right hmain (by positivity)).trans ?_
    rw [hLHS, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2 : ℝ) ^ d * (q : ℝ) ^ (2 * d * s) * ((q : ℝ) * (q : ℝ) ^ r)
        = (2 : ℝ) ^ d * (q : ℝ) ^ (2 * d * s + r + 1) := by rw [pow_add, pow_add, pow_one]; ring
      _ ≤ (2 : ℝ) ^ d * (q : ℝ) ^ (d * s + 2 ^ d * r + d) := by gcongr
      _ = (2 : ℝ) ^ d * (q : ℝ) ^ (d * s) * ((q : ℝ) ^ d * (q : ℝ) ^ (2 ^ d * r)) := by
            rw [pow_add, pow_add]; ring
  have hcombine : (1 - ((d : ℝ) + (2 : ℝ) ^ d) / (q : ℝ)) * ((q : ℝ) ^ (d * s) / (q : ℝ) ^ r) =
      (1 - (d : ℝ) / (q : ℝ)) * ((q : ℝ) ^ (d * s) / (q : ℝ) ^ r) -
        ((2 : ℝ) ^ d / (q : ℝ)) * ((q : ℝ) ^ (d * s) / (q : ℝ) ^ r) := by ring
  linarith

private lemma pow_div_pow_eq_const_mul_rpow {d r s q : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (hq : 1 ≤ q) :
    (q : ℝ) ^ (d * s) / (q : ℝ) ^ r =
      (d : ℝ) ^ ((r : ℝ) / (s : ℝ) - (d : ℝ)) *
        ((d * q ^ s : ℕ) : ℝ) ^ ((d : ℝ) - (r : ℝ) / (s : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow hd_pos.le (by positivity),
    ← Real.rpow_natCast (q : ℝ) s, ← Real.rpow_mul hq_pos.le, ← mul_assoc,
    ← Real.rpow_add hd_pos,
    show ((r : ℝ) / (s : ℝ) - (d : ℝ)) + ((d : ℝ) - (r : ℝ) / (s : ℝ)) = 0 by ring,
    Real.rpow_zero, one_mul,
    show (s : ℝ) * ((d : ℝ) - (r : ℝ) / (s : ℝ)) = ((d * s : ℕ) : ℝ) - (r : ℝ) by
      rw [Nat.cast_mul]; field_simp [hs_pos.ne'],
    Real.rpow_sub hq_pos, Real.rpow_natCast, Real.rpow_natCast]

/-- Prime-subsequence asymptotic constant: for `d ≥ 2`, `r ≥ 1`, `s ≥ 1` with
`d * (s - 1) < (2 ^ d - 1) * r` and every `ε > 0`, for all sufficiently large primes `q` there
exists a `K^{(d)}_{2, …, 2}`-free `d`-uniform hypergraph on `n = d * q ^ s` vertices with at least
`(1 - ε) * d ^ (r / s - d) * n ^ (d - r / s)` hyperedges. -/
theorem exists_boxFree_prime_subsequence_asymptotic
    {d r s : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hcond : d * (s - 1) < (2 ^ d - 1) * r) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, q.Prime →
      ∃ H : UniformHypergraph d (Fin (d * q ^ s)),
        ¬ (boxHypergraph d).Embeds H ∧
        (1 - ε) * (d : ℝ) ^ ((r : ℝ) / (s : ℝ) - (d : ℝ)) *
            ((d * q ^ s : ℕ) : ℝ) ^ ((d : ℝ) - (r : ℝ) / (s : ℝ)) ≤
          (#H.edges : ℝ) := by
  refine ⟨max 2 (Nat.ceil (((d : ℝ) + (2 : ℝ) ^ d) / ε)), fun q hq hprime ↦ ?_⟩
  let _ : Fact q.Prime := ⟨hprime⟩
  have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
  have hq_ge : ((d : ℝ) + (2 : ℝ) ^ d) / ε ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hq)
  have hdiv_le : ((d : ℝ) + (2 : ℝ) ^ d) / (q : ℝ) ≤ ε :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < q)).mpr (by linarith [(div_le_iff₀ hε).mp hq_ge])
  obtain ⟨T, hT⟩ := exists_cleanedHypergraph_card_edges_ge (d := d) (s := s) hr (ZMod q)
  rw [ZMod.card q] at hT
  have hcard : Fintype.card (Fin d × (Fin s → ZMod q)) = d * q ^ s := by
    simp [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  let e : Fin d × (Fin s → ZMod q) ≃ Fin (d * q ^ s) := Fintype.equivFinOfCardEq hcard
  refine ⟨(cleanedHypergraph T).mapEquiv e, fun hemb ↦ ?_, ?_⟩
  · rcases embeds_iff.mp hemb with ⟨f, hf⟩
    exact not_embeds_boxHypergraph_cleanedHypergraph T
      ((((cleanedHypergraph T).isoMapEquiv e).symm.isInducedEmbed.isEmbed).comp hf).embeds
  · rw [card_edges_mapEquiv, mul_assoc,
      ← pow_div_pow_eq_const_mul_rpow (by omega : 1 ≤ d) hs (by omega : 1 ≤ q)]
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
      ((quantitative_expect_diff_ge hs hcond hq2).trans hT)

/-- Explicit lower bound for the Erdős box problem: for `d ≥ 2`, `r ≥ 1`, `s ≥ 1` with
`d * (s - 1) < (2 ^ d - 1) * r`, there exist `c > 0` and `N : ℕ` such that
`c * n ^ (d - r / s) ≤ singleTuranNumber (boxHypergraph d) n` for all `n ≥ N`. -/
theorem exists_le_singleTuranNumber_boxHypergraph
    {d r s : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hcond : d * (s - 1) < (2 ^ d - 1) * r) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (n : ℝ) ^ ((d : ℝ) - (r : ℝ) / (s : ℝ)) ≤
        (singleTuranNumber (boxHypergraph d) n : ℝ) := by
  let α : ℝ := (d : ℝ) - (r : ℝ) / (s : ℝ)
  let Q : ℕ := max 2 (2 * (d + 2 ^ d))
  let c₀ : ℝ := min 1 ((2 : ℝ) ^ (-((s : ℝ) * α)))
  let c : ℝ := (1 / 2) * (d : ℝ) ^ ((r : ℝ) / (s : ℝ) - (d : ℝ)) * c₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hc_pos : 0 < c := mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hd_pos _))
    (lt_min one_pos (Real.rpow_pos_of_pos two_pos _))
  refine ⟨c, hc_pos, d * (2 * Q) ^ s, fun n hn ↦ ?_⟩
  let x : ℝ := ((n : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / (s : ℝ))
  have hx_pow : x ^ s = (n : ℝ) / (d : ℝ) := by
    rw [← Real.rpow_natCast x s, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) / (d : ℝ)),
      one_div_mul_cancel hs_pos.ne', Real.rpow_one]
  have hx_ge : (2 * Q : ℝ) ≤ x := by
    have hnd : ((2 * Q : ℕ) : ℝ) ^ s ≤ (n : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have hcast : ((d * (2 * Q) ^ s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simpa [Nat.cast_mul, Nat.cast_pow, mul_comm] using hcast
    have hrpow := Real.rpow_le_rpow (by positivity) hnd (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))
    rw [← Real.rpow_natCast ((2 * Q : ℕ) : ℝ) s, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hs_pos.ne', Real.rpow_one] at hrpow
    simpa [x, one_div, Nat.cast_mul, Nat.cast_ofNat] using hrpow
  let M : ℕ := ⌊x / 2⌋₊
  have hQM : Q ≤ M := Nat.le_floor (by linarith)
  have hQ2 : 2 ≤ Q := le_max_left _ _
  obtain ⟨q, hq_prime, hMq, hq2M⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  let _ : Fact q.Prime := ⟨hq_prime⟩
  have hq_le_x : (q : ℝ) ≤ x := by
    have h1 : (q : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hq2M
    have h2 : (M : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
    linarith
  have hx_le_2q : x ≤ 2 * (q : ℝ) := by
    have h1 : x / 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one (x / 2)
    have h2 : (M : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hMq
    linarith
  have hm_le_n : d * q ^ s ≤ n := by
    have hpow := hx_pow ▸ pow_le_pow_left₀ (by positivity) hq_le_x s
    exact_mod_cast (by rw [Nat.cast_mul, Nat.cast_pow]; linarith [(le_div_iff₀ hd_pos).mp hpow] :
      ((d * q ^ s : ℕ) : ℝ) ≤ (n : ℝ))
  have hn_le_2m : (n : ℝ) ≤ (2 : ℝ) ^ s * ((d * q ^ s : ℕ) : ℝ) := by
    have hmul := (div_le_iff₀ hd_pos).mp (hx_pow ▸ pow_le_pow_left₀ (by positivity) hx_le_2q s)
    rw [mul_pow] at hmul; rw [Nat.cast_mul, Nat.cast_pow]; linarith
  have hm_pos : (0 : ℝ) < ((d * q ^ s : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (pow_pos (by omega) s))
  have hcomp : c₀ * (n : ℝ) ^ α ≤ ((d * q ^ s : ℕ) : ℝ) ^ α := by
    rcases le_total 0 α with hα | hα
    · have hdiv : (n : ℝ) / (2 : ℝ) ^ s ≤ ((d * q ^ s : ℕ) : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hscale : (2 : ℝ) ^ (-((s : ℝ) * α)) * (n : ℝ) ^ α = ((n : ℝ) / (2 : ℝ) ^ s) ^ α := by
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) s,
          ← Real.rpow_mul two_pos.le, Real.rpow_neg two_pos.le, inv_mul_eq_div]
      exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        hscale).trans (Real.rpow_le_rpow (by positivity) hdiv hα)
    · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
        (one_mul _)).trans (Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hm_le_n) hα)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - ((d : ℝ) + (2 : ℝ) ^ d) / (q : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_ge : 2 * ((d : ℝ) + (2 : ℝ) ^ d) ≤ (q : ℝ) := by
      have hQq : Q ≤ q := by omega
      exact_mod_cast le_trans (le_max_right 2 (2 * (d + 2 ^ d))) hQq
    have hdiv : ((d : ℝ) + (2 : ℝ) ^ d) / (q : ℝ) ≤ 1 / 2 :=
      (div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    linarith
  have hprime_lb := singleTuranNumber_boxHypergraph_mul_pow_ge (d := d) (s := s) hr (ZMod q)
  rw [ZMod.card q] at hprime_lb
  have hmono : (singleTuranNumber (boxHypergraph d) (d * q ^ s) : ℝ) ≤
      (singleTuranNumber (boxHypergraph d) n : ℝ) := by
    exact_mod_cast singleTuranNumber_boxHypergraph_mono hm_le_n
  calc c * (n : ℝ) ^ α
      = (1 / 2) * (d : ℝ) ^ ((r : ℝ) / (s : ℝ) - (d : ℝ)) * (c₀ * (n : ℝ) ^ α) := by
          dsimp only [c]; ring
    _ ≤ (1 / 2) * (d : ℝ) ^ ((r : ℝ) / (s : ℝ) - (d : ℝ)) * ((d * q ^ s : ℕ) : ℝ) ^ α := by gcongr
    _ = (1 / 2) * ((q : ℝ) ^ (d * s) / (q : ℝ) ^ r) := by
          rw [mul_assoc,
            ← pow_div_pow_eq_const_mul_rpow (by omega : 1 ≤ d) hs (by omega : 1 ≤ q)]
    _ ≤ (1 - ((d : ℝ) + (2 : ℝ) ^ d) / (q : ℝ)) * ((q : ℝ) ^ (d * s) / (q : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ ≤ (singleTuranNumber (boxHypergraph d) (d * q ^ s) : ℝ) :=
          (quantitative_expect_diff_ge hs hcond (by omega)).trans hprime_lb
    _ ≤ (singleTuranNumber (boxHypergraph d) n : ℝ) := hmono

/-- Asymptotic `Ω` lower bound for the Erdős box problem: for `d ≥ 2`, `r ≥ 1`, `s ≥ 1` with
`d * (s - 1) < (2 ^ d - 1) * r`, `ex_d(n, K^{(d)}_{2, …, 2}) = Ω(n ^ (d - r / s))`. -/
theorem rpow_isBigO_singleTuranNumber_boxHypergraph
    {d r s : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hcond : d * (s - 1) < (2 ^ d - 1) * r) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) - (r : ℝ) / (s : ℝ))) =O[Filter.atTop]
      fun n : ℕ ↦ (singleTuranNumber (boxHypergraph d) n : ℝ) := by
  obtain ⟨c, hc_pos, N, hN⟩ := exists_le_singleTuranNumber_boxHypergraph hd hr hs hcond
  rw [Asymptotics.isBigO_iff]
  refine ⟨c⁻¹, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc (n : ℝ) ^ ((d : ℝ) - (r : ℝ) / (s : ℝ))
      = c⁻¹ * (c * (n : ℝ) ^ ((d : ℝ) - (r : ℝ) / (s : ℝ))) := by field_simp [hc_pos.ne']
    _ ≤ c⁻¹ * (singleTuranNumber (boxHypergraph d) n : ℝ) :=
        mul_le_mul_of_nonneg_left (hN n hn) (inv_nonneg.mpr hc_pos.le)

end MainTheorem

/-! ### 2. Divisibility Obstruction and Corollary 1 -/

section CeilingCorollary

/-- For every integer `d ≥ 2`, `d` never divides `2 ^ d - 1`. -/
theorem not_dvd_two_pow_sub_one {d : ℕ} (hd : 2 ≤ d) : ¬ (d ∣ 2 ^ d - 1) := by
  intro hdvd
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ 2 ^ d - 1 := dvd_trans (Nat.minFac_dvd d) hdvd
  have hp_ne_two : p ≠ 2 := by
    intro hp2; rw [hp2] at hp_dvd
    have hsub : 2 ∣ 2 ^ d - (2 ^ d - 1) := Nat.dvd_sub (dvd_pow_self 2 (by omega)) hp_dvd
    have h1 : 2 ^ d - (2 ^ d - 1) = 1 := by have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; omega
    rw [h1] at hsub; exact Nat.not_dvd_of_pos_of_lt one_pos (by norm_num) hsub
  let _ : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    have := hp.two_le; omega
  have hpow_d : (2 : ZMod p) ^ d = 1 := by
    have h0 : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hkd : orderOf (2 : ZMod p) ∣ d := orderOf_dvd_of_pow_eq_one hpow_d
  have hkp : orderOf (2 : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2_ne)
  have hgcd : Nat.gcd d (p - 1) = 1 := by
    by_contra hne
    let g := Nat.gcd d (p - 1)
    have hq_prime := Nat.minFac_prime hne; have hqg := Nat.minFac_dvd g
    have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
    have hq_lt_p : g.minFac < p := lt_of_le_of_lt
      (Nat.le_of_dvd hp1_pos (dvd_trans hqg (Nat.gcd_dvd_right d (p - 1)))) (by omega)
    have hp_le_q : p ≤ g.minFac :=
      Nat.minFac_le_of_dvd hq_prime.two_le (dvd_trans hqg (Nat.gcd_dvd_left d (p - 1)))
    omega
  have hk_dvd1 : orderOf (2 : ZMod p) ∣ 1 := by
    have h := Nat.dvd_gcd hkd hkp; rwa [hgcd] at h
  have h21 : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hk_dvd1)
  have h10 : (1 : ZMod p) = 0 := by
    have : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h21; norm_num at this
  exact one_ne_zero h10

private lemma one_le_ceil_two_pow_sub_one_div {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ ⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ := by
  have h2d : 2 ≤ 2 ^ d := le_trans hd (Nat.lt_two_pow_self (n := d)).le
  have : 0 < 2 ^ d - 1 := by omega
  exact Nat.ceil_pos.mpr (by positivity)

/-- Strict gain over the probabilistic deletion denominator: for every `d ≥ 2`,
`(2 ^ d - 1) / d < ⌈(2 ^ d - 1) / d⌉₊`. -/
theorem div_lt_ceil_two_pow_sub_one_div {d : ℕ} (hd : 2 ≤ d) :
    ((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ) < (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ : ℝ) := by
  refine lt_of_le_of_ne (Nat.le_ceil _) fun heq ↦ not_dvd_two_pow_sub_one hd ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hmul : ((2 ^ d - 1 : ℕ) : ℝ) = ((d * ⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ : ℕ) : ℝ) := by
    rw [Nat.cast_mul, mul_comm, ← heq, div_mul_cancel₀ _ hd_pos.ne']
  exact ⟨⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊, by exact_mod_cast hmul⟩

/-- For every `d ≥ 2`, the ceiling exponent strictly improves upon the probabilistic deletion
exponent: `d - d / (2 ^ d - 1) < d - ⌈(2 ^ d - 1) / d⌉₊⁻¹`. -/
theorem deletion_exponent_lt_ceil_exponent {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) - (d : ℝ) / ((2 ^ d - 1 : ℕ) : ℝ) <
      (d : ℝ) - (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ : ℝ)⁻¹ := by
  have h2d : 2 ≤ 2 ^ d := le_trans hd (Nat.lt_two_pow_self (n := d)).le
  have hnum : 0 < 2 ^ d - 1 := by omega
  have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < ((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ))
    (div_lt_ceil_two_pow_sub_one_div hd)
  rw [inv_div] at hinv; linarith

/-- The parameter choice `r = 1`, `s = ⌈(2 ^ d - 1) / d⌉₊` satisfies `d * (s - 1) < 2 ^ d - 1`
for every `d ≥ 2`. -/
theorem mul_ceil_sub_one_lt_two_pow_sub_one {d : ℕ} (hd : 2 ≤ d) :
    d * (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ - 1) < 2 ^ d - 1 := by
  have h2d : 2 ≤ 2 ^ d := le_trans hd (Nat.lt_two_pow_self (n := d)).le
  have hx_nonneg : (0 : ℝ) ≤ ((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ) := by positivity
  have hsub : ((⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ - 1 : ℕ) : ℝ) <
      ((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ) := by
    rw [Nat.cast_sub (one_le_ceil_two_pow_sub_one_div hd), Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hx_nonneg]
  have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))).mp hsub
  have hcast : ((d * (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ - 1) : ℕ) : ℝ) <
      ((2 ^ d - 1 : ℕ) : ℝ) := by rw [Nat.cast_mul, mul_comm]; exact hmul
  exact_mod_cast hcast

/-- Explicit ceiling lower bound for the Erdős box problem: for every `d ≥ 2`, there exist
`c > 0` and `N : ℕ` such that `c * n ^ (d - ⌈(2 ^ d - 1) / d⌉₊⁻¹) ≤ ex_d(n, K^{(d)}_{2, …, 2})`
for all `n ≥ N`. -/
theorem exists_le_singleTuranNumber_boxHypergraph_ceil {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (n : ℝ) ^ ((d : ℝ) - (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ : ℝ)⁻¹) ≤
        (singleTuranNumber (boxHypergraph d) n : ℝ) := by
  have hcond : d * (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ - 1) < (2 ^ d - 1) * 1 := by
    simpa using mul_ceil_sub_one_lt_two_pow_sub_one hd
  simpa [one_div] using exists_le_singleTuranNumber_boxHypergraph hd le_rfl
    (one_le_ceil_two_pow_sub_one_div hd) hcond

/-- Asymptotic `Ω` ceiling lower bound for the Erdős box problem: for every `d ≥ 2`,
`ex_d(n, K^{(d)}_{2, …, 2}) = Ω(n ^ (d - ⌈(2 ^ d - 1) / d⌉₊⁻¹))`. -/
theorem rpow_isBigO_singleTuranNumber_boxHypergraph_ceil {d : ℕ} (hd : 2 ≤ d) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) - (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ : ℝ)⁻¹))
      =O[Filter.atTop]
      fun n : ℕ ↦ (singleTuranNumber (boxHypergraph d) n : ℝ) := by
  have hcond : d * (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ - 1) < (2 ^ d - 1) * 1 := by
    simpa using mul_ceil_sub_one_lt_two_pow_sub_one hd
  simpa [one_div] using rpow_isBigO_singleTuranNumber_boxHypergraph hd le_rfl
    (one_le_ceil_two_pow_sub_one_div hd) hcond

/-- Specialization to `d = 2`: `ex_2(n, K_{2, 2}) = Ω(n ^ (3 / 2))`. -/
theorem rpow_isBigO_singleTuranNumber_boxHypergraph_two :
    (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2)) =O[Filter.atTop]
      fun n : ℕ ↦ (singleTuranNumber (boxHypergraph 2) n : ℝ) := by
  have hexp : ((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 := by norm_num
  simpa only [hexp] using rpow_isBigO_singleTuranNumber_boxHypergraph (d := 2) (r := 1) (s := 2)
    le_rfl le_rfl (by omega) (by decide)

/-- Specialization to `d = 3` (recovering Katz–Krop–Maggioni):
`ex_3(n, K^{(3)}_{2, 2, 2}) = Ω(n ^ (8 / 3))`. -/
theorem rpow_isBigO_singleTuranNumber_boxHypergraph_three :
    (fun n : ℕ ↦ (n : ℝ) ^ ((8 : ℝ) / 3)) =O[Filter.atTop]
      fun n : ℕ ↦ (singleTuranNumber (boxHypergraph 3) n : ℝ) := by
  have hexp : ((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = (8 : ℝ) / 3 := by norm_num
  simpa only [hexp] using rpow_isBigO_singleTuranNumber_boxHypergraph (d := 3) (r := 1) (s := 3)
    (by omega) le_rfl (by omega) (by decide)

end CeilingCorollary

end Papers.arxiv_2011_09024
