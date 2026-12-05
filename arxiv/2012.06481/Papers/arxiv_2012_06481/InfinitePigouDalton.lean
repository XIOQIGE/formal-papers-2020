module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram S. Dubey, Giorgio Laguzzi, "Equitable
   preference relations on infinite utility streams", arXiv:2012.06481 (v1),
   https://arxiv.org/abs/2012.06481. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2012_06481.InfiniteEquityHelpers
public import Papers.arxiv_2012_06481.MonotoneInvariance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TFAE

/-!
# Generalized Pigou-Dalton Counterexamples, Repairs, and Unbounded Pairings

Formalization of the GPD/IPD cardinality-threshold counterexamples and equal-step repairs for
Theorems 2 and 3, together with the unbounded-pairing half of Remark 2 (`\label{R2}`), from
Ram S. Dubey and Giorgio Laguzzi, *"Equitable preference relations on infinite utility streams"*
(`arXiv:2012.06481v1`).

## Main declarations

- `Papers.«arxiv-2012.06481».theorem2_ipd_counterexample`,
  `Papers.«arxiv-2012.06481».theorem3_ipd_counterexample`: counterexamples `{1, 2, 4, 8, 16, 32}`
  and `{1, 2, 4, 8, 16, 32, 64, 128}` showing that `|Y| ≤ 5` (resp. `|Y| ≤ 7`) is not necessary
  for GPD/IPD representability on arbitrary domains.
- `Papers.«arxiv-2012.06481».theorem2_ipd_tfae`, `theorem3_ipd_tfae`: repaired equivalences under
  explicit equal-step 6-tuple (resp. 8-tuple) hypotheses.
- `Papers.«arxiv-2012.06481».remark2_unbounded_pairing_exists`: existence of unbounded cross-set
  pairing functions between arbitrary disjoint infinite subsets of `ℕ`, instantiated on the
  factorial-block sets `boldI ∩ even` and `(boldL (2/3) ∩ boldU (1/3)) ∩ even`.

## Source correspondence

- `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`):
  - Section 4 (line 709): claimed analogy for GPD/IPD in Section 4.2.
  - Section 4.2 & Section 5 (lines 876–880, 984–988): Remark `\label{R2}` on unbounded pairing
    functions.

## Formalization notes

- **GPD/IPD analogues of Theorems `\label{T2}` and `\label{T3}` (`arXiv:2012.06481v1`, line
  709)**: Section 4 asserts that analogous results hold for `GPD` and `IPD` via monotone invariance
  (Lemma `\label{L1}`). Because `IsGPDPair` requires equal additive transfers
  `(y i : ℝ) + ε = x i` and `(x (α i) : ℝ) = y (α i) - ε`, it is not preserved by arbitrary
  strictly monotone maps. On `Y₆ = {1, 2, 4, 8, 16, 32}` (`Y₆.Finite`, `Y₆.ncard = 6`) and
  `Y₈ = {1, 2, 4, 8, 16, 32, 64, 128}` (`Y₈.Finite`, `Y₈.ncard = 8`), no four elements satisfy
  `u₁ < u₂ < u₃ < u₄` with `u₁ + u₄ = u₂ + u₃`, so `W ≡ 0` satisfies `IsGPDSWF`, `IsIPDSWF`, and
  `IsMonoSWF` (`theorem2_ipd_counterexample`, `theorem3_ipd_counterexample`). Requiring an
  equal-step 6-tuple `b - a = d - c = f - e` (resp. 8-tuple `b - a = d - c = f - e = h - g`)
  when exceeding the cardinality bound repairs `theorem2_ipd_tfae` and `theorem3_ipd_tfae`.
-/

public section

namespace Papers.arxiv_2012_06481

section PigouDaltonThresholds

private def pow2FinDomain (k : ℕ) : Set ℝ :=
  (fun n : ℕ ↦ (2 : ℝ) ^ n) '' ↑(Finset.range k)

private lemma pow2FinDomain_ncard (k : ℕ) : (pow2FinDomain k).ncard = k := by
  have hinj : Function.Injective (fun n : ℕ ↦ (2 : ℝ) ^ n) :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
  rw [pow2FinDomain, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
    Finset.card_range]

private lemma pow2_nat_no_gpd_quad {a b c d : ℕ}
    (hab : (2 : ℝ) ^ a < (2 : ℝ) ^ b) (hbc : (2 : ℝ) ^ b < (2 : ℝ) ^ c)
    (hcd : (2 : ℝ) ^ c < (2 : ℝ) ^ d)
    (hsum : (2 : ℝ) ^ a + (2 : ℝ) ^ d = (2 : ℝ) ^ b + (2 : ℝ) ^ c) : False := by
  have hlt : StrictMono (fun n : ℕ ↦ (2 : ℝ) ^ n) :=
    pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)
  have h1 : a < b := hlt.lt_iff_lt.mp hab
  have h2 : b < c := hlt.lt_iff_lt.mp hbc
  have h3 : c < d := hlt.lt_iff_lt.mp hcd
  have hsumN : 2 ^ a + 2 ^ d = 2 ^ b + 2 ^ c := by exact_mod_cast hsum
  have hbd : 2 ^ b ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcd1 : 2 ^ c ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hd2 : 2 ^ d = 4 * 2 ^ (d - 2) := by
    rw [show d = 2 + (d - 2) by omega, pow_add]; norm_num
  have hd1 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [show d = 1 + (d - 1) by omega, pow_add]; norm_num
  have h2a : 0 < 2 ^ a := Nat.two_pow_pos a
  omega

private lemma pow2_gpd_triple_absurd {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (u₀ v₀ v₁ u₁ : pow2FinDomain k)
    (h1 : (u₀ : ℝ) + ε = v₀) (h2 : (v₀ : ℝ) < v₁) (h3 : (v₁ : ℝ) = u₁ - ε) : False := by
  obtain ⟨a, _, ha⟩ := u₀.2
  obtain ⟨b, _, hb⟩ := v₀.2
  obtain ⟨c, _, hc⟩ := v₁.2
  obtain ⟨d, _, hd⟩ := u₁.2
  have ha' : (u₀ : ℝ) = (2 : ℝ) ^ a := ha.symm
  have hb' : (v₀ : ℝ) = (2 : ℝ) ^ b := hb.symm
  have hc' : (v₁ : ℝ) = (2 : ℝ) ^ c := hc.symm
  have hd' : (u₁ : ℝ) = (2 : ℝ) ^ d := hd.symm
  have hab' : (2 : ℝ) ^ a < (2 : ℝ) ^ b := by linarith
  have hbc' : (2 : ℝ) ^ b < (2 : ℝ) ^ c := by linarith
  have hcd' : (2 : ℝ) ^ c < (2 : ℝ) ^ d := by linarith
  have hsum : (2 : ℝ) ^ a + (2 : ℝ) ^ d = (2 : ℝ) ^ b + (2 : ℝ) ^ c := by linarith
  exact pow2_nat_no_gpd_quad hab' hbc' hcd' hsum

private lemma zero_swf_isGPDSWF_pow2 (k : ℕ) :
    IsGPDSWF (fun _ : ℕ → pow2FinDomain k ↦ (0 : ℝ)) := by
  intro x y ⟨α, ⟨i, hi⟩, hpair, _⟩
  exfalso
  rcases hpair i hi with ⟨ε, hε, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
  · exact pow2_gpd_triple_absurd hε (y i) (x i) (x (α.apply i hi)) (y (α.apply i hi)) h1 h2 h3
  · exact pow2_gpd_triple_absurd hε (y (α.apply i hi)) (x (α.apply i hi)) (x i) (y i) h1 h2 h3

/-- **Counterexample (Theorem 2 for GPD/IPD)**: On
`Y = {1, 2, 4, 8, 16, 32}`, `Y.Finite` and `Y.ncard = 6 > 5`, yet the constant SWF `W ≡ 0`
satisfies `IsGPDSWF W`, `IsIPDSWF W`, and `IsMonoSWF W`, refuting the unguarded GPD/IPD analogue of
Theorem 2 for arbitrary utility domains `Y ⊆ ℝ`. -/
theorem theorem2_ipd_counterexample :
    ∃ Y : Set ℝ, ¬ [∃ W : (ℕ → Y) → ℝ, IsGPDSWF W ∧ IsMonoSWF W,
      ∃ W : (ℕ → Y) → ℝ, IsIPDSWF W ∧ IsMonoSWF W,
      Y.Finite ∧ Y.ncard ≤ 5].TFAE := by
  refine ⟨pow2FinDomain 6, fun htfae ↦ ?_⟩
  have hex : ∃ W : (ℕ → pow2FinDomain 6) → ℝ, IsGPDSWF W ∧ IsMonoSWF W :=
    ⟨fun _ ↦ 0, zero_swf_isGPDSWF_pow2 6, fun _ _ _ ↦ le_rfl⟩
  have hle : (pow2FinDomain 6).Finite ∧ (pow2FinDomain 6).ncard ≤ 5 :=
    (htfae.out 1 3).mp hex
  have hcard := pow2FinDomain_ncard 6
  omega

/-- **Counterexample (Theorem 3 for GPD/IPD)**: On
`Y = {1, 2, 4, 8, 16, 32, 64, 128}`, `Y.Finite` and `Y.ncard = 8 > 7`, yet the constant SWF
`W ≡ 0` satisfies `IsGPDSWF W` and `IsIPDSWF W`, refuting the unguarded GPD/IPD analogue of
Theorem 3 for arbitrary utility domains `Y ⊆ ℝ`. -/
theorem theorem3_ipd_counterexample :
    ∃ Y : Set ℝ, ¬ [∃ W : (ℕ → Y) → ℝ, IsGPDSWF W,
      ∃ W : (ℕ → Y) → ℝ, IsIPDSWF W,
      Y.Finite ∧ Y.ncard ≤ 7].TFAE := by
  refine ⟨pow2FinDomain 8, fun htfae ↦ ?_⟩
  have hex : ∃ W : (ℕ → pow2FinDomain 8) → ℝ, IsGPDSWF W :=
    ⟨fun _ ↦ 0, zero_swf_isGPDSWF_pow2 8⟩
  have hle : (pow2FinDomain 8).Finite ∧ (pow2FinDomain 8).ncard ≤ 7 :=
    (htfae.out 1 3).mp hex
  have hcard := pow2FinDomain_ncard 8
  omega

/-- **Theorem 2 (Repaired GPD/IPD form, `\label{T2}`)**: When `Y ⊆ ℝ` contains an equal-step
6-tuple `a < b < c < d < e < f` (`b - a = d - c = f - e`) whenever `¬ (Y.Finite ∧ Y.ncard ≤ 5)`,
GPD + Monotonicity, IPD + Monotonicity, and `Y.Finite ∧ Y.ncard ≤ 5` are equivalent. -/
theorem theorem2_ipd_tfae {Y : Set ℝ}
    (hstep : ¬ (Y.Finite ∧ Y.ncard ≤ 5) →
      ∃ a b c d e f : ℝ, a ∈ Y ∧ b ∈ Y ∧ c ∈ Y ∧ d ∈ Y ∧ e ∈ Y ∧ f ∈ Y ∧
        a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ b - a = d - c ∧ d - c = f - e) :
    [∃ W : (ℕ → Y) → ℝ, IsGPDSWF W ∧ IsMonoSWF W,
     ∃ W : (ℕ → Y) → ℝ, IsIPDSWF W ∧ IsMonoSWF W,
     Y.Finite ∧ Y.ncard ≤ 5].TFAE := by
  tfae_have 1 → 2 := fun ⟨W, hGPD, hM⟩ ↦ ⟨W, hGPD.isIPD, hM⟩
  tfae_have 3 → 1 := by
    rintro ⟨hfin, hcard⟩
    obtain ⟨W, hGE, hM⟩ := exists_swf_ge_mono_of_card_le_five hfin hcard
    exact ⟨W, hGE.isGPD, hM⟩
  tfae_have 2 → 3 := by
    rintro ⟨W, hIPD, hMono⟩
    by_contra hnot
    obtain ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hab, hbc, hcd, hde, hef, hs1, hs2⟩ :=
      hstep hnot
    refine no_swf_mono_of_six_elts_aux ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨e, he⟩ ⟨f, hf⟩
      hab hef W hMono IsGPDPair
      (fun u v h ↦ (strictPart_swfRel W v u).mp (hIPD v u h))
      (t23_xr_lt_yr_gpd ⟨a, ha⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨e, he⟩ ⟨f, hf⟩
        hcd hde hs2)
      (fun α z x ⟨t₀, ht₀⟩ hout hquad ↦
        ⟨⟨t₀, ht₀⟩, fun t ht ↦ ⟨b - a, sub_pos.mpr hab, ?_⟩, hout⟩)
    rcases hquad t ht with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨by linarith, by linarith [hbc], by linarith [hs1]⟩
    · exact Or.inr ⟨by linarith, by linarith [hbc], by linarith [hs1]⟩
  tfae_finish

/-- **Theorem 3 (Repaired GPD/IPD form, `\label{T3}`)**: When `Y ⊆ ℝ` contains an equal-step
8-tuple `a < b < c < d < e < f < g < h` (`b - a = d - c = f - e = h - g`) whenever
`¬ (Y.Finite ∧ Y.ncard ≤ 7)`, GPD, IPD, and `Y.Finite ∧ Y.ncard ≤ 7` are equivalent. -/
theorem theorem3_ipd_tfae {Y : Set ℝ}
    (hstep : ¬ (Y.Finite ∧ Y.ncard ≤ 7) →
      ∃ a b c d e f g h : ℝ,
        a ∈ Y ∧ b ∈ Y ∧ c ∈ Y ∧ d ∈ Y ∧ e ∈ Y ∧ f ∈ Y ∧ g ∈ Y ∧ h ∈ Y ∧
        a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < g ∧ g < h ∧
        b - a = d - c ∧ d - c = f - e ∧ f - e = h - g) :
    [∃ W : (ℕ → Y) → ℝ, IsGPDSWF W,
     ∃ W : (ℕ → Y) → ℝ, IsIPDSWF W,
     Y.Finite ∧ Y.ncard ≤ 7].TFAE := by
  tfae_have 1 → 2 := fun ⟨W, hGPD⟩ ↦ ⟨W, hGPD.isIPD⟩
  tfae_have 3 → 1 := by
    rintro ⟨hfin, hcard⟩
    obtain ⟨W, hGE⟩ := exists_swf_ge_of_card_le_seven hfin hcard
    exact ⟨W, hGE.isGPD⟩
  tfae_have 2 → 3 := by
    rintro ⟨W, hIPD⟩
    by_contra hnot
    obtain ⟨a, b, c, d, e, f, g, h, ha, hb, hc, hd, he, hf, hg, hh,
      hab, hbc, hcd, hde, hef, hfg, hgh, hs1, hs2, hs3⟩ := hstep hnot
    refine no_swf_of_eight_elts_aux ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨e, he⟩ ⟨f, hf⟩
      ⟨g, hg⟩ ⟨h, hh⟩ W IsGPDPair
      (fun u v h ↦ (strictPart_swfRel W v u).mp (hIPD v u h))
      (t23_xr_lt_yr_gpd ⟨a, ha⟩ ⟨h, hh⟩ ⟨b, hb⟩ ⟨g, hg⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨e, he⟩ ⟨f, hf⟩
        hcd hde hs2)
      (fun α x y ⟨t₀, ht₀⟩ hout hquad ↦ ⟨⟨t₀, ht₀⟩, fun t ht ↦ ?_, hout⟩)
    rcases hquad t ht with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨b - a, sub_pos.mpr hab, Or.inl ⟨by linarith, by linarith [hbc], by linarith [hs1]⟩⟩
    · exact ⟨b - a, sub_pos.mpr hab, Or.inr ⟨by linarith, by linarith [hbc], by linarith [hs1]⟩⟩
    · exact ⟨f - e, sub_pos.mpr hef, Or.inl ⟨by linarith, by linarith [hfg], by linarith [hs3]⟩⟩
    · exact ⟨f - e, sub_pos.mpr hef, Or.inr ⟨by linarith, by linarith [hfg], by linarith [hs3]⟩⟩
  tfae_finish

end PigouDaltonThresholds

section RemarkTwo

private lemma exists_gapped_seq {A : Set ℕ} (hA : A.Infinite) (M : ℕ) :
    ∃ x : ℕ → ℕ, (∀ n, x n ∈ A) ∧ ∀ n, x n + 2 * M + n + 1 < x (n + 1) := by
  classical
  have hstep : ∀ m k : ℕ, ∃ a ∈ A, m + 2 * M + k + 1 < a := by
    intro m k
    obtain ⟨a, haA, haF⟩ := hA.exists_notMem_finset (Finset.range (m + 2 * M + k + 2))
    rw [Finset.mem_range, not_lt] at haF
    exact ⟨a, haA, by omega⟩
  let x : ℕ → ℕ := Nat.rec hA.nonempty.some (fun k cur ↦ Classical.choose (hstep cur k))
  refine ⟨x, fun n ↦ ?_, fun n ↦ ?_⟩
  · cases n with
    | zero => exact hA.nonempty.some_mem
    | succ k => exact (Classical.choose_spec (hstep (x k) k)).1
  · exact (Classical.choose_spec (hstep (x n) n)).2

/-- **Remark 2 (`\label{R2}`)**: For any two disjoint infinite subsets `A, B ⊆ ℕ`, there exists an
unbounded pairing function `α` with domain `A ∪ B` mapping `A` into `B`. -/
theorem remark2_unbounded_pairing_exists {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (hdisj : Disjoint A B) :
    ∃ α : PairingFn, α.Dom = A ∪ B ∧ (∀ a (ha : a ∈ α.Dom), a ∈ A → α.apply a ha ∈ B) ∧
      ¬ α.IsBounded := by
  classical
  have : Infinite ↥A := Set.infinite_coe_iff.mpr hA
  have : Infinite ↥B := Set.infinite_coe_iff.mpr hB
  let e₀ : ↥A ≃ ↥B := (nonempty_equiv_of_countable (α := ↥A) (β := ↥B)).some
  by_cases hbdd : (crossPairing A B hdisj e₀).IsBounded
  · obtain ⟨M, hM⟩ := hbdd
    obtain ⟨x, hxA, hx_gap⟩ := exists_gapped_seq hA M
    have hx_mono : StrictMono x := strictMono_nat_of_lt_succ fun n ↦ by
      have := hx_gap n; omega
    let y : ℕ → ↥B := fun n ↦ e₀ ⟨x n, hxA n⟩
    have hy_inj : Function.Injective y := fun m n h ↦
      hx_mono.injective (Subtype.ext_iff.mp (e₀.injective h))
    let τ : ↥B → ↥B := fun b ↦
      if h : ∃ n, y n = b then
        let n := Classical.choose h
        if n % 2 = 0 then y (n + 1) else y (n - 1)
      else b
    have hτ_even : ∀ k : ℕ, τ (y (2 * k)) = y (2 * k + 1) := by
      intro k
      have hex : ∃ n, y n = y (2 * k) := ⟨2 * k, rfl⟩
      have hch : Classical.choose hex = 2 * k := hy_inj (Classical.choose_spec hex)
      simp only [τ, hex, ↓reduceDIte, hch, show (2 * k) % 2 = 0 by omega, ↓reduceIte]
    have hτ_odd : ∀ k : ℕ, τ (y (2 * k + 1)) = y (2 * k) := by
      intro k
      have hex : ∃ n, y n = y (2 * k + 1) := ⟨2 * k + 1, rfl⟩
      have hch : Classical.choose hex = 2 * k + 1 := hy_inj (Classical.choose_spec hex)
      simp only [τ, hex, ↓reduceDIte, hch, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        Nat.add_sub_cancel]
    have hτ_invol : ∀ b : ↥B, τ (τ b) = b := by
      intro b
      by_cases hex : ∃ n, y n = b
      · obtain ⟨n, rfl⟩ := hex
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · rw [hτ_even k, hτ_odd k]
        · rw [hτ_odd k, hτ_even k]
      · simp only [τ, hex, ↓reduceDIte]
    let τEquiv : ↥B ≃ ↥B := ⟨τ, τ, hτ_invol, hτ_invol⟩
    let α := crossPairing A B hdisj (e₀.trans τEquiv)
    refine ⟨α, dom_crossPairing _ _ _ _, fun a ha haA ↦ ?_, ?_⟩
    · rw [apply_crossPairing_left A B hdisj (e₀.trans τEquiv) haA ha]
      exact (τEquiv (e₀ ⟨a, haA⟩)).2
    · rintro ⟨N, hN⟩
      have ha_dom : x (2 * N) ∈ α.Dom := Or.inl (hxA (2 * N))
      have hα_apply : α.apply (x (2 * N)) ha_dom = (y (2 * N + 1)).1 := by
        rw [apply_crossPairing_left A B hdisj (e₀.trans τEquiv) (hxA (2 * N)) ha_dom]
        change (τ (y (2 * N))).1 = (y (2 * N + 1)).1
        rw [hτ_even N]
      have h0_dom : x (2 * N + 1) ∈ (crossPairing A B hdisj e₀).Dom := Or.inl (hxA (2 * N + 1))
      have h0_apply : (crossPairing A B hdisj e₀).apply (x (2 * N + 1)) h0_dom =
          (y (2 * N + 1)).1 :=
        apply_crossPairing_left A B hdisj e₀ (hxA (2 * N + 1)) h0_dom
      have hdist0 := hM (x (2 * N + 1)) h0_dom
      rw [h0_apply] at hdist0
      have hdist := hN (x (2 * N)) ha_dom
      rw [hα_apply] at hdist
      have hgap := hx_gap (2 * N)
      omega
  · refine ⟨crossPairing A B hdisj e₀, dom_crossPairing _ _ _ _, fun a ha haA ↦ ?_, hbdd⟩
    rw [apply_crossPairing_left A B hdisj e₀ haA ha]
    exact (e₀ ⟨a, haA⟩).2

/-- Concrete instantiation of `remark2_unbounded_pairing_exists` on the factorial-block slices
`boldI ∩ even` and `(boldL (2 / 3) ∩ boldU (1 / 3)) ∩ even`. -/
theorem remark2_boldI_unbounded_witness :
    let r : Set.Ioo (0 : ℝ) 1 := ⟨1 / 3, by norm_num, by norm_num⟩
    let s : Set.Ioo (0 : ℝ) 1 := ⟨2 / 3, by norm_num, by norm_num⟩
    let A : Set ℕ := boldI ∩ {t : ℕ | t % 2 = 0}
    let B : Set ℕ := (boldL s.1 ∩ boldU r.1) ∩ {t : ℕ | t % 2 = 0}
    ∃ α : PairingFn, α.Dom = A ∪ B ∧ (∀ a (ha : a ∈ α.Dom), a ∈ A → α.apply a ha ∈ B) ∧
      ¬ α.IsBounded := by
  let r : Set.Ioo (0 : ℝ) 1 := ⟨1 / 3, by norm_num, by norm_num⟩
  let s : Set.Ioo (0 : ℝ) 1 := ⟨2 / 3, by norm_num, by norm_num⟩
  have hrs : r < s := by change (1 / 3 : ℝ) < 2 / 3; norm_num
  exact remark2_unbounded_pairing_exists
    (boldI_parity_infinite 0 (by omega))
    (boldBtwn_parity_infinite hrs 0 (by omega))
    (Set.disjoint_left.mpr fun t htA htB ↦ htA.1 (boldU_subset_boldLU r.1 htB.1.2))

end RemarkTwo

end Papers.arxiv_2012_06481
