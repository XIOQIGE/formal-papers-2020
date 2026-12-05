module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of a meromorphic
   function and its linear difference polynomial sharing two sets with finite weight",
   arXiv:2009.12854, https://arxiv.org/abs/2009.12854. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Counting
public import Papers.arxiv_2009_12854.Defs

import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Papers.arxiv_2009_12854.LemmasPhi
import Papers.arxiv_2009_12854.PolyClaims
import Papers.arxiv_2009_12854.Theorem11Mobius
import Papers.arxiv_2009_12854.Theorem11RatW

/-!
# Case 2 (`H ≡ 0`) of Repaired Theorem 1.1

Formalizes the Case 2 subcase analysis and uniqueness conclusion `f =ᶠ[codiscrete ℂ] L` for
repaired Theorem 1.1 (`main.tex`, `arXiv:2009.12854v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2009_12854.theorem_1_1_case2`: proves `f =ᶠ[codiscrete ℂ] L` for transcendental
  meromorphic functions `f, L` whenever `IsPolyParamsCorrected a b c d n m`, `2 * m + 5 ≤ n`,
  `W(f)` and `W(L)` share `(1, 0)`, `f` and `L` share `(∞, 0)`, and `fnH (W ∘ f) (W ∘ L) ≡ 0`.

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Section 3 (`Case 2: H ≡ 0`): subcase analysis via the Second Main Theorem and the final
    `F ≡ G` reduction via `\Phi` (`Lemma 2.11`).
-/

public section

open Asymptotics Filter Function MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution

namespace Papers.arxiv_2009_12854

section Case2Subcases

private lemma poleMultiplicity_eq_zero_of_mobius_C_ne_zero {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m)
    {f L : ℂ → ℂ} (hf : IsTranscendental f) (hL : IsTranscendental L)
    (hshareTop : SharesValue f L ⊤ 0) {A B C D : ℂ} (hC : C ≠ 0)
    (hmob : (fun z ↦ ratW a b c d n m (f z)) =ᶠ[codiscrete ℂ]
      fun z ↦ (A * ratW a b c d n m (L z) + B) / (C * ratW a b c d n m (L z) + D)) :
    ∀ z : ℂ, poleMultiplicity f z = 0 := by
  intro z₀; by_contra hne
  have hp_f : 0 < poleMultiplicity f z₀ := Nat.pos_of_ne_zero hne
  have hp_L : 0 < poleMultiplicity L z₀ := by
    have hs := (sharesValue_zero_iff f L ⊤).mp hshareTop z₀
    rw [valueMultiplicity_top_eq_poleMultiplicity, valueMultiplicity_top_eq_poleMultiplicity] at hs
    exact hs.mp hp_f
  set F : ℂ → ℂ := fun z ↦ ratW a b c d n m (f z)
  set G : ℂ → ℂ := fun z ↦ ratW a b c d n m (L z)
  obtain ⟨hFm, _, hF_tr⟩ : Meromorphic F ∧
      (fun r ↦ characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) ∧
      IsTranscendental F := ratW_characteristic_and_transcendental hp hf
  obtain ⟨hGm, _, hG_tr⟩ : Meromorphic G ∧
      (fun r ↦ characteristic G ⊤ r - (n : ℝ) * characteristic L ⊤ r) =O[atTop] (1 : ℝ → ℝ) ∧
      IsTranscendental G := ratW_characteristic_and_transcendental hp hL
  have h2mn : 2 * m < n := ((isPolyParamsCorrected_def a b c d n m).mp hp).2.1
  have htF := tendsto_inv_zero_of_poleMultiplicity_pos hFm
    (by rw [(ratW_pole_zero_formula hp hf z₀).1 hp_f]; exact Nat.mul_pos (by omega) hp_f)
  have htG := tendsto_inv_zero_of_poleMultiplicity_pos hGm
    (by rw [(ratW_pole_zero_formula hp hL z₀).1 hp_L]; exact Nat.mul_pos (by omega) hp_L)
  have heq_cod : ∀ᶠ z in codiscrete ℂ, (F z)⁻¹ * (A + B * (G z)⁻¹) = C + D * (G z)⁻¹ := by
    filter_upwards [hmob,
      codiscrete_ne_const_of_nonconst hFm hF_tr.not_eventuallyEq_codiscrete_const 0,
      codiscrete_ne_const_of_nonconst hGm hG_tr.not_eventuallyEq_codiscrete_const 0,
      codiscrete_ne_const_of_nonconst hGm hG_tr.not_eventuallyEq_codiscrete_const (-D / C)]
      with z hmz hFz hGz hden
    have hCG : C * G z + D ≠ 0 := fun h0 ↦ hden <| by
      rw [← eq_neg_of_add_eq_zero_left h0, mul_div_cancel_left₀ _ hC]
    have hmz' : F z = (A * G z + B) / (C * G z + D) := hmz
    rw [hmz'] at hFz ⊢
    have hAG : A * G z + B ≠ 0 := fun h0 ↦ hFz (by rw [h0, zero_div])
    field_simp [hGz, hCG, hAG]
  have htL : Tendsto (fun z ↦ (F z)⁻¹ * (A + B * (G z)⁻¹)) (𝓝[≠] z₀) (𝓝 0) := by
    simpa using htF.mul ((tendsto_const_nhds (x := A)).add ((tendsto_const_nhds (x := B)).mul htG))
  have htR : Tendsto (fun z ↦ C + D * (G z)⁻¹) (𝓝[≠] z₀) (𝓝 C) := by
    simpa using (tendsto_const_nhds (x := C)).add ((tendsto_const_nhds (x := D)).mul htG)
  exact hC (tendsto_nhds_unique htR (htL.congr' (heq_cod.filter_mono (nhdsNE_le_codiscrete z₀))))

private lemma false_of_mobius_D_eq_zero {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) (hn : 2 * m + 5 ≤ n)
    {f L : ℂ → ℂ} (hf : IsTranscendental f) (hL : IsTranscendental L)
    (hshareTop : SharesValue f L ⊤ 0) {A B C : ℂ} (hB : B ≠ 0) (hC : C ≠ 0)
    (hmob : (fun z ↦ ratW a b c d n m (f z)) =ᶠ[codiscrete ℂ]
      fun z ↦ (A * ratW a b c d n m (L z) + B) / (C * ratW a b c d n m (L z) + 0)) : False := by
  classical
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with ⟨hm1, _, _, _, hb0, _, hd0, _, hdisc1,
    _⟩
  set F : ℂ → ℂ := fun z ↦ ratW a b c d n m (f z)
  set G : ℂ → ℂ := fun z ↦ ratW a b c d n m (L z)
  obtain ⟨hFm, _, _⟩ : Meromorphic F ∧
      (fun r ↦ characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) ∧
      IsTranscendental F := ratW_characteristic_and_transcendental hp hf
  obtain ⟨hGm, _, hG_tr⟩ : Meromorphic G ∧
      (fun r ↦ characteristic G ⊤ r - (n : ℝ) * characteristic L ⊤ r) =O[atTop] (1 : ℝ → ℝ) ∧
      IsTranscendental G := ratW_characteristic_and_transcendental hp hL
  have hno_pole := poleMultiplicity_eq_zero_of_mobius_C_ne_zero hp hf hL hshareTop hC hmob
  set S_δ : Finset ℂ := (denPoly b c d m).roots.toFinset
  have hSδ_card := (denPoly_roots_simple hm1 hb0 hd0 hdisc1).2
  have hF_inv : F =ᶠ[codiscrete ℂ] fun z ↦ A / C + (B / C) * (G z)⁻¹ := by
    filter_upwards [hmob,
      codiscrete_ne_const_of_nonconst hGm hG_tr.not_eventuallyEq_codiscrete_const 0] with z hmz hGz
    have hmz' : F z = (A * G z + B) / (C * G z + 0) := hmz
    rw [hmz', add_zero]; field_simp [hC, hGz]
  have hmult_ge : ∀ δ ∈ S_δ, ∀ z : ℂ, 0 < valueMultiplicity f (δ : WithTop ℂ) z →
      n ≤ valueMultiplicity f (δ : WithTop ℂ) z := fun δ hδ z hpos ↦ by
    have hpF : poleMultiplicity F z = valueMultiplicity f (δ : WithTop ℂ) z :=
      (ratW_pole_zero_formula hp hf z).2.1 (hno_pole z) |>.1 δ hδ hpos
    have hordF := meromorphicOrderAt_eq_of_poleMultiplicity_pos hFm
      (by omega : 0 < poleMultiplicity F z)
    have hord_eq : meromorphicOrderAt F z =
      meromorphicOrderAt (fun w ↦ A / C + (B / C) * (G w)⁻¹) z :=
      meromorphicOrderAt_congr (hF_inv.filter_mono (nhdsNE_le_codiscrete z))
    have hord_term : meromorphicOrderAt (fun w ↦ (B / C) * (G w)⁻¹) z =
      -meromorphicOrderAt G z := by
      rw [show (fun w ↦ (B / C) * (G w)⁻¹) = (fun _ ↦ B / C) * G⁻¹ from rfl,
        meromorphicOrderAt_mul (Meromorphic.const _ z) (hGm.inv z),
        meromorphicOrderAt_const, ite_eq_right_iff.mpr (fun h ↦ absurd h (div_ne_zero hB hC)),
        zero_add, meromorphicOrderAt_inv]
    have hneg_term : meromorphicOrderAt (fun w ↦ (B / C) * (G w)⁻¹) z < 0 := by
      by_contra! hnn
      have hsum_nn : 0 ≤ meromorphicOrderAt (fun w ↦ A / C + (B / C) * (G w)⁻¹) z :=
        (le_min (analyticAt_const (v := A / C)).meromorphicOrderAt_nonneg hnn).trans
          (meromorphicOrderAt_add (Meromorphic.const _ z)
            (((Meromorphic.const _).fun_mul hGm.inv) z))
      rw [← hord_eq, hordF] at hsum_nn
      have h0le : (0 : ℤ) ≤ -(poleMultiplicity F z : ℤ) :=
        WithTop.coe_le_coe.mp (show ((0 : ℤ) : WithTop ℤ) ≤
          ((-(poleMultiplicity F z : ℤ) : ℤ) : WithTop ℤ) from hsum_nn)
      omega
    have hord_sum : meromorphicOrderAt (fun w ↦ A / C + (B / C) * (G w)⁻¹) z =
        -meromorphicOrderAt G z := by
      rw [show (fun w ↦ A / C + (B / C) * (G w)⁻¹) = (fun w ↦ (B / C) * (G w)⁻¹) + fun _ ↦ A / C
          from funext fun _ ↦ add_comm _ _,
        meromorphicOrderAt_add_eq_left_of_lt (Meromorphic.const _ z)
          (hneg_term.trans_le (analyticAt_const (v := A / C)).meromorphicOrderAt_nonneg), hord_term]
    rw [hord_sum] at hord_eq
    lift meromorphicOrderAt G z to ℤ using hG_tr.meromorphicOrderAt_ne_top z with kG hkG
    have hkG_eq : kG = (poleMultiplicity F z : ℤ) := by
      have := WithTop.coe_eq_coe.mp (show ((-(poleMultiplicity F z : ℤ) : ℤ) : WithTop ℤ) =
          ((-kG : ℤ) : WithTop ℤ) from hordF.symm.trans hord_eq)
      omega
    have hzmG : zeroMultiplicity G z = poleMultiplicity F z := by
      rw [zeroMultiplicity_def, divisor_apply hGm.meromorphicOn (mem_univ z), ← hkG]; simp [hkG_eq]
    have hzmL : zeroMultiplicity G z = n * zeroMultiplicity L z :=
      (ratW_pole_zero_formula hp hL z).2.2
    rw [hzmG, hpF] at hzmL
    have hL_pos : 1 ≤ zeroMultiplicity L z := by
      by_contra! h0; rw [show zeroMultiplicity L z = 0 by omega, mul_zero] at hzmL; omega
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * zeroMultiplicity L z := Nat.mul_le_mul_left n hL_pos
      _ = valueMultiplicity f (δ : WithTop ℂ) z := hzmL.symm
  obtain ⟨C_sum, hC_sum⟩ := exists_sum_truncatedLogCounting_le (f := f) (g := f) (S := S_δ)
    (c := 1 / (n : ℝ)) fun δ hδ ↦ exists_truncatedLogCounting_le_div_mul hf.meromorphic
      (by omega : 1 ≤ n) (hmult_ge δ hδ)
  obtain ⟨R, hR, h2ft⟩ := secondMainTheorem_isSmallError hf S_δ
  have htop0 : ∀ r : ℝ, truncatedLogCounting f ⊤ r = 0 :=
    truncatedLogCounting_eq_zero_of_forall_zero fun z ↦ by
      rw [valueMultiplicity_top_eq_poleMultiplicity]; exact hno_pole z
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hκ_pos : (0 : ℝ) < ((2 * m : ℝ) - 1) - (2 * m : ℝ) / (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 * m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have h2 : (2 * m : ℝ) + 5 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [sub_pos, div_lt_iff₀ hn_pos]; nlinarith
  refine false_of_pos_mul_characteristic_le_smallError hf hκ_pos
    (hR.add (IsSmallError.of_const hf C_sum)) ?_
  filter_upwards [h2ft, eventually_ge_atTop (1 : ℝ)] with r hr hr1
  rw [hSδ_card, htop0 r, zero_add] at hr
  have hs := hC_sum r hr1; rw [hSδ_card] at hs; push_cast at hr hs
  rw [show (2 * (m : ℝ)) * (1 / (n : ℝ)) = (2 * (m : ℝ)) / (n : ℝ) by ring] at hs; linarith

private lemma eq_of_ratW_eventuallyEq {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) (hn : 2 * m + 5 ≤ n)
    {f L : ℂ → ℂ} (hf : IsTranscendental f) (hL : IsTranscendental L)
    (hFG : (fun z ↦ ratW a b c d n m (f z)) =ᶠ[codiscrete ℂ]
      fun z ↦ ratW a b c d n m (L z)) : f =ᶠ[codiscrete ℂ] L := by
  classical
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with
    ⟨hm1, h2mn, hcop, ha0, hb0, hc0, hd0, hdisc, _, _⟩
  let h : ℂ → ℂ := fun z ↦ L z / f z
  have hh_mero : Meromorphic h := hL.meromorphic.fun_div hf.meromorphic
  let A₀ : ℂ := ((n : ℂ) - m) ^ 2; let B₀ : ℂ := (n : ℂ) * ((n : ℂ) - 2 * m)
  have hA₀ : A₀ ≠ 0 := pow_ne_zero 2 fun h0 ↦ by
    have : n = m := Nat.cast_injective (sub_eq_zero.mp h0); omega
  have hB₀ : B₀ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) fun h0 ↦ by
    have : n = 2 * m := by exact_mod_cast sub_eq_zero.mp h0
    omega
  set Φ : ℂ[X] := phiPoly A₀ B₀ n m
  obtain ⟨hΦ_deg, hΦ_one, hΦ_simp⟩ : Φ.natDegree = 2 * n - 2 * m ∧
      Φ.rootMultiplicity 1 = 4 ∧
      ∀ r : ℂ, Φ.IsRoot r → r ≠ 1 → Φ.rootMultiplicity r = 1 :=
    lemma_2_11_repaired hm1 h2mn hcop hA₀ hB₀ rfl
  have hΦ_ne : Φ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hΦ_deg; omega
  have hquad_cod : ∀ᶠ z in codiscrete ℂ,
      b * (f z) ^ (2 * m) * (h z) ^ (2 * m) * ((h z) ^ (n - 2 * m) - 1) +
        c * (f z) ^ m * (h z) ^ m * ((h z) ^ (n - m) - 1) + d * ((h z) ^ n - 1) = 0 := by
    filter_upwards [hFG,
      codiscrete_ne_const_of_nonconst hf.meromorphic hf.not_eventuallyEq_codiscrete_const 0,
      codiscrete_polynomial_comp_ne_zero (denPoly_natDegree (c := c) (d := d) hb0 hm1).2
        hf.meromorphic hf.not_eventuallyEq_codiscrete_const,
      codiscrete_polynomial_comp_ne_zero (denPoly_natDegree (c := c) (d := d) hb0 hm1).2
        hL.meromorphic hL.not_eventuallyEq_codiscrete_const] with z hFGz hfz hDf hDL
    rw [ratW_def, ratW_def] at hFGz
    have hcross := (div_eq_div_iff (by simpa [denPoly_eval] using hDf)
      (by simpa [denPoly_eval] using hDL)).mp hFGz
    have hLz : L z = f z * h z := (mul_div_cancel₀ (L z) hfz).symm
    have hpow1 : h z ^ (2 * m) * h z ^ (n - 2 * m) = h z ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hpow2 : h z ^ m * h z ^ (n - m) = h z ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hfactor : -(a * f z ^ n) * (b * (f z) ^ (2 * m) * (h z) ^ (2 * m) *
        ((h z) ^ (n - 2 * m) - 1) + c * (f z) ^ m * (h z) ^ m * ((h z) ^ (n - m) - 1) +
        d * ((h z) ^ n - 1)) = 0 := by
      rw [hLz, mul_pow, mul_pow, mul_pow] at hcross
      linear_combination -hcross - a * b * f z ^ n * f z ^ (2 * m) * hpow1 -
        a * c * f z ^ n * f z ^ m * hpow2
    exact (mul_eq_zero.mp hfactor).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero ha0 (pow_ne_zero n hfz)))
  have hh_const : ∃ c_h : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ c_h := by
    by_contra hh_nc
    let u : ℂ → ℂ := fun z ↦
      2 * b * (f z) ^ m * (h z) ^ m * ((h z) ^ (n - 2 * m) - 1) + c * ((h z) ^ (n - m) - 1)
    have hu_mero : Meromorphic u := fun z ↦
      ((((Meromorphic.const (2 * b) z).mul ((hf.meromorphic z).pow m)).mul
        ((hh_mero z).pow m)).mul (((hh_mero z).pow (n - 2 * m)).sub (Meromorphic.const 1 z))).add
        ((Meromorphic.const c z).mul (((hh_mero z).pow (n - m)).sub (Meromorphic.const 1 z)))
    let K₀ : ℂ := -(4 * b * d / A₀)
    have hK₀ : K₀ ≠ 0 := neg_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb0) hd0) hA₀)
    have hsq_cod : (fun z ↦ (u z) ^ 2) =ᶠ[codiscrete ℂ] fun z ↦ K₀ * Φ.eval (h z) := by
      have hc2 : c ^ 2 = 4 * b * d * B₀ / A₀ := by
        have h1 := (div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hb0) hd0) hA₀).mp hdisc
        exact (eq_div_iff hA₀).mpr (by dsimp only [A₀, B₀] at h1 ⊢; linear_combination h1)
      filter_upwards [hquad_cod] with z hqz
      dsimp only [u, K₀, Φ]; rw [phiPoly_eval]
      rw [show f z ^ (2 * m) = (f z ^ m) ^ 2 by rw [mul_comm, pow_mul],
        show h z ^ (2 * m) = (h z ^ m) ^ 2 by rw [mul_comm, pow_mul]] at hqz
      have h1 : (2 * b * f z ^ m * h z ^ m * (h z ^ (n - 2 * m) - 1) +
          c * (h z ^ (n - m) - 1)) ^ 2 = c ^ 2 * (h z ^ (n - m) - 1) ^ 2 -
            4 * b * d * (h z ^ n - 1) * (h z ^ (n - 2 * m) - 1) := by
        linear_combination 4 * b * (h z ^ (n - 2 * m) - 1) * hqz
      rw [h1, hc2]; field_simp [hA₀]; ring
    set S_η : Finset ℂ := Φ.roots.toFinset.erase 1
    have h1_mem : (1 : ℂ) ∈ Φ.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hΦ_ne, ← rootMultiplicity_pos hΦ_ne, hΦ_one]; omega
    have hSη_root : ∀ η ∈ S_η, Φ.IsRoot η ∧ η ≠ 1 := fun η hη ↦
      ⟨(mem_roots hΦ_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hη)),
        Finset.ne_of_mem_erase hη⟩
    have hSη_card : S_η.card = 2 * n - 2 * m - 4 := by
      have hsum := Multiset.toFinset_sum_count_eq Φ.roots
      rw [← (IsAlgClosed.splits Φ).natDegree_eq_card_roots, hΦ_deg,
        ← Finset.add_sum_erase Φ.roots.toFinset _ h1_mem, Polynomial.count_roots, hΦ_one] at hsum
      have h1 : ∑ η ∈ S_η, Φ.roots.count η = S_η.card := by
        rw [Finset.card_eq_sum_ones]; exact Finset.sum_congr rfl fun η hη ↦ by
          rw [Polynomial.count_roots]
          exact hΦ_simp η (hSη_root η hη).1 (hSη_root η hη).2
      change 4 + ∑ η ∈ S_η, Φ.roots.count η = 2 * n - 2 * m at hsum
      rw [h1] at hsum; omega
    have hram : ∀ η ∈ S_η, ∀ z : ℂ, 0 < valueMultiplicity h (η : WithTop ℂ) z →
        2 ≤ valueMultiplicity h (η : WithTop ℂ) z := fun η hη z hpos ↦ by
      have hη_simp := hΦ_simp η (hSη_root η hη).1 (hSη_root η hη).2
      have hord_u2 : meromorphicOrderAt (fun w ↦ (u w) ^ 2) z =
          (valueMultiplicity h (η : WithTop ℂ) z : WithTop ℤ) := by
        rw [meromorphicOrderAt_congr (hsq_cod.filter_mono (nhdsNE_le_codiscrete z)),
          show (fun w ↦ K₀ * Φ.eval (h w)) = (fun _ ↦ K₀) * (fun w ↦ Φ.eval (h w)) from rfl,
          meromorphicOrderAt_mul (Meromorphic.const K₀ z) (meromorphic_polynomial_comp Φ hh_mero z),
          meromorphicOrderAt_const, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hK₀), zero_add,
          meromorphicOrderAt_polynomial_comp_at_val hΦ_ne hh_mero hh_nc hpos, hη_simp, one_mul]
      rw [show (fun w ↦ (u w) ^ 2) = u ^ 2 from rfl, meromorphicOrderAt_pow (hu_mero z)] at hord_u2
      cases ho : meromorphicOrderAt u z with
      | top => simp [ho] at hord_u2
      | coe k =>
        rw [ho, ← WithTop.coe_natCast, ← WithTop.coe_natCast, ← WithTop.coe_mul,
          WithTop.coe_eq_coe] at hord_u2
        omega
    by_cases hh_tr : IsTranscendental h
    · obtain ⟨C_sum, hC_sum⟩ := exists_sum_truncatedLogCounting_le (f := h) (g := h) (S := S_η)
        (c := 1 / (2 : ℝ)) fun η hη ↦ by
          simpa using exists_truncatedLogCounting_le_div_mul hh_mero (by omega : 1 ≤ 2) (hram η hη)
      obtain ⟨R, hR, h2ft⟩ := secondMainTheorem_isSmallError hh_tr S_η
      have hκ_pos : (0 : ℝ) < ((S_η.card : ℝ) - 1) - (1 + (S_η.card : ℝ) / 2) := by
        rw [hSη_card]
        have : (8 : ℝ) ≤ ((2 * n - 2 * m - 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ _)
        linarith
      refine false_of_pos_mul_characteristic_le_smallError hh_tr hκ_pos
        (hR.add (IsSmallError.of_const hh_tr C_sum)) ?_
      filter_upwards [h2ft, eventually_ge_atTop (1 : ℝ)] with r hr hr1
      have htop_le : truncatedLogCounting h ⊤ r ≤ characteristic h ⊤ r :=
        (truncatedLogCounting_le hr1).trans (le_add_of_nonneg_left (proximity_nonneg r))
      have hs := hC_sum r hr1
      rw [show (S_η.card : ℝ) * (1 / 2) = (S_η.card : ℝ) / 2 by ring] at hs; linarith
    · exact false_of_nonconst_not_transcendental_six_ramified hh_mero hh_nc hh_tr
        (by omega : 6 ≤ S_η.card) hram
  obtain ⟨c_h, hch⟩ := hh_const
  let Qf : ℂ[X] := C (b * c_h ^ (2 * m) * (c_h ^ (n - 2 * m) - 1)) * X ^ (2 * m) +
    C (c * c_h ^ m * (c_h ^ (n - m) - 1)) * X ^ m + C (d * (c_h ^ n - 1))
  have hQf_zero : Qf = 0 := by
    by_contra hne
    have hpoly : ∀ᶠ z in codiscrete ℂ, Qf.eval (f z) ≠ 0 :=
      codiscrete_polynomial_comp_ne_zero hne hf.meromorphic hf.not_eventuallyEq_codiscrete_const
    obtain ⟨z, h1, hq, hchz⟩ := exists_of_codiscrete (hpoly.and (hquad_cod.and hch))
    apply h1; dsimp only [Qf]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [hchz] at hq; linear_combination hq
  have hcn : c_h ^ n = 1 := by
    have h0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hQf_zero
    simp only [Qf, coeff_add, coeff_C_mul_X_pow, coeff_C_zero, coeff_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : 0 ≠ 2 * m)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : 0 ≠ m)), zero_add] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hd0)
  have hch_ne : c_h ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hcn; exact zero_ne_one hcn
  have hcnm : c_h ^ (n - m) = 1 := by
    have hm_c := congrArg (fun P : ℂ[X] ↦ P.coeff m) hQf_zero
    simp only [Qf, coeff_add, coeff_C_mul_X_pow, coeff_C, coeff_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : m ≠ 2 * m)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : m ≠ 0)), zero_add, add_zero] at hm_c
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hm_c).resolve_left (mul_ne_zero hc0 (pow_ne_zero m hch_ne)))
  have hcm : c_h ^ m = 1 := by
    have h1 : c_h ^ m * c_h ^ (n - m) = c_h ^ n := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rwa [hcnm, hcn, mul_one] at h1
  have hch1 := pow_coprime_eq_one hcop hcn hcm
  filter_upwards [hch,
    codiscrete_ne_const_of_nonconst hf.meromorphic hf.not_eventuallyEq_codiscrete_const 0]
    with z hzh hfz
  rw [hch1] at hzh; exact ((div_eq_one_iff_eq hfz).mp hzh).symm

private lemma transfer_counting_bound {f L : ℂ → ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hLf_O : (fun r ↦ characteristic L ⊤ r - characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ))
    {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D)
    (hbd : ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → D.logCounting r ≤ κ * characteristic L ⊤ r + C) :
    ∃ C' : ℝ, ∀ r : ℝ, 1 ≤ r → D.logCounting r ≤ κ * characteristic f ⊤ r + C' := by
  obtain ⟨C, hC⟩ := hbd
  obtain ⟨M, _, hM⟩ := hLf_O.exists_pos; obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hM.bound
  refine ⟨max C 0 + κ * M + max (D.logCounting (max R₀ 1)) 0, fun r hr1 ↦ ?_⟩
  by_cases hrR : R₀ ≤ r
  · have hb := hR₀ r hrR; simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hb
    have h1 := (abs_le.mp hb).2; have h2 := hC r hr1
    nlinarith [le_max_left C 0, le_max_right (D.logCounting (max R₀ 1)) 0]
  · have hmono := Function.locallyFinsuppWithin.logCounting_mono hD
      (show (0 : ℝ) < r by linarith) (show (0 : ℝ) < max R₀ 1 by positivity)
      (le_max_of_le_left (le_of_not_ge hrR))
    have hTnn := characteristic_nonneg (f := f) (a := ⊤) hr1
    have hM0 : 0 ≤ M := by
      have := hR₀ (max R₀ 1) (le_max_left R₀ 1)
      simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at this
      exact (abs_nonneg _).trans this
    nlinarith [le_max_right C 0, le_max_left (D.logCounting (max R₀ 1)) 0]

/-- **Theorem 1.1, Case 2 (`H ≡ 0`)**: For repaired parameter tuples satisfying
`IsPolyParamsCorrected a b c d n m` with `2 * m + 5 ≤ n`, if `f` and `L` are transcendental
meromorphic functions sharing `(∞, 0)` such that `F = ratW(f)` and `G = ratW(L)` share `(1, 0)`
and satisfy `fnH F G =ᶠ[codiscrete ℂ] 0`, then `f =ᶠ[codiscrete ℂ] L`. -/
theorem theorem_1_1_case2 {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) (hn : 2 * m + 5 ≤ n)
    {f L : ℂ → ℂ} (hf : IsTranscendental f) (hL : IsTranscendental L)
    (hshare1 : SharesValue (fun z ↦ ratW a b c d n m (f z)) (fun z ↦ ratW a b c d n m (L z)) 1 0)
    (hshareTop : SharesValue f L ⊤ 0)
    (hH : fnH (fun z ↦ ratW a b c d n m (f z)) (fun z ↦ ratW a b c d n m (L z)) =ᶠ[codiscrete ℂ] 0)
      :
    f =ᶠ[codiscrete ℂ] L := by
  have hm1 : 1 ≤ m := ((isPolyParamsCorrected_def a b c d n m).mp hp).1
  set F : ℂ → ℂ := fun z ↦ ratW a b c d n m (f z)
  set G : ℂ → ℂ := fun z ↦ ratW a b c d n m (L z)
  obtain ⟨hFm, hFO, hF_tr⟩ : Meromorphic F ∧
      (fun r ↦ characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) ∧
      IsTranscendental F := ratW_characteristic_and_transcendental hp hf
  obtain ⟨hGm, hGO, hG_tr⟩ : Meromorphic G ∧
      (fun r ↦ characteristic G ⊤ r - (n : ℝ) * characteristic L ⊤ r) =O[atTop] (1 : ℝ → ℝ) ∧
      IsTranscendental G := ratW_characteristic_and_transcendental hp hL
  obtain ⟨A, B, C, D, hADBC, hmob⟩ := mobius_of_fnH_eq_zero hFm hGm
    hF_tr.not_eventuallyEq_codiscrete_const hG_tr.not_eventuallyEq_codiscrete_const hH
  have hGF_O : (fun r ↦ characteristic G ⊤ r - characteristic F ⊤ r) =O[atTop] (1 : ℝ → ℝ) := by
    have h1 := isBigO_characteristic_sub_characteristic_moebius (a := A) (b := B) (c := C) (d := D)
      hGm hADBC
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [Pi.sub_apply]
    rw [characteristic_congr_codiscrete hmob hr.ne']
    rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hLf_O : (fun r ↦ characteristic L ⊤ r - characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) :=
    ((hGF_O.sub (hGO.sub hFO)).const_mul_left (1 / (n : ℝ))).congr'
      (by filter_upwards with r; field_simp [hn_pos.ne']; ring) EventuallyEq.rfl
  have hex1 : ∃ z₀ : ℂ, 0 < valueMultiplicity F 1 z₀ := by
    by_contra! hall
    have hzero1 := truncatedLogCounting_eq_zero_of_forall_zero (f := F) (a := 1) fun z ↦
      Nat.eq_zero_of_le_zero (hall z)
    obtain ⟨C_top, hC_top⟩ := ratW_top_bound_core hp hf
    obtain ⟨C_zero, hC_zero⟩ := ratW_zero_bound hp hf
    obtain ⟨R, hR_F, h2ft⟩ := secondMainTheorem_isSmallError hF_tr ({0, 1} : Finset ℂ)
    have hR_f := isSmallError_of_char_sub_mul_isBigO hf hn_pos hFO hR_F
    refine false_of_pos_mul_characteristic_le_smallError hf (κ := (n : ℝ) - (2 * m + 2 : ℝ))
      (by have : (2 * m + 5 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith)
      ((hR_f.add (IsSmallError.of_const hf (C_top +
        C_zero))).sub (isBigO_one_isSmallError hf hFO)) ?_
    filter_upwards [h2ft, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    rw [Finset.card_pair (zero_ne_one (α := ℂ)), Finset.sum_pair (zero_ne_one (α := ℂ)),
      WithTop.coe_zero, WithTop.coe_one, hzero1 r, add_zero] at hr
    have htop_f : truncatedLogCounting f ⊤ r ≤ characteristic f ⊤ r :=
      (truncatedLogCounting_le hr1).trans (le_add_of_nonneg_left (proximity_nonneg r))
    have ht1 : truncatedLogCounting F ⊤ r ≤
        truncatedLogCounting f ⊤ r + ((2 * m : ℕ) : ℝ) * characteristic f ⊤ r + C_top :=
      hC_top r hr1
    have ht2 : truncatedLogCounting F 0 r ≤ characteristic f ⊤ r + C_zero := hC_zero r hr1
    push_cast at hr ht1; linarith
  obtain ⟨z₀, hz₀F⟩ := hex1
  have hz₀G : 0 < valueMultiplicity G 1 z₀ := ((sharesValue_zero_iff F G 1).mp hshare1 z₀).mp hz₀F
  have hABCD : A + B = C + D := by
    have hden_ne : ∀ᶠ z in codiscrete ℂ, C * G z + D ≠ 0 := by
      by_cases hC0 : C = 0
      · exact Eventually.of_forall fun _ ↦ by
          simpa [hC0] using (fun hD ↦ hADBC (by simp [hC0, hD]) : D ≠ 0)
      · filter_upwards [codiscrete_ne_const_of_nonconst hGm hG_tr.not_eventuallyEq_codiscrete_const
          (-D / C)] with z hz h0
        exact hz (by rw [← eq_neg_of_add_eq_zero_left h0, mul_div_cancel_left₀ _ hC0])
    have hmul_eq : ∀ᶠ z in codiscrete ℂ, F z * (C * G z + D) = A * G z + B := by
      filter_upwards [hmob, hden_ne] with z hmz hdz
      have hmz' : F z = (A * G z + B) / (C * G z + D) := hmz
      rw [hmz', div_mul_cancel₀ _ hdz]
    have htF := tendsto_of_valueMultiplicity_pos hFm (a := 1) hz₀F
    have htG := tendsto_of_valueMultiplicity_pos hGm (a := 1) hz₀G
    have htL : Tendsto (fun z ↦ F z * (C * G z + D)) (𝓝[≠] z₀) (𝓝 (C + D)) := by
      simpa using htF.mul (((tendsto_const_nhds (x := C)).mul htG).add (tendsto_const_nhds (x :=
        D)))
    have htR : Tendsto (fun z ↦ A * G z + B) (𝓝[≠] z₀) (𝓝 (A + B)) := by
      simpa using ((tendsto_const_nhds (x := A)).mul htG).add (tendsto_const_nhds (x := B))
    exact tendsto_nhds_unique htR (htL.congr'
      (hmul_eq.filter_mono (nhdsNE_le_codiscrete z₀)))
  have hG0_bd : ∃ C₀ : ℝ, ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting G 0 r ≤ ((2 * m : ℕ) : ℝ) * characteristic f ⊤ r + C₀ := by
    obtain ⟨C_L0, hC_L0⟩ := ratW_zero_bound hp hL
    obtain ⟨C₀, hC₀⟩ := transfer_counting_bound (κ := 1) zero_le_one hLf_O
      (D := (targetDivisor G 0).truncate₁)
      (fun z ↦ le_min (targetDivisor_nonneg G 0 z) zero_le_one)
      ⟨C_L0, fun r hr ↦ by
        rw [one_mul, ← reducedCountingFn_eq_truncate, reducedCountingFn_def]; exact hC_L0 r hr⟩
    refine ⟨C₀, fun r hr ↦ ?_⟩
    have hle := hC₀ r hr
    rw [one_mul, ← reducedCountingFn_eq_truncate, reducedCountingFn_def] at hle
    have hm_ge : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    nlinarith [characteristic_nonneg (f := f) (a := ⊤) hr]
  by_cases hC0 : C = 0
  · have hA0 : A ≠ 0 := fun hA ↦ hADBC (by simp [hA, hC0])
    have hD0 : D ≠ 0 := fun hD ↦ hADBC (by simp [hD, hC0])
    set α : ℂ := A / D
    have hFG_aff : F =ᶠ[codiscrete ℂ] fun z ↦ α * G z + (1 - α) := by
      filter_upwards [hmob] with z hmz
      have hmz' : F z = (A * G z + B) / (C * G z + D) := hmz
      rw [hmz', hC0, zero_mul, zero_add, show B = D - A by linear_combination hABCD + hC0]
      dsimp only [α]; field_simp [hD0]
    by_cases hα1 : α = 1
    · exact eq_of_ratW_eventuallyEq hp hn hf hL
        (hFG_aff.mono fun z hz ↦ by change F z = G z; rw [hz, hα1]; ring)
    · exfalso
      have hsub_eq : (fun z ↦ F z - (1 - α)) =ᶠ[codiscrete ℂ] fun z ↦ α * G z :=
        hFG_aff.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz]; ring
      have hdiv_eq : targetDivisor F ((1 - α : ℂ) : WithTop ℂ) = targetDivisor G 0 := by
        ext z; rw [targetDivisor_coe, targetDivisor_zero,
          divisor_congr_codiscreteWithin
            (codiscreteWithin_mono (subset_univ _) hsub_eq) isOpen_univ]
        simp only [Function.locallyFinsuppWithin.posPart_apply]
        rw [divisor_apply ((Meromorphic.const α).fun_mul hGm).meromorphicOn (mem_univ z),
          divisor_apply hGm.meromorphicOn (mem_univ z),
          show (fun w ↦ α * G w) = (fun _ ↦ α) * G from rfl,
          meromorphicOrderAt_mul (Meromorphic.const α z) (hGm z),
          meromorphicOrderAt_const, ite_eq_right_iff.mpr (fun h ↦ absurd h (div_ne_zero hA0 hD0)),
          zero_add]
      obtain ⟨C₀, hC₀⟩ := hG0_bd
      refine false_of_extra_small_value_F hp hn hf (sub_ne_zero.mpr (Ne.symm hα1))
        ⟨C₀, fun r hr1 ↦ ?_⟩
      rw [← reducedCountingFn_def, reducedCountingFn_eq_truncate, hdiv_eq,
        ← reducedCountingFn_eq_truncate, reducedCountingFn_def]
      exact hC₀ r hr1
  · by_cases hD0 : D = 0
    · exfalso
      exact false_of_mobius_D_eq_zero hp hn hf hL hshareTop
        (fun hB ↦ hADBC (by simp [hB, hD0])) hC0 (hD0 ▸ hmob)
    · by_cases hA0 : A = 0
      · exfalso
        have hB0 : B ≠ 0 := fun hB ↦ hADBC (by simp [hB, hA0])
        have hmob_inv : G =ᶠ[codiscrete ℂ] fun z ↦ ((-D) * F z + B) / (C * F z + 0) := by
          filter_upwards [hmob,
            codiscrete_ne_const_of_nonconst hGm hG_tr.not_eventuallyEq_codiscrete_const (-D / C)]
            with z hmz hden
          have hCG : C * G z + D ≠ 0 := fun h0 ↦ hden <| by
            rw [← eq_neg_of_add_eq_zero_left h0, mul_div_cancel_left₀ _ hC0]
          have hmz' : F z = (A * G z + B) / (C * G z + D) := hmz
          rw [hA0, zero_mul, zero_add] at hmz'
          have hF0 : F z ≠ 0 := hmz' ▸ div_ne_zero hB0 hCG
          have h1 : F z * (C * G z + D) = B := by rw [hmz', div_mul_cancel₀ _ hCG]
          rw [add_zero, eq_div_iff (mul_ne_zero hC0 hF0)]; linear_combination h1
        exact false_of_mobius_D_eq_zero hp hn hL hf hshareTop.symm hB0 hC0 hmob_inv
      · by_cases hB0 : B = 0
        · exfalso
          have hno_f := poleMultiplicity_eq_zero_of_mobius_C_ne_zero hp hf hL hshareTop hC0 hmob
          have hno_L : ∀ z : ℂ, poleMultiplicity L z = 0 := fun z ↦ by
            have hs := (sharesValue_zero_iff f L ⊤).mp hshareTop z
            rw [valueMultiplicity_top_eq_poleMultiplicity,
              valueMultiplicity_top_eq_poleMultiplicity, hno_f z] at hs
            by_contra hne; exact (Nat.lt_irrefl 0) (hs.mpr (Nat.pos_of_ne_zero hne))
          have hsub_eq : (fun z ↦ F z - A / C) =ᶠ[codiscrete ℂ]
              fun z ↦ -(A * D) / (C * (C * G z + D)) := by
            filter_upwards [hmob,
              codiscrete_ne_const_of_nonconst hGm hG_tr.not_eventuallyEq_codiscrete_const (-D / C)]
              with z hmz hden
            have hCG : C * G z + D ≠ 0 := fun h0 ↦ hden <| by
              rw [← eq_neg_of_add_eq_zero_left h0, mul_div_cancel_left₀ _ hC0]
            have hmz' : F z = (A * G z + B) / (C * G z + D) := hmz
            rw [hmz', hB0, add_zero, div_sub_div _ _ hCG hC0,
              div_eq_div_iff (mul_ne_zero hCG hC0) (mul_ne_zero hC0 hCG)]; ring
          have hdiv_le : targetDivisor F ((A / C : ℂ) : WithTop ℂ) ≤ targetDivisor G ⊤ := fun z ↦ by
            rw [targetDivisor_coe, targetDivisor_top,
              divisor_congr_codiscreteWithin (codiscreteWithin_mono (subset_univ _) hsub_eq)
                isOpen_univ]
            simp only [Function.locallyFinsuppWithin.posPart_apply,
              Function.locallyFinsuppWithin.negPart_apply]
            have hm_den : Meromorphic (fun w ↦ C * G w + D) :=
              ((Meromorphic.const C).fun_mul hGm).fun_add (Meromorphic.const D)
            rw [divisor_apply ((Meromorphic.const (-(A * D))).fun_div
                ((Meromorphic.const C).fun_mul hm_den)).meromorphicOn (mem_univ z),
              divisor_apply hGm.meromorphicOn (mem_univ z),
              show (fun i ↦ -(A * D) / (C * (C * G i + D))) =
                (fun _ ↦ -(A * D)) / (fun i ↦ C * (C * G i + D)) from rfl,
              meromorphicOrderAt_div (Meromorphic.const _ z)
                (((Meromorphic.const C).fun_mul hm_den) z),
              show (fun w ↦ C * (C * G w + D)) = (fun _ ↦ C) * (fun w ↦ C * G w + D) from rfl,
              meromorphicOrderAt_mul (Meromorphic.const C z) (hm_den z),
              meromorphicOrderAt_const,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (neg_ne_zero.mpr (mul_ne_zero hA0 hD0))),
              meromorphicOrderAt_const, ite_eq_right_iff.mpr (fun h ↦ absurd h hC0),
              zero_add, zero_sub]
            have hlin := meromorphicOrderAt_linear_comp hGm hG_tr.not_eventuallyEq_codiscrete_const
              hC0 (D := D) z
            lift meromorphicOrderAt G z to ℤ using hG_tr.meromorphicOrderAt_ne_top z with kG hkG
            by_cases hk0 : kG < 0
            · rw [hlin.1 (WithTop.coe_lt_coe.mpr hk0),
                show -(kG : WithTop ℤ) = ((-kG : ℤ) : WithTop ℤ) from rfl,
                WithTop.untop₀_coe, WithTop.untop₀_coe, posPart_def, negPart_def]
            · obtain ⟨hden_nn, hden_ntop⟩ := hlin.2 (WithTop.coe_le_coe.mpr (by omega))
              lift meromorphicOrderAt (fun w ↦ C * G w + D) z to ℤ using hden_ntop with kD hkD
              have := WithTop.coe_le_coe.mp hden_nn
              rw [show -(kD : WithTop ℤ) = ((-kD : ℤ) : WithTop ℤ) from rfl,
                WithTop.untop₀_coe, WithTop.untop₀_coe, posPart_def, negPart_def]
              omega
          obtain ⟨C_Gtop, hC_Gtop⟩ := ratW_top_bound_core hp hL
          have hLtop0 := truncatedLogCounting_eq_zero_of_forall_zero (f := L) (a := ⊤) fun z ↦ by
            rw [valueMultiplicity_top_eq_poleMultiplicity]; exact hno_L z
          obtain ⟨C₀, hC₀⟩ := transfer_counting_bound (κ := ((2 * m : ℕ) : ℝ)) (by positivity) hLf_O
            (D := (targetDivisor G ⊤).truncate₁)
            (fun z ↦ le_min (targetDivisor_nonneg G ⊤ z) zero_le_one)
            ⟨C_Gtop, fun r hr ↦ by
              rw [← reducedCountingFn_eq_truncate, reducedCountingFn_def]
              have := hC_Gtop r hr; rw [hLtop0 r, zero_add] at this; exact this⟩
          refine false_of_extra_small_value_F hp hn hf (div_ne_zero hA0 hC0) ⟨C₀, fun r hr1 ↦ ?_⟩
          have h1 : truncatedLogCounting F ((A / C : ℂ) : WithTop ℂ) r ≤
              truncatedLogCounting G ⊤ r := by
            rw [← reducedCountingFn_def, reducedCountingFn_eq_truncate,
              ← reducedCountingFn_def, reducedCountingFn_eq_truncate]
            exact Function.locallyFinsuppWithin.logCounting_le
              (fun z ↦ min_le_min_right 1 (hdiv_le z)) hr1
          have h2 := hC₀ r hr1; rw [← reducedCountingFn_eq_truncate, reducedCountingFn_def] at h2
          exact h1.trans h2
        · exfalso
          have hsub_eq : (fun z ↦ F z - B / D) =ᶠ[codiscrete ℂ]
              fun z ↦ ((A * D - B * C) / D) * G z / (C * G z + D) := by
            filter_upwards [hmob,
              codiscrete_ne_const_of_nonconst hGm hG_tr.not_eventuallyEq_codiscrete_const (-D / C)]
              with z hmz hden
            have hCG : C * G z + D ≠ 0 := fun h0 ↦ hden <| by
              rw [← eq_neg_of_add_eq_zero_left h0, mul_div_cancel_left₀ _ hC0]
            have hmz' : F z = (A * G z + B) / (C * G z + D) := hmz
            rw [hmz', div_sub_div _ _ hCG hD0, div_mul_eq_mul_div, div_div,
              div_eq_div_iff (mul_ne_zero hCG hD0) (mul_ne_zero hD0 hCG)]; ring
          have hdiv_le : targetDivisor F ((B / D : ℂ) : WithTop ℂ) ≤ targetDivisor G 0 := fun z ↦ by
            rw [targetDivisor_coe, targetDivisor_zero,
              divisor_congr_codiscreteWithin (codiscreteWithin_mono (subset_univ _) hsub_eq)
                isOpen_univ]
            simp only [Function.locallyFinsuppWithin.posPart_apply]
            have hm_num : Meromorphic (fun w ↦ ((A * D - B * C) / D) * G w) :=
              (Meromorphic.const _).fun_mul hGm
            have hm_den : Meromorphic (fun w ↦ C * G w + D) :=
              ((Meromorphic.const C).fun_mul hGm).fun_add (Meromorphic.const D)
            rw [divisor_apply (hm_num.fun_div hm_den).meromorphicOn (mem_univ z),
              divisor_apply hGm.meromorphicOn (mem_univ z),
              show (fun i ↦ (A * D - B * C) / D * G i / (C * G i + D)) =
                (fun w ↦ ((A * D - B * C) / D) * G w) / (fun w ↦ C * G w + D) from rfl,
              meromorphicOrderAt_div (hm_num z) (hm_den z),
              show (fun w ↦ ((A * D - B * C) / D) * G w) = (fun _ ↦ (A * D - B * C) / D) * G
                from rfl,
              meromorphicOrderAt_mul (Meromorphic.const _ z) (hGm z),
              meromorphicOrderAt_const,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (div_ne_zero hADBC hD0)), zero_add]
            have hlin := meromorphicOrderAt_linear_comp hGm hG_tr.not_eventuallyEq_codiscrete_const
              hC0 (D := D) z
            lift meromorphicOrderAt G z to ℤ using hG_tr.meromorphicOrderAt_ne_top z with kG hkG
            by_cases hk : 0 < kG
            · have htG := tendsto_zero_of_meromorphicOrderAt_pos
                (by rw [← hkG]; exact WithTop.coe_lt_coe.mpr hk)
              have hord_den : meromorphicOrderAt (fun w ↦ C * G w + D) z = 0 :=
                (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hm_den z)).mp
                  ⟨D, hD0, by
                    simpa using ((tendsto_const_nhds (x := C)).mul htG).add
                      (tendsto_const_nhds (x := D))⟩
              rw [hord_den, sub_zero]
            · by_cases hk0 : kG < 0
              · rw [hlin.1 (WithTop.coe_lt_coe.mpr hk0),
                  ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self]; simp
              · have hk_eq : kG = 0 := by omega
                obtain ⟨hden_nn, hden_ntop⟩ := hlin.2 (WithTop.coe_le_coe.mpr (by omega))
                lift meromorphicOrderAt (fun w ↦ C * G w + D) z to ℤ using hden_ntop with kD hkD
                have := WithTop.coe_le_coe.mp hden_nn
                rw [hk_eq, ← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.untop₀_coe,
                  WithTop.untop₀_coe, posPart_def, posPart_def]
                omega
          obtain ⟨C₀, hC₀⟩ := hG0_bd
          refine false_of_extra_small_value_F hp hn hf (div_ne_zero hB0 hD0) ⟨C₀, fun r hr1 ↦ ?_⟩
          have h1 : truncatedLogCounting F ((B / D : ℂ) : WithTop ℂ) r ≤
              truncatedLogCounting G 0 r := by
            rw [← reducedCountingFn_def, reducedCountingFn_eq_truncate,
              ← reducedCountingFn_def, reducedCountingFn_eq_truncate]
            exact Function.locallyFinsuppWithin.logCounting_le
              (fun z ↦ min_le_min_right 1 (hdiv_le z)) hr1
          exact h1.trans (hC₀ r hr1)

end Case2Subcases

end Papers.arxiv_2009_12854
