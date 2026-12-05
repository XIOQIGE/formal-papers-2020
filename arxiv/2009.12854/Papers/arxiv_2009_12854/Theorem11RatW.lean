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
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2009_12854.Defs

import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Papers.arxiv_2009_12854.LemmasPhi
import Papers.arxiv_2009_12854.PolyClaims
import Papers.arxiv_2009_12854.Theorem11Mobius

/-!
# Counting Bounds for `ratW` in Case 2 of Repaired Theorem 1.1

Formalizes the polynomial structure, Valiron characteristic bounds, and truncated counting bounds
for `ratW(f)` at `0`, `\infty`, and `\beta_j`, together with the extra-small-value contradiction
needed in Case 2 of repaired Theorem 1.1, under standard Lean axioms.
-/

public section

open Asymptotics Filter Function MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution

namespace Papers.arxiv_2009_12854


/-! ### Part 4: `ratW` Structure, Counting Bounds, and Case 2 Subcases -/

section Case2Subcases

private noncomputable def numPoly (a : ℂ) (n : ℕ) : ℂ[X] := -(C a * X ^ n)

/-- Denominator polynomial `b X^(2m) + c X^m + d` of the rational function `ratW`. -/
noncomputable def denPoly (b c d : ℂ) (m : ℕ) : ℂ[X] :=
  C b * X ^ (2 * m) + C c * X ^ m + C d

/-- Evaluation formula for `denPoly`. -/
theorem denPoly_eval (b c d : ℂ) (m : ℕ) (z : ℂ) :
    (denPoly b c d m).eval z = b * z ^ (2 * m) + c * z ^ m + d := by
  simp [denPoly]

private lemma ratW_eq_div_poly (a b c d : ℂ) (n m : ℕ) (z : ℂ) :
    ratW a b c d n m z = (numPoly a n).eval z / (denPoly b c d m).eval z := by
  rw [ratW_def, numPoly, denPoly]; simp

private lemma numPoly_natDegree {a : ℂ} (ha0 : a ≠ 0) (n : ℕ) :
    (numPoly a n).natDegree = n ∧ numPoly a n ≠ 0 :=
  ⟨by rw [numPoly, natDegree_neg, natDegree_C_mul_X_pow n a ha0],
   by rw [numPoly, neg_ne_zero]; exact mul_ne_zero (C_ne_zero.mpr ha0) (pow_ne_zero n X_ne_zero)⟩

theorem denPoly_natDegree {b c d : ℂ} (hb0 : b ≠ 0) {m : ℕ} (hm1 : 1 ≤ m) :
    (denPoly b c d m).natDegree = 2 * m ∧ denPoly b c d m ≠ 0 := by
  have hlead := natDegree_C_mul_X_pow (2 * m) b hb0
  have hrem : (C c * X ^ m + C d : ℂ[X]).natDegree < 2 * m :=
    (natDegree_add_le _ _).trans_lt (max_lt
      ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega))
        (by simpa using (show 0 < 2 * m by omega)))
  have hdeg : (denPoly b c d m).natDegree = 2 * m := by
    rw [denPoly, add_assoc,
      natDegree_add_eq_left_of_natDegree_lt (by simpa only [hlead] using hrem), hlead]
  exact ⟨hdeg, fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega⟩

private lemma isCoprime_numPoly_denPoly {a b c d : ℂ} {n m : ℕ}
    (ha0 : a ≠ 0) (hd0 : d ≠ 0) (hm1 : 1 ≤ m) :
    IsCoprime (numPoly a n) (denPoly b c d m) := by
  set D₁ : ℂ[X] := C b * X ^ (2 * m - 1) + C c * X ^ (m - 1)
  have hD₀ : denPoly b c d m = X * D₁ + C d := by
    dsimp only [denPoly, D₁]
    rw [mul_add, mul_left_comm X (C b), ← pow_succ', Nat.sub_add_cancel (by omega),
      mul_left_comm X (C c), ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hcopX : IsCoprime X (denPoly b c d m) :=
    ⟨-C d⁻¹ * D₁, C d⁻¹, by
      rw [hD₀]; have hdd : C d⁻¹ * C d = (1 : ℂ[X]) := by rw [← C_mul, inv_mul_cancel₀ hd0, map_one]
      linear_combination hdd⟩
  obtain ⟨u, v, huv⟩ := hcopX.pow_left (m := n)
  refine ⟨-(C a⁻¹ * u), v, ?_⟩
  have haa : C a⁻¹ * C a = (1 : ℂ[X]) := by rw [← C_mul, inv_mul_cancel₀ ha0, map_one]
  dsimp only [numPoly]
  calc -(C a⁻¹ * u) * -(C a * X ^ n) + v * denPoly b c d m
      = (C a⁻¹ * C a) * (u * X ^ n) + v * denPoly b c d m := by ring
    _ = 1 := by rw [haa, one_mul, huv]

theorem denPoly_roots_simple {b c d : ℂ} {m : ℕ} (hm1 : 1 ≤ m) (hb0 : b ≠ 0) (hd0 : d ≠ 0)
    (hdisc1 : c ^ 2 / (4 * b * d) ≠ 1) :
    (∀ δ ∈ (denPoly b c d m).roots.toFinset, (denPoly b c d m).rootMultiplicity δ = 1 ∧ δ ≠ 0) ∧
    (denPoly b c d m).roots.toFinset.card = 2 * m := by
  classical
  obtain ⟨hdeg, hne⟩ := denPoly_natDegree (c := c) (d := d) hb0 hm1
  have h1 : ∀ δ ∈ (denPoly b c d m).roots.toFinset,
      (denPoly b c d m).rootMultiplicity δ = 1 ∧ δ ≠ 0 := fun δ hδ ↦ by
    have hroot : (denPoly b c d m).IsRoot δ := by
      simpa [Multiset.mem_toFinset, mem_roots hne] using hδ
    have hev : b * δ ^ (2 * m) + c * δ ^ m + d = 0 := by simpa [denPoly, IsRoot] using hroot
    have hδ0 : δ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by omega), zero_pow (by omega)] at hev; simp [hd0] at hev
    have hder : (denPoly b c d m).derivative.eval δ ≠ 0 := fun hd_ev ↦ by
      have hmul : δ * (denPoly b c d m).derivative.eval δ =
          (m : ℂ) * δ ^ m * (2 * b * δ ^ m + c) := by
        simp only [denPoly, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
          derivative_X_pow, add_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        have hp1 : δ * δ ^ (2 * m - 1) = δ ^ m * δ ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega), two_mul, pow_add]
        have hp2 : δ * δ ^ (m - 1) = δ ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        push_cast; linear_combination 2 * (m : ℂ) * b * hp1 + (m : ℂ) * c * hp2
      rw [hd_ev, mul_zero] at hmul
      have hlin : 2 * b * δ ^ m + c = 0 := (mul_eq_zero.mp hmul.symm).resolve_left
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero m hδ0))
      have hquad : c ^ 2 - 4 * b * d = 0 := by
        rw [show δ ^ (2 * m) = (δ ^ m) ^ 2 by rw [mul_comm, pow_mul]] at hev
        linear_combination (2 * b * δ ^ m + c) * hlin - 4 * b * hev
      exact hdisc1 ((div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (by norm_num) hb0) hd0)).mpr
        (sub_eq_zero.mp hquad))
    have hge1 : 1 ≤ (denPoly b c d m).rootMultiplicity δ := (rootMultiplicity_pos hne).mpr hroot
    have hle1 : (denPoly b c d m).rootMultiplicity δ ≤ 1 := by
      by_contra! hgt; exact hder ((one_lt_rootMultiplicity_iff_isRoot hne).mp hgt).2
    exact ⟨by omega, hδ0⟩
  have hsum := Multiset.toFinset_sum_count_eq (denPoly b c d m).roots
  rw [← (IsAlgClosed.splits (denPoly b c d m)).natDegree_eq_card_roots, hdeg] at hsum
  refine ⟨h1, ?_⟩
  rw [← hsum, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun δ hδ ↦ by rw [Polynomial.count_roots, (h1 δ hδ).1]

private lemma omega_beta_set_props {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) :
    ∃ S_ω : Finset ℂ, (∀ ω ∈ S_ω, IsOmegaRoot c d n m ω) ∧ S_ω.card = m ∧
      Set.InjOn (fun ω ↦ a / gammaValCorrected b c n m ω) (S_ω : Set ℂ) ∧
      (∀ ω ∈ S_ω, a / gammaValCorrected b c n m ω ≠ 0 ∧ a / gammaValCorrected b c n m ω ≠ 1) := by
  classical
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with
    ⟨hm1, h2mn, hcop, ha0, hb0, hc0, hd0, _, _, hga⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm0 : (n : ℂ) - m ≠ 0 := fun h ↦ by
    have : n = m := Nat.cast_injective (sub_eq_zero.mp h); omega
  let κ : ℂ := 2 * (n : ℂ) * d / (c * ((n : ℂ) - m))
  have hκ0 : κ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hn0) hd0) (mul_ne_zero hc0 hnm0)
  let Pω : ℂ[X] := X ^ m + C κ
  have hPω_deg : Pω.natDegree = m := by
    have h1 : (X ^ m : ℂ[X]).natDegree = m := natDegree_X_pow m
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; simp; omega), h1]
  have hPω_ne : Pω ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hPω_deg; omega
  have hmem : ∀ ω, ω ∈ Pω.roots.toFinset → IsOmegaRoot c d n m ω := fun ω hω ↦ by
    rw [isOmegaRoot_def]; simpa [Pω, κ, Multiset.mem_toFinset, mem_roots hPω_ne, IsRoot] using hω
  refine ⟨Pω.roots.toFinset, hmem, ?_, ?_, fun ω hω ↦ ?_⟩
  · have hsum := Multiset.toFinset_sum_count_eq Pω.roots
    rw [← (IsAlgClosed.splits Pω).natDegree_eq_card_roots, hPω_deg] at hsum
    have hcount1 : ∀ ω ∈ Pω.roots.toFinset, Pω.roots.count ω = 1 := fun ω hω ↦ by
      rw [Polynomial.count_roots]
      have hr : Pω.IsRoot ω := by simpa [Multiset.mem_toFinset, mem_roots hPω_ne] using hω
      have hω0 : ω ≠ 0 := fun h0 ↦
        hκ0 (by simpa [Pω, IsRoot, h0, zero_pow (by omega : m ≠ 0)] using hr)
      have hder : Pω.derivative.eval ω ≠ 0 := by
        simp only [Pω, derivative_add, derivative_X_pow, derivative_C, add_zero, eval_mul,
          eval_pow, eval_X, eval_C]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hω0)
      have hge1 : 1 ≤ Pω.rootMultiplicity ω := (rootMultiplicity_pos hPω_ne).mpr hr
      have hle1 : Pω.rootMultiplicity ω ≤ 1 := by
        by_contra! hgt; exact hder ((one_lt_rootMultiplicity_iff_isRoot hPω_ne).mp hgt).2
      omega
    rw [← hsum, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun ω hω ↦ (hcount1 ω hω).symm
  · intro ω₁ hω₁ ω₂ hω₂ hβ
    have ho₁ := hmem ω₁ hω₁; have ho₂ := hmem ω₂ hω₂
    have hγ₁ := (ratW_sub_betaCorrected_eq hp ho₁).1
    have hγ₂ := (ratW_sub_betaCorrected_eq hp ho₂).1
    have hγ_eq : gammaValCorrected b c n m ω₁ = gammaValCorrected b c n m ω₂ :=
      (mul_left_cancel₀ ha0 ((div_eq_div_iff hγ₁ hγ₂).mp hβ)).symm
    have hm₁ : ω₁ ^ m = -κ := eq_neg_of_add_eq_zero_left ((isOmegaRoot_def _ _ _ _ _).mp ho₁)
    have hm₂ : ω₂ ^ m = -κ := eq_neg_of_add_eq_zero_left ((isOmegaRoot_def _ _ _ _ _).mp ho₂)
    have hω₁_ne : ω₁ ≠ 0 := fun h0 ↦ hκ0 (neg_eq_zero.mp (by rw [← hm₁, h0, zero_pow (by omega)]))
    have hω₂_ne : ω₂ ≠ 0 := fun h0 ↦ hκ0 (neg_eq_zero.mp (by rw [← hm₂, h0, zero_pow (by omega)]))
    have hnum_eq : 2 * b * (m : ℂ) * ω₁ ^ (2 * m) + c * (m : ℂ) * ω₁ ^ m =
        2 * b * (m : ℂ) * ω₂ ^ (2 * m) + c * (m : ℂ) * ω₂ ^ m := by
      rw [show ω₁ ^ (2 * m) = (ω₁ ^ m) ^ 2 by rw [mul_comm, pow_mul],
        show ω₂ ^ (2 * m) = (ω₂ ^ m) ^ 2 by rw [mul_comm, pow_mul], hm₁, hm₂]
    have hnum_ne : 2 * b * (m : ℂ) * ω₁ ^ (2 * m) + c * (m : ℂ) * ω₁ ^ m ≠ 0 := fun h0 ↦
      hγ₁ (by rw [gammaValCorrected_def, h0, zero_div, neg_zero])
    rw [gammaValCorrected_def, gammaValCorrected_def, neg_inj, hnum_eq] at hγ_eq
    have hn_eq : ω₁ ^ n = ω₂ ^ n := mul_left_cancel₀ hn0 <|
      (mul_left_cancel₀ (hnum_eq ▸ hnum_ne) ((div_eq_div_iff
        (mul_ne_zero hn0 (pow_ne_zero n hω₁_ne))
        (mul_ne_zero hn0 (pow_ne_zero n hω₂_ne))).mp hγ_eq)).symm
    exact (div_eq_one_iff_eq hω₂_ne).mp (pow_coprime_eq_one hcop
      (by rw [div_pow, hn_eq, div_self (pow_ne_zero n hω₂_ne)])
      (by rw [div_pow, hm₁, hm₂, div_self (neg_ne_zero.mpr hκ0)]))
  · have hγ := (ratW_sub_betaCorrected_eq hp (hmem ω hω)).1
    exact ⟨div_ne_zero ha0 hγ, fun h1 ↦ hga ω (hmem ω hω) ((div_eq_one_iff_eq hγ).mp h1)⟩

theorem ratW_characteristic_and_transcendental {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) {f : ℂ → ℂ} (hf : IsTranscendental f) :
    let F : ℂ → ℂ := fun z ↦ ratW a b c d n m (f z)
    Meromorphic F ∧
      (fun r ↦ characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) ∧
      IsTranscendental F := by
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with ⟨hm1, h2mn, _, ha0, hb0, _, hd0, _, _,
    _⟩
  intro F
  have hFeq : F = fun z ↦ (numPoly a n).eval (f z) / (denPoly b c d m).eval (f z) :=
    funext fun z ↦ ratW_eq_div_poly a b c d n m (f z)
  have hFm : Meromorphic F := hFeq ▸ meromorphic_polynomial_div_comp _ _ hf.meromorphic
  have hO : (fun r ↦ characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r) =O[atTop]
      (1 : ℝ → ℝ) := by
    have h1 := isBigO_characteristic_polynomial_div_comp_sub_of_coprime
      (P := numPoly a n) (Q := denPoly b c d m)
      (numPoly_natDegree ha0 n).2 (denPoly_natDegree (c := c) (d := d) hb0 hm1).2
      (isCoprime_numPoly_denPoly (c := c) ha0 hd0 hm1) hf.meromorphic
      hf.not_eventuallyEq_codiscrete_const
    rw [(numPoly_natDegree ha0 n).1, (denPoly_natDegree (c := c) (d := d) hb0 hm1).1,
      max_eq_left (by exact_mod_cast (by omega : 2 * m ≤ n) : ((2 * m : ℕ) : ℝ) ≤ (n : ℝ))] at h1
    simpa only [← hFeq] using h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact ⟨hFm, hO, isTranscendental_of_char_sub_mul_isBigO hf hFm hn_pos hO⟩

theorem ratW_pole_zero_formula {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) {f : ℂ → ℂ} (hf : IsTranscendental f) (z : ℂ) :
    let F : ℂ → ℂ := fun w ↦ ratW a b c d n m (f w)
    let S_δ : Finset ℂ := (denPoly b c d m).roots.toFinset
    (0 < poleMultiplicity f z → poleMultiplicity F z = (n - 2 * m) * poleMultiplicity f z) ∧
    (poleMultiplicity f z = 0 →
      (∀ δ ∈ S_δ, 0 < valueMultiplicity f (δ : WithTop ℂ) z →
        poleMultiplicity F z = valueMultiplicity f (δ : WithTop ℂ) z) ∧
      ((∀ δ ∈ S_δ, valueMultiplicity f (δ : WithTop ℂ) z = 0) → poleMultiplicity F z = 0)) ∧
    zeroMultiplicity F z = n * zeroMultiplicity f z := by
  classical
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with
    ⟨hm1, h2mn, _, ha0, hb0, _, hd0, _, hdisc1, _⟩
  intro F S_δ
  have hFm := (ratW_characteristic_and_transcendental hp hf).1
  have hord_F : meromorphicOrderAt F z =
      meromorphicOrderAt (fun w ↦ (numPoly a n).eval (f w)) z -
        meromorphicOrderAt (fun w ↦ (denPoly b c d m).eval (f w)) z := by
    rw [show F = (fun w ↦ (numPoly a n).eval (f w)) / (fun w ↦ (denPoly b c d m).eval (f w)) from
        funext fun w ↦ ratW_eq_div_poly a b c d n m (f w),
      meromorphicOrderAt_div (meromorphic_polynomial_comp _ hf.meromorphic z)
        (meromorphic_polynomial_comp _ hf.meromorphic z)]
  have hsimp := (denPoly_roots_simple hm1 hb0 hd0 hdisc1).1
  have hN_np : poleMultiplicity f z = 0 →
      meromorphicOrderAt (fun w ↦ (numPoly a n).eval (f w)) z =
        ((n * zeroMultiplicity f z : ℕ) : WithTop ℤ) := fun hnp ↦ by
    rw [show (fun w ↦ (numPoly a n).eval (f w)) = (fun _ ↦ -a) * (f ^ n) from
        funext fun w ↦ by simp [numPoly],
      meromorphicOrderAt_mul (Meromorphic.const (-a) z) ((hf.meromorphic z).pow n),
      meromorphicOrderAt_const, ite_eq_right_iff.mpr (fun h ↦ absurd h (neg_ne_zero.mpr ha0)),
      zero_add, meromorphicOrderAt_pow (hf.meromorphic z),
      meromorphicOrderAt_eq_of_nonneg_ne_top hf.meromorphic
        ((poleMultiplicity_eq_zero_iff_nonneg hf.meromorphic z).mp hnp)
        (hf.meromorphicOrderAt_ne_top z)]
    norm_cast
  have hD_np : poleMultiplicity f z = 0 →
      meromorphicOrderAt (fun w ↦ (denPoly b c d m).eval (f w)) z =
        ((∑ δ ∈ S_δ, valueMultiplicity f (δ : WithTop ℂ) z : ℕ) : WithTop ℤ) := fun hnp ↦ by
    rw [meromorphicOrderAt_polynomial_comp_of_nonpole (denPoly_natDegree (c := c) (d :=
      d) hb0 hm1).2
      hf.meromorphic hf.not_eventuallyEq_codiscrete_const hnp]
    congr 1
    exact Finset.sum_congr rfl fun δ hδ ↦ by rw [(hsimp δ hδ).1, one_mul]
  have hpole_case : 0 < poleMultiplicity f z →
      meromorphicOrderAt F z =
        ((-(((n - 2 * m) * poleMultiplicity f z : ℕ) : ℤ) : ℤ) : WithTop ℤ) :=
    fun hpf ↦ by
      rw [hord_F, meromorphicOrderAt_polynomial_comp_at_pole (numPoly_natDegree ha0 n).2
          hf.meromorphic hpf,
        meromorphicOrderAt_polynomial_comp_at_pole (denPoly_natDegree (c := c) (d := d) hb0 hm1).2
          hf.meromorphic hpf,
        (numPoly_natDegree ha0 n).1, (denPoly_natDegree (c := c) (d := d) hb0 hm1).1]
      change (((-((n * poleMultiplicity f z : ℕ) : ℤ) : ℤ) : WithTop ℤ) -
        ((-(2 * m * poleMultiplicity f z : ℕ) : ℤ) : WithTop ℤ)) =
        ((-(((n - 2 * m) * poleMultiplicity f z : ℕ) : ℤ) : ℤ) : WithTop ℤ)
      rw [← WithTop.LinearOrderedAddCommGroup.coe_sub]; refine congrArg WithTop.some ?_
      push_cast [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right _ (by omega : 2 * m ≤ n))]; ring
  refine ⟨fun hpf ↦ ?_, fun hnp ↦ ⟨fun δ hδ hpos ↦ ?_, fun hall ↦ ?_⟩, ?_⟩
  · rw [poleMultiplicity_def, divisor_apply hFm.meromorphicOn (mem_univ z), hpole_case hpf]
    simp only [WithTop.untop₀_coe, neg_neg, Int.toNat_natCast]
  · have hzm0 : zeroMultiplicity f z = 0 := by
      have h0 := valueMultiplicity_eq_zero_of_ne_of_pos hf.meromorphic
        (WithTop.coe_eq_coe.not.mpr (hsimp δ hδ).2) hpos
      rw [valueMultiplicity_coe_eq_zeroMultiplicity] at h0; simpa only [sub_zero] using h0
    have hsum_eq := Finset.sum_eq_single δ
      (fun δ' _ hne ↦ valueMultiplicity_eq_zero_of_ne_of_pos hf.meromorphic
        (WithTop.coe_eq_coe.not.mpr hne.symm) hpos) (fun h ↦ absurd hδ h)
    rw [poleMultiplicity_def, divisor_apply hFm.meromorphicOn (mem_univ z), hord_F, hN_np hnp, hzm0,
      mul_zero, hD_np hnp, hsum_eq, ← WithTop.coe_natCast, ← WithTop.coe_natCast,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.untop₀_coe]
    simp
  · rw [poleMultiplicity_def, divisor_apply hFm.meromorphicOn (mem_univ z), hord_F, hN_np hnp,
      hD_np hnp, Finset.sum_eq_zero hall, Nat.cast_zero, sub_zero, ← WithTop.coe_natCast,
      WithTop.untop₀_coe]
    simp only [Int.toNat_eq_zero, Left.neg_nonpos_iff, Nat.cast_nonneg]
  · by_cases hpf : 0 < poleMultiplicity f z
    · have hzf : zeroMultiplicity f z = 0 := by
        have h0 := valueMultiplicity_eq_zero_of_ne_of_pos hf.meromorphic
          (WithTop.top_ne_coe (a := (0 : ℂ))) (by rwa [valueMultiplicity_top_eq_poleMultiplicity])
        rw [valueMultiplicity_coe_eq_zeroMultiplicity] at h0; simpa only [sub_zero] using h0
      rw [hzf, mul_zero, zeroMultiplicity_def, divisor_apply hFm.meromorphicOn (mem_univ z),
        hpole_case hpf]
      simp only [WithTop.untop₀_coe, Int.toNat_eq_zero, Left.neg_nonpos_iff, Nat.cast_nonneg]
    · have hnp : poleMultiplicity f z = 0 := by omega
      by_cases hex : ∃ δ ∈ S_δ, 0 < valueMultiplicity f (δ : WithTop ℂ) z
      · obtain ⟨δ, hδ, hpos⟩ := hex
        have hzf : zeroMultiplicity f z = 0 := by
          have h0 := valueMultiplicity_eq_zero_of_ne_of_pos hf.meromorphic
            (WithTop.coe_eq_coe.not.mpr (hsimp δ hδ).2) hpos
          rw [valueMultiplicity_coe_eq_zeroMultiplicity] at h0; simpa only [sub_zero] using h0
        rw [hzf, mul_zero, zeroMultiplicity_def, divisor_apply hFm.meromorphicOn (mem_univ z),
          hord_F, hN_np hnp, hzf, mul_zero, hD_np hnp, ← WithTop.coe_natCast, ← WithTop.coe_natCast,
          ← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.untop₀_coe]
        simp only [Nat.cast_zero, zero_sub, Int.toNat_eq_zero, Left.neg_nonpos_iff,
          Nat.cast_nonneg]
      · push Not at hex
        rw [zeroMultiplicity_def, divisor_apply hFm.meromorphicOn (mem_univ z), hord_F, hN_np hnp,
          hD_np hnp, Finset.sum_eq_zero fun δ hδ ↦ Nat.eq_zero_of_le_zero (hex δ hδ),
          Nat.cast_zero, sub_zero, ← WithTop.coe_natCast, WithTop.untop₀_coe, Int.toNat_natCast]

theorem ratW_top_bound_core {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) {f : ℂ → ℂ} (hf : IsTranscendental f) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting (fun z ↦ ratW a b c d n m (f z)) ⊤ r ≤
        truncatedLogCounting f ⊤ r + ((2 * m : ℕ) : ℝ) * characteristic f ⊤ r + C := by
  classical
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with ⟨hm1, _, _, _, hb0, _, hd0, _, hdisc1,
    _⟩
  set F : ℂ → ℂ := fun z ↦ ratW a b c d n m (f z)
  set S_δ : Finset ℂ := (denPoly b c d m).roots.toFinset
  have hSδ_card := (denPoly_roots_simple hm1 hb0 hd0 hdisc1).2
  have hdiv_le : (divisor F univ)⁻.truncate₁ ≤
      (divisor f univ)⁻.truncate₁ + ∑ δ ∈ S_δ, (targetDivisor f (δ : WithTop ℂ)).truncate₁ := by
    intro z
    simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_sum,
      Pi.add_apply, Finset.sum_apply, Function.locallyFinsuppWithin.truncate₁,
      Function.locallyFinsuppWithin.truncate_apply]
    have hnn_top : 0 ≤ (divisor f univ)⁻ z := (negPart_nonneg (divisor f univ)) z
    have hnn_δ : ∀ δ ∈ S_δ, 0 ≤ min ((targetDivisor f (δ : WithTop ℂ)) z) 1 := fun δ _ ↦
      le_min (targetDivisor_nonneg f (δ : WithTop ℂ) z) zero_le_one
    by_cases hpF : 0 < poleMultiplicity F z
    · rw [show min ((divisor F univ)⁻ z) 1 = 1 by
        have : 0 < (divisor F univ)⁻ z := by
          rw [← targetDivisor_top, ← int_cast_valueMultiplicity,
            valueMultiplicity_top_eq_poleMultiplicity]; omega
        omega]
      by_cases hpf : 0 < poleMultiplicity f z
      · have : min ((divisor f univ)⁻ z) 1 = 1 := by
          have : 0 < (divisor f univ)⁻ z := by
            rw [← targetDivisor_top, ← int_cast_valueMultiplicity,
              valueMultiplicity_top_eq_poleMultiplicity]; omega
          omega
        linarith [Finset.sum_nonneg hnn_δ]
      · have hex : ∃ δ ∈ S_δ, 0 < valueMultiplicity f (δ : WithTop ℂ) z := by
          by_contra! hall
          exact absurd ((ratW_pole_zero_formula hp hf z).2.1 (by omega) |>.2 fun δ hδ ↦
            Nat.eq_zero_of_le_zero (hall δ hδ)) hpF.ne'
        obtain ⟨δ₀, hδ₀, hpos₀⟩ := hex
        have h1 : (1 : ℤ) ≤ min ((targetDivisor f (δ₀ : WithTop ℂ)) z) 1 := by
          rw [← int_cast_valueMultiplicity]; omega
        have := Finset.single_le_sum hnn_δ hδ₀; have := le_min hnn_top zero_le_one; omega
    · rw [show min ((divisor F univ)⁻ z) 1 = 0 by
        have : (divisor F univ)⁻ z = 0 := by
          rw [← targetDivisor_top, ← int_cast_valueMultiplicity,
            valueMultiplicity_top_eq_poleMultiplicity]; omega
        simp [this]]
      exact add_nonneg (le_min hnn_top zero_le_one) (Finset.sum_nonneg hnn_δ)
  obtain ⟨C, hC⟩ := exists_sum_truncatedLogCounting_le (f := f) (g := f) (S := S_δ) (c := 1)
    fun δ _ ↦ by simpa only [one_mul] using
      exists_truncatedLogCounting_le_characteristic_add hf.meromorphic (δ : WithTop ℂ)
  refine ⟨C, fun r hr ↦ ?_⟩
  have h1 := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
  rw [← truncatedLogCounting_top, map_add, map_sum, Pi.add_apply, Finset.sum_apply,
    ← truncatedLogCounting_top] at h1
  have h2 : ∑ δ ∈ S_δ, (targetDivisor f (δ : WithTop ℂ)).truncate₁.logCounting r =
      ∑ δ ∈ S_δ, truncatedLogCounting f (δ : WithTop ℂ) r :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [← reducedCountingFn_eq_truncate, reducedCountingFn_def]
  have h3 := hC r hr; rw [hSδ_card, mul_one] at h3; linarith

private lemma ratW_beta_bound {a b c d : ℂ} {n m : ℕ} (hp : IsPolyParamsCorrected a b c d n m)
    {f : ℂ → ℂ} (hf : IsTranscendental f) {ω : ℂ} (hω : IsOmegaRoot c d n m ω) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting (fun z ↦ ratW a b c d n m (f z))
        ((a / gammaValCorrected b c n m ω : ℂ) : WithTop ℂ) r ≤
        ((n : ℝ) - 2) * characteristic f ⊤ r + C := by
  classical
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with ⟨hm1, h2mn, _, ha0, hb0, _, _, _, _, _⟩
  set F : ℂ → ℂ := fun z ↦ ratW a b c d n m (f z)
  set γ := gammaValCorrected b c n m ω
  set Q : ℂ[X] := C γ * X ^ n + C b * X ^ (2 * m) + C c * X ^ m + C d
  obtain ⟨hγ_ne, _, ⟨R, hQR⟩, _, hrat_sub⟩ := ratW_sub_betaCorrected_eq hp hω
  have hQR' : Q = (X - C ω) ^ 3 * R := hQR
  have hQ_deg : Q.natDegree = n := by
    have hlead := natDegree_C_mul_X_pow n γ hγ_ne
    have hrem : (C b * X ^ (2 * m) + C c * X ^ m + C d : ℂ[X]).natDegree < n :=
      (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt
        ((natDegree_C_mul_X_pow_le _ _).trans_lt h2mn)
        ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega))))
          (by simpa using (show 0 < n by omega)))
    rw [show Q = C γ * X ^ n + (C b * X ^ (2 * m) + C c * X ^ m + C d) by dsimp only [Q]; ring,
      natDegree_add_eq_left_of_natDegree_lt (by simpa only [hlead] using hrem), hlead]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; omega
  have hR_ne : R ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQR', h0, mul_zero])
  have hR_deg : R.natDegree = n - 3 := by
    have h1 : Q.natDegree = ((X - C ω) ^ 3).natDegree + R.natDegree := by
      rw [hQR', natDegree_mul (pow_ne_zero 3 (X_sub_C_ne_zero ω)) hR_ne]
    rw [natDegree_pow, natDegree_X_sub_C, mul_one, hQ_deg] at h1; omega
  have hsub_cod : (fun z ↦ F z - a / γ) =ᶠ[codiscrete ℂ]
      fun z ↦ -(a * Q.eval (f z)) / (γ * (denPoly b c d m).eval (f z)) := by
    filter_upwards [codiscrete_polynomial_comp_ne_zero (denPoly_natDegree (c := c) (d :=
      d) hb0 hm1).2
      hf.meromorphic hf.not_eventuallyEq_codiscrete_const] with z hz
    have hsub := hrat_sub (f z) (by simpa [denPoly] using hz)
    simpa [F, Q, denPoly] using hsub
  have hdiv_le : (targetDivisor F ((a / γ : ℂ) : WithTop ℂ)).truncate₁ ≤
      (targetDivisor f (ω : WithTop ℂ)).truncate₁ + targetDivisor (fun z ↦ R.eval (f z)) 0 := by
    intro z; simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply]
    have hnn1 : 0 ≤ min ((targetDivisor f (ω : WithTop ℂ)) z) 1 :=
      le_min (targetDivisor_nonneg f (ω : WithTop ℂ) z) zero_le_one
    have hnn2 : 0 ≤ targetDivisor (fun w ↦ R.eval (f w)) 0 z :=
      targetDivisor_nonneg (fun w ↦ R.eval (f w)) 0 z
    by_cases hpos : 0 < valueMultiplicity F ((a / γ : ℂ) : WithTop ℂ) z
    · rw [show min ((targetDivisor F ((a / γ : ℂ) : WithTop ℂ)) z) 1 = 1 by
        rw [← int_cast_valueMultiplicity]; omega]
      have hF_ord : 0 < meromorphicOrderAt (fun w ↦ F w - a / γ) z := by
        rw [valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def,
          divisor_apply ((ratW_characteristic_and_transcendental hp hf).1.fun_sub
            (Meromorphic.const _)).meromorphicOn (mem_univ z)] at hpos
        change 0 < (meromorphicOrderAt (fun w ↦ F w - a / γ) z).untop₀.toNat at hpos
        cases ho : meromorphicOrderAt (fun w ↦ F w - a / γ) z with
        | top => simp
        | coe k =>
          rw [ho, WithTop.untop₀_coe] at hpos; exact WithTop.coe_lt_coe.mpr (by omega)
      have hord_eq : meromorphicOrderAt (fun w ↦ F w - a / γ) z =
          meromorphicOrderAt (fun w ↦ Q.eval (f w)) z -
            meromorphicOrderAt (fun w ↦ (denPoly b c d m).eval (f w)) z := by
        rw [meromorphicOrderAt_congr (hsub_cod.filter_mono (nhdsNE_le_codiscrete z)),
          show (fun w ↦ -(a * Q.eval (f w)) / (γ * (denPoly b c d m).eval (f w))) =
            ((fun _ ↦ -a) * (fun w ↦ Q.eval (f w))) /
              ((fun _ ↦ γ) * (fun w ↦ (denPoly b c d m).eval (f w))) from
            funext fun _ ↦ by simp [neg_mul],
          meromorphicOrderAt_div
            ((Meromorphic.const (-a) z).mul (meromorphic_polynomial_comp Q hf.meromorphic z))
            ((Meromorphic.const γ z).mul (meromorphic_polynomial_comp _ hf.meromorphic z)),
          meromorphicOrderAt_mul (Meromorphic.const (-a) z)
            (meromorphic_polynomial_comp Q hf.meromorphic z),
          meromorphicOrderAt_mul (Meromorphic.const γ z)
            (meromorphic_polynomial_comp _ hf.meromorphic z),
          meromorphicOrderAt_const, ite_eq_right_iff.mpr (fun h ↦ absurd h (neg_ne_zero.mpr ha0)),
          zero_add, meromorphicOrderAt_const, ite_eq_right_iff.mpr (fun h ↦ absurd h hγ_ne),
          zero_add]
      have hnp : poleMultiplicity f z = 0 := by
        by_contra hpf0
        have hpf : 0 < poleMultiplicity f z := Nat.pos_of_ne_zero hpf0
        have hQ_o := meromorphicOrderAt_polynomial_comp_at_pole hQ_ne hf.meromorphic hpf
        have hD_o := meromorphicOrderAt_polynomial_comp_at_pole
          (denPoly_natDegree (c := c) (d := d) hb0 hm1).2 hf.meromorphic hpf
        rw [hQ_deg] at hQ_o; rw [(denPoly_natDegree (c := c) (d := d) hb0 hm1).1] at hD_o
        rw [hord_eq, hQ_o, hD_o] at hF_ord
        change (0 : WithTop ℤ) < ((-((n * poleMultiplicity f z : ℕ) : ℤ) : ℤ) : WithTop ℤ) -
          ((-((2 * m * poleMultiplicity f z : ℕ) : ℤ) : ℤ) : WithTop ℤ) at hF_ord
        rw [← WithTop.LinearOrderedAddCommGroup.coe_sub] at hF_ord
        have := WithTop.coe_lt_coe.mp hF_ord
        have := Nat.mul_lt_mul_of_pos_right h2mn hpf; omega
      have hD_nn : 0 ≤ meromorphicOrderAt (fun w ↦ (denPoly b c d m).eval (f w)) z := by
        rw [meromorphicOrderAt_polynomial_comp_of_nonpole
          (denPoly_natDegree (c := c) (d := d) hb0 hm1).2 hf.meromorphic
          hf.not_eventuallyEq_codiscrete_const hnp]
        exact WithTop.coe_le_coe.mpr (Nat.cast_nonneg _)
      have hQ_pos : 0 < meromorphicOrderAt (fun w ↦ Q.eval (f w)) z := by
        rw [hord_eq] at hF_ord
        lift meromorphicOrderAt (fun w ↦ Q.eval (f w)) z to ℤ using
          meromorphicOrderAt_polynomial_comp_ne_top hQ_ne hf.meromorphic
            hf.not_eventuallyEq_codiscrete_const z with kQ hkQ
        lift meromorphicOrderAt (fun w ↦ (denPoly b c d m).eval (f w)) z to ℤ using
          meromorphicOrderAt_polynomial_comp_ne_top (denPoly_natDegree (c := c) (d := d) hb0 hm1).2
            hf.meromorphic hf.not_eventuallyEq_codiscrete_const z with kD hkD
        have := WithTop.coe_lt_coe.mp (by
          simpa [← WithTop.LinearOrderedAddCommGroup.coe_sub] using hF_ord :
            ((0 : ℤ) : WithTop ℤ) < ((kQ - kD : ℤ) : WithTop ℤ))
        have := WithTop.coe_le_coe.mp hD_nn; exact WithTop.coe_lt_coe.mpr (by omega)
      have hω_nn : 0 ≤ meromorphicOrderAt (fun w ↦ f w - ω) z := by
        rw [show (fun w ↦ f w - ω) = f + fun _ ↦ -ω from funext fun _ ↦ sub_eq_add_neg _ _]
        exact (le_min ((poleMultiplicity_eq_zero_iff_nonneg hf.meromorphic z).mp hnp)
          (analyticAt_const (v := -ω)).meromorphicOrderAt_nonneg).trans
          (meromorphicOrderAt_add (hf.meromorphic z) (Meromorphic.const (-ω) z))
      have hR_nn : 0 ≤ meromorphicOrderAt (fun w ↦ R.eval (f w)) z := by
        rw [meromorphicOrderAt_polynomial_comp_of_nonpole hR_ne hf.meromorphic
          hf.not_eventuallyEq_codiscrete_const hnp]
        exact WithTop.coe_le_coe.mpr (Nat.cast_nonneg _)
      rw [show (fun w ↦ Q.eval (f w)) = (fun w ↦ f w - ω) ^ 3 * (fun w ↦ R.eval (f w)) from
            funext fun w ↦ by rw [hQR']; simp,
          meromorphicOrderAt_mul ((hf.meromorphic.fun_sub (Meromorphic.const ω) z).pow 3)
            (meromorphic_polynomial_comp R hf.meromorphic z),
          meromorphicOrderAt_pow (hf.meromorphic.fun_sub (Meromorphic.const ω) z),
          meromorphicOrderAt_eq_of_nonneg_ne_top (hf.meromorphic.fun_sub (Meromorphic.const ω))
            hω_nn (ord_sub_ne_top_of_nonconst hf.meromorphic
              hf.not_eventuallyEq_codiscrete_const ω z),
          meromorphicOrderAt_eq_of_nonneg_ne_top (meromorphic_polynomial_comp R hf.meromorphic)
            hR_nn (meromorphicOrderAt_polynomial_comp_ne_top hR_ne hf.meromorphic
              hf.not_eventuallyEq_codiscrete_const z)] at hQ_pos
      have hsum_pos : 0 < 3 * zeroMultiplicity (fun w ↦ f w - ω) z +
          zeroMultiplicity (fun w ↦ R.eval (f w)) z := by
        rw [← WithTop.coe_natCast, ← WithTop.coe_natCast, ← WithTop.coe_natCast,
          ← WithTop.coe_zero, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_lt_coe] at hQ_pos
        omega
      by_cases h1 : 0 < zeroMultiplicity (fun w ↦ f w - ω) z
      · have : min ((targetDivisor f (ω : WithTop ℂ)) z) 1 = 1 := by
          rw [← int_cast_valueMultiplicity, valueMultiplicity_coe_eq_zeroMultiplicity]; omega
        omega
      · have : 1 ≤ targetDivisor (fun w ↦ R.eval (f w)) 0 z := by
          rw [← int_cast_valueMultiplicity, ← WithTop.coe_zero,
            valueMultiplicity_coe_eq_zeroMultiplicity]; simp only [sub_zero]; omega
        omega
    · have h0 : targetDivisor F ((a / γ : ℂ) : WithTop ℂ) z = 0 := by
        rw [← int_cast_valueMultiplicity]; omega
      rw [h0, min_eq_left zero_le_one]
      exact add_nonneg hnn1 hnn2
  obtain ⟨C₁, hC₁⟩ :=
    exists_truncatedLogCounting_le_characteristic_add hf.meromorphic (ω : WithTop ℂ)
  obtain ⟨C₂, hC₂⟩ := exists_logCounting_le_characteristic_add
    (meromorphic_polynomial_comp R hf.meromorphic) 0
  obtain ⟨C₃, _, hC₃⟩ := exists_abs_characteristic_polynomial_comp_sub_le hR_ne hf.meromorphic
  refine ⟨C₁ + C₂ + C₃, fun r hr ↦ ?_⟩
  have h1 := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
  rw [map_add, Pi.add_apply, ← reducedCountingFn_eq_truncate, reducedCountingFn_def,
    ← reducedCountingFn_eq_truncate, reducedCountingFn_def, ← countingFn_eq_targetDivisor,
    countingFn_def] at h1
  have h4 := (abs_le.mp (hC₃ r)).2
  rw [hR_deg, Nat.cast_sub (by omega : 3 ≤ n)] at h4
  have := hC₁ r hr; have := hC₂ r; push_cast at h4; linarith

theorem ratW_zero_bound {a b c d : ℂ} {n m : ℕ} (hp : IsPolyParamsCorrected a b c d n m)
    {f : ℂ → ℂ} (hf : IsTranscendental f) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting (fun z ↦ ratW a b c d n m (f z)) 0 r ≤ characteristic f ⊤ r + C := by
  have h2mn : 2 * m < n := ((isPolyParamsCorrected_def a b c d n m).mp hp).2.1
  obtain ⟨C, hC⟩ := exists_truncatedLogCounting_le_characteristic_add hf.meromorphic (0 : WithTop ℂ)
  refine ⟨C, fun r hr ↦ ?_⟩
  have hdiv_eq : (targetDivisor (fun z ↦ ratW a b c d n m (f z)) 0).truncate₁ =
      (targetDivisor f 0).truncate₁ := by
    ext z; simp only [Function.locallyFinsuppWithin.truncate₁,
      Function.locallyFinsuppWithin.truncate_apply]
    rw [← int_cast_valueMultiplicity, ← int_cast_valueMultiplicity, ← WithTop.coe_zero,
      valueMultiplicity_coe_eq_zeroMultiplicity, valueMultiplicity_coe_eq_zeroMultiplicity]
    simp only [sub_zero]; rw [(ratW_pole_zero_formula hp hf z).2.2]
    by_cases h0 : zeroMultiplicity f z = 0
    · simp [h0]
    · have h1 : 1 ≤ n * zeroMultiplicity f z := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero h0)
      have h2 : 1 ≤ zeroMultiplicity f z := Nat.pos_of_ne_zero h0
      rw [min_eq_right (by exact_mod_cast h1), min_eq_right (by exact_mod_cast h2)]
  rw [← reducedCountingFn_def, reducedCountingFn_eq_truncate, hdiv_eq,
    ← reducedCountingFn_eq_truncate, reducedCountingFn_def]
  exact hC r hr

theorem false_of_extra_small_value_F {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) (hn : 2 * m + 5 ≤ n)
    {f : ℂ → ℂ} (hf : IsTranscendental f) {w : ℂ} (hw0 : w ≠ 0)
    (hw_bd : ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting (fun z ↦ ratW a b c d n m (f z)) (w : WithTop ℂ) r ≤
        ((2 * m : ℕ) : ℝ) * characteristic f ⊤ r + C) : False := by
  classical
  have hm1 : 1 ≤ m := ((isPolyParamsCorrected_def a b c d n m).mp hp).1
  set F : ℂ → ℂ := fun z ↦ ratW a b c d n m (f z)
  obtain ⟨_, hFO, hF_tr⟩ := ratW_characteristic_and_transcendental hp hf
  obtain ⟨C_top, hC_top⟩ := ratW_top_bound_core hp hf
  obtain ⟨C_zero, hC_zero⟩ := ratW_zero_bound hp hf
  obtain ⟨S_ω, hSω_root, hSω_card, hβ_inj, hβ_ne⟩ := omega_beta_set_props hp
  let β : ℂ → ℂ := fun ω ↦ a / gammaValCorrected b c n m ω
  set S_β : Finset ℂ := S_ω.image β
  have hSβ_card : S_β.card = m := by rw [Finset.card_image_of_injOn hβ_inj, hSω_card]
  have h0_nmem : (0 : ℂ) ∉ S_β := fun h0 ↦ by
    obtain ⟨ω, hω, hβ0⟩ := Finset.mem_image.mp h0; exact (hβ_ne ω hω).1 hβ0
  set T : Finset ℂ := S_β.erase w
  have hT_ge : m - 1 ≤ T.card := by
    have := Finset.pred_card_le_card_erase (s := S_β) (a := w); rw [hSβ_card] at this; omega
  have h0_T : (0 : ℂ) ∉ T := fun h ↦ h0_nmem (Finset.mem_of_mem_erase h)
  have hw_T : w ∉ T := Finset.notMem_erase w S_β
  set S : Finset ℂ := insert 0 (insert w T)
  have h0_wT : (0 : ℂ) ∉ insert w T := by simp [Finset.mem_insert, hw0.symm, h0_T]
  have hS_card : S.card = T.card + 2 := by
    rw [Finset.card_insert_of_notMem h0_wT, Finset.card_insert_of_notMem hw_T]
  obtain ⟨C_T, hC_T⟩ := exists_sum_truncatedLogCounting_le (f := F) (g := f) (S := T)
    (c := (n : ℝ) - 2) fun b₀ hb₀ ↦ by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hb₀)
      exact ratW_beta_bound hp hf (hSω_root ω hω)
  obtain ⟨Cw, hCw⟩ := hw_bd
  obtain ⟨R, hR_F, h2ft⟩ := secondMainTheorem_isSmallError hF_tr S
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hR_f := isSmallError_of_char_sub_mul_isBigO hf hn_pos hFO hR_F
  have hR_FO := isBigO_one_isSmallError hf hFO
  have hκ : (0 : ℝ) < (n : ℝ) - (4 * m + 2 : ℝ) + 2 * (T.card : ℝ) := by
    have h1 : (2 * m + 5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (m : ℝ) - 1 ≤ (T.card : ℝ) := by
      have : ((m - 1 : ℕ) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT_ge
      rwa [Nat.cast_sub hm1, Nat.cast_one] at this
    linarith
  refine false_of_pos_mul_characteristic_le_smallError hf hκ
    ((hR_f.add (IsSmallError.of_const hf (C_top + C_zero + Cw + C_T))).sub
      (hR_FO.const_mul ((T.card : ℝ) + 1))) ?_
  filter_upwards [h2ft, eventually_ge_atTop (1 : ℝ)] with r hr hr1
  rw [hS_card, Finset.sum_insert h0_wT, Finset.sum_insert hw_T] at hr
  have htop_f : truncatedLogCounting f ⊤ r ≤ characteristic f ⊤ r :=
    (truncatedLogCounting_le hr1).trans (le_add_of_nonneg_left (proximity_nonneg r))
  have ht1 := hC_top r hr1; have ht2 := hC_zero r hr1; have ht3 := hCw r hr1; have ht4 := hC_T r hr1
  push_cast at hr ht1 ht3; linarith

end Case2Subcases

end Papers.arxiv_2009_12854
