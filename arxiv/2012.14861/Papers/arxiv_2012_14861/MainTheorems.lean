module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, Ferdinando Zullo,
   "Linearized trinomials with maximum kernel", arXiv:2012.14861,
   https://arxiv.org/abs/2012.14861, DOI: https://doi.org/10.1016/j.jpaa.2021.106842. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14861.MaxKernel
public import Papers.arxiv_2012_14861.Recursion
public import Mathlib.Data.Nat.Choose.Lucas
public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.Algebra.Polynomial.Splits

/-!
# Main Characterizations of Linearized Trinomials with Maximum Kernel

This file proves the main classification and characterization theorems of Santonastaso and Zullo
(*Linearized trinomials with maximum kernel*, `arXiv:2012.14861`), all under standard Lean axioms:

* **Corollary 3.4** (`finrank_ker_sigmaTrinomial_eq_iff_trinomialM`): maximum-kernel criterion
  in terms of the companion-product entries $M_{l, n - d + 1}$.
* **Theorem 1.4** (`finrank_ker_sigmaTrinomial_eq_iff_trinomialC`,
  `finrank_ker_sigmaTrinomial_eq_iff_closedSum`,
  `finrank_ker_sigmaTrinomial_powFrobenius_eq_iff_closedSum`): closed-form system characterizing
  maximum-kernel $\sigma$-trinomials when $n = d(d - 1) + g$ with $1 \le g \le d - 1$.
* **Corollary 4.1** (`trinomialC_d_sub_one_zero`, `trinomialC_d_sub_one_self`,
  `necessary_conditions_of_max_kernel`): explicit boundary coefficients $c_{d-1, 0}$ and
  $c_{d-1, d-1}$ and the resulting necessary conditions for maximum kernel.
* **Theorem 1.3** (`mainMcG_part_a`, `mainMcG_part_b`, `mainMcG_part_b_norm`, `mainMcG_part_c`):
  complete classification of maximum-kernel $\sigma$-trinomials for $n \le d(d - 1) + 1$.
* **Theorem 2.1** (`frobeniusTrinomialPoly`, `mcGuireMuller_part_a`, `mcGuireMuller_part_b`,
  `mcGuireMuller_part_c`): specialization to the $q$-Frobenius automorphism, connected to root
  counts, separability/splitting, and divisibility of $X^{q^n} - X$.
-/

public section

namespace Papers.arxiv_2012_14861

section CompanionEntries

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma sigmaTrinomial_eq_snoc (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (a b : E) :
    sigmaTrinomial σ d a b =
      sigmaPolyEval σ d
        (Fin.snoc (fun i : Fin d => if i.1 = 0 then a else if i.1 = 1 then b else 0) (-1)) := by
  rw [sigmaTrinomial_eq_sigmaPolyEval σ (by omega) a b]
  congr 1; funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    simp only [Fin.val_last, show d ≠ 0 by omega, show d ≠ 1 by omega, ↓reduceIte]
  · rw [Fin.snoc_castSucc]
    simp only [Fin.val_castSucc, j.isLt.ne, ↓reduceIte]

/-- A $\sigma$-linearized trinomial $a x + b x^\sigma - x^{\sigma^d}$ of $\sigma$-degree $d \ge 3$
has maximum $F$-kernel dimension $d$ if and only if the entries $M_{l, n - d + 1}$ equal $1$ for
$l = 0$ and $0$ for $l \ne 0$. -/
theorem finrank_ker_sigmaTrinomial_eq_iff_trinomialM [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 3 ≤ d) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ d a b)) = d ↔
      ∀ l : Fin d,
        trinomialM σ d a b l ((Module.finrank F E : ℤ) - d + 1) =
          if l.1 = 0 then 1 else 0 := by
  let c : Fin d → E := fun i => if i.1 = 0 then a else if i.1 = 1 then b else 0
  rw [sigmaTrinomial_eq_snoc σ hd a b, finrank_ker_eq_iff_companionProd_eq_one hσ c,
    companionProd_eq_one_iff_mulVec_e0 hσ (by omega) c, ← trinomialCompanion_def]
  have hcol : ∀ l : Fin d,
      (companionProd σ (trinomialCompanion d a b) (Module.finrank F E)).mulVec
          (Pi.single ⟨0, by omega⟩ 1) l =
        trinomialM σ d a b l ((Module.finrank F E : ℤ) - d + 1) := fun l => by
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [companionProd_trinomial_apply σ hd a b (Module.finrank F E) l ⟨0, by omega⟩]
    congr 1; simp only [Nat.cast_zero, add_zero]
  have hsing : ∀ l : Fin d,
      (Pi.single ⟨0, by omega⟩ (1 : E) : Fin d → E) l = if l.1 = 0 then 1 else 0 := fun l => by
    simp only [Pi.single_apply, Fin.ext_iff]
  simp only [funext_iff, hcol, hsing]

end CompanionEntries

section ClosedFormTheorem

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma trinomialM_expand_of_g (σ : E ≃ₐ[F] E) {d g : ℕ} (hd : 3 ≤ d) (a b : E)
    (l : Fin d) :
    trinomialM σ d a b l ((d * (d - 2) + g + 1 : ℕ) : ℤ) =
      ∑ t ∈ Finset.range d,
        trinomialC σ d a b ((d * (d - 2) + g + 1 : ℕ) : ℤ) (d - 1) t *
          trinomialM σ d a b l ((g : ℤ) + t + 1 - d) := by
  have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  have hd2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
  have hkj : (((d - 1 : ℕ) : ℤ) - 1) * d < ((d * (d - 2) + g + 1 : ℕ) : ℤ) := by
    push_cast; rw [hd1, hd2]; nlinarith
  rw [trinomialM_eq_sum_trinomialC σ hd a b l _ (d - 1) hkj, show d - 1 + 1 = d by omega]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2; push_cast; rw [hd1, hd2]; ring

private lemma trinomialM_row0_of_g (σ : E ≃ₐ[F] E) {d g : ℕ} (hd : 3 ≤ d)
    (hg1 : 1 ≤ g) (hgd : g ≤ d - 1) (a b : E) :
    trinomialM σ d a b ⟨0, by omega⟩ ((d * (d - 2) + g + 1 : ℕ) : ℤ) =
      trinomialC σ d a b ((d * (d - 2) + g + 1 : ℕ) : ℤ) (d - 1) (d - g) * a := by
  rw [trinomialM_expand_of_g σ hd a b ⟨0, by omega⟩, Finset.sum_eq_single (d - g)]
  · rw [show (g : ℤ) + ((d - g : ℕ) : ℤ) + 1 - d = 1 by omega, trinomialM_zero_one σ hd a b]
  · intro t ht hne
    have htd : t < d := Finset.mem_range.mp ht
    by_cases hle : (g : ℤ) + t + 1 - d ≤ 0
    · rw [trinomialM_eq_zero_of_nonpos_ne σ a b ⟨0, by omega⟩ hle (by dsimp; omega), mul_zero]
    · rw [trinomialM_zero_eq_zero_of_mem_range σ hd a b (i := 0) (by omega) (by omega)
        (by omega), mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma trinomialM_row_lt_g (σ : E ≃ₐ[F] E) {d g : ℕ} (hd : 3 ≤ d)
    (hgd : g ≤ d - 1) (a b : E) {l : Fin d} (hl1 : 1 ≤ l.1) (hlg : l.1 < g) :
    trinomialM σ d a b l ((d * (d - 2) + g + 1 : ℕ) : ℤ) =
      trinomialC σ d a b ((d * (d - 2) + g + 1 : ℕ) : ℤ) (d - 1) (d - g + l.1 - 1) *
        (σ ^ (l.1 - 1)) b +
      trinomialC σ d a b ((d * (d - 2) + g + 1 : ℕ) : ℤ) (d - 1) (d - g + l.1) *
        (σ ^ l.1) a := by
  rw [trinomialM_expand_of_g σ hd a b l]
  set k : ℤ := ((d * (d - 2) + g + 1 : ℕ) : ℤ)
  set t1 := d - g + l.1 - 1
  set t2 := d - g + l.1
  have hterm : ∀ t ∈ Finset.range d,
      trinomialC σ d a b k (d - 1) t * trinomialM σ d a b l ((g : ℤ) + t + 1 - d) =
        (if t = t1 then trinomialC σ d a b k (d - 1) t1 * (σ ^ (l.1 - 1)) b else 0) +
        (if t = t2 then trinomialC σ d a b k (d - 1) t2 * (σ ^ l.1) a else 0) := by
    intro t ht
    have htd : t < d := Finset.mem_range.mp ht
    rw [trinomialM_small_cases σ hd a b hl1 (Or.inl (by omega))]
    have h1 : (g : ℤ) + t + 1 - d ≠ (l.1 : ℤ) + 1 - d := by omega
    simp only [h1, ↓reduceIte]
    by_cases ht1 : t = t1
    · rw [show (g : ℤ) + t + 1 - d = (l.1 : ℤ) by omega, ht1]
      simp only [show t1 ≠ t2 by omega, ↓reduceIte, add_zero]
    · by_cases ht2 : t = t2
      · rw [show (g : ℤ) + t + 1 - d = (l.1 : ℤ) + 1 by omega, ht2]
        simp only [show t2 ≠ t1 by omega, show (l.1 : ℤ) + 1 ≠ (l.1 : ℤ) by omega,
          ↓reduceIte, zero_add]
      · simp only [ht1, ht2, show (g : ℤ) + t + 1 - d ≠ (l.1 : ℤ) by omega,
          show (g : ℤ) + t + 1 - d ≠ (l.1 : ℤ) + 1 by omega, ↓reduceIte, mul_zero, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr (show t1 < d by omega),
    Finset.mem_range.mpr (show t2 < d by omega), ↓reduceIte]

private lemma trinomialM_row_eq_g (σ : E ≃ₐ[F] E) {d g : ℕ} (hd : 3 ≤ d)
    (hg1 : 1 ≤ g) (hgd : g ≤ d - 1) (a b : E) :
    trinomialM σ d a b ⟨g, by omega⟩ ((d * (d - 2) + g + 1 : ℕ) : ℤ) =
      trinomialC σ d a b ((d * (d - 2) + g + 1 : ℕ) : ℤ) (d - 1) 0 +
      trinomialC σ d a b ((d * (d - 2) + g + 1 : ℕ) : ℤ) (d - 1) (d - 1) * (σ ^ (g - 1)) b := by
  rw [trinomialM_expand_of_g σ hd a b ⟨g, by omega⟩]
  set k : ℤ := ((d * (d - 2) + g + 1 : ℕ) : ℤ)
  have hterm : ∀ t ∈ Finset.range d,
      trinomialC σ d a b k (d - 1) t * trinomialM σ d a b ⟨g, by omega⟩ ((g : ℤ) + t + 1 - d) =
        (if t = 0 then trinomialC σ d a b k (d - 1) 0 else 0) +
        (if t = d - 1 then trinomialC σ d a b k (d - 1) (d - 1) * (σ ^ (g - 1)) b else 0) := by
    intro t ht
    have htd : t < d := Finset.mem_range.mp ht
    rw [trinomialM_small_cases σ hd a b (by dsimp; omega) (Or.inl (by omega))]
    by_cases ht0 : t = 0
    · rw [ht0]
      simp only [Nat.cast_zero, add_zero, show (0 : ℕ) ≠ d - 1 by omega, ↓reduceIte, mul_one]
    · by_cases htd1 : t = d - 1
      · rw [show (g : ℤ) + t + 1 - d = (g : ℤ) by omega, htd1]
        simp only [show (g : ℤ) ≠ (g : ℤ) + 1 - d by omega, show d - 1 ≠ 0 by omega,
          ↓reduceIte, zero_add]
      · simp only [ht0, htd1, show (g : ℤ) + t + 1 - d ≠ (g : ℤ) + 1 - d by omega,
          show (g : ℤ) + t + 1 - d ≠ (g : ℤ) by omega,
          show (g : ℤ) + t + 1 - d ≠ (g : ℤ) + 1 by omega, ↓reduceIte, mul_zero, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr (show 0 < d by omega),
    Finset.mem_range.mpr (show d - 1 < d by omega), ↓reduceIte]

private lemma trinomialM_row_gt_g (σ : E ≃ₐ[F] E) {d g : ℕ} (hd : 3 ≤ d)
    (hg1 : 1 ≤ g) (a b : E) {l : Fin d} (hgl : g < l.1) :
    trinomialM σ d a b l ((d * (d - 2) + g + 1 : ℕ) : ℤ) =
      trinomialC σ d a b ((d * (d - 2) + g + 1 : ℕ) : ℤ) (d - 1) (l.1 - g) := by
  rw [trinomialM_expand_of_g σ hd a b l, Finset.sum_eq_single (l.1 - g)]
  · rw [trinomialM_eq_one_of_eq_sub_d σ a b l (by omega), mul_one]
  · intro t ht hne
    have htd : t < d := Finset.mem_range.mp ht
    rw [trinomialM_small_cases σ hd a b (by omega) (Or.inl (by omega))]
    simp only [show (g : ℤ) + t + 1 - d ≠ (l.1 : ℤ) + 1 - d by omega,
      show (g : ℤ) + t + 1 - d ≠ (l.1 : ℤ) by omega,
      show (g : ℤ) + t + 1 - d ≠ (l.1 : ℤ) + 1 by omega, ↓reduceIte, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Characterization of maximum-kernel $\sigma$-linearized trinomials for $n = d(d - 1) + g$
($1 \le g \le d - 1$) in terms of the recursive coefficients $c_{d - 1, t}^{n - d + 1}$. -/
theorem finrank_ker_sigmaTrinomial_eq_iff_trinomialC [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d g : ℕ} (hd : 3 ≤ d) (hg1 : 1 ≤ g) (hgd : g ≤ d - 1)
    (hn : Module.finrank F E = d * (d - 1) + g) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ d a b)) = d ↔
      a ≠ 0 ∧ ∀ t : Fin d,
        trinomialC σ d a b ((d * (d - 2) + g + 1 : ℕ) : ℤ) (d - 1) t.1 =
          if t.1 = 0 then (-1 : E) ^ g * (geoSigmaProd σ a g)⁻¹ * geoSigmaProd σ b g
          else if d - g ≤ t.1 then
            let v := t.1 - (d - g)
            (-1 : E) ^ v * geoSigmaProd σ b v * (geoSigmaProd σ a (v + 1))⁻¹
          else 0 := by
  rw [finrank_ker_sigmaTrinomial_eq_iff_trinomialM hσ hd a b]
  have hk_eq : ((Module.finrank F E : ℤ) - d + 1) = ((d * (d - 2) + g + 1 : ℕ) : ℤ) := by
    rw [hn]
    have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    have hd2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
    push_cast; rw [hd1, hd2]; ring
  rw [hk_eq]
  set k : ℤ := ((d * (d - 2) + g + 1 : ℕ) : ℤ)
  have hgeo_b : ∀ m : ℕ, 1 ≤ m →
      geoSigmaProd σ b m = geoSigmaProd σ b (m - 1) * (σ ^ (m - 1)) b := fun m hm => by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    exact geoSigmaProd_succ σ b (m - 1)
  have hneg_step : ∀ m : ℕ, 1 ≤ m → (-1 : E) ^ m = -((-1 : E) ^ (m - 1)) := fun m hm => by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]; ring
  constructor
  · intro hM
    have hrow0 : trinomialC σ d a b k (d - 1) (d - g) * a = 1 := by
      have h := hM ⟨0, by omega⟩
      rw [trinomialM_row0_of_g σ hd hg1 hgd a b] at h
      simpa only [↓reduceIte] using h
    have ha : a ≠ 0 := right_ne_zero_of_mul_eq_one hrow0
    have hupper : ∀ v : ℕ, v < g →
        trinomialC σ d a b k (d - 1) (d - g + v) =
          (-1 : E) ^ v * geoSigmaProd σ b v * (geoSigmaProd σ a (v + 1))⁻¹ := by
      intro v
      induction v with
      | zero =>
        intro _
        simp only [add_zero, pow_zero, geoSigmaProd_zero, zero_add, geoSigmaProd_one, one_mul]
        exact eq_inv_of_mul_eq_one_left hrow0
      | succ v ih =>
        intro hv
        have hlv := hM ⟨v + 1, by omega⟩
        rw [trinomialM_row_lt_g σ hd hgd a b (by dsimp; omega) (by dsimp; omega)] at hlv
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hlv
        have hidx1 : d - g + (v + 1) - 1 = d - g + v := by omega
        have hidx2 : v + 1 - 1 = v := by omega
        rw [hidx1, hidx2, ih (by omega)] at hlv
        have hσa : (σ ^ (v + 1)) a ≠ 0 := (map_ne_zero (σ ^ (v + 1))).mpr ha
        have hsol := eq_neg_of_add_eq_zero_right hlv
        calc trinomialC σ d a b k (d - 1) (d - g + (v + 1))
            = trinomialC σ d a b k (d - 1) (d - g + (v + 1)) * (σ ^ (v + 1)) a *
                ((σ ^ (v + 1)) a)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hσa, mul_one]
          _ = -((-1 : E) ^ v * geoSigmaProd σ b v * (geoSigmaProd σ a (v + 1))⁻¹ * (σ ^ v) b) *
                ((σ ^ (v + 1)) a)⁻¹ := by rw [hsol]
          _ = (-1 : E) ^ (v + 1) * geoSigmaProd σ b (v + 1) *
                (geoSigmaProd σ a (v + 1 + 1))⁻¹ := by
              rw [geoSigmaProd_succ σ b v, geoSigmaProd_succ σ a (v + 1), mul_inv, pow_succ]
              ring
    refine ⟨ha, fun t => ?_⟩
    by_cases ht0 : t.1 = 0
    · simp only [ht0, ↓reduceIte]
      have hrg := hM ⟨g, by omega⟩
      rw [trinomialM_row_eq_g σ hd hg1 hgd a b] at hrg
      simp only [show g ≠ 0 by omega, ↓reduceIte] at hrg
      have hlast := hupper (g - 1) (by omega)
      rw [show d - g + (g - 1) = d - 1 by omega, show g - 1 + 1 = g by omega] at hlast
      rw [eq_neg_of_add_eq_zero_left hrg, hlast, hgeo_b g hg1, hneg_step g hg1]
      ring
    · simp only [ht0, ↓reduceIte]
      by_cases hge : d - g ≤ t.1
      · simp only [hge, ↓reduceIte]
        have h := hupper (t.1 - (d - g)) (by omega)
        rwa [show d - g + (t.1 - (d - g)) = t.1 by omega] at h
      · simp only [hge, ↓reduceIte]
        have hgt := hM ⟨g + t.1, by omega⟩
        rw [trinomialM_row_gt_g σ hd hg1 a b (by dsimp; omega)] at hgt
        simp only [show g + t.1 ≠ 0 by omega, show g + t.1 - g = t.1 by omega, ↓reduceIte] at hgt
        exact hgt
  · rintro ⟨ha, hC⟩ l
    by_cases hl0 : l.1 = 0
    · rw [show l = ⟨0, by omega⟩ from Fin.ext hl0, trinomialM_row0_of_g σ hd hg1 hgd a b]
      have hc := hC ⟨d - g, by omega⟩
      simp only [show d - g ≠ 0 by omega, le_refl, ↓reduceIte, Nat.sub_self, pow_zero,
        geoSigmaProd_zero, zero_add, geoSigmaProd_one, one_mul] at hc
      rw [hc, inv_mul_cancel₀ ha]; simp only [↓reduceIte]
    · simp only [hl0, ↓reduceIte]
      by_cases hlg : l.1 < g
      · rw [trinomialM_row_lt_g σ hd hgd a b (by omega) hlg]
        have hc1 := hC ⟨d - g + l.1 - 1, by omega⟩
        have hc2 := hC ⟨d - g + l.1, by omega⟩
        simp only [show d - g + l.1 - 1 ≠ 0 by omega, show d - g ≤ d - g + l.1 - 1 by omega,
          ↓reduceIte] at hc1
        simp only [show d - g + l.1 ≠ 0 by omega, show d - g ≤ d - g + l.1 by omega,
          ↓reduceIte] at hc2
        rw [show d - g + l.1 - 1 - (d - g) = l.1 - 1 by omega,
          show l.1 - 1 + 1 = l.1 by omega] at hc1
        rw [show d - g + l.1 - (d - g) = l.1 by omega] at hc2
        rw [hc1, hc2]
        have hga : (geoSigmaProd σ a (l.1 + 1))⁻¹ * (σ ^ l.1) a = (geoSigmaProd σ a l.1)⁻¹ := by
          rw [geoSigmaProd_succ, mul_inv, mul_assoc,
            inv_mul_cancel₀ ((map_ne_zero (σ ^ l.1)).mpr ha), mul_one]
        rw [mul_assoc ((-1 : E) ^ l.1 * geoSigmaProd σ b l.1), hga, hgeo_b l.1 (by omega),
          hneg_step l.1 (by omega)]
        ring
      · by_cases hleg : l.1 = g
        · rw [show l = ⟨g, by omega⟩ from Fin.ext hleg, trinomialM_row_eq_g σ hd hg1 hgd a b]
          have hc0 := hC ⟨0, by omega⟩
          have hcl := hC ⟨d - 1, by omega⟩
          simp only [↓reduceIte] at hc0
          simp only [show d - 1 ≠ 0 by omega, show d - g ≤ d - 1 by omega, ↓reduceIte] at hcl
          rw [show d - 1 - (d - g) = g - 1 by omega, show g - 1 + 1 = g by omega] at hcl
          rw [hc0, hcl, hgeo_b g hg1, hneg_step g hg1]
          ring
        · rw [trinomialM_row_gt_g σ hd hg1 a b (by omega)]
          have hc := hC ⟨l.1 - g, by omega⟩
          simp only [show l.1 - g ≠ 0 by omega, show ¬ d - g ≤ l.1 - g by omega, ↓reduceIte] at hc
          exact hc

/-- Closed-form characterization of maximum-kernel $\sigma$-linearized trinomials when
$n = d(d - 1) + g$ with $d \ge 3$ and $1 \le g \le d - 1$. -/
theorem finrank_ker_sigmaTrinomial_eq_iff_closedSum [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d g : ℕ} (hd : 3 ≤ d) (hg1 : 1 ≤ g) (hgd : g ≤ d - 1)
    (hn : Module.finrank F E = d * (d - 1) + g) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ d a b)) = d ↔
      a ≠ 0 ∧ ∀ t : Fin d,
        trinomialClosedSum σ d g a b t.1 =
          if t.1 = 0 then (-1 : E) ^ g * (geoSigmaProd σ a g)⁻¹ * geoSigmaProd σ b g
          else if d - g ≤ t.1 then
            let v := t.1 - (d - g)
            (-1 : E) ^ v * geoSigmaProd σ b v * (geoSigmaProd σ a (v + 1))⁻¹
          else 0 := by
  rw [finrank_ker_sigmaTrinomial_eq_iff_trinomialC hσ hd hg1 hgd hn a b]
  refine and_congr_right fun _ => forall_congr' fun t => ?_
  rw [trinomialC_eq_closedSum σ hd g a b (by omega)]

/-- Closed-form characterization of maximum-kernel $\sigma$-linearized trinomials for the explicit
Galois generator $\sigma(x) = x^{q^s}$ with $\gcd(s, n) = 1$ and $n = d(d - 1) + g$. -/
theorem finrank_ker_sigmaTrinomial_powFrobenius_eq_iff_closedSum [Fintype F] [Fintype E]
    {d g s : ℕ} (hd : 3 ≤ d) (hg1 : 1 ≤ g) (hgd : g ≤ d - 1)
    (hn : Module.finrank F E = d * (d - 1) + g)
    (hcop : Nat.Coprime s (Module.finrank F E)) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial (powFrobeniusAlgEquiv F E s) d a b)) = d ↔
      a ≠ 0 ∧ ∀ t : Fin d,
        trinomialClosedSum (powFrobeniusAlgEquiv F E s) d g a b t.1 =
          if t.1 = 0 then
            (-1 : E) ^ g * (geoSigmaProd (powFrobeniusAlgEquiv F E s) a g)⁻¹ *
              geoSigmaProd (powFrobeniusAlgEquiv F E s) b g
          else if d - g ≤ t.1 then
            let v := t.1 - (d - g)
            (-1 : E) ^ v * geoSigmaProd (powFrobeniusAlgEquiv F E s) b v *
              (geoSigmaProd (powFrobeniusAlgEquiv F E s) a (v + 1))⁻¹
          else 0 :=
  finrank_ker_sigmaTrinomial_eq_iff_closedSum
    ((isGalGenerator_powFrobeniusAlgEquiv_iff s).mpr hcop) hd hg1 hgd hn a b

end ClosedFormTheorem

section NecessaryConditions

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Explicit boundary evaluation of $c_{d - 1, 0}^{d(d - 2) + g + 1}$ in terms of `subNorm`. -/
theorem trinomialC_d_sub_one_zero (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (g : ℕ) (a b : E) :
    trinomialC σ d a b ((d * (d - 2) + g + 1 : ℕ) : ℤ) (d - 1) 0 =
      (σ ^ g) (subNorm σ d (d - 1) a) := by
  rw [trinomialC_zero_eq_prod, map_subNorm]
  refine Finset.prod_bij (fun j₀ _ => d - 2 - j₀)
    (fun j₀ hj₀ => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj₀; omega))
    (fun j₁ hj₁ j₂ hj₂ h => by
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
    (fun i hi => ⟨d - 2 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
      by have := Finset.mem_range.mp hi; omega⟩)
    (fun j₀ hj₀ => ?_)
  have hj : j₀ < d - 1 := Finset.mem_range.mp hj₀
  have hexp : ((d * (d - 2) + g + 1 : ℕ) : ℤ) - (j₀ : ℤ) * d - 1 =
      (((d - 2 - j₀) * d + g : ℕ) : ℤ) := by
    have hsub : ((d - 2 - j₀ : ℕ) : ℤ) = (d : ℤ) - 2 - j₀ := by omega
    have hd2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
    push_cast; rw [hsub, hd2]; ring
  rw [hexp, zpow_natCast]

/-- Explicit diagonal boundary evaluation of $c_{d - 1, d - 1}^{d(d - 2) + g + 1}$. -/
theorem trinomialC_d_sub_one_self (σ : E ≃ₐ[F] E) {d g : ℕ} (hd : 3 ≤ d) (hg1 : 1 ≤ g)
    (a b : E) :
    trinomialC σ d a b ((d * (d - 2) + g + 1 : ℕ) : ℤ) (d - 1) (d - 1) =
      (σ ^ (g - 1)) (∏ r ∈ Finset.Icc 1 (d - 1), (σ ^ (r * (d - 1))) b) := by
  rw [trinomialC_self_eq_prod, map_prod]
  refine Finset.prod_bij (fun u _ => d - 1 - u)
    (fun u hu => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hu; omega))
    (fun u₁ hu₁ u₂ hu₂ h => by
      have := Finset.mem_range.mp hu₁; have := Finset.mem_range.mp hu₂; omega)
    (fun r hr => ⟨d - 1 - r, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun u hu => ?_)
  have hu' : u < d - 1 := Finset.mem_range.mp hu
  rw [← AlgEquiv.mul_apply, ← pow_add]
  have hexp : ((d * (d - 2) + g + 1 : ℕ) : ℤ) - (u : ℤ) * d + u - 1 =
      (((g - 1) + (d - 1 - u) * (d - 1) : ℕ) : ℤ) := by
    have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    have hd2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
    have hsub : ((d - 1 - u : ℕ) : ℤ) = (d : ℤ) - 1 - u := by omega
    have hg : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
    push_cast; rw [hd1, hd2, hsub, hg]; ring
  rw [hexp, zpow_natCast]

/-- Necessary norm-product identities satisfied by the coefficients of any maximum-kernel
$\sigma$-linearized trinomial when $n = d(d - 1) + g$ with $1 \le g \le d - 1$. -/
theorem necessary_conditions_of_max_kernel [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d g : ℕ} (hd : 3 ≤ d) (hg1 : 1 ≤ g) (hgd : g ≤ d - 1)
    (hn : Module.finrank F E = d * (d - 1) + g) {a b : E}
    (hker : Module.finrank F (LinearMap.ker (sigmaTrinomial σ d a b)) = d) :
    geoSigmaProd σ b g * (geoSigmaProd σ a g)⁻¹ =
      (-1 : E) ^ g * (σ ^ g) (subNorm σ d (d - 1) a) ∧
    geoSigmaProd σ b (g - 1) * (geoSigmaProd σ a g)⁻¹ =
      (-1 : E) ^ (g - 1) * (σ ^ (g - 1)) (∏ r ∈ Finset.Icc 1 (d - 1), (σ ^ (r * (d - 1))) b) := by
  have ⟨_, hC⟩ := (finrank_ker_sigmaTrinomial_eq_iff_trinomialC hσ hd hg1 hgd hn a b).mp hker
  have hneg_sq : ∀ m : ℕ, (-1 : E) ^ m * (-1 : E) ^ m = 1 := fun m => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  constructor
  · have hc0 := hC ⟨0, by omega⟩
    simp only [↓reduceIte] at hc0
    rw [trinomialC_d_sub_one_zero σ hd g a b] at hc0
    calc geoSigmaProd σ b g * (geoSigmaProd σ a g)⁻¹
        = (-1 : E) ^ g * ((-1 : E) ^ g * (geoSigmaProd σ a g)⁻¹ * geoSigmaProd σ b g) := by
          rw [← mul_assoc, ← mul_assoc, hneg_sq g]; ring
      _ = (-1 : E) ^ g * (σ ^ g) (subNorm σ d (d - 1) a) := by rw [← hc0]
  · have hcl := hC ⟨d - 1, by omega⟩
    simp only [show d - 1 ≠ 0 by omega, show d - g ≤ d - 1 by omega, ↓reduceIte] at hcl
    rw [show d - 1 - (d - g) = g - 1 by omega, show g - 1 + 1 = g by omega,
      trinomialC_d_sub_one_self σ hd hg1 a b] at hcl
    calc geoSigmaProd σ b (g - 1) * (geoSigmaProd σ a g)⁻¹
        = (-1 : E) ^ (g - 1) *
            ((-1 : E) ^ (g - 1) * geoSigmaProd σ b (g - 1) * (geoSigmaProd σ a g)⁻¹) := by
          rw [← mul_assoc, ← mul_assoc, hneg_sq (g - 1), one_mul]
      _ = (-1 : E) ^ (g - 1) *
            (σ ^ (g - 1)) (∏ r ∈ Finset.Icc 1 (d - 1), (σ ^ (r * (d - 1))) b) := by rw [← hcl]

end NecessaryConditions

section McGuireMullerClassification

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- When $n \le d(d - 1)$ and $d \nmid n$, no $\sigma$-linearized trinomial of $\sigma$-degree
$d \ge 3$ attains kernel dimension $d$. -/
theorem mainMcG_part_a [Finite F] [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 3 ≤ d) (hn : Module.finrank F E ≤ d * (d - 1))
    (hdvd : ¬ d ∣ Module.finrank F E) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ d a b)) < d := by
  let c : Fin d → E := fun i => if i.1 = 0 then a else if i.1 = 1 then b else 0
  have htri : sigmaTrinomial σ d a b = sigmaPolyEval σ d (Fin.snoc c (-1)) :=
    sigmaTrinomial_eq_snoc σ hd a b
  have hc_ne : (Fin.snoc c (-1) : Fin (d + 1) → E) ≠ 0 := by
    intro h0
    have hlast := congrFun h0 (Fin.last d)
    rw [Fin.snoc_last] at hlast
    exact neg_ne_zero.mpr one_ne_zero hlast
  refine lt_of_le_of_ne (htri ▸ finrank_ker_sigmaPolyEval_le hσ hc_ne) fun hker => ?_
  set n := Module.finrank F E
  have hdn : d ≤ n := hker ▸ Submodule.finrank_le (LinearMap.ker (sigmaTrinomial σ d a b))
  have ha : a ≠ 0 := by
    intro ha0
    have hnorm := norm_eq_of_finrank_ker_sigmaPolyEval_eq hσ hc_ne (htri ▸ hker)
    have h0 : (Fin.snoc c (-1) : Fin (d + 1) → E) 0 = a := by
      change Fin.snoc (α := fun _ => E) c (-1) (⟨0, by omega⟩ : Fin d).castSucc = a
      rw [Fin.snoc_castSucc]; simp only [c, ↓reduceIte]
    have hlast : (Fin.snoc c (-1) : Fin (d + 1) → E) ⟨d, Nat.lt_succ_self d⟩ = -1 :=
      Fin.snoc_last _ _
    rw [h0, ha0, Algebra.norm_zero, hlast,
      show (-1 : E) = algebraMap F E (-1) by simp, Algebra.norm_algebraMap] at hnorm
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hnorm.symm
  set i := n / d
  set r := n % d
  have hdivmod : n = i * d + r := by
    dsimp only [i, r]; linarith [Nat.div_add_mod n d, mul_comm d (n / d)]
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 => hdvd (Nat.dvd_of_mod_eq_zero hr0)
  have hr_lt : r < d := Nat.mod_lt n (by omega)
  have hi_pos : 1 ≤ i := Nat.div_pos hdn (by omega)
  have hi_le : i ≤ d - 2 := by
    by_contra hgt
    have hmul : (d - 1) * d ≤ i * d := Nat.mul_le_mul_right d (by omega)
    nlinarith
  have hM := (finrank_ker_sigmaTrinomial_eq_iff_trinomialM hσ hd a b).mp hker ⟨r, hr_lt⟩
  simp only [show r ≠ 0 by omega, ↓reduceIte] at hM
  set k : ℤ := (n : ℤ) - d + 1
  have hnz : (n : ℤ) = (i : ℤ) * d + r := by exact_mod_cast hdivmod
  have hkj : ((i : ℤ) - 1) * d < k := by dsimp only [k]; nlinarith
  rw [trinomialM_eq_sum_trinomialC σ hd a b ⟨r, hr_lt⟩ k i hkj, Finset.sum_eq_single 0] at hM
  · rw [trinomialM_eq_one_of_eq_sub_d σ a b ⟨r, hr_lt⟩ (by dsimp [k]; omega),
      mul_one, trinomialC_zero_eq_prod] at hM
    exact (Finset.prod_ne_zero_iff.mpr fun (j₀ : ℕ) _ =>
      (map_ne_zero (σ ^ (k - (j₀ : ℤ) * d - 1))).mpr ha) hM
  · intro t ht ht0
    have hti : t < i + 1 := Finset.mem_range.mp ht
    rw [show k - (i : ℤ) * d + t = (r : ℤ) + t + 1 - d by dsimp only [k]; omega,
      trinomialM_small_cases σ hd a b (by dsimp; omega) (Or.inl (by omega))]
    simp only [show (r : ℤ) + t + 1 - d ≠ (r : ℤ) + 1 - d by omega,
      show (r : ℤ) + t + 1 - d ≠ (r : ℤ) by omega,
      show (r : ℤ) + t + 1 - d ≠ (r : ℤ) + 1 by omega, ↓reduceIte, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) hnot

private lemma trinomialC_eq_zero_of_b_eq_zero (σ : E ≃ₐ[F] E) (d : ℕ) (a : E) (k : ℤ)
    (j : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    trinomialC σ d a 0 k j t = 0 := by
  induction j generalizing t with
  | zero => rw [trinomialC_zero]; simp only [show t ≠ 0 by omega, ↓reduceIte]
  | succ j ih =>
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [trinomialC_succ_succ, map_zero, mul_zero, add_zero, ih (by omega), zero_mul]

private lemma trinomialC_zero_mul_a_eq_subNorm (σ : E ≃ₐ[F] E) {d i : ℕ} (hi : 1 ≤ i) (a b : E) :
    trinomialC σ d a b (((i * d : ℕ) : ℤ) - d + 1) (i - 1) 0 * a = subNorm σ d i a := by
  rw [trinomialC_zero_eq_prod, subNorm_def]
  conv_rhs => rw [show i = (i - 1) + 1 by omega]
  rw [Finset.prod_range_succ', zero_mul, pow_zero, AlgEquiv.one_apply]
  congr 1
  refine Finset.prod_bij (fun j₀ _ => i - 2 - j₀)
    (fun j₀ hj₀ => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj₀; omega))
    (fun j₁ hj₁ j₂ hj₂ h => by
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
    (fun r hr => ⟨i - 2 - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
      by have := Finset.mem_range.mp hr; omega⟩)
    (fun j₀ hj₀ => ?_)
  have hj : j₀ < i - 1 := Finset.mem_range.mp hj₀
  have hexp : (((i * d : ℕ) : ℤ) - d + 1) - (j₀ : ℤ) * d - 1 =
      ((((i - 2 - j₀) + 1) * d : ℕ) : ℤ) := by
    have hsub : ((i - 2 - j₀ : ℕ) : ℤ) = (i : ℤ) - 2 - j₀ := by omega
    push_cast; rw [hsub]; ring
  rw [hexp, zpow_natCast]

/-- When $n \le d(d - 1)$ and $d \mid n$, a $\sigma$-linearized trinomial of $\sigma$-degree
$d \ge 3$ has maximum $F$-kernel dimension $d$ if and only if $b = 0$ and the relative norm
product `subNorm σ d (n / d) a` equals $1$. -/
theorem mainMcG_part_b [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 3 ≤ d) (hn : Module.finrank F E ≤ d * (d - 1))
    (hdvd : d ∣ Module.finrank F E) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ d a b)) = d ↔
      b = 0 ∧ subNorm σ d (Module.finrank F E / d) a = 1 := by
  rw [finrank_ker_sigmaTrinomial_eq_iff_trinomialM hσ hd a b]
  set n := Module.finrank F E
  set i := n / d
  have hid : i * d = n := Nat.div_mul_cancel hdvd
  have hi1 : 1 ≤ i := Nat.div_pos (Nat.le_of_dvd Module.finrank_pos hdvd) (by omega)
  have hid1 : i ≤ d - 1 := Nat.le_of_mul_le_mul_right (by nlinarith) (by omega)
  set k : ℤ := (n : ℤ) - d + 1
  have hn_eq : (n : ℤ) = (i : ℤ) * d := by exact_mod_cast hid.symm
  have hi_sub : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  have hkj : (((i - 1 : ℕ) : ℤ) - 1) * d < k := by dsimp only [k]; rw [hn_eq, hi_sub]; nlinarith
  have hshift : ∀ t : ℕ, k - ((i - 1 : ℕ) : ℤ) * d + t = 1 + t := fun t => by
    dsimp only [k]; rw [hn_eq, hi_sub]; ring
  have hri : i - 1 + 1 = i := by omega
  constructor
  · intro hM
    have hb : b = 0 := by
      have hMi := hM ⟨i, by omega⟩
      simp only [show i ≠ 0 by omega, ↓reduceIte] at hMi
      rw [trinomialM_eq_sum_trinomialC σ hd a b ⟨i, by omega⟩ k (i - 1) hkj, hri,
        Finset.sum_eq_single (i - 1)] at hMi
      · rw [hshift (i - 1), show (1 : ℤ) + ((i - 1 : ℕ) : ℤ) = (i : ℤ) by omega,
          trinomialM_eq_b_pow σ hd a b (by dsimp; omega), trinomialC_self_eq_prod] at hMi
        by_contra hb0
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun u _ =>
          (map_ne_zero _).mpr hb0) ((map_ne_zero _).mpr hb0) hMi
      · intro t ht hne
        have hti : t < i := Finset.mem_range.mp ht
        rw [hshift t, trinomialM_small_cases σ hd a b (by dsimp; omega) (Or.inl (by omega))]
        simp only [show (1 : ℤ) + t ≠ (i : ℤ) + 1 - d by omega,
          show (1 : ℤ) + t ≠ (i : ℤ) by omega,
          show (1 : ℤ) + t ≠ (i : ℤ) + 1 by omega, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    refine ⟨hb, ?_⟩
    have hM0 := hM ⟨0, by omega⟩
    simp only [↓reduceIte] at hM0
    rw [trinomialM_eq_sum_trinomialC σ hd a b ⟨0, by omega⟩ k (i - 1) hkj, hri,
      Finset.sum_eq_single 0] at hM0
    · rw [hshift 0, Nat.cast_zero, add_zero, trinomialM_zero_one σ hd a b,
        show k = (((i * d : ℕ) : ℤ) - d + 1) by dsimp only [k]; rw [hid],
        trinomialC_zero_mul_a_eq_subNorm σ hi1 a b] at hM0
      exact hM0
    · intro t ht ht0
      have hti : t < i := Finset.mem_range.mp ht
      rw [hshift t, trinomialM_zero_eq_zero_of_mem_range σ hd a b (i := 0) (by omega)
        (by omega) (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rintro ⟨rfl, hnorm⟩ l
    rw [trinomialM_eq_sum_trinomialC σ hd a 0 l k (i - 1) hkj, hri, Finset.sum_eq_single 0]
    · rw [hshift 0, Nat.cast_zero, add_zero]
      by_cases hl0 : l.1 = 0
      · rw [show l = ⟨0, by omega⟩ from Fin.ext hl0, trinomialM_zero_one σ hd a 0,
          show k = (((i * d : ℕ) : ℤ) - d + 1) by dsimp only [k]; rw [hid],
          trinomialC_zero_mul_a_eq_subNorm σ hi1 a 0, hnorm]
        simp only [↓reduceIte]
      · simp only [hl0, ↓reduceIte]
        by_cases hl1 : l.1 = 1
        · rw [show l = ⟨1, by omega⟩ from Fin.ext hl1,
            show (1 : ℤ) = ((⟨1, by omega⟩ : Fin d).1 : ℤ) from rfl,
            trinomialM_eq_b_pow σ hd a 0 (by dsimp; omega), map_zero, mul_zero]
        · rw [trinomialM_eq_zero_of_pos_lt_d σ hd a 0 l (by omega) (by omega)
            (by omega) (by omega), mul_zero]
    · intro t _ ht0
      rw [trinomialC_eq_zero_of_b_eq_zero σ d a k (i - 1) (by omega), zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Equivalent form of `mainMcG_part_b` phrased with the field norm over `fixedSubfield σ d`. -/
theorem mainMcG_part_b_norm [Finite F] [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 3 ≤ d) (hn : Module.finrank F E ≤ d * (d - 1))
    (hdvd : d ∣ Module.finrank F E) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ d a b)) = d ↔
      b = 0 ∧ Algebra.norm (fixedSubfield σ d) a = 1 := by
  rw [mainMcG_part_b hσ hd hn hdvd a b, subNorm_eq_norm_fixedSubfield hσ hdvd a,
    ← map_one (algebraMap (fixedSubfield σ d) E),
    (algebraMap (fixedSubfield σ d) E).injective.eq_iff]

private lemma trinomialZ_ne_zero (σ : E ≃ₐ[F] E) (d : ℕ) {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (k : ℤ) {j i : ℕ} (hi : i ≤ j) :
    trinomialZ σ d a b k j i ≠ 0 := by
  induction j generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [trinomialZ_zero]; simp only [↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
  | succ j ih =>
    by_cases hi0 : i = 0
    · subst hi0; rw [trinomialZ_succ_zero]
      exact mul_ne_zero (ih (by omega)) ((map_ne_zero _).mpr ha)
    · by_cases hlt : i < j + 1
      · rw [trinomialZ_succ_of_lt σ d a b k (by omega) hlt]
        exact mul_ne_zero (ih (by omega)) ((map_ne_zero _).mpr ha)
      · obtain rfl : i = j + 1 := by omega
        rw [trinomialZ_succ_self]
        exact mul_ne_zero (ih (le_refl j)) ((map_ne_zero _).mpr hb)

private lemma comm_of_b_eq_neg_sigma_subNorm [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 3 ≤ d)
    (hn : Module.finrank F E = d * (d - 1) + 1) {a b : E}
    (hb : b = -σ (subNorm σ d d a)) :
    (σ ^ d) a * b = σ a * (σ ^ d) b := by
  rw [hb, map_neg, mul_neg, mul_neg]
  congr 1
  rw [show (σ ^ d) (σ (subNorm σ d d a)) = (σ ^ (d + 1)) (subNorm σ d d a) by
      rw [← AlgEquiv.mul_apply, ← pow_succ],
    show σ (subNorm σ d d a) = (σ ^ 1) (subNorm σ d d a) by rw [pow_one],
    map_subNorm, map_subNorm, show Finset.range d = Finset.range ((d - 1) + 1) by congr 1; omega,
    Finset.prod_range_succ', Finset.prod_range_succ]
  rw [zero_mul, zero_add, pow_one]
  have hlast : (σ ^ ((d - 1) * d + (d + 1))) a = (σ ^ d) a := by
    rw [show (d - 1) * d + (d + 1) = Module.finrank F E + d by rw [hn]; nlinarith,
      pow_add, AlgEquiv.mul_apply, hσ.pow_finrank_eq_one, AlgEquiv.one_apply]
  have hmid : (∏ i ∈ Finset.range (d - 1), (σ ^ ((i + 1) * d + 1)) a) =
      ∏ i ∈ Finset.range (d - 1), (σ ^ (i * d + (d + 1))) a :=
    Finset.prod_congr rfl fun i _ => by congr 2; ring
  rw [hlast, hmid]; ring

private lemma dvd_choose_iff_exists_pow {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) :
    (∀ t : ℕ, 1 ≤ t → t < m → p ∣ m.choose t) ↔ ∃ e : ℕ, m = p ^ e := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hall
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm1 : m = 1
      · exact ⟨0, by rw [hm1, pow_zero]⟩
      · have hmod : m % p = 0 := by
          by_contra hne
          by_cases hq : m / p = 0
          · have hlt : m < p := (Nat.div_eq_zero_iff_lt hp.pos).mp hq
            have h1 := hall 1 (le_refl 1) (by omega)
            rw [Nat.choose_one_right] at h1
            exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
          · have hr_lt_p : m % p < p := Nat.mod_lt m hp.pos
            have hr_lt_m : m % p < m := by
              have hq1 : 1 ≤ m / p := Nat.pos_of_ne_zero hq
              nlinarith [Nat.div_add_mod m p, hp.two_le]
            have hdvd := hall (m % p) (Nat.pos_of_ne_zero hne) hr_lt_m
            have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m)
              (k := m % p)
            rw [Nat.mod_eq_of_lt hr_lt_p, Nat.div_eq_of_lt hr_lt_p, Nat.choose_self,
              Nat.choose_zero_right, mul_one] at hluc
            have hmod1 : 0 = 1 % p := (Nat.mod_eq_zero_of_dvd hdvd).symm.trans hluc
            rw [Nat.mod_eq_of_lt hp.one_lt] at hmod1
            exact zero_ne_one hmod1
        set q := m / p
        have hmq : m = p * q := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmq; omega
        have hq_all : ∀ s : ℕ, 1 ≤ s → s < q → p ∣ q.choose s := fun s hs1 hsq => by
          have hdvd := hall (p * s) (by nlinarith [hp.two_le]) (by nlinarith [hp.two_le])
          have hluc := Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := q) (b := s)
          rw [← hmq] at hluc
          exact Nat.modEq_zero_iff_dvd.mp (hluc.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
        obtain ⟨e, he⟩ := ih q (by nlinarith [hp.two_le]) hq1 hq_all
        exact ⟨e + 1, by rw [hmq, he, pow_succ']⟩
  · rintro ⟨e, rfl⟩
    clear hm
    induction e with
    | zero => intro t ht1 htlt; simp only [pow_zero] at htlt; omega
    | succ e ih =>
      intro t ht1 htlt
      have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
        (n := p ^ (e + 1)) (k := t)
      rw [show p ^ (e + 1) % p = 0 by rw [pow_succ', Nat.mul_mod_right],
        show p ^ (e + 1) / p = p ^ e by rw [pow_succ', Nat.mul_div_right _ hp.pos]] at hluc
      by_cases htm : t % p = 0
      · rw [htm, Nat.choose_zero_right, one_mul] at hluc
        have ht_eq : t = p * (t / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero htm)).symm
        have htd1 : 1 ≤ t / p := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at ht_eq; omega
        have hdvd := ih (t / p) htd1 (by rw [pow_succ'] at htlt; nlinarith [hp.two_le])
        exact Nat.modEq_zero_iff_dvd.mp (hluc.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
      · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero htm), zero_mul] at hluc
        exact Nat.modEq_zero_iff_dvd.mp hluc

private lemma mod_bijection_aux {d n : ℕ} (hd : 3 ≤ d) (hn : n = d * (d - 1) + 1) :
    let S := Finset.Icc 1 (d - 1) ×ˢ Finset.range d
    let T := Finset.Icc 1 (n - 1)
    let f : ℕ × ℕ → ℕ := fun p => (p.1 * (d - 1) + 1 + p.2 * d) % n
    (∀ p ∈ S, f p ∈ T) ∧
      (∀ p₁ ∈ S, ∀ p₂ ∈ S, f p₁ = f p₂ → p₁ = p₂) ∧
      (∀ m ∈ T, ∃ p ∈ S, f p = m) := by
  intro S T f
  have hd1_nat : d - 1 + 1 = d := by omega
  have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  have hn_pos : 0 < n := by omega
  have hmaps : ∀ p ∈ S, f p ∈ T := by
    intro ⟨r, i⟩ hp
    simp only [S, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    simp only [T, f, Finset.mem_Icc]
    have hlt : (r * (d - 1) + 1 + i * d) % n < n := Nat.mod_lt _ hn_pos
    refine ⟨?_, by omega⟩
    by_contra h0
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (show (r * (d - 1) + 1 + i * d) % n = 0 by omega)
    have h1 : r * (d - 1) ≤ (d - 1) * (d - 1) := Nat.mul_le_mul_right _ hp.1.2
    have h2 : i * d ≤ (d - 1) * d := Nat.mul_le_mul_right _ (by omega)
    have hbound : r * (d - 1) + 1 + i * d < 2 * n := by nlinarith
    have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one, hn] at hq
    have hq' : (r : ℤ) * ((d - 1 : ℕ) : ℤ) + 1 + (i : ℤ) * d =
        (d : ℤ) * ((d - 1 : ℕ) : ℤ) + 1 := by exact_mod_cast hq
    rw [hd1] at hq'
    have hdvd_r : d ∣ r := Int.natCast_dvd_natCast.mp ⟨r + i - (d - 1), by linarith⟩
    have := Nat.le_of_dvd (by omega) hdvd_r
    omega
  have hinj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, f p₁ = f p₂ → p₁ = p₂ := by
    intro ⟨r₁, i₁⟩ hp₁ ⟨r₂, i₂⟩ hp₂ hfeq
    simp only [S, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp₁ hp₂
    have hzmod : ((r₁ * (d - 1) + 1 + i₁ * d : ℕ) : ℤ) ≡
        ((r₂ * (d - 1) + 1 + i₂ * d : ℕ) : ℤ) [ZMOD (n : ℤ)] :=
      Int.natCast_modEq_iff.mpr hfeq
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hzmod.symm
    set Δr : ℤ := (r₁ : ℤ) - r₂
    set Δi : ℤ := (i₁ : ℤ) - i₂
    have hrel : Δr * ((d : ℤ) - 1) + Δi * d = (n : ℤ) * k := by
      push_cast at hk; rw [hd1] at hk; dsimp only [Δr, Δi]; linarith
    have hn_z : (n : ℤ) = (d : ℤ) * ((d : ℤ) - 1) + 1 := by
      have : (n : ℤ) = (d : ℤ) * ((d - 1 : ℕ) : ℤ) + 1 := by exact_mod_cast hn
      rwa [hd1] at this
    have hr_lo : -((d : ℤ) - 2) ≤ Δr := by dsimp only [Δr]; omega
    have hr_hi : Δr ≤ (d : ℤ) - 2 := by dsimp only [Δr]; omega
    have hi_lo : -((d : ℤ) - 1) ≤ Δi := by dsimp only [Δi]; omega
    have hi_hi : Δi ≤ (d : ℤ) - 1 := by dsimp only [Δi]; omega
    have hk_bound : |k| ≤ 1 := by
      have h1 : |(n : ℤ) * k| < 2 * (n : ℤ) := by
        rw [← hrel]
        have htri := abs_add_le (Δr * ((d : ℤ) - 1)) (Δi * d)
        rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (d : ℤ) - 1 by omega),
          abs_of_nonneg (show (0 : ℤ) ≤ (d : ℤ) by omega)] at htri
        have habs_r : |Δr| ≤ (d : ℤ) - 2 := abs_le.mpr ⟨hr_lo, hr_hi⟩
        have habs_i : |Δi| ≤ (d : ℤ) - 1 := abs_le.mpr ⟨hi_lo, hi_hi⟩
        nlinarith only [htri, habs_r, habs_i, hn_z, hd]
      rw [abs_mul, abs_of_pos (show (0 : ℤ) < n by omega)] at h1
      have : |k| < 2 := by nlinarith only [h1, hn_pos]
      omega
    obtain ⟨m, hm⟩ : (d : ℤ) ∣ Δr + k :=
      ⟨Δr + Δi - ((d : ℤ) - 1) * k, by rw [hn_z] at hrel; linarith⟩
    have hm0 : m = 0 := by
      have hk1 := abs_le.mp hk_bound
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : (d : ℤ) * m ≤ -(d : ℤ) := by nlinarith only [hneg, hd]
        linarith only [this, hm, hr_lo, hk1.1]
      · have : (d : ℤ) ≤ (d : ℤ) * m := by nlinarith only [hpos, hd]
        linarith only [this, hm, hr_hi, hk1.2]
    rw [hm0, mul_zero] at hm
    rcases (show k = -1 ∨ k = 0 ∨ k = 1 by have := abs_le.mp hk_bound; omega) with
      rfl | rfl | rfl
    · have hΔr : Δr = 1 := by linarith
      rw [hΔr, hn_z] at hrel
      have : Δi = -(d : ℤ) := by nlinarith only [hrel, hd]
      omega
    · have hΔr : Δr = 0 := by linarith
      rw [hΔr, zero_mul, zero_add, mul_zero] at hrel
      have hΔi : Δi = 0 := by nlinarith only [hrel, hd]
      ext <;> dsimp only [Δr, Δi] at hΔr hΔi <;> omega
    · have hΔr : Δr = -1 := by linarith
      rw [hΔr, hn_z] at hrel
      have : Δi = d := by nlinarith only [hrel, hd]
      omega
  have hsurj : ∀ m ∈ T, ∃ p ∈ S, f p = m := by
    have hcard : (S.image f).card = T.card := by
      rw [Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ h => hinj p₁ hp₁ p₂ hp₂ h)]
      simp only [S, T, Finset.card_product, Nat.card_Icc, Finset.card_range]
      have h1 : d - 1 + 1 - 1 = d - 1 := by omega
      have h2 : n - 1 + 1 - 1 = d * (d - 1) := by
        rw [hn, Nat.add_sub_cancel]
        have : 1 ≤ d * (d - 1) := Nat.mul_pos (by omega) (by omega)
        omega
      rw [h1, h2, mul_comm]
    have heq : S.image f = T :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps) hcard.ge
    intro m hm; exact Finset.mem_image.mp (heq.symm ▸ hm)
  exact ⟨hmaps, hinj, hsurj⟩

/-- When $n = d(d - 1) + 1$ with $d \ge 3$, a $\sigma$-linearized trinomial
$a x + b x^\sigma - x^{\sigma^d}$ has maximum $F$-kernel dimension $d$ if and only if
$N_{E/F}(a) = (-1)^{d - 1}$, $b = -\sigma(\mathrm{subNorm}_\sigma(d, d, a))$, and $d - 1$ is a
power of the characteristic of $F$. -/
theorem mainMcG_part_c [Finite F] [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 3 ≤ d) (hn : Module.finrank F E = d * (d - 1) + 1) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ d a b)) = d ↔
      Algebra.norm F a = (-1 : F) ^ (d - 1) ∧
      b = -σ (subNorm σ d d a) ∧
      ∃ e : ℕ, d - 1 = (ringChar F) ^ e := by
  rw [finrank_ker_sigmaTrinomial_eq_iff_trinomialC hσ hd (le_refl 1) (by omega) hn a b]
  set k : ℤ := ((d * (d - 2) + 1 + 1 : ℕ) : ℤ)
  have ha_C0 : a * trinomialC σ d a b k (d - 1) 0 = σ (subNorm σ d d a) := by
    rw [trinomialC_d_sub_one_zero σ hd 1 a b, pow_one]
    have hsn : subNorm σ d d a = subNorm σ d (d - 1) a * (σ ^ ((d - 1) * d)) a := by
      nth_rw 2 [show d = (d - 1) + 1 by omega]
      exact subNorm_succ σ d (d - 1) a
    rw [hsn, map_mul]
    have hlast : σ ((σ ^ ((d - 1) * d)) a) = a := by
      rw [← AlgEquiv.mul_apply, ← pow_succ',
        show (d - 1) * d + 1 = Module.finrank F E by rw [hn]; ring,
        hσ.pow_finrank_eq_one, AlgEquiv.one_apply]
    rw [hlast, mul_comm]
  have hnorm_prod : b = -σ (subNorm σ d d a) →
      a * trinomialC σ d a b k (d - 1) (d - 1) =
        (-1 : E) ^ (d - 1) * algebraMap F E (Algebra.norm F a) := by
    intro hb
    rw [trinomialC_d_sub_one_self σ hd (le_refl 1) a b, Nat.sub_self, pow_zero,
      AlgEquiv.one_apply, hb]
    have hfactor :
        (∏ r ∈ Finset.Icc 1 (d - 1), (σ ^ (r * (d - 1))) (-σ (subNorm σ d d a))) =
        (-1 : E) ^ (d - 1) *
          ∏ p ∈ Finset.Icc 1 (d - 1) ×ˢ Finset.range d, (σ ^ (p.1 * (d - 1) + 1 + p.2 * d)) a := by
      have hterm : ∀ r ∈ Finset.Icc 1 (d - 1),
          (σ ^ (r * (d - 1))) (-σ (subNorm σ d d a)) =
            (-1 : E) * ∏ i ∈ Finset.range d, (σ ^ (r * (d - 1) + 1 + i * d)) a := fun r _ => by
        rw [map_neg, ← neg_one_mul,
          show (σ ^ (r * (d - 1))) (σ (subNorm σ d d a)) =
            (σ ^ (r * (d - 1) + 1)) (subNorm σ d d a) by rw [← AlgEquiv.mul_apply, ← pow_succ],
          map_subNorm]
        congr 1; exact Finset.prod_congr rfl fun i _ => by congr 2; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Nat.card_Icc, show d - 1 + 1 - 1 = d - 1 by omega, Finset.prod_product]
    rw [hfactor]
    have ⟨hmaps, hinj, hsurj⟩ := mod_bijection_aux hd hn
    have hbij :
        (∏ p ∈ Finset.Icc 1 (d - 1) ×ˢ Finset.range d,
            (σ ^ (p.1 * (d - 1) + 1 + p.2 * d)) a) =
        ∏ m ∈ Finset.Icc 1 (Module.finrank F E - 1), (σ ^ m) a :=
      Finset.prod_bij (fun p _ => (p.1 * (d - 1) + 1 + p.2 * d) % Module.finrank F E)
        hmaps hinj (fun m hm => let ⟨p, hp, hpm⟩ := hsurj m hm; ⟨p, hp, hpm⟩)
        (fun p _ => hσ.pow_eq_pow_mod _ ▸ rfl)
    rw [hbij, hσ.norm_eq_prod_range, ← mul_left_comm]
    congr 1
    conv_rhs => rw [show Module.finrank F E = (Module.finrank F E - 1) + 1 by omega,
      Finset.prod_range_succ', pow_zero, AlgEquiv.one_apply, mul_comm]
    congr 1
    refine Finset.prod_bij (fun m _ => m - 1)
      (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
      (fun m₁ hm₁ m₂ hm₂ h => by
        have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
      (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega),
        by omega⟩)
      (fun m hm => by have := Finset.mem_Icc.mp hm; rw [show m - 1 + 1 = m by omega])
  have hp_prime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : CharP E (ringChar F) :=
    charP_of_injective_ringHom (algebraMap F E).injective (ringChar F)
  have hneg_sq : (-1 : E) ^ (d - 1) * (-1 : E) ^ (d - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  constructor
  · rintro ⟨ha, hC⟩
    have hb : b = -σ (subNorm σ d d a) := by
      have hc0 := hC ⟨0, by omega⟩
      simp only [↓reduceIte, pow_one, geoSigmaProd_one] at hc0
      have h1 : a * trinomialC σ d a b k (d - 1) 0 = -b := by
        rw [hc0]; calc a * (-1 * a⁻¹ * b) = -(a * a⁻¹ * b) := by ring
          _ = -b := by rw [mul_inv_cancel₀ ha, one_mul]
      rw [← ha_C0, h1, neg_neg]
    have hnorm : Algebra.norm F a = (-1 : F) ^ (d - 1) := by
      have hcd := hC ⟨d - 1, by omega⟩
      simp only [show d - 1 ≠ 0 by omega, le_refl, ↓reduceIte, Nat.sub_self, pow_zero,
        geoSigmaProd_zero, zero_add, geoSigmaProd_one, one_mul] at hcd
      have h1 : a * trinomialC σ d a b k (d - 1) (d - 1) = 1 := by
        rw [hcd, mul_inv_cancel₀ ha]
      rw [hnorm_prod hb] at h1
      apply (algebraMap F E).injective
      rw [map_pow, map_neg, map_one]
      calc algebraMap F E (Algebra.norm F a)
          = (-1 : E) ^ (d - 1) * ((-1 : E) ^ (d - 1) * algebraMap F E (Algebra.norm F a)) := by
            rw [← mul_assoc, hneg_sq, one_mul]
        _ = (-1 : E) ^ (d - 1) := by rw [h1, mul_one]
    refine ⟨hnorm, hb, ?_⟩
    have hb_ne : b ≠ 0 := hb ▸ neg_ne_zero.mpr ((map_ne_zero σ).mpr (subNorm_ne_zero σ d d ha))
    have hcomm := comm_of_b_eq_neg_sigma_subNorm hσ hd hn hb
    rw [← dvd_choose_iff_exists_pow hp_prime (by omega)]
    intro t ht1 htlt
    have hct := hC ⟨t, by omega⟩
    simp only [show t ≠ 0 by omega, show ¬ d - 1 ≤ t by omega, ↓reduceIte] at hct
    rw [trinomialC_eq_choose_mul_trinomialZ σ hcomm k (d - 1) t] at hct
    have hcast0 : (((d - 1).choose t : ℕ) : E) = 0 :=
      (mul_eq_zero.mp hct).resolve_right (trinomialZ_ne_zero σ d ha hb_ne k (by omega))
    exact (CharP.cast_eq_zero_iff E (ringChar F) _).mp hcast0
  · rintro ⟨hnorm, hb, hpow⟩
    have ha : a ≠ 0 := fun ha0 => by
      rw [ha0, Algebra.norm_zero] at hnorm
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hnorm.symm
    have hcomm := comm_of_b_eq_neg_sigma_subNorm hσ hd hn hb
    refine ⟨ha, fun t => ?_⟩
    by_cases ht0 : t.1 = 0
    · simp only [ht0, ↓reduceIte, pow_one, geoSigmaProd_one]
      have h1 : a * trinomialC σ d a b k (d - 1) 0 = -b := by rw [ha_C0, hb, neg_neg]
      calc trinomialC σ d a b k (d - 1) 0
          = a⁻¹ * (a * trinomialC σ d a b k (d - 1) 0) := by
            rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        _ = -1 * a⁻¹ * b := by rw [h1]; ring
    · simp only [ht0, ↓reduceIte]
      by_cases htd1 : d - 1 ≤ t.1
      · simp only [htd1, ↓reduceIte]
        rw [show t.1 = d - 1 by omega]
        simp only [Nat.sub_self, pow_zero, geoSigmaProd_zero, zero_add, geoSigmaProd_one, one_mul]
        exact eq_inv_of_mul_eq_one_right
          (by rw [hnorm_prod hb, hnorm, map_pow, map_neg, map_one, hneg_sq])
      · simp only [htd1, ↓reduceIte]
        rw [trinomialC_eq_choose_mul_trinomialZ σ hcomm k (d - 1) t.1]
        have hdvd := (dvd_choose_iff_exists_pow hp_prime (by omega)).mpr hpow t.1 (by omega)
          (by omega)
        rw [(CharP.cast_eq_zero_iff E (ringChar F) _).mpr hdvd, zero_mul]

end McGuireMullerClassification

section FrobeniusSpecialization

/-- The $q$-linearized trinomial polynomial $X^{q^d} - b X^q - a X \in E[X]$ associated with
$L(x) = a x + b x^q - x^{q^d}$. -/
noncomputable def frobeniusTrinomialPoly (F : Type*) {E : Type*} [Fintype F] [Field E]
    (d : ℕ) (a b : E) : Polynomial E :=
  Polynomial.X ^ (Fintype.card F ^ d) - Polynomial.C b * Polynomial.X ^ Fintype.card F -
    Polynomial.C a * Polynomial.X

lemma frobeniusTrinomialPoly_def (F : Type*) {E : Type*} [Fintype F] [Field E]
    (d : ℕ) (a b : E) :
    frobeniusTrinomialPoly F d a b =
      Polynomial.X ^ (Fintype.card F ^ d) - Polynomial.C b * Polynomial.X ^ Fintype.card F -
        Polynomial.C a * Polynomial.X := by rfl

@[simp]
lemma frobeniusTrinomialPoly_eval {F E : Type*} [Fintype F] [Field E]
    (d : ℕ) (a b x : E) :
    (frobeniusTrinomialPoly F d a b).eval x =
      x ^ (Fintype.card F ^ d) - b * x ^ Fintype.card F - a * x := by
  simp [frobeniusTrinomialPoly]

private lemma frobeniusTrinomialPoly_monic_and_natDegree (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] {d : ℕ} (hd : 2 ≤ d) (a b : E) :
    (frobeniusTrinomialPoly F d a b).Monic ∧
      (frobeniusTrinomialPoly F d a b).natDegree = Fintype.card F ^ d := by
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hq_lt : q < q ^ d := by
    calc q = q ^ 1 := (pow_one q).symm
      _ < q ^ d := Nat.pow_lt_pow_right hq (by omega)
  have hlow : (Polynomial.C b * Polynomial.X ^ q + Polynomial.C a * Polynomial.X).natDegree <
      q ^ d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le b _)
        (by rw [Polynomial.natDegree_X_pow]; exact hq_lt)
    · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le a _)
        (by rw [Polynomial.natDegree_X]; exact lt_trans hq hq_lt)
  rw [show frobeniusTrinomialPoly F d a b =
      Polynomial.X ^ (q ^ d) - (Polynomial.C b * Polynomial.X ^ q + Polynomial.C a * Polynomial.X)
    by rw [frobeniusTrinomialPoly_def]; ring]
  have hdeg_lt :
      (Polynomial.C b * Polynomial.X ^ q + Polynomial.C a * Polynomial.X).degree <
        (Polynomial.X ^ (q ^ d) : Polynomial E).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlow)
  refine ⟨(Polynomial.monic_X_pow (q ^ d)).sub_of_left hdeg_lt, ?_⟩
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_X_pow]),
    Polynomial.natDegree_X_pow]

private lemma X_pow_card_sub_X_separable {E : Type*} [Field E] [Fintype E] :
    (Polynomial.X ^ Fintype.card E - Polynomial.X : Polynomial E).Separable := by
  rw [Polynomial.Separable]
  obtain ⟨p, hcp, n, _, hn⟩ := FiniteField.card' (K := E)
  have hchar : ((Fintype.card E : ℕ) : E) = 0 :=
    (CharP.cast_eq_zero_iff E p _).mpr (hn ▸ dvd_pow_self p n.pos.ne')
  have hderiv :
      Polynomial.derivative (Polynomial.X ^ Fintype.card E - Polynomial.X : Polynomial E) = -1 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      hchar, map_zero, zero_mul, zero_sub]
  rw [hderiv]
  exact ⟨0, -1, by ring⟩

private lemma X_pow_card_sub_X_splits {E : Type*} [Field E] [Fintype E] :
    (Polynomial.X ^ Fintype.card E - Polynomial.X : Polynomial E).Splits := by
  rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
    ← Finset.card_def, Finset.card_univ, Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card]

private lemma card_roots_eq_of_separable_splits {E : Type*} [Field E] [Finite E]
    {P : Polynomial E} (hP_ne : P ≠ 0) (hsep : P.Separable) (hsplits : P.Splits) :
    Nat.card {x : E // P.eval x = 0} = P.natDegree := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  rw [← Polynomial.splits_iff_card_roots.mp hsplits,
    ← Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), Nat.card_eq_fintype_card,
    ← Fintype.card_coe]
  exact Fintype.card_congr
    ({ toFun := fun ⟨x, hx⟩ => ⟨x, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hx)⟩
       invFun := fun ⟨x, hx⟩ => ⟨x, (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hx)⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : {x : E // P.eval x = 0} ≃ P.roots.toFinset)

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma frobeniusTrinomialPoly_eval_eq_neg [Fintype F] [Fintype E] (d : ℕ) (a b x : E) :
    (frobeniusTrinomialPoly F d a b).eval x =
      -sigmaTrinomial (frobeniusAlgEquiv F E) d a b x := by
  rw [frobeniusTrinomialPoly_eval, sigmaTrinomial_apply, frobeniusAlgEquiv_apply,
    frobeniusAlgEquiv_pow_apply]
  ring

/-- A $q$-linearized trinomial has $F$-kernel dimension $d$ if and only if its polynomial
$X^{q^d} - b X^q - a X$ has $q^d$ distinct roots in $E$. -/
theorem finrank_ker_frobeniusTrinomial_eq_iff_card_roots [Fintype F] [Fintype E]
    (d : ℕ) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) d a b)) = d ↔
      Nat.card {x : E // (frobeniusTrinomialPoly F d a b).eval x = 0} = Fintype.card F ^ d := by
  set W := LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) d a b)
  let _ : Fintype W := Fintype.ofFinite W
  have heq : Nat.card {x : E // (frobeniusTrinomialPoly F d a b).eval x = 0} = Nat.card W :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [frobeniusTrinomialPoly_eval_eq_neg, neg_eq_zero]; rfl)
  rw [heq, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := W)]
  exact (Nat.pow_right_injective Fintype.one_lt_card).eq_iff.symm

/-- A $q$-linearized trinomial of $q$-degree $d \ge 2$ has $F$-kernel dimension $d$ if and only if
$X^{q^d} - b X^q - a X$ divides $X^{q^n} - X$ in $E[X]$. -/
theorem finrank_ker_frobeniusTrinomial_eq_iff_dvd [Fintype F] [Fintype E]
    {d : ℕ} (hd : 2 ≤ d) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) d a b)) = d ↔
      frobeniusTrinomialPoly F d a b ∣
        Polynomial.X ^ (Fintype.card F ^ Module.finrank F E) - Polynomial.X := by
  classical
  set P := frobeniusTrinomialPoly F d a b
  set W := LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) d a b)
  have ⟨hP_monic, hP_deg⟩ := frobeniusTrinomialPoly_monic_and_natDegree F hd a b
  have hcardE : Fintype.card E = Fintype.card F ^ Module.finrank F E := by
    simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := E)
  rw [← hcardE]
  constructor
  · intro hdim
    have hprod_W : (∏ w : W, (Polynomial.X - Polynomial.C (w : E))) =
        ∏ x ∈ Finset.univ.filter (fun x : E => x ∈ W), (Polynomial.X - Polynomial.C x) :=
      Finset.prod_bij (fun w _ => (w : E))
        (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hsub_dvd : W.subspacePolynomial ∣ P := by
      rw [W.subspacePolynomial_eq_prod, hprod_W]
      refine Finset.prod_dvd_of_coprime
        (fun x _ y _ hxy => Polynomial.pairwise_coprime_X_sub_C Function.injective_id hxy)
        fun x hx => ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, frobeniusTrinomialPoly_eval_eq_neg,
        LinearMap.mem_ker.mp (Finset.mem_filter.mp hx).2, neg_zero]
    have hP_eq : P = W.subspacePolynomial := by
      obtain ⟨Q, hQ⟩ := hsub_dvd
      have hS_monic := W.monic_subspacePolynomial
      have hQ_ne : Q ≠ 0 := fun h0 => hP_monic.ne_zero (by change P = 0; rw [hQ, h0, mul_zero])
      have hQ_deg : Q.natDegree = 0 := by
        have hmul := congrArg Polynomial.natDegree hQ
        rw [Polynomial.natDegree_mul hS_monic.ne_zero hQ_ne, hP_deg,
          W.natDegree_subspacePolynomial, hdim, Nat.card_eq_fintype_card] at hmul
        omega
      have hQ_lc : Q.leadingCoeff = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hQ
        rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, hS_monic.leadingCoeff,
          one_mul] at hlc
        exact hlc.symm
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, Polynomial.leadingCoeff_C] at hQ_lc
      rw [hQ, Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, hQ_lc, map_one, mul_one]
    have hX_eq : (Polynomial.X ^ Fintype.card E - Polynomial.X : Polynomial E) =
        ∏ x : E, (Polynomial.X - Polynomial.C x) := by
      have hmonic : (Polynomial.X ^ Fintype.card E - Polynomial.X : Polynomial E).Monic :=
        (Polynomial.monic_X_pow _).sub_of_left (by
          rw [Polynomial.degree_X_pow, Polynomial.degree_X]
          exact WithBot.coe_lt_coe.mpr Fintype.one_lt_card)
      have hcard_r : (Polynomial.X ^ Fintype.card E - Polynomial.X : Polynomial E).roots.card =
          (Polynomial.X ^ Fintype.card E - Polynomial.X : Polynomial E).natDegree :=
        Polynomial.splits_iff_card_roots.mp X_pow_card_sub_X_splits
      have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard_r
      rw [FiniteField.roots_X_pow_card_sub_X] at hprod
      exact hprod.symm
    rw [hP_eq, W.subspacePolynomial_eq_prod, hprod_W, hX_eq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  · intro hdvd
    rw [finrank_ker_frobeniusTrinomial_eq_iff_card_roots,
      card_roots_eq_of_separable_splits hP_monic.ne_zero
        (X_pow_card_sub_X_separable.of_dvd hdvd)
        (X_pow_card_sub_X_splits.of_dvd (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card) hdvd),
      hP_deg]

/-- A $q$-linearized trinomial of $q$-degree $d \ge 2$ has $F$-kernel dimension $d$ if and only if
$X^{q^d} - b X^q - a X$ is separable and splits completely over $E$. -/
theorem finrank_ker_frobeniusTrinomial_eq_iff_separable_splits [Fintype F] [Fintype E]
    {d : ℕ} (hd : 2 ≤ d) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) d a b)) = d ↔
      (frobeniusTrinomialPoly F d a b).Separable ∧ (frobeniusTrinomialPoly F d a b).Splits := by
  have ⟨hP_monic, hP_deg⟩ := frobeniusTrinomialPoly_monic_and_natDegree F (E := E) hd a b
  constructor
  · intro hdim
    have hdvd := (finrank_ker_frobeniusTrinomial_eq_iff_dvd hd a b).mp hdim
    have hcardE : Fintype.card E = Fintype.card F ^ Module.finrank F E := by
      simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := E)
    rw [← hcardE] at hdvd
    exact ⟨X_pow_card_sub_X_separable.of_dvd hdvd,
      X_pow_card_sub_X_splits.of_dvd (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card) hdvd⟩
  · rintro ⟨hsep, hsplits⟩
    rw [finrank_ker_frobeniusTrinomial_eq_iff_card_roots,
      card_roots_eq_of_separable_splits hP_monic.ne_zero hsep hsplits, hP_deg]

/-- If $n \le d(d - 1)$ and $d \nmid n$ ($d \ge 3$), then no $q$-linearized trinomial
$X^{q^d} - b X^q - a X \in E[X]$ splits into distinct linear factors over $E$ (equivalently,
divides $X^{q^n} - X$ or has $F$-kernel dimension $d$). -/
theorem mcGuireMuller_part_a [Fintype F] [Fintype E] {d : ℕ} (hd : 3 ≤ d)
    (hn : Module.finrank F E ≤ d * (d - 1)) (hdvd : ¬ d ∣ Module.finrank F E) (a b : E) :
    ¬ ((frobeniusTrinomialPoly F d a b).Separable ∧ (frobeniusTrinomialPoly F d a b).Splits) ∧
      ¬ (frobeniusTrinomialPoly F d a b ∣
        Polynomial.X ^ (Fintype.card F ^ Module.finrank F E) - Polynomial.X) ∧
      Module.finrank F (LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) d a b)) < d := by
  have hlt := mainMcG_part_a (isGalGenerator_frobeniusAlgEquiv (F := F) (E := E)) hd hn hdvd a b
  refine ⟨?_, ?_, hlt⟩
  · intro h
    have hdim := (finrank_ker_frobeniusTrinomial_eq_iff_separable_splits (by omega) a b).mpr h
    omega
  · intro h
    have hdim := (finrank_ker_frobeniusTrinomial_eq_iff_dvd (by omega) a b).mpr h
    omega

/-- If $n = i d$ with $1 \le i \le d - 1$ ($d \ge 3$), then $X^{q^d} - b X^q - a X \in E[X]$ has
$q^d$ distinct roots in $E$ if and only if $b = 0$ and
$\prod_{r = 0}^{i - 1} a^{q^{r d}} = 1$. -/
theorem mcGuireMuller_part_b [Fintype F] [Finite E] {d i : ℕ} (hd : 3 ≤ d)
    (hid : i ≤ d - 1) (hn : Module.finrank F E = i * d) (a b : E) :
    Nat.card {x : E // (frobeniusTrinomialPoly F d a b).eval x = 0} = Fintype.card F ^ d ↔
      b = 0 ∧ ∏ r ∈ Finset.range i, a ^ (Fintype.card F ^ (r * d)) = 1 := by
  let _ : Fintype E := Fintype.ofFinite E
  rw [← finrank_ker_frobeniusTrinomial_eq_iff_card_roots]
  have hn_le : Module.finrank F E ≤ d * (d - 1) := by rw [hn]; nlinarith
  have hdvd : d ∣ Module.finrank F E := ⟨i, by rw [hn, mul_comm]⟩
  rw [mainMcG_part_b (isGalGenerator_frobeniusAlgEquiv (F := F) (E := E)) hd hn_le hdvd a b,
    show Module.finrank F E / d = i by rw [hn]; exact Nat.mul_div_cancel i (by omega),
    subNorm_def]
  have hprod : (∏ r ∈ Finset.range i, ((frobeniusAlgEquiv F E) ^ (r * d)) a) =
      ∏ r ∈ Finset.range i, a ^ (Fintype.card F ^ (r * d)) :=
    Finset.prod_congr rfl fun r _ => frobeniusAlgEquiv_pow_apply (r * d) a
  rw [hprod]

/-- If $n = d(d - 1) + 1$ ($d \ge 3$), then the $q$-linearized trinomial
$a x + b x^q - x^{q^d}$ has $F$-kernel dimension $d$ if and only if
$N_{E/F}(a) = (-1)^{d - 1}$, $b = -\left(\prod_{i = 0}^{d - 1} a^{q^{i d}}\right)^q$, and
$d - 1$ is a power of $\mathrm{char}(F)$. -/
theorem mcGuireMuller_part_c [Fintype F] [Fintype E] {d : ℕ} (hd : 3 ≤ d)
    (hn : Module.finrank F E = d * (d - 1) + 1) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) d a b)) = d ↔
      Algebra.norm F a = (-1 : F) ^ (d - 1) ∧
      b = -(∏ i ∈ Finset.range d, a ^ (Fintype.card F ^ (i * d))) ^ Fintype.card F ∧
      ∃ e : ℕ, d - 1 = (ringChar F) ^ e := by
  rw [mainMcG_part_c (isGalGenerator_frobeniusAlgEquiv (F := F) (E := E)) hd hn a b,
    frobeniusAlgEquiv_apply, subNorm_def]
  have hprod : (∏ i ∈ Finset.range d, ((frobeniusAlgEquiv F E) ^ (i * d)) a) =
      ∏ i ∈ Finset.range d, a ^ (Fintype.card F ^ (i * d)) :=
    Finset.prod_congr rfl fun i _ => frobeniusAlgEquiv_pow_apply (i * d) a
  rw [hprod]

end FrobeniusSpecialization

end Papers.arxiv_2012_14861
