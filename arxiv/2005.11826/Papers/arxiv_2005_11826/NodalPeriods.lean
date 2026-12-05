module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Xin Dong, "Boundary asymptotics of
   the relative Bergman kernel metric for curves", arXiv:2005.11826v3,
   https://arxiv.org/abs/2005.11826, DOI: https://doi.org/10.1007/s00526-022-02347-9. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperellipticPeriod.RiemannBilinear
public import Papers.arxiv_2005_11826.AsymptoticEngine
public import Papers.arxiv_2005_11826.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nodal Hyperelliptic Factorization and $A$-Period Asymptotics

This module establishes the exact spiral-square-root factorization and $A$-period matrix
asymptotics for the non-separating nodal hyperelliptic family
$X_\lambda : y^2 = x(x - \lambda)(x - 1) P(x)$ degenerating to its normalization
$Y : y^2 = (x - 1) P(x)$ as $\lambda \to 0$ ($\lambda \neq 0$), corresponding to Lemmas 3.2 and 4.1
of Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*
(`arXiv:2005.11826v3`). The complementary $B$-period asymptotics are proved in
`Papers.arxiv_2005_11826.NodalPeriodsB`.

## Main declarations

- **Branch-cut factorization and limiting constants**: `nodalLeadingConst`,
  `nodalLeadingConst_sq`, `nodalLeadingConst_ne_zero`, `nodalA0Col`, `nodalBColLimit`,
  `nodalB0Row`, `nodalRoots_add_two`, `spiralSeg_nodalRoots_add_two`,
  `spiralSegDeriv_nodalRoots_add_two`, `spiralSqrt_nodalRoots_eq_outer_mul_norm`,
  `notMem_spiralBranchCuts_nodalNormRoots`, `spiralSqrt_nodalNormRoots_eq_inner`.
- **$A$-period asymptotics (Lemmas 3.2 and 4.1)**:
 `isBigO_nodal_periodA_col0_sub`, `isBigO_nodal_periodA_00`, `isBigO_nodal_periodA_10`,
  `isBigO_nodal_periodA_succ_zero_pow`, `isBigO_nodal_periodA_succ_zero`,
  `isBigO_nodal_periodA_zero_succ`, `isBigO_nodal_periodA_succ_succ`.

## Source correspondence

Corresponds to Lemmas 3.2 and 4.1 in `main.tex` (`arXiv:2005.11826v3`).

## Formalization notes

- Lemma 4.1 states $A_{i, 1} = 0$ for $3 \le i \le g$; the exact
  leading term is `((2πi / nodalLeadingConst a) * (centralBinom i / 4^i)) * λ^i + O(λ^{i+1})`,
  proved in `isBigO_nodal_periodA_col0_sub`.
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate Interval Real

noncomputable section

namespace Papers.arxiv_2005_11826

/-! ### 1. Exact spiral-square-root factorization and limiting constants -/

section NodalFactorization

/-- Leading branch constant `C₀ = spiralSqrt 1 (nodalNormRoots a) 0` for the nodal family,
satisfying `C₀ ^ 2 = -outerPoly a 0`. -/
def nodalLeadingConst {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : ℂ :=
  Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) 0

theorem nodalLeadingConst_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    nodalLeadingConst a = Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) 0 := rfl

/-- Limiting entry `A_{0, m+1}` (`c_2` in Lemma 3.2) integrated over `C(0, midRadius r_0 m)`. -/
def nodalA0Col {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (m : Fin (g - 1)) : ℂ :=
  ∮ x in C(0, Hyperelliptic.midRadius (nodalNormRoots a) m),
    (x * Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x)⁻¹

theorem nodalA0Col_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (m : Fin (g - 1)) :
    nodalA0Col a m = ∮ x in C(0, Hyperelliptic.midRadius (nodalNormRoots a) m),
      (x * Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x)⁻¹ := rfl

/-- Exact limiting column entry `lim_{λ → 0} B_{i+1, 0}(λ)` (`i : Fin (g - 1)`), repairing the
constant `-2i / √(P(0))` stated in Lemmas 3.3 and 4.2 of `arXiv:2005.11826v3`. -/
def nodalBColLimit {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (i : Fin (g - 1)) : ℂ :=
  -2 * ∫ t in (0 : ℝ)..1,
    (t : ℂ) ^ i.val / Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) (t : ℂ)

theorem nodalBColLimit_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (i : Fin (g - 1)) :
    nodalBColLimit a i = -2 * ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ i.val / Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) (t : ℂ) := rfl

/-- Limiting entry `B_{0, m+1}` (`d_1` in Lemma 3.3) along the odd spiral segment of `Y`. -/
def nodalB0Row {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (m : Fin (g - 1)) : ℂ :=
  -2 * ∫ t in (0 : ℝ)..1,
    (Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩ t *
      Hyperelliptic.spiralSqrt 1 (nodalNormRoots a)
        (Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩ t))⁻¹ *
    Hyperelliptic.spiralSegDeriv (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩ t

theorem nodalB0Row_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (m : Fin (g - 1)) :
    nodalB0Row a m = -2 * ∫ t in (0 : ℝ)..1,
      (Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩ t *
        Hyperelliptic.spiralSqrt 1 (nodalNormRoots a)
          (Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩ t))⁻¹ *
      Hyperelliptic.spiralSegDeriv (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩ t := rfl

/-- Shifted branch-point equality relating `nodalRoots a lam` and `nodalNormRoots a`. -/
theorem nodalRoots_add_two {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam : ℂ)
    (k : Fin (2 * (g - 1) + 1)) :
    nodalRoots a lam ⟨k.val + 2, by omega⟩ = nodalNormRoots a k := by
  by_cases hk : k.val = 0
  · have h1 : (⟨k.val + 2, by omega⟩ : Fin (2 * g + 1)) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : k = 0 := Fin.ext hk
    rw [h1, h2, nodalRoots_two (by omega : 1 ≤ g), nodalNormRoots_zero]
  · let j : Fin (2 * g - 2) := ⟨k.val - 1, by omega⟩
    have h1 : (⟨k.val + 2, by omega⟩ : Fin (2 * g + 1)) = ⟨j.val + 3, by omega⟩ :=
      Fin.ext (by dsimp [j]; omega)
    have h2 : k = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    calc nodalRoots a lam ⟨k.val + 2, by omega⟩
        = nodalRoots a lam ⟨j.val + 3, by omega⟩ := congrArg (nodalRoots a lam) h1
      _ = a j := nodalRoots_add_three a lam j
      _ = nodalNormRoots a ⟨j.val + 1, by omega⟩ := (nodalNormRoots_succ a j).symm
      _ = nodalNormRoots a k := congrArg (nodalNormRoots a) h2.symm

private lemma spiralArg_nodalRoots_add_two {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (lam : ℂ) (k : Fin (2 * (g - 1) + 1)) :
    Hyperelliptic.spiralArg (nodalRoots a lam) ⟨k.val + 2, by omega⟩ =
      Hyperelliptic.spiralArg (nodalNormRoots a) k := by
  rw [Hyperelliptic.spiralArg_def, Hyperelliptic.spiralArg_def]
  have hne1 : ¬((⟨k.val + 2, by omega⟩ : Fin (2 * g + 1)).val = 0 ∧ nodalRoots a lam 0 = 0) := by
    intro h; have := h.1; dsimp at this; omega
  have hne2 : ¬(k.val = 0 ∧ nodalNormRoots a 0 = 0) := by
    intro h; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [nodalNormRoots_zero] using h.2)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), nodalRoots_add_two hg]

/-- Exact agreement of outer spiral segments between `nodalRoots a lam` and `nodalNormRoots a`. -/
theorem spiralSeg_nodalRoots_add_two {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (lam : ℂ) (k : Fin (2 * (g - 1))) (t : ℝ) :
    Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨k.val + 2, by omega⟩ t =
      Hyperelliptic.spiralSeg (nodalNormRoots a) k t := by
  simp only [Hyperelliptic.spiralSeg_def, Fin.castSucc_mk, Fin.succ_mk]
  have h1 : nodalRoots a lam ⟨k.val + 2, by omega⟩ = nodalNormRoots a k.castSucc :=
    nodalRoots_add_two hg a lam k.castSucc
  have h2 : nodalRoots a lam ⟨k.val + 2 + 1, by omega⟩ = nodalNormRoots a k.succ := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using nodalRoots_add_two hg a lam k.succ
  have h3 : Hyperelliptic.spiralArg (nodalRoots a lam) ⟨k.val + 2, by omega⟩ =
      Hyperelliptic.spiralArg (nodalNormRoots a) k.castSucc :=
    spiralArg_nodalRoots_add_two hg a lam k.castSucc
  have h4 : Hyperelliptic.spiralArg (nodalRoots a lam) ⟨k.val + 2 + 1, by omega⟩ =
      Hyperelliptic.spiralArg (nodalNormRoots a) k.succ := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      spiralArg_nodalRoots_add_two hg a lam k.succ
  rw [h1, h2, h3, h4]

/-- Exact agreement of outer spiral-segment derivatives between `nodalRoots a lam` and
`nodalNormRoots a`. -/
theorem spiralSegDeriv_nodalRoots_add_two {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (lam : ℂ) (k : Fin (2 * (g - 1))) (t : ℝ) :
    Hyperelliptic.spiralSegDeriv (nodalRoots a lam) ⟨k.val + 2, by omega⟩ t =
      Hyperelliptic.spiralSegDeriv (nodalNormRoots a) k t := by
  simp only [Hyperelliptic.spiralSegDeriv_def, Fin.castSucc_mk, Fin.succ_mk]
  have h1 : nodalRoots a lam ⟨k.val + 2, by omega⟩ = nodalNormRoots a k.castSucc :=
    nodalRoots_add_two hg a lam k.castSucc
  have h2 : nodalRoots a lam ⟨k.val + 2 + 1, by omega⟩ = nodalNormRoots a k.succ := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using nodalRoots_add_two hg a lam k.succ
  have h3 : Hyperelliptic.spiralArg (nodalRoots a lam) ⟨k.val + 2, by omega⟩ =
      Hyperelliptic.spiralArg (nodalNormRoots a) k.castSucc :=
    spiralArg_nodalRoots_add_two hg a lam k.castSucc
  have h4 : Hyperelliptic.spiralArg (nodalRoots a lam) ⟨k.val + 2 + 1, by omega⟩ =
      Hyperelliptic.spiralArg (nodalNormRoots a) k.succ := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      spiralArg_nodalRoots_add_two hg a lam k.succ
  rw [h1, h2, h3, h4]

private lemma spiralSqrt_nodalRoots_eq_cut_mul_norm {g : ℕ} (hg : 2 ≤ g)
    (a : Fin (2 * g - 2) → ℂ) (lam x : ℂ) :
    Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) x =
      Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨0, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (nodalRoots a lam) ⟨0, by omega⟩) lam x *
      Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x := by
  rw [Hyperelliptic.spiralSqrt_def, Hyperelliptic.spiralSqrt_def]
  have hlast_r : nodalRoots a lam (Fin.last (2 * g)) =
      nodalNormRoots a (Fin.last (2 * (g - 1))) := by
    have h := nodalRoots_add_two hg a lam (Fin.last (2 * (g - 1)))
    convert h using 2; ext; simp; omega
  have hlast_arg : Hyperelliptic.spiralArg (nodalRoots a lam) (Fin.last (2 * g)) =
      Hyperelliptic.spiralArg (nodalNormRoots a) (Fin.last (2 * (g - 1))) := by
    have h := spiralArg_nodalRoots_add_two hg a lam (Fin.last (2 * (g - 1)))
    convert h using 2; ext; simp; omega
  have hprod_split : (∏ m : Fin g, Hyperelliptic.cutSqrt
        (Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨2 * m.val, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (nodalRoots a lam) ⟨2 * m.val, by omega⟩)
        (nodalRoots a lam ⟨2 * m.val + 1, by omega⟩) x) =
      Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨0, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (nodalRoots a lam) ⟨0, by omega⟩) lam x *
      ∏ j : Fin (g - 1), Hyperelliptic.cutSqrt
        (Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * j.val, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (nodalNormRoots a) ⟨2 * j.val, by omega⟩)
        (nodalNormRoots a ⟨2 * j.val + 1, by omega⟩) x := by
    have huniv : (Finset.univ : Finset (Fin g)) =
        insert ⟨0, by omega⟩ (Finset.univ.filter fun m : Fin g ↦ 1 ≤ m.val) := by
      ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, Fin.ext_iff,
        true_and, true_iff]; omega
    rw [huniv, Finset.prod_insert (by simp)]
    congr 1
    · refine Finset.prod_bij (fun m hm ↦ ⟨m.val - 1, by
          have := (Finset.mem_filter.mp hm).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun u hu v hv h ↦ Fin.ext <| by
          have hu' := (Finset.mem_filter.mp hu).2
          have hv' := (Finset.mem_filter.mp hv).2
          have h0 := congrArg Fin.val h; dsimp at h0; omega)
        (fun j _ ↦ ⟨⟨j.val + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩)
        (fun m hm ↦ by
          have hm' := (Finset.mem_filter.mp hm).2
          let k : Fin (2 * (g - 1)) := ⟨2 * (m.val - 1), by omega⟩
          have hseg : Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨2 * m.val, by omega⟩ =
              Hyperelliptic.spiralSeg (nodalNormRoots a) k := funext fun t ↦ by
            have := spiralSeg_nodalRoots_add_two hg a lam k t
            convert this using 2; ext; dsimp [k]; omega
          have hsegD : Hyperelliptic.spiralSegDeriv (nodalRoots a lam) ⟨2 * m.val, by omega⟩ =
              Hyperelliptic.spiralSegDeriv (nodalNormRoots a) k := funext fun t ↦ by
            have := spiralSegDeriv_nodalRoots_add_two hg a lam k t
            convert this using 2; ext; dsimp [k]; omega
          have hpt : nodalRoots a lam ⟨2 * m.val + 1, by omega⟩ =
              nodalNormRoots a ⟨2 * (m.val - 1) + 1, by omega⟩ := by
            have := nodalRoots_add_two hg a lam ⟨2 * (m.val - 1) + 1, by omega⟩
            convert this using 2; ext; dsimp; omega
          rw [hseg, hsegD, hpt])
  rw [hlast_r, hlast_arg, hprod_split]; ring

/-- Exact factorization of `spiralSqrt 1 (nodalRoots a lam) x` outside the inner branch cut
`‖lam‖ < ‖x‖`:
`spiralSqrt 1 (nodalRoots a lam) x =`
`  x * (1 - lam / x)^(1/2) * spiralSqrt 1 (nodalNormRoots a) x`. -/
theorem spiralSqrt_nodalRoots_eq_outer_mul_norm {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) {lam : ℂ} (hlam0 : 0 < ‖lam‖)
    (hlam1 : ‖lam‖ < 1) {x : ℂ} (hx : ‖lam‖ < ‖x‖) :
    Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) x =
      x * (1 - lam / x) ^ ((1 : ℂ) / 2) * Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x := by
  rw [spiralSqrt_nodalRoots_eq_cut_mul_norm hg]
  have hord := isOrderedModuli_nodalRoots ha hlam0 hlam1
  have hout := Hyperelliptic.cutSqrt_eq_outer hord ⟨0, by omega⟩
    (by simpa [nodalRoots_one (by omega : 1 ≤ g)] using hx)
  have h0 : nodalRoots a lam (⟨0, by omega⟩ : Fin (2 * g)).castSucc = 0 := rfl
  have h1 : nodalRoots a lam (⟨0, by omega⟩ : Fin (2 * g)).succ = lam := rfl
  rw [h0, h1, zero_div, sub_zero, Complex.one_cpow, mul_one] at hout
  rw [hout]

/-- Any point `x` with `‖x‖ < 1` lies off `spiralBranchCuts (nodalNormRoots a)`. -/
theorem notMem_spiralBranchCuts_nodalNormRoots {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) {x : ℂ} (hx : ‖x‖ < 1) :
    x ∉ Hyperelliptic.spiralBranchCuts (nodalNormRoots a) := by
  have hord := isOrderedModuli_nodalNormRoots ha
  rw [Hyperelliptic.spiralBranchCuts_def, Set.mem_union, not_or]
  constructor
  · rw [Set.mem_iUnion, not_exists]
    rintro m ⟨t, ht, rfl⟩
    rw [Hyperelliptic.norm_spiralSeg_eq _ _ ht] at hx
    have h0 : 1 ≤ ‖nodalNormRoots a ⟨2 * m.val, by omega⟩‖ := by
      have := hord.monotone (Fin.zero_le (⟨2 * m.val, by omega⟩ : Fin (2 * (g - 1) + 1)))
      simpa [nodalNormRoots_zero] using this
    have h1 : 1 ≤ ‖nodalNormRoots a ⟨2 * m.val + 1, by omega⟩‖ := by
      have := hord.monotone (Fin.zero_le (⟨2 * m.val + 1, by omega⟩ : Fin (2 * (g - 1) + 1)))
      simpa [nodalNormRoots_zero] using this
    simp only [Fin.castSucc_mk, Fin.succ_mk] at hx
    nlinarith [ht.1, ht.2]
  · rintro ⟨t, ht, rfl⟩
    rw [Hyperelliptic.norm_spiralRay_eq _ ht] at hx
    have hlast : 1 ≤ ‖nodalNormRoots a (Fin.last (2 * (g - 1)))‖ := by
      have := hord.monotone (Fin.zero_le (Fin.last (2 * (g - 1))))
      simpa [nodalNormRoots_zero] using this
    have ht0 : 0 ≤ t := ht
    linarith

/-- Squaring identity for `nodalLeadingConst a`: `(nodalLeadingConst a) ^ 2 = -outerPoly a 0`. -/
theorem nodalLeadingConst_sq {g : ℕ} {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) :
    (nodalLeadingConst a) ^ 2 = -outerPoly a 0 := by
  have h0 : (0 : ℂ) ∉ Hyperelliptic.spiralBranchCuts (nodalNormRoots a) :=
    notMem_spiralBranchCuts_nodalNormRoots ha (by simp)
  rw [nodalLeadingConst_def, Hyperelliptic.spiralSqrt_sq 1 (isOrderedModuli_nodalNormRoots ha) h0]
  have heval := evalPoly_nodalNormRoots a 0
  rw [Hyperelliptic.evalPoly_def] at heval
  rw [heval]; ring

/-- Nonvanishing of `nodalLeadingConst a` for `IsOuterRoots a`. -/
theorem nodalLeadingConst_ne_zero {g : ℕ} {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) :
    nodalLeadingConst a ≠ 0 := by
  intro h0
  have hsq := nodalLeadingConst_sq ha
  rw [h0, zero_pow two_ne_zero] at hsq
  exact outerPoly_zero_ne_zero ha.toCuspOuterRoots (neg_eq_zero.mp hsq.symm)

/-- Inner product expansion of `spiralSqrt 1 (nodalNormRoots a) x` on the unit disk `‖x‖ < 1`:
`spiralSqrt 1 (nodalNormRoots a) x =`
`  nodalLeadingConst a * (1 - x)^(1/2) * ∏ k, (1 - x / a k)^(1/2)`. -/
theorem spiralSqrt_nodalNormRoots_eq_inner {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) {x : ℂ} (hx : ‖x‖ < 1) :
    Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x =
      nodalLeadingConst a * (1 - x) ^ ((1 : ℂ) / 2) *
        ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ ((1 : ℂ) / 2) := by
  have hord := isOrderedModuli_nodalNormRoots ha
  rw [Hyperelliptic.spiralSqrt_def, nodalLeadingConst_def, Hyperelliptic.spiralSqrt_def]
  have hlast_ge : 1 ≤ ‖nodalNormRoots a (Fin.last (2 * (g - 1)))‖ := by
    have := hord.monotone (Fin.zero_le (Fin.last (2 * (g - 1))))
    simpa [nodalNormRoots_zero] using this
  have hlast_ne : nodalNormRoots a (Fin.last (2 * (g - 1))) ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le hlast_ge)
  rw [Hyperelliptic.raySqrt_eq_inner hlast_ne
    (Hyperelliptic.eq_norm_mul_exp_spiralArg (nodalNormRoots a) _) (hx.trans_le hlast_ge)]
  have hcut : ∀ m : Fin (g - 1),
      Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (nodalNormRoots a) ⟨2 * m.val, by omega⟩)
        (nodalNormRoots a ⟨2 * m.val + 1, by omega⟩) x =
      Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (nodalNormRoots a) ⟨2 * m.val, by omega⟩)
        (nodalNormRoots a ⟨2 * m.val + 1, by omega⟩) 0 *
        ((1 - x / nodalNormRoots a ⟨2 * m.val, by omega⟩) ^ ((1 : ℂ) / 2) *
          (1 - x / nodalNormRoots a ⟨2 * m.val + 1, by omega⟩) ^ ((1 : ℂ) / 2)) := fun m ↦ by
    have hge : 1 ≤ ‖nodalNormRoots a ⟨2 * m.val, by omega⟩‖ := by
      have := hord.monotone (Fin.zero_le (⟨2 * m.val, by omega⟩ : Fin (2 * (g - 1) + 1)))
      simpa [nodalNormRoots_zero] using this
    simpa [mul_assoc] using Hyperelliptic.cutSqrt_eq_inner hord ⟨2 * m.val, by omega⟩
      (zero_lt_one.trans_le hge) (hx.trans_le hge)
  simp_rw [hcut]
  rw [Finset.prod_mul_distrib]
  have hprod_all :
      (1 - x / nodalNormRoots a (Fin.last (2 * (g - 1)))) ^ ((1 : ℂ) / 2) *
        ∏ m : Fin (g - 1),
          ((1 - x / nodalNormRoots a ⟨2 * m.val, by omega⟩) ^ ((1 : ℂ) / 2) *
            (1 - x / nodalNormRoots a ⟨2 * m.val + 1, by omega⟩) ^ ((1 : ℂ) / 2)) =
      (1 - x) ^ ((1 : ℂ) / 2) * ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ ((1 : ℂ) / 2) := by
    let F : Fin (2 * (g - 1) + 1) → ℂ := fun k ↦ (1 - x / nodalNormRoots a k) ^ ((1 : ℂ) / 2)
    have hstep : F (Fin.last (2 * (g - 1))) *
        ∏ m : Fin (g - 1), (F ⟨2 * m.val, by omega⟩ * F ⟨2 * m.val + 1, by omega⟩) =
        ∏ k : Fin (2 * (g - 1) + 1), F k := by
      have hsplit : (Finset.univ : Finset (Fin (2 * (g - 1) + 1))) =
          insert (Fin.last (2 * (g - 1)))
            ((Finset.univ.filter fun k : Fin (2 * (g - 1) + 1) ↦
                k.val < 2 * (g - 1) ∧ k.val % 2 = 0) ∪
             (Finset.univ.filter fun k : Fin (2 * (g - 1) + 1) ↦
                k.val < 2 * (g - 1) ∧ k.val % 2 = 1)) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          Fin.ext_iff, Fin.val_last, true_and, true_iff]; omega
      have hdisj : Disjoint
          (Finset.univ.filter fun k : Fin (2 * (g - 1) + 1) ↦
            k.val < 2 * (g - 1) ∧ k.val % 2 = 0)
          (Finset.univ.filter fun k : Fin (2 * (g - 1) + 1) ↦
            k.val < 2 * (g - 1) ∧ k.val % 2 = 1) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
      rw [hsplit, Finset.prod_insert (by simp), Finset.prod_union hdisj, Finset.prod_mul_distrib]
      congr 1; congr 1
      · refine Finset.prod_bij (fun m _ ↦ ⟨2 * m.val, by omega⟩)
          (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun k hk ↦ by
            have := (Finset.mem_filter.mp hk).2
            exact ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ ↦ rfl)
      · refine Finset.prod_bij (fun m _ ↦ ⟨2 * m.val + 1, by omega⟩)
          (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun k hk ↦ by
            have := (Finset.mem_filter.mp hk).2
            exact ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ ↦ rfl)
    have hsplit0 : (∏ k : Fin (2 * (g - 1) + 1), F k) =
        F 0 * ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ ((1 : ℂ) / 2) := by
      have huniv : (Finset.univ : Finset (Fin (2 * (g - 1) + 1))) =
          insert 0 (Finset.univ.filter fun k : Fin (2 * (g - 1) + 1) ↦ 1 ≤ k.val) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, Fin.ext_iff,
          Fin.val_zero, true_and, true_iff]; omega
      rw [huniv, Finset.prod_insert (by simp)]
      congr 1
      refine Finset.prod_bij (fun k hk ↦ ⟨k.val - 1, by
          have := (Finset.mem_filter.mp hk).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun u hu v hv h ↦ Fin.ext <| by
          have hu' := (Finset.mem_filter.mp hu).2
          have hv' := (Finset.mem_filter.mp hv).2
          have h0 := congrArg Fin.val h; dsimp at h0; omega)
        (fun j _ ↦ ⟨⟨j.val + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩)
        (fun k hk ↦ by
          have hk' := (Finset.mem_filter.mp hk).2
          dsimp only [F]
          have hpt : nodalNormRoots a k = a ⟨k.val - 1, by omega⟩ := by
            have := nodalNormRoots_succ a ⟨k.val - 1, by omega⟩
            convert this using 2; ext; dsimp; omega
          rw [hpt])
    calc (1 - x / nodalNormRoots a (Fin.last (2 * (g - 1)))) ^ ((1 : ℂ) / 2) *
          ∏ m : Fin (g - 1),
            ((1 - x / nodalNormRoots a ⟨2 * m.val, by omega⟩) ^ ((1 : ℂ) / 2) *
              (1 - x / nodalNormRoots a ⟨2 * m.val + 1, by omega⟩) ^ ((1 : ℂ) / 2))
        = ∏ k : Fin (2 * (g - 1) + 1), F k := hstep
      _ = F 0 * ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ ((1 : ℂ) / 2) := hsplit0
      _ = (1 - x) ^ ((1 : ℂ) / 2) * ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ ((1 : ℂ) / 2) := by
          simp [F, nodalNormRoots_zero]
  calc (1 : ℂ) ^ ((1 : ℂ) / 2) *
        (Hyperelliptic.raySqrt (nodalNormRoots a (Fin.last (2 * (g - 1))))
            (Hyperelliptic.spiralArg (nodalNormRoots a) (Fin.last (2 * (g - 1)))) 0 *
          (1 - x / nodalNormRoots a (Fin.last (2 * (g - 1)))) ^ ((1 : ℂ) / 2)) *
        ((∏ m : Fin (g - 1),
            Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val, by omega⟩)
              (Hyperelliptic.spiralSegDeriv (nodalNormRoots a) ⟨2 * m.val, by omega⟩)
              (nodalNormRoots a ⟨2 * m.val + 1, by omega⟩) 0) *
          ∏ m : Fin (g - 1),
            ((1 - x / nodalNormRoots a ⟨2 * m.val, by omega⟩) ^ ((1 : ℂ) / 2) *
              (1 - x / nodalNormRoots a ⟨2 * m.val + 1, by omega⟩) ^ ((1 : ℂ) / 2)))
      = ((1 : ℂ) ^ ((1 : ℂ) / 2) *
          Hyperelliptic.raySqrt (nodalNormRoots a (Fin.last (2 * (g - 1))))
            (Hyperelliptic.spiralArg (nodalNormRoots a) (Fin.last (2 * (g - 1)))) 0 *
          ∏ m : Fin (g - 1),
            Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val, by omega⟩)
              (Hyperelliptic.spiralSegDeriv (nodalNormRoots a) ⟨2 * m.val, by omega⟩)
              (nodalNormRoots a ⟨2 * m.val + 1, by omega⟩) 0) *
        ((1 - x / nodalNormRoots a (Fin.last (2 * (g - 1)))) ^ ((1 : ℂ) / 2) *
          ∏ m : Fin (g - 1),
            ((1 - x / nodalNormRoots a ⟨2 * m.val, by omega⟩) ^ ((1 : ℂ) / 2) *
              (1 - x / nodalNormRoots a ⟨2 * m.val + 1, by omega⟩) ^ ((1 : ℂ) / 2))) := by ring
    _ = _ := by rw [hprod_all]; ring

end NodalFactorization

/-! ### 2. Nodal $A$-period asymptotics (Lemmas 3.2 and 4.1) -/

section NodalPeriodA

private lemma cpow_neg_half_eq_inv_cpow_half (z : ℂ) :
    z ^ (-(1 / 2 : ℂ)) = (z ^ ((1 : ℂ) / 2))⁻¹ := by
  rw [Complex.cpow_neg]

private lemma norm_cpow_ofReal_local {ζ : ℂ} (hζ : ζ ≠ 0) (r : ℝ) :
    ‖ζ ^ (r : ℂ)‖ = ‖ζ‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hζ, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hζ), mul_comm]

private lemma centralBinomCoeff_succ (n : ℕ) :
    (2 * (n + 1 : ℂ)) * ((Nat.centralBinom (n + 1) : ℂ) / 4 ^ (n + 1)) =
      (2 * (n : ℂ) + 1) * ((Nat.centralBinom n : ℂ) / 4 ^ n) := by
  have h := congrArg (Nat.cast (R := ℂ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at h
  have h4 : (4 : ℂ) ^ (n + 1) = 4 * (4 : ℂ) ^ n := by rw [pow_succ']
  have h4ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [h4]; field_simp [h4ne]; linear_combination 2 * h

/-- Exact order-`N` binomial Taylor remainder bound for `(1 - w) ^ (-1/2)` on `‖w‖ ≤ 1 / 2`. -/
private lemma norm_cpow_neg_half_sub_taylor_le (N : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 - w) ^ (-(1 / 2 : ℂ)) -
        ∑ n ∈ Finset.range (N + 1), ((Nat.centralBinom n : ℂ) / 4 ^ n) * w ^ n‖ ≤
      ((2 * N + 1 : ℝ) * ((Nat.centralBinom N : ℝ) / 4 ^ N)) * ‖w‖ ^ (N + 1) := by
  let c : ℕ → ℂ := fun n ↦ (Nat.centralBinom n : ℂ) / 4 ^ n
  let S : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range (N + 1), c n * z ^ n
  let S' : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range (N + 1), c n * ((n : ℂ) * z ^ (n - 1))
  let R : ℂ → ℂ := fun z ↦ 1 - (1 - z) ^ ((1 : ℂ) / 2) * S z
  have hode : ∀ z : ℂ, 2 * (1 - z) * S' z - S z = -(2 * (N : ℂ) + 1) * c N * z ^ N := fun z ↦ by
    have hsplit1 : 2 * S' z =
        ∑ m ∈ Finset.range N, (2 * ((m : ℂ) + 1) * c (m + 1)) * z ^ m := by
      dsimp only [S']
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
    have hsplit2 : 2 * z * S' z =
        ∑ m ∈ Finset.range (N + 1), (2 * (m : ℂ) * c m) * z ^ m := by
      dsimp only [S']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rcases m with _ | m
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]; ring
    have h1 : 2 * (1 - z) * S' z - S z = 2 * S' z - (2 * z * S' z + S z) := by ring
    rw [h1, hsplit1, hsplit2]
    have hcombine : (∑ m ∈ Finset.range (N + 1), (2 * (m : ℂ) * c m) * z ^ m) + S z =
        (∑ m ∈ Finset.range N, ((2 * (m : ℂ) + 1) * c m) * z ^ m) +
          ((2 * (N : ℂ) + 1) * c N) * z ^ N := by
      dsimp only [S]
      rw [← Finset.sum_add_distrib, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ by ring
      · ring
    rw [hcombine]
    have hcancel : (∑ m ∈ Finset.range N, (2 * ((m : ℂ) + 1) * c (m + 1)) * z ^ m) =
        ∑ m ∈ Finset.range N, ((2 * (m : ℂ) + 1) * c m) * z ^ m :=
      Finset.sum_congr rfl fun m _ ↦ by
        have hm := centralBinomCoeff_succ m
        dsimp only [c]
        rw [hm]
    rw [hcancel]; ring
  have hR_deriv : ∀ z ∈ closedBall (0 : ℂ) ‖w‖,
      HasDerivWithinAt R
        (((2 * (N : ℂ) + 1) / 2) * c N * z ^ N * (1 - z) ^ (-(1 / 2 : ℂ)))
        (closedBall 0 ‖w‖) z := fun z hz ↦ by
    have hzn : ‖z‖ ≤ ‖w‖ := by simpa [mem_closedBall_zero_iff] using hz
    have hlt1 : ‖z‖ < 1 := by linarith
    have hslit := one_sub_mem_slitPlane_of_norm_lt_one hlt1
    have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hd_sub : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)
    have hd_sqrt : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ ((1 : ℂ) / 2))
        (-((1 : ℂ) / 2) * (1 - z) ^ (-(1 / 2 : ℂ))) z := by
      refine (hd_sub.cpow_const hslit).congr_deriv ?_
      have hexp : ((1 : ℂ) / 2) - 1 = -(1 / 2 : ℂ) := by ring
      rw [hexp]; ring
    have hd_S : HasDerivAt S (S' z) z := by
      simpa [S, S'] using HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range (N + 1)) ↦
        (hasDerivAt_pow n z).const_mul (c n)
    have hmul_pow : (1 - z) ^ ((1 : ℂ) / 2) = (1 - z) * (1 - z) ^ (-(1 / 2 : ℂ)) := by
      calc (1 - z) ^ ((1 : ℂ) / 2) = (1 - z) ^ (1 + (-(1 / 2 : ℂ))) := by congr 1; ring
        _ = (1 - z) ^ (1 : ℂ) * (1 - z) ^ (-(1 / 2 : ℂ)) := Complex.cpow_add _ _ hne
        _ = (1 - z) * (1 - z) ^ (-(1 / 2 : ℂ)) := by rw [Complex.cpow_one]
    refine ((hasDerivAt_const z (1 : ℂ)).fun_sub
      (hd_sqrt.fun_mul hd_S)).hasDerivWithinAt.congr_deriv ?_
    calc 0 - (-((1 : ℂ) / 2) * (1 - z) ^ (-(1 / 2 : ℂ)) * S z +
            (1 - z) ^ ((1 : ℂ) / 2) * S' z)
        = -((1 : ℂ) / 2) * (1 - z) ^ (-(1 / 2 : ℂ)) * (2 * (1 - z) * S' z - S z) := by
          rw [hmul_pow]; ring
      _ = ((2 * (N : ℂ) + 1) / 2) * c N * z ^ N * (1 - z) ^ (-(1 / 2 : ℂ)) := by
          rw [hode z]; ring
  set K : ℝ := (2 * N + 1 : ℝ) * ((Nat.centralBinom N : ℝ) / 4 ^ N)
  have hK_nn : 0 ≤ K := by positivity
  have hR_bound : ∀ z ∈ closedBall (0 : ℂ) ‖w‖,
      ‖((2 * (N : ℂ) + 1) / 2) * c N * z ^ N * (1 - z) ^ (-(1 / 2 : ℂ))‖ ≤
        (K / 2 * Real.sqrt 2) * ‖w‖ ^ N := fun z hz ↦ by
    have hzn : ‖z‖ ≤ ‖w‖ := by simpa [mem_closedBall_zero_iff] using hz
    have h1z : (1 / 2 : ℝ) ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at this; linarith
    have h1z_ne : 1 - z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hcpow_norm : ‖(1 - z) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 := by
      have hcast : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_cpow_ofReal_local h1z_ne]
      calc ‖1 - z‖ ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h1z (by norm_num)
        _ = Real.sqrt 2 := by
            rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv,
              Real.sqrt_eq_rpow, one_div]
    have hc_norm : ‖c N‖ = (Nat.centralBinom N : ℝ) / 4 ^ N := by
      dsimp only [c]; rw [norm_div, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
    have h2N : ‖(2 * (N : ℂ) + 1) / 2‖ = (2 * N + 1 : ℝ) / 2 := by
      rw [show (2 * (N : ℂ) + 1) / 2 = (((2 * N + 1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, norm_mul, h2N, hc_norm, norm_pow]
    have hzn_pow : ‖z‖ ^ N ≤ ‖w‖ ^ N := pow_le_pow_left₀ (norm_nonneg z) hzn N
    calc ((2 * N + 1 : ℝ) / 2) * ((Nat.centralBinom N : ℝ) / 4 ^ N) * ‖z‖ ^ N *
            ‖(1 - z) ^ (-(1 / 2 : ℂ))‖
        ≤ ((2 * N + 1 : ℝ) / 2) * ((Nat.centralBinom N : ℝ) / 4 ^ N) * ‖w‖ ^ N * Real.sqrt 2 := by
          gcongr
      _ = (K / 2 * Real.sqrt 2) * ‖w‖ ^ N := by dsimp only [K]; ring
  have hmvt := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    hR_deriv hR_bound (mem_closedBall_self (norm_nonneg w)) (mem_closedBall_zero_iff.mpr le_rfl)
  have hR0 : R 0 = 0 := by
    simp only [R, S, c, sub_zero, Complex.one_cpow, one_mul, Finset.sum_range_succ']
    simp [Nat.centralBinom_zero]
  rw [hR0, sub_zero, sub_zero] at hmvt
  have h1w : (1 / 2 : ℝ) ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at this; linarith
  have h1w_ne : 1 - w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsqrt_ge : (Real.sqrt 2)⁻¹ ≤ ‖(1 - w) ^ ((1 : ℂ) / 2)‖ := by
    have hcast : ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_cpow_ofReal_local h1w_ne]
    calc (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [one_div, Real.inv_rpow two_pos.le, Real.sqrt_eq_rpow, one_div]
      _ ≤ ‖1 - w‖ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h1w (by norm_num)
  have hsqrt_ne : (1 - w) ^ ((1 : ℂ) / 2) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr two_pos)) hsqrt_ge)
  have hdiv : (1 - w) ^ (-(1 / 2 : ℂ)) - S w = R w / (1 - w) ^ ((1 : ℂ) / 2) := by
    rw [cpow_neg_half_eq_inv_cpow_half, eq_div_iff hsqrt_ne]
    dsimp only [R]; field_simp [hsqrt_ne]
  rw [show ∑ n ∈ Finset.range (N + 1), ((Nat.centralBinom n : ℂ) / 4 ^ n) * w ^ n = S w from rfl,
    hdiv, norm_div]
  calc ‖R w‖ / ‖(1 - w) ^ ((1 : ℂ) / 2)‖
      ≤ ((K / 2 * Real.sqrt 2) * ‖w‖ ^ N * ‖w‖) / (Real.sqrt 2)⁻¹ :=
        div_le_div₀ (by positivity) hmvt (inv_pos.mpr (Real.sqrt_pos.mpr two_pos)) hsqrt_ge
    _ = K * ((Real.sqrt 2 * Real.sqrt 2) / 2) * (‖w‖ ^ N * ‖w‖) := by rw [div_inv_eq_mul]; ring
    _ = K * ‖w‖ ^ (N + 1) := by rw [Real.mul_self_sqrt two_pos.le, pow_succ]; ring

private lemma inv_spiralSqrt_nodalNormRoots_diffContOnCl {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    DiffContOnCl ℂ (fun x : ℂ ↦ (Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x)⁻¹)
      (Metric.ball (0 : ℂ) R) := by
  have hord := isOrderedModuli_nodalNormRoots ha
  refine DifferentiableOn.diffContOnCl fun x hx ↦ ?_
  rw [closure_ball (0 : ℂ) hR0.ne', mem_closedBall_zero_iff] at hx
  have hnot := notMem_spiralBranchCuts_nodalNormRoots ha (hx.trans_lt hR1)
  exact ((Hyperelliptic.differentiableAt_spiralSqrt 1 (nodalNormRoots a) hnot).inv
    (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hord hnot)).differentiableWithinAt

private lemma circleIntegral_pow_mul_inv_spiralSqrt_nodalNormRoots {g : ℕ}
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) (k : ℕ) :
    (∮ x in C(0, (1 / 2 : ℝ)),
      x ^ k * (Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x)⁻¹) = 0 := by
  have hord := isOrderedModuli_nodalNormRoots ha
  have hd : DiffContOnCl ℂ
      (fun x : ℂ ↦ x ^ k * (Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x)⁻¹)
      (Metric.ball (0 : ℂ) (1 / 2 : ℝ)) :=
    DifferentiableOn.diffContOnCl fun x hx ↦ by
      rw [closure_ball (0 : ℂ) (by norm_num), mem_closedBall_zero_iff] at hx
      have hnot := notMem_spiralBranchCuts_nodalNormRoots ha (by linarith)
      exact ((differentiableAt_id.pow k).mul
        ((Hyperelliptic.differentiableAt_spiralSqrt 1 (nodalNormRoots a) hnot).inv
          (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hord hnot))).differentiableWithinAt
  exact hd.circleIntegral_eq_zero (by norm_num)

private lemma circleIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ}
    {R : ℝ} (h : ∀ k ∈ s, CircleIntegrable (f k) c R) :
    CircleIntegrable (fun x ↦ ∑ k ∈ s, f k x) c R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegrable_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma circleIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ}
    {R : ℝ} (h : ∀ k ∈ s, CircleIntegrable (f k) c R) :
    (∮ x in C(c, R), ∑ k ∈ s, f k x) = ∑ k ∈ s, ∮ x in C(c, R), f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [circleIntegral.integral_add (h a (Finset.mem_insert_self a s))
      (circleIntegrable_finset_sum s fun k hk ↦ h k (Finset.mem_insert_of_mem hk)),
      ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk)]

private lemma circleIntegral_inv_mul_inv_spiralSqrt_nodalNormRoots {g : ℕ}
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) :
    (∮ x in C(0, (1 / 2 : ℝ)), x⁻¹ * (Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x)⁻¹) =
      2 * Real.pi * Complex.I / nodalLeadingConst a := by
  have hd := inv_spiralSqrt_nodalNormRoots_diffContOnCl ha
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcif := hd.circleIntegral_sub_inv_smul (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  simp only [sub_zero, smul_eq_mul] at hcif
  rw [hcif, nodalLeadingConst_def, div_eq_mul_inv]

/-- **Unified column-0 $A$-period asymptotic (Lemmas 3.2 and 4.1)**: for every `i : Fin g`,
`periodA 1 (nodalRoots a lam) i 0` equals
`((2πi / nodalLeadingConst a) * (centralBinom i / 4^i)) * λ^i + O(‖λ‖^(i + 1))`
as `λ → 0` (`λ ≠ 0`). This sharpens Lemma 4.1, showing that for
`i ≥ 2` the leading `λ^i` coefficient is nonzero rather than `0`. -/
theorem isBigO_nodal_periodA_col0_sub {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) (i : Fin g) :
    (fun lam : ℂ ↦ Hyperelliptic.periodA 1 (nodalRoots a lam) i ⟨0, by omega⟩ -
        ((2 * Real.pi * Complex.I / nodalLeadingConst a) *
          ((Nat.centralBinom i.val : ℂ) / 4 ^ i.val)) * lam ^ i.val) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ ‖lam‖ ^ (i.val + 1) := by
  let ψ : ℂ → ℂ := fun x ↦ (Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x)⁻¹
  have hψ_cont : ContinuousOn ψ (sphere (0 : ℂ) (1 / 2 : ℝ)) :=
    (inv_spiralSqrt_nodalNormRoots_diffContOnCl ha (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)).continuousOn.mono (by
        rw [closure_ball (0 : ℂ) (by norm_num)]
        exact Metric.sphere_subset_closedBall)
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) (1 / 2 : ℝ)).image_of_continuousOn hψ_cont
    |>.isBounded.subset_closedBall 0
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hψ_le : ∀ x ∈ sphere (0 : ℂ) (1 / 2 : ℝ), ‖ψ x‖ ≤ M := fun x hx ↦
    (by simpa [mem_closedBall_zero_iff] using hM₀ ⟨x, hx, rfl⟩ : ‖ψ x‖ ≤ M₀).trans (le_max_left _ _)
  set c : ℕ → ℂ := fun n ↦ (Nat.centralBinom n : ℂ) / 4 ^ n
  set K : ℝ := (2 * i.val + 1 : ℝ) * ((Nat.centralBinom i.val : ℝ) / 4 ^ i.val)
  set C : ℝ := 2 * Real.pi * (1 / 2 : ℝ) * (M * (1 / 2 : ℝ) ^ i.val * K * 2 ^ (i.val + 2))
  refine Asymptotics.IsBigO.of_bound C ?_
  have hev : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), 0 < ‖lam‖ ∧ ‖lam‖ ≤ 1 / 4 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4))] with
      lam hne hball
    exact ⟨norm_pos_iff.mpr hne, by simpa [mem_closedBall_zero_iff] using hball⟩
  filter_upwards [hev] with lam ⟨hlam0, hlam4⟩
  have hlam1 : ‖lam‖ < 1 := by linarith
  have hord := isOrderedModuli_nodalRoots ha hlam0 hlam1
  have hcirc := Hyperelliptic.periodA_eq_circleIntegral one_ne_zero hord i ⟨0, by omega⟩
    (R := 1 / 2) (by simp [nodalRoots_one (by omega : 1 ≤ g)]; linarith)
    (by simp [nodalRoots_two (by omega : 1 ≤ g)]; norm_num)
  let poly : ℂ → ℂ := fun x ↦ ∑ n ∈ Finset.range (i.val + 1), c n * (lam / x) ^ n
  let rem : ℂ → ℂ := fun x ↦
    x ^ i.val * x⁻¹ * ((1 - lam / x) ^ (-(1 / 2 : ℂ)) - poly x) * ψ x
  have hsplit_pt : ∀ x ∈ sphere (0 : ℂ) (1 / 2 : ℝ),
      x ^ i.val / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) x =
        (∑ n ∈ Finset.range (i.val + 1), (c n * lam ^ n) * (x ^ i.val * (x ^ (n + 1))⁻¹ * ψ x)) +
          rem x := fun x hx ↦ by
    have hxnorm : ‖x‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hx
    have hxne : x ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [spiralSqrt_nodalRoots_eq_outer_mul_norm hg ha hlam0 hlam1 (by linarith)]
    have hinv_half : ((1 - lam / x) ^ ((1 : ℂ) / 2))⁻¹ = (1 - lam / x) ^ (-(1 / 2 : ℂ)) :=
      (cpow_neg_half_eq_inv_cpow_half _).symm
    have hsum_eq : x ^ i.val * x⁻¹ * poly x * ψ x =
        ∑ n ∈ Finset.range (i.val + 1), (c n * lam ^ n) * (x ^ i.val * (x ^ (n + 1))⁻¹ * ψ x) := by
      dsimp only [poly]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [div_pow, div_eq_mul_inv, pow_succ, mul_inv]; ring
    dsimp only [rem, ψ]
    rw [← hsum_eq, div_eq_mul_inv, mul_inv, mul_inv, hinv_half]; ring
  have hsphere_ne : ∀ x ∈ sphere (0 : ℂ) (1 / 2 : ℝ), x ≠ 0 := fun x hx ↦
    norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num)
  have hint_term : ∀ n ∈ Finset.range (i.val + 1),
      CircleIntegrable (fun x : ℂ ↦ (c n * lam ^ n) * (x ^ i.val * (x ^ (n + 1))⁻¹ * ψ x))
        0 (1 / 2) := fun n _ ↦ by
    have hcont : ContinuousOn (fun x : ℂ ↦ (c n * lam ^ n) * (x ^ i.val * (x ^ (n + 1))⁻¹ * ψ x))
        (sphere (0 : ℂ) (1 / 2 : ℝ)) :=
      continuousOn_const.mul (((continuousOn_id.pow i.val).mul
        ((continuousOn_id.pow (n + 1)).inv₀ fun x hx ↦ pow_ne_zero _ (hsphere_ne x hx))).mul
        hψ_cont)
    exact hcont.circleIntegrable (by norm_num)
  have hint_rem : CircleIntegrable rem 0 (1 / 2) := by
    have hcont : ContinuousOn rem (sphere (0 : ℂ) (1 / 2 : ℝ)) := by
      refine (((continuousOn_id.pow i.val).mul
          (continuousOn_id.inv₀ fun x hx ↦ hsphere_ne x hx)).mul ?_).mul hψ_cont
      refine (ContinuousOn.cpow_const ?_ fun x hx ↦ ?_).sub ?_
      · exact continuousOn_const.sub
          (continuousOn_const.div continuousOn_id fun x hx ↦ hsphere_ne x hx)
      · refine one_sub_mem_slitPlane_of_norm_lt_one ?_
        rw [norm_div, mem_sphere_zero_iff_norm.mp hx]; linarith
      · exact continuousOn_finsetSum _ fun n _ ↦ continuousOn_const.mul
          ((continuousOn_const.div continuousOn_id fun x hx ↦ hsphere_ne x hx).pow n)
    exact hcont.circleIntegrable (by norm_num)
  have hsum_int :
      (∮ x in C(0, (1 / 2 : ℝ)),
          ∑ n ∈ Finset.range (i.val + 1), (c n * lam ^ n) * (x ^ i.val * (x ^ (n + 1))⁻¹ * ψ x)) =
        ((2 * Real.pi * Complex.I / nodalLeadingConst a) * c i.val) * lam ^ i.val := by
    rw [circleIntegral_finset_sum _ hint_term, Finset.sum_range_succ]
    have hzero : ∀ n ∈ Finset.range i.val,
        (∮ x in C(0, (1 / 2 : ℝ)), (c n * lam ^ n) * (x ^ i.val * (x ^ (n + 1))⁻¹ * ψ x)) = 0 := by
      intro n hn
      have hni : n + 1 ≤ i.val := Finset.mem_range.mp hn
      rw [circleIntegral.integral_const_mul]
      have hcongr : (∮ x in C(0, (1 / 2 : ℝ)), x ^ i.val * (x ^ (n + 1))⁻¹ * ψ x) =
          ∮ x in C(0, (1 / 2 : ℝ)), x ^ (i.val - (n + 1)) * ψ x := by
        refine circleIntegral.integral_congr (by norm_num) fun x hx ↦ ?_
        have hxne := hsphere_ne x hx
        rw [show i.val = (i.val - (n + 1)) + (n + 1) by omega, pow_add]
        field_simp [hxne]; rw [Nat.add_sub_cancel]; ring
      rw [hcongr, circleIntegral_pow_mul_inv_spiralSqrt_nodalNormRoots ha, mul_zero]
    rw [Finset.sum_eq_zero hzero, zero_add, circleIntegral.integral_const_mul]
    have hlast : (∮ x in C(0, (1 / 2 : ℝ)), x ^ i.val * (x ^ (i.val + 1))⁻¹ * ψ x) =
        ∮ x in C(0, (1 / 2 : ℝ)), x⁻¹ * ψ x := by
      refine circleIntegral.integral_congr (by norm_num) fun x hx ↦ ?_
      have hxne := hsphere_ne x hx
      rw [pow_succ, mul_inv]; field_simp [hxne]
    rw [hlast, circleIntegral_inv_mul_inv_spiralSqrt_nodalNormRoots ha]; ring
  have hA_sub : Hyperelliptic.periodA 1 (nodalRoots a lam) i ⟨0, by omega⟩ -
      ((2 * Real.pi * Complex.I / nodalLeadingConst a) * c i.val) * lam ^ i.val =
      ∮ x in C(0, (1 / 2 : ℝ)), rem x := by
    rw [hcirc, circleIntegral.integral_congr (by norm_num) hsplit_pt,
      circleIntegral.integral_add (circleIntegrable_finset_sum _ hint_term) hint_rem,
      hsum_int, add_sub_cancel_left]
  rw [hA_sub, Real.norm_of_nonneg (pow_nonneg (norm_nonneg lam) _)]
  have hrem_bd : ∀ x ∈ sphere (0 : ℂ) (1 / 2 : ℝ),
      ‖rem x‖ ≤
        (M * (1 / 2 : ℝ) ^ i.val * K * 2 ^ (i.val + 2)) * ‖lam‖ ^ (i.val + 1) := fun x hx ↦ by
    have hxnorm : ‖x‖ = 1 / 2 := mem_sphere_zero_iff_norm.mp hx
    have hlamx : ‖lam / x‖ = 2 * ‖lam‖ := by rw [norm_div, hxnorm]; ring
    have hw_le : ‖lam / x‖ ≤ 1 / 2 := by rw [hlamx]; linarith
    have htay := norm_cpow_neg_half_sub_taylor_le i.val hw_le
    rw [hlamx, mul_pow] at htay
    dsimp only [rem]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, hxnorm,
      show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]
    have hψx := hψ_le x hx
    calc (1 / 2 : ℝ) ^ i.val * 2 * ‖(1 - lam / x) ^ (-(1 / 2 : ℂ)) - poly x‖ * ‖ψ x‖
        ≤ (1 / 2 : ℝ) ^ i.val * 2 * (K * (2 ^ (i.val + 1) * ‖lam‖ ^ (i.val + 1))) * M := by
          gcongr
      _ = (M * (1 / 2 : ℝ) ^ i.val * K * 2 ^ (i.val + 2)) * ‖lam‖ ^ (i.val + 1) := by
          rw [pow_succ]; ring
  calc ‖∮ x in C(0, (1 / 2 : ℝ)), rem x‖
      ≤ 2 * Real.pi * (1 / 2 : ℝ) *
          ((M * (1 / 2 : ℝ) ^ i.val * K * 2 ^ (i.val + 2)) * ‖lam‖ ^ (i.val + 1)) :=
        circleIntegral.norm_integral_le_of_norm_le_const (by norm_num) hrem_bd
    _ = C * ‖lam‖ ^ (i.val + 1) := by dsimp only [C]; ring

/-- Entry `(0, 0)` of `periodA`: `A_{0, 0}(λ) = 2πi / nodalLeadingConst a + O(λ)`. -/
theorem isBigO_nodal_periodA_00 {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) :
    (fun lam : ℂ ↦ Hyperelliptic.periodA 1 (nodalRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ -
        2 * Real.pi * Complex.I / nodalLeadingConst a) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  simpa [Nat.centralBinom_zero] using isBigO_nodal_periodA_col0_sub hg ha ⟨0, by omega⟩

/-- Entry `(1, 0)` of `periodA` (Lemma 3.2):
`A_{1, 0}(λ) = (πi / nodalLeadingConst a) * λ + O(λ^2)`. -/
theorem isBigO_nodal_periodA_10 {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) :
    (fun lam : ℂ ↦ Hyperelliptic.periodA 1 (nodalRoots a lam) ⟨1, by omega⟩ ⟨0, by omega⟩ -
        (Real.pi * Complex.I / nodalLeadingConst a) * lam) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ ‖lam‖ ^ 2 := by
  have h := isBigO_nodal_periodA_col0_sub hg ha ⟨1, by omega⟩
  refine h.congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hcb : (Nat.centralBinom 1 : ℂ) = 2 := by norm_num [Nat.centralBinom]
  rw [hcb]; ring

/-- Trailing column-0 entries of `periodA`: `A_{i+1, 0}(λ) = O(‖λ‖ ^ (i + 1))`. -/
theorem isBigO_nodal_periodA_succ_zero_pow {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) (i : Fin (g - 1)) :
    (fun lam : ℂ ↦ Hyperelliptic.periodA 1 (nodalRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (i.val + 1) := by
  set c_lead : ℂ := (2 * Real.pi * Complex.I / nodalLeadingConst a) *
    ((Nat.centralBinom (i.val + 1) : ℂ) / 4 ^ (i.val + 1))
  have h1 : (fun lam : ℂ ↦
      Hyperelliptic.periodA 1 (nodalRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ -
        c_lead * lam ^ (i.val + 1)) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (i.val + 1) := by
    have hbase := isBigO_nodal_periodA_col0_sub hg ha ⟨i.val + 1, by omega⟩
    have hpow : (fun lam : ℂ ↦ ‖lam‖ ^ (i.val + 1 + 1)) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖ ^ (i.val + 1) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with
        lam hlam
      have hle : ‖lam‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hlam
      rw [one_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hle
    exact hbase.trans hpow
  have h2 : (fun lam : ℂ ↦ c_lead * lam ^ (i.val + 1)) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ ‖lam‖ ^ (i.val + 1) :=
    Asymptotics.IsBigO.of_bound ‖c_lead‖ (Eventually.of_forall fun lam ↦ by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)])
  exact (h1.add h2).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

/-- Trailing column-0 entries of `periodA`: `A_{i+1, 0}(λ) = O(‖λ‖)` for every `i : Fin (g - 1)`. -/
theorem isBigO_nodal_periodA_succ_zero {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) (i : Fin (g - 1)) :
    (fun lam : ℂ ↦ Hyperelliptic.periodA 1 (nodalRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  refine (isBigO_nodal_periodA_succ_zero_pow hg ha i).trans ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with lam hlam
  have hle : ‖lam‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hlam
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (norm_nonneg _)]
  exact pow_le_of_le_one (norm_nonneg lam) hle (Nat.succ_ne_zero i.val)

private lemma nodal_periodA_outer_col_bound {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) (m : Fin (g - 1)) (i : Fin g) :
    (fun lam : ℂ ↦ Hyperelliptic.periodA 1 (nodalRoots a lam) i ⟨m.val + 1, by omega⟩ -
        ∮ x in C(0, Hyperelliptic.midRadius (nodalNormRoots a) m),
          x ^ i.val / (x * Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x)) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ ‖lam‖ := by
  have hord0 := isOrderedModuli_nodalNormRoots ha
  set R : ℝ := Hyperelliptic.midRadius (nodalNormRoots a) m
  have hR_mem := Hyperelliptic.midRadius_mem_Ioo hord0 m
  have hR_gt1 : 1 < R := by
    have h1 : 1 < ‖nodalNormRoots a ⟨2 * m.val + 1, by omega⟩‖ := by
      have := hord0 (show (0 : Fin (2 * (g - 1) + 1)) < ⟨2 * m.val + 1, by omega⟩ from
        Nat.succ_pos _)
      simpa [nodalNormRoots_zero] using this
    exact h1.trans hR_mem.1
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  let base : ℂ → ℂ := fun x ↦ x ^ i.val / (x * Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x)
  have hbase_cont : ContinuousOn base (sphere (0 : ℂ) R) := by
    refine (continuousOn_id.pow i.val).div ?_ fun x hx ↦ ?_
    · refine continuousOn_id.mul fun x hx ↦ ?_
      have hnot := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hord0 m
        (by rwa [mem_sphere_zero_iff_norm.mp hx])
      exact (Hyperelliptic.differentiableAt_spiralSqrt 1 (nodalNormRoots a)
        hnot).continuousAt.continuousWithinAt
    · have hxnorm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
      have hnot := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hord0 m
        (by rwa [hxnorm])
      exact mul_ne_zero (norm_pos_iff.mp (by linarith))
        (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hord0 hnot)
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) R).image_of_continuousOn hbase_cont
    |>.isBounded.subset_closedBall 0
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hbase_le : ∀ x ∈ sphere (0 : ℂ) R, ‖base x‖ ≤ M := fun x hx ↦
    (by simpa [mem_closedBall_zero_iff] using hM₀ ⟨x, hx, rfl⟩ : ‖base x‖ ≤ M₀).trans
      (le_max_left _ _)
  refine Asymptotics.IsBigO.of_bound (4 * Real.pi * M) ?_
  have hev : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), 0 < ‖lam‖ ∧ ‖lam‖ ≤ 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with
      lam hne hball
    exact ⟨norm_pos_iff.mpr hne, by simpa [mem_closedBall_zero_iff] using hball⟩
  filter_upwards [hev] with lam ⟨hlam0, hlam2⟩
  have hlam1 : ‖lam‖ < 1 := by linarith
  have hord := isOrderedModuli_nodalRoots ha hlam0 hlam1
  have hlo : ‖nodalRoots a lam ⟨2 * (m.val + 1) + 1, by omega⟩‖ < R := by
    have hpt := nodalRoots_add_two hg a lam ⟨2 * m.val + 1, by omega⟩
    have hpt' : nodalRoots a lam ⟨2 * (m.val + 1) + 1, by omega⟩ =
        nodalNormRoots a ⟨2 * m.val + 1, by omega⟩ := by
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpt
    rw [hpt']; exact hR_mem.1
  have hhi : R < ‖nodalRoots a lam ⟨2 * (m.val + 1) + 2, by omega⟩‖ := by
    have hpt := nodalRoots_add_two hg a lam ⟨2 * m.val + 2, by omega⟩
    have hpt' : nodalRoots a lam ⟨2 * (m.val + 1) + 2, by omega⟩ =
        nodalNormRoots a ⟨2 * m.val + 2, by omega⟩ := by
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpt
    rw [hpt']; exact hR_mem.2
  have hcirc := Hyperelliptic.periodA_eq_circleIntegral one_ne_zero hord i ⟨m.val + 1, by omega⟩
    hlo hhi
  have hint1 :
      CircleIntegrable
        (fun x ↦ x ^ i.val / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) x) 0 R := by
    refine ContinuousOn.circleIntegrable hR_pos.le <| (continuousOn_id.pow i.val).div ?_ ?_
    · intro x hx
      have hnot := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hord ⟨m.val + 1, by omega⟩
        (by rw [mem_sphere_zero_iff_norm.mp hx]; exact ⟨hlo, hhi⟩)
      exact (Hyperelliptic.differentiableAt_spiralSqrt 1 (nodalRoots a lam)
        hnot).continuousAt.continuousWithinAt
    · intro x hx
      have hnot := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hord ⟨m.val + 1, by omega⟩
        (by rw [mem_sphere_zero_iff_norm.mp hx]; exact ⟨hlo, hhi⟩)
      exact Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hord hnot
  have hint2 : CircleIntegrable base 0 R := hbase_cont.circleIntegrable hR_pos.le
  rw [hcirc, ← circleIntegral.integral_sub hint1 hint2, Real.norm_of_nonneg (norm_nonneg lam)]
  have hbd : ∀ x ∈ sphere (0 : ℂ) R,
      ‖x ^ i.val / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) x - base x‖ ≤
        M * (2 * ‖lam‖ / R) := fun x hx ↦ by
    have hxnorm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
    have hxgt : ‖lam‖ < ‖x‖ := by linarith
    have hw_le : ‖lam / x‖ ≤ 1 / 2 := by
      rw [norm_div, hxnorm]
      exact (div_le_self (norm_nonneg lam) hR_gt1.le).trans hlam2
    have heq : x ^ i.val / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) x - base x =
        base x * ((1 - lam / x) ^ (-(1 / 2 : ℂ)) - 1) := by
      rw [spiralSqrt_nodalRoots_eq_outer_mul_norm hg ha hlam0 hlam1 hxgt]
      dsimp only [base]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv,
        cpow_neg_half_eq_inv_cpow_half]
      ring
    rw [heq, norm_mul]
    have htay := norm_cpow_neg_half_sub_one_le hw_le
    rw [norm_div, hxnorm] at htay
    calc ‖base x‖ * ‖(1 - lam / x) ^ (-(1 / 2 : ℂ)) - 1‖
        ≤ M * (2 * (‖lam‖ / R)) := mul_le_mul (hbase_le x hx) htay (norm_nonneg _) hM_nn
      _ = M * (2 * ‖lam‖ / R) := by ring
  calc ‖∮ x in C(0, R), (x ^ i.val / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) x - base x)‖
      ≤ 2 * Real.pi * R * (M * (2 * ‖lam‖ / R)) :=
        circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le hbd
    _ = (4 * Real.pi * M) * ‖lam‖ := by field_simp [hR_pos.ne']; ring

/-- Row `0`, outer columns of `periodA`: `A_{0, m+1}(λ) = nodalA0Col a m + O(‖λ‖)`. -/
theorem isBigO_nodal_periodA_zero_succ {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) (m : Fin (g - 1)) :
    (fun lam : ℂ ↦ Hyperelliptic.periodA 1 (nodalRoots a lam) ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩ -
        nodalA0Col a m) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  simpa [nodalA0Col_def, one_div] using nodal_periodA_outer_col_bound hg ha m ⟨0, by omega⟩

/-- Lower-right block of `periodA` (Lemmas 3.2 and 4.1):
`A_{i+1, m+1}(λ) = periodA 1 (nodalNormRoots a) i m + O(‖λ‖)`. -/
theorem isBigO_nodal_periodA_succ_succ {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) (i m : Fin (g - 1)) :
    (fun lam : ℂ ↦
        Hyperelliptic.periodA 1 (nodalRoots a lam) ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
          Hyperelliptic.periodA 1 (nodalNormRoots a) i m) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  have h := nodal_periodA_outer_col_bound hg ha m ⟨i.val + 1, by omega⟩
  have hord0 := isOrderedModuli_nodalNormRoots ha
  have hR_pos : 0 < Hyperelliptic.midRadius (nodalNormRoots a) m :=
    (norm_nonneg _).trans_lt (Hyperelliptic.midRadius_mem_Ioo hord0 m).1
  have hcongr : (∮ x in C(0, Hyperelliptic.midRadius (nodalNormRoots a) m),
        x ^ (i.val + 1) / (x * Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x)) =
      Hyperelliptic.periodA 1 (nodalNormRoots a) i m := by
    rw [Hyperelliptic.periodA_apply]
    refine circleIntegral.integral_congr hR_pos.le fun x hx ↦ ?_
    have hxne : x ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hx]; exact hR_pos)
    rw [pow_succ]; field_simp [hxne]
  simpa [hcongr] using h

end NodalPeriodA

end Papers.arxiv_2005_11826

end
