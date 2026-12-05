module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.TraceMethodEncode
public import Papers.lipics_stacs_2020_50.OperatorTheory

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gelfand Spectral-Radius Growth Bound and Fresh Base-Walk Counting

Section F.4 base-walk growth bounds from Sidhanth Mohanty, Ryan O'Donnell, and Pedro Paredes,
*The SDP Value for Random Two-Eigenvalue CSPs* (LIPIcs STACS 2020, 50:1–50:17,
DOI: `10.4230/LIPIcs.STACS.2020.50`):

## Main definitions

- `deltaCount`: total number `δ_s = ∑ d₁ d₂, (|B₁|^s) d₁ d₂` of length-`s` base nomadic walks.
- `IsBaseNBWalk`: predicate for valid alternating nonbacktracking base-coordinate walks.

## Main results

- `nomadicMatrix_pow_eq_zero_of_absBase_pow_eq_zero` and
  `matrixSpectralRadius_eq_zero_of_pow_eq_zero`: nilpotent base reduction.
- `exists_const_deltaCount_le`: Gelfand bound `δ_s ≤ C₀ * ρ̂ ^ s` for any `ρ̂ > ρ(|B₁|)`.
- `one_le_matrixSpectralRadius_of_absBase_pow_ne_zero`: `1 ≤ ρ(|B₁|)` when `|B₁|` is non-nilpotent.
- `card_baseNBWalk_le`: uniform fresh-block base-walk continuation bound.
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators Matrix ComplexInnerProductSpace
open Matrix SimpleGraph Filter Topology

/-! ### Gelfand spectral-radius growth bound and fresh base-walk counting -/

/-- Total number of length-`s` base nomadic walks `δ_s = ∑ d₁ d₂, (|B₁|^s) d₁ d₂`. -/
noncomputable def deltaCount {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (s : ℕ) : ℝ :=
  ∑ d₁ : InstanceDart (n := 1) A, ∑ d₂ : InstanceDart (n := 1) A,
    ((absBaseNomadicMatrix A) ^ s) d₁ d₂

/-- Base-walk expansion of `((absBaseNomadicMatrix A) ^ s) d₀ d_s`. -/
theorem absBaseNomadicMatrix_pow_eq_card {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (s : ℕ) (d₀ ds : InstanceDart (n := 1) A) :
    ((absBaseNomadicMatrix A) ^ s) d₀ ds =
      ((Finset.univ.filter fun w : Fin (s + 1) → InstanceDart (n := 1) A ↦
        w 0 = d₀ ∧ w ⟨s, Nat.lt_succ_self s⟩ = ds ∧
        ∀ t : Fin s, (w t.castSucc).tgt = (w t.succ).src ∧
          (w t.castSucc).grp ≠ (w t.succ).grp).card : ℝ) := by
  classical
  induction s generalizing ds with
  | zero =>
      rw [pow_zero, Matrix.one_apply]
      let huniq : (Fin 1 → InstanceDart (n := 1) A) ≃ InstanceDart (n := 1) A :=
        { toFun := fun w ↦ w 0, invFun := fun d _ ↦ d,
          left_inv := fun w ↦ funext fun i ↦ by fin_cases i; rfl, right_inv := fun _ ↦ rfl }
      by_cases h : d₀ = ds
      · subst h
        simp only [↓reduceIte]
        have hsing : (Finset.univ.filter fun w : Fin 1 → InstanceDart (n := 1) A ↦
            w 0 = d₀ ∧ w ⟨0, Nat.lt_succ_self 0⟩ = d₀ ∧
            ∀ t : Fin 0, (w t.castSucc).tgt = (w t.succ).src ∧
              (w t.castSucc).grp ≠ (w t.succ).grp) = {huniq.symm d₀} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hw; funext i; fin_cases i; exact hw.1
          · rintro rfl; exact ⟨rfl, rfl, fun t ↦ Fin.elim0 t⟩
        rw [hsing]; simp
      · simp only [h, ↓reduceIte]
        have hemp : (Finset.univ.filter fun w : Fin 1 → InstanceDart (n := 1) A ↦
            w 0 = d₀ ∧ w ⟨0, Nat.lt_succ_self 0⟩ = ds ∧
            ∀ t : Fin 0, (w t.castSucc).tgt = (w t.succ).src ∧
              (w t.castSucc).grp ≠ (w t.succ).grp) = ∅ := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro hw; exact h (hw.1.symm.trans hw.2.1)
        rw [hemp]; simp
  | succ s ih =>
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih, absBaseNomadicMatrix_apply]
      have hcard_eq :
          (Finset.univ.filter fun w : Fin (s + 2) → InstanceDart (n := 1) A ↦
            w 0 = d₀ ∧ w ⟨s + 1, Nat.lt_succ_self _⟩ = ds ∧
            ∀ t : Fin (s + 1), (w t.castSucc).tgt = (w t.succ).src ∧
              (w t.castSucc).grp ≠ (w t.succ).grp).card =
          ∑ d : InstanceDart (n := 1) A,
            (Finset.univ.filter fun w : Fin (s + 1) → InstanceDart (n := 1) A ↦
              w 0 = d₀ ∧ w ⟨s, Nat.lt_succ_self s⟩ = d ∧
              ∀ t : Fin s, (w t.castSucc).tgt = (w t.succ).src ∧
                (w t.castSucc).grp ≠ (w t.succ).grp).card *
            if d.tgt = ds.src ∧ d.grp ≠ ds.grp then 1 else 0 := by
        let S := Finset.univ.filter fun w : Fin (s + 2) → InstanceDart (n := 1) A ↦
          w 0 = d₀ ∧ w ⟨s + 1, Nat.lt_succ_self _⟩ = ds ∧
          ∀ t : Fin (s + 1), (w t.castSucc).tgt = (w t.succ).src ∧
            (w t.castSucc).grp ≠ (w t.succ).grp
        have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := S) (t := Finset.univ)
          (g := fun w ↦ w ⟨s, by omega⟩)
        simp only [Finset.mem_univ, Finset.filter_true] at hfib
        rw [← hfib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        by_cases hadj : d.tgt = ds.src ∧ d.grp ≠ ds.grp
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), mul_one]
          refine Finset.card_bij (fun w _ i ↦ w i.castSucc) ?_ ?_ ?_
          · intro w hw
            obtain ⟨hwS, hwd⟩ := Finset.mem_filter.mp hw
            have hw' := (Finset.mem_filter.mp hwS).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1, hwd, fun t ↦ hw'.2.2 t.castSucc⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2.2.1
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2.2.1
            funext i
            by_cases hi : i.1 < s + 1
            · exact congr_fun heq ⟨i.1, hi⟩
            · have hiLt := i.isLt
              have hi_eq : i = ⟨s + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
              rw [hi_eq, h1, h2]
          · intro w hw
            have hw' := (Finset.mem_filter.mp hw).2
            let w' : Fin (s + 2) → InstanceDart (n := 1) A := fun i ↦
              if h : i.1 < s + 1 then w ⟨i.1, h⟩ else ds
            refine ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ?_, by simp [w'], fun t ↦ ?_⟩, by simp [w', hw'.2.1]⟩,
              funext fun i ↦ by simp only [w', Fin.val_castSucc, i.isLt, ↓reduceDIte]⟩
            · have h0 : (0 : ℕ) < s + 1 := Nat.succ_pos s
              simp only [w', Fin.val_zero, h0, ↓reduceDIte]
              exact hw'.1
            · by_cases ht : t.1 < s
              · have h1 : t.castSucc.1 < s + 1 := by simp; omega
                have h2 : t.succ.1 < s + 1 := by simp; omega
                simp only [w', h1, h2, ↓reduceDIte]
                exact hw'.2.2 ⟨t.1, ht⟩
              · have hteq : t.1 = s := by have := t.isLt; omega
                have h1 : t.castSucc.1 < s + 1 := by simp; omega
                have h2 : ¬ t.succ.1 < s + 1 := by simp; omega
                simp only [w', h1, h2, ↓reduceDIte]
                have hcast : (⟨t.castSucc.1, h1⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ :=
                  Fin.ext (by simp [hteq])
                rw [hcast, hw'.2.1]
                exact hadj
        · simp only [hadj, ↓reduceIte, mul_zero]
          refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_)
          obtain ⟨hwS, hwd⟩ := Finset.mem_filter.mp hw
          have hw' := (Finset.mem_filter.mp hwS).2
          have hlast := hw'.2.2 (Fin.last s)
          have hc : (Fin.last s).castSucc = ⟨s, by omega⟩ := Fin.ext (by simp)
          have hs : (Fin.last s).succ = ⟨s + 1, Nat.lt_succ_self _⟩ := Fin.ext (by simp)
          rw [hc, hs, hwd, hw'.2.1] at hlast
          exact hadj hlast
      rw [hcard_eq]
      push_cast
      refine Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> simp

/-- If `|B₁|^m = 0`, then `(nomadicMatrix A H ξ)^m = 0` for every lift `H` and signing `ξ`. -/
theorem nomadicMatrix_pow_eq_zero_of_absBase_pow_eq_zero {r c n : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {m : ℕ}
    (h0 : (absBaseNomadicMatrix A) ^ m = 0)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    (nomadicMatrix A H ξ) ^ m = 0 := by
  let proj : InstanceDart (n := n) A → InstanceDart (n := 1) A := fun d ↦
    ⟨d.grp, 0, d.src, d.tgt, d.nonzero⟩
  have hle : ∀ s (d₁ d₂ : InstanceDart (n := n) A),
      |((nomadicMatrix A H ξ) ^ s) d₁ d₂| ≤
        (∏ _ : Fin s, (1 + ∑ i : Fin r, ∑ j : Fin r, ∑ g : Fin c, |A g i j|)) *
          ((absBaseNomadicMatrix A) ^ s) (proj d₁) (proj d₂) := by
    let Mmax : ℝ := 1 + ∑ i : Fin r, ∑ j : Fin r, ∑ g : Fin c, |A g i j|
    have hM_nn : 0 ≤ Mmax := by
      dsimp [Mmax]; positivity
    have hwt_le : ∀ d : InstanceDart (n := n) A, |d.weight ξ| ≤ Mmax := fun d ↦ by
      rw [InstanceDart.weight_eq, signedAtomWeight_eq, abs_mul, abs_mul]
      have hs1 : |((ξ (d.grp, d.copy) d.src : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (ξ (d.grp, d.copy) d.src) with h | h <;> simp [h]
      have hs2 : |((ξ (d.grp, d.copy) d.tgt : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (ξ (d.grp, d.copy) d.tgt) with h | h <;> simp [h]
      rw [hs1, hs2, one_mul, one_mul]
      have hterm : |A d.grp d.src d.tgt| ≤ ∑ i : Fin r, ∑ j : Fin r, ∑ g : Fin c, |A g i j| := by
        calc |A d.grp d.src d.tgt|
            ≤ ∑ g : Fin c, |A g d.src d.tgt| :=
              Finset.single_le_sum (f := fun g : Fin c ↦ |A g d.src d.tgt|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ d.grp)
          _ ≤ ∑ j : Fin r, ∑ g : Fin c, |A g d.src j| :=
              Finset.single_le_sum (f := fun j : Fin r ↦ ∑ g : Fin c, |A g d.src j|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ d.tgt)
          _ ≤ ∑ i : Fin r, ∑ j : Fin r, ∑ g : Fin c, |A g i j| :=
              Finset.single_le_sum
                (f := fun i : Fin r ↦ ∑ j : Fin r, ∑ g : Fin c, |A g i j|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ d.src)
      dsimp [Mmax]; linarith
    intro s
    induction s with
    | zero =>
        intro d₁ d₂
        simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Matrix.one_apply]
        split_ifs with h1 h2
        · norm_num
        · exfalso; exact h2 (congr_arg proj h1)
        · norm_num
        · norm_num
    | succ s ih =>
        intro d₁ d₂
        rw [pow_succ, Matrix.mul_apply]
        have htri : |∑ d, ((nomadicMatrix A H ξ) ^ s) d₁ d * nomadicMatrix A H ξ d d₂| ≤
            ∑ d, |((nomadicMatrix A H ξ) ^ s) d₁ d| * |nomadicMatrix A H ξ d d₂| := by
          calc _ ≤ ∑ d, |((nomadicMatrix A H ξ) ^ s) d₁ d * nomadicMatrix A H ξ d d₂| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = _ := Finset.sum_congr rfl fun d _ ↦ abs_mul _ _
        refine htri.trans ?_
        -- Notice: for each `d`, if `nomadicMatrix A H ξ d d₂ ≠ 0` then `d.tgtVertex H =
        -- d₂.srcVertex H`,
        -- which uniquely determines `d.copy = H d₂.src d.grp ((H d₂.src d₂.grp).symm d₂.copy)` once
        -- `proj d` is fixed! So the sum over `d` collapses to at most ONE `d` per `proj d`!
        have hstep_le : ∀ d : InstanceDart (n := n) A,
            |((nomadicMatrix A H ξ) ^ s) d₁ d| * |nomadicMatrix A H ξ d d₂| ≤
              if d.tgtVertex H = d₂.srcVertex H ∧ d.grp ≠ d₂.grp then
                (Mmax ^ s * Mmax) * (((absBaseNomadicMatrix A) ^ s) (proj d₁) (proj d) *
                  absBaseNomadicMatrix A (proj d) (proj d₂))
              else 0 := by
          intro d
          rw [nomadicMatrix_apply]
          split_ifs with hcond
          · have hbase : (proj d).tgt = (proj d₂).src ∧ (proj d).grp ≠ (proj d₂).grp :=
              ⟨by have := congr_arg Prod.fst hcond.1; simpa [InstanceDart.tgtVertex_eq,
                InstanceDart.srcVertex_eq, proj] using this, hcond.2⟩
            have habs1 : absBaseNomadicMatrix A (proj d) (proj d₂) = 1 := by
              rw [absBaseNomadicMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hbase h]
            rw [habs1, mul_one]
            have h1 := ih d₁ d
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
            have h2 := hwt_le d₂
            have hnn := absBaseNomadicMatrix_pow_nonneg A s (proj d₁) (proj d)
            nlinarith [abs_nonneg (((nomadicMatrix A H ξ) ^ s) d₁ d), abs_nonneg (d₂.weight ξ)]
          · simp
        refine (Finset.sum_le_sum fun d _ ↦ hstep_le d).trans ?_
        -- Group the sum over `d` by `proj d : InstanceDart (n := 1) A`; each fiber has at most 1
        -- `d` satisfying `d.tgtVertex H = d₂.srcVertex H`!
        rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ,
          Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_le_sum fun d0 _ ↦ ?_
        have huniq_copy : ∀ d'₁ d'₂ : InstanceDart (n := n) A,
            proj d'₁ = d0 → proj d'₂ = d0 →
            d'₁.tgtVertex H = d₂.srcVertex H → d'₂.tgtVertex H = d₂.srcVertex H → d'₁ = d'₂ := by
          intro d'₁ d'₂ hp1 hp2 ht1 ht2
          have hg1 : d'₁.grp = d0.grp := congr_arg InstanceDart.grp hp1
          have hg2 : d'₂.grp = d0.grp := congr_arg InstanceDart.grp hp2
          have hs1 : d'₁.src = d0.src := congr_arg InstanceDart.src hp1
          have hs2 : d'₂.src = d0.src := congr_arg InstanceDart.src hp2
          have htg1 : d'₁.tgt = d0.tgt := congr_arg InstanceDart.tgt hp1
          have htg2 : d'₂.tgt = d0.tgt := congr_arg InstanceDart.tgt hp2
          have hc_eq : d'₁.copy = d'₂.copy := by
            have h12 : d'₁.tgtVertex H = d'₂.tgtVertex H := ht1.trans ht2.symm
            have hsnd := congr_arg Prod.snd h12
            simp only [InstanceDart.tgtVertex_eq, htg1, htg2, hg1, hg2] at hsnd
            exact (H d0.tgt d0.grp).symm.injective hsnd
          exact InstanceDart.ext (hg1.trans hg2.symm) hc_eq (hs1.trans hs2.symm)
            (htg1.trans htg2.symm)
        by_cases hex : ∃ d ∈ Finset.univ.filter (fun d ↦ proj d = d0),
            d.tgtVertex H = d₂.srcVertex H ∧ d.grp ≠ d₂.grp
        · obtain ⟨d, hd_mem, hd_cond⟩ := hex
          have hpd : proj d = d0 := (Finset.mem_filter.mp hd_mem).2
          rw [Finset.sum_eq_single d]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd_cond h), hpd]
          · intro d' hd' hne
            have hpd' : proj d' = d0 := (Finset.mem_filter.mp hd').2
            refine ite_eq_right_iff.mpr fun hcond' ↦ ?_
            exact absurd (huniq_copy d' d hpd' hpd hcond'.1 hd_cond.1) hne
          · intro h; exact absurd hd_mem h
        · push Not at hex
          have hz : (∑ d ∈ Finset.univ.filter (fun d ↦ proj d = d0),
              if d.tgtVertex H = d₂.srcVertex H ∧ d.grp ≠ d₂.grp then
                Mmax ^ s * Mmax * (((absBaseNomadicMatrix A) ^ s) (proj d₁) (proj d) *
                  absBaseNomadicMatrix A (proj d) (proj d₂))
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun d hd ↦ ?_
            exact ite_eq_right_iff.mpr fun hc ↦ False.elim (hc.2 (hex d hd hc.1))
          rw [hz]
          have hnn1 := absBaseNomadicMatrix_pow_nonneg A s (proj d₁) d0
          have hnn2 : 0 ≤ absBaseNomadicMatrix A d0 (proj d₂) := by
            rw [absBaseNomadicMatrix_apply]; split_ifs <;> norm_num
          positivity
  ext d₁ d₂
  have h := hle m d₁ d₂
  rw [h0] at h
  simp only [Matrix.zero_apply, mul_zero] at h
  exact abs_nonpos_iff.mp h

/-- If `M^m = 0`, then `matrixSpectralRadius M = 0`. -/
theorem matrixSpectralRadius_eq_zero_of_pow_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} {m : ℕ} (hm : M ^ m = 0) :
    matrixSpectralRadius M = 0 := by
  apply le_antisymm _ (matrixSpectralRadius_nonneg M)
  refine matrixSpectralRadius_le_of_forall le_rfl fun μ v hv heig ↦ ?_
  have hmap_one : (1 : Matrix α α ℝ).map Complex.ofReal = 1 := by
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hmap_mul : ∀ X Y : Matrix α α ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := fun X Y ↦ by
    ext i j; simp [Matrix.mul_apply]
  have hpow : ∀ s : ℕ, (M ^ s).map Complex.ofReal *ᵥ v = (μ ^ s) • v := by
    intro s
    induction s with
    | zero => rw [pow_zero, hmap_one, pow_zero, Matrix.one_mulVec, one_smul]
    | succ s ih =>
        rw [pow_succ', hmap_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig,
          smul_smul, ← pow_succ]
  have h0 := hpow m
  rw [hm] at h0
  have hzero_map : (0 : Matrix α α ℝ).map Complex.ofReal = 0 := by ext i j; simp
  rw [hzero_map, Matrix.zero_mulVec] at h0
  have hμm : μ ^ m = 0 := by
    by_contra hne
    apply hv
    have := congr_arg ((μ ^ m)⁻¹ • ·) h0.symm
    simpa [smul_smul, inv_mul_cancel₀ hne] using this
  simp [eq_zero_of_pow_eq_zero hμm]

/-- Continuous linear map on `EuclideanSpace ℂ α` induced by a finite real matrix `M`. -/
private noncomputable def realMatrixCLM {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.equiv α ℂ).symm.toLinearMap.comp
      ((Matrix.toLin' (M.map Complex.ofReal)).comp (EuclideanSpace.equiv α ℂ).toLinearMap))

private theorem realMatrixCLM_pow_apply {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (s : ℕ) (x : EuclideanSpace ℂ α) :
    ((realMatrixCLM M ^ s) x).ofLp = (M ^ s).map Complex.ofReal *ᵥ x.ofLp := by
  have hmap_one : (1 : Matrix α α ℝ).map Complex.ofReal = 1 := by
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hmap_mul : ∀ X Y : Matrix α α ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := fun X Y ↦ by
    ext i j; simp [Matrix.mul_apply]
  induction s with
  | zero =>
      rw [pow_zero, pow_zero, hmap_one, Matrix.one_mulVec]; rfl
  | succ s ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        hmap_mul, ← Matrix.mulVec_mulVec, ← ih]
      rfl

private theorem spectralRadius_realMatrixCLM_le {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) :
    spectralRadius ℂ (realMatrixCLM M) ≤ ENNReal.ofReal (matrixSpectralRadius M) := by
  unfold spectralRadius
  refine iSup₂_le fun μ hμ ↦ ?_
  rw [quasispectrum_eq_spectrum_union_zero] at hμ
  rcases hμ with hμ_spec | hμ0
  · let L : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α :=
      (algebraMap ℂ (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) μ - realMatrixCLM M).toLinearMap
    have hnot_inj : ¬ Function.Injective L := by
      intro hinj
      have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
      let e : EuclideanSpace ℂ α ≃ₗ[ℂ] EuclideanSpace ℂ α := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
      let invCLM : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α :=
        LinearMap.toContinuousLinearMap e.symm.toLinearMap
      have hmul1 : (algebraMap ℂ _ μ - realMatrixCLM M) * invCLM = 1 := by
        ext x : 1; exact e.apply_symm_apply x
      have hmul2 : invCLM * (algebraMap ℂ _ μ - realMatrixCLM M) = 1 := by
        ext x : 1; exact e.symm_apply_apply x
      have hisu : IsUnit (algebraMap ℂ _ μ - realMatrixCLM M) :=
        ⟨⟨algebraMap ℂ _ μ - realMatrixCLM M, invCLM, hmul1, hmul2⟩, rfl⟩
      exact hμ_spec hisu
    have hker : ∃ x : EuclideanSpace ℂ α, x ≠ 0 ∧ L x = 0 := by
      by_contra h
      push Not at h
      apply hnot_inj
      intro x y hxy
      have hdiff : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      by_contra hne
      exact h (x - y) (sub_ne_zero.mpr hne) hdiff
    obtain ⟨x, hx_ne, hLx⟩ := hker
    have hx_lp_ne : x.ofLp ≠ 0 := fun h ↦ hx_ne (by ext i; exact congr_fun h i)
    have heig : M.map Complex.ofReal *ᵥ x.ofLp = μ • x.ofLp := by
      have h1 := congr_arg (fun y : EuclideanSpace ℂ α ↦ y.ofLp) hLx
      have h2 : (L x).ofLp = μ • x.ofLp - M.map Complex.ofReal *ᵥ x.ofLp := rfl
      rw [h2] at h1
      exact (sub_eq_zero.mp h1).symm
    have hle := norm_le_matrixSpectralRadius_of_eigenvector hx_lp_ne heig
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle
  · rw [Set.mem_singleton_iff.mp hμ0]
    simp

/-- **Gelfand growth bound for `|B₁|`**: For any
`ρ̂ > matrixSpectralRadius (absBaseNomadicMatrix A)`,
there exists `C₀ ≥ 1` such that `deltaCount A s ≤ C₀ * ρ̂ ^ s` for all `s : ℕ`. -/
theorem exists_const_deltaCount_le {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    {ρhat : ℝ} (hρ : matrixSpectralRadius (absBaseNomadicMatrix A) < ρhat) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ s : ℕ, deltaCount A s ≤ C₀ * ρhat ^ s := by
  have hρ_pos : 0 < ρhat := lt_of_le_of_lt (matrixSpectralRadius_nonneg _) hρ
  let T := realMatrixCLM (absBaseNomadicMatrix A)
  have hspec_lt : spectralRadius ℂ T < ENNReal.ofReal ρhat :=
    lt_of_le_of_lt (spectralRadius_realMatrixCLM_le _)
      ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hρ)
  have htend := tendsto_norm_pow_rpow_spectralRadius T
  have hev : ∀ᶠ s : ℕ in atTop, ENNReal.ofReal (‖T ^ s‖ ^ (1 / (s : ℝ))) < ENNReal.ofReal ρhat :=
    htend.eventually (gt_mem_nhds hspec_lt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  have hnorm_le : ∀ s : ℕ, max s₀ 1 ≤ s → ‖T ^ s‖ ≤ ρhat ^ s := by
    intro s hs
    have hs1 : 1 ≤ s := le_trans (le_max_right _ _) hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    have hlt := (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mp (hs₀ s (le_trans (le_max_left _ _) hs))
    calc ‖T ^ s‖ = (‖T ^ s‖ ^ (1 / (s : ℝ))) ^ (s : ℝ) := by
          rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hs_pos.ne', Real.rpow_one]
      _ ≤ ρhat ^ (s : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt.le hs_pos.le
      _ = ρhat ^ s := Real.rpow_natCast _ _
  -- Inner-product bound: `deltaCount A s ≤ |Darts| * ‖T ^ s‖`.
  let ones : EuclideanSpace ℂ (InstanceDart (n := 1) A) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  have hones_norm : ‖ones‖ ^ 2 = (Fintype.card (InstanceDart (n := 1) A) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [ones]
  have hdelta_le_opNorm : ∀ s : ℕ,
      deltaCount A s ≤ (Fintype.card (InstanceDart (n := 1) A) : ℝ) * ‖T ^ s‖ := by
    intro s
    have hinner : inner ℂ ones ((T ^ s) ones) = (deltaCount A s : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      dsimp only [T]
      simp only [dotProduct, Pi.star_apply, realMatrixCLM_pow_apply, Matrix.mulVec,
        Matrix.map_apply, ones, star_one, mul_one, deltaCount, Complex.ofReal_sum]
    have hre : deltaCount A s ≤ ‖inner ℂ ones ((T ^ s) ones)‖ := by
      rw [hinner, Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    calc deltaCount A s ≤ ‖inner ℂ ones ((T ^ s) ones)‖ := hre
      _ ≤ ‖ones‖ * ‖(T ^ s) ones‖ := norm_inner_le_norm _ _
      _ ≤ ‖ones‖ * (‖T ^ s‖ * ‖ones‖) :=
          mul_le_mul_of_nonneg_left ((T ^ s).le_opNorm ones) (norm_nonneg _)
      _ = ‖ones‖ ^ 2 * ‖T ^ s‖ := by ring
      _ = (Fintype.card (InstanceDart (n := 1) A) : ℝ) * ‖T ^ s‖ := by rw [hones_norm]
  let M₀ : ℕ := max s₀ 1
  let finMax : ℝ := (Finset.range M₀).sup' (Finset.nonempty_range_iff.mpr (by omega))
    fun s ↦ deltaCount A s / ρhat ^ s
  let C₀ : ℝ := max 1 (max (Fintype.card (InstanceDart (n := 1) A) : ℝ) finMax)
  refine ⟨C₀, le_max_left _ _, fun s ↦ ?_⟩
  by_cases hlt : s < M₀
  · have hle : deltaCount A s / ρhat ^ s ≤ finMax :=
      Finset.le_sup' (fun t ↦ deltaCount A t / ρhat ^ t) (Finset.mem_range.mpr hlt)
    have hC : finMax ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
    exact (div_le_iff₀ (pow_pos hρ_pos s)).mp (hle.trans hC)
  · have hge : M₀ ≤ s := not_lt.mp hlt
    have hC : (Fintype.card (InstanceDart (n := 1) A) : ℝ) ≤ C₀ :=
      (le_max_left _ _).trans (le_max_right _ _)
    calc deltaCount A s ≤ (Fintype.card (InstanceDart (n := 1) A) : ℝ) * ‖T ^ s‖ :=
          hdelta_le_opNorm s
      _ ≤ C₀ * ρhat ^ s := mul_le_mul hC (hnorm_le s hge) (norm_nonneg _)
          (le_trans zero_le_one (le_max_left _ _))

/-- If `|B₁|^|Darts| ≠ 0`, then `|B₁|` contains a directed cycle and hence
`1 ≤ matrixSpectralRadius (absBaseNomadicMatrix A)`. -/
theorem one_le_matrixSpectralRadius_of_absBase_pow_ne_zero {r c : ℕ}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (hne : (absBaseNomadicMatrix A) ^ (Fintype.card (InstanceDart (n := 1) A)) ≠ 0) :
    1 ≤ matrixSpectralRadius (absBaseNomadicMatrix A) := by
  let D := Fintype.card (InstanceDart (n := 1) A)
  have hex_entry : ∃ d₀ d₁ : InstanceDart (n := 1) A,
      ((absBaseNomadicMatrix A) ^ D) d₀ d₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext fun i j ↦ h i j)
  obtain ⟨d₀, d₁, hd_ne⟩ := hex_entry
  rw [absBaseNomadicMatrix_pow_eq_card] at hd_ne
  have hcard_pos : 0 < (Finset.univ.filter fun w : Fin (D + 1) → InstanceDart (n := 1) A ↦
      w 0 = d₀ ∧ w ⟨D, Nat.lt_succ_self D⟩ = d₁ ∧
      ∀ t : Fin D, (w t.castSucc).tgt = (w t.succ).src ∧
        (w t.castSucc).grp ≠ (w t.succ).grp).card := by
    by_contra h0; push Not at h0
    have heq0 : (Finset.univ.filter _).card = 0 := Nat.eq_zero_of_le_zero h0
    exact hd_ne (by simp [heq0])
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_pos
  have hw_step := (Finset.mem_filter.mp hw).2.2.2
  -- Pigeonhole on `w : Fin (D + 1) → InstanceDart (n := 1) A` yields `i < j` with `w i = w j`!
  have hnot_inj : ¬ Function.Injective w := fun hinj ↦ by
    have := Fintype.card_le_of_injective w hinj
    simp only [Fintype.card_fin] at this
    omega
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨i₁, i₂, heqw, hnei⟩ := hnot_inj
  have hex_cyc : ∃ (p : ℕ), 1 ≤ p ∧ ∃ u : InstanceDart (n := 1) A,
      1 ≤ ((absBaseNomadicMatrix A) ^ p) u u := by
    wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂
    · exact this i₂ i₁ heqw.symm hnei.symm
        (lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hnei (Fin.ext h.symm))
    let p := i₂.1 - i₁.1
    refine ⟨p, by omega, w i₁, ?_⟩
    rw [absBaseNomadicMatrix_pow_eq_card]
    have hmem : (fun t : Fin (p + 1) ↦ w ⟨i₁.1 + t.1, by have := i₂.isLt; omega⟩) ∈
        Finset.univ.filter fun g : Fin (p + 1) → InstanceDart (n := 1) A ↦
          g 0 = w i₁ ∧ g ⟨p, Nat.lt_succ_self p⟩ = w i₁ ∧
          ∀ t : Fin p, (g t.castSucc).tgt = (g t.succ).src ∧
            (g t.castSucc).grp ≠ (g t.succ).grp := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_, fun t ↦ ?_⟩
      · dsimp only
        have heq2 : (⟨i₁.1 + p, by have := i₂.isLt; omega⟩ : Fin (D + 1)) = i₂ :=
          Fin.ext (by dsimp [p]; omega)
        rw [heq2, heqw]
      · exact hw_step ⟨i₁.1 + t.1, by have := i₂.isLt; omega⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  obtain ⟨p, hp1, u, hu_ge1⟩ := hex_cyc
  have hpow_ge1 : ∀ m : ℕ, 1 ≤ ((absBaseNomadicMatrix A) ^ (m * p)) u u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.succ_mul, pow_add, Matrix.mul_apply]
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ ((absBaseNomadicMatrix A) ^ (m * p)) u u * ((absBaseNomadicMatrix A) ^ p) u u :=
              mul_le_mul ih hu_ge1 zero_le_one (by linarith)
          _ ≤ ∑ d, ((absBaseNomadicMatrix A) ^ (m * p)) u d * ((absBaseNomadicMatrix A) ^ p) d u :=
              Finset.single_le_sum (fun d _ ↦ mul_nonneg (absBaseNomadicMatrix_pow_nonneg A _ u d)
                (absBaseNomadicMatrix_pow_nonneg A _ d u)) (Finset.mem_univ u)
  -- Suppose `ρ(|B₁|) < 1`; pick `ρ̂ ∈ (ρ(|B₁|), 1)` and contradict `1 ≤ deltaCount A (m*p) ≤ C₀ *
  -- ρ̂^(m*p)`!
  by_contra hlt1
  push Not at hlt1
  let ρhat := (matrixSpectralRadius (absBaseNomadicMatrix A) + 1) / 2
  have hρ_gt : matrixSpectralRadius (absBaseNomadicMatrix A) < ρhat := by dsimp [ρhat]; linarith
  have hρ_lt1 : ρhat < 1 := by dsimp [ρhat]; linarith
  have hρ_pos : 0 < ρhat := lt_of_le_of_lt (matrixSpectralRadius_nonneg _) hρ_gt
  obtain ⟨C₀, hC₀1, hbound⟩ := exists_const_deltaCount_le A hρ_gt
  have htend0 : Tendsto (fun m : ℕ ↦ C₀ * ρhat ^ (m * p)) atTop (𝓝 0) := by
    have hpowp : ρhat ^ p < 1 := pow_lt_one₀ hρ_pos.le hρ_lt1 (by omega)
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hρ_pos.le p) hpowp
    have hmul : Tendsto (fun m : ℕ ↦ C₀ * (ρhat ^ p) ^ m) atTop (𝓝 (C₀ * 0)) := h0.const_mul C₀
    simp only [mul_zero] at hmul
    refine hmul.congr fun m ↦ ?_
    rw [← pow_mul, mul_comm p m]
  have hev := htend0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨m, hm⟩ := hev
  have h1 : (1 : ℝ) ≤ deltaCount A (m * p) := by
    calc (1 : ℝ) ≤ ((absBaseNomadicMatrix A) ^ (m * p)) u u := hpow_ge1 m
      _ ≤ ∑ d₂, ((absBaseNomadicMatrix A) ^ (m * p)) u d₂ :=
          Finset.single_le_sum (fun d₂ _ ↦ absBaseNomadicMatrix_pow_nonneg A _ u d₂)
            (Finset.mem_univ u)
      _ ≤ deltaCount A (m * p) :=
          Finset.single_le_sum (fun d₁ _ ↦ Finset.sum_nonneg fun d₂ _ ↦
            absBaseNomadicMatrix_pow_nonneg A _ d₁ d₂) (Finset.mem_univ u)
  have h2 := hbound (m * p)
  have h3 := hm m le_rfl
  linarith

/-- Predicate for a valid alternating nonbacktracking base-coordinate walk of length `q` starting
at `b₀ : Fin r ⊕ Fin c` in the base atom graph `A`. -/
def IsBaseNBWalk {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (q : ℕ)
    (b₀ : Fin r ⊕ Fin c) (w : Fin (q + 1) → Fin r ⊕ Fin c) : Prop :=
  w 0 = b₀ ∧
  (∀ t : Fin q, (w t.castSucc).isLeft ≠ (w t.succ).isLeft) ∧
  (∀ t : Fin (q - 1),
    match w ⟨t.1, by omega⟩, w ⟨t.1 + 1, by omega⟩, w ⟨t.1 + 2, by omega⟩ with
    | Sum.inl i₁, Sum.inr j, Sum.inl i₂ => A j i₁ i₂ ≠ 0
    | Sum.inr j₁, Sum.inl _, Sum.inr j₂ => j₁ ≠ j₂
    | _, _, _ => False)

/-- Semantic characterization of `IsBaseNBWalk`. -/
theorem isBaseNBWalk_iff {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (q : ℕ)
    (b₀ : Fin r ⊕ Fin c) (w : Fin (q + 1) → Fin r ⊕ Fin c) :
    IsBaseNBWalk A q b₀ w ↔
      w 0 = b₀ ∧
      (∀ t : Fin q, (w t.castSucc).isLeft ≠ (w t.succ).isLeft) ∧
      (∀ t : Fin (q - 1),
        match w ⟨t.1, by omega⟩, w ⟨t.1 + 1, by omega⟩, w ⟨t.1 + 2, by omega⟩ with
        | Sum.inl i₁, Sum.inr j, Sum.inl i₂ => A j i₁ i₂ ≠ 0
        | Sum.inr j₁, Sum.inl _, Sum.inr j₂ => j₁ ≠ j₂
        | _, _, _ => False) := by rfl

/-- Uniform fresh-block continuation bound: for any `1 ≤ ρhat` with
`∀ s, deltaCount A s ≤ C₀ * ρhat^s`,
every `q : ℕ` and every starting base vertex `b₀`, the number of valid length-`q` base
nonbacktracking walks starting at `b₀` is at most
`C₀ * ((r + c + 1 : ℝ) ^ 3) * ρhat ^ ((q : ℝ) / 2)`. -/
theorem card_baseNBWalk_le {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    {C₀ ρhat : ℝ} (hC₀ : 1 ≤ C₀) (hρ : 1 ≤ ρhat)
    (hdelta : ∀ s : ℕ, deltaCount A s ≤ C₀ * ρhat ^ s)
    (q : ℕ) (b₀ : Fin r ⊕ Fin c) :
    ((@Finset.filter _ (fun w : Fin (q + 1) → Fin r ⊕ Fin c ↦ IsBaseNBWalk A q b₀ w)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤
      C₀ * (((r + c + 1 : ℕ) : ℝ) ^ 3) * ρhat ^ ((q : ℝ) / 2) := by
  classical
  have hρ_pos : 0 < ρhat := by linarith
  have hrpow_ge1 : (1 : ℝ) ≤ ρhat ^ ((q : ℝ) / 2) := Real.one_le_rpow hρ (by positivity)
  have hrc_ge1 : (1 : ℝ) ≤ ((r + c + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + c + 1)
  by_cases hq3 : q < 3
  · -- Small `q ≤ 2`: at most `(r + c) ^ q ≤ (r + c + 1) ^ 3 ≤ C₀ * (r + c + 1)^3 * ρhat^(q/2)`!
    let S := Finset.univ.filter fun w : Fin (q + 1) → Fin r ⊕ Fin c ↦ IsBaseNBWalk A q b₀ w
    let drop0 : (Fin (q + 1) → Fin r ⊕ Fin c) → (Fin q → Fin r ⊕ Fin c) := fun w i ↦ w i.succ
    have hinj : Set.InjOn drop0 (S : Set _) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2.1
      funext i
      cases i using Fin.cases with
      | zero => exact h1.trans h2.symm
      | succ j => exact congr_fun heq j
    have hcard : S.card ≤ (r + c) ^ q := by
      calc S.card = (S.image drop0).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin q → Fin r ⊕ Fin c)).card := Finset.card_le_univ _
        _ = (r + c) ^ q := by simp [Fintype.card_sum]
    have hcardR : (S.card : ℝ) ≤ ((r + c + 1 : ℕ) : ℝ) ^ 3 := by
      have h1 : (S.card : ℝ) ≤ ((r + c : ℕ) : ℝ) ^ q := by exact_mod_cast hcard
      calc (S.card : ℝ) ≤ ((r + c : ℕ) : ℝ) ^ q := h1
        _ ≤ ((r + c + 1 : ℕ) : ℝ) ^ q :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : r + c ≤ r + c + 1)) q
        _ ≤ ((r + c + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_right₀ hrc_ge1 (by omega)
    calc (S.card : ℝ) ≤ ((r + c + 1 : ℕ) : ℝ) ^ 3 := hcardR
      _ = 1 * ((r + c + 1 : ℕ) : ℝ) ^ 3 * 1 := by ring
      _ ≤ C₀ * (((r + c + 1 : ℕ) : ℝ) ^ 3) * ρhat ^ ((q : ℝ) / 2) := by gcongr
  · -- `q ≥ 3`: extract complete base darts!
    push Not at hq3
    -- Helper: for any `i₀ : Fin r` and `p ≥ 2`, valid length-`p` base walks starting at `inl i₀`
    -- have cardinality `≤ (c + 1) * deltaCount A (p / 2 - 1)`!
    have hvar_bound : ∀ (p : ℕ) (hp : 2 ≤ p) (i₀ : Fin r),
        ((Finset.univ.filter fun w : Fin (p + 1) → Fin r ⊕ Fin c ↦
          IsBaseNBWalk A p (Sum.inl i₀) w).card : ℝ) ≤
        ((c + 1 : ℕ) : ℝ) * deltaCount A (p / 2 - 1) := by
      intro p hp i₀
      let S := Finset.univ.filter fun w : Fin (p + 1) → Fin r ⊕ Fin c ↦
        IsBaseNBWalk A p (Sum.inl i₀) w
      let m := p / 2
      have hm1 : 1 ≤ m := by dsimp [m]; omega
      -- Every `w ∈ S` alternates: even indices are `Sum.inl`, odd indices are `Sum.inr`!
      have halt : ∀ w ∈ S, ∀ t : Fin (p + 1),
          (t.1 % 2 = 0 → (w t).isLeft = true) ∧ (t.1 % 2 ≠ 0 → (w t).isLeft = false) := by
        intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        intro t
        have hind : ∀ j : ℕ, ∀ hj : j ≤ p,
            (j % 2 = 0 → (w ⟨j, by omega⟩).isLeft = true) ∧
            (j % 2 ≠ 0 → (w ⟨j, by omega⟩).isLeft = false) := by
          intro j hj
          induction j with
          | zero =>
              have hw0 : w 0 = Sum.inl i₀ := hw'.1
              simp [hw0]
          | succ j ih =>
              have ih' := ih (by omega)
              have hstep := hw'.2.1 ⟨j, by omega⟩
              constructor
              · intro hev
                have hodd : j % 2 ≠ 0 := by omega
                have hprev := ih'.2 hodd
                change (w ⟨j, by omega⟩).isLeft ≠ (w ⟨j + 1, by omega⟩).isLeft at hstep
                rw [hprev] at hstep
                cases hcur : (w ⟨j + 1, by omega⟩).isLeft
                · exact absurd hcur.symm hstep
                · rfl
              · intro hodd
                have hev : j % 2 = 0 := by omega
                have hprev := ih'.1 hev
                change (w ⟨j, by omega⟩).isLeft ≠ (w ⟨j + 1, by omega⟩).isLeft at hstep
                rw [hprev] at hstep
                cases hcur : (w ⟨j + 1, by omega⟩).isLeft
                · rfl
                · exact absurd hcur.symm hstep
        exact hind t.1 (by omega)
      -- Map `w ∈ S` to `(dartWalk : Fin m → InstanceDart (n := 1) A, extra : Option (Fin c))`!
      let DartWalks := Finset.univ.filter fun g : Fin m → InstanceDart (n := 1) A ↦
        ∀ t : Fin (m - 1), (g ⟨t.1, by omega⟩).tgt = (g ⟨t.1 + 1, by omega⟩).src ∧
          (g ⟨t.1, by omega⟩).grp ≠ (g ⟨t.1 + 1, by omega⟩).grp
      have hDW_card : (DartWalks.card : ℝ) = deltaCount A (m - 1) := by
        unfold deltaCount
        simp_rw [absBaseNomadicMatrix_pow_eq_card]
        have hsum_eq : (∑ d₁ : InstanceDart (n := 1) A, ∑ d₂ : InstanceDart (n := 1) A,
            (Finset.univ.filter fun g : Fin ((m - 1) + 1) → InstanceDart (n := 1) A ↦
              g 0 = d₁ ∧ g ⟨m - 1, Nat.lt_succ_self _⟩ = d₂ ∧
              ∀ t : Fin (m - 1), (g t.castSucc).tgt = (g t.succ).src ∧
                (g t.castSucc).grp ≠ (g t.succ).grp).card) =
            (Finset.univ.filter fun g : Fin ((m - 1) + 1) → InstanceDart (n := 1) A ↦
              ∀ t : Fin (m - 1), (g t.castSucc).tgt = (g t.succ).src ∧
                (g t.castSucc).grp ≠ (g t.succ).grp).card := by
          let DW' := Finset.univ.filter fun g : Fin ((m - 1) + 1) → InstanceDart (n := 1) A ↦
            ∀ t : Fin (m - 1), (g t.castSucc).tgt = (g t.succ).src ∧
              (g t.castSucc).grp ≠ (g t.succ).grp
          have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := DW') (t := Finset.univ)
            (g := fun g ↦ (g 0, g ⟨m - 1, Nat.lt_succ_self _⟩))
          simp only [Finset.mem_univ, Finset.filter_true] at hfib
          rw [← hfib, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
          congr 1; ext g
          simp only [DW', Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
          tauto
        have hmeq : m = (m - 1) + 1 := by omega
        have heqv : DartWalks.card = (Finset.univ.filter fun g :
            Fin ((m - 1) + 1) → InstanceDart (n := 1) A ↦
            ∀ t : Fin (m - 1), (g t.castSucc).tgt = (g t.succ).src ∧
              (g t.castSucc).grp ≠ (g t.succ).grp).card := by
          refine Finset.card_bij (fun g _ i ↦ g ⟨i.1, by omega⟩) ?_ ?_ ?_
          · intro g hg
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩
          · intro g₁ _ g₂ _ heq; funext i
            exact congr_fun heq ⟨i.1, by omega⟩
          · intro g hg
            refine ⟨fun i ↦ g ⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hg).2⟩, funext fun i ↦ rfl⟩
        rw [heqv, ← hsum_eq]
        push_cast; rfl
      -- Build an injection from `S` into `DartWalks × Option (Fin c)`!
      have hcard_le : S.card ≤ DartWalks.card * (c + 1) := by
        let getVar (w : Fin (p + 1) → Fin r ⊕ Fin c) (t : ℕ) (ht : t ≤ p) : Fin r :=
          match w ⟨t, by omega⟩ with | Sum.inl i => i | Sum.inr _ => i₀
        let getCon (w : Fin (p + 1) → Fin r ⊕ Fin c) (t : ℕ) (ht : t ≤ p) : Option (Fin c) :=
          match w ⟨t, by omega⟩ with | Sum.inl _ => none | Sum.inr j => some j
        have hS_inj : ∀ w : Fin (p + 1) → Fin r ⊕ Fin c, w ∈ S →
            ∃ g ∈ DartWalks, ∃ extra : Option (Fin c),
              (∀ t : Fin m,
                w ⟨2 * t.1, by omega⟩ = Sum.inl (g t).src ∧
                w ⟨2 * t.1 + 1, by omega⟩ = Sum.inr (g t).grp ∧
                w ⟨2 * t.1 + 2, by omega⟩ = Sum.inl (g t).tgt) ∧
              (p % 2 ≠ 0 → ∃ j : Fin c, extra = some j ∧
                w ⟨p, Nat.lt_succ_self p⟩ = Sum.inr j) := by
          intro w hw
          have hw' := (Finset.mem_filter.mp hw).2
          have halt_w := halt w hw
          have hdart : ∀ t : Fin m, ∃ d : InstanceDart (n := 1) A,
              w ⟨2 * t.1, by omega⟩ = Sum.inl d.src ∧
              w ⟨2 * t.1 + 1, by omega⟩ = Sum.inr d.grp ∧
              w ⟨2 * t.1 + 2, by omega⟩ = Sum.inl d.tgt := by
            intro t
            have htrip := hw'.2.2 ⟨2 * t.1, by omega⟩
            cases h0 : w ⟨2 * t.1, by omega⟩ with
            | inr _ =>
                have := (halt_w ⟨2 * t.1, by omega⟩).1 (by dsimp; omega)
                rw [h0] at this; simp at this
            | inl i1 =>
                cases h1 : w ⟨2 * t.1 + 1, by omega⟩ with
                | inl _ =>
                    have := (halt_w ⟨2 * t.1 + 1, by omega⟩).2 (by dsimp; omega)
                    rw [h1] at this; simp at this
                | inr j =>
                    cases h2 : w ⟨2 * t.1 + 2, by omega⟩ with
                    | inr _ =>
                        have := (halt_w ⟨2 * t.1 + 2, by omega⟩).1 (by dsimp; omega)
                        rw [h2] at this; simp at this
                    | inl i2 =>
                        simp only [h0, h1, h2] at htrip
                        exact ⟨⟨j, 0, i1, i2, htrip⟩, rfl, rfl, rfl⟩
          let g : Fin m → InstanceDart (n := 1) A := fun t ↦ Classical.choose (hdart t)
          have hg_spec : ∀ t : Fin m,
              w ⟨2 * t.1, by omega⟩ = Sum.inl (g t).src ∧
              w ⟨2 * t.1 + 1, by omega⟩ = Sum.inr (g t).grp ∧
              w ⟨2 * t.1 + 2, by omega⟩ = Sum.inl (g t).tgt :=
                fun t ↦ Classical.choose_spec (hdart t)
          have hg_mem : g ∈ DartWalks := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ ?_⟩
            have h1 := hg_spec ⟨t.1, by omega⟩
            have h2 := hg_spec ⟨t.1 + 1, by omega⟩
            have hmid : (⟨2 * t.1 + 2, by omega⟩ : Fin (p + 1)) = ⟨2 * (t.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have htgt_src : (g ⟨t.1, by omega⟩).tgt = (g ⟨t.1 + 1, by omega⟩).src :=
              Sum.inl.inj (h1.2.2.symm.trans (by rw [hmid]; exact h2.1))
            have htrip := hw'.2.2 ⟨2 * t.1 + 1, by omega⟩
            have he1 : (⟨2 * t.1 + 1, by omega⟩ : Fin (p + 1)) = ⟨2 * t.1 + 1, by omega⟩ := rfl
            have he2 : (⟨2 * t.1 + 1 + 1, by omega⟩ : Fin (p + 1)) = ⟨2 * t.1 + 2, by omega⟩ :=
              Fin.ext (by dsimp)
            have he3 : (⟨2 * t.1 + 1 + 2, by omega⟩ : Fin (p + 1)) =
              ⟨2 * (t.1 + 1) + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            simp only [he2, he3, h1.2.1, h1.2.2, h2.2.1] at htrip
            exact ⟨htgt_src, htrip⟩
          let extra : Option (Fin c) :=
            match w ⟨p, Nat.lt_succ_self p⟩ with | Sum.inr j => some j | Sum.inl _ => none
          refine ⟨g, hg_mem, extra, hg_spec, fun hpodd ↦ ?_⟩
          cases hp_val : w ⟨p, Nat.lt_succ_self p⟩ with
          | inl _ =>
              have := (halt_w ⟨p, Nat.lt_succ_self p⟩).2 hpodd
              rw [hp_val] at this; simp at this
          | inr j => exact ⟨j, by simp [extra, hp_val], rfl⟩
        let encA (w : {w // w ∈ S}) : (Fin m → InstanceDart (n := 1) A) × Option (Fin c) :=
          (Classical.choose (hS_inj w.1 w.2),
           Classical.choose (Classical.choose_spec (hS_inj w.1 w.2)).2)
        have henc_mem : ∀ w : {w // w ∈ S},
          encA w ∈ DartWalks ×ˢ (Finset.univ : Finset (Option (Fin c))) :=
          fun w ↦ Finset.mem_product.mpr ⟨(Classical.choose_spec (hS_inj w.1 w.2)).1,
            Finset.mem_univ _⟩
        have henc_inj : Function.Injective encA := by
          intro w₁ w₂ heq
          have hg_eq := congr_arg Prod.fst heq
          have hex_eq := congr_arg Prod.snd heq
          have hs1 := Classical.choose_spec (Classical.choose_spec (hS_inj w₁.1 w₁.2)).2
          have hs2 := Classical.choose_spec (Classical.choose_spec (hS_inj w₂.1 w₂.2)).2
          apply Subtype.ext
          funext i
          by_cases hi : i.1 < 2 * m
          · by_cases hev : i.1 % 2 = 0
            · let t : Fin m := ⟨i.1 / 2, by omega⟩
              have hi_eq : i = ⟨2 * t.1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
              rw [hi_eq, (hs1.1 t).1, (hs2.1 t).1]
              exact congr_arg (fun g ↦ Sum.inl (g t).src) hg_eq
            · let t : Fin m := ⟨i.1 / 2, by omega⟩
              have hi_eq : i = ⟨2 * t.1 + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
              rw [hi_eq, (hs1.1 t).2.1, (hs2.1 t).2.1]
              exact congr_arg (fun g ↦ Sum.inr (g t).grp) hg_eq
          · by_cases hi_eq2m : i.1 = 2 * m
            · let t : Fin m := ⟨m - 1, by omega⟩
              have hi_eq : i = ⟨2 * t.1 + 2, by omega⟩ := Fin.ext (by dsimp [t]; omega)
              rw [hi_eq, (hs1.1 t).2.2, (hs2.1 t).2.2]
              exact congr_arg (fun g ↦ Sum.inl (g t).tgt) hg_eq
            · have hiLt := i.isLt
              have hpodd : p % 2 ≠ 0 := by dsimp [m] at hi hi_eq2m; omega
              have hi_p : i = ⟨p, Nat.lt_succ_self p⟩ :=
                Fin.ext (by dsimp [m] at hi hi_eq2m ⊢; omega)
              obtain ⟨j₁, hj₁, hw1p⟩ := hs1.2 hpodd
              obtain ⟨j₂, hj₂, hw2p⟩ := hs2.2 hpodd
              have hj_eq : j₁ = j₂ := Option.some.inj (hj₁.symm.trans (hex_eq.trans hj₂))
              rw [hi_p, hw1p, hw2p, hj_eq]
        calc S.card = S.attach.card := Finset.card_attach.symm
          _ = (S.attach.image encA).card := (Finset.card_image_of_injective _ henc_inj).symm
          _ ≤ (DartWalks ×ˢ (Finset.univ : Finset (Option (Fin c)))).card :=
              Finset.card_le_card fun x hx ↦ by
                obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx; exact henc_mem w
          _ = DartWalks.card * (c + 1) := by simp [Finset.card_product]
      calc (S.card : ℝ) ≤ (DartWalks.card : ℝ) * ((c + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ = ((c + 1 : ℕ) : ℝ) * deltaCount A (p / 2 - 1) := by rw [hDW_card]; ring
    cases b₀ with
    | inl i₀ =>
        have h1 := hvar_bound q (by omega) i₀
        have h2 := hdelta (q / 2 - 1)
        have hpow_le : ρhat ^ (q / 2 - 1) ≤ ρhat ^ ((q : ℝ) / 2) := by
          rw [← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le hρ ?_
          have : ((q / 2 - 1 : ℕ) : ℝ) ≤ (q / 2 : ℕ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          have hdiv : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
            have hmul : 2 * (q / 2) ≤ q := Nat.mul_div_le q 2
            have hmulR : (2 : ℝ) * ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmul
            linarith
          linarith
        have hc1 : ((c + 1 : ℕ) : ℝ) ≤ ((r + c + 1 : ℕ) : ℝ) ^ 3 := by
          calc ((c + 1 : ℕ) : ℝ) ≤ ((r + c + 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : c + 1 ≤ r + c + 1)
            _ = ((r + c + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ ((r + c + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_right₀ hrc_ge1 (by norm_num)
        calc _ ≤ ((c + 1 : ℕ) : ℝ) * (C₀ * ρhat ^ (q / 2 - 1)) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = C₀ * ((c + 1 : ℕ) : ℝ) * ρhat ^ (q / 2 - 1) := by ring
          _ ≤ C₀ * (((r + c + 1 : ℕ) : ℝ) ^ 3) * ρhat ^ ((q : ℝ) / 2) := by gcongr
    | inr j₀ =>
        -- Split by the first step `w 1 = Sum.inl i₁` (`i₁ : Fin r`), leaving a `(q - 1)`-walk from
        -- `inl i₁`!
        let S := Finset.univ.filter fun w : Fin (q + 1) → Fin r ⊕ Fin c ↦
          IsBaseNBWalk A q (Sum.inr j₀) w
        have hstep1 : ∀ w ∈ S, ∃ i₁ : Fin r, w ⟨1, by omega⟩ = Sum.inl i₁ := by
          intro w hw
          have hw' := (Finset.mem_filter.mp hw).2
          have h0 : (w 0).isLeft = false := by rw [hw'.1]; rfl
          have h1 := hw'.2.1 ⟨0, by omega⟩
          change (w 0).isLeft ≠ (w ⟨1, by omega⟩).isLeft at h1
          rw [h0] at h1
          cases hw1 : w ⟨1, by omega⟩ with
          | inl i₁ => exact ⟨i₁, rfl⟩
          | inr _ => rw [hw1] at h1; exact absurd rfl h1
        have hsum_i : S.card ≤ ∑ i₁ : Fin r,
            (Finset.univ.filter fun w : Fin (q - 1 + 1) → Fin r ⊕ Fin c ↦
              IsBaseNBWalk A (q - 1) (Sum.inl i₁) w).card := by
          let fiber (i₁ : Fin r) := S.filter fun w ↦ w ⟨1, by omega⟩ = Sum.inl i₁
          have hcov : S ⊆ Finset.univ.biUnion fiber := fun w hw ↦ by
            obtain ⟨i₁, hi₁⟩ := hstep1 w hw
            exact Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hw, hi₁⟩⟩
          refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
          refine Finset.sum_le_sum fun i₁ _ ↦ ?_
          refine Finset.card_le_card_of_injOn (fun w t ↦ w ⟨t.1 + 1, by omega⟩) ?_ ?_
          · intro w hw
            obtain ⟨hwS, hw1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
            have hw' := (Finset.mem_filter.mp hwS).2
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1,
              fun t ↦ hw'.2.1 ⟨t.1 + 1, by omega⟩, fun t ↦ hw'.2.2 ⟨t.1 + 1, by omega⟩⟩)
          · intro w₁ hw₁ w₂ hw₂ heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).1).2.1
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).1).2.1
            funext t
            cases t using Fin.cases with
            | zero => exact h1.trans h2.symm
            | succ j => exact congr_fun heq ⟨j.1, by omega⟩
        have hsumR : (S.card : ℝ) ≤
          (r : ℝ) * (((c + 1 : ℕ) : ℝ) * deltaCount A ((q - 1) / 2 - 1)) := by
          calc (S.card : ℝ) ≤ ∑ i₁ : Fin r,
                ((Finset.univ.filter fun w : Fin (q - 1 + 1) → Fin r ⊕ Fin c ↦
                  IsBaseNBWalk A (q - 1) (Sum.inl i₁) w).card : ℝ) := by exact_mod_cast hsum_i
            _ ≤ ∑ _i₁ : Fin r, ((c + 1 : ℕ) : ℝ) * deltaCount A ((q - 1) / 2 - 1) :=
                Finset.sum_le_sum fun i₁ _ ↦ hvar_bound (q - 1) (by omega) i₁
            _ = (r : ℝ) * (((c + 1 : ℕ) : ℝ) * deltaCount A ((q - 1) / 2 - 1)) := by
                simp [Finset.sum_const]
        have h2 := hdelta ((q - 1) / 2 - 1)
        have hpow_le : ρhat ^ ((q - 1) / 2 - 1) ≤ ρhat ^ ((q : ℝ) / 2) := by
          rw [← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le hρ ?_
          have h1 : (q - 1) / 2 - 1 ≤ q / 2 := by omega
          have h2' : (((q - 1) / 2 - 1 : ℕ) : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
          have hdiv : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
            have hmul : 2 * (q / 2) ≤ q := Nat.mul_div_le q 2
            have hmulR : (2 : ℝ) * ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmul
            linarith
          linarith
        have hrc_mul : (r : ℝ) * ((c + 1 : ℕ) : ℝ) ≤ ((r + c + 1 : ℕ) : ℝ) ^ 3 := by
          have hr_le : (r : ℝ) ≤ ((r + c + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : r ≤ r + c + 1)
          have hc_le : ((c + 1 : ℕ) : ℝ) ≤ ((r + c + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : c + 1 ≤ r + c + 1)
          calc (r : ℝ) * ((c + 1 : ℕ) : ℝ) ≤ ((r + c + 1 : ℕ) : ℝ) * ((r + c + 1 : ℕ) : ℝ) :=
                mul_le_mul hr_le hc_le (by positivity) (by positivity)
            _ = ((r + c + 1 : ℕ) : ℝ) ^ 2 := by ring
            _ ≤ ((r + c + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_right₀ hrc_ge1 (by norm_num)
        calc (S.card : ℝ) ≤ (r : ℝ) * (((c + 1 : ℕ) : ℝ) * (C₀ * ρhat ^ ((q - 1) / 2 - 1))) :=
              hsumR.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity))
          _ = C₀ * ((r : ℝ) * ((c + 1 : ℕ) : ℝ)) * ρhat ^ ((q - 1) / 2 - 1) := by ring
          _ ≤ C₀ * (((r + c + 1 : ℕ) : ℝ) ^ 3) * ρhat ^ ((q : ℝ) / 2) := by gcongr

end Papers.lipics_stacs_2020_50
