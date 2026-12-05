module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Avni, Jonathan Breuer, Gil Kalai, Barry
   Simon, "Periodic Boundary Conditions for Periodic Jacobi Matrices on Trees",
   arXiv:2011.05770v1, https://arxiv.org/abs/2011.05770. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05770.AntipodalBC
public import Papers.arxiv_2011_05770.HomogeneousBC
public import Papers.arxiv_2011_05770.RandomBC

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Formalization Notes: Counterexamples and Repaired Statements

Formalizes four discrepancies found in the compiled text of `arXiv:2011.05770v1`, providing
explicit counterexamples on the paper's genuine covering-graph and operator carriers alongside the
sharp repaired statements.

## Main declarations

* `tendsto_mVal_div_card_ballTree`, `not_tendsto_mVal_div_card_ballTree_paper`,
  `tendsto_mVal_div_card_ballTree_two`, `disproof_eq_2_3_strictly_positive`: exact branching-to-ball
  ratio $(\ell - 1) / \ell$ (correcting $(2\ell - 1)/(2\ell)$) and disproof of the limiting
  second-moment excess formula for antipodal pairings (`AntipodalBC.lean`'s
  `tendsto_integral_sq_eigenvalueCountingMeasure_invPairing` gives the true limit).
* `k5Pairing`, `not_isBad_k5Pairing`, `exists_triangle_in_unit_ball_k5Pairing`,
  `isAcyclic_ball_of_no_simpleLoop_le_two_mul_succ`: explicit $K_5$ pairing on `ballTree 2 1`
  that is not $(1, 1)$-bad yet contains a length-3 simple cycle in its $1$-ball, plus the repaired
  ball-acyclicity theorem assuming no simple loop of length $\le 2m + 1$ inside the $m$-ball.
* `exists_bad_pairing_boundary_cayley_dist_gt`, `forall_dist_le_two_mul_of_isBad`: counterexample
  showing that boundary endpoints of a short bad loop at distance $m$ in $\mathcal{G}_q$ need not
  lie within $\Lambda_r$-distance $2m$ of each other or of $\alpha$, together with the valid
  $\mathcal{G}_q$-distance bound.
* `exists_pow_mem_ne_one_of_finiteIndex`, `not_convergesToInfinity_of_monotone_finiteIndex`:
  disproof of convergence to infinity for increasing (`Monotone`) sequences of finite-index
  subgroups of $\mathbb{F}_\ell$, matching the intended decreasing (`Antitone`) tower condition.

## Source correspondence

* Section 2, proof of Proposition 2.1 (`(2.1)`, `(2.3)`).
* Section 2, Theorem 2.2 Step 2 (`(2.6)` neighborhood tree claim).
* Section 2, Theorem 2.2 Step 1 (`(2.10)` $\Lambda_r$-distance bound).
* Section 3, definition of nested towers of finite covers ($H_n \subset H_{n+1}$).

## Formalization notes

1. **Antipodal ratio and `(2.3)` excess (`Section 2`, proof of Proposition 2.1)**: `(2.1)` gives
   $n_r = (\ell M_r - 1)/(\ell - 1)$, so $M_r / n_r \to (\ell - 1)/\ell$ rather than
   $(2\ell - 1)/(2\ell)$. Moreover, the excess count for $a_m^2$ ignores the boundary vertices whose
   internal edge already uses $e_m^\pm$, so the true coefficient of $\sum a_m^2$ in the antipodal
   second-moment limit is $4(\ell - 1)^2 / (\ell(2\ell - 1))$ rather than $(2\ell - 1)/\ell$.
2. **Step 2 local tree-ball claim (`Section 2`)**: forbidding simple loops of length $\le 2m$
   within distance $m$ of $\alpha$ does not prevent odd cycles of length $2m + 1$ in the $m$-ball;
   for $m = 1$, $K_5$ on `ballTree 2 1` has no loop of length $\le 2$ yet has triangles in its
   $1$-ball. Strengthening the hypothesis to forbid simple loops of length $\le 2m + 1$ makes the
   $m$-ball acyclic.
3. **Step 1 `(2.10)` $\Lambda_r$-distance bound (`Section 2`)**: shortest paths in $\mathcal{G}_q$
   of length $\le m$ from $\alpha$ to boundary vertices can cross pairing edges, so those boundary
   vertices need not be at $\Lambda_r$-distance $\le 2m$ from $\alpha$ or each other. Replacing
   $\Lambda_r$-distance by $\mathcal{G}_q$-distance repairs the bound.
4. **Section 3 tower inclusion (`Section 3`)**: the prose writes $H_n \subset H_{n+1}$ instead of
   $H_{n+1} \le H_n$; an increasing sequence of finite-index subgroups of $\mathbb{F}_\ell$
   ($\ell \ge 1$) has intersection $H_0 \ne \{1\}$ and cannot satisfy Condition K.
-/

public section

open MeasureTheory Filter Topology TauCeti

namespace Papers.arxiv_2011_05770

section AntipodalRatioAndExcess

/-- For `2 ≤ ℓ`, the ratio `M_val ℓ r / Fintype.card (ballTree ℓ r)` converges to `(ℓ - 1) / ℓ`
as `r → ∞`. -/
theorem tendsto_mVal_div_card_ballTree {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto (fun r : ℕ ↦ (M_val ℓ r : ℝ) / (Fintype.card (ballTree ℓ r) : ℝ))
      atTop (𝓝 (((ℓ : ℝ) - 1) / (ℓ : ℝ))) := by
  have hgt1 : (1 : ℝ) < (2 * ℓ - 1 : ℕ) := by exact_mod_cast (by omega : 1 < 2 * ℓ - 1)
  have hpow : Tendsto (fun r : ℕ ↦ ((2 * ℓ - 1 : ℕ) : ℝ) ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hgt1
  have hinv : Tendsto (fun r : ℕ ↦ (M_val ℓ r : ℝ)⁻¹) atTop (𝓝 0) := by
    simp only [M_val_def, Nat.cast_pow]
    exact tendsto_inv_atTop_zero.comp hpow
  have hden : Tendsto (fun r : ℕ ↦ (ℓ : ℝ) - (M_val ℓ r : ℝ)⁻¹) atTop (𝓝 ((ℓ : ℝ) - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hden
  have hℓr : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by linarith
  have hrat : Tendsto (fun r : ℕ ↦ ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - (M_val ℓ r : ℝ)⁻¹))
      atTop (𝓝 (((ℓ : ℝ) - 1) / (ℓ : ℝ))) :=
    tendsto_const_nhds.div hden hℓ0
  refine hrat.congr (fun r ↦ ?_)
  rw [card_ballTree_real hℓ r]
  have hm_ne : (M_val ℓ r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mVal_pos (by omega) r).ne'
  have hm_ge1 : (1 : ℝ) ≤ M_val ℓ r := by exact_mod_cast mVal_pos (by omega) r
  have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have hnum_ne : (ℓ : ℝ) * (M_val ℓ r : ℝ) - 1 ≠ 0 := by nlinarith
  have hsub_ne : (ℓ : ℝ) - (M_val ℓ r : ℝ)⁻¹ ≠ 0 := by
    have hinv_le : (M_val ℓ r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm_ge1
    linarith
  field_simp [hm_ne, hℓ1, hnum_ne, hsub_ne]

/-- For every `2 ≤ ℓ`, the ratio `M_val ℓ r / Fintype.card (ballTree ℓ r)` does not converge to
`(2 * ℓ - 1) / (2 * ℓ)`. -/
theorem not_tendsto_mVal_div_card_ballTree_paper {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ¬ Tendsto (fun r : ℕ ↦ (M_val ℓ r : ℝ) / (Fintype.card (ballTree ℓ r) : ℝ))
      atTop (𝓝 ((2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)))) := by
  intro hbad
  have heq := tendsto_nhds_unique (tendsto_mVal_div_card_ballTree hℓ) hbad
  have hℓr : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by linarith
  have h2ℓ0 : 2 * (ℓ : ℝ) ≠ 0 := by linarith
  field_simp [hℓ0, h2ℓ0] at heq
  linarith

/-- For `ℓ = 2`, `M_val 2 r / Fintype.card (ballTree 2 r)` converges to `1 / 2`, which differs
from `3 / 4`. -/
theorem tendsto_mVal_div_card_ballTree_two :
    Tendsto (fun r : ℕ ↦ (M_val 2 r : ℝ) / (Fintype.card (ballTree 2 r) : ℝ))
      atTop (𝓝 (1 / 2)) ∧
      (1 / 2 : ℝ) ≠ 3 / 4 ∧
      ¬ Tendsto (fun r : ℕ ↦ (M_val 2 r : ℝ) / (Fintype.card (ballTree 2 r) : ℝ))
        atTop (𝓝 (3 / 4)) := by
  have ht := tendsto_mVal_div_card_ballTree (ℓ := 2) (by decide)
  norm_num at ht
  have hnot := not_tendsto_mVal_div_card_ballTree_paper (ℓ := 2) (by decide)
  norm_num at hnot
  exact ⟨ht, by norm_num, hnot⟩

/-- Concrete strictly positive scalar Jacobi counterexample (`ℓ = 2`, `b = 0`, `a = ![4, 1]`): the
tree DOS second moment is `34`, the antipodal limit is `56`, and no `c ≥ 0` satisfies the
reported asymptotic excess formula, which evaluates to `59.5 + 8 * c ≠ 56`. -/
theorem disproof_eq_2_3_strictly_positive :
    let a : Fin 2 → ℝ := ![4, 1]
    (∀ m : Fin 2, 0 < a m) ∧
      ∫ x : ℝ, x ^ 2 ∂(dosMeasure 2 1 (scalarJacobiParams (0 : ℝ) a) : Measure ℝ) = 34 ∧
      Tendsto
        (fun r ↦ ∫ x : ℝ, x ^ 2 ∂(eigenvalueCountingMeasure
          (pairingPerm (invPairing 2 r)) (scalarJacobiParams (0 : ℝ) a) : Measure ℝ))
        atTop (𝓝 56) ∧
      ∀ c : ℝ, 0 ≤ c →
        ((2 * (2 : ℝ) - 1) / 2) * (∑ m : Fin 2, a m ^ 2) +
          c * (∑ m : Fin 2, ∑ n : Fin 2, if m ≠ n then a m * a n else 0) +
          ∫ x : ℝ, x ^ 2 ∂(dosMeasure 2 1 (scalarJacobiParams (0 : ℝ) a) : Measure ℝ) =
          59.5 + 8 * c ∧
        ((2 * (2 : ℝ) - 1) / 2) * (∑ m : Fin 2, a m ^ 2) +
          c * (∑ m : Fin 2, ∑ n : Fin 2, if m ≠ n then a m * a n else 0) +
          ∫ x : ℝ, x ^ 2 ∂(dosMeasure 2 1 (scalarJacobiParams (0 : ℝ) a) : Measure ℝ) ≠ 56 := by
  intro a
  have hpos : ∀ m : Fin 2, 0 < a m := fun m ↦ by fin_cases m <;> norm_num [a]
  have hsum_sq : (∑ m : Fin 2, a m ^ 2) = 17 := by rw [Fin.sum_univ_two]; norm_num [a]
  have hsum_cross : (∑ m : Fin 2, ∑ n : Fin 2, if m ≠ n then a m * a n else 0) = 8 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [a]
  have hdos :
      ∫ x : ℝ, x ^ 2 ∂(dosMeasure 2 1 (scalarJacobiParams (0 : ℝ) a) : Measure ℝ) = 34 := by
    rw [integral_sq_dosMeasure_scalar, hsum_sq]; norm_num
  have htend : Tendsto
      (fun r ↦ ∫ x : ℝ, x ^ 2 ∂(eigenvalueCountingMeasure
        (pairingPerm (invPairing 2 r)) (scalarJacobiParams (0 : ℝ) a) : Measure ℝ))
      atTop (𝓝 56) := by
    have hlim := tendsto_integral_sq_eigenvalueCountingMeasure_invPairing (ℓ := 2) (by decide) 0 a
    rw [hsum_sq, hsum_cross] at hlim
    norm_num at hlim
    exact hlim
  refine ⟨hpos, hdos, htend, fun c hc ↦ ?_⟩
  rw [hsum_sq, hsum_cross, hdos]
  exact ⟨by ring, by linarith⟩

end AntipodalRatioAndExcess

section Step2LocalTreeBallCounterexample

private lemma toWord_mk_singleton {ℓ : ℕ} (p : Fin ℓ × Bool) :
    (FreeGroup.mk [p]).toWord = [p] := by
  rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq]

private lemma length_toWord_mk_singleton_le {ℓ : ℕ} (p : Fin ℓ × Bool) :
    (FreeGroup.mk [p]).toWord.length ≤ 1 := by
  rw [toWord_mk_singleton]; simp

private def v0 : ballTree 2 1 := ⟨1, by simp⟩
private def v1 : ballTree 2 1 := ⟨FreeGroup.mk [(0, true)], length_toWord_mk_singleton_le _⟩
private def v2 : ballTree 2 1 := ⟨FreeGroup.mk [(0, false)], length_toWord_mk_singleton_le _⟩
private def v3 : ballTree 2 1 := ⟨FreeGroup.mk [(1, true)], length_toWord_mk_singleton_le _⟩
private def v4 : ballTree 2 1 := ⟨FreeGroup.mk [(1, false)], length_toWord_mk_singleton_le _⟩

private def ball21ToFin5 (u : ballTree 2 1) : Fin 5 :=
  match u.1.toWord with
  | [] => 0
  | [(0, true)] => 1
  | [(0, false)] => 2
  | [(1, true)] => 3
  | [(1, false)] => 4
  | _ => 0

private def fin5ToBall21 : Fin 5 → ballTree 2 1
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4

private lemma fin5ToBall21_ball21ToFin5 (u : ballTree 2 1) :
    fin5ToBall21 (ball21ToFin5 u) = u := by
  have hlen := u.2
  cases h : u.1.toWord with
  | nil =>
    apply Subtype.ext
    have hb : ball21ToFin5 u = 0 := by simp [ball21ToFin5, h]
    rw [hb, ← FreeGroup.mk_toWord (x := u.1), h, ← FreeGroup.one_eq_mk]; rfl
  | cons a t =>
    cases t with
    | nil =>
      rcases a with ⟨⟨j, hj⟩, b⟩
      have hmk : u.1 = FreeGroup.mk [(⟨j, hj⟩, b)] := by rw [← FreeGroup.mk_toWord (x := u.1), h]
      rcases j with _ | _ | j
      · cases b <;> (apply Subtype.ext; rw [hmk]; simp [ball21ToFin5, h, fin5ToBall21, v1, v2])
      · cases b <;> (apply Subtype.ext; rw [hmk]; simp [ball21ToFin5, h, fin5ToBall21, v3, v4])
      · omega
    | cons _ _ => simp [h] at hlen

private lemma ball21ToFin5_fin5ToBall21 (k : Fin 5) :
    ball21ToFin5 (fin5ToBall21 k) = k := by
  fin_cases k <;> dsimp only <;> simp [ball21ToFin5, fin5ToBall21, v0, v1, v2, v3, v4]

private lemma ball21ToFin5_injective : Function.Injective ball21ToFin5 :=
  Function.LeftInverse.injective fin5ToBall21_ball21ToFin5

private lemma isDangling_fin5ToBall21_iff (k : Fin 5) (j : Fin 2) (b : Bool) :
    isDangling 2 1 (fin5ToBall21 k) j b ↔
      match k, j, b with
      | 0, _, _ => False
      | 1, 0, false => False
      | 2, 0, true => False
      | 3, 1, false => False
      | 4, 1, true => False
      | _, _, _ => True := by
  fin_cases k <;> fin_cases j <;> cases b <;> dsimp only <;>
    rw [isDangling_iff] <;> simp [fin5ToBall21, v0, v1, v2, v3, v4]

private def fin5Cycle0 : Equiv.Perm (Fin 5) where
  toFun := ![1, 4, 0, 2, 3]
  invFun := ![2, 0, 3, 4, 1]
  left_inv := by decide
  right_inv := by decide

private def fin5Cycle1 : Equiv.Perm (Fin 5) where
  toFun := ![3, 2, 4, 1, 0]
  invFun := ![4, 3, 1, 0, 2]
  left_inv := by decide
  right_inv := by decide

private def fin5Perm : Fin 2 → Equiv.Perm (Fin 5)
  | ⟨0, _⟩ => fin5Cycle0
  | ⟨1, _⟩ => fin5Cycle1
  | ⟨n + 2, h⟩ => False.elim (by omega)

private def k5DanglingEquiv (j : Fin 2) (σ : Equiv.Perm (Fin 5))
    (hf : ∀ k, isDangling 2 1 (fin5ToBall21 k) j true →
      isDangling 2 1 (fin5ToBall21 (σ k)) j false)
    (hg : ∀ k, isDangling 2 1 (fin5ToBall21 k) j false →
      isDangling 2 1 (fin5ToBall21 (σ.symm k)) j true) :
    Dangling 2 1 j true ≃ Dangling 2 1 j false where
  toFun := fun ⟨u, hu⟩ ↦ ⟨fin5ToBall21 (σ (ball21ToFin5 u)),
    hf _ ((fin5ToBall21_ball21ToFin5 u).symm ▸ hu)⟩
  invFun := fun ⟨u, hu⟩ ↦ ⟨fin5ToBall21 (σ.symm (ball21ToFin5 u)),
    hg _ ((fin5ToBall21_ball21ToFin5 u).symm ▸ hu)⟩
  left_inv := fun ⟨u, _⟩ ↦ by
    apply Subtype.ext; dsimp only
    rw [ball21ToFin5_fin5ToBall21, σ.symm_apply_apply]; exact fin5ToBall21_ball21ToFin5 u
  right_inv := fun ⟨u, _⟩ ↦ by
    apply Subtype.ext; dsimp only
    rw [ball21ToFin5_fin5ToBall21, σ.apply_symm_apply]; exact fin5ToBall21_ball21ToFin5 u

private def k5Equiv0 : Dangling 2 1 0 true ≃ Dangling 2 1 0 false :=
  k5DanglingEquiv 0 fin5Cycle0
    (fun k hk ↦ by
      rw [isDangling_fin5ToBall21_iff] at hk ⊢; fin_cases k <;> simp_all [fin5Cycle0])
    (fun k hk ↦ by
      rw [isDangling_fin5ToBall21_iff] at hk ⊢; fin_cases k <;> simp_all [fin5Cycle0])

private def k5Equiv1 : Dangling 2 1 1 true ≃ Dangling 2 1 1 false :=
  k5DanglingEquiv 1 fin5Cycle1
    (fun k hk ↦ by
      rw [isDangling_fin5ToBall21_iff] at hk ⊢; fin_cases k <;> simp_all [fin5Cycle1])
    (fun k hk ↦ by
      rw [isDangling_fin5ToBall21_iff] at hk ⊢; fin_cases k <;> simp_all [fin5Cycle1])

/-- Boundary pairing on `ballTree 2 1` whose cover is the complete graph `K_5`, decomposed into
two Hamiltonian 5-cycles (`j = 0`: `1 → e_0^+ → e_1^- → e_1^+ → e_0^- → 1` and
`j = 1`: `1 → e_1^+ → e_0^+ → e_0^- → e_1^- → 1`). -/
def k5Pairing : Pairing 2 1
  | ⟨0, _⟩ => k5Equiv0
  | ⟨1, _⟩ => k5Equiv1
  | ⟨n + 2, h⟩ => False.elim (by omega)

private lemma mul_mk_eq_one_cancel {ℓ : ℕ} (j : Fin ℓ) (b : Bool) :
    FreeGroup.mk [(j, b)] * FreeGroup.mk [(j, !b)] = 1 := by
  have hinv : FreeGroup.mk [(j, false)] = (FreeGroup.mk [(j, true)])⁻¹ :=
    (FreeGroup.inv_mk_singleton (j, true)).symm
  cases b
  · rw [Bool.not_false, hinv, inv_mul_cancel]
  · rw [Bool.not_true, hinv, mul_inv_cancel]

private lemma ball21ToFin5_pairingPerm_aux (j : Fin 2) (k : Fin 5) :
    ball21ToFin5 (pairingPerm k5Pairing j (fin5ToBall21 k)) = fin5Perm j k := by
  by_cases hd : isDangling 2 1 (fin5ToBall21 k) j true
  · rw [pairingPerm_apply_of_dangling k5Pairing j _ hd]
    rcases j with ⟨j, hj⟩
    rcases j with _ | _ | j
    · change ball21ToFin5 (fin5ToBall21 (fin5Cycle0 (ball21ToFin5 (fin5ToBall21 k)))) = _
      simp [ball21ToFin5_fin5ToBall21, fin5Perm]
    · change ball21ToFin5 (fin5ToBall21 (fin5Cycle1 (ball21ToFin5 (fin5ToBall21 k)))) = _
      simp [ball21ToFin5_fin5ToBall21, fin5Perm]
    · omega
  · have hstep := pairingPerm_apply_of_not_dangling k5Pairing j (fin5ToBall21 k) hd
    have hcancel : ∀ i : Fin 2, FreeGroup.mk [(i, false), (i, true)] = 1 := fun i ↦ by
      rw [← List.singleton_append, ← FreeGroup.mul_mk]; exact mul_mk_eq_one_cancel i false
    rw [isDangling_fin5ToBall21_iff] at hd
    rcases j with ⟨j, hj⟩
    rcases j with _ | _ | j
    · fin_cases k <;> dsimp only at hd hstep ⊢
      · have heq : pairingPerm k5Pairing 0 (fin5ToBall21 0) = v1 :=
          Subtype.ext (by simpa [fin5ToBall21, v0, v1] using hstep)
        change ball21ToFin5 (pairingPerm k5Pairing 0 (fin5ToBall21 0)) = fin5Perm 0 0
        rw [heq]; decide
      · exact absurd trivial hd
      · have heq : pairingPerm k5Pairing 0 (fin5ToBall21 2) = v0 :=
          Subtype.ext (by simpa [fin5ToBall21, v2, v0, hcancel] using hstep)
        change ball21ToFin5 (pairingPerm k5Pairing 0 (fin5ToBall21 2)) = fin5Perm 0 2
        rw [heq]; decide
      · exact absurd trivial hd
      · exact absurd trivial hd
    · fin_cases k <;> dsimp only at hd hstep ⊢
      · have heq : pairingPerm k5Pairing 1 (fin5ToBall21 0) = v3 :=
          Subtype.ext (by simpa [fin5ToBall21, v0, v3] using hstep)
        change ball21ToFin5 (pairingPerm k5Pairing 1 (fin5ToBall21 0)) = fin5Perm 1 0
        rw [heq]; decide
      · exact absurd trivial hd
      · exact absurd trivial hd
      · exact absurd trivial hd
      · have heq : pairingPerm k5Pairing 1 (fin5ToBall21 4) = v0 :=
          Subtype.ext (by simpa [fin5ToBall21, v4, v0, hcancel] using hstep)
        change ball21ToFin5 (pairingPerm k5Pairing 1 (fin5ToBall21 4)) = fin5Perm 1 4
        rw [heq]; decide
    · omega

private lemma ball21ToFin5_pairingPerm (j : Fin 2) (u : ballTree 2 1) :
    ball21ToFin5 (pairingPerm k5Pairing j u) = fin5Perm j (ball21ToFin5 u) := by
  conv_lhs => rw [← fin5ToBall21_ball21ToFin5 u]
  exact ball21ToFin5_pairingPerm_aux j (ball21ToFin5 u)

private lemma ball21ToFin5_pairingPerm_symm (j : Fin 2) (u : ballTree 2 1) :
    ball21ToFin5 ((pairingPerm k5Pairing j)⁻¹ u) = (fin5Perm j)⁻¹ (ball21ToFin5 u) := by
  apply (fin5Perm j).injective; rw [← ball21ToFin5_pairingPerm]; simp

private lemma ball21ToFin5_tgt (e : ballTree 2 1 × (Fin 2 × Bool)) :
    ball21ToFin5 ((pairingGraph 2 1 k5Pairing).tgt e) =
      (cond e.2.2 (fin5Perm e.2.1) (fin5Perm e.2.1)⁻¹) (ball21ToFin5 e.1) := by
  rw [pairingGraph_tgt]
  cases e.2.2
  · exact ball21ToFin5_pairingPerm_symm e.2.1 e.1
  · exact ball21ToFin5_pairingPerm e.2.1 e.1

private lemma fin5Perm_step_ne_self :
    ∀ (x : Fin 5) (jb : Fin 2 × Bool),
      (cond jb.2 (fin5Perm jb.1) (fin5Perm jb.1)⁻¹) x ≠ x := by decide

private lemma fin5Perm_step_inj :
    ∀ (x : Fin 5) (jb₁ jb₂ : Fin 2 × Bool),
      (cond jb₁.2 (fin5Perm jb₁.1) (fin5Perm jb₁.1)⁻¹) x =
        (cond jb₂.2 (fin5Perm jb₂.1) (fin5Perm jb₂.1)⁻¹) x → jb₁ = jb₂ := by decide

/-- The `K_5` pairing `k5Pairing` is not `(1, 1)`-bad: `pairingGraph 2 1 k5Pairing` contains no
simple closed loop of length at most `2`. -/
theorem not_isBad_k5Pairing : ¬ IsBad 2 1 1 (⟨1, by simp⟩ : ballTree 2 1) k5Pairing := by
  change ¬ IsBad 2 1 1 v0 k5Pairing
  rw [isBad_iff]
  rintro ⟨v, c, hc_simp, hc_len, -⟩
  obtain ⟨hc_pos, hc_red, -, -⟩ := (isSimpleLoop_iff _ _).1 hc_simp
  cases c with
  | nil => simp at hc_pos
  | cons p e₂ =>
    cases p with
    | nil =>
      have hs : e₂.1.1 = v := by simpa [pairingGraph_src] using e₂.2.1
      have h := congrArg ball21ToFin5 e₂.2.2
      rw [ball21ToFin5_tgt, hs] at h
      exact fin5Perm_step_ne_self (ball21ToFin5 v) e₂.1.2 h
    | cons q e₁ =>
      cases q with
      | nil =>
        have hrev : e₂.1 ≠ (pairingGraph 2 1 k5Pairing).rev e₁.1 :=
          ((SerreGraph.Path.isReduced_cons_cons _ _ _ _).mp hc_red).2
        have hsrc1 : e₁.1.1 = v := by simpa [pairingGraph_src] using e₁.2.1
        have hsrc2 : e₂.1.1 = (pairingGraph 2 1 k5Pairing).tgt e₁.1 := by
          have h1 : (pairingGraph 2 1 k5Pairing).src e₂.1 = e₂.1.1 := pairingGraph_src _ _ _ _
          exact h1.symm.trans (e₂.2.1.trans e₁.2.2.symm)
        have hrev_src : ((pairingGraph 2 1 k5Pairing).rev e₁.1).1 =
            (pairingGraph 2 1 k5Pairing).tgt e₁.1 := by
          rw [pairingGraph_rev, pairingGraph_tgt]
        have hrev_tgt : (pairingGraph 2 1 k5Pairing).tgt
            ((pairingGraph 2 1 k5Pairing).rev e₁.1) = v := by
          rw [SerreGraph.tgt_rev, pairingGraph_src, hsrc1]
        have heq_t : ball21ToFin5 ((pairingGraph 2 1 k5Pairing).tgt e₂.1) =
            ball21ToFin5 ((pairingGraph 2 1 k5Pairing).tgt
              ((pairingGraph 2 1 k5Pairing).rev e₁.1)) := by
          rw [e₂.2.2, hrev_tgt]
        rw [ball21ToFin5_tgt, ball21ToFin5_tgt, hsrc2, hrev_src] at heq_t
        have hjb := fin5Perm_step_inj (ball21ToFin5 ((pairingGraph 2 1 k5Pairing).tgt e₁.1))
          e₂.1.2 ((pairingGraph 2 1 k5Pairing).rev e₁.1).2 heq_t
        exact hrev (Prod.ext (hsrc2.trans hrev_src.symm) hjb)
      | cons _ _ =>
        simp only [Quiver.Path.length_cons] at hc_len; omega

/-- Although `k5Pairing` is not `(1, 1)`-bad, its unit ball around `1` contains a triangle
(simple closed loop of length `3`), showing that the unit ball is not a tree. -/
theorem exists_triangle_in_unit_ball_k5Pairing :
    ∃ (v : ballTree 2 1) (c : (pairingGraph 2 1 k5Pairing).Path v v),
      IsSimpleLoop (pairingGraph 2 1 k5Pairing) c ∧ c.length = 3 ∧
        ∀ w ∈ pathVerticesInit (pairingGraph 2 1 k5Pairing) c,
          (pairingGraph 2 1 k5Pairing).dist (⟨1, by simp⟩ : ballTree 2 1) w ≤ 1 := by
  have ht1 : (pairingGraph 2 1 k5Pairing).tgt (v0, (0, true)) = v1 := by
    apply ball21ToFin5_injective; rw [ball21ToFin5_tgt]; decide
  have ht2 : (pairingGraph 2 1 k5Pairing).tgt (v1, (1, true)) = v2 := by
    apply ball21ToFin5_injective; rw [ball21ToFin5_tgt]; decide
  have ht3 : (pairingGraph 2 1 k5Pairing).tgt (v2, (0, true)) = v0 := by
    apply ball21ToFin5_injective; rw [ball21ToFin5_tgt]; decide
  let d₁ : @Quiver.Hom (pairingGraph 2 1 k5Pairing).V (pairingGraph 2 1 k5Pairing).toQuiver
      v0 v1 := ⟨(v0, (0, true)), rfl, ht1⟩
  let d₂ : @Quiver.Hom (pairingGraph 2 1 k5Pairing).V (pairingGraph 2 1 k5Pairing).toQuiver
      v1 v2 := ⟨(v1, (1, true)), rfl, ht2⟩
  let d₃ : @Quiver.Hom (pairingGraph 2 1 k5Pairing).V (pairingGraph 2 1 k5Pairing).toQuiver
      v2 v0 := ⟨(v2, (0, true)), rfl, ht3⟩
  let c : (pairingGraph 2 1 k5Pairing).Path v0 v0 := ((Quiver.Path.nil.cons d₁).cons d₂).cons d₃
  have hv01 : v0 ≠ v1 := fun h ↦ by
    have h0 := congrArg ball21ToFin5 h; simp [ball21ToFin5, v0, v1] at h0
  have hv02 : v0 ≠ v2 := fun h ↦ by
    have h0 := congrArg ball21ToFin5 h; simp [ball21ToFin5, v0, v2] at h0
  have hv12 : v1 ≠ v2 := fun h ↦ by
    have h0 := congrArg ball21ToFin5 h; simp [ball21ToFin5, v1, v2] at h0
  have hred : SerreGraph.Path.IsReduced (pairingGraph 2 1 k5Pairing) c := by
    rw [SerreGraph.Path.isReduced_cons_cons, SerreGraph.Path.isReduced_cons_cons]
    refine ⟨⟨SerreGraph.Path.isReduced_toPath _ _, ?_⟩, ?_⟩ <;>
      · intro h; have h2 := congrArg (fun e ↦ e.2) h
        rw [pairingGraph_rev] at h2; dsimp only [d₁, d₂, d₃] at h2; simp at h2
  have hverts_eq : pathVerticesInit (pairingGraph 2 1 k5Pairing) c = [v0, v1, v2] := by simp [c]
  have hverts_nd : (pathVerticesInit (pairingGraph 2 1 k5Pairing) c).Nodup := by
    rw [hverts_eq, List.nodup_cons, List.nodup_cons]; simp [hv01, hv02, hv12]
  have hedges_eq : (SerreGraph.Path.darts (pairingGraph 2 1 k5Pairing) c).map
      (pairingGraph 2 1 k5Pairing).edge =
      [(pairingGraph 2 1 k5Pairing).edge d₁.1, (pairingGraph 2 1 k5Pairing).edge d₂.1,
       (pairingGraph 2 1 k5Pairing).edge d₃.1] := by simp [c]
  have hedges_nd : ((SerreGraph.Path.darts (pairingGraph 2 1 k5Pairing) c).map
      (pairingGraph 2 1 k5Pairing).edge).Nodup := by
    rw [hedges_eq, List.nodup_cons, List.nodup_cons]
    simp only [List.nodup_singleton, List.mem_cons, List.not_mem_nil, or_false, not_or, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [SerreGraph.edge_eq_iff, pairingGraph_rev]; rintro (h | h)
      · exact hv01 (congrArg Prod.fst h)
      · have h2 := congrArg (fun e ↦ e.2) h; dsimp only [d₁, d₂] at h2; simp at h2
    · rw [SerreGraph.edge_eq_iff, pairingGraph_rev]; rintro (h | h)
      · exact hv02 (congrArg Prod.fst h)
      · have h2 := congrArg (fun e ↦ e.2) h; dsimp only [d₁, d₃] at h2; simp at h2
    · rw [SerreGraph.edge_eq_iff, pairingGraph_rev]; rintro (h | h)
      · exact hv12 (congrArg Prod.fst h)
      · have h2 := congrArg (fun e ↦ e.2) h; dsimp only [d₂, d₃] at h2; simp at h2
  refine ⟨v0, c, ⟨by simp [c], hred, hedges_nd, hverts_nd⟩, rfl, fun w hw ↦ ?_⟩
  rw [hverts_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  change (pairingGraph 2 1 k5Pairing).dist v0 w ≤ 1
  rcases hw with rfl | rfl | rfl
  · rw [SerreGraph.dist_self]; omega
  · exact (SerreGraph.dist_le_length d₁.toPath).trans (by simp)
  · exact (SerreGraph.dist_le_length (Quiver.reverse d₃).toPath).trans (by simp)

private lemma pathVerticesInit_eq_map_src (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    pathVerticesInit Γ p = (SerreGraph.Path.darts Γ p).map Γ.src := by
  induction p with | nil => simp | cons p e ih => simp [ih, e.2.1]

private lemma head_pathVerticesInit_eq_start (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b)
    (hp : 1 ≤ p.length) :
    (pathVerticesInit Γ p)[0]'(by rw [length_pathVerticesInit]; exact hp) = a := by
  induction p with
  | nil => simp at hp
  | @cons c d p e ih =>
    cases p with
    | nil => simp
    | cons p f =>
      simp only [pathVerticesInit_cons]; rw [List.getElem_append_left (by simp)]; exact ih (by simp)

private lemma darts_getElem_tgt_lt (Γ : SerreGraph) {u : Γ.V} :
    ∀ {b : Γ.V} (p : Γ.Path u b) {k : ℕ} (hk : k < p.length) (hlt : k + 1 < p.length),
      Γ.tgt ((SerreGraph.Path.darts Γ p)[k]'(by rw [SerreGraph.Path.length_darts]; exact hk)) =
        (pathVerticesInit Γ p)[k + 1]'(by rw [length_pathVerticesInit]; exact hlt)
  | _, .nil, _, hk, _ => by simp at hk
  | _, .cons p e, k, hk, hlt => by
    simp only [Quiver.Path.length_cons] at hlt hk
    rcases Nat.lt_or_eq_of_le (show k + 1 ≤ p.length by omega) with hlt' | heq'
    · simp only [SerreGraph.Path.darts_cons, pathVerticesInit_cons]
      rw [List.getElem_append_left (by rw [SerreGraph.Path.length_darts]; omega),
        darts_getElem_tgt_lt Γ p (by omega) hlt',
        List.getElem_append_left (by rw [length_pathVerticesInit]; omega)]
    · cases p with
      | nil => simp at heq'
      | cons p f =>
        have hk_eq : k = p.length := by simp at heq'; omega
        have hq : (SerreGraph.Path.darts Γ ((p.cons f).cons e))[k]? = some f.1 := by
          rw [SerreGraph.Path.darts_cons, List.getElem?_append_left
            (by rw [SerreGraph.Path.length_darts]; simp; omega), SerreGraph.Path.darts_cons,
            List.getElem?_append_right (by rw [SerreGraph.Path.length_darts]; omega)]
          simp [SerreGraph.Path.length_darts, hk_eq]
        have hr : (pathVerticesInit Γ ((p.cons f).cons e))[k + 1]? = some (Γ.tgt f.1) := by
          rw [pathVerticesInit_cons, List.getElem?_append_right
            (by rw [length_pathVerticesInit, Quiver.Path.length_cons]; omega)]
          simp [length_pathVerticesInit, hk_eq, f.2.2]
        have h1 : (SerreGraph.Path.darts Γ ((p.cons f).cons e))[k]'(by
            rw [SerreGraph.Path.length_darts]; simp; omega) = f.1 := by
          rw [← Option.some_inj, ← List.getElem?_eq_getElem]; exact hq
        have h2 : (pathVerticesInit Γ ((p.cons f).cons e))[k + 1]'(by
            rw [length_pathVerticesInit]; simp; omega) = Γ.tgt f.1 := by
          rw [← Option.some_inj, ← List.getElem?_eq_getElem]; exact hr
        rw [h1, h2]

private lemma darts_getElem_endpoints (Γ : SerreGraph) {u : Γ.V} (p : Γ.Path u u)
    (hp : 1 ≤ p.length) (k : ℕ) (hk : k < p.length) :
    Γ.src ((SerreGraph.Path.darts Γ p)[k]'(by rw [SerreGraph.Path.length_darts]; exact hk)) =
      (pathVerticesInit Γ p)[k]'(by rw [length_pathVerticesInit]; exact hk) ∧
    Γ.tgt ((SerreGraph.Path.darts Γ p)[k]'(by rw [SerreGraph.Path.length_darts]; exact hk)) =
      (pathVerticesInit Γ p)[(k + 1) % p.length]'(by
        rw [length_pathVerticesInit]; exact Nat.mod_lt _ hp) := by
  have hsrc : Γ.src ((SerreGraph.Path.darts Γ p)[k]'(by
      rw [SerreGraph.Path.length_darts]; exact hk)) =
      (pathVerticesInit Γ p)[k]'(by rw [length_pathVerticesInit]; exact hk) := by
    have hmap := congrArg (fun L : List Γ.V ↦ L[k]?) (pathVerticesInit_eq_map_src Γ p)
    simp only [List.getElem?_map,
      List.getElem?_eq_getElem (by rw [length_pathVerticesInit]; exact hk),
      List.getElem?_eq_getElem (by rw [SerreGraph.Path.length_darts]; exact hk),
      Option.map_some, Option.some.injEq] at hmap
    exact hmap.symm
  refine ⟨hsrc, ?_⟩
  rcases Nat.lt_or_eq_of_le (show k + 1 ≤ p.length by omega) with hlt | heq
  · have hmod : (k + 1) % p.length = k + 1 := Nat.mod_eq_of_lt hlt
    simp only [hmod]; exact darts_getElem_tgt_lt Γ p hk hlt
  · have hmod : (k + 1) % p.length = 0 := by rw [heq, Nat.mod_self]
    simp only [hmod, head_pathVerticesInit_eq_start Γ p hp]
    cases p with
    | nil => simp at hp
    | cons p e =>
      simp only [Quiver.Path.length_cons] at heq
      have hk_eq : k = p.length := by omega
      simp only [SerreGraph.Path.darts_cons]
      rw [List.getElem_append_right (by rw [SerreGraph.Path.length_darts]; omega)]
      simp [SerreGraph.Path.length_darts, hk_eq, e.2.2]

private lemma dist_le_of_mem_pathVerticesInit_bridge {Γ : SerreGraph} {α a b : Γ.V} {m : ℕ}
    (γ₁ : Γ.Path α a) (e : Quiver.Hom a b) (γ₂ : Γ.Path α b)
    (h₁ : γ₁.length ≤ m) (h₂ : γ₂.length ≤ m)
    {w : Γ.V} (hw : w ∈ pathVerticesInit Γ ((γ₁.cons e).comp γ₂.reverse)) :
    Γ.dist α w ≤ m := by
  simp only [pathVerticesInit_comp, pathVerticesInit_cons, List.mem_append,
    List.mem_singleton] at hw
  rcases hw with (hw1 | rfl) | hw2
  · exact (dist_le_length_of_mem_pathVerticesInit Γ γ₁ hw1).1.trans h₁
  · exact (SerreGraph.dist_le_length γ₁).trans h₁
  · rw [pathVerticesInit_eq_map_src, SerreGraph.Path.darts_reverse, List.mem_map] at hw2
    obtain ⟨d, hd_rev, rfl⟩ := hw2
    rw [List.mem_map] at hd_rev
    obtain ⟨d', hd'_rev, rfl⟩ := hd_rev
    rw [List.mem_reverse] at hd'_rev
    obtain ⟨p₁, p₂, hp⟩ := SerreGraph.Path.exists_eq_cons_comp_of_mem_darts Γ γ₂ hd'_rev
    have hlen : (p₁.cons (Γ.dart d')).length ≤ γ₂.length := by
      rw [hp, Quiver.Path.length_comp]; omega
    rw [SerreGraph.src_rev]
    exact (SerreGraph.dist_le_length (p₁.cons (Γ.dart d'))).trans (hlen.trans h₂)

private lemma reduce_bridge_eq_nil {Γ : SerreGraph} {α a b : Γ.V} {m : ℕ}
    (hno : ¬ ∃ (v : Γ.V) (c : Γ.Path v v),
      IsSimpleLoop Γ c ∧ c.length ≤ 2 * m + 1 ∧
        ∀ w ∈ pathVerticesInit Γ c, Γ.dist α w ≤ m)
    (γ₁ : Γ.Path α a) (e : Quiver.Hom a b) (γ₂ : Γ.Path α b)
    (h₁ : γ₁.length ≤ m) (h₂ : γ₂.length ≤ m) :
    SerreGraph.Path.reduce Γ ((γ₁.cons e).comp γ₂.reverse) = Quiver.Path.nil := by
  by_contra hne
  have hpos : 1 ≤ (SerreGraph.Path.reduce Γ ((γ₁.cons e).comp γ₂.reverse)).length := by
    cases h : SerreGraph.Path.reduce Γ ((γ₁.cons e).comp γ₂.reverse) with
    | nil => exact absurd h hne
    | cons _ _ => simp
  obtain ⟨v', c', hc's, hc'l, -, hc'v⟩ := exists_simpleLoop_of_isReduced Γ _
    (SerreGraph.Path.reduce Γ ((γ₁.cons e).comp γ₂.reverse)) rfl hpos
    (SerreGraph.Path.isReduced_reduce Γ _)
  have hlen_r : ((γ₁.cons e).comp γ₂.reverse).length ≤ 2 * m + 1 := by
    rw [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_reverse]; omega
  refine hno ⟨v', c', hc's,
    hc'l.trans ((SerreGraph.Path.length_reduce_le Γ _).trans hlen_r), fun z hz ↦ ?_⟩
  have hz_q := hc'v z hz
  rw [pathVerticesInit_eq_map_src, List.mem_map] at hz_q
  obtain ⟨dz, hdz_q, rfl⟩ := hz_q
  have hdz_r : dz ∈ SerreGraph.Path.darts Γ ((γ₁.cons e).comp γ₂.reverse) :=
    (SerreGraph.Path.darts_reduce_sublist Γ _).mem hdz_q
  have hz_r : Γ.src dz ∈ pathVerticesInit Γ ((γ₁.cons e).comp γ₂.reverse) := by
    rw [pathVerticesInit_eq_map_src]; exact List.mem_map_of_mem hdz_r
  exact dist_le_of_mem_pathVerticesInit_bridge γ₁ e γ₂ h₁ h₂ hz_r

private lemma reduce_cons_comp_reverse_eq_nil {Γ : SerreGraph} {α a b : Γ.V}
    {γ₁ : Γ.Path α a} {e : Quiver.Hom a b} {γ₂ : Γ.Path α b}
    (hγ₂ : SerreGraph.Path.IsReduced Γ γ₂)
    (hnil : SerreGraph.Path.reduce Γ ((γ₁.cons e).comp γ₂.reverse) = Quiver.Path.nil) :
    SerreGraph.Path.reduce Γ (γ₁.cons e) = γ₂ := by
  calc SerreGraph.Path.reduce Γ (γ₁.cons e)
      = SerreGraph.Path.reduce Γ ((γ₁.cons e).comp (γ₂.reverse.comp γ₂)) := by
          rw [← SerreGraph.Path.reduce_comp_reduce_right, SerreGraph.Path.reduce_reverse_comp,
            Quiver.Path.comp_nil]
    _ = SerreGraph.Path.reduce Γ (((γ₁.cons e).comp γ₂.reverse).comp γ₂) := by
          rw [Quiver.Path.comp_assoc]
    _ = SerreGraph.Path.reduce Γ ((SerreGraph.Path.reduce Γ
          ((γ₁.cons e).comp γ₂.reverse)).comp γ₂) := by
          rw [SerreGraph.Path.reduce_comp_reduce_left]
    _ = SerreGraph.Path.reduce Γ (Quiver.Path.nil.comp γ₂) := by rw [hnil]
    _ = γ₂ := by rw [Quiver.Path.nil_comp, SerreGraph.Path.reduce_eq_self_of_isReduced Γ _ hγ₂]

private lemma isReduced_cons_of_reduce_eq_ge {Γ : SerreGraph} {α a b : Γ.V}
    (γ₁ : Γ.Path α a) (e : Quiver.Hom a b) (γ₂ : Γ.Path α b)
    (hγ₁ : SerreGraph.Path.IsReduced Γ γ₁)
    (hred : SerreGraph.Path.reduce Γ (γ₁.cons e) = γ₂) (hle : γ₁.length ≤ γ₂.length) :
    SerreGraph.Path.IsReduced Γ (γ₁.cons e) := by
  by_contra hnot
  cases γ₁ with
  | nil => exact hnot (SerreGraph.Path.isReduced_toPath Γ e)
  | cons s f =>
    have hf : e.1 = Γ.rev f.1 := by
      by_contra hne
      exact hnot ((SerreGraph.Path.isReduced_cons_cons _ _ _ _).mpr ⟨hγ₁, hne⟩)
    have hb : b = Γ.src f.1 := by
      calc b = Γ.tgt e.1 := e.2.2.symm
        _ = Γ.tgt (Γ.rev f.1) := by rw [hf]
        _ = Γ.src f.1 := Γ.tgt_rev f.1
    rw [f.2.1] at hb; subst hb
    have heq : e = Quiver.reverse f := Subtype.ext (hf.trans (Γ.reverse_val f).symm)
    subst heq; rw [SerreGraph.Path.reduce_backtrack] at hred
    have hlen := hred ▸ SerreGraph.Path.length_reduce_le Γ s
    simp only [Quiver.Path.length_cons] at hle; omega

private lemma isAcyclic_ball_of_no_simpleLoop_aux (Γ : SerreGraph) (α : Γ.V) (m : ℕ)
    (hconn : ∀ w : Γ.V, Nonempty (Γ.Path α w))
    (hno : ¬ ∃ (v : Γ.V) (c : Γ.Path v v),
      IsSimpleLoop Γ c ∧ c.length ≤ 2 * m + 1 ∧
        ∀ w ∈ pathVerticesInit Γ c, Γ.dist α w ≤ m)
    {u : Γ.V} (p : Γ.Path u u) (hp_red : SerreGraph.Path.IsReduced Γ p)
    (hp_ball : ∀ w ∈ pathVerticesInit Γ p, Γ.dist α w ≤ m) :
    p = Quiver.Path.nil := by
  by_contra hp_ne
  have hp_pos : 1 ≤ p.length := by
    cases p with | nil => exact absurd rfl hp_ne | cons _ _ => simp
  obtain ⟨v, c, hc_simp, -, -, hc_verts⟩ :=
    exists_simpleLoop_of_isReduced Γ p.length p rfl hp_pos hp_red
  have hc_ball : ∀ w ∈ pathVerticesInit Γ c, Γ.dist α w ≤ m := fun w hw ↦ hp_ball w (hc_verts w hw)
  obtain ⟨hc_pos, -, hc_edges_nd, -⟩ := (isSimpleLoop_iff _ _).1 hc_simp
  by_cases hlen1 : c.length ≤ 1
  · exact hno ⟨v, c, hc_simp, hlen1.trans (by omega), hc_ball⟩
  · have hc_ge2 : 2 ≤ c.length := by omega
    let L := pathVerticesInit Γ c
    let D := SerreGraph.Path.darts Γ c
    have hL_len : L.length = c.length := length_pathVerticesInit Γ c
    have hD_len : D.length = c.length := SerreGraph.Path.length_darts Γ c
    let distAt : Fin c.length → ℕ := fun i ↦ Γ.dist α (L[i.1]'(by rw [hL_len]; exact i.2))
    obtain ⟨i₀, -, hi₀_max⟩ :=
      Finset.exists_max_image Finset.univ distAt ⟨⟨0, hc_pos⟩, Finset.mem_univ _⟩
    let i_prev : Fin c.length := ⟨(i₀.1 + c.length - 1) % c.length, Nat.mod_lt _ hc_pos⟩
    let i_next : Fin c.length := ⟨(i₀.1 + 1) % c.length, Nat.mod_lt _ hc_pos⟩
    have hprev_succ : (i_prev.1 + 1) % c.length = i₀.1 := by
      dsimp only [i_prev]
      rcases eq_or_ne i₀.1 0 with h0' | hne0
      · rw [h0', Nat.zero_add, Nat.mod_eq_of_lt (show c.length - 1 < c.length by omega),
          show c.length - 1 + 1 = c.length by omega, Nat.mod_self]
      · have h1 : (i₀.1 + c.length - 1) % c.length = i₀.1 - 1 := by
          rw [show i₀.1 + c.length - 1 = (i₀.1 - 1) + c.length by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (show i₀.1 - 1 < c.length by omega)
        rw [h1, show i₀.1 - 1 + 1 = i₀.1 by omega]; exact Nat.mod_eq_of_lt i₀.2
    have hprev_ne : i_prev.1 ≠ i₀.1 := by
      intro heq
      have h1 : (i_prev.1 + 1) % c.length = (i₀.1 + 1) % c.length :=
        congrArg (fun x ↦ (x + 1) % c.length) heq
      rw [hprev_succ] at h1
      rcases Nat.lt_or_eq_of_le (show i₀.1 + 1 ≤ c.length by omega) with hlt | heq2
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · rw [heq2, Nat.mod_self] at h1; omega
    let w_prev := L[i_prev.1]'(by rw [hL_len]; exact i_prev.2)
    let w₀ := L[i₀.1]'(by rw [hL_len]; exact i₀.2)
    let w_next := L[i_next.1]'(by rw [hL_len]; exact i_next.2)
    let e_in := D[i_prev.1]'(by rw [hD_len]; exact i_prev.2)
    let e_out := D[i₀.1]'(by rw [hD_len]; exact i₀.2)
    have hin_ep := darts_getElem_endpoints Γ c hc_pos i_prev.1 i_prev.2
    have hout_ep := darts_getElem_endpoints Γ c hc_pos i₀.1 i₀.2
    have hedge_ne : Γ.edge e_in ≠ Γ.edge e_out := by
      have hinj := List.nodup_iff_injective_getElem.mp hc_edges_nd
      intro heq
      have heq' : (D.map Γ.edge)[i_prev.1]'(by rw [List.length_map, hD_len]; exact i_prev.2) =
          (D.map Γ.edge)[i₀.1]'(by rw [List.length_map, hD_len]; exact i₀.2) := by simpa using heq
      have hfin : (⟨i_prev.1, by rw [List.length_map, hD_len]; exact i_prev.2⟩ :
          Fin (D.map Γ.edge).length) =
          ⟨i₀.1, by rw [List.length_map, hD_len]; exact i₀.2⟩ := hinj heq'
      exact hprev_ne (congrArg (Fin.val : Fin (D.map Γ.edge).length → ℕ) hfin)
    let mkRed (w : Γ.V) :=
      SerreGraph.Path.reduce Γ (SerreGraph.exists_length_eq_dist (hconn w)).choose
    have mkRed_len (w : Γ.V) : (mkRed w).length = Γ.dist α w := by
      dsimp only [mkRed]
      have h1 := SerreGraph.dist_le_length
        (SerreGraph.Path.reduce Γ (SerreGraph.exists_length_eq_dist (hconn w)).choose)
      have h2 := SerreGraph.Path.length_reduce_le Γ
        (SerreGraph.exists_length_eq_dist (hconn w)).choose
      have h3 := (SerreGraph.exists_length_eq_dist (hconn w)).choose_spec
      omega
    have mkRed_red (w : Γ.V) : SerreGraph.Path.IsReduced Γ (mkRed w) :=
      SerreGraph.Path.isReduced_reduce Γ _
    let γ_prev := mkRed w_prev
    let γ₀ := mkRed w₀
    let γ_next := mkRed w_next
    have hle_prev : γ_prev.length ≤ γ₀.length := by
      rw [mkRed_len, mkRed_len]; exact hi₀_max i_prev (Finset.mem_univ _)
    have hle_next : γ_next.length ≤ γ₀.length := by
      rw [mkRed_len, mkRed_len]; exact hi₀_max i_next (Finset.mem_univ _)
    have hm_prev : γ_prev.length ≤ m :=
      (mkRed_len w_prev).symm ▸ hc_ball w_prev (List.getElem_mem _)
    have hm₀ : γ₀.length ≤ m := (mkRed_len w₀).symm ▸ hc_ball w₀ (List.getElem_mem _)
    have hm_next : γ_next.length ≤ m :=
      (mkRed_len w_next).symm ▸ hc_ball w_next (List.getElem_mem _)
    let d_in : Quiver.Hom w_prev w₀ :=
      ⟨e_in, hin_ep.1, by simpa only [hprev_succ] using hin_ep.2⟩
    let d_out : Quiver.Hom w₀ w_next := ⟨e_out, hout_ep.1, hout_ep.2⟩
    have hred_in : SerreGraph.Path.reduce Γ (γ_prev.cons d_in) = γ₀ :=
      reduce_cons_comp_reverse_eq_nil (mkRed_red w₀)
        (reduce_bridge_eq_nil hno γ_prev d_in γ₀ hm_prev hm₀)
    have hred_out : SerreGraph.Path.reduce Γ (γ₀.cons d_out) = γ_next :=
      reduce_cons_comp_reverse_eq_nil (mkRed_red w_next)
        (reduce_bridge_eq_nil hno γ₀ d_out γ_next hm₀ hm_next)
    have hred_prev_in : SerreGraph.Path.IsReduced Γ (γ_prev.cons d_in) :=
      isReduced_cons_of_reduce_eq_ge γ_prev d_in γ₀ (mkRed_red w_prev) hred_in hle_prev
    have hγ₀_eq : γ_prev.cons d_in = γ₀ := by
      rw [← SerreGraph.Path.reduce_eq_self_of_isReduced Γ _ hred_prev_in, hred_in]
    have hnot_out : ¬ SerreGraph.Path.IsReduced Γ (γ₀.cons d_out) := by
      intro hred_o
      have h_eq : γ₀.cons d_out = γ_next := by
        rw [← SerreGraph.Path.reduce_eq_self_of_isReduced Γ _ hred_o, hred_out]
      have hlen_eq : γ₀.length + 1 = γ_next.length := by
        simpa [Quiver.Path.length_cons] using congrArg Quiver.Path.length h_eq
      omega
    rw [← hγ₀_eq, SerreGraph.Path.isReduced_cons_cons] at hnot_out
    have hrev_eq : d_out.1 = Γ.rev d_in.1 := by
      by_contra hne; exact hnot_out ⟨hred_prev_in, hne⟩
    exact hedge_ne (by change Γ.edge d_in.1 = Γ.edge d_out.1; rw [hrev_eq, SerreGraph.edge_rev])

/-- Repaired local tree-ball lemma: if `pairingGraph ℓ r q` has no simple closed loop of length at
most `2 * m + 1` whose vertices all lie within distance `m` of `α`, then every closed reduced path
whose vertices all lie within distance `m` of `α` is `Quiver.Path.nil`. -/
theorem isAcyclic_ball_of_no_simpleLoop_le_two_mul_succ {ℓ r m : ℕ}
    {α : ballTree ℓ r} {q : Pairing ℓ r}
    (hno : ¬ ∃ (v : ballTree ℓ r) (c : (pairingGraph ℓ r q).Path v v),
      IsSimpleLoop (pairingGraph ℓ r q) c ∧ c.length ≤ 2 * m + 1 ∧
        ∀ w ∈ pathVerticesInit (pairingGraph ℓ r q) c, (pairingGraph ℓ r q).dist α w ≤ m)
    {u : ballTree ℓ r} (p : (pairingGraph ℓ r q).Path u u)
    (hp_red : SerreGraph.Path.IsReduced (pairingGraph ℓ r q) p)
    (hp_ball : ∀ w ∈ pathVerticesInit (pairingGraph ℓ r q) p,
      (pairingGraph ℓ r q).dist α w ≤ m) :
    p = Quiver.Path.nil :=
  isAcyclic_ball_of_no_simpleLoop_aux (pairingGraph ℓ r q) α m
    (pairingGraph_path_nonempty ℓ r q α) hno p hp_red hp_ball

end Step2LocalTreeBallCounterexample

section Step1BoundaryDistanceCounterexample

private lemma isReduced_replicate {ℓ : ℕ} (k : ℕ) (p : Fin ℓ × Bool) :
    FreeGroup.IsReduced (List.replicate k p) := by
  induction k with
  | zero => exact FreeGroup.IsReduced.nil
  | succ k ih =>
    cases k with
    | zero => exact FreeGroup.IsReduced.singleton
    | succ k =>
      rw [List.replicate_succ, List.replicate_succ, FreeGroup.isReduced_cons_cons]
      exact ⟨fun _ ↦ rfl, ih⟩

private lemma freeGroup_pow_of_eq_mk_replicate {ℓ : ℕ} (j : Fin ℓ) (k : ℕ) :
    (FreeGroup.of j) ^ k = FreeGroup.mk (List.replicate k (j, true)) := by
  induction k with
  | zero => simp [← FreeGroup.one_eq_mk]
  | succ k ih =>
    rw [pow_succ', ih, List.replicate_succ, ← List.singleton_append, ← FreeGroup.mul_mk]; rfl

private lemma freeGroup_inv_pow_eq_mk_replicate {ℓ : ℕ} (j : Fin ℓ) (k : ℕ) :
    (FreeGroup.of j)⁻¹ ^ k = FreeGroup.mk (List.replicate k (j, false)) := by
  induction k with
  | zero => simp [← FreeGroup.one_eq_mk]
  | succ k ih =>
    rw [pow_succ', ih, List.replicate_succ, ← List.singleton_append, ← FreeGroup.mul_mk]
    have hinv : FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ :=
      (FreeGroup.inv_mk_singleton (j, true)).symm
    rw [hinv]

private lemma toWord_pow_of {ℓ : ℕ} (j : Fin ℓ) (k : ℕ) :
    ((FreeGroup.of j) ^ k).toWord = List.replicate k (j, true) := by
  rw [freeGroup_pow_of_eq_mk_replicate, FreeGroup.toWord_mk,
    (isReduced_replicate k (j, true)).reduce_eq]

private lemma toWord_inv_pow_of {ℓ : ℕ} (j : Fin ℓ) (k : ℕ) :
    ((FreeGroup.of j)⁻¹ ^ k).toWord = List.replicate k (j, false) := by
  rw [freeGroup_inv_pow_eq_mk_replicate, FreeGroup.toWord_mk,
    (isReduced_replicate k (j, false)).reduce_eq]

/-- For any `2 ≤ ℓ` and `2 ≤ r`, the antipodal pairing `invPairing ℓ r` produces a length-`2`
simple closed loop wholly within `pairingGraph`-distance `1` of the boundary vertex
`α = (FreeGroup.of 0) ^ r` passing through `s = (FreeGroup.of 0)⁻¹ ^ r`, even though the
`cayleyTree` distance between `α` and `s` is `2 * r > 2 * 1`. -/
theorem exists_bad_pairing_boundary_cayley_dist_gt {ℓ r : ℕ} (hℓ : 2 ≤ ℓ) (hr : 2 ≤ r) :
    ∃ (α s : ballTree ℓ r) (q : Pairing ℓ r) (c : (pairingGraph ℓ r q).Path α α),
      α.1.toWord.length = r ∧ s.1.toWord.length = r ∧
        IsSimpleLoop (pairingGraph ℓ r q) c ∧ c.length = 2 ∧
        s ∈ pathVerticesInit (pairingGraph ℓ r q) c ∧
        (∀ w ∈ pathVerticesInit (pairingGraph ℓ r q) c, (pairingGraph ℓ r q).dist α w ≤ 1) ∧
        IsBad ℓ r 1 α q ∧
        (cayleyTree ℓ).dist α.1 s.1 = 2 * r ∧ 2 * 1 < (cayleyTree ℓ).dist α.1 s.1 := by
  let j₀ : Fin ℓ := ⟨0, by omega⟩
  let j₁ : Fin ℓ := ⟨1, by omega⟩
  have hj_ne : j₁ ≠ j₀ := by simp [j₀, j₁, Fin.ext_iff]
  let wα : FreeGroup (Fin ℓ) := (FreeGroup.of j₀) ^ r
  let ws : FreeGroup (Fin ℓ) := (FreeGroup.of j₀)⁻¹ ^ r
  have hwα : wα.toWord = List.replicate r (j₀, true) := toWord_pow_of j₀ r
  have hws : ws.toWord = List.replicate r (j₀, false) := toWord_inv_pow_of j₀ r
  have hwα_len : wα.toWord.length = r := by rw [hwα, List.length_replicate]
  have hws_len : ws.toWord.length = r := by rw [hws, List.length_replicate]
  let α : ballTree ℓ r := ⟨wα, hwα_len.le⟩
  let s : ballTree ℓ r := ⟨ws, hws_len.le⟩
  let q : Pairing ℓ r := invPairing ℓ r
  have hflip_α : flipGen ℓ wα = ws := by simp [wα, ws, map_pow]
  have hflip_s : flipGen ℓ ws = wα := by rw [← hflip_α, flipGen_flipGen]
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hd_α : isDangling ℓ r α j₀ true := by
    rw [isDangling_iff]
    refine ⟨hwα_len, ?_⟩
    change wα.toWord.getLast? ≠ some (j₀, false)
    rw [hwα, hr', List.replicate_succ', List.getLast?_append_of_ne_nil _ (by simp)]
    simp
  have hd_s : isDangling ℓ r s j₁ true := by
    rw [isDangling_iff]
    refine ⟨hws_len, ?_⟩
    change ws.toWord.getLast? ≠ some (j₁, false)
    rw [hws, hr', List.replicate_succ', List.getLast?_append_of_ne_nil _ (by simp)]
    simp [hj_ne.symm]
  have htgt1 : (pairingGraph ℓ r q).tgt (α, (j₀, true)) = s := by
    rw [pairingGraph_tgt, Bool.cond_true, pairingPerm_apply_of_dangling q j₀ α hd_α]
    apply Subtype.ext
    let a₀ : Dangling ℓ r j₀ true := ⟨α, hd_α⟩
    exact (invPairing_apply ℓ r j₀ a₀).trans hflip_α
  have htgt2 : (pairingGraph ℓ r q).tgt (s, (j₁, true)) = α := by
    rw [pairingGraph_tgt, Bool.cond_true, pairingPerm_apply_of_dangling q j₁ s hd_s]
    apply Subtype.ext
    let s₀ : Dangling ℓ r j₁ true := ⟨s, hd_s⟩
    exact (invPairing_apply ℓ r j₁ s₀).trans hflip_s
  let d₁ : @Quiver.Hom (pairingGraph ℓ r q).V (pairingGraph ℓ r q).toQuiver α s :=
    ⟨(α, (j₀, true)), rfl, htgt1⟩
  let d₂ : @Quiver.Hom (pairingGraph ℓ r q).V (pairingGraph ℓ r q).toQuiver s α :=
    ⟨(s, (j₁, true)), rfl, htgt2⟩
  let c : (pairingGraph ℓ r q).Path α α := (Quiver.Path.nil.cons d₁).cons d₂
  have hα_ne_s : α ≠ s := by
    intro h
    have hw := congrArg (fun x : ballTree ℓ r ↦ x.1.toWord) h
    change wα.toWord = ws.toWord at hw
    rw [hwα, hws, hr', List.replicate_succ, List.replicate_succ] at hw
    simp at hw
  have hc_red : SerreGraph.Path.IsReduced (pairingGraph ℓ r q) c := by
    rw [SerreGraph.Path.isReduced_cons_cons]
    refine ⟨SerreGraph.Path.isReduced_toPath _ _, ?_⟩
    intro h
    have hj := congrArg (fun e ↦ e.2.1) h
    rw [pairingGraph_rev] at hj
    exact hj_ne hj
  have hedges_eq : (SerreGraph.Path.darts (pairingGraph ℓ r q) c).map
      (pairingGraph ℓ r q).edge =
      [(pairingGraph ℓ r q).edge d₁.1, (pairingGraph ℓ r q).edge d₂.1] := by
    simp [c]
  have hc_edges : ((SerreGraph.Path.darts (pairingGraph ℓ r q) c).map
      (pairingGraph ℓ r q).edge).Nodup := by
    rw [hedges_eq, List.nodup_cons]
    simp only [List.nodup_singleton, List.mem_singleton, and_true]
    rw [SerreGraph.edge_eq_iff, pairingGraph_rev]
    rintro (h | h)
    · exact hα_ne_s (congrArg Prod.fst h)
    · exact hj_ne.symm (congrArg (fun e ↦ e.2.1) h)
  have hc_verts : (pathVerticesInit (pairingGraph ℓ r q) c).Nodup := by
    simp [c, hα_ne_s]
  have hc_simp : IsSimpleLoop (pairingGraph ℓ r q) c :=
    ⟨by simp [c], hc_red, hc_edges, hc_verts⟩
  have hball : ∀ w ∈ pathVerticesInit (pairingGraph ℓ r q) c,
      (pairingGraph ℓ r q).dist α w ≤ 1 := by
    intro w hw
    simp only [c, pathVerticesInit_cons, pathVerticesInit_nil, List.nil_append,
      List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [SerreGraph.dist_self (Γ := pairingGraph ℓ r q) α]; omega
    · exact (SerreGraph.dist_le_length d₁.toPath).trans (by simp)
  have hbad : IsBad ℓ r 1 α q :=
    (isBad_iff _ _ _ _ _).2 ⟨α, c, hc_simp, by simp [c], hball⟩
  have hcayley : (cayleyTree ℓ).dist α.1 s.1 = 2 * r := by
    rw [cayleyTree_dist]
    change (wα⁻¹ * ws).toWord.length = 2 * r
    have hmul : wα⁻¹ * ws = (FreeGroup.of j₀)⁻¹ ^ (2 * r) := by
      dsimp only [wα, ws]
      rw [← inv_pow, ← pow_add, two_mul]
    rw [hmul, toWord_inv_pow_of, List.length_replicate]
  exact ⟨α, s, q, c, hwα_len, hws_len, hc_simp, rfl, by simp [c], hball, hbad, hcayley, by omega⟩

/-- Repaired distance bound for `IsBad`: every vertex on the witnessing simple loop has
`pairingGraph`-distance at most `m` from `α`, and any two such vertices have `pairingGraph`-distance
at most `2 * m` from each other. -/
theorem forall_dist_le_two_mul_of_isBad {ℓ r m : ℕ} {α : ballTree ℓ r} {q : Pairing ℓ r}
    (hq : IsBad ℓ r m α q) :
    ∃ (v : ballTree ℓ r) (c : (pairingGraph ℓ r q).Path v v),
      IsSimpleLoop (pairingGraph ℓ r q) c ∧ c.length ≤ 2 * m ∧
        (∀ w ∈ pathVerticesInit (pairingGraph ℓ r q) c, (pairingGraph ℓ r q).dist α w ≤ m) ∧
        (∀ p ∈ pathVerticesInit (pairingGraph ℓ r q) c,
          ∀ s ∈ pathVerticesInit (pairingGraph ℓ r q) c,
            (pairingGraph ℓ r q).dist p s ≤ 2 * m) := by
  obtain ⟨v, c, hc_simp, hc_len, hc_dist⟩ := (isBad_iff _ _ _ _ _).1 hq
  refine ⟨v, c, hc_simp, hc_len, hc_dist, fun p hp s hs ↦ ?_⟩
  have htri := SerreGraph.dist_triangle (pairingGraph_path_nonempty ℓ r q p α)
    (pairingGraph_path_nonempty ℓ r q α s)
  rw [SerreGraph.dist_comm p α] at htri
  have hp_le := hc_dist p hp
  have hs_le := hc_dist s hs
  omega

end Step1BoundaryDistanceCounterexample

section Section3NestedTowerDirection

/-- Every finite-index subgroup `K` of `FreeGroup (Fin ℓ)` (`1 ≤ ℓ`) contains a nontrivial power
of the first generator `FreeGroup.of 0`. -/
theorem exists_pow_mem_ne_one_of_finiteIndex {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (K : Subgroup (FreeGroup (Fin ℓ))) [K.FiniteIndex] :
    ∃ k : ℕ, 1 ≤ k ∧
      (FreeGroup.of (⟨0, by omega⟩ : Fin ℓ)) ^ k ∈ K ∧
      (FreeGroup.of (⟨0, by omega⟩ : Fin ℓ)) ^ k ≠ 1 := by
  let g : FreeGroup (Fin ℓ) := FreeGroup.of ⟨0, by omega⟩
  let q : ℕ → FreeGroup (Fin ℓ) ⧸ K := fun n ↦ QuotientGroup.mk (g ^ n)
  obtain ⟨i, j, hij, hq⟩ := Finite.exists_ne_map_eq_of_infinite q
  have hdiff : ∀ {a b : ℕ}, a < b → q a = q b → g ^ (b - a) ∈ K := by
    intro a b hab hqab
    have hmem : (g ^ a)⁻¹ * g ^ b ∈ K := (QuotientGroup.eq).mp hqab
    have hpow : g ^ b = g ^ a * g ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
    rw [hpow, inv_mul_cancel_left] at hmem
    exact hmem
  have hne_one : ∀ k : ℕ, 1 ≤ k → g ^ k ≠ 1 := by
    intro k hk heq
    let φ : FreeGroup (Fin ℓ) →* Multiplicative ℤ :=
      FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
    have hφ : φ (g ^ k) = 1 := by rw [heq, map_one]
    have hval : φ (g ^ k) = Multiplicative.ofAdd (k : ℤ) := by
      rw [map_pow]
      change (FreeGroup.lift (fun _ : Fin ℓ ↦ Multiplicative.ofAdd (1 : ℤ))
        (FreeGroup.of ⟨0, by omega⟩)) ^ k = _
      rw [FreeGroup.lift_apply_of, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    rw [hval] at hφ
    have hk0 : (k : ℤ) = 0 := congrArg Multiplicative.toAdd hφ
    omega
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · exact ⟨j - i, by omega, hdiff hij' hq, hne_one (j - i) (by omega)⟩
  · exact ⟨i - j, by omega, hdiff hji' hq.symm, hne_one (i - j) (by omega)⟩

/-- An increasing (`Monotone`) sequence of subgroups of `FreeGroup (Fin ℓ)` (`1 ≤ ℓ`) whose initial
term `H 0` has finite index has intersection `H 0 ≠ ⊥` and therefore cannot satisfy Condition K
(`ConvergesToInfinity`). -/
theorem not_convergesToInfinity_of_monotone_finiteIndex {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {H : ℕ → Subgroup (FreeGroup (Fin ℓ))} (hmono : Monotone H) (hfin : (H 0).FiniteIndex) :
    (⨅ n, H n) = H 0 ∧ H 0 ≠ ⊥ ∧ ¬ ConvergesToInfinity H := by
  have hiInf : (⨅ n, H n) = H 0 :=
    le_antisymm (iInf_le H 0) (le_iInf fun n ↦ hmono (Nat.zero_le n))
  obtain ⟨k, -, hmem, hne⟩ := exists_pow_mem_ne_one_of_finiteIndex hℓ (H 0)
  have hne_bot : H 0 ≠ ⊥ := fun hbot ↦ hne (Subgroup.mem_bot.mp (hbot ▸ hmem))
  have hnotK : ¬ ConvergesToInfinity H :=
    fun hK ↦ hne_bot (hiInf ▸ iInf_eq_bot_of_convergesToInfinity hK)
  exact ⟨hiInf, hne_bot, hnotK⟩

end Section3NestedTowerDirection

end Papers.arxiv_2011_05770
