module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Longfei Gao, Omar Ghattas, and David Keyes, "Nonuniform 3D finite difference elastic wave
simulation on staggered grids", arXiv:2012.13863 (v1), https://arxiv.org/abs/2012.13863v1.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.SummationByParts.StaggeredGrid
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compatible Staggered Interpolation Operators and Rational-Ratio Nonconforming Interfaces

Formalization of the norm-compatible one-dimensional and two-dimensional staggered-grid
interpolation operators for rational lateral grid spacing ratios in Longfei Gao, Omar Ghattas, and
David Keyes, *"Nonuniform 3D finite difference elastic wave simulation on staggered grids"*,
`arXiv:2012.13863v1`.

## Main declarations

* **General cyclic stencil framework and periodic matrix realizations**: `staggeredCoord`,
  `int_emod_toNat_lt`, `evalCyclicMinus`, `evalCyclicMinus_shift`, `evalCyclicPlus`,
  `evalCyclicPlus_shift`, `extendPeriodic`, `cyclicTransferMinus`, `cyclicTransferPlus`,
  `isCompatibleTransfer_cyclicTransfer`, `cyclicTransferMinus_mulVec_eq_evalCyclicMinus`,
  `cyclicTransferPlus_mulVec_eq_evalCyclicPlus` (in `Papers.arxiv_2012_13863`).
* **Shift-equivariant bidirectional quadratic exactness (`deg ≤ 2`)**: `IsQuadExactMinus`,
  `IsQuadExactPlus`, `IsBidirectionalQuadExact`, `IsQuadExactMinus.evalCyclicMinus_poly`,
  `IsQuadExactPlus.evalCyclicPlus_poly`, `IsBidirectionalQuadExact.evalCyclicMinus_poly`,
  `IsBidirectionalQuadExact.evalCyclicPlus_poly`,
  `IsBidirectionalQuadExact.cyclicTransferMinus_mulVec_const`,
  `IsBidirectionalQuadExact.cyclicTransferPlus_mulVec_const`.
* **All twelve Appendix B staggered interpolation operators (`1:2`, `1:3`, `2:3`, `1:4`, `3:4`,
  and `2:3` alternative)**: `stencil12N`, `stencil12M`, `stencil13N`, `stencil13M`, `stencil23N`,
  `stencil23M`, `stencil14N`, `stencil14M`, `stencil34N`, `stencil34M`, `stencil23AltN`,
  `stencil23AltM`, shifted-cycle evaluation identities (`eval_stencil12N_two`,
  `eval_stencil12M_coord_alignment`, `eval_stencil13N_three`, `eval_stencil13M_one`,
  `eval_stencil23N_three`, `eval_stencil14N_four`, `eval_stencil34N_four`,
  `eval_stencil23AltN_three`), and bidirectional degree-`≤ 2` polynomial exactness theorems
  (`isBidirectionalQuadExact_stencil12N` through `stencil23AltM_poly_exact`).
* **2D Kronecker interface operators and non-uniqueness at ratio `2:3`**:
  `InterfaceTransfer1DPair` (`txzPlus`, `txzMinus`, `tyzPlus`, `tyzMinus`, `tzzPlus`, `tzzMinus`,
  `IsCompatible1D`, `isCompatibleTransfer_txz`, `isCompatibleTransfer_tyz`,
  `isCompatibleTransfer_tzz`, `horizontal_interface_sat_cancel`), `periodicInterfaceTransfer`,
  `isCompatible1D_periodicInterfaceTransfer`, `periodicInterfaceTransfer12`,
  `periodicInterfaceTransfer13`, `periodicInterfaceTransfer23`, `periodicInterfaceTransfer14`,
  `periodicInterfaceTransfer34`, `periodicInterfaceTransfer23Alt`,
  `cyclicTransferMinus_stencil23N_ne_alt`, `cyclicTransferMinus_stencil23M_ne_alt`,
  `stencil23_nonunique`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.13863v1`):

* Section 2.5:
  `\eqref{2D_interpolation_operators_construction}` (`InterfaceTransfer1DPair.txzPlus`, `txzMinus`,
  `tyzPlus`, `tyzMinus`, `tzzPlus`, `tzzMinus`), `\eqref{1D_interpolation_operators_properties}`
  (`isCompatibleTransfer_cyclicTransfer`, `InterfaceTransfer1DPair.IsCompatible1D`,
  `isCompatibleTransfer_txz`, `isCompatibleTransfer_tyz`, `isCompatibleTransfer_tzz`), and
  `\eqref{3D_discrete_energy_time_derivative_interface}`,
  `\eqref{3D_energy_conserving_illustration_Szz_Vz}` (`horizontal_interface_sat_cancel`).
* Appendix B:
  * `1:2` ratio: `\eqref{T_N_1_2}` (`stencil12N`, `eval_stencil12N_two`,
    `isBidirectionalQuadExact_stencil12N`, `stencil12N_poly_exact`) and `\eqref{T_M_1_2}`
    (`stencil12M`, `eval_stencil12M_coord_alignment`, `isBidirectionalQuadExact_stencil12M`,
    `stencil12M_poly_exact`).
  * `1:3` ratio: `\eqref{T_N_1_3}` (`stencil13N`, `eval_stencil13N_three`,
    `isBidirectionalQuadExact_stencil13N`, `stencil13N_poly_exact`) and `\eqref{T_M_1_3}`
    (`stencil13M`, `eval_stencil13M_one`, `isBidirectionalQuadExact_stencil13M`,
    `stencil13M_poly_exact`).
  * `2:3` ratio: `\eqref{T_N_2_3}` (`stencil23N`, `eval_stencil23N_three`,
    `isBidirectionalQuadExact_stencil23N`, `stencil23N_poly_exact`) and `\eqref{T_M_2_3}`
    (`stencil23M`, `isBidirectionalQuadExact_stencil23M`, `stencil23M_poly_exact`).
  * `1:4` ratio: `\eqref{T_N_1_4}` (`stencil14N`, `eval_stencil14N_four`,
    `isBidirectionalQuadExact_stencil14N`, `stencil14N_poly_exact`) and `\eqref{T_M_1_4}`
    (`stencil14M`, `isBidirectionalQuadExact_stencil14M`, `stencil14M_poly_exact`).
  * `3:4` ratio: `\eqref{T_N_3_4}` (`stencil34N`, `eval_stencil34N_four`,
    `isBidirectionalQuadExact_stencil34N`, `stencil34N_poly_exact`) and `\eqref{T_M_3_4}`
    (`stencil34M`, `isBidirectionalQuadExact_stencil34M`, `stencil34M_poly_exact`).
  * `2:3` alternative and non-uniqueness (lines 2351–2460): `\eqref{T_N_2_3_alternative}`
    (`stencil23AltN`, `eval_stencil23AltN_three`, `isBidirectionalQuadExact_stencil23AltN`,
    `stencil23AltN_poly_exact`), `\eqref{T_M_2_3_alternative}` (`stencil23AltM`,
    `isBidirectionalQuadExact_stencil23AltM`, `stencil23AltM_poly_exact`), and
    `stencil23_nonunique`.

## Formalization Notes

None. Formalization note on dual-grid index origin in `\eqref{T_M_1_2}`: in `\eqref{T_M_1_3}`,
`\eqref{T_M_2_3}`, `\eqref{T_M_1_4}`, `\eqref{T_M_3_4}`, and `\eqref{T_M_2_3_alternative}`,
coarse `M`-node `j` sits at `(j + 1/2) Δx^-` and fine `M`-node `k` sits at `(k + 1/2) Δx^+`
relative to the aligned primal node `x^+_0 = x^-_0 = 0`, whereas in `\eqref{T_M_1_2}` the leftmost
coarse `M`-node participating in the stencil for `x^+_0 = h/2` is labeled `x^-_0` at `-h =
(0 - 1/2) · 2h` (so coarse `M`-node `j` sits at `(j - 1/2) · 2h`). Both conventions are captured
directly by the fractional staggering offset parameter in `staggeredCoord` and verified in
`eval_stencil12M_coord_alignment` and `stencil12M_poly_exact`.
-/

public section

namespace Papers.arxiv_2012_13863

open NumericalAnalysis.SummationByParts
open scoped Matrix Polynomial

/-! ### 1. General Cyclic Stencil Framework and Periodic Matrix Realizations -/

/-- One-dimensional physical coordinate `((k : ℝ) + s) * ((step : ℝ) * h)` of integer grid index
`k` with fractional staggering offset `s` (`0` on primal `N`-grids, `± 1 / 2` on dual `M`-grids)
and uniform grid spacing `step * h`. -/
def staggeredCoord (step : ℕ) (s h : ℝ) (k : ℤ) : ℝ := ((k : ℝ) + s) * ((step : ℝ) * h)
theorem staggeredCoord_def (step : ℕ) (s h : ℝ) (k : ℤ) :
    staggeredCoord step s h k = ((k : ℝ) + s) * ((step : ℝ) * h) := by rfl
@[simp, grind =] theorem staggeredCoord_zero_offset (step : ℕ) (h : ℝ) (k : ℤ) :
    staggeredCoord step 0 h k = (k : ℝ) * ((step : ℝ) * h) := by simp [staggeredCoord]

/-- Cycle-shift decomposition of `staggeredCoord` across `m` repeating blocks of `stride` steps. -/
theorem staggeredCoord_shift (step stride : ℕ) (s h : ℝ) (m k : ℤ) :
    staggeredCoord step s h (m * (stride : ℤ) + k) =
      (m : ℝ) * (step : ℝ) * (stride : ℝ) * h + h * (((k : ℝ) + s) * (step : ℝ)) := by
  rw [staggeredCoord_def]; push_cast; ring

/-- Euclidean remainder `(k % q).toNat` is strictly bounded by `q` whenever `q ≠ 0`. -/
theorem int_emod_toNat_lt {q : ℕ} [NeZero q] (k : ℤ) : (k % (q : ℤ)).toNat < q := by
  have hq : (0 : ℤ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hnonneg : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k hq.ne'
  have hlt : k % (q : ℤ) < q := Int.emod_lt_of_pos k hq
  omega

/-- Infinite-grid coarse-to-fine cyclic interpolation operator `T^-` at grid spacing ratio `p : q`:
writing fine index `k = m * q + r` with `r ∈ {0, ..., q - 1}`, `(T^- f) k` evaluates the stencil
`rows r` at shifted coarse indices `m * p + j`. -/
def evalCyclicMinus (p q : ℕ) [NeZero q] (rows : Fin q → List (ℤ × ℝ)) (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  let m : ℤ := k / (q : ℤ)
  let r : Fin q := ⟨(k % (q : ℤ)).toNat, int_emod_toNat_lt k⟩
  ((rows r).map fun jw ↦ jw.2 * f (m * (p : ℤ) + jw.1)).sum

theorem evalCyclicMinus_def (p q : ℕ) [NeZero q] (rows : Fin q → List (ℤ × ℝ))
    (f : ℤ → ℝ) (k : ℤ) :
    evalCyclicMinus p q rows f k =
      ((rows ⟨(k % (q : ℤ)).toNat, int_emod_toNat_lt k⟩).map fun jw ↦
        jw.2 * f ((k / (q : ℤ)) * (p : ℤ) + jw.1)).sum := by rfl

@[simp, grind =] theorem evalCyclicMinus_mul_add_fin (p q : ℕ) [NeZero q]
    (rows : Fin q → List (ℤ × ℝ)) (f : ℤ → ℝ) (m : ℤ) (r : Fin q) :
    evalCyclicMinus p q rows f (m * (q : ℤ) + r.1) =
      ((rows r).map fun jw ↦ jw.2 * f (m * (p : ℤ) + jw.1)).sum := by
  have hq : (0 : ℤ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hr0 : (0 : ℤ) ≤ r.1 := Nat.cast_nonneg r.1
  have hrq : (r.1 : ℤ) < q := Nat.cast_lt.mpr r.2
  have hdiv : (m * (q : ℤ) + r.1) / (q : ℤ) = m := by
    rw [mul_comm m (q : ℤ), Int.mul_add_ediv_left _ _ hq.ne',
      Int.ediv_eq_zero_of_lt hr0 hrq, add_zero]
  have hmod : (m * (q : ℤ) + r.1) % (q : ℤ) = r.1 := by
    rw [mul_comm m (q : ℤ), Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0 hrq]
  have hfin : (⟨((m * (q : ℤ) + r.1) % (q : ℤ)).toNat, int_emod_toNat_lt _⟩ : Fin q) = r := by
    ext; simp [hmod]
  rw [evalCyclicMinus_def, hdiv, hfin]

@[simp, grind =] theorem evalCyclicMinus_coe_fin (p q : ℕ) [NeZero q]
    (rows : Fin q → List (ℤ × ℝ)) (f : ℤ → ℝ) (r : Fin q) :
    evalCyclicMinus p q rows f r.1 = ((rows r).map fun jw ↦ jw.2 * f jw.1).sum := by
  simpa using evalCyclicMinus_mul_add_fin p q rows f 0 r

private lemma evalCyclicMinus_one_cycle (p q' : ℕ) (rows : Fin (q' + 1) → List (ℤ × ℝ))
    (f : ℤ → ℝ) :
    evalCyclicMinus p (q' + 1) rows f ((q' + 1 : ℕ) : ℤ) =
      ((rows 0).map fun jw ↦ jw.2 * f ((p : ℤ) + jw.1)).sum := by
  simpa using evalCyclicMinus_mul_add_fin p (q' + 1) rows f 1 0

/-- Cycle-shift equivariance of `evalCyclicMinus`: shifting the fine index by `m * q` shifts the
coarse argument by `m * p`. -/
theorem evalCyclicMinus_shift (p q : ℕ) [NeZero q] (rows : Fin q → List (ℤ × ℝ))
    (f : ℤ → ℝ) (m k : ℤ) :
    evalCyclicMinus p q rows f (m * (q : ℤ) + k) =
      evalCyclicMinus p q rows (fun j ↦ f (m * (p : ℤ) + j)) k := by
  have hq : (0 : ℤ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let n : ℤ := k / (q : ℤ)
  let r : Fin q := ⟨(k % (q : ℤ)).toNat, int_emod_toNat_lt k⟩
  have hk_mod : (r.1 : ℤ) = k % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hq.ne')
  have hk : k = n * (q : ℤ) + r.1 := by
    dsimp [n]; linarith [Int.mul_ediv_add_emod k (q : ℤ)]
  have hmk : m * (q : ℤ) + k = (m + n) * (q : ℤ) + r.1 := by rw [hk]; ring
  rw [hmk, evalCyclicMinus_mul_add_fin, hk, evalCyclicMinus_mul_add_fin]
  congr 1; apply List.map_congr_left; intro jw _; congr 2; ring

private lemma list_sum_map_linear3 {α : Type*} (L : List α) (w u v : α → ℝ) (c₀ c₁ c₂ : ℝ) :
    (L.map fun x ↦ w x * (c₀ + c₁ * u x + c₂ * v x)).sum =
      c₀ * (L.map w).sum + c₁ * (L.map fun x ↦ w x * u x).sum +
        c₂ * (L.map fun x ↦ w x * v x).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Infinite-grid fine-to-coarse compatible interpolation operator `T^+` deduced from `rows` at
spacing ratio `p : q`: for coarse index `l`, `(T^+ g) l` sums `(p / q) * w * g (m * q + r)` over
all fine offsets `r : Fin q` and stencil entries `(j, w) ∈ rows r` satisfying `m * p + j = l`
(equivalently `(l - j) % p = 0` with `m = (l - j) / p`). -/
noncomputable def evalCyclicPlus (p q : ℕ)
    (rows : Fin q → List (ℤ × ℝ)) (g : ℤ → ℝ) (l : ℤ) : ℝ :=
  ((p : ℝ) / q) * ∑ r : Fin q,
    ((rows r).map fun jw ↦
      if (l - jw.1) % (p : ℤ) = 0 then
        jw.2 * g (((l - jw.1) / (p : ℤ)) * (q : ℤ) + r.1)
      else 0).sum

theorem evalCyclicPlus_def (p q : ℕ)
    (rows : Fin q → List (ℤ × ℝ)) (g : ℤ → ℝ) (l : ℤ) :
    evalCyclicPlus p q rows g l =
      ((p : ℝ) / q) * ∑ r : Fin q,
        ((rows r).map fun jw ↦
          if (l - jw.1) % (p : ℤ) = 0 then
            jw.2 * g (((l - jw.1) / (p : ℤ)) * (q : ℤ) + r.1)
          else 0).sum := by rfl

/-- Cycle-shift equivariance of `evalCyclicPlus`: shifting the coarse index by `n * p` shifts the
fine argument by `n * q`. -/
theorem evalCyclicPlus_shift (p q : ℕ) [NeZero p]
    (rows : Fin q → List (ℤ × ℝ)) (g : ℤ → ℝ) (n l : ℤ) :
    evalCyclicPlus p q rows g (n * (p : ℤ) + l) =
      evalCyclicPlus p q rows (fun k ↦ g (n * (q : ℤ) + k)) l := by
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [evalCyclicPlus_def, evalCyclicPlus_def]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1; apply List.map_congr_left; intro jw _
  have hsub : n * (p : ℤ) + l - jw.1 = (p : ℤ) * n + (l - jw.1) := by ring
  have hmod : (n * (p : ℤ) + l - jw.1) % (p : ℤ) = (l - jw.1) % (p : ℤ) := by
    rw [hsub, Int.mul_add_emod_self_left]
  have hdiv : (n * (p : ℤ) + l - jw.1) / (p : ℤ) = n + (l - jw.1) / (p : ℤ) := by
    rw [hsub, Int.mul_add_ediv_left _ _ hp]
  rw [hmod, hdiv]
  split_ifs with h0
  · congr 2; ring
  · rfl

/-- Periodic extension of a finite grid vector `v : Fin N → ℝ` (`N ≠ 0`) to `ℤ → ℝ` by Euclidean
reduction modulo `N`. -/
def extendPeriodic {N : ℕ} [NeZero N] (v : Fin N → ℝ) (n : ℤ) : ℝ :=
  v ⟨(n % (N : ℤ)).toNat, int_emod_toNat_lt n⟩
theorem extendPeriodic_def {N : ℕ} [NeZero N] (v : Fin N → ℝ) (n : ℤ) :
    extendPeriodic v n = v ⟨(n % (N : ℤ)).toNat, int_emod_toNat_lt n⟩ := by rfl

@[simp, grind =] theorem extendPeriodic_coe_fin {N : ℕ} [NeZero N] (v : Fin N → ℝ) (i : Fin N) :
    extendPeriodic v i.1 = v i := by
  rw [extendPeriodic_def]; congr 1; ext; dsimp
  simp [Int.emod_eq_of_lt (Nat.cast_nonneg i.1) (Nat.cast_lt.mpr i.2)]

@[simp, grind =] theorem extendPeriodic_add_mul {N : ℕ} [NeZero N] (v : Fin N → ℝ) (n t : ℤ) :
    extendPeriodic v (n + t * (N : ℤ)) = extendPeriodic v n := by
  rw [extendPeriodic_def, extendPeriodic_def]; congr 1; ext; dsimp
  rw [add_comm n (t * (N : ℤ)), mul_comm t (N : ℤ), Int.mul_add_emod_self_left]

/-- Periodic extension of a constant vector `fun _ : Fin N ↦ c` is the constant function `c`. -/
theorem extendPeriodic_const_eq {N : ℕ} [NeZero N] (c : ℝ) :
    extendPeriodic (fun _ : Fin N ↦ c) = fun _ ↦ c := by rfl

/-- Finite periodic coarse-to-fine transfer matrix `T^- ∈ ℝ^{(q * K) × (p * K)}` obtained by
wrapping a cyclic stencil `rows` modulo `K` repeating cycles. -/
def cyclicTransferMinus (p q K : ℕ) (rows : Fin q → List (ℤ × ℝ)) :
    Matrix (Fin (q * K)) (Fin (p * K)) ℝ :=
  Matrix.of fun i j ↦
    let m : ℤ := (i.1 / q : ℕ)
    let r : Fin q := ⟨i.1 % q, Nat.mod_lt i.1 (Nat.pos_of_mul_pos_right i.pos)⟩
    ((rows r).map fun jw ↦
      if (m * (p : ℤ) + jw.1) % ((p * K : ℕ) : ℤ) = (j.1 : ℤ) then jw.2 else 0).sum

theorem cyclicTransferMinus_def (p q K : ℕ) (rows : Fin q → List (ℤ × ℝ)) :
    cyclicTransferMinus p q K rows =
      Matrix.of fun i j ↦
        let m : ℤ := (i.1 / q : ℕ)
        let r : Fin q := ⟨i.1 % q, Nat.mod_lt i.1 (Nat.pos_of_mul_pos_right i.pos)⟩
        ((rows r).map fun jw ↦
          if (m * (p : ℤ) + jw.1) % ((p * K : ℕ) : ℤ) = (j.1 : ℤ) then jw.2 else 0).sum := by rfl

@[simp, grind =] theorem cyclicTransferMinus_apply (p q K : ℕ) (rows : Fin q → List (ℤ × ℝ))
    (i : Fin (q * K)) (j : Fin (p * K)) :
    cyclicTransferMinus p q K rows i j =
      ((rows ⟨i.1 % q, Nat.mod_lt i.1 (Nat.pos_of_mul_pos_right i.pos)⟩).map fun jw ↦
        if ((i.1 / q : ℕ) * (p : ℤ) + jw.1) % ((p * K : ℕ) : ℤ) = (j.1 : ℤ)
        then jw.2 else 0).sum := by rfl

/-- Finite periodic fine-to-coarse compatible transfer matrix
`T^+ = (p / q) • (T^-)ᵀ ∈ ℝ^{(p * K) × (q * K)}`. -/
noncomputable def cyclicTransferPlus (p q K : ℕ) (rows : Fin q → List (ℤ × ℝ)) :
    Matrix (Fin (p * K)) (Fin (q * K)) ℝ :=
  ((p : ℝ) / q) • (cyclicTransferMinus p q K rows)ᵀ
theorem cyclicTransferPlus_def (p q K : ℕ) (rows : Fin q → List (ℤ × ℝ)) :
    cyclicTransferPlus p q K rows = ((p : ℝ) / q) • (cyclicTransferMinus p q K rows)ᵀ := by rfl
@[simp, grind =] theorem cyclicTransferPlus_apply (p q K : ℕ) (rows : Fin q → List (ℤ × ℝ))
    (j : Fin (p * K)) (i : Fin (q * K)) :
    cyclicTransferPlus p q K rows j i = ((p : ℝ) / q) * cyclicTransferMinus p q K rows i j := by
  simp [cyclicTransferPlus]

/-- Norm-compatibility (`IsCompatibleTransfer`) of `(cyclicTransferMinus, cyclicTransferPlus)` with
respect to the uniform periodic quadrature weights `w^+ = p * h` and `w^- = q * h`. -/
theorem isCompatibleTransfer_cyclicTransfer {p q K : ℕ} (hq : 0 < q) {h : ℝ} (hh : 0 < h)
    (rows : Fin q → List (ℤ × ℝ)) :
    IsCompatibleTransfer (fun _ : Fin (q * K) ↦ (p : ℝ) * h)
      (fun _ : Fin (p * K) ↦ (q : ℝ) * h)
      (cyclicTransferMinus p q K rows) (cyclicTransferPlus p q K rows) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine isCompatibleTransfer_const_weights rfl rfl (mul_ne_zero hqR hh.ne') ?_
  rw [cyclicTransferPlus_def, mul_div_mul_right (p : ℝ) (q : ℝ) hh.ne']

/-- Matrix-vector action of `cyclicTransferMinus` coincides with `evalCyclicMinus` applied to the
`(p * K)`-periodic extension of the coarse vector. -/
theorem cyclicTransferMinus_mulVec_eq_evalCyclicMinus {p q K : ℕ}
    [NeZero p] [NeZero q] [NeZero K] (rows : Fin q → List (ℤ × ℝ))
    (v : Fin (p * K) → ℝ) (i : Fin (q * K)) :
    (cyclicTransferMinus p q K rows *ᵥ v) i =
      evalCyclicMinus p q rows (extendPeriodic v) i.1 := by
  have hpK : NeZero (p * K) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne K)⟩
  let m : ℕ := i.1 / q
  let r : Fin q := ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩
  have hi_eq : (i.1 : ℤ) = (m : ℤ) * (q : ℤ) + r.1 := by
    have hcast : (i.1 : ℤ) = (q : ℤ) * (m : ℤ) + r.1 := by
      exact_mod_cast (Nat.div_add_mod i.1 q).symm
    linarith
  rw [hi_eq, evalCyclicMinus_mul_add_fin]
  simp only [Matrix.mulVec, dotProduct, cyclicTransferMinus_apply]
  induction (rows r) with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    let idx : Fin (p * K) := ⟨(((m : ℤ) * (p : ℤ) + a.1) % ((p * K : ℕ) : ℤ)).toNat,
      int_emod_toNat_lt _⟩
    have hidx_val : (idx.1 : ℤ) = ((m : ℤ) * (p : ℤ) + a.1) % ((p * K : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne (p * K))))
    rw [Fintype.sum_eq_single idx]
    · have hcond : ((i.1 / q : ℕ) * (p : ℤ) + a.1) % ((p * K : ℕ) : ℤ) = (idx.1 : ℤ) :=
        hidx_val.symm
      simp only [hcond, ↓reduceIte]; rfl
    · intro j hj
      have hne : ((m : ℤ) * (p : ℤ) + a.1) % ((p * K : ℕ) : ℤ) ≠ (j.1 : ℤ) := by
        intro heq; apply hj; ext
        have hcast : (j.1 : ℤ) = (idx.1 : ℤ) := heq.symm.trans hidx_val.symm
        exact_mod_cast hcast
      rw [ite_eq_right (fun h ↦ absurd h hne), zero_mul]

/-- Matrix-vector action of `cyclicTransferPlus` coincides with `evalCyclicPlus` applied to the
`(q * K)`-periodic extension of the fine vector. -/
theorem cyclicTransferPlus_mulVec_eq_evalCyclicPlus {p q K : ℕ}
    [NeZero p] [NeZero q] [NeZero K] (rows : Fin q → List (ℤ × ℝ))
    (u : Fin (q * K) → ℝ) (j : Fin (p * K)) :
    (cyclicTransferPlus p q K rows *ᵥ u) j =
      evalCyclicPlus p q rows (extendPeriodic u) j.1 := by
  have hqK : NeZero (q * K) := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne K)⟩
  have hpZ : (0 : ℤ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hKZ : (0 : ℤ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  simp only [Matrix.mulVec, dotProduct, cyclicTransferPlus_apply, mul_assoc, ← Finset.mul_sum]
  rw [evalCyclicPlus_def]; congr 1
  let equiv : Fin K × Fin q ≃ Fin (q * K) :=
    { toFun := fun mr ↦ ⟨mr.1.1 * q + mr.2.1, by nlinarith [mr.1.2, mr.2.2]⟩
      invFun := fun i ↦ (⟨i.1 / q, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩,
        ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩)
      left_inv := fun ⟨m0, r⟩ ↦ by
        ext <;> dsimp
        · rw [mul_comm m0.1 q, Nat.mul_add_div (NeZero.pos q), Nat.div_eq_of_lt r.2, add_zero]
        · rw [mul_comm m0.1 q, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      right_inv := fun i ↦ by ext; dsimp; rw [mul_comm (i.1 / q) q]; exact Nat.div_add_mod i.1 q }
  rw [← Equiv.sum_comp equiv, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr_mod : ∀ m0 : Fin K, (equiv (m0, r)).1 % q = r.1 := fun m0 ↦ by
    dsimp [equiv]; rw [mul_comm m0.1 q, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  have hr_div : ∀ m0 : Fin K, (equiv (m0, r)).1 / q = m0.1 := fun m0 ↦ by
    dsimp [equiv]
    rw [mul_comm m0.1 q, Nat.mul_add_div (NeZero.pos q), Nat.div_eq_of_lt r.2, add_zero]
  have hfin_eq : ∀ m0 : Fin K,
      (⟨(equiv (m0, r)).1 % q,
        Nat.mod_lt _ (Nat.pos_of_mul_pos_right (equiv (m0, r)).pos)⟩ : Fin q) = r := by
    intro m0; ext; exact hr_mod m0
  simp only [cyclicTransferMinus_apply, hfin_eq, hr_div]
  induction (rows r) with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]; congr 1
    by_cases hdiv_p : ((j.1 : ℤ) - a.1) % (p : ℤ) = 0
    · simp only [hdiv_p, ↓reduceIte]
      let m : ℤ := ((j.1 : ℤ) - a.1) / (p : ℤ)
      have hm_eq : m * (p : ℤ) + a.1 = (j.1 : ℤ) := by
        have hed := Int.mul_ediv_add_emod ((j.1 : ℤ) - a.1) (p : ℤ)
        rw [hdiv_p, add_zero] at hed; dsimp [m]; linarith
      let m0 : Fin K := ⟨(m % (K : ℤ)).toNat, int_emod_toNat_lt m⟩
      have hm0_val : (m0.1 : ℤ) = m % (K : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hKZ.ne')
      have hm_decomp : m = m0.1 + (m / (K : ℤ)) * (K : ℤ) := by
        linarith [Int.mul_ediv_add_emod m (K : ℤ)]
      rw [Fintype.sum_eq_single m0]
      · have hmod_hit : ((m0.1 : ℤ) * (p : ℤ) + a.1) % ((p * K : ℕ) : ℤ) = (j.1 : ℤ) := by
          have hrel : (m0.1 : ℤ) * (p : ℤ) + a.1 =
              ((p * K : ℕ) : ℤ) * (-(m / (K : ℤ))) + (j.1 : ℤ) := by
            push_cast; nlinarith [hm_eq, hm_decomp]
          rw [hrel, Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (Nat.cast_nonneg j.1) (Nat.cast_lt.mpr j.2)]
        have hu_per : extendPeriodic u (m * (q : ℤ) + r.1) = u (equiv (m0, r)) := by
          have harg : m * (q : ℤ) + r.1 =
              ((equiv (m0, r)).1 : ℤ) + (m / (K : ℤ)) * ((q * K : ℕ) : ℤ) := by
            dsimp [equiv]; nlinarith [hm_decomp]
          rw [harg, extendPeriodic_add_mul, extendPeriodic_coe_fin]
        simp only [hmod_hit, ↓reduceIte, ← hu_per]; rfl
      · intro m' hm'
        have hnot : ((m'.1 : ℤ) * (p : ℤ) + a.1) % ((p * K : ℕ) : ℤ) ≠ (j.1 : ℤ) := by
          intro hhit; apply hm'
          have h1 : (((m'.1 : ℤ) * (p : ℤ) + a.1) - (j.1 : ℤ)) % ((p * K : ℕ) : ℤ) = 0 := by
            apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
            rw [hhit, Int.emod_eq_of_lt (Nat.cast_nonneg j.1) (Nat.cast_lt.mpr j.2)]
          have hdiff : (m'.1 : ℤ) * (p : ℤ) + a.1 - (j.1 : ℤ) = ((m'.1 : ℤ) - m) * (p : ℤ) := by
            linarith [hm_eq]
          rw [hdiff] at h1
          obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h1
          have hK_dvd : (m'.1 : ℤ) - m = (K : ℤ) * t := by
            apply mul_right_cancel₀ hpZ.ne'
            calc
              ((m'.1 : ℤ) - m) * (p : ℤ) = ((p * K : ℕ) : ℤ) * t := ht
              _ = ((K : ℤ) * t) * (p : ℤ) := by push_cast; ring
          have hm'_mod : (m'.1 : ℤ) % (K : ℤ) = m % (K : ℤ) := by
            have hm'_eq : (m'.1 : ℤ) = (K : ℤ) * t + m := by linarith
            rw [hm'_eq, Int.mul_add_emod_self_left]
          rw [Int.emod_eq_of_lt (Nat.cast_nonneg m'.1) (Nat.cast_lt.mpr m'.2), ← hm0_val] at hm'_mod
          ext; exact_mod_cast hm'_mod
        rw [ite_eq_right (fun h ↦ absurd h hnot), zero_mul]
    · simp only [hdiv_p, ↓reduceIte]
      refine Finset.sum_eq_zero fun m' _ ↦ ?_
      have hnot : ((m'.1 : ℤ) * (p : ℤ) + a.1) % ((p * K : ℕ) : ℤ) ≠ (j.1 : ℤ) := by
        intro hhit; apply hdiv_p
        have h1 : (((m'.1 : ℤ) * (p : ℤ) + a.1) - (j.1 : ℤ)) % ((p * K : ℕ) : ℤ) = 0 := by
          apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
          rw [hhit, Int.emod_eq_of_lt (Nat.cast_nonneg j.1) (Nat.cast_lt.mpr j.2)]
        obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h1
        have hp_eq : (j.1 : ℤ) - a.1 = (p : ℤ) * ((m'.1 : ℤ) - (K : ℤ) * t) := by
          have ht' : (m'.1 : ℤ) * (p : ℤ) + a.1 - (j.1 : ℤ) = (p : ℤ) * (K : ℤ) * t := by
            simpa [Nat.cast_mul] using ht
          linarith
        rw [hp_eq, Int.mul_emod_right]
      rw [ite_eq_right (fun h ↦ absurd h hnot), zero_mul]

/-! ### 2. Shift-Equivariant Criterion for Bidirectional Quadratic Exactness -/

/-- Reference-cycle quadratic moment conditions (`deg = 0, 1, 2`) for coarse-to-fine cyclic
interpolation `rows` at spacing ratio `p : q` and staggering offsets `sPlus`, `sMinus`. -/
def IsQuadExactMinus (p q : ℕ) [NeZero q] (sPlus sMinus : ℝ)
    (rows : Fin q → List (ℤ × ℝ)) : Prop :=
  ∀ r : Fin q,
    let xPlus : ℝ := ((r.1 : ℝ) + sPlus) * (p : ℝ)
    evalCyclicMinus p q rows (fun _ ↦ 1) r.1 = 1 ∧
    evalCyclicMinus p q rows (fun j ↦ ((j : ℝ) + sMinus) * (q : ℝ)) r.1 = xPlus ∧
    evalCyclicMinus p q rows (fun j ↦ (((j : ℝ) + sMinus) * (q : ℝ)) ^ 2) r.1 = xPlus ^ 2

theorem isQuadExactMinus_def (p q : ℕ) [NeZero q] (sPlus sMinus : ℝ)
    (rows : Fin q → List (ℤ × ℝ)) :
    IsQuadExactMinus p q sPlus sMinus rows =
      ∀ r : Fin q,
        let xPlus : ℝ := ((r.1 : ℝ) + sPlus) * (p : ℝ)
        evalCyclicMinus p q rows (fun _ ↦ 1) r.1 = 1 ∧
        evalCyclicMinus p q rows (fun j ↦ ((j : ℝ) + sMinus) * (q : ℝ)) r.1 = xPlus ∧
        evalCyclicMinus p q rows (fun j ↦ (((j : ℝ) + sMinus) * (q : ℝ)) ^ 2) r.1 = xPlus ^ 2 := by
  rfl

/-- Reference-cycle quadratic moment conditions (`deg = 0, 1, 2`) for the compatible fine-to-coarse
transfer operator `evalCyclicPlus` deduced from `rows` at ratio `p : q`. -/
noncomputable def IsQuadExactPlus (p q : ℕ) (sPlus sMinus : ℝ)
    (rows : Fin q → List (ℤ × ℝ)) : Prop :=
  ∀ j0 : Fin p,
    let xMinus : ℝ := ((j0.1 : ℝ) + sMinus) * (q : ℝ)
    evalCyclicPlus p q rows (fun _ ↦ 1) j0.1 = 1 ∧
    evalCyclicPlus p q rows (fun k ↦ ((k : ℝ) + sPlus) * (p : ℝ)) j0.1 = xMinus ∧
    evalCyclicPlus p q rows (fun k ↦ (((k : ℝ) + sPlus) * (p : ℝ)) ^ 2) j0.1 = xMinus ^ 2

theorem isQuadExactPlus_def (p q : ℕ) (sPlus sMinus : ℝ)
    (rows : Fin q → List (ℤ × ℝ)) :
    IsQuadExactPlus p q sPlus sMinus rows =
      ∀ j0 : Fin p,
        let xMinus : ℝ := ((j0.1 : ℝ) + sMinus) * (q : ℝ)
        evalCyclicPlus p q rows (fun _ ↦ 1) j0.1 = 1 ∧
        evalCyclicPlus p q rows (fun k ↦ ((k : ℝ) + sPlus) * (p : ℝ)) j0.1 = xMinus ∧
        evalCyclicPlus p q rows (fun k ↦ (((k : ℝ) + sPlus) * (p : ℝ)) ^ 2) j0.1 = xMinus ^ 2 := by
  rfl

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2` for both `T^-` and `T^+`). -/
def IsBidirectionalQuadExact (p q : ℕ) [NeZero q] (sPlus sMinus : ℝ)
    (rows : Fin q → List (ℤ × ℝ)) : Prop :=
  IsQuadExactMinus p q sPlus sMinus rows ∧ IsQuadExactPlus p q sPlus sMinus rows
theorem isBidirectionalQuadExact_def (p q : ℕ) [NeZero q] (sPlus sMinus : ℝ)
    (rows : Fin q → List (ℤ × ℝ)) :
    IsBidirectionalQuadExact p q sPlus sMinus rows =
      (IsQuadExactMinus p q sPlus sMinus rows ∧ IsQuadExactPlus p q sPlus sMinus rows) := by rfl
@[simp, grind =] theorem isBidirectionalQuadExact_iff (p q : ℕ) [NeZero q]
    (sPlus sMinus : ℝ) (rows : Fin q → List (ℤ × ℝ)) :
    IsBidirectionalQuadExact p q sPlus sMinus rows ↔
      IsQuadExactMinus p q sPlus sMinus rows ∧ IsQuadExactPlus p q sPlus sMinus rows := by
  rw [isBidirectionalQuadExact_def]

private lemma poly_eval_deg2_shift {P : ℝ[X]} (hP : P.natDegree ≤ 2) (c h t : ℝ) :
    P.eval (c + h * t) =
      (P.coeff 0 + P.coeff 1 * c + P.coeff 2 * c ^ 2) +
        (P.coeff 1 * h + 2 * P.coeff 2 * c * h) * t +
        (P.coeff 2 * h ^ 2) * t ^ 2 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP) (c + h * t)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- Reference-cycle quadratic exactness `IsQuadExactMinus` implies that `evalCyclicMinus`
reproduces every polynomial `P : ℝ[X]` of degree `≤ 2` at every integer grid index `k : ℤ` and
every mesh-spacing scale `h : ℝ`. -/
theorem IsQuadExactMinus.evalCyclicMinus_poly {p q : ℕ} [NeZero q] {sPlus sMinus : ℝ}
    {rows : Fin q → List (ℤ × ℝ)} (hex : IsQuadExactMinus p q sPlus sMinus rows)
    {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) (k : ℤ) :
    evalCyclicMinus p q rows (fun j ↦ P.eval (staggeredCoord q sMinus h j)) k =
      P.eval (staggeredCoord p sPlus h k) := by
  have hq : (0 : ℤ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let m : ℤ := k / (q : ℤ)
  let r : Fin q := ⟨(k % (q : ℤ)).toNat, int_emod_toNat_lt k⟩
  have hr_val : (r.1 : ℤ) = k % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hq.ne')
  have hk : k = m * (q : ℤ) + r.1 := by dsimp [m]; linarith [Int.mul_ediv_add_emod k (q : ℤ)]
  obtain ⟨h0, h1, h2⟩ := hex r
  simp only [evalCyclicMinus_coe_fin, mul_one] at h0 h1 h2
  let c : ℝ := (m : ℝ) * (q : ℝ) * (p : ℝ) * h
  have harg : ∀ j : ℤ, P.eval (staggeredCoord q sMinus h (m * (p : ℤ) + j)) =
      (P.coeff 0 + P.coeff 1 * c + P.coeff 2 * c ^ 2) +
        (P.coeff 1 * h + 2 * P.coeff 2 * c * h) * (((j : ℝ) + sMinus) * (q : ℝ)) +
        (P.coeff 2 * h ^ 2) * (((j : ℝ) + sMinus) * (q : ℝ)) ^ 2 := fun j ↦ by
    rw [staggeredCoord_shift q p sMinus h m j]
    exact poly_eval_deg2_shift hP c h (((j : ℝ) + sMinus) * (q : ℝ))
  rw [hk, evalCyclicMinus_shift, evalCyclicMinus_coe_fin]
  simp only [harg]
  rw [list_sum_map_linear3 (rows r) Prod.snd (fun jw ↦ ((jw.1 : ℝ) + sMinus) * (q : ℝ))
    (fun jw ↦ (((jw.1 : ℝ) + sMinus) * (q : ℝ)) ^ 2), h0, h1, h2]
  have hrhs := poly_eval_deg2_shift hP c h (((r.1 : ℝ) + sPlus) * (p : ℝ))
  have hcoord : staggeredCoord p sPlus h (m * (q : ℤ) + r.1) =
      c + h * (((r.1 : ℝ) + sPlus) * (p : ℝ)) := by
    rw [staggeredCoord_shift p q sPlus h m r.1]; dsimp [c]; push_cast; ring
  rw [hcoord, hrhs]; ring

/-- Reference-cycle quadratic exactness `IsQuadExactPlus` implies that `evalCyclicPlus` reproduces
every polynomial `P : ℝ[X]` of degree `≤ 2` at every integer grid index `l : ℤ` and every
mesh-spacing scale `h : ℝ`. -/
theorem IsQuadExactPlus.evalCyclicPlus_poly {p q : ℕ} [NeZero p] {sPlus sMinus : ℝ}
    {rows : Fin q → List (ℤ × ℝ)} (hex : IsQuadExactPlus p q sPlus sMinus rows)
    {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) (l : ℤ) :
    evalCyclicPlus p q rows (fun k ↦ P.eval (staggeredCoord p sPlus h k)) l =
      P.eval (staggeredCoord q sMinus h l) := by
  have hp : (0 : ℤ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let n : ℤ := l / (p : ℤ)
  let j0 : Fin p := ⟨(l % (p : ℤ)).toNat, int_emod_toNat_lt l⟩
  have hj0_val : (j0.1 : ℤ) = l % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg l hp.ne')
  have hl : l = n * (p : ℤ) + j0.1 := by dsimp [n]; linarith [Int.mul_ediv_add_emod l (p : ℤ)]
  obtain ⟨h0, h1, h2⟩ := hex j0
  let c : ℝ := (n : ℝ) * (p : ℝ) * (q : ℝ) * h
  let c₀ : ℝ := P.coeff 0 + P.coeff 1 * c + P.coeff 2 * c ^ 2
  let c₁ : ℝ := P.coeff 1 * h + 2 * P.coeff 2 * c * h
  let c₂ : ℝ := P.coeff 2 * h ^ 2
  have hlin : ∀ g₁ g₂ g₃ : ℤ → ℝ,
      evalCyclicPlus p q rows (fun k ↦ c₀ * g₁ k + c₁ * g₂ k + c₂ * g₃ k) j0.1 =
        c₀ * evalCyclicPlus p q rows g₁ j0.1 + c₁ * evalCyclicPlus p q rows g₂ j0.1 +
          c₂ * evalCyclicPlus p q rows g₃ j0.1 := by
    intro g₁ g₂ g₃; simp only [evalCyclicPlus_def]
    have hrow : ∀ r : Fin q,
        ((rows r).map fun jw ↦
          if ((j0.1 : ℤ) - jw.1) % (p : ℤ) = 0 then
            jw.2 * (c₀ * g₁ (((j0.1 - jw.1) / (p : ℤ)) * (q : ℤ) + r.1) +
              c₁ * g₂ (((j0.1 - jw.1) / (p : ℤ)) * (q : ℤ) + r.1) +
              c₂ * g₃ (((j0.1 - jw.1) / (p : ℤ)) * (q : ℤ) + r.1))
          else 0).sum =
        c₀ * ((rows r).map fun jw ↦
          if ((j0.1 : ℤ) - jw.1) % (p : ℤ) = 0 then
            jw.2 * g₁ (((j0.1 - jw.1) / (p : ℤ)) * (q : ℤ) + r.1) else 0).sum +
        c₁ * ((rows r).map fun jw ↦
          if ((j0.1 : ℤ) - jw.1) % (p : ℤ) = 0 then
            jw.2 * g₂ (((j0.1 - jw.1) / (p : ℤ)) * (q : ℤ) + r.1) else 0).sum +
        c₂ * ((rows r).map fun jw ↦
          if ((j0.1 : ℤ) - jw.1) % (p : ℤ) = 0 then
            jw.2 * g₃ (((j0.1 - jw.1) / (p : ℤ)) * (q : ℤ) + r.1) else 0).sum := by
      intro r; induction (rows r) with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; split_ifs <;> ring
    simp only [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have harg : (fun k : ℤ ↦ P.eval (staggeredCoord p sPlus h (n * (q : ℤ) + k))) =
      fun k : ℤ ↦ c₀ * 1 + c₁ * (((k : ℝ) + sPlus) * (p : ℝ)) +
        c₂ * (((k : ℝ) + sPlus) * (p : ℝ)) ^ 2 := by
    ext k; rw [staggeredCoord_shift p q sPlus h n k, poly_eval_deg2_shift hP c h]
    dsimp [c₀, c₁, c₂]; ring
  rw [hl, evalCyclicPlus_shift, harg, hlin, h0, h1, h2]
  have hcoord : staggeredCoord q sMinus h (n * (p : ℤ) + j0.1) =
      c + h * (((j0.1 : ℝ) + sMinus) * (q : ℝ)) := by
    rw [staggeredCoord_shift q p sMinus h n j0.1]; dsimp [c]; push_cast; ring
  rw [hcoord, poly_eval_deg2_shift hP c h]; dsimp [c₀, c₁, c₂]; ring

namespace IsBidirectionalQuadExact

/-- Coarse-to-fine polynomial exactness (`deg ≤ 2`) extracted from `IsBidirectionalQuadExact`. -/
theorem evalCyclicMinus_poly {p q : ℕ} [NeZero q] {sPlus sMinus : ℝ}
    {rows : Fin q → List (ℤ × ℝ)} (hex : IsBidirectionalQuadExact p q sPlus sMinus rows)
    {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) (k : ℤ) :
    evalCyclicMinus p q rows (fun j ↦ P.eval (staggeredCoord q sMinus h j)) k =
      P.eval (staggeredCoord p sPlus h k) :=
  ((isBidirectionalQuadExact_iff p q sPlus sMinus rows).mp hex).1.evalCyclicMinus_poly hP h k

/-- Fine-to-coarse polynomial exactness (`deg ≤ 2`) extracted from `IsBidirectionalQuadExact`. -/
theorem evalCyclicPlus_poly {p q : ℕ} [NeZero p] [NeZero q] {sPlus sMinus : ℝ}
    {rows : Fin q → List (ℤ × ℝ)} (hex : IsBidirectionalQuadExact p q sPlus sMinus rows)
    {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) (l : ℤ) :
    evalCyclicPlus p q rows (fun k ↦ P.eval (staggeredCoord p sPlus h k)) l =
      P.eval (staggeredCoord q sMinus h l) :=
  ((isBidirectionalQuadExact_iff p q sPlus sMinus rows).mp hex).2.evalCyclicPlus_poly hP h l

/-- Finite periodic matrix `cyclicTransferMinus` preserves all constant vectors when `rows`
satisfies `IsBidirectionalQuadExact`. -/
theorem cyclicTransferMinus_mulVec_const {p q K : ℕ} [NeZero p] [NeZero q] [NeZero K]
    {sPlus sMinus : ℝ} {rows : Fin q → List (ℤ × ℝ)}
    (hex : IsBidirectionalQuadExact p q sPlus sMinus rows) (c : ℝ) :
    cyclicTransferMinus p q K rows *ᵥ (fun _ : Fin (p * K) ↦ c) = fun _ : Fin (q * K) ↦ c := by
  have hpK : NeZero (p * K) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne K)⟩
  ext i
  rw [cyclicTransferMinus_mulVec_eq_evalCyclicMinus, extendPeriodic_const_eq]
  simpa [Polynomial.eval_C] using hex.evalCyclicMinus_poly (P := Polynomial.C c)
    (by simp [Polynomial.natDegree_C]) 1 i.1

/-- Finite periodic matrix `cyclicTransferPlus` preserves all constant vectors when `rows`
satisfies `IsBidirectionalQuadExact`. -/
theorem cyclicTransferPlus_mulVec_const {p q K : ℕ} [NeZero p] [NeZero q] [NeZero K]
    {sPlus sMinus : ℝ} {rows : Fin q → List (ℤ × ℝ)}
    (hex : IsBidirectionalQuadExact p q sPlus sMinus rows) (c : ℝ) :
    cyclicTransferPlus p q K rows *ᵥ (fun _ : Fin (q * K) ↦ c) = fun _ : Fin (p * K) ↦ c := by
  have hqK : NeZero (q * K) := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne K)⟩
  ext j
  rw [cyclicTransferPlus_mulVec_eq_evalCyclicPlus, extendPeriodic_const_eq]
  simpa [Polynomial.eval_C] using hex.evalCyclicPlus_poly (P := Polynomial.C c)
    (by simp [Polynomial.natDegree_C]) 1 j.1

end IsBidirectionalQuadExact

/-! ### 3. All Twelve Explicit Compatible Staggered Interpolation Operators (Appendix B) -/

/-! #### 3.1 Grid spacing ratio `1:2` (`p = 1, q = 2`) -/

/-- Coarse-to-fine primal (`N`-grid) cyclic interpolation stencil at spacing ratio `1:2`. -/
noncomputable def stencil12N : Fin 2 → List (ℤ × ℝ) :=
  ![[(0, 1)], [(-1, -1 / 16), (0, 9 / 16), (1, 9 / 16), (2, -1 / 16)]]

/-- Shifted-cycle identity `(T^- f) 2 = f 1` for `stencil12N` at the start `r = 0` of cycle `m = 1`.
-/
theorem eval_stencil12N_two (f : ℤ → ℝ) : evalCyclicMinus 1 2 stencil12N f 2 = f 1 := by
  simpa [stencil12N] using evalCyclicMinus_one_cycle 1 1 stencil12N f

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2`) of `stencil12N`. -/
theorem isBidirectionalQuadExact_stencil12N : IsBidirectionalQuadExact 1 2 0 0 stencil12N := by
  refine ⟨fun r ↦ ?_, fun j0 ↦ ?_⟩
  · simp only [evalCyclicMinus_coe_fin]; fin_cases r <;> norm_num [stencil12N]
  · fin_cases j0; norm_num [evalCyclicPlus_def, Fin.sum_univ_two, stencil12N]

/-- Bidirectional degree-`≤ 2` polynomial exactness of `stencil12N` across all integer primal grid
nodes and mesh spacings `h`. -/
theorem stencil12N_poly_exact {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) :
    (∀ k : ℤ, evalCyclicMinus 1 2 stencil12N (fun j ↦ P.eval (staggeredCoord 2 0 h j)) k =
      P.eval (staggeredCoord 1 0 h k)) ∧
    (∀ l : ℤ, evalCyclicPlus 1 2 stencil12N (fun k ↦ P.eval (staggeredCoord 1 0 h k)) l =
      P.eval (staggeredCoord 2 0 h l)) :=
  ⟨isBidirectionalQuadExact_stencil12N.evalCyclicMinus_poly hP h,
    isBidirectionalQuadExact_stencil12N.evalCyclicPlus_poly hP h⟩

/-- Coarse-to-fine dual (`M`-grid) cyclic interpolation stencil at spacing ratio `1:2`. -/
noncomputable def stencil12M : Fin 2 → List (ℤ × ℝ) :=
  ![[(0, 5 / 32), (1, 15 / 16), (2, -3 / 32)], [(0, -3 / 32), (1, 15 / 16), (2, 5 / 32)]]

/-- Explicit dual-grid coordinate alignment for `stencil12M`: coarse `M`-node `j` sits at
`((j : ℝ) - 1 / 2) * 2 * h` while fine `M`-node `k` sits at `((k : ℝ) + 1 / 2) * h`. -/
theorem eval_stencil12M_coord_alignment (h : ℝ) (j k : ℤ) :
    staggeredCoord 2 (-1 / 2) h j = ((j : ℝ) - 1 / 2) * 2 * h ∧
      staggeredCoord 1 (1 / 2) h k = ((k : ℝ) + 1 / 2) * h := by
  rw [staggeredCoord_def, staggeredCoord_def]; push_cast; exact ⟨by ring, by ring⟩

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2`) of `stencil12M` with fine offset
`1 / 2` and coarse offset `-1 / 2`. -/
theorem isBidirectionalQuadExact_stencil12M :
    IsBidirectionalQuadExact 1 2 (1 / 2) (-1 / 2) stencil12M := by
  refine ⟨fun r ↦ ?_, fun j0 ↦ ?_⟩
  · simp only [evalCyclicMinus_coe_fin]; fin_cases r <;> norm_num [stencil12M]
  · fin_cases j0; norm_num [evalCyclicPlus_def, Fin.sum_univ_two, stencil12M]

/-- Bidirectional degree-`≤ 2` polynomial exactness of `stencil12M` with coarse `M`-nodes at
`((j : ℝ) - 1 / 2) * 2 * h` and fine `M`-nodes at `((k : ℝ) + 1 / 2) * h`. -/
theorem stencil12M_poly_exact {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) :
    (∀ k : ℤ, evalCyclicMinus 1 2 stencil12M
        (fun j ↦ P.eval (((j : ℝ) - 1 / 2) * 2 * h)) k = P.eval (((k : ℝ) + 1 / 2) * h)) ∧
    (∀ l : ℤ, evalCyclicPlus 1 2 stencil12M
        (fun k ↦ P.eval (((k : ℝ) + 1 / 2) * h)) l = P.eval (((l : ℝ) - 1 / 2) * 2 * h)) := by
  have hcM : (fun j : ℤ ↦ P.eval (((j : ℝ) - 1 / 2) * 2 * h)) =
      fun j ↦ P.eval (staggeredCoord 2 (-1 / 2) h j) :=
    funext fun j ↦ congr_arg P.eval ((eval_stencil12M_coord_alignment h j 0).1).symm
  have hcP : (fun k : ℤ ↦ P.eval (((k : ℝ) + 1 / 2) * h)) =
      fun k ↦ P.eval (staggeredCoord 1 (1 / 2) h k) :=
    funext fun k ↦ congr_arg P.eval ((eval_stencil12M_coord_alignment h 0 k).2).symm
  refine ⟨fun k ↦ ?_, fun l ↦ ?_⟩
  · rw [hcM, ← (eval_stencil12M_coord_alignment h 0 k).2]
    exact isBidirectionalQuadExact_stencil12M.evalCyclicMinus_poly hP h k
  · rw [hcP, ← (eval_stencil12M_coord_alignment h l 0).1]
    exact isBidirectionalQuadExact_stencil12M.evalCyclicPlus_poly hP h l

/-! #### 3.2 Grid spacing ratio `1:3` (`p = 1, q = 3`) -/

/-- Coarse-to-fine primal (`N`-grid) cyclic interpolation stencil at spacing ratio `1:3`. -/
noncomputable def stencil13N : Fin 3 → List (ℤ × ℝ) :=
  ![[(0, 1)], [(-1, -1 / 9), (0, 8 / 9), (1, 2 / 9)], [(0, 2 / 9), (1, 8 / 9), (2, -1 / 9)]]

/-- Shifted-cycle identity `(T^- f) 3 = f 1` for `stencil13N` at the start `r = 0` of cycle `m = 1`.
-/
theorem eval_stencil13N_three (f : ℤ → ℝ) : evalCyclicMinus 1 3 stencil13N f 3 = f 1 := by
  simpa [stencil13N] using evalCyclicMinus_one_cycle 1 2 stencil13N f

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2`) of `stencil13N`. -/
theorem isBidirectionalQuadExact_stencil13N : IsBidirectionalQuadExact 1 3 0 0 stencil13N := by
  refine ⟨fun r ↦ ?_, fun j0 ↦ ?_⟩
  · simp only [evalCyclicMinus_coe_fin]; fin_cases r <;> norm_num [stencil13N]
  · fin_cases j0; norm_num [evalCyclicPlus_def, Fin.sum_univ_three, stencil13N]

/-- Bidirectional degree-`≤ 2` polynomial exactness of `stencil13N` across all integer primal grid
nodes and mesh spacings `h`. -/
theorem stencil13N_poly_exact {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) :
    (∀ k : ℤ, evalCyclicMinus 1 3 stencil13N (fun j ↦ P.eval (staggeredCoord 3 0 h j)) k =
      P.eval (staggeredCoord 1 0 h k)) ∧
    (∀ l : ℤ, evalCyclicPlus 1 3 stencil13N (fun k ↦ P.eval (staggeredCoord 1 0 h k)) l =
      P.eval (staggeredCoord 3 0 h l)) :=
  ⟨isBidirectionalQuadExact_stencil13N.evalCyclicMinus_poly hP h,
    isBidirectionalQuadExact_stencil13N.evalCyclicPlus_poly hP h⟩

/-- Coarse-to-fine dual (`M`-grid) cyclic interpolation stencil at spacing ratio `1:3`. -/
noncomputable def stencil13M : Fin 3 → List (ℤ × ℝ) :=
  ![[(-1, 2 / 9), (0, 8 / 9), (1, -1 / 9)], [(0, 1)], [(-1, -1 / 9), (0, 8 / 9), (1, 2 / 9)]]

/-- Coincident dual-node identity `(T^- f) 1 = f 0` for `stencil13M` at `x^+_1 = 3h/2 = x^-_0`. -/
theorem eval_stencil13M_one (f : ℤ → ℝ) : evalCyclicMinus 1 3 stencil13M f 1 = f 0 := by
  simpa [stencil13M] using evalCyclicMinus_coe_fin 1 3 stencil13M f 1

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2`) of `stencil13M`. -/
theorem isBidirectionalQuadExact_stencil13M :
    IsBidirectionalQuadExact 1 3 (1 / 2) (1 / 2) stencil13M := by
  refine ⟨fun r ↦ ?_, fun j0 ↦ ?_⟩
  · simp only [evalCyclicMinus_coe_fin]; fin_cases r <;> norm_num [stencil13M]
  · fin_cases j0; norm_num [evalCyclicPlus_def, Fin.sum_univ_three, stencil13M]

/-- Bidirectional degree-`≤ 2` polynomial exactness of `stencil13M` across all integer dual grid
nodes and mesh spacings `h`. -/
theorem stencil13M_poly_exact {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) :
    (∀ k : ℤ, evalCyclicMinus 1 3 stencil13M
        (fun j ↦ P.eval (staggeredCoord 3 (1 / 2) h j)) k =
      P.eval (staggeredCoord 1 (1 / 2) h k)) ∧
    (∀ l : ℤ, evalCyclicPlus 1 3 stencil13M
        (fun k ↦ P.eval (staggeredCoord 1 (1 / 2) h k)) l =
      P.eval (staggeredCoord 3 (1 / 2) h l)) :=
  ⟨isBidirectionalQuadExact_stencil13M.evalCyclicMinus_poly hP h,
    isBidirectionalQuadExact_stencil13M.evalCyclicPlus_poly hP h⟩

/-! #### 3.3 Grid spacing ratio `2:3` (`p = 2, q = 3`) -/

/-- Coarse-to-fine primal (`N`-grid) cyclic interpolation stencil at spacing ratio `2:3`. -/
noncomputable def stencil23N : Fin 3 → List (ℤ × ℝ) :=
  ![[(0, 1)],
    [(-1, -11 / 288), (0, 1 / 3), (1, 113 / 144), (2, -1 / 12), (3, 1 / 288)],
    [(-1, 1 / 288), (0, -1 / 12), (1, 113 / 144), (2, 1 / 3), (3, -11 / 288)]]

/-- Shifted-cycle identity `(T^- f) 3 = f 2` for `stencil23N` at the start `r = 0` of cycle `m = 1`.
-/
theorem eval_stencil23N_three (f : ℤ → ℝ) : evalCyclicMinus 2 3 stencil23N f 3 = f 2 := by
  simpa [stencil23N] using evalCyclicMinus_one_cycle 2 2 stencil23N f

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2`) of `stencil23N`. -/
theorem isBidirectionalQuadExact_stencil23N : IsBidirectionalQuadExact 2 3 0 0 stencil23N := by
  refine ⟨fun r ↦ ?_, fun j0 ↦ ?_⟩
  · simp only [evalCyclicMinus_coe_fin]; fin_cases r <;> norm_num [stencil23N]
  · fin_cases j0 <;> norm_num [evalCyclicPlus_def, Fin.sum_univ_three, stencil23N]

/-- Bidirectional degree-`≤ 2` polynomial exactness of `stencil23N` across all integer primal grid
nodes and mesh spacings `h`. -/
theorem stencil23N_poly_exact {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) :
    (∀ k : ℤ, evalCyclicMinus 2 3 stencil23N (fun j ↦ P.eval (staggeredCoord 3 0 h j)) k =
      P.eval (staggeredCoord 2 0 h k)) ∧
    (∀ l : ℤ, evalCyclicPlus 2 3 stencil23N (fun k ↦ P.eval (staggeredCoord 2 0 h k)) l =
      P.eval (staggeredCoord 3 0 h l)) :=
  ⟨isBidirectionalQuadExact_stencil23N.evalCyclicMinus_poly hP h,
    isBidirectionalQuadExact_stencil23N.evalCyclicPlus_poly hP h⟩

/-- Coarse-to-fine dual (`M`-grid) cyclic interpolation stencil at spacing ratio `2:3`. -/
noncomputable def stencil23M : Fin 3 → List (ℤ × ℝ) :=
  ![[(-1, 101 / 1152), (0, 1153 / 1152), (1, -113 / 1152), (2, 11 / 1152)],
    [(-1, -1 / 16), (0, 9 / 16), (1, 9 / 16), (2, -1 / 16)],
    [(-1, 11 / 1152), (0, -113 / 1152), (1, 1153 / 1152), (2, 101 / 1152)]]

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2`) of `stencil23M`. -/
theorem isBidirectionalQuadExact_stencil23M :
    IsBidirectionalQuadExact 2 3 (1 / 2) (1 / 2) stencil23M := by
  refine ⟨fun r ↦ ?_, fun j0 ↦ ?_⟩
  · simp only [evalCyclicMinus_coe_fin]; fin_cases r <;> norm_num [stencil23M]
  · fin_cases j0 <;> norm_num [evalCyclicPlus_def, Fin.sum_univ_three, stencil23M]

/-- Bidirectional degree-`≤ 2` polynomial exactness of `stencil23M` across all integer dual grid
nodes and mesh spacings `h`. -/
theorem stencil23M_poly_exact {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) :
    (∀ k : ℤ, evalCyclicMinus 2 3 stencil23M
        (fun j ↦ P.eval (staggeredCoord 3 (1 / 2) h j)) k =
      P.eval (staggeredCoord 2 (1 / 2) h k)) ∧
    (∀ l : ℤ, evalCyclicPlus 2 3 stencil23M
        (fun k ↦ P.eval (staggeredCoord 2 (1 / 2) h k)) l =
      P.eval (staggeredCoord 3 (1 / 2) h l)) :=
  ⟨isBidirectionalQuadExact_stencil23M.evalCyclicMinus_poly hP h,
    isBidirectionalQuadExact_stencil23M.evalCyclicPlus_poly hP h⟩

/-! #### 3.4 Grid spacing ratio `1:4` (`p = 1, q = 4`) -/

/-- Coarse-to-fine primal (`N`-grid) cyclic interpolation stencil at spacing ratio `1:4`. -/
noncomputable def stencil14N : Fin 4 → List (ℤ × ℝ) :=
  ![[(0, 1)],
    [(-1, -3 / 32), (0, 15 / 16), (1, 5 / 32)],
    [(-1, -1 / 16), (0, 9 / 16), (1, 9 / 16), (2, -1 / 16)],
    [(0, 5 / 32), (1, 15 / 16), (2, -3 / 32)]]

/-- Shifted-cycle identity `(T^- f) 4 = f 1` for `stencil14N` at the start `r = 0` of cycle `m = 1`.
-/
theorem eval_stencil14N_four (f : ℤ → ℝ) : evalCyclicMinus 1 4 stencil14N f 4 = f 1 := by
  simpa [stencil14N] using evalCyclicMinus_one_cycle 1 3 stencil14N f

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2`) of `stencil14N`. -/
theorem isBidirectionalQuadExact_stencil14N : IsBidirectionalQuadExact 1 4 0 0 stencil14N := by
  refine ⟨fun r ↦ ?_, fun j0 ↦ ?_⟩
  · simp only [evalCyclicMinus_coe_fin]; fin_cases r <;> norm_num [stencil14N]
  · fin_cases j0; norm_num [evalCyclicPlus_def, Fin.sum_univ_four, stencil14N]

/-- Bidirectional degree-`≤ 2` polynomial exactness of `stencil14N` across all integer primal grid
nodes and mesh spacings `h`. -/
theorem stencil14N_poly_exact {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) :
    (∀ k : ℤ, evalCyclicMinus 1 4 stencil14N (fun j ↦ P.eval (staggeredCoord 4 0 h j)) k =
      P.eval (staggeredCoord 1 0 h k)) ∧
    (∀ l : ℤ, evalCyclicPlus 1 4 stencil14N (fun k ↦ P.eval (staggeredCoord 1 0 h k)) l =
      P.eval (staggeredCoord 4 0 h l)) :=
  ⟨isBidirectionalQuadExact_stencil14N.evalCyclicMinus_poly hP h,
    isBidirectionalQuadExact_stencil14N.evalCyclicPlus_poly hP h⟩

/-- Coarse-to-fine dual (`M`-grid) cyclic interpolation stencil at spacing ratio `1:4`. -/
noncomputable def stencil14M : Fin 4 → List (ℤ × ℝ) :=
  ![[(-1, 33 / 128), (0, 55 / 64), (1, -15 / 128)],
    [(-1, 9 / 128), (0, 63 / 64), (1, -7 / 128)],
    [(-1, -7 / 128), (0, 63 / 64), (1, 9 / 128)],
    [(-1, -15 / 128), (0, 55 / 64), (1, 33 / 128)]]

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2`) of `stencil14M`. -/
theorem isBidirectionalQuadExact_stencil14M :
    IsBidirectionalQuadExact 1 4 (1 / 2) (1 / 2) stencil14M := by
  refine ⟨fun r ↦ ?_, fun j0 ↦ ?_⟩
  · simp only [evalCyclicMinus_coe_fin]; fin_cases r <;> norm_num [stencil14M]
  · fin_cases j0; norm_num [evalCyclicPlus_def, Fin.sum_univ_four, stencil14M]

/-- Bidirectional degree-`≤ 2` polynomial exactness of `stencil14M` across all integer dual grid
nodes and mesh spacings `h`. -/
theorem stencil14M_poly_exact {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) :
    (∀ k : ℤ, evalCyclicMinus 1 4 stencil14M
        (fun j ↦ P.eval (staggeredCoord 4 (1 / 2) h j)) k =
      P.eval (staggeredCoord 1 (1 / 2) h k)) ∧
    (∀ l : ℤ, evalCyclicPlus 1 4 stencil14M
        (fun k ↦ P.eval (staggeredCoord 1 (1 / 2) h k)) l =
      P.eval (staggeredCoord 4 (1 / 2) h l)) :=
  ⟨isBidirectionalQuadExact_stencil14M.evalCyclicMinus_poly hP h,
    isBidirectionalQuadExact_stencil14M.evalCyclicPlus_poly hP h⟩

/-! #### 3.5 Grid spacing ratio `3:4` (`p = 3, q = 4`) -/

/-- Coarse-to-fine primal (`N`-grid) cyclic interpolation stencil at spacing ratio `3:4`. -/
noncomputable def stencil34N : Fin 4 → List (ℤ × ℝ) :=
  ![[(0, 1)],
    [(-1, -119 / 4320), (0, 67 / 288), (1, 629 / 720), (2, -367 / 4320), (3, 1 / 160)],
    [(-1, 7 / 2160), (0, -13 / 180), (1, 1229 / 2160), (2, 1229 / 2160), (3, -13 / 180),
      (4, 7 / 2160)],
    [(0, 1 / 160), (1, -367 / 4320), (2, 629 / 720), (3, 67 / 288), (4, -119 / 4320)]]

/-- Shifted-cycle identity `(T^- f) 4 = f 3` for `stencil34N` at the start `r = 0` of cycle `m = 1`.
-/
theorem eval_stencil34N_four (f : ℤ → ℝ) : evalCyclicMinus 3 4 stencil34N f 4 = f 3 := by
  simpa [stencil34N] using evalCyclicMinus_one_cycle 3 3 stencil34N f

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2`) of `stencil34N`. -/
theorem isBidirectionalQuadExact_stencil34N : IsBidirectionalQuadExact 3 4 0 0 stencil34N := by
  refine ⟨fun r ↦ ?_, fun j0 ↦ ?_⟩
  · simp only [evalCyclicMinus_coe_fin]; fin_cases r <;> norm_num [stencil34N]
  · fin_cases j0 <;> norm_num [evalCyclicPlus_def, Fin.sum_univ_four, stencil34N]

/-- Bidirectional degree-`≤ 2` polynomial exactness of `stencil34N` across all integer primal grid
nodes and mesh spacings `h`. -/
theorem stencil34N_poly_exact {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) :
    (∀ k : ℤ, evalCyclicMinus 3 4 stencil34N (fun j ↦ P.eval (staggeredCoord 4 0 h j)) k =
      P.eval (staggeredCoord 3 0 h k)) ∧
    (∀ l : ℤ, evalCyclicPlus 3 4 stencil34N (fun k ↦ P.eval (staggeredCoord 3 0 h k)) l =
      P.eval (staggeredCoord 4 0 h l)) :=
  ⟨isBidirectionalQuadExact_stencil34N.evalCyclicMinus_poly hP h,
    isBidirectionalQuadExact_stencil34N.evalCyclicPlus_poly hP h⟩

/-- Coarse-to-fine dual (`M`-grid) cyclic interpolation stencil at spacing ratio `3:4`. -/
noncomputable def stencil34M : Fin 4 → List (ℤ × ℝ) :=
  ![[(-1, 35 / 576), (0, 389 / 384), (1, -1 / 12), (2, 11 / 1152)],
    [(-1, -77 / 1728), (0, 1325 / 3456), (1, 3 / 4), (2, -335 / 3456), (3, 7 / 864)],
    [(-1, 7 / 864), (0, -335 / 3456), (1, 3 / 4), (2, 1325 / 3456), (3, -77 / 1728)],
    [(0, 11 / 1152), (1, -1 / 12), (2, 389 / 384), (3, 35 / 576)]]

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2`) of `stencil34M`. -/
theorem isBidirectionalQuadExact_stencil34M :
    IsBidirectionalQuadExact 3 4 (1 / 2) (1 / 2) stencil34M := by
  refine ⟨fun r ↦ ?_, fun j0 ↦ ?_⟩
  · simp only [evalCyclicMinus_coe_fin]; fin_cases r <;> norm_num [stencil34M]
  · fin_cases j0 <;> norm_num [evalCyclicPlus_def, Fin.sum_univ_four, stencil34M]

/-- Bidirectional degree-`≤ 2` polynomial exactness of `stencil34M` across all integer dual grid
nodes and mesh spacings `h`. -/
theorem stencil34M_poly_exact {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) :
    (∀ k : ℤ, evalCyclicMinus 3 4 stencil34M
        (fun j ↦ P.eval (staggeredCoord 4 (1 / 2) h j)) k =
      P.eval (staggeredCoord 3 (1 / 2) h k)) ∧
    (∀ l : ℤ, evalCyclicPlus 3 4 stencil34M
        (fun k ↦ P.eval (staggeredCoord 3 (1 / 2) h k)) l =
      P.eval (staggeredCoord 4 (1 / 2) h l)) :=
  ⟨isBidirectionalQuadExact_stencil34M.evalCyclicMinus_poly hP h,
    isBidirectionalQuadExact_stencil34M.evalCyclicPlus_poly hP h⟩

/-! #### 3.6 Alternative `2:3` compatible interpolation pair (`p = 2, q = 3`) -/

/-- Alternative coarse-to-fine primal (`N`-grid) cyclic interpolation stencil at ratio `2:3`. -/
noncomputable def stencil23AltN : Fin 3 → List (ℤ × ℝ) :=
  ![[(-2, -1 / 96), (-1, 1 / 24), (0, 15 / 16), (1, 1 / 24), (2, -1 / 96)],
    [(-1, -13 / 288), (0, 103 / 288), (1, 217 / 288), (2, -19 / 288)],
    [(0, -19 / 288), (1, 217 / 288), (2, 103 / 288), (3, -13 / 288)]]

/-- Shifted-cycle formula for `stencil23AltN` at `k = 3` (`m = 1, r = 0`):
`(T^- f) 3 = -(1/96) f 0 + (1/24) f 1 + (15/16) f 2 + (1/24) f 3 - (1/96) f 4`. -/
theorem eval_stencil23AltN_three (f : ℤ → ℝ) :
    evalCyclicMinus 2 3 stencil23AltN f 3 =
      (-1 / 96 : ℝ) * f 0 + (1 / 24) * f 1 + (15 / 16) * f 2 +
        (1 / 24) * f 3 - (1 / 96) * f 4 := by
  have h := evalCyclicMinus_one_cycle 2 2 stencil23AltN f
  norm_num [stencil23AltN] at h ⊢
  linarith

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2`) of `stencil23AltN`. -/
theorem isBidirectionalQuadExact_stencil23AltN :
    IsBidirectionalQuadExact 2 3 0 0 stencil23AltN := by
  refine ⟨fun r ↦ ?_, fun j0 ↦ ?_⟩
  · simp only [evalCyclicMinus_coe_fin]; fin_cases r <;> norm_num [stencil23AltN]
  · fin_cases j0 <;> norm_num [evalCyclicPlus_def, Fin.sum_univ_three, stencil23AltN]

/-- Bidirectional degree-`≤ 2` polynomial exactness of `stencil23AltN` across all integer primal
grid nodes and mesh spacings `h`. -/
theorem stencil23AltN_poly_exact {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) :
    (∀ k : ℤ, evalCyclicMinus 2 3 stencil23AltN (fun j ↦ P.eval (staggeredCoord 3 0 h j)) k =
      P.eval (staggeredCoord 2 0 h k)) ∧
    (∀ l : ℤ, evalCyclicPlus 2 3 stencil23AltN (fun k ↦ P.eval (staggeredCoord 2 0 h k)) l =
      P.eval (staggeredCoord 3 0 h l)) :=
  ⟨isBidirectionalQuadExact_stencil23AltN.evalCyclicMinus_poly hP h,
    isBidirectionalQuadExact_stencil23AltN.evalCyclicPlus_poly hP h⟩

/-- Alternative coarse-to-fine dual (`M`-grid) cyclic interpolation stencil at ratio `2:3`. -/
noncomputable def stencil23AltM : Fin 3 → List (ℤ × ℝ) :=
  ![[(-2, -11 / 576), (-1, 89 / 576), (0, 527 / 576), (1, -29 / 576)],
    [(-1, -1 / 16), (0, 9 / 16), (1, 9 / 16), (2, -1 / 16)],
    [(0, -29 / 576), (1, 527 / 576), (2, 89 / 576), (3, -11 / 576)]]

/-- Bidirectional reference-cycle quadratic exactness (`deg ≤ 2`) of `stencil23AltM`. -/
theorem isBidirectionalQuadExact_stencil23AltM :
    IsBidirectionalQuadExact 2 3 (1 / 2) (1 / 2) stencil23AltM := by
  refine ⟨fun r ↦ ?_, fun j0 ↦ ?_⟩
  · simp only [evalCyclicMinus_coe_fin]; fin_cases r <;> norm_num [stencil23AltM]
  · fin_cases j0 <;> norm_num [evalCyclicPlus_def, Fin.sum_univ_three, stencil23AltM]

/-- Bidirectional degree-`≤ 2` polynomial exactness of `stencil23AltM` across all integer dual grid
nodes and mesh spacings `h`. -/
theorem stencil23AltM_poly_exact {P : ℝ[X]} (hP : P.natDegree ≤ 2) (h : ℝ) :
    (∀ k : ℤ, evalCyclicMinus 2 3 stencil23AltM
        (fun j ↦ P.eval (staggeredCoord 3 (1 / 2) h j)) k =
      P.eval (staggeredCoord 2 (1 / 2) h k)) ∧
    (∀ l : ℤ, evalCyclicPlus 2 3 stencil23AltM
        (fun k ↦ P.eval (staggeredCoord 2 (1 / 2) h k)) l =
      P.eval (staggeredCoord 3 (1 / 2) h l)) :=
  ⟨isBidirectionalQuadExact_stencil23AltM.evalCyclicMinus_poly hP h,
    isBidirectionalQuadExact_stencil23AltM.evalCyclicPlus_poly hP h⟩

/-! ### 4. Two-Dimensional Kronecker Interface Operators and Non-Uniqueness at Ratio `2:3` -/

/-- Bundle of one-dimensional lateral (`x` and `y`) primal (`N`-grid) and dual (`M`-grid) transfer
matrices across a horizontal nonconforming interface between a fine (`+`) subdomain and a coarse
(`-`) subdomain. -/
structure InterfaceTransfer1DPair (nxP mxP nyP myP nxM mxM nyM myM : ℕ) where
  /-- Coarse-to-fine (`-` to `+`) transfer matrix on the `x`-direction primal `N`-grid. -/
  txNMinus : Matrix (Fin nxP) (Fin nxM) ℝ
  /-- Fine-to-coarse (`+` to `-`) transfer matrix on the `x`-direction primal `N`-grid. -/
  txNPlus : Matrix (Fin nxM) (Fin nxP) ℝ
  /-- Coarse-to-fine (`-` to `+`) transfer matrix on the `x`-direction dual `M`-grid. -/
  txMMinus : Matrix (Fin mxP) (Fin mxM) ℝ
  /-- Fine-to-coarse (`+` to `-`) transfer matrix on the `x`-direction dual `M`-grid. -/
  txMPlus : Matrix (Fin mxM) (Fin mxP) ℝ
  /-- Coarse-to-fine (`-` to `+`) transfer matrix on the `y`-direction primal `N`-grid. -/
  tyNMinus : Matrix (Fin nyP) (Fin nyM) ℝ
  /-- Fine-to-coarse (`+` to `-`) transfer matrix on the `y`-direction primal `N`-grid. -/
  tyNPlus : Matrix (Fin nyM) (Fin nyP) ℝ
  /-- Coarse-to-fine (`-` to `+`) transfer matrix on the `y`-direction dual `M`-grid. -/
  tyMMinus : Matrix (Fin myP) (Fin myM) ℝ
  /-- Fine-to-coarse (`+` to `-`) transfer matrix on the `y`-direction dual `M`-grid. -/
  tyMPlus : Matrix (Fin myM) (Fin myP) ℝ

namespace InterfaceTransfer1DPair

section KroneckerDefs
variable {nxP mxP nyP myP nxM mxM nyM myM : ℕ}
  (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)

/-- Fine-to-coarse 2D Kronecker transfer operator `T^{Σ^+_{xz}} = T^{V^+_x} = T^M_{x^+} ⊗ T^N_{y^+}`
on the `(M_x, N_y)` staggered interface lattice. -/
def txzPlus : Matrix (Fin mxM × Fin nyM) (Fin mxP × Fin nyP) ℝ :=
  Matrix.kroneckerMap (· * ·) B.txMPlus B.tyNPlus
theorem txzPlus_def : B.txzPlus = Matrix.kroneckerMap (· * ·) B.txMPlus B.tyNPlus := by rfl
@[simp, grind =] theorem txzPlus_apply (q : Fin mxM × Fin nyM) (p : Fin mxP × Fin nyP) :
    B.txzPlus q p = B.txMPlus q.1 p.1 * B.tyNPlus q.2 p.2 := by rfl

/-- Coarse-to-fine 2D Kronecker transfer operator `T^{Σ^-_{xz}} = T^{V^-_x} = T^M_{x^-} ⊗ T^N_{y^-}`
on the `(M_x, N_y)` staggered interface lattice. -/
def txzMinus : Matrix (Fin mxP × Fin nyP) (Fin mxM × Fin nyM) ℝ :=
  Matrix.kroneckerMap (· * ·) B.txMMinus B.tyNMinus
theorem txzMinus_def : B.txzMinus = Matrix.kroneckerMap (· * ·) B.txMMinus B.tyNMinus := by rfl
@[simp, grind =] theorem txzMinus_apply (p : Fin mxP × Fin nyP) (q : Fin mxM × Fin nyM) :
    B.txzMinus p q = B.txMMinus p.1 q.1 * B.tyNMinus p.2 q.2 := by rfl

/-- Fine-to-coarse 2D Kronecker transfer operator `T^{Σ^+_{yz}} = T^{V^+_y} = T^N_{x^+} ⊗ T^M_{y^+}`
on the `(N_x, M_y)` staggered interface lattice. -/
def tyzPlus : Matrix (Fin nxM × Fin myM) (Fin nxP × Fin myP) ℝ :=
  Matrix.kroneckerMap (· * ·) B.txNPlus B.tyMPlus
theorem tyzPlus_def : B.tyzPlus = Matrix.kroneckerMap (· * ·) B.txNPlus B.tyMPlus := by rfl
@[simp, grind =] theorem tyzPlus_apply (q : Fin nxM × Fin myM) (p : Fin nxP × Fin myP) :
    B.tyzPlus q p = B.txNPlus q.1 p.1 * B.tyMPlus q.2 p.2 := by rfl

/-- Coarse-to-fine 2D Kronecker transfer operator `T^{Σ^-_{yz}} = T^{V^-_y} = T^N_{x^-} ⊗ T^M_{y^-}`
on the `(N_x, M_y)` staggered interface lattice. -/
def tyzMinus : Matrix (Fin nxP × Fin myP) (Fin nxM × Fin myM) ℝ :=
  Matrix.kroneckerMap (· * ·) B.txNMinus B.tyMMinus
theorem tyzMinus_def : B.tyzMinus = Matrix.kroneckerMap (· * ·) B.txNMinus B.tyMMinus := by rfl
@[simp, grind =] theorem tyzMinus_apply (p : Fin nxP × Fin myP) (q : Fin nxM × Fin myM) :
    B.tyzMinus p q = B.txNMinus p.1 q.1 * B.tyMMinus p.2 q.2 := by rfl

/-- Fine-to-coarse 2D Kronecker transfer operator `T^{Σ^+_{zz}} = T^{V^+_z} = T^N_{x^+} ⊗ T^N_{y^+}`
on the `(N_x, N_y)` staggered interface lattice. -/
def tzzPlus : Matrix (Fin nxM × Fin nyM) (Fin nxP × Fin nyP) ℝ :=
  Matrix.kroneckerMap (· * ·) B.txNPlus B.tyNPlus
theorem tzzPlus_def : B.tzzPlus = Matrix.kroneckerMap (· * ·) B.txNPlus B.tyNPlus := by rfl
@[simp, grind =] theorem tzzPlus_apply (q : Fin nxM × Fin nyM) (p : Fin nxP × Fin nyP) :
    B.tzzPlus q p = B.txNPlus q.1 p.1 * B.tyNPlus q.2 p.2 := by rfl

/-- Coarse-to-fine 2D Kronecker transfer operator `T^{Σ^-_{zz}} = T^{V^-_z} = T^N_{x^-} ⊗ T^N_{y^-}`
on the `(N_x, N_y)` staggered interface lattice. -/
def tzzMinus : Matrix (Fin nxP × Fin nyP) (Fin nxM × Fin nyM) ℝ :=
  Matrix.kroneckerMap (· * ·) B.txNMinus B.tyNMinus
theorem tzzMinus_def : B.tzzMinus = Matrix.kroneckerMap (· * ·) B.txNMinus B.tyNMinus := by rfl
@[simp, grind =] theorem tzzMinus_apply (p : Fin nxP × Fin nyP) (q : Fin nxM × Fin nyM) :
    B.tzzMinus p q = B.txNMinus p.1 q.1 * B.tyNMinus p.2 q.2 := by rfl

/-- Joint 1D norm-compatibility condition (`A_+ T_- = (A_- T_+)^T`) for all four directional
building-block pairs `(txN, txM, tyN, tyM)`. -/
def IsCompatible1D (axNP : Fin nxP → ℝ) (axMP : Fin mxP → ℝ)
    (ayNP : Fin nyP → ℝ) (ayMP : Fin myP → ℝ)
    (axNM : Fin nxM → ℝ) (axMM : Fin mxM → ℝ)
    (ayNM : Fin nyM → ℝ) (ayMM : Fin myM → ℝ) : Prop :=
  IsCompatibleTransfer axNP axNM B.txNMinus B.txNPlus ∧
    IsCompatibleTransfer axMP axMM B.txMMinus B.txMPlus ∧
    IsCompatibleTransfer ayNP ayNM B.tyNMinus B.tyNPlus ∧
    IsCompatibleTransfer ayMP ayMM B.tyMMinus B.tyMPlus

theorem isCompatible1D_def (axNP : Fin nxP → ℝ) (axMP : Fin mxP → ℝ)
    (ayNP : Fin nyP → ℝ) (ayMP : Fin myP → ℝ)
    (axNM : Fin nxM → ℝ) (axMM : Fin mxM → ℝ)
    (ayNM : Fin nyM → ℝ) (ayMM : Fin myM → ℝ) :
    B.IsCompatible1D axNP axMP ayNP ayMP axNM axMM ayNM ayMM =
      (IsCompatibleTransfer axNP axNM B.txNMinus B.txNPlus ∧
        IsCompatibleTransfer axMP axMM B.txMMinus B.txMPlus ∧
        IsCompatibleTransfer ayNP ayNM B.tyNMinus B.tyNPlus ∧
        IsCompatibleTransfer ayMP ayMM B.tyMMinus B.tyMPlus) := by rfl

@[simp, grind =] theorem isCompatible1D_iff (axNP : Fin nxP → ℝ) (axMP : Fin mxP → ℝ)
    (ayNP : Fin nyP → ℝ) (ayMP : Fin myP → ℝ)
    (axNM : Fin nxM → ℝ) (axMM : Fin mxM → ℝ)
    (ayNM : Fin nyM → ℝ) (ayMM : Fin myM → ℝ) :
    B.IsCompatible1D axNP axMP ayNP ayMP axNM axMM ayNM ayMM ↔
      IsCompatibleTransfer axNP axNM B.txNMinus B.txNPlus ∧
        IsCompatibleTransfer axMP axMM B.txMMinus B.txMPlus ∧
        IsCompatibleTransfer ayNP ayNM B.tyNMinus B.tyNPlus ∧
        IsCompatibleTransfer ayMP ayMM B.tyMMinus B.tyMPlus := by
  rw [isCompatible1D_def]

end KroneckerDefs

section Compatibility2D
variable {nxP mxP nyP myP nxM mxM nyM myM : ℕ}
  {B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM}
  {axNP : Fin nxP → ℝ} {axMP : Fin mxP → ℝ} {ayNP : Fin nyP → ℝ} {ayMP : Fin myP → ℝ}
  {axNM : Fin nxM → ℝ} {axMM : Fin mxM → ℝ} {ayNM : Fin nyM → ℝ} {ayMM : Fin myM → ℝ}

/-- One-dimensional compatibility implies 2D surface norm-compatibility of `(txzMinus, txzPlus)`
with respect to the product face weights `faceWeight2D axMP ayNP` and `faceWeight2D axMM ayNM`. -/
theorem IsCompatible1D.isCompatibleTransfer_txz
    (h1D : B.IsCompatible1D axNP axMP ayNP ayMP axNM axMM ayNM ayMM) :
    IsCompatibleTransfer (faceWeight2D axMP ayNP) (faceWeight2D axMM ayNM)
      B.txzMinus B.txzPlus := by
  obtain ⟨_, hxM, hyN, _⟩ := (B.isCompatible1D_iff _ _ _ _ _ _ _ _).mp h1D
  rw [faceWeight2D_def, faceWeight2D_def, B.txzMinus_def, B.txzPlus_def]
  exact hxM.kronecker hyN

/-- One-dimensional compatibility implies 2D surface norm-compatibility of `(tyzMinus, tyzPlus)`
with respect to the product face weights `faceWeight2D axNP ayMP` and `faceWeight2D axNM ayMM`. -/
theorem IsCompatible1D.isCompatibleTransfer_tyz
    (h1D : B.IsCompatible1D axNP axMP ayNP ayMP axNM axMM ayNM ayMM) :
    IsCompatibleTransfer (faceWeight2D axNP ayMP) (faceWeight2D axNM ayMM)
      B.tyzMinus B.tyzPlus := by
  obtain ⟨hxN, _, _, hyM⟩ := (B.isCompatible1D_iff _ _ _ _ _ _ _ _).mp h1D
  rw [faceWeight2D_def, faceWeight2D_def, B.tyzMinus_def, B.tyzPlus_def]
  exact hxN.kronecker hyM

/-- One-dimensional compatibility implies 2D surface norm-compatibility of `(tzzMinus, tzzPlus)`
with respect to the product face weights `faceWeight2D axNP ayNP` and `faceWeight2D axNM ayNM`. -/
theorem IsCompatible1D.isCompatibleTransfer_tzz
    (h1D : B.IsCompatible1D axNP axMP ayNP ayMP axNM axMM ayNM ayMM) :
    IsCompatibleTransfer (faceWeight2D axNP ayNP) (faceWeight2D axNM ayNM)
      B.tzzMinus B.tzzPlus := by
  obtain ⟨hxN, _, hyN, _⟩ := (B.isCompatible1D_iff _ _ _ _ _ _ _ _).mp h1D
  rw [faceWeight2D_def, faceWeight2D_def, B.tzzMinus_def, B.tzzPlus_def]
  exact hxN.kronecker hyN

/-- Exact three-component horizontal interface energy cancellation: under `B.IsCompatible1D`, the
sum of the unpenalized interface boundary power and the split-SAT traction-velocity jump penalties
across `(Σ_{xz}, V_x)`, `(Σ_{yz}, V_y)`, and `(Σ_{zz}, V_z)` vanishes identically. -/
theorem IsCompatible1D.horizontal_interface_sat_cancel
    (h1D : B.IsCompatible1D axNP axMP ayNP ayMP axNM axMM ayNM ayMM)
    (sxzP vxP : Fin mxP × Fin nyP → ℝ) (sxzM vxM : Fin mxM × Fin nyM → ℝ)
    (syzP vyP : Fin nxP × Fin myP → ℝ) (syzM vyM : Fin nxM × Fin myM → ℝ)
    (szzP vzP : Fin nxP × Fin nyP → ℝ) (szzM vzM : Fin nxM × Fin nyM → ℝ) :
    let wxzP := faceWeight2D axMP ayNP
    let wxzM := faceWeight2D axMM ayNM
    let wyzP := faceWeight2D axNP ayMP
    let wyzM := faceWeight2D axNM ayMM
    let wzzP := faceWeight2D axNP ayNP
    let wzzM := faceWeight2D axNM ayNM
    (-wInner wxzP sxzP vxP + wInner wxzM sxzM vxM
      + (1 / 2 : ℝ) * wInner wxzP vxP (sxzP - B.txzMinus *ᵥ sxzM)
      + (1 / 2 : ℝ) * wInner wxzP sxzP (vxP - B.txzMinus *ᵥ vxM)
      - (1 / 2 : ℝ) * wInner wxzM vxM (sxzM - B.txzPlus *ᵥ sxzP)
      - (1 / 2 : ℝ) * wInner wxzM sxzM (vxM - B.txzPlus *ᵥ vxP)) +
    (-wInner wyzP syzP vyP + wInner wyzM syzM vyM
      + (1 / 2 : ℝ) * wInner wyzP vyP (syzP - B.tyzMinus *ᵥ syzM)
      + (1 / 2 : ℝ) * wInner wyzP syzP (vyP - B.tyzMinus *ᵥ vyM)
      - (1 / 2 : ℝ) * wInner wyzM vyM (syzM - B.tyzPlus *ᵥ syzP)
      - (1 / 2 : ℝ) * wInner wyzM syzM (vyM - B.tyzPlus *ᵥ vyP)) +
    (-wInner wzzP szzP vzP + wInner wzzM szzM vzM
      + (1 / 2 : ℝ) * wInner wzzP vzP (szzP - B.tzzMinus *ᵥ szzM)
      + (1 / 2 : ℝ) * wInner wzzP szzP (vzP - B.tzzMinus *ᵥ vzM)
      - (1 / 2 : ℝ) * wInner wzzM vzM (szzM - B.tzzPlus *ᵥ szzP)
      - (1 / 2 : ℝ) * wInner wzzM szzM (vzM - B.tzzPlus *ᵥ vzP)) = 0 := by
  dsimp only
  rw [compatible_interface_sat_cancel h1D.isCompatibleTransfer_txz sxzP vxP sxzM vxM,
    compatible_interface_sat_cancel h1D.isCompatibleTransfer_tyz syzP vyP syzM vyM,
    compatible_interface_sat_cancel h1D.isCompatibleTransfer_tzz szzP vzP szzM vzM]
  ring

end Compatibility2D

end InterfaceTransfer1DPair

/-- Periodic horizontal 2D interface transfer bundle built from cyclic 1D primal (`rowsN`) and dual
(`rowsM`) stencils at spacing ratio `p : q` with lateral cycle counts `Kx` and `Ky`. -/
noncomputable def periodicInterfaceTransfer (p q Kx Ky : ℕ)
    (rowsN rowsM : Fin q → List (ℤ × ℝ)) :
    InterfaceTransfer1DPair (q * Kx) (q * Kx) (q * Ky) (q * Ky)
      (p * Kx) (p * Kx) (p * Ky) (p * Ky) where
  txNMinus := cyclicTransferMinus p q Kx rowsN
  txNPlus := cyclicTransferPlus p q Kx rowsN
  txMMinus := cyclicTransferMinus p q Kx rowsM
  txMPlus := cyclicTransferPlus p q Kx rowsM
  tyNMinus := cyclicTransferMinus p q Ky rowsN
  tyNPlus := cyclicTransferPlus p q Ky rowsN
  tyMMinus := cyclicTransferMinus p q Ky rowsM
  tyMPlus := cyclicTransferPlus p q Ky rowsM

/-- Automatic 1D norm-compatibility (`IsCompatible1D`, hence 2D `txz`, `tyz`, `tzz` compatibility)
of `periodicInterfaceTransfer p q Kx Ky rowsN rowsM` for any `q > 0` and lateral spacings `hx > 0`,
`hy > 0`. -/
theorem isCompatible1D_periodicInterfaceTransfer {p q Kx Ky : ℕ} (hq : 0 < q)
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (rowsN rowsM : Fin q → List (ℤ × ℝ)) :
    (periodicInterfaceTransfer p q Kx Ky rowsN rowsM).IsCompatible1D
      (fun _ ↦ (p : ℝ) * hx) (fun _ ↦ (p : ℝ) * hx)
      (fun _ ↦ (p : ℝ) * hy) (fun _ ↦ (p : ℝ) * hy)
      (fun _ ↦ (q : ℝ) * hx) (fun _ ↦ (q : ℝ) * hx)
      (fun _ ↦ (q : ℝ) * hy) (fun _ ↦ (q : ℝ) * hy) := by
  rw [InterfaceTransfer1DPair.isCompatible1D_iff]
  exact ⟨isCompatibleTransfer_cyclicTransfer hq hhx rowsN,
    isCompatibleTransfer_cyclicTransfer hq hhx rowsM,
    isCompatibleTransfer_cyclicTransfer hq hhy rowsN,
    isCompatibleTransfer_cyclicTransfer hq hhy rowsM⟩

/-- Periodic 2D interface transfer bundle for grid spacing ratio `1:2`. -/
noncomputable def periodicInterfaceTransfer12 (Kx Ky : ℕ) :
    InterfaceTransfer1DPair (2 * Kx) (2 * Kx) (2 * Ky) (2 * Ky)
      (1 * Kx) (1 * Kx) (1 * Ky) (1 * Ky) :=
  periodicInterfaceTransfer 1 2 Kx Ky stencil12N stencil12M

/-- Norm-compatibility of `periodicInterfaceTransfer12` for positive lateral spacings `hx, hy > 0`.
-/
theorem isCompatible1D_periodicInterfaceTransfer12 {Kx Ky : ℕ} {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) :
    (periodicInterfaceTransfer12 Kx Ky).IsCompatible1D
      (fun _ ↦ (1 : ℝ) * hx) (fun _ ↦ (1 : ℝ) * hx)
      (fun _ ↦ (1 : ℝ) * hy) (fun _ ↦ (1 : ℝ) * hy)
      (fun _ ↦ (2 : ℝ) * hx) (fun _ ↦ (2 : ℝ) * hx)
      (fun _ ↦ (2 : ℝ) * hy) (fun _ ↦ (2 : ℝ) * hy) := by
  simpa [periodicInterfaceTransfer12] using
    isCompatible1D_periodicInterfaceTransfer (p := 1) (by norm_num) hhx hhy stencil12N stencil12M

/-- Periodic 2D interface transfer bundle for grid spacing ratio `1:3`. -/
noncomputable def periodicInterfaceTransfer13 (Kx Ky : ℕ) :
    InterfaceTransfer1DPair (3 * Kx) (3 * Kx) (3 * Ky) (3 * Ky)
      (1 * Kx) (1 * Kx) (1 * Ky) (1 * Ky) :=
  periodicInterfaceTransfer 1 3 Kx Ky stencil13N stencil13M

/-- Norm-compatibility of `periodicInterfaceTransfer13` for positive lateral spacings `hx, hy > 0`.
-/
theorem isCompatible1D_periodicInterfaceTransfer13 {Kx Ky : ℕ} {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) :
    (periodicInterfaceTransfer13 Kx Ky).IsCompatible1D
      (fun _ ↦ (1 : ℝ) * hx) (fun _ ↦ (1 : ℝ) * hx)
      (fun _ ↦ (1 : ℝ) * hy) (fun _ ↦ (1 : ℝ) * hy)
      (fun _ ↦ (3 : ℝ) * hx) (fun _ ↦ (3 : ℝ) * hx)
      (fun _ ↦ (3 : ℝ) * hy) (fun _ ↦ (3 : ℝ) * hy) := by
  simpa [periodicInterfaceTransfer13] using
    isCompatible1D_periodicInterfaceTransfer (p := 1) (by norm_num) hhx hhy stencil13N stencil13M

/-- Periodic 2D interface transfer bundle for grid spacing ratio `2:3`. -/
noncomputable def periodicInterfaceTransfer23 (Kx Ky : ℕ) :
    InterfaceTransfer1DPair (3 * Kx) (3 * Kx) (3 * Ky) (3 * Ky)
      (2 * Kx) (2 * Kx) (2 * Ky) (2 * Ky) :=
  periodicInterfaceTransfer 2 3 Kx Ky stencil23N stencil23M

/-- Norm-compatibility of `periodicInterfaceTransfer23` for positive lateral spacings `hx, hy > 0`.
-/
theorem isCompatible1D_periodicInterfaceTransfer23 {Kx Ky : ℕ} {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) :
    (periodicInterfaceTransfer23 Kx Ky).IsCompatible1D
      (fun _ ↦ (2 : ℝ) * hx) (fun _ ↦ (2 : ℝ) * hx)
      (fun _ ↦ (2 : ℝ) * hy) (fun _ ↦ (2 : ℝ) * hy)
      (fun _ ↦ (3 : ℝ) * hx) (fun _ ↦ (3 : ℝ) * hx)
      (fun _ ↦ (3 : ℝ) * hy) (fun _ ↦ (3 : ℝ) * hy) := by
  simpa [periodicInterfaceTransfer23] using
    isCompatible1D_periodicInterfaceTransfer (p := 2) (by norm_num) hhx hhy stencil23N stencil23M

/-- Periodic 2D interface transfer bundle for grid spacing ratio `1:4`. -/
noncomputable def periodicInterfaceTransfer14 (Kx Ky : ℕ) :
    InterfaceTransfer1DPair (4 * Kx) (4 * Kx) (4 * Ky) (4 * Ky)
      (1 * Kx) (1 * Kx) (1 * Ky) (1 * Ky) :=
  periodicInterfaceTransfer 1 4 Kx Ky stencil14N stencil14M

/-- Norm-compatibility of `periodicInterfaceTransfer14` for positive lateral spacings `hx, hy > 0`.
-/
theorem isCompatible1D_periodicInterfaceTransfer14 {Kx Ky : ℕ} {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) :
    (periodicInterfaceTransfer14 Kx Ky).IsCompatible1D
      (fun _ ↦ (1 : ℝ) * hx) (fun _ ↦ (1 : ℝ) * hx)
      (fun _ ↦ (1 : ℝ) * hy) (fun _ ↦ (1 : ℝ) * hy)
      (fun _ ↦ (4 : ℝ) * hx) (fun _ ↦ (4 : ℝ) * hx)
      (fun _ ↦ (4 : ℝ) * hy) (fun _ ↦ (4 : ℝ) * hy) := by
  simpa [periodicInterfaceTransfer14] using
    isCompatible1D_periodicInterfaceTransfer (p := 1) (by norm_num) hhx hhy stencil14N stencil14M

/-- Periodic 2D interface transfer bundle for grid spacing ratio `3:4`. -/
noncomputable def periodicInterfaceTransfer34 (Kx Ky : ℕ) :
    InterfaceTransfer1DPair (4 * Kx) (4 * Kx) (4 * Ky) (4 * Ky)
      (3 * Kx) (3 * Kx) (3 * Ky) (3 * Ky) :=
  periodicInterfaceTransfer 3 4 Kx Ky stencil34N stencil34M

/-- Norm-compatibility of `periodicInterfaceTransfer34` for positive lateral spacings `hx, hy > 0`.
-/
theorem isCompatible1D_periodicInterfaceTransfer34 {Kx Ky : ℕ} {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) :
    (periodicInterfaceTransfer34 Kx Ky).IsCompatible1D
      (fun _ ↦ (3 : ℝ) * hx) (fun _ ↦ (3 : ℝ) * hx)
      (fun _ ↦ (3 : ℝ) * hy) (fun _ ↦ (3 : ℝ) * hy)
      (fun _ ↦ (4 : ℝ) * hx) (fun _ ↦ (4 : ℝ) * hx)
      (fun _ ↦ (4 : ℝ) * hy) (fun _ ↦ (4 : ℝ) * hy) := by
  simpa [periodicInterfaceTransfer34] using
    isCompatible1D_periodicInterfaceTransfer (p := 3) (by norm_num) hhx hhy stencil34N stencil34M

/-- Periodic 2D interface transfer bundle for the alternative `2:3` stencil pair. -/
noncomputable def periodicInterfaceTransfer23Alt (Kx Ky : ℕ) :
    InterfaceTransfer1DPair (3 * Kx) (3 * Kx) (3 * Ky) (3 * Ky)
      (2 * Kx) (2 * Kx) (2 * Ky) (2 * Ky) :=
  periodicInterfaceTransfer 2 3 Kx Ky stencil23AltN stencil23AltM

/-- Norm-compatibility of `periodicInterfaceTransfer23Alt` for positive lateral spacings
`hx, hy > 0`. -/
theorem isCompatible1D_periodicInterfaceTransfer23Alt {Kx Ky : ℕ} {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) :
    (periodicInterfaceTransfer23Alt Kx Ky).IsCompatible1D
      (fun _ ↦ (2 : ℝ) * hx) (fun _ ↦ (2 : ℝ) * hx)
      (fun _ ↦ (2 : ℝ) * hy) (fun _ ↦ (2 : ℝ) * hy)
      (fun _ ↦ (3 : ℝ) * hx) (fun _ ↦ (3 : ℝ) * hx)
      (fun _ ↦ (3 : ℝ) * hy) (fun _ ↦ (3 : ℝ) * hy) := by
  simpa [periodicInterfaceTransfer23Alt] using
    isCompatible1D_periodicInterfaceTransfer (p := 2) (by norm_num) hhx hhy
      stencil23AltN stencil23AltM

private lemma emod_ne_zero_of_abs_lt {N : ℤ} {a : ℤ} (ha_lo : -N < a) (ha_hi : a < N)
    (hne : a ≠ 0) : a % N ≠ 0 := by
  intro hmod
  obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hmod
  have ht0 : t = 0 := by
    by_cases hpos : 0 < t
    · nlinarith
    · by_cases hneg : t < 0
      · nlinarith
      · omega
  rw [ht0, mul_zero] at ht
  exact hne ht

private lemma cyclicTransferMinus_zero_zero {p q' K : ℕ} (hp : 0 < p) (hK : 0 < K)
    (rows : Fin (q' + 1) → List (ℤ × ℝ))
    (hbnd : ∀ jw ∈ rows 0, -((p * K : ℕ) : ℤ) < jw.1 ∧ jw.1 < ((p * K : ℕ) : ℤ)) :
    cyclicTransferMinus p (q' + 1) K rows
      ⟨0, Nat.mul_pos (Nat.succ_pos q') hK⟩ ⟨0, Nat.mul_pos hp hK⟩ =
      ((rows 0).map fun jw ↦ if jw.1 = 0 then jw.2 else 0).sum := by
  rw [cyclicTransferMinus_apply]
  have hfin : (⟨0 % (q' + 1),
      Nat.mod_lt 0 (Nat.pos_of_mul_pos_right (Nat.mul_pos (Nat.succ_pos q') hK))⟩ : Fin (q' + 1)) =
      0 := by ext; simp
  simp only [Nat.zero_div, CharP.cast_eq_zero, zero_mul, zero_add, hfin]
  congr 1; apply List.map_congr_left; intro jw hjw
  by_cases hjw0 : jw.1 = 0
  · simp [hjw0]
  · have hmod := emod_ne_zero_of_abs_lt (hbnd jw hjw).1 (hbnd jw hjw).2 hjw0
    rw [ite_eq_right (fun h ↦ absurd h hmod), ite_eq_right (fun h ↦ absurd h hjw0)]

/-- Distinctness of the primal `2:3` periodic transfer matrices `stencil23N` and `stencil23AltN`
for every cycle count `K ≥ 3` (entry `(0, 0)` equals `1` vs `15 / 16`). -/
theorem cyclicTransferMinus_stencil23N_ne_alt {K : ℕ} (hK : 3 ≤ K) :
    cyclicTransferMinus 2 3 K stencil23N ≠ cyclicTransferMinus 2 3 K stencil23AltN := by
  intro heq
  have hKpos : 0 < K := by omega
  have hval := congr_fun (congr_fun heq ⟨0, by omega⟩) ⟨0, by omega⟩
  have h1 : cyclicTransferMinus 2 3 K stencil23N ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    rw [cyclicTransferMinus_zero_zero (p := 2) (q' := 2) (by norm_num) hKpos stencil23N]
    · norm_num [stencil23N]
    · intro jw hjw
      have hjw' : jw = (0, 1) := by simpa [stencil23N] using hjw
      rw [hjw']; dsimp; omega
  have h2 : cyclicTransferMinus 2 3 K stencil23AltN ⟨0, by omega⟩ ⟨0, by omega⟩ = 15 / 16 := by
    rw [cyclicTransferMinus_zero_zero (p := 2) (q' := 2) (by norm_num) hKpos stencil23AltN]
    · norm_num [stencil23AltN]
    · intro jw hjw
      have hjw' : jw = (-2, -1 / 96) ∨ jw = (-1, 1 / 24) ∨ jw = (0, 15 / 16) ∨
          jw = (1, 1 / 24) ∨ jw = (2, -1 / 96) := by simpa [stencil23AltN] using hjw
      rcases hjw' with rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)
  rw [h1, h2] at hval
  norm_num at hval

/-- Distinctness of the dual `2:3` periodic transfer matrices `stencil23M` and `stencil23AltM`
for every cycle count `K ≥ 3` (entry `(0, 0)` equals `1153 / 1152` vs `527 / 576`). -/
theorem cyclicTransferMinus_stencil23M_ne_alt {K : ℕ} (hK : 3 ≤ K) :
    cyclicTransferMinus 2 3 K stencil23M ≠ cyclicTransferMinus 2 3 K stencil23AltM := by
  intro heq
  have hKpos : 0 < K := by omega
  have hval := congr_fun (congr_fun heq ⟨0, by omega⟩) ⟨0, by omega⟩
  have h1 : cyclicTransferMinus 2 3 K stencil23M ⟨0, by omega⟩ ⟨0, by omega⟩ = 1153 / 1152 := by
    rw [cyclicTransferMinus_zero_zero (p := 2) (q' := 2) (by norm_num) hKpos stencil23M]
    · norm_num [stencil23M]
    · intro jw hjw
      have hjw' : jw = (-1, 101 / 1152) ∨ jw = (0, 1153 / 1152) ∨ jw = (1, -113 / 1152) ∨
          jw = (2, 11 / 1152) := by simpa [stencil23M] using hjw
      rcases hjw' with rfl | rfl | rfl | rfl <;> (dsimp; omega)
  have h2 : cyclicTransferMinus 2 3 K stencil23AltM ⟨0, by omega⟩ ⟨0, by omega⟩ = 527 / 576 := by
    rw [cyclicTransferMinus_zero_zero (p := 2) (q' := 2) (by norm_num) hKpos stencil23AltM]
    · norm_num [stencil23AltM]
    · intro jw hjw
      have hjw' : jw = (-2, -11 / 576) ∨ jw = (-1, 89 / 576) ∨ jw = (0, 527 / 576) ∨
          jw = (1, -29 / 576) := by simpa [stencil23AltM] using hjw
      rcases hjw' with rfl | rfl | rfl | rfl <;> (dsimp; omega)
  rw [h1, h2] at hval
  norm_num at hval

/-- Non-uniqueness of third-order norm-compatible staggered interpolation operators at grid spacing
ratio `2:3`: both `(stencil23N, stencil23M)` and `(stencil23AltN, stencil23AltM)` satisfy
norm-compatibility and bidirectional degree-`≤ 2` polynomial exactness, yet yield distinct transfer
matrices for every periodic cycle count `K ≥ 3`. -/
theorem stencil23_nonunique {K : ℕ} (hK : 3 ≤ K) {h : ℝ} (hh : 0 < h) :
    let wPlus : Fin (3 * K) → ℝ := fun _ ↦ (2 : ℝ) * h
    let wMinus : Fin (2 * K) → ℝ := fun _ ↦ (3 : ℝ) * h
    IsCompatibleTransfer wPlus wMinus
      (cyclicTransferMinus 2 3 K stencil23N) (cyclicTransferPlus 2 3 K stencil23N) ∧
    IsCompatibleTransfer wPlus wMinus
      (cyclicTransferMinus 2 3 K stencil23M) (cyclicTransferPlus 2 3 K stencil23M) ∧
    IsCompatibleTransfer wPlus wMinus
      (cyclicTransferMinus 2 3 K stencil23AltN) (cyclicTransferPlus 2 3 K stencil23AltN) ∧
    IsCompatibleTransfer wPlus wMinus
      (cyclicTransferMinus 2 3 K stencil23AltM) (cyclicTransferPlus 2 3 K stencil23AltM) ∧
    IsBidirectionalQuadExact 2 3 0 0 stencil23N ∧
    IsBidirectionalQuadExact 2 3 (1 / 2) (1 / 2) stencil23M ∧
    IsBidirectionalQuadExact 2 3 0 0 stencil23AltN ∧
    IsBidirectionalQuadExact 2 3 (1 / 2) (1 / 2) stencil23AltM ∧
    cyclicTransferMinus 2 3 K stencil23N ≠ cyclicTransferMinus 2 3 K stencil23AltN ∧
    cyclicTransferMinus 2 3 K stencil23M ≠ cyclicTransferMinus 2 3 K stencil23AltM :=
  ⟨isCompatibleTransfer_cyclicTransfer (by norm_num) hh stencil23N,
    isCompatibleTransfer_cyclicTransfer (by norm_num) hh stencil23M,
    isCompatibleTransfer_cyclicTransfer (by norm_num) hh stencil23AltN,
    isCompatibleTransfer_cyclicTransfer (by norm_num) hh stencil23AltM,
    isBidirectionalQuadExact_stencil23N,
    isBidirectionalQuadExact_stencil23M,
    isBidirectionalQuadExact_stencil23AltN,
    isBidirectionalQuadExact_stencil23AltM,
    cyclicTransferMinus_stencil23N_ne_alt hK,
    cyclicTransferMinus_stencil23M_ne_alt hK⟩

end Papers.arxiv_2012_13863
