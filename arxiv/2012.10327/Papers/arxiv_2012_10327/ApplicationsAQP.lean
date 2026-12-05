module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ruey-Lin Sheu, Yong Xia,
   "Solving a new type of quadratic optimization problem having a joint numerical range
   constraint", arXiv:2012.10327, https://arxiv.org/abs/2012.10327. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10327.ApplicationsQSIC
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Applications: Minimum Absolute Value of a Quadratic Function `(AQP)`

This module formalizes Section 4.2 (Problem `(AQP)`) of Huu-Quang Nguyen, Ruey-Lin Sheu, and
Yong Xia, *Solving a new type of quadratic optimization problem having a joint numerical range
constraint* (`arXiv:2012.10327`), under standard Lean axioms.

Throughout this formalization, `Matrix.inhomogQuad P p p₀ x = x ⬝ᵥ P *ᵥ x + 2 * (p ⬝ᵥ x) + p₀`
(so `p` and `q` represent half the paper's linear vectors; accordingly the KKT stationarity
equation `\eqref{35poiu}` reads `λ₁ (P x + p) + λ₂ (q - t* p) = 0` after dividing the Fréchet
derivative by `2`). Notice that `aqpElimProgram` models `\eqref{ap:10000}` directly with objective
`z₁²` (`w (Sum.inr ()) ^ 2`), whose derivative `-2 z₁` matches `\eqref{35poiu}` identically:

1. **Case 1 (`LinearIndependent ℝ ![P, Q]` / Convex Joint Range)**:
   - `aqp_case1_zero_soundness` and `aqp_case1_zero_qp1eqc_soundness`: when `γ* = v(AQP) = 0`
     and `x*` satisfies `f(x*) = 0` and `g(x*) ≤ 0` (or solves `(QP1EQC)` when `0` is attained),
     `x*` is a global minimizer of `(AQP)`.
   - `aqp_case1_zero_counterexample`: 2-variable counterexample showing that when `v(AQP) = 0`
     is unattained, the `(QP1EQC)` minimizer `(0, 0)` can be infeasible (`g(0, 0) = 1`) for
     `(AQP)` even when `{P, Q}` is linearly independent.
   - `aqp_case1_pos_trichotomy`: when `0 < γ*` and `Convex ℝ (jointRange P p p₀ Q q q₀)`, either
     `√γ* ≤ f(x)` on `{x | g(x) ≤ 0}` (minimizing `f` solves `(AQP)`) or `f(x) ≤ -√γ*` on
     `{x | g(x) ≤ 0}` (minimizing `-f` solves `(AQP)`).
2. **Case 2 (`Q = tStar • P`) Elimination and `NonlinearProgram` KKT System (`\eqref{35poiu}`)**:
   - `aqp_case2_elim_equiv`: equivalence between `\eqref{ap:100}` and `\eqref{ap:10000}`.
   - `aqpElimProgram`, `AQPKKTSystem`, `aqpElimProgram_isKKTPoint_iff`, and
     `aqpElimProgram_kkt_of_isLocalMinOn_hasLICQ`: smooth `NonlinearProgram` formulation on
     `EuclideanSpace ℝ (Fin n ⊕ Unit)` and KKT necessity under `HasLICQ`.
3. **Three-Branch KKT Classification, Sign-Erratum Witness, and Example `\label{khkh000000110}`**:
   - `aqp_case2_kkt_branches` and `aqp_case2_branch2_globalMin`: 3-branch classification of
     `\eqref{35poiu}` into Branch (i) (`0 < λ₂`), Branch (ii) (`λ₁ = λ₂ = 0`, `\eqref{37hgfd}`
     with repaired `+` sign), and Branch (iii) (`λ₁ ≠ 0, λ₂ = 0`, `\eqref{39hgfd}`).
   - `aqp_case2_sign_erratum_counterexample`: witness showing the printed `-` sign in
     `\eqref{37hgfd}` / `\eqref{dfgh.0}` (`main.tex:1428, 1438`) produces infeasible points.
   - `aqp_example_khkh000000110`: complete verification of Example `\label{khkh000000110}`
     (`main.tex:1468-1520`).

## Formalization Notes

- In Section 4.2, Case 1 (`main.tex:1344-1345`), `(QP1EQC)` minimizers solve `(AQP)` when
  `γ* = 0` only if `g(x*) ≤ 0` (`0` is attained); `aqp_case1_zero_counterexample` refutes the
  unqualified claim and `aqp_case1_zero_soundness` supplies the repaired statement.
- In Section 4.2, Case 2 (`main.tex:1428, 1438`, `\eqref{37hgfd}` and `\eqref{dfgh.0}`), the
  eliminated linear constraint at `z₁ = 0` has `+` (`2 * ((q - t* p) ⬝ᵥ x) + (q₀ - t* p₀) ≤ 0`)
  rather than the printed `-`; `aqp_case2_sign_erratum_counterexample` exhibits an infeasible
  minimizer for the printed sign.
-/

@[expose] public section

open Set Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2012_10327

/-! ### Section 4.2, Case 1: Linearly Independent Quadratic Forms -/

section AQPCase1

/-- **Section 4.2, Case 1 (`γ* = 0`) soundness**: when `γ* = v(AQP) = 0` and `x*` satisfies
`f(x*) = 0` and `g(x*) ≤ 0`, `x*` is a global minimizer of `(AQP)`. -/
theorem aqp_case1_zero_soundness {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    (hγ : po4OptEReal P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0] = 0)
    {xStar : n → ℝ} (hxEq : Matrix.inhomogQuad P p p₀ xStar = 0)
    (hxLe : Matrix.inhomogQuad Q q q₀ xStar ≤ 0) :
    IsMinOn (fun x ↦ |Matrix.inhomogQuad P p p₀ x|)
      {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} xStar := by
  obtain ⟨hAbs, hSq⟩ := aqp_optEReal_abs_and_sq_of_nonempty P p p₀ Q q q₀ ⟨xStar, hxLe⟩
  have hv0 : sInf ((fun x ↦ |Matrix.inhomogQuad P p p₀ x|) ''
      {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0}) = 0 :=
    sq_eq_zero_iff.mp (EReal.coe_eq_zero.mp (by rw [← hSq, hγ]))
  intro x hx; dsimp only
  rw [hxEq, abs_zero]
  have hle : (⨅ y ∈ {y : n → ℝ | Matrix.inhomogQuad Q q q₀ y ≤ 0},
      ((|Matrix.inhomogQuad P p p₀ y| : ℝ) : EReal)) ≤
      ((|Matrix.inhomogQuad P p p₀ x| : ℝ) : EReal) := iInf₂_le x hx
  rw [hAbs, hv0, EReal.coe_zero] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- **Section 4.2, Case 1 (`γ* = 0`) `(QP1EQC)` soundness under attainment**: if `(AQP)` attains
`0` at some point `x₀`, then any `(QP1EQC)` minimizer `x*` of `g` on `{x | f(x) = 0}` satisfies
`g(x*) ≤ 0`, `γ* = 0`, and solves `(AQP)`. -/
theorem aqp_case1_zero_qp1eqc_soundness {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    (hAttained : ∃ x₀ : n → ℝ,
      Matrix.inhomogQuad P p p₀ x₀ = 0 ∧ Matrix.inhomogQuad Q q q₀ x₀ ≤ 0)
    {xStar : n → ℝ} (hxEq : Matrix.inhomogQuad P p p₀ xStar = 0)
    (hMin : IsMinOn (Matrix.inhomogQuad Q q q₀)
      {x : n → ℝ | Matrix.inhomogQuad P p p₀ x = 0} xStar) :
    Matrix.inhomogQuad Q q q₀ xStar ≤ 0 ∧
      po4OptEReal P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0] = 0 ∧
      IsMinOn (fun x ↦ |Matrix.inhomogQuad P p p₀ x|)
        {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} xStar := by
  obtain ⟨x₀, hx₀Eq, hx₀Le⟩ := hAttained
  have hxLe : Matrix.inhomogQuad Q q q₀ xStar ≤ 0 := (hMin hx₀Eq).trans hx₀Le
  have hγ : po4OptEReal P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0] = 0 := by
    rw [aqp_sq_optEReal_eq]
    refine le_antisymm ?_ (le_iInf fun _ ↦ le_iInf fun _ ↦ EReal.coe_le_coe_iff.mpr (sq_nonneg _))
    have hle : (⨅ y ∈ {y : n → ℝ | Matrix.inhomogQuad Q q q₀ y ≤ 0},
        ((Matrix.inhomogQuad P p p₀ y ^ 2 : ℝ) : EReal)) ≤
        ((Matrix.inhomogQuad P p p₀ xStar ^ 2 : ℝ) : EReal) := iInf₂_le xStar hxLe
    rwa [hxEq, sq_eq_zero_iff.mpr rfl, EReal.coe_zero] at hle
  exact ⟨hxLe, hγ, aqp_case1_zero_soundness hγ hxEq hxLe⟩

/-- **Section 4.2, Case 1 (`γ* = 0`) unattained counterexample**: for `f(x) = x₀²` and
`g(x) = -x₀ x₁ + 1`, `{P, Q}` is linearly independent and `v(AQP) = 0`, and `(0, 0)` solves
`(QP1EQC)` `inf { g(x) | f(x) = 0 }`, yet `0` is unattained on `(AQP)` and `g(0, 0) = 1 > 0`. -/
theorem aqp_case1_zero_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let p : Fin 2 → ℝ := 0
    let p₀ : ℝ := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1 / 2; -1 / 2, 0]
    let q : Fin 2 → ℝ := 0
    let q₀ : ℝ := 1
    P.IsSymm ∧ Q.IsSymm ∧ LinearIndependent ℝ ![P, Q] ∧
      po4OptEReal P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0] = 0 ∧
      ((0 : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | Matrix.inhomogQuad P p p₀ x = 0} ∧
        IsMinOn (Matrix.inhomogQuad Q q q₀)
          {x : Fin 2 → ℝ | Matrix.inhomogQuad P p p₀ x = 0} 0) ∧
      (¬ ∃ x : Fin 2 → ℝ,
        Matrix.inhomogQuad Q q q₀ x ≤ 0 ∧ |Matrix.inhomogQuad P p p₀ x| = 0) ∧
      ¬ (Matrix.inhomogQuad Q q q₀ 0 ≤ 0) := by
  intro P p p₀ Q q q₀
  have hIndep : LinearIndependent ℝ ![P, Q] := by
    rw [Fintype.linearIndependent_iff]; intro coeff hsum i
    have h00 : (∑ j : Fin 2, coeff j • ![P, Q] j) 0 0 = 0 := by rw [hsum]; rfl
    have h01 : (∑ j : Fin 2, coeff j • ![P, Q] j) 0 1 = 0 := by rw [hsum]; rfl
    simp [Fin.sum_univ_two, P, Q] at h00 h01
    fin_cases i <;> simp [h00, h01]
  have hf : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad P p p₀ x = x 0 ^ 2 := fun x ↦ by
    rw [Matrix.inhomogQuad_apply]
    simp [P, p, p₀, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
  have hg : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad Q q q₀ x = -x 0 * x 1 + 1 := fun x ↦ by
    rw [Matrix.inhomogQuad_apply]; simp [Q, q, q₀, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hOpt : po4OptEReal P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0] = 0 := by
    rw [aqp_sq_optEReal_eq]
    refine le_antisymm ?_ (le_iInf fun _ ↦ le_iInf fun _ ↦ EReal.coe_le_coe_iff.mpr (sq_nonneg _))
    by_contra! hpos
    obtain ⟨r, hr_pos, hr_lt⟩ := EReal.exists_between_coe_real hpos
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (EReal.coe_pos.mp hr_pos)
    let t : ℝ := 1 / ((m : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have ht_le1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hxFeas : Matrix.inhomogQuad Q q q₀ ![t, (m : ℝ) + 1] ≤ 0 := by
      rw [hg]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hmul : t * ((m : ℝ) + 1) = 1 := by dsimp [t]; field_simp
      linarith
    have hxObj : Matrix.inhomogQuad P p p₀ ![t, (m : ℝ) + 1] ^ 2 < r := by
      rw [hf]; simp only [Matrix.cons_val_zero]
      have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht_pos.le ht_le1
      have ht4 : t ^ 4 ≤ t := by nlinarith
      linarith
    have hle : (⨅ y ∈ {y : Fin 2 → ℝ | Matrix.inhomogQuad Q q q₀ y ≤ 0},
        ((Matrix.inhomogQuad P p p₀ y ^ 2 : ℝ) : EReal)) ≤
        ((Matrix.inhomogQuad P p p₀ ![t, (m : ℝ) + 1] ^ 2 : ℝ) : EReal) :=
      iInf₂_le (![t, (m : ℝ) + 1] : Fin 2 → ℝ) hxFeas
    exact absurd (hle.trans (EReal.coe_le_coe_iff.mpr hxObj.le)) hr_lt.not_ge
  refine ⟨Matrix.isSymm_diagonal _, by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    hIndep, hOpt, ⟨by change Matrix.inhomogQuad P p p₀ 0 = 0; rw [hf]; simp, fun x hx ↦ ?_⟩,
    ?_, ?_⟩
  · change Matrix.inhomogQuad P p p₀ x = 0 at hx
    change Matrix.inhomogQuad Q q q₀ 0 ≤ Matrix.inhomogQuad Q q q₀ x
    rw [hf, sq_eq_zero_iff] at hx; rw [hg, hg, hx]; simp
  · rintro ⟨x, hgx, hfx⟩
    rw [hf, abs_eq_zero, sq_eq_zero_iff] at hfx; rw [hg, hfx] at hgx; linarith
  · rw [hg]; norm_num

/-- **Section 4.2, Case 1 (`γ* > 0`) trichotomy**: when `0 < γ*` and `jointRange P p p₀ Q q q₀`
is convex, the feasible image `C ∩ {z | z₂ ≤ 0}` lies entirely in `{z | √γ* ≤ z₁}` (where
minimizing `f` solves `(AQP)`) or entirely in `{z | z₁ ≤ -√γ*}` (where minimizing `-f` solves
`(AQP)`). -/
theorem aqp_case1_pos_trichotomy {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    (hC : Convex ℝ (jointRange P p p₀ Q q q₀))
    {γStar : ℝ} (hγPos : 0 < γStar)
    (hγEq : po4OptEReal P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0] = (γStar : EReal)) :
    ((∀ x : n → ℝ, Matrix.inhomogQuad Q q q₀ x ≤ 0 →
        Real.sqrt γStar ≤ Matrix.inhomogQuad P p p₀ x) ∧
      (∀ x₀ : n → ℝ, Matrix.inhomogQuad Q q q₀ x₀ ≤ 0 →
        (IsMinOn (Matrix.inhomogQuad P p p₀)
          {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} x₀ ↔
        IsMinOn (fun x ↦ |Matrix.inhomogQuad P p p₀ x|)
          {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} x₀)) ∧
      po4OptEReal P p p₀ Q q q₀ 0 0 0 1 0 ![0] ![1] ![0] = (Real.sqrt γStar : EReal)) ∨
    ((∀ x : n → ℝ, Matrix.inhomogQuad Q q q₀ x ≤ 0 →
        Matrix.inhomogQuad P p p₀ x ≤ -Real.sqrt γStar) ∧
      (∀ x₀ : n → ℝ, Matrix.inhomogQuad Q q q₀ x₀ ≤ 0 →
        (IsMinOn (fun x ↦ -Matrix.inhomogQuad P p p₀ x)
          {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} x₀ ↔
        IsMinOn (fun x ↦ |Matrix.inhomogQuad P p p₀ x|)
          {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} x₀)) ∧
      po4OptEReal (-P) (-p) (-p₀) Q q q₀ 0 0 0 1 0 ![0] ![1] ![0] =
        (Real.sqrt γStar : EReal)) := by
  have hS : {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0}.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hEmpty
    have hTop : po4OptEReal P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0] = ⊤ := by
      rw [aqp_sq_optEReal_eq]
      exact iInf_eq_top.mpr fun x ↦ iInf_eq_top.mpr fun hx ↦ False.elim (hEmpty x hx)
    exact EReal.top_ne_coe γStar (hTop ▸ hγEq)
  have hxMem : ∀ x, Matrix.inhomogQuad Q q q₀ x ≤ 0 →
      (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x) ∈
        po4FeasibleSet P p p₀ Q q q₀ ![0] ![1] ![0] := fun x hx ↦
    mem_po4FeasibleSet_iff.mpr ⟨mem_jointRange_iff.mpr ⟨x, rfl, rfl⟩,
      fun i ↦ by fin_cases i; simpa using hx⟩
  have hSq_ge : ∀ z ∈ po4FeasibleSet P p p₀ Q q q₀ ![0] ![1] ![0], γStar ≤ z.1 ^ 2 := by
    intro z hz
    obtain ⟨hzR, hzLin⟩ := mem_po4FeasibleSet_iff.mp hz
    obtain ⟨x, hx1, _⟩ := mem_jointRange_iff.mp hzR
    have hxS : Matrix.inhomogQuad Q q q₀ x ≤ 0 := by have h0 := hzLin 0; simp at h0; linarith
    have hle : (⨅ y ∈ {y : n → ℝ | Matrix.inhomogQuad Q q q₀ y ≤ 0},
        ((Matrix.inhomogQuad P p p₀ y ^ 2 : ℝ) : EReal)) ≤
        ((Matrix.inhomogQuad P p p₀ x ^ 2 : ℝ) : EReal) := iInf₂_le x hxS
    rw [← aqp_sq_optEReal_eq, hγEq, EReal.coe_le_coe_iff] at hle
    rwa [← hx1]
  have hDich : ∀ z ∈ po4FeasibleSet P p p₀ Q q q₀ ![0] ![1] ![0],
      z.1 ≤ -Real.sqrt γStar ∨ Real.sqrt γStar ≤ z.1 := by
    intro z hz
    have hrt := Real.sqrt_le_sqrt ((Real.sq_sqrt hγPos.le).symm ▸ hSq_ge z hz)
    rw [Real.sqrt_sq (Real.sqrt_nonneg γStar), Real.sqrt_sq_eq_abs] at hrt
    exact le_abs'.mp hrt
  have hSqrt_pos : 0 < Real.sqrt γStar := Real.sqrt_pos.mpr hγPos
  have hZ_trich :
      (∀ z ∈ po4FeasibleSet P p p₀ Q q q₀ ![0] ![1] ![0], Real.sqrt γStar ≤ z.1) ∨
      (∀ z ∈ po4FeasibleSet P p p₀ Q q q₀ ![0] ![1] ![0], z.1 ≤ -Real.sqrt γStar) := by
    by_contra! hBoth
    obtain ⟨⟨z₁, hz₁, hz₁_lt⟩, ⟨z₂, hz₂, hz₂_gt⟩⟩ := hBoth
    have hz₁_le := (hDich z₁ hz₁).resolve_right (not_le.mpr hz₁_lt)
    have hz₂_ge := (hDich z₂ hz₂).resolve_left (not_le.mpr hz₂_gt)
    let t : ℝ := (-z₁.1) / (z₂.1 - z₁.1)
    have hden_pos : 0 < z₂.1 - z₁.1 := by linarith
    have hzMid := (convex_po4FeasibleSet ![0] ![1] ![0] hC) hz₁ hz₂
      (sub_nonneg.mpr ((div_lt_one hden_pos).mpr (by linarith)).le)
      (div_pos (by linarith) hden_pos).le (sub_add_cancel 1 t)
    have hzMid_fst : ((1 - t) • z₁ + t • z₂).1 = 0 := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination div_mul_cancel₀ (-z₁.1) hden_pos.ne'
    have hge := hSq_ge _ hzMid
    rw [hzMid_fst] at hge; linarith
  obtain ⟨hAbs, hSq⟩ := aqp_optEReal_abs_and_sq_of_nonempty P p p₀ Q q q₀ hS
  let vAbs : ℝ := sInf ((fun x ↦ |Matrix.inhomogQuad P p p₀ x|) ''
    {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0})
  have hvAbs_eq : vAbs = Real.sqrt γStar := by
    have hcoe : ((vAbs ^ 2 : ℝ) : EReal) = (γStar : EReal) := by rw [← hSq, hγEq]
    rw [← EReal.coe_eq_coe_iff.mp hcoe,
      Real.sqrt_sq (le_csInf (hS.image _) (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _))]
  rcases hZ_trich with hPos | hNeg
  · refine Or.inl ⟨fun x hx ↦ hPos _ (hxMem x hx),
        fun x₀ hx₀ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩, ?_⟩
    · change |Matrix.inhomogQuad P p p₀ x₀| ≤ |Matrix.inhomogQuad P p p₀ x|
      have hx₀Pos : 0 < Matrix.inhomogQuad P p p₀ x₀ := hSqrt_pos.trans_le (hPos _ (hxMem x₀ hx₀))
      have hxPos : 0 < Matrix.inhomogQuad P p p₀ x := hSqrt_pos.trans_le (hPos _ (hxMem x hx))
      have hle₀ : Matrix.inhomogQuad P p p₀ x₀ ≤ Matrix.inhomogQuad P p p₀ x := h hx
      rwa [abs_of_pos hx₀Pos, abs_of_pos hxPos]
    · change Matrix.inhomogQuad P p p₀ x₀ ≤ Matrix.inhomogQuad P p p₀ x
      have hx₀Pos : 0 < Matrix.inhomogQuad P p p₀ x₀ := hSqrt_pos.trans_le (hPos _ (hxMem x₀ hx₀))
      have hxPos : 0 < Matrix.inhomogQuad P p p₀ x := hSqrt_pos.trans_le (hPos _ (hxMem x hx))
      have hle : |Matrix.inhomogQuad P p p₀ x₀| ≤ |Matrix.inhomogQuad P p p₀ x| := h hx
      rwa [abs_of_pos hx₀Pos, abs_of_pos hxPos] at hle
    · rw [qp1qc_optEReal_eq]
      have hcongr : (⨅ x ∈ {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0},
            (Matrix.inhomogQuad P p p₀ x : EReal)) =
          ⨅ x ∈ {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0},
            ((|Matrix.inhomogQuad P p p₀ x| : ℝ) : EReal) :=
        iInf_congr fun x ↦ iInf_congr fun hx ↦ by
          rw [abs_of_pos (hSqrt_pos.trans_le (hPos _ (hxMem x hx)))]
      rw [hcongr, hAbs]; exact congrArg Real.toEReal hvAbs_eq
  · refine Or.inr ⟨fun x hx ↦ hNeg _ (hxMem x hx),
        fun x₀ hx₀ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩, ?_⟩
    · change |Matrix.inhomogQuad P p p₀ x₀| ≤ |Matrix.inhomogQuad P p p₀ x|
      have hx₀Neg : Matrix.inhomogQuad P p p₀ x₀ < 0 := by
        linarith [hNeg _ (hxMem x₀ hx₀)]
      have hxNeg : Matrix.inhomogQuad P p p₀ x < 0 := by
        linarith [hNeg _ (hxMem x hx)]
      have hle₀ : -Matrix.inhomogQuad P p p₀ x₀ ≤ -Matrix.inhomogQuad P p p₀ x := h hx
      rwa [abs_of_neg hx₀Neg, abs_of_neg hxNeg]
    · change -Matrix.inhomogQuad P p p₀ x₀ ≤ -Matrix.inhomogQuad P p p₀ x
      have hx₀Neg : Matrix.inhomogQuad P p p₀ x₀ < 0 := by
        linarith [hNeg _ (hxMem x₀ hx₀)]
      have hxNeg : Matrix.inhomogQuad P p p₀ x < 0 := by
        linarith [hNeg _ (hxMem x hx)]
      have hle : |Matrix.inhomogQuad P p p₀ x₀| ≤ |Matrix.inhomogQuad P p p₀ x| := h hx
      rwa [abs_of_neg hx₀Neg, abs_of_neg hxNeg] at hle
    · rw [qp1qc_optEReal_eq]
      have hcongr : (⨅ x ∈ {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0},
            (Matrix.inhomogQuad (-P) (-p) (-p₀) x : EReal)) =
          ⨅ x ∈ {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0},
            ((|Matrix.inhomogQuad P p p₀ x| : ℝ) : EReal) :=
        iInf_congr fun x ↦ iInf_congr fun hx ↦ by
          have hxLe : Matrix.inhomogQuad P p p₀ x ≤ -Real.sqrt γStar := hNeg _ (hxMem x hx)
          rw [Matrix.inhomogQuad_neg, abs_of_neg (by linarith)]
      rw [hcongr, hAbs]; exact congrArg Real.toEReal hvAbs_eq

end AQPCase1

/-! ### Section 4.2, Case 2: Linear Elimination and `NonlinearProgram` KKT System -/

section AQPCase2

/-- **Section 4.2, Case 2 (`Q = tStar • P`) constraint elimination (`\eqref{ap:10000}`)**:
when `f(x) - z₁ = 0`, `g(x) ≤ 0` is equivalent to
`2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) + tStar * z₁ ≤ 0`. -/
theorem aqp_case2_elim_equiv {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p q : n → ℝ) (p₀ q₀ tStar : ℝ) (x : n → ℝ) (z₁ : ℝ) :
    (Matrix.inhomogQuad P p p₀ x - z₁ = 0 ∧
        Matrix.inhomogQuad (tStar • P) q q₀ x ≤ 0) ↔
      (Matrix.inhomogQuad P p p₀ x - z₁ = 0 ∧
        2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) + tStar * z₁ ≤ 0) := by
  refine and_congr_right fun hz ↦ ?_
  have hz_eq : z₁ = Matrix.inhomogQuad P p p₀ x := (sub_eq_zero.mp hz).symm
  have hid : 2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) +
      tStar * Matrix.inhomogQuad P p p₀ x = Matrix.inhomogQuad (tStar • P) q q₀ x := by
    simp only [Matrix.inhomogQuad_apply, smul_mulVec, dotProduct_smul, sub_dotProduct,
      smul_dotProduct, smul_eq_mul]; ring
  rw [hz_eq, hid]

/-- Smooth nonlinear program modeling `\eqref{ap:10000}` on `EuclideanSpace ℝ (Fin n ⊕ Unit)`. -/
noncomputable def aqpElimProgram {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n → ℝ) (p₀ q₀ tStar : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n ⊕ Unit)) Unit Unit where
  obj w := w (Sum.inr ()) ^ 2
  eqCon _ w := Matrix.inhomogQuad P p p₀ (w ∘ Sum.inl) - w (Sum.inr ())
  ineqCon _ w := -(2 * ((q - tStar • p) ⬝ᵥ (w ∘ Sum.inl)) +
    (q₀ - tStar * p₀) + tStar * w (Sum.inr ()))

/-- Definitional expansion of `aqpElimProgram`. -/
lemma aqpElimProgram_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n → ℝ) (p₀ q₀ tStar : ℝ) :
    aqpElimProgram P p q p₀ q₀ tStar =
      { obj := fun w ↦ w (Sum.inr ()) ^ 2
        eqCon := fun _ w ↦ Matrix.inhomogQuad P p p₀ (w ∘ Sum.inl) - w (Sum.inr ())
        ineqCon := fun _ w ↦ -(2 * ((q - tStar • p) ⬝ᵥ (w ∘ Sum.inl)) +
          (q₀ - tStar * p₀) + tStar * w (Sum.inr ())) } := rfl

/-- Objective evaluation for `aqpElimProgram`. -/
@[simp, grind =]
lemma aqpElimProgram_obj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n → ℝ) (p₀ q₀ tStar : ℝ) (w : EuclideanSpace ℝ (Fin n ⊕ Unit)) :
    (aqpElimProgram P p q p₀ q₀ tStar).obj w = w (Sum.inr ()) ^ 2 := rfl

/-- Equality constraint evaluation for `aqpElimProgram`. -/
@[simp, grind =]
lemma aqpElimProgram_eqCon {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n → ℝ) (p₀ q₀ tStar : ℝ) (i : Unit) (w : EuclideanSpace ℝ (Fin n ⊕ Unit)) :
    (aqpElimProgram P p q p₀ q₀ tStar).eqCon i w =
      Matrix.inhomogQuad P p p₀ (w ∘ Sum.inl) - w (Sum.inr ()) := rfl

/-- Inequality constraint evaluation for `aqpElimProgram`. -/
@[simp, grind =]
lemma aqpElimProgram_ineqCon {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n → ℝ) (p₀ q₀ tStar : ℝ) (j : Unit) (w : EuclideanSpace ℝ (Fin n ⊕ Unit)) :
    (aqpElimProgram P p q p₀ q₀ tStar).ineqCon j w =
      -(2 * ((q - tStar • p) ⬝ᵥ (w ∘ Sum.inl)) +
        (q₀ - tStar * p₀) + tStar * w (Sum.inr ())) := rfl

/-- Explicit Karush–Kuhn–Tucker system `\eqref{35poiu}` for `\eqref{ap:10000}`. -/
def AQPKKTSystem {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p q : n → ℝ) (p₀ q₀ tStar : ℝ)
    (x : n → ℝ) (z₁ lam₁ lam₂ : ℝ) : Prop :=
  -2 * z₁ = -lam₁ + lam₂ * tStar ∧
  lam₁ • (P *ᵥ x + p) + lam₂ • (q - tStar • p) = 0 ∧
  Matrix.inhomogQuad P p p₀ x - z₁ = 0 ∧
  2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) + tStar * z₁ ≤ 0 ∧
  lam₂ * (2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) + tStar * z₁) = 0 ∧
  0 ≤ lam₂

/-- Definitional expansion of `AQPKKTSystem`. -/
lemma AQPKKTSystem_def {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p q : n → ℝ) (p₀ q₀ tStar : ℝ)
    (x : n → ℝ) (z₁ lam₁ lam₂ : ℝ) :
    AQPKKTSystem P p q p₀ q₀ tStar x z₁ lam₁ lam₂ ↔
      (-2 * z₁ = -lam₁ + lam₂ * tStar ∧
      lam₁ • (P *ᵥ x + p) + lam₂ • (q - tStar • p) = 0 ∧
      Matrix.inhomogQuad P p p₀ x - z₁ = 0 ∧
      2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) + tStar * z₁ ≤ 0 ∧
      lam₂ * (2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) + tStar * z₁) = 0 ∧
      0 ≤ lam₂) := Iff.rfl

/-- Characterization of `AQPKKTSystem`. -/
@[simp, grind =]
lemma AQPKKTSystem_iff {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p q : n → ℝ) (p₀ q₀ tStar : ℝ)
    (x : n → ℝ) (z₁ lam₁ lam₂ : ℝ) :
    AQPKKTSystem P p q p₀ q₀ tStar x z₁ lam₁ lam₂ ↔
      (-2 * z₁ = -lam₁ + lam₂ * tStar ∧
      lam₁ • (P *ᵥ x + p) + lam₂ • (q - tStar • p) = 0 ∧
      Matrix.inhomogQuad P p p₀ x - z₁ = 0 ∧
      2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) + tStar * z₁ ≤ 0 ∧
      lam₂ * (2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) + tStar * z₁) = 0 ∧
      0 ≤ lam₂) := Iff.rfl

private noncomputable def eProj {n : ℕ} (k : Fin n ⊕ Unit) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin n ⊕ Unit)) :=
  EuclideanSpace.proj (𝕜 := ℝ) k

private noncomputable def eInl {n : ℕ} (j : Fin n) : EuclideanSpace ℝ (Fin n ⊕ Unit) :=
  WithLp.toLp 2 (Sum.elim (Pi.single j 1) 0)

private noncomputable def eInr {n : ℕ} : EuclideanSpace ℝ (Fin n ⊕ Unit) :=
  WithLp.toLp 2 (Sum.elim 0 (fun _ ↦ 1))

private lemma eProj_apply {n : ℕ} (k : Fin n ⊕ Unit) (w : EuclideanSpace ℝ (Fin n ⊕ Unit)) :
    eProj k w = w k := rfl

private lemma eProj_eInl {n : ℕ} (i j : Fin n) :
    eProj (Sum.inl i) (eInl j) = if i = j then 1 else 0 := by simp [eProj, eInl]

private lemma eProj_inr_eInl {n : ℕ} (j : Fin n) :
    eProj (Sum.inr () : Fin n ⊕ Unit) (eInl j) = 0 := by simp [eProj, eInl]

private lemma eProj_inl_eInr {n : ℕ} (i : Fin n) :
    eProj (Sum.inl i) (eInr : EuclideanSpace ℝ (Fin n ⊕ Unit)) = 0 := by simp [eProj, eInr]

private lemma eProj_inr_eInr {n : ℕ} :
    eProj (Sum.inr () : Fin n ⊕ Unit) (eInr : EuclideanSpace ℝ (Fin n ⊕ Unit)) = 1 := by
  simp [eProj, eInr]

private lemma strongDual_eq_zero_iff {n : ℕ}
    (L : StrongDual ℝ (EuclideanSpace ℝ (Fin n ⊕ Unit))) :
    L = 0 ↔ (∀ j : Fin n, L (eInl j) = 0) ∧ L eInr = 0 := by
  refine ⟨fun h ↦ ⟨fun j ↦ by rw [h, zero_apply], by rw [h, zero_apply]⟩,
    fun ⟨hInl, hInr⟩ ↦ ?_⟩
  ext v
  have hv : v = (∑ j : Fin n, v (Sum.inl j) • eInl j) + v (Sum.inr ()) • eInr := by
    ext (i | u) <;> simp [eInl, eInr, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_add, map_sum, zero_apply]; simp [hInl, hInr]

private lemma aqpElimProgram_eqCon_fn {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (p₀ : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin n ⊕ Unit) ↦
      Matrix.inhomogQuad P p p₀ (y ∘ Sum.inl) - y (Sum.inr ())) =
    fun y : EuclideanSpace ℝ (Fin n ⊕ Unit) ↦
      ((∑ a : Fin n, ∑ b : Fin n, P a b * (eProj (Sum.inl a) y * eProj (Sum.inl b) y)) +
        ∑ a : Fin n, (2 * p a) * eProj (Sum.inl a) y) + p₀ - eProj (Sum.inr ()) y := by
  ext y
  rw [Matrix.inhomogQuad_apply]
  simp only [dotProduct, mulVec, Function.comp_apply, eProj_apply]
  have h1 : (∑ a : Fin n, y (Sum.inl a) * ∑ b : Fin n, P a b * y (Sum.inl b)) =
      ∑ a : Fin n, ∑ b : Fin n, P a b * (y (Sum.inl a) * y (Sum.inl b)) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  have h2 : 2 * (∑ a : Fin n, p a * y (Sum.inl a)) =
      ∑ a : Fin n, (2 * p a) * y (Sum.inl a) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h1, h2]

private lemma aqpElimProgram_ineqCon_fn {n : ℕ} (p q : Fin n → ℝ) (p₀ q₀ tStar : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin n ⊕ Unit) ↦
      -(2 * ((q - tStar • p) ⬝ᵥ (y ∘ Sum.inl)) + (q₀ - tStar * p₀) + tStar * y (Sum.inr ()))) =
    fun y : EuclideanSpace ℝ (Fin n ⊕ Unit) ↦
      -((∑ a : Fin n, (2 * (q a - tStar * p a)) * eProj (Sum.inl a) y) +
        (q₀ - tStar * p₀) + tStar * eProj (Sum.inr ()) y) := by
  ext y
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, eProj_apply]
  rw [Finset.mul_sum]; congr 1; congr 1; congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma aqpElimProgram_hasFDerivAt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (p q : Fin n → ℝ) (p₀ q₀ tStar : ℝ) (w : EuclideanSpace ℝ (Fin n ⊕ Unit)) :
    HasFDerivAt (aqpElimProgram P p q p₀ q₀ tStar).obj
        ((2 * w (Sum.inr ())) • eProj (Sum.inr ())) w ∧
      HasFDerivAt ((aqpElimProgram P p q p₀ q₀ tStar).eqCon ())
        ((∑ i : Fin n, (2 * (P *ᵥ (w ∘ Sum.inl) + p) i) • eProj (Sum.inl i)) -
          eProj (Sum.inr ())) w ∧
      HasFDerivAt ((aqpElimProgram P p q p₀ q₀ tStar).ineqCon ())
        (-(∑ i : Fin n, (2 * (q - tStar • p) i) • eProj (Sum.inl i)) -
          tStar • eProj (Sum.inr ())) w := by
  refine ⟨?_, ?_, ?_⟩
  · have hobj : (aqpElimProgram P p q p₀ q₀ tStar).obj =
        fun y : EuclideanSpace ℝ (Fin n ⊕ Unit) ↦ eProj (Sum.inr ()) y ^ 2 := rfl
    rw [hobj]
    simpa [eProj_apply, pow_one, mul_comm] using
      (eProj (Sum.inr () : Fin n ⊕ Unit)).hasFDerivAt.pow 2
  · have heq : (aqpElimProgram P p q p₀ q₀ tStar).eqCon () = _ :=
      aqpElimProgram_eqCon_fn P p p₀
    rw [heq]
    have hQuad := HasFDerivAt.fun_sum (u := Finset.univ) (x := w) fun i _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) (x := w) fun j _ ↦
        ((eProj (Sum.inl i)).hasFDerivAt.mul (eProj (Sum.inl j)).hasFDerivAt).const_mul (P i j)
    have hLin := HasFDerivAt.fun_sum (u := Finset.univ) (x := w) fun i _ ↦
      (eProj (Sum.inl i)).hasFDerivAt.const_mul (2 * p i)
    refine (((hQuad.fun_add hLin).add_const p₀).fun_sub
      (eProj (Sum.inr () : Fin n ⊕ Unit)).hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_smul, FunLike.coe_add,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, eProj_apply,
      mulVec, dotProduct, Function.comp_apply]
    have hSwap : (∑ i : Fin n, ∑ j : Fin n, P i j * (w (Sum.inl i) * v (Sum.inl j))) =
        ∑ i : Fin n, ∑ j : Fin n, P i j * (w (Sum.inl j) * v (Sum.inl i)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hP.apply j i]
    have hExpand :
        (∑ i : Fin n, ∑ j : Fin n,
          P i j * (w (Sum.inl i) * v (Sum.inl j) + w (Sum.inl j) * v (Sum.inl i))) =
        ∑ i : Fin n, (2 * ∑ j : Fin n, P i j * w (Sum.inl j)) * v (Sum.inl i) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hSwap, ← two_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hExpand]; congr 1; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · have hineq : (aqpElimProgram P p q p₀ q₀ tStar).ineqCon () = _ :=
      aqpElimProgram_ineqCon_fn p q p₀ q₀ tStar
    rw [hineq]
    have hLin := HasFDerivAt.fun_sum (u := Finset.univ) (x := w) fun i _ ↦
      (eProj (Sum.inl i)).hasFDerivAt.const_mul (2 * (q i - tStar * p i))
    refine (((hLin.add_const (q₀ - tStar * p₀)).fun_add
      ((eProj (Sum.inr () : Fin n ⊕ Unit)).hasFDerivAt.const_mul tStar)).fun_neg).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_sub, FunLike.coe_neg, FunLike.coe_sum, FunLike.coe_smul,
      FunLike.coe_add, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, eProj_apply]
    ring

private lemma aqpElimProgram_contDiffAt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n → ℝ) (p₀ q₀ tStar : ℝ) (w : EuclideanSpace ℝ (Fin n ⊕ Unit)) :
    (∀ i, ContDiffAt ℝ 1 ((aqpElimProgram P p q p₀ q₀ tStar).eqCon i) w) ∧
      (∀ j, ContDiffAt ℝ 1 ((aqpElimProgram P p q p₀ q₀ tStar).ineqCon j) w) := by
  have hProj : ∀ k : Fin n ⊕ Unit, ContDiff ℝ ⊤ (eProj k) := fun k ↦ (eProj k).contDiff
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have heq : (aqpElimProgram P p q p₀ q₀ tStar).eqCon i = _ :=
      aqpElimProgram_eqCon_fn P p p₀
    rw [heq]
    have hCD : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n ⊕ Unit) ↦
        ((∑ a : Fin n, ∑ b : Fin n, P a b * (eProj (Sum.inl a) y * eProj (Sum.inl b) y)) +
          ∑ a : Fin n, (2 * p a) * eProj (Sum.inl a) y) + p₀ - eProj (Sum.inr ()) y) :=
      (((ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
        contDiff_const.mul ((hProj (Sum.inl a)).mul (hProj (Sum.inl b)))).add
        (ContDiff.sum fun a _ ↦ contDiff_const.mul (hProj (Sum.inl a)))).add
        contDiff_const).sub (hProj (Sum.inr ()))
    exact (hCD.of_le le_top).contDiffAt
  · have hineq : (aqpElimProgram P p q p₀ q₀ tStar).ineqCon j = _ :=
      aqpElimProgram_ineqCon_fn p q p₀ q₀ tStar
    rw [hineq]
    have hCD : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n ⊕ Unit) ↦
        -((∑ a : Fin n, (2 * (q a - tStar * p a)) * eProj (Sum.inl a) y) +
          (q₀ - tStar * p₀) + tStar * eProj (Sum.inr ()) y)) :=
      (((ContDiff.sum fun a _ ↦ contDiff_const.mul (hProj (Sum.inl a))).add
        contDiff_const).add (contDiff_const.mul (hProj (Sum.inr ())))).neg
    exact (hCD.of_le le_top).contDiffAt

/-- **KKT equivalence for `\eqref{ap:10000}`**: when `P.IsSymm`, `prog.IsKKTPoint w μ lam` is
equivalent to the explicit KKT system `AQPKKTSystem` `\eqref{35poiu}` with `λ₁ = -μ ()` and
`λ₂ = lam ()`. -/
theorem aqpElimProgram_isKKTPoint_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (p q : Fin n → ℝ) (p₀ q₀ tStar : ℝ) (w : EuclideanSpace ℝ (Fin n ⊕ Unit))
    (μ lam : Unit → ℝ) :
    (aqpElimProgram P p q p₀ q₀ tStar).IsKKTPoint w μ lam ↔
      AQPKKTSystem P p q p₀ q₀ tStar (w ∘ Sum.inl) (w (Sum.inr ())) (-μ ()) (lam ()) := by
  obtain ⟨hdObj, hdEq, hdIneq⟩ := aqpElimProgram_hasFDerivAt hP p q p₀ q₀ tStar w
  have hUnit : ∀ (R : Unit → Prop), (∀ u : Unit, R u) ↔ R () :=
    fun R ↦ ⟨fun h ↦ h (), fun h _ ↦ h⟩
  rw [Optimization.NonlinearProgram.isKKTPoint_iff, Optimization.NonlinearProgram.isFeasible_iff,
    AQPKKTSystem_iff]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hUnit,
    aqpElimProgram_eqCon, aqpElimProgram_ineqCon]
  rw [hdObj.fderiv, hdEq.fderiv, hdIneq.fderiv, strongDual_eq_zero_iff]
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n ⊕ Unit)) :=
    (2 * w (Sum.inr ())) • eProj (Sum.inr ()) -
      μ () • ((∑ i : Fin n, (2 * (P *ᵥ (w ∘ Sum.inl) + p) i) • eProj (Sum.inl i)) -
        eProj (Sum.inr ())) -
      lam () • (-(∑ i : Fin n, (2 * (q - tStar • p) i) • eProj (Sum.inl i)) -
        tStar • eProj (Sum.inr ()))
  change ((_ ∧ _) ∧ _ ∧ _ ∧ (∀ j : Fin n, L (eInl j) = 0) ∧ L eInr = 0) ↔ _
  have hInl_iff : (∀ j : Fin n, L (eInl j) = 0) ↔
      (-μ ()) • (P *ᵥ (w ∘ Sum.inl) + p) + lam () • (q - tStar • p) = 0 := by
    have hcoord : ∀ j : Fin n, L (eInl j) =
        2 * ((-μ ()) * (P *ᵥ (w ∘ Sum.inl) + p) j + lam () * (q - tStar • p) j) := by
      intro j
      simp only [L, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_neg, FunLike.coe_sum,
        Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul,
        eProj_inr_eInl, eProj_eInl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hcoord, mul_eq_zero, show (2 : ℝ) ≠ 0 by norm_num, false_or, funext_iff]; rfl
  have hInr_iff : L eInr = 0 ↔ -2 * w (Sum.inr ()) = -(-μ ()) + lam () * tStar := by
    simp only [L, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_neg, FunLike.coe_sum,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul, eProj_inr_eInr,
      eProj_inl_eInr, mul_zero, Finset.sum_const_zero]
    constructor <;> intro h <;> linarith
  have hCompl_iff :
      lam () * -(2 * ((q - tStar • p) ⬝ᵥ (w ∘ Sum.inl)) +
          (q₀ - tStar * p₀) + tStar * w (Sum.inr ())) = 0 ↔
        lam () * (2 * ((q - tStar • p) ⬝ᵥ (w ∘ Sum.inl)) +
          (q₀ - tStar * p₀) + tStar * w (Sum.inr ())) = 0 := by
    rw [mul_neg, neg_eq_zero]
  rw [hInl_iff, hInr_iff, neg_nonneg, hCompl_iff]
  tauto

/-- **KKT necessity under LICQ for `\eqref{ap:10000}`**: any local minimizer `w` of
`aqpElimProgram P p q p₀ q₀ tStar` satisfying `HasLICQ w` admits multipliers `(λ₁, λ₂)` solving
`AQPKKTSystem` `\eqref{35poiu}`. -/
theorem aqpElimProgram_kkt_of_isLocalMinOn_hasLICQ {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (p q : Fin n → ℝ) (p₀ q₀ tStar : ℝ)
    {w : EuclideanSpace ℝ (Fin n ⊕ Unit)}
    (hx : (aqpElimProgram P p q p₀ q₀ tStar).IsFeasible w)
    (hmin : IsLocalMinOn (aqpElimProgram P p q p₀ q₀ tStar).obj
      (aqpElimProgram P p q p₀ q₀ tStar).feasibleSet w)
    (hlicq : (aqpElimProgram P p q p₀ q₀ tStar).HasLICQ w) :
    ∃ lam₁ lam₂ : ℝ,
      AQPKKTSystem P p q p₀ q₀ tStar (w ∘ Sum.inl) (w (Sum.inr ())) lam₁ lam₂ := by
  let prog := aqpElimProgram P p q p₀ q₀ tStar
  obtain ⟨hdObj, _, _⟩ := aqpElimProgram_hasFDerivAt hP p q p₀ q₀ tStar w
  obtain ⟨hEqCD, hIneqCD⟩ := aqpElimProgram_contDiffAt P p q p₀ q₀ tStar w
  obtain ⟨μ, lam, hkkt⟩ :=
    prog.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      hx hmin hdObj.differentiableAt hEqCD hIneqCD hlicq
  exact ⟨-μ (), lam (), (aqpElimProgram_isKKTPoint_iff hP p q p₀ q₀ tStar w μ lam).mp hkkt⟩

end AQPCase2

/-! ### Section 4.2, Case 2: Three-Branch KKT Classification & Example `\label{khkh000000110}` -/

section AQPCase2BranchesAndExample

/-- **Three-branch classification of `\eqref{35poiu}`**: `AQPKKTSystem` splits into:
- **Branch (i)** (`0 < λ₂`): active equality `\eqref{ap:10005}`;
- **Branch (ii)** (`λ₁ = λ₂ = 0`): `z₁ = 0`, `f(x) = 0`, and `2((q - t* p) ⬝ᵥ x) + (q₀ - t* p₀) ≤ 0`
  (repaired `+` sign in `\eqref{37hgfd}`);
- **Branch (iii)** (`λ₁ ≠ 0, λ₂ = 0`): linear system `2z₁ = λ₁, P x + p = 0, p ⬝ᵥ x + p₀ - z₁ = 0`
  with `2((q - t* p) ⬝ᵥ x) + (q₀ - t* p₀) + t* z₁ ≤ 0` (`\eqref{39hgfd}`). -/
theorem aqp_case2_kkt_branches {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p q : n → ℝ) (p₀ q₀ tStar : ℝ)
    (x : n → ℝ) (z₁ lam₁ lam₂ : ℝ) :
    AQPKKTSystem P p q p₀ q₀ tStar x z₁ lam₁ lam₂ ↔
      (0 < lam₂ ∧
        Matrix.inhomogQuad P p p₀ x - z₁ = 0 ∧
        2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) + tStar * z₁ = 0 ∧
        -2 * z₁ = -lam₁ + lam₂ * tStar ∧
        lam₁ • (P *ᵥ x + p) + lam₂ • (q - tStar • p) = 0) ∨
      (lam₁ = 0 ∧ lam₂ = 0 ∧
        z₁ = 0 ∧
        Matrix.inhomogQuad P p p₀ x = 0 ∧
        2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) ≤ 0) ∨
      (lam₁ ≠ 0 ∧ lam₂ = 0 ∧
        2 * z₁ = lam₁ ∧
        P *ᵥ x + p = 0 ∧
        p ⬝ᵥ x + p₀ - z₁ = 0 ∧
        2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) + tStar * z₁ ≤ 0) := by
  have hQuad_of_grad : P *ᵥ x + p = 0 →
      Matrix.inhomogQuad P p p₀ x - z₁ = p ⬝ᵥ x + p₀ - z₁ := by
    intro hgrad
    have hdot : x ⬝ᵥ P *ᵥ x = -(p ⬝ᵥ x) := by
      rw [eq_neg_of_add_eq_zero_left hgrad, dotProduct_neg, dotProduct_comm]
    rw [Matrix.inhomogQuad_apply, hdot]; ring
  rw [AQPKKTSystem_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rcases lt_or_eq_of_le h6 with hpos | rfl
    · exact Or.inl ⟨hpos, h3, (mul_eq_zero.mp h5).resolve_left hpos.ne', h1, h2⟩
    · by_cases hlam1 : lam₁ = 0
      · subst hlam1
        have hz1 : z₁ = 0 := by linarith
        subst hz1
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by simpa using h3, by simpa using h4⟩)
      · have hgrad : P *ᵥ x + p = 0 := by
          rw [zero_smul, add_zero, smul_eq_zero] at h2; exact h2.resolve_left hlam1
        exact Or.inr (Or.inr ⟨hlam1, rfl, by linarith, hgrad, by rwa [← hQuad_of_grad hgrad], h4⟩)
  · rintro (⟨hpos, h3, hact, h1, h2⟩ | ⟨rfl, rfl, rfl, h3, h4⟩ |
        ⟨hlam1, rfl, hz1, hgrad, hlin, h4⟩)
    · exact ⟨h1, h2, h3, hact.le, by rw [hact, mul_zero], hpos.le⟩
    · exact ⟨by norm_num, by simp, by simpa using h3, by simpa using h4, by norm_num, le_rfl⟩
    · exact ⟨by linarith, by rw [hgrad, smul_zero, zero_smul, add_zero],
        by rw [hQuad_of_grad hgrad]; exact hlin, h4, by norm_num, le_rfl⟩

/-- **Branch (ii) feasibility and global optimality**: any solution `(x, 0)` of Branch (ii)
(`\eqref{37hgfd}` with repaired `+` sign) is feasible and a global minimizer of `(AQP)`. -/
theorem aqp_case2_branch2_globalMin {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (p q : n → ℝ) (p₀ q₀ tStar : ℝ) (x : n → ℝ)
    (hxEq : Matrix.inhomogQuad P p p₀ x = 0)
    (hxLin : 2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) ≤ 0) :
    Matrix.inhomogQuad (tStar • P) q q₀ x ≤ 0 ∧
      IsMinOn (fun y ↦ |Matrix.inhomogQuad P p p₀ y|)
        {y : n → ℝ | Matrix.inhomogQuad (tStar • P) q q₀ y ≤ 0} x := by
  have hxFeas : Matrix.inhomogQuad (tStar • P) q q₀ x ≤ 0 := by
    have heq : Matrix.inhomogQuad P p p₀ x - 0 = 0 := by simpa using hxEq
    have hElim := (aqp_case2_elim_equiv P p q p₀ q₀ tStar x 0).mpr ⟨heq, by simpa using hxLin⟩
    exact hElim.2
  refine ⟨hxFeas, fun y _ ↦ ?_⟩
  change |Matrix.inhomogQuad P p p₀ x| ≤ |Matrix.inhomogQuad P p p₀ y|
  rw [hxEq, abs_zero]
  exact abs_nonneg _

/-- **Sign erratum witness (`main.tex:1428, 1438`)**: for `P = Q = diagonal ![1, 1]`,
`p = ![-1, 0]`, `p₀ = 0`, `q = 0`, `q₀ = 0`, `tStar = 1`, `xFake = ![2, 0]` satisfies
`f(xFake) = 0` and the printed `\eqref{37hgfd}` inequality
`-2((q - t* p) ⬝ᵥ x) + (q₀ - t* p₀) ≤ 0`, yet `g(xFake) = 4 > 0` (`xFake` infeasible),
whereas the repaired `+` sign selects `x* = ![0, 0]`. -/
theorem aqp_case2_sign_erratum_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    let p : Fin 2 → ℝ := ![-1, 0]
    let p₀ : ℝ := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    let q : Fin 2 → ℝ := 0
    let q₀ : ℝ := 0
    let tStar : ℝ := 1
    let xFake : Fin 2 → ℝ := ![2, 0]
    let xStar : Fin 2 → ℝ := ![0, 0]
    P.IsSymm ∧ Q.IsSymm ∧ Q = tStar • P ∧
      Matrix.inhomogQuad P p p₀ xFake = 0 ∧
      -2 * ((q - tStar • p) ⬝ᵥ xFake) + (q₀ - tStar * p₀) ≤ 0 ∧
      ¬ (Matrix.inhomogQuad Q q q₀ xFake ≤ 0) ∧
      Matrix.inhomogQuad P p p₀ xStar = 0 ∧
      2 * ((q - tStar • p) ⬝ᵥ xStar) + (q₀ - tStar * p₀) ≤ 0 ∧
      Matrix.inhomogQuad Q q q₀ xStar ≤ 0 ∧
      IsMinOn (fun x ↦ |Matrix.inhomogQuad P p p₀ x|)
        {x : Fin 2 → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} xStar := by
  intro P p p₀ Q q q₀ tStar xFake xStar
  have hf : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad P p p₀ x = x 0 ^ 2 - 2 * x 0 + x 1 ^ 2 :=
    fun x ↦ by
      rw [Matrix.inhomogQuad_apply]
      simp [P, p, p₀, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
  have hg : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad Q q q₀ x = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
    rw [Matrix.inhomogQuad_apply]
    simp [Q, q, q₀, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
  refine ⟨Matrix.isSymm_diagonal _, Matrix.isSymm_diagonal _, (one_smul ℝ P).symm,
    by rw [hf]; norm_num [xFake],
    by simp [xFake, q, p, tStar, q₀, p₀, dotProduct, Fin.sum_univ_two],
    by rw [hg]; norm_num [xFake], by rw [hf]; norm_num [xStar],
    by simp [xStar, q, p, tStar, q₀, p₀, dotProduct, Fin.sum_univ_two],
    by rw [hg]; norm_num [xStar], fun x _ ↦ ?_⟩
  change |Matrix.inhomogQuad P p p₀ xStar| ≤ |Matrix.inhomogQuad P p p₀ x|
  rw [hf, hf]; norm_num [xStar]

/-- **Complete formalization of Example `\label{khkh000000110}` (`main.tex:1468-1520`)**:
for `\inf_{x ∈ ℝ²} |-x₀² + x₁² + x₀| s.t. -x₀² + x₁² + 1 ≤ 0`:
1. `P` and `Q` are symmetric with `Q = 1 • P` (`t* = 1`);
2. every feasible point of `\eqref{qwert3}` satisfies `HasLICQ`;
3. Branch (i) (`0 < λ₂`) has no KKT point at `(![1, 0], 0)`;
4. Branch (ii) (`λ₁ = λ₂ = 0`) yields KKT point `(![1, 0], 0)`, global minimizer `![1, 0]`,
   and optimal value `0`;
5. Branch (iii) (`λ₁ ≠ 0, λ₂ = 0`) has no KKT point. -/
theorem aqp_example_khkh000000110 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    let p : Fin 2 → ℝ := ![1 / 2, 0]
    let p₀ : ℝ := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    let q : Fin 2 → ℝ := 0
    let q₀ : ℝ := 1
    let tStar : ℝ := 1
    let prog := aqpElimProgram P p q p₀ q₀ tStar
    P.IsSymm ∧ Q.IsSymm ∧ Q = tStar • P ∧
      (∀ w : EuclideanSpace ℝ (Fin 2 ⊕ Unit), prog.IsFeasible w → prog.HasLICQ w) ∧
      (¬ ∃ lam₁ lam₂ : ℝ, 0 < lam₂ ∧ AQPKKTSystem P p q p₀ q₀ tStar ![1, 0] 0 lam₁ lam₂) ∧
      (AQPKKTSystem P p q p₀ q₀ tStar ![1, 0] 0 0 0 ∧
        IsMinOn (fun x ↦ |Matrix.inhomogQuad P p p₀ x|)
          {x : Fin 2 → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} ![1, 0] ∧
        po4OptEReal P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0] = 0) ∧
      (¬ ∃ (x : Fin 2 → ℝ) (z₁ lam₁ : ℝ),
        lam₁ ≠ 0 ∧ AQPKKTSystem P p q p₀ q₀ tStar x z₁ lam₁ 0) := by
  intro P p p₀ Q q q₀ tStar prog
  have hP : P.IsSymm := Matrix.isSymm_diagonal _
  have hQ : Q.IsSymm := Matrix.isSymm_diagonal _
  have hQt : Q = tStar • P := (one_smul ℝ P).symm
  have hf : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad P p p₀ x = -x 0 ^ 2 + x 1 ^ 2 + x 0 :=
    fun x ↦ by
      rw [Matrix.inhomogQuad_apply]
      simp [P, p, p₀, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
  have hg : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad Q q q₀ x = -x 0 ^ 2 + x 1 ^ 2 + 1 :=
    fun x ↦ by
      rw [Matrix.inhomogQuad_apply]
      simp [Q, q, q₀, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
  have hLin_eq : ∀ x : Fin 2 → ℝ, ∀ z₁ : ℝ,
      2 * ((q - tStar • p) ⬝ᵥ x) + (q₀ - tStar * p₀) + tStar * z₁ = -x 0 + z₁ + 1 :=
    fun x z₁ ↦ by simp [q, p, tStar, q₀, p₀, dotProduct, Fin.sum_univ_two]; ring
  have hLICQ : ∀ w : EuclideanSpace ℝ (Fin 2 ⊕ Unit), prog.IsFeasible w → prog.HasLICQ w := by
    intro w hw
    rw [Optimization.NonlinearProgram.isFeasible_iff] at hw
    have hEq0 : -(w (Sum.inl 0)) ^ 2 + (w (Sum.inl 1)) ^ 2 + w (Sum.inl 0) - w (Sum.inr ()) = 0 :=
      by have h0 := hw.1 (); rwa [aqpElimProgram_eqCon, hf] at h0
    have hIneq0 : -w (Sum.inl 0) + w (Sum.inr ()) + 1 ≤ 0 := by
      have h0 := hw.2 (); rw [aqpElimProgram_ineqCon, hLin_eq] at h0
      change 0 ≤ -(-w (Sum.inl 0) + w (Sum.inr ()) + 1) at h0; linarith
    rw [prog.hasLICQ_iff_forall_sum_eq_zero w]
    intro μ lam _ hsum
    obtain ⟨_, hdEq, hdIneq⟩ := aqpElimProgram_hasFDerivAt hP p q p₀ q₀ tStar w
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hsum
    rw [hdEq.fderiv, hdIneq.fderiv] at hsum
    have heInl0 :=
      congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Unit)) ↦ L (eInl 0)) hsum
    have heInl1 :=
      congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Unit)) ↦ L (eInl 1)) hsum
    have heInr := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Unit)) ↦ L eInr) hsum
    simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_neg,
      zero_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul,
      eProj_eInl, eProj_inr_eInl, eProj_inl_eInr, eProj_inr_eInr, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero, zero_sub, P, p, q, tStar,
      mulVec_diagonal, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.zero_apply] at heInl0 heInl1 heInr
    norm_num at heInl0 heInl1 heInr
    have hlam_eq : lam () = -μ () := by linarith
    rw [hlam_eq] at heInl0
    have hμ0 : μ () = 0 := by
      by_contra hne
      have hx0 : w (Sum.inl 0) = 0 :=
        (mul_eq_zero.mp (by linarith : μ () * (-2 * w (Sum.inl 0)) = 0)).resolve_left hne |>
          fun h ↦ by linarith
      have hx1 : w (Sum.inl 1) = 0 := by rcases heInl1 with h | h <;> [exact absurd h hne; exact h]
      rw [hx0, hx1] at hEq0
      have hz1 : w (Sum.inr ()) = 0 := by linarith
      rw [hx0, hz1] at hIneq0; linarith
    exact ⟨funext fun u ↦ by rcases u with ⟨⟩; exact hμ0,
      funext fun u ↦ by rcases u with ⟨⟩; rw [hlam_eq, hμ0, neg_zero]; rfl⟩
  have hBranch1 : ¬ ∃ lam₁ lam₂ : ℝ,
      0 < lam₂ ∧ AQPKKTSystem P p q p₀ q₀ tStar ![1, 0] 0 lam₁ lam₂ := by
    rintro ⟨lam₁, lam₂, hpos, hkkt⟩
    rw [AQPKKTSystem_iff] at hkkt
    obtain ⟨h1, h2, _, _, _, _⟩ := hkkt
    have h0 : (lam₁ • (P *ᵥ ![1, 0] + p) + lam₂ • (q - tStar • p)) 0 = 0 := by rw [h2]; rfl
    have hmul : (P *ᵥ ![1, 0]) 0 = -1 := by simp [P, mulVec_diagonal]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h0
    rw [hmul] at h0; simp [p, q, tStar] at h0; linarith
  have hBranch2_kkt : AQPKKTSystem P p q p₀ q₀ tStar ![1, 0] 0 0 0 := by
    rw [aqp_case2_kkt_branches]
    refine Or.inr (Or.inl ⟨rfl, rfl, rfl, by rw [hf]; norm_num, ?_⟩)
    have h0 := hLin_eq ![1, 0] 0
    simp only [Matrix.cons_val_zero, mul_zero, add_zero] at h0; linarith
  have hBranch2_min : IsMinOn (fun x ↦ |Matrix.inhomogQuad P p p₀ x|)
      {x : Fin 2 → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} ![1, 0] := by
    rw [hQt]
    refine (aqp_case2_branch2_globalMin p q p₀ q₀ tStar ![1, 0] (by rw [hf]; norm_num) ?_).2
    have h0 := hLin_eq ![1, 0] 0
    simp only [Matrix.cons_val_zero, mul_zero, add_zero] at h0; linarith
  have hBranch2_opt : po4OptEReal P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0] = 0 := by
    rw [aqp_sq_optEReal_eq]
    refine le_antisymm ?_ (le_iInf fun _ ↦ le_iInf fun _ ↦ EReal.coe_le_coe_iff.mpr (sq_nonneg _))
    have hle : (⨅ x ∈ {y : Fin 2 → ℝ | Matrix.inhomogQuad Q q q₀ y ≤ 0},
        ((Matrix.inhomogQuad P p p₀ x ^ 2 : ℝ) : EReal)) ≤
        ((Matrix.inhomogQuad P p p₀ ![1, 0] ^ 2 : ℝ) : EReal) :=
      iInf₂_le ![1, 0] (by change Matrix.inhomogQuad Q q q₀ ![1, 0] ≤ 0; rw [hg]; norm_num)
    have hf10 : Matrix.inhomogQuad P p p₀ ![1, 0] = 0 := by rw [hf]; norm_num
    rwa [hf10, sq_eq_zero_iff.mpr rfl, EReal.coe_zero] at hle
  have hBranch3 : ¬ ∃ (x : Fin 2 → ℝ) (z₁ lam₁ : ℝ),
      lam₁ ≠ 0 ∧ AQPKKTSystem P p q p₀ q₀ tStar x z₁ lam₁ 0 := by
    rintro ⟨x, z₁, lam₁, hne, hkkt⟩
    rw [aqp_case2_kkt_branches] at hkkt
    rcases hkkt with ⟨hpos, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, hgrad, hlin, hineq⟩
    · exact absurd hpos (lt_irrefl 0)
    · exact hne rfl
    · have hg0 : (P *ᵥ x + p) 0 = 0 := by rw [hgrad]; rfl
      have hg1 : (P *ᵥ x + p) 1 = 0 := by rw [hgrad]; rfl
      simp [P, p, mulVec, dotProduct, Fin.sum_univ_two] at hg0 hg1
      norm_num at hg0 hg1
      have hx0 : x 0 = 1 / 2 := by linarith
      have hx1 : x 1 = 0 := by linarith
      have hpdot : p ⬝ᵥ x = 1 / 4 := by
        simp [p, dotProduct, Fin.sum_univ_two, hx0, hx1]; ring
      have hz1 : z₁ = 1 / 4 := by linarith
      rw [hLin_eq, hx0, hz1] at hineq; linarith
  exact ⟨hP, hQ, hQt, hLICQ, hBranch1, ⟨hBranch2_kkt, hBranch2_min, hBranch2_opt⟩, hBranch3⟩

end AQPCase2BranchesAndExample

end Papers.arxiv_2012_10327
