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

public import Papers.arxiv_2012_10327.Defs

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Section 3.2 Examples, Algorithm 1 Soundness, and Algorithm 2 Bisection Setup

This module formalizes the setup and norm estimates for Section 3.2 of Huu-Quang Nguyen, Ruey-Lin
Sheu, and Yong Xia, *Solving a new type of quadratic optimization problem having a joint numerical
range constraint* (`arXiv:2012.10327`), under standard Lean axioms:

1. **Pathological Cases of `(Po4)` (Section 3.2)**:
   - `po4_unbounded_example`: unbounded-below example (`f(x) = x₀²`, `g(x) = x₁²`,
     `F(z) = z₁² - z₂`, `a = b = c = 0`) with `po4OptEReal = ⊥`.
   - `po4_bounded_unattained_example`: bounded-below unattained example (`f(x) = x₀²`,
     `g(x) = x₀ x₁ - 1`, `F(z) = z₁²`, `a = c = 0`, `b = (1, -1)`) with `po4OptVal = 0` and
     `po4OptEReal = 0` not attained on the lifted feasible set.
2. **Algorithm 1 Exact and Approximate Soundness**:
   - `algorithm1_exact_soundness` and `algorithm1_approx_soundness`: lifting a `z`-space
     solution `z* ∈ Ω₀` (or `ε`-optimal `zbar ∈ Ω₀`) and a quadratic system root `x*` with
     `(f(x*), g(x*)) = z*` to a global (or `ε`-optimal) solution of `(Po4)`.
3. **Bisection Method on `[0, 2π]` (Algorithm 2 `\label{algo2}`, `\eqref{k-star}`,
   `\eqref{est-0a}`–`\eqref{est-4}`)**:
   - `bisectionSteps` and `bisectionSteps_spec`: step-count bound `k*(vbar, ε)` ensuring
     `3 ≤ k`, angular width `2π / 2^k ≤ arccos (√vbar / √(vbar + ε / 2))`, and positive cosine.
   - `BisectionState`, `bisectStep`, `runBisection`, `checkZ`, `hatZ`: polar-sector bisection
     algorithm and boundary points `checkZ`, `hatZ`.
   - `norm_sq_le_on_segment_checkZ_hatZ`: norm and tangent-line bounds on `[checkZ, hatZ]`.

## Source correspondence

- Section 3.2, examples (`main.tex:525-533`): `po4_unbounded_example`,
  `po4_bounded_unattained_example`.
- Section 3.2, Algorithm 1 (`\label{algo1}`, `\eqref{subp4}`, `\eqref{subp41}`):
  `algorithm1_exact_soundness`, `algorithm1_approx_soundness`.
- Section 3.2, Algorithm 2 & eq. `(13)–(18)` (`\label{algo2}`, `\eqref{k-star}`, `\eqref{est-0a}`,
  `\eqref{est-2}`–`\eqref{est-4}`): `bisectionSteps`, `bisectionSteps_spec`, `BisectionState`,
  `bisectStep`, `runBisection`, `checkZ`, `hatZ`, `checkZ_normSq`, `hatZ_normSq`,
  `checkZ_dot_hatZ`, `norm_sq_le_on_segment_checkZ_hatZ`.

## Formalization Notes

- In Section 3.2 (`main.tex:901`), the summary formula for `\hat{z}` prints `\cos u_k, \sin u_k`
  instead of `\cos l_k, \sin l_k` as defined in Step 2.4 (`main.tex:724`); `hatZ` follows
  `main.tex:724`. See `README.md#formalization-notes` for all Section 3.2–3.3 notes.
-/

@[expose] public section

open Set Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2012_10327

/-! ### Section 3.2: Unbounded and Unattained Examples -/

section Examples32

private lemma posSemidef_bivarQuadMatrix_1_0_0 : (bivarQuadMatrix 1 0 0).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_bivarQuadMatrix 1 0 0, fun v ↦ ?_⟩
  simp only [bivarQuadMatrix_def, star_trivial, dotProduct, mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (v 0)]

/-- **Section 3.2 unbounded-below example**: with `f(x) = x₀²`, `g(x) = x₁²`, `F(z) = z₁² - z₂`,
and `a = b = c = 0` (`m = 0`), `bivarQuadMatrix 1 0 0` is positive semidefinite, `jointRange` is
convex, `F` is unbounded below on `po4LiftedFeasible`, and `po4OptEReal = ⊥`. -/
theorem po4_unbounded_example :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    (bivarQuadMatrix 1 0 0).PosSemidef ∧
      Convex ℝ (jointRange P 0 0 Q 0 0) ∧
      (∀ M : ℝ, ∃ xz ∈ po4LiftedFeasible P 0 0 Q 0 0 (0 : Fin 0 → ℝ) 0 0,
        bivarQuad 1 0 0 0 (-1) xz.2 < M) ∧
      po4OptEReal P 0 0 Q 0 0 1 0 0 0 (-1) (0 : Fin 0 → ℝ) 0 0 = ⊥ := by
  intro P Q
  have hf : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad P 0 0 x = x 0 ^ 2 := fun x ↦ by
    simp [P, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
  have hg : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad Q 0 0 x = x 1 ^ 2 := fun x ↦ by
    simp [Q, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
  have hUnbdd : ∀ M : ℝ, ∃ xz ∈ po4LiftedFeasible P 0 0 Q 0 0 (0 : Fin 0 → ℝ) 0 0,
      bivarQuad 1 0 0 0 (-1) xz.2 < M := by
    intro M
    let t : ℝ := |M| + 1
    refine ⟨(![0, t], (0, t ^ 2)), ⟨by rw [hf]; simp, by rw [hg]; simp, fun i ↦ Fin.elim0 i⟩, ?_⟩
    simp only [bivarQuad_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      one_mul, mul_zero, zero_mul, add_zero, zero_add, neg_mul]
    have ht1 : 1 ≤ t := by dsimp [t]; linarith [abs_nonneg M]
    have htsq : t ≤ t ^ 2 := le_self_pow₀ ht1 (by norm_num)
    have hnegM : -t < M := by dsimp [t]; linarith [neg_abs_le M]
    linarith
  refine ⟨posSemidef_bivarQuadMatrix_1_0_0, ?_, hUnbdd, ?_⟩
  · have hjr :
        jointRange P 0 0 Q 0 0 = Set.range fun x : Fin 2 → ℝ ↦ (x ⬝ᵥ P *ᵥ x, x ⬝ᵥ Q *ᵥ x) := by
      ext z; simp [jointRange_def]
    exact hjr ▸ Matrix.convex_image_quadFormPair
      (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _)
  · rw [po4OptEReal_eq_lifted, EReal.eq_bot_iff_forall_lt]
    intro r; obtain ⟨xz, hxz, hlt⟩ := hUnbdd r
    exact lt_of_le_of_lt (iInf₂_le xz hxz) (EReal.coe_lt_coe_iff.mpr hlt)

/-- **Section 3.2 bounded-below unattained example**: with `f(x) = x₀²`, `g(x) = x₀ x₁ - 1`,
`F(z) = z₁²`, `a = ![0, 0]`, `b = ![1, -1]`, and `c = ![0, 0]`, `bivarQuadMatrix 1 0 0` is
positive semidefinite, `po4OptVal = 0`, `po4OptEReal = 0`, and no lifted feasible point achieves
objective value `0`. -/
theorem po4_bounded_unattained_example :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 2], ![1 / 2, 0]]
    (bivarQuadMatrix 1 0 0).PosSemidef ∧
      po4OptVal P 0 0 Q 0 (-1) 1 0 0 0 0 ![0, 0] ![1, -1] ![0, 0] = 0 ∧
      po4OptEReal P 0 0 Q 0 (-1) 1 0 0 0 0 ![0, 0] ![1, -1] ![0, 0] = 0 ∧
      ¬ ∃ xz ∈ po4LiftedFeasible P 0 0 Q 0 (-1) ![0, 0] ![1, -1] ![0, 0],
        bivarQuad 1 0 0 0 0 xz.2 = 0 := by
  intro P Q
  have hf : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad P 0 0 x = x 0 ^ 2 := fun x ↦ by
    simp [P, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
  have hg : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad Q 0 (-1) x = x 0 * x 1 - 1 := fun x ↦ by
    simp [Q, Matrix.inhomogQuad_apply, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hObj_eq : ∀ x : Fin 2 → ℝ,
      bivarQuad 1 0 0 0 0 (Matrix.inhomogQuad P 0 0 x, Matrix.inhomogQuad Q 0 (-1) x) =
        x 0 ^ 4 := fun x ↦ by rw [bivarQuad_apply, hf, hg]; ring
  have hFeas_iff : ∀ x : Fin 2 → ℝ,
      (x, (Matrix.inhomogQuad P 0 0 x, Matrix.inhomogQuad Q 0 (-1) x)) ∈
        po4LiftedFeasible P 0 0 Q 0 (-1) ![0, 0] ![1, -1] ![0, 0] ↔ x 0 * x 1 = 1 := fun x ↦ by
    simp only [mem_po4LiftedFeasible_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one, mul_neg,
      neg_nonpos, true_and]
    rw [hg, ← le_antisymm_iff, sub_eq_zero]
  have hNonneg : ∀ z ∈ po4FeasibleSet P 0 0 Q 0 (-1) ![0, 0] ![1, -1] ![0, 0],
      0 ≤ bivarQuad 1 0 0 0 0 z := by
    rintro z ⟨hz, _⟩; obtain ⟨x, hx1, _⟩ := mem_jointRange_iff.mp hz
    rw [bivarQuad_apply, ← hx1, hf]; simp only [zero_mul, mul_zero, add_zero, one_mul]
    positivity
  have hSmall : ∀ ε : ℝ, 0 < ε →
      ∃ z ∈ po4FeasibleSet P 0 0 Q 0 (-1) ![0, 0] ![1, -1] ![0, 0],
        bivarQuad 1 0 0 0 0 z < ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    let t : ℝ := 1 / ((m : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have ht_le1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    let x : Fin 2 → ℝ := ![t, (m : ℝ) + 1]
    have hx_prod : x 0 * x 1 = 1 := by dsimp [x, t]; field_simp
    refine ⟨(Matrix.inhomogQuad P 0 0 x, Matrix.inhomogQuad Q 0 (-1) x),
      ⟨mem_jointRange_iff.mpr ⟨x, rfl, rfl⟩, ((hFeas_iff x).mpr hx_prod).2.2⟩, ?_⟩
    rw [hObj_eq]
    have ht4 : t ^ 4 ≤ t := by
      have : t ^ 3 ≤ 1 := pow_le_one₀ ht_pos.le ht_le1
      nlinarith
    exact ht4.trans_lt hm
  refine ⟨posSemidef_bivarQuadMatrix_1_0_0, ?_, ?_, ?_⟩
  · rw [po4OptVal_def]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨z, _, hlt⟩ := hSmall ε hε
      have hbdd : BddBelow (bivarQuad 1 0 0 0 0 ''
          po4FeasibleSet P 0 0 Q 0 (-1) ![0, 0] ![1, -1] ![0, 0]) :=
        ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact hNonneg w hw⟩
      linarith [csInf_le hbdd (mem_image_of_mem _ ‹_›)]
    · obtain ⟨z₀, hz₀, _⟩ := hSmall 1 zero_lt_one
      exact le_csInf ⟨_, mem_image_of_mem _ hz₀⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hNonneg w hw)
  · rw [po4OptEReal_def]
    refine le_antisymm ?_ (le_iInf fun z ↦ le_iInf fun hz ↦ EReal.coe_le_coe_iff.mpr (hNonneg z hz))
    by_contra! hpos
    obtain ⟨r, hr_pos, hr_lt⟩ := EReal.exists_between_coe_real hpos
    obtain ⟨z, hz, hlt⟩ := hSmall r (EReal.coe_pos.mp hr_pos)
    exact absurd ((iInf₂_le z hz).trans (EReal.coe_le_coe_iff.mpr hlt.le)) hr_lt.not_ge
  · rintro ⟨xz, hxz, hzero⟩
    obtain ⟨hx1, hx2, hlin⟩ := mem_po4LiftedFeasible_iff.mp hxz
    have hx_prod : xz.1 0 * xz.1 1 = 1 :=
      (hFeas_iff xz.1).mp ⟨rfl, rfl, by simpa [hx1, hx2] using hlin⟩
    have hpow : xz.1 0 ^ 4 = 0 := by
      have h1 := hObj_eq xz.1; rw [hx1, hx2, hzero] at h1; exact h1.symm
    have hx0 : xz.1 0 = 0 := (pow_eq_zero_iff (by norm_num)).mp hpow
    rw [hx0, zero_mul] at hx_prod; norm_num at hx_prod

end Examples32

/-! ### Section 3.2: Algorithm 1 Soundness -/

section Algorithm1

/-- **Algorithm 1 exact soundness**: if `z* ∈ po4FeasibleSet` achieves
`bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z* = vOpt` (where `vOpt = po4OptEReal`) and `x*` solves the quadratic
system `f(x*) = z*.1, g(x*) = z*.2`, then `(x*, z*)` is a global minimizer of `(Po4)`. -/
theorem algorithm1_exact_soundness {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    {θ₁ θ₂ θ₃ η₁ η₂ : ℝ} {a b c : Fin m → ℝ} {vOpt : ℝ}
    (hvOpt : po4OptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c = (vOpt : EReal))
    {zStar : ℝ × ℝ} (hzStar : zStar ∈ po4FeasibleSet P p p₀ Q q q₀ a b c)
    (hObj : bivarQuad θ₁ θ₂ θ₃ η₁ η₂ zStar = vOpt)
    {xStar : n → ℝ} (hf : Matrix.inhomogQuad P p p₀ xStar = zStar.1)
    (hg : Matrix.inhomogQuad Q q q₀ xStar = zStar.2) :
    (xStar, zStar) ∈ po4LiftedFeasible P p p₀ Q q q₀ a b c ∧
      (bivarQuad θ₁ θ₂ θ₃ η₁ η₂ zStar : EReal) =
        po4OptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c := by
  refine ⟨mem_po4LiftedFeasible_iff.mpr ⟨hf, hg, fun i ↦ ?_⟩, by rw [hObj, hvOpt]⟩
  rw [hf, hg]
  exact (mem_po4FeasibleSet_iff.mp hzStar).2 i

/-- **Algorithm 1 approximate soundness**: if `zbar ∈ po4FeasibleSet` satisfies
`vOpt ≤ F(zbar) ≤ vOpt + ε` and `xbar` solves `f(xbar) = zbar.1, g(xbar) = zbar.2`, then
`(xbar, zbar) ∈ po4LiftedFeasible` achieves objective within `ε` of `vOpt`. -/
theorem algorithm1_approx_soundness {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    {θ₁ θ₂ θ₃ η₁ η₂ : ℝ} {a b c : Fin m → ℝ} {vOpt ε : ℝ}
    (hvOpt : po4OptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c = (vOpt : EReal))
    {zbar : ℝ × ℝ} (hzbar : zbar ∈ po4FeasibleSet P p p₀ Q q q₀ a b c)
    (hlo : vOpt ≤ bivarQuad θ₁ θ₂ θ₃ η₁ η₂ zbar)
    (hhi : bivarQuad θ₁ θ₂ θ₃ η₁ η₂ zbar ≤ vOpt + ε)
    {xbar : n → ℝ} (hf : Matrix.inhomogQuad P p p₀ xbar = zbar.1)
    (hg : Matrix.inhomogQuad Q q q₀ xbar = zbar.2) :
    (xbar, zbar) ∈ po4LiftedFeasible P p p₀ Q q q₀ a b c ∧
      po4OptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c ≤
        (bivarQuad θ₁ θ₂ θ₃ η₁ η₂ (Matrix.inhomogQuad P p p₀ xbar,
          Matrix.inhomogQuad Q q q₀ xbar) : EReal) ∧
      vOpt ≤ bivarQuad θ₁ θ₂ θ₃ η₁ η₂ (Matrix.inhomogQuad P p p₀ xbar,
        Matrix.inhomogQuad Q q q₀ xbar) ∧
      bivarQuad θ₁ θ₂ θ₃ η₁ η₂ (Matrix.inhomogQuad P p p₀ xbar,
        Matrix.inhomogQuad Q q q₀ xbar) ≤ vOpt + ε := by
  refine ⟨mem_po4LiftedFeasible_iff.mpr ⟨hf, hg, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · rw [hf, hg]; exact (mem_po4FeasibleSet_iff.mp hzbar).2 i
  · rw [hvOpt, hf, hg]; exact EReal.coe_le_coe_iff.mpr hlo
  · rw [hf, hg]; exact hlo
  · rw [hf, hg]; exact hhi

end Algorithm1

/-! ### Section 3.2: Bisection Algorithm State and Norm Estimates -/

section BisectionSetup

/-- Number of bisection steps `k*(vbar, ε)` required by Step 2.4 of Algorithm 2:
`⌊log₂(2π / arccos(√vbar / √(vbar + ε / 2)))⌋ + 1`. -/
noncomputable def bisectionSteps (vbar ε : ℝ) : ℕ :=
  Nat.floor (Real.log (2 * Real.pi / Real.arccos (Real.sqrt vbar / Real.sqrt (vbar + ε / 2))) /
    Real.log 2) + 1

/-- Definitional expansion of `bisectionSteps`. -/
lemma bisectionSteps_def (vbar ε : ℝ) :
    bisectionSteps vbar ε =
      Nat.floor (Real.log (2 * Real.pi / Real.arccos (Real.sqrt vbar / Real.sqrt (vbar + ε / 2))) /
        Real.log 2) + 1 := rfl

/-- Step-count specification for `bisectionSteps`: for `0 ≤ vbar` and `0 < ε`,
1. `3 ≤ bisectionSteps vbar ε`;
2. `2π / 2 ^ bisectionSteps vbar ε ≤ arccos (√vbar / √(vbar + ε / 2))`;
3. `0 < cos (2π / 2 ^ bisectionSteps vbar ε)`;
4. `√vbar / √(vbar + ε / 2) ≤ cos (2π / 2 ^ bisectionSteps vbar ε)`. -/
theorem bisectionSteps_spec {vbar ε : ℝ} (hvbar : 0 ≤ vbar) (hε : 0 < ε) :
    let k := bisectionSteps vbar ε
    3 ≤ k ∧
      2 * Real.pi / 2 ^ k ≤ Real.arccos (Real.sqrt vbar / Real.sqrt (vbar + ε / 2)) ∧
      0 < Real.cos (2 * Real.pi / 2 ^ k) ∧
      Real.sqrt vbar / Real.sqrt (vbar + ε / 2) ≤ Real.cos (2 * Real.pi / 2 ^ k) := by
  intro k
  let q : ℝ := Real.sqrt vbar / Real.sqrt (vbar + ε / 2)
  let α : ℝ := Real.arccos q
  have hden_pos : 0 < Real.sqrt (vbar + ε / 2) := Real.sqrt_pos.mpr (by linarith)
  have hq_nonneg : 0 ≤ q := div_nonneg (Real.sqrt_nonneg _) hden_pos.le
  have hq_lt_one : q < 1 := (div_lt_one hden_pos).mpr (Real.sqrt_lt_sqrt hvbar (by linarith))
  have hα_pos : 0 < α := Real.arccos_pos.mpr hq_lt_one
  have hcos_α : Real.cos α = q := Real.cos_arccos (by linarith) hq_lt_one.le
  have hα_le_half_pi : α ≤ Real.pi / 2 := Real.arccos_zero ▸ Real.arccos_le_arccos hq_nonneg
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio_ge4 : (4 : ℝ) ≤ 2 * Real.pi / α := by
    have h1 : 2 * Real.pi / (Real.pi / 2) ≤ 2 * Real.pi / α :=
      div_le_div_of_nonneg_left (by positivity) hα_pos hα_le_half_pi
    have h2 : 2 * Real.pi / (Real.pi / 2) = 4 := by ring_nf; simp [Real.pi_ne_zero]
    linarith
  have hlog_ge2 : 2 ≤ Real.log (2 * Real.pi / α) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hlog4 := Real.log_le_log (by norm_num)
      (show (2 : ℝ) ^ 2 ≤ 2 * Real.pi / α by norm_num; exact hratio_ge4)
    rw [Real.log_pow] at hlog4; norm_num at hlog4 ⊢; exact hlog4
  have hk_def : k = Nat.floor (Real.log (2 * Real.pi / α) / Real.log 2) + 1 := rfl
  have hk_ge3 : 3 ≤ k := by
    have hfl : 2 ≤ Nat.floor (Real.log (2 * Real.pi / α) / Real.log 2) :=
      Nat.le_floor (by exact_mod_cast hlog_ge2)
    rw [hk_def]; omega
  have hk_gt : Real.log (2 * Real.pi / α) / Real.log 2 < (k : ℝ) := by
    rw [hk_def]; push_cast; exact Nat.lt_floor_add_one _
  have hangle_le : 2 * Real.pi / (2 : ℝ) ^ k ≤ α := by
    have hlog_lt : Real.log (2 * Real.pi / α) < Real.log ((2 : ℝ) ^ k) := by
      rw [Real.log_pow]; exact (div_lt_iff₀ hlog2_pos).mp hk_gt
    have hpow_gt := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
    exact (div_lt_comm₀ hα_pos (by positivity)).mp hpow_gt |>.le
  have h2pow_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk_ge3
    norm_num at h1 ⊢; exact h1
  have hangle_pos : 0 < 2 * Real.pi / (2 : ℝ) ^ k := by positivity
  have hangle_lt_half_pi : 2 * Real.pi / (2 : ℝ) ^ k < Real.pi / 2 := by
    have h1 : 2 * Real.pi / (2 : ℝ) ^ k ≤ 2 * Real.pi / 8 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h2pow_ge8
    linarith [Real.pi_pos]
  refine ⟨hk_ge3, hangle_le, Real.cos_pos_of_mem_Ioo ⟨by linarith, hangle_lt_half_pi⟩, ?_⟩
  change q ≤ Real.cos (2 * Real.pi / (2 : ℝ) ^ k)
  rw [← hcos_α]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hangle_pos.le
    (hα_le_half_pi.trans (by linarith [Real.pi_pos])) hangle_le

/-- State of Algorithm 2 after `step` bisections of `[0, 2π]`. -/
@[ext]
structure BisectionState where
  /-- Lower angle endpoint `l_k`. -/
  lower : ℝ
  /-- Upper angle endpoint `u_k`. -/
  upper : ℝ
  /-- Active angular sector intersected with `Ω₀`. -/
  domain : Set (ℝ × ℝ)
  /-- Iteration counter `k`. -/
  step : ℕ

/-- One bisection iteration (Steps 2.2–2.3 of Algorithm 2), using `EReal` infima so that empty
half-sectors evaluate to `⊤` rather than `Real.sInf ∅ = 0`. -/
noncomputable def bisectStep (vOpt : ℝ) (st : BisectionState) : BisectionState :=
  let φ := (st.lower + st.upper) / 2
  let Ωplus := st.domain ∩ {z : ℝ × ℝ | 0 ≤ Real.sin φ * z.1 - Real.cos φ * z.2}
  let Ωminus := st.domain ∩ {z : ℝ × ℝ | Real.sin φ * z.1 - Real.cos φ * z.2 ≤ 0}
  if (⨅ z ∈ Ωplus, ((z.1 ^ 2 + z.2 ^ 2 : ℝ) : EReal)) ≤ (vOpt : EReal) then
    ⟨st.lower, φ, Ωplus, st.step + 1⟩
  else
    ⟨φ, st.upper, Ωminus, st.step + 1⟩

/-- Definitional expansion of `bisectStep`. -/
lemma bisectStep_def (vOpt : ℝ) (st : BisectionState) :
    bisectStep vOpt st =
      let φ := (st.lower + st.upper) / 2
      let Ωplus := st.domain ∩ {z : ℝ × ℝ | 0 ≤ Real.sin φ * z.1 - Real.cos φ * z.2}
      let Ωminus := st.domain ∩ {z : ℝ × ℝ | Real.sin φ * z.1 - Real.cos φ * z.2 ≤ 0}
      if (⨅ z ∈ Ωplus, ((z.1 ^ 2 + z.2 ^ 2 : ℝ) : EReal)) ≤ (vOpt : EReal) then
        ⟨st.lower, φ, Ωplus, st.step + 1⟩
      else
        ⟨φ, st.upper, Ωminus, st.step + 1⟩ := rfl

/-- Running `k` iterations of Algorithm 2 starting from `(0, 2π, Ω₀, 0)`. -/
noncomputable def runBisection (vOpt : ℝ) (Ω₀ : Set (ℝ × ℝ)) : ℕ → BisectionState
  | 0 => ⟨0, 2 * Real.pi, Ω₀, 0⟩
  | k + 1 => bisectStep vOpt (runBisection vOpt Ω₀ k)

/-- Definitional expansion of `runBisection`. -/
lemma runBisection_def (vOpt : ℝ) (Ω₀ : Set (ℝ × ℝ)) :
    runBisection vOpt Ω₀ = Nat.rec ⟨0, 2 * Real.pi, Ω₀, 0⟩
      (fun _ st ↦ bisectStep vOpt st) := by
  funext k; induction k with | zero => rfl | succ k ih => rw [runBisection, ih]

@[simp]
lemma runBisection_zero (vOpt : ℝ) (Ω₀ : Set (ℝ × ℝ)) :
    runBisection vOpt Ω₀ 0 = ⟨0, 2 * Real.pi, Ω₀, 0⟩ := rfl

@[simp]
lemma runBisection_succ (vOpt : ℝ) (Ω₀ : Set (ℝ × ℝ)) (k : ℕ) :
    runBisection vOpt Ω₀ (k + 1) = bisectStep vOpt (runBisection vOpt Ω₀ k) := rfl

/-- Boundary point `checkZ = (√vbar cos u_k, √vbar sin u_k)` from Step 2.4 of Algorithm 2. -/
noncomputable def checkZ (vbar u : ℝ) : ℝ × ℝ :=
  (Real.sqrt vbar * Real.cos u, Real.sqrt vbar * Real.sin u)

/-- Definitional expansion of `checkZ`. -/
lemma checkZ_def (vbar u : ℝ) :
    checkZ vbar u = (Real.sqrt vbar * Real.cos u, Real.sqrt vbar * Real.sin u) := rfl

/-- Outer boundary point `hatZ = (√vbar sec(2π / 2^k) cos l_k, √vbar sec(2π / 2^k) sin l_k)`
from Step 2.4 of Algorithm 2. -/
noncomputable def hatZ (vbar : ℝ) (k : ℕ) (l : ℝ) : ℝ × ℝ :=
  (Real.sqrt vbar / Real.cos (2 * Real.pi / 2 ^ k) * Real.cos l,
    Real.sqrt vbar / Real.cos (2 * Real.pi / 2 ^ k) * Real.sin l)

/-- Definitional expansion of `hatZ`. -/
lemma hatZ_def (vbar : ℝ) (k : ℕ) (l : ℝ) :
    hatZ vbar k l =
      (Real.sqrt vbar / Real.cos (2 * Real.pi / 2 ^ k) * Real.cos l,
        Real.sqrt vbar / Real.cos (2 * Real.pi / 2 ^ k) * Real.sin l) := rfl

/-- Squared Euclidean norm identity `checkZ.1 ^ 2 + checkZ.2 ^ 2 = vbar`. -/
theorem checkZ_normSq {vbar : ℝ} (hvbar : 0 ≤ vbar) (u : ℝ) :
    (checkZ vbar u).1 ^ 2 + (checkZ vbar u).2 ^ 2 = vbar := by
  dsimp [checkZ]
  calc
    _ = Real.sqrt vbar ^ 2 * (Real.cos u ^ 2 + Real.sin u ^ 2) := by ring
    _ = vbar := by rw [Real.sq_sqrt hvbar, Real.cos_sq_add_sin_sq, mul_one]

/-- Squared Euclidean norm identity `hatZ.1 ^ 2 + hatZ.2 ^ 2 = vbar / cos(2π / 2^k)^2`. -/
theorem hatZ_normSq {vbar : ℝ} (hvbar : 0 ≤ vbar) (k : ℕ) (l : ℝ) :
    (hatZ vbar k l).1 ^ 2 + (hatZ vbar k l).2 ^ 2 = vbar / Real.cos (2 * Real.pi / 2 ^ k) ^ 2 := by
  dsimp [hatZ]
  calc
    _ = (Real.sqrt vbar / Real.cos (2 * Real.pi / 2 ^ k)) ^ 2 *
          (Real.cos l ^ 2 + Real.sin l ^ 2) := by ring
    _ = vbar / Real.cos (2 * Real.pi / 2 ^ k) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hvbar, Real.cos_sq_add_sin_sq, mul_one]

/-- Tangent-line inner product identity `checkZ.1 * hatZ.1 + checkZ.2 * hatZ.2 = vbar`. -/
theorem checkZ_dot_hatZ {vbar l u : ℝ} {k : ℕ} (hvbar : 0 ≤ vbar)
    (hcos : Real.cos (2 * Real.pi / 2 ^ k) ≠ 0) (hdiff : u - l = 2 * Real.pi / 2 ^ k) :
    (checkZ vbar u).1 * (hatZ vbar k l).1 + (checkZ vbar u).2 * (hatZ vbar k l).2 = vbar := by
  dsimp [checkZ, hatZ]
  have hid :
      Real.sqrt vbar * Real.cos u * (Real.sqrt vbar / Real.cos (2 * Real.pi / 2 ^ k) * Real.cos l) +
        Real.sqrt vbar * Real.sin u *
          (Real.sqrt vbar / Real.cos (2 * Real.pi / 2 ^ k) * Real.sin l) =
      (Real.sqrt vbar ^ 2 / Real.cos (2 * Real.pi / 2 ^ k)) *
        (Real.cos u * Real.cos l + Real.sin u * Real.sin l) := by ring
  rw [hid, Real.sq_sqrt hvbar, ← Real.cos_sub, hdiff]; field_simp [hcos]

/-- **Estimates `\eqref{est-0a}`, `\eqref{est-2}`, `\eqref{est-3}`, and `\eqref{est-4}`**:
for `k = bisectionSteps vbar ε` and `u - l = 2π / 2^k` with `0 ≤ vOpt ≤ vbar ≤ vOpt + ε / 2` and
`0 < ε`, `checkZ` has squared norm `vbar`, `hatZ` has squared norm `≤ vbar + ε / 2 ≤ vOpt + ε`,
both `checkZ` and `hatZ` lie on the tangent line `{z | checkZ.1 * z.1 + checkZ.2 * z.2 = vbar}`,
and every `ξ ∈ segment ℝ checkZ hatZ` satisfies `vbar ≤ ξ.1 ^ 2 + ξ.2 ^ 2 ≤ vOpt + ε`. -/
theorem norm_sq_le_on_segment_checkZ_hatZ {vOpt vbar ε l u : ℝ}
    (hvOpt : 0 ≤ vOpt) (hε : 0 < ε) (hle1 : vOpt ≤ vbar) (hle2 : vbar ≤ vOpt + ε / 2)
    (hdiff : u - l = 2 * Real.pi / 2 ^ bisectionSteps vbar ε) :
    let k := bisectionSteps vbar ε
    let cz := checkZ vbar u
    let hz := hatZ vbar k l
    cz.1 ^ 2 + cz.2 ^ 2 = vbar ∧
      hz.1 ^ 2 + hz.2 ^ 2 ≤ vbar + ε / 2 ∧
      vbar + ε / 2 ≤ vOpt + ε ∧
      cz.1 * cz.1 + cz.2 * cz.2 = vbar ∧
      cz.1 * hz.1 + cz.2 * hz.2 = vbar ∧
      ∀ ξ ∈ segment ℝ cz hz, vbar ≤ ξ.1 ^ 2 + ξ.2 ^ 2 ∧ ξ.1 ^ 2 + ξ.2 ^ 2 ≤ vOpt + ε := by
  intro k cz hz
  have hvbar : 0 ≤ vbar := hvOpt.trans hle1
  obtain ⟨_, _, hcos_pos, hcos_ge⟩ := bisectionSteps_spec hvbar hε
  have hcz_sq : cz.1 ^ 2 + cz.2 ^ 2 = vbar := checkZ_normSq hvbar u
  have hhz_eq : hz.1 ^ 2 + hz.2 ^ 2 = vbar / Real.cos (2 * Real.pi / 2 ^ k) ^ 2 :=
    hatZ_normSq hvbar k l
  have hcos_sq_pos : 0 < Real.cos (2 * Real.pi / 2 ^ k) ^ 2 := sq_pos_of_pos hcos_pos
  have hhz_ge : vbar ≤ hz.1 ^ 2 + hz.2 ^ 2 := by
    rw [hhz_eq, le_div_iff₀ hcos_sq_pos]
    nlinarith [Real.cos_sq_le_one (2 * Real.pi / (2 : ℝ) ^ k)]
  have hhz_le : hz.1 ^ 2 + hz.2 ^ 2 ≤ vbar + ε / 2 := by
    rw [hhz_eq, div_le_iff₀ hcos_sq_pos]
    have hden_pos : 0 < vbar + ε / 2 := by linarith
    have hsq_le : vbar / (vbar + ε / 2) ≤ Real.cos (2 * Real.pi / 2 ^ k) ^ 2 := by
      have h1 := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hcos_ge 2
      rwa [div_pow, Real.sq_sqrt hvbar, Real.sq_sqrt hden_pos.le] at h1
    rw [div_le_iff₀ hden_pos] at hsq_le; linarith
  have hdot_hz : cz.1 * hz.1 + cz.2 * hz.2 = vbar := checkZ_dot_hatZ hvbar hcos_pos.ne' hdiff
  refine ⟨hcz_sq, hhz_le, by linarith, by simpa [sq] using hcz_sq, hdot_hz, fun ξ hξ ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hξ
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hexp :
      (a * cz.1 + b * hz.1) ^ 2 + (a * cz.2 + b * hz.2) ^ 2 =
        (a ^ 2 + 2 * a * b) * (cz.1 ^ 2 + cz.2 ^ 2) +
          2 * a * b * (cz.1 * hz.1 + cz.2 * hz.2 - (cz.1 ^ 2 + cz.2 ^ 2)) +
          b ^ 2 * (hz.1 ^ 2 + hz.2 ^ 2) := by ring
  rw [hexp, hcz_sq, hdot_hz, sub_self, mul_zero, add_zero]
  have hab_nn : 0 ≤ a ^ 2 + 2 * a * b := by positivity
  have hb_nn : 0 ≤ b ^ 2 := sq_nonneg b
  have hsq_id : a ^ 2 + 2 * a * b + b ^ 2 = 1 := by linear_combination (a + b + 1) * hab
  constructor
  · calc
      vbar = (a ^ 2 + 2 * a * b) * vbar + b ^ 2 * vbar := by linear_combination -vbar * hsq_id
      _ ≤ (a ^ 2 + 2 * a * b) * vbar + b ^ 2 * (hz.1 ^ 2 + hz.2 ^ 2) := by gcongr
  · calc
      (a ^ 2 + 2 * a * b) * vbar + b ^ 2 * (hz.1 ^ 2 + hz.2 ^ 2)
        ≤ (a ^ 2 + 2 * a * b) * (vbar + ε / 2) + b ^ 2 * (vbar + ε / 2) := by gcongr; linarith
      _ = vbar + ε / 2 := by linear_combination (vbar + ε / 2) * hsq_id
      _ ≤ vOpt + ε := by linarith

end BisectionSetup

end Papers.arxiv_2012_10327
