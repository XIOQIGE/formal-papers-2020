module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Kumar Das, "New multi-hump exact
   solitons of a coupled Korteweg-de-Vries system with conformable derivative describing shallow
   water waves via RCAM", arXiv:2011.01471, https://arxiv.org/abs/2011.01471v1, DOI:
   https://doi.org/10.1088/1402-4896/abb738. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_01471.Defs
public import Papers.arxiv_2011_01471.ConformableProperties
public import Papers.arxiv_2011_01471.Boundedness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Multi-Hump Soliton Verification and Theorems 5.1 & 5.2 (`arXiv:2011.01471`)

Verifies under standard Lean axioms that the closed-form multi-hump soliton solutions
`(solU, solV)` (-) solve the reduced third-order coupled ODE
system, that the corresponding conformable traveling-wave profiles
`(solUWave, solVWave)` solve the coupled conformable KdV PDE system, and
packages the complete headline statements of Theorems 5.1 and 5.2,
including the classical Hirota-Satsuma specialization at `α = β = 1`:

1. **Hirota bilinear representation and abstract ODE criterion**: expresses `solUNum` as the
   second-order Hirota bilinear form of `solQ`, proves the exact first-integral identity
   (`hirota_first_integral_eq`), derives the first reduced ODE by differentiating the first
   Hirota bilinear identity (`hirota_first_ode_of_bilinear`), and proves the exact second-ODE
   bilinear identity (`hirota_second_ode_eq`).
2. **Exact bilinear verification for `(solQ, solVNum)`**: verifies both Hirota bilinear
   identities identically on `ℝ`, yielding pointwise solutions of `SolvesReducedKdVODEAt` and
   `SolvesCoupledConformableKdVAt` wherever `solQ ≠ 0`.
3. **Packaged Theorems 5.1 and 5.2**: combines exact PDE/ODE verification with global
   non-vanishing, boundedness, and homoclinic decay from `Boundedness.lean`.
-/

namespace Papers.arxiv_2011_01471

public section

open Filter Set Topology
open scoped ContDiff

/-! ### 1. Exponential-Sum Smoothness and Iterated Derivatives -/

private lemma hasDerivAt_exp_mul (r x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (r * x)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ r * s) r x := by
    simpa using (hasDerivAt_id x).const_mul r
  simpa [mul_comm] using h1.exp

private lemma contDiff_four_exp (A0 A1 A2 A3 r1 r2 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun s : ℝ ↦
      A0 + A1 * Real.exp (r1 * s) + A2 * Real.exp (r2 * s) +
        A3 * Real.exp ((r1 + r2) * s)) := by
  fun_prop

private lemma contDiff_two_exp (C1 C2 s1 s2 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun s : ℝ ↦
      C1 * Real.exp (s1 * s) + C2 * Real.exp (s2 * s)) := by
  fun_prop

private lemma iteratedDeriv_four_exp (A0 A1 A2 A3 r1 r2 : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      iteratedDeriv n (fun s : ℝ ↦
        A0 + A1 * Real.exp (r1 * s) + A2 * Real.exp (r2 * s) +
          A3 * Real.exp ((r1 + r2) * s)) =
      fun s : ℝ ↦
        A1 * r1 ^ n * Real.exp (r1 * s) + A2 * r2 ^ n * Real.exp (r2 * s) +
          A3 * (r1 + r2) ^ n * Real.exp ((r1 + r2) * s)
  | 0, h => by omega
  | 1, _ => by
    ext x
    rw [iteratedDeriv_one]
    have h0 : HasDerivAt (fun _ : ℝ ↦ A0) 0 x := hasDerivAt_const x A0
    have h1 := (hasDerivAt_exp_mul r1 x).const_mul A1
    have h2 := (hasDerivAt_exp_mul r2 x).const_mul A2
    have h3 := (hasDerivAt_exp_mul (r1 + r2) x).const_mul A3
    rw [(((h0.fun_add h1).fun_add h2).fun_add h3).deriv]
    ring
  | n + 2, _ => by
    rw [iteratedDeriv_succ, iteratedDeriv_four_exp A0 A1 A2 A3 r1 r2 (n + 1) (by omega)]
    ext x
    have h1 := (hasDerivAt_exp_mul r1 x).const_mul (A1 * r1 ^ (n + 1))
    have h2 := (hasDerivAt_exp_mul r2 x).const_mul (A2 * r2 ^ (n + 1))
    have h3 := (hasDerivAt_exp_mul (r1 + r2) x).const_mul (A3 * (r1 + r2) ^ (n + 1))
    rw [((h1.fun_add h2).fun_add h3).deriv]
    ring

private lemma iteratedDeriv_two_exp (C1 C2 s1 s2 : ℝ) :
    ∀ n : ℕ,
      iteratedDeriv n (fun s : ℝ ↦ C1 * Real.exp (s1 * s) + C2 * Real.exp (s2 * s)) =
      fun s : ℝ ↦
        C1 * s1 ^ n * Real.exp (s1 * s) + C2 * s2 ^ n * Real.exp (s2 * s)
  | 0 => by ext x; simp
  | n + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_two_exp C1 C2 s1 s2 n]
    ext x
    have h1 := (hasDerivAt_exp_mul s1 x).const_mul (C1 * s1 ^ n)
    have h2 := (hasDerivAt_exp_mul s2 x).const_mul (C2 * s2 ^ n)
    rw [(h1.fun_add h2).deriv]
    ring

private lemma deriv_four_exp (A0 A1 A2 A3 r1 r2 : ℝ) :
    deriv (fun s : ℝ ↦
      A0 + A1 * Real.exp (r1 * s) + A2 * Real.exp (r2 * s) + A3 * Real.exp ((r1 + r2) * s)) =
    fun s : ℝ ↦
      A1 * r1 ^ 1 * Real.exp (r1 * s) + A2 * r2 ^ 1 * Real.exp (r2 * s) +
        A3 * (r1 + r2) ^ 1 * Real.exp ((r1 + r2) * s) := by
  rw [← iteratedDeriv_one]
  exact iteratedDeriv_four_exp A0 A1 A2 A3 r1 r2 1 le_rfl

private lemma deriv_two_exp (C1 C2 s1 s2 : ℝ) :
    deriv (fun s : ℝ ↦ C1 * Real.exp (s1 * s) + C2 * Real.exp (s2 * s)) =
    fun s : ℝ ↦ C1 * s1 ^ 1 * Real.exp (s1 * s) + C2 * s2 ^ 1 * Real.exp (s2 * s) := by
  rw [← iteratedDeriv_one]
  exact iteratedDeriv_two_exp C1 C2 s1 s2 1

private lemma solQ_eq_four_exp (a b k c1 c2 l1 l2 : ℝ) :
    solQ a b k c1 c2 l1 l2 = fun s : ℝ ↦
      16 * a * k ^ 6 * l1 ^ 2 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 +
      (8 * a * c1 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3) *
        Real.exp (l1 * s) +
      (-(2 * b * c2 ^ 2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2)) *
        Real.exp ((2 * l2) * s) +
      (-(b * c1 * c2 ^ 2 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2)) *
        Real.exp ((l1 + 2 * l2) * s) := by
  ext s
  rw [solQ_def]
  have hexp : Real.exp ((l1 + 2 * l2) * s) = Real.exp (2 * l2 * s) * Real.exp (l1 * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  ring

private lemma solVNum_eq_two_exp (a k c1 c2 l1 l2 : ℝ) :
    solVNum a k c1 c2 l1 l2 = fun s : ℝ ↦
      (8 * a * c1 * c2 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) * (l1 + 2 * l2) ^ 2 *
          (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2)) * Real.exp ((l1 + l2) * s) +
      (16 * a * c2 * k ^ 6 * l1 ^ 2 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) * (l1 + 2 * l2) ^ 2 *
          (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2)) * Real.exp (l2 * s) := by
  ext s
  rw [solVNum_def]
  have hexp : Real.exp ((l1 + l2) * s) = Real.exp (l2 * s) * Real.exp (l1 * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  ring

private lemma contDiff_solQ (a b k c1 c2 l1 l2 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (solQ a b k c1 c2 l1 l2) := by
  rw [solQ_eq_four_exp]
  exact contDiff_four_exp _ _ _ _ _ _

private lemma contDiff_solVNum (a k c1 c2 l1 l2 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (solVNum a k c1 c2 l1 l2) := by
  rw [solVNum_eq_two_exp]
  exact contDiff_two_exp _ _ _ _

/-! ### 2. Abstract Hirota Bilinear Identities for Exponential Sums -/

private lemma hirotaD2_four_exp (A0 A1 A2 A3 r1 r2 ξ : ℝ) :
    let Q : ℝ → ℝ := fun s ↦
      A0 + A1 * Real.exp (r1 * s) + A2 * Real.exp (r2 * s) + A3 * Real.exp ((r1 + r2) * s)
    iteratedDeriv 2 Q ξ * Q ξ - (deriv Q ξ) ^ 2 =
      A0 * A1 * r1 ^ 2 * Real.exp (r1 * ξ) +
      A0 * A2 * r2 ^ 2 * Real.exp (r2 * ξ) +
      (A0 * A3 * (r1 + r2) ^ 2 + A1 * A2 * (r1 - r2) ^ 2) *
        Real.exp (r1 * ξ) * Real.exp (r2 * ξ) +
      A1 * A3 * r2 ^ 2 * (Real.exp (r1 * ξ)) ^ 2 * Real.exp (r2 * ξ) +
      A2 * A3 * r1 ^ 2 * Real.exp (r1 * ξ) * (Real.exp (r2 * ξ)) ^ 2 := by
  intro Q
  have h1 := congrFun (deriv_four_exp A0 A1 A2 A3 r1 r2) ξ
  have h2 := congrFun (iteratedDeriv_four_exp A0 A1 A2 A3 r1 r2 2 (by omega)) ξ
  have hexp : Real.exp ((r1 + r2) * ξ) = Real.exp (r1 * ξ) * Real.exp (r2 * ξ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]
  dsimp only [Q]
  rw [hexp]
  ring

private lemma hirotaD4_four_exp (A0 A1 A2 A3 r1 r2 ξ : ℝ) :
    let Q : ℝ → ℝ := fun s ↦
      A0 + A1 * Real.exp (r1 * s) + A2 * Real.exp (r2 * s) + A3 * Real.exp ((r1 + r2) * s)
    iteratedDeriv 4 Q ξ * Q ξ - 4 * iteratedDeriv 3 Q ξ * deriv Q ξ +
        3 * (iteratedDeriv 2 Q ξ) ^ 2 -
        r1 ^ 2 * (iteratedDeriv 2 Q ξ * Q ξ - (deriv Q ξ) ^ 2) =
      A0 * A2 * r2 ^ 2 * (r2 ^ 2 - r1 ^ 2) * Real.exp (r2 * ξ) +
      (A0 * A3 * (r1 + r2) ^ 2 * ((r1 + r2) ^ 2 - r1 ^ 2) +
          A1 * A2 * (r1 - r2) ^ 2 * ((r1 - r2) ^ 2 - r1 ^ 2)) *
        Real.exp (r1 * ξ) * Real.exp (r2 * ξ) +
      A1 * A3 * r2 ^ 2 * (r2 ^ 2 - r1 ^ 2) *
        (Real.exp (r1 * ξ)) ^ 2 * Real.exp (r2 * ξ) := by
  intro Q
  have h1 := congrFun (deriv_four_exp A0 A1 A2 A3 r1 r2) ξ
  have h2 := congrFun (iteratedDeriv_four_exp A0 A1 A2 A3 r1 r2 2 (by omega)) ξ
  have h3 := congrFun (iteratedDeriv_four_exp A0 A1 A2 A3 r1 r2 3 (by omega)) ξ
  have h4 := congrFun (iteratedDeriv_four_exp A0 A1 A2 A3 r1 r2 4 (by omega)) ξ
  have hexp : Real.exp ((r1 + r2) * ξ) = Real.exp (r1 * ξ) * Real.exp (r2 * ξ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3, h4]
  dsimp only [Q]
  rw [hexp]
  ring

private lemma hirotaD3_two_four_exp (A0 A1 A2 A3 C1 C2 l1 l2 ξ : ℝ) :
    let Q : ℝ → ℝ := fun s ↦
      A0 + A1 * Real.exp (l1 * s) + A2 * Real.exp ((2 * l2) * s) +
        A3 * Real.exp ((l1 + 2 * l2) * s)
    let P : ℝ → ℝ := fun s ↦
      C1 * Real.exp ((l1 + l2) * s) + C2 * Real.exp (l2 * s)
    (iteratedDeriv 3 P ξ * Q ξ - 3 * iteratedDeriv 2 P ξ * deriv Q ξ +
        3 * deriv P ξ * iteratedDeriv 2 Q ξ - P ξ * iteratedDeriv 3 Q ξ) -
      l2 ^ 2 * (deriv P ξ * Q ξ - P ξ * deriv Q ξ) =
      (C1 * A0 * ((l1 + l2) ^ 3 - l2 ^ 2 * (l1 + l2)) +
          C2 * A1 * ((l2 - l1) ^ 3 - l2 ^ 2 * (l2 - l1))) *
        Real.exp (l1 * ξ) * Real.exp (l2 * ξ) +
      (C1 * A2 * ((l1 - l2) ^ 3 - l2 ^ 2 * (l1 - l2)) +
          C2 * A3 * ((-(l1 + l2)) ^ 3 - l2 ^ 2 * (-(l1 + l2)))) *
        Real.exp (l1 * ξ) * (Real.exp (l2 * ξ)) ^ 3 := by
  intro Q P
  have hQ1 := congrFun (deriv_four_exp A0 A1 A2 A3 l1 (2 * l2)) ξ
  have hQ2 := congrFun (iteratedDeriv_four_exp A0 A1 A2 A3 l1 (2 * l2) 2 (by omega)) ξ
  have hQ3 := congrFun (iteratedDeriv_four_exp A0 A1 A2 A3 l1 (2 * l2) 3 (by omega)) ξ
  have hP1 := congrFun (deriv_two_exp C1 C2 (l1 + l2) l2) ξ
  have hP2 := congrFun (iteratedDeriv_two_exp C1 C2 (l1 + l2) l2 2) ξ
  have hP3 := congrFun (iteratedDeriv_two_exp C1 C2 (l1 + l2) l2 3) ξ
  have hexp2 : Real.exp ((2 * l2) * ξ) = (Real.exp (l2 * ξ)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp12 : Real.exp ((l1 + l2) * ξ) = Real.exp (l1 * ξ) * Real.exp (l2 * ξ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp122 : Real.exp ((l1 + 2 * l2) * ξ) = Real.exp (l1 * ξ) * (Real.exp (l2 * ξ)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hQ1, hQ2, hQ3, hP1, hP2, hP3]
  dsimp only [Q, P]
  rw [hexp2, hexp12, hexp122]
  ring

/-! ### 3. Hirota Bilinear Representation and Abstract ODE Criterion -/

/-- Exact Hirota bilinear representation of `solUNum` in terms of `solQ`:
`solUNum = 2 k^2 (Q'' Q - (Q')^2)` identically on `ℝ`. -/
theorem solUNum_eq_hirota (a b k c1 c2 l1 l2 ξ : ℝ) :
    solUNum a b k c1 c2 l1 l2 ξ =
      2 * k ^ 2 *
        (iteratedDeriv 2 (solQ a b k c1 c2 l1 l2) ξ * solQ a b k c1 c2 l1 l2 ξ -
          (deriv (solQ a b k c1 c2 l1 l2) ξ) ^ 2) := by
  rw [solQ_eq_four_exp, hirotaD2_four_exp, solUNum_def]
  have hexp12 : Real.exp ((l1 + 2 * l2) * ξ) = Real.exp (l1 * ξ) * Real.exp (2 * l2 * ξ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp212 : Real.exp (2 * (l1 + l2) * ξ) =
      (Real.exp (l1 * ξ)) ^ 2 * Real.exp (2 * l2 * ξ) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp14 : Real.exp ((l1 + 4 * l2) * ξ) =
      Real.exp (l1 * ξ) * (Real.exp (2 * l2 * ξ)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hexp12, hexp212, hexp14]
  ring

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {n : ℕ∞ω} {k : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hk : (k : ℕ∞ω) < n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.differentiableAt.comp x
    (hf.differentiableAt_iteratedFDeriv hk)).hasDerivAt

private lemma hasDerivAt_self_of_contDiffAt {f : ℝ → ℝ} {n : ℕ∞ω} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : n ≠ 0) : HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt hn).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiffAt {f : ℝ → ℝ} {n : ℕ∞ω} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 1 < n) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiffAt hf (k := 1) hn

private lemma hasDerivAt_hirotaU {Q : ℝ → ℝ} {k s : ℝ}
    (hQ : ContDiffAt ℝ 3 Q s) (hQ0 : Q s ≠ 0) :
    HasDerivAt
      (fun r ↦ 2 * k ^ 2 * (iteratedDeriv 2 Q r * Q r - (deriv Q r) ^ 2) / (Q r) ^ 2)
      (2 * k ^ 2 *
        (iteratedDeriv 3 Q s * (Q s) ^ 2 - 3 * iteratedDeriv 2 Q s * deriv Q s * Q s +
          2 * (deriv Q s) ^ 3) / (Q s) ^ 3) s := by
  have h0 := hasDerivAt_self_of_contDiffAt hQ (by norm_num)
  have h1 := hasDerivAt_deriv_of_contDiffAt hQ (by norm_num)
  have h2 := hasDerivAt_iteratedDeriv_of_contDiffAt hQ (k := 2) (by norm_num)
  have hdiv := (((h2.mul h0).sub (h1.pow 2)).const_mul (2 * k ^ 2)).div
    (h0.pow 2) (pow_ne_zero 2 hQ0)
  convert hdiv using 1
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp [hQ0]; ring

private lemma hasDerivAt_hirotaU_deriv {Q : ℝ → ℝ} {k s : ℝ}
    (hQ : ContDiffAt ℝ 4 Q s) (hQ0 : Q s ≠ 0) :
    HasDerivAt
      (fun r ↦ 2 * k ^ 2 *
        (iteratedDeriv 3 Q r * (Q r) ^ 2 - 3 * iteratedDeriv 2 Q r * deriv Q r * Q r +
          2 * (deriv Q r) ^ 3) / (Q r) ^ 3)
      (2 * k ^ 2 *
        (iteratedDeriv 4 Q s * (Q s) ^ 3 - 4 * iteratedDeriv 3 Q s * deriv Q s * (Q s) ^ 2 -
          3 * (iteratedDeriv 2 Q s) ^ 2 * (Q s) ^ 2 +
          12 * iteratedDeriv 2 Q s * (deriv Q s) ^ 2 * Q s -
          6 * (deriv Q s) ^ 4) / (Q s) ^ 4) s := by
  have h0 := hasDerivAt_self_of_contDiffAt hQ (by norm_num)
  have h1 := hasDerivAt_deriv_of_contDiffAt hQ (by norm_num)
  have h2 := hasDerivAt_iteratedDeriv_of_contDiffAt hQ (k := 2) (by norm_num)
  have h3 := hasDerivAt_iteratedDeriv_of_contDiffAt hQ (k := 3) (by norm_num)
  have hdiv :=
    ((((h3.mul (h0.pow 2)).sub (((h2.const_mul 3).mul h1).mul h0)).add
      ((h1.pow 3).const_mul 2)).const_mul (2 * k ^ 2)).div (h0.pow 3) (pow_ne_zero 3 hQ0)
  convert hdiv using 1
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  field_simp [hQ0]; ring

/-- Abstract Hirota first-integral identity: for any `C^4` function `Q` non-vanishing at `ξ` and
any `P`, `U = 2 k^2 (Q'' Q - (Q')^2) / Q^2` and `V = P / Q` satisfy the exact first-integral
identity relating `U'' - l1^2 U + (3 / k^2) U^2 - (b / (a k^2)) V^2` to the first Hirota
bilinear operator. -/
theorem hirota_first_integral_eq {Q P : ℝ → ℝ} {a b k l1 ξ : ℝ}
    (hQ : ContDiffAt ℝ 4 Q ξ) (hQ0 : Q ξ ≠ 0) (ha : a ≠ 0) (hk : k ≠ 0) :
    let U : ℝ → ℝ :=
      fun s ↦ 2 * k ^ 2 * (iteratedDeriv 2 Q s * Q s - (deriv Q s) ^ 2) / (Q s) ^ 2
    let V : ℝ → ℝ := fun s ↦ P s / Q s
    iteratedDeriv 2 U ξ - l1 ^ 2 * U ξ + (3 / k ^ 2) * (U ξ) ^ 2 -
        (b / (a * k ^ 2)) * (V ξ) ^ 2 =
      (2 * a * k ^ 4 *
          (iteratedDeriv 4 Q ξ * Q ξ - 4 * iteratedDeriv 3 Q ξ * deriv Q ξ +
            3 * (iteratedDeriv 2 Q ξ) ^ 2 -
            l1 ^ 2 * (iteratedDeriv 2 Q ξ * Q ξ - (deriv Q ξ) ^ 2)) -
        b * (P ξ) ^ 2) / (a * k ^ 2 * (Q ξ) ^ 2) := by
  intro U V
  have hQev : ∀ᶠ s in 𝓝 ξ, ContDiffAt ℝ 4 Q s := hQ.eventually (by simp)
  have hQ0ev : ∀ᶠ s in 𝓝 ξ, Q s ≠ 0 := hQ.continuousAt.eventually_ne hQ0
  have hdU : deriv U =ᶠ[𝓝 ξ]
      fun s ↦ 2 * k ^ 2 *
        (iteratedDeriv 3 Q s * (Q s) ^ 2 - 3 * iteratedDeriv 2 Q s * deriv Q s * Q s +
          2 * (deriv Q s) ^ 3) / (Q s) ^ 3 := by
    filter_upwards [hQev, hQ0ev] with s hs hs0
    exact (hasDerivAt_hirotaU (hs.of_le (by norm_num)) hs0).deriv
  have hU2 : iteratedDeriv 2 U ξ =
      2 * k ^ 2 *
        (iteratedDeriv 4 Q ξ * (Q ξ) ^ 3 - 4 * iteratedDeriv 3 Q ξ * deriv Q ξ * (Q ξ) ^ 2 -
          3 * (iteratedDeriv 2 Q ξ) ^ 2 * (Q ξ) ^ 2 +
          12 * iteratedDeriv 2 Q ξ * (deriv Q ξ) ^ 2 * Q ξ -
          6 * (deriv Q ξ) ^ 4) / (Q ξ) ^ 4 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdU.deriv_eq]
    exact (hasDerivAt_hirotaU_deriv hQ hQ0).deriv
  rw [hU2]
  dsimp only [U, V]
  field_simp [ha, hk, hQ0]; ring

/-- Abstract first ODE criterion: if `Q` is `C^5` and non-vanishing at `ξ`, `P` is `C^1` at `ξ`,
and the first Hirota bilinear identity holds on a neighborhood of `ξ`, then
`U = 2 k^2 (Q'' Q - (Q')^2) / Q^2` and `V = P / Q` satisfy the first equation of the reduced
coupled KdV ODE at `ξ`. -/
theorem hirota_first_ode_of_bilinear {Q P : ℝ → ℝ} {a b k l1 ξ : ℝ}
    (hQ : ContDiffAt ℝ 5 Q ξ) (hP : ContDiffAt ℝ 1 P ξ)
    (hQ0 : Q ξ ≠ 0) (ha : a ≠ 0) (hk : k ≠ 0)
    (hbil : ∀ᶠ s in 𝓝 ξ,
      2 * a * k ^ 4 *
          (iteratedDeriv 4 Q s * Q s - 4 * iteratedDeriv 3 Q s * deriv Q s +
            3 * (iteratedDeriv 2 Q s) ^ 2 -
            l1 ^ 2 * (iteratedDeriv 2 Q s * Q s - (deriv Q s) ^ 2)) =
        b * (P s) ^ 2) :
    let U : ℝ → ℝ :=
      fun s ↦ 2 * k ^ 2 * (iteratedDeriv 2 Q s * Q s - (deriv Q s) ^ 2) / (Q s) ^ 2
    let V : ℝ → ℝ := fun s ↦ P s / Q s
    iteratedDeriv 3 U ξ - l1 ^ 2 * deriv U ξ + (6 / k ^ 2) * U ξ * deriv U ξ -
        (2 * b / (a * k ^ 2)) * V ξ * deriv V ξ = 0 := by
  intro U V
  let F : ℝ → ℝ := fun s ↦
    iteratedDeriv 2 U s - l1 ^ 2 * U s + (3 / k ^ 2) * (U s) ^ 2 -
      (b / (a * k ^ 2)) * (V s) ^ 2
  have hQev : ∀ᶠ s in 𝓝 ξ, ContDiffAt ℝ 5 Q s := hQ.eventually (by simp)
  have hQ0ev : ∀ᶠ s in 𝓝 ξ, Q s ≠ 0 := hQ.continuousAt.eventually_ne hQ0
  have hFzero : F =ᶠ[𝓝 ξ] (fun _ : ℝ ↦ (0 : ℝ)) := by
    filter_upwards [hQev, hQ0ev, hbil] with s hs hs0 hbs
    dsimp only [F]
    rw [hirota_first_integral_eq (hs.of_le (by norm_num)) hs0 ha hk, hbs, sub_self, zero_div]
  have hdF0 : deriv F ξ = 0 := by rw [hFzero.deriv_eq, deriv_const]
  have hQ1_c4 : ContDiffAt ℝ 4 (deriv Q) ξ := hQ.derivWithin (by norm_num)
  have hQ2_c3 : ContDiffAt ℝ 3 (iteratedDeriv 2 Q) ξ := by
    have heq : iteratedDeriv 2 Q = deriv (deriv Q) := by
      ext s; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq]
    exact hQ1_c4.derivWithin (by norm_num)
  have hU_c3 : ContDiffAt ℝ 3 U ξ :=
    ((contDiffAt_const.mul ((hQ2_c3.mul (hQ.of_le (by norm_num))).sub
      ((hQ1_c4.of_le (by norm_num)).pow 2))).div
      ((hQ.of_le (by norm_num)).pow 2) (pow_ne_zero 2 hQ0))
  have hdU : HasDerivAt U (deriv U ξ) ξ := (hU_c3.differentiableAt (by simp)).hasDerivAt
  have hdU2 : HasDerivAt (iteratedDeriv 2 U) (iteratedDeriv 3 U ξ) ξ :=
    hasDerivAt_iteratedDeriv_of_contDiffAt hU_c3 (k := 2) (by norm_num)
  have hdV : HasDerivAt V (deriv V ξ) ξ :=
    ((hP.div (hQ.of_le (by norm_num)) hQ0).differentiableAt (by simp)).hasDerivAt
  have hFderiv : HasDerivAt F
      (iteratedDeriv 3 U ξ - l1 ^ 2 * deriv U ξ + (6 / k ^ 2) * U ξ * deriv U ξ -
        (2 * b / (a * k ^ 2)) * V ξ * deriv V ξ) ξ := by
    convert ((hdU2.sub (hdU.const_mul (l1 ^ 2))).add
      ((hdU.pow 2).const_mul (3 / k ^ 2))).sub ((hdV.pow 2).const_mul (b / (a * k ^ 2))) using 1
    ring
  rw [← hFderiv.deriv, hdF0]

private lemma hasDerivAt_div_two {P Q : ℝ → ℝ} {s : ℝ}
    (hQ : ContDiffAt ℝ 2 Q s) (hP : ContDiffAt ℝ 2 P s) (hQ0 : Q s ≠ 0) :
    HasDerivAt (fun r ↦ (deriv P r * Q r - P r * deriv Q r) / (Q r) ^ 2)
      ((iteratedDeriv 2 P s * (Q s) ^ 2 - P s * iteratedDeriv 2 Q s * Q s -
          2 * deriv P s * Q s * deriv Q s + 2 * P s * (deriv Q s) ^ 2) / (Q s) ^ 3) s := by
  have h0P := hasDerivAt_self_of_contDiffAt hP (by norm_num)
  have h1P := hasDerivAt_deriv_of_contDiffAt hP (by norm_num)
  have h0Q := hasDerivAt_self_of_contDiffAt hQ (by norm_num)
  have h1Q := hasDerivAt_deriv_of_contDiffAt hQ (by norm_num)
  have hdiv := ((h1P.mul h0Q).sub (h0P.mul h1Q)).div (h0Q.pow 2) (pow_ne_zero 2 hQ0)
  convert hdiv using 1
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp [hQ0]; ring

private lemma hasDerivAt_div_three {P Q : ℝ → ℝ} {s : ℝ}
    (hQ : ContDiffAt ℝ 3 Q s) (hP : ContDiffAt ℝ 3 P s) (hQ0 : Q s ≠ 0) :
    HasDerivAt
      (fun r ↦
        (iteratedDeriv 2 P r * (Q r) ^ 2 - P r * iteratedDeriv 2 Q r * Q r -
            2 * deriv P r * Q r * deriv Q r + 2 * P r * (deriv Q r) ^ 2) / (Q r) ^ 3)
      ((iteratedDeriv 3 P s * (Q s) ^ 3 - 3 * iteratedDeriv 2 P s * deriv Q s * (Q s) ^ 2 -
          3 * deriv P s * iteratedDeriv 2 Q s * (Q s) ^ 2 -
          P s * iteratedDeriv 3 Q s * (Q s) ^ 2 +
          6 * P s * deriv Q s * iteratedDeriv 2 Q s * Q s +
          6 * deriv P s * (deriv Q s) ^ 2 * Q s -
          6 * P s * (deriv Q s) ^ 3) / (Q s) ^ 4) s := by
  have h0P := hasDerivAt_self_of_contDiffAt hP (by norm_num)
  have h1P := hasDerivAt_deriv_of_contDiffAt hP (by norm_num)
  have h2P := hasDerivAt_iteratedDeriv_of_contDiffAt hP (k := 2) (by norm_num)
  have h0Q := hasDerivAt_self_of_contDiffAt hQ (by norm_num)
  have h1Q := hasDerivAt_deriv_of_contDiffAt hQ (by norm_num)
  have h2Q := hasDerivAt_iteratedDeriv_of_contDiffAt hQ (k := 2) (by norm_num)
  have hdiv := ((((h2P.mul (h0Q.pow 2)).sub ((h0P.mul h2Q).mul h0Q)).sub
    (((h1P.const_mul 2).mul h0Q).mul h1Q)).add ((h0P.const_mul 2).mul (h1Q.pow 2))).div
    (h0Q.pow 3) (pow_ne_zero 3 hQ0)
  convert hdiv using 1
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  field_simp [hQ0]; ring

/-- Abstract second ODE Hirota bilinear identity: for any `C^3` functions `Q, P` with `Q ξ ≠ 0`
and `k ≠ 0`, `U = 2 k^2 (Q'' Q - (Q')^2) / Q^2` and `V = P / Q` satisfy the exact identity
relating `V''' - l2^2 V' + (3 / k^2) U V'` to the second Hirota bilinear operator. -/
theorem hirota_second_ode_eq {Q P : ℝ → ℝ} {k l2 ξ : ℝ}
    (hQ : ContDiffAt ℝ 3 Q ξ) (hP : ContDiffAt ℝ 3 P ξ)
    (hQ0 : Q ξ ≠ 0) (hk : k ≠ 0) :
    let U : ℝ → ℝ :=
      fun s ↦ 2 * k ^ 2 * (iteratedDeriv 2 Q s * Q s - (deriv Q s) ^ 2) / (Q s) ^ 2
    let V : ℝ → ℝ := fun s ↦ P s / Q s
    iteratedDeriv 3 V ξ - l2 ^ 2 * deriv V ξ + (3 / k ^ 2) * U ξ * deriv V ξ =
      ((iteratedDeriv 3 P ξ * Q ξ - 3 * iteratedDeriv 2 P ξ * deriv Q ξ +
          3 * deriv P ξ * iteratedDeriv 2 Q ξ - P ξ * iteratedDeriv 3 Q ξ) -
        l2 ^ 2 * (deriv P ξ * Q ξ - P ξ * deriv Q ξ)) / (Q ξ) ^ 2 := by
  intro U V
  have hQev : ∀ᶠ s in 𝓝 ξ, ContDiffAt ℝ 3 Q s := hQ.eventually (by simp)
  have hPev : ∀ᶠ s in 𝓝 ξ, ContDiffAt ℝ 3 P s := hP.eventually (by simp)
  have hQ0ev : ∀ᶠ s in 𝓝 ξ, Q s ≠ 0 := hQ.continuousAt.eventually_ne hQ0
  have hdV : deriv V =ᶠ[𝓝 ξ] fun s ↦ (deriv P s * Q s - P s * deriv Q s) / (Q s) ^ 2 := by
    filter_upwards [hQev, hPev, hQ0ev] with s hsQ hsP hs0
    exact ((hasDerivAt_self_of_contDiffAt hsP (by norm_num)).div
      (hasDerivAt_self_of_contDiffAt hsQ (by norm_num)) hs0).deriv
  have hdV2 : iteratedDeriv 2 V =ᶠ[𝓝 ξ]
      fun s ↦
        (iteratedDeriv 2 P s * (Q s) ^ 2 - P s * iteratedDeriv 2 Q s * Q s -
          2 * deriv P s * Q s * deriv Q s + 2 * P s * (deriv Q s) ^ 2) / (Q s) ^ 3 := by
    have hdV_ev : ∀ᶠ s in 𝓝 ξ,
        deriv V =ᶠ[𝓝 s] fun r ↦ (deriv P r * Q r - P r * deriv Q r) / (Q r) ^ 2 :=
      eventually_eventually_nhds.mpr hdV
    filter_upwards [hdV_ev, hQev, hPev, hQ0ev] with s hds hsQ hsP hs0
    rw [iteratedDeriv_succ, iteratedDeriv_one, hds.deriv_eq]
    exact (hasDerivAt_div_two (hsQ.of_le (by norm_num)) (hsP.of_le (by norm_num)) hs0).deriv
  have hV1 : deriv V ξ = (deriv P ξ * Q ξ - P ξ * deriv Q ξ) / (Q ξ) ^ 2 := hdV.self_of_nhds
  have hV3 : iteratedDeriv 3 V ξ =
      (iteratedDeriv 3 P ξ * (Q ξ) ^ 3 - 3 * iteratedDeriv 2 P ξ * deriv Q ξ * (Q ξ) ^ 2 -
          3 * deriv P ξ * iteratedDeriv 2 Q ξ * (Q ξ) ^ 2 -
          P ξ * iteratedDeriv 3 Q ξ * (Q ξ) ^ 2 +
          6 * P ξ * deriv Q ξ * iteratedDeriv 2 Q ξ * Q ξ +
          6 * deriv P ξ * (deriv Q ξ) ^ 2 * Q ξ -
          6 * P ξ * (deriv Q ξ) ^ 3) / (Q ξ) ^ 4 := by
    rw [iteratedDeriv_succ, hdV2.deriv_eq]
    exact (hasDerivAt_div_three hQ hP hQ0).deriv
  rw [hV3, hV1]
  dsimp only [U]
  field_simp [hk, hQ0]; ring

/-! ### 4. Exact Verification of `(solU, solV)` and `(solUWave, solVWave)` -/

/-- The first Hirota bilinear identity holds identically on `ℝ` for `Q = solQ` and
`P = solVNum`. -/
theorem solQ_solVNum_bilinear1 (a b k c1 c2 l1 l2 ξ : ℝ) :
    2 * a * k ^ 4 *
        (iteratedDeriv 4 (solQ a b k c1 c2 l1 l2) ξ * solQ a b k c1 c2 l1 l2 ξ -
          4 * iteratedDeriv 3 (solQ a b k c1 c2 l1 l2) ξ *
            deriv (solQ a b k c1 c2 l1 l2) ξ +
          3 * (iteratedDeriv 2 (solQ a b k c1 c2 l1 l2) ξ) ^ 2 -
          l1 ^ 2 *
            (iteratedDeriv 2 (solQ a b k c1 c2 l1 l2) ξ * solQ a b k c1 c2 l1 l2 ξ -
              (deriv (solQ a b k c1 c2 l1 l2) ξ) ^ 2)) =
      b * (solVNum a k c1 c2 l1 l2 ξ) ^ 2 := by
  rw [solQ_eq_four_exp, hirotaD4_four_exp, solVNum_eq_two_exp]
  dsimp only
  have hexp2 : Real.exp ((2 * l2) * ξ) = (Real.exp (l2 * ξ)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp12 : Real.exp ((l1 + l2) * ξ) = Real.exp (l1 * ξ) * Real.exp (l2 * ξ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp2, hexp12]
  ring

/-- The second Hirota bilinear identity holds identically on `ℝ` for `Q = solQ` and
`P = solVNum`. -/
theorem solQ_solVNum_bilinear2 (a b k c1 c2 l1 l2 ξ : ℝ) :
    (iteratedDeriv 3 (solVNum a k c1 c2 l1 l2) ξ * solQ a b k c1 c2 l1 l2 ξ -
      3 * iteratedDeriv 2 (solVNum a k c1 c2 l1 l2) ξ *
        deriv (solQ a b k c1 c2 l1 l2) ξ +
      3 * deriv (solVNum a k c1 c2 l1 l2) ξ *
        iteratedDeriv 2 (solQ a b k c1 c2 l1 l2) ξ -
      solVNum a k c1 c2 l1 l2 ξ *
        iteratedDeriv 3 (solQ a b k c1 c2 l1 l2) ξ) -
    l2 ^ 2 *
      (deriv (solVNum a k c1 c2 l1 l2) ξ * solQ a b k c1 c2 l1 l2 ξ -
        solVNum a k c1 c2 l1 l2 ξ * deriv (solQ a b k c1 c2 l1 l2) ξ) = 0 := by
  rw [solQ_eq_four_exp, solVNum_eq_two_exp, hirotaD3_two_four_exp]
  ring

private lemma solU_eq_hirota (a b k c1 c2 l1 l2 : ℝ) :
    solU a b k c1 c2 l1 l2 = fun s ↦
      2 * k ^ 2 *
        (iteratedDeriv 2 (solQ a b k c1 c2 l1 l2) s * solQ a b k c1 c2 l1 l2 s -
          (deriv (solQ a b k c1 c2 l1 l2) s) ^ 2) / (solQ a b k c1 c2 l1 l2 s) ^ 2 := by
  ext s; rw [solU_apply, solUNum_eq_hirota]

private lemma solV_eq_div (a b k c1 c2 l1 l2 : ℝ) :
    solV a b k c1 c2 l1 l2 = fun s ↦
      solVNum a k c1 c2 l1 l2 s / solQ a b k c1 c2 l1 l2 s := by
  ext s; exact solV_apply a b k c1 c2 l1 l2 s

/-- Exact ODE verification: wherever `solQ ≠ 0`, the closed-form functions `(solU, solV)`
solve the reduced third-order coupled KdV ODE system. -/
theorem solvesReducedKdVODEAt_solU_solV {a b k c1 c2 l1 l2 ξ : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hQ : solQ a b k c1 c2 l1 l2 ξ ≠ 0) :
    SolvesReducedKdVODEAt a b k l1 l2
      (solU a b k c1 c2 l1 l2) (solV a b k c1 c2 l1 l2) ξ := by
  rw [solvesReducedKdVODEAt_iff, solU_eq_hirota, solV_eq_div]
  have hQc : ContDiffAt ℝ (⊤ : ℕ∞ω) (solQ a b k c1 c2 l1 l2) ξ :=
    (contDiff_solQ a b k c1 c2 l1 l2).contDiffAt
  have hPc : ContDiffAt ℝ (⊤ : ℕ∞ω) (solVNum a k c1 c2 l1 l2) ξ :=
    (contDiff_solVNum a k c1 c2 l1 l2).contDiffAt
  exact ⟨hirota_first_ode_of_bilinear (hQc.of_le le_top) (hPc.of_le le_top) hQ ha hk
      (Filter.Eventually.of_forall (solQ_solVNum_bilinear1 a b k c1 c2 l1 l2)),
    by rw [hirota_second_ode_eq (hQc.of_le le_top) (hPc.of_le le_top) hQ hk,
      solQ_solVNum_bilinear2, zero_div]⟩

private lemma differentiableAt_solU {a b k c1 c2 l1 l2 ξ : ℝ}
    (hQ : solQ a b k c1 c2 l1 l2 ξ ≠ 0) :
    DifferentiableAt ℝ (solU a b k c1 c2 l1 l2) ξ := by
  rw [solU_eq_hirota]
  exact (hasDerivAt_hirotaU
    ((contDiff_solQ a b k c1 c2 l1 l2).contDiffAt.of_le le_top) hQ).differentiableAt

private lemma differentiableAt_solV {a b k c1 c2 l1 l2 ξ : ℝ}
    (hQ : solQ a b k c1 c2 l1 l2 ξ ≠ 0) :
    DifferentiableAt ℝ (solV a b k c1 c2 l1 l2) ξ := by
  rw [solV_eq_div]
  exact (((contDiff_solVNum a k c1 c2 l1 l2).contDiffAt.div
    (contDiff_solQ a b k c1 c2 l1 l2).contDiffAt hQ).differentiableAt (by simp))

/-- Exact PDE verification: wherever the denominator `solQ` does not vanish at the
traveling-wave coordinate `ξ(x, t)` with `x > 0` and `t > 0`, the traveling-wave profiles
`(solUWave, solVWave)` solve the coupled conformable KdV PDE system. -/
theorem solvesCoupledConformableKdVAt_solUWave_solVWave
    {a b c k c1 c2 α β ξ₀ x t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (hck : c * k ^ 3 < 0)
    (hx : 0 < x) (ht : 0 < t)
    (hQ : solQ a b k c1 c2 (lambda1 a c k) (lambda2 c k)
      (travelingWaveCoord k c α β ξ₀ x t) ≠ 0) :
    SolvesCoupledConformableKdVAt a b α β
      (solUWave a b c k c1 c2 α β ξ₀) (solVWave a b c k c1 c2 α β ξ₀) x t := by
  have hUw : solUWave a b c k c1 c2 α β ξ₀ =
      fun y s ↦ solU a b k c1 c2 (lambda1 a c k) (lambda2 c k)
        (travelingWaveCoord k c α β ξ₀ y s) := by
    ext y s; exact solUWave_apply a b c k c1 c2 α β ξ₀ y s
  have hVw : solVWave a b c k c1 c2 α β ξ₀ =
      fun y s ↦ solV a b k c1 c2 (lambda1 a c k) (lambda2 c k)
        (travelingWaveCoord k c α β ξ₀ y s) := by
    ext y s; exact solVWave_apply a b c k c1 c2 α β ξ₀ y s
  have hk : k ≠ 0 := fun hk0 ↦ by rw [hk0] at hck; norm_num at hck
  rw [hUw, hVw]
  exact (solvesCoupledConformableKdVAt_travelingWave_iff hα hβ ha hck hx ht
    (differentiableAt_solU hQ) (differentiableAt_solV hQ)).mpr
    (solvesReducedKdVODEAt_solU_solV ha.ne' hk hQ)

/-! ### 5. Packaged Headline Theorems 5.1 and 5.2 -/

private lemma odeBoundedCondition_ne_zero {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) : a ≠ 0 ∧ k ≠ 0 := by
  rw [odeBoundedCondition_iff] at h
  rcases h with ⟨-, -, -, hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, hs⟩ <;>
    rcases hs with ⟨-, -, ha, -, hk⟩ | ⟨-, -, ha, -, hk⟩ |
      ⟨-, -, ha, -, hk⟩ | ⟨-, -, ha, -, hk⟩ <;>
    exact ⟨ne_of_gt ha, by linarith⟩

/-- Global ODE solution, boundedness, and homoclinic decay: under any of the twelve ODE
boundedness parameter regimes in `ODEBoundedCondition`, `(solU, solV)` solves the reduced
coupled KdV ODE everywhere on `ℝ`, is globally bounded on `ℝ`, and vanishes homoclinically as
`ξ → ±∞`. -/
theorem theorem_5_1 {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    (∀ ξ : ℝ,
      SolvesReducedKdVODEAt a b k l1 l2
        (solU a b k c1 c2 l1 l2) (solV a b k c1 c2 l1 l2) ξ) ∧
    Bornology.IsBounded (Set.range (solU a b k c1 c2 l1 l2)) ∧
    Bornology.IsBounded (Set.range (solV a b k c1 c2 l1 l2)) ∧
    Filter.Tendsto (solU a b k c1 c2 l1 l2) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (solU a b k c1 c2 l1 l2) Filter.atBot (nhds 0) ∧
    Filter.Tendsto (solV a b k c1 c2 l1 l2) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (solV a b k c1 c2 l1 l2) Filter.atBot (nhds 0) := by
  obtain ⟨ha, hk⟩ := odeBoundedCondition_ne_zero h
  exact ⟨fun ξ ↦ solvesReducedKdVODEAt_solU_solV ha hk (solQ_ne_zero_of_odeBoundedCondition h ξ),
    isBounded_range_solU_of_odeBoundedCondition h,
    isBounded_range_solV_of_odeBoundedCondition h,
    tendsto_solU_atTop_zero h, tendsto_solU_atBot_zero h,
    tendsto_solV_atTop_zero h, tendsto_solV_atBot_zero h⟩

/-- Global PDE solution and boundedness: under any of the twelve PDE boundedness parameter
regimes in `PDEBoundedCondition` and conformable orders `0 < α, β ≤ 1`, `(solUWave, solVWave)`
solves the coupled conformable KdV PDE system at every `(x, t)` in the open first quadrant and is
globally bounded on `ℝ × ℝ`. -/
theorem theorem_5_2 {a b c k c1 c2 α β ξ₀ : ℝ}
    (h : PDEBoundedCondition a b c k c1 c2) :
    0 < α → α ≤ 1 → 0 < β → β ≤ 1 →
    (∀ x > 0, ∀ t > 0,
      SolvesCoupledConformableKdVAt a b α β
        (solUWave a b c k c1 c2 α β ξ₀) (solVWave a b c k c1 c2 α β ξ₀) x t) ∧
    Bornology.IsBounded
      (Set.range (fun p : ℝ × ℝ ↦ solUWave a b c k c1 c2 α β ξ₀ p.1 p.2)) ∧
    Bornology.IsBounded
      (Set.range (fun p : ℝ × ℝ ↦ solVWave a b c k c1 c2 α β ξ₀ p.1 p.2)) := by
  intro hα0 _ hβ0 _
  obtain ⟨ha, hck, -, -, -, -⟩ := pdeBoundedCondition_params h
  have hode := odeBoundedCondition_of_pdeBoundedCondition h
  exact ⟨fun x hx t ht ↦
      solvesCoupledConformableKdVAt_solUWave_solVWave hα0 hβ0 ha hck hx ht
        (solQ_ne_zero_of_odeBoundedCondition hode _),
    isBounded_range_solUWave_of_pdeBoundedCondition h,
    isBounded_range_solVWave_of_pdeBoundedCondition h⟩

/-- Classical Hirota-Satsuma specialization (`α = β = 1`): under `PDEBoundedCondition`,
`(solUWave, solVWave)` at `α = β = 1` solves the classical Hirota-Satsuma coupled KdV system at
every `(x, t)` with `x > 0, t > 0` and is globally bounded on `ℝ × ℝ`. -/
theorem theorem_5_2_classical {a b c k c1 c2 ξ₀ : ℝ}
    (h : PDEBoundedCondition a b c k c1 c2) :
    (∀ x > 0, ∀ t > 0,
      SolvesClassicalHirotaSatsumaAt a b
        (solUWave a b c k c1 c2 1 1 ξ₀) (solVWave a b c k c1 c2 1 1 ξ₀) x t) ∧
    Bornology.IsBounded
      (Set.range (fun p : ℝ × ℝ ↦ solUWave a b c k c1 c2 1 1 ξ₀ p.1 p.2)) ∧
    Bornology.IsBounded
      (Set.range (fun p : ℝ × ℝ ↦ solVWave a b c k c1 c2 1 1 ξ₀ p.1 p.2)) := by
  obtain ⟨hpde, hbu, hbv⟩ := theorem_5_2 (ξ₀ := ξ₀) h zero_lt_one le_rfl zero_lt_one le_rfl
  exact ⟨fun x hx t ht ↦
      (solvesCoupledConformableKdVAt_one_iff a b _ _ hx ht).mp (hpde x hx t ht),
    hbu, hbv⟩

end

end Papers.arxiv_2011_01471
