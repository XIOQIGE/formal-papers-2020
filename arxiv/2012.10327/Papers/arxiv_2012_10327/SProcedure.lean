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

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The New $\mathcal{S}$-Procedure, Counterexample, and Joint-Range Convexity

This module formalizes Section 2 of Huu-Quang Nguyen, Ruey-Lin Sheu, and Yong Xia, *Solving a new
type of quadratic optimization problem having a joint numerical range constraint*
(`arXiv:2012.10327`), under standard Lean axioms:

1. **Counterexample and Slater Repair for Theorem 1**:
   - `th1_counterexample_without_slater`: explicit 2-variable, 1-constraint counterexample showing
     that `(G₁) ↔ (G₂)` fails without a constraint qualification even when `{P, Q}` is linearly
     independent, `jointRange P p p₀ Q q q₀` is convex, and `bivarQuadMatrix 0 0 0` is positive
     semidefinite.
   - `sProcedure_iff_of_slater`: repaired equivalence `(G₁) ↔ (G₂)` under Slater strict
     feasibility, proved via Hahn–Banach separation and Yakubovich's inhomogeneous
     $\mathcal{S}$-lemma (`Matrix.sLemma_inhomog_iff`).
   - `sProcedure_iff_of_zero_constraints`: unconstrained equivalence `(G₁) ↔ (G₂)` when
     `a = b = c = 0` without needing Slater's condition.
2. **Flores-Bazán--Opazo Joint-Range Convexity**:
   - `jointRange_convex_of_linearIndependent`: convexity of `jointRange P p p₀ Q q q₀` whenever
     `P` and `Q` are symmetric and linearly independent, derived directly from
     `Matrix.convex_jointQuadRange`.
3. **Sharpness Examples 1 and 2**:
   - `example1_nonconvex_jointRange_counterexample` and `example2_nonconvex_obj_counterexample`:
     sharpness witnesses showing neither convexity of `jointRange` nor positive semidefiniteness of
     `bivarQuadMatrix` can be omitted.

## Source correspondence

- Section 2, Theorem 1: `th1_counterexample_without_slater`,
  `sProcedure_iff_of_slater`, `sProcedure_iff_of_zero_constraints`.
- Section 2, Theorem 2 (`\label{th001}`, quoting Flores-Bazán--Opazo Theorem 4.16):
  `jointRange_convex_of_linearIndependent`.
- Section 2, Examples 1–2:
  `example1_nonconvex_jointRange_counterexample`, `example2_nonconvex_obj_counterexample`.

## Formalization Notes

- Theorem 1 in Section 2 (`arXiv:2012.10327v1`) claims `(G₁) ↔ (G₂)` under only positive
  semidefiniteness of `Θ` and convexity of `C`, applying Farkas's lemma to the non-polyhedral
  convex set `C` without a constraint qualification. `th1_counterexample_without_slater` exhibits
  a concrete 2-variable, 1-constraint counterexample; `sProcedure_iff_of_slater` restores the
  equivalence under Slater strict feasibility.
-/

@[expose] public section

open Set Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2012_10327

/-! ### Section 2: Counterexample and Repaired $\mathcal{S}$-Procedure -/

section SProcedureTheorems

private lemma th1_counterexample_jointRange_iff :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let p : Fin 2 → ℝ := ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    ∀ z : ℝ × ℝ,
      z ∈ jointRange P p 0 Q 0 0 ↔
        -1 ≤ z.1 ∧ (Real.sqrt (z.1 + 1) - 1) ^ 2 ≤ z.2 := by
  intro P p Q z
  have hf : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad P p 0 x = x 0 ^ 2 + 2 * x 0 := fun x ↦ by
    simp [P, p, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    ring
  have hg : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad Q 0 0 x = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
    simp [Q, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    ring
  rw [mem_jointRange_iff]
  constructor
  · rintro ⟨x, hx1, hx2⟩
    rw [hf] at hx1; rw [hg] at hx2
    have hz1_ge : -1 ≤ z.1 := by nlinarith [sq_nonneg (x 0 + 1)]
    have hsqrt : Real.sqrt (z.1 + 1) = |x 0 + 1| := by
      have hsq : z.1 + 1 = (x 0 + 1) ^ 2 := by linarith
      rw [hsq, Real.sqrt_sq_eq_abs]
    have habs_sq : (|x 0 + 1| - 1) ^ 2 ≤ x 0 ^ 2 := by
      have h1 : (|x 0 + 1| - 1) ^ 2 = |x 0 + 1| ^ 2 - 2 * |x 0 + 1| + 1 := by ring
      have h2 : |x 0 + 1| ^ 2 = (x 0 + 1) ^ 2 := sq_abs _
      have h3 : x 0 + 1 ≤ |x 0 + 1| := le_abs_self _
      linarith
    rw [hsqrt]
    exact ⟨hz1_ge, by nlinarith [sq_nonneg (x 1)]⟩
  · rintro ⟨hz1, hz2⟩
    let x₀ : ℝ := Real.sqrt (z.1 + 1) - 1
    have hx₀_sq : (x₀ + 1) ^ 2 = z.1 + 1 := by
      dsimp [x₀]; ring_nf; exact Real.sq_sqrt (by linarith)
    let x₁ : ℝ := Real.sqrt (z.2 - x₀ ^ 2)
    have hx₁_sq : x₁ ^ 2 = z.2 - x₀ ^ 2 := Real.sq_sqrt (by linarith)
    refine ⟨![x₀, x₁], ?_, ?_⟩
    · rw [hf]; simp only [Matrix.cons_val_zero]; linarith
    · rw [hg]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith

/-- **Erratum counterexample for Theorem 1 without Slater's condition**:
with `n = 2, m = 1`, `P = diagonal ![1, 0]`, `p = ![1, 0]`, `p₀ = 0` (`f(x) = x₀² + 2x₀`),
`Q = diagonal ![1, 1]`, `q = 0`, `q₀ = 0` (`g(x) = x₀² + x₁²`), `F(z) = z₁`, and constraint
`z₂ ≤ 0`:
1. `P` and `Q` are symmetric and linearly independent;
2. `jointRange P p p₀ Q q q₀` is convex;
3. `bivarQuadMatrix 0 0 0` is positive semidefinite;
4. `SProcedureCondG1` (`(G₁)`) holds;
5. `SProcedureCondG2` (`(G₂)`) fails. -/
theorem th1_counterexample_without_slater :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let p : Fin 2 → ℝ := ![1, 0]
    let p₀ : ℝ := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    let q : Fin 2 → ℝ := 0
    let q₀ : ℝ := 0
    let a : Fin 1 → ℝ := ![0]
    let b : Fin 1 → ℝ := ![1]
    let c : Fin 1 → ℝ := ![0]
    P.IsSymm ∧ Q.IsSymm ∧ LinearIndependent ℝ ![P, Q] ∧
      Convex ℝ (jointRange P p p₀ Q q q₀) ∧
      (bivarQuadMatrix 0 0 0).PosSemidef ∧
      SProcedureCondG1 P p p₀ Q q q₀ 0 0 0 1 0 0 a b c ∧
      ¬ SProcedureCondG2 P p p₀ Q q q₀ 0 0 0 1 0 0 a b c := by
  intro P p p₀ Q q q₀ a b c
  have hP : P.IsSymm := Matrix.isSymm_diagonal _
  have hQ : Q.IsSymm := Matrix.isSymm_diagonal _
  have hLin : LinearIndependent ℝ ![P, Q] :=
    linearIndependent_diag_pair ![1, 0] ![1, 1] (by norm_num)
  have hConv : Convex ℝ (jointRange P p p₀ Q q q₀) := by
    intro u hu v hv s t hs ht hst
    rw [th1_counterexample_jointRange_iff] at hu hv ⊢
    obtain ⟨hu1, hu2⟩ := hu; obtain ⟨hv1, hv2⟩ := hv
    have hw1 : -1 ≤ s * u.1 + t * v.1 := by nlinarith
    refine ⟨hw1, ?_⟩
    let rA : ℝ := Real.sqrt (u.1 + 1); let rB : ℝ := Real.sqrt (v.1 + 1)
    have hrA_sq : rA ^ 2 = u.1 + 1 := Real.sq_sqrt (by linarith)
    have hrB_sq : rB ^ 2 = v.1 + 1 := Real.sq_sqrt (by linarith)
    have hr_le : s * rA + t * rB ≤ Real.sqrt (s * u.1 + t * v.1 + 1) := by
      have hnn : 0 ≤ s * rA + t * rB :=
        add_nonneg (mul_nonneg hs (Real.sqrt_nonneg _)) (mul_nonneg ht (Real.sqrt_nonneg _))
      rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_le_sqrt ?_
      have hdiff : s * rA ^ 2 + t * rB ^ 2 - (s * rA + t * rB) ^ 2 = s * t * (rA - rB) ^ 2 := by
        calc
          _ = (s * 1 - s ^ 2) * rA ^ 2 - 2 * s * t * rA * rB + (t * 1 - t ^ 2) * rB ^ 2 := by ring
          _ = (s * (s + t) - s ^ 2) * rA ^ 2 - 2 * s * t * rA * rB +
                (t * (s + t) - t ^ 2) * rB ^ 2 := by rw [hst]
          _ = s * t * (rA - rB) ^ 2 := by ring
      have hst_nn : 0 ≤ s * t * (rA - rB) ^ 2 := mul_nonneg (mul_nonneg hs ht) (sq_nonneg _)
      nlinarith
    have hu_exp : (rA - 1) ^ 2 = u.1 + 2 - 2 * rA := by linear_combination hrA_sq
    have hv_exp : (rB - 1) ^ 2 = v.1 + 2 - 2 * rB := by linear_combination hrB_sq
    have hw_sq : Real.sqrt (s * u.1 + t * v.1 + 1) ^ 2 = s * u.1 + t * v.1 + 1 :=
      Real.sq_sqrt (by linarith)
    have hw_exp : (Real.sqrt (s * u.1 + t * v.1 + 1) - 1) ^ 2 =
        s * u.1 + t * v.1 + 2 - 2 * Real.sqrt (s * u.1 + t * v.1 + 1) := by
      linear_combination hw_sq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith
  have hΘ : (bivarQuadMatrix 0 0 0).PosSemidef := by
    have hz : bivarQuadMatrix 0 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hz]; exact Matrix.PosSemidef.zero
  have hf : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad P p p₀ x = x 0 ^ 2 + 2 * x 0 := fun x ↦ by
    simp [P, p, p₀, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    ring
  have hg : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad Q q q₀ x = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
    simp [Q, q, q₀, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    ring
  have hG1 : SProcedureCondG1 P p p₀ Q q q₀ 0 0 0 1 0 0 a b c := by
    intro x z hx1 hx2 hlin
    have hz2 : z.2 ≤ 0 := by simpa [a, b, c] using hlin 0
    rw [hg] at hx2
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    rw [hf, hx0] at hx1
    simp only [bivarQuad_apply, zero_mul, add_zero, zero_add, one_mul, sub_zero, ge_iff_le]
    linarith
  have hnotG2 : ¬ SProcedureCondG2 P p p₀ Q q q₀ 0 0 0 1 0 0 a b c := by
    rintro ⟨α, β, μ, hμ, hpos⟩
    have h1 : 0 ≤ 1 - α := by have hs := hpos 0 (1, 0); rw [hf, hg] at hs; simpa [a, b, c] using hs
    have h2 : 0 ≤ -(1 - α) := by
      have hs := hpos 0 (-1, 0); rw [hf, hg] at hs; simpa [a, b, c] using hs
    have hα : α = 1 := by linarith
    have hμ0 : 0 ≤ μ 0 := hμ 0
    let t : ℝ := 1 / (μ 0 + 2); have ht_pos : 0 < t := by positivity
    let x : Fin 2 → ℝ := ![-t, 0]
    have hs := hpos x (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x)
    rw [hf, hg] at hs
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, even_two,
      Even.neg_pow, mul_neg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      bivarQuad_apply, zero_mul, one_mul, sub_zero, hα, sub_self, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, a, b, c, Finset.sum_singleton, ge_iff_le] at hs
    have hmul : t * (μ 0 + 2) = 1 := by dsimp [t]; field_simp [show μ 0 + 2 ≠ 0 by linarith]
    nlinarith
  exact ⟨hP, hQ, hLin, hConv, hΘ, hG1, hnotG2⟩

private lemma convex_lt_comb {s t A B C D : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h1 : A < B) (h2 : C < D) : s * A + t * C < s * B + t * D := by
  by_cases hs0 : s = 0
  · subst hs0; nlinarith
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0); nlinarith

private lemma convex_sublevel_bivarQuad {θ₁ θ₂ θ₃ : ℝ}
    (hΘ : (bivarQuadMatrix θ₁ θ₂ θ₃).PosSemidef) (η₁ η₂ γ : ℝ) :
    Convex ℝ {z : ℝ × ℝ | bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ < 0} := by
  have hconv := convexOn_bivarQuad_of_posSemidef hΘ η₁ η₂
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_ofPred_eq, sub_lt_zero] at hu hv ⊢
  have hineq := hconv.2 (mem_univ u) (mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hineq
  have hcomb := convex_lt_comb ha hb hab hu hv
  have hγ : a * γ + b * γ = γ := by linear_combination γ * hab
  linarith

private lemma isOpen_sublevel_bivarQuad (θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ) :
    IsOpen {z : ℝ × ℝ | bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ < 0} := by
  have hcont : Continuous (fun z : ℝ × ℝ ↦ bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ) := by
    simp only [bivarQuad_def]; fun_prop
  exact isOpen_Iio.preimage hcont

private lemma convex_linearHalfspaces {m : ℕ} (a b c : Fin m → ℝ) :
    Convex ℝ {z : ℝ × ℝ | ∀ i : Fin m, z.1 * a i + z.2 * b i ≤ c i} := by
  intro u hu v hv s t hs ht hst i
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hu hv ⊢
  have h1 : (s * u.1 + t * v.1) * a i + (s * u.2 + t * v.2) * b i =
      s * (u.1 * a i + u.2 * b i) + t * (v.1 * a i + v.2 * b i) := by ring
  have h2 := add_le_add (mul_le_mul_of_nonneg_left (hu i) hs) (mul_le_mul_of_nonneg_left (hv i) ht)
  have hc : s * c i + t * c i = c i := by linear_combination c i * hst
  linarith

private lemma exists_sLemma_hyperplane {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    {θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ} {a b c : Fin m → ℝ}
    (hΘ : (bivarQuadMatrix θ₁ θ₂ θ₃).PosSemidef)
    (hC : Convex ℝ (jointRange P p p₀ Q q q₀))
    (hG1 : SProcedureCondG1 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c)
    (hNonempty : (po4FeasibleSet P p p₀ Q q q₀ a b c).Nonempty) :
    ∃ (t αbar βbar γbar : ℝ),
      0 ≤ t ∧
      (∀ z : ℝ × ℝ,
        0 ≤ bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ - t * (αbar * z.1 + βbar * z.2 + γbar)) ∧
      (∀ z ∈ po4FeasibleSet P p p₀ Q q q₀ a b c,
        0 ≤ αbar * z.1 + βbar * z.2 + γbar) := by
  let D₃ : Set (ℝ × ℝ) := {z : ℝ × ℝ | bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ < 0}
  by_cases hD3 : D₃.Nonempty
  · obtain ⟨z₃, hz₃⟩ := hD3; obtain ⟨z₀, hz₀⟩ := hNonempty
    have hdisj : Disjoint D₃ (po4FeasibleSet P p p₀ Q q q₀ a b c) := by
      rw [Set.disjoint_left]
      intro z hzD3 hzFeas
      have hge := (SProcedureCondG1_iff P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c).mp hG1 z hzFeas
      simp only [D₃, Set.mem_ofPred_eq] at hzD3; linarith
    obtain ⟨ℓ, u, hℓ_D3, hℓ_Feas⟩ := geometric_hahn_banach_open
      (convex_sublevel_bivarQuad hΘ η₁ η₂ γ) (isOpen_sublevel_bivarQuad θ₁ θ₂ θ₃ η₁ η₂ γ)
      (hC.inter (convex_linearHalfspaces a b c)) hdisj
    let αbar : ℝ := ℓ (1, 0); let βbar : ℝ := ℓ (0, 1); let γbar : ℝ := -u
    have hℓ_eval : ∀ z : ℝ × ℝ, ℓ z = αbar * z.1 + βbar * z.2 := fun z ↦ by
      have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp [αbar, βbar]; ring
    have hsep_D3 : ∀ z ∈ D₃, αbar * z.1 + βbar * z.2 + γbar < 0 := fun z hz ↦ by
      have := hℓ_D3 z hz; rw [hℓ_eval] at this; dsimp [γbar]; linarith
    have hsep_Feas : ∀ z ∈ po4FeasibleSet P p p₀ Q q q₀ a b c,
        0 ≤ αbar * z.1 + βbar * z.2 + γbar := fun z hz ↦ by
      have := hℓ_Feas z hz; rw [hℓ_eval] at this; dsimp [γbar]; linarith
    have hnorm_pos : 0 < αbar ^ 2 + βbar ^ 2 := by
      by_contra! hle
      have hα0 : αbar = 0 := by nlinarith [sq_nonneg αbar, sq_nonneg βbar]
      have hβ0 : βbar = 0 := by nlinarith [sq_nonneg αbar, sq_nonneg βbar]
      have hlt := hsep_D3 z₃ hz₃; have hge := hsep_Feas z₀ hz₀; rw [hα0, hβ0] at hlt hge; linarith
    let A_mat : Matrix (Fin 2) (Fin 2) ℝ := bivarQuadMatrix (-θ₁) (-θ₂) (-θ₃)
    let a_vec : Fin 2 → ℝ := ![-η₁ / 2, -η₂ / 2]
    let B_mat : Matrix (Fin 2) (Fin 2) ℝ := 0
    let b_vec : Fin 2 → ℝ := ![-αbar / 2, -βbar / 2]
    have hB_eval : ∀ v : Fin 2 → ℝ,
        Matrix.inhomogQuad B_mat b_vec (-γbar) v = -(αbar * v 0 + βbar * v 1 + γbar) := fun v ↦ by
      simp [B_mat, b_vec, Matrix.inhomogQuad_apply, dotProduct, Fin.sum_univ_two]
      ring
    have hA_eval : ∀ v : Fin 2 → ℝ,
        Matrix.inhomogQuad A_mat a_vec γ v = -(bivarQuad θ₁ θ₂ θ₃ η₁ η₂ (v 0, v 1) - γ) :=
      fun v ↦ by
        dsimp [A_mat, a_vec]
        rw [Matrix.inhomogQuad_apply, bivarQuadMatrix_def]
        simp [dotProduct, mulVec, Fin.sum_univ_two]
        ring
    have hSlater_B : ∃ v₀ : Fin 2 → ℝ, Matrix.inhomogQuad B_mat b_vec (-γbar) v₀ < 0 := by
      let denom : ℝ := αbar ^ 2 + βbar ^ 2
      refine ⟨![(1 - γbar) * αbar / denom, (1 - γbar) * βbar / denom], ?_⟩
      rw [hB_eval]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hid : αbar * ((1 - γbar) * αbar / denom) +
          βbar * ((1 - γbar) * βbar / denom) + γbar = 1 := by
        dsimp [denom]; field_simp [hnorm_pos.ne']; ring
      linarith
    have himp_AB : ∀ v : Fin 2 → ℝ,
        Matrix.inhomogQuad B_mat b_vec (-γbar) v ≤ 0 →
        Matrix.inhomogQuad A_mat a_vec γ v ≤ 0 := fun v hv ↦ by
      rw [hB_eval] at hv; rw [hA_eval]
      have hnot_D3 : (v 0, v 1) ∉ D₃ := fun hmem ↦ by have := hsep_D3 (v 0, v 1) hmem; linarith
      simp only [D₃, Set.mem_ofPred_eq, not_lt] at hnot_D3; linarith
    obtain ⟨t, ht, ht_ineq⟩ := (Matrix.sLemma_inhomog_iff
      (isSymm_bivarQuadMatrix (-θ₁) (-θ₂) (-θ₃)) Matrix.isSymm_zero hSlater_B).mp himp_AB
    refine ⟨t, αbar, βbar, γbar, ht, fun z ↦ ?_, hsep_Feas⟩
    have hspec := ht_ineq ![z.1, z.2]; rw [hA_eval, hB_eval] at hspec
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hspec
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hD3
    refine ⟨0, 0, 0, 0, le_rfl, fun z ↦ ?_, fun z _ ↦ by norm_num⟩
    have hz_not : z ∉ D₃ := by rw [hD3]; exact notMem_empty z
    simp only [D₃, Set.mem_ofPred_eq, not_lt] at hz_not; linarith

private lemma exists_farkas_multipliers_of_slater {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    {a b c : Fin m → ℝ} {t αbar βbar γbar : ℝ}
    (hC : Convex ℝ (jointRange P p p₀ Q q q₀))
    (ht : 0 < t)
    (hsep : ∀ z ∈ po4FeasibleSet P p p₀ Q q q₀ a b c,
      0 ≤ αbar * z.1 + βbar * z.2 + γbar)
    (hSlater : ∃ x₀ : n → ℝ, ∀ i,
      Matrix.inhomogQuad P p p₀ x₀ * a i + Matrix.inhomogQuad Q q q₀ x₀ * b i < c i) :
    ∃ μ : Fin m → ℝ,
      (∀ i, 0 ≤ μ i) ∧
      ∀ z ∈ jointRange P p p₀ Q q q₀,
        0 ≤ t * (αbar * z.1 + βbar * z.2 + γbar) + ∑ i, μ i * (z.1 * a i + z.2 * b i - c i) := by
  let D₁ : Set (ℝ × ℝ) := jointRange P p p₀ Q q q₀
  let W : Set (ℝ × (Fin m → ℝ)) :=
    {w | ∃ z ∈ D₁,
      t * (αbar * z.1 + βbar * z.2 + γbar) < w.1 ∧
      ∀ i, z.1 * a i + z.2 * b i - c i < w.2 i}
  have hW_conv : Convex ℝ W := by
    rintro ⟨r₁, y₁⟩ ⟨z₁, hz₁, hr₁, hy₁⟩ ⟨r₂, y₂⟩ ⟨z₂, hz₂, hr₂, hy₂⟩ u v hu hv huv
    refine ⟨u • z₁ + v • z₂, hC hz₁ hz₂ hu hv huv, ?_, fun i ↦ ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hid : t * (αbar * (u * z₁.1 + v * z₂.1) + βbar * (u * z₁.2 + v * z₂.2) + γbar) =
          u * (t * (αbar * z₁.1 + βbar * z₁.2 + γbar)) +
            v * (t * (αbar * z₂.1 + βbar * z₂.2 + γbar)) :=
        calc
          _ = t * (αbar * (u * z₁.1 + v * z₂.1) + βbar * (u * z₁.2 + v * z₂.2)) +
                t * γbar * (u + v) := by rw [huv, mul_one]; ring
          _ = _ := by ring
      rw [hid]; exact convex_lt_comb hu hv huv hr₁ hr₂
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have hid : (u * z₁.1 + v * z₂.1) * a i + (u * z₁.2 + v * z₂.2) * b i - c i =
          u * (z₁.1 * a i + z₁.2 * b i - c i) + v * (z₂.1 * a i + z₂.2 * b i - c i) :=
        calc
          _ = (u * z₁.1 + v * z₂.1) * a i + (u * z₁.2 + v * z₂.2) * b i - c i * (u + v) := by
                rw [huv, mul_one]
          _ = _ := by ring
      rw [hid]; exact convex_lt_comb hu hv huv (hy₁ i) (hy₂ i)
  have hW_open : IsOpen W := by
    have hW_eq :
        W = ⋃ z ∈ D₁,
          ({w : ℝ × (Fin m → ℝ) | t * (αbar * z.1 + βbar * z.2 + γbar) < w.1} ∩
            ⋂ i : Fin m, {w : ℝ × (Fin m → ℝ) | z.1 * a i + z.2 * b i - c i < w.2 i}) := by
      ext w
      simp only [W, mem_iUnion, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq, exists_prop]
    rw [hW_eq]
    refine isOpen_biUnion fun z _ ↦ IsOpen.inter (isOpen_Ioi.preimage continuous_fst)
      (isOpen_iInter_of_finite fun i ↦
        isOpen_Ioi.preimage ((continuous_apply i).comp continuous_snd))
  have h0_notMem : (0 : ℝ × (Fin m → ℝ)) ∉ W := by
    rintro ⟨z, hzD1, hlt, hlin⟩
    have hge := hsep z ⟨hzD1, fun i ↦ le_of_lt (by simpa using hlin i)⟩
    simp only [Prod.fst_zero] at hlt; nlinarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hW_conv hW_open h0_notMem
  let μ₀ : ℝ := f (1, 0); let μ' : Fin m → ℝ := fun i ↦ f (0, Pi.single i 1)
  have hf_eval : ∀ (r : ℝ) (y : Fin m → ℝ), f (r, y) = μ₀ * r + ∑ i, μ' i * y i := fun r y ↦ by
    have hdecomp : (r, y) = r • ((1 : ℝ), (0 : Fin m → ℝ)) +
        ∑ i : Fin m, y i • ((0 : ℝ), Pi.single i (1 : ℝ)) := by
      ext i
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, smul_zero, Pi.zero_apply, zero_add,
          Prod.snd_sum]
        have hsing : (∑ x : Fin m, y x • Pi.single x (1 : ℝ)) = ∑ x : Fin m, Pi.single x (y x) :=
          Finset.sum_congr rfl fun x _ ↦ by ext j; by_cases hj : j = x <;> simp [hj]
        rw [hsing, Finset.univ_sum_single]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum]
    simp only [map_smul, smul_eq_mul, μ₀, μ']
    rw [mul_comm r]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) _)
  have hf_pos : ∀ (z : ℝ × ℝ) (r : ℝ) (y : Fin m → ℝ),
      z ∈ D₁ → t * (αbar * z.1 + βbar * z.2 + γbar) < r →
      (∀ i, z.1 * a i + z.2 * b i - c i < y i) → 0 < μ₀ * r + ∑ i, μ' i * y i :=
    fun z r y hz hr hy ↦ by have := hf (r, y) ⟨z, hz, hr, hy⟩; rwa [map_zero, hf_eval] at this
  obtain ⟨x₀, hx₀⟩ := hSlater
  let z₀ : ℝ × ℝ := (Matrix.inhomogQuad P p p₀ x₀, Matrix.inhomogQuad Q q q₀ x₀)
  have hz₀ : z₀ ∈ D₁ := mem_jointRange_iff.mpr ⟨x₀, rfl, rfl⟩
  let y₀ : Fin m → ℝ := fun i ↦ z₀.1 * a i + z₀.2 * b i - c i + 1
  let r₀ : ℝ := t * (αbar * z₀.1 + βbar * z₀.2 + γbar) + 1
  have hμ₀_nonneg : 0 ≤ μ₀ := by
    by_contra! hneg; have hpos_neg : 0 < -μ₀ := by linarith
    let s : ℝ := (|μ₀ * r₀ + ∑ i, μ' i * y₀ i| + 1) / (-μ₀)
    have hmul : s * (-μ₀) = |μ₀ * r₀ + ∑ i, μ' i * y₀ i| + 1 := div_mul_cancel₀ _ hpos_neg.ne'
    have hpos_eval := hf_pos z₀ (r₀ + s) y₀ hz₀
      (by have : 0 ≤ s := div_nonneg (by positivity) (le_of_lt hpos_neg); dsimp [r₀]; linarith)
      (fun i ↦ by dsimp [y₀]; linarith)
    have hexp :
        μ₀ * (r₀ + s) + ∑ i, μ' i * y₀ i = (μ₀ * r₀ + ∑ i, μ' i * y₀ i) - s * (-μ₀) := by ring
    have habs := le_abs_self (μ₀ * r₀ + ∑ i, μ' i * y₀ i); linarith
  have hμ'_nonneg : ∀ j : Fin m, 0 ≤ μ' j := by
    intro j; by_contra! hneg; have hpos_neg : 0 < -μ' j := by linarith
    let s : ℝ := (|μ₀ * r₀ + ∑ i, μ' i * y₀ i| + 1) / (-μ' j)
    have hs_nn : 0 ≤ s := div_nonneg (by positivity) (le_of_lt hpos_neg)
    have hmul : s * (-μ' j) = |μ₀ * r₀ + ∑ i, μ' i * y₀ i| + 1 := div_mul_cancel₀ _ hpos_neg.ne'
    let y : Fin m → ℝ := Function.update y₀ j (y₀ j + s)
    have hy : ∀ i, z₀.1 * a i + z₀.2 * b i - c i < y i := fun i ↦ by
      dsimp [y]; rw [Function.update_apply]; split_ifs with hij
      · subst hij; dsimp [y₀]; linarith
      · dsimp [y₀]; linarith
    have hpos_eval := hf_pos z₀ r₀ y hz₀ (by dsimp [r₀]; linarith) hy
    have hsum_eq : ∑ i : Fin m, μ' i * y i = (∑ i, μ' i * y₀ i) + s * μ' j := by
      have hupd : (fun i ↦ μ' i * y i) =
          Function.update (fun i ↦ μ' i * y₀ i) j (μ' j * (y₀ j + s)) := by
        ext i; dsimp [y]; rw [Function.update_apply, Function.update_apply]; split_ifs with hij
        · subst hij; rfl
        · rfl
      have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ μ' i * y₀ i) (Finset.mem_univ j)
      rw [Finset.erase_eq] at hsplit
      rw [hupd, Finset.sum_update_of_mem (Finset.mem_univ j)]; linarith
    have habs := le_abs_self (μ₀ * r₀ + ∑ i, μ' i * y₀ i); linarith
  have hμ₀_pos : 0 < μ₀ := by
    have hpos_eval := hf_pos z₀ r₀ 0 hz₀ (by dsimp [r₀]; linarith)
      (fun i ↦ by simp only [Pi.zero_apply, sub_lt_zero]; exact hx₀ i)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hpos_eval
    by_contra! hle; have hμ₀_eq : μ₀ = 0 := le_antisymm hle hμ₀_nonneg
    rw [hμ₀_eq, zero_mul] at hpos_eval; exact lt_irrefl 0 hpos_eval
  refine ⟨fun i ↦ μ' i / μ₀, fun i ↦ div_nonneg (hμ'_nonneg i) (le_of_lt hμ₀_pos), fun z hz ↦ ?_⟩
  have hcomb_nonneg :
      0 ≤ μ₀ * (t * (αbar * z.1 + βbar * z.2 + γbar)) +
        ∑ i, μ' i * (z.1 * a i + z.2 * b i - c i) := by
    by_contra! hneg
    let K : ℝ := μ₀ + ∑ i, μ' i
    have hK_pos : 0 < K := by
      have hsum_nn : 0 ≤ ∑ i : Fin m, μ' i := Finset.sum_nonneg fun i _ ↦ hμ'_nonneg i
      linarith
    let S : ℝ := μ₀ * (t * (αbar * z.1 + βbar * z.2 + γbar)) +
      ∑ i, μ' i * (z.1 * a i + z.2 * b i - c i)
    change S < 0 at hneg
    let ε : ℝ := (-S) / (2 * K); have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    let r : ℝ := t * (αbar * z.1 + βbar * z.2 + γbar) + ε
    let y : Fin m → ℝ := fun i ↦ z.1 * a i + z.2 * b i - c i + ε
    have hpos_eval := hf_pos z r y hz (by dsimp [r]; linarith) (fun i ↦ by dsimp [y]; linarith)
    have hexp : μ₀ * r + ∑ i, μ' i * y i = S + ε * K := by
      simp only [r, y, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, S, K]; ring
    have hεK : ε * K = (-S) / 2 := by dsimp [ε]; field_simp [hK_pos.ne']
    rw [hexp, hεK] at hpos_eval; linarith
  have hdiv :
      (μ₀ * (t * (αbar * z.1 + βbar * z.2 + γbar)) +
        ∑ i, μ' i * (z.1 * a i + z.2 * b i - c i)) / μ₀ =
      t * (αbar * z.1 + βbar * z.2 + γbar) +
        ∑ i, (μ' i / μ₀) * (z.1 * a i + z.2 * b i - c i) := by
    rw [add_div, mul_div_cancel_left₀ _ hμ₀_pos.ne', Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [← hdiv]; exact div_nonneg hcomb_nonneg (le_of_lt hμ₀_pos)

private lemma sProcedureCondG2_of_sLemma_and_farkas {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    {θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ} {a b c : Fin m → ℝ}
    {t αbar βbar γbar : ℝ} {μ : Fin m → ℝ}
    (hμ : ∀ i, 0 ≤ μ i)
    (hsLemma : ∀ z : ℝ × ℝ,
      0 ≤ bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ - t * (αbar * z.1 + βbar * z.2 + γbar))
    (hFarkas : ∀ z ∈ jointRange P p p₀ Q q q₀,
      0 ≤ t * (αbar * z.1 + βbar * z.2 + γbar) + ∑ i, μ i * (z.1 * a i + z.2 * b i - c i)) :
    SProcedureCondG2 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c := by
  let α : ℝ := t * αbar + ∑ i, μ i * a i; let β : ℝ := t * βbar + ∑ i, μ i * b i
  refine ⟨α, β, μ, hμ, fun x z ↦ ?_⟩
  let zx : ℝ × ℝ := (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x)
  have h1 := hsLemma z; have h2 := hFarkas zx (mem_jointRange_iff.mpr ⟨x, rfl, rfl⟩)
  have hsum :
      (∑ i, μ i * a i) * (Matrix.inhomogQuad P p p₀ x - z.1) +
        (∑ i, μ i * b i) * (Matrix.inhomogQuad Q q q₀ x - z.2) +
        ∑ i, μ i * (z.1 * a i + z.2 * b i - c i) =
      ∑ i, μ i * (Matrix.inhomogQuad P p p₀ x * a i +
        Matrix.inhomogQuad Q q q₀ x * b i - c i) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [bivarQuad_apply] at h1 ⊢
  dsimp [α, β, zx] at h1 h2 hsum ⊢; linarith

/-- **Repaired Theorem 1 under Slater's condition**: when
`bivarQuadMatrix θ₁ θ₂ θ₃` is positive semidefinite, `jointRange P p p₀ Q q q₀` is convex, and
there exists a strictly feasible point `x₀` with `f(x₀) a i + g(x₀) b i < c i` for all `i`, `(G₁)`
and `(G₂)` are equivalent. -/
theorem sProcedure_iff_of_slater {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    {θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ} {a b c : Fin m → ℝ}
    (hΘ : (bivarQuadMatrix θ₁ θ₂ θ₃).PosSemidef)
    (hC : Convex ℝ (jointRange P p p₀ Q q q₀))
    (hSlater : ∃ x₀ : n → ℝ, ∀ i,
      Matrix.inhomogQuad P p p₀ x₀ * a i + Matrix.inhomogQuad Q q q₀ x₀ * b i < c i) :
    SProcedureCondG1 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c ↔
      SProcedureCondG2 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c := by
  refine ⟨fun hG1 ↦ ?_, sProcedureCondG1_of_G2 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c⟩
  obtain ⟨x₀, hx₀⟩ := hSlater
  have hNonempty : (po4FeasibleSet P p p₀ Q q q₀ a b c).Nonempty :=
    ⟨(Matrix.inhomogQuad P p p₀ x₀, Matrix.inhomogQuad Q q q₀ x₀),
      ⟨mem_jointRange_iff.mpr ⟨x₀, rfl, rfl⟩, fun i ↦ le_of_lt (hx₀ i)⟩⟩
  obtain ⟨t, αbar, βbar, γbar, ht, hsLemma, hsep⟩ :=
    exists_sLemma_hyperplane hΘ hC hG1 hNonempty
  by_cases ht0 : t = 0
  · refine sProcedureCondG2_of_sLemma_and_farkas (t := t) (αbar := αbar) (βbar := βbar)
      (γbar := γbar) (μ := 0) (fun _ ↦ le_rfl) hsLemma fun z _ ↦ ?_; simp [ht0]
  · obtain ⟨μ, hμ, hFarkas⟩ :=
      exists_farkas_multipliers_of_slater hC (lt_of_le_of_ne ht (Ne.symm ht0)) hsep ⟨x₀, hx₀⟩
    exact sProcedureCondG2_of_sLemma_and_farkas hμ hsLemma hFarkas

/-- **Unconstrained Theorem 1 (`a = b = c = 0`)**: when the linear constraints vanish
(`a = 0, b = 0, c = 0`), `(G₁) ↔ (G₂)` holds under convexity of `bivarQuadMatrix` and
`jointRange` without needing Slater's condition. -/
theorem sProcedure_iff_of_zero_constraints {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    {θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ}
    (hΘ : (bivarQuadMatrix θ₁ θ₂ θ₃).PosSemidef)
    (hC : Convex ℝ (jointRange P p p₀ Q q q₀)) :
    SProcedureCondG1 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ (0 : Fin m → ℝ) 0 0 ↔
      SProcedureCondG2 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ (0 : Fin m → ℝ) 0 0 := by
  refine ⟨fun hG1 ↦ ?_, sProcedureCondG1_of_G2 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ 0 0 0⟩
  have hNonempty : (po4FeasibleSet P p p₀ Q q q₀ (0 : Fin m → ℝ) 0 0).Nonempty :=
    ⟨(Matrix.inhomogQuad P p p₀ 0, Matrix.inhomogQuad Q q q₀ 0),
      ⟨mem_jointRange_iff.mpr ⟨0, rfl, rfl⟩, fun _ ↦ by norm_num⟩⟩
  obtain ⟨t, αbar, βbar, γbar, ht, hsLemma, hsep⟩ :=
    exists_sLemma_hyperplane hΘ hC hG1 hNonempty
  refine sProcedureCondG2_of_sLemma_and_farkas (t := t) (αbar := αbar) (βbar := βbar)
    (γbar := γbar) (μ := 0) (fun _ ↦ le_rfl) hsLemma fun z hz ↦ ?_
  have hge := hsep z ⟨hz, fun _ ↦ by norm_num⟩
  simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero, Finset.sum_const_zero]
  exact mul_nonneg ht hge

/-- **Theorem 2 (`\label{th001}`, Flores-Bazán--Opazo Theorem 4.16)**: if `P, Q : Matrix n n ℝ`
are symmetric and linearly independent over `ℝ`, then `jointRange P p p₀ Q q q₀` is convex. -/
theorem jointRange_convex_of_linearIndependent {n : Type*} [Fintype n]
    {P Q : Matrix n n ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hIndep : LinearIndependent ℝ ![P, Q]) (p q : n → ℝ) (p₀ q₀ : ℝ) :
    Convex ℝ (jointRange P p p₀ Q q q₀) :=
  Matrix.convex_jointQuadRange hP hQ hIndep p q p₀ q₀

/-- **Example 1 (`\label{inequa1}`, non-convex joint numerical range `C`)**:
with `f(x) = x₀ + x₁`, `g(x) = 2x₀² - x₁²`, `F(z) = 4z₁² + z₂`, and `a = b = c = 0, γ = 0`:
1. `bivarQuadMatrix 4 0 0` is positive semidefinite;
2. `jointRange` is not convex;
3. `SProcedureCondG1` (`(G₁)`) holds;
4. `SProcedureCondG2` (`(G₂)`) fails. -/
theorem example1_nonconvex_jointRange_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 0
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let p₀ : ℝ := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -1]
    let q : Fin 2 → ℝ := 0
    let q₀ : ℝ := 0
    (bivarQuadMatrix 4 0 0).PosSemidef ∧
      ¬ Convex ℝ (jointRange P p p₀ Q q q₀) ∧
      ∀ m : ℕ,
        SProcedureCondG1 P p p₀ Q q q₀ 4 0 0 0 1 0 (0 : Fin m → ℝ) 0 0 ∧
        ¬ SProcedureCondG2 P p p₀ Q q q₀ 4 0 0 0 1 0 (0 : Fin m → ℝ) 0 0 := by
  intro P p p₀ Q q q₀
  have hf : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad P p p₀ x = x 0 + x 1 := fun x ↦ by
    simp [P, p, p₀, Matrix.inhomogQuad_apply, dotProduct, Fin.sum_univ_two]; ring
  have hg : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad Q q q₀ x = 2 * x 0 ^ 2 - x 1 ^ 2 := fun x ↦ by
    simp [Q, q, q₀, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    ring
  refine ⟨?_, ?_, fun m ↦ ⟨?_, ?_⟩⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isSymm_bivarQuadMatrix 4 0 0, fun v ↦ ?_⟩
    simp only [bivarQuadMatrix_def, star_trivial, dotProduct, mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (v 0)]
  · intro hConv
    have hu : ((0 : ℝ), (0 : ℝ)) ∈ jointRange P p p₀ Q q q₀ :=
      mem_jointRange_iff.mpr ⟨![0, 0], by rw [hf]; norm_num, by rw [hg]; norm_num⟩
    have hv : ((1 : ℝ), (-2 : ℝ)) ∈ jointRange P p p₀ Q q q₀ :=
      mem_jointRange_iff.mpr ⟨![-1, 2], by rw [hf]; norm_num, by rw [hg]; norm_num⟩
    obtain ⟨x, hx1, hx2⟩ := mem_jointRange_iff.mp
      (hConv hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rw [hf] at hx1; rw [hg] at hx2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2
    nlinarith [sq_nonneg (2 * x 0 + x 1)]
  · intro x z hx1 hx2 _
    rw [hf] at hx1; rw [hg] at hx2
    simp only [bivarQuad_apply, zero_mul, add_zero, one_mul, sub_zero, ge_iff_le]
    rw [← hx1, ← hx2]
    nlinarith [sq_nonneg (3 * x 0 + 2 * x 1), sq_nonneg (x 1)]
  · rintro ⟨α, β, μ, _, hpos⟩
    have h1 : 0 ≤ 1 - β := by have hs := hpos 0 (0, 1); rw [hf, hg] at hs; simpa using hs
    have h2 : 0 ≤ -(1 - β) := by have hs := hpos 0 (0, -1); rw [hf, hg] at hs; simpa using hs
    have hβ : β = 1 := by linarith
    let y : ℝ := |α| + 1
    have hs := hpos ![0, y] (0, 0)
    rw [hf, hg] at hs
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, bivarQuad_apply,
      add_zero, one_mul, sub_zero, hβ, Pi.zero_apply, Finset.sum_const_zero, ge_iff_le] at hs
    have hy_pos : 0 < y := by positivity
    have hy_neg : α - y < 0 := by have := le_abs_self α; dsimp [y]; linarith
    nlinarith

/-- **Example 2 (`\label{inequa2}`, non-convex objective `F(z) = 2 z₁ z₂`)**:
with `f(x) = x₀²`, `g(x) = x₁²`, `F(z) = 2z₁z₂`, and `a = b = c = 0, γ = 0`:
1. `P` and `Q` are linearly independent;
2. `jointRange` is convex;
3. `bivarQuadMatrix 0 1 0` is not positive semidefinite;
4. `SProcedureCondG1` (`(G₁)`) holds;
5. `SProcedureCondG2` (`(G₂)`) fails. -/
theorem example2_nonconvex_obj_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let p : Fin 2 → ℝ := 0
    let p₀ : ℝ := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let q : Fin 2 → ℝ := 0
    let q₀ : ℝ := 0
    LinearIndependent ℝ ![P, Q] ∧
      Convex ℝ (jointRange P p p₀ Q q q₀) ∧
      ¬ (bivarQuadMatrix 0 1 0).PosSemidef ∧
      ∀ m : ℕ,
        SProcedureCondG1 P p p₀ Q q q₀ 0 1 0 0 0 0 (0 : Fin m → ℝ) 0 0 ∧
        ¬ SProcedureCondG2 P p p₀ Q q q₀ 0 1 0 0 0 0 (0 : Fin m → ℝ) 0 0 := by
  intro P p p₀ Q q q₀
  have hP : P.IsSymm := Matrix.isSymm_diagonal _
  have hQ : Q.IsSymm := Matrix.isSymm_diagonal _
  have hf : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad P p p₀ x = x 0 ^ 2 := fun x ↦ by
    simp [P, p, p₀, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    ring
  have hg : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad Q q q₀ x = x 1 ^ 2 := fun x ↦ by
    simp [Q, q, q₀, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    ring
  refine ⟨linearIndependent_diag_pair ![1, 0] ![0, 1] (by norm_num),
    jointRange_convex_of_linearIndependent hP hQ
      (linearIndependent_diag_pair ![1, 0] ![0, 1] (by norm_num)) p q p₀ q₀,
    ?_, fun m ↦ ⟨?_, ?_⟩⟩
  · intro hPSD
    have htest := hPSD.dotProduct_mulVec_nonneg ![1, -1]
    simp only [bivarQuadMatrix_def, star_trivial, dotProduct, mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htest
    linarith
  · intro x z hx1 hx2 _
    rw [hf] at hx1; rw [hg] at hx2
    simp only [bivarQuad_apply, zero_mul, zero_add, mul_one, add_zero, sub_zero, ge_iff_le]
    nlinarith [sq_nonneg (x 0 * x 1)]
  · rintro ⟨α, β, μ, _, hpos⟩
    let t : ℝ := |β - α| + 1; have ht_pos : 0 < t := by positivity
    have hs := hpos 0 (t, -t); rw [hf, hg] at hs
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      bivarQuad_apply, zero_mul, mul_zero, zero_add, mul_one, mul_neg, add_zero, sub_zero,
      zero_sub, neg_neg, Finset.sum_const_zero, ge_iff_le] at hs
    have hbound : β - α ≤ |β - α| := le_abs_self (β - α); nlinarith

end SProcedureTheorems

end Papers.arxiv_2012_10327
