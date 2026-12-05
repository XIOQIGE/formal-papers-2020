module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Kalpa Madhawa, "Octonionic Quadratic
   Equations", arXiv:2012.15746 (v1), https://arxiv.org/abs/2012.15746. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2012_15746.QuadraticFormula

import Mathlib.Algebra.Ring.Associator
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# Left Spectrum of 2 × 2 Octonionic Matrices

This module formalizes the theory of left eigenpairs and the left spectrum $\sigma_l(A)$ for
$2 \times 2$ matrices $A$ over the real division octonions `TauCeti.DivisionOctonionReal`,
connecting left eigenvalues to monic left octonionic quadratic equations.

## Main definitions

* `Papers.arxiv_2012_15746.IsOctLeftEigenpair`: predicate asserting that $(v, \mu)$ is a left
  eigenpair of a $2 \times 2$ octonionic matrix $A$, i.e., $v \neq 0$ and $Av = \mu v$.
* `Papers.arxiv_2012_15746.octLeftSpectrum`: the set $\sigma_l(A)$ of left eigenvalues of $A$.

## Main results

* `Papers.arxiv_2012_15746.nonempty_octLeftSpectrum`: every $2 \times 2$ matrix over
  `TauCeti.DivisionOctonionReal` has a nonempty left spectrum.
* `Papers.arxiv_2012_15746.lemma_3_1`: affine equivariance
  $\sigma_l(pI + qA) = \{p + qt \mid t \in \sigma_l(A)\}$ for all $p, q \in \mathbb{O}$.
* `Papers.arxiv_2012_15746.theorem_3_2_part1`: for triangular matrices ($bc = 0$),
  $\sigma_l\begin{pmatrix} a & b \\ c & d \end{pmatrix} = \{a, d\}$.
* `Papers.arxiv_2012_15746.theorem_3_2_part2_counterexample`: explicit $2 \times 2$ matrix with
  $bc \neq 0$ admitting a left eigenvalue $\mathbf{l}$ not of the form $a + bt$ for any root
  $t$ of $t^2 + b^{-1}(a - d)t - b^{-1}c = 0$.
* `Papers.arxiv_2012_15746.theorem_3_2_part2_disproof`: explicit universal-negation disproof
  of Theorem 3.2(ii) for general non-triangular $2 \times 2$ octonionic matrices.
* `Papers.arxiv_2012_15746.theorem_3_2_part2_superset`: unconditional inclusion of
  $\{a + bt \mid t^2 + b^{-1}(a - d)t - b^{-1}c = 0\}$ into $\sigma_l(A)$ whenever $bc \neq 0$.
* `Papers.arxiv_2012_15746.mem_octLeftSpectrum_twoByTwo_iff_associator`: exact associator
  characterization of $\sigma_l(A)$ for $bc \neq 0$.
* `Papers.arxiv_2012_15746.theorem_3_2_part2_repaired` and
  `Papers.arxiv_2012_15746.theorem_3_2_part2_repaired_diag_eq`: exact quadratic equality when
  $b^{-1}(a - d) \in \mathbb{R}$, and in particular when $a = d$.
* `Papers.arxiv_2012_15746.theorem_3_2_part2_repaired_nonvacuous`: non-degenerate witness
  ($a \neq d$, $bc \neq 0$, $b^{-1}(a - d) \in \mathbb{R}$) for the standing hypotheses of
  Theorem 3.2(ii) and `theorem_3_2_part2_repaired`.
* `Papers.arxiv_2012_15746.leftSpectrum_benchmark_example`: exact calculation of the left
  spectrum of $\begin{pmatrix} 0 & \mathbf{l} \\ \mathbf{j} & 0 \end{pmatrix}$.

## Source correspondence

* `main.tex` (`arXiv:2012.15746v1`), Section 3
  (`Application: Left spectrum of 2 × 2 octonionic matrix`):
  * Affine equivariance of the left spectrum -> `lemma_3_1`
  * Triangular case ($bc = 0$) -> `theorem_3_2_part1`
  * Non-triangular case ($bc \neq 0$) -> `theorem_3_2_part2_counterexample`,
    `theorem_3_2_part2_disproof`, `theorem_3_2_part2_superset`,
    `mem_octLeftSpectrum_twoByTwo_iff_associator`, `theorem_3_2_part2_repaired`,
    `theorem_3_2_part2_repaired_nonvacuous`, `theorem_3_2_part2_repaired_diag_eq`,
    `leftSpectrum_benchmark_example`

## Formalization Notes

In Section 3 of `arXiv:2012.15746v1`, the second part of the main theorem states that when
$bc \neq 0$, $\sigma_l\begin{pmatrix} a & b \\ c & d \end{pmatrix} =
\{a + bt \mid t^2 + b^{-1}(a - d)t - b^{-1}c = 0\}$. While every root $t$ of the quadratic
yields a left eigenvalue $a + bt$ (`theorem_3_2_part2_superset`), the converse fails in general
because octonion multiplication is not associative: rewriting $b^{-1}(d - a)(tx) = t(tx)$ as
$(t^2 + b^{-1}(a - d)t)x = 0$ omits the associator $[b^{-1}(a - d), t, x]$. A concrete
counterexample and universal-negation disproof are proved in `theorem_3_2_part2_counterexample`
and `theorem_3_2_part2_disproof`, the exact associator condition is established in
`mem_octLeftSpectrum_twoByTwo_iff_associator`, and the sharp repaired equality under
$b^{-1}(a - d) \in \mathbb{R}$ (with unequal-diagonal non-vacuity witness
`theorem_3_2_part2_repaired_nonvacuous`) is proved in `theorem_3_2_part2_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2012_15746

open scoped Matrix
open scoped Papers.arxiv_2012_15746

/-! ### Left Eigenpairs and Left Spectrum -/

/-- Predicate asserting that `(v, μ)` is a left eigenpair of a `2 × 2` matrix `A` over
`TauCeti.DivisionOctonionReal`, i.e., `v ≠ 0` and `A *ᵥ v = fun i ↦ μ * v i`. -/
def IsOctLeftEigenpair (A : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal)
    (v : Fin 2 → TauCeti.DivisionOctonionReal) (μ : TauCeti.DivisionOctonionReal) : Prop :=
  v ≠ 0 ∧ A *ᵥ v = fun i ↦ μ * v i

/-- Definitional unfolding lemma for `IsOctLeftEigenpair`. -/
theorem isOctLeftEigenpair_def (A : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal)
    (v : Fin 2 → TauCeti.DivisionOctonionReal) (μ : TauCeti.DivisionOctonionReal) :
    IsOctLeftEigenpair A v μ = (v ≠ 0 ∧ A *ᵥ v = fun i ↦ μ * v i) :=
  rfl

/-- Characterization of `IsOctLeftEigenpair A v μ`. -/
@[simp, grind =]
theorem isOctLeftEigenpair_iff (A : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal)
    (v : Fin 2 → TauCeti.DivisionOctonionReal) (μ : TauCeti.DivisionOctonionReal) :
    IsOctLeftEigenpair A v μ ↔ v ≠ 0 ∧ A *ᵥ v = fun i ↦ μ * v i :=
  Iff.rfl

/-- The left spectrum of a `2 × 2` octonionic matrix `A`, consisting of all `μ` admitting a
nonzero left eigenvector `v` with `A *ᵥ v = fun i ↦ μ * v i`. -/
def octLeftSpectrum (A : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) :
    Set TauCeti.DivisionOctonionReal :=
  { μ | ∃ v, IsOctLeftEigenpair A v μ }

/-- Definitional unfolding lemma for `octLeftSpectrum`. -/
theorem octLeftSpectrum_def (A : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) :
    octLeftSpectrum A = { μ | ∃ v, IsOctLeftEigenpair A v μ } :=
  rfl

/-- Membership characterization for `octLeftSpectrum A`. -/
@[simp, grind =]
theorem mem_octLeftSpectrum_iff (A : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal)
    (μ : TauCeti.DivisionOctonionReal) :
    μ ∈ octLeftSpectrum A ↔ ∃ v, IsOctLeftEigenpair A v μ :=
  Iff.rfl

private lemma oct_one_ne_zero : (1 : TauCeti.DivisionOctonionReal) ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : TauCeti.DivisionOctonionReal => z.fst.re) h
  simp at h1

private lemma mulVec_twoByTwo (a b c d : TauCeti.DivisionOctonionReal)
    (v : Fin 2 → TauCeti.DivisionOctonionReal) :
    Matrix.of ![![a, b], ![c, d]] *ᵥ v = ![a * v 0 + b * v 1, c * v 0 + d * v 1] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma vec_two_ne_zero_iff (x y : TauCeti.DivisionOctonionReal) :
    ![x, y] ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  rw [ne_eq, funext_iff, Fin.forall_fin_two, not_and_or]
  rfl

/-! ### Affine Equivariance and Nonemptiness of the Left Spectrum -/

private lemma affine_mulVec_apply (p q : TauCeti.DivisionOctonionReal)
    (A : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal)
    (v : Fin 2 → TauCeti.DivisionOctonionReal) (i : Fin 2) :
    ((p • (1 : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) + q • A) *ᵥ v) i =
      p * v i + ∑ j : Fin 2, (q * A i j) * v j := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  fin_cases i <;> simp [Matrix.one_apply]

private lemma lemma_3_1_mem_of_mem (p q : TauCeti.DivisionOctonionReal)
    (A : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) (hq : q ≠ 0)
    {t : TauCeti.DivisionOctonionReal} (ht : t ∈ octLeftSpectrum A) :
    p + q * t ∈
      octLeftSpectrum (p • (1 : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) + q • A) := by
  obtain ⟨w, hw_ne, hw_eq⟩ := ht
  refine ⟨fun i ↦ w i * q, ?_, ?_⟩
  · intro hv0
    apply hw_ne
    funext i
    have hi : w i * q = 0 := congr_fun hv0 i
    exact (mul_eq_zero.mp hi).resolve_right hq
  · funext i
    rw [affine_mulVec_apply]
    have hwi : ∑ j : Fin 2, A i j * w j = t * w i := congr_fun hw_eq i
    calc
      p * (w i * q) + ∑ j : Fin 2, (q * A i j) * (w j * q)
          = p * (w i * q) + ∑ j : Fin 2, (q * (A i j * w j)) * q := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            exact TauCeti.CayleyDickson.moufang_middle (A i j) (w j) q
      _ = p * (w i * q) + (q * ∑ j : Fin 2, A i j * w j) * q := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = p * (w i * q) + (q * (t * w i)) * q := by rw [hwi]
      _ = p * (w i * q) + (q * t) * (w i * q) := by
            rw [← TauCeti.CayleyDickson.moufang_middle t (w i) q]
      _ = (p + q * t) * (w i * q) := by rw [← add_mul]

private lemma lemma_3_1_of_ne_zero (p q : TauCeti.DivisionOctonionReal)
    (A : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) (hq : q ≠ 0) :
    octLeftSpectrum (p • (1 : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) + q • A) =
      { μ | ∃ t ∈ octLeftSpectrum A, μ = p + q * t } := by
  ext μ
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hμ
    set B : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal :=
      p • (1 : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) + q • A
    have hq_inv : q⁻¹ ≠ 0 := by
      intro h0
      have h1 := TauCeti.CayleyDickson.mul_inv_cancel₀ hq
      rw [h0, mul_zero] at h1
      exact oct_one_ne_zero h1.symm
    have hA :
        A = (-(q⁻¹ * p)) • (1 : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) + q⁻¹ • B := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [B, mul_add, TauCeti.CayleyDickson.inv_mul_cancel_left₀ _ hq]
    have ht : -(q⁻¹ * p) + q⁻¹ * μ ∈ octLeftSpectrum A := by
      rw [hA]
      exact lemma_3_1_mem_of_mem (-(q⁻¹ * p)) q⁻¹ B hq_inv hμ
    refine ⟨-(q⁻¹ * p) + q⁻¹ * μ, ht, ?_⟩
    rw [mul_add, mul_neg, TauCeti.CayleyDickson.mul_inv_cancel_left₀ p hq,
      TauCeti.CayleyDickson.mul_inv_cancel_left₀ μ hq]
    abel
  · rintro ⟨t, ht, rfl⟩
    exact lemma_3_1_mem_of_mem p q A hq ht

private lemma mem_octLeftSpectrum_of_quadratic (a b c d t : TauCeti.DivisionOctonionReal)
    (hb : b ≠ 0) (ht : t ^ 2 + b⁻¹ * (a - d) * t - b⁻¹ * c = 0) :
    a + b * t ∈ octLeftSpectrum (Matrix.of ![![a, b], ![c, d]]) := by
  set B : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal :=
    Matrix.of ![![0, 1], ![b⁻¹ * c, b⁻¹ * (d - a)]]
  have hA :
      Matrix.of ![![a, b], ![c, d]] =
        a • (1 : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) + b • B := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [B, TauCeti.CayleyDickson.mul_inv_cancel_left₀ _ hb]
  have htB : t ∈ octLeftSpectrum B := by
    refine ⟨![1, t], (vec_two_ne_zero_iff 1 t).mpr (Or.inl oct_one_ne_zero), ?_⟩
    rw [mulVec_twoByTwo]
    funext i
    fin_cases i
    · simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      rw [oct_pow_two, sub_eq_zero] at ht
      calc
        b⁻¹ * c + b⁻¹ * (d - a) * t
            = (t * t + b⁻¹ * (a - d) * t) + -(b⁻¹ * (a - d) * t) := by
              rw [ht, ← neg_sub a d, mul_neg, neg_mul]
        _ = t * t := add_neg_cancel_right _ _
  rw [hA]
  exact lemma_3_1_mem_of_mem a b B hb htB

/-- Every `2 × 2` matrix over `TauCeti.DivisionOctonionReal` has a nonempty left spectrum. -/
theorem nonempty_octLeftSpectrum (A : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) :
    (octLeftSpectrum A).Nonempty := by
  have hA_eq : A = Matrix.of ![![A 0 0, A 0 1], ![A 1 0, A 1 1]] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> rfl
  by_cases hb : A 0 1 = 0
  · refine ⟨A 1 1, ![0, 1], (vec_two_ne_zero_iff 0 1).mpr (Or.inr oct_one_ne_zero), ?_⟩
    rw [hA_eq, hb, mulVec_twoByTwo]
    funext i
    fin_cases i <;> simp
  · obtain ⟨t, ht⟩ :=
      exists_root_quadratic ((A 0 1)⁻¹ * (A 0 0 - A 1 1)) (-((A 0 1)⁻¹ * A 1 0))
    rw [← sub_eq_add_neg] at ht
    exact ⟨A 0 0 + A 0 1 * t,
      hA_eq ▸ mem_octLeftSpectrum_of_quadratic (A 0 0) (A 0 1) (A 1 0) (A 1 1) t hb ht⟩

/-- Affine equivariance of the left spectrum of a `2 × 2` octonionic matrix: for all
$p, q \in \mathbb{O}$, $\sigma_l(pI + qA) = \{p + qt \mid t \in \sigma_l(A)\}$. -/
theorem lemma_3_1 (p q : TauCeti.DivisionOctonionReal)
    (A : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) :
    octLeftSpectrum (p • (1 : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) + q • A) =
      { μ | ∃ t ∈ octLeftSpectrum A, μ = p + q * t } := by
  by_cases hq : q = 0
  · subst hq
    ext μ
    simp only [zero_mul, add_zero, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv_ne, hv_eq⟩
      have hμ : μ = p := by
        have hv_eta : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
        rw [hv_eta, vec_two_ne_zero_iff] at hv_ne
        have h0 : p * v 0 = μ * v 0 := by
          have ha := affine_mulVec_apply p 0 A v 0
          simp only [zero_mul, Finset.sum_const_zero, add_zero] at ha
          rw [← ha, hv_eq]
        have h1 : p * v 1 = μ * v 1 := by
          have ha := affine_mulVec_apply p 0 A v 1
          simp only [zero_mul, Finset.sum_const_zero, add_zero] at ha
          rw [← ha, hv_eq]
        rcases hv_ne with hne | hne
        · have hsub : (p - μ) * v 0 = 0 := by rw [sub_mul, h0, sub_self]
          exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)).symm
        · have hsub : (p - μ) * v 1 = 0 := by rw [sub_mul, h1, sub_self]
          exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)).symm
      obtain ⟨t, ht⟩ := nonempty_octLeftSpectrum A
      exact ⟨t, ht, hμ⟩
    · rintro ⟨t, _, rfl⟩
      refine ⟨![1, 0], (vec_two_ne_zero_iff 1 0).mpr (Or.inl oct_one_ne_zero), ?_⟩
      funext i
      have ha := affine_mulVec_apply μ 0 A ![1, 0] i
      simp only [zero_mul, Finset.sum_const_zero, add_zero] at ha
      exact ha
  · exact lemma_3_1_of_ne_zero p q A hq

/-! ### Left Spectrum of Triangular 2 × 2 Octonionic Matrices -/

/-- Left spectrum of a triangular `2 × 2` octonionic matrix: when $bc = 0$, the left spectrum of
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ is $\{a, d\}$. -/
theorem theorem_3_2_part1 (a b c d : TauCeti.DivisionOctonionReal) (hbc : b * c = 0) :
    octLeftSpectrum (Matrix.of ![![a, b], ![c, d]]) = {a, d} := by
  ext μ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases mul_eq_zero.mp hbc with rfl | rfl
  · constructor
    · rintro ⟨v, hv_ne, hv_eq⟩
      have hv_eta : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv_eta, mulVec_twoByTwo] at hv_eq
      rw [hv_eta, vec_two_ne_zero_iff] at hv_ne
      have h0 : a * v 0 + 0 * v 1 = μ * v 0 := congr_fun hv_eq 0
      have h1 : c * v 0 + d * v 1 = μ * v 1 := congr_fun hv_eq 1
      rw [zero_mul, add_zero] at h0
      by_cases hx : v 0 = 0
      · have hy : v 1 ≠ 0 := hv_ne.resolve_left (not_not.mpr hx)
        rw [hx, mul_zero, zero_add] at h1
        have hsub : (d - μ) * v 1 = 0 := by rw [sub_mul, h1, sub_self]
        exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hy)).symm
      · have hsub : (a - μ) * v 0 = 0 := by rw [sub_mul, h0, sub_self]
        exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hx)).symm
    · rintro (hμ | hμ) <;> rw [hμ]
      · by_cases had : a = d
        · refine ⟨![0, 1], (vec_two_ne_zero_iff 0 1).mpr (Or.inr oct_one_ne_zero), ?_⟩
          rw [had, mulVec_twoByTwo]
          funext i
          fin_cases i <;> simp
        · refine ⟨![1, (a - d)⁻¹ * c],
            (vec_two_ne_zero_iff 1 ((a - d)⁻¹ * c)).mpr (Or.inl oct_one_ne_zero), ?_⟩
          rw [mulVec_twoByTwo]
          funext i
          fin_cases i
          · simp
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
            have hmul : a * ((a - d)⁻¹ * c) - d * ((a - d)⁻¹ * c) = c := by
              rw [← sub_mul, TauCeti.CayleyDickson.mul_inv_cancel_left₀ c (sub_ne_zero.mpr had)]
            exact (eq_add_of_sub_eq hmul).symm
      · refine ⟨![0, 1], (vec_two_ne_zero_iff 0 1).mpr (Or.inr oct_one_ne_zero), ?_⟩
        rw [mulVec_twoByTwo]
        funext i
        fin_cases i <;> simp
  · constructor
    · rintro ⟨v, hv_ne, hv_eq⟩
      have hv_eta : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv_eta, mulVec_twoByTwo] at hv_eq
      rw [hv_eta, vec_two_ne_zero_iff] at hv_ne
      have h0 : a * v 0 + b * v 1 = μ * v 0 := congr_fun hv_eq 0
      have h1 : 0 * v 0 + d * v 1 = μ * v 1 := congr_fun hv_eq 1
      rw [zero_mul, zero_add] at h1
      by_cases hy : v 1 = 0
      · have hx : v 0 ≠ 0 := hv_ne.resolve_right (not_not.mpr hy)
        rw [hy, mul_zero, add_zero] at h0
        have hsub : (a - μ) * v 0 = 0 := by rw [sub_mul, h0, sub_self]
        exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hx)).symm
      · have hsub : (d - μ) * v 1 = 0 := by rw [sub_mul, h1, sub_self]
        exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hy)).symm
    · rintro (hμ | hμ) <;> rw [hμ]
      · refine ⟨![1, 0], (vec_two_ne_zero_iff 1 0).mpr (Or.inl oct_one_ne_zero), ?_⟩
        rw [mulVec_twoByTwo]
        funext i
        fin_cases i <;> simp
      · by_cases hda : d = a
        · refine ⟨![1, 0], (vec_two_ne_zero_iff 1 0).mpr (Or.inl oct_one_ne_zero), ?_⟩
          rw [hda, mulVec_twoByTwo]
          funext i
          fin_cases i <;> simp
        · refine ⟨![(d - a)⁻¹ * b, 1],
            (vec_two_ne_zero_iff ((d - a)⁻¹ * b) 1).mpr (Or.inr oct_one_ne_zero), ?_⟩
          rw [mulVec_twoByTwo]
          funext i
          fin_cases i
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
            have hmul : d * ((d - a)⁻¹ * b) - a * ((d - a)⁻¹ * b) = b := by
              rw [← sub_mul, TauCeti.CayleyDickson.mul_inv_cancel_left₀ b (sub_ne_zero.mpr hda)]
            exact (eq_add_of_sub_eq' hmul).symm
          · simp

/-! ### Non-Triangular 2 × 2 Octonionic Matrices: Counterexample and Sharp Repairs -/

/-- Counterexample showing that for a general `2 × 2` octonionic matrix with $bc \neq 0$, the
left spectrum can strictly contain $\{a + bt \mid t^2 + b^{-1}(a - d)t - b^{-1}c = 0\}$: for
$A = \begin{pmatrix} 0 & 1 \\ -1 + \mathbf{il} & \mathbf{i} \end{pmatrix}$, $\mathbf{l}$ is a
left eigenvalue (with eigenvector $(\mathbf{k}, -\mathbf{kl})^{\mathsf{T}}$), whereas
$t = \mathbf{l}$ does not satisfy $t^2 - \mathbf{i}t - (-1 + \mathbf{il}) = 0$. -/
theorem theorem_3_2_part2_counterexample :
    let a : TauCeti.DivisionOctonionReal := 0
    let b : TauCeti.DivisionOctonionReal := 1
    let c : TauCeti.DivisionOctonionReal := -1 + octIL
    let d : TauCeti.DivisionOctonionReal := octI
    b * c ≠ 0 ∧
      octL ∈ octLeftSpectrum (Matrix.of ![![a, b], ![c, d]]) ∧
      ¬ ∃ t : TauCeti.DivisionOctonionReal,
        t ^ 2 + b⁻¹ * (a - d) * t - b⁻¹ * c = 0 ∧ a + b * t = octL := by
  intro a b c d
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun z : TauCeti.DivisionOctonionReal => z.fst.re) h0
    simp [b, c] at h1
  · refine ⟨![octK, -octKL], ?_, ?_⟩
    · rw [vec_two_ne_zero_iff]
      left
      intro h0
      have h1 := congrArg (fun z : TauCeti.DivisionOctonionReal => z.fst.imK) h0
      simp [octK_def] at h1
    · rw [mulVec_twoByTwo]
      funext i
      fin_cases i
      · simp [a, b, octL_mul_octK]
      · dsimp only [c, d]
        simp [add_mul, octIL_mul_octK, octI_mul_octKL, octL_mul_octKL]
  · rintro ⟨t, ht, hμ⟩
    have ht_eq : t = octL := by
      simpa [a, b] using hμ
    rw [ht_eq] at ht
    have hinv1 : (1 : TauCeti.DivisionOctonionReal)⁻¹ = 1 := by
      simpa using TauCeti.CayleyDickson.mul_inv_cancel₀ oct_one_ne_zero
    simp only [a, b, c, d, hinv1, one_mul, zero_sub, neg_mul, oct_pow_two, octL_mul_self,
      octI_mul_octL] at ht
    have h1 := congrArg (fun z : TauCeti.DivisionOctonionReal => z.snd.imI) ht
    simp [octIL_def] at h1
    norm_num at h1

/-- Universal disproof of Theorem 3.2(ii) (`main.tex:625`):
for general $2 \times 2$ octonionic matrices with $bc \neq 0$, the left spectrum does not
always equal $\{a + bt \mid t^2 + b^{-1}(a - d)t - b^{-1}c = 0\}$. -/
theorem theorem_3_2_part2_disproof :
    ¬ ∀ a b c d : TauCeti.DivisionOctonionReal, b * c ≠ 0 →
      octLeftSpectrum (Matrix.of ![![a, b], ![c, d]]) =
        { μ | ∃ t : TauCeti.DivisionOctonionReal,
            t ^ 2 + b⁻¹ * (a - d) * t - b⁻¹ * c = 0 ∧ μ = a + b * t } := by
  intro h
  obtain ⟨hbc, hmem, hnot⟩ := theorem_3_2_part2_counterexample
  have heq := h 0 1 (-1 + octIL) octI hbc
  rw [heq] at hmem
  obtain ⟨t, ht, hμ⟩ := hmem
  exact hnot ⟨t, ht, hμ.symm⟩

/-- Unconditional inclusion of quadratic roots in the left spectrum: whenever $bc \neq 0$, every
root $t$ of $t^2 + b^{-1}(a - d)t - b^{-1}c = 0$ yields a left eigenvalue $a + bt$ of
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
theorem theorem_3_2_part2_superset (a b c d : TauCeti.DivisionOctonionReal)
    (hbc : b * c ≠ 0) :
    { μ | ∃ t : TauCeti.DivisionOctonionReal,
        t ^ 2 + b⁻¹ * (a - d) * t - b⁻¹ * c = 0 ∧ μ = a + b * t } ⊆
      octLeftSpectrum (Matrix.of ![![a, b], ![c, d]]) := by
  have hb : b ≠ 0 := left_ne_zero_of_mul hbc
  rintro μ ⟨t, ht, rfl⟩
  exact mem_octLeftSpectrum_of_quadratic a b c d t hb ht

/-- Exact associator characterization of the left spectrum of a `2 × 2` octonionic matrix
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $bc \neq 0$: an octonion $\mu$ belongs to
the left spectrum if and only if $\mu = a + bt$ for some $t \in \mathbb{O}$ and nonzero
$x \in \mathbb{O}$ satisfying
$(t^2 + b^{-1}(a - d)t - b^{-1}c)x = [b^{-1}(a - d), t, x]$. -/
theorem mem_octLeftSpectrum_twoByTwo_iff_associator
    (a b c d μ : TauCeti.DivisionOctonionReal) (hbc : b * c ≠ 0) :
    μ ∈ octLeftSpectrum (Matrix.of ![![a, b], ![c, d]]) ↔
      ∃ t : TauCeti.DivisionOctonionReal, μ = a + b * t ∧
        ∃ x : TauCeti.DivisionOctonionReal, x ≠ 0 ∧
          (t ^ 2 + b⁻¹ * (a - d) * t - b⁻¹ * c) * x =
            associator (b⁻¹ * (a - d)) t x := by
  have hb : b ≠ 0 := left_ne_zero_of_mul hbc
  set B : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal :=
    Matrix.of ![![0, 1], ![b⁻¹ * c, b⁻¹ * (d - a)]]
  have hA :
      Matrix.of ![![a, b], ![c, d]] =
        a • (1 : Matrix (Fin 2) (Fin 2) TauCeti.DivisionOctonionReal) + b • B := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [B, TauCeti.CayleyDickson.mul_inv_cancel_left₀ _ hb]
  rw [hA, lemma_3_1 a b B]
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun t => and_comm.trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨v, hv_ne, hv_eq⟩
    have hv_eta : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv_eta, mulVec_twoByTwo] at hv_eq
    have h0 : v 1 = t * v 0 := by simpa using congr_fun hv_eq 0
    have h1 : b⁻¹ * c * v 0 + b⁻¹ * (d - a) * v 1 = t * v 1 := by
      simpa using congr_fun hv_eq 1
    have hx_ne : v 0 ≠ 0 := by
      intro hx0
      apply hv_ne
      rw [hv_eta]
      funext i
      fin_cases i
      · exact hx0
      · simp [h0, hx0]
    refine ⟨v 0, hx_ne, ?_⟩
    rw [h0] at h1
    have hda : b⁻¹ * (d - a) = -(b⁻¹ * (a - d)) := by
      rw [← neg_sub a d, mul_neg]
    rw [hda, neg_mul] at h1
    rw [oct_pow_two, sub_mul, add_mul, TauCeti.CayleyDickson.left_alternative t (v 0),
      associator_apply]
    calc
      t * (t * v 0) + b⁻¹ * (a - d) * t * v 0 - b⁻¹ * c * v 0
          = (b⁻¹ * c * v 0 + -(b⁻¹ * (a - d) * (t * v 0))) +
              b⁻¹ * (a - d) * t * v 0 - b⁻¹ * c * v 0 := by rw [← h1]
      _ = b⁻¹ * (a - d) * t * v 0 - b⁻¹ * (a - d) * (t * v 0) := by abel
  · rintro ⟨x, hx_ne, hx_eq⟩
    refine ⟨![x, t * x], (vec_two_ne_zero_iff x (t * x)).mpr (Or.inl hx_ne), ?_⟩
    rw [oct_pow_two, sub_mul, add_mul, TauCeti.CayleyDickson.left_alternative t x,
      associator_apply] at hx_eq
    have hda : b⁻¹ * (d - a) = -(b⁻¹ * (a - d)) := by
      rw [← neg_sub a d, mul_neg]
    rw [mulVec_twoByTwo]
    funext i
    fin_cases i
    · simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hda, neg_mul]
      calc
        b⁻¹ * c * x + -(b⁻¹ * (a - d) * (t * x))
            = (t * (t * x) + b⁻¹ * (a - d) * t * x - b⁻¹ * c * x) +
                b⁻¹ * c * x - b⁻¹ * (a - d) * t * x := by rw [hx_eq]; abel
        _ = t * (t * x) := by abel

/-- Repaired characterization of the left spectrum of a non-triangular `2 × 2` octonionic matrix
under the realness condition $b^{-1}(a - d) \in \mathbb{R}$: when $bc \neq 0$ and
$b^{-1}(a - d) = \mathrm{octOfReal}(r)$ for some $r \in \mathbb{R}$,
$\sigma_l\begin{pmatrix} a & b \\ c & d \end{pmatrix} =
\{a + bt \mid t^2 + b^{-1}(a - d)t - b^{-1}c = 0\}$. -/
theorem theorem_3_2_part2_repaired (a b c d : TauCeti.DivisionOctonionReal)
    (hbc : b * c ≠ 0) (hr : ∃ r : ℝ, b⁻¹ * (a - d) = octOfReal r) :
    octLeftSpectrum (Matrix.of ![![a, b], ![c, d]]) =
      { μ | ∃ t : TauCeti.DivisionOctonionReal,
          t ^ 2 + b⁻¹ * (a - d) * t - b⁻¹ * c = 0 ∧ μ = a + b * t } := by
  obtain ⟨r, hr_eq⟩ := hr
  ext μ
  rw [mem_octLeftSpectrum_twoByTwo_iff_associator a b c d μ hbc]
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun t => and_comm.trans (and_congr_left fun _ => ?_)
  have hassoc : ∀ x : TauCeti.DivisionOctonionReal, associator (b⁻¹ * (a - d)) t x = 0 := by
    intro x
    rw [hr_eq, associator_apply, octOfReal_mul_assoc_left, sub_self]
  constructor
  · rintro ⟨x, hx_ne, hx_eq⟩
    rw [hassoc x] at hx_eq
    exact (mul_eq_zero.mp hx_eq).resolve_right hx_ne
  · intro ht
    refine ⟨1, oct_one_ne_zero, ?_⟩
    rw [ht, zero_mul, hassoc 1]

/-- Non-vacuity witness for the hypotheses of Theorem 3.2(ii) and `theorem_3_2_part2_repaired`
with unequal diagonal entries ($a \neq d$) and non-real $a, b, c$: taking
$a = \mathbf{l}, b = \mathbf{l}, c = \mathbf{j}, d = 0$ gives $bc \neq 0$, $a \neq d$, and
$b^{-1}(a - d) = 1 \in \mathbb{R}$. -/
theorem theorem_3_2_part2_repaired_nonvacuous :
    ∃ a b c d : TauCeti.DivisionOctonionReal,
      a ≠ d ∧ b * c ≠ 0 ∧ ∃ r : ℝ, b⁻¹ * (a - d) = octOfReal r := by
  have hbc : octL * octJ ≠ 0 := by
    rw [octL_mul_octJ]
    intro h0
    have h1 := congrArg (fun z : TauCeti.DivisionOctonionReal => z.snd.imJ) h0
    simp [octJL_def] at h1
  have hL : octL ≠ 0 := left_ne_zero_of_mul hbc
  refine ⟨octL, octL, octJ, 0, hL, hbc, 1, ?_⟩
  rw [sub_zero, TauCeti.CayleyDickson.inv_mul_cancel₀ hL, octOfReal_one]

/-- Repaired characterization of the left spectrum of a `2 × 2` octonionic matrix with equal
diagonal entries ($a = d$) and $bc \neq 0$:
$\sigma_l\begin{pmatrix} a & b \\ c & a \end{pmatrix} = \{a + bt \mid t^2 - b^{-1}c = 0\}$. -/
theorem theorem_3_2_part2_repaired_diag_eq (a b c : TauCeti.DivisionOctonionReal)
    (hbc : b * c ≠ 0) :
    octLeftSpectrum (Matrix.of ![![a, b], ![c, a]]) =
      { μ | ∃ t : TauCeti.DivisionOctonionReal,
          t ^ 2 - b⁻¹ * c = 0 ∧ μ = a + b * t } := by
  have hr : ∃ r : ℝ, b⁻¹ * (a - a) = octOfReal r := ⟨0, by simp⟩
  rw [theorem_3_2_part2_repaired a b c a hbc hr]
  simp only [sub_self, mul_zero, zero_mul, add_zero]

/-- Exact left spectrum of the non-triangular `2 × 2` octonionic matrix
$\begin{pmatrix} 0 & \mathbf{l} \\ \mathbf{j} & 0 \end{pmatrix}$:
$\sigma_l(A) = \left\{ \frac{\sqrt{2}}{2}(\mathbf{l} + \mathbf{j}),\;
-\frac{\sqrt{2}}{2}(\mathbf{l} + \mathbf{j}) \right\}$. -/
theorem leftSpectrum_benchmark_example :
    octLeftSpectrum (Matrix.of ![![0, octL], ![octJ, 0]]) =
      { (√2 / 2 : ℝ) • (octL + octJ), -((√2 / 2 : ℝ) • (octL + octJ)) } := by
  have hbc : octL * octJ ≠ 0 := by
    rw [octL_mul_octJ]
    intro h0
    have h1 := congrArg (fun z : TauCeti.DivisionOctonionReal => z.snd.imJ) h0
    simp [octJL_def] at h1
  rw [theorem_3_2_part2_repaired_diag_eq 0 octL octJ hbc]
  have hL_ne : octL ≠ 0 := left_ne_zero_of_mul hbc
  have hinv : octL⁻¹ * octJ = octJL := by
    rw [← octL_mul_octJL, TauCeti.CayleyDickson.inv_mul_cancel_left₀ octJL hL_ne]
  have him : octIm (-octJL) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : TauCeti.DivisionOctonionReal => z.snd.imJ) h0
    simp [octJL_def] at h1
  have hsqrt2_sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt2_ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hrho : case3Rho 0 (-octJL) = √2 := by
    rw [case3Rho_def, octJL_def]
    simp only [TauCeti.CayleyDickson.neg_fst, Quaternion.re_zero, Quaternion.imI_zero,
      Quaternion.imJ_zero, Quaternion.imK_zero, TauCeti.CayleyDickson.neg_snd, Quaternion.re_neg,
      Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg]
    norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    field_simp
    linarith [hsqrt2_sq]
  have him_neg_JL : octIm (-octJL) = -octJL := by
    rw [octIm_neg, octIm_def, octRe_def, octJL_def]
    simp
  have hsqrt2_inv : (√2)⁻¹ = √2 / 2 := by
    field_simp
    linarith [hsqrt2_sq]
  have hzero_add : (-(0 : ℝ) + 1 * √2) / 2 = √2 / 2 := by norm_num
  have hzero_sub : (-(0 : ℝ) + -1 * √2) / 2 = -(√2 / 2) := by
    rw [neg_zero, zero_add, neg_one_mul, neg_div]
  have hroot1 :
      0 + octL * case3Root 0 (-octJL) 1 = (√2 / 2 : ℝ) • (octL + octJ) := by
    rw [case3Root_def, hrho, him_neg_JL, hzero_add, one_div, hsqrt2_inv,
      smul_neg, sub_neg_eq_add, octOfReal_eq_smul_one, ← smul_add, zero_add, mul_smul_comm,
      mul_add, mul_one, octL_mul_octJL]
  have hroot2 :
      0 + octL * case3Root 0 (-octJL) (-1) = -((√2 / 2 : ℝ) • (octL + octJ)) := by
    rw [case3Root_def, hrho, him_neg_JL, hzero_sub, neg_div,
      smul_neg, neg_smul, sub_neg_eq_add, one_div, hsqrt2_inv, octOfReal_eq_smul_one,
      ← neg_smul, ← neg_smul, ← smul_add, zero_add, mul_smul_comm, neg_smul, mul_add, mul_one,
      octL_mul_octJL, neg_smul]
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ^ 2 + octOfReal 0 * t + (-octJL) = 0 := by
      rw [octOfReal_zero, zero_mul, add_zero, ← sub_eq_add_neg, ← hinv]
      exact ht
    rcases (theorem_2_3_case3 0 (-octJL) him t).mp ht' with rfl | rfl
    · exact Or.inl hroot1
    · exact Or.inr hroot2
  · rintro (rfl | rfl)
    · refine ⟨case3Root 0 (-octJL) 1, ?_, hroot1.symm⟩
      have ht' := (theorem_2_3_case3 0 (-octJL) him (case3Root 0 (-octJL) 1)).mpr (Or.inl rfl)
      rw [octOfReal_zero, zero_mul, add_zero, ← sub_eq_add_neg] at ht'
      rw [hinv]
      exact ht'
    · refine ⟨case3Root 0 (-octJL) (-1), ?_, hroot2.symm⟩
      have ht' := (theorem_2_3_case3 0 (-octJL) him (case3Root 0 (-octJL) (-1))).mpr (Or.inr rfl)
      rw [octOfReal_zero, zero_mul, add_zero, ← sub_eq_add_neg] at ht'
      rw [hinv]
      exact ht'

end Papers.arxiv_2012_15746
