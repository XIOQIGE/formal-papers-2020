module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Glover and Mark Kempton,
   "Spectral properties of the non-backtracking matrix of a graph", arXiv:2011.09385 (v1),
   https://arxiv.org/abs/2011.09385. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2011_09385.Defs
public import Papers.arxiv_2011_09385.RegularDecompositionBase

import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.Sqrt

/-!
# Unitary Block Decomposition of `B` for Connected Regular Graphs

Formalization of the Lubetzky–Peres unitary upper-triangular block decomposition (`draft.tex`,
Section 4, Remark 2 / Theorem 4.1, citing Lubetzky–Peres) for any connected `d`-regular finite
graph `G` with `3 ≤ d`, proved completely under standard Lean axioms strictly inside
`namespace Papers.arxiv_2011_09385`.

## Main declarations

- **Main theorem**: `Papers.arxiv_2011_09385.exists_unitary_blockDiagonal_nonBacktrackingMatrix`
  and `Papers.arxiv_2011_09385.exists_unitary_blockDiagonal_nonBacktrackingMatrix_half` (with
  `N / 2 = d * n / 2`).

## Source correspondence

`arXiv:2011.09385v1` — `draft.tex:471-483` (Section 4, Remark 2 / Theorem 4.1, Lubetzky–Peres
theorem): `exists_unitary_blockDiagonal_nonBacktrackingMatrix`,
`exists_unitary_blockDiagonal_nonBacktrackingMatrix_half`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2011_09385

open Finset Matrix SimpleGraph WithLp
open scoped ComplexConjugate InnerProductSpace Polynomial

/-! ### Orthonormal Basis Construction and Lubetzky–Peres Theorem -/

section LubetzkyPeresDecomposition

private abbrev LPIndex (n m : ℕ) : Type :=
  Unit ⊕ (Fin (n - 1) × Fin 2) ⊕ Fin (m - n + 1) ⊕ Fin (m - n)

private noncomputable def lpSubmodule {V : Type*}
    (G : SimpleGraph V) (W : Submodule ℂ (G.Dart → ℂ)) :
    Submodule ℂ (EuclideanSpace ℂ G.Dart) :=
  Submodule.map (WithLp.linearEquiv 2 ℂ (G.Dart → ℂ)).symm.toLinearMap W

private lemma mem_lpSubmodule_iff {V : Type*}
    (G : SimpleGraph V) (W : Submodule ℂ (G.Dart → ℂ)) (w : EuclideanSpace ℂ G.Dart) :
    w ∈ lpSubmodule G W ↔ w.ofLp ∈ W :=
  ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hw ↦ ⟨w.ofLp, hw, WithLp.toLp_ofLp 2 w⟩⟩

private lemma finrank_lpSubmodule {V : Type*}
    (G : SimpleGraph V) (W : Submodule ℂ (G.Dart → ℂ)) :
    Module.finrank ℂ ↥(lpSubmodule G W) = Module.finrank ℂ ↥W :=
  LinearEquiv.finrank_map_eq (WithLp.linearEquiv 2 ℂ (G.Dart → ℂ)).symm W

private lemma nonBacktrackingMatrix_toLp_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : EuclideanSpace ℂ G.Dart) :
    toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (x - y).ofLp) =
      toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ x.ofLp) -
        toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ y.ofLp) := by
  rw [WithLp.ofLp_sub, Matrix.mulVec_sub, WithLp.toLp_sub]

private lemma nonBacktrackingMatrix_toLp_smul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℂ) (x : EuclideanSpace ℂ G.Dart) :
    toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (c • x).ofLp) =
      c • toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ x.ofLp) := by
  rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]

private lemma norm_smul_inv_sqrt_deg_headVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) (k : Fin (Fintype.card V)) :
    ‖((1 / Real.sqrt d : ℝ) : ℂ) • headVec G (adjEigenVec G k)‖ = 1 := by
  have hxx : ⟪adjEigenVec G k, adjEigenVec G k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (orthonormal_adjEigenVec G).norm_eq_one k, one_pow]
  have h1 : ⟪headVec G (adjEigenVec G k), headVec G (adjEigenVec G k)⟫_ℂ = (d : ℂ) := by
    rw [inner_headVec_headVec G hreg, hxx, Complex.ofReal_one, mul_one]
  rw [inner_self_eq_norm_sq_to_K] at h1
  have hnorm_sq : ‖headVec G (adjEigenVec G k)‖ ^ 2 = (d : ℝ) :=
    Complex.ofReal_injective (by simpa using h1)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_sq (norm_nonneg _), hnorm_sq, one_div,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hd0)]

private lemma inner_eq_zero_of_tauNeg_of_tauPos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u w : EuclideanSpace ℂ G.Dart}
    (hu : u.ofLp ∈ tauNegEigenspace G ℂ) (hw : w.ofLp ∈ tauPosEigenspace G ℂ) :
    ⟪u, w⟫_ℂ = 0 := by
  have hu' := (mem_tauNegEigenspace G u.ofLp).mp hu
  have hw' := (mem_tauPosEigenspace G w.ofLp).mp hw
  let rev : G.Dart ≃ G.Dart := ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩
  have hneg : ⟪u, w⟫_ℂ = -⟪u, w⟫_ℂ := calc
    ⟪u, w⟫_ℂ = ∑ d : G.Dart, w.ofLp d * star (u.ofLp d) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    _ = ∑ d : G.Dart, w.ofLp d.symm * star (u.ofLp d.symm) :=
      (Fintype.sum_equiv rev _ _ fun _ ↦ rfl).symm
    _ = -⟪u, w⟫_ℂ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hu', hw',
        Finset.sum_neg_distrib]
  exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * ⟪u, w⟫_ℂ = 0)).resolve_left
    two_ne_zero

private lemma inner_span_head_tail_eq_zero_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {k₁ k₂ : Fin (Fintype.card V)} (hne : k₁ ≠ k₂) {y₁ y₂ : EuclideanSpace ℂ G.Dart}
    (hy₁ : y₁ ∈ Submodule.span ℂ {headVec G (adjEigenVec G k₁), tailVec G (adjEigenVec G k₁)})
    (hy₂ : y₂ ∈ Submodule.span ℂ {headVec G (adjEigenVec G k₂), tailVec G (adjEigenVec G k₂)}) :
    ⟪y₁, y₂⟫_ℂ = 0 := by
  obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hy₁
  obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hy₂
  have horth : ⟪adjEigenVec G k₁, adjEigenVec G k₂⟫_ℝ = 0 :=
    (orthonormal_adjEigenVec G).inner_eq_zero hne
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_headVec_headVec G hreg, inner_headVec_tailVec G (adjMatrix_mulVec_adjEigenVec G k₁),
    inner_tailVec_headVec G (adjMatrix_mulVec_adjEigenVec G k₂),
    inner_tailVec_tailVec G hreg, horth]

private lemma inner_span_head_tail_of_null {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : EuclideanSpace ℝ V}
    {y w : EuclideanSpace ℂ G.Dart} (hy : y ∈ Submodule.span ℂ {headVec G x, tailVec G x})
    (hw : w.ofLp ∈ tauNegEigenspace G ℂ ⊓ headTailNull G ℂ ∨
      w.ofLp ∈ tauPosEigenspace G ℂ ⊓ headTailNull G ℂ) :
    ⟪y, w⟫_ℂ = 0 := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
  have hnull : w.ofLp ∈ headTailNull G ℂ := by rcases hw with ⟨_, hn⟩ | ⟨_, hn⟩ <;> exact hn
  simp [inner_add_left, inner_smul_left,
    inner_headVec_of_tauNeg_or_tauPos_inf_headTailNull G x hw,
    inner_tailVec_of_headTailNull G x hnull]

private lemma nonBacktrackingMatrix_mulVec_of_tauNeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : EuclideanSpace ℂ G.Dart}
    (hw : w.ofLp ∈ tauNegEigenspace G ℂ ⊓ headTailNull G ℂ) :
    toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ w.ofLp) = w := by
  have hker := tauNegEigenspace_inf_headTailNull_le_ker_nonBacktrackingMatrix_sub_one G ℂ hw
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_zero] at hker
  rw [hker, WithLp.toLp_ofLp]

private lemma nonBacktrackingMatrix_mulVec_of_tauPos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : EuclideanSpace ℂ G.Dart}
    (hw : w.ofLp ∈ tauPosEigenspace G ℂ ⊓ headTailNull G ℂ) :
    toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ w.ofLp) = -w := by
  have hker := tauPosEigenspace_inf_headTailNull_le_ker_nonBacktrackingMatrix_add_one G ℂ hw
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec,
    add_eq_zero_iff_eq_neg] at hker
  rw [hker, WithLp.toLp_neg, WithLp.toLp_ofLp]

private lemma headVec_tailVec_linearIndependent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (k : Fin (Fintype.card V)) (hgt : -(d : ℝ) < G.adjEigenvalues k)
    (hlt : G.adjEigenvalues k < (d : ℝ)) {a b : ℂ}
    (hab : a • headVec G (adjEigenVec G k) + b • tailVec G (adjEigenVec G k) = 0) :
    a = 0 ∧ b = 0 := by
  have hxx : ⟪adjEigenVec G k, adjEigenVec G k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (orthonormal_adjEigenVec G).norm_eq_one k, one_pow]
  have hAx := adjMatrix_mulVec_adjEigenVec G k
  have h1 : (d : ℂ) * a + (G.adjEigenvalues k : ℂ) * b = 0 := by
    have h0 : ⟪headVec G (adjEigenVec G k),
        a • headVec G (adjEigenVec G k) + b • tailVec G (adjEigenVec G k)⟫_ℂ = 0 := by
      rw [hab, inner_zero_right]
    simp only [inner_add_right, inner_smul_right, inner_headVec_headVec G hreg,
      inner_headVec_tailVec G hAx, hxx, Complex.ofReal_one, mul_one] at h0
    linear_combination h0
  have h2 : (G.adjEigenvalues k : ℂ) * a + (d : ℂ) * b = 0 := by
    have h0 : ⟪tailVec G (adjEigenVec G k),
        a • headVec G (adjEigenVec G k) + b • tailVec G (adjEigenVec G k)⟫_ℂ = 0 := by
      rw [hab, inner_zero_right]
    simp only [inner_add_right, inner_smul_right, inner_tailVec_headVec G hAx,
      inner_tailVec_tailVec G hreg, hxx, Complex.ofReal_one, mul_one] at h0
    linear_combination h0
  have hdet_ne : (d : ℂ) ^ 2 - (G.adjEigenvalues k : ℂ) ^ 2 ≠ 0 := by
    rw [show (d : ℂ) ^ 2 - (G.adjEigenvalues k : ℂ) ^ 2 =
        (((d : ℝ) ^ 2 - G.adjEigenvalues k ^ 2 : ℝ) : ℂ) by
      simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast]]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith)
  exact ⟨(mul_eq_zero.mp (by linear_combination (d : ℂ) * h1 -
      (G.adjEigenvalues k : ℂ) * h2)).resolve_left hdet_ne,
    (mul_eq_zero.mp (by linear_combination (d : ℂ) * h2 -
      (G.adjEigenvalues k : ℂ) * h1)).resolve_left hdet_ne⟩

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} (hx : ‖x‖ ≠ 0) : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ hx]

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 :=
  match j with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private structure TwoBlock {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (i : Fin (Fintype.card V - 1))
    (wExtra : EuclideanSpace ℂ G.Dart) where
  (u v : EuclideanSpace ℂ G.Dart) (θ θ' α : ℂ)
  norm_u : ‖u‖ = 1
  norm_v : ‖v‖ = 1
  orth_uv : ⟪u, v⟫_ℂ = 0
  Bu : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ u.ofLp) = θ • u
  Bv : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ v.ofLp) = α • u + θ' • v
  sum_eq : θ + θ' = (G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℂ)
  prod_eq : θ * θ' = (d : ℂ) - 1
  norm_α : ‖α‖ < 2 * ((d : ℝ) - 1)
  u_mem : u ∈ Submodule.span ℂ
    {headVec G (adjEigenVec G ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩),
     tailVec G (adjEigenVec G ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)}
  v_mem_of_ne : G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ ≠ -(d : ℝ) →
    v ∈ Submodule.span ℂ
      {headVec G (adjEigenVec G ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩),
       tailVec G (adjEigenVec G ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)}
  v_eq_of_eq : G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = -(d : ℝ) →
    v = wExtra

private lemma exists_twoBlock_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 3 ≤ d) (i : Fin (Fintype.card V - 1))
    (wExtra : EuclideanSpace ℂ G.Dart)
    (hwExtra_mem : G.IsBipartite → wExtra.ofLp ∈ tauPosEigenspace G ℂ ⊓ headTailNull G ℂ)
    (hwExtra_norm : G.IsBipartite → ‖wExtra‖ = 1)
    (hneg : G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = -(d : ℝ)) :
    Nonempty (TwoBlock G d i wExtra) := by
  let k : Fin (Fintype.card V) := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  let x : EuclideanSpace ℝ V := adjEigenVec G k
  let h : EuclideanSpace ℂ G.Dart := headVec G x
  let u : EuclideanSpace ℂ G.Dart := ((1 / Real.sqrt d : ℝ) : ℂ) • h
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hbip : G.IsBipartite := ((adjEigenvalues_succ_eq_neg_deg_iff G hconn hreg hd i).mp hneg).1
  have hAx : G.adjMatrix ℝ *ᵥ x.ofLp = G.adjEigenvalues k • x.ofLp :=
    adjMatrix_mulVec_adjEigenVec G k
  have ht : tailVec G x = -h :=
    ((adjMatrix_eigenvector_bounds G hconn hreg
      ((orthonormal_adjEigenVec G).norm_eq_one k) hAx).2.2.2 hneg).1
  have hlamC : (G.adjEigenvalues k : ℂ) = -(d : ℂ) := by
    rw [show G.adjEigenvalues k = -(d : ℝ) from hneg]; simp
  have hBu : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ u.ofLp) = (-((d : ℂ) - 1)) • u := by
    have hBh : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ h.ofLp) = (-((d : ℂ) - 1)) • h := by
      rw [nonBacktrackingMatrix_mulVec_headVec G hAx, WithLp.toLp_sub, WithLp.toLp_smul,
        WithLp.toLp_ofLp, WithLp.toLp_ofLp]
      change (G.adjEigenvalues k : ℂ) • h - tailVec G x = (-((d : ℂ) - 1)) • h
      rw [ht, hlamC]; module
    rw [nonBacktrackingMatrix_toLp_smul, hBh, smul_comm]
  refine ⟨{
    u := u, v := wExtra, θ := -((d : ℂ) - 1), θ' := -1, α := 0
    norm_u := norm_smul_inv_sqrt_deg_headVec G hreg (by omega) k, norm_v := hwExtra_norm hbip
    orth_uv := by
      rw [inner_smul_left, Complex.conj_ofReal,
        inner_headVec_of_tauNeg_or_tauPos_inf_headTailNull G x (Or.inr (hwExtra_mem hbip)),
        mul_zero]
    Bu := hBu
    Bv := by
      rw [nonBacktrackingMatrix_mulVec_of_tauPos G (hwExtra_mem hbip), zero_smul, zero_add,
        neg_one_smul]
    sum_eq := by rw [hlamC]; ring
    prod_eq := by ring
    norm_α := by simp; linarith
    u_mem := Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    v_mem_of_ne := fun hne ↦ absurd hneg hne, v_eq_of_eq := fun _ ↦ rfl }⟩

private lemma exists_twoBlock_of_vectors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 3 ≤ d) (i : Fin (Fintype.card V - 1))
    (wExtra h t : EuclideanSpace ℂ G.Dart) (θ θ' : ℂ)
    (hsum : θ + θ' = (G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℂ))
    (hprod : θ * θ' = (d : ℂ) - 1)
    (h_lin : ∀ a b : ℂ, a • h + b • t = 0 → a = 0 ∧ b = 0)
    (hBh : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ h.ofLp) =
      (G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℂ) • h - t)
    (hBt : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ t.ofLp) = ((d : ℂ) - 1) • h)
    (hh_S : h ∈ Submodule.span ℂ
      {headVec G (adjEigenVec G ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩),
       tailVec G (adjEigenVec G ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)})
    (ht_S : t ∈ Submodule.span ℂ
      {headVec G (adjEigenVec G ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩),
       tailVec G (adjEigenVec G ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)})
    (hneg : G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ ≠ -(d : ℝ)) :
    Nonempty (TwoBlock G d i wExtra) := by
  set z : EuclideanSpace ℂ G.Dart := θ • h - t
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_ne : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 1))
  have hθ_ne : θ ≠ 0 := fun h0 ↦ hd1_ne (by rw [← hprod, h0, zero_mul])
  have hz_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr fun hz0 ↦ by
    have := (h_lin θ (-1) (by simpa [z, sub_eq_add_neg] using hz0)).2; norm_num at this
  set u : EuclideanSpace ℂ G.Dart := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hu_norm : ‖u‖ = 1 := norm_inv_norm_smul hz_ne
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; simp
  have hBu : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ u.ofLp) = θ • u := by
    have hz_B : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ z.ofLp) = θ • z := by
      rw [show z = θ • h - t from rfl, nonBacktrackingMatrix_toLp_sub,
        nonBacktrackingMatrix_toLp_smul, hBh, hBt, ← hsum, ← hprod]; module
    rw [show u = ((‖z‖⁻¹ : ℝ) : ℂ) • z from rfl, nonBacktrackingMatrix_toLp_smul, hz_B, smul_comm]
  set w : EuclideanSpace ℂ G.Dart := t - ⟪u, t⟫_ℂ • u
  have hw_orth : ⟪u, w⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, huu, mul_one, sub_self]
  have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr fun hw0 ↦ by
    have ht_eq : t = ⟪u, t⟫_ℂ • u := sub_eq_zero.mp hw0
    set c : ℂ := ⟪u, t⟫_ℂ * ((‖z‖⁻¹ : ℝ) : ℂ)
    have hlin_eq : (c * θ) • h + (-c - 1) • t = 0 := by
      calc (c * θ) • h + (-c - 1) • t = c • (θ • h - t) - t := by module
        _ = ⟪u, t⟫_ℂ • u - t := by simp only [c, u, z, mul_smul]
        _ = 0 := by rw [← ht_eq, sub_self]
    obtain ⟨h1, h2⟩ := h_lin (c * θ) (-c - 1) hlin_eq
    have hc : c = -1 := by linear_combination -h2
    rw [hc, neg_one_mul, neg_eq_zero] at h1; exact hθ_ne h1
  set v : EuclideanSpace ℂ G.Dart := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hv_norm : ‖v‖ = 1 := norm_inv_norm_smul hw_ne
  have huv : ⟪u, v⟫_ℂ = 0 := by
    rw [show v = ((‖w‖⁻¹ : ℝ) : ℂ) • w from rfl, inner_smul_right, hw_orth, mul_zero]
  set cz : ℂ := (‖z‖ : ℂ)
  set cw : ℂ := (‖w‖ : ℂ)
  set p : ℂ := ⟪u, t⟫_ℂ
  set α : ℂ := cw⁻¹ * (θ' * (cz + p) - p * θ)
  have hcw_ne : cw ≠ 0 := Complex.ofReal_ne_zero.mpr hw_ne
  have hwv : cw • v = t - p • u := by
    rw [show v = ((‖w‖⁻¹ : ℝ) : ℂ) • w from rfl, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hw_ne, Complex.ofReal_one, one_smul]
  have hθh : θ • h = (cz + p) • u + cw • v := by
    have hzu : cz • u = θ • h - t := by
      rw [show u = ((‖z‖⁻¹ : ℝ) : ℂ) • z from rfl, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hz_ne, Complex.ofReal_one, one_smul]
    calc θ • h = cz • u + t := by rw [hzu]; abel
      _ = cz • u + (cw • v + p • u) := by rw [hwv]; abel
      _ = (cz + p) • u + cw • v := by module
  have hBv : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ v.ofLp) = α • u + θ' • v := by
    have hcw_Bv : cw • toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ v.ofLp) =
        (θ' * (cz + p) - p * θ) • u + (cw * θ') • v := by
      calc cw • toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ v.ofLp)
          = toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (cw • v).ofLp) :=
              (nonBacktrackingMatrix_toLp_smul G cw v).symm
        _ = toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ t.ofLp) -
              p • toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ u.ofLp) := by
              rw [hwv, nonBacktrackingMatrix_toLp_sub, nonBacktrackingMatrix_toLp_smul G p u]
        _ = (θ' * θ) • h - p • (θ • u) := by rw [hBt, hBu, ← hprod, mul_comm θ θ']
        _ = θ' • ((cz + p) • u + cw • v) - p • (θ • u) := by rw [← hθh, mul_smul]
        _ = (θ' * (cz + p) - p * θ) • u + (cw * θ') • v := by module
    calc toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ v.ofLp)
        = cw⁻¹ • (cw • toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ v.ofLp)) := by
            rw [smul_smul, inv_mul_cancel₀ hcw_ne, one_smul]
      _ = cw⁻¹ • ((θ' * (cz + p) - p * θ) • u + (cw * θ') • v) := by rw [hcw_Bv]
      _ = α • u + θ' • v := by
            rw [smul_add, smul_smul cw⁻¹ _ u, smul_smul cw⁻¹ _ v, ← mul_assoc cw⁻¹ cw θ',
              inv_mul_cancel₀ hcw_ne, one_mul]
  have hα_bound : ‖α‖ < 2 * ((d : ℝ) - 1) := by
    have hα_eq : α = ⟪u, toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ v.ofLp)⟫_ℂ := by
      rw [hBv, inner_add_right, inner_smul_right u u α, inner_smul_right u v θ', huu, huv,
        mul_one, mul_zero, add_zero]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) u (toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ v.ofLp))
    have hBn := norm_nonBacktrackingMatrix_mulVec_le G hreg (by omega) v
    rw [← hα_eq, hu_norm, one_mul] at hcs; rw [hv_norm, mul_one] at hBn
    exact (hcs.trans hBn).trans_lt (by linarith [hd_real])
  let S := Submodule.span ℂ
    ({headVec G (adjEigenVec G ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩),
      tailVec G (adjEigenVec G ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)} :
        Set (EuclideanSpace ℂ G.Dart))
  have hu_S : u ∈ S := S.smul_mem _ (S.sub_mem (S.smul_mem θ hh_S) ht_S)
  exact ⟨{
    u := u, v := v, θ := θ, θ' := θ', α := α, norm_u := hu_norm, norm_v := hv_norm,
    orth_uv := huv, Bu := hBu, Bv := hBv, sum_eq := hsum, prod_eq := hprod,
    norm_α := hα_bound, u_mem := hu_S,
    v_mem_of_ne := fun _ ↦ S.smul_mem _ (S.sub_mem ht_S (S.smul_mem _ hu_S)),
    v_eq_of_eq := fun hEq ↦ absurd hEq hneg }⟩

private lemma exists_twoBlock_reg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 3 ≤ d) (i : Fin (Fintype.card V - 1))
    (wExtra : EuclideanSpace ℂ G.Dart)
    (hneg : G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ ≠ -(d : ℝ)) :
    Nonempty (TwoBlock G d i wExtra) := by
  let k : Fin (Fintype.card V) := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  let x : EuclideanSpace ℝ V := adjEigenVec G k
  let h : EuclideanSpace ℂ G.Dart := headVec G x
  let t : EuclideanSpace ℂ G.Dart := tailVec G x
  let lamC : ℂ := (G.adjEigenvalues k : ℂ)
  let disc : ℂ := lamC ^ 2 - 4 * ((d : ℂ) - 1)
  let θ : ℂ := (lamC + Complex.sqrt disc) / 2
  let θ' : ℂ := (lamC - Complex.sqrt disc) / 2
  have hAx : G.adjMatrix ℝ *ᵥ x.ofLp = G.adjEigenvalues k • x.ofLp :=
    adjMatrix_mulVec_adjEigenVec G k
  have hgt : -(d : ℝ) < G.adjEigenvalues k :=
    (adjMatrix_eigenvector_bounds G hconn hreg
      ((orthonormal_adjEigenVec G).norm_eq_one k) hAx).1.lt_of_ne (Ne.symm hneg)
  have hlt : G.adjEigenvalues k < (d : ℝ) := adjEigenvalues_succ_lt_deg G hconn hreg i
  have h_lin : ∀ a b : ℂ, a • h + b • t = 0 → a = 0 ∧ b = 0 :=
    fun _ _ hab ↦ headVec_tailVec_linearIndependent G hreg k hgt hlt hab
  have hsum : θ + θ' = lamC := by simp only [θ, θ']; ring
  have hprod : θ * θ' = (d : ℂ) - 1 := by
    calc θ * θ' = (lamC ^ 2 - Complex.sqrt disc ^ 2) / 4 := by simp only [θ, θ']; ring
      _ = (lamC ^ 2 - (lamC ^ 2 - 4 * ((d : ℂ) - 1))) / 4 := by rw [Complex.sq_sqrt disc]
      _ = (d : ℂ) - 1 := by ring
  have hBh : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ h.ofLp) = lamC • h - t := by
    rw [nonBacktrackingMatrix_mulVec_headVec G hAx, WithLp.toLp_sub, WithLp.toLp_smul,
      WithLp.toLp_ofLp, WithLp.toLp_ofLp]
  have hBt : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ t.ofLp) = ((d : ℂ) - 1) • h := by
    rw [nonBacktrackingMatrix_mulVec_tailVec G hreg, WithLp.toLp_smul, WithLp.toLp_ofLp]
  let S := Submodule.span ℂ ({h, t} : Set (EuclideanSpace ℂ G.Dart))
  have hh_S : h ∈ S := Submodule.subset_span (Set.mem_insert _ _)
  have ht_S : t ∈ S := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact exists_twoBlock_of_vectors G hreg hd i wExtra h t θ θ' hsum hprod h_lin hBh hBt
    hh_S ht_S hneg

private lemma exists_twoBlock {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 3 ≤ d) (i : Fin (Fintype.card V - 1))
    (wExtra : EuclideanSpace ℂ G.Dart)
    (hwExtra_mem : G.IsBipartite → wExtra.ofLp ∈ tauPosEigenspace G ℂ ⊓ headTailNull G ℂ)
    (hwExtra_norm : G.IsBipartite → ‖wExtra‖ = 1) : Nonempty (TwoBlock G d i wExtra) :=
  if hneg : G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = -(d : ℝ) then
    exists_twoBlock_neg G hconn hreg hd i wExtra hwExtra_mem hwExtra_norm hneg
  else exists_twoBlock_reg G hconn hreg hd i wExtra hneg

private lemma lubetzkyPeres_matrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (vFam : LPIndex (Fintype.card V) #G.edgeFinset → EuclideanSpace ℂ G.Dart)
    (hon : Orthonormal ℂ vFam) (θ θ' α : Fin (Fintype.card V - 1) → ℂ)
    (hv0 : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (vFam (Sum.inl ())).ofLp) =
      ((d : ℂ) - 1) • vFam (Sum.inl ()))
    (hu : ∀ j, toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (vFam (Sum.inr (Sum.inl (j, 0)))).ofLp) =
      θ j • vFam (Sum.inr (Sum.inl (j, 0))))
    (hv : ∀ j, toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (vFam (Sum.inr (Sum.inl (j, 1)))).ofLp) =
      α j • vFam (Sum.inr (Sum.inl (j, 0))) + θ' j • vFam (Sum.inr (Sum.inl (j, 1))))
    (hneg : ∀ a, toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (vFam (Sum.inr (Sum.inr (Sum.inl a)))).ofLp) =
      vFam (Sum.inr (Sum.inr (Sum.inl a))))
    (hpos : ∀ b, toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (vFam (Sum.inr (Sum.inr (Sum.inr b)))).ofLp) =
      -vFam (Sum.inr (Sum.inr (Sum.inr b)))) :
    (Matrix.of fun k₁ k₂ ↦ ⟪vFam k₁, toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (vFam k₂).ofLp)⟫_ℂ) =
      lubetzkyPeresBlockMatrix d θ θ' α := by
  have hon_ite : ∀ p q, ⟪vFam p, vFam q⟫_ℂ = if p = q then 1 else 0 := orthonormal_iff_ite.mp hon
  ext k₁ k₂; rw [Matrix.of_apply]
  rcases k₂ with ⟨⟩ | ⟨⟨j, j₂⟩ | ⟨a₂ | b₂⟩⟩
  · have h1 := hon_ite k₁ (Sum.inl ())
    rw [hv0, inner_smul_right, h1]; rcases k₁ with ⟨⟩ | ⟨⟨i, i₂⟩ | ⟨a₁ | b₁⟩⟩ <;> simp
  · rcases fin2_cases j₂ with rfl | rfl
    · have h1 := hon_ite k₁ (Sum.inr (Sum.inl (j, 0)))
      rw [hu, inner_smul_right, h1]; rcases k₁ with ⟨⟩ | ⟨⟨i, i₂⟩ | ⟨a₁ | b₁⟩⟩
      · simp
      · rcases fin2_cases i₂ with rfl | rfl <;> by_cases hij : i = j <;> simp [hij]
      · simp
      · simp
    · have h1 := hon_ite k₁ (Sum.inr (Sum.inl (j, 0)))
      have h2 := hon_ite k₁ (Sum.inr (Sum.inl (j, 1)))
      rw [hv, inner_add_right, inner_smul_right, inner_smul_right, h1, h2]
      rcases k₁ with ⟨⟩ | ⟨⟨i, i₂⟩ | ⟨a₁ | b₁⟩⟩
      · simp
      · rcases fin2_cases i₂ with rfl | rfl <;> by_cases hij : i = j <;> simp [hij]
      · simp
      · simp
  · have h1 := hon_ite k₁ (Sum.inr (Sum.inr (Sum.inl a₂)))
    rw [hneg, h1]; rcases k₁ with ⟨⟩ | ⟨⟨i, i₂⟩ | ⟨a₁ | b₁⟩⟩ <;>
      [simp; simp; (by_cases ha : a₁ = a₂ <;> simp [ha]); simp]
  · have h1 := hon_ite k₁ (Sum.inr (Sum.inr (Sum.inr b₂)))
    rw [hpos, inner_neg_right, h1]; rcases k₁ with ⟨⟩ | ⟨⟨i, i₂⟩ | ⟨a₁ | b₁⟩⟩ <;>
      [simp; simp; simp; (by_cases hb : b₁ = b₂ <;> simp [hb])]

private lemma exists_lp_orthonormal_family {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 3 ≤ d) :
    ∃ (vFam : LPIndex (Fintype.card V) #G.edgeFinset → EuclideanSpace ℂ G.Dart)
      (θ θ' α : Fin (Fintype.card V - 1) → ℂ),
      Orthonormal ℂ vFam ∧
      toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (vFam (Sum.inl ())).ofLp) =
        ((d : ℂ) - 1) • vFam (Sum.inl ()) ∧
      (∀ j, toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (vFam (Sum.inr (Sum.inl (j, 0)))).ofLp) =
        θ j • vFam (Sum.inr (Sum.inl (j, 0)))) ∧
      (∀ j, toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (vFam (Sum.inr (Sum.inl (j, 1)))).ofLp) =
        α j • vFam (Sum.inr (Sum.inl (j, 0))) + θ' j • vFam (Sum.inr (Sum.inl (j, 1)))) ∧
      (∀ a, toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (vFam (Sum.inr (Sum.inr (Sum.inl a)))).ofLp) =
        vFam (Sum.inr (Sum.inr (Sum.inl a)))) ∧
      (∀ b, toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (vFam (Sum.inr (Sum.inr (Sum.inr b)))).ofLp) =
        -vFam (Sum.inr (Sum.inr (Sum.inr b)))) ∧
      (∀ i : Fin (Fintype.card V - 1),
        let lam : ℂ := (G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℂ)
        θ i ^ 2 - lam * θ i + ((d : ℂ) - 1) = 0 ∧
        θ' i ^ 2 - lam * θ' i + ((d : ℂ) - 1) = 0 ∧
        (Polynomial.X - Polynomial.C (θ i)) * (Polynomial.X - Polynomial.C (θ' i)) =
          Polynomial.X ^ 2 - Polynomial.C lam * Polynomial.X + Polynomial.C ((d : ℂ) - 1) ∧
        ‖α i‖ < 2 * ((d : ℝ) - 1)) := by
  classical
  have : Nonempty V := hconn.nonempty
  have hle : Fintype.card V ≤ #G.edgeFinset :=
    card_le_card_edgeFinset_of_isRegularOfDegree G hreg (by omega)
  let Wneg := lpSubmodule G (tauNegEigenspace G ℂ ⊓ headTailNull G ℂ)
  let Wpos := lpSubmodule G (tauPosEigenspace G ℂ ⊓ headTailNull G ℂ)
  have hdim_neg : Module.finrank ℂ ↥Wneg = #G.edgeFinset - Fintype.card V + 1 := by
    rw [finrank_lpSubmodule, finrank_tauNegEigenspace_inf_headTailNull G ℂ hconn]; omega
  have hdim_pos : Module.finrank ℂ ↥Wpos =
      if G.IsBipartite then #G.edgeFinset - Fintype.card V + 1
      else #G.edgeFinset - Fintype.card V := by
    rw [finrank_lpSubmodule, finrank_tauPosEigenspace_inf_headTailNull G ℂ hconn]
    split_ifs <;> omega
  have hle_pos : #G.edgeFinset - Fintype.card V ≤ Module.finrank ℂ ↥Wpos := by
    rw [hdim_pos]; split_ifs <;> omega
  let bNeg := stdOrthonormalBasis ℂ ↥Wneg
  let bPos := stdOrthonormalBasis ℂ ↥Wpos
  let wNeg : Fin (#G.edgeFinset - Fintype.card V + 1) → EuclideanSpace ℂ G.Dart :=
    fun a ↦ (bNeg (a.cast hdim_neg.symm)).1
  let wPos : Fin (#G.edgeFinset - Fintype.card V) → EuclideanSpace ℂ G.Dart :=
    fun b ↦ (bPos (Fin.castLE hle_pos b)).1
  let wExtra : EuclideanSpace ℂ G.Dart :=
    if h : #G.edgeFinset - Fintype.card V < Module.finrank ℂ ↥Wpos then
      (bPos ⟨#G.edgeFinset - Fintype.card V, h⟩).1
    else 0
  have hwExtra_lt : G.IsBipartite → #G.edgeFinset - Fintype.card V < Module.finrank ℂ ↥Wpos :=
    fun hbip ↦ by rw [hdim_pos, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hbip))]; omega
  have hwExtra_eq : ∀ hbip : G.IsBipartite,
      wExtra = (bPos ⟨#G.edgeFinset - Fintype.card V, hwExtra_lt hbip⟩).1 := fun hbip ↦ by
    dsimp only [wExtra]; split_ifs with h <;> [rfl; exact absurd (hwExtra_lt hbip) h]
  have hwExtra_mem : G.IsBipartite → wExtra.ofLp ∈ tauPosEigenspace G ℂ ⊓ headTailNull G ℂ :=
    fun hbip ↦ by
      rw [hwExtra_eq hbip, ← mem_lpSubmodule_iff G]
      exact (bPos ⟨#G.edgeFinset - Fintype.card V, hwExtra_lt hbip⟩).2
  have hwExtra_norm : G.IsBipartite → ‖wExtra‖ = 1 := fun hbip ↦ by
    rw [hwExtra_eq hbip, ← AddSubgroupClass.coe_norm]; exact bPos.norm_eq_one _
  let k₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let x₀ := adjEigenVec G k₀
  let v₀ : EuclideanSpace ℂ G.Dart := ((1 / Real.sqrt d : ℝ) : ℂ) • headVec G x₀
  have hv₀_norm : ‖v₀‖ = 1 := norm_smul_inv_sqrt_deg_headVec G hreg (by omega) k₀
  have hv₀_B : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ v₀.ofLp) = ((d : ℂ) - 1) • v₀ := by
    have hx₀_Ax : G.adjMatrix ℝ *ᵥ x₀.ofLp = (d : ℝ) • x₀.ofLp := by
      have h1 := adjMatrix_mulVec_adjEigenVec G k₀
      rwa [adjEigenvalues_zero_eq_of_connected_isRegularOfDegree G hconn hreg] at h1
    have hconst : ∀ u v : V, x₀ u = x₀ v :=
      (adjMatrix_eigenvector_bounds G hconn hreg ((orthonormal_adjEigenVec G).norm_eq_one k₀)
        hx₀_Ax).2.2.1 rfl
    have hth : tailVec G x₀ = headVec G x₀ := by
      ext e; simp [tailVec_apply, headVec_apply, hconst e.fst e.snd]
    have hBh : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (headVec G x₀).ofLp) =
        ((d : ℂ) - 1) • headVec G x₀ := by
      rw [nonBacktrackingMatrix_mulVec_headVec G hx₀_Ax, WithLp.toLp_sub, WithLp.toLp_smul,
        WithLp.toLp_ofLp, WithLp.toLp_ofLp, hth]; module
    rw [show v₀ = ((1 / Real.sqrt d : ℝ) : ℂ) • headVec G x₀ from rfl,
      nonBacktrackingMatrix_toLp_smul, hBh, smul_comm]
  let tb : ∀ i : Fin (Fintype.card V - 1), TwoBlock G d i wExtra := fun i ↦
    Classical.choice (exists_twoBlock G hconn hreg hd i wExtra hwExtra_mem hwExtra_norm)
  let vFam : LPIndex (Fintype.card V) #G.edgeFinset → EuclideanSpace ℂ G.Dart := fun k ↦
    match k with
    | Sum.inl () => v₀
    | Sum.inr (Sum.inl (i, 0)) => (tb i).u
    | Sum.inr (Sum.inl (i, 1)) => (tb i).v
    | Sum.inr (Sum.inr (Sum.inl a)) => wNeg a
    | Sum.inr (Sum.inr (Sum.inr b)) => wPos b
  have hwNeg_mem : ∀ a, (wNeg a).ofLp ∈ tauNegEigenspace G ℂ ⊓ headTailNull G ℂ := fun a ↦
    (mem_lpSubmodule_iff G _ _).mp (bNeg (a.cast hdim_neg.symm)).2
  have hwPos_mem : ∀ b, (wPos b).ofLp ∈ tauPosEigenspace G ℂ ⊓ headTailNull G ℂ := fun b ↦
    (mem_lpSubmodule_iff G _ _).mp (bPos (Fin.castLE hle_pos b)).2
  have hv₀_span : v₀ ∈ Submodule.span ℂ {headVec G x₀, tailVec G x₀} :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  have hv_norm : ∀ p, ‖vFam p‖ = 1 := by
    rintro (⟨⟩ | ⟨⟨i, j⟩ | ⟨a | b⟩⟩)
    · exact hv₀_norm
    · rcases fin2_cases j with rfl | rfl <;> [exact (tb i).norm_u; exact (tb i).norm_v]
    · rw [← AddSubgroupClass.coe_norm]; exact bNeg.norm_eq_one _
    · rw [← AddSubgroupClass.coe_norm]; exact bPos.norm_eq_one _
  have hspan_w : ∀ {k : Fin (Fintype.card V)} {y : EuclideanSpace ℂ G.Dart},
      y ∈ Submodule.span ℂ {headVec G (adjEigenVec G k), tailVec G (adjEigenVec G k)} →
      ∀ q : LPIndex (Fintype.card V) #G.edgeFinset,
        (q = Sum.inl () → k ≠ k₀) →
        (∀ i, q = Sum.inr (Sum.inl (i, 0)) → k ≠ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) →
        (∀ i, q = Sum.inr (Sum.inl (i, 1)) →
          G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ ≠ -(d : ℝ) →
          k ≠ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) →
        ⟪y, vFam q⟫_ℂ = 0 := by
    intro k y hy q hq0 hq1 hq2
    rcases q with ⟨⟩ | ⟨⟨i, j⟩ | ⟨a | b⟩⟩
    · exact inner_span_head_tail_eq_zero_of_ne G hreg (hq0 rfl) hy hv₀_span
    · rcases fin2_cases j with rfl | rfl
      · exact inner_span_head_tail_eq_zero_of_ne G hreg (hq1 i rfl) hy (tb i).u_mem
      · by_cases heq : G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = -(d : ℝ)
        · have hbip := ((adjEigenvalues_succ_eq_neg_deg_iff G hconn hreg hd i).mp heq).1
          change ⟪y, (tb i).v⟫_ℂ = 0; rw [(tb i).v_eq_of_eq heq]
          exact inner_span_head_tail_of_null G hy (Or.inr (hwExtra_mem hbip))
        · exact inner_span_head_tail_eq_zero_of_ne G hreg (hq2 i rfl heq) hy
            ((tb i).v_mem_of_ne heq)
    · exact inner_span_head_tail_of_null G hy (Or.inl (hwNeg_mem a))
    · exact inner_span_head_tail_of_null G hy (Or.inr (hwPos_mem b))
  have h_left_orth : ∀ p q : LPIndex (Fintype.card V) #G.edgeFinset, p ≠ q →
      (p = Sum.inl () ∨ ∃ ij, p = Sum.inr (Sum.inl ij)) → ⟪vFam p, vFam q⟫_ℂ = 0 := by
    intro p q hpq hp
    rcases hp with rfl | ⟨⟨i, j⟩, rfl⟩
    · exact hspan_w hv₀_span q (fun h ↦ absurd h.symm hpq)
        (fun _ _ ↦ Fin.ne_of_val_ne (by simp [k₀]))
        (fun _ _ _ ↦ Fin.ne_of_val_ne (by simp [k₀]))
    · rcases fin2_cases j with rfl | rfl
      · by_cases hq : q = Sum.inr (Sum.inl (i, 1))
        · subst hq; exact (tb i).orth_uv
        · exact hspan_w (tb i).u_mem q (fun _ ↦ Fin.ne_of_val_ne (by simp [k₀]))
            (fun i' hi' ↦ Fin.ne_of_val_ne fun h ↦ hpq (by
              have hii : i = i' := Fin.ext (by simp at h; omega); rw [hi', hii]))
            (fun i' hi' _ ↦ Fin.ne_of_val_ne fun h ↦ hq (by
              have hii : i = i' := Fin.ext (by simp at h; omega); rw [hi', hii]))
      · by_cases heq : G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = -(d : ℝ)
        · have hbip := ((adjEigenvalues_succ_eq_neg_deg_iff G hconn hreg hd i).mp heq).1
          change ⟪(tb i).v, vFam q⟫_ℂ = 0; rw [(tb i).v_eq_of_eq heq]
          rcases q with ⟨⟩ | ⟨⟨i', j'⟩ | ⟨a' | b'⟩⟩
          · exact inner_eq_zero_symm.mp
              (inner_span_head_tail_of_null G hv₀_span (Or.inr (hwExtra_mem hbip)))
          · rcases fin2_cases j' with rfl | rfl
            · exact inner_eq_zero_symm.mp
                (inner_span_head_tail_of_null G (tb i').u_mem (Or.inr (hwExtra_mem hbip)))
            · have heq' : G.adjEigenvalues ⟨i'.val + 1, Nat.add_lt_of_lt_sub i'.isLt⟩ ≠
                  -(d : ℝ) := fun h' ↦ by
                have h1 := ((adjEigenvalues_succ_eq_neg_deg_iff G hconn hreg hd i).mp heq).2
                have h2 := ((adjEigenvalues_succ_eq_neg_deg_iff G hconn hreg hd i').mp h').2
                exact hpq (by rw [Fin.ext (by omega : i.val = i'.val)])
              exact inner_eq_zero_symm.mp (inner_span_head_tail_of_null G
                ((tb i').v_mem_of_ne heq') (Or.inr (hwExtra_mem hbip)))
          · exact inner_eq_zero_symm.mp (inner_eq_zero_of_tauNeg_of_tauPos G
              (hwNeg_mem a').1 (hwExtra_mem hbip).1)
          · rw [hwExtra_eq hbip, ← Submodule.coe_inner]
            exact bPos.inner_eq_zero (Fin.ne_of_val_ne (by simp; omega))
        · by_cases hq : q = Sum.inr (Sum.inl (i, 0))
          · subst hq; exact inner_eq_zero_symm.mp (tb i).orth_uv
          · exact hspan_w ((tb i).v_mem_of_ne heq) q (fun _ ↦ Fin.ne_of_val_ne (by simp [k₀]))
              (fun i' hi' ↦ Fin.ne_of_val_ne fun h ↦ hq (by
                have hii : i = i' := Fin.ext (by simp at h; omega); rw [hi', hii]))
              (fun i' hi' _ ↦ Fin.ne_of_val_ne fun h ↦ hpq (by
                have hii : i = i' := Fin.ext (by simp at h; omega); rw [hi', hii]))
  have hv_orth : Pairwise fun p q ↦ ⟪vFam p, vFam q⟫_ℂ = 0 := by
    intro p q hpq
    rcases p with ⟨⟩ | ⟨ij | ⟨a | b⟩⟩
    · exact h_left_orth _ q hpq (Or.inl rfl)
    · exact h_left_orth _ q hpq (Or.inr ⟨ij, rfl⟩)
    · rcases q with ⟨⟩ | ⟨ij' | ⟨a' | b'⟩⟩
      · exact inner_eq_zero_symm.mp (h_left_orth _ _ hpq.symm (Or.inl rfl))
      · exact inner_eq_zero_symm.mp (h_left_orth _ _ hpq.symm (Or.inr ⟨ij', rfl⟩))
      · rw [← Submodule.coe_inner]
        exact bNeg.inner_eq_zero (Fin.ne_of_val_ne fun h ↦ hpq (by
          have ha : a = a' := Fin.ext (by simpa using h); exact ha ▸ rfl))
      · exact inner_eq_zero_of_tauNeg_of_tauPos G (hwNeg_mem a).1 (hwPos_mem b').1
    · rcases q with ⟨⟩ | ⟨ij' | ⟨a' | b'⟩⟩
      · exact inner_eq_zero_symm.mp (h_left_orth _ _ hpq.symm (Or.inl rfl))
      · exact inner_eq_zero_symm.mp (h_left_orth _ _ hpq.symm (Or.inr ⟨ij', rfl⟩))
      · exact inner_eq_zero_symm.mp (inner_eq_zero_of_tauNeg_of_tauPos G
          (hwNeg_mem a').1 (hwPos_mem b).1)
      · rw [← Submodule.coe_inner]
        exact bPos.inner_eq_zero (Fin.ne_of_val_ne fun h ↦ hpq (by
          have hb : b = b' := Fin.ext (by simpa using h); exact hb ▸ rfl))
  refine ⟨vFam, (fun i ↦ (tb i).θ), (fun i ↦ (tb i).θ'), (fun i ↦ (tb i).α),
    ⟨hv_norm, hv_orth⟩, hv₀_B, (fun j ↦ (tb j).Bu), (fun j ↦ (tb j).Bv),
    (fun a ↦ nonBacktrackingMatrix_mulVec_of_tauNeg G (hwNeg_mem a)),
    (fun b ↦ nonBacktrackingMatrix_mulVec_of_tauPos G (hwPos_mem b)), fun i ↦ ?_⟩
  refine ⟨?_, ?_, ?_, (tb i).norm_α⟩
  · dsimp only; rw [← (tb i).sum_eq, ← (tb i).prod_eq]; ring
  · dsimp only; rw [← (tb i).sum_eq, ← (tb i).prod_eq]; ring
  · dsimp only
    rw [← (tb i).sum_eq, ← (tb i).prod_eq, map_add Polynomial.C, map_mul Polynomial.C]; ring

/-- **Lubetzky–Peres unitary block decomposition (`draft.tex:471-483`)**: for any connected
`d`-regular finite graph `G` with `3 ≤ d`, `nonBacktrackingMatrix G ℂ` is unitarily similar (up
to reindexing by `e`) to `lubetzkyPeresBlockMatrix d θ θ' α`, where `θ i` and `θ' i` are the
roots of `X ^ 2 - λ_{i+1} X + (d - 1)` and `‖α i‖ < 2 * (d - 1)`. -/
theorem exists_unitary_blockDiagonal_nonBacktrackingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 3 ≤ d) :
    ∃ (U : Matrix G.Dart G.Dart ℂ)
      (e : G.Dart ≃ Unit ⊕ (Fin (Fintype.card V - 1) × Fin 2) ⊕
        Fin (#G.edgeFinset - Fintype.card V + 1) ⊕
        Fin (#G.edgeFinset - Fintype.card V))
      (θ θ' α : Fin (Fintype.card V - 1) → ℂ),
      U ∈ Matrix.unitaryGroup G.Dart ℂ ∧
        (Uᴴ * nonBacktrackingMatrix G ℂ * U).reindex e e =
          lubetzkyPeresBlockMatrix d θ θ' α ∧
        ∀ i : Fin (Fintype.card V - 1),
          let lam : ℂ := (G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℂ)
          θ i ^ 2 - lam * θ i + ((d : ℂ) - 1) = 0 ∧
          θ' i ^ 2 - lam * θ' i + ((d : ℂ) - 1) = 0 ∧
          (Polynomial.X - Polynomial.C (θ i)) * (Polynomial.X - Polynomial.C (θ' i)) =
            Polynomial.X ^ 2 - Polynomial.C lam * Polynomial.X +
              Polynomial.C ((d : ℂ) - 1) ∧
          ‖α i‖ < 2 * ((d : ℝ) - 1) := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨vFam, θ, θ', α, hon, hv0, hu, hv, hneg, hpos, hspec⟩ :=
    exists_lp_orthonormal_family G hconn hreg hd
  have hcard : Fintype.card (LPIndex (Fintype.card V) #G.edgeFinset) =
      Module.finrank ℂ (EuclideanSpace ℂ G.Dart) := by
    rw [finrank_euclideanSpace]; exact card_lubetzkyPeresIndex_eq_card_dart G hreg (by omega)
  let bBasis : OrthonormalBasis (LPIndex (Fintype.card V) #G.edgeFinset) ℂ
      (EuclideanSpace ℂ G.Dart) :=
    OrthonormalBasis.mk hon
      (le_of_eq (hon.linearIndependent.span_eq_top_of_card_eq_finrank hcard).symm)
  have hb_eq : ∀ p, bBasis p = vFam p := fun p ↦ by rw [OrthonormalBasis.coe_mk]
  let e : G.Dart ≃ LPIndex (Fintype.card V) #G.edgeFinset :=
    Fintype.equivOfCardEq (card_lubetzkyPeresIndex_eq_card_dart G hreg (by omega)).symm
  obtain ⟨hU_mem, hU_conj⟩ := unitary_basis_conj_reindex bBasis e (nonBacktrackingMatrix G ℂ)
  refine ⟨(EuclideanSpace.basisFun G.Dart ℂ).toBasis.toMatrix (bBasis.reindex e.symm).toBasis, e,
    θ, θ', α, hU_mem, ?_, hspec⟩
  rw [hU_conj]
  have hM : (Matrix.of fun k₁ k₂ ↦
        ⟪bBasis k₁, toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (bBasis k₂).ofLp)⟫_ℂ) =
      Matrix.of fun k₁ k₂ ↦
        ⟪vFam k₁, toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ (vFam k₂).ofLp)⟫_ℂ := by
    ext k₁ k₂; simp only [Matrix.of_apply, hb_eq]
  rw [hM]
  exact lubetzkyPeres_matrix_eq G d vFam hon θ θ' α hv0 hu hv hneg hpos

/-- **Lubetzky–Peres unitary block decomposition (`N / 2 = d * n / 2` form, `draft.tex:471-483`)**:
equivalent formulation over `Fin (d * Fintype.card V / 2 - Fintype.card V + 1)` and
`Fin (d * Fintype.card V / 2 - Fintype.card V)`. -/
theorem exists_unitary_blockDiagonal_nonBacktrackingMatrix_half {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 3 ≤ d) :
    ∃ (U : Matrix G.Dart G.Dart ℂ)
      (e : G.Dart ≃ Unit ⊕ (Fin (Fintype.card V - 1) × Fin 2) ⊕
        Fin (d * Fintype.card V / 2 - Fintype.card V + 1) ⊕
        Fin (d * Fintype.card V / 2 - Fintype.card V))
      (θ θ' α : Fin (Fintype.card V - 1) → ℂ),
      U ∈ Matrix.unitaryGroup G.Dart ℂ ∧
        (Uᴴ * nonBacktrackingMatrix G ℂ * U).reindex e e =
          lubetzkyPeresBlockMatrix d θ θ' α ∧
        ∀ i : Fin (Fintype.card V - 1),
          let lam : ℂ := (G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℂ)
          θ i ^ 2 - lam * θ i + ((d : ℂ) - 1) = 0 ∧
          θ' i ^ 2 - lam * θ' i + ((d : ℂ) - 1) = 0 ∧
          (Polynomial.X - Polynomial.C (θ i)) * (Polynomial.X - Polynomial.C (θ' i)) =
            Polynomial.X ^ 2 - Polynomial.C lam * Polynomial.X +
              Polynomial.C ((d : ℂ) - 1) ∧
          ‖α i‖ < 2 * ((d : ℝ) - 1) := by
  obtain ⟨U, e, θ, θ', α, hU, hblk, hspec⟩ :=
    exists_unitary_blockDiagonal_nonBacktrackingMatrix G hconn hreg hd
  have h_edge : #G.edgeFinset = d * Fintype.card V / 2 := by
    have h2 := twice_card_edgeFinset_eq_mul_of_isRegularOfDegree G hreg; omega
  let ePos := finCongr (congrArg (· - Fintype.card V + 1) h_edge)
  let eNeg := finCongr (congrArg (· - Fintype.card V) h_edge)
  let f := Equiv.sumCongr (Equiv.refl Unit)
    (Equiv.sumCongr (Equiv.refl (Fin (Fintype.card V - 1) × Fin 2)) (Equiv.sumCongr ePos eNeg))
  refine ⟨U, e.trans f, θ, θ', α, hU, ?_, hspec⟩
  ext k₁ k₂
  have h1 : (Uᴴ * nonBacktrackingMatrix G ℂ * U).reindex (e.trans f) (e.trans f) k₁ k₂ =
      ((Uᴴ * nonBacktrackingMatrix G ℂ * U).reindex e e).reindex f f k₁ k₂ := rfl
  rw [h1, hblk]
  rcases k₁ with ⟨⟩ | ⟨⟨i₁, j₁⟩ | ⟨a₁ | b₁⟩⟩ <;> rcases k₂ with ⟨⟩ | ⟨⟨i₂, j₂⟩ | ⟨a₂ | b₂⟩⟩
  all_goals simp [f, ePos.symm.injective.eq_iff, eNeg.symm.injective.eq_iff]

end LubetzkyPeresDecomposition

end Papers.arxiv_2011_09385
