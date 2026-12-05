module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Snowball, Sheehan Olver, "Sparse
   spectral methods for partial differential equations on spherical caps", arXiv:2012.11493,
   https://arxiv.org/abs/2012.11493. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11493.LaplacianFormulas

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.ComputeDegree
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
/-!
# Sparse Differential and Parameter-Conversion Operators on Spherical Caps

Formalizes Section 3 (Definitions 5–6 `\label{def:differentialoperators}` and
`\label{def:parametertransformationoperators}`, Theorem 1
`\label{theorem:sparsityofdifferentialoperators}`, Lemma 4
`\label{lemma:sparsityofparametertransformationoperators}`, and boundary vanishing of weighted
expansions) of Snowball & Olver (`arXiv:2012.11493`) via Fourier-mode block matrices. Further PDE
operators (§3.1), variable-coefficient operator Clenshaw (§4.6), and PDE discretizations (§5) are
formalized in `SpectralPDE.lean`.

In Theorem `\label{theorem:sparsityofdifferentialoperators}` (lines 594–595), the stated sub-block
bandwidths `(0, 4)` and `(4, 0)` hold for $\tilde a = 2$; for general integer $\tilde a \ge 2$ the
sharp sub-block bandwidths are `(0, 2 * aTilde)` and `(2 * aTilde, 0)` (see `Errata.lean`).
-/

@[expose] public section

open Finset MeasureTheory Polynomial Set
open scoped ContDiff Manifold Matrix Polynomial Real
namespace Papers.arxiv_2012_11493
/-- Coefficient vector indexed by azimuthal Fourier mode `k` and intra-mode position up to `N`. -/
abbrev ModeVec (N : ℕ) := ∀ k : ℕ, Fin (modeBlockSize N k) → ℝ
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "ΔS" => TauCeti.Manifold.laplaceBeltrami (𝓡 2)
local notation "MBlk(" M ", " N ", " k ")" =>
  Matrix (Fin (modeBlockSize M k)) (Fin (modeBlockSize N k)) ℝ
local notation "MBlk2(" M ", " N ", " k₁ ", " k₂ ")" =>
  Matrix (Fin (modeBlockSize M k₁)) (Fin (modeBlockSize N k₂)) ℝ
local notation "Rp(" α ", " a ", " k ")" => polyR α a ((2 * k : ℕ) : ℝ)
/-! ### Fourier-mode expansions and block-diagonal operators -/
/-- Total polynomial degree associated with intra-mode index `p` in Fourier mode `k`. -/
def modeEntryDeg (k p : ℕ) : ℕ := if k = 0 then p else k + p / 2
/-- Definitional formula for `modeEntryDeg`. -/
theorem modeEntryDeg_def (k p : ℕ) :
    modeEntryDeg k p = if k = 0 then p else k + p / 2 := rfl
/-- Trigonometric parity associated with intra-mode index `p` in Fourier mode `k`. -/
def modeEntryParity (k p : ℕ) : Fin 2 := if k = 0 then 0 else ⟨p % 2, Nat.mod_lt _ (by decide)⟩
/-- Definitional formula for `modeEntryParity`. -/
theorem modeEntryParity_def (k p : ℕ) :
    modeEntryParity k p = if k = 0 then 0 else ⟨p % 2, Nat.mod_lt _ (by decide)⟩ := rfl
/-- Unweighted spherical-cap orthogonal polynomial expansion up to degree `N`. -/
noncomputable def modeExpansion (α a : ℝ) (N : ℕ) (f : ModeVec N) (x : E3) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), ∑ p : Fin (modeBlockSize N k),
    f k p * capFunQ α a (modeEntryDeg k p.1) k (modeEntryParity k p.1) x
/-- Definitional expansion of `modeExpansion`. -/
theorem modeExpansion_def (α a : ℝ) (N : ℕ) (f : ModeVec N) (x : E3) :
    modeExpansion α a N f x = ∑ k ∈ Finset.range (N + 1), ∑ p : Fin (modeBlockSize N k),
      f k p * capFunQ α a (modeEntryDeg k p.1) k (modeEntryParity k p.1) x := rfl
/-- Boundary-weighted spherical-cap expansion $(z - \alpha)^a \sum f_{n,k,i} Q_{n,k,i}^{(a)}$. -/
noncomputable def weightedModeExpansion (α : ℝ) (a N : ℕ) (f : ModeVec N) (x : E3) : ℝ :=
  (x 2 - α) ^ a * modeExpansion α (a : ℝ) N f x
/-- Definitional expansion of `weightedModeExpansion`. -/
theorem weightedModeExpansion_def (α : ℝ) (a N : ℕ) (f : ModeVec N) (x : E3) :
    weightedModeExpansion α a N f x = (x 2 - α) ^ a * modeExpansion α (a : ℝ) N f x := rfl
/-- Mode-`k` basis vector $\tilde{\mathbb{Q}}_{N,k}^{(a)}(x)$ up to degree `N`. -/
noncomputable def modeVecQ (α a : ℝ) (N k : ℕ) (x : E3) : Fin (modeBlockSize N k) → ℝ :=
  fun p ↦ capFunQ α a (modeEntryDeg k p.1) k (modeEntryParity k p.1) x
/-- Weighted mode-`k` basis vector $(z - \alpha)^a \tilde{\mathbb{Q}}_{N,k}^{(a)}(x)$. -/
noncomputable def weightedModeVecQ (α : ℝ) (a N k : ℕ) (x : E3) : Fin (modeBlockSize N k) → ℝ :=
  fun p ↦ (x 2 - α) ^ a * modeVecQ α (a : ℝ) N k x p
/-- Block-diagonal operator matrix assembled from mode-`k` diagonal blocks `B k`. -/
noncomputable def blockDiagMat {M N : ℕ} (B : ∀ k : ℕ, MBlk(M, N, k)) (k₁ k₂ : ℕ) :
    MBlk2(M, N, k₁, k₂) := if h : k₁ = k₂ then h ▸ B k₁ else 0
/-- Mode-wise matrix-vector action of a family of Fourier-mode blocks `B k` on `ModeVec N`. -/
noncomputable def blockDiagMulVec {M N : ℕ} (B : ∀ k : ℕ, MBlk(M, N, k)) (f : ModeVec N) (k : ℕ) :
    Fin (modeBlockSize M k) → ℝ := if k ≤ N then B k *ᵥ f k else 0
/-- Definitional formula for `blockDiagMulVec`. -/
theorem blockDiagMulVec_def {M N : ℕ} (B : ∀ k : ℕ, MBlk(M, N, k)) (f : ModeVec N) (k : ℕ) :
    blockDiagMulVec B f k = if k ≤ N then B k *ᵥ f k else 0 := rfl
/-- Parity-preserving Fourier-mode block built from 1D radial coupling coefficients `c j l`. -/
noncomputable def diagModeBlock (c : ℕ → ℕ → ℝ) (M N k : ℕ) : MBlk(M, N, k) := Matrix.of fun p q ↦
    if k = 0 then c p.1 q.1 else if p.1 % 2 = q.1 % 2 then c (p.1 / 2) (q.1 / 2) else 0
/-- `blockDiagMat` of `(L, U)`-banded blocks is block-diagonal with sub-bandwidth `(L, U)`. -/
theorem blockDiagMat_sparsity {M N L U : ℕ} (B : ∀ k : ℕ, MBlk(M, N, k))
    (hB : ∀ k, HasBandwidth (B k) L U) :
    IsBlockDiagonal (blockDiagMat B) ∧ HasSubBlockBandwidth (blockDiagMat B) L U :=
  ⟨fun _ _ hne ↦ by simp [blockDiagMat, hne], fun k₁ k₂ ↦ by
    by_cases h : k₁ = k₂
    · subst h; simpa [blockDiagMat] using hB k₁
    · simp [blockDiagMat, h]⟩
/-- Radial bandwidth `(L, U)` on `c` induces bandwidth `(2 * L, 2 * U)` on `diagModeBlock`. -/
theorem hasBandwidth_diagModeBlock {c : ℕ → ℕ → ℝ} {L U : ℕ}
    (hc : ∀ j l : ℕ, c j l ≠ 0 → -(L : ℤ) ≤ (l : ℤ) - (j : ℤ) ∧ (l : ℤ) - (j : ℤ) ≤ (U : ℤ))
    (M N k : ℕ) : HasBandwidth (diagModeBlock c M N k) (2 * L) (2 * U) := by
  intro p q hpq; simp only [diagModeBlock, Matrix.of_apply] at hpq
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte] at hpq; have := hc p.1 q.1 hpq; omega
  · simp only [hk, ↓reduceIte] at hpq; split_ifs at hpq with hpar
    · have := hc (p.1 / 2) (q.1 / 2) hpq; omega
    · exact (hpq rfl).elim
/-- Symmetric radial coefficients yield a symmetric square `diagModeBlock`. -/
theorem diagModeBlock_transpose {c : ℕ → ℕ → ℝ} (hsym : ∀ j l : ℕ, c j l = c l j) (N k : ℕ) :
    (diagModeBlock c N N k).transpose = diagModeBlock c N N k := by
  ext p q; simp only [Matrix.transpose_apply, diagModeBlock, Matrix.of_apply]
  by_cases hk : k = 0 <;> simp [hk, eq_comm (a := q.1 % 2), hsym]
/-- Composition of `blockDiagMulVec` equals mode-wise matrix multiplication when `N ≤ K`. -/
theorem blockDiagMulVec_comp {M K N : ℕ} (hNK : N ≤ K)
    (A : ∀ k, MBlk(M, K, k)) (B : ∀ k, MBlk(K, N, k)) (f : ModeVec N) :
    blockDiagMulVec A (blockDiagMulVec B f) = blockDiagMulVec (fun k ↦ A k * B k) f :=
  funext fun k ↦ by
    by_cases hkN : k ≤ N
    · simp [blockDiagMulVec, hkN, hkN.trans hNK, Matrix.mulVec_mulVec]
    · by_cases hkK : k ≤ K <;> simp [blockDiagMulVec, hkN, hkK]
/-- Evaluation identity pairing `diagModeBlock c M N k *ᵥ fk` against `T` via `P l = ∑ c j l T`. -/
theorem diagModeBlock_mulVec_eval_sum {M N k : ℕ} (hkN : k ≤ N) (c : ℕ → ℕ → ℝ)
    (T P : ℕ → ℝ[X]) (hP : ∀ l ≤ N - k, P l = ∑ j ∈ Finset.range (M - k + 1), C (c j l) * T j)
    (fk : Fin (modeBlockSize N k) → ℝ) (x : E3) :
    ∑ p : Fin (modeBlockSize M k), (diagModeBlock c M N k *ᵥ fk) p *
        ((T (modeEntryDeg k p.1 - k)).eval (x 2) *
          MvPolynomial.eval ![x 0, x 1] (circHarmHomog k (modeEntryParity k p.1))) =
      ∑ q : Fin (modeBlockSize N k), fk q * ((P (modeEntryDeg k q.1 - k)).eval (x 2) *
          MvPolynomial.eval ![x 0, x 1] (circHarmHomog k (modeEntryParity k q.1))) := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hdeg : modeEntryDeg k q.1 - k ≤ N - k := by
    have := q.2; by_cases hk : k = 0 <;>
      simp only [modeBlockSize_def, modeEntryDeg, hk, ↓reduceIte] at this ⊢ <;> omega
  have hPeval : (P (modeEntryDeg k q.1 - k)).eval (x 2) =
      ∑ j ∈ Finset.range (M - k + 1), c j (modeEntryDeg k q.1 - k) * (T j).eval (x 2) := by
    rw [hP _ hdeg, ← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.coe_evalRingHom]
  simp_rw [hPeval, Finset.sum_mul, Finset.mul_sum]
  by_cases hk : k = 0
  · subst hk; rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_equiv (finCongr (by simp [modeBlockSize_def] : modeBlockSize M 0 = M - 0 + 1))
      (fun _ ↦ by simp) fun _ _ ↦ by
        simp only [diagModeBlock, Matrix.of_apply, modeEntryDeg, modeEntryParity, ↓reduceIte,
          Nat.sub_zero, finCongr_apply, Fin.val_cast]; ring
  · have hMsz : modeBlockSize M k = 2 * (M - k + 1) := by simp [modeBlockSize_def, hk]
    rw [← Finset.sum_filter_of_ne (p := fun p : Fin (modeBlockSize M k) ↦ p.1 % 2 = q.1 % 2)
      (fun p _ hp ↦ by by_contra hne; exact hp (by simp [diagModeBlock, hk, hne]))]
    refine Finset.sum_nbij' (fun p ↦ p.1 / 2)
      (fun j ↦ if hj : j < M - k + 1 then ⟨2 * j + q.1 % 2, by rw [hMsz]; omega⟩
        else ⟨0, by rw [hMsz]; omega⟩)
      (fun p _ ↦ Finset.mem_range.mpr
        (by
          have : p.1 < 2 * (M - k + 1) := by simpa [hMsz] using p.2
          omega))
      (fun j hj ↦ by simp only [Finset.mem_range.mp hj, ↓reduceDIte, Finset.mem_filter,
                       Finset.mem_univ, true_and]; omega)
      (fun p hp ↦ by have : p.1 < 2 * (M - k + 1) := by simpa [hMsz] using p.2
                     have := (Finset.mem_filter.mp hp).2
                     ext; simp only [show p.1 / 2 < M - k + 1 by omega, ↓reduceDIte]; omega)
      (fun j hj ↦ by simp only [Finset.mem_range.mp hj, ↓reduceDIte]; omega)
      fun p hp ↦ by
        have hpar : p.1 % 2 = q.1 % 2 := (Finset.mem_filter.mp hp).2
        simp only [diagModeBlock, Matrix.of_apply, modeEntryDeg, hk, ↓reduceIte, hpar,
          Nat.add_sub_cancel_left, show modeEntryParity k p.1 = modeEntryParity k q.1 by
            simp [modeEntryParity, hk, hpar]]; ring
/-- `modeExpansion` of `blockDiagMulVec B f` sums over modes `0 ≤ k ≤ N` when `N ≤ M`. -/
theorem modeExpansion_blockDiagMulVec (α b : ℝ) {M N : ℕ} (hMN : N ≤ M)
    (B : ∀ k : ℕ, MBlk(M, N, k)) (f : ModeVec N) (x : E3) :
    modeExpansion α b M (blockDiagMulVec B f) x =
      ∑ k ∈ Finset.range (N + 1), ∑ p : Fin (modeBlockSize M k),
        (B k *ᵥ f k) p * capFunQ α b (modeEntryDeg k p.1) k (modeEntryParity k p.1) x := by
  unfold modeExpansion; rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hMN))]
  · exact Finset.sum_congr rfl fun k hk ↦ by
      simp [blockDiagMulVec, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
  · intro k _ hkn
    simp [blockDiagMulVec, show ¬ k ≤ N by simp only [Finset.mem_range] at hkn; omega]
private lemma natDeg_Rp {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (k n : ℕ) :
    (Rp(α, a, k) n).natDegree = n := natDegree_polyR hα0 hα1 ha (Nat.cast_nonneg _) n
private lemma modeExpansion_diagModeBlock_eq {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {M N : ℕ} (d : ℕ) (hMN : N + d ≤ M)
    (B : ∀ k : ℕ, MBlk(M, N, k)) (P : ℕ → ℝ[X] → ℝ[X])
    (hB : ∀ k, B k = diagModeBlock (fun j l ↦
      innerR α b ((2 * k : ℕ) : ℝ) (P k (Rp(α, a, k) l)) (Rp(α, b, k) j)) M N k)
    (hdeg : ∀ k p, (P k p).natDegree ≤ p.natDegree + d) (f : ModeVec N) (x : E3) :
    modeExpansion α b M (blockDiagMulVec B f) x =
      ∑ k ∈ Finset.range (N + 1), ∑ q : Fin (modeBlockSize N k), f k q *
        ((P k (Rp(α, a, k) (modeEntryDeg k q.1 - k))).eval (x 2) *
          MvPolynomial.eval ![x 0, x 1] (circHarmHomog k (modeEntryParity k q.1))) := by
  rw [modeExpansion_blockDiagMulVec α b (by omega)]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); rw [hB k]
  simpa only [capFunQ_def, capPolyQ_def, eval_capPolyOfR] using
    diagModeBlock_mulVec_eval_sum hkN _ (fun j ↦ Rp(α, b, k) j) (fun l ↦ P k (Rp(α, a, k) l))
      (fun l hl ↦ poly_eq_sum_polyR hα0 hα1 hb (Nat.cast_nonneg _) _ (M - k)
        (by have := hdeg k (Rp(α, a, k) l); rw [natDeg_Rp hα0 hα1 ha] at this; omega)) (f k) x
private lemma natDeg_mul_deriv (p q : ℝ[X]) :
    (p * q.derivative).natDegree ≤ p.natDegree + q.natDegree - 1 := by
  by_cases hq : q.natDegree = 0
  · obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hq; simp [← hc]
  · have := natDegree_mul_le (p := p) (q := q.derivative); have := natDegree_derivative_le q; omega
private lemma contDiff_capFunQ (α a : ℝ) (n k : ℕ) (i : Fin 2) :
    ContDiff ℝ 2 (capFunQ α a n k i) :=
  (AnalyticOnNhd.eval_continuousLinearMap (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
    (capPolyQ α a n k i)).contDiff
/-- Every `modeExpansion` is $C^2$-smooth on $\mathbb{R}^3$. -/
theorem contDiff_modeExpansion (α a : ℝ) (N : ℕ) (f : ModeVec N) :
    ContDiff ℝ 2 (modeExpansion α a N f) :=
  ContDiff.sum fun _ _ ↦ ContDiff.sum fun _ _ ↦ contDiff_const.mul (contDiff_capFunQ α a _ _ _)
/-- Every `weightedModeExpansion` is $C^2$-smooth on $\mathbb{R}^3$. -/
theorem contDiff_weightedModeExpansion (α : ℝ) (a N : ℕ) (f : ModeVec N) :
    ContDiff ℝ 2 (weightedModeExpansion α a N f) :=
  ((((EuclideanSpace.proj (2 : Fin 3)).contDiff).sub contDiff_const).pow a).mul
    (contDiff_modeExpansion α (a : ℝ) N f)
private lemma laplaceBeltrami_linearComb {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → E3 → ℝ)
    (hg : ∀ i ∈ s, ContDiff ℝ 2 (g i)) (p : S2) :
    ΔS ((fun x ↦ ∑ i ∈ s, c i * g i x) ∘ Subtype.val) p =
      ∑ i ∈ s, c i * ΔS (g i ∘ Subtype.val) p := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  classical
  induction s using Finset.induction_on with
  | empty => simp [Function.comp_def]
  | insert i s hi ih =>
    have hgi := (hg i (Finset.mem_insert_self i s)).contMDiff.comp (contMDiff_coe_sphere (n := 2))
    have hcgi := ((contDiff_const (c := c i)).mul
        (hg i (Finset.mem_insert_self i s))).contMDiff.comp (contMDiff_coe_sphere (n := 2))
    have hgs := (ContDiff.sum fun j hj ↦
      (contDiff_const (c := c j)).mul (hg j (Finset.mem_insert_of_mem hj))).contMDiff.comp
        (contMDiff_coe_sphere (n := 2))
    rw [show ((fun x ↦ ∑ j ∈ insert i s, c j * g j x) ∘ Subtype.val) =
        ((fun x ↦ c i * g i x) ∘ Subtype.val) + ((fun x ↦ ∑ j ∈ s, c j * g j x) ∘ Subtype.val) from
        funext fun _ ↦ by simp [Finset.sum_insert hi],
      TauCeti.Manifold.laplaceBeltrami_add (𝓡 2) hcgi hgs p,
      show (fun x ↦ c i * g i x) ∘ Subtype.val = c i • (g i ∘ Subtype.val) from rfl,
      TauCeti.Manifold.laplaceBeltrami_smul (𝓡 2) (c i) hgi p, Finset.sum_insert hi,
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]
private lemma laplaceBeltrami_doubleSum (N : ℕ) (g : ∀ k, Fin (modeBlockSize N k) → E3 → ℝ)
    (hg : ∀ k q, ContDiff ℝ 2 (g k q)) (f : ModeVec N) (p : S2) :
    ΔS ((fun x ↦ ∑ k ∈ Finset.range (N + 1), ∑ q : Fin (modeBlockSize N k), f k q * g k q x) ∘
        Subtype.val) p =
      ∑ k ∈ Finset.range (N + 1), ∑ q : Fin (modeBlockSize N k),
        f k q * ΔS (g k q ∘ Subtype.val) p := by
  simpa only [one_mul] using
    (laplaceBeltrami_linearComb (Finset.range (N + 1)) (fun _ ↦ 1)
      (fun k x ↦ ∑ q : Fin (modeBlockSize N k), f k q * g k q x)
      (fun k _ ↦ ContDiff.sum fun q _ ↦ contDiff_const.mul (hg k q)) p).trans
    (Finset.sum_congr rfl fun k _ ↦ by
      rw [one_mul, laplaceBeltrami_linearComb Finset.univ (f k) (g k) (fun q _ ↦ hg k q) p])
/-- Mode-by-mode spherical Laplace–Beltrami formula for `weightedModeExpansion`. -/
theorem laplaceBeltrami_weightedModeExpansion_eq (α : ℝ) (a N : ℕ) (f : ModeVec N) (p : S2) :
    ΔS (weightedModeExpansion α a N f ∘ Subtype.val) p =
      ∑ k ∈ Finset.range (N + 1), ∑ q : Fin (modeBlockSize N k), f k q *
        ((sturmLiouvillePoly k ((X - C α) ^ a * Rp(α, (a : ℝ), k) (modeEntryDeg k q.1 - k))).eval
            ((p : E3) 2) * MvPolynomial.eval ![(p : E3) 0, (p : E3) 1]
            (circHarmHomog k (modeEntryParity k q.1))) := by
  let g : ∀ k, Fin (modeBlockSize N k) → E3 → ℝ := fun k q x ↦
    (x 2 - α) ^ a * capFunQ α (a : ℝ) (modeEntryDeg k q.1) k (modeEntryParity k q.1) x
  rw [show weightedModeExpansion α a N f =
      fun x ↦ ∑ k ∈ Finset.range (N + 1), ∑ q : Fin (modeBlockSize N k), f k q * g k q x from
      funext fun x ↦ by
        simp only [weightedModeExpansion, modeExpansion, g, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    laplaceBeltrami_doubleSum N g (fun k q ↦
      ((((EuclideanSpace.proj (2 : Fin 3)).contDiff).sub contDiff_const).pow a).mul
        (contDiff_capFunQ α (a : ℝ) _ k _)) f p]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    congrArg (f _ _ * ·) (laplaceBeltrami_weight_mul_capFunQ α a _ _ _ p)
private lemma deriv_phi_doubleSum (N : ℕ) (φ : ℝ) (g : ∀ k, Fin (modeBlockSize N k) → ℝ → ℝ)
    (hg : ∀ k q, DifferentiableAt ℝ (g k q) φ) (f : ModeVec N) :
    rho (Real.cos φ) * deriv (fun t ↦ ∑ k ∈ Finset.range (N + 1),
        ∑ q : Fin (modeBlockSize N k), f k q * g k q t) φ =
      ∑ k ∈ Finset.range (N + 1), ∑ q : Fin (modeBlockSize N k),
        f k q * (rho (Real.cos φ) * deriv (g k q) φ) := by
  rw [deriv_fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun q _ ↦ (hg k q).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deriv_fun_sum fun q _ ↦ (hg k q).const_mul _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [deriv_const_mul _ (hg k q)]; ring
/-! ### Boundary conditions for weighted expansions (§3.1, §5) -/
/-- For $a \ge 1$, `weightedModeExpansion α a N f` vanishes on the boundary plane $z = \alpha$. -/
theorem weightedModeExpansion_eq_zero_on_boundary (α : ℝ) {a : ℕ} (ha : 1 ≤ a) (N : ℕ)
    (f : ModeVec N) {x : E3} (hx : x 2 = α) : weightedModeExpansion α a N f x = 0 := by
  simp [weightedModeExpansion, hx, zero_pow (by omega : a ≠ 0)]
/-- For $a \ge 2$, the Fréchet derivative of `weightedModeExpansion` vanishes at $z=\alpha$. -/
theorem fderiv_weightedModeExpansion_eq_zero_on_boundary (α : ℝ) {a : ℕ} (ha : 2 ≤ a) (N : ℕ)
    (f : ModeVec N) {x : E3} (hx : x 2 = α) : fderiv ℝ (weightedModeExpansion α a N f) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  let prj : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hw := ((prj.hasFDerivAt (x := x)).sub_const α).pow (m + 2)
  rw [show ((m + 2) • (prj x - α) ^ (m + 2 - 1)) • prj = 0 by
    simp [prj, hx, zero_pow (Nat.succ_ne_zero m)]] at hw
  exact (hw.fun_mul ((contDiff_modeExpansion α ((m + 2 : ℕ) : ℝ) N f).differentiable
    (by norm_num) x).hasFDerivAt).fderiv.trans
    (by simp [prj, hx, zero_pow (Nat.succ_ne_zero (m + 1))])
/-- For $a \ge 2$, the spherical gradient of `weightedModeExpansion` vanishes on $z=\alpha$. -/
theorem mgradient_weightedModeExpansion_eq_zero_on_boundary (α : ℝ) {a : ℕ} (ha : 2 ≤ a) (N : ℕ)
    (f : ModeVec N) {p : S2} (hp : (p : E3) 2 = α) :
    TauCeti.Manifold.mgradient (𝓡 2) (weightedModeExpansion α a N f ∘ Subtype.val) p = 0 := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  rw [TauCeti.Manifold.mgradient_eq_zero_iff]; ext v
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
      ((contDiff_weightedModeExpansion α a N f).differentiable (by norm_num) _)
      ((contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero) v,
    fderiv_weightedModeExpansion_eq_zero_on_boundary α ha N f hp]; rfl
/-! ### Definition 5 & Theorem 1: Sparse Differential Operators -/
/-- Mode-`k` block of the azimuthal partial derivative operator $D_\theta$. -/
noncomputable def opDThetaBlock (M N k : ℕ) : MBlk(M, N, k) := Matrix.of fun p q ↦
    if k = 0 then 0
    else if p.1 / 2 = q.1 / 2 ∧ p.1 % 2 ≠ q.1 % 2 then (-1 : ℝ) ^ (q.1 % 2 + 1) * (k : ℝ) else 0
/-- Full block-diagonal matrix of the azimuthal derivative operator $D_\theta$. -/
noncomputable def opDThetaMat (M N k₁ k₂ : ℕ) : MBlk2(M, N, k₁, k₂) :=
  blockDiagMat (opDThetaBlock M N) k₁ k₂
/-- Every mode block `opDThetaBlock M N k` has bandwidths `(1, 1)`. -/
theorem hasBandwidth_opDThetaBlock (M N k : ℕ) : HasBandwidth (opDThetaBlock M N k) 1 1 := by
  intro p q hpq; simp only [opDThetaBlock, Matrix.of_apply] at hpq
  by_cases hk : k = 0
  · simp [hk] at hpq
  · simp only [hk, ↓reduceIte] at hpq; split_ifs at hpq with h <;> [omega; exact (hpq rfl).elim]
/-- `opDThetaMat` is block-diagonal with sub-block bandwidths `(1, 1)`. -/
theorem opDTheta_sparsity (M N : ℕ) :
    IsBlockDiagonal (opDThetaMat M N) ∧ HasSubBlockBandwidth (opDThetaMat M N) 1 1 :=
  blockDiagMat_sparsity _ (hasBandwidth_opDThetaBlock M N)
private def flipModeIdx {M N k : ℕ} (hk : k ≠ 0) (hMN : N ≤ M) (q : Fin (modeBlockSize N k)) :
    Fin (modeBlockSize M k) := ⟨2 * (q.1 / 2) + (1 - q.1 % 2), by
    have hq : q.1 < 2 * (N - k + 1) := by simpa [modeBlockSize_def, hk] using q.2
    exact lt_of_lt_of_eq (b := 2 * (M - k + 1)) (by omega) (by simp [modeBlockSize_def, hk])⟩
private lemma opDThetaBlock_eq_ite {M N k : ℕ} (hk : k ≠ 0) (hMN : N ≤ M)
    (p : Fin (modeBlockSize M k)) (q : Fin (modeBlockSize N k)) :
    opDThetaBlock M N k p q =
      if p = flipModeIdx hk hMN q then (-1 : ℝ) ^ (q.1 % 2 + 1) * (k : ℝ) else 0 := by
  simp only [opDThetaBlock, Matrix.of_apply, hk, ↓reduceIte]; split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; ext; simp only [flipModeIdx]; omega
  · exfalso; apply h1; subst h2; simp only [flipModeIdx]; omega
  · rfl
/-- Exact action of $D_\theta$ as azimuthal differentiation $\partial_\theta$ along `capParam`. -/
theorem opDTheta_action (α a : ℝ) {M N : ℕ} (hMN : N ≤ M) (f : ModeVec N) (φ θ : ℝ) :
    deriv (fun t ↦ modeExpansion α a N f (capParam φ t)) θ =
      modeExpansion α a M (blockDiagMulVec (opDThetaBlock M N) f) (capParam φ θ) := by
  have hd : HasDerivAt (fun t ↦ modeExpansion α a N f (capParam φ t))
      (∑ k ∈ Finset.range (N + 1), ∑ q : Fin (modeBlockSize N k), f k q *
        (if k = 0 then 0 else (-1 : ℝ) ^ ((modeEntryParity k q.1).1 + 1) * (k : ℝ) *
          capFunQ α a (modeEntryDeg k q.1) k (1 - modeEntryParity k q.1) (capParam φ θ))) θ :=
    HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun q _ ↦
      (hasDerivAt_theta_capFunQ α a (modeEntryDeg k q.1) k (modeEntryParity k q.1) φ θ).const_mul _
  rw [hd.deriv, modeExpansion_blockDiagMulVec α a hMN]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk0 : k = 0
  · subst hk0; simp [opDThetaBlock, Matrix.mulVec, dotProduct]
  · simp only [hk0, ↓reduceIte, Matrix.mulVec, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [opDThetaBlock_eq_ite hk0 hMN]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      show modeEntryDeg k (flipModeIdx hk0 hMN q).1 = modeEntryDeg k q.1 by
        simp only [modeEntryDeg, flipModeIdx, hk0, ↓reduceIte]; omega,
      show modeEntryParity k (flipModeIdx hk0 hMN q).1 = 1 - modeEntryParity k q.1 by
        ext; simp only [modeEntryParity, flipModeIdx, hk0, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one q.1 with h | h <;> simp [h]]
    simp only [modeEntryParity, hk0, ↓reduceIte]; ring
/-- Squaring `opDThetaBlock N N k` acts on Fourier mode `k` as multiplication by $-k^2$. -/
theorem opDThetaBlock_sq_mulVec (N k : ℕ) (v : Fin (modeBlockSize N k) → ℝ) :
    (opDThetaBlock N N k * opDThetaBlock N N k) *ᵥ v = -((k : ℝ) ^ 2) • v := by
  ext q; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hk0 : k = 0
  · subst hk0; simp [opDThetaBlock]
  · simp_rw [opDThetaBlock_eq_ite hk0 le_rfl]
    have hinv : ∀ s : Fin (modeBlockSize N k),
        flipModeIdx hk0 le_rfl (flipModeIdx hk0 le_rfl s) = s := fun s ↦ by
      ext; simp only [flipModeIdx]; omega
    have hsq : ∀ s : Fin (modeBlockSize N k),
        (∑ r, (if q = flipModeIdx hk0 le_rfl r then (-1 : ℝ) ^ (r.1 % 2 + 1) * (k : ℝ) else 0) *
          (if r = flipModeIdx hk0 le_rfl s then (-1 : ℝ) ^ (s.1 % 2 + 1) * (k : ℝ) else 0)) =
        if q = s then -((k : ℝ) ^ 2) else 0 := fun s ↦ by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hinv s]
      split_ifs with hqs
      · rw [← mul_mul_mul_comm, ← pow_add,
          show (flipModeIdx hk0 le_rfl s).1 % 2 + 1 + (s.1 % 2 + 1) = 3 by
            simp only [flipModeIdx]; omega]; norm_num; ring
      · exact zero_mul _
    simp_rw [hsq]; simp
/-- Radial coupling entry of the unweighted colatitudinal derivative operator $D_\varphi^{(a)}$. -/
noncomputable def dPhiCoeff (α a : ℝ) (k j l : ℕ) : ℝ :=
  innerR α (a + 1) ((2 * k : ℕ) : ℝ) (dPhiPoly k (Rp(α, a, k) l)) (Rp(α, a + 1, k) j)
/-- Definitional formula for `dPhiCoeff`. -/
theorem dPhiCoeff_def (α a : ℝ) (k j l : ℕ) :
    dPhiCoeff α a k j l =
      innerR α (a + 1) ((2 * k : ℕ) : ℝ) (dPhiPoly k (Rp(α, a, k) l)) (Rp(α, a + 1, k) j) := rfl
/-- Mode-`k` block of the colatitudinal derivative operator $D_\varphi^{(a)}$. -/
noncomputable def opDPhiBlock (α a : ℝ) (M N k : ℕ) : MBlk(M, N, k) :=
  diagModeBlock (dPhiCoeff α a k) M N k
/-- Definitional formula for `opDPhiBlock`. -/
theorem opDPhiBlock_def (α a : ℝ) (M N k : ℕ) :
    opDPhiBlock α a M N k = diagModeBlock (dPhiCoeff α a k) M N k := rfl
/-- Full block-diagonal matrix of $D_\varphi^{(a)}$. -/
noncomputable def opDPhiMat (α a : ℝ) (M N k₁ k₂ : ℕ) : MBlk2(M, N, k₁, k₂) :=
  blockDiagMat (opDPhiBlock α a M N) k₁ k₂
/-- Radial bandwidth `(-1, 2)` of `dPhiCoeff`. -/
theorem dPhiCoeff_bandwidth {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (k j l : ℕ)
    (h : dPhiCoeff α a k j l ≠ 0) : (-1 : ℤ) ≤ (l : ℤ) - (j : ℤ) ∧ (l : ℤ) - (j : ℤ) ≤ 2 := by
  have ha1 : 0 ≤ a + 1 := by linarith
  unfold dPhiCoeff at h; set P := Rp(α, a, k) l; set Q := Rp(α, a + 1, k) j
  refine radialInner_bandwidth_ibp a a (a + 1) hα0 hα1 ha ha ha1 1 2 l 0 1 0 (by simp) (by simp)
    (S0 := C (k : ℝ) * X * (X - C α) * Q + ibpAdjPoly α a k Q) (G := -P * Q)
    (by have := natDegree_dPhiPoly_le k P; have : P.natDegree = l := natDeg_Rp hα0 hα1 ha k l
        omega) ?_ ?_ h
  · have hQ : Q.natDegree = j := natDeg_Rp hα0 hα1 ha1 k j
    have hd1 : (C (k : ℝ) * X * (X - C α) * Q).natDegree ≤ j + 2 := by
      have := natDegree_mul_le (p := C (k : ℝ) * X * (X - C α)) (q := Q)
      have : (C (k : ℝ) * X * (X - C α)).natDegree ≤ 2 := by compute_degree!
      omega
    have := (natDegree_add_le _ _).trans (max_le hd1 ((natDegree_ibpAdjPoly_le α a k Q).trans
      (by omega))); omega
  · change (X - C α) ^ 1 * dPhiPoly k P * Q -
        (X - C α) ^ 0 * (C (k : ℝ) * X * (X - C α) * Q + ibpAdjPoly α a k Q) * P =
      ibpAdjPoly α a k (-P * Q)
    simp only [dPhiPoly_def, ibpAdjPoly_def, derivative_mul, derivative_neg, pow_zero, pow_one,
      one_mul]; ring
/-- `opDPhiMat` is block-diagonal with sub-block bandwidths `(2, 4)`. -/
theorem opDPhi_sparsity {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (M N : ℕ) :
    IsBlockDiagonal (opDPhiMat α a M N) ∧ HasSubBlockBandwidth (opDPhiMat α a M N) 2 4 :=
  blockDiagMat_sparsity _ fun k ↦
    hasBandwidth_diagModeBlock (dPhiCoeff_bandwidth hα0 hα1 ha k) M N k
/-- Exact action of $D_\varphi^{(a)}$ as $\rho(\cos \varphi) \partial_\varphi$ from `a` to `a+1`. -/
theorem opDPhi_action {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M N : ℕ} (hMN : N + 1 ≤ M) (f : ModeVec N) {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) (θ : ℝ) :
    rho (Real.cos φ) * deriv (fun t ↦ modeExpansion α a N f (capParam t θ)) φ =
      modeExpansion α (a + 1) M (blockDiagMulVec (opDPhiBlock α a M N) f) (capParam φ θ) := by
  rw [modeExpansion_diagModeBlock_eq hα0 hα1 ha (by linarith) 1 hMN (opDPhiBlock α a M N)
      dPhiPoly (fun _ ↦ rfl) natDegree_dPhiPoly_le]; unfold modeExpansion
  rw [deriv_phi_doubleSum N φ _ (fun k q ↦ (hasDerivAt_phi_capFunQ α a _ k _ φ θ).differentiableAt)
      f]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [rho_mul_deriv_phi_capFunQ α a _ _ _ hφ0 hφπ θ, capParam_zero, capParam_one,
      capParam_two, eval_circHarmHomog_polar, rho_cos hφ0.le hφπ.le, eval_dPhiPoly]; ring
/-- Radial coupling entry of the weighted colatitudinal derivative operator $W_\varphi^{(a)}$. -/
noncomputable def wPhiCoeff (α : ℝ) (a k j l : ℕ) : ℝ :=
  innerR α ((a - 1 : ℕ) : ℝ) ((2 * k : ℕ) : ℝ)
    (wPhiPoly α a k (Rp(α, (a : ℝ), k) l)) (Rp(α, ((a - 1 : ℕ) : ℝ), k) j)
/-- Definitional formula for `wPhiCoeff`. -/
theorem wPhiCoeff_def (α : ℝ) (a k j l : ℕ) :
    wPhiCoeff α a k j l = innerR α ((a - 1 : ℕ) : ℝ) ((2 * k : ℕ) : ℝ)
        (wPhiPoly α a k (Rp(α, (a : ℝ), k) l)) (Rp(α, ((a - 1 : ℕ) : ℝ), k) j) := rfl
/-- Mode-`k` block of the weighted colatitudinal derivative operator $W_\varphi^{(a)}$. -/
noncomputable def opWPhiBlock (α : ℝ) (a M N k : ℕ) : MBlk(M, N, k) :=
  diagModeBlock (wPhiCoeff α a k) M N k
/-- Definitional formula for `opWPhiBlock`. -/
theorem opWPhiBlock_def (α : ℝ) (a M N k : ℕ) :
    opWPhiBlock α a M N k = diagModeBlock (wPhiCoeff α a k) M N k := rfl
/-- Full block-diagonal matrix of $W_\varphi^{(a)}$. -/
noncomputable def opWPhiMat (α : ℝ) (a M N k₁ k₂ : ℕ) : MBlk2(M, N, k₁, k₂) :=
  blockDiagMat (opWPhiBlock α a M N) k₁ k₂
/-- Radial bandwidth `(-2, 1)` of `wPhiCoeff` for integer $a \ge 1$. -/
theorem wPhiCoeff_bandwidth {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) {a : ℕ} (ha : 1 ≤ a)
    (k j l : ℕ) (h : wPhiCoeff α a k j l ≠ 0) :
    (-2 : ℤ) ≤ (l : ℤ) - (j : ℤ) ∧ (l : ℤ) - (j : ℤ) ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  unfold wPhiCoeff at h; simp only [Nat.add_sub_cancel] at h
  set P := Rp(α, ((m + 1 : ℕ) : ℝ), k) l; set Q := Rp(α, (m : ℝ), k) j
  refine radialInner_bandwidth_ibp ((m + 1 : ℕ) : ℝ) (m : ℝ) (m : ℝ) hα0 hα1 (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) 2 1 l 0 0 1 (by push_cast; ring) (by simp)
    (S0 := (1 - X ^ 2) * Q.derivative - C (((k + 2 : ℕ) : ℝ)) * X * Q) (G := -P * Q)
    (by have := natDegree_wPhiPoly_le α (by omega : 1 ≤ m + 1) k P
        have : P.natDegree = l := natDeg_Rp hα0 hα1 (Nat.cast_nonneg _) k l; omega) ?_ ?_ h
  · have hQ : Q.natDegree = j := natDeg_Rp hα0 hα1 (Nat.cast_nonneg m) k j
    have hd1 : ((1 - X ^ 2) * Q.derivative).natDegree ≤ j + 1 := by
      have := natDeg_mul_deriv (1 - X ^ 2) Q
      have : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
      omega
    have hd2 : (C (((k + 2 : ℕ) : ℝ)) * X * Q).natDegree ≤ j + 1 := by
      have := natDegree_mul_le (p := C (((k + 2 : ℕ) : ℝ)) * X) (q := Q)
      have : (C (((k + 2 : ℕ) : ℝ)) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
      omega
    have := (natDegree_sub_le _ _).trans (max_le hd1 hd2); omega
  · change (X - C α) ^ 0 * wPhiPoly α (m + 1) k P * Q -
        (X - C α) ^ 1 * ((1 - X ^ 2) * Q.derivative - C (((k + 2 : ℕ) : ℝ)) * X * Q) * P =
      ibpAdjPoly α (m : ℝ) k (-P * Q)
    simp only [wPhiPoly_def, ibpAdjPoly_def, derivative_mul, derivative_neg, pow_zero, pow_one,
      one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_mul, map_one, map_ofNat]
    ring
/-- `opWPhiMat` is block-diagonal with sub-block bandwidths `(4, 2)` for $a \ge 1$. -/
theorem opWPhi_sparsity {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) {a : ℕ} (ha : 1 ≤ a) (M N : ℕ) :
    IsBlockDiagonal (opWPhiMat α a M N) ∧ HasSubBlockBandwidth (opWPhiMat α a M N) 4 2 :=
  blockDiagMat_sparsity _ fun k ↦
    hasBandwidth_diagModeBlock (wPhiCoeff_bandwidth hα0 hα1 ha k) M N k
/-- Action of $W_\varphi^{(a)}$ as $\rho(\cos \varphi) \partial_\varphi$ on weighted modes. -/
theorem opWPhi_action {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) {a : ℕ} (ha : 1 ≤ a)
    {M N : ℕ} (hMN : N + 2 ≤ M) (f : ModeVec N) {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) (θ : ℝ) :
    rho (Real.cos φ) * deriv (fun t ↦ weightedModeExpansion α a N f (capParam t θ)) φ =
      weightedModeExpansion α (a - 1) M (blockDiagMulVec (opWPhiBlock α a M N) f)
        (capParam φ θ) := by
  let g : ∀ k, Fin (modeBlockSize N k) → ℝ → ℝ := fun k q t ↦
    (Real.cos t - α) ^ a * capFunQ α (a : ℝ) (modeEntryDeg k q.1) k (modeEntryParity k q.1)
      (capParam t θ)
  rw [show (fun t ↦ weightedModeExpansion α a N f (capParam t θ)) =
      fun t ↦ ∑ k ∈ Finset.range (N + 1), ∑ q : Fin (modeBlockSize N k), f k q * g k q t from
      funext fun t ↦ by
        simp only [weightedModeExpansion, modeExpansion, capParam_two, g, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    deriv_phi_doubleSum N φ g (fun k q ↦
      (((Real.hasDerivAt_cos φ).sub_const α).fun_pow a).differentiableAt.mul
        (hasDerivAt_phi_capFunQ α (a : ℝ) _ k _ φ θ).differentiableAt) f,
    weightedModeExpansion, capParam_two,
    modeExpansion_diagModeBlock_eq hα0 hα1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) 2 hMN
      (opWPhiBlock α a M N) (wPhiPoly α a) (fun _ ↦ rfl) (natDegree_wPhiPoly_le α ha),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [g]; rw [rho_mul_deriv_phi_weight_capFunQ α ha _ _ _ hφ0 hφπ θ, capParam_zero,
    capParam_one, capParam_two, eval_circHarmHomog_polar, rho_cos hφ0.le hφπ.le]; ring
/-- Radial coupling entry of the unweighted Laplace–Beltrami operator. -/
noncomputable def laplaceCoeff (α a : ℝ) (aTilde k j l : ℕ) : ℝ :=
  innerR α (a + (aTilde : ℝ)) ((2 * k : ℕ) : ℝ)
    (sturmLiouvillePoly k (Rp(α, a, k) l)) (Rp(α, a + (aTilde : ℝ), k) j)
/-- Mode-`k` block of $\mathcal{L}^{(a)\to(a+\tilde a)}$. -/
noncomputable def opLaplaceBlock (α a : ℝ) (aTilde M N k : ℕ) : MBlk(M, N, k) :=
  diagModeBlock (laplaceCoeff α a aTilde k) M N k
/-- Full block-diagonal matrix of $\mathcal{L}^{(a)\to(a+\tilde a)}$. -/
noncomputable def opLaplaceMat (α a : ℝ) (aTilde M N k₁ k₂ : ℕ) : MBlk2(M, N, k₁, k₂) :=
  blockDiagMat (opLaplaceBlock α a aTilde M N) k₁ k₂
/-- Radial bandwidth `(0, aTilde)` of `laplaceCoeff` for integer $\tilde a \ge 2$. -/
theorem laplaceCoeff_bandwidth {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {aTilde : ℕ} (haTilde : 2 ≤ aTilde) (k j l : ℕ) (h : laplaceCoeff α a aTilde k j l ≠ 0) :
    (0 : ℤ) ≤ (l : ℤ) - (j : ℤ) ∧ (l : ℤ) - (j : ℤ) ≤ (aTilde : ℤ) := by
  have ha' : 0 ≤ a + (aTilde : ℝ) := by positivity
  unfold laplaceCoeff at h; set P := Rp(α, a, k) l; set Q := Rp(α, a + (aTilde : ℝ), k) j
  set s : ℝ := a + ((aTilde - 2 : ℕ) : ℝ); have hs : 0 ≤ s := by positivity
  set R1 := (X - C α) * Q.derivative + C (s + 2) * Q; set R2 := ibpAdjPoly α s k R1
  set S0 := R2 - C (((k * (k + 1) : ℕ) : ℝ)) * (X - C α) ^ 2 * Q
  refine radialInner_bandwidth_ibp a s (a + (aTilde : ℝ)) hα0 hα1 ha hs ha' (j := j)
    0 aTilde l (aTilde - 2) 2 0 (by simp [s])
    (by simp only [s, add_assoc, ← Nat.cast_add, Nat.sub_add_cancel haTilde])
    (S0 := S0) (G := (X - C α) * Q * P.derivative - P * R1)
    (by have := natDegree_sturmLiouvillePoly_le k P
        have : P.natDegree = l := natDeg_Rp hα0 hα1 ha k l; omega)
    (by
      have hQ : Q.natDegree = j := natDeg_Rp hα0 hα1 ha' k j
      have hR1 : R1.natDegree ≤ j := (natDegree_add_le _ _).trans (max_le
        (by have := natDeg_mul_deriv (X - C α) Q; rw [natDegree_X_sub_C] at this; omega)
        ((natDegree_C_mul_le _ _).trans (by omega)))
      have hR2 : R2.natDegree ≤ j + 2 := (natDegree_ibpAdjPoly_le α s k R1).trans (by omega)
      have hQ2 : (C (((k * (k + 1) : ℕ) : ℝ)) * (X - C α) ^ 2 * Q).natDegree ≤ j + 2 := by
        have := natDegree_mul_le (p := C (((k * (k + 1) : ℕ) : ℝ)) * (X - C α) ^ 2) (q := Q)
        have : (C (((k * (k + 1) : ℕ) : ℝ)) * (X - C α) ^ 2 : ℝ[X]).natDegree ≤ 2 := by
          compute_degree!
        omega
      have hS0 : S0.natDegree ≤ j + 2 := (natDegree_sub_le R2 _).trans (max_le hR2 hQ2); omega)
    (by
      change (X - C α) ^ 2 * sturmLiouvillePoly k P * Q - (X - C α) ^ 0 * S0 * P =
        ibpAdjPoly α s k ((X - C α) * Q * P.derivative - P * R1)
      simp only [sturmLiouvillePoly_def, S0, R2, R1, ibpAdjPoly_def, derivative_sub, derivative_mul,
        derivative_X, derivative_C, sub_zero, one_mul, zero_add, pow_zero, map_add, map_one,
        map_ofNat]; ring) h
/-- `opLaplaceMat` is block-diagonal with sharp sub-block bandwidths `(0, 2 * aTilde)`. -/
theorem opLaplace_sparsity {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {aTilde : ℕ} (haTilde : 2 ≤ aTilde) (M N : ℕ) :
    IsBlockDiagonal (opLaplaceMat α a aTilde M N) ∧
      HasSubBlockBandwidth (opLaplaceMat α a aTilde M N) 0 (2 * aTilde) :=
  blockDiagMat_sparsity _ fun k ↦ hasBandwidth_diagModeBlock (L := 0) (U := aTilde)
    (fun j l h ↦ by simpa using laplaceCoeff_bandwidth hα0 hα1 ha haTilde k j l h) M N k
/-- Specialization of `opLaplace_sparsity` to $\tilde a = 2$ with sub-block bandwidths `(0, 4)`. -/
theorem opLaplace_sparsity_two {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (M N : ℕ) :
    IsBlockDiagonal (opLaplaceMat α a 2 M N) ∧ HasSubBlockBandwidth (opLaplaceMat α a 2 M N) 0 4 :=
  opLaplace_sparsity hα0 hα1 ha (le_refl 2) M N
/-- Exact action of $\mathcal{L}^{(a)\to(a+\tilde a)}$ as the Laplace–Beltrami operator. -/
theorem opLaplace_action {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (aTilde : ℕ)
    {M N : ℕ} (hMN : N ≤ M) (f : ModeVec N) (p : S2) :
    ΔS (modeExpansion α a N f ∘ Subtype.val) p =
      modeExpansion α (a + (aTilde : ℝ)) M (blockDiagMulVec (opLaplaceBlock α a aTilde M N) f)
        (p : E3) := by
  rw [modeExpansion_diagModeBlock_eq hα0 hα1 ha (by positivity) 0 (by simpa using hMN)
      (opLaplaceBlock α a aTilde M N) sturmLiouvillePoly (fun _ ↦ rfl)
      (fun k p ↦ by simpa using natDegree_sturmLiouvillePoly_le k p)]; unfold modeExpansion
  rw [laplaceBeltrami_doubleSum N _ (fun k _ ↦ contDiff_capFunQ α a _ k _) f p]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    congrArg (f _ _ * ·) (laplaceBeltrami_capFunQ α a _ _ _ p)
/-- Radial coupling entry of $\mathcal{L}_W^{(a)\to(a-\tilde a)}$. -/
noncomputable def weightedLaplaceCoeff (α : ℝ) (a aTilde k j l : ℕ) : ℝ :=
  innerR α ((a - aTilde : ℕ) : ℝ) ((2 * k : ℕ) : ℝ)
    (weightedLaplacePoly α a aTilde k (Rp(α, (a : ℝ), k) l)) (Rp(α, ((a - aTilde : ℕ) : ℝ), k) j)
/-- Mode-`k` block of $\mathcal{L}_W^{(a)\to(a-\tilde a)}$. -/
noncomputable def opWeightedLaplaceBlock (α : ℝ) (a aTilde M N k : ℕ) : MBlk(M, N, k) :=
  diagModeBlock (weightedLaplaceCoeff α a aTilde k) M N k
/-- Full block-diagonal matrix of $\mathcal{L}_W^{(a)\to(a-\tilde a)}$. -/
noncomputable def opWeightedLaplaceMat (α : ℝ) (a aTilde M N k₁ k₂ : ℕ) : MBlk2(M, N, k₁, k₂) :=
  blockDiagMat (opWeightedLaplaceBlock α a aTilde M N) k₁ k₂
/-- Radial bandwidth `(-aTilde, 0)` of `weightedLaplaceCoeff` for $2 \le \tilde a \le a$. -/
theorem weightedLaplaceCoeff_bandwidth {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {a aTilde : ℕ} (haTilde : 2 ≤ aTilde) (hle : aTilde ≤ a) (k j l : ℕ)
    (h : weightedLaplaceCoeff α a aTilde k j l ≠ 0) :
    -(aTilde : ℤ) ≤ (l : ℤ) - (j : ℤ) ∧ (l : ℤ) - (j : ℤ) ≤ 0 := by
  unfold weightedLaplaceCoeff at h
  set P := Rp(α, (a : ℝ), k) l; set Q := Rp(α, ((a - aTilde : ℕ) : ℝ), k) j
  set G := (X - C α) ^ a * P
  refine radialInner_bandwidth (a : ℝ) ((a - aTilde : ℕ) : ℝ) hα0 hα1 (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (j := j) aTilde 0 l
    (by have := natDegree_weightedLaplacePoly_le α haTilde hle k P
        have : P.natDegree = l := natDeg_Rp hα0 hα1 (Nat.cast_nonneg _) k l; omega)
    ⟨sturmLiouvillePoly k Q, by
      have := natDegree_sturmLiouvillePoly_le k Q
      have : Q.natDegree = j := natDeg_Rp hα0 hα1 (Nat.cast_nonneg _) k j; omega, ?_⟩ h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (haTilde.trans hle)
  have hd : derivative ((X - C α : ℝ[X]) ^ (m + 2)) =
      C ((m + 2 : ℕ) : ℝ) * (X - C α) ^ (m + 1) := by
    rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
      C_eq_natCast]; rfl
  have h1 : EqOn (fun z ↦ (weightedLaplacePoly α a aTilde k P).eval z * Q.eval z *
        weightR α ((a - aTilde : ℕ) : ℝ) ((2 * k : ℕ) : ℝ) z)
      (fun z ↦ Q.eval z * (sturmLiouvillePoly k G).eval z * (1 - z ^ 2) ^ k) (uIcc α 1) :=
    fun z hz ↦ by
      rw [uIcc_of_le hα1.le] at hz; dsimp only
      rw [weightR_nat_nat_even (a - aTilde) k (by linarith [hz.1]) hz.2,
        show G = (X - C α) ^ a * P from rfl,
        sturmLiouvillePoly_mul_sub_pow_eq_weightedLaplacePoly α haTilde hle k P]
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
  dsimp only [Q]
  rw [intervalIntegral.integral_congr h1, sturmLiouville_ibp_twice k (Or.inl
    ⟨by simp [G, hm, zero_pow (Nat.succ_ne_zero (m + 1))],
     by simp [G, hm, derivative_mul, hd, zero_pow (Nat.succ_ne_zero _)]⟩)]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le hα1.le] at hz; rw [weightR_nat_nat_even a k (by linarith [hz.1]) hz.2]
  simp only [G, eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
/-- `opWeightedLaplaceMat` is block-diagonal with sub-block bandwidths `(2 * aTilde, 0)`. -/
theorem opWeightedLaplace_sparsity {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {a aTilde : ℕ} (haTilde : 2 ≤ aTilde) (hle : aTilde ≤ a) (M N : ℕ) :
    IsBlockDiagonal (opWeightedLaplaceMat α a aTilde M N) ∧
      HasSubBlockBandwidth (opWeightedLaplaceMat α a aTilde M N) (2 * aTilde) 0 :=
  blockDiagMat_sparsity _ fun k ↦
    hasBandwidth_diagModeBlock (weightedLaplaceCoeff_bandwidth hα0 hα1 haTilde hle k) M N k
/-- Specialization of `opWeightedLaplace_sparsity` to $\tilde a = 2$ with bandwidths `(4, 0)`. -/
theorem opWeightedLaplace_sparsity_two {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {a : ℕ} (ha : 2 ≤ a) (M N : ℕ) :
    IsBlockDiagonal (opWeightedLaplaceMat α a 2 M N) ∧
      HasSubBlockBandwidth (opWeightedLaplaceMat α a 2 M N) 4 0 :=
  opWeightedLaplace_sparsity hα0 hα1 (le_refl 2) ha M N
/-- Exact action of $\mathcal{L}_W^{(a)\to(a-\tilde a)}$ on `weightedModeExpansion`. -/
theorem opWeightedLaplace_action {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {a aTilde : ℕ} (haTilde : 2 ≤ aTilde) (hle : aTilde ≤ a) {M N : ℕ} (hMN : N + aTilde ≤ M)
    (f : ModeVec N) (p : S2) :
    ΔS (weightedModeExpansion α a N f ∘ Subtype.val) p =
      weightedModeExpansion α (a - aTilde) M
        (blockDiagMulVec (opWeightedLaplaceBlock α a aTilde M N) f) (p : E3) := by
  rw [laplaceBeltrami_weightedModeExpansion_eq, weightedModeExpansion,
    modeExpansion_diagModeBlock_eq hα0 hα1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) aTilde hMN
      (opWeightedLaplaceBlock α a aTilde M N) (weightedLaplacePoly α a aTilde) (fun _ ↦ rfl)
      (natDegree_weightedLaplacePoly_le α haTilde hle), Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [sturmLiouvillePoly_mul_sub_pow_eq_weightedLaplacePoly α haTilde hle]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
/-- Radial coupling entry of the Dirichlet-weighted Laplacian $\Delta_W^{(1)}$. -/
noncomputable def laplaceW1Coeff (α : ℝ) (k j l : ℕ) : ℝ := innerR α 1 ((2 * k : ℕ) : ℝ)
    (sturmLiouvillePoly k ((X - C α) * Rp(α, 1, k) l)) (Rp(α, 1, k) j)
/-- Mode-`k` block of the Dirichlet-weighted Laplacian $\Delta_W^{(1)}$. -/
noncomputable def opLaplaceW1Block (α : ℝ) (M N k : ℕ) : MBlk(M, N, k) :=
  diagModeBlock (laplaceW1Coeff α k) M N k
/-- Full block-diagonal matrix of $\Delta_W^{(1)}$. -/
noncomputable def opLaplaceW1Mat (α : ℝ) (M N k₁ k₂ : ℕ) : MBlk2(M, N, k₁, k₂) :=
  blockDiagMat (opLaplaceW1Block α M N) k₁ k₂
/-- Symmetry of the radial Dirichlet-Laplacian entries `laplaceW1Coeff`. -/
theorem laplaceW1Coeff_symm {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (k j l : ℕ) :
    laplaceW1Coeff α k j l = laplaceW1Coeff α k l j := by
  have hrew : ∀ u v : ℕ, laplaceW1Coeff α k u v = (omegaR α 1 ((2 * k : ℕ) : ℝ))⁻¹ *
      ∫ z in α..1, ((X - C α) * Rp(α, 1, k) u).eval z *
        (sturmLiouvillePoly k ((X - C α) * Rp(α, 1, k) v)).eval z * (1 - z ^ 2) ^ k := fun u v ↦ by
    unfold laplaceW1Coeff; rw [innerR_def]; congr 1
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hα1.le] at hz; rw [weightR_eq_pow_nat_even k (by linarith [hz.1]) hz.2,
      Real.rpow_one]; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring
  rw [hrew j l, hrew l j, sturmLiouville_ibp_once k (Or.inl (by simp)),
    sturmLiouville_ibp_once k (Or.inl (by simp))]
  congr 1; congr 1 <;> (congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring)
/-- Radial tridiagonal bandwidth `(-1, 1)` of `laplaceW1Coeff`. -/
theorem laplaceW1Coeff_bandwidth {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (k j l : ℕ)
    (h : laplaceW1Coeff α k j l ≠ 0) : (-1 : ℤ) ≤ (l : ℤ) - (j : ℤ) ∧ (l : ℤ) - (j : ℤ) ≤ 1 := by
  have hle : ∀ u v : ℕ, v + 1 < u → laplaceW1Coeff α k u v = 0 := fun u v huv ↦ by
    refine innerR_eq_zero_of_natDegree_lt hα0 hα1 zero_le_one (Nat.cast_nonneg _) (Or.inr ?_)
    have := natDegree_sturmLiouvillePoly_le k ((X - C α) * Rp(α, 1, k) v)
    have hm := natDegree_mul_le (p := X - C α) (q := Rp(α, 1, k) v)
    rw [natDegree_X_sub_C, natDeg_Rp hα0 hα1 zero_le_one] at hm; omega
  exact ⟨by by_contra hlt; exact h (hle j l (by omega)),
    by by_contra hgt; rw [laplaceW1Coeff_symm hα0 hα1] at h; exact h (hle l j (by omega))⟩
/-- `opLaplaceW1Mat` is block-diagonal with sub-block bandwidths `(2, 2)`. -/
theorem opLaplaceW1_sparsity {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (M N : ℕ) :
    IsBlockDiagonal (opLaplaceW1Mat α M N) ∧ HasSubBlockBandwidth (opLaplaceW1Mat α M N) 2 2 :=
  blockDiagMat_sparsity _ fun k ↦
    hasBandwidth_diagModeBlock (laplaceW1Coeff_bandwidth hα0 hα1 k) M N k
/-- Symmetry of the square mode block `opLaplaceW1Block α N N k`. -/
theorem opLaplaceW1Block_transpose {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (N k : ℕ) :
    (opLaplaceW1Block α N N k).transpose = opLaplaceW1Block α N N k :=
  diagModeBlock_transpose (laplaceW1Coeff_symm hα0 hα1 k) N k
/-- Exact action of $\Delta_W^{(1)}$ mapping `weightedModeExpansion α 1` to `modeExpansion α 1`. -/
theorem opLaplaceW1_action {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {M N : ℕ} (hMN : N + 1 ≤ M) (f : ModeVec N) (p : S2) :
    ΔS (weightedModeExpansion α 1 N f ∘ Subtype.val) p =
      modeExpansion α 1 M (blockDiagMulVec (opLaplaceW1Block α M N) f) (p : E3) := by
  rw [laplaceBeltrami_weightedModeExpansion_eq,
    modeExpansion_diagModeBlock_eq hα0 hα1 zero_le_one zero_le_one 1 hMN (opLaplaceW1Block α M N)
      (fun k p ↦ sturmLiouvillePoly k ((X - C α) * p)) (fun _ ↦ rfl)
      (fun k p ↦ (natDegree_sturmLiouvillePoly_le k _).trans
        (by have hm := natDegree_mul_le (p := X - C α) (q := p)
            rw [natDegree_X_sub_C] at hm; omega))]
  simp only [pow_one, Nat.cast_one]
/-! ### Definition 6 & Lemma 4: Sparse Parameter-Conversion Operators -/
/-- Radial coupling entry of the unweighted parameter-raising operator $T^{(a)\to(a+\tilde a)}$. -/
noncomputable def convertCoeff (α a : ℝ) (aTilde k j l : ℕ) : ℝ :=
  innerR α (a + (aTilde : ℝ)) ((2 * k : ℕ) : ℝ) (Rp(α, a, k) l) (Rp(α, a + (aTilde : ℝ), k) j)
/-- Mode-`k` block of $T^{(a)\to(a+\tilde a)}$. -/
noncomputable def opConvertBlock (α a : ℝ) (aTilde M N k : ℕ) : MBlk(M, N, k) :=
  diagModeBlock (convertCoeff α a aTilde k) M N k
/-- Full block-diagonal matrix of $T^{(a)\to(a+\tilde a)}$. -/
noncomputable def opConvertMat (α a : ℝ) (aTilde M N k₁ k₂ : ℕ) : MBlk2(M, N, k₁, k₂) :=
  blockDiagMat (opConvertBlock α a aTilde M N) k₁ k₂
/-- Radial bandwidth `(0, aTilde)` of `convertCoeff`. -/
theorem convertCoeff_bandwidth {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    (aTilde k j l : ℕ) (h : convertCoeff α a aTilde k j l ≠ 0) :
    (0 : ℤ) ≤ (l : ℤ) - (j : ℤ) ∧ (l : ℤ) - (j : ℤ) ≤ (aTilde : ℤ) := by
  have ha' : 0 ≤ a + (aTilde : ℝ) := by positivity
  simpa using radialInner_bandwidth_ibp a a (a + (aTilde : ℝ)) hα0 hα1 ha ha ha' 0 aTilde l 0
    aTilde 0 (by simp) rfl (S0 := (X - C α) ^ aTilde * Rp(α, a + (aTilde : ℝ), k) j) (G := 0)
    (by rw [natDeg_Rp hα0 hα1 ha]; omega)
    (by have hm := natDegree_mul_le (p := (X - C α) ^ aTilde) (q := Rp(α, a + (aTilde : ℝ), k) j)
        rw [natDegree_pow, natDegree_X_sub_C, mul_one, natDeg_Rp hα0 hα1 ha'] at hm; omega)
    (by simp only [ibpAdjPoly_def, derivative_zero, mul_zero, add_zero, sub_zero, pow_zero, one_mul]
        ring) h
/-- `opConvertMat` is block-diagonal with sub-block bandwidths `(0, 2 * aTilde)`. -/
theorem opConvert_sparsity {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (aTilde M N : ℕ) :
    IsBlockDiagonal (opConvertMat α a aTilde M N) ∧
      HasSubBlockBandwidth (opConvertMat α a aTilde M N) 0 (2 * aTilde) :=
  blockDiagMat_sparsity _ fun k ↦ hasBandwidth_diagModeBlock (L := 0) (U := aTilde)
    (fun j l h ↦ by simpa using convertCoeff_bandwidth hα0 hα1 ha aTilde k j l h) M N k
/-- Exact parameter-raising action of $T^{(a)\to(a+\tilde a)}$ on `modeExpansion`. -/
theorem opConvert_action {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (aTilde : ℕ)
    {M N : ℕ} (hMN : N ≤ M) (f : ModeVec N) (x : E3) :
    modeExpansion α a N f x = modeExpansion α (a + (aTilde : ℝ)) M
      (blockDiagMulVec (opConvertBlock α a aTilde M N) f) x := by
  rw [modeExpansion_diagModeBlock_eq hα0 hα1 ha (by positivity) 0 (by simpa using hMN)
      (opConvertBlock α a aTilde M N) (fun _ p ↦ p) (fun _ ↦ rfl) (fun _ _ ↦ by simp)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [capFunQ_def, capPolyQ_def, eval_capPolyOfR]
/-- Radial coupling entry of $T_W^{(a)\to(a-\tilde a)}$. -/
noncomputable def weightedConvertCoeff (α : ℝ) (a aTilde k j l : ℕ) : ℝ :=
  innerR α ((a - aTilde : ℕ) : ℝ) ((2 * k : ℕ) : ℝ)
    ((X - C α) ^ aTilde * Rp(α, (a : ℝ), k) l) (Rp(α, ((a - aTilde : ℕ) : ℝ), k) j)
/-- Mode-`k` block of $T_W^{(a)\to(a-\tilde a)}$. -/
noncomputable def opWeightedConvertBlock (α : ℝ) (a aTilde M N k : ℕ) : MBlk(M, N, k) :=
  diagModeBlock (weightedConvertCoeff α a aTilde k) M N k
/-- Full block-diagonal matrix of $T_W^{(a)\to(a-\tilde a)}$. -/
noncomputable def opWeightedConvertMat (α : ℝ) (a aTilde M N k₁ k₂ : ℕ) : MBlk2(M, N, k₁, k₂) :=
  blockDiagMat (opWeightedConvertBlock α a aTilde M N) k₁ k₂
/-- Radial bandwidth `(-aTilde, 0)` of `weightedConvertCoeff` for $\tilde a \le a$. -/
theorem weightedConvertCoeff_bandwidth {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {a aTilde : ℕ} (hle : aTilde ≤ a) (k j l : ℕ)
    (h : weightedConvertCoeff α a aTilde k j l ≠ 0) :
    -(aTilde : ℤ) ≤ (l : ℤ) - (j : ℤ) ∧ (l : ℤ) - (j : ℤ) ≤ 0 :=
  radialInner_bandwidth_ibp (a : ℝ) ((a - aTilde : ℕ) : ℝ) ((a - aTilde : ℕ) : ℝ) hα0 hα1
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) aTilde 0 l 0 0 aTilde
    (by simp [← Nat.cast_add, Nat.sub_add_cancel hle]) (by simp)
    (S0 := Rp(α, ((a - aTilde : ℕ) : ℝ), k) j) (G := 0)
    (by have hm := natDegree_mul_le (p := (X - C α) ^ aTilde) (q := Rp(α, (a : ℝ), k) l)
        rw [natDegree_pow, natDegree_X_sub_C, mul_one, natDeg_Rp hα0 hα1 (Nat.cast_nonneg _)] at hm
        omega)
    (by rw [natDeg_Rp hα0 hα1 (Nat.cast_nonneg _)])
    (by simp only [ibpAdjPoly_def, derivative_zero, mul_zero, add_zero, sub_zero, pow_zero, one_mul]
        ring) h
/-- `opWeightedConvertMat` is block-diagonal with sub-block bandwidths `(2 * aTilde, 0)`. -/
theorem opWeightedConvert_sparsity {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {a aTilde : ℕ} (hle : aTilde ≤ a) (M N : ℕ) :
    IsBlockDiagonal (opWeightedConvertMat α a aTilde M N) ∧
      HasSubBlockBandwidth (opWeightedConvertMat α a aTilde M N) (2 * aTilde) 0 :=
  blockDiagMat_sparsity _ fun k ↦
    hasBandwidth_diagModeBlock (weightedConvertCoeff_bandwidth hα0 hα1 hle k) M N k
/-- Exact parameter-lowering action of $T_W^{(a)\to(a-\tilde a)}$ on `weightedModeExpansion`. -/
theorem opWeightedConvert_action {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {a aTilde : ℕ} (hle : aTilde ≤ a) {M N : ℕ} (hMN : N + aTilde ≤ M) (f : ModeVec N) (x : E3) :
    weightedModeExpansion α a N f x = weightedModeExpansion α (a - aTilde) M
      (blockDiagMulVec (opWeightedConvertBlock α a aTilde M N) f) x := by
  rw [weightedModeExpansion, weightedModeExpansion,
    modeExpansion_diagModeBlock_eq hα0 hα1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) aTilde hMN
      (opWeightedConvertBlock α a aTilde M N) (fun _ p ↦ (X - C α) ^ aTilde * p) (fun _ ↦ rfl)
      (fun _ p ↦ by
        have hm := natDegree_mul_le (p := (X - C α) ^ aTilde) (q := p)
        rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hm; omega),
    modeExpansion, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [capFunQ_def, capPolyQ_def, eval_capPolyOfR,
    show (x 2 - α) ^ a = (x 2 - α) ^ (a - aTilde) * (x 2 - α) ^ aTilde by
      rw [← pow_add, Nat.sub_add_cancel hle]]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
private def singleModeVec {N : ℕ} (k : ℕ) (fk : Fin (modeBlockSize N k) → ℝ) : ModeVec N :=
  fun k' ↦ if h : k' = k then h ▸ fk else 0
private lemma blockDiagMulVec_singleModeVec {M N k : ℕ} (hkN : k ≤ N) (B : ∀ k, MBlk(M, N, k))
    (fk : Fin (modeBlockSize N k) → ℝ) :
    blockDiagMulVec B (singleModeVec k fk) = singleModeVec k (B k *ᵥ fk) := by
  ext k' p; by_cases hk' : k' = k <;> [subst hk'; skip] <;> simp [blockDiagMulVec, singleModeVec, *]
private lemma modeExpansion_singleModeVec (α b : ℝ) {N k : ℕ} (hkN : k ≤ N)
    (fk : Fin (modeBlockSize N k) → ℝ) (x : E3) :
    modeExpansion α b N (singleModeVec k fk) x = fk ⬝ᵥ modeVecQ α b N k x := by
  rw [modeExpansion, Finset.sum_eq_single k (fun k' _ hne ↦ by simp [singleModeVec, hne])
    (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN))).elim)]
  simp [singleModeVec, dotProduct, modeVecQ]
private lemma weightedModeExpansion_singleModeVec (α : ℝ) {a N k : ℕ} (hkN : k ≤ N)
    (fk : Fin (modeBlockSize N k) → ℝ) (x : E3) :
    weightedModeExpansion α a N (singleModeVec k fk) x = fk ⬝ᵥ weightedModeVecQ α a N k x := by
  rw [weightedModeExpansion, modeExpansion_singleModeVec α (a : ℝ) hkN fk x]
  simp only [dotProduct, weightedModeVecQ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma mulVec_single_dotProduct {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) (q : Fin c)
    (v : Fin r → ℝ) : (A *ᵥ Pi.single q 1) ⬝ᵥ v = (A.transpose *ᵥ v) q := by
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
/-- Transpose identity
$(T^{(a)\to(a+\tilde a)}_k)^\top \tilde{\mathbb{Q}}_{M,k}^{(a+\tilde a)} =
  \tilde{\mathbb{Q}}_{N,k}^{(a)}$. -/
theorem opConvertBlock_transpose_mulVec_modeVecQ {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (aTilde : ℕ) {M N k : ℕ} (hMN : N ≤ M) (hkN : k ≤ N) (x : E3) :
    (opConvertBlock α a aTilde M N k).transpose *ᵥ modeVecQ α (a + (aTilde : ℝ)) M k x =
      modeVecQ α a N k x := by
  ext q; have hact := opConvert_action hα0 hα1 ha aTilde hMN (singleModeVec k (Pi.single q 1)) x
  rw [modeExpansion_singleModeVec α a hkN, blockDiagMulVec_singleModeVec hkN,
    modeExpansion_singleModeVec α (a + (aTilde : ℝ)) (hkN.trans hMN),
    mulVec_single_dotProduct] at hact
  simpa using hact.symm
/-- Weighted transpose identity
$(T_W^{(a)\to(a-\tilde a)}_k)^\top \tilde{\mathbb{W}}_{M,k}^{(a-\tilde a)} =
  \tilde{\mathbb{W}}_{N,k}^{(a)}$. -/
theorem opWeightedConvertBlock_transpose_mulVec_weightedModeVecQ {α : ℝ} (hα0 : -1 ≤ α)
    (hα1 : α < 1) {a aTilde M N k : ℕ} (hle : aTilde ≤ a) (hMN : N + aTilde ≤ M) (hkN : k ≤ N)
    (x : E3) :
    (opWeightedConvertBlock α a aTilde M N k).transpose *ᵥ weightedModeVecQ α (a - aTilde) M k x =
      weightedModeVecQ α a N k x := by
  ext q; have hact := opWeightedConvert_action hα0 hα1 hle hMN (singleModeVec k (Pi.single q 1)) x
  rw [weightedModeExpansion_singleModeVec α hkN, blockDiagMulVec_singleModeVec hkN,
    weightedModeExpansion_singleModeVec α (hkN.trans (by omega : N ≤ M)),
    mulVec_single_dotProduct] at hact
  simpa using hact.symm
end Papers.arxiv_2012_11493
