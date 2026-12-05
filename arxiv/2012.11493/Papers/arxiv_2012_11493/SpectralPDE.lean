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

public import Papers.arxiv_2012_11493.OperatorClenshaw

import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

/-!
# Further Differential Operators (§3.1), Poisson (§5.1), and Biharmonic PDEs (§5.3)

Formalizes Section 3.1 (`\label{subsection:furtherdiffoperators}`), Section 5.1
(`Poisson`, `\label{eqn:poisson}`), and Section 5.3 (`Biharmonic`, `\label{eqn:biharmonic}`) of
Snowball & Olver (`arXiv:2012.11493`) on `sphericalCap α` and the canonical unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`:

1. **Quadrature mode vector**: `quadModeVec` and `modeExpansion_quadModeVec` bridging Section 4.3
   (`capQuadCoeff`) to Fourier-mode expansions `modeExpansion`.
2. **Section 3.1 (`\label{subsection:furtherdiffoperators}`)**:
   * The $\rho^2$-factored spherical Laplacian `opRhoSqLaplaceBlock` / `opRhoSqLaplaceMat`:
     $D_\varphi^{(0)} W_\varphi^{(1)} + T^{(0)\to(1)} T_W^{(1)\to(0)} (D_\theta)^2$, block-diagonal
     with sub-block bandwidths `(6, 6)` (`opRhoSqLaplace_sparsity`), exact action
     `opRhoSqLaplace_action`, and zero Dirichlet boundary values on $z = \alpha$.
   * The Biharmonic operator `opBiharmonicBlock` / `opBiharmonicMat`:
     $\mathcal{B}_W^{(2)} = \mathcal{L}^{(0)\to(2)} \mathcal{L}_W^{(2)\to(0)}$, block-diagonal with
     sub-block bandwidths `(4, 4)` (`opBiharmonic_sparsity`), exact action `opBiharmonic_action`,
     and zero Dirichlet + intrinsic gradient boundary vanishing on $z = \alpha$.
3. **Section 5.1 Poisson (`\label{eqn:poisson}`)**: `poisson_spectral_solution` and
   `poisson_quadrature_spectral_solution`.
4. **Section 5.3 Biharmonic (`\label{eqn:biharmonic}`)**: `biharmonic_spectral_solution` and
   `biharmonic_quadrature_spectral_solution`.

Variable-coefficient Helmholtz sparsity and PDE solutions (§5.2) are formalized in
`HelmholtzSparsity.lean` and `Helmholtz.lean`.

## Source correspondence

`spherical-caps.tex` (`arXiv:2012.11493`):
* Section 3.1 (lines 832–848) & Figure `\label{fig:sparsity}` (lines 803–829).
* Section 5.1 Poisson (`\label{eqn:poisson}`, lines 1145–1165).
* Section 5.3 Biharmonic (`\label{eqn:biharmonic}`, lines 1214–1225).

## Formalization notes

See `README.md#formalization-notes` and `Errata.lean` for Sections 3.1/5.3's boundary normal
vector definition (lines 841–843, 1220–1224).
-/

public section

open Finset Matrix MeasureTheory Polynomial Set
open scoped Bundle ContDiff Manifold Matrix Polynomial Real

namespace Papers.arxiv_2012_11493

private local instance instFinrankE3FactSpectralPDE :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "ΔS" => TauCeti.Manifold.laplaceBeltrami (𝓡 2)
local notation "MBlk(" M ", " N ", " k ")" =>
  Matrix (Fin (modeBlockSize M k)) (Fin (modeBlockSize N k)) ℝ
local notation "MBlk2(" M ", " N ", " k₁ ", " k₂ ")" =>
  Matrix (Fin (modeBlockSize M k₁)) (Fin (modeBlockSize N k₂)) ℝ
local notation "Rp(" α ", " a ", " k ")" => polyR α a ((2 * k : ℕ) : ℝ)

/-! ### Auxiliary algebra and basis-bridge lemmas -/

private lemma natDeg_Rp {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (k n : ℕ) :
    (Rp(α, a, k) n).natDegree = n :=
  natDegree_polyR hα0 hα1 ha (Nat.cast_nonneg _) n

private lemma dPhiPoly_add (k : ℕ) (p q : ℝ[X]) :
    dPhiPoly k (p + q) = dPhiPoly k p + dPhiPoly k q := by
  simp only [dPhiPoly_def, derivative_add]; ring

private lemma dPhiPoly_C_mul (k : ℕ) (c : ℝ) (p : ℝ[X]) :
    dPhiPoly k (C c * p) = C c * dPhiPoly k p := by
  simp only [dPhiPoly_def, derivative_mul, derivative_C, zero_mul, zero_add]; ring

private lemma dPhiPoly_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    dPhiPoly k (∑ j ∈ s, f j) = ∑ j ∈ s, dPhiPoly k (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dPhiPoly_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, dPhiPoly_add, ih, Finset.sum_insert ha]

private lemma blockDiagMulVec_add {M N : ℕ} (A B : ∀ k, MBlk(M, N, k)) (f : ModeVec N) :
    blockDiagMulVec (fun k ↦ A k + B k) f =
      fun k ↦ blockDiagMulVec A f k + blockDiagMulVec B f k := by
  ext k p
  by_cases hk : k ≤ N <;> simp [blockDiagMulVec_def, hk, Matrix.add_mulVec]

/-- Linearity of `modeExpansion` under pointwise addition of coefficient vectors. -/
theorem modeExpansion_add (α a : ℝ) (N : ℕ) (f g : ModeVec N) (x : E3) :
    modeExpansion α a N (fun k ↦ f k + g k) x =
      modeExpansion α a N f x + modeExpansion α a N g x := by
  simp only [modeExpansion_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `modeExpansion`. -/
theorem modeExpansion_smul (α a : ℝ) (N : ℕ) (c : ℝ) (f : ModeVec N) (x : E3) :
    modeExpansion α a N (fun k ↦ c • f k) x = c * modeExpansion α a N f x := by
  simp only [modeExpansion_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma modeExpansion_diagModeBlock_eval {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {M N : ℕ} (d : ℕ) (hMN : N + d ≤ M)
    (B : ∀ k : ℕ, MBlk(M, N, k)) (P : ℕ → ℝ[X] → ℝ[X])
    (hB : ∀ k, B k = diagModeBlock (fun j l ↦
      innerR α b ((2 * k : ℕ) : ℝ) (P k (Rp(α, a, k) l)) (Rp(α, b, k) j)) M N k)
    (hdeg : ∀ k p, (P k p).natDegree ≤ p.natDegree + d) (f : ModeVec N) (x : E3) :
    modeExpansion α b M (blockDiagMulVec B f) x =
      ∑ k ∈ Finset.range (N + 1), ∑ q : Fin (modeBlockSize N k), f k q *
        ((P k (Rp(α, a, k) (modeEntryDeg k q.1 - k))).eval (x 2) *
          MvPolynomial.eval ![x 0, x 1] (circHarmHomog k (modeEntryParity k q.1))) := by
  rw [modeExpansion_blockDiagMulVec α b (by omega)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hB k]
  simpa only [capFunQ_def, capPolyQ_def, eval_capPolyOfR] using
    diagModeBlock_mulVec_eval_sum hkN _ (fun j ↦ Rp(α, b, k) j) (fun l ↦ P k (Rp(α, a, k) l))
      (fun l hl ↦ poly_eq_sum_polyR hα0 hα1 hb (Nat.cast_nonneg _) _ (M - k)
        (by have := hdeg k (Rp(α, a, k) l); rw [natDeg_Rp hα0 hα1 ha] at this; omega)) (f k) x

/-- Spectral coefficient vector computed via Section 4.3 spherical-cap quadrature
(`capQuadCoeff`). -/
@[expose] noncomputable def quadModeVec (α a : ℝ) (M₁ M₂ N : ℕ) (f : E3 → ℝ) : ModeVec N :=
  fun k q ↦ capQuadCoeff α a M₁ M₂ (modeEntryDeg k q.1) k (modeEntryParity k q.1) f

theorem quadModeVec_def (α a : ℝ) (M₁ M₂ N : ℕ) (f : E3 → ℝ) (k : ℕ)
    (q : Fin (modeBlockSize N k)) :
    quadModeVec α a M₁ M₂ N f k q =
      capQuadCoeff α a M₁ M₂ (modeEntryDeg k q.1) k (modeEntryParity k q.1) f := rfl

/-- Exact quadrature expansion equivalence on $\mathbb{S}^2$ for any trivariate polynomial $P$ of
total degree $\le N$ (`capPolyQ_quad_expansion` in Fourier-mode ordering). -/
theorem modeExpansion_quadModeVec {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ M₂ N : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hdeg₁ : 2 * N ≤ 2 * M₁ - 1) (hdeg₂ : 2 * N ≤ 2 * M₂ - 1)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ N) (p : S2) :
    modeExpansion α a N (quadModeVec α a M₁ M₂ N (fun x ↦ MvPolynomial.eval x P)) (p : E3) =
      MvPolynomial.eval (p : E3) P := by
  rw [capPolyQ_quad_expansion (α := α) (a := a) hα0 hα1 ha hM₁ hM₂ hdeg₁ hdeg₂ P hP p,
    modeExpansion_def, ← Fin.sum_univ_eq_sum_range (f := fun k ↦
      ∑ q : Fin (modeBlockSize N k), quadModeVec α a M₁ M₂ N (fun x ↦ MvPolynomial.eval x P)
        k q * capFunQ α a (modeEntryDeg k q.1) k (modeEntryParity k q.1) (p : E3)),
    ← Fintype.sum_sigma (f := fun m : ModeIdx N ↦
      quadModeVec α a M₁ M₂ N (fun x ↦ MvPolynomial.eval x P) m.1.1 m.2 *
        capFunQ α a (modeEntryDeg m.1.1 m.2.1) m.1.1 (modeEntryParity m.1.1 m.2.1) (p : E3)),
    ← (modeTruncEquiv N).sum_comp]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rcases idx with ⟨⟨n, k, i, hkn, hi0⟩, hnN⟩
  have hfst : (modeTruncEquiv N ⟨⟨n, k, i, hkn, hi0⟩, hnN⟩).1.1 = k := rfl
  have hsnd : (modeTruncEquiv N ⟨⟨n, k, i, hkn, hi0⟩, hnN⟩).2 =
      modeIdxEquiv N k (hkn.trans hnN) ⟨⟨⟨n, k, i, hkn, hi0⟩, hnN⟩, rfl⟩ := rfl
  have hdeg : modeEntryDeg k (modeTruncEquiv N ⟨⟨n, k, i, hkn, hi0⟩, hnN⟩).2.1 = n := by
    by_cases hk0 : k = 0
    · subst hk0; have hi : i = 0 := hi0 rfl; subst hi
      simp only [hsnd, modeEntryDeg_def, ↓reduceIte, modeIdxEquiv_zero_apply]
    · simp only [hsnd, modeEntryDeg_def, hk0, ↓reduceIte,
        modeIdxEquiv_pos_apply N k n i (by omega) hkn hnN]
      have hi1 : i.1 ≤ 1 := Nat.le_of_lt_succ i.2
      omega
  have hpar : modeEntryParity k (modeTruncEquiv N ⟨⟨n, k, i, hkn, hi0⟩, hnN⟩).2 = i := by
    by_cases hk0 : k = 0
    · subst hk0; exact (hi0 rfl).symm
    · ext
      simp only [hsnd, modeEntryParity_def, hk0, ↓reduceIte,
        modeIdxEquiv_pos_apply N k n i (by omega) hkn hnN]
      have hi1 : i.1 ≤ 1 := Nat.le_of_lt_succ i.2
      omega
  simp only [quadModeVec_def, hfst, hdeg, hpar]

/-! ### Section 3.1: $\rho^2$-factored Laplacian and Biharmonic operators -/

/-- Mode-`k` block of the $\rho^2$-factored spherical Laplacian
$D_\varphi^{(0)} W_\varphi^{(1)} + T^{(0)\to(1)} T_W^{(1)\to(0)} (D_\theta)^2$ (§3.1). -/
@[expose] noncomputable def opRhoSqLaplaceBlock (α : ℝ) (M M₁ N k : ℕ) : MBlk(M, N, k) :=
  opDPhiBlock α 0 M M₁ k * opWPhiBlock α 1 M₁ N k +
    opConvertBlock α 0 1 M M₁ k * opWeightedConvertBlock α 1 1 M₁ N k *
      (opDThetaBlock N N k * opDThetaBlock N N k)

theorem opRhoSqLaplaceBlock_def (α : ℝ) (M M₁ N k : ℕ) :
    opRhoSqLaplaceBlock α M M₁ N k =
      opDPhiBlock α 0 M M₁ k * opWPhiBlock α 1 M₁ N k +
        opConvertBlock α 0 1 M M₁ k * opWeightedConvertBlock α 1 1 M₁ N k *
          (opDThetaBlock N N k * opDThetaBlock N N k) := rfl

/-- Full block-diagonal matrix of $\rho(z)^2 \Delta_S$ (§3.1). -/
@[expose] noncomputable def opRhoSqLaplaceMat (α : ℝ) (M M₁ N k₁ k₂ : ℕ) : MBlk2(M, N, k₁, k₂) :=
  blockDiagMat (opRhoSqLaplaceBlock α M M₁ N) k₁ k₂

theorem opRhoSqLaplaceMat_def (α : ℝ) (M M₁ N k₁ k₂ : ℕ) :
    opRhoSqLaplaceMat α M M₁ N k₁ k₂ =
      blockDiagMat (opRhoSqLaplaceBlock α M M₁ N) k₁ k₂ := rfl

/-- `opRhoSqLaplaceMat` is block-diagonal with sub-block bandwidths `(6, 6)` (§3.1,
Figure `\label{fig:sparsity}`(b)). -/
theorem opRhoSqLaplace_sparsity {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (M M₁ N : ℕ) :
    IsBlockDiagonal (opRhoSqLaplaceMat α M M₁ N) ∧
      HasSubBlockBandwidth (opRhoSqLaplaceMat α M M₁ N) 6 6 := by
  refine blockDiagMat_sparsity _ fun k ↦ ?_
  have hbDPhi : HasBandwidth (opDPhiBlock α 0 M M₁ k) 2 4 := by
    rw [opDPhiBlock_def]
    simpa using hasBandwidth_diagModeBlock (dPhiCoeff_bandwidth hα0 hα1 le_rfl k) M M₁ k
  have hbWPhi : HasBandwidth (opWPhiBlock α 1 M₁ N k) 4 2 := by
    rw [opWPhiBlock_def]
    simpa using hasBandwidth_diagModeBlock (wPhiCoeff_bandwidth hα0 hα1 le_rfl k) M₁ N k
  have hbConv : HasBandwidth (opConvertBlock α 0 1 M M₁ k) 0 2 := by
    change HasBandwidth (diagModeBlock (convertCoeff α 0 1 k) M M₁ k) 0 2
    simpa using hasBandwidth_diagModeBlock (L := 0) (U := 1)
      (fun j l h ↦ by simpa using convertCoeff_bandwidth hα0 hα1 le_rfl 1 k j l h) M M₁ k
  have hbWConv : HasBandwidth (opWeightedConvertBlock α 1 1 M₁ N k) 2 0 := by
    change HasBandwidth (diagModeBlock (weightedConvertCoeff α 1 1 k) M₁ N k) 2 0
    simpa using hasBandwidth_diagModeBlock (L := 1) (U := 0)
      (fun j l h ↦ by simpa using weightedConvertCoeff_bandwidth hα0 hα1 (le_refl 1) k j l h)
      M₁ N k
  have h1 : HasBandwidth (opDPhiBlock α 0 M M₁ k * opWPhiBlock α 1 M₁ N k) 6 6 := by
    simpa using hasBandwidth_mul hbDPhi hbWPhi
  have h2 : HasBandwidth (opConvertBlock α 0 1 M M₁ k * opWeightedConvertBlock α 1 1 M₁ N k *
      (opDThetaBlock N N k * opDThetaBlock N N k)) 6 6 :=
    hasBandwidth_mono (hasBandwidth_mul (hasBandwidth_mul hbConv hbWConv)
      (hasBandwidth_mul (hasBandwidth_opDThetaBlock N N k) (hasBandwidth_opDThetaBlock N N k)))
      (by omega) (by omega)
  exact hasBandwidth_add h1 h2

/-- Exact action of `opRhoSqLaplaceBlock` as $\rho(z)^2 \Delta_S$ on $a = 1$ weighted expansions
everywhere on $\mathbb{S}^2$ (§3.1). -/
theorem opRhoSqLaplace_action {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) {M M₁ N : ℕ}
    (hM₁ : N + 2 ≤ M₁) (hM : M₁ + 1 ≤ M) (f : ModeVec N) (p : S2) :
    rho ((p : E3) 2) ^ 2 * ΔS (weightedModeExpansion α 1 N f ∘ Subtype.val) p =
      modeExpansion α 1 M (blockDiagMulVec (opRhoSqLaplaceBlock α M M₁ N) f) (p : E3) := by
  have hsq : ((p : E3) 0) ^ 2 + ((p : E3) 1) ^ 2 + ((p : E3) 2) ^ 2 = 1 := by
    have hpnorm : ‖(p : E3)‖ = 1 := by simp
    have h := congrArg (fun t : ℝ ↦ t ^ 2) hpnorm
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h
  have hz1 : -1 ≤ (p : E3) 2 := by nlinarith
  have hz2 : (p : E3) 2 ≤ 1 := by nlinarith
  rw [show opRhoSqLaplaceBlock α M M₁ N = fun k ↦
      opDPhiBlock α 0 M M₁ k * opWPhiBlock α 1 M₁ N k +
        opConvertBlock α 0 1 M M₁ k * opWeightedConvertBlock α 1 1 M₁ N k *
          (opDThetaBlock N N k * opDThetaBlock N N k) from
      funext fun k ↦ opRhoSqLaplaceBlock_def _ _ _ _ k,
    blockDiagMulVec_add, modeExpansion_add]
  have hterm1 :
      modeExpansion α 1 M
          (blockDiagMulVec (fun k ↦ opDPhiBlock α 0 M M₁ k * opWPhiBlock α 1 M₁ N k) f) (p : E3) =
        ∑ k ∈ Finset.range (N + 1), ∑ q : Fin (modeBlockSize N k), f k q *
          ((dPhiPoly k (wPhiPoly α 1 k (Rp(α, 1, k) (modeEntryDeg k q.1 - k)))).eval ((p : E3) 2) *
            MvPolynomial.eval ![(p : E3) 0, (p : E3) 1]
              (circHarmHomog k (modeEntryParity k q.1))) := by
    rw [← blockDiagMulVec_comp (by omega : N ≤ M₁),
      modeExpansion_diagModeBlock_eval hα0 hα1 le_rfl zero_le_one 1 hM
        (opDPhiBlock α 0 M M₁) dPhiPoly
        (fun k ↦ by simp only [opDPhiBlock_def]; congr 1; ext j l; simp [dPhiCoeff_def])
        natDegree_dPhiPoly_le,
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega : N ≤ M₁)))
        (fun k hk hkn ↦ by
          have hkN : ¬ k ≤ N := fun h ↦ hkn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
          simp [blockDiagMulVec_def, hkN])]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show blockDiagMulVec (opWPhiBlock α 1 M₁ N) f k = opWPhiBlock α 1 M₁ N k *ᵥ f k by
      simp [blockDiagMulVec_def, hkN], opWPhiBlock_def]
    refine diagModeBlock_mulVec_eval_sum hkN _ (fun j ↦ dPhiPoly k (Rp(α, 0, k) j))
      (fun l ↦ dPhiPoly k (wPhiPoly α 1 k (Rp(α, 1, k) l))) (fun l hl ↦ ?_) (f k) (p : E3)
    have hw := poly_eq_sum_polyR hα0 hα1 (le_refl 0) (Nat.cast_nonneg (2 * k))
      (wPhiPoly α 1 k (Rp(α, 1, k) l)) (M₁ - k) (by
        have hd := natDegree_wPhiPoly_le α le_rfl k (Rp(α, 1, k) l)
        rw [natDeg_Rp hα0 hα1 zero_le_one] at hd; omega)
    conv_lhs => rw [hw]
    rw [dPhiPoly_sum]
    simp_rw [wPhiCoeff_def, Nat.sub_self, Nat.cast_zero, Nat.cast_one]
    exact Finset.sum_congr rfl fun j _ ↦ dPhiPoly_C_mul k _ _
  have hterm2 :
      modeExpansion α 1 M
          (blockDiagMulVec (fun k ↦ opConvertBlock α 0 1 M M₁ k *
            opWeightedConvertBlock α 1 1 M₁ N k *
            (opDThetaBlock N N k * opDThetaBlock N N k)) f) (p : E3) =
        ∑ k ∈ Finset.range (N + 1), ∑ q : Fin (modeBlockSize N k), f k q *
          ((-(C ((k : ℝ) ^ 2) * ((X - C α) * Rp(α, 1, k) (modeEntryDeg k q.1 - k)))).eval
              ((p : E3) 2) *
            MvPolynomial.eval ![(p : E3) 0, (p : E3) 1]
              (circHarmHomog k (modeEntryParity k q.1))) := by
    let g : ModeVec N := fun k ↦ if k ≤ N then -((k : ℝ) ^ 2) • f k else 0
    have hmul : blockDiagMulVec (fun k ↦ opConvertBlock α 0 1 M M₁ k *
          opWeightedConvertBlock α 1 1 M₁ N k * (opDThetaBlock N N k * opDThetaBlock N N k)) f =
        blockDiagMulVec (opConvertBlock α 0 1 M M₁)
          (blockDiagMulVec (opWeightedConvertBlock α 1 1 M₁ N) g) := by
      rw [blockDiagMulVec_comp (by omega : N ≤ M₁)]
      rw [show (fun k ↦ opConvertBlock α 0 1 M M₁ k * opWeightedConvertBlock α 1 1 M₁ N k *
            (opDThetaBlock N N k * opDThetaBlock N N k)) =
          (fun k ↦ (opConvertBlock α 0 1 M M₁ k * opWeightedConvertBlock α 1 1 M₁ N k) *
            (opDThetaBlock N N k * opDThetaBlock N N k)) from rfl,
        ← blockDiagMulVec_comp (le_refl N) _ (fun k ↦ opDThetaBlock N N k * opDThetaBlock N N k) f]
      congr 1
      ext k q
      by_cases hk : k ≤ N <;> simp [blockDiagMulVec_def, hk, opDThetaBlock_sq_mulVec, g]
    have hconv := opConvert_action hα0 hα1 le_rfl 1 (by omega : M₁ ≤ M)
      (blockDiagMulVec (opWeightedConvertBlock α 1 1 M₁ N) g) (p : E3)
    simp only [zero_add, Nat.cast_one] at hconv
    rw [hmul, ← hconv]
    have hlow := opWeightedConvert_action hα0 hα1 (a := 1) (aTilde := 1) le_rfl
      (by omega : N + 1 ≤ M₁) g (p : E3)
    simp only [Nat.sub_self, weightedModeExpansion_def, Nat.cast_zero, pow_zero, one_mul,
      pow_one, Nat.cast_one] at hlow
    rw [← hlow,
      show modeExpansion α 1 N g (p : E3) =
        ∑ k ∈ Finset.range (N + 1), ∑ q : Fin (modeBlockSize N k), f k q *
          (-((k : ℝ) ^ 2) * (Rp(α, 1, k) (modeEntryDeg k q.1 - k)).eval ((p : E3) 2) *
            MvPolynomial.eval ![(p : E3) 0, (p : E3) 1]
              (circHarmHomog k (modeEntryParity k q.1))) by
        simp only [modeExpansion_def, g, capFunQ_def, capPolyQ_def, eval_capPolyOfR]
        refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [hkN, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; ring]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [eval_neg, eval_mul, eval_C, eval_sub, eval_X]
    ring
  rw [hterm1, hterm2, ← Finset.sum_add_distrib, laplaceBeltrami_weightedModeExpansion_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  set P := Rp(α, 1, k) (modeEntryDeg k q.1 - k)
  set G := (X - C α) * P
  have hdp := congrArg (fun q' : ℝ[X] ↦ q'.eval ((p : E3) 2)) (dPhiPoly_dPhiPoly_sub_sq k G)
  have hdw := congrArg (fun q' : ℝ[X] ↦ (dPhiPoly k q').eval ((p : E3) 2))
    (dPhiPoly_mul_sub_pow α (le_refl 1) k P)
  simp only [Nat.sub_self, pow_zero, one_mul] at hdw
  simp only [pow_one, Nat.cast_one, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C,
    eval_neg] at hdp hdw ⊢
  rw [← hdw]
  have hdiff : f k q * ((dPhiPoly k (dPhiPoly k G)).eval ((p : E3) 2) *
        MvPolynomial.eval ![(p : E3) 0, (p : E3) 1] (circHarmHomog k (modeEntryParity k q.1))) +
      f k q * (-((k : ℝ) ^ 2 * G.eval ((p : E3) 2)) *
        MvPolynomial.eval ![(p : E3) 0, (p : E3) 1] (circHarmHomog k (modeEntryParity k q.1))) =
      f k q * (((dPhiPoly k (dPhiPoly k G)).eval ((p : E3) 2) -
          (k : ℝ) ^ 2 * G.eval ((p : E3) 2)) *
        MvPolynomial.eval ![(p : E3) 0, (p : E3) 1]
          (circHarmHomog k (modeEntryParity k q.1))) := by ring
  rw [hdiff, hdp, ← rho_sq hz1 hz2]
  ring

/-- Boundary Dirichlet vanishing of functions in the domain of `opRhoSqLaplaceMat` (§3.1). -/
theorem opRhoSqLaplace_boundary (α : ℝ) (N : ℕ) (f : ModeVec N) {p : S2} (hp : (p : E3) 2 = α) :
    weightedModeExpansion α 1 N f (p : E3) = 0 :=
  weightedModeExpansion_eq_zero_on_boundary α le_rfl N f hp

/-- Mode-`k` block of the Biharmonic operator
$\mathcal{B}_W^{(2)} := \mathcal{L}^{(0)\to(2)} \mathcal{L}_W^{(2)\to(0)}$ (§3.1). -/
@[expose] noncomputable def opBiharmonicBlock (α : ℝ) (M K N k : ℕ) : MBlk(M, N, k) :=
  opLaplaceBlock α 0 2 M K k * opWeightedLaplaceBlock α 2 2 K N k

theorem opBiharmonicBlock_def (α : ℝ) (M K N k : ℕ) :
    opBiharmonicBlock α M K N k =
      opLaplaceBlock α 0 2 M K k * opWeightedLaplaceBlock α 2 2 K N k := rfl

/-- Full block-diagonal matrix of the Biharmonic operator $\mathcal{B}_W^{(2)}$ (§3.1). -/
@[expose] noncomputable def opBiharmonicMat (α : ℝ) (M K N k₁ k₂ : ℕ) : MBlk2(M, N, k₁, k₂) :=
  blockDiagMat (opBiharmonicBlock α M K N) k₁ k₂

theorem opBiharmonicMat_def (α : ℝ) (M K N k₁ k₂ : ℕ) :
    opBiharmonicMat α M K N k₁ k₂ = blockDiagMat (opBiharmonicBlock α M K N) k₁ k₂ := rfl

/-- `opBiharmonicMat` is block-diagonal with sub-block bandwidths `(4, 4)` (§3.1,
Figure `\label{fig:sparsity}`(d)). -/
theorem opBiharmonic_sparsity {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (M K N : ℕ) :
    IsBlockDiagonal (opBiharmonicMat α M K N) ∧
      HasSubBlockBandwidth (opBiharmonicMat α M K N) 4 4 := by
  refine blockDiagMat_sparsity _ fun k ↦ ?_
  have h1 : HasBandwidth (opLaplaceBlock α 0 2 M K k) 0 4 := by
    change HasBandwidth (diagModeBlock (laplaceCoeff α 0 2 k) M K k) 0 4
    simpa using hasBandwidth_diagModeBlock (L := 0) (U := 2)
      (fun j l h ↦ laplaceCoeff_bandwidth hα0 hα1 le_rfl (le_refl 2) k j l h) M K k
  have h2 : HasBandwidth (opWeightedLaplaceBlock α 2 2 K N k) 4 0 := by
    change HasBandwidth (diagModeBlock (weightedLaplaceCoeff α 2 2 k) K N k) 4 0
    simpa using hasBandwidth_diagModeBlock (L := 2) (U := 0)
      (fun j l h ↦ weightedLaplaceCoeff_bandwidth hα0 hα1 (le_refl 2) (le_refl 2) k j l h) K N k
  simpa [opBiharmonicBlock_def] using hasBandwidth_mul h1 h2

/-- Exact action of $\mathcal{B}_W^{(2)}$ as the spherical biharmonic operator $\Delta_S^2$
on $a = 2$ weighted expansions (§3.1). -/
theorem opBiharmonic_action {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) {M K N : ℕ}
    (hNK : N + 2 ≤ K) (hKM : K ≤ M) (f : ModeVec N) (p : S2) :
    ΔS (ΔS (weightedModeExpansion α 2 N f ∘ Subtype.val)) p =
      modeExpansion α 2 M (blockDiagMulVec (opBiharmonicBlock α M K N) f) (p : E3) := by
  have h1 : (fun q : S2 ↦ ΔS (weightedModeExpansion α 2 N f ∘ Subtype.val) q) =
      modeExpansion α 0 K (blockDiagMulVec (opWeightedLaplaceBlock α 2 2 K N) f) ∘
        (Subtype.val : S2 → E3) := by
    ext q
    have h := opWeightedLaplace_action hα0 hα1 (le_refl 2) (le_refl 2) hNK f q
    simpa [weightedModeExpansion_def] using h
  change ΔS (fun q : S2 ↦ ΔS (weightedModeExpansion α 2 N f ∘ Subtype.val) q) p = _
  rw [h1, opLaplace_action hα0 hα1 le_rfl 2 hKM, blockDiagMulVec_comp (by omega : N ≤ K)]
  simp only [zero_add, Nat.cast_ofNat]
  rw [show (fun k ↦ opLaplaceBlock α 0 2 M K k * opWeightedLaplaceBlock α 2 2 K N k) =
      opBiharmonicBlock α M K N from funext fun k ↦ (opBiharmonicBlock_def α M K N k).symm]

/-! ### Section 5.1: Poisson equation (`\label{eqn:poisson}`) -/

/-- Exact spectral solution of the zero-Dirichlet spherical-cap Poisson equation
(`\label{eqn:poisson}`): if $\Delta_W^{(1)} \mathbf{u} = \mathbf{f}$ (`padModeVec`), then
`u := weightedModeExpansion α 1 N uCoef` satisfies $\Delta_S u = f$ everywhere on $\mathbb{S}^2$
(and in $\Omega$) and $u = 0$ on $\partial\Omega$. -/
theorem poisson_spectral_solution {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) {M N Nf : ℕ}
    (hNM : N + 1 ≤ M) (hNfM : Nf ≤ M) (uCoef : ModeVec N) (fCoef : ModeVec Nf)
    (hsys : blockDiagMulVec (opLaplaceW1Block α M N) uCoef = padModeVec hNfM fCoef) :
    let u := weightedModeExpansion α 1 N uCoef
    let f := modeExpansion α 1 Nf fCoef
    (∀ p : S2, ΔS (u ∘ Subtype.val) p = f (p : E3)) ∧
      (∀ p ∈ sphericalCap α, ΔS (u ∘ Subtype.val) p = f (p : E3)) ∧
      (∀ p : S2, (p : E3) 2 = α → u (p : E3) = 0) := by
  refine ⟨fun p ↦ ?_, fun p _ ↦ ?_, fun p hp ↦ ?_⟩
  · rw [opLaplaceW1_action hα0 hα1 hNM uCoef p, hsys, modeExpansion_padModeVec]
  · rw [opLaplaceW1_action hα0 hα1 hNM uCoef p, hsys, modeExpansion_padModeVec]
  · exact weightedModeExpansion_eq_zero_on_boundary α le_rfl N uCoef hp

/-- Quadrature-based spectral solution of the spherical-cap Poisson equation (`\label{eqn:poisson}`)
for polynomial right-hand sides $F$ of total degree $\le N_f$. -/
theorem poisson_quadrature_spectral_solution {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {M₁ M₂ M N Nf : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hdeg₁ : 2 * Nf ≤ 2 * M₁ - 1) (hdeg₂ : 2 * Nf ≤ 2 * M₂ - 1)
    (hNM : N + 1 ≤ M) (hNfM : Nf ≤ M) (F : MvPolynomial (Fin 3) ℝ) (hF : F.totalDegree ≤ Nf)
    (uCoef : ModeVec N)
    (hsys : blockDiagMulVec (opLaplaceW1Block α M N) uCoef =
      padModeVec hNfM (quadModeVec α 1 M₁ M₂ Nf (fun x ↦ MvPolynomial.eval x F))) :
    let u := weightedModeExpansion α 1 N uCoef
    (∀ p : S2, ΔS (u ∘ Subtype.val) p = MvPolynomial.eval (p : E3) F) ∧
      (∀ p ∈ sphericalCap α, ΔS (u ∘ Subtype.val) p = MvPolynomial.eval (p : E3) F) ∧
      (∀ p : S2, (p : E3) 2 = α → u (p : E3) = 0) := by
  have h := poisson_spectral_solution hα0 hα1 hNM hNfM uCoef
    (quadModeVec α 1 M₁ M₂ Nf (fun x ↦ MvPolynomial.eval x F)) hsys
  refine ⟨fun p ↦ ?_, fun p _ ↦ ?_, h.2.2⟩
  · rw [h.1 p, modeExpansion_quadModeVec hα0 hα1 zero_le_one hM₁ hM₂ hdeg₁ hdeg₂ F hF p]
  · rw [h.1 p, modeExpansion_quadModeVec hα0 hα1 zero_le_one hM₁ hM₂ hdeg₁ hdeg₂ F hF p]

/-! ### Section 5.3: Biharmonic equation (`\label{eqn:biharmonic}`) -/

/-- Exact spectral solution of the zero-Dirichlet / zero-Neumann spherical-cap Biharmonic equation
(`\label{eqn:biharmonic}`, Section 5.3): if $\mathcal{B}_W^{(2)} \mathbf{u} = \mathbf{f}$
with $N + 2 \le K \le M$, then `u := weightedModeExpansion α 2 N uCoef` satisfies
$\Delta_S^2 u = f$ everywhere on $\mathbb{S}^2$ and $\Omega$, together with $u = 0$ and
$\nabla_S u = 0$ (hence $\langle \nabla_S u, \bm{\nu} \rangle = 0$ for every tangent vector
$\bm{\nu}$, including the intrinsic outward unit conormal $-\rho(z)^{-1} \nabla_S z$) on
$\partial\Omega = \{z = \alpha\} \cap \mathbb{S}^2$. -/
theorem biharmonic_spectral_solution {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) {M K N Nf : ℕ}
    (hNK : N + 2 ≤ K) (hKM : K ≤ M) (hNfM : Nf ≤ M)
    (uCoef : ModeVec N) (fCoef : ModeVec Nf)
    (hsys : blockDiagMulVec (opBiharmonicBlock α M K N) uCoef = padModeVec hNfM fCoef) :
    let u := weightedModeExpansion α 2 N uCoef
    let f := modeExpansion α 2 Nf fCoef
    (∀ p : S2, ΔS (ΔS (u ∘ Subtype.val)) p = f (p : E3)) ∧
      (∀ p ∈ sphericalCap α, ΔS (ΔS (u ∘ Subtype.val)) p = f (p : E3)) ∧
      (∀ p : S2, (p : E3) 2 = α → u (p : E3) = 0) ∧
      (∀ p : S2, (p : E3) 2 = α → TauCeti.Manifold.mgradient (𝓡 2) (u ∘ Subtype.val) p = 0) ∧
      (∀ p : S2, (p : E3) 2 = α →
        inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) (u ∘ Subtype.val) p)
          ((-(rho ((p : E3) 2))⁻¹) • TauCeti.Manifold.mgradient (𝓡 2)
            (fun q : S2 ↦ (q : E3) 2) p) = 0) := by
  have hpde : ∀ p : S2, ΔS (ΔS (weightedModeExpansion α 2 N uCoef ∘ Subtype.val)) p =
      modeExpansion α 2 Nf fCoef (p : E3) := fun p ↦ by
    rw [opBiharmonic_action hα0 hα1 hNK hKM uCoef p, hsys, modeExpansion_padModeVec]
  have hgrad : ∀ p : S2, (p : E3) 2 = α →
      TauCeti.Manifold.mgradient (𝓡 2) (weightedModeExpansion α 2 N uCoef ∘ Subtype.val) p = 0 :=
    fun p hp ↦ mgradient_weightedModeExpansion_eq_zero_on_boundary α (le_refl 2) N uCoef hp
  refine ⟨hpde, fun p _ ↦ hpde p,
    fun p hp ↦ weightedModeExpansion_eq_zero_on_boundary α (by omega) N uCoef hp,
    hgrad, fun p hp ↦ by rw [hgrad p hp, inner_zero_left]⟩

/-- Quadrature-based spectral solution of the spherical-cap Biharmonic equation
(`\label{eqn:biharmonic}`) for polynomial right-hand sides $F$ of total degree $\le N_f$. -/
theorem biharmonic_quadrature_spectral_solution {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {M₁ M₂ M K N Nf : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hdeg₁ : 2 * Nf ≤ 2 * M₁ - 1) (hdeg₂ : 2 * Nf ≤ 2 * M₂ - 1)
    (hNK : N + 2 ≤ K) (hKM : K ≤ M) (hNfM : Nf ≤ M)
    (F : MvPolynomial (Fin 3) ℝ) (hF : F.totalDegree ≤ Nf) (uCoef : ModeVec N)
    (hsys : blockDiagMulVec (opBiharmonicBlock α M K N) uCoef =
      padModeVec hNfM (quadModeVec α 2 M₁ M₂ Nf (fun x ↦ MvPolynomial.eval x F))) :
    let u := weightedModeExpansion α 2 N uCoef
    (∀ p : S2, ΔS (ΔS (u ∘ Subtype.val)) p = MvPolynomial.eval (p : E3) F) ∧
      (∀ p ∈ sphericalCap α, ΔS (ΔS (u ∘ Subtype.val)) p = MvPolynomial.eval (p : E3) F) ∧
      (∀ p : S2, (p : E3) 2 = α → u (p : E3) = 0) ∧
      (∀ p : S2, (p : E3) 2 = α → TauCeti.Manifold.mgradient (𝓡 2) (u ∘ Subtype.val) p = 0) ∧
      (∀ p : S2, (p : E3) 2 = α →
        inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) (u ∘ Subtype.val) p)
          ((-(rho ((p : E3) 2))⁻¹) • TauCeti.Manifold.mgradient (𝓡 2)
            (fun q : S2 ↦ (q : E3) 2) p) = 0) := by
  have h := biharmonic_spectral_solution hα0 hα1 hNK hKM hNfM uCoef
    (quadModeVec α 2 M₁ M₂ Nf (fun x ↦ MvPolynomial.eval x F)) hsys
  have hF_eq : ∀ p : S2,
      modeExpansion α 2 Nf (quadModeVec α 2 M₁ M₂ Nf (fun x ↦ MvPolynomial.eval x F)) (p : E3) =
        MvPolynomial.eval (p : E3) F := fun p ↦
    modeExpansion_quadModeVec hα0 hα1 (by norm_num) hM₁ hM₂ hdeg₁ hdeg₂ F hF p
  exact ⟨fun p ↦ (h.1 p).trans (hF_eq p), fun p hp ↦ (h.2.1 p hp).trans (hF_eq p),
    h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Papers.arxiv_2012_11493
