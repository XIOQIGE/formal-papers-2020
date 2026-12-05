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

public import Papers.arxiv_2012_11493.SpectralPDE
public import Papers.arxiv_2012_11493.HelmholtzSparsity

import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

/-!
# Variable-Coefficient Helmholtz PDE Solutions, Boundary Lifting, and Non-Vacuity (§4.3, §5.2)

Completes Section 4.3 (degree-grouped quadrature expansion) and Section 5.2 (variable-coefficient
Helmholtz spectral solutions and inhomogeneous Dirichlet boundary lifting) of Snowball & Olver
(`arXiv:2012.11493`) on `sphericalCap α` and `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`:

1. **Degree-grouped quadrature vector (§4.3, §4.4, §4.6)**: `quadDegVec` and
   `sum_quadDegVec_dot_capVecQ` pairing `capQuadCoeff` with `capVecQ` for operator Clenshaw.
2. **Padding-bandwidth bridge and Helmholtz action (§5.2)**:
   `blockDiagMulVec_diagModeBlock_padModeVec` and `opHelmholtz_action`, proving exact agreement of
   `opHelmholtzMulVec` with $\Delta_{\mathbb{S}^2} u + k^2 v u$ on $a = 1$ weighted expansions.
3. **Helmholtz spectral solutions (`\label{eqn:helmholtz}`)**: `helmholtz_spectral_solution`,
   `helmholtz_matrix_spectral_solution` (banded-block-banded `opHelmholtzTruncMat`),
   `helmholtz_mode_spectral_solution` (`opHelmholtzModeMat`), and
   `helmholtz_quadrature_spectral_solution` (for polynomial potentials and right-hand sides).
4. **Boundary lifting (`spherical-caps.tex:1189-1206`)**: `helmholtz_boundary_lifting`,
   `helmholtz_boundary_lifting_sphere`, and `helmholtz_boundary_lifting_spectral`.
5. **Non-vacuity witnesses (§5.1–§5.3)**: `helmholtz_nonvacuity_witness` and
   `spectralPDE_nonvacuity_witness` exhibiting concrete nonzero solutions on both the upper
   hemisphere ($\alpha = 0$) and polar cap ($\alpha = 1/2$).

## Source correspondence

`spherical-caps.tex` (`arXiv:2012.11493`):
* Section 4.3–4.4 (lines 985–1052): `quadDegVec`, `sum_quadDegVec_dot_capVecQ`.
* Section 5.2 (`\label{eqn:helmholtz}`, lines 1167–1206): `opHelmholtz_action`,
  `helmholtz_spectral_solution`, `helmholtz_matrix_spectral_solution`,
  `helmholtz_quadrature_spectral_solution`, `helmholtz_boundary_lifting`.

## Formalization notes

See `README.md#formalization-notes` and `Errata.lean` for Section 4.3's quadrature
coefficient normalization, radial weight, and degree threshold (lines 1018–1021) and Section 5.2's
boundary-lifting Laplacian formula (lines 1207–1210).
-/

public section

open Finset Matrix MeasureTheory Polynomial Set
open scoped Bundle ContDiff Manifold Matrix Polynomial Real

namespace Papers.arxiv_2012_11493

private local instance instFinrankE3FactHelmholtz :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "ΔS" => TauCeti.Manifold.laplaceBeltrami (𝓡 2)

/-! ### Degree-grouped quadrature coefficients (§4.3, §4.4, §4.6) -/

/-- Degree-grouped quadrature coefficient vector $\tilde{\bm{f}}_n \in \mathbb{R}^{2n + 1}$ at
total degree `n`, indexed via `degIdxEquiv n` (§4.3–§4.4). -/
@[expose] noncomputable def quadDegVec (α a : ℝ) (M₁ M₂ : ℕ) (f : E3 → ℝ) (n : ℕ) :
    Fin (2 * n + 1) → ℝ :=
  fun q ↦
    let idx := ((degIdxEquiv n).symm q).1
    capQuadCoeff α a M₁ M₂ n idx.k idx.i f

theorem quadDegVec_def (α a : ℝ) (M₁ M₂ : ℕ) (f : E3 → ℝ) (n : ℕ) (q : Fin (2 * n + 1)) :
    quadDegVec α a M₁ M₂ f n q =
      capQuadCoeff α a M₁ M₂ n ((degIdxEquiv n).symm q).1.k
        ((degIdxEquiv n).symm q).1.i f := rfl

/-- Exact quadrature expansion on $\mathbb{S}^2$ in degree-grouped form for any trivariate
polynomial $P$ of total degree $\le N$ (`capPolyQ_quad_expansion` via `quadDegVec`). -/
theorem sum_quadDegVec_dot_capVecQ {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ M₂ N : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hdeg₁ : 2 * N ≤ 2 * M₁ - 1) (hdeg₂ : 2 * N ≤ 2 * M₂ - 1)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ N) (p : S2) :
    ∑ n ∈ Finset.range (N + 1),
        quadDegVec α a M₁ M₂ (fun x ↦ MvPolynomial.eval x P) n ⬝ᵥ capVecQ α a n p =
      MvPolynomial.eval (p : E3) P := by
  rw [capPolyQ_quad_expansion (α := α) (a := a) hα0 hα1 ha hM₁ hM₂ hdeg₁ hdeg₂ P hP p,
    ← Fin.sum_univ_eq_sum_range (f := fun n ↦
      quadDegVec α a M₁ M₂ (fun x ↦ MvPolynomial.eval x P) n ⬝ᵥ capVecQ α a n p)]
  simp_rw [dotProduct]
  rw [← Fintype.sum_sigma (f := fun s : Σ n : Fin (N + 1), Fin (2 * n.1 + 1) ↦
    quadDegVec α a M₁ M₂ (fun x ↦ MvPolynomial.eval x P) s.1.1 s.2 * capVecQ α a s.1.1 p s.2)]
  symm
  refine Fintype.sum_equiv
    ((capIdxLEEquivSigma N).trans (Equiv.sigmaCongrRight fun n ↦ degIdxEquiv n.1))
    (fun idx : CapIdxLE N ↦
      capQuadCoeff α a M₁ M₂ idx.1.n idx.1.k idx.1.i (fun x ↦ MvPolynomial.eval x P) *
        capFunQ α a idx.1.n idx.1.k idx.1.i (p : E3))
    (fun s : Σ n : Fin (N + 1), Fin (2 * n.1 + 1) ↦
      quadDegVec α a M₁ M₂ (fun x ↦ MvPolynomial.eval x P) s.1.1 s.2 * capVecQ α a s.1.1 p s.2)
    fun ⟨⟨n, k, i, hkn, hi0⟩, _⟩ ↦ ?_
  let c : CapIdxEq n := ⟨⟨n, k, i, hkn, hi0⟩, rfl⟩
  change capQuadCoeff α a M₁ M₂ n k i (fun x ↦ MvPolynomial.eval x P) *
      capFunQ α a n k i (p : E3) =
    quadDegVec α a M₁ M₂ (fun x ↦ MvPolynomial.eval x P) n (degIdxEquiv n c) *
      capVecQ α a n p (degIdxEquiv n c)
  rw [quadDegVec_def, capVecQ_apply, (degIdxEquiv n).symm_apply_apply c]

/-! ### Padding-bandwidth bridge and exact Helmholtz operator action (§5.2) -/

private lemma modeBlockSize_mono' (m : ℕ) {K M : ℕ} (hKM : K ≤ M) :
    modeBlockSize K m ≤ modeBlockSize M m := by
  by_cases hm0 : m = 0 <;> simp [modeBlockSize_def, hm0] <;> omega

private lemma modeEntryDeg_le_iff {m K M : ℕ} (hmK : m ≤ K) (p : Fin (modeBlockSize M m)) :
    modeEntryDeg m p.1 ≤ K ↔ p.1 < modeBlockSize K m := by
  by_cases hm0 : m = 0
  · simp [modeEntryDeg_def, modeBlockSize_def, hm0]
  · simp [modeEntryDeg_def, modeBlockSize_def, hm0]; omega

private lemma padModeVec_of_le_of_deg {K M : ℕ} (hKM : K ≤ M) (f : ModeVec K) {k : ℕ}
    (hk : k ≤ K) {p : Fin (modeBlockSize M k)} (hdeg : modeEntryDeg k p.1 ≤ K) :
    padModeVec hKM f k p = f k ⟨p.1, (modeEntryDeg_le_iff hk p).mp hdeg⟩ :=
  (dite_eq_left hk).trans (dite_eq_left hdeg)

private lemma padModeVec_of_not_deg {K M : ℕ} (hKM : K ≤ M) (f : ModeVec K) {k : ℕ}
    (hk : k ≤ K) {p : Fin (modeBlockSize M k)} (hdeg : ¬ modeEntryDeg k p.1 ≤ K) :
    padModeVec hKM f k p = 0 :=
  (dite_eq_left hk).trans (dite_eq_right hdeg)

private lemma padModeVec_of_gt {K M : ℕ} (hKM : K ≤ M) (f : ModeVec K) {k : ℕ} (hk : ¬ k ≤ K)
    (p : Fin (modeBlockSize M k)) :
    padModeVec hKM f k p = 0 :=
  dite_eq_right hk

private lemma diagModeBlock_apply (c : ℕ → ℕ → ℝ) (M N k : ℕ)
    (p : Fin (modeBlockSize M k)) (q : Fin (modeBlockSize N k)) :
    diagModeBlock c M N k p q =
      if k = 0 then c p.1 q.1 else if p.1 % 2 = q.1 % 2 then c (p.1 / 2) (q.1 / 2) else 0 :=
  rfl

private lemma modeToTruncVec_apply (M : ℕ) (f : ModeVec M) (idx : TruncIdx M) :
    modeToTruncVec M f idx = f (degToModeEquiv M idx).1.1 (degToModeEquiv M idx).2 :=
  rfl

/-- Block-diagonal operators built from `diagModeBlock` with lower radial bandwidth at most `L`
commute cleanly with `padModeVec` when output truncation is enlarged by `L`. -/
theorem blockDiagMulVec_diagModeBlock_padModeVec {c : ℕ → ℕ → ℕ → ℝ} {L : ℕ}
    (hc : ∀ m j l : ℕ, c m j l ≠ 0 → -(L : ℤ) ≤ (l : ℤ) - (j : ℤ))
    {K K' M : ℕ} (hKM : K ≤ M) (hKL : K + L ≤ K') (hK'M : K' ≤ M) (u : ModeVec K) :
    blockDiagMulVec (fun m ↦ diagModeBlock (c m) M M m) (padModeVec hKM u) =
      padModeVec hK'M (blockDiagMulVec (fun m ↦ diagModeBlock (c m) K' K m) u) := by
  ext m p
  by_cases hmK : m ≤ K
  · have hmK' : m ≤ K' := hmK.trans (by omega)
    have hmM : m ≤ M := hmK.trans hKM
    simp only [blockDiagMulVec_def, hmM, ↓reduceIte, Matrix.mulVec, dotProduct]
    by_cases hp : modeEntryDeg m p.1 ≤ K'
    · rw [padModeVec_of_le_of_deg hK'M _ hmK' hp, blockDiagMulVec_def, ite_eq_left hmK,
        Matrix.mulVec, dotProduct]
      rw [← Finset.sum_filter_of_ne
        (p := fun q : Fin (modeBlockSize M m) ↦ q.1 < modeBlockSize K m)
        (fun q _ hq ↦ by
          by_contra hq'
          have hnot : ¬ modeEntryDeg m q.1 ≤ K := mt (modeEntryDeg_le_iff hmK q).mp hq'
          exact hq (by simp [padModeVec_of_not_deg hKM u hmK hnot]))]
      refine Finset.sum_bij (fun q hq ↦ (⟨q.1, (Finset.mem_filter.mp hq).2⟩ :
          Fin (modeBlockSize K m)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun q _ ↦ ⟨⟨q.1, lt_of_lt_of_le q.2 (modeBlockSize_mono' m hKM)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
        (fun q hq ↦ ?_)
      have hqK : q.1 < modeBlockSize K m := (Finset.mem_filter.mp hq).2
      have hdegq : modeEntryDeg m q.1 ≤ K := (modeEntryDeg_le_iff hmK q).mpr hqK
      rw [padModeVec_of_le_of_deg hKM u hmK hdegq, diagModeBlock_apply, diagModeBlock_apply]
    · rw [padModeVec_of_not_deg hK'M _ hmK' hp]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hdegq : modeEntryDeg m q.1 ≤ K
      · have hcz : diagModeBlock (c m) M M m p q = 0 := by
          rw [diagModeBlock_apply]
          by_cases hm0 : m = 0
          · simp only [hm0, ↓reduceIte]
            simp only [modeEntryDeg_def, hm0, ↓reduceIte] at hp hdegq
            by_contra hne
            have := hc 0 p.1 q.1 hne
            omega
          · simp only [hm0, ↓reduceIte]
            split_ifs with hpar
            · simp only [modeEntryDeg_def, hm0, ↓reduceIte] at hp hdegq
              by_contra hne
              have := hc m (p.1 / 2) (q.1 / 2) hne
              omega
            · rfl
        rw [hcz, zero_mul]
      · rw [padModeVec_of_not_deg hKM u hmK hdegq, mul_zero]
  · have hm1 : ∀ q, padModeVec hKM u m q = 0 := fun q ↦ padModeVec_of_gt hKM u hmK q
    simp only [blockDiagMulVec_def]
    split_ifs with hmM
    · rw [Matrix.mulVec, dotProduct]
      refine (Finset.sum_eq_zero fun q _ ↦ by simp [hm1 q]).trans ?_
      symm
      by_cases hmK' : m ≤ K'
      · by_cases hp : modeEntryDeg m p.1 ≤ K'
        · rw [padModeVec_of_le_of_deg hK'M _ hmK' hp, blockDiagMulVec_def, ite_eq_right hmK]; rfl
        · exact padModeVec_of_not_deg hK'M _ hmK' hp
      · exact padModeVec_of_gt hK'M _ hmK' p
    · symm
      by_cases hmK' : m ≤ K'
      · by_cases hp : modeEntryDeg m p.1 ≤ K'
        · rw [padModeVec_of_le_of_deg hK'M _ hmK' hp, blockDiagMulVec_def, ite_eq_right hmK]; rfl
        · exact padModeVec_of_not_deg hK'M _ hmK' hp
      · exact padModeVec_of_gt hK'M _ hmK' p

/-- Exact operator action of the variable-coefficient Helmholtz operator `opHelmholtzMulVec`
($\Delta_W^{(1)} + k^2 T^{(0)\to(1)} V T_W^{(1)\to(0)}$) on $a = 1$ weighted expansions (§5.2). -/
theorem opHelmholtz_action {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {N Nv M : ℕ} (hdeg : N + 1 + Nv ≤ M) (k : ℝ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (uCoef : ModeVec N) (p : S2) :
    ΔS (weightedModeExpansion α 1 N uCoef ∘ Subtype.val) p +
      k ^ 2 * (∑ n ∈ Finset.range (Nv + 1), v n ⬝ᵥ capVecQ α 0 n p) *
        weightedModeExpansion α 1 N uCoef (p : E3) =
      modeExpansion α 1 M
        (opHelmholtzMulVec α k Nv M v (padModeVec (by omega : N ≤ M) uCoef)) (p : E3) := by
  have hN1M : N + 1 ≤ M := by omega
  have hlap :
      modeExpansion α 1 M
          (blockDiagMulVec (opLaplaceW1Block α M M) (padModeVec (by omega : N ≤ M) uCoef))
          (p : E3) =
        ΔS (weightedModeExpansion α 1 N uCoef ∘ Subtype.val) p := by
    have hbw : ∀ m j l : ℕ, laplaceW1Coeff α m j l ≠ 0 → -(1 : ℤ) ≤ (l : ℤ) - (j : ℤ) :=
      fun m j l h ↦ (laplaceW1Coeff_bandwidth hα0 hα1 m j l h).1
    have hcomm := blockDiagMulVec_diagModeBlock_padModeVec hbw (by omega : N ≤ M) le_rfl hN1M uCoef
    change modeExpansion α 1 M
        (blockDiagMulVec (fun m ↦ diagModeBlock (laplaceW1Coeff α m) M M m)
          (padModeVec (by omega : N ≤ M) uCoef)) (p : E3) = _
    rw [hcomm, modeExpansion_padModeVec]
    exact (opLaplaceW1_action hα0 hα1 (M := N + 1) le_rfl uCoef p).symm
  have hvar :
      modeExpansion α 1 M
          (blockDiagMulVec (opConvertBlock α 0 1 M M)
            (opVarCoeffMulVec α 0 Nv M v
              (blockDiagMulVec (opWeightedConvertBlock α 1 1 M M)
                (padModeVec (by omega : N ≤ M) uCoef)))) (p : E3) =
        (∑ n ∈ Finset.range (Nv + 1), v n ⬝ᵥ capVecQ α 0 n p) *
          weightedModeExpansion α 1 N uCoef (p : E3) := by
    have hbw : ∀ m j l : ℕ,
        weightedConvertCoeff α 1 1 m j l ≠ 0 → -(1 : ℤ) ≤ (l : ℤ) - (j : ℤ) :=
      fun m j l h ↦ (weightedConvertCoeff_bandwidth hα0 hα1 (le_refl 1) m j l h).1
    have hcomm := blockDiagMulVec_diagModeBlock_padModeVec hbw (by omega : N ≤ M) le_rfl hN1M uCoef
    have hconv := opConvert_action hα0 hα1 le_rfl 1 (le_refl M)
      (opVarCoeffMulVec α 0 Nv M v
        (blockDiagMulVec (opWeightedConvertBlock α 1 1 M M)
          (padModeVec (by omega : N ≤ M) uCoef))) (p : E3)
    simp only [zero_add, Nat.cast_one] at hconv
    rw [← hconv]
    change modeExpansion α 0 M
        (opVarCoeffMulVec α 0 Nv M v
          (blockDiagMulVec (fun m ↦ diagModeBlock (weightedConvertCoeff α 1 1 m) M M m)
            (padModeVec (by omega : N ≤ M) uCoef))) (p : E3) = _
    have hlow_blk :
        (fun m ↦ diagModeBlock (weightedConvertCoeff α 1 1 m) (N + 1) N m) =
          opWeightedConvertBlock α 1 1 (N + 1) N :=
      funext fun _ ↦ rfl
    rw [hcomm, hlow_blk, opVarCoeffMulVec_action hα0 hα1 le_rfl (by omega : Nv + (N + 1) ≤ M) v
      (blockDiagMulVec (opWeightedConvertBlock α 1 1 (N + 1) N) uCoef) p]
    have hlow := opWeightedConvert_action hα0 hα1 (a := 1) (aTilde := 1) le_rfl
      (le_refl (N + 1)) uCoef (p : E3)
    simp only [Nat.sub_self, weightedModeExpansion_def, pow_zero, one_mul, Nat.cast_zero] at hlow
    rw [← hlow, weightedModeExpansion_def, Nat.cast_one]
  rw [show opHelmholtzMulVec α k Nv M v (padModeVec (by omega : N ≤ M) uCoef) =
      fun m ↦ blockDiagMulVec (opLaplaceW1Block α M M) (padModeVec (by omega : N ≤ M) uCoef) m +
        (k ^ 2) • blockDiagMulVec (opConvertBlock α 0 1 M M)
          (opVarCoeffMulVec α 0 Nv M v
            (blockDiagMulVec (opWeightedConvertBlock α 1 1 M M)
              (padModeVec (by omega : N ≤ M) uCoef))) m from
      funext fun m ↦ opHelmholtzMulVec_def _ _ _ _ _ _ m,
    modeExpansion_add, modeExpansion_smul, hlap, hvar]
  ring

/-! ### Variable-coefficient Helmholtz spectral solutions (`\label{eqn:helmholtz}`, §5.2) -/

/-- Exact spectral solution of the zero-Dirichlet variable-coefficient Helmholtz equation
(`\label{eqn:helmholtz}`): if `opHelmholtzMulVec` applied to `uCoef` matches `fCoef` (`Nf ≤ M`,
$N + 1 + N_v \le M$), then $u = \mathbb{W}_N^{(1)} \mathbf{u}$ satisfies
$\Delta_{\mathbb{S}^2} u + k^2 v u = f$ everywhere on $\mathbb{S}^2$ and in `sphericalCap α`,
and $u = 0$ on $\partial\Omega = \{z = \alpha\}$. -/
theorem helmholtz_spectral_solution {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {M N Nv Nf : ℕ} (hdeg : N + 1 + Nv ≤ M) (hNfM : Nf ≤ M) (k : ℝ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (uCoef : ModeVec N) (fCoef : ModeVec Nf)
    (hsys : opHelmholtzMulVec α k Nv M v (padModeVec (by omega : N ≤ M) uCoef) =
      padModeVec hNfM fCoef) :
    (∀ p : S2,
        ΔS (weightedModeExpansion α 1 N uCoef ∘ Subtype.val) p +
          k ^ 2 * (∑ n ∈ Finset.range (Nv + 1), v n ⬝ᵥ capVecQ α 0 n p) *
            weightedModeExpansion α 1 N uCoef (p : E3) =
          modeExpansion α 1 Nf fCoef (p : E3)) ∧
      (∀ p ∈ sphericalCap α,
        ΔS (weightedModeExpansion α 1 N uCoef ∘ Subtype.val) p +
          k ^ 2 * (∑ n ∈ Finset.range (Nv + 1), v n ⬝ᵥ capVecQ α 0 n p) *
            weightedModeExpansion α 1 N uCoef (p : E3) =
          modeExpansion α 1 Nf fCoef (p : E3)) ∧
      (∀ p : S2, (p : E3) 2 = α → weightedModeExpansion α 1 N uCoef (p : E3) = 0) := by
  refine ⟨fun p ↦ ?_, fun p _ ↦ ?_, fun p hp ↦ ?_⟩
  · rw [opHelmholtz_action hα0 hα1 hdeg k v uCoef p, hsys, modeExpansion_padModeVec]
  · rw [opHelmholtz_action hα0 hα1 hdeg k v uCoef p, hsys, modeExpansion_padModeVec]
  · exact weightedModeExpansion_eq_zero_on_boundary α le_rfl N uCoef hp

/-- Matrix-system formulation of `helmholtz_spectral_solution` using the degree-grouped matrix
`opHelmholtzTruncMat`, simultaneously delivering the PDE solution and its banded-block-banded
sparsity `(Nv + 1, Nv + 1)`, `(3 * Nv, 3 * Nv)` (§5.2, Figure `\label{fig:sparsity}`(c)). -/
theorem helmholtz_matrix_spectral_solution {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {M N Nv Nf : ℕ} (hdeg : N + 1 + Nv ≤ M) (hNfM : Nf ≤ M) (k : ℝ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (uCoef : ModeVec N) (fCoef : ModeVec Nf)
    (hmat : opHelmholtzTruncMat α k Nv M v *ᵥ
        modeToTruncVec M (padModeVec (by omega : N ≤ M) uCoef) =
      modeToTruncVec M (padModeVec hNfM fCoef)) :
    let u := weightedModeExpansion α 1 N uCoef
    let vFun : S2 → ℝ := fun p ↦ ∑ n ∈ Finset.range (Nv + 1), v n ⬝ᵥ capVecQ α 0 n p
    let f := modeExpansion α 1 Nf fCoef
    (∀ p : S2, ΔS (u ∘ Subtype.val) p + k ^ 2 * vFun p * u (p : E3) = f (p : E3)) ∧
      (∀ p ∈ sphericalCap α,
        ΔS (u ∘ Subtype.val) p + k ^ 2 * vFun p * u (p : E3) = f (p : E3)) ∧
      (∀ p : S2, (p : E3) 2 = α → u (p : E3) = 0) ∧
      IsBandedBlockBanded (truncBlock (opHelmholtzTruncMat α k Nv M v))
        (Nv + 1) (Nv + 1) (3 * Nv) (3 * Nv) := by
  have hpde : ∀ p : S2,
      ΔS (weightedModeExpansion α 1 N uCoef ∘ Subtype.val) p +
        k ^ 2 * (∑ n ∈ Finset.range (Nv + 1), v n ⬝ᵥ capVecQ α 0 n p) *
          weightedModeExpansion α 1 N uCoef (p : E3) =
        modeExpansion α 1 Nf fCoef (p : E3) := fun p ↦ by
    rw [opHelmholtz_action hα0 hα1 hdeg k v uCoef p, modeExpansion_eq_modeToTruncVec_dot,
      ← opHelmholtzTruncMat_mulVec_eq, hmat, ← modeExpansion_eq_modeToTruncVec_dot,
      modeExpansion_padModeVec]
  exact ⟨hpde, fun p _ ↦ hpde p,
    fun p hp ↦ weightedModeExpansion_eq_zero_on_boundary α le_rfl N uCoef hp,
    opHelmholtzTruncMat_sparsity hα0 hα1 k Nv M v⟩

/-- Mode-ordered matrix-system formulation of `helmholtz_spectral_solution` using
`opHelmholtzModeMat` (§5.2). -/
theorem helmholtz_mode_spectral_solution {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {M N Nv Nf : ℕ} (hdeg : N + 1 + Nv ≤ M) (hNfM : Nf ≤ M) (k : ℝ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (uCoef : ModeVec N) (fCoef : ModeVec Nf)
    (hmat : opHelmholtzModeMat α k Nv M v *ᵥ
        modeVecToFlat M (padModeVec (by omega : N ≤ M) uCoef) =
      modeVecToFlat M (padModeVec hNfM fCoef)) :
    (∀ p : S2, ΔS (weightedModeExpansion α 1 N uCoef ∘ Subtype.val) p +
        k ^ 2 * (∑ n ∈ Finset.range (Nv + 1), v n ⬝ᵥ capVecQ α 0 n p) *
          weightedModeExpansion α 1 N uCoef (p : E3) = modeExpansion α 1 Nf fCoef (p : E3)) ∧
      (∀ p ∈ sphericalCap α,
        ΔS (weightedModeExpansion α 1 N uCoef ∘ Subtype.val) p +
          k ^ 2 * (∑ n ∈ Finset.range (Nv + 1), v n ⬝ᵥ capVecQ α 0 n p) *
            weightedModeExpansion α 1 N uCoef (p : E3) =
          modeExpansion α 1 Nf fCoef (p : E3)) ∧
      (∀ p : S2, (p : E3) 2 = α → weightedModeExpansion α 1 N uCoef (p : E3) = 0) := by
  have htrunc : opHelmholtzTruncMat α k Nv M v *ᵥ
      modeToTruncVec M (padModeVec (by omega : N ≤ M) uCoef) =
      modeToTruncVec M (padModeVec hNfM fCoef) := by
    ext r
    rw [opHelmholtzTruncMat_mulVec_eq]
    change modeVecToFlat M (opHelmholtzMulVec α k Nv M v (padModeVec (by omega : N ≤ M) uCoef))
        (degToModeEquiv M r) =
      modeVecToFlat M (padModeVec hNfM fCoef) (degToModeEquiv M r)
    rw [← opHelmholtzModeMat_mulVec_eq, hmat]
  have hsol := helmholtz_matrix_spectral_solution hα0 hα1 hdeg hNfM k v uCoef fCoef htrunc
  exact ⟨hsol.1, hsol.2.1, hsol.2.2.1⟩

/-- Quadrature-based spectral solution of the zero-Dirichlet variable-coefficient Helmholtz
equation (`\label{eqn:helmholtz}`) for trivariate polynomial potential $V$ of total degree
$\le N_v$ and polynomial right-hand side $F$ of total degree $\le N_f$. -/
theorem helmholtz_quadrature_spectral_solution {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {Mv₁ Mv₂ Mf₁ Mf₂ M N Nv Nf : ℕ}
    (hMv₁ : 1 ≤ Mv₁) (hMv₂ : 1 ≤ Mv₂) (hdv₁ : 2 * Nv ≤ 2 * Mv₁ - 1) (hdv₂ : 2 * Nv ≤ 2 * Mv₂ - 1)
    (hMf₁ : 1 ≤ Mf₁) (hMf₂ : 1 ≤ Mf₂) (hdf₁ : 2 * Nf ≤ 2 * Mf₁ - 1) (hdf₂ : 2 * Nf ≤ 2 * Mf₂ - 1)
    (hdeg : N + 1 + Nv ≤ M) (hNfM : Nf ≤ M) (k : ℝ)
    (V F : MvPolynomial (Fin 3) ℝ) (hV : V.totalDegree ≤ Nv) (hF : F.totalDegree ≤ Nf)
    (uCoef : ModeVec N)
    (hmat : opHelmholtzTruncMat α k Nv M (quadDegVec α 0 Mv₁ Mv₂ (fun x ↦ MvPolynomial.eval x V)) *ᵥ
        modeToTruncVec M (padModeVec (by omega : N ≤ M) uCoef) =
      modeToTruncVec M (padModeVec hNfM
        (quadModeVec α 1 Mf₁ Mf₂ Nf (fun x ↦ MvPolynomial.eval x F)))) :
    let u := weightedModeExpansion α 1 N uCoef
    (∀ p : S2, ΔS (u ∘ Subtype.val) p +
        k ^ 2 * MvPolynomial.eval (p : E3) V * u (p : E3) = MvPolynomial.eval (p : E3) F) ∧
      (∀ p ∈ sphericalCap α, ΔS (u ∘ Subtype.val) p +
        k ^ 2 * MvPolynomial.eval (p : E3) V * u (p : E3) = MvPolynomial.eval (p : E3) F) ∧
      (∀ p : S2, (p : E3) 2 = α → u (p : E3) = 0) := by
  have h := helmholtz_matrix_spectral_solution hα0 hα1 hdeg hNfM k
    (quadDegVec α 0 Mv₁ Mv₂ (fun x ↦ MvPolynomial.eval x V)) uCoef
    (quadModeVec α 1 Mf₁ Mf₂ Nf (fun x ↦ MvPolynomial.eval x F)) hmat
  have hVeq : ∀ p : S2,
      ∑ n ∈ Finset.range (Nv + 1),
          quadDegVec α 0 Mv₁ Mv₂ (fun x ↦ MvPolynomial.eval x V) n ⬝ᵥ capVecQ α 0 n p =
        MvPolynomial.eval (p : E3) V :=
    fun p ↦ sum_quadDegVec_dot_capVecQ hα0 hα1 le_rfl hMv₁ hMv₂ hdv₁ hdv₂ V hV p
  have hFeq : ∀ p : S2,
      modeExpansion α 1 Nf
          (quadModeVec α 1 Mf₁ Mf₂ Nf (fun x ↦ MvPolynomial.eval x F)) (p : E3) =
        MvPolynomial.eval (p : E3) F :=
    fun p ↦ modeExpansion_quadModeVec hα0 hα1 zero_le_one hMf₁ hMf₂ hdf₁ hdf₂ F hF p
  refine ⟨fun p ↦ ?_, fun p _ ↦ ?_, h.2.2.1⟩
  · have hp := h.1 p; dsimp only at hp; rwa [hVeq p, hFeq p] at hp
  · have hp := h.1 p; dsimp only at hp; rwa [hVeq p, hFeq p] at hp

/-! ### Inhomogeneous Dirichlet boundary lifting (§5.2, lines 1189–1206) -/

private lemma laplaceBeltrami_add_contDiff (uTilde c : E3 → ℝ)
    (huTilde : ContDiff ℝ 2 uTilde) (hc : ContDiff ℝ 2 c) (p : S2) :
    ΔS ((fun x ↦ uTilde x + c x) ∘ Subtype.val) p =
      ΔS (uTilde ∘ Subtype.val) p + ΔS (c ∘ Subtype.val) p := by
  have hu' := huTilde.contMDiff.comp (contMDiff_coe_sphere (n := 2))
  have hc' := hc.contMDiff.comp (contMDiff_coe_sphere (n := 2))
  exact TauCeti.Manifold.laplaceBeltrami_add (𝓡 2) hu' hc' p

/-- Exact inhomogeneous Dirichlet boundary lifting for the Helmholtz equation on `sphericalCap α`
(Section 5.2, `spherical-caps.tex:1189-1206`): for any $C^2$ boundary extension
$c : \mathbb{R}^3 \to \mathbb{R}$ (including $c(x, y)$ depending only on $(x, y)$),
setting $u = \tilde{u} + c$ reduces $\Delta_{\mathbb{S}^2} u + k^2 v u = f$ in $\Omega$,
$u|_{\partial\Omega} = c|_{\partial\Omega}$ equivalently to the zero-Dirichlet problem for
$\tilde{u}$ with right-hand side $g = f - k^2 v c - \Delta_{\mathbb{S}^2} c$. Note that the
genuine spherical Laplacian $\Delta_{\mathbb{S}^2} c$ is used rather than the simplified
azimuthal formula at lines 1207–1210 (see `Errata.lean`). -/
theorem helmholtz_boundary_lifting (α k : ℝ) (v f c uTilde : E3 → ℝ)
    (hc : ContDiff ℝ 2 c) (huTilde : ContDiff ℝ 2 uTilde) :
    let u : E3 → ℝ := fun x ↦ uTilde x + c x
    let g : S2 → ℝ := fun p ↦
      f (p : E3) - k ^ 2 * v (p : E3) * c (p : E3) - ΔS (c ∘ Subtype.val) p
    ((∀ p ∈ sphericalCap α, ΔS (u ∘ Subtype.val) p + k ^ 2 * v (p : E3) * u (p : E3) = f (p : E3)) ∧
      (∀ p : S2, (p : E3) 2 = α → u (p : E3) = c (p : E3))) ↔
    ((∀ p ∈ sphericalCap α, ΔS (uTilde ∘ Subtype.val) p +
        k ^ 2 * v (p : E3) * uTilde (p : E3) = g p) ∧
      (∀ p : S2, (p : E3) 2 = α → uTilde (p : E3) = 0)) := by
  have hpt : ∀ p : S2,
      (ΔS ((fun x ↦ uTilde x + c x) ∘ Subtype.val) p +
          k ^ 2 * v (p : E3) * (uTilde (p : E3) + c (p : E3)) = f (p : E3)) ↔
      (ΔS (uTilde ∘ Subtype.val) p + k ^ 2 * v (p : E3) * uTilde (p : E3) =
        f (p : E3) - k ^ 2 * v (p : E3) * c (p : E3) - ΔS (c ∘ Subtype.val) p) := fun p ↦ by
    rw [laplaceBeltrami_add_contDiff uTilde c huTilde hc p]
    constructor <;> intro h <;> linarith
  have hbd : ∀ p : S2, (uTilde (p : E3) + c (p : E3) = c (p : E3)) ↔ (uTilde (p : E3) = 0) :=
    fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact and_congr
    (forall₂_congr fun p _ ↦ hpt p)
    (forall₂_congr fun p _ ↦ hbd p)

/-- Global $\mathbb{S}^2$ version of `helmholtz_boundary_lifting`. -/
theorem helmholtz_boundary_lifting_sphere (α k : ℝ) (v f c uTilde : E3 → ℝ)
    (hc : ContDiff ℝ 2 c) (huTilde : ContDiff ℝ 2 uTilde) :
    let u : E3 → ℝ := fun x ↦ uTilde x + c x
    let g : S2 → ℝ := fun p ↦
      f (p : E3) - k ^ 2 * v (p : E3) * c (p : E3) - ΔS (c ∘ Subtype.val) p
    ((∀ p : S2, ΔS (u ∘ Subtype.val) p + k ^ 2 * v (p : E3) * u (p : E3) = f (p : E3)) ∧
      (∀ p : S2, (p : E3) 2 = α → u (p : E3) = c (p : E3))) ↔
    ((∀ p : S2, ΔS (uTilde ∘ Subtype.val) p + k ^ 2 * v (p : E3) * uTilde (p : E3) = g p) ∧
      (∀ p : S2, (p : E3) 2 = α → uTilde (p : E3) = 0)) := by
  have hpt : ∀ p : S2,
      (ΔS ((fun x ↦ uTilde x + c x) ∘ Subtype.val) p +
          k ^ 2 * v (p : E3) * (uTilde (p : E3) + c (p : E3)) = f (p : E3)) ↔
      (ΔS (uTilde ∘ Subtype.val) p + k ^ 2 * v (p : E3) * uTilde (p : E3) =
        f (p : E3) - k ^ 2 * v (p : E3) * c (p : E3) - ΔS (c ∘ Subtype.val) p) := fun p ↦ by
    rw [laplaceBeltrami_add_contDiff uTilde c huTilde hc p]
    constructor <;> intro h <;> linarith
  exact and_congr
    (forall_congr' hpt)
    (forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

/-- Spectral boundary-lifting theorem (§5.2): solving the zero-Dirichlet Helmholtz matrix system
with `fCoef` representing $f - k^2 v c - \Delta_{\mathbb{S}^2} c$ yields $u = \tilde{u} + c$
satisfying $\Delta_{\mathbb{S}^2} u + k^2 v u = f$ everywhere on $\mathbb{S}^2$ and $\Omega$,
together with $u = c$ on $z = \alpha$. -/
theorem helmholtz_boundary_lifting_spectral {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {M N Nv Nf : ℕ} (hdeg : N + 1 + Nv ≤ M) (hNfM : Nf ≤ M) (k : ℝ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (uCoef : ModeVec N) (fCoef : ModeVec Nf)
    (c f : E3 → ℝ) (hc : ContDiff ℝ 2 c)
    (hmat : opHelmholtzTruncMat α k Nv M v *ᵥ
        modeToTruncVec M (padModeVec (by omega : N ≤ M) uCoef) =
      modeToTruncVec M (padModeVec hNfM fCoef))
    (hf : ∀ p : S2, modeExpansion α 1 Nf fCoef (p : E3) =
      f (p : E3) -
        k ^ 2 * (∑ n ∈ Finset.range (Nv + 1), v n ⬝ᵥ capVecQ α 0 n p) * c (p : E3) -
        ΔS (c ∘ Subtype.val) p) :
    let uTilde := weightedModeExpansion α 1 N uCoef
    let u : E3 → ℝ := fun x ↦ uTilde x + c x
    let vFun : S2 → ℝ := fun p ↦ ∑ n ∈ Finset.range (Nv + 1), v n ⬝ᵥ capVecQ α 0 n p
    (∀ p : S2, ΔS (u ∘ Subtype.val) p + k ^ 2 * vFun p * u (p : E3) = f (p : E3)) ∧
      (∀ p ∈ sphericalCap α,
        ΔS (u ∘ Subtype.val) p + k ^ 2 * vFun p * u (p : E3) = f (p : E3)) ∧
      (∀ p : S2, (p : E3) 2 = α → u (p : E3) = c (p : E3)) := by
  have hsol := helmholtz_matrix_spectral_solution hα0 hα1 hdeg hNfM k v uCoef fCoef hmat
  have huTilde : ContDiff ℝ 2 (weightedModeExpansion α 1 N uCoef) :=
    contDiff_weightedModeExpansion α 1 N uCoef
  have hpde : ∀ p : S2,
      ΔS ((fun x ↦ weightedModeExpansion α 1 N uCoef x + c x) ∘ Subtype.val) p +
        k ^ 2 * (∑ n ∈ Finset.range (Nv + 1), v n ⬝ᵥ capVecQ α 0 n p) *
          (weightedModeExpansion α 1 N uCoef (p : E3) + c (p : E3)) = f (p : E3) := fun p ↦ by
    have hp := hsol.1 p
    dsimp only at hp
    rw [hf p] at hp
    rw [laplaceBeltrami_add_contDiff _ c huTilde hc p]
    linarith
  exact ⟨hpde, fun p _ ↦ hpde p, fun p hp ↦ by dsimp only; rw [hsol.2.2.1 p hp, zero_add]⟩

/-! ### Non-vacuity witnesses on $\alpha = 0$ and $\alpha = 1/2$ -/

private lemma padModeVec_le_refl_apply {M k : ℕ} (hk : k ≤ M) (f : ModeVec M)
    (q : Fin (modeBlockSize M k)) :
    padModeVec (le_refl M) f k q = f k q :=
  padModeVec_of_le_of_deg (le_refl M) f hk ((modeEntryDeg_le_iff hk q).mpr q.2)

private lemma modeToTruncVec_padModeVec_self (M : ℕ) (f : ModeVec M) :
    modeToTruncVec M (padModeVec (le_refl M) f) = modeToTruncVec M f := by
  ext idx
  rw [modeToTruncVec_apply, modeToTruncVec_apply,
    padModeVec_le_refl_apply (Nat.le_of_lt_succ (degToModeEquiv M idx).1.2)]

private noncomputable def witnessUCoef0 : ModeVec 0 :=
  fun k _ ↦ if k = 0 then 1 else 0

private lemma weightedModeExpansion_witnessUCoef0 (α : ℝ) (a : ℕ) (hα0 : -1 ≤ α) (hα1 : α < 1)
    (x : E3) :
    weightedModeExpansion α a 0 witnessUCoef0 x = (x 2 - α) ^ a * Y0 := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hR0 : polyR α (a : ℝ) 0 0 = 1 := polyR_zero hα0 hα1 ha le_rfl
  have hH0 : circHarmHomog 0 0 = MvPolynomial.C Y0 := rfl
  rw [weightedModeExpansion_def, modeExpansion_def]
  simp only [zero_add, Finset.sum_range_one, witnessUCoef0, ↓reduceIte]
  rw [Finset.sum_eq_single (⟨0, by rw [modeBlockSize_zero]; omega⟩ : Fin (modeBlockSize 0 0))
    (fun q _ hq ↦ by
      have hq0 : q.1 < 0 + 1 := by simpa [modeBlockSize_zero] using q.2
      exact absurd (Fin.ext (by change q.1 = 0; omega)) hq)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte, tsub_zero, mul_zero, Nat.cast_zero, modeEntryDeg_def,
    modeEntryParity_def, capFunQ_def, capPolyQ_def, eval_capPolyOfR, hR0, hH0,
    Polynomial.eval_one, MvPolynomial.eval_C, one_mul]

private lemma laplaceBeltrami_witnessU1 (α : ℝ) (hα0 : -1 ≤ α) (hα1 : α < 1) (p : S2) :
    ΔS (weightedModeExpansion α 1 0 witnessUCoef0 ∘ Subtype.val) p =
      -2 * (p : E3) 2 * Y0 := by
  have hfn : weightedModeExpansion α 1 0 witnessUCoef0 ∘ (Subtype.val : S2 → E3) =
      (fun x : E3 ↦ (X - C α : ℝ[X]).eval (x 2) *
        MvPolynomial.eval ![x 0, x 1] (circHarmHomog 0 0)) ∘ Subtype.val := by
    ext q
    simp [weightedModeExpansion_witnessUCoef0 α 1 hα0 hα1,
      show circHarmHomog 0 0 = MvPolynomial.C Y0 from rfl]
  rw [hfn, laplaceBeltrami_polyZ_mul_circHarmHomog]
  have hsl : sturmLiouvillePoly 0 (X - C α) = -C 2 * X := by
    simp only [sturmLiouvillePoly_def, derivative_sub, derivative_X, derivative_C, sub_zero,
      derivative_one, Nat.cast_zero, Nat.cast_one, zero_add, mul_zero, mul_one, map_zero,
      map_ofNat]
    ring
  rw [hsl, show circHarmHomog 0 0 = MvPolynomial.C Y0 from rfl]
  simp only [eval_mul, eval_neg, eval_C, eval_X, MvPolynomial.eval_C]

private lemma laplaceBeltrami_sq_witnessU2 (α : ℝ) (hα0 : -1 ≤ α) (hα1 : α < 1) (p : S2) :
    ΔS (ΔS (weightedModeExpansion α 2 0 witnessUCoef0 ∘ Subtype.val)) p =
      (36 * (p : E3) 2 ^ 2 - 8 * α * (p : E3) 2 - 12) * Y0 := by
  have h1 : (fun q : S2 ↦ ΔS (weightedModeExpansion α 2 0 witnessUCoef0 ∘ Subtype.val) q) =
      (fun x : E3 ↦ (C 2 - C 6 * X ^ 2 + C (4 * α) * X : ℝ[X]).eval (x 2) *
        MvPolynomial.eval ![x 0, x 1] (circHarmHomog 0 0)) ∘ Subtype.val := by
    ext q
    have hfn : weightedModeExpansion α 2 0 witnessUCoef0 ∘ (Subtype.val : S2 → E3) =
        (fun x : E3 ↦ ((X - C α) ^ 2 : ℝ[X]).eval (x 2) *
          MvPolynomial.eval ![x 0, x 1] (circHarmHomog 0 0)) ∘ Subtype.val := by
      ext r
      simp [weightedModeExpansion_witnessUCoef0 α 2 hα0 hα1,
        show circHarmHomog 0 0 = MvPolynomial.C Y0 from rfl]
    change ΔS (weightedModeExpansion α 2 0 witnessUCoef0 ∘ Subtype.val) q = _
    rw [hfn, laplaceBeltrami_polyZ_mul_circHarmHomog]
    have hd1 : ((X - C α : ℝ[X]) ^ 2).derivative = C 2 * (X - C α) := by
      rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
      simp [map_ofNat]
    have hd2 : ((X - C α : ℝ[X]) ^ 2).derivative.derivative = C 2 := by
      rw [hd1, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_X,
        derivative_C, sub_zero, mul_one]
    have hsl : sturmLiouvillePoly 0 ((X - C α) ^ 2) = C 2 - C 6 * X ^ 2 + C (4 * α) * X := by
      rw [sturmLiouvillePoly_def, hd2, hd1]
      simp only [Nat.cast_zero, Nat.cast_one, zero_add, mul_one, map_zero, map_mul, map_ofNat]
      ring
    rw [hsl]
    simp only [Function.comp_apply, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  change ΔS (fun q : S2 ↦ ΔS (weightedModeExpansion α 2 0 witnessUCoef0 ∘ Subtype.val) q) p = _
  rw [h1, laplaceBeltrami_polyZ_mul_circHarmHomog]
  have hd1 : (C 2 - C 6 * X ^ 2 + C (4 * α) * X : ℝ[X]).derivative =
      -C 12 * X + C (4 * α) := by
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_ofNat,
      derivative_X, mul_one, derivative_pow, Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  have hd2 : (C 2 - C 6 * X ^ 2 + C (4 * α) * X : ℝ[X]).derivative.derivative = -C 12 := by
    rw [hd1, derivative_add, derivative_mul, derivative_neg, derivative_C, neg_zero, zero_mul,
      zero_add, derivative_X, mul_one, derivative_C, add_zero]
  have hsl : sturmLiouvillePoly 0 (C 2 - C 6 * X ^ 2 + C (4 * α) * X) =
      C 36 * X ^ 2 - C (8 * α) * X - C 12 := by
    rw [sturmLiouvillePoly_def, hd2, hd1]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, mul_one, map_zero, map_mul, map_ofNat]
    ring
  rw [hsl, show circHarmHomog 0 0 = MvPolynomial.C Y0 from rfl]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, MvPolynomial.eval_C]

private noncomputable def witnessCapPoint (z : ℝ) (hz0 : -1 ≤ z) (hz1 : z ≤ 1) : S2 :=
  ⟨capParamZ z 0, by rw [mem_sphere_zero_iff_norm, norm_capParamZ hz0 hz1]⟩

/-- Joint non-vacuity witness for the Helmholtz spectral solution, quadrature, and boundary-lifting
theorems (`helmholtz_matrix_spectral_solution`, `helmholtz_quadrature_spectral_solution`,
`helmholtz_boundary_lifting_spectral`) on both the upper hemisphere ($\alpha = 0$) and polar cap
($\alpha = 1/2$), with nonzero $k = 1$, non-radial polynomial potential $V(x, y, z) = x + z$,
nonempty boundary circle, nonzero solution $u$, and nonzero PDE right-hand side. -/
theorem helmholtz_nonvacuity_witness :
    ∀ (α : ℝ) (hα : α = 0 ∨ α = 1 / 2),
      let z : ℝ := (α + 1) / 2
      let pInt : S2 := ⟨capParamZ z 0, by
        rw [mem_sphere_zero_iff_norm]
        exact norm_capParamZ (z := (α + 1) / 2) (by rcases hα with h | h <;> linarith)
          (by rcases hα with h | h <;> linarith) 0⟩
      let pBdy : S2 := ⟨capParamZ α 0, by
        rw [mem_sphere_zero_iff_norm]
        exact norm_capParamZ (z := α) (by rcases hα with h | h <;> linarith)
          (by rcases hα with h | h <;> linarith) 0⟩
      let uCoef0 : ModeVec 0 := fun k _ ↦ if k = 0 then 1 else 0
      let V : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 + MvPolynomial.X 2
      let v := quadDegVec α 0 2 2 (fun x ↦ MvPolynomial.eval x V)
      let fCoef := opHelmholtzMulVec α 1 1 2 v (padModeVec (by omega : 0 ≤ 2) uCoef0)
      let u := weightedModeExpansion α 1 0 uCoef0
      let f := modeExpansion α 1 2 fCoef
      pInt ∈ sphericalCap α ∧
      (pBdy : E3) 2 = α ∧
      u (pInt : E3) ≠ 0 ∧
      f (pInt : E3) ≠ 0 ∧
      opHelmholtzTruncMat α 1 1 2 v *ᵥ
          modeToTruncVec 2 (padModeVec (by omega : 0 ≤ 2) uCoef0) =
        modeToTruncVec 2 (padModeVec (le_refl 2) fCoef) ∧
      (∀ p : S2, ΔS (u ∘ Subtype.val) p +
          (1 : ℝ) ^ 2 * MvPolynomial.eval (p : E3) V * u (p : E3) = f (p : E3)) ∧
      (∀ p : S2, (p : E3) 2 = α → u (p : E3) = 0) := by
  intro α hα
  have hα0 : -1 ≤ α := by rcases hα with rfl | rfl <;> norm_num
  have hα1 : α < 1 := by rcases hα with rfl | rfl <;> norm_num
  set z : ℝ := (α + 1) / 2
  have hz0 : -1 ≤ z := by rcases hα with rfl | rfl <;> norm_num
  have hz1 : z ≤ 1 := by rcases hα with rfl | rfl <;> norm_num
  let pInt : S2 := witnessCapPoint z hz0 hz1
  let pBdy : S2 := witnessCapPoint α hα0 hα1.le
  let V : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 + MvPolynomial.X 2
  let v := quadDegVec α 0 2 2 (fun x ↦ MvPolynomial.eval x V)
  let fCoef := opHelmholtzMulVec α 1 1 2 v (padModeVec (by omega : 0 ≤ 2) witnessUCoef0)
  have hmat :
      opHelmholtzTruncMat α 1 1 2 v *ᵥ
          modeToTruncVec 2 (padModeVec (by omega : 0 ≤ 2) witnessUCoef0) =
        modeToTruncVec 2 (padModeVec (le_refl 2) fCoef) := by
    rw [opHelmholtzTruncMat_mulVec_eq, modeToTruncVec_padModeVec_self]
  have hVdeg : V.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
  have hsol := helmholtz_matrix_spectral_solution hα0 hα1 (M := 2) (N := 0) (Nv := 1) (Nf := 2)
    (by omega) le_rfl 1 v witnessUCoef0 fCoef hmat
  have hVeq : ∀ p : S2,
      ∑ n ∈ Finset.range 2, v n ⬝ᵥ capVecQ α 0 n p = MvPolynomial.eval (p : E3) V := fun p ↦
    sum_quadDegVec_dot_capVecQ hα0 hα1 le_rfl (M₁ := 2) (M₂ := 2) (N := 1) (by omega) (by omega)
      (by omega) (by omega) V hVdeg p
  have hpde : ∀ p : S2,
      ΔS (weightedModeExpansion α 1 0 witnessUCoef0 ∘ Subtype.val) p +
        (1 : ℝ) ^ 2 * MvPolynomial.eval (p : E3) V *
          weightedModeExpansion α 1 0 witnessUCoef0 (p : E3) =
        modeExpansion α 1 2 fCoef (p : E3) := fun p ↦ by
    have hp := hsol.1 p
    dsimp only at hp
    rwa [hVeq p] at hp
  have hpInt_mem : pInt ∈ sphericalCap α := by
    simp only [pInt, witnessCapPoint, mem_sphericalCap_iff, capParamZ_two, z]
    rcases hα with rfl | rfl <;> constructor <;> norm_num
  have hu_nz : weightedModeExpansion α 1 0 witnessUCoef0 (pInt : E3) ≠ 0 := by
    rw [weightedModeExpansion_witnessUCoef0 α 1 hα0 hα1]
    have hY0 : Y0 ≠ 0 := Y0_pos.ne'
    have hzp : (pInt : E3) 2 - α ≠ 0 := by
      simp only [pInt, witnessCapPoint, capParamZ_two, z]
      rcases hα with rfl | rfl <;> norm_num
    exact mul_ne_zero (by simpa using hzp) hY0
  have hf_nz : modeExpansion α 1 2 fCoef (pInt : E3) ≠ 0 := by
    rw [← hpde pInt, laplaceBeltrami_witnessU1 α hα0 hα1 pInt,
      weightedModeExpansion_witnessUCoef0 α 1 hα0 hα1]
    have hpz : (pInt : E3) 2 = z := rfl
    have hpx : (pInt : E3) 0 = rho z := by
      simp [pInt, witnessCapPoint, capParamZ_zero]
    have hVeval : MvPolynomial.eval (pInt : E3) V = rho z + z := by
      simp [V, hpx, hpz]
    have hY0 : 0 < Y0 := Y0_pos
    rw [hVeval, hpz, pow_one, one_pow, one_mul]
    have hfac : -2 * z * Y0 + (rho z + z) * ((z - α) * Y0) =
        (-2 * z + (rho z + z) * (z - α)) * Y0 := by ring
    rw [hfac]
    refine mul_ne_zero ?_ hY0.ne'
    have hrho_pos : 0 ≤ rho z := by rw [rho_def]; exact Real.sqrt_nonneg _
    have hrho_sq : rho z ^ 2 = 1 - z ^ 2 := rho_sq hz0 hz1
    rcases hα with rfl | rfl
    · have hzval : z = 1 / 2 := by dsimp [z]; norm_num
      rw [hzval] at hrho_sq ⊢
      nlinarith
    · have hzval : z = 3 / 4 := by dsimp [z]; norm_num
      rw [hzval] at hrho_sq ⊢
      nlinarith
  exact ⟨hpInt_mem, capParamZ_two α 0, hu_nz, hf_nz, hmat, hpde, hsol.2.2.1⟩

/-- Joint non-vacuity witness for the Poisson (`poisson_spectral_solution`) and Biharmonic
(`biharmonic_spectral_solution`) spectral solutions on both the upper hemisphere ($\alpha = 0$) and
polar cap ($\alpha = 1/2$), with nonzero solutions and nonzero PDE right-hand sides. -/
theorem spectralPDE_nonvacuity_witness :
    ∀ (α : ℝ) (hα : α = 0 ∨ α = 1 / 2),
      let z : ℝ := (α + 1) / 2
      let pInt : S2 := ⟨capParamZ z 0, by
        rw [mem_sphere_zero_iff_norm]
        exact norm_capParamZ (z := (α + 1) / 2) (by rcases hα with h | h <;> linarith)
          (by rcases hα with h | h <;> linarith) 0⟩
      let uCoef0 : ModeVec 0 := fun k _ ↦ if k = 0 then 1 else 0
      let u1 := weightedModeExpansion α 1 0 uCoef0
      let u2 := weightedModeExpansion α 2 0 uCoef0
      let fP := blockDiagMulVec (opLaplaceW1Block α 1 0) uCoef0
      let fB := blockDiagMulVec (opBiharmonicBlock α 2 2 0) uCoef0
      pInt ∈ sphericalCap α ∧
      u1 (pInt : E3) ≠ 0 ∧
      modeExpansion α 1 1 fP (pInt : E3) ≠ 0 ∧
      fP = padModeVec (le_refl 1) fP ∧
      (∀ p : S2, ΔS (u1 ∘ Subtype.val) p = modeExpansion α 1 1 fP (p : E3)) ∧
      (∀ p : S2, (p : E3) 2 = α → u1 (p : E3) = 0) ∧
      u2 (pInt : E3) ≠ 0 ∧
      modeExpansion α 2 2 fB (pInt : E3) ≠ 0 ∧
      fB = padModeVec (le_refl 2) fB ∧
      (∀ p : S2, ΔS (ΔS (u2 ∘ Subtype.val)) p = modeExpansion α 2 2 fB (p : E3)) ∧
      (∀ p : S2, (p : E3) 2 = α →
        TauCeti.Manifold.mgradient (𝓡 2) (u2 ∘ Subtype.val) p = 0) := by
  intro α hα
  have hα0 : -1 ≤ α := by rcases hα with rfl | rfl <;> norm_num
  have hα1 : α < 1 := by rcases hα with rfl | rfl <;> norm_num
  set z : ℝ := (α + 1) / 2
  have hz0 : -1 ≤ z := by rcases hα with rfl | rfl <;> norm_num
  have hz1 : z ≤ 1 := by rcases hα with rfl | rfl <;> norm_num
  let pInt : S2 := witnessCapPoint z hz0 hz1
  let fP := blockDiagMulVec (opLaplaceW1Block α 1 0) witnessUCoef0
  let fB := blockDiagMulVec (opBiharmonicBlock α 2 2 0) witnessUCoef0
  have hfP_pad : fP = padModeVec (le_refl 1) fP := by
    ext k q
    by_cases hk : k ≤ 1
    · exact (padModeVec_le_refl_apply hk fP q).symm
    · rw [padModeVec_of_gt (le_refl 1) fP hk q]
      simp [fP, blockDiagMulVec_def, show k ≠ 0 by omega]
  have hfB_pad : fB = padModeVec (le_refl 2) fB := by
    ext k q
    by_cases hk : k ≤ 2
    · exact (padModeVec_le_refl_apply hk fB q).symm
    · rw [padModeVec_of_gt (le_refl 2) fB hk q]
      simp [fB, blockDiagMulVec_def, show k ≠ 0 by omega]
  have hP := poisson_spectral_solution hα0 hα1 (M := 1) (N := 0) (Nf := 1)
    le_rfl le_rfl witnessUCoef0 fP hfP_pad
  have hB := biharmonic_spectral_solution hα0 hα1 (M := 2) (K := 2) (N := 0) (Nf := 2)
    (by omega) le_rfl le_rfl witnessUCoef0 fB hfB_pad
  have hY0 : Y0 ≠ 0 := Y0_pos.ne'
  have hpInt_mem : pInt ∈ sphericalCap α := by
    simp only [pInt, witnessCapPoint, mem_sphericalCap_iff, capParamZ_two, z]
    rcases hα with rfl | rfl <;> constructor <;> norm_num
  have hzp : (pInt : E3) 2 - α ≠ 0 := by
    simp only [pInt, witnessCapPoint, capParamZ_two, z]
    rcases hα with rfl | rfl <;> norm_num
  have hu1_nz : weightedModeExpansion α 1 0 witnessUCoef0 (pInt : E3) ≠ 0 := by
    rw [weightedModeExpansion_witnessUCoef0 α 1 hα0 hα1]
    exact mul_ne_zero (by simpa using hzp) hY0
  have hfP_nz : modeExpansion α 1 1 fP (pInt : E3) ≠ 0 := by
    rw [← hP.1 pInt, laplaceBeltrami_witnessU1 α hα0 hα1 pInt]
    have hcoeff : -2 * (pInt : E3) 2 ≠ 0 := by
      simp only [pInt, witnessCapPoint, capParamZ_two, z]
      rcases hα with rfl | rfl <;> norm_num
    exact mul_ne_zero hcoeff hY0
  have hu2_nz : weightedModeExpansion α 2 0 witnessUCoef0 (pInt : E3) ≠ 0 := by
    rw [weightedModeExpansion_witnessUCoef0 α 2 hα0 hα1]
    exact mul_ne_zero (pow_ne_zero 2 hzp) hY0
  have hfB_nz : modeExpansion α 2 2 fB (pInt : E3) ≠ 0 := by
    rw [← hB.1 pInt, laplaceBeltrami_sq_witnessU2 α hα0 hα1 pInt]
    have hcoeff : 36 * (pInt : E3) 2 ^ 2 - 8 * α * (pInt : E3) 2 - 12 ≠ 0 := by
      simp only [pInt, witnessCapPoint, capParamZ_two, z]
      rcases hα with rfl | rfl <;> norm_num
    exact mul_ne_zero hcoeff hY0
  exact ⟨hpInt_mem, hu1_nz, hfP_nz, hfP_pad, hP.1, hP.2.2,
    hu2_nz, hfB_nz, hfB_pad, hB.1, hB.2.2.2.1⟩

end Papers.arxiv_2012_11493
