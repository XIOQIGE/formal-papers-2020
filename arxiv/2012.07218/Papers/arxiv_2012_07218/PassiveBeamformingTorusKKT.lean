module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunlong Cai, Ming-Min Zhao, Kaidi Xu, Rui
   Zhang, "Intelligent Reflecting Surface Aided Full-Duplex Communication: Passive Beamforming
   and Deployment Design", arXiv:2012.07218 (v1), https://arxiv.org/abs/2012.07218, DOI:
   https://doi.org/10.1109/TWC.2021.3095939. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07218.PassiveBeamformingConvergence
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Compact-Torus Subsequential Convergence and Cluster-Point KKT Theorem

Formalizes the compact-torus subsequential convergence and cluster-point KKT stationarity analysis
of Algorithm 1 (`\label{tab:table1}`, Section IV-B `manuscript.tex:641`) of Cai, Zhao, Xu, and
Zhang (`arXiv:2012.07218v1`) under standard Lean axioms:

1. **Compactness of the unit-modulus IRS torus**: `unitModulusTorus_isCompact` proves compactness of
   `{(θU, θD) ∈ ℂ^{N₁} × ℂ^{N₂} | IsUnitModulus θU ∧ IsUnitModulus θD}`.
2. **Subsequential cluster-point existence**: `bcdIterate_exists_torus_subseq` extracts a convergent
   subsequence `(phaseVec (bcdIterate P C (sub k) state).2.1, phaseVec (bcdIterate P C (sub k)
   state).2.2) → (θUStar, θDStar)` on the unit-modulus torus from any valid initialization
   (`numerAmp1 ≠ 0`), proving `numerAmp1 C θUStar θDStar ≠ 0` and `0 < denomPow1 P C θUStar θDStar`.
3. **Cluster-point fixed-point and KKT theorem**: `bcdIterate_subseq_torus_kkt` proves that at any
   cluster point `(phaseVec φUStar, phaseVec φDStar)` where the coordinate coefficients
   `coeffBarBU` and `coeffBarBD` are nonzero (eliminating the non-uniqueness ambiguity when
   $\bar{b}_{\psi_{U,n}} = 0$ or $\bar{b}_{\psi_{D,n}} = 0$ noted in
   `README.md#formalization-notes`),
   `(vStar, phaseVec φUStar, phaseVec φDStar)` is a fixed point of the lifted torus updates and
   satisfies all first-order KKT stationarity equations of Eqs. (28), (27), and (26).

## Main declarations

- `Papers.arxiv_2012_07218.unitModulusTorus_isCompact`.
- `Papers.arxiv_2012_07218.bcdIterate_exists_torus_subseq`.
- `Papers.arxiv_2012_07218.bcdIterate_subseq_torus_kkt`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2012.07218v1`):
- Section IV-B (`manuscript.tex:641`),
  `\label{problemtheta1}`: subsequential torus convergence and KKT stationarity of Algorithm 1.

## Formalization Notes

At `manuscript.tex:641`, the paper asserts that every BCD subproblem is "globally and uniquely
solved" in the sense of Bertsekas Proposition 2.7.1. Over `ℝ` this fails by $2\pi$-periodicity of
`phaseVec`, and even modulo $2\pi$ on the unit-modulus torus it fails whenever any coordinate
coefficient `coeffBarBU` or `coeffBarBD` vanishes; `bcdIterate_subseq_torus_kkt` supplies the
exact non-vanishing hypothesis (`coeffBarBU ≠ 0`, `coeffBarBD ≠ 0`). See
`README.md#formalization-notes` and `Papers/arxiv_2012_07218/ErrataCounterexamples.lean`.
-/

public section

open Filter Matrix Real Set Topology
open scoped ComplexOrder

namespace Papers.arxiv_2012_07218

/-! ### Continuity and Torus Algebraic Helpers -/

private theorem continuous_finset_sum_complex {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hfn : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_numerAmp1 {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂) :
    Continuous (fun p : (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ numerAmp1 C p.1 p.2) := by
  have hfn : (fun p : (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ numerAmp1 C p.1 p.2) =
      fun p ↦ (C.hDA + ∑ i : Fin N₂, star (C.gDA i) * p.2 i) *
        (C.hAU + ∑ i : Fin N₁, star (C.fAU i) * p.1 i) := by
    ext p; rw [numerAmp1_def]; rfl
  rw [hfn]
  exact (continuous_const.add (continuous_finset_sum_complex _ _ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp continuous_snd))).mul
    (continuous_const.add (continuous_finset_sum_complex _ _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp continuous_fst)))

private theorem continuous_lambdaU {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂) :
    Continuous (fun p : (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ C.lambdaU p.1) := by
  have hfn : (fun p : (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ C.lambdaU p.1) =
      fun p ↦ ‖C.hAU + ∑ i : Fin N₁, star (C.fAU i) * p.1 i‖ ^ 2 := by
    ext p; rw [Case1Channels.lambdaU_def]; rfl
  rw [hfn]
  exact ((continuous_const.add (continuous_finset_sum_complex _ _ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp continuous_fst))).norm).pow 2

private theorem continuous_lambdaD {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂) :
    Continuous (fun p : (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ C.lambdaD p.2) := by
  have hfn : (fun p : (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ C.lambdaD p.2) =
      fun p ↦ ‖C.hDA + ∑ i : Fin N₂, star (C.gDA i) * p.2 i‖ ^ 2 := by
    ext p; rw [Case1Channels.lambdaD_def]; rfl
  rw [hfn]
  exact ((continuous_const.add (continuous_finset_sum_complex _ _ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp continuous_snd))).norm).pow 2

private theorem continuous_denomPow1 {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) :
    Continuous (fun p : (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ denomPow1 P C p.1 p.2) := by
  have hlamDU : Continuous (fun p : (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ C.lambdaDU p.1 p.2) := by
    have hfn : (fun p : (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ C.lambdaDU p.1 p.2) =
        fun p ↦ ‖C.g + ∑ i : Fin N₁, star (C.fDU i) * p.1 i +
          ∑ j : Fin N₂, star (C.gDU j) * p.2 j‖ ^ 2 := by
      ext p; rw [Case1Channels.lambdaDU_def]; rfl
    rw [hfn]
    exact (((continuous_const.add (continuous_finset_sum_complex _ _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp continuous_fst))).add
      (continuous_finset_sum_complex _ _ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp continuous_snd))).norm).pow 2
  have hfn : (fun p : (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ denomPow1 P C p.1 p.2) =
      fun p ↦ γBar1 P * C.lambdaDU p.1 p.2 + γBar2 P * C.lambdaU p.1 +
        γBar3 P * C.lambdaD p.2 := by
    ext p; rw [denomPow1_def]
  rw [hfn]
  exact ((continuous_const.mul hlamDU).add (continuous_const.mul (continuous_lambdaU C))).add
    (continuous_const.mul (continuous_lambdaD C))

private theorem continuous_quadTransformTheta {N₁ N₂ : ℕ} (P : SystemParams)
    (C : Case1Channels N₁ N₂) :
    Continuous (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦
      ‖q.1‖ ^ 2 * denomPow1 P C q.2.1 q.2.2 -
        2 * (star q.1 * numerAmp1 C q.2.1 q.2.2).re) := by
  have h1 : Continuous (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ ‖q.1‖ ^ 2) :=
    (continuous_fst.norm).pow 2
  have h2 : Continuous (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦
      denomPow1 P C q.2.1 q.2.2) := (continuous_denomPow1 P C).comp continuous_snd
  have h3 : Continuous (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦
      (star q.1 * numerAmp1 C q.2.1 q.2.2).re) :=
    Complex.continuous_re.comp ((continuous_star.comp continuous_fst).mul
      ((continuous_numerAmp1 C).comp continuous_snd))
  exact (h1.mul h2).sub (continuous_const.mul h3)

private theorem continuous_coeffBarBU {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (n : Fin N₁) :
    Continuous (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦
      coeffBarBU P C q.1 q.2.1 q.2.2 n) := by
  have hmat : ∀ m : Fin N₁, Continuous (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦
      matrixAU P C q.1 n m) := fun m ↦ by
    have hfn : (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ matrixAU P C q.1 n m) =
        fun q ↦ (((‖q.1‖ ^ 2 : ℝ) : ℂ) *
          ((γBar1 P : ℂ) * (C.fDU n * star (C.fDU m)) +
            (γBar2 P : ℂ) * (C.fAU n * star (C.fAU m)))) := by ext q; rw [matrixAU_apply]
    rw [hfn]
    exact (Complex.continuous_ofReal.comp ((continuous_fst.norm).pow 2)).mul continuous_const
  have hvec : Continuous (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦
      vecBU P C q.1 q.2.2 n) := by
    have hfn : (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ vecBU P C q.1 q.2.2 n) =
        fun q ↦ q.1 * (star C.hDA + ∑ i : Fin N₂, star (q.2.2 i) * C.gDA i) * C.fAU n -
          ((‖q.1‖ ^ 2 : ℝ) : ℂ) *
            ((γBar1 P : ℂ) * C.fDU n * (C.g + ∑ i : Fin N₂, star (C.gDU i) * q.2.2 i) +
              (γBar2 P : ℂ) * C.fAU n * C.hAU) := by ext q; rw [vecBU_apply]; rfl
    rw [hfn]
    refine ((continuous_fst.mul (continuous_const.add (continuous_finset_sum_complex _ _ fun i _ ↦
      (continuous_star.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))).mul
        continuous_const))).mul continuous_const).sub ?_
    exact (Complex.continuous_ofReal.comp ((continuous_fst.norm).pow 2)).mul
      (((continuous_const.mul (continuous_const.add (continuous_finset_sum_complex _ _ fun i _ ↦
        continuous_const.mul ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))).add
        continuous_const))
  have hfn : (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ coeffBarBU P C q.1 q.2.1 q.2.2 n) =
      fun q ↦ matrixAU P C q.1 n n * q.2.1 n -
        (∑ m : Fin N₁, matrixAU P C q.1 n m * q.2.1 m) + vecBU P C q.1 q.2.2 n := by
    ext q; rw [coeffBarBU_def]
  rw [hfn]
  refine (((hmat n).mul ((continuous_apply n).comp (continuous_fst.comp continuous_snd))).sub
    (continuous_finset_sum_complex _ _ fun m _ ↦ (hmat m).mul
      ((continuous_apply m).comp (continuous_fst.comp continuous_snd)))).add hvec

private theorem continuous_coeffBarBD {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (n : Fin N₂) :
    Continuous (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦
      coeffBarBD P C q.1 q.2.1 q.2.2 n) := by
  have hmat : ∀ m : Fin N₂, Continuous (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦
      matrixAD P C q.1 n m) := fun m ↦ by
    have hfn : (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ matrixAD P C q.1 n m) =
        fun q ↦ (((‖q.1‖ ^ 2 : ℝ) : ℂ) *
          ((γBar1 P : ℂ) * (C.gDU n * star (C.gDU m)) +
            (γBar3 P : ℂ) * (C.gDA n * star (C.gDA m)))) := by ext q; rw [matrixAD_apply]
    rw [hfn]
    exact (Complex.continuous_ofReal.comp ((continuous_fst.norm).pow 2)).mul continuous_const
  have hvec : Continuous (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦
      vecBD P C q.1 q.2.1 n) := by
    have hfn : (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ vecBD P C q.1 q.2.1 n) =
        fun q ↦ q.1 * (star C.hAU + ∑ i : Fin N₁, star (q.2.1 i) * C.fAU i) * C.gDA n -
          ((‖q.1‖ ^ 2 : ℝ) : ℂ) *
            ((γBar1 P : ℂ) * C.gDU n * (C.g + ∑ i : Fin N₁, star (C.fDU i) * q.2.1 i) +
              (γBar3 P : ℂ) * C.gDA n * C.hDA) := by ext q; rw [vecBD_apply]; rfl
    rw [hfn]
    refine ((continuous_fst.mul (continuous_const.add (continuous_finset_sum_complex _ _ fun i _ ↦
      (continuous_star.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).mul
        continuous_const))).mul continuous_const).sub ?_
    exact (Complex.continuous_ofReal.comp ((continuous_fst.norm).pow 2)).mul
      (((continuous_const.mul (continuous_const.add (continuous_finset_sum_complex _ _ fun i _ ↦
        continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd))))).add
        continuous_const))
  have hfn : (fun q : ℂ × (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ coeffBarBD P C q.1 q.2.1 q.2.2 n) =
      fun q ↦ matrixAD P C q.1 n n * q.2.2 n -
        (∑ m : Fin N₂, matrixAD P C q.1 n m * q.2.2 m) + vecBD P C q.1 q.2.1 n := by
    ext q; rw [coeffBarBD_def]
  rw [hfn]
  refine (((hmat n).mul ((continuous_apply n).comp (continuous_snd.comp continuous_snd))).sub
    (continuous_finset_sum_complex _ _ fun m _ ↦ (hmat m).mul
      ((continuous_apply m).comp (continuous_snd.comp continuous_snd)))).add hvec

private theorem unitPhase_eq_of_re_star_mul_eq_norm {b w : ℂ} (hb : b ≠ 0) (hw : ‖w‖ = 1)
    (hre : (star b * w).re = ‖b‖) :
    w = b / (‖b‖ : ℂ) := by
  have hdiff : ‖w - b / (‖b‖ : ℂ)‖ ^ 2 = 0 := by
    have h1 : ‖w - b / (‖b‖ : ℂ)‖ ^ 2 =
        ‖w‖ ^ 2 + ‖b / (‖b‖ : ℂ)‖ ^ 2 - 2 * (star (b / (‖b‖ : ℂ)) * w).re := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hnb : ‖b / (‖b‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hb)]
    have hstar : star (b / (‖b‖ : ℂ)) = star b / (‖b‖ : ℂ) := by simp
    have hre' : (star (b / (‖b‖ : ℂ)) * w).re = 1 := by
      rw [hstar, div_mul_eq_mul_div, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, hre]
      have hbnz : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
      simp [hbnz]
    rw [h1, hw, hnb, hre']
    ring
  have hnorm0 : ‖w - b / (‖b‖ : ℂ)‖ = 0 := by nlinarith [norm_nonneg (w - b / (‖b‖ : ℂ))]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private theorem numerAmp1_cluster_ne_zero {N₁ N₂ : ℕ} {P : SystemParams}
    {C : Case1Channels N₁ N₂} {state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)} {sub : ℕ → ℕ}
    {θUStar : Fin N₁ → ℂ} {θDStar : Fin N₂ → ℂ}
    (hnum : numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2) ≠ 0)
    (hsub_mono : StrictMono sub)
    (hlim : Tendsto (fun k ↦ (phaseVec (bcdIterate P C (sub k) state).2.1,
      phaseVec (bcdIterate P C (sub k) state).2.2)) atTop (𝓝 (θUStar, θDStar))) :
    numerAmp1 C θUStar θDStar ≠ 0 := by
  intro hzero
  rcases bcdIterate_L1_tendsto hnum with ⟨LStar, _, hL_conv, _, _⟩
  let x : ℕ → (Fin N₁ → ℂ) × (Fin N₂ → ℂ) := fun k ↦
    (phaseVec (bcdIterate P C (sub k) state).2.1, phaseVec (bcdIterate P C (sub k) state).2.2)
  have hL0 : 0 < L1 P C (phaseVec state.2.1) (phaseVec state.2.2) := by
    rcases (numerAmp1_ne_zero_iff C _ _).mp hnum with ⟨hU, hD⟩
    rw [L1_eq_denomPow1_div hU hD, norm_numerAmp1_sq]
    exact div_pos (denomPow1_pos_of_numerAmp1_ne_zero P C hnum) (mul_pos hD hU)
  have hnum_sub : Tendsto (fun k ↦ ‖numerAmp1 C (x k).1 (x k).2‖ ^ 2) atTop (𝓝 0) := by
    simpa [hzero] using (((continuous_numerAmp1 C).tendsto (θUStar, θDStar)).comp hlim).norm.pow 2
  have hden_sub : Tendsto (fun k ↦ denomPow1 P C (x k).1 (x k).2)
      atTop (𝓝 (denomPow1 P C θUStar θDStar)) :=
    ((continuous_denomPow1 P C).tendsto (θUStar, θDStar)).comp hlim
  have hL_sub : Tendsto (fun k ↦ L1 P C (x k).1 (x k).2) atTop (𝓝 LStar) :=
    hL_conv.comp hsub_mono.tendsto_atTop
  have hprod : Tendsto (fun k ↦ L1 P C (x k).1 (x k).2 * ‖numerAmp1 C (x k).1 (x k).2‖ ^ 2)
      atTop (𝓝 0) := by simpa using hL_sub.mul hnum_sub
  have hden_eq : (fun k ↦ denomPow1 P C (x k).1 (x k).2) =
      fun k ↦ L1 P C (x k).1 (x k).2 * ‖numerAmp1 C (x k).1 (x k).2‖ ^ 2 := by
    ext k
    rcases (numerAmp1_ne_zero_iff C _ _).mp (@bcdIterate_L1_le N₁ N₂ P C state hnum (sub k)).1
      with ⟨hUk, hDk⟩
    have hne : ‖numerAmp1 C (x k).1 (x k).2‖ ^ 2 ≠ 0 := by rw [norm_numerAmp1_sq]; positivity
    rw [L1_eq_denomPow1_div hUk hDk, div_mul_cancel₀ _ hne]
  rw [← hden_eq] at hprod
  have hden_zero : denomPow1 P C θUStar θDStar = 0 := tendsto_nhds_unique hden_sub hprod
  have hlamU0 : C.lambdaU θUStar = 0 := by
    by_contra hne
    have hUpos : 0 < C.lambdaU θUStar := lt_of_le_of_ne (C.lambdaU_nonneg _) (Ne.symm hne)
    have hdp := denomPow1_pos_of_lambdaU_pos P C θDStar hUpos
    linarith
  have hlamU_lim : Tendsto (fun k ↦ C.lambdaU (x k).1) atTop (𝓝 0) := by
    rw [← hlamU0]
    exact ((continuous_lambdaU C).tendsto (θUStar, θDStar)).comp hlim
  have hbdU : ∀ k : ℕ, γBar3 P / L1 P C (phaseVec state.2.1) (phaseVec state.2.2) ≤
      C.lambdaU (x k).1 := fun k ↦ by
    have hk := @bcdIterate_L1_le N₁ N₂ P C state hnum (sub k)
    rcases (numerAmp1_ne_zero_iff C _ _).mp hk.1 with ⟨hUk, hDk⟩
    have hge : γBar3 P / C.lambdaU (x k).1 ≤ L1 P C (x k).1 (x k).2 := by
      rw [L1_def]
      have h1 : 0 ≤ γBar1 P * C.lambdaDU (x k).1 (x k).2 /
          (C.lambdaD (x k).2 * C.lambdaU (x k).1) :=
        div_nonneg (mul_nonneg (γBar1_pos P).le (C.lambdaDU_nonneg _ _)) (mul_pos hDk hUk).le
      have h2 : 0 ≤ γBar2 P / C.lambdaD (x k).2 := div_nonneg (γBar2_pos P).le hDk.le
      linarith
    have hmul : γBar3 P ≤ C.lambdaU (x k).1 * L1 P C (phaseVec state.2.1) (phaseVec state.2.2) := by
      rw [mul_comm]
      exact (div_le_iff₀ hUk).mp (hge.trans hk.2)
    exact (div_le_iff₀ hL0).mpr hmul
  have hlim_ge : γBar3 P / L1 P C (phaseVec state.2.1) (phaseVec state.2.2) ≤ 0 :=
    ge_of_tendsto hlamU_lim (Filter.Eventually.of_forall hbdU)
  have hpos_ratio : 0 < γBar3 P / L1 P C (phaseVec state.2.1) (phaseVec state.2.2) :=
    div_pos (γBar3_pos P) hL0
  linarith

/-! ### Compact-Torus Subsequential Convergence -/

/-- Compactness of the unit-modulus IRS reflection-coefficient torus
`{(θU, θD) ∈ ℂ^{N₁} × ℂ^{N₂} | IsUnitModulus θU ∧ IsUnitModulus θD}`. -/
theorem unitModulusTorus_isCompact (N₁ N₂ : ℕ) :
    IsCompact {p : (Fin N₁ → ℂ) × (Fin N₂ → ℂ) | IsUnitModulus p.1 ∧ IsUnitModulus p.2} := by
  have h1 : IsCompact {θ : Fin N₁ → ℂ | IsUnitModulus θ} := by
    have heq : {θ : Fin N₁ → ℂ | IsUnitModulus θ} =
        {θ : Fin N₁ → ℂ | ∀ i : Fin N₁, θ i ∈ Metric.sphere (0 : ℂ) 1} := by
      ext θ; simp [isUnitModulus_def]
    rw [heq]
    exact isCompact_pi_infinite fun _ ↦ isCompact_sphere (0 : ℂ) 1
  have h2 : IsCompact {θ : Fin N₂ → ℂ | IsUnitModulus θ} := by
    have heq : {θ : Fin N₂ → ℂ | IsUnitModulus θ} =
        {θ : Fin N₂ → ℂ | ∀ i : Fin N₂, θ i ∈ Metric.sphere (0 : ℂ) 1} := by
      ext θ; simp [isUnitModulus_def]
    rw [heq]
    exact isCompact_pi_infinite fun _ ↦ isCompact_sphere (0 : ℂ) 1
  exact h1.prod h2

/-- Existence of a convergent subsequence of unit-modulus reflection vectors along Algorithm 1
iterates from any valid initialization (`numerAmp1 ≠ 0`), whose cluster point `(θUStar, θDStar)`
automatically satisfies `numerAmp1 C θUStar θDStar ≠ 0` and `0 < denomPow1 P C θUStar θDStar`. -/
theorem bcdIterate_exists_torus_subseq {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)}
    (hnum : numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2) ≠ 0) :
    ∃ (θUStar : Fin N₁ → ℂ) (θDStar : Fin N₂ → ℂ) (sub : ℕ → ℕ),
      IsUnitModulus θUStar ∧ IsUnitModulus θDStar ∧ StrictMono sub ∧
      Tendsto (fun k ↦ (phaseVec (bcdIterate P C (sub k) state).2.1,
        phaseVec (bcdIterate P C (sub k) state).2.2)) atTop (𝓝 (θUStar, θDStar)) ∧
      numerAmp1 C θUStar θDStar ≠ 0 ∧
      0 < denomPow1 P C θUStar θDStar := by
  let S : Set ((Fin N₁ → ℂ) × (Fin N₂ → ℂ)) := {p | IsUnitModulus p.1 ∧ IsUnitModulus p.2}
  let x : ℕ → (Fin N₁ → ℂ) × (Fin N₂ → ℂ) := fun k ↦
    (phaseVec (bcdIterate P C k state).2.1, phaseVec (bcdIterate P C k state).2.2)
  have hx : ∀ k : ℕ, x k ∈ S := fun k ↦ ⟨isUnitModulus_phaseVec _, isUnitModulus_phaseVec _⟩
  obtain ⟨⟨θUStar, θDStar⟩, hmem, sub, hsub_mono, hsub_lim⟩ :=
    (unitModulusTorus_isCompact N₁ N₂).tendsto_subseq hx
  have hnum_nz := numerAmp1_cluster_ne_zero hnum hsub_mono hsub_lim
  exact ⟨θUStar, θDStar, sub, hmem.1, hmem.2, hsub_mono, hsub_lim, hnum_nz,
    denomPow1_pos_of_numerAmp1_ne_zero P C hnum_nz⟩

/-! ### Coordinate-Sweep Cluster-Point Stationarity and KKT Theorem -/

private theorem foldl_torus_coord_stat {M : ℕ}
    (xInit : ℕ → Fin M → ℝ) (xStar : Fin M → ℝ)
    (hx0 : Tendsto (fun k ↦ phaseVec (xInit k)) atTop (𝓝 (phaseVec xStar)))
    (J : ℕ → (Fin M → ℝ) → ℝ) (Jθ : (Fin M → ℂ) → ℝ)
    (hJ_lim : ∀ (y : ℕ → Fin M → ℝ) (θ : Fin M → ℂ),
      Tendsto (fun k ↦ phaseVec (y k)) atTop (𝓝 θ) →
      Tendsto (fun k ↦ J k (y k)) atTop (𝓝 (Jθ θ)))
    (qSucc : ℕ → ℝ) (qStar : ℝ)
    (hqSucc_lim : Tendsto qSucc atTop (𝓝 qStar)) (hJStar : Jθ (phaseVec xStar) = qStar)
    (c : ℕ → (Fin M → ℝ) → Fin M → ℂ) (cStar : Fin M → ℂ)
    (hc_lim : ∀ (idx : Fin M) (y : ℕ → Fin M → ℝ),
      Tendsto (fun k ↦ phaseVec (y k)) atTop (𝓝 (phaseVec xStar)) →
      Tendsto (fun k ↦ c k (y k) idx) atTop (𝓝 (cStar idx)))
    (hc_nz : ∀ idx : Fin M, cStar idx ≠ 0)
    (step : ℕ → (Fin M → ℝ) → Fin M → Fin M → ℝ)
    (hstep_eq : ∀ k x idx, step k x idx = Function.update x idx (Complex.arg (c k x idx)))
    (hJ_step : ∀ k x idx, J k (step k x idx) ≤ J k x)
    (hJ_full : ∀ k, qSucc k ≤ J k (Fin.foldl M (step k) (xInit k)))
    (hdiff : ∀ (idx : Fin M) (t : ℝ),
      Jθ (phaseVec (Function.update xStar idx t)) - Jθ (phaseVec xStar) =
        -2 * (star (cStar idx) * Complex.exp ((t : ℂ) * Complex.I)).re +
          2 * (star (cStar idx) * phaseVec xStar idx).re) :
    Tendsto (fun k ↦ phaseVec (Fin.foldl M (step k) (xInit k))) atTop (𝓝 (phaseVec xStar)) ∧
      ∀ idx : Fin M,
        phaseVec xStar idx = cStar idx / (‖cStar idx‖ : ℂ) ∧
          (star (cStar idx) * phaseVec xStar idx).im = 0 := by
  let pref : ℕ → ℕ → Fin M → ℝ := fun m k ↦
    Fin.foldl m (fun x (i : Fin m) ↦ if h : i.1 < M then step k x ⟨i.1, h⟩ else x) (xInit k)
  have hpref_succ : ∀ m (hm : m + 1 ≤ M) k,
      pref (m + 1) k = step k (pref m k) ⟨m, hm⟩ := by
    intro m hm k
    simp only [pref, Fin.foldl_succ_last, Fin.val_last, Fin.val_castSucc]
    exact dite_eq_left hm
  have hpref_M : ∀ k, pref M k = Fin.foldl M (step k) (xInit k) := by
    intro k
    simp only [pref]
    congr 1
    funext x i
    exact dite_eq_left i.2
  have hind : ∀ m (hm : m ≤ M),
      Tendsto (fun k ↦ phaseVec (pref m k)) atTop (𝓝 (phaseVec xStar)) ∧
      ∀ idx : Fin M, idx.1 < m →
        phaseVec xStar idx = cStar idx / (‖cStar idx‖ : ℂ) ∧
          (star (cStar idx) * phaseVec xStar idx).im = 0 := by
    intro m hm
    induction m with
    | zero => exact ⟨hx0, fun idx h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
        obtain ⟨ih_lim, ih_stat⟩ := ih (Nat.le_of_succ_le hm)
        let idx : Fin M := ⟨m, hm⟩
        have hnz : cStar idx ≠ 0 := hc_nz idx
        have hbnz : (‖cStar idx‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnz)
        have hclim := hc_lim idx (pref m) ih_lim
        have hunit_lim : Tendsto
            (fun k ↦ Complex.exp ((Complex.arg (c k (pref m k) idx) : ℂ) * Complex.I))
            atTop (𝓝 (cStar idx / (‖cStar idx‖ : ℂ))) := by
          have hev_nz := hclim.eventually_ne hnz
          have hnorm_lim : Tendsto
              (fun k ↦ (‖c k (pref m k) idx‖ : ℂ))
              atTop (𝓝 (‖cStar idx‖ : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp hclim.norm
          refine (hclim.div hnorm_lim hbnz).congr' ?_
          filter_upwards [hev_nz] with k hk
          have harg := Complex.norm_mul_exp_arg_mul_I (c k (pref m k) idx)
          have hnk : (‖c k (pref m k) idx‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
          exact (eq_div_of_mul_eq hnk (by rw [mul_comm]; exact harg)).symm
        have hnext_lim : Tendsto (fun k ↦ phaseVec (pref (m + 1) k)) atTop
            (𝓝 (Function.update (phaseVec xStar) idx (cStar idx / (‖cStar idx‖ : ℂ)))) := by
          have hfn : (fun k ↦ phaseVec (pref (m + 1) k)) =
              fun k ↦ Function.update (phaseVec (pref m k)) idx
                (Complex.exp ((Complex.arg (c k (pref m k) idx) : ℂ) * Complex.I)) := by
            ext k j
            rw [hpref_succ m hm k, hstep_eq, phaseVec_update]
          rw [hfn]
          exact ih_lim.update idx hunit_lim
        have htail_le : ∀ k, qSucc k ≤ J k (pref (m + 1) k) := by
          intro k
          have hrem : ∀ (r : ℕ) (hr : m + 1 + r ≤ M),
              J k (pref (m + 1 + r) k) ≤ J k (pref (m + 1) k) := by
            intro r
            induction r with
            | zero => intro _; exact le_rfl
            | succ r ihr =>
                intro hr
                rw [show m + 1 + (r + 1) = (m + 1 + r) + 1 by ring] at hr ⊢
                rw [hpref_succ (m + 1 + r) hr k]
                exact (hJ_step k _ _).trans (ihr (Nat.le_of_succ_le hr))
          have hfull := hrem (M - (m + 1)) (by omega)
          have hM : m + 1 + (M - (m + 1)) = M := by omega
          rw [hM, hpref_M] at hfull
          exact (hJ_full k).trans hfull
        have hJ_next_lim : Tendsto (fun k ↦ J k (pref (m + 1) k)) atTop
            (𝓝 (Jθ (Function.update (phaseVec xStar) idx (cStar idx / (‖cStar idx‖ : ℂ))))) :=
          hJ_lim (pref (m + 1)) _ hnext_lim
        have hJ_prev_lim : Tendsto (fun k ↦ J k (pref m k)) atTop (𝓝 qStar) := by
          rw [← hJStar]
          exact hJ_lim (pref m) _ ih_lim
        have hJ_target :
            Jθ (Function.update (phaseVec xStar) idx (cStar idx / (‖cStar idx‖ : ℂ))) = qStar := by
          have h1 := le_of_tendsto_of_tendsto hJ_next_lim hJ_prev_lim
            (Filter.Eventually.of_forall fun k ↦ by
              dsimp only; rw [hpref_succ m hm k]; exact hJ_step k _ _)
          have h2 := le_of_tendsto_of_tendsto hqSucc_lim hJ_next_lim
            (Filter.Eventually.of_forall htail_le)
          linarith
        have hidx_eq : phaseVec xStar idx = cStar idx / (‖cStar idx‖ : ℂ) := by
          let tOpt : ℝ := Complex.arg (cStar idx)
          have htOpt_exp :
              Complex.exp ((tOpt : ℂ) * Complex.I) = cStar idx / (‖cStar idx‖ : ℂ) := by
            have harg := Complex.norm_mul_exp_arg_mul_I (cStar idx)
            exact eq_div_of_mul_eq hbnz (by rw [mul_comm]; exact harg)
          have hupd : phaseVec (Function.update xStar idx tOpt) =
              Function.update (phaseVec xStar) idx (cStar idx / (‖cStar idx‖ : ℂ)) := by
            rw [phaseVec_update, htOpt_exp]
          have hd := hdiff idx tOpt
          rw [hupd, hJ_target, hJStar, sub_self] at hd
          have hre_opt :
              (star (cStar idx) * Complex.exp ((tOpt : ℂ) * Complex.I)).re = ‖cStar idx‖ := by
            rw [htOpt_exp, div_eq_mul_inv, mul_comm (cStar idx), mul_comm (star (cStar idx)),
              mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.ofReal_pow]
            norm_cast
            have hbnzR : ‖cStar idx‖ ≠ 0 := norm_ne_zero_iff.mpr hnz
            field_simp [hbnzR]
          have hre_cur : (star (cStar idx) * phaseVec xStar idx).re = ‖cStar idx‖ := by linarith
          exact unitPhase_eq_of_re_star_mul_eq_norm hnz (isUnitModulus_phaseVec xStar idx) hre_cur
        have hupd_self :
            Function.update (phaseVec xStar) idx (cStar idx / (‖cStar idx‖ : ℂ)) =
              phaseVec xStar := by
          rw [← hidx_eq, Function.update_eq_self]
        rw [hupd_self] at hnext_lim
        refine ⟨hnext_lim, fun j hj ↦ ?_⟩
        by_cases hjm : j.1 < m
        · exact ih_stat j hjm
        · have hjeq : j = idx := by ext; simp only [idx]; omega
          rw [hjeq]
          refine ⟨hidx_eq, ?_⟩
          rw [hidx_eq]
          have hconj : star (cStar idx) * cStar idx = (‖cStar idx‖ : ℂ) * (‖cStar idx‖ : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.ofReal_pow, sq]
          rw [mul_div_assoc', hconj, mul_div_cancel_right₀ _ hbnz, Complex.ofReal_im]
  obtain ⟨hfull_lim, hfull_stat⟩ := hind M le_rfl
  simp only [← hpref_M]
  exact ⟨hfull_lim, fun idx ↦ hfull_stat idx idx.2⟩

private theorem bcdIterate_subseq_U_stat {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)} {sub : ℕ → ℕ}
    {φUStar : Fin N₁ → ℝ} {φDStar : Fin N₂ → ℝ}
    (hnum : numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2) ≠ 0)
    (hsub_mono : StrictMono sub)
    (hlim : Tendsto (fun k ↦ (phaseVec (bcdIterate P C (sub k) state).2.1,
      phaseVec (bcdIterate P C (sub k) state).2.2)) atTop (𝓝 (phaseVec φUStar, phaseVec φDStar)))
    (hU_nz : ∀ n : Fin N₁,
      coeffBarBU P C (bcdUpdateV P C φUStar φDStar) (phaseVec φUStar) (phaseVec φDStar) n ≠ 0) :
    let uInit : ℕ → Fin N₁ → ℝ := fun k ↦ (bcdIterate P C (sub k) state).2.1
    let dInit : ℕ → Fin N₂ → ℝ := fun k ↦ (bcdIterate P C (sub k) state).2.2
    let vSeq : ℕ → ℂ := fun k ↦ bcdUpdateV P C (uInit k) (dInit k)
    let vStar : ℂ := bcdUpdateV P C φUStar φDStar
    Tendsto (fun k ↦ phaseVec (bcdSweepPhiU P C (vSeq k) (uInit k) (dInit k)))
        atTop (𝓝 (phaseVec φUStar)) ∧
      ∀ n : Fin N₁,
        phaseVec φUStar n =
          coeffBarBU P C vStar (phaseVec φUStar) (phaseVec φDStar) n /
            (‖coeffBarBU P C vStar (phaseVec φUStar) (phaseVec φDStar) n‖ : ℂ) ∧
          (star (coeffBarBU P C vStar (phaseVec φUStar) (phaseVec φDStar) n) *
            phaseVec φUStar n).im = 0 := by
  intro uInit dInit vSeq vStar
  have hnumStar := numerAmp1_cluster_ne_zero hnum hsub_mono hlim
  have hdenStar := denomPow1_pos_of_numerAmp1_ne_zero P C hnumStar
  rcases bcdIterate_quadTransformObj1_tendsto hnum with ⟨qStar, hq_conv, _, _⟩
  let qSucc : ℕ → ℝ := fun k ↦
    quadTransformObj1 P C (bcdIterate P C (sub k + 1) state).1
      (bcdIterate P C (sub k + 1) state).2.1 (bcdIterate P C (sub k + 1) state).2.2
  have hv_lim : Tendsto vSeq atTop (𝓝 vStar) := by
    have hv_eq : vSeq = fun k ↦ numerAmp1 C (phaseVec (uInit k)) (phaseVec (dInit k)) /
        (denomPow1 P C (phaseVec (uInit k)) (phaseVec (dInit k)) : ℂ) := by
      dsimp only [vSeq]; ext k; rw [bcdUpdateV_def]
    have hv_star_eq : vStar = numerAmp1 C (phaseVec φUStar) (phaseVec φDStar) /
        (denomPow1 P C (phaseVec φUStar) (phaseVec φDStar) : ℂ) := by
      dsimp only [vStar]; rw [bcdUpdateV_def]
    rw [hv_eq, hv_star_eq]
    have hnum_c := ((continuous_numerAmp1 C).tendsto (phaseVec φUStar, phaseVec φDStar)).comp hlim
    have hden_c := ((Complex.continuous_ofReal.comp (continuous_denomPow1 P C)).tendsto
      (phaseVec φUStar, phaseVec φDStar)).comp hlim
    exact hnum_c.div hden_c (Complex.ofReal_ne_zero.mpr hdenStar.ne')
  have hqt_vStar : Tendsto (fun k ↦ quadTransformObj1 P C (vSeq k) (uInit k) (dInit k))
      atTop (𝓝 (quadTransformObj1 P C vStar φUStar φDStar)) := by
    have hfn : (fun k ↦ quadTransformObj1 P C (vSeq k) (uInit k) (dInit k)) =
        fun k ↦ ‖vSeq k‖ ^ 2 * denomPow1 P C (phaseVec (uInit k)) (phaseVec (dInit k)) -
          2 * (star (vSeq k) * numerAmp1 C (phaseVec (uInit k)) (phaseVec (dInit k))).re := by
      ext k; rw [quadTransformObj1_eq]
    rw [hfn, quadTransformObj1_eq]
    exact ((continuous_quadTransformTheta P C).tendsto
      (vStar, phaseVec φUStar, phaseVec φDStar)).comp (hv_lim.prodMk_nhds hlim)
  have hq1 : Tendsto qSucc atTop (𝓝 qStar) :=
    hq_conv.comp ((tendsto_add_atTop_nat 1).comp hsub_mono.tendsto_atTop)
  have hq_sub : Tendsto (fun k ↦
      quadTransformObj1 P C (bcdIterate P C (sub k) state).1 (uInit k) (dInit k))
      atTop (𝓝 qStar) := hq_conv.comp hsub_mono.tendsto_atTop
  have hle_sweep : ∀ k : ℕ,
      qSucc k ≤ quadTransformObj1 P C (vSeq k) (uInit k) (dInit k) := fun k ↦ by
    dsimp only [qSucc]
    rw [bcdIterate_def, Function.iterate_succ_apply', ← bcdIterate_def, bcdSweep_def]
    exact (quadTransformObj1_bcdSweepPhiD_le _ _ _ _ _).trans
      (quadTransformObj1_bcdSweepPhiU_le _ _ _ _ _)
  have hqStar_eq : qStar = quadTransformObj1 P C vStar φUStar φDStar := by
    have h1 := le_of_tendsto_of_tendsto hq1 hqt_vStar (Filter.Eventually.of_forall hle_sweep)
    have h2 := le_of_tendsto_of_tendsto hqt_vStar hq_sub (Filter.Eventually.of_forall fun k ↦
      quadTransformObj1_bcdUpdateV_le
        (denomPow1_pos_of_numerAmp1_ne_zero P C (bcdIterate_L1_le hnum (sub k)).1) _)
    linarith
  have hqSucc_lim : Tendsto qSucc atTop (𝓝 (quadTransformObj1 P C vStar φUStar φDStar)) := by
    simpa [hqStar_eq] using hq1
  obtain ⟨hU_lim, hU_stat⟩ := foldl_torus_coord_stat uInit φUStar hlim.fst_nhds
    (fun k φU ↦ quadTransformObj1 P C (vSeq k) φU (dInit k))
    (fun θU ↦ ‖vStar‖ ^ 2 * denomPow1 P C θU (phaseVec φDStar) -
      2 * (star vStar * numerAmp1 C θU (phaseVec φDStar)).re)
    (fun y θ hy ↦ by
      have hfn : (fun k ↦ quadTransformObj1 P C (vSeq k) (y k) (dInit k)) =
          fun k ↦ ‖vSeq k‖ ^ 2 * denomPow1 P C (phaseVec (y k)) (phaseVec (dInit k)) -
            2 * (star (vSeq k) * numerAmp1 C (phaseVec (y k)) (phaseVec (dInit k))).re := by
        ext k; rw [quadTransformObj1_eq]
      rw [hfn]
      have hq0 := ((continuous_quadTransformTheta P C).tendsto (vStar, θ, phaseVec φDStar)).comp
        (hv_lim.prodMk_nhds (hy.prodMk_nhds hlim.snd_nhds))
      simpa only [Function.comp_def, dInit] using hq0)
    qSucc (quadTransformObj1 P C vStar φUStar φDStar) hqSucc_lim
    (by rw [quadTransformObj1_eq])
    (fun k φU n ↦ coeffBarBU P C (vSeq k) (phaseVec φU) (phaseVec (dInit k)) n)
    (fun n ↦ coeffBarBU P C vStar (phaseVec φUStar) (phaseVec φDStar) n)
    (fun idx y hy ↦ ((continuous_coeffBarBU P C idx).tendsto
      (vStar, phaseVec φUStar, phaseVec φDStar)).comp
      (hv_lim.prodMk_nhds (hy.prodMk_nhds hlim.snd_nhds)))
    hU_nz
    (fun k φU n ↦ bcdUpdatePhiUCoord P C (vSeq k) φU (dInit k) n)
    (fun k φU n ↦ bcdUpdatePhiUCoord_def P C (vSeq k) φU (dInit k) n)
    (fun k φU n ↦ by
      simpa only [Function.update_eq_self] using
        quadTransformObj1_bcdUpdatePhiUCoord_le P C (vSeq k) φU (dInit k) n (φU n))
    (fun k ↦ by
      dsimp only [qSucc]
      rw [bcdIterate_def, Function.iterate_succ_apply', ← bcdIterate_def, bcdSweep_def]
      dsimp only
      rw [← bcdSweepPhiU_def]
      exact quadTransformObj1_bcdSweepPhiD_le _ _ _ _ _)
    (fun idx t ↦ by
      have hd := quadTransformObj1_updatePhiU_sub P C vStar φUStar φDStar idx t
      rw [quadTransformObj1_eq, quadTransformObj1_eq] at hd
      exact hd)
  refine ⟨?_, hU_stat⟩
  simpa only [bcdSweepPhiU_def] using hU_lim

private theorem bcdIterate_subseq_D_stat {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)} {sub : ℕ → ℕ}
    {φUStar : Fin N₁ → ℝ} {φDStar : Fin N₂ → ℝ}
    (hnum : numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2) ≠ 0)
    (hsub_mono : StrictMono sub)
    (hlim : Tendsto (fun k ↦ (phaseVec (bcdIterate P C (sub k) state).2.1,
      phaseVec (bcdIterate P C (sub k) state).2.2)) atTop (𝓝 (phaseVec φUStar, phaseVec φDStar)))
    (hU_nz : ∀ n : Fin N₁,
      coeffBarBU P C (bcdUpdateV P C φUStar φDStar) (phaseVec φUStar) (phaseVec φDStar) n ≠ 0)
    (hD_nz : ∀ n : Fin N₂,
      coeffBarBD P C (bcdUpdateV P C φUStar φDStar) (phaseVec φUStar) (phaseVec φDStar) n ≠ 0) :
    let vStar : ℂ := bcdUpdateV P C φUStar φDStar
    ∀ n : Fin N₂,
      phaseVec φDStar n =
        coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φDStar) n /
          (‖coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φDStar) n‖ : ℂ) ∧
        (star (coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φDStar) n) *
          phaseVec φDStar n).im = 0 := by
  intro vStar
  have hnumStar := numerAmp1_cluster_ne_zero hnum hsub_mono hlim
  have hdenStar := denomPow1_pos_of_numerAmp1_ne_zero P C hnumStar
  rcases bcdIterate_quadTransformObj1_tendsto hnum with ⟨qStar, hq_conv, _, _⟩
  let uInit : ℕ → Fin N₁ → ℝ := fun k ↦ (bcdIterate P C (sub k) state).2.1
  let dInit : ℕ → Fin N₂ → ℝ := fun k ↦ (bcdIterate P C (sub k) state).2.2
  let vSeq : ℕ → ℂ := fun k ↦ bcdUpdateV P C (uInit k) (dInit k)
  let qSucc : ℕ → ℝ := fun k ↦
    quadTransformObj1 P C (bcdIterate P C (sub k + 1) state).1
      (bcdIterate P C (sub k + 1) state).2.1 (bcdIterate P C (sub k + 1) state).2.2
  have hv_lim : Tendsto vSeq atTop (𝓝 vStar) := by
    have hv_eq : vSeq = fun k ↦ numerAmp1 C (phaseVec (uInit k)) (phaseVec (dInit k)) /
        (denomPow1 P C (phaseVec (uInit k)) (phaseVec (dInit k)) : ℂ) := by
      dsimp only [vSeq]; ext k; rw [bcdUpdateV_def]
    have hv_star_eq : vStar = numerAmp1 C (phaseVec φUStar) (phaseVec φDStar) /
        (denomPow1 P C (phaseVec φUStar) (phaseVec φDStar) : ℂ) := by
      dsimp only [vStar]; rw [bcdUpdateV_def]
    rw [hv_eq, hv_star_eq]
    have hnum_c := ((continuous_numerAmp1 C).tendsto (phaseVec φUStar, phaseVec φDStar)).comp hlim
    have hden_c := ((Complex.continuous_ofReal.comp (continuous_denomPow1 P C)).tendsto
      (phaseVec φUStar, phaseVec φDStar)).comp hlim
    exact hnum_c.div hden_c (Complex.ofReal_ne_zero.mpr hdenStar.ne')
  have hqt_vStar : Tendsto (fun k ↦ quadTransformObj1 P C (vSeq k) (uInit k) (dInit k))
      atTop (𝓝 (quadTransformObj1 P C vStar φUStar φDStar)) := by
    have hfn : (fun k ↦ quadTransformObj1 P C (vSeq k) (uInit k) (dInit k)) =
        fun k ↦ ‖vSeq k‖ ^ 2 * denomPow1 P C (phaseVec (uInit k)) (phaseVec (dInit k)) -
          2 * (star (vSeq k) * numerAmp1 C (phaseVec (uInit k)) (phaseVec (dInit k))).re := by
      ext k; rw [quadTransformObj1_eq]
    rw [hfn, quadTransformObj1_eq]
    exact ((continuous_quadTransformTheta P C).tendsto
      (vStar, phaseVec φUStar, phaseVec φDStar)).comp (hv_lim.prodMk_nhds hlim)
  have hq1 : Tendsto qSucc atTop (𝓝 qStar) :=
    hq_conv.comp ((tendsto_add_atTop_nat 1).comp hsub_mono.tendsto_atTop)
  have hq_sub : Tendsto (fun k ↦
      quadTransformObj1 P C (bcdIterate P C (sub k) state).1 (uInit k) (dInit k))
      atTop (𝓝 qStar) := hq_conv.comp hsub_mono.tendsto_atTop
  have hle_sweep : ∀ k : ℕ,
      qSucc k ≤ quadTransformObj1 P C (vSeq k) (uInit k) (dInit k) := fun k ↦ by
    dsimp only [qSucc]
    rw [bcdIterate_def, Function.iterate_succ_apply', ← bcdIterate_def, bcdSweep_def]
    exact (quadTransformObj1_bcdSweepPhiD_le _ _ _ _ _).trans
      (quadTransformObj1_bcdSweepPhiU_le _ _ _ _ _)
  have hqStar_eq : qStar = quadTransformObj1 P C vStar φUStar φDStar := by
    have h1 := le_of_tendsto_of_tendsto hq1 hqt_vStar (Filter.Eventually.of_forall hle_sweep)
    have h2 := le_of_tendsto_of_tendsto hqt_vStar hq_sub (Filter.Eventually.of_forall fun k ↦
      quadTransformObj1_bcdUpdateV_le
        (denomPow1_pos_of_numerAmp1_ne_zero P C (bcdIterate_L1_le hnum (sub k)).1) _)
    linarith
  have hqSucc_lim : Tendsto qSucc atTop (𝓝 (quadTransformObj1 P C vStar φUStar φDStar)) := by
    simpa [hqStar_eq] using hq1
  have hU_sw := (bcdIterate_subseq_U_stat hnum hsub_mono hlim hU_nz).1
  exact (foldl_torus_coord_stat dInit φDStar hlim.snd_nhds
    (fun k φD ↦ quadTransformObj1 P C (vSeq k) (bcdSweepPhiU P C (vSeq k) (uInit k) (dInit k)) φD)
    (fun θD ↦ ‖vStar‖ ^ 2 * denomPow1 P C (phaseVec φUStar) θD -
      2 * (star vStar * numerAmp1 C (phaseVec φUStar) θD).re)
    (fun y θ hy ↦ by
      have hfn : (fun k ↦
          quadTransformObj1 P C (vSeq k) (bcdSweepPhiU P C (vSeq k) (uInit k) (dInit k)) (y k)) =
          fun k ↦ ‖vSeq k‖ ^ 2 * denomPow1 P C
              (phaseVec (bcdSweepPhiU P C (vSeq k) (uInit k) (dInit k))) (phaseVec (y k)) -
            2 * (star (vSeq k) * numerAmp1 C
              (phaseVec (bcdSweepPhiU P C (vSeq k) (uInit k) (dInit k))) (phaseVec (y k))).re := by
        ext k; rw [quadTransformObj1_eq]
      rw [hfn]
      have hq0 := ((continuous_quadTransformTheta P C).tendsto (vStar, phaseVec φUStar, θ)).comp
        (hv_lim.prodMk_nhds (hU_sw.prodMk_nhds hy))
      simpa only [Function.comp_def] using hq0)
    qSucc (quadTransformObj1 P C vStar φUStar φDStar) hqSucc_lim
    (by rw [quadTransformObj1_eq])
    (fun k φD n ↦ coeffBarBD P C (vSeq k)
      (phaseVec (bcdSweepPhiU P C (vSeq k) (uInit k) (dInit k))) (phaseVec φD) n)
    (fun n ↦ coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φDStar) n)
    (fun idx y hy ↦ ((continuous_coeffBarBD P C idx).tendsto
      (vStar, phaseVec φUStar, phaseVec φDStar)).comp
      (hv_lim.prodMk_nhds (hU_sw.prodMk_nhds hy)))
    hD_nz
    (fun k φD n ↦ bcdUpdatePhiDCoord P C (vSeq k)
      (bcdSweepPhiU P C (vSeq k) (uInit k) (dInit k)) φD n)
    (fun k φD n ↦ bcdUpdatePhiDCoord_def P C (vSeq k)
      (bcdSweepPhiU P C (vSeq k) (uInit k) (dInit k)) φD n)
    (fun k φD n ↦ by
      simpa only [Function.update_eq_self] using
        quadTransformObj1_bcdUpdatePhiDCoord_le P C (vSeq k)
          (bcdSweepPhiU P C (vSeq k) (uInit k) (dInit k)) φD n (φD n))
    (fun k ↦ by
      dsimp only [qSucc]
      rw [bcdIterate_def, Function.iterate_succ_apply', ← bcdIterate_def, bcdSweep_def]
      dsimp only
      rw [bcdSweepPhiD_def])
    (fun idx t ↦ by
      have hd := quadTransformObj1_updatePhiD_sub P C vStar φUStar φDStar idx t
      rw [quadTransformObj1_eq, quadTransformObj1_eq] at hd
      exact hd)).2

/-- **Compact-torus cluster-point fixed-point and KKT theorem (`manuscript.tex:641`).**
Let `(phaseVec φUStar, phaseVec φDStar)` be any cluster point of the unit-modulus reflection
sequence `(phaseVec (bcdIterate P C k state).2.1, phaseVec (bcdIterate P C k state).2.2)` produced
by Algorithm 1 from a valid initialization (`numerAmp1 ≠ 0`), with `vStar = bcdUpdateV P C φUStar
φDStar`. Whenever every coordinate coefficient `coeffBarBU` and `coeffBarBD` at `(vStar, phaseVec
φUStar, phaseVec φDStar)` is nonzero (eliminating the non-uniqueness ambiguity when
$\bar{b}_{\psi_{U,n}} = 0$ or $\bar{b}_{\psi_{D,n}} = 0$):
1. `(vStar, phaseVec φUStar, phaseVec φDStar)` is an exact fixed point on the unit-modulus torus:
   `phaseVec φUStar n = coeffBarBU / ‖coeffBarBU‖` and `phaseVec φDStar n = coeffBarBD /
   ‖coeffBarBD‖` for all coordinates;
2. Every first-order KKT stationarity derivative of Eqs. (28), (27), and (26) vanishes at
   `(vStar, φUStar, φDStar)`. -/
theorem bcdIterate_subseq_torus_kkt {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)} {sub : ℕ → ℕ}
    {φUStar : Fin N₁ → ℝ} {φDStar : Fin N₂ → ℝ}
    (hnum : numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2) ≠ 0)
    (hsub_mono : StrictMono sub)
    (hlim : Tendsto (fun k ↦ (phaseVec (bcdIterate P C (sub k) state).2.1,
      phaseVec (bcdIterate P C (sub k) state).2.2)) atTop (𝓝 (phaseVec φUStar, phaseVec φDStar)))
    (hU_nz : ∀ n : Fin N₁,
      coeffBarBU P C (bcdUpdateV P C φUStar φDStar) (phaseVec φUStar) (phaseVec φDStar) n ≠ 0)
    (hD_nz : ∀ n : Fin N₂,
      coeffBarBD P C (bcdUpdateV P C φUStar φDStar) (phaseVec φUStar) (phaseVec φDStar) n ≠ 0) :
    let vStar := bcdUpdateV P C φUStar φDStar
    numerAmp1 C (phaseVec φUStar) (phaseVec φDStar) ≠ 0 ∧
      (∀ n : Fin N₁,
        phaseVec φUStar n =
          coeffBarBU P C vStar (phaseVec φUStar) (phaseVec φDStar) n /
            (‖coeffBarBU P C vStar (phaseVec φUStar) (phaseVec φDStar) n‖ : ℂ)) ∧
      (∀ n : Fin N₂,
        phaseVec φDStar n =
          coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φDStar) n /
            (‖coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φDStar) n‖ : ℂ)) ∧
      HasDerivAt (fun t : ℝ ↦
        quadTransformObj1 P C ((t : ℂ) + (vStar.im : ℂ) * Complex.I) φUStar φDStar) 0 vStar.re ∧
      HasDerivAt (fun t : ℝ ↦
        quadTransformObj1 P C ((vStar.re : ℂ) + (t : ℂ) * Complex.I) φUStar φDStar) 0 vStar.im ∧
      (∀ n : Fin N₁,
        HasDerivAt (fun t ↦ quadTransformObj1 P C vStar (Function.update φUStar n t) φDStar)
          0 (φUStar n) ∧
        HasDerivAt (fun t ↦
          ‖numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)‖ ^ 2 /
            denomPow1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
          0 (φUStar n) ∧
        HasDerivAt (fun t ↦ L1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
          0 (φUStar n)) ∧
      (∀ n : Fin N₂,
        HasDerivAt (fun t ↦ quadTransformObj1 P C vStar φUStar (Function.update φDStar n t))
          0 (φDStar n) ∧
        HasDerivAt (fun t ↦
          ‖numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))‖ ^ 2 /
            denomPow1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
          0 (φDStar n) ∧
        HasDerivAt (fun t ↦ L1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
          0 (φDStar n)) := by
  intro vStar
  have hnumStar := numerAmp1_cluster_ne_zero hnum hsub_mono hlim
  have hU_stat : ∀ n : Fin N₁,
      phaseVec φUStar n =
        coeffBarBU P C vStar (phaseVec φUStar) (phaseVec φDStar) n /
          (‖coeffBarBU P C vStar (phaseVec φUStar) (phaseVec φDStar) n‖ : ℂ) ∧
      (star (coeffBarBU P C vStar (phaseVec φUStar) (phaseVec φDStar) n) *
        phaseVec φUStar n).im = 0 := by
    simpa only [vStar] using (bcdIterate_subseq_U_stat hnum hsub_mono hlim hU_nz).2
  have hD_stat : ∀ n : Fin N₂,
      phaseVec φDStar n =
        coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φDStar) n /
          (‖coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φDStar) n‖ : ℂ) ∧
      (star (coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φDStar) n) *
        phaseVec φDStar n).im = 0 := by
    simpa only [vStar] using bcdIterate_subseq_D_stat hnum hsub_mono hlim hU_nz hD_nz
  have hkkt := @kkt_equiv_quadTransform_frac_L1 N₁ N₂ P C φUStar φDStar hnumStar
  have hqtU0 : ∀ n : Fin N₁,
      HasDerivAt (fun t ↦ quadTransformObj1 P C vStar (Function.update φUStar n t) φDStar)
        0 (φUStar n) := fun n ↦ by
    simpa only [(hU_stat n).2, mul_zero] using
      hasDerivAt_quadTransformObj1_coordU P C vStar φUStar φDStar n
  have hqtD0 : ∀ n : Fin N₂,
      HasDerivAt (fun t ↦ quadTransformObj1 P C vStar φUStar (Function.update φDStar n t))
        0 (φDStar n) := fun n ↦ by
    simpa only [(hD_stat n).2, mul_zero] using
      hasDerivAt_quadTransformObj1_coordD P C vStar φUStar φDStar n
  have hfrac := hkkt.2.2.1.mp ⟨hqtU0, hqtD0⟩
  have hL := hkkt.2.2.2.mp hfrac
  refine ⟨hnumStar, fun n ↦ (hU_stat n).1, fun n ↦ (hD_stat n).1, ?_, ?_,
    fun n ↦ ⟨hqtU0 n, hfrac.1 n, hL.1 n⟩,
    fun n ↦ ⟨hqtD0 n, hfrac.2 n, hL.2 n⟩⟩
  · simpa only [vStar] using hkkt.1
  · simpa only [vStar] using hkkt.2.1

end Papers.arxiv_2012_07218
