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

public import Papers.arxiv_2012_07218.PassiveBeamformingBCD
public import Mathlib.Topology.Order.MonotoneConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 Objective Convergence, Shen--Yu KKT Equivalence, and Non-Vacuity Witnesses

Formalizes the objective-convergence and KKT-equivalence results of Section IV-B of Cai, Zhao, Xu,
and Zhang (`arXiv:2012.07218v1`) under standard Lean axioms:

1. **Monotone objective convergence (`Tendsto`)**: bounded-below antitone convergence of both the
   quadratic transform objective `quadTransformObj1` and the true weighted transmit power objective
   `L1` along `bcdIterate P C k state` whenever `numerAmp1 ≠ 0` initially
   (`bcdIterate_quadTransformObj1_tendsto`, `bcdIterate_L1_tendsto`).
2. **Two-way Shen--Yu KKT correspondence**: necessary and sufficient equivalence of first-order
   stationarity across the quadratic transform problem (28), the fractional problem (27), and the
   reduced power problem (26) whenever `0 < denomPow1` and `numerAmp1 ≠ 0`
   (`hasDerivAt_quadTransformObj1_v_re_im`, `hasDerivAt_quadTransformObj1_v_iff_eq_bcdUpdateV`,
   `kkt_equiv_quadTransform_frac_L1`).
3. **Non-degenerate $N_1 = N_2 = 2$ non-vacuity witnesses**: explicit strong-direct-channel
   instance `strongDirectChannels` proving joint satisfiability of `theorem4_quadratic_transform`'s
   global `∀ φU φD, 0 < denomPow1` hypothesis (`strongDirect_denomPow1_pos`) and explicit
   non-degenerate fixed-point and KKT witness for `bcdSweep_fixedPoint_kkt_L1`
   (`strongDirect_bcd_fixedPoint`).

## Main declarations

- `Papers.arxiv_2012_07218.bcdIterate_quadTransformObj1_tendsto`,
  `Papers.arxiv_2012_07218.bcdIterate_L1_tendsto`.
- `Papers.arxiv_2012_07218.hasDerivAt_quadTransformObj1_v_re_im`,
  `Papers.arxiv_2012_07218.hasDerivAt_quadTransformObj1_v_iff_eq_bcdUpdateV`,
  `Papers.arxiv_2012_07218.kkt_equiv_quadTransform_frac_L1`.
- `Papers.arxiv_2012_07218.strongDirectChannels`,
  `Papers.arxiv_2012_07218.strongDirect_denomPow1_pos`,
  `Papers.arxiv_2012_07218.strongDirect_bcd_fixedPoint`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2012.07218v1`):
- `\label{problemtheta1}`, Section IV-B
  (`manuscript.tex:641`): monotone convergence of Algorithm 1 and the
  Shen--Yu 2018 KKT point correspondence between Eqs. (28), (27), and (26).
-/

public section

open Filter Matrix Real Set Topology
open scoped ComplexOrder

namespace Papers.arxiv_2012_07218

/-! ### Monotone Objective Convergence along Algorithm 1 -/

private theorem bcdIterate_succ_apply {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (k : ℕ) (state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)) :
    bcdIterate P C (k + 1) state = bcdSweep P C (bcdIterate P C k state) := by
  rw [bcdIterate_def, bcdIterate_def]
  exact Function.iterate_succ_apply' (bcdSweep P C) k state

/-- Monotone non-increase and convergence (`Tendsto`) of the quadratic transform objective
`quadTransformObj1` along Algorithm 1 iterates (`k ≥ 1`) whenever `numerAmp1 ≠ 0` initially. -/
theorem bcdIterate_quadTransformObj1_tendsto {N₁ N₂ : ℕ} {P : SystemParams}
    {C : Case1Channels N₁ N₂} {state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)}
    (hnum : numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2) ≠ 0) :
    ∃ qStar : ℝ,
      Tendsto (fun k ↦ quadTransformObj1 P C (bcdIterate P C k state).1
        (bcdIterate P C k state).2.1 (bcdIterate P C k state).2.2) atTop (𝓝 qStar) ∧
      (∀ k : ℕ, k ≥ 1 → qStar ≤ quadTransformObj1 P C (bcdIterate P C k state).1
        (bcdIterate P C k state).2.1 (bcdIterate P C k state).2.2) ∧
      (∀ k : ℕ, quadTransformObj1 P C (bcdIterate P C (k + 1) state).1
        (bcdIterate P C (k + 1) state).2.1 (bcdIterate P C (k + 1) state).2.2 ≤
          quadTransformObj1 P C (bcdIterate P C k state).1
            (bcdIterate P C k state).2.1 (bcdIterate P C k state).2.2) := by
  let q : ℕ → ℝ := fun k ↦
    quadTransformObj1 P C (bcdIterate P C k state).1
      (bcdIterate P C k state).2.1 (bcdIterate P C k state).2.2
  have hden_all : ∀ k : ℕ,
      0 < denomPow1 P C (phaseVec (bcdIterate P C k state).2.1)
        (phaseVec (bcdIterate P C k state).2.2) := fun k ↦
    denomPow1_pos_of_numerAmp1_ne_zero P C (bcdIterate_L1_le hnum k).1
  have hstep : ∀ k : ℕ, q (k + 1) ≤ q k := fun k ↦ by
    dsimp only [q]
    rw [bcdIterate_succ_apply]
    exact bcdSweep_quadTransformObj1_le (hden_all k)
  have hanti : Antitone q := antitone_nat_of_succ_le hstep
  have hanti_shift : Antitone (fun k ↦ q (k + 1)) :=
    fun m n hmn ↦ hanti (Nat.add_le_add_right hmn 1)
  have hL0 : 0 < L1 P C (phaseVec state.2.1) (phaseVec state.2.2) := by
    rcases (numerAmp1_ne_zero_iff C _ _).mp hnum with ⟨hU, hD⟩
    rw [L1_eq_denomPow1_div hU hD, norm_numerAmp1_sq]
    exact div_pos (denomPow1_pos_of_numerAmp1_ne_zero P C hnum) (mul_pos hD hU)
  have hbdd_shift : BddBelow (range fun k ↦ q (k + 1)) := by
    let M_U : ℝ := (‖C.hAU‖ + ∑ i : Fin N₁, ‖C.fAU i‖) ^ 2 + 1
    have hMU_pos : 0 < M_U := by positivity
    let c₀ : ℝ := γBar3 P / M_U
    have hc₀_pos : 0 < c₀ := div_pos (γBar3_pos P) hMU_pos
    refine ⟨-c₀⁻¹, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk := bcdIterate_L1_le (P := P) hnum (k + 1)
    rcases (numerAmp1_ne_zero_iff C _ _).mp hk.1 with ⟨hUk, hDk⟩
    have hlow := Optimization.neg_norm_sq_div_le_complexQuadraticTransform
      (fun p : (Fin N₁ → ℝ) × (Fin N₂ → ℝ) ↦ numerAmp1 C (phaseVec p.1) (phaseVec p.2))
      (fun p ↦ denomPow1 P C (phaseVec p.1) (phaseVec p.2))
      (bcdIterate P C (k + 1) state).1
      (x := ((bcdIterate P C (k + 1) state).2.1, (bcdIterate P C (k + 1) state).2.2))
      (hden_all (k + 1))
    rw [← quadTransformObj1_def, fracObj1_eq_inv_L1 hUk hDk] at hlow
    have hlamU_le : C.lambdaU (phaseVec (bcdIterate P C (k + 1) state).2.1) ≤ M_U := by
      dsimp only [M_U]
      rw [Case1Channels.lambdaU_def]
      have hle := norm_sq_add_star_dotProduct_le C.hAU C.fAU
        (phaseVec (bcdIterate P C (k + 1) state).2.1) (isUnitModulus_phaseVec _)
      linarith
    have hc₀_le_L : c₀ ≤ L1 P C (phaseVec (bcdIterate P C (k + 1) state).2.1)
        (phaseVec (bcdIterate P C (k + 1) state).2.2) := by
      have h1 : c₀ ≤ γBar3 P / C.lambdaU (phaseVec (bcdIterate P C (k + 1) state).2.1) :=
        div_le_div_of_nonneg_left (γBar3_pos P).le hUk hlamU_le
      have h2 : γBar3 P / C.lambdaU (phaseVec (bcdIterate P C (k + 1) state).2.1) ≤
          L1 P C (phaseVec (bcdIterate P C (k + 1) state).2.1)
            (phaseVec (bcdIterate P C (k + 1) state).2.2) := by
        rw [L1_def]
        have ht1 : 0 ≤ γBar1 P *
            C.lambdaDU (phaseVec (bcdIterate P C (k + 1) state).2.1)
              (phaseVec (bcdIterate P C (k + 1) state).2.2) /
            (C.lambdaD (phaseVec (bcdIterate P C (k + 1) state).2.2) *
              C.lambdaU (phaseVec (bcdIterate P C (k + 1) state).2.1)) :=
          div_nonneg (mul_nonneg (γBar1_pos P).le (C.lambdaDU_nonneg _ _)) (mul_pos hDk hUk).le
        have ht2 : 0 ≤ γBar2 P / C.lambdaD (phaseVec (bcdIterate P C (k + 1) state).2.2) :=
          div_nonneg (γBar2_pos P).le hDk.le
        linarith
      exact h1.trans h2
    have hinv : (L1 P C (phaseVec (bcdIterate P C (k + 1) state).2.1)
        (phaseVec (bcdIterate P C (k + 1) state).2.2))⁻¹ ≤ c₀⁻¹ :=
      inv_anti₀ hc₀_pos hc₀_le_L
    exact (neg_le_neg hinv).trans hlow
  have hconv_shift : Tendsto (fun k ↦ q (k + 1)) atTop
      (𝓝 (⨅ k, q (k + 1))) := tendsto_atTop_ciInf hanti_shift hbdd_shift
  have hconv : Tendsto q atTop (𝓝 (⨅ k, q (k + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mp hconv_shift
  refine ⟨⨅ k, q (k + 1), hconv, fun k hk ↦ ?_, hstep⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ciInf_le hbdd_shift m

/-- Monotone non-increase and convergence (`Tendsto`) of the true weighted power objective `L1`
along Algorithm 1 iterates whenever `numerAmp1 ≠ 0` initially. -/
theorem bcdIterate_L1_tendsto {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)}
    (hnum : numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2) ≠ 0) :
    ∃ LStar : ℝ, 0 ≤ LStar ∧
      Tendsto (fun k ↦ L1 P C (phaseVec (bcdIterate P C k state).2.1)
        (phaseVec (bcdIterate P C k state).2.2)) atTop (𝓝 LStar) ∧
      (∀ k : ℕ, LStar ≤ L1 P C (phaseVec (bcdIterate P C k state).2.1)
        (phaseVec (bcdIterate P C k state).2.2)) ∧
      (∀ k : ℕ, L1 P C (phaseVec (bcdIterate P C (k + 1) state).2.1)
        (phaseVec (bcdIterate P C (k + 1) state).2.2) ≤
          L1 P C (phaseVec (bcdIterate P C k state).2.1)
            (phaseVec (bcdIterate P C k state).2.2)) := by
  let lseq : ℕ → ℝ := fun k ↦
    L1 P C (phaseVec (bcdIterate P C k state).2.1) (phaseVec (bcdIterate P C k state).2.2)
  have hstep : ∀ k : ℕ, lseq (k + 1) ≤ lseq k := fun k ↦ by
    dsimp only [lseq]
    rw [bcdIterate_succ_apply]
    exact bcdSweep_L1_le (bcdIterate_L1_le hnum k).1
  have hanti : Antitone lseq := antitone_nat_of_succ_le hstep
  have hnonneg : ∀ k : ℕ, 0 ≤ lseq k := fun k ↦ by
    rcases (numerAmp1_ne_zero_iff C _ _).mp (bcdIterate_L1_le hnum k).1 with ⟨hUk, hDk⟩
    rw [show lseq k = denomPow1 P C (phaseVec (bcdIterate P C k state).2.1)
      (phaseVec (bcdIterate P C k state).2.2) /
      ‖numerAmp1 C (phaseVec (bcdIterate P C k state).2.1)
        (phaseVec (bcdIterate P C k state).2.2)‖ ^ 2 from L1_eq_denomPow1_div hUk hDk]
    exact div_nonneg (denomPow1_nonneg P C _ _) (sq_nonneg _)
  have hbdd : BddBelow (range lseq) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hnonneg k⟩
  have hconv : Tendsto lseq atTop (𝓝 (⨅ k, lseq k)) := tendsto_atTop_ciInf hanti hbdd
  exact ⟨⨅ k, lseq k, le_ciInf hnonneg, hconv, fun k ↦ ciInf_le hbdd k, hstep⟩

/-! ### Two-Way Shen--Yu KKT Equivalence (Eqs. (28) ↔ (27) ↔ (26)) -/

/-- Exact directional derivatives of `quadTransformObj1` with respect to the real and imaginary
parts of the auxiliary variable $v \in \mathbb{C}$. -/
theorem hasDerivAt_quadTransformObj1_v_re_im {N₁ N₂ : ℕ} (P : SystemParams)
    (C : Case1Channels N₁ N₂) (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) :
    let a := denomPow1 P C (phaseVec φU) (phaseVec φD)
    let b := numerAmp1 C (phaseVec φU) (phaseVec φD)
    HasDerivAt (fun t : ℝ ↦ quadTransformObj1 P C ((t : ℂ) + (v.im : ℂ) * Complex.I) φU φD)
        (2 * (a * v.re - b.re)) v.re ∧
      HasDerivAt (fun t : ℝ ↦ quadTransformObj1 P C ((v.re : ℂ) + (t : ℂ) * Complex.I) φU φD)
        (2 * (a * v.im - b.im)) v.im := by
  intro a b
  have hre_fn : (fun t : ℝ ↦ quadTransformObj1 P C ((t : ℂ) + (v.im : ℂ) * Complex.I) φU φD) =
      fun t : ℝ ↦ a * (t * t) - 2 * b.re * t + (a * v.im ^ 2 - 2 * v.im * b.im) := by
    ext t
    rw [quadTransformObj1_eq]
    change (‖(t : ℂ) + (v.im : ℂ) * Complex.I‖ ^ 2 * a -
        2 * (star ((t : ℂ) + (v.im : ℂ) * Complex.I) * b).re) = _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.add_re, Complex.add_im]
    ring
  have him_fn : (fun t : ℝ ↦ quadTransformObj1 P C ((v.re : ℂ) + (t : ℂ) * Complex.I) φU φD) =
      fun t : ℝ ↦ a * (t * t) - 2 * b.im * t + (a * v.re ^ 2 - 2 * v.re * b.re) := by
    ext t
    rw [quadTransformObj1_eq]
    change (‖(v.re : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 * a -
        2 * (star ((v.re : ℂ) + (t : ℂ) * Complex.I) * b).re) = _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.add_re, Complex.add_im]
    ring
  refine ⟨?_, ?_⟩
  · rw [hre_fn]
    have hd := ((((hasDerivAt_id v.re).mul (hasDerivAt_id v.re)).const_mul a).sub
      ((hasDerivAt_id v.re).const_mul (2 * b.re))).add_const
      (a * v.im ^ 2 - 2 * v.im * b.im)
    convert hd using 1
    · ext x; simp only [Pi.sub_apply, Pi.mul_apply, id]
    · simp only [id]; ring
  · rw [him_fn]
    have hd := ((((hasDerivAt_id v.im).mul (hasDerivAt_id v.im)).const_mul a).sub
      ((hasDerivAt_id v.im).const_mul (2 * b.im))).add_const
      (a * v.re ^ 2 - 2 * v.re * b.re)
    convert hd using 1
    · ext x; simp only [Pi.sub_apply, Pi.mul_apply, id]
    · simp only [id]; ring

/-- Two-way $v$-stationarity equivalence: when `denomPow1 ≠ 0`, both real and imaginary partial
derivatives of `quadTransformObj1` with respect to $v$ vanish if and only if
$v = \text{bcdUpdateV}$. -/
theorem hasDerivAt_quadTransformObj1_v_iff_eq_bcdUpdateV {N₁ N₂ : ℕ} {P : SystemParams}
    {C : Case1Channels N₁ N₂} {v : ℂ} {φU : Fin N₁ → ℝ} {φD : Fin N₂ → ℝ}
    (hden : denomPow1 P C (phaseVec φU) (phaseVec φD) ≠ 0) :
    (HasDerivAt (fun t : ℝ ↦ quadTransformObj1 P C ((t : ℂ) + (v.im : ℂ) * Complex.I) φU φD)
        0 v.re ∧
      HasDerivAt (fun t : ℝ ↦ quadTransformObj1 P C ((v.re : ℂ) + (t : ℂ) * Complex.I) φU φD)
        0 v.im) ↔
      v = bcdUpdateV P C φU φD := by
  have hv_re_im := hasDerivAt_quadTransformObj1_v_re_im P C v φU φD
  set a := denomPow1 P C (phaseVec φU) (phaseVec φD)
  set b := numerAmp1 C (phaseVec φU) (phaseVec φD)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  constructor
  · rintro ⟨hre, him⟩
    have hre0 : 2 * (a * v.re - b.re) = 0 := hv_re_im.1.unique hre
    have him0 : 2 * (a * v.im - b.im) = 0 := hv_re_im.2.unique him
    rw [bcdUpdateV_def]
    apply eq_div_of_mul_eq haC
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      linarith
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith
  · intro hv
    have hv' : v = b / (a : ℂ) := by rw [hv, bcdUpdateV_def]
    have hre0 : 2 * (a * v.re - b.re) = 0 := by
      rw [hv', div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
      field_simp [hden]
      ring
    have him0 : 2 * (a * v.im - b.im) = 0 := by
      rw [hv', div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      field_simp [hden]
      ring
    exact ⟨by simpa only [hre0] using hv_re_im.1, by simpa only [him0] using hv_re_im.2⟩

private theorem slice_kkt_three_way_iff {f : ℝ → ℂ} {g L : ℝ → ℝ} {vStar : ℂ} {t₀ : ℝ}
    (hf : DifferentiableAt ℝ f t₀) (hg : DifferentiableAt ℝ g t₀)
    (hv : vStar = f t₀ / (g t₀ : ℂ)) (hf0 : f t₀ ≠ 0) (hg0 : 0 < g t₀)
    (hL : ∀ t, f t ≠ 0 → 0 < g t → L t = (‖f t‖ ^ 2 / g t)⁻¹) :
    (HasDerivAt (fun t ↦ Optimization.complexQuadraticTransform f g vStar t) 0 t₀ ↔
      HasDerivAt (fun t ↦ ‖f t‖ ^ 2 / g t) 0 t₀) ∧
    (HasDerivAt (fun t ↦ ‖f t‖ ^ 2 / g t) 0 t₀ ↔ HasDerivAt L 0 t₀) := by
  have hqt : DifferentiableAt ℝ
      (fun t ↦ Optimization.complexQuadraticTransform f g vStar t) t₀ := by
    have hre : DifferentiableAt ℝ (fun t ↦ (star vStar * f t).re) t₀ :=
      Complex.reCLM.differentiableAt.comp t₀ (hf.const_mul (star vStar))
    have hfn : (fun t ↦ Optimization.complexQuadraticTransform f g vStar t) =
        fun t ↦ ‖vStar‖ ^ 2 * g t - 2 * (star vStar * f t).re := rfl
    rw [hfn]
    exact (hg.const_mul _).sub (hre.const_mul 2)
  have hqt' : HasDerivAt (fun t ↦ Optimization.complexQuadraticTransform f g (f t₀ / (g t₀ : ℂ)) t)
      (deriv (fun t ↦ Optimization.complexQuadraticTransform f g vStar t) t₀) t₀ := by
    rw [← hv]
    exact hqt.hasDerivAt
  have htr := hasDerivAt_qt_kkt_transfer hf.hasDerivAt hg.hasDerivAt hqt' hf0 hg0 hL
  set d := deriv (fun t ↦ Optimization.complexQuadraticTransform f g vStar t) t₀
  have hfrac_pos : 0 < ‖f t₀‖ ^ 2 / g t₀ :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hf0)) hg0
  constructor
  · constructor
    · intro h0
      have hd0 : d = 0 := (h0.unique hqt.hasDerivAt).symm
      simpa only [hd0, neg_zero] using htr.1
    · intro hfrac0
      have hneg0 : -d = 0 := htr.1.unique hfrac0
      have hd0 : d = 0 := by linarith
      rw [← hd0]
      exact hqt.hasDerivAt
  · constructor
    · intro hfrac0
      have hneg0 : -d = 0 := htr.1.unique hfrac0
      have hd0 : d = 0 := by linarith
      simpa only [hd0, zero_div] using htr.2
    · intro hL0
      have hdiv0 : d / (‖f t₀‖ ^ 2 / g t₀) ^ 2 = 0 := htr.2.unique hL0
      have hd0 : d = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right
        (pow_ne_zero 2 hfrac_pos.ne')
      simpa only [hd0, neg_zero] using htr.1

/-- **Two-way Shen--Yu KKT equivalence between Eqs. (28), (27), and (26)**
(`\label{trans_prob}`, Section IV-B `manuscript.tex:641`).
For any phase pair `(φUStar, φDStar)` with non-vanishing `numerAmp1` and optimal auxiliary variable
`vStar = bcdUpdateV P C φUStar φDStar`:
1. Both real and imaginary partial derivatives of `quadTransformObj1` with respect to `v` vanish at
   `vStar`;
2. Every coordinate partial derivative of `quadTransformObj1` vanishes at `(φUStar, φDStar)` if and
   only if every coordinate partial derivative of `‖numerAmp1‖ ^ 2 / denomPow1` vanishes there, if
   and only if every coordinate partial derivative of the reduced power objective `L1` vanishes
   there. -/
theorem kkt_equiv_quadTransform_frac_L1 {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {φUStar : Fin N₁ → ℝ} {φDStar : Fin N₂ → ℝ}
    (hnum : numerAmp1 C (phaseVec φUStar) (phaseVec φDStar) ≠ 0) :
    let vStar := bcdUpdateV P C φUStar φDStar
    HasDerivAt (fun t : ℝ ↦
        quadTransformObj1 P C ((t : ℂ) + (vStar.im : ℂ) * Complex.I) φUStar φDStar)
      0 vStar.re ∧
    HasDerivAt (fun t : ℝ ↦
        quadTransformObj1 P C ((vStar.re : ℂ) + (t : ℂ) * Complex.I) φUStar φDStar)
      0 vStar.im ∧
    (((∀ n : Fin N₁,
        HasDerivAt (fun t ↦ quadTransformObj1 P C vStar (Function.update φUStar n t) φDStar)
          0 (φUStar n)) ∧
      (∀ n : Fin N₂,
        HasDerivAt (fun t ↦ quadTransformObj1 P C vStar φUStar (Function.update φDStar n t))
          0 (φDStar n))) ↔
      ((∀ n : Fin N₁,
        HasDerivAt (fun t ↦
          ‖numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)‖ ^ 2 /
            denomPow1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
          0 (φUStar n)) ∧
      (∀ n : Fin N₂,
        HasDerivAt (fun t ↦
          ‖numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))‖ ^ 2 /
            denomPow1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
          0 (φDStar n)))) ∧
    (((∀ n : Fin N₁,
        HasDerivAt (fun t ↦
          ‖numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)‖ ^ 2 /
            denomPow1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
          0 (φUStar n)) ∧
      (∀ n : Fin N₂,
        HasDerivAt (fun t ↦
          ‖numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))‖ ^ 2 /
            denomPow1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
          0 (φDStar n))) ↔
      ((∀ n : Fin N₁,
        HasDerivAt (fun t ↦ L1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
          0 (φUStar n)) ∧
      (∀ n : Fin N₂,
        HasDerivAt (fun t ↦ L1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
          0 (φDStar n)))) := by
  intro vStar
  have hden0 : 0 < denomPow1 P C (phaseVec φUStar) (phaseVec φDStar) :=
    denomPow1_pos_of_numerAmp1_ne_zero P C hnum
  have hv_stat := (hasDerivAt_quadTransformObj1_v_iff_eq_bcdUpdateV hden0.ne').mpr rfl
  have hU_equiv : ∀ n : Fin N₁,
      (HasDerivAt (fun t ↦ quadTransformObj1 P C vStar (Function.update φUStar n t) φDStar)
          0 (φUStar n) ↔
        HasDerivAt (fun t ↦
          ‖numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)‖ ^ 2 /
            denomPow1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
          0 (φUStar n)) ∧
      (HasDerivAt (fun t ↦
          ‖numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)‖ ^ 2 /
            denomPow1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
          0 (φUStar n) ↔
        HasDerivAt (fun t ↦ L1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
          0 (φUStar n)) := by
    intro n
    have hfU : DifferentiableAt ℝ
        (fun t ↦ numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
        (φUStar n) := by
      have hfn : (fun t ↦ numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)) =
          fun t ↦ (C.hDA + star C.gDA ⬝ᵥ phaseVec φDStar) *
            (C.hAU + star C.fAU ⬝ᵥ phaseVec (Function.update φUStar n t)) := by
        ext t; rw [numerAmp1_def]
      rw [hfn]
      exact (((hasDerivAt_star_dotProduct_update C.fAU φUStar n).const_add C.hAU).const_mul
        _).differentiableAt
    have h1U : DifferentiableAt ℝ
        (fun t ↦ 1 * denomPow1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar) -
          2 * (1 * numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)).re)
        (φUStar n) := by
      simpa [quadTransformObj1_eq] using
        (hasDerivAt_quadTransformObj1_coordU P C 1 φUStar φDStar n).differentiableAt
    have hgU : DifferentiableAt ℝ
        (fun t ↦ denomPow1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
        (φUStar n) := by
      have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (φUStar n)
        hfU.hasDerivAt).differentiableAt
      have heq : (fun t ↦ denomPow1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)) =
          fun t ↦ (1 * denomPow1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar) -
            2 * (1 * numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)).re) +
            2 * (numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)).re := by
        ext t; simp
      rw [heq]
      exact h1U.add (hre.const_mul 2)
    simp_rw [quadTransformObj1_def]
    exact slice_kkt_three_way_iff hfU hgU
      (by dsimp only [vStar]; rw [Function.update_eq_self, bcdUpdateV_def])
      (by rw [Function.update_eq_self]; exact hnum)
      (by rw [Function.update_eq_self]; exact hden0)
      (fun t hft _ ↦ by
        rcases (numerAmp1_ne_zero_iff C _ _).mp hft with ⟨hUt, hDt⟩
        rw [fracObj1_eq_inv_L1 (P := P) hUt hDt, inv_inv])
  have hD_equiv : ∀ n : Fin N₂,
      (HasDerivAt (fun t ↦ quadTransformObj1 P C vStar φUStar (Function.update φDStar n t))
          0 (φDStar n) ↔
        HasDerivAt (fun t ↦
          ‖numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))‖ ^ 2 /
            denomPow1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
          0 (φDStar n)) ∧
      (HasDerivAt (fun t ↦
          ‖numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))‖ ^ 2 /
            denomPow1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
          0 (φDStar n) ↔
        HasDerivAt (fun t ↦ L1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
          0 (φDStar n)) := by
    intro n
    have hfD : DifferentiableAt ℝ
        (fun t ↦ numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
        (φDStar n) := by
      have hfn : (fun t ↦ numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))) =
          fun t ↦ (C.hDA + star C.gDA ⬝ᵥ phaseVec (Function.update φDStar n t)) *
            (C.hAU + star C.fAU ⬝ᵥ phaseVec φUStar) := by
        ext t; rw [numerAmp1_def]
      rw [hfn]
      exact (((hasDerivAt_star_dotProduct_update C.gDA φDStar n).const_add C.hDA).mul_const
        _).differentiableAt
    have h1D : DifferentiableAt ℝ
        (fun t ↦ 1 * denomPow1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)) -
          2 * (1 * numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))).re)
        (φDStar n) := by
      simpa [quadTransformObj1_eq] using
        (hasDerivAt_quadTransformObj1_coordD P C 1 φUStar φDStar n).differentiableAt
    have hgD : DifferentiableAt ℝ
        (fun t ↦ denomPow1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
        (φDStar n) := by
      have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (φDStar n)
        hfD.hasDerivAt).differentiableAt
      have heq : (fun t ↦ denomPow1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))) =
          fun t ↦ (1 * denomPow1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)) -
            2 * (1 * numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))).re) +
            2 * (numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))).re := by
        ext t; simp
      rw [heq]
      exact h1D.add (hre.const_mul 2)
    simp_rw [quadTransformObj1_def]
    exact slice_kkt_three_way_iff hfD hgD
      (by dsimp only [vStar]; rw [Function.update_eq_self, bcdUpdateV_def])
      (by rw [Function.update_eq_self]; exact hnum)
      (by rw [Function.update_eq_self]; exact hden0)
      (fun t hft _ ↦ by
        rcases (numerAmp1_ne_zero_iff C _ _).mp hft with ⟨hUt, hDt⟩
        rw [fracObj1_eq_inv_L1 (P := P) hUt hDt, inv_inv])
  refine ⟨hv_stat.1, hv_stat.2, ?_, ?_⟩
  · constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨fun n ↦ (hU_equiv n).1.mp (h1 n), fun n ↦ (hD_equiv n).1.mp (h2 n)⟩
    · exact ⟨fun n ↦ (hU_equiv n).1.mpr (h1 n), fun n ↦ (hD_equiv n).1.mpr (h2 n)⟩
  · constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨fun n ↦ (hU_equiv n).2.mp (h1 n), fun n ↦ (hD_equiv n).2.mp (h2 n)⟩
    · exact ⟨fun n ↦ (hU_equiv n).2.mpr (h1 n), fun n ↦ (hD_equiv n).2.mpr (h2 n)⟩

/-! ### Concrete $N_1 = N_2 = 2$ Non-Vacuity Witnesses -/

/-- Strong-direct-link non-degenerate $N_1 = N_2 = 2$ Case 1 channel realization:
$h_{AU} = h_{DA} = 2$, $g = 0$, $\mathbf{f}_{IU} = \mathbf{g}_{IA} = [1, 1]$,
$\mathbf{f}_{AI} = \mathbf{g}_{DI} = [1/2, 1/2]$, and $\mathbf{f}_{DI} = \mathbf{g}_{IU} = [0, 0]$.
Since $|h_{AU}| = 2 > 1 = \sum_i |f_{AU,i}|$ and $|h_{DA}| = 2 > 1 = \sum_i |g_{DA,i}|$,
both channel gains stay strictly positive over the entire torus $(S^1)^2 \times (S^1)^2$. -/
noncomputable def strongDirectChannels : Case1Channels 2 2 where
  hAU := 2
  hDA := 2
  g := 0
  fIU := ![1, 1]
  fAI := ![(1 / 2 : ℂ), (1 / 2 : ℂ)]
  fDI := 0
  gIA := ![1, 1]
  gDI := ![(1 / 2 : ℂ), (1 / 2 : ℂ)]
  gIU := 0

/-- Joint non-vacuity witness for `theorem4_quadratic_transform`'s global positivity hypothesis:
on `strongDirectChannels` ($N_1 = N_2 = 2$), `0 < denomPow1 P strongDirectChannels (phaseVec φU)
(phaseVec φD)` holds for EVERY pair `(φU, φD)` and every `P : SystemParams`. -/
theorem strongDirect_denomPow1_pos (P : SystemParams) (φU φD : Fin 2 → ℝ) :
    0 < denomPow1 P strongDirectChannels (phaseVec φU) (phaseVec φD) := by
  have hnorm_f : ‖star strongDirectChannels.fAU ⬝ᵥ phaseVec φU‖ ≤ 1 := by
    calc
      ‖star strongDirectChannels.fAU ⬝ᵥ phaseVec φU‖
        = ‖∑ i : Fin 2, star (strongDirectChannels.fAU i) * phaseVec φU i‖ := rfl
      _ ≤ ∑ i : Fin 2, ‖star (strongDirectChannels.fAU i) * phaseVec φU i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 2, ‖strongDirectChannels.fAU i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_star, isUnitModulus_phaseVec φU i, mul_one]
      _ = 1 := by
          simp only [Fin.sum_univ_two, Case1Channels.fAU_def, strongDirectChannels,
            cascadedChannel_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_one, one_mul]
          norm_num
  have hlt_f : ‖star strongDirectChannels.fAU ⬝ᵥ phaseVec φU‖ < ‖strongDirectChannels.hAU‖ := by
    have hh : ‖strongDirectChannels.hAU‖ = 2 := by simp [strongDirectChannels]
    linarith
  have hne : strongDirectChannels.hAU + star strongDirectChannels.fAU ⬝ᵥ phaseVec φU ≠ 0 := by
    intro h0
    have hnorm0 : ‖strongDirectChannels.hAU + star strongDirectChannels.fAU ⬝ᵥ phaseVec φU‖ = 0 :=
      by rw [h0, norm_zero]
    have hsub := norm_sub_le_norm_add strongDirectChannels.hAU
      (star strongDirectChannels.fAU ⬝ᵥ phaseVec φU)
    linarith
  have hlamU : 0 < strongDirectChannels.lambdaU (phaseVec φU) := by
    rw [Case1Channels.lambdaU_def]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact denomPow1_pos_of_lambdaU_pos P strongDirectChannels _ hlamU

/-- Explicit $N_1 = N_2 = 2$ non-vacuity witness for `bcdSweep_fixedPoint_kkt_L1`:
under unit system parameters and `strongDirectChannels`, `(1/2, 0, 0)` is an exact fixed point
of `bcdSweep` with `numerAmp1 = 9 ≠ 0` and positive coordinate coefficients `coeffBarBU = coeffBarBD
= 7/16 > 0` (so `bcdSweep_fixedPoint_kkt_L1` and `kkt_equiv_quadTransform_frac_L1` apply
non-vacuously). -/
theorem strongDirect_bcd_fixedPoint :
    let P : SystemParams := {
      κU := 1, κA := 1, σASq := 1, σDSq := 1, γA := 1, γD := 1
      κU_pos := zero_lt_one, κA_pos := zero_lt_one, σASq_pos := zero_lt_one,
      σDSq_pos := zero_lt_one, γA_pos := zero_lt_one, γD_pos := zero_lt_one }
    let C := strongDirectChannels
    let vStar : ℂ := (1 / 2 : ℂ)
    let φUStar : Fin 2 → ℝ := 0
    let φDStar : Fin 2 → ℝ := 0
    bcdSweep P C (vStar, φUStar, φDStar) = (vStar, φUStar, φDStar) ∧
      numerAmp1 C (phaseVec φUStar) (phaseVec φDStar) ≠ 0 ∧
      (∀ n : Fin 2, coeffBarBU P C vStar (phaseVec φUStar) (phaseVec φDStar) n = (7 / 16 : ℂ)) ∧
      (∀ n : Fin 2, coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φDStar) n = (7 / 16 : ℂ)) := by
  dsimp only
  let P : SystemParams := {
    κU := 1, κA := 1, σASq := 1, σDSq := 1, γA := 1, γD := 1
    κU_pos := zero_lt_one, κA_pos := zero_lt_one, σASq_pos := zero_lt_one,
    σDSq_pos := zero_lt_one, γA_pos := zero_lt_one, γD_pos := zero_lt_one }
  have hψ0 : ∀ {m : ℕ}, phaseVec (0 : Fin m → ℝ) = fun _ ↦ 1 := by
    intro m; ext i; simp [phaseVec_apply]
  have hden : denomPow1 P strongDirectChannels (phaseVec (0 : Fin 2 → ℝ))
      (phaseVec (0 : Fin 2 → ℝ)) = 18 := by
    rw [denomPow1_def, γBar1_def, γBar2_def, γBar3_def, Case1Channels.lambdaU_def,
      Case1Channels.lambdaD_def, Case1Channels.lambdaDU_def, hψ0]
    simp only [strongDirectChannels, Case1Channels.fAU_def, Case1Channels.gDA_def,
      Case1Channels.fDU_def, Case1Channels.gDU_def, dotProduct, Fin.sum_univ_two, mul_one,
      zero_add, P]
    norm_num
  have hnum : numerAmp1 strongDirectChannels (phaseVec (0 : Fin 2 → ℝ))
      (phaseVec (0 : Fin 2 → ℝ)) = 9 := by
    rw [numerAmp1_def, hψ0]
    simp only [strongDirectChannels, Case1Channels.fAU_def, Case1Channels.gDA_def, dotProduct,
      Fin.sum_univ_two, mul_one]
    norm_num
  have hv : bcdUpdateV P strongDirectChannels (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) = (1 / 2 : ℂ) := by
    rw [bcdUpdateV_def, hnum, hden]
    norm_num
  have hBU : ∀ n : Fin 2, coeffBarBU P strongDirectChannels (1 / 2 : ℂ)
      (phaseVec (0 : Fin 2 → ℝ)) (phaseVec (0 : Fin 2 → ℝ)) n = (7 / 16 : ℂ) := by
    intro n
    rw [coeffBarBU_def, hψ0]
    fin_cases n <;>
    · simp only [matrixAU_apply, vecBU_apply, γBar1_def, γBar2_def, strongDirectChannels,
        Case1Channels.fAU_def, Case1Channels.gDA_def, Case1Channels.fDU_def, Case1Channels.gDU_def,
        cascadedChannel_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply, star_one, star_zero, one_mul, mul_one, zero_add, P]
      norm_num
  have hBD : ∀ n : Fin 2, coeffBarBD P strongDirectChannels (1 / 2 : ℂ)
      (phaseVec (0 : Fin 2 → ℝ)) (phaseVec (0 : Fin 2 → ℝ)) n = (7 / 16 : ℂ) := by
    intro n
    rw [coeffBarBD_def, hψ0]
    fin_cases n <;>
    · simp only [matrixAD_apply, vecBD_apply, γBar1_def, γBar3_def, strongDirectChannels,
        Case1Channels.fAU_def, Case1Channels.gDA_def, Case1Channels.fDU_def, Case1Channels.gDU_def,
        cascadedChannel_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply, star_one, star_zero, one_mul, zero_mul, mul_one,
        zero_add, P]
      norm_num
  have harg716 : Complex.arg (7 / 16 : ℂ) = 0 := by
    rw [show (7 / 16 : ℂ) = ((7 / 16 : ℝ) : ℂ) by norm_num,
      Complex.arg_ofReal_of_nonneg (by norm_num)]
  have hU_sweep : bcdSweepPhiU P strongDirectChannels
      (1 / 2 : ℂ) (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) = 0 := by
    rw [bcdSweepPhiU_def, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]
    have h0 : bcdUpdatePhiUCoord P strongDirectChannels (1 / 2 : ℂ)
        (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 0 = 0 := by
      rw [bcdUpdatePhiUCoord_def, hBU 0, harg716]
      ext i; fin_cases i <;> rfl
    rw [h0]
    have h1 : bcdUpdatePhiUCoord P strongDirectChannels (1 / 2 : ℂ)
        (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 1 = 0 := by
      rw [bcdUpdatePhiUCoord_def, hBU 1, harg716]
      ext i; fin_cases i <;> rfl
    exact h1
  have hD_sweep : bcdSweepPhiD P strongDirectChannels
      (1 / 2 : ℂ) (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) = 0 := by
    rw [bcdSweepPhiD_def, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]
    have h0 : bcdUpdatePhiDCoord P strongDirectChannels (1 / 2 : ℂ)
        (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 0 = 0 := by
      rw [bcdUpdatePhiDCoord_def, hBD 0, harg716]
      ext i; fin_cases i <;> rfl
    rw [h0]
    have h1 : bcdUpdatePhiDCoord P strongDirectChannels (1 / 2 : ℂ)
        (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 1 = 0 := by
      rw [bcdUpdatePhiDCoord_def, hBD 1, harg716]
      ext i; fin_cases i <;> rfl
    exact h1
  refine ⟨?_, ?_, hBU, hBD⟩
  · rw [bcdSweep_def]
    dsimp only
    rw [hv, hU_sweep, hD_sweep]
  · rw [hnum]; norm_num

end Papers.arxiv_2012_07218
