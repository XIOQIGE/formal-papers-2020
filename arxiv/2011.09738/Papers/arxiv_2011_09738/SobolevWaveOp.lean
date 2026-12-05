module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Localised time-periodic
   solutions of discrete nonlinear Klein-Gordon systems with convex on-site potentials",
   arXiv:2011.09738 (v1), https://arxiv.org/abs/2011.09738v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09738.PeriodicHilbert
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic `H^2` Sobolev Space `X^2` and Bounded Linear Wave Inverse `M^{-1}`

This module formalizes the periodic `H^2` Hilbert space `X^2` (`ZeroMeanPeriodicH2`,
`main.tex:175-188`), its Parseval norm expansion `fourier_normX2Sq` (`eq:norml2`), the continuous
embedding `‖q‖_{X^0}^2 ≤ ‖q‖_{X^2}^2`, the linear discrete Klein-Gordon wave operator
`M : X^2 →L[ℝ] X^0` (`linearWaveOp`, `main.tex:212-215`), and its bounded two-sided inverse
`M^{-1} : X^0 →L[ℝ] X^2` (`linearWaveOpInv`) with operator norm bound `eq:boundL`
(`main.tex:233-257`) from Dirk Hennig, *Localised time-periodic solutions of discrete nonlinear
Klein-Gordon systems with convex on-site potentials* (`arXiv:2011.09738v1`).

All declarations live strictly inside `namespace Papers.arxiv_2011_09738`.
-/

namespace Papers.arxiv_2011_09738

open Real Complex Filter Topology ENNReal MeasureTheory
open scoped NNReal ComplexConjugate InnerProductSpace

noncomputable section

public section

/-! ### 1. Sobolev Space `X^2` (`ZeroMeanPeriodicH2 Ω`, `eq:norml2`) -/

private lemma fourierAnalysis_zero {Ω : ℝ} (i : ℕ+ ⊕ ℕ+) :
    fourierAnalysis Ω 0 i = 0 := by
  by_cases hΩ : 0 < Ω
  · rw [← fourierEquivX0_apply hΩ, map_zero, lp.coeFn_zero, Pi.zero_apply]
  · exact fourierAnalysis_of_nonpos hΩ 0 i

private lemma fourierAnalysis_add {Ω : ℝ} (a b : ZeroMeanPeriodicL2 Ω) (i : ℕ+ ⊕ ℕ+) :
    fourierAnalysis Ω (a + b) i = fourierAnalysis Ω a i + fourierAnalysis Ω b i := by
  by_cases hΩ : 0 < Ω
  · rw [← fourierEquivX0_apply hΩ, ← fourierEquivX0_apply hΩ, ← fourierEquivX0_apply hΩ,
      map_add, lp.coeFn_add, Pi.add_apply]
  · simp [fourierAnalysis_of_nonpos hΩ]

private lemma fourierAnalysis_neg {Ω : ℝ} (a : ZeroMeanPeriodicL2 Ω) (i : ℕ+ ⊕ ℕ+) :
    fourierAnalysis Ω (-a) i = -fourierAnalysis Ω a i := by
  by_cases hΩ : 0 < Ω
  · rw [← fourierEquivX0_apply hΩ, ← fourierEquivX0_apply hΩ,
      map_neg, lp.coeFn_neg, Pi.neg_apply]
  · simp [fourierAnalysis_of_nonpos hΩ]

private lemma fourierAnalysis_sub {Ω : ℝ} (a b : ZeroMeanPeriodicL2 Ω) (i : ℕ+ ⊕ ℕ+) :
    fourierAnalysis Ω (a - b) i = fourierAnalysis Ω a i - fourierAnalysis Ω b i := by
  by_cases hΩ : 0 < Ω
  · rw [← fourierEquivX0_apply hΩ, ← fourierEquivX0_apply hΩ, ← fourierEquivX0_apply hΩ,
      map_sub, lp.coeFn_sub, Pi.sub_apply]
  · simp [fourierAnalysis_of_nonpos hΩ]

private lemma fourierAnalysis_smul {Ω : ℝ} (r : ℝ) (a : ZeroMeanPeriodicL2 Ω)
    (i : ℕ+ ⊕ ℕ+) :
    fourierAnalysis Ω (r • a) i = r • fourierAnalysis Ω a i := by
  by_cases hΩ : 0 < Ω
  · rw [← fourierEquivX0_apply hΩ, ← fourierEquivX0_apply hΩ,
      map_smul, lp.coeFn_smul, Pi.smul_apply]
  · simp [fourierAnalysis_of_nonpos hΩ]

/-- Periodic `H^2` Hilbert space `X^2 = {q ∈ H^2_{per}((0, T); ℓ^2) : D^{α ≤ 2} q ∈ X^0}`
(`main.tex:175-188`), represented by `(val, deriv1, deriv2) ∈ (X^0)^3` obeying the exact
Fourier weak-derivative relations. -/
@[ext]
structure ZeroMeanPeriodicH2 (Ω : ℝ) where
  /-- Underlying `X^0` function `q`. -/
  val : ZeroMeanPeriodicL2 Ω
  /-- Weak first time derivative `Dq ∈ X^0`. -/
  deriv1 : ZeroMeanPeriodicL2 Ω
  /-- Weak second time derivative `D^2 q ∈ X^0`. -/
  deriv2 : ZeroMeanPeriodicL2 Ω
  /-- Cosine/sine Fourier relation for the weak first derivative. -/
  fourier_deriv1 : ∀ m : ℕ+,
    fourierAnalysis Ω deriv1 (Sum.inl m) =
      (Ω * (m : ℝ)) • fourierAnalysis Ω val (Sum.inr m) ∧
    fourierAnalysis Ω deriv1 (Sum.inr m) =
      -(Ω * (m : ℝ)) • fourierAnalysis Ω val (Sum.inl m)
  /-- Cosine/sine Fourier relation for the weak second derivative. -/
  fourier_deriv2 : ∀ m : ℕ+,
    fourierAnalysis Ω deriv2 (Sum.inl m) =
      -(Ω * (m : ℝ)) ^ 2 • fourierAnalysis Ω val (Sum.inl m) ∧
    fourierAnalysis Ω deriv2 (Sum.inr m) =
      -(Ω * (m : ℝ)) ^ 2 • fourierAnalysis Ω val (Sum.inr m)

/-- Additive commutative group structure on `ZeroMeanPeriodicH2 Ω`. -/
@[instance_reducible, expose]
def h2AddCommGroup (Ω : ℝ) : AddCommGroup (ZeroMeanPeriodicH2 Ω) where
  zero :=
    { val := 0
      deriv1 := 0
      deriv2 := 0
      fourier_deriv1 := fun _ => by simp [fourierAnalysis_zero]
      fourier_deriv2 := fun _ => by simp [fourierAnalysis_zero] }
  add u v :=
    { val := u.val + v.val
      deriv1 := u.deriv1 + v.deriv1
      deriv2 := u.deriv2 + v.deriv2
      fourier_deriv1 := fun m => by
        simp only [fourierAnalysis_add]
        exact ⟨by rw [(u.fourier_deriv1 m).1, (v.fourier_deriv1 m).1, smul_add],
          by rw [(u.fourier_deriv1 m).2, (v.fourier_deriv1 m).2, smul_add]⟩
      fourier_deriv2 := fun m => by
        simp only [fourierAnalysis_add]
        exact ⟨by rw [(u.fourier_deriv2 m).1, (v.fourier_deriv2 m).1, smul_add],
          by rw [(u.fourier_deriv2 m).2, (v.fourier_deriv2 m).2, smul_add]⟩ }
  neg u :=
    { val := -u.val
      deriv1 := -u.deriv1
      deriv2 := -u.deriv2
      fourier_deriv1 := fun m => by
        simp only [fourierAnalysis_neg]
        exact ⟨by rw [(u.fourier_deriv1 m).1, smul_neg],
          by rw [(u.fourier_deriv1 m).2, smul_neg]⟩
      fourier_deriv2 := fun m => by
        simp only [fourierAnalysis_neg]
        exact ⟨by rw [(u.fourier_deriv2 m).1, smul_neg],
          by rw [(u.fourier_deriv2 m).2, smul_neg]⟩ }
  sub u v :=
    { val := u.val - v.val
      deriv1 := u.deriv1 - v.deriv1
      deriv2 := u.deriv2 - v.deriv2
      fourier_deriv1 := fun m => by
        simp only [fourierAnalysis_sub]
        exact ⟨by rw [(u.fourier_deriv1 m).1, (v.fourier_deriv1 m).1, smul_sub],
          by rw [(u.fourier_deriv1 m).2, (v.fourier_deriv1 m).2, smul_sub]⟩
      fourier_deriv2 := fun m => by
        simp only [fourierAnalysis_sub]
        exact ⟨by rw [(u.fourier_deriv2 m).1, (v.fourier_deriv2 m).1, smul_sub],
          by rw [(u.fourier_deriv2 m).2, (v.fourier_deriv2 m).2, smul_sub]⟩ }
  nsmul n u :=
    { val := n • u.val
      deriv1 := n • u.deriv1
      deriv2 := n • u.deriv2
      fourier_deriv1 := fun m => by
        simp only [← Nat.cast_smul_eq_nsmul ℝ, fourierAnalysis_smul]
        exact ⟨by rw [(u.fourier_deriv1 m).1, smul_comm],
          by rw [(u.fourier_deriv1 m).2, smul_comm]⟩
      fourier_deriv2 := fun m => by
        simp only [← Nat.cast_smul_eq_nsmul ℝ, fourierAnalysis_smul]
        exact ⟨by rw [(u.fourier_deriv2 m).1, smul_comm],
          by rw [(u.fourier_deriv2 m).2, smul_comm]⟩ }
  zsmul n u :=
    { val := n • u.val
      deriv1 := n • u.deriv1
      deriv2 := n • u.deriv2
      fourier_deriv1 := fun m => by
        simp only [← Int.cast_smul_eq_zsmul ℝ, fourierAnalysis_smul]
        exact ⟨by rw [(u.fourier_deriv1 m).1, smul_comm],
          by rw [(u.fourier_deriv1 m).2, smul_comm]⟩
      fourier_deriv2 := fun m => by
        simp only [← Int.cast_smul_eq_zsmul ℝ, fourierAnalysis_smul]
        exact ⟨by rw [(u.fourier_deriv2 m).1, smul_comm],
          by rw [(u.fourier_deriv2 m).2, smul_comm]⟩ }
  nsmul_zero u := ZeroMeanPeriodicH2.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n u := ZeroMeanPeriodicH2.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' u := ZeroMeanPeriodicH2.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n u :=
    ZeroMeanPeriodicH2.ext (SubNegMonoid.zsmul_succ' n u.val)
      (SubNegMonoid.zsmul_succ' n u.deriv1) (SubNegMonoid.zsmul_succ' n u.deriv2)
  zsmul_neg' n u :=
    ZeroMeanPeriodicH2.ext (SubNegMonoid.zsmul_neg' n u.val)
      (SubNegMonoid.zsmul_neg' n u.deriv1) (SubNegMonoid.zsmul_neg' n u.deriv2)
  add_assoc u v w := ZeroMeanPeriodicH2.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add u := ZeroMeanPeriodicH2.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero u := ZeroMeanPeriodicH2.ext (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel u :=
    ZeroMeanPeriodicH2.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm u v := ZeroMeanPeriodicH2.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg u v :=
    ZeroMeanPeriodicH2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

/-- Real vector-space structure on `ZeroMeanPeriodicH2 Ω`. -/
@[instance_reducible, expose]
def h2Module (Ω : ℝ) :
    @Module ℝ (ZeroMeanPeriodicH2 Ω) Real.semiring (h2AddCommGroup Ω).toAddCommMonoid :=
  let _ := h2AddCommGroup Ω
  { smul := fun r u =>
      { val := r • u.val
        deriv1 := r • u.deriv1
        deriv2 := r • u.deriv2
        fourier_deriv1 := fun m => by
          simp only [fourierAnalysis_smul]
          exact ⟨by rw [(u.fourier_deriv1 m).1, smul_comm],
            by rw [(u.fourier_deriv1 m).2, smul_comm]⟩
        fourier_deriv2 := fun m => by
          simp only [fourierAnalysis_smul]
          exact ⟨by rw [(u.fourier_deriv2 m).1, smul_comm],
            by rw [(u.fourier_deriv2 m).2, smul_comm]⟩ }
    one_smul := fun u => ZeroMeanPeriodicH2.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
    mul_smul := fun r s u =>
      ZeroMeanPeriodicH2.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
    smul_zero := fun r => ZeroMeanPeriodicH2.ext (smul_zero _) (smul_zero _) (smul_zero _)
    smul_add := fun r u v =>
      ZeroMeanPeriodicH2.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
    add_smul := fun r s u =>
      ZeroMeanPeriodicH2.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
    zero_smul := fun u => ZeroMeanPeriodicH2.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _) }

/-- Real inner-product core on `ZeroMeanPeriodicH2 Ω` (`eq:norml2`). -/
@[instance_reducible, expose]
def h2Core (Ω : ℝ) :
    @InnerProductSpace.Core ℝ (ZeroMeanPeriodicH2 Ω) _ (h2AddCommGroup Ω) (h2Module Ω) :=
  let _ := h2AddCommGroup Ω
  let _ := h2Module Ω
  { inner := fun u v => ⟪u.val, v.val⟫_ℝ + ⟪u.deriv1, v.deriv1⟫_ℝ + ⟪u.deriv2, v.deriv2⟫_ℝ
    conj_inner_symm := fun x y => by simp [real_inner_comm]
    re_inner_nonneg := fun x => by
      simp only [RCLike.re_to_real]
      exact add_nonneg (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
        real_inner_self_nonneg
    add_left := fun x y z => by
      change ⟪x.val + y.val, z.val⟫_ℝ + ⟪x.deriv1 + y.deriv1, z.deriv1⟫_ℝ +
          ⟪x.deriv2 + y.deriv2, z.deriv2⟫_ℝ =
        (⟪x.val, z.val⟫_ℝ + ⟪x.deriv1, z.deriv1⟫_ℝ + ⟪x.deriv2, z.deriv2⟫_ℝ) +
          (⟪y.val, z.val⟫_ℝ + ⟪y.deriv1, z.deriv1⟫_ℝ + ⟪y.deriv2, z.deriv2⟫_ℝ)
      simp only [inner_add_left]
      ring
    smul_left := fun x y r => by
      change ⟪r • x.val, y.val⟫_ℝ + ⟪r • x.deriv1, y.deriv1⟫_ℝ + ⟪r • x.deriv2, y.deriv2⟫_ℝ =
        r * (⟪x.val, y.val⟫_ℝ + ⟪x.deriv1, y.deriv1⟫_ℝ + ⟪x.deriv2, y.deriv2⟫_ℝ)
      simp only [inner_smul_left, RCLike.conj_to_real]
      ring
    definite := fun x hx => by
      have hv0 : ⟪x.val, x.val⟫_ℝ = 0 := by
        linarith [real_inner_self_nonneg (x := x.val),
          real_inner_self_nonneg (x := x.deriv1), real_inner_self_nonneg (x := x.deriv2)]
      have hd1 : ⟪x.deriv1, x.deriv1⟫_ℝ = 0 := by
        linarith [real_inner_self_nonneg (x := x.val),
          real_inner_self_nonneg (x := x.deriv1), real_inner_self_nonneg (x := x.deriv2)]
      have hd2 : ⟪x.deriv2, x.deriv2⟫_ℝ = 0 := by
        linarith [real_inner_self_nonneg (x := x.val),
          real_inner_self_nonneg (x := x.deriv1), real_inner_self_nonneg (x := x.deriv2)]
      exact ZeroMeanPeriodicH2.ext
        (inner_self_eq_zero.mp hv0) (inner_self_eq_zero.mp hd1) (inner_self_eq_zero.mp hd2) }

@[instance_reducible]
instance instNormedAddCommGroupZeroMeanPeriodicH2 (Ω : ℝ) :
    NormedAddCommGroup (ZeroMeanPeriodicH2 Ω) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (ZeroMeanPeriodicH2 Ω) _
    (h2AddCommGroup Ω) (h2Module Ω) (h2Core Ω)

@[instance_reducible]
instance instInnerProductSpaceZeroMeanPeriodicH2 (Ω : ℝ) :
    InnerProductSpace ℝ (ZeroMeanPeriodicH2 Ω) where
  smul := (h2Module Ω).smul
  one_smul := (h2Module Ω).one_smul
  mul_smul := (h2Module Ω).mul_smul
  smul_zero := (h2Module Ω).smul_zero
  smul_add := (h2Module Ω).smul_add
  add_smul := (h2Module Ω).add_smul
  zero_smul := (h2Module Ω).zero_smul
  norm_smul_le r u := by
    have hnn : 0 ≤ ⟪u.val, u.val⟫_ℝ + ⟪u.deriv1, u.deriv1⟫_ℝ + ⟪u.deriv2, u.deriv2⟫_ℝ :=
      add_nonneg (add_nonneg real_inner_self_nonneg real_inner_self_nonneg) real_inner_self_nonneg
    change Real.sqrt (⟪r • u.val, r • u.val⟫_ℝ + ⟪r • u.deriv1, r • u.deriv1⟫_ℝ +
        ⟪r • u.deriv2, r • u.deriv2⟫_ℝ) ≤
      |r| * Real.sqrt (⟪u.val, u.val⟫_ℝ + ⟪u.deriv1, u.deriv1⟫_ℝ + ⟪u.deriv2, u.deriv2⟫_ℝ)
    have hid : ⟪r • u.val, r • u.val⟫_ℝ + ⟪r • u.deriv1, r • u.deriv1⟫_ℝ +
          ⟪r • u.deriv2, r • u.deriv2⟫_ℝ =
        r ^ 2 * (⟪u.val, u.val⟫_ℝ + ⟪u.deriv1, u.deriv1⟫_ℝ + ⟪u.deriv2, u.deriv2⟫_ℝ) := by
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    rw [hid, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
  inner u v := ⟪u.val, v.val⟫_ℝ + ⟪u.deriv1, v.deriv1⟫_ℝ + ⟪u.deriv2, v.deriv2⟫_ℝ
  norm_sq_eq_re_inner u := by
    have hnn : 0 ≤ ⟪u.val, u.val⟫_ℝ + ⟪u.deriv1, u.deriv1⟫_ℝ + ⟪u.deriv2, u.deriv2⟫_ℝ :=
      add_nonneg (add_nonneg real_inner_self_nonneg real_inner_self_nonneg) real_inner_self_nonneg
    change (Real.sqrt (⟪u.val, u.val⟫_ℝ + ⟪u.deriv1, u.deriv1⟫_ℝ +
        ⟪u.deriv2, u.deriv2⟫_ℝ)) ^ 2 =
      ⟪u.val, u.val⟫_ℝ + ⟪u.deriv1, u.deriv1⟫_ℝ + ⟪u.deriv2, u.deriv2⟫_ℝ
    exact Real.sq_sqrt hnn
  conj_inner_symm x y := by
    simp only [RCLike.conj_to_real]
    simp [real_inner_comm]
  add_left x y z := by
    change ⟪x.val + y.val, z.val⟫_ℝ + ⟪x.deriv1 + y.deriv1, z.deriv1⟫_ℝ +
        ⟪x.deriv2 + y.deriv2, z.deriv2⟫_ℝ =
      (⟪x.val, z.val⟫_ℝ + ⟪x.deriv1, z.deriv1⟫_ℝ + ⟪x.deriv2, z.deriv2⟫_ℝ) +
        (⟪y.val, z.val⟫_ℝ + ⟪y.deriv1, z.deriv1⟫_ℝ + ⟪y.deriv2, z.deriv2⟫_ℝ)
    simp only [inner_add_left]
    ring
  smul_left x y r := by
    change ⟪r • x.val, y.val⟫_ℝ + ⟪r • x.deriv1, y.deriv1⟫_ℝ + ⟪r • x.deriv2, y.deriv2⟫_ℝ =
      (starRingEnd ℝ) r * (⟪x.val, y.val⟫_ℝ + ⟪x.deriv1, y.deriv1⟫_ℝ + ⟪x.deriv2, y.deriv2⟫_ℝ)
    simp only [inner_smul_left, RCLike.conj_to_real]
    ring

@[simp] lemma zero_val (Ω : ℝ) : (0 : ZeroMeanPeriodicH2 Ω).val = 0 := rfl
@[simp] lemma zero_deriv1 (Ω : ℝ) : (0 : ZeroMeanPeriodicH2 Ω).deriv1 = 0 := rfl
@[simp] lemma zero_deriv2 (Ω : ℝ) : (0 : ZeroMeanPeriodicH2 Ω).deriv2 = 0 := rfl
@[simp] lemma add_val {Ω : ℝ} (u v : ZeroMeanPeriodicH2 Ω) : (u + v).val = u.val + v.val := rfl
@[simp] lemma add_deriv1 {Ω : ℝ} (u v : ZeroMeanPeriodicH2 Ω) :
    (u + v).deriv1 = u.deriv1 + v.deriv1 := rfl
@[simp] lemma add_deriv2 {Ω : ℝ} (u v : ZeroMeanPeriodicH2 Ω) :
    (u + v).deriv2 = u.deriv2 + v.deriv2 := rfl
@[simp] lemma sub_val {Ω : ℝ} (u v : ZeroMeanPeriodicH2 Ω) : (u - v).val = u.val - v.val := rfl
@[simp] lemma neg_val {Ω : ℝ} (u : ZeroMeanPeriodicH2 Ω) : (-u).val = -u.val := rfl
@[simp] lemma smul_val {Ω : ℝ} (r : ℝ) (u : ZeroMeanPeriodicH2 Ω) :
    (r • u).val = r • u.val := rfl
@[simp] lemma smul_deriv1 {Ω : ℝ} (r : ℝ) (u : ZeroMeanPeriodicH2 Ω) :
    (r • u).deriv1 = r • u.deriv1 := rfl
@[simp] lemma smul_deriv2 {Ω : ℝ} (r : ℝ) (u : ZeroMeanPeriodicH2 Ω) :
    (r • u).deriv2 = r • u.deriv2 := rfl

lemma h2_ext_val {Ω : ℝ} {hΩ : 0 < Ω} {u v : ZeroMeanPeriodicH2 Ω}
    (h : u.val = v.val) : u = v := by
  have h1 : u.deriv1 = v.deriv1 := by
    apply (fourierEquivX0 hΩ).injective
    ext i
    rw [fourierEquivX0_apply, fourierEquivX0_apply]
    cases i with
    | inl m => rw [(u.fourier_deriv1 m).1, (v.fourier_deriv1 m).1, h]
    | inr m => rw [(u.fourier_deriv1 m).2, (v.fourier_deriv1 m).2, h]
  have h2 : u.deriv2 = v.deriv2 := by
    apply (fourierEquivX0 hΩ).injective
    ext i
    rw [fourierEquivX0_apply, fourierEquivX0_apply]
    cases i with
    | inl m => rw [(u.fourier_deriv2 m).1, (v.fourier_deriv2 m).1, h]
    | inr m => rw [(u.fourier_deriv2 m).2, (v.fourier_deriv2 m).2, h]
  exact ZeroMeanPeriodicH2.ext h h1 h2

/-- Squared `X^2` Sobolev norm
`‖q‖_{X^2}^2 = (1 / T) ∫_0^T (‖q(t)‖_{ℓ^2}^2 + ‖Dq(t)‖_{ℓ^2}^2 + ‖D^2 q(t)‖_{ℓ^2}^2) dt`
(`eq:norml2`, `main.tex:183-188`). -/
def normX2Sq (Ω : ℝ) (u : ZeroMeanPeriodicH2 Ω) : ℝ :=
  normX0Sq Ω u.val + normX0Sq Ω u.deriv1 + normX0Sq Ω u.deriv2

theorem normX2Sq_eq_norm_sq (Ω : ℝ) (u : ZeroMeanPeriodicH2 Ω) :
    normX2Sq Ω u = ‖u‖ ^ 2 := by
  rw [normX2Sq, ← real_inner_self_eq_norm_sq u]
  change normX0Sq Ω u.val + normX0Sq Ω u.deriv1 + normX0Sq Ω u.deriv2 =
    ⟪u.val, u.val⟫_ℝ + ⟪u.deriv1, u.deriv1⟫_ℝ + ⟪u.deriv2, u.deriv2⟫_ℝ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    normX0Sq_eq_norm_sq, normX0Sq_eq_norm_sq, normX0Sq_eq_norm_sq]

/-- Fourier Parseval expansion of `normX2Sq` (`eq:norml2`, `main.tex:185-187`):
`‖q‖_{X^2}^2 = ∑_{m ≥ 1} (1 + (m Ω)^2 + (m Ω)^4) (‖a_m‖_{ℓ^2}^2 + ‖b_m‖_{ℓ^2}^2)`. -/
theorem fourier_normX2Sq {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicH2 Ω) :
    normX2Sq Ω u =
      ∑' m : ℕ+, (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
        (‖fourierAnalysis Ω u.val (Sum.inl m)‖ ^ 2 +
         ‖fourierAnalysis Ω u.val (Sum.inr m)‖ ^ 2) := by
  rw [normX2Sq, fourier_normX0Sq hΩ u.val, fourier_normX0Sq hΩ u.deriv1,
    fourier_normX0Sq hΩ u.deriv2]
  have hs : ∀ f : ZeroMeanPeriodicL2 Ω, Summable (fun m : ℕ+ =>
      ‖fourierAnalysis Ω f (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω f (Sum.inr m)‖ ^ 2) := by
    intro f
    have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum : Summable (fun i : ℕ+ ⊕ ℕ+ => ‖fourierEquivX0 hΩ f i‖ ^ 2) := by
      simpa using (lp.memℓp (fourierEquivX0 hΩ f)).summable hp2
    simp_rw [fourierEquivX0_apply hΩ f] at hsum
    exact (hsum.comp_injective Sum.inl_injective).add (hsum.comp_injective Sum.inr_injective)
  rw [← (hs u.val).tsum_add (hs u.deriv1),
    ← ((hs u.val).add (hs u.deriv1)).tsum_add (hs u.deriv2)]
  congr 1; ext m
  obtain ⟨hd1a, hd1b⟩ := u.fourier_deriv1 m
  obtain ⟨hd2a, hd2b⟩ := u.fourier_deriv2 m
  rw [hd1a, hd1b, hd2a, hd2b, norm_smul, norm_smul, norm_smul, norm_smul]
  simp_rw [Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Continuous embedding inequality `‖q‖_{X^0}^2 ≤ ‖q‖_{X^2}^2` (`main.tex:181-188`). -/
theorem normX0Sq_le_normX2Sq (Ω : ℝ) (u : ZeroMeanPeriodicH2 Ω) :
    normX0Sq Ω u.val ≤ normX2Sq Ω u := by
  rw [normX2Sq]
  linarith [normX0Sq_nonneg Ω u.deriv1, normX0Sq_nonneg Ω u.deriv2]

lemma cosBasis_coe {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (t : ℝ) :
    cosBasis Ω m (t : AddCircle (period Ω)) = Real.sqrt 2 * Real.cos (Ω * (m : ℝ) * t) := by
  rw [cosBasis_apply, fourier_coe_apply]
  have hper : period Ω = 2 * Real.pi / Ω := rfl
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) * (t : ℂ) / (period Ω : ℂ) =
      (((Ω * (m : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    rw [hper]
    push_cast
    field_simp [hΩ.ne', Real.pi_pos.ne']
  rw [harg, Complex.exp_ofReal_mul_I_re]

lemma sinBasis_coe {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (t : ℝ) :
    sinBasis Ω m (t : AddCircle (period Ω)) = Real.sqrt 2 * Real.sin (Ω * (m : ℝ) * t) := by
  rw [sinBasis_apply, fourier_coe_apply]
  have hper : period Ω = 2 * Real.pi / Ω := rfl
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) * (t : ℂ) / (period Ω : ℂ) =
      (((Ω * (m : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    rw [hper]
    push_cast
    field_simp [hΩ.ne', Real.pi_pos.ne']
  rw [harg, Complex.exp_ofReal_mul_I_im]

lemma deriv_cosBasis_coe {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (t : ℝ) :
    deriv (fun s : ℝ => cosBasis Ω m (s : AddCircle (period Ω))) t =
      -(Ω * (m : ℝ)) * sinBasis Ω m (t : AddCircle (period Ω)) := by
  have hfn : (fun s : ℝ => cosBasis Ω m (s : AddCircle (period Ω))) =
      fun s => Real.sqrt 2 * Real.cos (Ω * (m : ℝ) * s) :=
    funext (cosBasis_coe hΩ m)
  rw [hfn, sinBasis_coe hΩ m]
  have hd : HasDerivAt (fun s : ℝ => Real.sqrt 2 * Real.cos (Ω * (m : ℝ) * s))
      (Real.sqrt 2 * (-Real.sin (Ω * (m : ℝ) * t) * (Ω * (m : ℝ) * 1))) t :=
    ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_id t).const_mul (Ω * (m : ℝ)))).const_mul _
  rw [hd.deriv]
  ring

lemma deriv_sinBasis_coe {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (t : ℝ) :
    deriv (fun s : ℝ => sinBasis Ω m (s : AddCircle (period Ω))) t =
      (Ω * (m : ℝ)) * cosBasis Ω m (t : AddCircle (period Ω)) := by
  have hfn : (fun s : ℝ => sinBasis Ω m (s : AddCircle (period Ω))) =
      fun s => Real.sqrt 2 * Real.sin (Ω * (m : ℝ) * s) :=
    funext (sinBasis_coe hΩ m)
  rw [hfn, cosBasis_coe hΩ m]
  have hd : HasDerivAt (fun s : ℝ => Real.sqrt 2 * Real.sin (Ω * (m : ℝ) * s))
      (Real.sqrt 2 * (Real.cos (Ω * (m : ℝ) * t) * (Ω * (m : ℝ) * 1))) t :=
    ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul (Ω * (m : ℝ)))).const_mul _
  rw [hd.deriv]
  ring

lemma fourierAnalysis_cosMode {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (a : L2Seq) (i : ℕ+ ⊕ ℕ+) :
    fourierAnalysis Ω (cosMode hΩ m a) i =
      if i = Sum.inl m then a else 0 := by
  rw [← fourierEquivX0_apply hΩ, cosMode_eq_symm_single hΩ m a,
    LinearIsometryEquiv.apply_symm_apply, lp.single_apply, Pi.single_apply]

lemma fourierAnalysis_sinMode {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (b : L2Seq) (i : ℕ+ ⊕ ℕ+) :
    fourierAnalysis Ω (sinMode hΩ m b) i =
      if i = Sum.inr m then b else 0 := by
  rw [← fourierEquivX0_apply hΩ, sinMode_eq_symm_single hΩ m b,
    LinearIsometryEquiv.apply_symm_apply, lp.single_apply, Pi.single_apply]

/-- Pure `m`-th cosine mode `t ↦ cosBasis Ω m t • a` lifted to `ZeroMeanPeriodicH2 Ω`,
verifying the classical weak-derivative signs `D(cosMode) = -(Ω m) • sinMode` and
`D^2(cosMode) = -(Ω m)^2 • cosMode`. -/
def cosModeH2 {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (a : L2Seq) : ZeroMeanPeriodicH2 Ω where
  val := cosMode hΩ m a
  deriv1 := -(Ω * (m : ℝ)) • sinMode hΩ m a
  deriv2 := -(Ω * (m : ℝ)) ^ 2 • cosMode hΩ m a
  fourier_deriv1 k := by
    simp only [fourierAnalysis_smul, fourierAnalysis_cosMode, fourierAnalysis_sinMode]
    constructor
    · simp
    · by_cases hk : k = m
      · subst hk; simp
      · have hne : (Sum.inr k : ℕ+ ⊕ ℕ+) ≠ Sum.inr m := fun h => hk (Sum.inr.inj h)
        have hne' : (Sum.inl k : ℕ+ ⊕ ℕ+) ≠ Sum.inl m := fun h => hk (Sum.inl.inj h)
        simp [hne, hne']
  fourier_deriv2 k := by
    simp only [fourierAnalysis_smul, fourierAnalysis_cosMode]
    constructor
    · by_cases hk : k = m
      · subst hk; simp
      · have hne : (Sum.inl k : ℕ+ ⊕ ℕ+) ≠ Sum.inl m := fun h => hk (Sum.inl.inj h)
        simp [hne]
    · simp

/-- Pure `m`-th sine mode `t ↦ sinBasis Ω m t • b` lifted to `ZeroMeanPeriodicH2 Ω`,
verifying the classical weak-derivative signs `D(sinMode) = (Ω m) • cosMode` and
`D^2(sinMode) = -(Ω m)^2 • sinMode`. -/
def sinModeH2 {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (b : L2Seq) : ZeroMeanPeriodicH2 Ω where
  val := sinMode hΩ m b
  deriv1 := (Ω * (m : ℝ)) • cosMode hΩ m b
  deriv2 := -(Ω * (m : ℝ)) ^ 2 • sinMode hΩ m b
  fourier_deriv1 k := by
    simp only [fourierAnalysis_smul, fourierAnalysis_cosMode, fourierAnalysis_sinMode]
    constructor
    · by_cases hk : k = m
      · subst hk; simp
      · have hne : (Sum.inl k : ℕ+ ⊕ ℕ+) ≠ Sum.inl m := fun h => hk (Sum.inl.inj h)
        have hne' : (Sum.inr k : ℕ+ ⊕ ℕ+) ≠ Sum.inr m := fun h => hk (Sum.inr.inj h)
        simp [hne, hne']
    · simp
  fourier_deriv2 k := by
    simp only [fourierAnalysis_smul, fourierAnalysis_sinMode]
    constructor
    · simp
    · by_cases hk : k = m
      · subst hk; simp
      · have hne : (Sum.inr k : ℕ+ ⊕ ℕ+) ≠ Sum.inr m := fun h => hk (Sum.inr.inj h)
        simp [hne]

/-! ### 2. Linear Wave-Lattice Operator `M` and Bounded Inverse `M^{-1}` (`eq:boundL`) -/

private lemma memLp_comp_clm {Ω : ℝ} (T : L2Seq →L[ℝ] L2Seq) (u : ZeroMeanPeriodicL2 Ω) :
    MemLp (fun t : AddCircle (period Ω) => T (u.1 t)) 2 (periodMeasure Ω) :=
  (Lp.memLp u.1).of_le_mul (c := ‖T‖)
    (T.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.1))
    (Filter.Eventually.of_forall fun t => T.le_opNorm (u.1 t))

private lemma mem_zeroMean_liftSpatial {Ω : ℝ} (hΩ : 0 < Ω) (T : L2Seq →L[ℝ] L2Seq)
    (u : ZeroMeanPeriodicL2 Ω) :
    MemLp.toLp (fun t => T (u.1 t)) (memLp_comp_clm T u) ∈ zeroMeanSubmodule Ω := by
  rw [mem_zeroMeanSubmodule_ker_iff, meanL2_apply hΩ,
    integral_congr_ae (MemLp.coeFn_toLp (memLp_comp_clm T u))]
  have hcomm : ∫ t : AddCircle (period Ω), T (u.1 t) ∂periodMeasure Ω =
      T (∫ t : AddCircle (period Ω), u.1 t ∂periodMeasure Ω) :=
    ContinuousLinearMap.integral_comp_comm T (periodicL2_integrable hΩ u.1)
  have h0 : ∫ t : AddCircle (period Ω), u.1 t ∂periodMeasure Ω = 0 := by
    rw [← meanL2_apply hΩ]
    exact (mem_zeroMeanSubmodule_ker_iff Ω u.1).mp u.2
  rw [hcomm, h0, map_zero]

/-- Lift a bounded linear operator `T : ℓ^2(ℤ) →L[ℝ] ℓ^2(ℤ)` pointwise in time to `X^0`. -/
def liftSpatialOpX0 (Ω : ℝ) (T : L2Seq →L[ℝ] L2Seq) :
    ZeroMeanPeriodicL2 Ω →L[ℝ] ZeroMeanPeriodicL2 Ω :=
  if hΩ : 0 < Ω then
    LinearMap.mkContinuous
      { toFun := fun u =>
          ⟨MemLp.toLp (fun t => T (u.1 t)) (memLp_comp_clm T u),
            mem_zeroMean_liftSpatial hΩ T u⟩
        map_add' := fun u v => by
          ext1; rw [Lp.ext_iff]
          filter_upwards [MemLp.coeFn_toLp (memLp_comp_clm T u),
            MemLp.coeFn_toLp (memLp_comp_clm T v),
            MemLp.coeFn_toLp (memLp_comp_clm T (u + v)),
            Lp.coeFn_add u.1 v.1,
            Lp.coeFn_add (MemLp.toLp (fun t => T (u.1 t)) (memLp_comp_clm T u))
              (MemLp.toLp (fun t => T (v.1 t)) (memLp_comp_clm T v))] with t h1 h2 h3 h4 h5
          change (MemLp.toLp (fun s => T ((u + v).1 s)) (memLp_comp_clm T (u + v))) t =
            ((MemLp.toLp (fun s => T (u.1 s)) (memLp_comp_clm T u)) +
              (MemLp.toLp (fun s => T (v.1 s)) (memLp_comp_clm T v))) t
          rw [h3, h5, Pi.add_apply, h1, h2, Submodule.coe_add, h4, Pi.add_apply, map_add]
        map_smul' := fun r u => by
          ext1; rw [Lp.ext_iff]
          filter_upwards [MemLp.coeFn_toLp (memLp_comp_clm T u),
            MemLp.coeFn_toLp (memLp_comp_clm T (r • u)),
            Lp.coeFn_smul r u.1,
            Lp.coeFn_smul r
              (MemLp.toLp (fun t => T (u.1 t)) (memLp_comp_clm T u))] with t h1 h2 h3 h4
          change (MemLp.toLp (fun s => T ((r • u).1 s)) (memLp_comp_clm T (r • u))) t =
            (r • (MemLp.toLp (fun s => T (u.1 s)) (memLp_comp_clm T u))) t
          rw [h2, h4, Pi.smul_apply, h1, Submodule.coe_smul, h3, Pi.smul_apply, map_smul] }
      ‖T‖
      (fun u => by
        let res : ZeroMeanPeriodicL2 Ω :=
          ⟨MemLp.toLp (fun t => T (u.1 t)) (memLp_comp_clm T u),
            mem_zeroMean_liftSpatial hΩ T u⟩
        have hsq : ‖res‖ ^ 2 ≤ (‖T‖ * ‖u‖) ^ 2 := by
          rw [mul_pow, ← normX0Sq_eq_norm_sq, ← normX0Sq_eq_norm_sq, normX0Sq_def, normX0Sq_def,
            ← integral_const_mul]
          refine integral_mono_ae
            ((Lp.memLp (MemLp.toLp (fun t => T (u.1 t)) (memLp_comp_clm T u))).norm.integrable_sq)
            ((Lp.memLp u.1).norm.integrable_sq.const_mul _) ?_
          filter_upwards [MemLp.coeFn_toLp (memLp_comp_clm T u)] with t ht
          change ‖(MemLp.toLp (fun s => T (u.1 s)) (memLp_comp_clm T u)) t‖ ^ 2 ≤
            ‖T‖ ^ 2 * ‖u.1 t‖ ^ 2
          rw [ht, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u.1 t)) 2
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2)
  else 0

lemma fourierAnalysis_liftSpatialOpX0 {Ω : ℝ} (hΩ : 0 < Ω) (T : L2Seq →L[ℝ] L2Seq)
    (u : ZeroMeanPeriodicL2 Ω) (i : ℕ+ ⊕ ℕ+) :
    fourierAnalysis Ω (liftSpatialOpX0 Ω T u) i = T (fourierAnalysis Ω u i) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  have hint_smul : ∀ φ : C(AddCircle (period Ω), ℝ),
      Integrable (fun t : AddCircle (period Ω) => φ t • u.1 t) (periodMeasure Ω) := by
    intro φ
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
    exact (periodicL2_integrable hΩ u.1).bdd_smul C φ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => hC t (Set.mem_univ t))
  have hlift : (liftSpatialOpX0 Ω T u).1 =
      MemLp.toLp (fun t => T (u.1 t)) (memLp_comp_clm T u) := by
    simp only [liftSpatialOpX0, dite_eq_left_of_eq_true (eq_true hΩ),
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  cases i with
  | inl m =>
    rw [fourierAnalysis_inl hΩ, fourierAnalysis_inl hΩ]
    have hcomm : T (∫ t : AddCircle (period Ω), cosBasis Ω m t • u.1 t ∂periodMeasure Ω) =
        ∫ t : AddCircle (period Ω), T (cosBasis Ω m t • u.1 t) ∂periodMeasure Ω :=
      (ContinuousLinearMap.integral_comp_comm T
        (hint_smul ⟨cosBasis Ω m, continuous_cosBasis Ω m⟩)).symm
    rw [hcomm]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_comp_clm T u)] with t ht
    rw [hlift, ht, map_smul]
  | inr m =>
    rw [fourierAnalysis_inr hΩ, fourierAnalysis_inr hΩ]
    have hcomm : T (∫ t : AddCircle (period Ω), sinBasis Ω m t • u.1 t ∂periodMeasure Ω) =
        ∫ t : AddCircle (period Ω), T (sinBasis Ω m t • u.1 t) ∂periodMeasure Ω :=
      (ContinuousLinearMap.integral_comp_comm T
        (hint_smul ⟨sinBasis Ω m, continuous_sinBasis Ω m⟩)).symm
    rw [hcomm]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_comp_clm T u)] with t ht
    rw [hlift, ht, map_smul]

private lemma norm_h2Val_le {Ω : ℝ} (u : ZeroMeanPeriodicH2 Ω) : ‖u.val‖ ≤ ‖u‖ := by
  have h1 := normX0Sq_le_normX2Sq Ω u
  rw [normX0Sq_eq_norm_sq, normX2Sq_eq_norm_sq] at h1
  nlinarith [norm_nonneg u.val, norm_nonneg u]

private lemma norm_h2Deriv2_le {Ω : ℝ} (u : ZeroMeanPeriodicH2 Ω) : ‖u.deriv2‖ ≤ ‖u‖ := by
  have h1 : normX0Sq Ω u.deriv2 ≤ normX2Sq Ω u := by
    rw [normX2Sq]; linarith [normX0Sq_nonneg Ω u.val, normX0Sq_nonneg Ω u.deriv1]
  rw [normX0Sq_eq_norm_sq, normX2Sq_eq_norm_sq] at h1
  nlinarith [norm_nonneg u.deriv2, norm_nonneg u]

private lemma linearWaveOp_norm_bound (Ω κ : ℝ) (u : ZeroMeanPeriodicH2 Ω) :
    ‖u.deriv2 + u.val - κ • liftSpatialOpX0 Ω discreteLaplacianOp u.val‖ ≤
      (2 + |κ| * ‖liftSpatialOpX0 Ω discreteLaplacianOp‖) * ‖u‖ := by
  have hu0 := norm_h2Val_le u
  have hu2 := norm_h2Deriv2_le u
  set C : ℝ := ‖liftSpatialOpX0 Ω discreteLaplacianOp‖
  have hsub :
      ‖u.deriv2 + u.val - κ • liftSpatialOpX0 Ω discreteLaplacianOp u.val‖ ≤
        ‖u.deriv2 + u.val‖ + ‖κ • liftSpatialOpX0 Ω discreteLaplacianOp u.val‖ :=
    norm_sub_le _ _
  have h1 : ‖u.deriv2 + u.val‖ ≤ ‖u.deriv2‖ + ‖u.val‖ := norm_add_le _ _
  have h2 : ‖κ • liftSpatialOpX0 Ω discreteLaplacianOp u.val‖ ≤ |κ| * C * ‖u.val‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((liftSpatialOpX0 Ω discreteLaplacianOp).le_opNorm u.val) (abs_nonneg κ)
  have h3 : |κ| * C * ‖u.val‖ ≤ |κ| * C * ‖u‖ :=
    mul_le_mul_of_nonneg_left hu0 (mul_nonneg (abs_nonneg κ) (norm_nonneg _))
  linarith

/-- Linear wave-lattice operator `M : X^2 →L[ℝ] X^0`,
`(M u)_n = \ddot{u}_n + u_n - κ (u_{n+1} - 2 u_n + u_{n-1})` (`main.tex:212-215`). -/
def linearWaveOp (Ω κ : ℝ) : ZeroMeanPeriodicH2 Ω →L[ℝ] ZeroMeanPeriodicL2 Ω :=
  LinearMap.mkContinuous
    { toFun := fun u => u.deriv2 + u.val - κ • liftSpatialOpX0 Ω discreteLaplacianOp u.val
      map_add' := fun u v => by
        simp only [add_val, add_deriv2, map_add, smul_add]
        abel
      map_smul' := fun r u => by
        rw [smul_deriv2, smul_val, RingHom.id_apply, map_smul, smul_comm κ r,
          ← smul_add, ← smul_sub] }
    (2 + |κ| * ‖liftSpatialOpX0 Ω discreteLaplacianOp‖)
    (fun u => by
      change ‖u.deriv2 + u.val - κ • liftSpatialOpX0 Ω discreteLaplacianOp u.val‖ ≤ _
      exact linearWaveOp_norm_bound Ω κ u)

lemma fourierAnalysis_linearWaveOp {Ω κ : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicH2 Ω)
    (i : ℕ+ ⊕ ℕ+) :
    fourierAnalysis Ω (linearWaveOp Ω κ u) i =
      spatialModeOp Ω κ (match i with | Sum.inl m => (m : ℤ) | Sum.inr m => (m : ℤ))
        (fourierAnalysis Ω u.val i) := by
  change fourierAnalysis Ω
      (u.deriv2 + u.val - κ • liftSpatialOpX0 Ω discreteLaplacianOp u.val) i = _
  rw [fourierAnalysis_sub, fourierAnalysis_add, fourierAnalysis_smul,
    fourierAnalysis_liftSpatialOpX0 hΩ]
  cases i with
  | inl m =>
    rw [(u.fourier_deriv2 m).1]
    ext n
    simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, discreteLaplacianOp_apply,
      spatialModeOp_apply Ω κ (m : ℤ) (fourierAnalysis Ω u.val (Sum.inl m)) n]
    push_cast
    ring
  | inr m =>
    rw [(u.fourier_deriv2 m).2]
    ext n
    simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, discreteLaplacianOp_apply,
      spatialModeOp_apply Ω κ (m : ℤ) (fourierAnalysis Ω u.val (Sum.inr m)) n]
    push_cast
    ring

private lemma summable_fourier_modes_sq {Ω : ℝ} (hΩpos : 0 < Ω) (q : ZeroMeanPeriodicL2 Ω) :
    Summable (fun i : ℕ+ ⊕ ℕ+ => ‖fourierAnalysis Ω q i‖ ^ 2) := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum := (lp.memℓp (fourierEquivX0 hΩpos q)).summable hp2
  simpa [fourierEquivX0_apply hΩpos q] using hsum

private lemma norm_spatialModeInv_apply_le {Ω κ : ℝ} (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) {m : ℤ} (hm : m ≠ 0) (v : L2Seq) :
    ‖spatialModeInv Ω κ m v‖ ≤ (1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) * ‖v‖ :=
  ((spatialModeInv Ω κ m).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_spatialModeInv_le hκ hΩ hm).1 (norm_nonneg v))

private lemma norm_spatialModeInv_apply_le_unif {Ω κ : ℝ} (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) {m : ℤ} (hm : m ≠ 0) (v : L2Seq) :
    ‖spatialModeInv Ω κ m v‖ ≤ (1 / (Ω ^ 2 - (1 + 4 * κ))) * ‖v‖ :=
  (norm_spatialModeInv_apply_le hκ hΩ hm v).trans
    (mul_le_mul_of_nonneg_right (norm_spatialModeInv_le hκ hΩ hm).2 (norm_nonneg v))

private def invValModes {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    (q : ZeroMeanPeriodicL2 Ω) : FourierModeSeq :=
  ⟨fun i => match i with
    | Sum.inl m => spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inl m))
    | Sum.inr m => spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inr m)),
   by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
      ((summable_fourier_modes_sq hΩpos q).mul_left ((1 / (Ω ^ 2 - (1 + 4 * κ))) ^ 2))
    cases i with
    | inl m =>
      have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (PNat.ne_zero m)
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (norm_spatialModeInv_apply_le_unif hκ hΩ hm (fourierAnalysis Ω q (Sum.inl m))) 2
      simpa [mul_pow] using hsq
    | inr m =>
      have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (PNat.ne_zero m)
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (norm_spatialModeInv_apply_le_unif hκ hΩ hm (fourierAnalysis Ω q (Sum.inr m))) 2
      simpa [mul_pow] using hsq⟩

private def invDeriv1Modes {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    (q : ZeroMeanPeriodicL2 Ω) : FourierModeSeq :=
  ⟨fun i => match i with
    | Sum.inl m =>
        (Ω * (m : ℝ)) • spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inr m))
    | Sum.inr m =>
        -(Ω * (m : ℝ)) • spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inl m)),
   by
    have hgap : 0 < Ω ^ 2 - (1 + 4 * κ) := sub_pos.mpr hΩ
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hswap : Summable (fun i : ℕ+ ⊕ ℕ+ =>
        ‖fourierAnalysis Ω q (Equiv.sumComm ℕ+ ℕ+ i)‖ ^ 2) :=
      (Equiv.sumComm ℕ+ ℕ+).summable_iff.mpr (summable_fourier_modes_sq hΩpos q)
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
      (hswap.mul_left ((Ω / (Ω ^ 2 - (1 + 4 * κ))) ^ 2))
    have hratio : ∀ (m : ℕ+) (v : L2Seq),
        ‖(Ω * (m : ℝ)) • spatialModeInv Ω κ (m : ℤ) v‖ ≤
          (Ω / (Ω ^ 2 - (1 + 4 * κ))) * ‖v‖ := by
      intro m v
      have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (PNat.ne_zero m)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.2
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.2
      calc
        ‖(Ω * (m : ℝ)) • spatialModeInv Ω κ (m : ℤ) v‖
            = Ω * (m : ℝ) * ‖spatialModeInv Ω κ (m : ℤ) v‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ Ω * (m : ℝ) * ((1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) * ‖v‖) := by
              gcongr
              exact norm_spatialModeInv_apply_le hκ hΩ hm v
        _ = (Ω / ((m : ℝ) * (Ω ^ 2 - (1 + 4 * κ)))) * ‖v‖ := by
              have hne : (m : ℝ) ≠ 0 := hm_pos.ne'
              field_simp [hne]
        _ ≤ (Ω / (Ω ^ 2 - (1 + 4 * κ))) * ‖v‖ := by
              gcongr
              nlinarith
    cases i with
    | inl m =>
      have h1 := hratio m (fourierAnalysis Ω q (Sum.inr m))
      have hsq : ‖(Ω * (m : ℝ)) • spatialModeInv Ω κ (m : ℤ)
          (fourierAnalysis Ω q (Sum.inr m))‖ ^ 2 ≤
          ((Ω / (Ω ^ 2 - (1 + 4 * κ))) * ‖fourierAnalysis Ω q (Sum.inr m)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa [mul_pow] using hsq
    | inr m =>
      have h1 := hratio m (fourierAnalysis Ω q (Sum.inl m))
      have hsq : ‖-(Ω * (m : ℝ)) • spatialModeInv Ω κ (m : ℤ)
          (fourierAnalysis Ω q (Sum.inl m))‖ ^ 2 ≤
          ((Ω / (Ω ^ 2 - (1 + 4 * κ))) * ‖fourierAnalysis Ω q (Sum.inl m)‖) ^ 2 := by
        rw [neg_smul, norm_neg]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa [mul_pow] using hsq⟩

private def invDeriv2Modes {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    (q : ZeroMeanPeriodicL2 Ω) : FourierModeSeq :=
  ⟨fun i => match i with
    | Sum.inl m =>
        -(Ω * (m : ℝ)) ^ 2 • spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inl m))
    | Sum.inr m =>
        -(Ω * (m : ℝ)) ^ 2 • spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inr m)),
   by
    have hgap : 0 < Ω ^ 2 - (1 + 4 * κ) := sub_pos.mpr hΩ
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
      ((summable_fourier_modes_sq hΩpos q).mul_left ((Ω ^ 2 / (Ω ^ 2 - (1 + 4 * κ))) ^ 2))
    have hratio : ∀ (m : ℕ+) (v : L2Seq),
        ‖-(Ω * (m : ℝ)) ^ 2 • spatialModeInv Ω κ (m : ℤ) v‖ ≤
          (Ω ^ 2 / (Ω ^ 2 - (1 + 4 * κ))) * ‖v‖ := by
      intro m v
      have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (PNat.ne_zero m)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.2
      calc
        ‖-(Ω * (m : ℝ)) ^ 2 • spatialModeInv Ω κ (m : ℤ) v‖
            = (Ω * (m : ℝ)) ^ 2 * ‖spatialModeInv Ω κ (m : ℤ) v‖ := by
              rw [norm_smul, norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
        _ ≤ (Ω * (m : ℝ)) ^ 2 * ((1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) * ‖v‖) := by
              gcongr
              exact norm_spatialModeInv_apply_le hκ hΩ hm v
        _ = (Ω ^ 2 / (Ω ^ 2 - (1 + 4 * κ))) * ‖v‖ := by
              have hne : (m : ℝ) ≠ 0 := hm_pos.ne'
              field_simp [hne]
    cases i with
    | inl m =>
      have h1 := hratio m (fourierAnalysis Ω q (Sum.inl m))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa [mul_pow] using hsq
    | inr m =>
      have h1 := hratio m (fourierAnalysis Ω q (Sum.inr m))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa [mul_pow] using hsq⟩

private def linearWaveOpInvAux {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    (q : ZeroMeanPeriodicL2 Ω) : ZeroMeanPeriodicH2 Ω :=
  { val := (fourierEquivX0 hΩpos).symm (invValModes hΩpos hκ hΩ q)
    deriv1 := (fourierEquivX0 hΩpos).symm (invDeriv1Modes hΩpos hκ hΩ q)
    deriv2 := (fourierEquivX0 hΩpos).symm (invDeriv2Modes hΩpos hκ hΩ q)
    fourier_deriv1 := fun m => by
      simp only [← fourierEquivX0_apply hΩpos, LinearIsometryEquiv.apply_symm_apply]
      exact ⟨rfl, rfl⟩
    fourier_deriv2 := fun m => by
      simp only [← fourierEquivX0_apply hΩpos, LinearIsometryEquiv.apply_symm_apply]
      exact ⟨rfl, rfl⟩ }

private lemma fourierAnalysis_linearWaveOpInvAux_inl {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (q : ZeroMeanPeriodicL2 Ω) (m : ℕ+) :
    fourierAnalysis Ω (linearWaveOpInvAux hΩpos hκ hΩ q).val (Sum.inl m) =
      spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inl m)) := by
  unfold linearWaveOpInvAux
  dsimp only
  rw [← fourierEquivX0_apply hΩpos, LinearIsometryEquiv.apply_symm_apply]
  rfl

private lemma fourierAnalysis_linearWaveOpInvAux_inr {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (q : ZeroMeanPeriodicL2 Ω) (m : ℕ+) :
    fourierAnalysis Ω (linearWaveOpInvAux hΩpos hκ hΩ q).val (Sum.inr m) =
      spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inr m)) := by
  unfold linearWaveOpInvAux
  dsimp only
  rw [← fourierEquivX0_apply hΩpos, LinearIsometryEquiv.apply_symm_apply]
  rfl

private lemma summable_fourier_pairs {Ω : ℝ} (hΩpos : 0 < Ω) (q : ZeroMeanPeriodicL2 Ω) :
    Summable (fun m : ℕ+ =>
      ‖fourierAnalysis Ω q (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω q (Sum.inr m)‖ ^ 2) := by
  have hsum := summable_fourier_modes_sq hΩpos q
  exact (hsum.comp_injective Sum.inl_injective).add (hsum.comp_injective Sum.inr_injective)

private lemma normX0Sq_linearWaveOpInvAux_le {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (q : ZeroMeanPeriodicL2 Ω) :
    normX0Sq Ω (linearWaveOpInvAux hΩpos hκ hΩ q).val ≤
      (1 / (Ω ^ 2 - (1 + 4 * κ))) ^ 2 * normX0Sq Ω q := by
  rw [fourier_normX0Sq hΩpos, fourier_normX0Sq hΩpos q, ← tsum_mul_left]
  have hs1 := summable_fourier_pairs hΩpos (linearWaveOpInvAux hΩpos hκ hΩ q).val
  have hs2 := (summable_fourier_pairs hΩpos q).mul_left ((1 / (Ω ^ 2 - (1 + 4 * κ))) ^ 2)
  refine hs1.tsum_le_tsum (fun m => ?_) hs2
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (PNat.ne_zero m)
  rw [fourierAnalysis_linearWaveOpInvAux_inl, fourierAnalysis_linearWaveOpInvAux_inr]
  have h1 : ‖spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inl m))‖ ^ 2 ≤
      (1 / (Ω ^ 2 - (1 + 4 * κ))) ^ 2 * ‖fourierAnalysis Ω q (Sum.inl m)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_spatialModeInv_apply_le_unif hκ hΩ hm (fourierAnalysis Ω q (Sum.inl m))) 2
    simpa [mul_pow] using hsq
  have h2 : ‖spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inr m))‖ ^ 2 ≤
      (1 / (Ω ^ 2 - (1 + 4 * κ))) ^ 2 * ‖fourierAnalysis Ω q (Sum.inr m)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_spatialModeInv_apply_le_unif hκ hΩ hm (fourierAnalysis Ω q (Sum.inr m))) 2
    simpa [mul_pow] using hsq
  linarith

private lemma normX2Sq_linearWaveOpInvAux_le {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (q : ZeroMeanPeriodicL2 Ω) :
    normX2Sq Ω (linearWaveOpInvAux hΩpos hκ hΩ q) ≤
      ((1 + Ω ^ 2 + Ω ^ 4) / (Ω ^ 2 - (1 + 4 * κ)) ^ 2) * normX0Sq Ω q := by
  have hgap : 0 < Ω ^ 2 - (1 + 4 * κ) := sub_pos.mpr hΩ
  rw [fourier_normX2Sq hΩpos, fourier_normX0Sq hΩpos q, ← tsum_mul_left]
  have hs1 : Summable (fun m : ℕ+ =>
      (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
        (‖fourierAnalysis Ω (linearWaveOpInvAux hΩpos hκ hΩ q).val (Sum.inl m)‖ ^ 2 +
         ‖fourierAnalysis Ω (linearWaveOpInvAux hΩpos hκ hΩ q).val (Sum.inr m)‖ ^ 2)) := by
    have hs_v := summable_fourier_pairs hΩpos (linearWaveOpInvAux hΩpos hκ hΩ q).val
    have hs_d1 := summable_fourier_pairs hΩpos (linearWaveOpInvAux hΩpos hκ hΩ q).deriv1
    have hs_d2 := summable_fourier_pairs hΩpos (linearWaveOpInvAux hΩpos hκ hΩ q).deriv2
    refine ((hs_v.add hs_d1).add hs_d2).congr fun m => ?_
    obtain ⟨hd1a, hd1b⟩ := (linearWaveOpInvAux hΩpos hκ hΩ q).fourier_deriv1 m
    obtain ⟨hd2a, hd2b⟩ := (linearWaveOpInvAux hΩpos hκ hΩ q).fourier_deriv2 m
    rw [hd1a, hd1b, hd2a, hd2b, norm_smul, norm_smul, norm_smul, norm_smul]
    simp_rw [Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hs2 :=
    (summable_fourier_pairs hΩpos q).mul_left ((1 + Ω ^ 2 + Ω ^ 4) / (Ω ^ 2 - (1 + 4 * κ)) ^ 2)
  refine hs1.tsum_le_tsum (fun m => ?_) hs2
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (PNat.ne_zero m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [fourierAnalysis_linearWaveOpInvAux_inl, fourierAnalysis_linearWaveOpInvAux_inr]
  have h1 : ‖spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inl m))‖ ^ 2 ≤
      (1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) ^ 2 *
        ‖fourierAnalysis Ω q (Sum.inl m)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_spatialModeInv_apply_le hκ hΩ hm (fourierAnalysis Ω q (Sum.inl m))) 2
    simpa [mul_pow] using hsq
  have h2 : ‖spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inr m))‖ ^ 2 ≤
      (1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) ^ 2 *
        ‖fourierAnalysis Ω q (Sum.inr m)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_spatialModeInv_apply_le hκ hΩ hm (fourierAnalysis Ω q (Sum.inr m))) 2
    simpa [mul_pow] using hsq
  have hfactor : (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
      (1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) ^ 2 ≤
      (1 + Ω ^ 2 + Ω ^ 4) / (Ω ^ 2 - (1 + 4 * κ)) ^ 2 := by
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hm4 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := by nlinarith
    have hnum : 1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4 ≤ (m : ℝ) ^ 4 * (1 + Ω ^ 2 + Ω ^ 4) := by
      have : ((m : ℝ) * Ω) ^ 2 ≤ (m : ℝ) ^ 4 * Ω ^ 2 := by nlinarith [sq_nonneg Ω]
      have : ((m : ℝ) * Ω) ^ 4 = (m : ℝ) ^ 4 * Ω ^ 4 := by ring
      linarith
    have hden_pos : 0 < (m : ℝ) ^ 4 * (Ω ^ 2 - (1 + 4 * κ)) ^ 2 := by positivity
    have hne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hgap_ne : Ω ^ 2 - (1 + 4 * κ) ≠ 0 := hgap.ne'
    calc
      (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
          (1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) ^ 2
          = (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) /
              ((m : ℝ) ^ 4 * (Ω ^ 2 - (1 + 4 * κ)) ^ 2) := by
            field_simp [hne, hgap_ne]
      _ ≤ ((m : ℝ) ^ 4 * (1 + Ω ^ 2 + Ω ^ 4)) /
              ((m : ℝ) ^ 4 * (Ω ^ 2 - (1 + 4 * κ)) ^ 2) := by gcongr
      _ = (1 + Ω ^ 2 + Ω ^ 4) / (Ω ^ 2 - (1 + 4 * κ)) ^ 2 := by
            field_simp [hne, hgap_ne]
  have hnonneg_f : 0 ≤ 1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4 := by positivity
  have hnonneg_q :
      0 ≤ ‖fourierAnalysis Ω q (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω q (Sum.inr m)‖ ^ 2 := by
    positivity
  calc
    (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
        (‖spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inl m))‖ ^ 2 +
         ‖spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω q (Sum.inr m))‖ ^ 2)
        ≤ (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
            ((1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) ^ 2 *
             (‖fourierAnalysis Ω q (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω q (Sum.inr m)‖ ^ 2)) := by
          gcongr; linarith
    _ = ((1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
          (1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) ^ 2) *
          (‖fourierAnalysis Ω q (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω q (Sum.inr m)‖ ^ 2) := by ring
    _ ≤ ((1 + Ω ^ 2 + Ω ^ 4) / (Ω ^ 2 - (1 + 4 * κ)) ^ 2) *
          (‖fourierAnalysis Ω q (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω q (Sum.inr m)‖ ^ 2) := by
          gcongr

private lemma linearWaveOpInvAux_add {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (p q : ZeroMeanPeriodicL2 Ω) :
    linearWaveOpInvAux hΩpos hκ hΩ (p + q) =
      linearWaveOpInvAux hΩpos hκ hΩ p + linearWaveOpInvAux hΩpos hκ hΩ q := by
  apply h2_ext_val (hΩ := hΩpos)
  apply (fourierEquivX0 hΩpos).injective
  ext i
  rw [fourierEquivX0_apply, fourierEquivX0_apply, add_val, fourierAnalysis_add]
  cases i with
  | inl m =>
    rw [fourierAnalysis_linearWaveOpInvAux_inl, fourierAnalysis_linearWaveOpInvAux_inl,
      fourierAnalysis_linearWaveOpInvAux_inl, fourierAnalysis_add, map_add]
  | inr m =>
    rw [fourierAnalysis_linearWaveOpInvAux_inr, fourierAnalysis_linearWaveOpInvAux_inr,
      fourierAnalysis_linearWaveOpInvAux_inr, fourierAnalysis_add, map_add]

private lemma linearWaveOpInvAux_smul {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (r : ℝ) (q : ZeroMeanPeriodicL2 Ω) :
    linearWaveOpInvAux hΩpos hκ hΩ (r • q) =
      r • linearWaveOpInvAux hΩpos hκ hΩ q := by
  apply h2_ext_val (hΩ := hΩpos)
  apply (fourierEquivX0 hΩpos).injective
  ext i
  rw [fourierEquivX0_apply, fourierEquivX0_apply, smul_val, fourierAnalysis_smul]
  cases i with
  | inl m =>
    rw [fourierAnalysis_linearWaveOpInvAux_inl, fourierAnalysis_linearWaveOpInvAux_inl,
      fourierAnalysis_smul, map_smul]
  | inr m =>
    rw [fourierAnalysis_linearWaveOpInvAux_inr, fourierAnalysis_linearWaveOpInvAux_inr,
      fourierAnalysis_smul, map_smul]

private lemma norm_linearWaveOpInvAux_le {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (q : ZeroMeanPeriodicL2 Ω) :
    ‖linearWaveOpInvAux hΩpos hκ hΩ q‖ ≤
      (Real.sqrt (1 + Ω ^ 2 + Ω ^ 4) / (Ω ^ 2 - (1 + 4 * κ))) * ‖q‖ := by
  have hgap : 0 < Ω ^ 2 - (1 + 4 * κ) := sub_pos.mpr hΩ
  have hsq := normX2Sq_linearWaveOpInvAux_le hΩpos hκ hΩ q
  rw [normX2Sq_eq_norm_sq, normX0Sq_eq_norm_sq] at hsq
  have hsq' : ‖linearWaveOpInvAux hΩpos hκ hΩ q‖ ^ 2 ≤
      ((Real.sqrt (1 + Ω ^ 2 + Ω ^ 4) / (Ω ^ 2 - (1 + 4 * κ))) * ‖q‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    exact hsq
  exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2

/-- Bounded inverse linear operator `M^{-1} : X^0 →L[ℝ] X^2` of `linearWaveOp Ω κ` (`eq:boundL`,
`main.tex:233-257`). -/
def linearWaveOpInv (Ω κ : ℝ) : ZeroMeanPeriodicL2 Ω →L[ℝ] ZeroMeanPeriodicH2 Ω :=
  if h : 0 < Ω ∧ 0 ≤ κ ∧ 1 + 4 * κ < Ω ^ 2 then
    LinearMap.mkContinuous
      { toFun := linearWaveOpInvAux h.1 h.2.1 h.2.2
        map_add' := linearWaveOpInvAux_add h.1 h.2.1 h.2.2
        map_smul' := fun r q => by
          rw [RingHom.id_apply]
          exact linearWaveOpInvAux_smul h.1 h.2.1 h.2.2 r q }
      (Real.sqrt (1 + Ω ^ 2 + Ω ^ 4) / (Ω ^ 2 - (1 + 4 * κ)))
      (norm_linearWaveOpInvAux_le h.1 h.2.1 h.2.2)
  else 0

/-- Left inverse identity `M (M^{-1} q) = q` on `X^0` (`main.tex:233`). -/
theorem linearWaveOp_inv_left {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (q : ZeroMeanPeriodicL2 Ω) :
    linearWaveOp Ω κ (linearWaveOpInv Ω κ q) = q := by
  have hcond : 0 < Ω ∧ 0 ≤ κ ∧ 1 + 4 * κ < Ω ^ 2 := ⟨hΩpos, hκ, hΩ⟩
  simp only [linearWaveOpInv, dite_eq_left_of_eq_true (eq_true hcond),
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  apply (fourierEquivX0 hΩpos).injective
  ext i
  rw [fourierEquivX0_apply, fourierEquivX0_apply, fourierAnalysis_linearWaveOp hΩpos]
  cases i with
  | inl m =>
    have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (PNat.ne_zero m)
    rw [fourierAnalysis_linearWaveOpInvAux_inl, spatialModeOp_spatialModeInv hκ hΩ hm]
  | inr m =>
    have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (PNat.ne_zero m)
    rw [fourierAnalysis_linearWaveOpInvAux_inr, spatialModeOp_spatialModeInv hκ hΩ hm]

/-- Right inverse identity `M^{-1} (M u) = u` on `X^2` (`main.tex:233`). -/
theorem linearWaveOp_inv_right {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (u : ZeroMeanPeriodicH2 Ω) :
    linearWaveOpInv Ω κ (linearWaveOp Ω κ u) = u := by
  have hcond : 0 < Ω ∧ 0 ≤ κ ∧ 1 + 4 * κ < Ω ^ 2 := ⟨hΩpos, hκ, hΩ⟩
  simp only [linearWaveOpInv, dite_eq_left_of_eq_true (eq_true hcond),
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  apply h2_ext_val (hΩ := hΩpos)
  apply (fourierEquivX0 hΩpos).injective
  ext i
  rw [fourierEquivX0_apply, fourierEquivX0_apply]
  cases i with
  | inl m =>
    have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (PNat.ne_zero m)
    rw [fourierAnalysis_linearWaveOpInvAux_inl, fourierAnalysis_linearWaveOp hΩpos,
      spatialModeInv_spatialModeOp hκ hΩ hm]
  | inr m =>
    have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (PNat.ne_zero m)
    rw [fourierAnalysis_linearWaveOpInvAux_inr, fourierAnalysis_linearWaveOp hΩpos,
      spatialModeInv_spatialModeOp hκ hΩ hm]

/-- `X^0`-norm bound `‖M^{-1} q‖_{X^0} ≤ (Ω^2 - (1 + 4 * κ))^{-1} ‖q‖_{X^0}` (`eq:boundL`). -/
theorem normX0Sq_linearWaveOpInv_le {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (q : ZeroMeanPeriodicL2 Ω) :
    normX0Sq Ω (linearWaveOpInv Ω κ q).val ≤
      (1 / (Ω ^ 2 - (1 + 4 * κ))) ^ 2 * normX0Sq Ω q := by
  have hcond : 0 < Ω ∧ 0 ≤ κ ∧ 1 + 4 * κ < Ω ^ 2 := ⟨hΩpos, hκ, hΩ⟩
  simp only [linearWaveOpInv, dite_eq_left_of_eq_true (eq_true hcond),
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact normX0Sq_linearWaveOpInvAux_le hΩpos hκ hΩ q

/-- Sharp `X^2`-norm bound
`‖M^{-1} q‖_{X^2}^2 ≤ ((1 + Ω^2 + Ω^4) / (Ω^2 - (1 + 4 * κ))^2) ‖q‖_{X^0}^2`
(`eq:boundL`, `main.tex:234-256`). -/
theorem normX2Sq_linearWaveOpInv_le {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (q : ZeroMeanPeriodicL2 Ω) :
    normX2Sq Ω (linearWaveOpInv Ω κ q) ≤
      ((1 + Ω ^ 2 + Ω ^ 4) / (Ω ^ 2 - (1 + 4 * κ)) ^ 2) * normX0Sq Ω q := by
  have hcond : 0 < Ω ∧ 0 ≤ κ ∧ 1 + 4 * κ < Ω ^ 2 := ⟨hΩpos, hκ, hΩ⟩
  simp only [linearWaveOpInv, dite_eq_left_of_eq_true (eq_true hcond),
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact normX2Sq_linearWaveOpInvAux_le hΩpos hκ hΩ q

end

end

end Papers.arxiv_2011_09738
