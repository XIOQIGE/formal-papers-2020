module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Bergamaschi, "Simulated Quantum
   Annealing is Efficient on the Spike Hamiltonian", arXiv:2011.15094,
   https://arxiv.org/abs/2011.15094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15094.BinomialBounds
public import Papers.arxiv_2011_15094.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 2 × 2 Transfer Matrix for the Spike-Less Path-Integral Distribution

Because the spike-less cost `spikelessCost w = |w|` is additive across the `n` qubits, the
spike-less Trotterized path-integral distribution `spikelessPMF` factors as the `n`-fold i.i.d.
product of a 1D periodic Ising chain of length `L` with symmetric `2 × 2` transfer matrix
`tmMat a ω = [[1, a tanh ω], [a tanh ω, a^2]]`, where `a = exp (-β s / (2 L))` and
`ω = trotterOmega L β s = β (1 - s) / L`.

Keeping `(a, ω)` decoupled yields a unified API that covers both `spikelessPMF` and the
field-tilted auxiliary distribution (`s ↦ s - δ` at fixed `ω`) used to refute Lemma 4.1:

- `tmMat`, `singleSpinWeight`, `singleSpinZ`, `tiltedWeight`, `tiltedPartitionFn`, `tiltedPMF`:
  decoupled transfer matrix and factorized `n`-spin path-integral PMF, matching
  `spikelessWeight`, `spikelessPartitionFn`, and `spikelessPMF` at `a = tmField L β s`.
- `tmLambdaPlus`, `tmLambdaMinus`, `tmRatio`, `tmPInf`, `tmProjPlus`, `tmProjMinus`:
  exact closed-form spectral decomposition `tmMat a ω ^ g = λ_+^g • P_+ + λ_-^g • P_-`.
- `tmRatio_le_exp`: uniform spectral decay `λ_- / λ_+ ≤ exp (-(2 x + ω) / 8)` for `a = exp (-x)`
  and `2 x + ω ≤ 1` (yielding `≤ exp (-β / (8 L))` for the spike-less model).
- `tmPInf_near_quarter`, `tmPInf_tilted_ge`, `tmPInf_tilted_sub_le`: sharp quantitative control
  of the stationary single-bit probability `p_∞` near `sCrit = 4 - 2 √3` and under field tilting.
- `tiltedPMF_single_slice_spikeRegion` and `tiltedPMF_k_slice_spikeRegion_dist_le`:
  exact single-slice `Bin(n, p_L)` law and `k`-slice correlation decay bound.
- `spikelessPMF_const_ge`: universal constant-trajectory lower bound `2^(-n) exp (-n β)` used to
  refute Lemma 4.3 and Lemma 4.4.
-/

public section

namespace Papers.arxiv_2011_15094

open scoped BigOperators Real Matrix

/-! ### Decoupled 2 × 2 Transfer Matrix and Factorized `n`-Spin Distribution -/

/-- Diagonal field factor `a = exp (-β s / (2 L))` of the spike-less transfer matrix. -/
noncomputable def tmField (L : ℕ) (β s : ℝ) : ℝ :=
  Real.exp (-(β * s) / (2 * (L : ℝ)))

/-- Positivity of `tmField L β s`. -/
theorem tmField_pos (L : ℕ) (β s : ℝ) : 0 < tmField L β s :=
  Real.exp_pos _

/-- `tmField L β s ≤ 1` for `β ≥ 0` and `s ≥ 0`. -/
theorem tmField_le_one {L : ℕ} {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    tmField L β s ≤ 1 := by
  unfold tmField
  refine Real.exp_le_one_iff.mpr ?_
  have h1 : 0 ≤ β * s / (2 * (L : ℝ)) := by positivity
  rw [neg_div]
  linarith

/-- Symmetric `2 × 2` single-spin transfer matrix `M(a, ω)` on `Bool`. -/
noncomputable def tmMat (a ω : ℝ) : Matrix Bool Bool ℝ :=
  fun b b' ↦
    (if b = true then a else 1) * worldlineFactor ω b b' * (if b' = true then a else 1)

/-- Entry formula for `tmMat`. -/
theorem tmMat_apply (a ω : ℝ) (b b' : Bool) :
    tmMat a ω b b' =
      (if b = true then a else 1) * worldlineFactor ω b b' * (if b' = true then a else 1) := by
  rfl

/-- Positivity of every entry of `tmMat a ω` when `a > 0` and `ω > 0`. -/
theorem tmMat_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (b b' : Bool) :
    0 < tmMat a ω b b' := by
  rw [tmMat_apply]
  have h1 : 0 < (if b = true then a else 1) := by split_ifs <;> positivity
  have h2 : 0 < (if b' = true then a else 1) := by split_ifs <;> positivity
  exact mul_pos (mul_pos h1 (worldlineFactor_pos hω b b')) h2

/-- Single-spin cyclic path weight `∏ i : Fin L, tmMat a ω (y i) (y (nextSlice i))`. -/
noncomputable def singleSpinWeight {L : ℕ} (a ω : ℝ) (y : Fin L → Bool) : ℝ :=
  ∏ i : Fin L, tmMat a ω (y i) (y (nextSlice i))

/-- Product formula for `singleSpinWeight`. -/
theorem singleSpinWeight_eq_prod {L : ℕ} (a ω : ℝ) (y : Fin L → Bool) :
    singleSpinWeight a ω y = ∏ i : Fin L, tmMat a ω (y i) (y (nextSlice i)) := by
  rfl

/-- Positivity of `singleSpinWeight`. -/
theorem singleSpinWeight_pos {L : ℕ} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (y : Fin L → Bool) :
    0 < singleSpinWeight a ω y :=
  Finset.prod_pos fun _ _ ↦ tmMat_pos ha hω _ _

/-- Single-spin partition function `Z₁(L, a, ω) = ∑ y, singleSpinWeight a ω y`. -/
noncomputable def singleSpinZ (L : ℕ) (a ω : ℝ) : ℝ :=
  ∑ y : Fin L → Bool, singleSpinWeight a ω y

/-- Sum formula for `singleSpinZ`. -/
theorem singleSpinZ_eq_sum (L : ℕ) (a ω : ℝ) :
    singleSpinZ L a ω = ∑ y : Fin L → Bool, singleSpinWeight a ω y := by
  rfl

/-- Positivity of `singleSpinZ`. -/
theorem singleSpinZ_pos (L : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    0 < singleSpinZ L a ω :=
  Finset.sum_pos (fun y _ ↦ singleSpinWeight_pos ha hω y) Finset.univ_nonempty

/-- Factorized `n`-spin trajectory weight with decoupled parameters `(a, ω)`. -/
noncomputable def tiltedWeight (n L : ℕ) (a ω : ℝ) (x : Fin L → Fin n → Bool) : ℝ :=
  ∏ j : Fin n, singleSpinWeight a ω (fun i ↦ x i j)

/-- Positivity of `tiltedWeight`. -/
theorem tiltedWeight_pos (n L : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (x : Fin L → Fin n → Bool) :
    0 < tiltedWeight n L a ω x :=
  Finset.prod_pos fun _ _ ↦ singleSpinWeight_pos ha hω _

/-- Factorized `n`-spin partition function `Z̃(n, L, a, ω)`. -/
noncomputable def tiltedPartitionFn (n L : ℕ) (a ω : ℝ) : ℝ :=
  ∑ x : Fin L → Fin n → Bool, tiltedWeight n L a ω x

/-- Exact product factorization `tiltedPartitionFn n L a ω = (singleSpinZ L a ω) ^ n`. -/
theorem tiltedPartitionFn_eq_pow (n L : ℕ) (a ω : ℝ) :
    tiltedPartitionFn n L a ω = (singleSpinZ L a ω) ^ n := by
  unfold tiltedPartitionFn tiltedWeight singleSpinZ
  let e : (Fin L → Fin n → Bool) ≃ (Fin n → Fin L → Bool) :=
    Equiv.piComm (fun _ _ ↦ Bool)
  rw [Fintype.sum_equiv e
    (fun x ↦ ∏ j : Fin n, singleSpinWeight a ω (fun i ↦ x i j))
    (fun y ↦ ∏ j : Fin n, singleSpinWeight a ω (y j)) (fun _ ↦ rfl)]
  rw [← Fintype.prod_sum (fun _ : Fin n ↦ fun y : Fin L → Bool ↦ singleSpinWeight a ω y)]
  simp

/-- Positivity of `tiltedPartitionFn`. -/
theorem tiltedPartitionFn_pos (n L : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    0 < tiltedPartitionFn n L a ω := by
  rw [tiltedPartitionFn_eq_pow]
  exact pow_pos (singleSpinZ_pos L ha hω) n

/-- Factorized `n`-spin stationary PMF with decoupled parameters `(a, ω)`. -/
noncomputable def tiltedPMF (n L : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    PMF (Fin L → Fin n → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (tiltedWeight n L a ω x / tiltedPartitionFn n L a ω)) <| by
    have hZ : 0 < tiltedPartitionFn n L a ω := tiltedPartitionFn_pos n L ha hω
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun x _ ↦ div_nonneg (tiltedWeight_pos n L ha hω x).le hZ.le)]
    rw [← Finset.sum_div]
    change ENNReal.ofReal (tiltedPartitionFn n L a ω / tiltedPartitionFn n L a ω) = 1
    rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- Pointwise real value of `tiltedPMF`. -/
theorem tiltedPMF_apply_toReal (n L : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (x : Fin L → Fin n → Bool) :
    (tiltedPMF n L ha hω x).toReal =
      tiltedWeight n L a ω x / tiltedPartitionFn n L a ω := by
  have hZ : 0 < tiltedPartitionFn n L a ω := tiltedPartitionFn_pos n L ha hω
  rw [tiltedPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (tiltedWeight_pos n L ha hω x).le hZ.le)]

/-- Spin-by-spin product factorization of `tiltedPMF`. -/
theorem tiltedPMF_apply_toReal_eq_prod (n L : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (x : Fin L → Fin n → Bool) :
    (tiltedPMF n L ha hω x).toReal =
      ∏ j : Fin n, (singleSpinWeight a ω (fun i ↦ x i j) / singleSpinZ L a ω) := by
  rw [tiltedPMF_apply_toReal, tiltedPartitionFn_eq_pow, tiltedWeight, Finset.prod_div_distrib]
  simp

private def nextSliceEquiv (L : ℕ) : Fin L ≃ Fin L where
  toFun := nextSlice
  invFun i := ⟨(i.val + (L - 1)) % L, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  left_inv i := by
    ext
    have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    change ((nextSlice i).val + (L - 1)) % L = i.val
    rw [nextSlice_val, Nat.mod_add_mod]
    have h1 : i.val + 1 + (L - 1) = i.val + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    change (nextSlice ⟨(i.val + (L - 1)) % L, _⟩).val = i.val
    rw [nextSlice_val, Nat.mod_add_mod]
    have h1 : i.val + (L - 1) + 1 = i.val + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Unsymmetrized form of `singleSpinWeight`: the two half-field factors combine into `a^2` at
every slice via the cyclic bijection `nextSlice`. -/
theorem singleSpinWeight_eq_prod_sq {L : ℕ} (a ω : ℝ) (y : Fin L → Bool) :
    singleSpinWeight a ω y =
      (∏ i : Fin L, if y i = true then a ^ 2 else 1) *
        (∏ i : Fin L, worldlineFactor ω (y i) (y (nextSlice i))) := by
  unfold singleSpinWeight
  simp_rw [tmMat_apply, Finset.prod_mul_distrib]
  have hshift :
      (∏ i : Fin L, if y (nextSlice i) = true then a else 1) =
        ∏ i : Fin L, if y i = true then a else 1 :=
    Fintype.prod_equiv (nextSliceEquiv L) _ _ (fun _ ↦ rfl)
  rw [hshift]
  have hsq :
      (∏ i : Fin L, if y i = true then a else 1) *
          (∏ i : Fin L, if y i = true then a else 1) =
        ∏ i : Fin L, if y i = true then a ^ 2 else 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [← hsq]
  ring

/-- Exact match between `spikelessWeight` and `tiltedWeight` at
`(tmField L β s, trotterOmega L β s)`. -/
theorem spikelessWeight_eq_tiltedWeight {n L : ℕ} (hL : 0 < L) (β s : ℝ)
    (x : Fin L → Fin n → Bool) :
    spikelessWeight n L β s x = tiltedWeight n L (tmField L β s) (trotterOmega L β s) x := by
  have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  unfold tiltedWeight
  simp_rw [singleSpinWeight_eq_prod_sq, Finset.prod_mul_distrib]
  have hwl :
      (∏ j : Fin n, ∏ i : Fin L,
        worldlineFactor (trotterOmega L β s) (x i j) (x (nextSlice i) j)) =
        worldlineWeight (trotterOmega L β s) x := by
    rw [Finset.prod_comm, worldlineWeight_eq_prod]
  have hdiag :
      (∏ j : Fin n, ∏ i : Fin L, if x i j = true then tmField L β s ^ 2 else 1) =
        Real.exp (-(β * s / (L : ℝ)) * ∑ i : Fin L, spikelessCost (x i)) := by
    rw [Finset.prod_comm]
    have hstep : ∀ i : Fin L,
        (∏ j : Fin n, if x i j = true then tmField L β s ^ 2 else 1) =
          Real.exp (-(β * s / (L : ℝ)) * spikelessCost (x i)) := by
      intro i
      have hsq : tmField L β s ^ 2 = Real.exp (-(β * s / (L : ℝ))) := by
        unfold tmField
        rw [sq, ← Real.exp_add]
        congr 1; field_simp [hL_ne]; ring
      simp_rw [hsq]
      have hbit : ∀ j : Fin n,
          (if x i j = true then Real.exp (-(β * s / (L : ℝ))) else 1) =
            Real.exp (-(β * s / (L : ℝ)) * (if x i j = true then (1 : ℝ) else 0)) := by
        intro j; split_ifs <;> simp
      simp_rw [hbit, ← Real.exp_sum, ← Finset.mul_sum]
      congr 2
      rw [spikelessCost_eq_hammingWeight, hammingWeight_eq_sum]
    simp_rw [hstep, ← Real.exp_sum, ← Finset.mul_sum]
  rw [hwl, hdiag, spikelessWeight_eq, costWeight_eq]

/-- Exact match between `spikelessPartitionFn` and `tiltedPartitionFn`. -/
theorem spikelessPartitionFn_eq_tiltedPartitionFn {n L : ℕ} (hL : 0 < L) (β s : ℝ) :
    spikelessPartitionFn n L β s =
      tiltedPartitionFn n L (tmField L β s) (trotterOmega L β s) := by
  rw [spikelessPartitionFn_eq_sum, tiltedPartitionFn]
  exact Finset.sum_congr rfl fun x _ ↦ spikelessWeight_eq_tiltedWeight hL β s x

/-- Exact match between `spikelessPMF` and `tiltedPMF`. -/
theorem spikelessPMF_eq_tiltedPMF {n L : ℕ} {β s : ℝ} (hL : 0 < L) (hβ : 0 < β) (hs : s < 1) :
    spikelessPMF n L hL hβ hs =
      tiltedPMF n L (tmField_pos L β s) (trotterOmega_pos hL hβ hs) := by
  ext x
  have h1 : (spikelessPMF n L hL hβ hs x).toReal =
      (tiltedPMF n L (tmField_pos L β s) (trotterOmega_pos hL hβ hs) x).toReal := by
    rw [spikelessPMF_apply_toReal, tiltedPMF_apply_toReal,
      spikelessWeight_eq_tiltedWeight hL β s x, spikelessPartitionFn_eq_tiltedPartitionFn hL β s]
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h1

/-- Exact ratio between two `tiltedWeight`s sharing the same transverse parameter `ω`. -/
theorem tiltedWeight_ratio_same_omega {n L : ℕ} {β s δ ω : ℝ} (hL : 0 < L)
    (x : Fin L → Fin n → Bool) :
    tiltedWeight n L (tmField L β s) ω x =
      tiltedWeight n L (tmField L β (s - δ)) ω x *
        Real.exp (-(β * δ / (L : ℝ)) * ∑ i : Fin L, (hammingWeight (x i) : ℝ)) := by
  have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  unfold tiltedWeight
  simp_rw [singleSpinWeight_eq_prod_sq, Finset.prod_mul_distrib]
  have hdiag :
      (∏ j : Fin n, ∏ i : Fin L, if x i j = true then tmField L β s ^ 2 else 1) =
        (∏ j : Fin n, ∏ i : Fin L, if x i j = true then tmField L β (s - δ) ^ 2 else 1) *
          Real.exp (-(β * δ / (L : ℝ)) * ∑ i : Fin L, (hammingWeight (x i) : ℝ)) := by
    have hsplit : ∀ j : Fin n, ∀ i : Fin L,
        (if x i j = true then tmField L β s ^ 2 else 1) =
          (if x i j = true then tmField L β (s - δ) ^ 2 else 1) *
            Real.exp (-(β * δ / (L : ℝ)) * (if x i j = true then (1 : ℝ) else 0)) := by
      intro j i
      split_ifs
      · unfold tmField
        rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; field_simp [hL_ne]; ring
      · simp
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_comm]
    simp_rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hammingWeight_eq_sum (x i)).symm
  rw [hdiag]
  ring

/-! ### Closed-Form Spectral Decomposition of `tmMat a ω` -/

/-- Half-trace `(1 + a^2) / 2` of `tmMat a ω`. -/
noncomputable def tmHalfTrace (a : ℝ) : ℝ := (1 + a ^ 2) / 2

/-- Half-diagonal-difference `(1 - a^2) / 2` of `tmMat a ω`. -/
noncomputable def tmHalfDiff (a : ℝ) : ℝ := (1 - a ^ 2) / 2

/-- Off-diagonal entry `a tanh ω` of `tmMat a ω`. -/
noncomputable def tmOffDiag (a ω : ℝ) : ℝ := a * Real.tanh ω

/-- Half-spectral-gap `R = √(((1 - a^2)/2)^2 + (a tanh ω)^2)`. -/
noncomputable def tmRad (a ω : ℝ) : ℝ :=
  Real.sqrt (tmHalfDiff a ^ 2 + tmOffDiag a ω ^ 2)

/-- Leading eigenvalue `λ_+ = (1 + a^2)/2 + R` of `tmMat a ω`. -/
noncomputable def tmLambdaPlus (a ω : ℝ) : ℝ := tmHalfTrace a + tmRad a ω

/-- Subleading eigenvalue `λ_- = (1 + a^2)/2 - R` of `tmMat a ω`. -/
noncomputable def tmLambdaMinus (a ω : ℝ) : ℝ := tmHalfTrace a - tmRad a ω

/-- Spectral decay ratio `r = λ_- / λ_+`. -/
noncomputable def tmRatio (a ω : ℝ) : ℝ := tmLambdaMinus a ω / tmLambdaPlus a ω

/-- Stationary single-bit `1`-probability `p_∞ = (R - (1 - a^2)/2) / (2 R)`. -/
noncomputable def tmPInf (a ω : ℝ) : ℝ := (tmRad a ω - tmHalfDiff a) / (2 * tmRad a ω)

/-- Finite-`L` single-slice `1`-probability `p_L = (p_∞ + r^L (1 - p_∞)) / (1 + r^L)`. -/
noncomputable def tmPFinite (L : ℕ) (a ω : ℝ) : ℝ :=
  (tmPInf a ω + tmRatio a ω ^ L * (1 - tmPInf a ω)) / (1 + tmRatio a ω ^ L)

/-- Leading rank-1 spectral projector `P_+` of `tmMat a ω`. -/
noncomputable def tmProjPlus (a ω : ℝ) : Matrix Bool Bool ℝ
  | false, false => (tmRad a ω + tmHalfDiff a) / (2 * tmRad a ω)
  | false, true  => tmOffDiag a ω / (2 * tmRad a ω)
  | true,  false => tmOffDiag a ω / (2 * tmRad a ω)
  | true,  true  => (tmRad a ω - tmHalfDiff a) / (2 * tmRad a ω)

/-- Subleading rank-1 spectral projector `P_-` of `tmMat a ω`. -/
noncomputable def tmProjMinus (a ω : ℝ) : Matrix Bool Bool ℝ
  | false, false => (tmRad a ω - tmHalfDiff a) / (2 * tmRad a ω)
  | false, true  => -tmOffDiag a ω / (2 * tmRad a ω)
  | true,  false => -tmOffDiag a ω / (2 * tmRad a ω)
  | true,  true  => (tmRad a ω + tmHalfDiff a) / (2 * tmRad a ω)

/-- Positivity of `Real.tanh ω` for `ω > 0`. -/
theorem tanh_pos_of_pos {ω : ℝ} (hω : 0 < ω) : 0 < Real.tanh ω := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsinh : 0 < Real.sinh ω := by
    rw [Real.sinh_eq]
    have hlt : Real.exp (-ω) < Real.exp ω := Real.exp_lt_exp.mpr (by linarith)
    linarith
  exact div_pos hsinh (Real.cosh_pos ω)

/-- Strict upper bound `Real.tanh ω < 1` for all `ω : ℝ`. -/
theorem tanh_lt_one (ω : ℝ) : Real.tanh ω < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos ω), Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-ω)]

theorem tmOffDiag_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) : 0 < tmOffDiag a ω :=
  mul_pos ha (tanh_pos_of_pos hω)

theorem tmRad_sq (a ω : ℝ) : tmRad a ω ^ 2 = tmHalfDiff a ^ 2 + tmOffDiag a ω ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem tmRad_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) : 0 < tmRad a ω := by
  unfold tmRad
  have hc : 0 < tmOffDiag a ω := tmOffDiag_pos ha hω
  exact Real.sqrt_pos.mpr (by positivity)

theorem tmHalfDiff_lt_tmRad {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    |tmHalfDiff a| < tmRad a ω := by
  have hR : 0 < tmRad a ω := tmRad_pos ha hω
  have hc : 0 < tmOffDiag a ω := tmOffDiag_pos ha hω
  have hsq : |tmHalfDiff a| ^ 2 < tmRad a ω ^ 2 := by
    rw [sq_abs, tmRad_sq]; nlinarith
  nlinarith [abs_nonneg (tmHalfDiff a)]

theorem tmLambdaPlus_mul_tmLambdaMinus (a ω : ℝ) :
    tmLambdaPlus a ω * tmLambdaMinus a ω = a ^ 2 * (1 - Real.tanh ω ^ 2) := by
  unfold tmLambdaPlus tmLambdaMinus
  have h1 : (tmHalfTrace a + tmRad a ω) * (tmHalfTrace a - tmRad a ω) =
      tmHalfTrace a ^ 2 - tmRad a ω ^ 2 := by ring
  rw [h1, tmRad_sq]
  unfold tmHalfTrace tmHalfDiff tmOffDiag
  ring

theorem tmLambdaPlus_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) : 0 < tmLambdaPlus a ω := by
  unfold tmLambdaPlus tmHalfTrace
  have hR : 0 < tmRad a ω := tmRad_pos ha hω
  positivity

theorem tmLambdaMinus_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) : 0 < tmLambdaMinus a ω := by
  have hprod : 0 < tmLambdaPlus a ω * tmLambdaMinus a ω := by
    rw [tmLambdaPlus_mul_tmLambdaMinus]
    have ht0 : 0 < Real.tanh ω := tanh_pos_of_pos hω
    have ht1 : Real.tanh ω < 1 := tanh_lt_one ω
    have h1 : 0 < 1 - Real.tanh ω ^ 2 := by nlinarith
    positivity
  exact pos_of_mul_pos_right hprod (tmLambdaPlus_pos ha hω).le

theorem tmLambdaMinus_lt_tmLambdaPlus {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    tmLambdaMinus a ω < tmLambdaPlus a ω := by
  unfold tmLambdaMinus tmLambdaPlus
  linarith [tmRad_pos ha hω]

theorem tmRatio_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) : 0 < tmRatio a ω :=
  div_pos (tmLambdaMinus_pos ha hω) (tmLambdaPlus_pos ha hω)

theorem tmRatio_lt_one {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) : tmRatio a ω < 1 :=
  (div_lt_one (tmLambdaPlus_pos ha hω)).mpr (tmLambdaMinus_lt_tmLambdaPlus ha hω)

theorem tmPInf_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) : 0 < tmPInf a ω := by
  unfold tmPInf
  have hR : 0 < tmRad a ω := tmRad_pos ha hω
  have hlt : tmHalfDiff a < tmRad a ω := (abs_lt.mp (tmHalfDiff_lt_tmRad ha hω)).2
  exact div_pos (by linarith) (by positivity)

theorem tmPInf_le_half {a ω : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hω : 0 < ω) :
    tmPInf a ω ≤ 1 / 2 := by
  unfold tmPInf
  have hR : 0 < tmRad a ω := tmRad_pos ha hω
  have hd : 0 ≤ tmHalfDiff a := by unfold tmHalfDiff; nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem tmPInf_lt_one {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) : tmPInf a ω < 1 := by
  unfold tmPInf
  have hR : 0 < tmRad a ω := tmRad_pos ha hω
  have hgt : -tmRad a ω < tmHalfDiff a := (abs_lt.mp (tmHalfDiff_lt_tmRad ha hω)).1
  rw [div_lt_one (by positivity)]
  linarith

theorem tmPFinite_sub_tmPInf {L : ℕ} {a ω : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hω : 0 < ω) :
    0 ≤ tmPFinite L a ω - tmPInf a ω ∧ tmPFinite L a ω - tmPInf a ω ≤ tmRatio a ω ^ L := by
  have hr0 : 0 < tmRatio a ω := tmRatio_pos ha hω
  have hrL : 0 ≤ tmRatio a ω ^ L := pow_nonneg hr0.le L
  have hden : 0 < 1 + tmRatio a ω ^ L := by linarith
  have hp0 : 0 < tmPInf a ω := tmPInf_pos ha hω
  have hp_half : tmPInf a ω ≤ 1 / 2 := tmPInf_le_half ha ha1 hω
  have hid : tmPFinite L a ω - tmPInf a ω =
      tmRatio a ω ^ L * (1 - 2 * tmPInf a ω) / (1 + tmRatio a ω ^ L) := by
    unfold tmPFinite
    field_simp [hden.ne']
    ring
  rw [hid]
  constructor
  · exact div_nonneg (mul_nonneg hrL (by linarith)) hden.le
  · rw [div_le_iff₀ hden]
    nlinarith

theorem tmPFinite_mem_Ioo {L : ℕ} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    0 < tmPFinite L a ω ∧ tmPFinite L a ω < 1 := by
  have hr0 : 0 < tmRatio a ω := tmRatio_pos ha hω
  have hp0 : 0 < tmPInf a ω := tmPInf_pos ha hω
  have hp1 : tmPInf a ω < 1 := tmPInf_lt_one ha hω
  have hden : 0 < 1 + tmRatio a ω ^ L := by positivity
  unfold tmPFinite
  constructor
  · exact div_pos (by nlinarith [pow_pos hr0 L]) hden
  · rw [div_lt_one hden]; nlinarith [pow_pos hr0 L]

/-- Projector completeness `P_+ + P_- = 1`. -/
theorem tmProjPlus_add_tmProjMinus {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    tmProjPlus a ω + tmProjMinus a ω = 1 := by
  have hR : tmRad a ω ≠ 0 := (tmRad_pos ha hω).ne'
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [tmProjPlus, tmProjMinus] <;>
    field_simp [hR] <;> ring

/-- Projector idempotence `P_+ * P_+ = P_+`. -/
theorem tmProjPlus_mul_self {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    tmProjPlus a ω * tmProjPlus a ω = tmProjPlus a ω := by
  have hR : tmRad a ω ≠ 0 := (tmRad_pos ha hω).ne'
  have hsq : tmRad a ω ^ 2 = tmHalfDiff a ^ 2 + tmOffDiag a ω ^ 2 := tmRad_sq a ω
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, tmProjPlus] <;>
    (field_simp [hR]; nlinarith [hsq])

/-- Projector idempotence `P_- * P_- = P_-`. -/
theorem tmProjMinus_mul_self {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    tmProjMinus a ω * tmProjMinus a ω = tmProjMinus a ω := by
  have hR : tmRad a ω ≠ 0 := (tmRad_pos ha hω).ne'
  have hsq : tmRad a ω ^ 2 = tmHalfDiff a ^ 2 + tmOffDiag a ω ^ 2 := tmRad_sq a ω
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, tmProjMinus] <;>
    (field_simp [hR]; nlinarith [hsq])

/-- Projector orthogonality `P_+ * P_- = 0`. -/
theorem tmProjPlus_mul_tmProjMinus {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    tmProjPlus a ω * tmProjMinus a ω = 0 := by
  have hR : tmRad a ω ≠ 0 := (tmRad_pos ha hω).ne'
  have hsq : tmRad a ω ^ 2 = tmHalfDiff a ^ 2 + tmOffDiag a ω ^ 2 := tmRad_sq a ω
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, tmProjPlus, tmProjMinus, Matrix.zero_apply] <;>
    (field_simp [hR]; nlinarith [hsq])

/-- Projector orthogonality `P_- * P_+ = 0`. -/
theorem tmProjMinus_mul_tmProjPlus {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    tmProjMinus a ω * tmProjPlus a ω = 0 := by
  have hR : tmRad a ω ≠ 0 := (tmRad_pos ha hω).ne'
  have hsq : tmRad a ω ^ 2 = tmHalfDiff a ^ 2 + tmOffDiag a ω ^ 2 := tmRad_sq a ω
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, tmProjPlus, tmProjMinus, Matrix.zero_apply] <;>
    (field_simp [hR]; nlinarith [hsq])

/-- Exact spectral decomposition `tmMat a ω = λ_+ • P_+ + λ_- • P_-`. -/
theorem tmMat_eq_spectral {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    tmMat a ω = tmLambdaPlus a ω • tmProjPlus a ω + tmLambdaMinus a ω • tmProjMinus a ω := by
  have hR : tmRad a ω ≠ 0 := (tmRad_pos ha hω).ne'
  have hwf_tt : worldlineFactor ω true true = 1 := worldlineFactor_self ω true
  have hwf_ff : worldlineFactor ω false false = 1 := worldlineFactor_self ω false
  have hwf_tf : worldlineFactor ω true false = Real.tanh ω :=
    worldlineFactor_of_ne ω (by decide)
  have hwf_ft : worldlineFactor ω false true = Real.tanh ω :=
    worldlineFactor_of_ne ω (by decide)
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tmMat, hwf_tt, hwf_ff, hwf_tf,
      hwf_ft, tmProjPlus, tmProjMinus, tmLambdaPlus, tmLambdaMinus, tmHalfTrace, tmHalfDiff,
      tmOffDiag, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one] <;>
    (field_simp [hR]; ring)

/-- Exact spectral decomposition of all powers `tmMat a ω ^ g = λ_+^g • P_+ + λ_-^g • P_-`. -/
theorem tmMat_pow_eq {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (g : ℕ) :
    tmMat a ω ^ g =
      tmLambdaPlus a ω ^ g • tmProjPlus a ω + tmLambdaMinus a ω ^ g • tmProjMinus a ω := by
  induction g with
  | zero =>
    simp [tmProjPlus_add_tmProjMinus ha hω]
  | succ g ih =>
    rw [pow_succ, ih, tmMat_eq_spectral ha hω]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      tmProjPlus_mul_self ha hω, tmProjMinus_mul_self ha hω,
      tmProjPlus_mul_tmProjMinus ha hω, tmProjMinus_mul_tmProjPlus ha hω,
      smul_zero, add_zero, zero_add]
    rw [pow_succ, pow_succ, mul_comm (tmLambdaPlus a ω), mul_comm (tmLambdaMinus a ω)]

/-- Rank-1 factorization `P_+(u, v) = √(bernProb p_∞ u) * √(bernProb p_∞ v)`. -/
theorem tmProjPlus_eq_sqrt_bernProb {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (u v : Bool) :
    tmProjPlus a ω u v =
      Real.sqrt (bernProb (tmPInf a ω) u) * Real.sqrt (bernProb (tmPInf a ω) v) := by
  have hR : 0 < tmRad a ω := tmRad_pos ha hω
  have hc : 0 < tmOffDiag a ω := tmOffDiag_pos ha hω
  have hp0 : 0 < tmPInf a ω := tmPInf_pos ha hω
  have hp1 : tmPInf a ω < 1 := tmPInf_lt_one ha hω
  have h1p : 1 - tmPInf a ω = (tmRad a ω + tmHalfDiff a) / (2 * tmRad a ω) := by
    unfold tmPInf; field_simp [hR.ne']; ring
  have hprod : tmPInf a ω * (1 - tmPInf a ω) = (tmOffDiag a ω / (2 * tmRad a ω)) ^ 2 := by
    rw [h1p]; unfold tmPInf
    have hsq := tmRad_sq a ω
    field_simp [hR.ne']; nlinarith
  fin_cases u <;> fin_cases v
  · simp only [tmProjPlus, bernProb_true]
    rw [Real.mul_self_sqrt hp0.le]; rfl
  · simp only [tmProjPlus, bernProb_true, bernProb_false]
    rw [← Real.sqrt_mul hp0.le, hprod,
      Real.sqrt_sq (div_nonneg hc.le (by positivity))]
  · simp only [tmProjPlus, bernProb_true, bernProb_false]
    rw [← Real.sqrt_mul (sub_pos.mpr hp1).le, mul_comm (1 - tmPInf a ω), hprod,
      Real.sqrt_sq (div_nonneg hc.le (by positivity))]
  · simp only [tmProjPlus, bernProb_false]
    rw [Real.mul_self_sqrt (sub_pos.mpr hp1).le, h1p]

/-- Cyclic product of `P_+` along any closed tuple equals the i.i.d. Bernoulli product. -/
theorem prod_tmProjPlus_cyclic {k : ℕ} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (b : Fin k → Bool) :
    ∏ r : Fin k, tmProjPlus a ω (b r) (b (nextSlice r)) =
      ∏ r : Fin k, bernProb (tmPInf a ω) (b r) := by
  simp_rw [tmProjPlus_eq_sqrt_bernProb ha hω, Finset.prod_mul_distrib]
  have hshift :
      (∏ r : Fin k, Real.sqrt (bernProb (tmPInf a ω) (b (nextSlice r)))) =
        ∏ r : Fin k, Real.sqrt (bernProb (tmPInf a ω) (b r)) :=
    Fintype.prod_equiv (nextSliceEquiv k) _ _ (fun _ ↦ rfl)
  rw [hshift, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hb : 0 ≤ bernProb (tmPInf a ω) (b r) :=
    bernProb_nonneg (tmPInf_pos ha hω).le (tmPInf_lt_one ha hω).le (b r)
  exact Real.mul_self_sqrt hb

/-- Entrywise bounds for `tmProjPlus`, `tmProjMinus`, and normalized powers `tmMat^g / λ_+^g`. -/
theorem tmProjPlus_mem_Icc {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (u v : Bool) :
    0 ≤ tmProjPlus a ω u v ∧ tmProjPlus a ω u v ≤ 1 := by
  have hR : 0 < tmRad a ω := tmRad_pos ha hω
  have hp0 : 0 < tmPInf a ω := tmPInf_pos ha hω
  have hp1 : tmPInf a ω < 1 := tmPInf_lt_one ha hω
  rw [tmProjPlus_eq_sqrt_bernProb ha hω]
  have hu0 : 0 ≤ bernProb (tmPInf a ω) u := bernProb_nonneg hp0.le hp1.le u
  have hv0 : 0 ≤ bernProb (tmPInf a ω) v := bernProb_nonneg hp0.le hp1.le v
  have hu1 : bernProb (tmPInf a ω) u ≤ 1 := by
    cases u
    · rw [bernProb_false]; linarith
    · rw [bernProb_true]; linarith
  have hv1 : bernProb (tmPInf a ω) v ≤ 1 := by
    cases v
    · rw [bernProb_false]; linarith
    · rw [bernProb_true]; linarith
  constructor
  · positivity
  · calc Real.sqrt (bernProb (tmPInf a ω) u) * Real.sqrt (bernProb (tmPInf a ω) v)
        ≤ Real.sqrt 1 * Real.sqrt 1 :=
          mul_le_mul (Real.sqrt_le_sqrt hu1) (Real.sqrt_le_sqrt hv1) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = 1 := by simp

/-- Entrywise bound `|tmProjMinus a ω u v| ≤ 1`. -/
theorem abs_tmProjMinus_le_one {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (u v : Bool) :
    |tmProjMinus a ω u v| ≤ 1 := by
  have hR : 0 < tmRad a ω := tmRad_pos ha hω
  have hc : 0 < tmOffDiag a ω := tmOffDiag_pos ha hω
  have hlt := abs_lt.mp (tmHalfDiff_lt_tmRad ha hω)
  have hcR : tmOffDiag a ω ≤ tmRad a ω := by
    have hsq := tmRad_sq a ω; nlinarith
  fin_cases u <;> fin_cases v <;> simp only [tmProjMinus, abs_le]
  · constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  · constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  · constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  · constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith

/-- Every entry of the normalized matrix power `tmMat a ω ^ g / λ_+^g` lies in `[0, 1]`. -/
theorem tmMat_pow_div_mem_Icc {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (g : ℕ) (u v : Bool) :
    0 ≤ (tmMat a ω ^ g) u v / tmLambdaPlus a ω ^ g ∧
      (tmMat a ω ^ g) u v / tmLambdaPlus a ω ^ g ≤ 1 := by
  have hlp : 0 < tmLambdaPlus a ω := tmLambdaPlus_pos ha hω
  have hlm : 0 < tmLambdaMinus a ω := tmLambdaMinus_pos ha hω
  have hr0 : 0 < tmRatio a ω := tmRatio_pos ha hω
  have hr1 : tmRatio a ω < 1 := tmRatio_lt_one ha hω
  have hnonneg : 0 ≤ (tmMat a ω ^ g) u v := by
    induction g generalizing u v with
    | zero =>
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ g ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w) (tmMat_pos ha hω w v).le
  have hrL1 : tmRatio a ω ^ g ≤ 1 := pow_le_one₀ hr0.le hr1.le
  refine ⟨div_nonneg hnonneg (pow_pos hlp g).le, ?_⟩
  have hform : (tmMat a ω ^ g) u v / tmLambdaPlus a ω ^ g =
      tmProjPlus a ω u v + tmRatio a ω ^ g * tmProjMinus a ω u v := by
    rw [tmMat_pow_eq ha hω g]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tmRatio, div_pow]
    field_simp [(pow_pos hlp g).ne']
  rw [hform]
  have hR : 0 < tmRad a ω := tmRad_pos ha hω
  have hc : 0 < tmOffDiag a ω := tmOffDiag_pos ha hω
  have hlt := abs_lt.mp (tmHalfDiff_lt_tmRad ha hω)
  have hcR : tmOffDiag a ω ≤ tmRad a ω := by have := tmRad_sq a ω; nlinarith
  have hsum1 : tmProjPlus a ω u v + tmProjMinus a ω u v = (1 : Matrix Bool Bool ℝ) u v := by
    have := congr_fun (congr_fun (tmProjPlus_add_tmProjMinus ha hω) u) v
    simpa using this
  fin_cases u <;> fin_cases v
  · have hm : 0 ≤ tmProjMinus a ω true true := by
      simp only [tmProjMinus]; exact div_nonneg (by linarith) (by positivity)
    have h1 : tmProjPlus a ω true true + tmProjMinus a ω true true = 1 := by simpa using hsum1
    nlinarith
  · have hm : tmProjMinus a ω true false ≤ 0 := by
      simp only [tmProjMinus]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hp : tmProjPlus a ω true false ≤ 1 := (tmProjPlus_mem_Icc ha hω true false).2
    nlinarith [pow_nonneg hr0.le g]
  · have hm : tmProjMinus a ω false true ≤ 0 := by
      simp only [tmProjMinus]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hp : tmProjPlus a ω false true ≤ 1 := (tmProjPlus_mem_Icc ha hω false true).2
    nlinarith [pow_nonneg hr0.le g]
  · have hm : 0 ≤ tmProjMinus a ω false false := by
      simp only [tmProjMinus]; exact div_nonneg (by linarith) (by positivity)
    have h1 : tmProjPlus a ω false false + tmProjMinus a ω false false = 1 := by simpa using hsum1
    nlinarith

theorem abs_tmMat_pow_div_sub_tmProjPlus {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (g : ℕ)
    (u v : Bool) :
    |(tmMat a ω ^ g) u v / tmLambdaPlus a ω ^ g - tmProjPlus a ω u v| ≤ tmRatio a ω ^ g := by
  have hlp : 0 < tmLambdaPlus a ω := tmLambdaPlus_pos ha hω
  have hr0 : 0 < tmRatio a ω := tmRatio_pos ha hω
  have hform : (tmMat a ω ^ g) u v / tmLambdaPlus a ω ^ g - tmProjPlus a ω u v =
      tmRatio a ω ^ g * tmProjMinus a ω u v := by
    rw [tmMat_pow_eq ha hω g]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tmRatio, div_pow]
    field_simp [(pow_pos hlp g).ne']
    ring
  rw [hform, abs_mul, abs_of_nonneg (pow_nonneg hr0.le g)]
  calc tmRatio a ω ^ g * |tmProjMinus a ω u v|
      ≤ tmRatio a ω ^ g * 1 :=
        mul_le_mul_of_nonneg_left (abs_tmProjMinus_le_one ha hω u v) (pow_nonneg hr0.le g)
    _ = tmRatio a ω ^ g := mul_one _

/-! ### Uniform Spectral Decay, Constant-Trajectory Bound, and `p_∞` Quantitative Control -/

/-- Elementary lower bound `tanh ω ≥ ω / (1 + ω)` for `ω ≥ 0`. -/
theorem div_one_add_le_tanh {ω : ℝ} (hω : 0 ≤ ω) : ω / (1 + ω) ≤ Real.tanh ω := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he_pos : 0 < Real.exp ω := Real.exp_pos ω
  have h2e : 1 + 2 * ω ≤ Real.exp (2 * ω) := by
    have := Real.add_one_le_exp (2 * ω); linarith
  have hrew : ((Real.exp ω - Real.exp (-ω)) / 2) / ((Real.exp ω + Real.exp (-ω)) / 2) =
      (Real.exp (2 * ω) - 1) / (Real.exp (2 * ω) + 1) := by
    have hmul : Real.exp (2 * ω) = Real.exp ω * Real.exp ω := by
      rw [← Real.exp_add]; congr 1; ring
    have hneg : Real.exp (-ω) = (Real.exp ω)⁻¹ := Real.exp_neg ω
    rw [hmul, hneg]
    have hden1 : Real.exp ω + (Real.exp ω)⁻¹ ≠ 0 := by positivity
    have hden2 : Real.exp ω * Real.exp ω + 1 ≠ 0 := by positivity
    field_simp [he_pos.ne', hden1, hden2]
  rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Uniform spectral decay bound: for `a = exp (-x)` with `x ≥ 0`, `ω > 0`, and `2 x + ω ≤ 1`,
`tmRatio (exp (-x)) ω ≤ exp (-(2 x + ω) / 8)`. -/
theorem tmRatio_exp_le_exp {x ω : ℝ} (hx : 0 ≤ x) (hω : 0 < ω) (hsum : 2 * x + ω ≤ 1) :
    tmRatio (Real.exp (-x)) ω ≤ Real.exp (-((2 * x + ω) / 8)) := by
  set a := Real.exp (-x)
  have ha : 0 < a := Real.exp_pos (-x)
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hR_le_mu : tmRad a ω ≤ tmHalfTrace a := by
    have hsq : tmRad a ω ^ 2 ≤ tmHalfTrace a ^ 2 := by
      rw [tmRad_sq]
      have ht1 : Real.tanh ω < 1 := tanh_lt_one ω
      have ht0 : 0 < Real.tanh ω := tanh_pos_of_pos hω
      have hth_sq : Real.tanh ω ^ 2 ≤ 1 := by nlinarith
      have hprod_le : (a * Real.tanh ω) ^ 2 ≤ a ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg a]
      unfold tmHalfTrace tmHalfDiff tmOffDiag
      have hdiff : ((1 + a ^ 2) / 2) ^ 2 - ((1 - a ^ 2) / 2) ^ 2 = a ^ 2 := by ring
      linarith
    have hmu : 0 ≤ tmHalfTrace a := by unfold tmHalfTrace; positivity
    nlinarith [tmRad_pos ha hω]
  have hmu_le1 : tmHalfTrace a ≤ 1 := by unfold tmHalfTrace; nlinarith
  have hlp_le2 : tmLambdaPlus a ω ≤ 2 := by unfold tmLambdaPlus; linarith
  have hlp_pos : 0 < tmLambdaPlus a ω := tmLambdaPlus_pos ha hω
  have hR_pos : 0 < tmRad a ω := tmRad_pos ha hω
  have hr_le : tmRatio a ω ≤ 1 - tmRad a ω := by
    unfold tmRatio tmLambdaMinus
    rw [div_le_iff₀ hlp_pos]
    unfold tmLambdaPlus at hlp_le2 ⊢
    nlinarith
  have hd_ge : x / 2 ≤ tmHalfDiff a := by
    have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by
      have := Real.add_one_le_exp (2 * x); linarith
    have h2 : a ^ 2 = (Real.exp (2 * x))⁻¹ := by
      dsimp only [a]; rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    have h3 : a ^ 2 ≤ (1 + 2 * x)⁻¹ := by rw [h2]; exact inv_anti₀ (by positivity) h1
    have h4 : 1 - a ^ 2 ≥ 2 * x / (1 + 2 * x) := by
      have h5 : 1 - (1 + 2 * x)⁻¹ = 2 * x / (1 + 2 * x) := by
        field_simp [(by positivity : (0 : ℝ) < 1 + 2 * x).ne']; ring
      linarith
    have h6 : 2 * x / 2 ≤ 2 * x / (1 + 2 * x) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    unfold tmHalfDiff; linarith
  have hc_ge : ω / 4 ≤ tmOffDiag a ω := by
    have ha_ge : 1 / 2 ≤ a := by
      have h1 := Real.add_one_le_exp (-x); dsimp only [a]; linarith
    have ht_ge : ω / 2 ≤ Real.tanh ω :=
      le_trans (div_le_div_of_nonneg_left hω.le (by positivity) (by linarith))
        (div_one_add_le_tanh hω.le)
    unfold tmOffDiag
    nlinarith
  have hR_ge : (2 * x + ω) / 8 ≤ tmRad a ω := by
    have hsq : tmRad a ω ^ 2 = tmHalfDiff a ^ 2 + tmOffDiag a ω ^ 2 := tmRad_sq a ω
    have h1 : tmHalfDiff a ≤ tmRad a ω := by nlinarith
    have h2 : tmOffDiag a ω ≤ tmRad a ω := by nlinarith
    linarith
  calc tmRatio a ω ≤ 1 - tmRad a ω := hr_le
    _ ≤ 1 - (2 * x + ω) / 8 := by linarith
    _ ≤ Real.exp (-((2 * x + ω) / 8)) := by
        have := Real.add_one_le_exp (-((2 * x + ω) / 8)); linarith

/-- Specialized uniform spectral decay bound for the spike-less model:
`tmRatio (tmField L β s) (trotterOmega L β s) ≤ exp (-β / (8 L))` whenever `β ≤ L`. -/
theorem tmRatio_spikeless_le_exp {L : ℕ} {β s : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hβL : β ≤ (L : ℝ)) :
    tmRatio (tmField L β s) (trotterOmega L β s) ≤ Real.exp (-(β / (8 * (L : ℝ)))) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let x : ℝ := β * s / (2 * (L : ℝ))
  have hx : 0 ≤ x := by positivity
  have hω : 0 < trotterOmega L β s := trotterOmega_pos hL hβ hs1
  have hsum : 2 * x + trotterOmega L β s = β / (L : ℝ) := by
    dsimp only [x]; rw [trotterOmega_eq]; field_simp [hL_pos.ne']; ring
  have hsum_le : 2 * x + trotterOmega L β s ≤ 1 := by
    rw [hsum, div_le_one hL_pos]; exact hβL
  have ha : tmField L β s = Real.exp (-x) := by
    unfold tmField; dsimp only [x]; congr 1; ring
  rw [ha]
  have h := tmRatio_exp_le_exp hx hω hsum_le
  rw [hsum] at h
  have heq : -((β / (L : ℝ)) / 8) = -(β / (8 * (L : ℝ))) := by ring
  rwa [heq] at h

/-- Specialized uniform spectral decay bound for the tilted transfer matrix at
`(tmField L β (s - δ), trotterOmega L β s)` whenever `0 ≤ s - δ`, `s < 1`, `0 ≤ δ`, and `β ≤ L`. -/
theorem tmRatio_tilted_le_exp {L : ℕ} {β s δ : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hsδ : 0 ≤ s - δ) (hs1 : s < 1) (hδ : 0 ≤ δ) (hβL : β ≤ (L : ℝ)) :
    tmRatio (tmField L β (s - δ)) (trotterOmega L β s) ≤
      Real.exp (-(β * (1 - δ) / (8 * (L : ℝ)))) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let x : ℝ := β * (s - δ) / (2 * (L : ℝ))
  have hx : 0 ≤ x := by positivity
  have hω : 0 < trotterOmega L β s := trotterOmega_pos hL hβ hs1
  have hsum : 2 * x + trotterOmega L β s = β * (1 - δ) / (L : ℝ) := by
    dsimp only [x]; rw [trotterOmega_eq]; field_simp [hL_pos.ne']; ring
  have hsum_le : 2 * x + trotterOmega L β s ≤ 1 := by
    rw [hsum, div_le_one hL_pos]
    nlinarith only [hβ, hδ, hβL]
  have ha : tmField L β (s - δ) = Real.exp (-x) := by
    unfold tmField; dsimp only [x]; congr 1; ring
  rw [ha]
  have h := tmRatio_exp_le_exp hx hω hsum_le
  rw [hsum] at h
  have heq : -((β * (1 - δ) / (L : ℝ)) / 8) = -(β * (1 - δ) / (8 * (L : ℝ))) := by ring
  rwa [heq] at h

/-- Universal upper bound `λ_+ ≤ exp ω` for `0 < a ≤ 1` and `ω > 0`. -/
theorem tmLambdaPlus_le_exp {a ω : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hω : 0 < ω) :
    tmLambdaPlus a ω ≤ Real.exp ω := by
  have hd : 0 ≤ tmHalfDiff a := by unfold tmHalfDiff; nlinarith
  have hc : 0 < tmOffDiag a ω := tmOffDiag_pos ha hω
  have hR_le : tmRad a ω ≤ tmHalfDiff a + tmOffDiag a ω := by
    have hsq := tmRad_sq a ω
    nlinarith [tmRad_pos ha hω]
  have hlp_le : tmLambdaPlus a ω ≤ 1 + Real.tanh ω := by
    unfold tmLambdaPlus tmHalfTrace tmHalfDiff tmOffDiag at *
    have ht : 0 < Real.tanh ω := tanh_pos_of_pos hω
    nlinarith
  have h1tanh : 1 + Real.tanh ω ≤ Real.exp ω := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he : 0 < Real.exp ω := Real.exp_pos ω
    have hne : 0 < Real.exp (-ω) := Real.exp_pos (-ω)
    have hsum_ge2 : 2 ≤ Real.exp ω + Real.exp (-ω) := by
      have hprod : Real.exp ω * Real.exp (-ω) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [sq_nonneg (Real.exp ω - 1), hprod]
    have hden_pos : 0 < (Real.exp ω + Real.exp (-ω)) / 2 := by linarith
    have hid : 1 + ((Real.exp ω - Real.exp (-ω)) / 2) / ((Real.exp ω + Real.exp (-ω)) / 2) =
        Real.exp ω / ((Real.exp ω + Real.exp (-ω)) / 2) := by
      field_simp [hden_pos.ne']; ring
    rw [hid, div_le_iff₀ hden_pos]
    nlinarith
  exact hlp_le.trans h1tanh

/-- Critical interpolation parameter `s* = 4 - 2 √3` where `p_∞ → 1 / 4`. -/
noncomputable def sCrit : ℝ := 4 - 2 * Real.sqrt 3

theorem sCrit_bounds : (1 / 2 : ℝ) < sCrit ∧ sCrit < (3 / 5 : ℝ) := by
  unfold sCrit
  have hlo : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 3 < (1.75 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem two_mul_one_sub_sCrit_div : 2 * (1 - sCrit) / sCrit = Real.sqrt 3 := by
  have hs : 0 < sCrit := by linarith [sCrit_bounds.1]
  rw [div_eq_iff hs.ne']
  unfold sCrit
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private noncomputable def pInfOfRatio (u : ℝ) : ℝ :=
  (1 - 1 / Real.sqrt (1 + u ^ 2)) / 2

private theorem tmPInf_eq_pInfOfRatio {a ω : ℝ} (ha : 0 < a) (ha1 : a < 1) (hω : 0 < ω) :
    tmPInf a ω = pInfOfRatio (tmOffDiag a ω / tmHalfDiff a) := by
  have hd : 0 < tmHalfDiff a := by unfold tmHalfDiff; nlinarith
  have hR : 0 < tmRad a ω := tmRad_pos ha hω
  have hR_eq : tmRad a ω = tmHalfDiff a * Real.sqrt (1 + (tmOffDiag a ω / tmHalfDiff a) ^ 2) := by
    have h1 : tmHalfDiff a ^ 2 + tmOffDiag a ω ^ 2 =
        tmHalfDiff a ^ 2 * (1 + (tmOffDiag a ω / tmHalfDiff a) ^ 2) := by
      field_simp [hd.ne']
    unfold tmRad
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
  unfold tmPInf pInfOfRatio
  rw [hR_eq]
  have hsq_pos : 0 < Real.sqrt (1 + (tmOffDiag a ω / tmHalfDiff a) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  field_simp [hd.ne', hsq_pos.ne']

private theorem pInfOfRatio_sqrt3 : pInfOfRatio (Real.sqrt 3) = 1 / 4 := by
  unfold pInfOfRatio
  rw [Real.sq_sqrt (by norm_num)]
  have h4 : Real.sqrt (1 + 3 : ℝ) = 2 := by
    rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]; norm_num

private theorem pInfOfRatio_sub_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    pInfOfRatio u - pInfOfRatio v =
      (u - v) * ((u + v) /
        (2 * Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) *
          (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2)))) := by
  have hsu : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsv : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsum : 0 < Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2) := by linarith
  have hdiff : Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2) =
      (u - v) * (u + v) / (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2)) := by
    rw [eq_div_iff hsum.ne']
    have hsq1 : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  unfold pInfOfRatio
  have h1 : (1 - 1 / Real.sqrt (1 + u ^ 2)) / 2 - (1 - 1 / Real.sqrt (1 + v ^ 2)) / 2 =
      (Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2)) /
        (2 * Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2)) := by
    field_simp [hsu.ne', hsv.ne']; ring
  rw [h1, hdiff]
  field_simp [hsu.ne', hsv.ne', hsum.ne']

private theorem abs_pInfOfRatio_sub_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |pInfOfRatio u - pInfOfRatio v| ≤ (1 / 2 : ℝ) * |u - v| := by
  rw [pInfOfRatio_sub_eq hu hv, abs_mul]
  have hsu : 1 ≤ Real.sqrt (1 + u ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hsv : 1 ≤ Real.sqrt (1 + v ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hu_le : u ≤ Real.sqrt (1 + u ^ 2) := by
    rw [Real.le_sqrt hu.le (by positivity)]; nlinarith
  have hv_le : v ≤ Real.sqrt (1 + v ^ 2) := by
    rw [Real.le_sqrt hv.le (by positivity)]; nlinarith
  have hK_nonneg : 0 ≤ (u + v) / (2 * Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) *
      (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2))) := by positivity
  have hK_le : (u + v) / (2 * Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) *
      (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2))) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hprod : 1 ≤ Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) := by nlinarith
    nlinarith
  rw [abs_of_nonneg hK_nonneg]
  nlinarith [abs_nonneg (u - v)]

private theorem pInfOfRatio_sub_ge_of_Icc {u v : ℝ} (hu1 : 1 ≤ u) (hu3 : u ≤ 3)
    (hv1 : 1 ≤ v) (hv3 : v ≤ 3) (huv : v ≤ u) :
    (1 / 128 : ℝ) * (u - v) ≤ pInfOfRatio u - pInfOfRatio v := by
  rw [pInfOfRatio_sub_eq (by linarith) (by linarith)]
  have hsu_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsv_pos : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsu_le : Real.sqrt (1 + u ^ 2) ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hsv_le : Real.sqrt (1 + v ^ 2) ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hK_ge : (1 / 128 : ℝ) ≤ (u + v) / (2 * Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) *
      (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2))) := by
    rw [le_div_iff₀ (by positivity)]
    have hprod : Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) ≤ 16 := by nlinarith
    nlinarith
  nlinarith [sub_nonneg.mpr huv]

private theorem sinh_ge_self {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  have h1 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have h2 : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    have hden : 0 < 1 + t + t ^ 2 / 2 := by nlinarith
    have hprod : 1 ≤ (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2) := by
      have : (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2) = 1 + t ^ 4 / 4 := by ring
      have ht4 : 0 ≤ t ^ 4 / 4 := by positivity
      linarith
    calc Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
      _ ≤ (1 + t + t ^ 2 / 2)⁻¹ := inv_anti₀ hden h1
      _ = 1 / (1 + t + t ^ 2 / 2) := (one_div _).symm
      _ ≤ 1 - t + t ^ 2 / 2 := (div_le_iff₀ hden).mpr hprod
  rw [Real.sinh_eq]
  linarith

private theorem exp_le_quad_of_le_half {t : ℝ} (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + 2 * t ^ 2 := by
  have hneg : 1 - t ≤ Real.exp (-t) := by have := Real.add_one_le_exp (-t); linarith
  have hden : 0 < 1 - t := by linarith
  have hprod : 1 ≤ (1 + t + 2 * t ^ 2) * (1 - t) := by
    have : (1 + t + 2 * t ^ 2) * (1 - t) = 1 + t ^ 2 * (1 - 2 * t) := by ring
    rw [this]; nlinarith [sq_nonneg t]
  calc Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - t)⁻¹ := inv_anti₀ hden hneg
    _ = 1 / (1 - t) := (one_div _).symm
    _ ≤ 1 + t + 2 * t ^ 2 := (div_le_iff₀ hden).mpr hprod

private theorem sinh_le_mul_one_add {t : ℝ} (ht1 : t ≤ 1 / 2) :
    Real.sinh t ≤ t * (1 + t) := by
  rw [Real.sinh_eq]
  have h1 := exp_le_quad_of_le_half ht1
  have h2 : 1 - t ≤ Real.exp (-t) := by have := Real.add_one_le_exp (-t); linarith
  linarith

private theorem tanh_le_mul_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.tanh t ≤ t * (1 + t) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : 1 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    have hprod : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have h1 : 2 ≤ Real.exp t + Real.exp (-t) := by
      nlinarith [sq_nonneg (Real.exp t - 1), hprod, Real.exp_pos t, Real.exp_pos (-t)]
    linarith
  have hsinh : 0 ≤ Real.sinh t := le_trans ht0 (sinh_ge_self ht0)
  calc Real.sinh t / Real.cosh t ≤ Real.sinh t / 1 :=
        div_le_div_of_nonneg_left hsinh zero_lt_one hcosh
    _ = Real.sinh t := div_one _
    _ ≤ t * (1 + t) := sinh_le_mul_one_add ht1

private theorem tmOffDiag_div_tmHalfDiff_eq {x ω : ℝ} :
    tmOffDiag (Real.exp (-x)) ω / tmHalfDiff (Real.exp (-x)) = Real.tanh ω / Real.sinh x := by
  unfold tmOffDiag tmHalfDiff
  rw [Real.sinh_eq]
  have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h1 : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 : (1 - Real.exp (-x) ^ 2) * Real.exp x = Real.exp x - Real.exp (-x) := by
    calc (1 - Real.exp (-x) ^ 2) * Real.exp x
        = Real.exp x - Real.exp (-x) * (Real.exp (-x) * Real.exp x) := by ring
      _ = Real.exp x - Real.exp (-x) := by rw [h2, mul_one]
  by_cases hs : Real.exp x - Real.exp (-x) = 0
  · have hzero : 1 - Real.exp (-x) ^ 2 = 0 := by
      have : (1 - Real.exp (-x) ^ 2) * Real.exp x = 0 := by rw [h3, hs]
      exact (mul_eq_zero.mp this).resolve_right he
    simp [hs, hzero]
  · have hne : 1 - Real.exp (-x) ^ 2 ≠ 0 := by
      intro h0; apply hs; rw [← h3, h0, zero_mul]
    rw [div_eq_div_iff (by positivity : (1 - Real.exp (-x) ^ 2) / 2 ≠ 0) (by positivity)]
    have h4 : Real.exp (-x) * Real.tanh ω * ((Real.exp x - Real.exp (-x)) / 2) =
        Real.tanh ω * ((1 - Real.exp (-x) ^ 2) / 2) * (Real.exp (-x) * Real.exp x) := by
      rw [← h3]; ring
    rw [h2, mul_one] at h4
    exact h4

private theorem abs_tanh_div_sinh_sub {x ω : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) :
    |Real.tanh ω / Real.sinh x - ω / x| ≤ 2 * (ω / x) * (ω + x) := by
  have hsh_ge : x ≤ Real.sinh x := sinh_ge_self hx0.le
  have hsh_le : Real.sinh x ≤ x * (1 + x) := sinh_le_mul_one_add hx1
  have hsh_pos : 0 < Real.sinh x := lt_of_lt_of_le hx0 hsh_ge
  have hth_ge : ω / (1 + ω) ≤ Real.tanh ω := div_one_add_le_tanh hω0.le
  have hth_le : Real.tanh ω ≤ ω * (1 + ω) := tanh_le_mul_one_add hω0.le hω1
  rw [abs_le]
  constructor
  · have hlo : (ω / x) / ((1 + ω) * (1 + x)) ≤ Real.tanh ω / Real.sinh x := by
      calc (ω / x) / ((1 + ω) * (1 + x)) = (ω / (1 + ω)) / (x * (1 + x)) := by
            field_simp [hx0.ne', (by positivity : (0 : ℝ) < 1 + ω).ne',
              (by positivity : (0 : ℝ) < 1 + x).ne']
        _ ≤ Real.tanh ω / (x * (1 + x)) := div_le_div_of_nonneg_right hth_ge (by positivity)
        _ ≤ Real.tanh ω / Real.sinh x :=
            div_le_div_of_nonneg_left (tanh_pos_of_pos hω0).le hsh_pos hsh_le
    have hgap : (ω / x) - (ω / x) / ((1 + ω) * (1 + x)) ≤ 2 * (ω / x) * (ω + x) := by
      have hden : 1 ≤ (1 + ω) * (1 + x) := by nlinarith
      have hid : (ω / x) - (ω / x) / ((1 + ω) * (1 + x)) =
          (ω / x) * (ω + x + ω * x) / ((1 + ω) * (1 + x)) := by
        field_simp [(by linarith : (0 : ℝ) < (1 + ω) * (1 + x)).ne']; ring
      rw [hid]
      have hnum : (ω / x) * (ω + x + ω * x) ≤ 2 * (ω / x) * (ω + x) := by
        have hwx : ω * x ≤ ω + x := by nlinarith
        have hq : 0 < ω / x := div_pos hω0 hx0
        nlinarith
      exact le_trans (div_le_self (by positivity) hden) hnum
    linarith
  · have hhi : Real.tanh ω / Real.sinh x ≤ (ω / x) * (1 + ω) := by
      calc Real.tanh ω / Real.sinh x ≤ (ω * (1 + ω)) / Real.sinh x :=
            div_le_div_of_nonneg_right hth_le hsh_pos.le
        _ ≤ (ω * (1 + ω)) / x := div_le_div_of_nonneg_left (by positivity) hx0 hsh_ge
        _ = (ω / x) * (1 + ω) := by ring
    have hq : 0 < ω / x := div_pos hω0 hx0
    nlinarith

private theorem tmPInf_field_setup {L : ℕ} {β s s' : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hs0 : 0 < s') (hs'1 : s' < 1) (hs1 : s < 1) (hs_nn : 0 ≤ s) (hβL : β / (L : ℝ) ≤ 1 / 2) :
    let x : ℝ := β * s' / (2 * (L : ℝ))
    let ω : ℝ := trotterOmega L β s
    0 < x ∧ x ≤ 1 / 2 ∧ 0 < ω ∧ ω ≤ 1 / 2 ∧
      tmField L β s' = Real.exp (-x) ∧ tmField L β s' < 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let x : ℝ := β * s' / (2 * (L : ℝ))
  let ω : ℝ := trotterOmega L β s
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    dsimp only [x]
    have : β * s' / (2 * (L : ℝ)) = (β / (L : ℝ)) * (s' / 2) := by ring
    rw [this]; nlinarith
  have hω0 : 0 < ω := trotterOmega_pos hL hβ hs1
  have hω1 : ω ≤ 1 / 2 := by
    dsimp only [ω]; rw [trotterOmega_eq]
    have : β * (1 - s) / (L : ℝ) = (β / (L : ℝ)) * (1 - s) := by ring
    rw [this]; nlinarith
  have ha_eq : tmField L β s' = Real.exp (-x) := by
    unfold tmField; dsimp only [x]; congr 1; ring
  have ha1 : tmField L β s' < 1 := by rw [ha_eq]; exact Real.exp_lt_one_iff.mpr (by linarith)
  exact ⟨hx0, hx1, hω0, hω1, ha_eq, ha1⟩

/-- Near `sCrit = 4 - 2 √3`, the stationary single-bit probability satisfies
`|tmPInf (tmField L β s) (trotterOmega L β s) - 1 / 4| ≤ 10 * (|s - sCrit| + β / L)`. -/
theorem tmPInf_near_quarter {L : ℕ} {β s : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hs_near : |s - sCrit| ≤ 1 / 10) (hβL : β / (L : ℝ) ≤ 1 / 10) :
    |tmPInf (tmField L β s) (trotterOmega L β s) - 1 / 4| ≤
      10 * (|s - sCrit| + β / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsc := sCrit_bounds
  have hs_lo : (2 / 5 : ℝ) < s := by linarith [(abs_le.mp hs_near).1]
  have hs_hi : s < (7 / 10 : ℝ) := by linarith [(abs_le.mp hs_near).2]
  let x : ℝ := β * s / (2 * (L : ℝ))
  let ω : ℝ := trotterOmega L β s
  obtain ⟨hx0, hx1, hω0, hω1, ha_eq, ha1⟩ :=
    tmPInf_field_setup (s := s) (s' := s) hL hβ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  rw [tmPInf_eq_pInfOfRatio (tmField_pos L β s) ha1 hω0, ← pInfOfRatio_sqrt3, ha_eq,
    tmOffDiag_div_tmHalfDiff_eq]
  have hrat_eq : ω / x = 2 * (1 - s) / s := by
    dsimp only [ω, x]; rw [trotterOmega_eq]; field_simp [hL_pos.ne', hβ.ne']
  have h1 := abs_pInfOfRatio_sub_le
    (div_pos (tanh_pos_of_pos hω0) (lt_of_lt_of_le hx0 (sinh_ge_self hx0.le)))
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
  have h2 := abs_tanh_div_sinh_sub hx0 hx1 hω0 hω1
  rw [hrat_eq] at h2
  have hratio_le : 2 * (1 - s) / s ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hwx_le : ω + x ≤ β / (L : ℝ) := by
    dsimp only [ω, x]; rw [trotterOmega_eq]
    have : β * (1 - s) / (L : ℝ) + β * s / (2 * (L : ℝ)) = (β / (L : ℝ)) * (1 - s / 2) := by ring
    rw [this]; nlinarith [div_pos hβ hL_pos]
  have hs_pos : 0 < s := by linarith
  have hsc_pos : 0 < sCrit := by linarith
  have h3 : |2 * (1 - s) / s - Real.sqrt 3| ≤ 10 * |s - sCrit| := by
    rw [← two_mul_one_sub_sCrit_div]
    have hdiff : 2 * (1 - s) / s - 2 * (1 - sCrit) / sCrit =
        -(2 / (s * sCrit)) * (s - sCrit) := by
      field_simp [hs_pos.ne', hsc_pos.ne']; ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have hcoef : 2 / (s * sCrit) ≤ 10 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith [abs_nonneg (s - sCrit)]
  have htri := abs_sub_le (Real.tanh ω / Real.sinh x) (2 * (1 - s) / s) (Real.sqrt 3)
  have h2' : |Real.tanh ω / Real.sinh x - 2 * (1 - s) / s| ≤ 6 * (β / (L : ℝ)) := by
    have hq0 : 0 ≤ 2 * (1 - s) / s := div_nonneg (by linarith) hs_pos.le
    nlinarith
  linarith [abs_nonneg (s - sCrit), div_pos hβ hL_pos]

/-- Lower bound on the tilted stationary single-bit probability `p_∞(s - δ, ω)` at fixed
`ω = trotterOmega L β s`: shifting `s` down by `δ` pushes `p_∞` strictly above `1 / 4`. -/
theorem tmPInf_tilted_ge {L : ℕ} {β s δ : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hs_near : |s - sCrit| ≤ 1 / 100) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hβL : β / (L : ℝ) ≤ 1 / 100) :
    1 / 4 + (1 / 64 : ℝ) * δ - 5 * |s - sCrit| - 6 * (β / (L : ℝ)) ≤
      tmPInf (tmField L β (s - δ)) (trotterOmega L β s) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsc := sCrit_bounds
  have hs_lo : (49 / 100 : ℝ) < s := by linarith [(abs_le.mp hs_near).1]
  have hs_hi : s < (61 / 100 : ℝ) := by linarith [(abs_le.mp hs_near).2]
  have hsd_lo : (39 / 100 : ℝ) < s - δ := by linarith
  have hsd_hi : s - δ < (61 / 100 : ℝ) := by linarith
  have hs_pos : 0 < s := by linarith
  have hsc_pos : 0 < sCrit := by linarith
  let x : ℝ := β * (s - δ) / (2 * (L : ℝ))
  let ω : ℝ := trotterOmega L β s
  obtain ⟨hx0, hx1, hω0, hω1, ha_eq, ha1⟩ :=
    tmPInf_field_setup (s := s) (s' := s - δ) hL hβ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  rw [tmPInf_eq_pInfOfRatio (tmField_pos L β (s - δ)) ha1 hω0, ha_eq,
    tmOffDiag_div_tmHalfDiff_eq]
  set u := Real.tanh ω / Real.sinh x
  have hu_pos : 0 < u := div_pos (tanh_pos_of_pos hω0) (lt_of_lt_of_le hx0 (sinh_ge_self hx0.le))
  have hrat_eq : ω / x = 2 * (1 - s) / (s - δ) := by
    dsimp only [ω, x]; rw [trotterOmega_eq]; field_simp [hL_pos.ne', hβ.ne']
  have h2 := abs_tanh_div_sinh_sub hx0 hx1 hω0 hω1
  rw [hrat_eq] at h2
  have hu0_lo : (12 / 10 : ℝ) ≤ 2 * (1 - s) / (s - δ) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hu0_hi : 2 * (1 - s) / (s - δ) ≤ (27 / 10 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hwx_le : ω + x ≤ β / (L : ℝ) := by
    dsimp only [ω, x]; rw [trotterOmega_eq]
    have : β * (1 - s) / (L : ℝ) + β * (s - δ) / (2 * (L : ℝ)) =
        (β / (L : ℝ)) * (1 - s / 2 - δ / 2) := by ring
    rw [this]; nlinarith [div_pos hβ hL_pos]
  have hu_err : |u - 2 * (1 - s) / (s - δ)| ≤ 6 * (β / (L : ℝ)) := by
    have hq0 : 0 ≤ 2 * (1 - s) / (s - δ) := by positivity
    nlinarith
  have hshift_ge : 2 * δ ≤ 2 * (1 - s) / (s - δ) - 2 * (1 - s) / s := by
    have hid : 2 * (1 - s) / (s - δ) - 2 * (1 - s) / s =
        (2 * (1 - s) / (s * (s - δ))) * δ := by
      field_simp [hs_pos.ne', (by linarith : s - δ ≠ 0)]; ring
    rw [hid]
    have hcoef : 2 ≤ 2 * (1 - s) / (s * (s - δ)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hbase_err : |2 * (1 - s) / s - Real.sqrt 3| ≤ 10 * |s - sCrit| := by
    rw [← two_mul_one_sub_sCrit_div]
    have hdiff : 2 * (1 - s) / s - 2 * (1 - sCrit) / sCrit =
        -(2 / (s * sCrit)) * (s - sCrit) := by
      field_simp [hs_pos.ne', hsc_pos.ne']; ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have hcoef : 2 / (s * sCrit) ≤ 10 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith [abs_nonneg (s - sCrit)]
  have hu_ge : 2 * δ - 10 * |s - sCrit| - 6 * (β / (L : ℝ)) ≤ u - Real.sqrt 3 := by
    have h1 := (abs_le.mp hu_err).1
    have h3 := (abs_le.mp hbase_err).1
    linarith
  have hu_Icc : 1 ≤ u ∧ u ≤ 3 := by
    have h1 := abs_le.mp hu_err
    constructor <;> linarith
  have hsq3_Icc : 1 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 3 := by
    constructor
    · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    · rw [Real.sqrt_le_left (by norm_num)]; norm_num
  by_cases hcmp : Real.sqrt 3 ≤ u
  · have hstep := pInfOfRatio_sub_ge_of_Icc hu_Icc.1 hu_Icc.2 hsq3_Icc.1 hsq3_Icc.2 hcmp
    rw [pInfOfRatio_sqrt3] at hstep
    linarith [abs_nonneg (s - sCrit), div_pos hβ hL_pos]
  · have hlt : u < Real.sqrt 3 := not_le.mp hcmp
    have hstep := abs_pInfOfRatio_sub_le hu_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
    rw [pInfOfRatio_sqrt3, abs_of_neg (by linarith : u - Real.sqrt 3 < 0)] at hstep
    have hlo := (abs_le.mp hstep).1
    linarith

/-- Lipschitz upper bound on the tilted stationary single-bit probability at fixed
`ω = trotterOmega L β s`: `p_∞(s - δ, ω) - p_∞(s, ω) ≤ 20 * δ` (independent of `β / L`). -/
theorem tmPInf_tilted_sub_le {L : ℕ} {β s δ : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hs_near : |s - sCrit| ≤ 1 / 100) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10)
    (hβL : β / (L : ℝ) ≤ 1 / 100) :
    tmPInf (tmField L β (s - δ)) (trotterOmega L β s) -
        tmPInf (tmField L β s) (trotterOmega L β s) ≤ 20 * δ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsc := sCrit_bounds
  have hs_lo : (49 / 100 : ℝ) < s := by linarith [(abs_le.mp hs_near).1]
  have hs_hi : s < (61 / 100 : ℝ) := by linarith [(abs_le.mp hs_near).2]
  have hsd_lo : (39 / 100 : ℝ) < s - δ := by linarith
  let x : ℝ := β * s / (2 * (L : ℝ))
  let x' : ℝ := β * (s - δ) / (2 * (L : ℝ))
  let ω : ℝ := trotterOmega L β s
  obtain ⟨hx0, hx1, hω0, hω1, ha_eq, ha1⟩ :=
    tmPInf_field_setup (s := s) (s' := s) hL hβ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  obtain ⟨hx'0, _, _, _, ha'_eq, ha'1⟩ :=
    tmPInf_field_setup (s := s) (s' := s - δ) hL hβ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  have hx'le : x' ≤ x := by
    dsimp only [x, x']; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  rw [tmPInf_eq_pInfOfRatio (tmField_pos L β (s - δ)) ha'1 hω0,
    tmPInf_eq_pInfOfRatio (tmField_pos L β s) ha1 hω0,
    ha'_eq, ha_eq, tmOffDiag_div_tmHalfDiff_eq, tmOffDiag_div_tmHalfDiff_eq]
  have hsh_x : x ≤ Real.sinh x := sinh_ge_self hx0.le
  have hsh_x' : x' ≤ Real.sinh x' := sinh_ge_self hx'0.le
  have hsh_pos : 0 < Real.sinh x := lt_of_lt_of_le hx0 hsh_x
  have hsh'_pos : 0 < Real.sinh x' := lt_of_lt_of_le hx'0 hsh_x'
  have hsinh_mono : Real.sinh x' ≤ Real.sinh x := by
    rw [Real.sinh_eq, Real.sinh_eq]
    have h1 := Real.exp_le_exp.mpr hx'le
    have h2 := Real.exp_le_exp.mpr (by linarith : -x ≤ -x')
    linarith
  have h1 := abs_pInfOfRatio_sub_le
    (div_pos (tanh_pos_of_pos hω0) hsh'_pos) (div_pos (tanh_pos_of_pos hω0) hsh_pos)
  have hsinh_diff : Real.sinh x - Real.sinh x' ≤ 3 * (x - x') := by
    have ht0 : 0 ≤ x - x' := sub_nonneg.mpr hx'le
    have ht1 : x - x' ≤ 1 / 2 := by linarith only [hx1, hx'0]
    have hexp_t : Real.exp (x - x') - 1 ≤ 2 * (x - x') := by
      have hq := exp_le_quad_of_le_half ht1
      nlinarith only [hq, ht0, ht1]
    have hexp_x' : Real.exp x' ≤ 2 := by
      have hx'1 : x' ≤ 1 / 2 := by linarith only [hx'le, hx1]
      have hq := exp_le_quad_of_le_half hx'1
      nlinarith only [hq, hx'0, hx'1]
    have hexp_nx : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx0])
    have hid : Real.sinh x - Real.sinh x' =
        ((Real.exp x' + Real.exp (-x)) / 2) * (Real.exp (x - x') - 1) := by
      rw [Real.sinh_eq, Real.sinh_eq]
      have hmul1 : Real.exp x' * Real.exp (x - x') = Real.exp x := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul2 : Real.exp (-x) * Real.exp (x - x') = Real.exp (-x') := by
        rw [← Real.exp_add]; congr 1; ring
      linarith only [hmul1, hmul2]
    rw [hid]
    have hexp_ge1 : 1 ≤ Real.exp (x - x') := Real.one_le_exp ht0
    nlinarith only [hexp_t, hexp_x', hexp_nx, hexp_ge1, Real.exp_pos x', Real.exp_pos (-x)]
  have hsinh_nonneg : 0 ≤ Real.sinh x - Real.sinh x' := sub_nonneg.mpr hsinh_mono
  have hth_le : Real.tanh ω ≤ 2 * ω := by
    have hq := tanh_le_mul_one_add hω0.le hω1
    nlinarith only [hq, hω0, hω1]
  have hdu_nonneg : 0 ≤ Real.tanh ω / Real.sinh x' - Real.tanh ω / Real.sinh x := by
    have hq : Real.tanh ω / Real.sinh x ≤ Real.tanh ω / Real.sinh x' :=
      div_le_div_of_nonneg_left (tanh_pos_of_pos hω0).le hsh'_pos hsinh_mono
    linarith only [hq]
  have hdu_le : Real.tanh ω / Real.sinh x' - Real.tanh ω / Real.sinh x ≤ 40 * δ := by
    have hid : Real.tanh ω / Real.sinh x' - Real.tanh ω / Real.sinh x =
        Real.tanh ω * (Real.sinh x - Real.sinh x') / (Real.sinh x * Real.sinh x') := by
      field_simp [hsh_pos.ne', hsh'_pos.ne']
    rw [hid]
    have hnum : Real.tanh ω * (Real.sinh x - Real.sinh x') ≤ 2 * ω * (3 * (x - x')) :=
      mul_le_mul hth_le hsinh_diff hsinh_nonneg (by positivity)
    have hden : x * x' ≤ Real.sinh x * Real.sinh x' :=
      mul_le_mul hsh_x hsh_x' hx'0.le hsh_pos.le
    calc Real.tanh ω * (Real.sinh x - Real.sinh x') / (Real.sinh x * Real.sinh x')
        ≤ (2 * ω * (3 * (x - x'))) / (x * x') :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (12 * (1 - s) / (s * (s - δ))) * δ := by
          dsimp only [ω, x, x']; rw [trotterOmega_eq]
          field_simp [hL_pos.ne', hβ.ne', (by linarith only [hs_lo] : s ≠ 0),
            (by linarith only [hsd_lo] : s - δ ≠ 0)]
          ring
      _ ≤ 40 * δ := by
          have hcoef : 12 * (1 - s) / (s * (s - δ)) ≤ 40 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith only [hs_lo, hsd_lo]
          nlinarith only [hcoef, hδ0]
  have hup := (abs_le.mp h1).2
  rw [abs_of_nonneg hdu_nonneg] at hup
  linarith only [hup, hdu_le]

/-- Equational lemmas for spectral quantities used by `SpinCorrelations`. -/
theorem tmRatio_eq_div (a ω : ℝ) : tmRatio a ω = tmLambdaMinus a ω / tmLambdaPlus a ω := by
  rfl

/-- Equational lemma for `tmPFinite`. -/
theorem tmPFinite_eq (L : ℕ) (a ω : ℝ) :
    tmPFinite L a ω =
      (tmPInf a ω + tmRatio a ω ^ L * (1 - tmPInf a ω)) / (1 + tmRatio a ω ^ L) := by
  rfl

/-- Diagonal entries of `tmProjPlus` equal `tmPInf` on `true` and `1 - tmPInf` on `false`. -/
theorem tmProjPlus_true_true (a ω : ℝ) : tmProjPlus a ω true true = tmPInf a ω := by
  rfl

/-- Diagonal entry `(false, false)` of `tmProjPlus`. -/
theorem tmProjPlus_false_false {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    tmProjPlus a ω false false = 1 - tmPInf a ω := by
  have hR : tmRad a ω ≠ 0 := (tmRad_pos ha hω).ne'
  simp only [tmProjPlus, tmPInf]
  field_simp [hR]; ring

/-- Diagonal entry `(true, true)` of `tmProjMinus`. -/
theorem tmProjMinus_true_true {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    tmProjMinus a ω true true = 1 - tmPInf a ω := by
  have hR : tmRad a ω ≠ 0 := (tmRad_pos ha hω).ne'
  simp only [tmProjMinus, tmPInf]
  field_simp [hR]; ring

/-- Diagonal entry `(false, false)` of `tmProjMinus`. -/
theorem tmProjMinus_false_false (a ω : ℝ) : tmProjMinus a ω false false = tmPInf a ω := by
  rfl

end Papers.arxiv_2011_15094
