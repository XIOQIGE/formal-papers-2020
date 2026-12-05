module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Virginia Vassilevska Williams,
   "A Refined Laser Method and Faster Matrix Multiplication", arXiv:2010.05846,
   https://arxiv.org/abs/2010.05846, DOI: https://doi.org/10.46298/theoretics.24.21. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05846.CoppersmithWinogradRank
public import Papers.arxiv_2010_05846.LaserMethod
public import Papers.arxiv_2010_05846.LaserOptimization

import Papers.arxiv_2010_05846.LaserBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analyzing Powers of the Coppersmith–Winograd Tensor (Section 6)

This module formalizes Section 6 of Alman and Vassilevska Williams (arXiv:2010.05846),
"A Refined Laser Method and Faster Matrix Multiplication", under standard Lean axioms:

1. **Section 6.1 (`cwPartitioned`)**: the level-1 `5`-partition of `CW_q` into `3` parts per mode,
   exact subtensor isomorphisms (`⟨1, 1, 1⟩`, `⟨1, 1, q⟩`, `⟨q, 1, 1⟩`, `⟨1, q, 1⟩`) and `τ`-values,
   singleton fixed-marginal polytope `D_α = {α}`, closed-form lower bound on `V_τ(CW_q)` via
   Theorem 4.1 (`refined_laser_method`), and unconditional exponent bound `matMulExp F ≤ 27 / 11 <
   5 / 2` (and `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega F < 5 / 2`) over every field
   `F` via `CW_6`.
2. **Section 6.2 (`cwPowerPartitioned`)**: the `(2t + 3)`-partition of `CW_q^⊗t` into `2t + 1`
   variable parts `X_0^t, ..., X_{2t}^t` (`I + J + K = 2t`).
3. **Section 6.3 (`cwSubtensorSplit`)**: recursive splitting of `T^{2s}_{IJK}` as a
   `(2s + 3)`-partitioned tensor whose subtensors are Kronecker products `T^s_{I', J', K'} ⊗
   T^s_{I - I', J - J', K - K'}`.
4. **Section 6.4 (Merging, Sharp Repairs, Counterexamples, and Non-Vacuity Witness)**:
   - Exact merging isomorphism `T^t_{I, J, 0} ≡ ⟨1, |X_I^t|, 1⟩` (and rotational twins
     `⟨1, 1, |X_I^t|⟩`, `⟨|X_I^t|, 1, 1⟩`) and `τ`-value `|X_I^t|^τ` for `I + J = 2t`, together
     with the sharp multinomial sum formula `card_cwPowerPart_fiber` and
     `V_τ(T^2_{220}) = (q^2 + 2)^τ`.
   - Public `0`-axiom disproofs `cwSquare_subtensor_220_tauValue_gt_claim` (`main.tex:605`, for
     `q ≥ 2`) and `cwPower_subtensor_IJ0_sum_t_eq_zero` (`main.tex:607`, for `t ≥ 1, I + J = t`).
   - Non-degenerate joint-hypothesis witness `cwSquare_exists_dist_alphaN_lt_maxBetaN` on
     `CW_q^⊗2` (`q ≥ 1`) exhibiting an explicit distribution `α` with `α_N = 3 < 6 ≤ maxBetaN α`
     (`√(α_N / maxBetaN α) < 1`).
-/

public section

namespace Papers.arxiv_2010_05846

open Filter Topology PaperLib PaperLib.PiTensorProduct
open scoped BigOperators

/-! ## Section 1: Partitioning `CW_q` and Unconditional Exponent Bound `< 5 / 2` (§6.1) -/

/-- Variable partition map of `CW_q` into 3 parts: `{0}` (part `0`), `{1, ..., q}` (part `1`),
and `{q + 1}` (part `2`). -/
def cwPart (q : ℕ) (x : Fin (q + 2)) : Fin 3 :=
  if x.1 = 0 then 0 else if x.1 ≤ q then 1 else 2

@[simp]
theorem cwPart_zero_fin (q : ℕ) : cwPart q 0 = 0 := by simp [cwPart]

/-- Variable `0` lies in part `0` of `cwPart`. -/
theorem cwPart_zero (q : ℕ) : cwPart q ⟨0, by omega⟩ = 0 := by simp [cwPart]

@[simp]
theorem cwPart_last (q : ℕ) : cwPart q ⟨q + 1, by omega⟩ = 2 := by
  simp [cwPart, show ¬ q + 1 ≤ q by omega]

/-- Middle indices `1 ≤ x ≤ q` lie in part `1` of `cwPart`. -/
theorem cwPart_of_mid {q : ℕ} {x : Fin (q + 2)} (h1 : 1 ≤ x.1) (hq : x.1 ≤ q) :
    cwPart q x = 1 := by
  simp [cwPart, show ¬ x.1 = 0 by omega, hq]

/-- Every nonzero entry of `cwTensor` has 0-indexed part sum `2`. -/
theorem cwPart_sum_eq_two {R : Type*} [Zero R] [One R] {q : ℕ}
    {x y z : Fin (q + 2)} (hne : cwTensor R q (x, y, z) ≠ 0) :
    (cwPart q x).1 + (cwPart q y).1 + (cwPart q z).1 = 2 := by
  rw [cwTensor_apply] at hne
  have hcond : (x.1 = 0 ∧ y.1 = 0 ∧ z.1 = q + 1) ∨ (x.1 = 0 ∧ y.1 = q + 1 ∧ z.1 = 0) ∨
      (x.1 = q + 1 ∧ y.1 = 0 ∧ z.1 = 0) ∨ (x.1 = 0 ∧ 1 ≤ y.1 ∧ y.1 ≤ q ∧ y.1 = z.1) ∨
      (y.1 = 0 ∧ 1 ≤ x.1 ∧ x.1 ≤ q ∧ x.1 = z.1) ∨
      (z.1 = 0 ∧ 1 ≤ x.1 ∧ x.1 ≤ q ∧ x.1 = y.1) := by
    by_contra hnot; exact hne (ite_eq_right hnot)
  rcases hcond with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
      ⟨hx, hy1, hyq, hyz⟩ | ⟨hy, hx1, hxq, hxz⟩ | ⟨hz, hx1, hxq, hxy⟩
  · simp [cwPart, hx, hy, hz, show ¬ q + 1 ≤ q by omega]
  · simp [cwPart, hx, hy, hz, show ¬ q + 1 ≤ q by omega]
  · simp [cwPart, hx, hy, hz, show ¬ q + 1 ≤ q by omega]
  · simp [cwPart, hx, hyq, ← hyz, show ¬ y.1 = 0 by omega]
  · simp [cwPart, hy, hxq, ← hxz, show ¬ x.1 = 0 by omega]
  · simp [cwPart, hz, hxq, ← hxy, show ¬ x.1 = 0 by omega]

private lemma exists_of_triRestrictSub_ne_zero {R X Y Z : Type*} [Zero R]
    {T : X × Y × Z → R} {SX : Set X} {SY : Set Y} {SZ : Set Z}
    (hne : triRestrictSub T SX SY SZ ≠ 0) :
    ∃ x ∈ SX, ∃ y ∈ SY, ∃ z ∈ SZ, T (x, y, z) ≠ 0 := by
  by_contra hall; push Not at hall
  exact hne (funext fun ⟨x, y, z⟩ ↦ by
    rw [triRestrictSub_apply]; exact hall x.1 x.2 y.1 y.2 z.1 z.2)

/-- Section 6.1 `5`-partition of `CW_q` (`kX = kY = kZ = 3`, 1-indexed sum `P = 5`). -/
abbrev cwPartitioned (F : Type*) [Field F] (q : ℕ) : PPartitionedTensor F where
  X := Fin (q + 2)
  Y := Fin (q + 2)
  Z := Fin (q + 2)
  T := cwTensor F q
  kX := 3
  kY := 3
  kZ := 3
  hkX := by decide
  hkY := by decide
  hkZ := by decide
  partX := cwPart q
  partY := cwPart q
  partZ := cwPart q
  P := 5
  hP i j k hne := by
    obtain ⟨x, rfl, y, rfl, z, rfl, hT⟩ := exists_of_triRestrictSub_ne_zero hne
    have hsum := cwPart_sum_eq_two hT
    omega

private lemma cwPart_eq_zero_iff (q : ℕ) (x : Fin (q + 2)) : cwPart q x = 0 ↔ x.1 = 0 := by
  dsimp [cwPart]; split_ifs with h0 hq <;> simp_all

private lemma cwPart_eq_one_iff (q : ℕ) (x : Fin (q + 2)) :
    cwPart q x = 1 ↔ 1 ≤ x.1 ∧ x.1 ≤ q := by
  dsimp [cwPart]; split_ifs with h0 hq
  · simp [h0]
  · exact ⟨fun _ ↦ ⟨by omega, hq⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, h⟩ ↦ absurd h hq⟩

private lemma cwPart_eq_two_iff (q : ℕ) (x : Fin (q + 2)) : cwPart q x = 2 ↔ x.1 = q + 1 := by
  dsimp [cwPart]; split_ifs with h0 hq
  · simp [h0]
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩
  · have := x.2; exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩

/-- Corner subtensors `T_{002}`, `T_{020}`, and `T_{200}` of `CW_q` are isomorphic to
`⟨1, 1, 1⟩`. -/
theorem triIso_cwPartitioned_corners (F : Type*) [Field F] (q : ℕ) :
    TriIso ((cwPartitioned F q).subtensor 0 0 2) (matMulTensor F 1 1 1) ∧
    TriIso ((cwPartitioned F q).subtensor 0 2 0) (matMulTensor F 1 1 1) ∧
    TriIso ((cwPartitioned F q).subtensor 2 0 0) (matMulTensor F 1 1 1) := by
  let e0 : {x : Fin (q + 2) // cwPart q x = 0} ≃ Fin 1 × Fin 1 :=
    { toFun := fun _ ↦ (0, 0)
      invFun := fun _ ↦ ⟨⟨0, by omega⟩, cwPart_zero q⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext ((cwPart_eq_zero_iff q x).mp hx).symm)
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  let e2 : {x : Fin (q + 2) // cwPart q x = 2} ≃ Fin 1 × Fin 1 :=
    { toFun := fun _ ↦ (0, 0)
      invFun := fun _ ↦ ⟨⟨q + 1, by omega⟩, cwPart_last q⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext ((cwPart_eq_two_iff q x).mp hx).symm)
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  refine ⟨triIso_iff.mpr ⟨e0, e0, e2, fun ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ↦ ?_⟩,
    triIso_iff.mpr ⟨e0, e2, e0, fun ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ↦ ?_⟩,
    triIso_iff.mpr ⟨e2, e0, e0, fun ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ↦ ?_⟩⟩
  · rw [PPartitionedTensor.subtensor_apply]; dsimp only [cwPartitioned, e0, e2, Equiv.coe_fn_mk]
    rw [cwTensor_apply, matMulTensor_apply,
      ite_eq_left (Or.inl ⟨(cwPart_eq_zero_iff q x).mp hx,
        (cwPart_eq_zero_iff q y).mp hy, (cwPart_eq_two_iff q z).mp hz⟩),
      ite_eq_left ⟨rfl, rfl, rfl⟩]
  · rw [PPartitionedTensor.subtensor_apply]; dsimp only [cwPartitioned, e0, e2, Equiv.coe_fn_mk]
    rw [cwTensor_apply, matMulTensor_apply,
      ite_eq_left (Or.inr (Or.inl ⟨(cwPart_eq_zero_iff q x).mp hx,
        (cwPart_eq_two_iff q y).mp hy, (cwPart_eq_zero_iff q z).mp hz⟩)),
      ite_eq_left ⟨rfl, rfl, rfl⟩]
  · rw [PPartitionedTensor.subtensor_apply]; dsimp only [cwPartitioned, e0, e2, Equiv.coe_fn_mk]
    rw [cwTensor_apply, matMulTensor_apply,
      ite_eq_left (Or.inr (Or.inr (Or.inl ⟨(cwPart_eq_two_iff q x).mp hx,
        (cwPart_eq_zero_iff q y).mp hy, (cwPart_eq_zero_iff q z).mp hz⟩))),
      ite_eq_left ⟨rfl, rfl, rfl⟩]

/-- Middle subtensors `T_{011}`, `T_{101}`, and `T_{110}` of `CW_q` are isomorphic to
`⟨1, 1, q⟩`, `⟨q, 1, 1⟩`, and `⟨1, q, 1⟩` respectively. -/
theorem triIso_cwPartitioned_mids (F : Type*) [Field F] (q : ℕ) :
    TriIso ((cwPartitioned F q).subtensor 0 1 1) (matMulTensor F 1 1 q) ∧
    TriIso ((cwPartitioned F q).subtensor 1 0 1) (matMulTensor F q 1 1) ∧
    TriIso ((cwPartitioned F q).subtensor 1 1 0) (matMulTensor F 1 q 1) := by
  have h011 : TriIso ((cwPartitioned F q).subtensor 0 1 1) (matMulTensor F 1 1 q) := by
    have hset : TriIso ((cwPartitioned F q).subtensor 0 1 1)
        (triRestrictSub (cwTensor F q) {x | x.1 = 0} {y | 1 ≤ y.1 ∧ y.1 ≤ q}
          {z | 1 ≤ z.1 ∧ z.1 ≤ q}) :=
      triIso_iff.mpr ⟨Equiv.subtypeEquivRight fun x ↦ cwPart_eq_zero_iff q x,
       Equiv.subtypeEquivRight fun y ↦ cwPart_eq_one_iff q y,
       Equiv.subtypeEquivRight fun z ↦ cwPart_eq_one_iff q z,
       fun _ _ _ ↦ by rw [PPartitionedTensor.subtensor_apply, triRestrictSub_apply]; rfl⟩
    exact hset.trans (triIso_cwTensor_subtensor_011 F q)
  have hrot1 : TriIso ((cwPartitioned F q).subtensor 1 1 0)
      (triRotate ((cwPartitioned F q).subtensor 0 1 1)) :=
    triIso_iff.mpr ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun ⟨x, _⟩ ⟨y, _⟩ ⟨z, _⟩ ↦ by
      dsimp only [Equiv.refl_apply]
      rw [PPartitionedTensor.subtensor_apply, triRotate_apply, PPartitionedTensor.subtensor_apply]
      simpa only [cwPartitioned, triRotate_apply] using
        (congrFun (cwTensor_triRotate F q) (x, y, z)).symm⟩
  have h110 : TriIso ((cwPartitioned F q).subtensor 1 1 0) (matMulTensor F 1 q 1) :=
    hrot1.trans (h011.triRotate.trans (triIso_matMulTensor_triRotate F 1 1 q))
  have hrot2 : TriIso ((cwPartitioned F q).subtensor 1 0 1)
      (triRotate ((cwPartitioned F q).subtensor 1 1 0)) :=
    triIso_iff.mpr ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun ⟨x, _⟩ ⟨y, _⟩ ⟨z, _⟩ ↦ by
      dsimp only [Equiv.refl_apply]
      rw [PPartitionedTensor.subtensor_apply, triRotate_apply, PPartitionedTensor.subtensor_apply]
      simpa only [cwPartitioned, triRotate_apply] using
        (congrFun (cwTensor_triRotate F q) (x, y, z)).symm⟩
  exact ⟨h011, hrot2.trans (h110.triRotate.trans (triIso_matMulTensor_triRotate F 1 q 1)), h110⟩

/-- Exact characterization of the support of `cwPartitioned F q` for `q ≥ 1`. -/
theorem mem_support_cwPartitioned_iff (F : Type*) [Field F] {q : ℕ} (hq : 1 ≤ q)
    (t : Fin 3 × Fin 3 × Fin 3) :
    t ∈ (cwPartitioned F q).support ↔
      t = (0, 0, 2) ∨ t = (0, 2, 0) ∨ t = (2, 0, 0) ∨
      t = (0, 1, 1) ∨ t = (1, 0, 1) ∨ t = (1, 1, 0) := by
  rw [PPartitionedTensor.mem_support_iff]
  rcases t with ⟨i, j, k⟩
  constructor
  · intro hne
    obtain ⟨x, y, z, hx, hy, hz, hT⟩ :=
      (PPartitionedTensor.subtensor_ne_zero_iff (cwPartitioned F q) i j k).mp hne
    dsimp only [cwPartitioned] at hx hy hz hT
    have hsum : i.1 + j.1 + k.1 = 2 := by
      rw [← hx, ← hy, ← hz]; exact cwPart_sum_eq_two hT
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | (dsimp at hsum; omega) | decide
  · rintro (h | h | h | h | h | h) <;> cases h <;>
      rw [PPartitionedTensor.subtensor_ne_zero_iff] <;> dsimp only [cwPartitioned]
    · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨q + 1, by omega⟩,
        cwPart_zero q, cwPart_zero q, cwPart_last q, by simp [cwTensor_apply]⟩
    · exact ⟨⟨0, by omega⟩, ⟨q + 1, by omega⟩, ⟨0, by omega⟩,
        cwPart_zero q, cwPart_last q, cwPart_zero q, by simp [cwTensor_apply]⟩
    · exact ⟨⟨q + 1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩,
        cwPart_last q, cwPart_zero q, cwPart_zero q, by simp [cwTensor_apply]⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, cwPart_zero q,
        cwPart_of_mid le_rfl hq, cwPart_of_mid le_rfl hq, by simp [cwTensor_apply, hq]⟩
    · exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, cwPart_of_mid le_rfl hq,
        cwPart_zero q, cwPart_of_mid le_rfl hq, by simp [cwTensor_apply, hq]⟩
    · exact ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, cwPart_of_mid le_rfl hq,
        cwPart_of_mid le_rfl hq, cwPart_zero q, by simp [cwTensor_apply, hq]⟩

/-- For the level-1 partition of `CW_q` (`q ≥ 1`), the fixed-marginal polytope `D_α` is a
singleton `{α}` for every distribution `α` (Section 6.1). -/
theorem cwPartitioned_sameMarginals_subsingleton (F : Type*) [Field F] {q : ℕ} (hq : 1 ≤ q)
    {α β : Fin 3 × Fin 3 × Fin 3 → ℝ} (hα : (cwPartitioned F q).IsDist α)
    (hβ : β ∈ (cwPartitioned F q).sameMarginals α) : β = α := by
  let P := cwPartitioned F q
  have hzero : ∀ γ : Fin 3 × Fin 3 × Fin 3 → ℝ, P.IsDist γ →
      ∀ t, t ≠ (0, 0, 2) → t ≠ (0, 2, 0) → t ≠ (2, 0, 0) →
        t ≠ (0, 1, 1) → t ≠ (1, 0, 1) → t ≠ (1, 1, 0) → γ t = 0 := by
    intro γ hγ t h1 h2 h3 h4 h5 h6
    refine hγ.eq_zero_of_not_mem fun hm ↦ ?_
    rcases (mem_support_cwPartitioned_iff F hq t).mp hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      contradiction
  rcases (P.mem_sameMarginals_iff α β).mp hβ with ⟨hβ_dist, hβX, hβY, hβZ⟩
  have hx1 := congrFun hβX 1; have hx2 := congrFun hβX 2
  have hy1 := congrFun hβY 1; have hy2 := congrFun hβY 2
  have hz1 := congrFun hβZ 1; have hz2 := congrFun hβZ 2
  simp only [P, cwPartitioned, PPartitionedTensor.xMarginal_apply,
    PPartitionedTensor.yMarginal_apply, PPartitionedTensor.zMarginal_apply,
    Fin.sum_univ_three] at hx1 hx2 hy1 hy2 hz1 hz2
  have hzα := hzero α hα; have hzβ := hzero β hβ_dist
  have e200 : β (2, 0, 0) = α (2, 0, 0) := by
    have a1 := hzα (2, 0, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a2 := hzα (2, 0, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a3 := hzα (2, 1, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a4 := hzα (2, 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a5 := hzα (2, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a6 := hzα (2, 2, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a7 := hzα (2, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a8 := hzα (2, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b1 := hzβ (2, 0, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b2 := hzβ (2, 0, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b3 := hzβ (2, 1, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b4 := hzβ (2, 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b5 := hzβ (2, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b6 := hzβ (2, 2, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b7 := hzβ (2, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b8 := hzβ (2, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    linarith
  have e020 : β (0, 2, 0) = α (0, 2, 0) := by
    have a1 := hzα (0, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a2 := hzα (0, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a3 := hzα (1, 2, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a4 := hzα (1, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a5 := hzα (1, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a6 := hzα (2, 2, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a7 := hzα (2, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a8 := hzα (2, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b1 := hzβ (0, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b2 := hzβ (0, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b3 := hzβ (1, 2, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b4 := hzβ (1, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b5 := hzβ (1, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b6 := hzβ (2, 2, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b7 := hzβ (2, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b8 := hzβ (2, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    linarith
  have e002 : β (0, 0, 2) = α (0, 0, 2) := by
    have a1 := hzα (0, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a2 := hzα (0, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a3 := hzα (1, 0, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a4 := hzα (1, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a5 := hzα (1, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a6 := hzα (2, 0, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a7 := hzα (2, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a8 := hzα (2, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b1 := hzβ (0, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b2 := hzβ (0, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b3 := hzβ (1, 0, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b4 := hzβ (1, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b5 := hzβ (1, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b6 := hzβ (2, 0, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b7 := hzβ (2, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b8 := hzβ (2, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    linarith
  have ex1 : β (1, 0, 1) + β (1, 1, 0) = α (1, 0, 1) + α (1, 1, 0) := by
    have a1 := hzα (1, 0, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a2 := hzα (1, 0, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a3 := hzα (1, 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a4 := hzα (1, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a5 := hzα (1, 2, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a6 := hzα (1, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a7 := hzα (1, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b1 := hzβ (1, 0, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b2 := hzβ (1, 0, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b3 := hzβ (1, 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b4 := hzβ (1, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b5 := hzβ (1, 2, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b6 := hzβ (1, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b7 := hzβ (1, 2, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    linarith
  have ey1 : β (0, 1, 1) + β (1, 1, 0) = α (0, 1, 1) + α (1, 1, 0) := by
    have a1 := hzα (0, 1, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a2 := hzα (0, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a3 := hzα (1, 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a4 := hzα (1, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a5 := hzα (2, 1, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a6 := hzα (2, 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a7 := hzα (2, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b1 := hzβ (0, 1, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b2 := hzβ (0, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b3 := hzβ (1, 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b4 := hzβ (1, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b5 := hzβ (2, 1, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b6 := hzβ (2, 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b7 := hzβ (2, 1, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    linarith
  have ez1 : β (0, 1, 1) + β (1, 0, 1) = α (0, 1, 1) + α (1, 0, 1) := by
    have a1 := hzα (0, 0, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a2 := hzα (0, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a3 := hzα (1, 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a4 := hzα (1, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a5 := hzα (2, 0, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a6 := hzα (2, 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a7 := hzα (2, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b1 := hzβ (0, 0, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b2 := hzβ (0, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b3 := hzβ (1, 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b4 := hzβ (1, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b5 := hzβ (2, 0, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b6 := hzβ (2, 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have b7 := hzβ (2, 2, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    linarith
  ext ⟨i, j, k⟩
  by_cases hc : (i, j, k) = (0, 0, 2) ∨ (i, j, k) = (0, 2, 0) ∨ (i, j, k) = (2, 0, 0) ∨
      (i, j, k) = (0, 1, 1) ∨ (i, j, k) = (1, 0, 1) ∨ (i, j, k) = (1, 1, 0)
  · rcases hc with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl, rfl⟩ <;> linarith
  · push Not at hc
    rw [hzβ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2,
      hzα _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2]

/-- Closed-form lower bound on `tauValue F (cwTensor F q) τ` from applying `refined_laser_method`
to `cwPartitioned F q` with symmetric weights `a` on `(0,1,1), (1,0,1), (1,1,0)` and `b` on
`(0,0,2), (0,2,0), (2,0,0)` (`a + b = 1 / 3`). -/
theorem tauValue_cwTensor_ge_of_symDist (F : Type*) [Field F] {q : ℕ} (hq : 1 ≤ q)
    {τ : ℝ} (hτ : (2 / 3 : ℝ) ≤ τ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1 / 3) :
    (q : ℝ) ^ (3 * a * τ) *
      (entTerm (2 * b + a) * entTerm (2 * a) * entTerm b) ≤
    tauValue F (cwTensor F q) τ := by
  let P := cwPartitioned F q
  let α : Fin 3 × Fin 3 × Fin 3 → ℝ := fun t ↦
    if t = (0, 1, 1) ∨ t = (1, 0, 1) ∨ t = (1, 1, 0) then a
    else if t = (0, 0, 2) ∨ t = (0, 2, 0) ∨ t = (2, 0, 0) then b else 0
  have hsup_eq : P.support =
    {(0, 0, 2), (0, 2, 0), (2, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)} := by
    ext t; simp [P, mem_support_cwPartitioned_iff F hq]
  have hα : P.IsDist α := by
    refine (P.isDist_iff _).mpr ⟨fun t ↦ by dsimp [α]; split_ifs <;> linarith, fun t ht ↦ ?_, ?_⟩
    · rw [hsup_eq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      dsimp [α]; rw [ite_eq_right, ite_eq_right] <;> tauto
    · rw [hsup_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
        Finset.sum_insert, Finset.sum_singleton]
      · simp [α]; linarith
      all_goals simp
  have hlaser := refined_laser_method P hα τ
  obtain ⟨_, hobj_eq⟩ := P.laserObj_eq_unrefined_of_subsingleton_sameMarginals
    (V := fun i j k ↦ tauValue F (P.subtensor i j k) τ) hα
    (fun β hβ ↦ cwPartitioned_sameMarginals_subsingleton F hq hα hβ)
  have hlaser' : P.alphaV (fun i j k ↦ tauValue F (P.subtensor i j k) τ) α * P.alphaB α ≤
      tauValue F (cwTensor F q) τ := by
    rw [← P.laserObj_apply, hobj_eq] at hlaser; exact hlaser
  obtain ⟨hc1, hc2, hc3⟩ := triIso_cwPartitioned_corners F q
  obtain ⟨hm1, hm2, hm3⟩ := triIso_cwPartitioned_mids F q
  have hv_002 : tauValue F (P.subtensor 0 0 2) τ = 1 := by
    rw [TriIso.tauValue_eq hc1 τ, tauValue_matMulTensor F Nat.one_pos Nat.one_pos Nat.one_pos hτ]
    simp
  have hv_020 : tauValue F (P.subtensor 0 2 0) τ = 1 := by
    rw [TriIso.tauValue_eq hc2 τ, tauValue_matMulTensor F Nat.one_pos Nat.one_pos Nat.one_pos hτ]
    simp
  have hv_200 : tauValue F (P.subtensor 2 0 0) τ = 1 := by
    rw [TriIso.tauValue_eq hc3 τ, tauValue_matMulTensor F Nat.one_pos Nat.one_pos Nat.one_pos hτ]
    simp
  have hv_011 : tauValue F (P.subtensor 0 1 1) τ = (q : ℝ) ^ τ := by
    rw [TriIso.tauValue_eq hm1 τ, tauValue_matMulTensor F Nat.one_pos Nat.one_pos hq hτ]; simp
  have hv_101 : tauValue F (P.subtensor 1 0 1) τ = (q : ℝ) ^ τ := by
    rw [TriIso.tauValue_eq hm2 τ, tauValue_matMulTensor F hq Nat.one_pos Nat.one_pos hτ]; simp
  have hv_110 : tauValue F (P.subtensor 1 1 0) τ = (q : ℝ) ^ τ := by
    rw [TriIso.tauValue_eq hm3 τ, tauValue_matMulTensor F Nat.one_pos hq Nat.one_pos hτ]; simp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hV_eq : P.alphaV (fun i j k ↦ tauValue F (P.subtensor i j k) τ) α =
      (q : ℝ) ^ (3 * a * τ) := by
    rw [P.alphaV_apply, hsup_eq, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert,
      Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
    · rw [hv_002, hv_020, hv_200, hv_011, hv_101, hv_110]
      have hprod_eq : (1 : ℝ) ^ α (0, 0, 2) * ((1 : ℝ) ^ α (0, 2, 0) *
          ((1 : ℝ) ^ α (2, 0, 0) * (((q : ℝ) ^ τ) ^ α (0, 1, 1) *
            (((q : ℝ) ^ τ) ^ α (1, 0, 1) * ((q : ℝ) ^ τ) ^ α (1, 1, 0))))) =
          ((q : ℝ) ^ τ) ^ a * (((q : ℝ) ^ τ) ^ a * ((q : ℝ) ^ τ) ^ a) := by
        simp [α]
      rw [hprod_eq, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 1; ring
    all_goals simp
  have hx_eq : P.xMarginal α 0 = 2 * b + a ∧ P.xMarginal α 1 = 2 * a ∧ P.xMarginal α 2 = b :=
    ⟨by rw [PPartitionedTensor.xMarginal_apply]; simp [P, cwPartitioned, Fin.sum_univ_three,
      α]; ring,
     by rw [PPartitionedTensor.xMarginal_apply]; simp [P, cwPartitioned, Fin.sum_univ_three,
       α]; ring,
     by rw [PPartitionedTensor.xMarginal_apply]; simp [P, cwPartitioned, Fin.sum_univ_three, α]⟩
  have hy_eq : P.yMarginal α 0 = 2 * b + a ∧ P.yMarginal α 1 = 2 * a ∧ P.yMarginal α 2 = b :=
    ⟨by rw [PPartitionedTensor.yMarginal_apply]; simp [P, cwPartitioned, Fin.sum_univ_three,
      α]; ring,
     by rw [PPartitionedTensor.yMarginal_apply]; simp [P, cwPartitioned, Fin.sum_univ_three,
       α]; ring,
     by rw [PPartitionedTensor.yMarginal_apply]; simp [P, cwPartitioned, Fin.sum_univ_three, α]⟩
  have hz_eq : P.zMarginal α 0 = 2 * b + a ∧ P.zMarginal α 1 = 2 * a ∧ P.zMarginal α 2 = b :=
    ⟨by rw [PPartitionedTensor.zMarginal_apply]; simp [P, cwPartitioned, Fin.sum_univ_three,
      α]; ring,
     by rw [PPartitionedTensor.zMarginal_apply]; simp [P, cwPartitioned, Fin.sum_univ_three,
       α]; ring,
     by rw [PPartitionedTensor.zMarginal_apply]; simp [P, cwPartitioned, Fin.sum_univ_three, α]⟩
  have hB_eq : P.alphaB α = entTerm (2 * b + a) * entTerm (2 * a) * entTerm b := by
    have hcube : P.alphaB α ^ 3 =
        (entTerm (2 * b + a) * entTerm (2 * a) * entTerm b) ^ 3 := by
      rw [P.alphaB_pow_three α, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three,
        hx_eq.1, hx_eq.2.1, hx_eq.2.2, hy_eq.1, hy_eq.2.1, hy_eq.2.2,
        hz_eq.1, hz_eq.2.1, hz_eq.2.2]; ring
    have hnn1 : 0 ≤ P.alphaB α := (P.alphaB_pos α).le
    have hnn2 : 0 ≤ entTerm (2 * b + a) * entTerm (2 * a) * entTerm b :=
      mul_nonneg (mul_nonneg (entTerm_pos _).le (entTerm_pos _).le) (entTerm_pos _).le
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hnn2 hcube.le)
      (le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hnn1 hcube.ge)
  rwa [hV_eq, hB_eq] at hlaser'

/-- **Unconditional Matrix Multiplication Exponent Bound via `CW_6` and the Refined Laser Method**:
over **every** field `F` (finite or infinite, arbitrary characteristic),
`matMulExp F ≤ 27 / 11` (and in particular `matMulExp F < 5 / 2`). -/
theorem matMulExp_le_twenty_seven_elevenths (F : Type*) [Field F] :
    matMulExp F ≤ 27 / 11 := by
  have hge := tauValue_cwTensor_ge_of_symDist F (q := 6) (by decide) (τ := 9 / 11)
    (by norm_num) (a := 11 / 36) (b := 1 / 36) (by norm_num) (by norm_num) (by norm_num)
  have hrank : asymptoticTriRank F (cwTensor F 6) = 8 :=
    (asymptoticTriRank_cwTensor F 6).trans (by norm_num)
  have hgt : (8 : ℝ) < (6 : ℝ) ^ (3 * (11 / 36 : ℝ) * (9 / 11 : ℝ)) *
      (entTerm (2 * (1 / 36 : ℝ) + 11 / 36) * entTerm (2 * (11 / 36 : ℝ)) *
        entTerm (1 / 36)) := by
    rw [show 3 * (11 / 36 : ℝ) * (9 / 11 : ℝ) = 3 / 4 by norm_num,
      show 2 * (1 / 36 : ℝ) + 11 / 36 = 13 / 36 by norm_num,
      show 2 * (11 / 36 : ℝ) = 11 / 18 by norm_num,
      entTerm_of_pos (by norm_num : (0 : ℝ) < 13 / 36),
      entTerm_of_pos (by norm_num : (0 : ℝ) < 11 / 18),
      entTerm_of_pos (by norm_num : (0 : ℝ) < 1 / 36)]
    set rhs := (6 : ℝ) ^ (3 / 4 : ℝ) *
      ((13 / 36 : ℝ) ^ (-(13 / 36 : ℝ)) * (11 / 18 : ℝ) ^ (-(11 / 18 : ℝ)) *
        (1 / 36 : ℝ) ^ (-(1 / 36 : ℝ)))
    have hrhs_pos : 0 < rhs := by dsimp [rhs]; positivity
    have hpow36 : rhs ^ (36 : ℕ) =
        (6 : ℝ) ^ (27 : ℕ) * ((36 / 13 : ℝ) ^ (13 : ℕ) *
          (18 / 11 : ℝ) ^ (22 : ℕ) * (36 : ℝ)) := by
      dsimp [rhs]
      have h1 : ((6 : ℝ) ^ (3 / 4 : ℝ)) ^ (36 : ℕ) = (6 : ℝ) ^ (27 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (3 / 4 : ℝ) * ((36 : ℕ) : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h2 : ((13 / 36 : ℝ) ^ (-(13 / 36 : ℝ))) ^ (36 : ℕ) = (36 / 13 : ℝ) ^ (13 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show -(13 / 36 : ℝ) * ((36 : ℕ) : ℝ) = -((13 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, inv_div]
      have h3 : ((11 / 18 : ℝ) ^ (-(11 / 18 : ℝ))) ^ (36 : ℕ) = (18 / 11 : ℝ) ^ (22 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show -(11 / 18 : ℝ) * ((36 : ℕ) : ℝ) = -((22 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, inv_div]
      have h4 : ((1 / 36 : ℝ) ^ (-(1 / 36 : ℝ))) ^ (36 : ℕ) = 36 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show -(1 / 36 : ℝ) * ((36 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
      rw [mul_pow, mul_pow, mul_pow, h1, h2, h3, h4]
    have hlt36 : (8 : ℝ) ^ (36 : ℕ) < rhs ^ (36 : ℕ) := by
      rw [hpow36]; norm_num
    by_contra hle; push Not at hle
    exact not_le_of_gt hlt36 (pow_le_pow_left₀ hrhs_pos.le hle 36)
  have hlt_tau : asymptoticTriRank F (cwTensor F 6) < tauValue F (cwTensor F 6) (9 / 11) := by
    rw [hrank]; exact lt_of_lt_of_le hgt hge
  have hexp := matMulExp_le_three_mul_of_lt_tauValue F (cwTensor F 6) hlt_tau
  linarith

/-- Unconditional corollary `matMulExp F < 5 / 2` over every field `F`. -/
theorem matMulExp_lt_five_halves (F : Type*) [Field F] : matMulExp F < 5 / 2 :=
  lt_of_le_of_lt (matMulExp_le_twenty_seven_elevenths F) (by norm_num)

/-- Unconditional upstream `CslibFrontier` arithmetic-circuit exponent bound
`Cslib.Circuits.Arithmetic.MatrixMultiplication.omega F < 5 / 2` over every field `F`. -/
theorem cslib_omega_lt_five_halves (F : Type*) [Field F] :
    Cslib.Circuits.Arithmetic.MatrixMultiplication.omega F < 5 / 2 :=
  lt_of_le_of_lt (cslib_omega_le_matMulExp F) (matMulExp_lt_five_halves F)

/-! ## Section 2: Partitioning `CW_q^⊗t` and Recursive Subtensor Splitting (§§6.2–6.3) -/

/-- Level sum partition map `cwPowerPart q t` sending `x : Fin t → Fin (q + 2)` to
`∑ l : Fin t, cwPart q (x l) ∈ Fin (2 * t + 1)` (Section 6.2). -/
def cwPowerPart (q t : ℕ) (x : Fin t → Fin (q + 2)) : Fin (2 * t + 1) :=
  ⟨∑ l : Fin t, (cwPart q (x l)).1, Nat.lt_succ_of_le <| by
    calc ∑ l : Fin t, (cwPart q (x l)).1
        ≤ ∑ _l : Fin t, 2 := Finset.sum_le_sum fun l _ ↦ Nat.le_of_lt_succ (cwPart q (x l)).2
      _ = 2 * t := by simp [mul_comm]⟩

@[simp]
theorem cwPowerPart_val (q t : ℕ) (x : Fin t → Fin (q + 2)) :
    (cwPowerPart q t x).1 = ∑ l : Fin t, (cwPart q (x l)).1 := by rfl

private lemma cwPowerPart_sum_eq_two_mul {F : Type*} [Field F] {q t : ℕ}
    {x y z : Fin t → Fin (q + 2)} (hT : triTensorPow (cwTensor F q) t (x, y, z) ≠ 0) :
    (cwPowerPart q t x).1 + (cwPowerPart q t y).1 + (cwPowerPart q t z).1 = 2 * t := by
  have hprod : ∀ l : Fin t, cwTensor F q (x l, y l, z l) ≠ 0 := fun l h0 ↦
    hT (by rw [triTensorPow_apply]; exact Finset.prod_eq_zero (Finset.mem_univ l) h0)
  simp only [cwPowerPart_val, ← Finset.sum_add_distrib]
  calc ∑ l : Fin t, ((cwPart q (x l)).1 + (cwPart q (y l)).1 + (cwPart q (z l)).1)
      = ∑ _l : Fin t, 2 := Finset.sum_congr rfl fun l _ ↦ cwPart_sum_eq_two (hprod l)
    _ = 2 * t := by simp [mul_comm]

/-- Section 6.2 `(2t + 3)`-partition of `CW_q^⊗t` (`kX = kY = kZ = 2t + 1`, 0-indexed sum `2t`). -/
abbrev cwPowerPartitioned (F : Type*) [Field F] (q t : ℕ) : PPartitionedTensor F where
  X := Fin t → Fin (q + 2)
  Y := Fin t → Fin (q + 2)
  Z := Fin t → Fin (q + 2)
  T := triTensorPow (cwTensor F q) t
  kX := 2 * t + 1
  kY := 2 * t + 1
  kZ := 2 * t + 1
  hkX := by omega
  hkY := by omega
  hkZ := by omega
  partX := cwPowerPart q t
  partY := cwPowerPart q t
  partZ := cwPowerPart q t
  P := (2 * t + 3 : ℤ)
  hP I J K hne := by
    obtain ⟨x, rfl, y, rfl, z, rfl, hT⟩ := exists_of_triRestrictSub_ne_zero hne
    have hsum := cwPowerPart_sum_eq_two_mul hT
    omega

/-- Section 6.3 recursive `(2s + 3)`-partition of a subtensor `T^{2s}_{IJK}` of `CW_q^⊗(2s)`
by the level sum on the first `s` coordinates (`Fin.castAdd s`). -/
abbrev cwSubtensorSplit (F : Type*) [Field F] (q s : ℕ)
    (I J K : Fin (2 * (2 * s) + 1)) : PPartitionedTensor F where
  X := {x : Fin (2 * s) → Fin (q + 2) // cwPowerPart q (2 * s) x = I}
  Y := {y : Fin (2 * s) → Fin (q + 2) // cwPowerPart q (2 * s) y = J}
  Z := {z : Fin (2 * s) → Fin (q + 2) // cwPowerPart q (2 * s) z = K}
  T := (cwPowerPartitioned F q (2 * s)).subtensor I J K
  kX := 2 * s + 1
  kY := 2 * s + 1
  kZ := 2 * s + 1
  hkX := by omega
  hkY := by omega
  hkZ := by omega
  partX x := cwPowerPart q s (fun l ↦ x.1 (Fin.cast (two_mul s).symm (Fin.castAdd s l)))
  partY y := cwPowerPart q s (fun l ↦ y.1 (Fin.cast (two_mul s).symm (Fin.castAdd s l)))
  partZ z := cwPowerPart q s (fun l ↦ z.1 (Fin.cast (two_mul s).symm (Fin.castAdd s l)))
  P := (2 * s + 3 : ℤ)
  hP I' J' K' hne := by
    obtain ⟨x, rfl, y, rfl, z, rfl, hT⟩ := exists_of_triRestrictSub_ne_zero hne
    rw [PPartitionedTensor.subtensor_apply] at hT
    dsimp only [cwPowerPartitioned] at hT
    have hprod : ∀ l : Fin s,
        cwTensor F q (x.1 (Fin.cast (two_mul s).symm (Fin.castAdd s l)),
          y.1 (Fin.cast (two_mul s).symm (Fin.castAdd s l)),
          z.1 (Fin.cast (two_mul s).symm (Fin.castAdd s l))) ≠ 0 := fun l h0 ↦
      hT (by rw [triTensorPow_apply]; exact Finset.prod_eq_zero (Finset.mem_univ _) h0)
    have hsum : (∑ l : Fin s, (cwPart q (x.1 (Fin.cast (two_mul s).symm (Fin.castAdd s l)))).1) +
        (∑ l : Fin s, (cwPart q (y.1 (Fin.cast (two_mul s).symm (Fin.castAdd s l)))).1) +
        (∑ l : Fin s, (cwPart q (z.1 (Fin.cast (two_mul s).symm (Fin.castAdd s l)))).1) =
        2 * s := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc _ = ∑ _l : Fin s, 2 := Finset.sum_congr rfl fun l _ ↦ cwPart_sum_eq_two (hprod l)
        _ = 2 * s := by simp [mul_comm]
    simp only [cwPowerPart_val]; omega

/-- Kronecker-product isomorphism of recursively split subtensors (Section 6.3, `main.tex:587`):
each valid subtensor `(I', J', K')` of `cwSubtensorSplit F q s I J K` is isomorphic to
`T^s_{I', J', K'} ⊗ T^s_{I - I', J - J', K - K'}`. -/
theorem triIso_cwSubtensorSplit_subtensor (F : Type*) [Field F] (q s : ℕ)
    (I J K : Fin (2 * (2 * s) + 1)) (I' J' K' I'' J'' K'' : Fin (2 * s + 1))
    (hI : I'.1 + I''.1 = I.1) (hJ : J'.1 + J''.1 = J.1) (hK : K'.1 + K''.1 = K.1) :
    TriIso ((cwSubtensorSplit F q s I J K).subtensor I' J' K')
      (triKron ((cwPowerPartitioned F q s).subtensor I' J' K')
        ((cwPowerPartitioned F q s).subtensor I'' J'' K'')) := by
  let eIdx : Fin (2 * s) ≃ Fin (s + s) := finCongr (two_mul s)
  have hsum_split : ∀ f : Fin (2 * s) → Fin (q + 2),
      (cwPowerPart q (2 * s) f).1 =
        (cwPowerPart q s (fun l ↦ f (eIdx.symm (Fin.castAdd s l)))).1 +
        (cwPowerPart q s (fun l ↦ f (eIdx.symm (Fin.natAdd s l)))).1 := by
    intro f; simp only [cwPowerPart_val]
    rw [← eIdx.symm.sum_comp, Fin.sum_univ_add]
  let mkSplit (A : Fin (2 * (2 * s) + 1)) (A' A'' : Fin (2 * s + 1)) (hA : A'.1 + A''.1 = A.1) :
      {x : {x : Fin (2 * s) → Fin (q + 2) // cwPowerPart q (2 * s) x = A} //
        cwPowerPart q s (fun l ↦ x.1 (eIdx.symm (Fin.castAdd s l))) = A'} ≃
      {x₁ : Fin s → Fin (q + 2) // cwPowerPart q s x₁ = A'} ×
      {x₂ : Fin s → Fin (q + 2) // cwPowerPart q s x₂ = A''} :=
    { toFun := fun ⟨⟨x, hx⟩, hx'⟩ ↦
        (⟨fun l ↦ x (eIdx.symm (Fin.castAdd s l)), hx'⟩,
         ⟨fun l ↦ x (eIdx.symm (Fin.natAdd s l)), Fin.ext <| by
           have hs := hsum_split x
           rw [hx, hx'] at hs; omega⟩)
      invFun := fun ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ↦
        ⟨⟨fun m ↦ Fin.addCases x₁ x₂ (eIdx m), Fin.ext <| by
           rw [hsum_split]
           have c1 : (fun l ↦ Fin.addCases x₁ x₂ (eIdx (eIdx.symm (Fin.castAdd s l)))) = x₁ :=
             funext fun l ↦ by rw [Equiv.apply_symm_apply, Fin.addCases_left]
           have c2 : (fun l ↦ Fin.addCases x₁ x₂ (eIdx (eIdx.symm (Fin.natAdd s l)))) = x₂ :=
             funext fun l ↦ by rw [Equiv.apply_symm_apply, Fin.addCases_right]
           rw [c1, c2, hx₁, hx₂, hA]⟩,
         by
           have c1 : (fun l ↦ Fin.addCases x₁ x₂ (eIdx (eIdx.symm (Fin.castAdd s l)))) = x₁ :=
             funext fun l ↦ by rw [Equiv.apply_symm_apply, Fin.addCases_left]
           rwa [c1]⟩
      left_inv := fun ⟨⟨x, _⟩, _⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun m ↦ by
        have hm : Fin.addCases (fun l ↦ x (eIdx.symm (Fin.castAdd s l)))
            (fun l ↦ x (eIdx.symm (Fin.natAdd s l))) (eIdx m) = x (eIdx.symm (eIdx m)) :=
          Fin.addCases (motive := fun u ↦ Fin.addCases _ _ u = x (eIdx.symm u))
            (fun l ↦ Fin.addCases_left l) (fun l ↦ Fin.addCases_right l) (eIdx m)
        simpa using hm
      right_inv := fun ⟨⟨x₁, _⟩, ⟨x₂, _⟩⟩ ↦ Prod.ext
        (Subtype.ext <| funext fun l ↦ by
          dsimp only; rw [Equiv.apply_symm_apply, Fin.addCases_left])
        (Subtype.ext <| funext fun l ↦ by
          dsimp only; rw [Equiv.apply_symm_apply, Fin.addCases_right]) }
  have heIdx_cast : ∀ (x : Fin (2 * s) → Fin (q + 2)) (l : Fin s),
      x (Fin.cast (two_mul s).symm (Fin.castAdd s l)) = x (eIdx.symm (Fin.castAdd s l)) :=
    fun _ _ ↦ congrArg _ (Fin.ext rfl)
  refine triIso_iff.mpr ⟨(Equiv.subtypeEquivRight fun x ↦ by simp [cwSubtensorSplit,
    heIdx_cast]).trans
      (mkSplit I I' I'' hI),
    (Equiv.subtypeEquivRight fun y ↦ by simp [cwSubtensorSplit, heIdx_cast]).trans
      (mkSplit J J' J'' hJ),
    (Equiv.subtypeEquivRight fun z ↦ by simp [cwSubtensorSplit, heIdx_cast]).trans
      (mkSplit K K' K'' hK),
    fun x y z ↦ ?_⟩
  rw [PPartitionedTensor.subtensor_apply]; dsimp only [cwSubtensorSplit]
  rw [PPartitionedTensor.subtensor_apply, triKron_apply,
    PPartitionedTensor.subtensor_apply, PPartitionedTensor.subtensor_apply]
  dsimp only [cwPowerPartitioned, mkSplit, Equiv.trans_apply,
    Equiv.subtypeEquivRight_apply_coe, Equiv.coe_fn_mk]
  rw [triTensorPow_apply, triTensorPow_apply, triTensorPow_apply,
    ← eIdx.symm.prod_comp, Fin.prod_univ_add]
  rfl

/-! ## Section 3: Merging `T^t_{I, J, 0}`, Case-1 Repairs, Disproofs, and Strict Penalty (§6.4) -/

private def cwFlipFun (q : ℕ) (y : Fin (q + 2)) : Fin (q + 2) :=
  if y.1 = 0 then ⟨q + 1, by omega⟩ else if y.1 = q + 1 then ⟨0, by omega⟩ else y

private lemma cwFlipFun_involutive (q : ℕ) (y : Fin (q + 2)) :
    cwFlipFun q (cwFlipFun q y) = y := by
  dsimp only [cwFlipFun]
  by_cases h0 : y.1 = 0
  · rw [ite_eq_left h0]; dsimp only
    rw [ite_eq_right (by omega : ¬ q + 1 = 0), ite_eq_left rfl]; exact Fin.ext h0.symm
  · rw [ite_eq_right h0]
    by_cases hl : y.1 = q + 1
    · rw [ite_eq_left hl]; dsimp only; rw [ite_eq_left rfl]; exact Fin.ext hl.symm
    · rw [ite_eq_right hl, ite_eq_right h0, ite_eq_right hl]

private def cwFlipEquiv (q : ℕ) : Fin (q + 2) ≃ Fin (q + 2) where
  toFun := cwFlipFun q
  invFun := cwFlipFun q
  left_inv y := cwFlipFun_involutive q y
  right_inv y := cwFlipFun_involutive q y

private lemma cwPart_cwFlipEquiv (q : ℕ) (y : Fin (q + 2)) :
    (cwPart q (cwFlipEquiv q y)).1 = 2 - (cwPart q y).1 := by
  by_cases h0 : y.1 = 0
  · have hy : y = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
    have hflip : cwFlipEquiv q ⟨0, Nat.zero_lt_succ _⟩ = ⟨q + 1, Nat.lt_succ_self _⟩ := rfl
    rw [hy, hflip, cwPart_last, cwPart_zero]; rfl
  · by_cases hl : y.1 = q + 1
    · have hy : y = ⟨q + 1, Nat.lt_succ_self _⟩ := Fin.ext hl
      have hflip : cwFlipEquiv q ⟨q + 1, Nat.lt_succ_self _⟩ = ⟨0, Nat.zero_lt_succ _⟩ := by
        dsimp only [cwFlipEquiv, cwFlipFun, Equiv.coe_fn_mk]
        rw [ite_eq_right (Nat.succ_ne_zero q), ite_eq_left rfl]
      rw [hy, hflip, cwPart_zero, cwPart_last]; rfl
    · have hflip : cwFlipEquiv q y = y := by
        dsimp [cwFlipEquiv, cwFlipFun]; rw [ite_eq_right h0, ite_eq_right hl]
      have hm : cwPart q y = 1 := cwPart_of_mid (by omega) (by have := y.2; omega)
      rw [hflip, hm]; rfl

private lemma cwTensor_apply_zero_third {R : Type*} [Zero R] [One R] (q : ℕ)
    (x y : Fin (q + 2)) :
    cwTensor R q (x, y, ⟨0, by omega⟩) = if x = cwFlipEquiv q y then 1 else 0 := by
  have hx := x.2; have hy := y.2
  by_cases hy0 : y.1 = 0
  · have hflip : cwFlipEquiv q y = ⟨q + 1, by omega⟩ := by
      dsimp [cwFlipEquiv, cwFlipFun]; exact ite_eq_left hy0
    rw [hflip, cwTensor_apply]
    by_cases hxl : x.1 = q + 1
    · have hxy : x = ⟨q + 1, by omega⟩ := Fin.ext hxl
      rw [ite_eq_left hxy, ite_eq_left]; right; right; left; exact ⟨hxl, hy0, rfl⟩
    · have hxy : x ≠ ⟨q + 1, by omega⟩ := fun h ↦ hxl (congrArg Fin.val h)
      rw [ite_eq_right hxy, ite_eq_right]
      rintro (h | h | h | h | h | h) <;> dsimp at h <;> omega
  · by_cases hyl : y.1 = q + 1
    · have hflip : cwFlipEquiv q y = ⟨0, by omega⟩ := by
        dsimp [cwFlipEquiv, cwFlipFun]; rw [ite_eq_right hy0, ite_eq_left hyl]
      rw [hflip, cwTensor_apply]
      by_cases hx0 : x.1 = 0
      · have hxy : x = ⟨0, by omega⟩ := Fin.ext hx0
        rw [ite_eq_left hxy, ite_eq_left]; right; left; exact ⟨hx0, hyl, rfl⟩
      · have hxy : x ≠ ⟨0, by omega⟩ := fun h ↦ hx0 (congrArg Fin.val h)
        rw [ite_eq_right hxy, ite_eq_right]
        rintro (h | h | h | h | h | h) <;> dsimp at h <;> omega
    · have hflip : cwFlipEquiv q y = y := by
        dsimp [cwFlipEquiv, cwFlipFun]; rw [ite_eq_right hy0, ite_eq_right hyl]
      rw [hflip, cwTensor_apply]
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left rfl, ite_eq_left]
        right; right; right; right; right; exact ⟨rfl, by omega, by omega, rfl⟩
      · have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
        rw [ite_eq_right hxy, ite_eq_right]
        rintro (h | h | h | h | h | h) <;> dsimp at h <;> omega

/-- **Merging Theorem for `T^t_{I, J, 0}`** (Section 6.4, sharp form): for any `q, t : ℕ` and
`I, J : Fin (2 * t + 1)` with `I.1 + J.1 = 2 * t`, the subtensor `T^t_{I, J, 0}` of `CW_q^⊗t`
is isomorphic to the matrix multiplication tensor `⟨1, |X_I^t|, 1⟩`. -/
theorem triIso_cwPower_subtensor_IJ0 (F : Type*) [Field F] (q t : ℕ)
    (I J : Fin (2 * t + 1)) (hIJ : I.1 + J.1 = 2 * t) :
    TriIso ((cwPowerPartitioned F q t).subtensor I J 0)
      (matMulTensor F 1 (Fintype.card {x : Fin t → Fin (q + 2) // cwPowerPart q t x = I}) 1) := by
  let L := Fintype.card {x : Fin t → Fin (q + 2) // cwPowerPart q t x = I}
  let eL : {x : Fin t → Fin (q + 2) // cwPowerPart q t x = I} ≃ Fin L :=
    Fintype.equivFin _
  let eYJ : {y : Fin t → Fin (q + 2) // cwPowerPart q t y = J} ≃
      {x : Fin t → Fin (q + 2) // cwPowerPart q t x = I} :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨fun l ↦ cwFlipEquiv q (y l), Fin.ext <| by
        simp only [cwPowerPart_val, cwPart_cwFlipEquiv]
        have hle : ∀ l : Fin t, (cwPart q (y l)).1 ≤ 2 := fun l ↦
          Nat.le_of_lt_succ (cwPart q (y l)).2
        have hsum_sub : ∑ l : Fin t, (2 - (cwPart q (y l)).1) + ∑ l : Fin t, (cwPart q (y l)).1 =
            2 * t := by
          rw [← Finset.sum_add_distrib]
          calc _ = ∑ _l : Fin t, 2 := Finset.sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (hle l)
            _ = 2 * t := by simp [mul_comm]
        have hy_val : ∑ l : Fin t, (cwPart q (y l)).1 = J.1 := congrArg Fin.val hy
        omega⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨fun l ↦ cwFlipEquiv q (x l), Fin.ext <| by
        simp only [cwPowerPart_val, cwPart_cwFlipEquiv]
        have hle : ∀ l : Fin t, (cwPart q (x l)).1 ≤ 2 := fun l ↦
          Nat.le_of_lt_succ (cwPart q (x l)).2
        have hsum_sub : ∑ l : Fin t, (2 - (cwPart q (x l)).1) + ∑ l : Fin t, (cwPart q (x l)).1 =
            2 * t := by
          rw [← Finset.sum_add_distrib]
          calc _ = ∑ _l : Fin t, 2 := Finset.sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (hle l)
            _ = 2 * t := by simp [mul_comm]
        have hx_val : ∑ l : Fin t, (cwPart q (x l)).1 = I.1 := congrArg Fin.val hx
        omega⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext <| funext fun l ↦ (cwFlipEquiv q).left_inv (y l)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| funext fun l ↦ (cwFlipEquiv q).left_inv (x l) }
  have hz0_unique : ∀ z : Fin t → Fin (q + 2),
      cwPowerPart q t z = 0 ↔ ∀ l : Fin t, z l = ⟨0, by omega⟩ := by
    intro z; rw [Fin.ext_iff, cwPowerPart_val]; change (∑ l : Fin t, (cwPart q (z l)).1 = 0) ↔ _
    rw [Finset.sum_eq_zero_iff]
    exact forall_congr' fun l ↦
      ⟨fun h ↦ Fin.ext ((cwPart_eq_zero_iff q (z l)).mp (Fin.ext (h (Finset.mem_univ l)))),
       fun h _ ↦ by rw [h, cwPart_zero]; rfl⟩
  let eX : {x : Fin t → Fin (q + 2) // cwPowerPart q t x = I} ≃ Fin 1 × Fin L :=
    eL.trans (Equiv.uniqueProd (Fin L) (Fin 1)).symm
  let eY : {y : Fin t → Fin (q + 2) // cwPowerPart q t y = J} ≃ Fin L × Fin 1 :=
    (eYJ.trans eL).trans (Equiv.prodUnique (Fin L) (Fin 1)).symm
  let eZ : {z : Fin t → Fin (q + 2) // cwPowerPart q t z = 0} ≃ Fin 1 × Fin 1 :=
    { toFun := fun _ ↦ (0, 0)
      invFun := fun _ ↦ ⟨fun _ ↦ ⟨0, by omega⟩, (hz0_unique _).mpr fun _ ↦ rfl⟩
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| funext fun l ↦ ((hz0_unique z).mp hz l).symm
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  rw [triIso_iff]
  refine ⟨eX, eY, eZ, fun ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ↦ ?_⟩
  have hz_all := (hz0_unique z).mp hz
  rw [PPartitionedTensor.subtensor_apply]; dsimp only [cwPowerPartitioned]
  rw [triTensorPow_apply]
  simp_rw [hz_all, cwTensor_apply_zero_third]
  simp only [eX, eY, eZ, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.prodUnique_symm_apply,
    Equiv.uniqueProd_symm_apply, matMulTensor_apply]
  by_cases heq : x = fun l ↦ cwFlipEquiv q (y l)
  · have hL_eq : eL ⟨x, hx⟩ = eL (eYJ ⟨y, hy⟩) := congrArg eL (Subtype.ext heq)
    rw [Finset.prod_eq_one fun l _ ↦ ite_eq_left (congrFun heq l),
      ite_eq_left ⟨hL_eq, Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
  · have hL_ne : eL ⟨x, hx⟩ ≠ eL (eYJ ⟨y, hy⟩) := fun h ↦
      heq (congrArg Subtype.val (eL.injective h))
    have hex_l : ∃ l : Fin t, x l ≠ cwFlipEquiv q (y l) := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    rcases hex_l with ⟨l₀, hl₀⟩
    rw [ite_eq_right fun h ↦ hL_ne h.1]
    refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
    exact ite_eq_right hl₀

/-- Exact combinatorial cardinality of the variable block `X_I^t = {x | cwPowerPart q t x = I}`
for `I + J = 2 * t`:
`|X_I^t| = ∑_{b ≤ min I J, b ≡ J [MOD 2]} C(t, b) * C(t - b, (J - b) / 2) * q^b`
(Section 6.4, sharp repair of the top multinomial index `t` and sum constraint `I + J = 2 * t`
in `main.tex:607`). -/
theorem card_cwPowerPart_fiber (q t : ℕ) (I J : Fin (2 * t + 1)) (hIJ : I.1 + J.1 = 2 * t) :
    Fintype.card {x : Fin t → Fin (q + 2) // cwPowerPart q t x = I} =
      ∑ b ∈ (Finset.range (min I.1 J.1 + 1)).filter (fun b ↦ b % 2 = J.1 % 2),
        Nat.choose t b * Nat.choose (t - b) ((J.1 - b) / 2) * q ^ b := by
  classical
  -- Partition `{x | cwPowerPart q t x = I}` by `b = #{l | cwPart q (x l) = 1}`
  let S_all : Finset (Fin t → Fin (q + 2)) := Finset.univ.filter fun x ↦ cwPowerPart q t x = I
  have hcard_S : Fintype.card {x : Fin t → Fin (q + 2) // cwPowerPart q t x = I} = S_all.card :=
    Fintype.card_of_subtype S_all fun _ ↦
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  rw [hcard_S]
  let midCnt (x : Fin t → Fin (q + 2)) : ℕ :=
    (Finset.univ.filter fun l : Fin t ↦ cwPart q (x l) = 1).card
  let Bset : Finset ℕ := (Finset.range (min I.1 J.1 + 1)).filter (fun b ↦ b % 2 = J.1 % 2)
  have hcnts : ∀ x : Fin t → Fin (q + 2),
      let a := (Finset.univ.filter fun l ↦ cwPart q (x l) = 0).card
      let b := midCnt x
      let c := (Finset.univ.filter fun l ↦ cwPart q (x l) = 2).card
      a + b + c = t ∧ (cwPowerPart q t x).1 = b + 2 * c := by
    intro x a b c
    have hpart : (Finset.univ : Finset (Fin t)) =
        (Finset.univ.filter fun l ↦ cwPart q (x l) = 0) ∪
        ((Finset.univ.filter fun l ↦ cwPart q (x l) = 1) ∪
         (Finset.univ.filter fun l ↦ cwPart q (x l) = 2)) := by
      ext l; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases cwPart q (x l) with ⟨_ | _ | _ | n, hp⟩
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      · omega
    have hd1 : Disjoint (Finset.univ.filter fun l ↦ cwPart q (x l) = 0)
        ((Finset.univ.filter fun l ↦ cwPart q (x l) = 1) ∪
         (Finset.univ.filter fun l ↦ cwPart q (x l) = 2)) := by
      rw [Finset.disjoint_left]; intro l h0 h12
      simp only [Finset.mem_union, Finset.mem_filter] at h0 h12
      rcases h12 with ⟨-, h1⟩ | ⟨-, h2⟩ <;> rw [h0.2] at * <;> contradiction
    have hd2 : Disjoint (Finset.univ.filter fun l ↦ cwPart q (x l) = 1)
        (Finset.univ.filter fun l ↦ cwPart q (x l) = 2) := by
      rw [Finset.disjoint_left]; intro l h1 h2
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; contradiction
    have hcard_t : a + b + c = t := by
      have hc_eq := congrArg Finset.card hpart
      rw [Finset.card_fin, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2] at hc_eq
      dsimp [a, b, c, midCnt]; omega
    have hsum_I : (cwPowerPart q t x).1 = b + 2 * c := by
      rw [cwPowerPart_val]; conv_lhs => rw [hpart]
      rw [Finset.sum_union hd1, Finset.sum_union hd2]
      have s0 : ∑ l ∈ Finset.univ.filter (fun l ↦ cwPart q (x l) = 0), (cwPart q (x l)).1 = 0 :=
        Finset.sum_eq_zero fun l hl ↦ congrArg Fin.val (Finset.mem_filter.mp hl).2
      have s1 : ∑ l ∈ Finset.univ.filter (fun l ↦ cwPart q (x l) = 1), (cwPart q (x l)).1 = b := by
        calc _ = ∑ _l ∈ Finset.univ.filter (fun l ↦ cwPart q (x l) = 1), 1 :=
              Finset.sum_congr rfl fun l hl ↦ congrArg Fin.val (Finset.mem_filter.mp hl).2
          _ = b := by simp [b, midCnt]
      have s2 : ∑ l ∈ Finset.univ.filter (fun l ↦ cwPart q (x l) = 2), (cwPart q (x l)).1 =
          2 * c := by
        calc _ = ∑ _l ∈ Finset.univ.filter (fun l ↦ cwPart q (x l) = 2), 2 :=
              Finset.sum_congr rfl fun l hl ↦ congrArg Fin.val (Finset.mem_filter.mp hl).2
          _ = 2 * c := by simp [c, mul_comm]
      rw [s0, s1, s2]; omega
    exact ⟨hcard_t, hsum_I⟩
  have hmaps_B : ∀ x ∈ S_all, midCnt x ∈ Bset := by
    intro x hx
    have hxI : (cwPowerPart q t x).1 = I.1 := congrArg Fin.val (Finset.mem_filter.mp hx).2
    obtain ⟨habc, hbc⟩ := hcnts x
    rw [hxI] at hbc
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩ <;> omega
  have hbi_S : S_all = Bset.biUnion fun b ↦ S_all.filter fun x ↦ midCnt x = b := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨midCnt x, hmaps_B x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj_B : Set.PairwiseDisjoint (Bset : Set ℕ)
      (fun b ↦ S_all.filter fun x ↦ midCnt x = b) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hbi_S, Finset.card_biUnion hdisj_B]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
  have hb_mod := (Finset.mem_filter.mp hb).2
  set a := (J.1 - b) / 2
  have ha_le : a ≤ t - b := by omega
  let Fib := S_all.filter fun x ↦ midCnt x = b
  let FibAB (SB SA : Finset (Fin t)) : Finset (Fin t → Fin (q + 2)) :=
    Finset.univ.filter fun x ↦
      (Finset.univ.filter fun l ↦ cwPart q (x l) = 1) = SB ∧
      (Finset.univ.filter fun l ↦ cwPart q (x l) = 0) = SA
  have hFib_eq : Fib = (Finset.univ.powersetCard b).biUnion fun SB ↦
      ((Finset.univ \ SB).powersetCard a).biUnion fun SA ↦ FibAB SB SA := by
    ext x
    simp only [Fib, S_all, FibAB, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxI, hxb⟩
      let SB := Finset.univ.filter fun l : Fin t ↦ cwPart q (x l) = 1
      let SA := Finset.univ.filter fun l : Fin t ↦ cwPart q (x l) = 0
      obtain ⟨habc, hbc⟩ := hcnts x
      have hxI_val : (cwPowerPart q t x).1 = I.1 := congrArg Fin.val hxI
      have hSA_card : SA.card = a := by
        dsimp [SA] at *; omega
      have hSA_sub : SA ⊆ Finset.univ \ SB := by
        intro l hl
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ l, fun h1 ↦ ?_⟩
        have e0 := (Finset.mem_filter.mp hl).2
        have e1 := (Finset.mem_filter.mp h1).2
        rw [e0] at e1; contradiction
      exact ⟨SB, ⟨Finset.subset_univ _, hxb⟩, SA, ⟨hSA_sub, hSA_card⟩, rfl, rfl⟩
    · rintro ⟨SB, ⟨-, hSB_card⟩, SA, ⟨-, hSA_card⟩, rfl, rfl⟩
      obtain ⟨habc, hbc⟩ := hcnts x
      have hxI_val : (cwPowerPart q t x).1 = I.1 := by
        dsimp [midCnt] at *; omega
      exact ⟨Fin.ext hxI_val, hSB_card⟩
  have hdisj_SB : Set.PairwiseDisjoint
      (((Finset.univ : Finset (Fin t)).powersetCard b : Finset (Finset (Fin t))) :
        Set (Finset (Fin t)))
      (fun SB ↦ ((Finset.univ \ SB).powersetCard a).biUnion fun SA ↦ FibAB SB SA) := by
    intro SB₁ _ SB₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases Finset.mem_biUnion.mp hx₁ with ⟨_, _, hx₁'⟩
    rcases Finset.mem_biUnion.mp hx₂ with ⟨_, _, hx₂'⟩
    exact hne ((Finset.mem_filter.mp hx₁').2.1.symm.trans (Finset.mem_filter.mp hx₂').2.1)
  have hdisj_SA : ∀ SB : Finset (Fin t),
      Set.PairwiseDisjoint (↑((Finset.univ \ SB).powersetCard a) : Set (Finset (Fin t)))
        (fun SA ↦ FibAB SB SA) := by
    intro SB SA₁ _ SA₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    exact hne ((Finset.mem_filter.mp hx₁).2.2.symm.trans (Finset.mem_filter.mp hx₂).2.2)
  have hFibAB_card : ∀ (SB : Finset (Fin t)) (hSB : SB.card = b)
      (SA : Finset (Fin t)) (hSA_sub : SA ⊆ Finset.univ \ SB),
      (FibAB SB SA).card = q ^ b := by
    intro SB hSB SA hSA_sub
    have hdisj_AB : ∀ l : Fin t, l ∈ SB → l ∉ SA := fun l hlB hlA ↦
      (Finset.mem_sdiff.mp (hSA_sub hlA)).2 hlB
    let xOf (f : SB → Fin q) : Fin t → Fin (q + 2) := fun l ↦
      if hl : l ∈ SB then ⟨(f ⟨l, hl⟩).1 + 1, by have := (f ⟨l, hl⟩).2; omega⟩
      else if l ∈ SA then ⟨0, by omega⟩ else ⟨q + 1, by omega⟩
    have hxOf_mem : ∀ f : SB → Fin q,
        (Finset.univ.filter fun l ↦ cwPart q (xOf f l) = 1) = SB ∧
        (Finset.univ.filter fun l ↦ cwPart q (xOf f l) = 0) = SA := by
      intro f; constructor <;> ext l <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · by_cases hlB : l ∈ SB
        · dsimp only [xOf]; rw [dite_eq_left hlB]
          have hm : cwPart q ⟨(f ⟨l, hlB⟩).1 + 1, by have := (f ⟨l, hlB⟩).2; omega⟩ = 1 :=
            cwPart_of_mid (by dsimp; omega) (by have := (f ⟨l, hlB⟩).2; dsimp; omega)
          rw [hm]; exact ⟨fun _ ↦ hlB, fun _ ↦ rfl⟩
        · by_cases hlA : l ∈ SA
          · dsimp only [xOf]; rw [dite_eq_right hlB, ite_eq_left hlA, cwPart_zero]
            exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hlB⟩
          · dsimp only [xOf]; rw [dite_eq_right hlB, ite_eq_right hlA, cwPart_last]
            exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hlB⟩
      · by_cases hlB : l ∈ SB
        · dsimp only [xOf]; rw [dite_eq_left hlB]
          have hm : cwPart q ⟨(f ⟨l, hlB⟩).1 + 1, by have := (f ⟨l, hlB⟩).2; omega⟩ = 1 :=
            cwPart_of_mid (by dsimp; omega) (by have := (f ⟨l, hlB⟩).2; dsimp; omega)
          rw [hm]; exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (hdisj_AB l hlB)⟩
        · by_cases hlA : l ∈ SA
          · dsimp only [xOf]; rw [dite_eq_right hlB, ite_eq_left hlA, cwPart_zero]
            exact ⟨fun _ ↦ hlA, fun _ ↦ rfl⟩
          · dsimp only [xOf]; rw [dite_eq_right hlB, ite_eq_right hlA, cwPart_last]
            exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hlA⟩
    let ev : {x : Fin t → Fin (q + 2) // x ∈ FibAB SB SA} ≃ (SB → Fin q) :=
      { toFun := fun ⟨x, hx⟩ ⟨l, hl⟩ ↦ ⟨(x l).1 - 1, by
          have h1 : l ∈ Finset.univ.filter (fun m ↦ cwPart q (x m) = 1) := by
            rwa [(Finset.mem_filter.mp hx).2.1]
          have hmid := (cwPart_eq_one_iff q (x l)).mp (Finset.mem_filter.mp h1).2
          omega⟩
        invFun := fun f ↦ ⟨xOf f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxOf_mem f⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun l ↦ by
          rcases (Finset.mem_filter.mp hx).2 with ⟨hB_eq, hA_eq⟩
          by_cases hlB : l ∈ SB
          · have hmem : l ∈ Finset.univ.filter (fun m ↦ cwPart q (x m) = 1) := by
              rwa [hB_eq]
            have hmid := (cwPart_eq_one_iff q (x l)).mp (Finset.mem_filter.mp hmem).2
            simp only [xOf, hlB, ↓reduceDIte]; ext; dsimp; omega
          · by_cases hlA : l ∈ SA
            · have hmem : l ∈ Finset.univ.filter (fun m ↦ cwPart q (x m) = 0) := by
                rwa [hA_eq]
              have hz := (cwPart_eq_zero_iff q (x l)).mp (Finset.mem_filter.mp hmem).2
              simp only [xOf, hlB, ↓reduceDIte, hlA, ↓reduceIte]; ext; dsimp; omega
            · have hn1 : cwPart q (x l) ≠ 1 := fun h1 ↦
                hlB (hB_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ l, h1⟩)
              have hn0 : cwPart q (x l) ≠ 0 := fun h0 ↦
                hlA (hA_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ l, h0⟩)
              have h2 : cwPart q (x l) = 2 := by
                rcases hcp : cwPart q (x l) with ⟨_ | _ | _ | n, hp⟩
                · exact absurd hcp hn0
                · exact absurd hcp hn1
                · rfl
                · omega
              have hlast := (cwPart_eq_two_iff q (x l)).mp h2
              simp only [xOf, hlB, ↓reduceDIte, hlA, ↓reduceIte]; ext; dsimp; omega
        right_inv := fun f ↦ funext fun ⟨l, hl⟩ ↦ by
          simp only [xOf, hl, ↓reduceDIte]; ext; dsimp }
    calc (FibAB SB SA).card
        = Fintype.card {x : Fin t → Fin (q + 2) // x ∈ FibAB SB SA} := (Fintype.card_coe _).symm
      _ = Fintype.card (SB → Fin q) := Fintype.card_congr ev
      _ = q ^ b := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hSB]
  change Fib.card = _
  rw [hFib_eq, Finset.card_biUnion hdisj_SB]
  have hinner : ∀ SB ∈ (Finset.univ : Finset (Fin t)).powersetCard b,
      (((Finset.univ \ SB).powersetCard a).biUnion fun SA ↦ FibAB SB SA).card =
      Nat.choose (t - b) a * q ^ b := by
    intro SB hSB
    have hSB_card : SB.card = b := (Finset.mem_powersetCard.mp hSB).2
    have hsdiff_card : (Finset.univ \ SB).card = t - b := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ SB), Finset.card_fin, hSB_card]
    rw [Finset.card_biUnion (hdisj_SA SB),
      Finset.sum_congr rfl fun SA hSA ↦
        hFibAB_card SB hSB_card SA (Finset.mem_powersetCard.mp hSA).1,
      Finset.sum_const, Finset.card_powersetCard, hsdiff_card, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    smul_eq_mul, mul_assoc]

/-- Every level fiber `X_I^t = {x | cwPowerPart q t x = I}` is nonempty when `q ≥ 1`. -/
theorem card_cwPowerPart_fiber_pos {q t : ℕ} (hq : 1 ≤ q) (I : Fin (2 * t + 1)) :
    0 < Fintype.card {x : Fin t → Fin (q + 2) // cwPowerPart q t x = I} := by
  let J : Fin (2 * t + 1) := ⟨2 * t - I.1, by omega⟩
  have hIJ : I.1 + J.1 = 2 * t := by have := I.2; dsimp [J]; omega
  rw [card_cwPowerPart_fiber q t I J hIJ]
  let b₀ : ℕ := J.1 % 2
  have hb₀_mem : b₀ ∈ (Finset.range (min I.1 J.1 + 1)).filter (fun b ↦ b % 2 = J.1 % 2) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩ <;> dsimp [b₀] <;> omega
  have hb₀_pos : 0 < Nat.choose t b₀ * Nat.choose (t - b₀) ((J.1 - b₀) / 2) * q ^ b₀ :=
    Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by dsimp [b₀]; omega))
      (Nat.choose_pos (by dsimp [b₀]; omega))) (Nat.pow_pos hq)
  exact lt_of_lt_of_le hb₀_pos (Finset.single_le_sum
    (f := fun b ↦ Nat.choose t b * Nat.choose (t - b) ((J.1 - b) / 2) * q ^ b)
    (fun _ _ ↦ Nat.zero_le _) hb₀_mem)

/-- Exact `τ`-value `|X_I^t|^τ` of the merged subtensor `T^t_{I, J, 0}` when `1 ≤ q`,
`I.1 + J.1 = 2 * t`, and `2 / 3 ≤ τ` (Section 6.4). -/
theorem tauValue_cwPower_subtensor_IJ0 (F : Type*) [Field F] {q t : ℕ} (hq : 1 ≤ q)
    (I J : Fin (2 * t + 1)) (hIJ : I.1 + J.1 = 2 * t) {τ : ℝ} (hτ : (2 / 3 : ℝ) ≤ τ) :
    tauValue F ((cwPowerPartitioned F q t).subtensor I J 0) τ =
      (Fintype.card {x : Fin t → Fin (q + 2) // cwPowerPart q t x = I} : ℝ) ^ τ := by
  rw [TriIso.tauValue_eq (triIso_cwPower_subtensor_IJ0 F q t I J hIJ) τ,
    tauValue_matMulTensor F Nat.one_pos (card_cwPowerPart_fiber_pos hq I) Nat.one_pos hτ]
  simp

/-- Cyclic rotation of subtensors of `cwPowerPartitioned F q t`. -/
theorem triIso_cwPower_subtensor_rotate (F : Type*) [Field F] (q t : ℕ)
    (I J K : Fin (2 * t + 1)) :
    TriIso ((cwPowerPartitioned F q t).subtensor J K I)
      (triRotate ((cwPowerPartitioned F q t).subtensor I J K)) :=
  triIso_iff.mpr ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun ⟨x, _⟩ ⟨y, _⟩ ⟨z, _⟩ ↦ by
    dsimp only [Equiv.refl_apply]
    rw [PPartitionedTensor.subtensor_apply, triRotate_apply, PPartitionedTensor.subtensor_apply]
    simp only [cwPowerPartitioned, triTensorPow_apply]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simpa only [triRotate_apply] using
      (congrFun (cwTensor_triRotate F q) (x l, y l, z l)).symm⟩

/-- Rotational twin of `triIso_cwPower_subtensor_IJ0`: `T^t_{J, 0, I} ≡ ⟨|X_I^t|, 1, 1⟩` for
`I.1 + J.1 = 2 * t`. -/
theorem triIso_cwPower_subtensor_J0I (F : Type*) [Field F] (q t : ℕ)
    (I J : Fin (2 * t + 1)) (hIJ : I.1 + J.1 = 2 * t) :
    TriIso ((cwPowerPartitioned F q t).subtensor J 0 I)
      (matMulTensor F (Fintype.card {x : Fin t → Fin (q + 2) // cwPowerPart q t x = I}) 1 1) :=
  (triIso_cwPower_subtensor_rotate F q t I J 0).trans
    ((triIso_cwPower_subtensor_IJ0 F q t I J hIJ).triRotate.trans
      (triIso_matMulTensor_triRotate F 1 _ 1))

/-- Rotational twin of `triIso_cwPower_subtensor_IJ0`: `T^t_{0, I, J} ≡ ⟨1, 1, |X_I^t|⟩` for
`I.1 + J.1 = 2 * t`. -/
theorem triIso_cwPower_subtensor_0IJ (F : Type*) [Field F] (q t : ℕ)
    (I J : Fin (2 * t + 1)) (hIJ : I.1 + J.1 = 2 * t) :
    TriIso ((cwPowerPartitioned F q t).subtensor 0 I J)
      (matMulTensor F 1 1 (Fintype.card {x : Fin t → Fin (q + 2) // cwPowerPart q t x = I})) :=
  (triIso_cwPower_subtensor_rotate F q t J 0 I).trans
    ((triIso_cwPower_subtensor_J0I F q t I J hIJ).triRotate.trans
      (triIso_matMulTensor_triRotate F _ 1 1))

/-- Exact cardinality `|X_2^2| = q^2 + 2` on `CW_q^⊗2`. -/
theorem card_cwSquare_part_two (q : ℕ) :
    Fintype.card {x : Fin 2 → Fin (q + 2) // cwPowerPart q 2 x = 2} = q ^ 2 + 2 := by
  rw [card_cwPowerPart_fiber q 2 2 2 rfl]
  have hset : (Finset.range (min (2 : Fin 5).1 (2 : Fin 5).1 + 1)).filter
      (fun b ↦ b % 2 = (2 : Fin 5).1 % 2) = {0, 2} := by decide
  rw [hset, Finset.sum_pair (by decide)]
  change Nat.choose 2 0 * Nat.choose (2 - 0) ((2 - 0) / 2) * q ^ 0 +
    Nat.choose 2 2 * Nat.choose (2 - 2) ((2 - 2) / 2) * q ^ 2 = q ^ 2 + 2
  norm_num [add_comm]

/-- Sharp `τ`-value `V_τ(T^2_{220}) = (q^2 + 2)^τ` on `CW_q^⊗2` for `q ≥ 1` and `2 / 3 ≤ τ`
(Section 6.4, sharp form of `main.tex:605`). -/
theorem tauValue_cwSquare_subtensor_220 (F : Type*) [Field F] {q : ℕ} (hq : 1 ≤ q)
    {τ : ℝ} (hτ : (2 / 3 : ℝ) ≤ τ) :
    tauValue F ((cwPowerPartitioned F q 2).subtensor 2 2 0) τ = ((q ^ 2 + 2 : ℕ) : ℝ) ^ τ := by
  rw [tauValue_cwPower_subtensor_IJ0 F (t := 2) hq 2 2 rfl hτ, card_cwSquare_part_two]

/-- **Public Counterexample / Disproof 1** (`main.tex:605`, logged in `README.md`
`## Formalization Notes`): for every `q ≥ 2` and `2 / 3 ≤ τ`, the subtensor `T^2_{220}` of
`CW_q^⊗2` satisfies `(q + 2)^τ < V_τ(T^2_{220})` (and in particular `V_τ(T^2_{220}) ≠ (q + 2)^τ`),
because `T^1_{110} ⊗ T^1_{110} ≡ ⟨q^2, 1, 1⟩` contributes `q^2` rather than `q` to the merged
inner dimension `q^2 + 1 + 1 = q^2 + 2`. -/
theorem cwSquare_subtensor_220_tauValue_gt_claim (F : Type*) [Field F] {q : ℕ} (hq : 2 ≤ q)
    {τ : ℝ} (hτ : (2 / 3 : ℝ) ≤ τ) :
    ((q + 2 : ℕ) : ℝ) ^ τ < tauValue F ((cwPowerPartitioned F q 2).subtensor 2 2 0) τ ∧
      tauValue F ((cwPowerPartitioned F q 2).subtensor 2 2 0) τ ≠ ((q + 2 : ℕ) : ℝ) ^ τ := by
  rw [tauValue_cwSquare_subtensor_220 F (q := q) (by omega) hτ]
  have hlt_nat : q + 2 < q ^ 2 + 2 := by nlinarith
  have hlt : ((q + 2 : ℕ) : ℝ) ^ τ < ((q ^ 2 + 2 : ℕ) : ℝ) ^ τ :=
    Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hlt_nat) (by linarith)
  exact ⟨hlt, hlt.ne'⟩

/-- **Public Counterexample / Disproof 2** (`main.tex:607`, logged in `README.md`
`## Formalization Notes`): for every `t ≥ 1` and `I, J : Fin (2 * t + 1)` with `I.1 + J.1 = t`,
the subtensor `T^t_{I, J, 0}` of `CW_q^⊗t` vanishes identically (`T^t_{I, J, 0} = 0` and
`V_τ(T^t_{I, J, 0}) = 0`), since every nonzero subtensor of `CW_q^⊗t` satisfies `I + J + K = 2 * t`
(so `I + J = 2 * t` when `K = 0`). -/
theorem cwPower_subtensor_IJ0_sum_t_eq_zero (F : Type*) [Field F] (q : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (I J : Fin (2 * t + 1)) (hIJ : I.1 + J.1 = t) (τ : ℝ) :
    (cwPowerPartitioned F q t).subtensor I J 0 = 0 ∧
      tauValue F ((cwPowerPartitioned F q t).subtensor I J 0) τ = 0 := by
  have hzero : (cwPowerPartitioned F q t).subtensor I J 0 = 0 := by
    by_contra hne
    obtain ⟨x, y, z, hx, hy, hz, hT⟩ :=
      (PPartitionedTensor.subtensor_ne_zero_iff (cwPowerPartitioned F q t) I J 0).mp hne
    dsimp only [cwPowerPartitioned] at hx hy hz hT
    have hsum := cwPowerPart_sum_eq_two_mul hT
    rw [hx, hy, hz] at hsum
    change I.1 + J.1 + 0 = 2 * t at hsum; omega
  exact ⟨hzero, by rw [hzero, tauValue_zero]⟩

/-- Standing-hypothesis non-vacuity witness for Section 6.4 (`main.tex:607`): for every field `F`,
`q ≥ 1`, and `t ≥ 1`, both index regimes `I + J = t` (vanishing) and `I' + J' = 2 * t`
(nonvanishing merged subtensor `T^t_{I', J', 0} ≠ 0`) are simultaneously inhabited in
`Fin (2 * t + 1)`. -/
theorem cwPower_exists_IJ_sum_t_and_sum_two_t (F : Type*) [Field F] {q t : ℕ}
    (hq : 1 ≤ q) (ht : 1 ≤ t) :
    (∃ I J : Fin (2 * t + 1), I.1 + J.1 = t ∧ (cwPowerPartitioned F q t).subtensor I J 0 = 0) ∧
    (∃ I' J' : Fin (2 * t + 1), I'.1 + J'.1 = 2 * t ∧
      (cwPowerPartitioned F q t).subtensor I' J' 0 ≠ 0) := by
  refine ⟨⟨⟨t, by omega⟩, ⟨0, by omega⟩, by simp,
      (cwPower_subtensor_IJ0_sum_t_eq_zero F q ht ⟨t, by omega⟩ ⟨0, by omega⟩ (by simp) 1).1⟩,
    ⟨⟨t, by omega⟩, ⟨t, by omega⟩, by dsimp; omega, ?_⟩⟩
  intro hzero
  have htau := tauValue_cwPower_subtensor_IJ0 F (q := q) (t := t) hq ⟨t, by omega⟩ ⟨t, by omega⟩
    (by dsimp; omega) (τ := 1) (by norm_num)
  rw [hzero, tauValue_zero, Real.rpow_one] at htau
  have hpos : (0 : ℝ) < (Fintype.card {x : Fin t → Fin (q + 2) //
      cwPowerPart q t x = ⟨t, by omega⟩} : ℝ) :=
    Nat.cast_pos.mpr (card_cwPowerPart_fiber_pos hq ⟨t, by omega⟩)
  linarith

/-! ## Section 4: Non-Degenerate Strict-Penalty Witness on `CW_q^⊗2` -/

private lemma mem_support_cwSquare_of_add (F : Type*) [Field F] (q : ℕ)
    {x₁ y₁ z₁ x₂ y₂ z₂ : Fin (q + 2)}
    (h₁ : cwTensor F q (x₁, y₁, z₁) ≠ 0) (h₂ : cwTensor F q (x₂, y₂, z₂) ≠ 0)
    (I J K : Fin 5)
    (hI : (cwPart q x₁).1 + (cwPart q x₂).1 = I.1)
    (hJ : (cwPart q y₁).1 + (cwPart q y₂).1 = J.1)
    (hK : (cwPart q z₁).1 + (cwPart q z₂).1 = K.1) :
    (I, J, K) ∈ (cwPowerPartitioned F q 2).support := by
  rw [PPartitionedTensor.mem_support_iff, PPartitionedTensor.subtensor_ne_zero_iff]
  refine ⟨fun l ↦ if l = 0 then x₁ else x₂, fun l ↦ if l = 0 then y₁ else y₂,
    fun l ↦ if l = 0 then z₁ else z₂, ?_, ?_, ?_, ?_⟩
  · ext; simp [cwPowerPart, Fin.sum_univ_two, hI]
  · ext; simp [cwPowerPart, Fin.sum_univ_two, hJ]
  · ext; simp [cwPowerPart, Fin.sum_univ_two, hK]
  · change triTensorPow (cwTensor F q) 2 _ ≠ 0
    rw [triTensorPow_apply, Fin.prod_univ_two]
    simpa using mul_ne_zero h₁ h₂

/-- **Non-Degenerate Strict-Penalty Witness on `CW_q^⊗2`** (Sections 4–6): for every field `F` and
every `q ≥ 1`, the `(2 · 2 + 3) = 7`-partitioned tensor `cwPowerPartitioned F q 2` of `CW_q^⊗2`
admits explicit probability distributions `α, β` with identical `X`, `Y`, and `Z` marginals
(`β ∈ P.sameMarginals α`) such that `α_N = 3`, `β_N = 6`, `α_N < max_{β' ∈ D_α} β'_N`, and the
refined Laser penalty factor is strictly less than `1`: `√(α_N / max_{β' ∈ D_α} β'_N) < 1`. -/
theorem cwSquare_exists_dist_alphaN_lt_maxBetaN (F : Type*) [Field F] {q : ℕ} (hq : 1 ≤ q) :
    let P := cwPowerPartitioned F q 2
    ∃ α β : Fin 5 × Fin 5 × Fin 5 → ℝ,
      P.IsDist α ∧ β ∈ P.sameMarginals α ∧
      P.alphaN α = 3 ∧ P.alphaN β = 6 ∧
      P.alphaN α < P.maxBetaN α ∧
      Real.sqrt (P.alphaN α / P.maxBetaN α) < 1 := by
  intro P
  let SetA : Finset (Fin 5 × Fin 5 × Fin 5) := {(0, 2, 2), (1, 0, 3), (2, 1, 1)}
  let SetAB : Finset (Fin 5 × Fin 5 × Fin 5) :=
    {(0, 2, 2), (1, 0, 3), (2, 1, 1), (0, 1, 3), (1, 2, 1), (2, 0, 2)}
  have hA_card : SetA.card = 3 := by decide
  have hAB_card : SetAB.card = 6 := by decide
  have hcX : ∀ i : Fin 5,
      (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ (i, p.1, p.2) ∈ SetAB).card =
      2 * (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ (i, p.1, p.2) ∈ SetA).card := by decide
  have hcY : ∀ j : Fin 5,
      (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ (p.1, j, p.2) ∈ SetAB).card =
      2 * (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ (p.1, j, p.2) ∈ SetA).card := by decide
  have hcZ : ∀ k : Fin 5,
      (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ (p.1, p.2, k) ∈ SetAB).card =
      2 * (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ (p.1, p.2, k) ∈ SetA).card := by decide
  let α : Fin 5 × Fin 5 × Fin 5 → ℝ := fun t ↦ if t ∈ SetA then 1 / 3 else 0
  let β : Fin 5 × Fin 5 × Fin 5 → ℝ := fun t ↦ if t ∈ SetAB then 1 / 6 else 0
  let u0 : Fin (q + 2) := ⟨0, by omega⟩
  let u1 : Fin (q + 2) := ⟨1, by omega⟩
  let u2 : Fin (q + 2) := ⟨q + 1, by omega⟩
  have hc002 : cwTensor F q (u0, u0, u2) ≠ 0 := by simp [u0, u2, cwTensor_apply]
  have hc011 : cwTensor F q (u0, u1, u1) ≠ 0 := by simp [u0, u1, cwTensor_apply, hq]
  have hc101 : cwTensor F q (u1, u0, u1) ≠ 0 := by simp [u0, u1, cwTensor_apply, hq]
  have hc110 : cwTensor F q (u1, u1, u0) ≠ 0 := by simp [u0, u1, cwTensor_apply, hq]
  have hp0 : cwPart q u0 = 0 := cwPart_zero q
  have hp1 : cwPart q u1 = 1 := cwPart_of_mid le_rfl hq
  have hp2 : cwPart q u2 = 2 := cwPart_last q
  have hm022 : ((0, 2, 2) : Fin 5 × Fin 5 × Fin 5) ∈ P.support :=
    mem_support_cwSquare_of_add F q hc011 hc011 0 2 2
      (by simp [hp0]) (by simp [hp1]) (by simp [hp1])
  have hm103 : ((1, 0, 3) : Fin 5 × Fin 5 × Fin 5) ∈ P.support :=
    mem_support_cwSquare_of_add F q hc101 hc002 1 0 3
      (by simp [hp1, hp0]) (by simp [hp0]) (by simp [hp1, hp2])
  have hm211 : ((2, 1, 1) : Fin 5 × Fin 5 × Fin 5) ∈ P.support :=
    mem_support_cwSquare_of_add F q hc110 hc101 2 1 1
      (by simp [hp1]) (by simp [hp1, hp0]) (by simp [hp0, hp1])
  have hm013 : ((0, 1, 3) : Fin 5 × Fin 5 × Fin 5) ∈ P.support :=
    mem_support_cwSquare_of_add F q hc011 hc002 0 1 3
      (by simp [hp0]) (by simp [hp1, hp0]) (by simp [hp1, hp2])
  have hm121 : ((1, 2, 1) : Fin 5 × Fin 5 × Fin 5) ∈ P.support :=
    mem_support_cwSquare_of_add F q hc110 hc011 1 2 1
      (by simp [hp1, hp0]) (by simp [hp1]) (by simp [hp0, hp1])
  have hm202 : ((2, 0, 2) : Fin 5 × Fin 5 × Fin 5) ∈ P.support :=
    mem_support_cwSquare_of_add F q hc101 hc101 2 0 2
      (by simp [hp1]) (by simp [hp0]) (by simp [hp1])
  have hA_sub : SetA ⊆ P.support := by
    intro t ht
    simp only [SetA, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hAB_sub : SetAB ⊆ P.support := by
    intro t ht
    simp only [SetAB, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hsum_unif : ∀ (U : Finset (Fin 5 × Fin 5 × Fin 5)) (hU : U ⊆ P.support) (c : ℝ),
      ∑ t ∈ P.support, (if t ∈ U then c else 0) = (U.card : ℝ) * c := by
    intro U hU c
    rw [← Finset.sum_subset hU (fun t _ ht ↦ ite_eq_right ht),
      Finset.sum_congr rfl (fun t ht ↦ ite_eq_left ht), Finset.sum_const, nsmul_eq_mul]
  have hprod_unif : ∀ (U : Finset (Fin 5 × Fin 5 × Fin 5)) (hU : U ⊆ P.support) (c : ℝ),
      P.alphaN (fun t ↦ if t ∈ U then c else 0) = entTerm c ^ U.card := by
    intro U hU c
    rw [P.alphaN_apply, ← Finset.prod_subset hU (fun t _ ht ↦ by rw [ite_eq_right ht,
      entTerm_zero]),
      Finset.prod_congr rfl (fun t ht ↦ by rw [ite_eq_left ht]), Finset.prod_const]
  have hα : P.IsDist α := (P.isDist_iff _).mpr
    ⟨fun t ↦ by dsimp [α]; split_ifs <;> norm_num,
     fun t ht ↦ ite_eq_right fun hm ↦ ht (hA_sub hm),
     by dsimp [α]; rw [hsum_unif SetA hA_sub, hA_card]; norm_num⟩
  have hβ_dist : P.IsDist β := (P.isDist_iff _).mpr
    ⟨fun t ↦ by dsimp [β]; split_ifs <;> norm_num,
     fun t ht ↦ ite_eq_right fun hm ↦ ht (hAB_sub hm),
     by dsimp [β]; rw [hsum_unif SetAB hAB_sub, hAB_card]; norm_num⟩
  have hsum_pair : ∀ (p : Fin 5 × Fin 5 → Prop) [DecidablePred p] (c : ℝ),
      (∑ j : Fin 5, ∑ k : Fin 5, if p (j, k) then c else (0 : ℝ)) =
      ((Finset.univ.filter p).card : ℝ) * c := by
    intro p _ c
    rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
  have hβ_same : β ∈ P.sameMarginals α := by
    refine (P.mem_sameMarginals_iff _ _).mpr ⟨hβ_dist, ?_, ?_, ?_⟩
    · ext i; rw [P.xMarginal_apply, P.xMarginal_apply]
      change (∑ j : Fin 5, ∑ k : Fin 5, if (i, j, k) ∈ SetAB then (1 / 6 : ℝ) else 0) =
        ∑ j : Fin 5, ∑ k : Fin 5, if (i, j, k) ∈ SetA then (1 / 3 : ℝ) else 0
      rw [hsum_pair (fun p ↦ (i, p.1, p.2) ∈ SetAB), hsum_pair (fun p ↦ (i, p.1, p.2) ∈ SetA),
        hcX i]
      push_cast; ring
    · ext j; rw [P.yMarginal_apply, P.yMarginal_apply]
      change (∑ i : Fin 5, ∑ k : Fin 5, if (i, j, k) ∈ SetAB then (1 / 6 : ℝ) else 0) =
        ∑ i : Fin 5, ∑ k : Fin 5, if (i, j, k) ∈ SetA then (1 / 3 : ℝ) else 0
      rw [hsum_pair (fun p ↦ (p.1, j, p.2) ∈ SetAB), hsum_pair (fun p ↦ (p.1, j, p.2) ∈ SetA),
        hcY j]
      push_cast; ring
    · ext k; rw [P.zMarginal_apply, P.zMarginal_apply]
      change (∑ i : Fin 5, ∑ j : Fin 5, if (i, j, k) ∈ SetAB then (1 / 6 : ℝ) else 0) =
        ∑ i : Fin 5, ∑ j : Fin 5, if (i, j, k) ∈ SetA then (1 / 3 : ℝ) else 0
      rw [hsum_pair (fun p ↦ (p.1, p.2, k) ∈ SetAB), hsum_pair (fun p ↦ (p.1, p.2, k) ∈ SetA),
        hcZ k]
      push_cast; ring
  have hN_α : P.alphaN α = 3 := by
    dsimp [α]
    rw [hprod_unif SetA hA_sub, hA_card, entTerm_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hN_β : P.alphaN β = 6 := by
    dsimp [β]
    rw [hprod_unif SetAB hAB_sub, hAB_card, entTerm_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show -(1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hlt_max : P.alphaN α < P.maxBetaN α :=
    calc P.alphaN α = 3 := hN_α
      _ < 6 := by norm_num
      _ = P.alphaN β := hN_β.symm
      _ ≤ P.maxBetaN α := P.alphaN_le_maxBetaN hβ_same
  exact ⟨α, β, hα, hβ_same, hN_α, hN_β, hlt_max,
    (P.sqrt_alphaN_div_maxBetaN_lt_one_iff hα).mpr hlt_max⟩

end Papers.arxiv_2010_05846
