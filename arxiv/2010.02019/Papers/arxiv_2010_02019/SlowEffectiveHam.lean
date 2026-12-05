module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerard 't Hooft, "Fast Vacuum Fluctuations
   and the Emergence of Quantum Mechanics", arXiv:2010.02019 (v2),
   https://arxiv.org/abs/2010.02019, DOI: https://doi.org/10.1007/s10701-021-00464-7. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2010_02019.FastVariables
public import «Papers».arxiv_2010_02019.CBitsAndSwitches

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Matrix.Block

/-!
# Composite Hamiltonian, Pair-Coincidence Switches, and Effective Slow Hamiltonian

Formalization of Sections 2, 4, and 5 (Eq. (5.1)) of
Gerard 't Hooft, "Fast Vacuum Fluctuations and the Emergence of Quantum Mechanics"
(arXiv:2010.02019v2). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2010_02019

open Matrix Complex
open scoped Kronecker Matrix

/-! ### Section 1: Composite Fast-Slow Unperturbed Hamiltonian -/

/-- Unperturbed composite Hamiltonian $H_0 \otimes I_N$ on fast and slow variables. -/
noncomputable def totalFastHam {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ :=
  fastHam L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)
theorem totalFastHam_def {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    totalFastHam L = fastHam L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) := by rfl
@[simp] theorem totalFastHam_apply {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (p q : FastState L × Fin N) :
    totalFastHam L p q = if p.2 = q.2 then fastHam L p.1 q.1 else 0 := by
  by_cases h : p.2 = q.2 <;> simp [totalFastHam_def, Matrix.one_apply, h]
/-- `totalFastHam L` is Hermitian. -/
theorem totalFastHam_isHermitian {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    (totalFastHam L).IsHermitian := by rw [Matrix.IsHermitian, totalFastHam_def,
  Matrix.conjTranspose_kronecker, (fastHam_isHermitian L).eq, Matrix.conjTranspose_one]

/-- Product vector $\varphi \otimes v$ on the composite fast-slow space. -/
def prodVec {N : ℕ} {L : Fin N → ℕ} (φ : FastState L → ℂ) (v : Fin N → ℂ) :
    FastState L × Fin N → ℂ := fun p => φ p.1 * v p.2
theorem prodVec_def {N : ℕ} {L : Fin N → ℕ} (φ : FastState L → ℂ) (v : Fin N → ℂ) :
    prodVec φ v = fun p => φ p.1 * v p.2 := by rfl
@[simp] theorem prodVec_apply {N : ℕ} {L : Fin N → ℕ} (φ : FastState L → ℂ) (v : Fin N → ℂ)
    (p : FastState L × Fin N) : prodVec φ v p = φ p.1 * v p.2 := by rfl

private lemma kronecker_mulVec_prodVec {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (A : Matrix (FastState L) (FastState L) ℂ) (B : Matrix (Fin N) (Fin N) ℂ)
    (φ : FastState L → ℂ) (v : Fin N → ℂ) :
    (A ⊗ₖ B) *ᵥ prodVec φ v = prodVec (A *ᵥ φ) (B *ᵥ v) := by
  ext ⟨x, r⟩; simp only [Matrix.mulVec, dotProduct, prodVec_apply, kronecker_apply,
    Fintype.sum_prod_type]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Every fast eigenstate $\varphi_n \otimes v$ is an eigenvector of `totalFastHam L` with
eigenvalue `fastEnergy L n`, exhibiting $N$-fold degeneracy over the slow space. -/
theorem totalFastHam_mulVec_eigenstate {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (n : FastState L) (v : Fin N → ℂ) : totalFastHam L *ᵥ prodVec (fastEigenstate L n) v =
      (fastEnergy L n : ℂ) • prodVec (fastEigenstate L n) v := by
  rw [totalFastHam_def, kronecker_mulVec_prodVec, fastHam_mulVec_eigenstate, Matrix.one_mulVec]
  ext ⟨x, r⟩; simp [mul_assoc]

/-- Every slow vector tensored with `fastGroundState L` lies in the kernel of `totalFastHam L`. -/
theorem totalFastHam_mulVec_groundState {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (v : Fin N → ℂ) : totalFastHam L *ᵥ prodVec (fastGroundState L) v = 0 := by
  rw [fastGroundState_def, totalFastHam_mulVec_eigenstate, fastEnergy_zero,
    Complex.ofReal_zero, zero_smul]

private lemma matrix_expSeries_summable {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) : Summable (fun k : ℕ => (k.factorial⁻¹ : ℚ) • A ^ k) := by
  let C : ℝ := 1 + ∑ b : α, ∑ a : α, ‖A a b‖
  have hC0 : 0 ≤ C := add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hcol : ∀ c : α, ∑ m : α, ‖A m c‖ ≤ C := fun c =>
    (Finset.single_le_sum (f := fun b : α => ∑ m : α, ‖A m b‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ c)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hpow : ∀ k : ℕ, ∀ r c : α, ‖(A ^ k) r c‖ ≤ C ^ k := fun k => by
    induction k with | zero => intro r c; by_cases hrc : r = c <;> simp [hrc] | succ k ih =>
      intro r c; rw [pow_succ, Matrix.mul_apply]
      calc ‖∑ m : α, (A ^ k) r m * A m c‖ ≤ ∑ m : α, ‖(A ^ k) r m‖ * ‖A m c‖ := by
            simpa only [norm_mul] using norm_sum_le Finset.univ fun m => (A ^ k) r m * A m c
        _ ≤ ∑ m : α, C ^ k * ‖A m c‖ := Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right (ih r m) (norm_nonneg _)
        _ ≤ C ^ (k + 1) := by rw [← Finset.mul_sum, pow_succ]; exact
            mul_le_mul_of_nonneg_left (hcol c) (pow_nonneg hC0 k)
  refine Pi.summable.mpr fun r => Pi.summable.mpr fun c =>
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) (C : ℂ)).of_norm_bounded fun k => ?_
  rw [Matrix.smul_apply, ← smul_one_smul ℝ (k.factorial⁻¹ : ℚ),
    ← smul_one_smul ℝ (k.factorial⁻¹ : ℚ) ((C : ℂ) ^ k), Rat.smul_one_eq_cast, norm_smul,
    norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hC0]
  exact mul_le_mul_of_nonneg_left (hpow k r c) (norm_nonneg _)

private lemma pi_matrix_exp_apply {ι α : Type*} [Fintype α] [DecidableEq α]
    (M : ι → Matrix α α ℂ) (i : ι) : NormedSpace.exp M i = NormedSpace.exp (M i) := by
  rw [NormedSpace.exp_eq_tsum_rat (𝔸 := ι → Matrix α α ℂ),
    NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix α α ℂ)]
  have hs : Summable (fun k : ℕ => (k.factorial⁻¹ : ℚ) • M ^ k) := Pi.summable.mpr fun j => by
    simpa [Pi.smul_apply, Pi.pow_apply] using matrix_expSeries_summable (M j)
  simpa [Pi.smul_apply, Pi.pow_apply] using Pi.tsum_apply hs

/-- Under unperturbed evolution $\exp(-i t H_0)$, slow states do not evolve. -/
theorem exp_totalFastHam_nat {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] (t : ℕ) :
    NormedSpace.exp (-(Complex.I * (t : ℂ)) • totalFastHam L) =
      (fastShiftOp L ^ t) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [totalFastHam_def, Matrix.kronecker_one, ← Matrix.blockDiagonal_smul,
    Matrix.exp_blockDiagonal, Matrix.kronecker_one]
  congr 1; funext i; rw [pi_matrix_exp_apply, Pi.smul_apply, exp_fastHam_nat_eq_fastShiftOp_pow]

/-! ### Section 2: Fast Pair-Coincidence Trigger Projector -/

/-- Diagonal projector onto fast configurations satisfying $x_i = u$ and $x_j = v$. -/
def pairTrigger {N : ℕ} (L : Fin N → ℕ) (i j : Fin N) (u : ZMod (L i)) (v : ZMod (L j)) :
    Matrix (FastState L) (FastState L) ℂ :=
  Matrix.diagonal (fun x => if x i = u ∧ x j = v then 1 else 0)
theorem pairTrigger_def {N : ℕ} (L : Fin N → ℕ) (i j : Fin N) (u : ZMod (L i)) (v : ZMod (L j)) :
    pairTrigger L i j u v = Matrix.diagonal (fun x => if x i = u ∧ x j = v then 1 else 0) := by
  rfl
@[simp] theorem pairTrigger_apply {N : ℕ} (L : Fin N → ℕ) (i j : Fin N)
    (u : ZMod (L i)) (v : ZMod (L j)) (x y : FastState L) : pairTrigger L i j u v x y =
      if x = y then (if x i = u ∧ x j = v then 1 else 0) else 0 := by
  rw [pairTrigger_def, Matrix.diagonal_apply]
/-- `pairTrigger L i j u v` is Hermitian. -/
theorem pairTrigger_isHermitian {N : ℕ} (L : Fin N → ℕ) (i j : Fin N)
    (u : ZMod (L i)) (v : ZMod (L j)) : (pairTrigger L i j u v).IsHermitian := by
  ext x y; by_cases hxy : x = y
  · subst hxy; by_cases h : x i = u ∧ x j = v <;> simp [h]
  · simp [hxy, Ne.symm hxy]
/-- `pairTrigger L i j u v` is idempotent. -/
@[simp] theorem pairTrigger_sq {N : ℕ} (L : Fin N → ℕ) [∀ k, NeZero (L k)] (i j : Fin N)
    (u : ZMod (L i)) (v : ZMod (L j)) :
    pairTrigger L i j u v * pairTrigger L i j u v = pairTrigger L i j u v := by
  rw [pairTrigger_def, Matrix.diagonal_mul_diagonal]; congr 1; funext x
  by_cases h : x i = u ∧ x j = v <;> simp [h]

/-- Number of fast states with $x_i = u \land x_j = v$ times $L_i L_j$ equals `fastPeriod L`. -/
theorem card_pairTrigger_locus {N : ℕ} (L : Fin N → ℕ) [∀ k, NeZero (L k)]
    {i j : Fin N} (hij : i ≠ j) (u : ZMod (L i)) (v : ZMod (L j)) :
    (Finset.univ.filter (fun x : FastState L => x i = u ∧ x j = v)).card * (L i * L j) =
      fastPeriod L := by
  let S := {x : FastState L // x i = u ∧ x j = v}
  let toFun : S × ZMod (L i) × ZMod (L j) → FastState L := fun ⟨x, a, b⟩ k =>
    if hki : k = i then hki ▸ a else if hkj : k = j then hkj ▸ b else x.1 k
  let invFun : FastState L → S × ZMod (L i) × ZMod (L j) := fun y =>
    (⟨fun k => if hki : k = i then hki ▸ u else if hkj : k = j then hkj ▸ v else y k,
      ⟨by simp, by simp [hij.symm]⟩⟩, y i, y j)
  have hcard := Fintype.card_congr (⟨toFun, invFun, fun ⟨⟨x, hxi, hxj⟩, a, b⟩ => by
    refine Prod.ext (Subtype.ext (funext fun k => ?_))
      (Prod.ext (by dsimp [toFun, invFun]; simp) (by dsimp [toFun, invFun]; simp [hij.symm]))
    dsimp [toFun, invFun]
    by_cases hki : k = i
    · subst hki; simp [hxi]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, hxj]
      · simp [hki, hkj], fun y => by
    ext k; dsimp [toFun, invFun]
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]⟩ :
    S × ZMod (L i) × ZMod (L j) ≃ FastState L)
  rwa [Fintype.card_prod, Fintype.card_prod, Fintype.card_subtype, ZMod.card, ZMod.card,
    card_fastState] at hcard

/-- Real fraction of fast states triggering $x_i = u \land x_j = v$ equals $(L_i L_j)^{-1}$. -/
theorem card_pairTrigger_locus_div {N : ℕ} (L : Fin N → ℕ) [∀ k, NeZero (L k)]
    {i j : Fin N} (hij : i ≠ j) (u : ZMod (L i)) (v : ZMod (L j)) :
    ((Finset.univ.filter (fun x : FastState L => x i = u ∧ x j = v)).card : ℝ) /
        (fastPeriod L : ℝ) = ((L i * L j : ℕ) : ℝ)⁻¹ := by
  have hcard : ((Finset.univ.filter (fun x : FastState L =>
      x i = u ∧ x j = v)).card : ℝ) * ((L i * L j : ℕ) : ℝ) = (fastPeriod L : ℝ) := by
    exact_mod_cast card_pairTrigger_locus L hij u v
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (fastPeriod_pos L).ne'), ← hcard, mul_left_comm,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne (L i)) (NeZero.ne (L j)))),
    mul_one]

/-- Expectation of `pairTrigger L i j u v` in any `fastEigenstate L n` is $1/(L_i L_j)$. -/
theorem pairTrigger_eigenstate_expectation {N : ℕ} (L : Fin N → ℕ) [∀ k, NeZero (L k)]
    {i j : Fin N} (hij : i ≠ j) (n : FastState L) (u : ZMod (L i)) (v : ZMod (L j)) :
    ∑ x : FastState L, ∑ y : FastState L,
      star (fastEigenstate L n x) * pairTrigger L i j u v x y * fastEigenstate L n y =
        (((L i * L j : ℕ) : ℝ) : ℂ)⁻¹ := by
  have hinner : ∀ x : FastState L, (∑ y : FastState L,
      star (fastEigenstate L n x) * pairTrigger L i j u v x y * fastEigenstate L n y) =
      if x i = u ∧ x j = v then (fastPeriod L : ℂ)⁻¹ else 0 := fun x => by
    rw [Finset.sum_eq_single x]
    · by_cases hx : x i = u ∧ x j = v
      · have hsq : star (fastEigenstate L n x) * fastEigenstate L n x =
            ((‖fastEigenstate L n x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm _ (fastEigenstate L n x), Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        simp only [pairTrigger_apply, eq_self, hx, and_self, ite_true, mul_one, hsq,
          fastEigenstate_born_uniform, Complex.ofReal_inv, Complex.ofReal_natCast]
      · simp [hx]
    · intro y _ hyx; simp [hyx.symm]
    · intro hm; exact (hm (Finset.mem_univ x)).elim
  simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simpa [div_eq_mul_inv] using congr_arg Complex.ofReal (card_pairTrigger_locus_div L hij u v)

/-- Ground-state expectation $\langle 0_{\mathrm{fast}} | \delta_{x_i, u} \delta_{x_j, v}
| 0_{\mathrm{fast}} \rangle = 1/(L_i L_j)$. -/
theorem pairTrigger_groundState_expectation {N : ℕ} (L : Fin N → ℕ) [∀ k, NeZero (L k)]
    {i j : Fin N} (hij : i ≠ j) (u : ZMod (L i)) (v : ZMod (L j)) :
    ∑ x : FastState L, ∑ y : FastState L,
      star (fastGroundState L x) * pairTrigger L i j u v x y * fastGroundState L y =
        (((L i * L j : ℕ) : ℝ) : ℂ)⁻¹ := by
  rw [fastGroundState_def]; exact pairTrigger_eigenstate_expectation L hij 0 u v

/-! ### Section 3: Switch Terms, Interaction Hamiltonian, and Effective Slow Hamiltonian -/

/-- Specification of an elementary pair-coincidence switch term $H_{1,ij}$ on $(i, j)$ ($i < j$)
with Pauli index `pauliIdx`, sign `sign`, and fast triggers `trigI`, `trigJ`. -/
structure SwitchTerm {N : ℕ} (L : Fin N → ℕ) where
  /-- First slow state index ($i < j$). -/
  i : Fin N
  /-- Second slow state index ($i < j$). -/
  j : Fin N
  /-- Strict ordering $i < j$ of the two slow states. -/
  hij : i < j
  /-- Pauli basis index in `{0, 1, 2, 3}` for $(I, \sigma_1, \sigma_2, \sigma_3)$. -/
  pauliIdx : Fin 4
  /-- Sign bit (`true` for `+1`, `false` for `-1`). -/
  sign : Bool
  /-- Trigger value for fast variable $x_i$. -/
  trigI : ZMod (L i)
  /-- Trigger value for fast variable $x_j$. -/
  trigJ : ZMod (L j)

/-- Decidable equality on `SwitchTerm L`. -/
scoped instance instDecidableEqSwitchTerm {N : ℕ} {L : Fin N → ℕ} : DecidableEq (SwitchTerm L) := by
  rintro ⟨i₁, j₁, hij₁, p₁, s₁, u₁, v₁⟩ ⟨i₂, j₂, hij₂, p₂, s₂, u₂, v₂⟩
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases hj : j₁ = j₂
    · subst hj
      by_cases hp : p₁ = p₂
      · subst hp
        by_cases hs : s₁ = s₂
        · subst hs
          by_cases hu : u₁ = u₂
          · subst hu
            by_cases hv : v₁ = v₂
            · subst hv; exact isTrue rfl
            · exact isFalse fun h => hv (by cases h; rfl)
          · exact isFalse fun h => hu (by cases h; rfl)
        · exact isFalse fun h => hs (by cases h; rfl)
      · exact isFalse fun h => hp (by cases h; rfl)
    · exact isFalse fun h => hj (by cases h; rfl)
  · exact isFalse fun h => hi (by cases h; rfl)

/-- Real sign $\pm 1$ of a switch term. -/
def SwitchTerm.signReal {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) : ℝ :=
  if t.sign then 1 else -1
theorem SwitchTerm.signReal_def {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) :
    t.signReal = if t.sign then 1 else -1 := by rfl
theorem SwitchTerm.signReal_eq_one_or_neg_one {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) :
    t.signReal = 1 ∨ t.signReal = -1 := by rw [SwitchTerm.signReal_def]; cases t.sign <;> simp

/-- Embedded two-state Pauli operator $\sigma_a(i, j)$ acting on the slow space. -/
def SwitchTerm.slowOp {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) : Matrix (Fin N) (Fin N) ℂ :=
  pauliEmbed t.pauliIdx t.i t.j t.hij.ne
theorem SwitchTerm.slowOp_def {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) :
    t.slowOp = pauliEmbed t.pauliIdx t.i t.j t.hij.ne := by rfl
theorem SwitchTerm.slowOp_isHermitian {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) :
    t.slowOp.IsHermitian := by rw [SwitchTerm.slowOp_def]; exact pauliEmbed_isHermitian _ _ _ _

/-- Coincidence predicate $x_i = x_{i,1} \land x_j = x_{j,1}$ for `t` firing at `x`. -/
def SwitchTerm.fires {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) (x : FastState L) : Prop :=
  x t.i = t.trigI ∧ x t.j = t.trigJ
theorem SwitchTerm.fires_def {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) (x : FastState L) :
    t.fires x ↔ (x t.i = t.trigI ∧ x t.j = t.trigJ) := by rfl
/-- Decidability of `SwitchTerm.fires`. -/
scoped instance instDecidableSwitchTermFires {N : ℕ} {L : Fin N → ℕ}
    (t : SwitchTerm L) (x : FastState L) : Decidable (t.fires x) :=
  decidable_of_iff (x t.i = t.trigI ∧ x t.j = t.trigJ) (SwitchTerm.fires_def t x).symm

/-- Fast trigger projector $\delta_{x_i, x_{i,1}} \delta_{x_j, x_{j,1}}$ for `t`. -/
def SwitchTerm.trigger {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) :
    Matrix (FastState L) (FastState L) ℂ := pairTrigger L t.i t.j t.trigI t.trigJ
theorem SwitchTerm.trigger_def {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) :
    t.trigger = pairTrigger L t.i t.j t.trigI t.trigJ := by rfl
@[simp] theorem SwitchTerm.trigger_apply {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L)
    (x y : FastState L) : t.trigger x y = if x = y then (if t.fires x then 1 else 0) else 0 := by
  simp only [SwitchTerm.trigger_def, pairTrigger_apply, SwitchTerm.fires_def]
theorem SwitchTerm.trigger_isHermitian {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) :
    t.trigger.IsHermitian := by
  rw [SwitchTerm.trigger_def]; exact pairTrigger_isHermitian L t.i t.j t.trigI t.trigJ

/-- Single switch term Hamiltonian $H_{1,ij} = \pm \frac{\pi}{2} P_{ij} \otimes \sigma_a(i,j)$. -/
noncomputable def switchTermHam {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) :
    Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ :=
  ((t.signReal * (Real.pi / 2) : ℝ) : ℂ) • (t.trigger ⊗ₖ t.slowOp)
theorem switchTermHam_def {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) :
    switchTermHam t = ((t.signReal * (Real.pi / 2) : ℝ) : ℂ) • (t.trigger ⊗ₖ t.slowOp) := by rfl
theorem switchTermHam_apply {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L)
    (p q : FastState L × Fin N) : switchTermHam t p q = ((t.signReal * (Real.pi / 2) : ℝ) : ℂ) *
      (t.trigger p.1 q.1 * t.slowOp p.2 q.2) := by simp [switchTermHam_def]
/-- `switchTermHam t` is Hermitian. -/
theorem switchTermHam_isHermitian {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) :
    (switchTermHam t).IsHermitian := by rw [Matrix.IsHermitian, switchTermHam_def,
  Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
  Matrix.conjTranspose_kronecker, t.trigger_isHermitian.eq, t.slowOp_isHermitian.eq]

/-- Total interaction Hamiltonian $H_1 = \sum_{t \in \mathrm{terms}} H_t$. -/
noncomputable def interactionHam {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) :
    Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ := (terms.map switchTermHam).sum
theorem interactionHam_def {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) :
    interactionHam terms = (terms.map switchTermHam).sum := by rfl
@[simp] theorem interactionHam_nil {N : ℕ} {L : Fin N → ℕ} :
    interactionHam (L := L) [] = 0 := by rfl
@[simp] theorem interactionHam_cons {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L)
    (terms : List (SwitchTerm L)) :
    interactionHam (t :: terms) = switchTermHam t + interactionHam terms := by rfl
@[simp] theorem interactionHam_apply {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L))
    (p q : FastState L × Fin N) :
    interactionHam terms p q = (terms.map fun t => switchTermHam t p q).sum := by
  induction terms with | nil => simp | cons t ts ih => simp [ih]
/-- `interactionHam terms` is Hermitian. -/
theorem interactionHam_isHermitian {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) :
    (interactionHam terms).IsHermitian := by induction terms with
  | nil => rw [interactionHam_nil]; exact Matrix.isHermitian_zero
  | cons t ts ih => rw [interactionHam_cons]; exact (switchTermHam_isHermitian t).add ih

/-- Full composite Hamiltonian $H = H_0 \otimes I_N + H_1$. -/
noncomputable def totalHam {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (terms : List (SwitchTerm L)) : Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ :=
  totalFastHam L + interactionHam terms
theorem totalHam_def {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)] (terms : List (SwitchTerm L)) :
    totalHam terms = totalFastHam L + interactionHam terms := by rfl
/-- `totalHam terms` is Hermitian. -/
theorem totalHam_isHermitian {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (terms : List (SwitchTerm L)) : (totalHam terms).IsHermitian :=
  (totalFastHam_isHermitian L).add (interactionHam_isHermitian terms)

/-- Single-term effective slow Hamiltonian contribution $\pm \frac{\pi}{2 L_i L_j} \sigma_a$. -/
noncomputable def effectiveSlowTerm {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((t.signReal * (Real.pi / 2) / ((L t.i * L t.j : ℕ) : ℝ) : ℝ) : ℂ) • t.slowOp
theorem effectiveSlowTerm_def {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) : effectiveSlowTerm t =
    ((t.signReal * (Real.pi / 2) / ((L t.i * L t.j : ℕ) : ℝ) : ℝ) : ℂ) • t.slowOp := by rfl
theorem effectiveSlowTerm_apply {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) (r c : Fin N) :
    effectiveSlowTerm t r c = ((t.signReal * (Real.pi / 2) /
      ((L t.i * L t.j : ℕ) : ℝ) : ℝ) : ℂ) * t.slowOp r c := by rfl
/-- `effectiveSlowTerm t` is Hermitian. -/
theorem effectiveSlowTerm_isHermitian {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L) :
    (effectiveSlowTerm t).IsHermitian := by rw [Matrix.IsHermitian, effectiveSlowTerm_def,
  Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, t.slowOp_isHermitian.eq]

/-- Effective slow Hamiltonian $H_{\mathrm{slow}} = \sum_t H_{\mathrm{eff},t}$. -/
noncomputable def effectiveSlowHam {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) :
    Matrix (Fin N) (Fin N) ℂ := (terms.map effectiveSlowTerm).sum
theorem effectiveSlowHam_def {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) :
    effectiveSlowHam terms = (terms.map effectiveSlowTerm).sum := by rfl
@[simp] theorem effectiveSlowHam_nil {N : ℕ} {L : Fin N → ℕ} :
    effectiveSlowHam (L := L) [] = 0 := by rfl
@[simp] theorem effectiveSlowHam_cons {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L)
    (terms : List (SwitchTerm L)) :
    effectiveSlowHam (t :: terms) = effectiveSlowTerm t + effectiveSlowHam terms := by rfl
@[simp] theorem effectiveSlowHam_apply {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L))
    (r c : Fin N) :
    effectiveSlowHam terms r c = (terms.map fun t => effectiveSlowTerm t r c).sum := by
  induction terms with | nil => simp | cons t ts ih => simp [ih]
/-- `effectiveSlowHam terms` is Hermitian. -/
theorem effectiveSlowHam_isHermitian {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) :
    (effectiveSlowHam terms).IsHermitian := by induction terms with
  | nil => rw [effectiveSlowHam_nil]; exact Matrix.isHermitian_zero
  | cons t ts ih => rw [effectiveSlowHam_cons]; exact (effectiveSlowTerm_isHermitian t).add ih

/-- Expectation matrix of a composite operator in the fast ground state. -/
noncomputable def fastGroundExpectation {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (A : Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c => ∑ x : FastState L, ∑ y : FastState L,
    star (fastGroundState L x) * A (x, r) (y, c) * fastGroundState L y
theorem fastGroundExpectation_def {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (A : Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ) : fastGroundExpectation L A =
      Matrix.of fun r c => ∑ x : FastState L, ∑ y : FastState L,
        star (fastGroundState L x) * A (x, r) (y, c) * fastGroundState L y := by rfl
theorem fastGroundExpectation_apply {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (A : Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ) (r c : Fin N) :
    fastGroundExpectation L A r c = ∑ x : FastState L, ∑ y : FastState L,
      star (fastGroundState L x) * A (x, r) (y, c) * fastGroundState L y := by rfl
@[simp] theorem fastGroundExpectation_zero {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    fastGroundExpectation L 0 = 0 := by ext r c; simp [fastGroundExpectation_apply]
@[simp] theorem fastGroundExpectation_add {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (A B : Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ) :
    fastGroundExpectation L (A + B) = fastGroundExpectation L A + fastGroundExpectation L B := by
  ext r c; simp only [fastGroundExpectation_apply, Matrix.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]
@[simp] theorem fastGroundExpectation_smul {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (a : ℂ) (A : Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ) :
    fastGroundExpectation L (a • A) = a • fastGroundExpectation L A := by
  ext r c; simp only [fastGroundExpectation_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem fastGroundExpectation_sum {N : ℕ} {ι : Type*} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (s : Finset ι) (f : ι → Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ) :
    fastGroundExpectation L (∑ k ∈ s, f k) = ∑ k ∈ s, fastGroundExpectation L (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `fastGroundExpectation` preserves Hermiticity. -/
theorem fastGroundExpectation_isHermitian {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    {A : Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ} (hA : A.IsHermitian) :
    (fastGroundExpectation L A).IsHermitian := by
  ext r c; simp only [Matrix.conjTranspose_apply, fastGroundExpectation_apply, star_sum,
    star_mul', star_star]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [show star (A (x, c) (y, r)) = A (y, r) (x, c) by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.eq (y, r)) (x, c)]; ring

/-- `fastGroundExpectation` of a Kronecker product `F ⊗ₖ S`. -/
theorem fastGroundExpectation_kronecker {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (F : Matrix (FastState L) (FastState L) ℂ) (S : Matrix (Fin N) (Fin N) ℂ) :
    fastGroundExpectation L (F ⊗ₖ S) = (∑ x : FastState L, ∑ y : FastState L,
      star (fastGroundState L x) * F x y * fastGroundState L y) • S := by
  ext r c; simp only [fastGroundExpectation_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The fast ground-state expectation of `totalFastHam L` vanishes. -/
theorem fastGroundExpectation_totalFastHam {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    fastGroundExpectation L (totalFastHam L) = 0 := by
  rw [totalFastHam_def, fastGroundExpectation_kronecker]
  have h0 : ∑ x : FastState L, ∑ y : FastState L,
      star (fastGroundState L x) * fastHam L x y * fastGroundState L y = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hmul := congr_fun (fastHam_mulVec_groundState L) x
    simp only [Matrix.mulVec, dotProduct] at hmul
    rw [show (∑ y : FastState L, star (fastGroundState L x) * fastHam L x y * fastGroundState L y) =
      star (fastGroundState L x) * ∑ y : FastState L, fastHam L x y * fastGroundState L y by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _,
      hmul, Pi.zero_apply, mul_zero]
  rw [h0, zero_smul]

/-- The fast ground-state expectation of `switchTermHam t` equals `effectiveSlowTerm t`. -/
theorem fastGroundExpectation_switchTermHam {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (t : SwitchTerm L) : fastGroundExpectation L (switchTermHam t) = effectiveSlowTerm t := by
  rw [switchTermHam_def, fastGroundExpectation_smul, fastGroundExpectation_kronecker,
    SwitchTerm.trigger_def, pairTrigger_groundState_expectation L t.hij.ne t.trigI t.trigJ,
    smul_smul, effectiveSlowTerm_def]; congr 1
  rw [div_eq_mul_inv]; push_cast; ring

/-- Headline perturbative theorem (Eq. (5.1)): the fast ground-state expectation of
`totalHam terms` equals `effectiveSlowHam terms`. -/
theorem fastGroundExpectation_totalHam {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (terms : List (SwitchTerm L)) :
    fastGroundExpectation L (totalHam terms) = effectiveSlowHam terms := by
  rw [totalHam_def, fastGroundExpectation_add, fastGroundExpectation_totalFastHam, zero_add]
  induction terms with
  | nil => simp
  | cons t ts ih =>
    rw [interactionHam_cons, fastGroundExpectation_add, fastGroundExpectation_switchTermHam, ih,
      effectiveSlowHam_cons]

/-! ### Section 4: Exact Discrete Evolution & Commuting Floquet Period Theorem -/

/-- Block-diagonal composite operator applying slow matrix `M x` on each fast state `x`. -/
def condSlowOp {N : ℕ} {L : Fin N → ℕ} (M : FastState L → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then M p.1 p.2 q.2 else 0
theorem condSlowOp_def {N : ℕ} {L : Fin N → ℕ} (M : FastState L → Matrix (Fin N) (Fin N) ℂ) :
    condSlowOp M = Matrix.of fun p q => if p.1 = q.1 then M p.1 p.2 q.2 else 0 := by rfl
@[simp] theorem condSlowOp_apply {N : ℕ} {L : Fin N → ℕ}
    (M : FastState L → Matrix (Fin N) (Fin N) ℂ) (p q : FastState L × Fin N) :
    condSlowOp M p q = if p.1 = q.1 then M p.1 p.2 q.2 else 0 := by rfl
@[simp] theorem condSlowOp_one {N : ℕ} {L : Fin N → ℕ} :
    condSlowOp (fun _ : FastState L => (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 := by
  ext ⟨x₁, r⟩ ⟨x₂, c⟩; by_cases hx : x₁ = x₂ <;> simp [hx, Matrix.one_apply]
/-- `condSlowOp` is multiplicative in the conditioned matrix family. -/
theorem condSlowOp_mul {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (M₁ M₂ : FastState L → Matrix (Fin N) (Fin N) ℂ) :
    condSlowOp M₁ * condSlowOp M₂ = condSlowOp (fun x => M₁ x * M₂ x) := by
  ext ⟨x₁, r⟩ ⟨x₂, c⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x₁]
  · by_cases hx : x₁ = x₂ <;> simp [hx, Matrix.mul_apply]
  · intro y _ hy; simp [hy.symm]
  · intro hm; exact (hm (Finset.mem_univ x₁)).elim
/-- Conjugate transpose of `condSlowOp`. -/
theorem condSlowOp_conjTranspose {N : ℕ} {L : Fin N → ℕ}
    (M : FastState L → Matrix (Fin N) (Fin N) ℂ) :
    (condSlowOp M)ᴴ = condSlowOp (fun x => (M x)ᴴ) := by
  ext ⟨x₁, r⟩ ⟨x₂, c⟩; by_cases hx : x₁ = x₂
  · subst hx; simp [Matrix.conjTranspose_apply]
  · simp [hx, Ne.symm hx]
/-- `condSlowOp M` is unitary whenever every block `M x` is unitary. -/
theorem condSlowOp_mem_unitaryGroup {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    {M : FastState L → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ x : FastState L, M x ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    condSlowOp M ∈ Matrix.unitaryGroup (FastState L × Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, condSlowOp_conjTranspose,
    condSlowOp_mul, ← condSlowOp_one]
  congr 1; funext x; simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hM x

private lemma matrix_tsum_apply {α : Type*}
    (f : ℕ → Matrix α α ℂ) (hf : Summable f) (p q : α) :
    (∑' k : ℕ, f k) p q = ∑' k : ℕ, f k p q := by
  let eval : Matrix α α ℂ →+ ℂ :=
    { toFun := fun A => A p q, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have heval : Continuous eval := (continuous_apply q).comp (continuous_apply p)
  exact (hf.hasSum.map eval heval).tsum_eq.symm

/-- Matrix exponential of `condSlowOp M` computes the exponential blockwise. -/
theorem exp_condSlowOp {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (M : FastState L → Matrix (Fin N) (Fin N) ℂ) :
    NormedSpace.exp (condSlowOp M) = condSlowOp (fun x => NormedSpace.exp (M x)) := by
  have hpow : ∀ k : ℕ, condSlowOp M ^ k = condSlowOp (fun x => M x ^ k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ, ih, condSlowOp_mul]
  have hs : Summable (fun k : ℕ => (k.factorial⁻¹ : ℚ) • condSlowOp M ^ k) :=
    matrix_expSeries_summable (condSlowOp M)
  ext ⟨x₁, r⟩ ⟨x₂, c⟩
  rw [NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ)]
  dsimp only
  rw [matrix_tsum_apply _ hs (x₁, r) (x₂, c)]
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [condSlowOp_apply, ↓reduceIte,
      NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix (Fin N) (Fin N) ℂ)]
    have hsM : Summable (fun k : ℕ => (k.factorial⁻¹ : ℚ) • M x₁ ^ k) :=
      matrix_expSeries_summable (M x₁)
    rw [matrix_tsum_apply _ hsM r c]
    refine tsum_congr fun k => ?_
    simp [hpow k]
  · simp only [condSlowOp_apply, hx, ↓reduceIte]
    have hzero : (fun k : ℕ => ((k.factorial⁻¹ : ℚ) • condSlowOp M ^ k) (x₁, r) (x₂, c)) =
        fun _ => 0 := by
      funext k; simp [hpow k, hx]
    rw [hzero, tsum_zero]

/-- Slow interaction Hamiltonian conditioned on a fast state `x`. -/
noncomputable def slowHamAt {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L))
    (x : FastState L) : Matrix (Fin N) (Fin N) ℂ := (terms.map fun t =>
  if t.fires x then ((t.signReal * (Real.pi / 2) : ℝ) : ℂ) • t.slowOp else 0).sum
theorem slowHamAt_def {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) (x : FastState L) :
    slowHamAt terms x = (terms.map fun t =>
      if t.fires x then ((t.signReal * (Real.pi / 2) : ℝ) : ℂ) • t.slowOp else 0).sum := by rfl
@[simp] theorem slowHamAt_nil {N : ℕ} {L : Fin N → ℕ} (x : FastState L) :
    slowHamAt (L := L) [] x = 0 := by rfl
theorem slowHamAt_cons {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L)
    (terms : List (SwitchTerm L)) (x : FastState L) : slowHamAt (t :: terms) x = (if t.fires x
      then ((t.signReal * (Real.pi / 2) : ℝ) : ℂ) • t.slowOp else 0) + slowHamAt terms x := by
  rfl
theorem slowHamAt_apply {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L))
    (x : FastState L) (r c : Fin N) : slowHamAt terms x r c = (terms.map fun t =>
      if t.fires x then ((t.signReal * (Real.pi / 2) : ℝ) : ℂ) * t.slowOp r c else 0).sum := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    rw [slowHamAt_cons, Matrix.add_apply, List.map_cons, List.sum_cons, ih]; split_ifs <;> simp
/-- `slowHamAt terms x` is Hermitian. -/
theorem slowHamAt_isHermitian {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L))
    (x : FastState L) : (slowHamAt terms x).IsHermitian := by
  induction terms with
  | nil => rw [slowHamAt_nil]; exact Matrix.isHermitian_zero
  | cons t ts ih =>
    rw [slowHamAt_cons]; split_ifs
    · exact Matrix.IsHermitian.add (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, t.slowOp_isHermitian.eq]) ih
    · rw [zero_add]; exact ih

/-- Exact decomposition of `interactionHam terms` as `condSlowOp (slowHamAt terms)`. -/
theorem interactionHam_eq_condSlowOp {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) :
    interactionHam terms = condSlowOp (slowHamAt terms) := by
  ext ⟨x₁, r⟩ ⟨x₂, c⟩; by_cases hx : x₁ = x₂
  · subst hx; simp only [interactionHam_apply, condSlowOp_apply, ↓reduceIte, slowHamAt_apply]
    congr 1; refine List.map_congr_left fun t _ => ?_
    by_cases hf : t.fires x₁ <;> simp [switchTermHam_apply, hf]
  · simp only [interactionHam_apply, condSlowOp_apply, hx, ↓reduceIte]
    induction terms with
    | nil => simp
    | cons t ts ih => simp [switchTermHam_apply, hx]

/-- Single discrete-time composite unitary step $(U_{\mathrm{shift}} \otimes I_N) \exp(-i H_1)$. -/
noncomputable def discreteStepOp {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (terms : List (SwitchTerm L)) : Matrix (FastState L × Fin N) (FastState L × Fin N) ℂ :=
  (fastShiftOp L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *
    NormedSpace.exp (-Complex.I • interactionHam terms)
theorem discreteStepOp_def {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (terms : List (SwitchTerm L)) : discreteStepOp terms = (fastShiftOp L ⊗ₖ
      (1 : Matrix (Fin N) (Fin N) ℂ)) * NormedSpace.exp (-Complex.I • interactionHam terms) := by
  rfl
/-- `discreteStepOp terms` belongs to the unitary group. -/
theorem discreteStepOp_mem_unitaryGroup {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (terms : List (SwitchTerm L)) :
    discreteStepOp terms ∈ Matrix.unitaryGroup (FastState L × Fin N) ℂ := by
  have hshift : fastShiftOp L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) ∈
      Matrix.unitaryGroup (FastState L × Fin N) ℂ := by
    have hU := fastShiftOp_mem_unitaryGroup L
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      mul_one, hU, Matrix.one_kronecker_one]
  let A := -Complex.I • interactionHam terms
  have hskew : Aᴴ = -A := by simp only [A, neg_smul, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_smul, (interactionHam_isHermitian terms).eq, Complex.star_def,
    Complex.conj_I, neg_neg]
  have hexp : NormedSpace.exp A ∈ Matrix.unitaryGroup (FastState L × Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    change NormedSpace.exp A * (NormedSpace.exp A)ᴴ = 1
    rw [← Matrix.exp_conjTranspose, hskew,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  rw [discreteStepOp_def]; exact Submonoid.mul_mem _ hshift hexp

/-- Two switch terms share at least one slow state index. -/
def SwitchTerm.sharesIndex {N : ℕ} {L : Fin N → ℕ} (t₁ t₂ : SwitchTerm L) : Prop :=
  t₁.i = t₂.i ∨ t₁.i = t₂.j ∨ t₁.j = t₂.i ∨ t₁.j = t₂.j
theorem SwitchTerm.sharesIndex_def {N : ℕ} {L : Fin N → ℕ} (t₁ t₂ : SwitchTerm L) :
    t₁.sharesIndex t₂ ↔ (t₁.i = t₂.i ∨ t₁.i = t₂.j ∨ t₁.j = t₂.i ∨ t₁.j = t₂.j) := by rfl

/-- Distinct terms sharing a slow index never fire simultaneously, and `terms` has no duplicates. -/
def TriggersDisjointOnOverlap {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) : Prop :=
  terms.Nodup ∧ ∀ ⦃t₁⦄, t₁ ∈ terms → ∀ ⦃t₂⦄, t₂ ∈ terms → t₁ ≠ t₂ → t₁.sharesIndex t₂ →
    ∀ x : FastState L, ¬ (t₁.fires x ∧ t₂.fires x)
theorem TriggersDisjointOnOverlap_def {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) :
    TriggersDisjointOnOverlap terms ↔ (terms.Nodup ∧ ∀ ⦃t₁⦄, t₁ ∈ terms → ∀ ⦃t₂⦄, t₂ ∈ terms →
      t₁ ≠ t₂ → t₁.sharesIndex t₂ → ∀ x : FastState L, ¬ (t₁.fires x ∧ t₂.fires x)) := by rfl

/-- All switch operators in `terms` pairwise commute on the slow space. -/
def AllTermsCommute {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) : Prop :=
  ∀ ⦃t₁⦄, t₁ ∈ terms → ∀ ⦃t₂⦄, t₂ ∈ terms → Commute t₁.slowOp t₂.slowOp
theorem AllTermsCommute_def {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) :
    AllTermsCommute terms ↔ ∀ ⦃t₁⦄, t₁ ∈ terms → ∀ ⦃t₂⦄, t₂ ∈ terms →
      Commute t₁.slowOp t₂.slowOp := by rfl

private lemma commute_list_sum_right {R : Type*} [NonUnitalNonAssocSemiring R]
    (x : R) (l : List R) (h : ∀ y ∈ l, Commute x y) : Commute x l.sum := by
  induction l with
  | nil => rw [List.sum_nil]; exact Commute.zero_right x
  | cons y ys ih =>
    rw [List.sum_cons]
    exact Commute.add_right (h y List.mem_cons_self)
      (ih fun z hz => h z (List.mem_cons_of_mem y hz))

/-- When overlapping terms have disjoint fast triggers, $\exp(-i H_{\mathrm{slow}}(x))$
factorizes as the product of the $\pm \pi/2$ switch operators over the firing terms. -/
theorem exp_slowHamAt_factorizes_of_disjoint {N : ℕ} {L : Fin N → ℕ}
    (terms : List (SwitchTerm L)) (hdisj : TriggersDisjointOnOverlap terms) (x : FastState L) :
    NormedSpace.exp (-Complex.I • slowHamAt terms x) =
      ((terms.filter fun t => decide (t.fires x)).map fun t =>
        (1 - twoStateProj t.i t.j) - (Complex.I * (t.signReal : ℂ)) • t.slowOp).prod := by
  rw [TriggersDisjointOnOverlap_def] at hdisj
  induction terms with
  | nil => simp [NormedSpace.exp_zero]
  | cons t ts ih =>
    have ih' := ih ((TriggersDisjointOnOverlap_def ts).mpr ⟨(List.nodup_cons.mp hdisj.1).2,
      fun a ha b hb => hdisj.2 (List.mem_cons_of_mem t ha) (List.mem_cons_of_mem t hb)⟩)
    rw [slowHamAt_cons, smul_add, List.filter_cons]
    by_cases hf : t.fires x
    · have hcomm : Commute (-Complex.I • (((t.signReal * (Real.pi / 2) : ℝ) : ℂ) • t.slowOp))
          (-Complex.I • slowHamAt ts x) := by
        refine (Commute.smul_left ?_ _).smul_right _
        rw [slowHamAt_def]; refine commute_list_sum_right _ _ fun M hM => ?_
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hM
        by_cases hsf : s.fires x
        · have hns : ¬ t.sharesIndex s := fun hsh => hdisj.2 List.mem_cons_self
            (List.mem_cons_of_mem t hs) (fun heq => (List.nodup_cons.mp hdisj.1).1 (heq ▸ hs))
            hsh x ⟨hf, hsf⟩
          rw [SwitchTerm.sharesIndex_def] at hns; push Not at hns
          simp only [hsf, ↓reduceIte, SwitchTerm.slowOp_def]
          exact ((pauliEmbed_commute_of_disjoint t.hij.ne s.hij.ne hns.1 hns.2.1 hns.2.2.1
            hns.2.2.2).smul_left _).smul_right _
        · simp only [hsf, ↓reduceIte]; exact Commute.zero_right _
      simp only [hf, ↓reduceIte, decide_eq_true]
      rw [Matrix.exp_add_of_commute _ _ hcomm, ih',
        List.map_cons, List.prod_cons, smul_smul, neg_mul, SwitchTerm.slowOp_def]
      congr 1; exact exp_pauliEmbed_switch t.pauliIdx t.i t.j t.hij.ne t.signReal
        t.signReal_eq_one_or_neg_one
    · simp only [hf, decide_false, Bool.false_eq_true, ite_false, smul_zero, zero_add, ih']

private lemma condSlowOp_mul_shift {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (M : FastState L → Matrix (Fin N) (Fin N) ℂ) :
    condSlowOp M * (fastShiftOp L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) =
      (fastShiftOp L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *
        condSlowOp (fun x => M (fastStep L x)) := by
  ext ⟨x₁, r⟩ ⟨x₂, c⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x₁]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x₂]
    · simp only [condSlowOp_apply, ite_true, kronecker_apply, Matrix.one_apply, fastShiftOp_apply]
      rw [Finset.sum_eq_single c, Finset.sum_eq_single r]
      · by_cases hs : (fastStep L).symm x₁ = x₂
        · have hs' : x₁ = fastStep L x₂ := (Equiv.symm_apply_eq (fastStep L)).mp hs
          simp [hs']
        · simp [hs]
      · intro k _ hkr; simp [hkr.symm]
      · intro hm; exact (hm (Finset.mem_univ r)).elim
      · intro k _ hkc; simp [hkc]
      · intro hm; exact (hm (Finset.mem_univ c)).elim
    · intro y _ hy; simp [condSlowOp_apply, hy]
    · intro hm; exact (hm (Finset.mem_univ x₂)).elim
  · intro y _ hy; simp [condSlowOp_apply, hy.symm]
  · intro hm; exact (hm (Finset.mem_univ x₁)).elim

/-- Exact time-ordered product formula for `T` steps of `discreteStepOp terms`. -/
theorem discreteStepOp_pow {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (terms : List (SwitchTerm L)) (T : ℕ) : (discreteStepOp terms) ^ T =
      ((fastShiftOp L ^ T) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) * condSlowOp (fun x₀ =>
        ((List.range T).reverse.map (fun m =>
          NormedSpace.exp (-Complex.I • slowHamAt terms ((fastStep L ^ m) x₀)))).prod) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hexp_step : NormedSpace.exp (-Complex.I • interactionHam terms) =
        condSlowOp (fun x => NormedSpace.exp (-Complex.I • slowHamAt terms x)) := by
      rw [interactionHam_eq_condSlowOp, ← exp_condSlowOp]; congr 1
      ext ⟨x₁, _⟩ ⟨x₂, _⟩; by_cases hx : x₁ = x₂ <;> simp [hx]
    rw [pow_succ, ih, discreteStepOp_def, hexp_step, Matrix.mul_assoc]
    have hshift : condSlowOp (fun x₀ => ((List.range T).reverse.map (fun m =>
            NormedSpace.exp (-Complex.I • slowHamAt terms ((fastStep L ^ m) x₀)))).prod) *
          (fastShiftOp L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) =
        (fastShiftOp L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *
          condSlowOp (fun x₀ => ((List.range T).reverse.map (fun m =>
            NormedSpace.exp (-Complex.I • slowHamAt terms ((fastStep L ^ (m + 1)) x₀)))).prod) := by
      rw [condSlowOp_mul_shift]
      refine congr_arg
        (fun f => (fastShiftOp L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) * condSlowOp f)
        (funext fun x₀ => congr_arg List.prod (List.map_congr_left fun m _ => ?_))
      rw [pow_succ, Equiv.Perm.mul_apply]
    rw [← Matrix.mul_assoc _ (fastShiftOp L ⊗ₖ 1), hshift,
      Matrix.mul_assoc (fastShiftOp L ⊗ₖ 1),
      ← Matrix.mul_assoc ((fastShiftOp L ^ T) ⊗ₖ 1) (fastShiftOp L ⊗ₖ 1),
      ← Matrix.mul_kronecker_mul, ← pow_succ, one_mul, condSlowOp_mul]
    refine congr_arg (fun f => ((fastShiftOp L ^ (T + 1)) ⊗ₖ 1) * condSlowOp f)
      (funext fun x₀ => ?_)
    have hmap : (List.map Nat.succ (List.range T)).reverse =
        (List.range T).reverse.map Nat.succ := List.map_reverse.symm
    rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.prod_append,
      hmap, List.map_map]; simp [Function.comp_def]

private lemma exp_list_sum_of_commute {α ι : Type*} [Fintype α] [DecidableEq α]
    (l : List ι) (f : ι → Matrix α α ℂ) (hcomm : ∀ a ∈ l, ∀ b ∈ l, Commute (f a) (f b)) :
    NormedSpace.exp (l.map f).sum = (l.map fun a => NormedSpace.exp (f a)).prod := by
  induction l with
  | nil => simp [NormedSpace.exp_zero]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hhead : Commute (f a) (as.map f).sum := commute_list_sum_right _ _ fun y hy => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      exact hcomm a List.mem_cons_self b (List.mem_cons_of_mem a hb)
    rw [Matrix.exp_add_of_commute _ _ hhead,
      ih (fun x hx y hy => hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))]

private lemma list_sum_map_range_eq_fin_sum {M : Type*} [AddCommMonoid M]
    (T : ℕ) (f : ℕ → M) : ((List.range T).map f).sum = ∑ m : Fin T, f m.val := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp

private lemma prod_exp_slowHamAt_of_commute {N : ℕ} {L : Fin N → ℕ}
    {terms : List (SwitchTerm L)} (hcomm : AllTermsCommute terms) (T : ℕ) (x₀ : FastState L) :
    ((List.range T).reverse.map (fun m =>
        NormedSpace.exp (-Complex.I • slowHamAt terms ((fastStep L ^ m) x₀)))).prod =
      NormedSpace.exp (-Complex.I • ∑ m : Fin T, slowHamAt terms ((fastStep L ^ m.val) x₀)) := by
  rw [AllTermsCommute_def] at hcomm
  have hxy : ∀ x y : FastState L, Commute (slowHamAt terms x) (slowHamAt terms y) := fun x y => by
    rw [slowHamAt_def, slowHamAt_def]; refine (commute_list_sum_right _ _ fun A hA => ?_).symm
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hA
    refine (commute_list_sum_right _ _ fun B hB => ?_).symm
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hB
    split_ifs
    · exact ((hcomm ht₂ ht₁).smul_left (((t₂.signReal * (Real.pi / 2) : ℝ) : ℂ))).smul_right
        (((t₁.signReal * (Real.pi / 2) : ℝ) : ℂ))
    · exact Commute.zero_right _
    · exact Commute.zero_left _
    · exact Commute.zero_left 0
  rw [← exp_list_sum_of_commute _ (fun m => -Complex.I • slowHamAt terms ((fastStep L ^ m) x₀))
    fun a _ b _ => ((hxy _ _).smul_left _).smul_right _, List.map_reverse,
    (List.reverse_perm _).sum_eq, list_sum_map_range_eq_fin_sum, ← Finset.smul_sum]

/-- Headline exact commuting Floquet period theorem (Section 5, line 289): when periods $L_i$
are pairwise coprime and all switch terms commute, evolution over `fastPeriod L` steps acts as
$I_{\mathrm{fast}} \otimes \exp(-i (\prod_i L_i) H_{\mathrm{eff}})$. -/
theorem discreteStepOp_pow_fastPeriod_of_commute {N : ℕ} {L : Fin N → ℕ} [∀ i, NeZero (L i)]
    (terms : List (SwitchTerm L))
    (hcop : Pairwise (fun i j => Nat.Coprime (L i) (L j))) (hcomm : AllTermsCommute terms) :
    (discreteStepOp terms) ^ fastPeriod L = (1 : Matrix (FastState L) (FastState L) ℂ) ⊗ₖ
      NormedSpace.exp (-(Complex.I * (fastPeriod L : ℂ)) • effectiveSlowHam terms) := by
  rw [discreteStepOp_pow]; have hperm : (fastStep L)⁻¹ ^ fastPeriod L = 1 := by
    rw [inv_pow, inv_eq_one]; exact Equiv.Perm.ext (fun x => fastStep_pow_fastPeriod L x)
  rw [fastShiftOp_pow, hperm, Matrix.permMatrix_one, Matrix.one_kronecker_one, one_mul]
  have hslow : ∀ x₀ : FastState L, ((List.range (fastPeriod L)).reverse.map (fun m =>
        NormedSpace.exp (-Complex.I • slowHamAt terms ((fastStep L ^ m) x₀)))).prod =
      NormedSpace.exp (-(Complex.I * (fastPeriod L : ℂ)) • effectiveSlowHam terms) := by
    intro x₀; rw [prod_exp_slowHamAt_of_commute hcomm]
    have hsum : ∑ m : Fin (fastPeriod L), slowHamAt terms ((fastStep L ^ m.val) x₀) =
        (fastPeriod L : ℂ) • effectiveSlowHam terms := by
      rw [Fintype.sum_bijective _ (fastStep_fullPeriod_bijective L hcop x₀) _
        (fun x => slowHamAt terms x) (fun _ => rfl)]; simp only [slowHamAt_def]
      clear hcomm
      induction terms with
      | nil => simp [effectiveSlowHam_nil]
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih,
          effectiveSlowHam_cons, smul_add]
        congr 1; rw [← Finset.sum_filter, show Finset.univ.filter (fun x : FastState L =>
          t.fires x) = Finset.univ.filter (fun x : FastState L => x t.i = t.trigI ∧
            x t.j = t.trigJ) by ext x; simp [SwitchTerm.fires_def], Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℂ, effectiveSlowTerm_def, smul_smul, smul_smul]; congr 1
        have hdiv := congr_arg Complex.ofReal
          (card_pairTrigger_locus_div L t.hij.ne t.trigI t.trigJ)
        have hfp : (fastPeriod L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (fastPeriod_pos L).ne'
        simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_inv,
          div_eq_iff hfp] at hdiv
        push_cast at hdiv ⊢; rw [div_eq_mul_inv _ ((L t.i : ℂ) * (L t.j : ℂ))]
        linear_combination ((t.signReal : ℂ) * ((Real.pi : ℂ) / 2)) * hdiv
    rw [hsum, smul_smul, neg_mul]
  simp_rw [hslow]; ext ⟨x₁, _⟩ ⟨x₂, _⟩; by_cases hx : x₁ = x₂ <;> simp [hx]

private lemma singleton_effective_arg {N : ℕ} {L : Fin N → ℕ} [∀ k, NeZero (L k)]
    (t : SwitchTerm L) : -(Complex.I * ((L t.i * L t.j : ℕ) : ℂ)) • effectiveSlowHam [t] =
      -(Complex.I * ((t.signReal * (Real.pi / 2) : ℝ) : ℂ)) • t.slowOp := by
  simp only [effectiveSlowHam_cons, effectiveSlowHam_nil, add_zero, effectiveSlowTerm_def,
    smul_smul]; congr 1; push_cast
  have hL1 : (L t.i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L t.i))
  have hL2 : (L t.j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L t.j))
  field_simp [hL1, hL2]

/-- Exponential of `-(I * L_i * L_j) • effectiveSlowHam [t]` equals the $\pm \pi/2$ switch
operator on `(t.i, t.j)`. -/
theorem exp_effectiveSlowHam_singleton {N : ℕ} {L : Fin N → ℕ} [∀ k, NeZero (L k)]
    (t : SwitchTerm L) :
    NormedSpace.exp (-(Complex.I * ((L t.i * L t.j : ℕ) : ℂ)) • effectiveSlowHam [t]) =
      (1 - twoStateProj t.i t.j) - (Complex.I * (t.signReal : ℂ)) • t.slowOp := by
  rw [singleton_effective_arg, SwitchTerm.slowOp_def]
  exact exp_pauliEmbed_switch t.pauliIdx t.i t.j t.hij.ne t.signReal t.signReal_eq_one_or_neg_one

/-- For `[t]` with `Nat.Coprime (L t.i) (L t.j)`, the slow operator product over `L t.i * L t.j`
steps from any `x₀` equals `exp (-(I * L_i * L_j) • effectiveSlowHam [t])`. -/
theorem slowProd_single_pair_period {N : ℕ} {L : Fin N → ℕ} [∀ k, NeZero (L k)]
    (t : SwitchTerm L) (hcop : Nat.Coprime (L t.i) (L t.j)) (x₀ : FastState L) :
    ((List.range (L t.i * L t.j)).reverse.map (fun m =>
        NormedSpace.exp (-Complex.I • slowHamAt [t] ((fastStep L ^ m) x₀)))).prod =
      NormedSpace.exp (-(Complex.I * ((L t.i * L t.j : ℕ) : ℂ)) • effectiveSlowHam [t]) := by
  obtain ⟨m₀, hm₀, hm₀_uniq⟩ := pair_coincidence_unique_mod L hcop x₀ t.trigI t.trigJ
  have hsum : ∑ m : Fin (L t.i * L t.j), slowHamAt [t] ((fastStep L ^ m.val) x₀) =
      ((t.signReal * (Real.pi / 2) : ℝ) : ℂ) • t.slowOp := by
    rw [Finset.sum_eq_single m₀]
    · simp only [slowHamAt_cons, slowHamAt_nil, add_zero,
        (SwitchTerm.fires_def t _).mpr hm₀, ↓reduceIte]
    · intro m _ hmm₀; have hnf : ¬ t.fires ((fastStep L ^ m.val) x₀) :=
        fun hf => hmm₀ (hm₀_uniq m ((SwitchTerm.fires_def t _).mp hf))
      simp [slowHamAt_cons, slowHamAt_nil, hnf]
    · intro hm; exact (hm (Finset.mem_univ m₀)).elim
  rw [prod_exp_slowHamAt_of_commute (fun a ha b hb => by
    simp only [List.mem_singleton] at ha hb; subst ha; subst hb; exact Commute.refl _),
    hsum, smul_smul, neg_mul, ← singleton_effective_arg]

/-- Single-pair period theorem: for `terms = [t]` with `Nat.Coprime (L t.i) (L t.j)`, after
`L t.i * L t.j` steps the evolution equals `fastShiftOp L ^ (L t.i * L t.j)` tensored with the
effective exponential and exact $\pm \pi/2$ switch operator on `(t.i, t.j)`. -/
theorem discreteStepOp_single_pair_period {N : ℕ} {L : Fin N → ℕ} [∀ k, NeZero (L k)]
    (t : SwitchTerm L) (hcop : Nat.Coprime (L t.i) (L t.j)) :
    (discreteStepOp [t]) ^ (L t.i * L t.j) = (fastShiftOp L ^ (L t.i * L t.j)) ⊗ₖ
        NormedSpace.exp (-(Complex.I * ((L t.i * L t.j : ℕ) : ℂ)) • effectiveSlowHam [t]) ∧
      NormedSpace.exp (-(Complex.I * ((L t.i * L t.j : ℕ) : ℂ)) • effectiveSlowHam [t]) =
        (1 - twoStateProj t.i t.j) - (Complex.I * (t.signReal : ℂ)) • t.slowOp := by
  refine ⟨?_, exp_effectiveSlowHam_singleton t⟩
  let E := NormedSpace.exp (-(Complex.I * ((L t.i * L t.j : ℕ) : ℂ)) • effectiveSlowHam [t])
  rw [discreteStepOp_pow]; simp_rw [slowProd_single_pair_period t hcop]
  rw [show condSlowOp (fun _ : FastState L => E) = (1 : Matrix (FastState L) (FastState L) ℂ) ⊗ₖ E
    by ext ⟨x₁, _⟩ ⟨x₂, _⟩; by_cases hx : x₁ = x₂ <;> simp [hx],
    ← Matrix.mul_kronecker_mul, mul_one, one_mul]

end Papers.arxiv_2010_02019
