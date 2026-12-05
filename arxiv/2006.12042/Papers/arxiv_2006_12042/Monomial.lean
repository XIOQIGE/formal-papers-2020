module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelly Garion, Andrew W. Cross, "Synthesis
   of CNOT-Dihedral circuits with optimal number of two qubit gates", arXiv:2006.12042 (v1),
   https://arxiv.org/abs/2006.12042v1, DOI: https://doi.org/10.22331/q-2020-12-07-369. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_12042.Identities
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Monomial Structure, Local Dihedral Product, and Affine Linear Action

Formalizes the structural representation of $n$-qubit CNOT-Dihedral operators
from `arXiv:2006.12042v1`:
- `monomialProjSubgroup n`: projective monomial unitaries in `projUnitary n`, with underlying
  permutation `permOfMonomial`, normalized diagonal phase `diagPhaseNorm`, and extensionality
  `monomial_ext`.
- `localDihedralEquiv`: explicit canonical bijection between `(Fin n → Bool) × (Fin n → Fin m)`
  and `localDihedralGroup n m`, yielding `card_localDihedralGroup : Nat.card = (2 * m) ^ n`.
- `diagCrossRatioAt`: phase cross-ratio invariant detecting membership of `CS` and
  `CX * T^e * CX` in `localDihedralGroup n m` (`pCS_zpow_mem_localDihedral_iff`,
  `pCX_pT_zpow_pCX_mem_localDihedral_iff`).
- `linearPart`: group homomorphism `cnotDihedralGroup n m →* GL (Fin n) (ZMod 2)` extracting the
  invertible $\mathbb{F}_2$-linear part of the affine reversible basis permutation, together with
  the 6-element classification of `GL (Fin 2) (ZMod 2)` transvection products.

## Source correspondence

Corresponds to `CNOT_Dihedral_CS_general_paper_final.tex`
(`arXiv:2006.12042v1`), Section 2 (lines 280–289, Eqs. (4)–(5) citing Cross et al. `[NonCliff]`,
formalized at the projective monomial ket-action and affine-linear permutation level needed for
Section 3 rather than the explicit phase-polynomial $p_\alpha$ coefficient expansion) and
structural uniqueness arguments in Section 3 (lines 460–464, 509–521, 599–614, 692–693).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2006_12042

open scoped Matrix

section MonomialGroup

private lemma mem_monomial_one (n : ℕ) :
    ∃ (σ : Equiv.Perm (Fin n → Bool)) (φ : (Fin n → Bool) → Circle),
      (1 : projUnitary n) = projMk n (permPhaseUnitary σ φ) :=
  ⟨1, fun _ ↦ 1, by rw [permPhaseUnitary_one, projMk_one]⟩

/-- Subgroup of `projUnitary n` consisting of projective monomial unitaries. -/
noncomputable def monomialProjSubgroup (n : ℕ) : Subgroup (projUnitary n) where
  carrier := {u : projUnitary n | ∃ (σ : Equiv.Perm (Fin n → Bool))
    (φ : (Fin n → Bool) → Circle), u = projMk n (permPhaseUnitary σ φ)}
  one_mem' := mem_monomial_one n
  mul_mem' := by
    rintro u v ⟨σ₁, φ₁, rfl⟩ ⟨σ₂, φ₂, rfl⟩
    exact ⟨σ₁ * σ₂, fun x ↦ φ₁ (σ₂ x) * φ₂ x, by rw [← projMk_mul, permPhaseUnitary_mul]⟩
  inv_mem' := by
    rintro u ⟨σ, φ, rfl⟩
    exact ⟨σ⁻¹, fun x ↦ (φ (σ⁻¹ x))⁻¹, by rw [← projMk_inv, permPhaseUnitary_inv]⟩

lemma mem_monomialProjSubgroup_iff {n : ℕ} (u : projUnitary n) :
    u ∈ monomialProjSubgroup n ↔
      ∃ (σ : Equiv.Perm (Fin n → Bool)) (φ : (Fin n → Bool) → Circle),
        u = projMk n (permPhaseUnitary σ φ) := by rfl

lemma projMk_permPhaseUnitary_mem_monomial {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (φ : (Fin n → Bool) → Circle) :
    projMk n (permPhaseUnitary σ φ) ∈ monomialProjSubgroup n :=
  ⟨σ, φ, rfl⟩

/-- Underlying bitstring permutation of a projective monomial unitary. -/
noncomputable def permOfMonomial {n : ℕ} (u : monomialProjSubgroup n) :
    Equiv.Perm (Fin n → Bool) :=
  Classical.choose u.2

private noncomputable def rawPhaseOfMonomial {n : ℕ} (u : monomialProjSubgroup n) :
    (Fin n → Bool) → Circle :=
  Classical.choose (Classical.choose_spec u.2)

private lemma coe_eq_raw_monomial {n : ℕ} (u : monomialProjSubgroup n) :
    (u : projUnitary n) = projMk n (permPhaseUnitary (permOfMonomial u) (rawPhaseOfMonomial u)) :=
  Classical.choose_spec (Classical.choose_spec u.2)

/-- Unique bitstring permutation associated to a projective monomial unitary. -/
lemma permOfMonomial_eq_of_eq {n : ℕ} (u : monomialProjSubgroup n)
    {σ : Equiv.Perm (Fin n → Bool)} {φ : (Fin n → Bool) → Circle}
    (hu : (u : projUnitary n) = projMk n (permPhaseUnitary σ φ)) :
    permOfMonomial u = σ := by
  have heq : projMk n (permPhaseUnitary (permOfMonomial u) (rawPhaseOfMonomial u)) =
      projMk n (permPhaseUnitary σ φ) :=
    (coe_eq_raw_monomial u).symm.trans hu
  exact ((projMk_permPhaseUnitary_eq_iff _ _ _ _).mp heq).1

/-- Normalized diagonal phase function `x ↦ φ(0)⁻¹ * φ(x)` (invariant under global phase). -/
noncomputable def diagPhaseNorm {n : ℕ} (u : monomialProjSubgroup n) (x : Fin n → Bool) :
    Circle :=
  (rawPhaseOfMonomial u (fun _ ↦ false))⁻¹ * rawPhaseOfMonomial u x

/-- Evaluation formula for `diagPhaseNorm` from any monomial representative. -/
lemma diagPhaseNorm_eq_of_eq {n : ℕ} (u : monomialProjSubgroup n)
    {σ : Equiv.Perm (Fin n → Bool)} {φ : (Fin n → Bool) → Circle}
    (hu : (u : projUnitary n) = projMk n (permPhaseUnitary σ φ)) (x : Fin n → Bool) :
    diagPhaseNorm u x = (φ (fun _ ↦ false))⁻¹ * φ x := by
  have heq : projMk n (permPhaseUnitary (permOfMonomial u) (rawPhaseOfMonomial u)) =
      projMk n (permPhaseUnitary σ φ) :=
    (coe_eq_raw_monomial u).symm.trans hu
  obtain ⟨_, c, hc⟩ := (projMk_permPhaseUnitary_eq_iff _ _ _ _).mp heq
  rw [diagPhaseNorm, hc (fun _ ↦ false), hc x, mul_inv]
  calc c⁻¹ * (φ fun _ ↦ false)⁻¹ * (c * φ x)
      = (c⁻¹ * c) * ((φ fun _ ↦ false)⁻¹ * φ x) := by ac_rfl
    _ = (φ fun _ ↦ false)⁻¹ * φ x := by simp

@[simp]
lemma diagPhaseNorm_zero {n : ℕ} (u : monomialProjSubgroup n) :
    diagPhaseNorm u (fun _ ↦ false) = 1 := by
  rw [diagPhaseNorm, inv_mul_cancel]

lemma coe_eq_projMk_permOfMonomial_diagPhaseNorm {n : ℕ} (u : monomialProjSubgroup n) :
    (u : projUnitary n) = projMk n (permPhaseUnitary (permOfMonomial u) (diagPhaseNorm u)) := by
  rw [coe_eq_raw_monomial u, projMk_permPhaseUnitary_eq_iff]
  refine ⟨rfl, rawPhaseOfMonomial u (fun _ ↦ false), fun x ↦ ?_⟩
  rw [diagPhaseNorm, mul_inv_cancel_left]

lemma monomial_ext_iff {n : ℕ} (u v : monomialProjSubgroup n) :
    u = v ↔ permOfMonomial u = permOfMonomial v ∧ diagPhaseNorm u = diagPhaseNorm v := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hσ, hφ⟩
    apply Subtype.ext
    rw [coe_eq_projMk_permOfMonomial_diagPhaseNorm u,
      coe_eq_projMk_permOfMonomial_diagPhaseNorm v, hσ, hφ]

/-- Homomorphism `monomialProjSubgroup n →* Equiv.Perm (Fin n → Bool)`. -/
noncomputable def permOfMonomialHom (n : ℕ) :
    monomialProjSubgroup n →* Equiv.Perm (Fin n → Bool) where
  toFun := permOfMonomial
  map_one' := permOfMonomial_eq_of_eq 1 (by
    rw [OneMemClass.coe_one, ← projMk_one, ← permPhaseUnitary_one (ι := Fin n → Bool)])
  map_mul' u v := by
    exact permOfMonomial_eq_of_eq (u * v)
      (φ := fun x ↦ rawPhaseOfMonomial u (permOfMonomial v x) * rawPhaseOfMonomial v x)
      (by
        rw [Subgroup.coe_mul, coe_eq_raw_monomial u, coe_eq_raw_monomial v, ← projMk_mul,
          permPhaseUnitary_mul])

@[simp]
lemma permOfMonomialHom_apply {n : ℕ} (u : monomialProjSubgroup n) :
    permOfMonomialHom n u = permOfMonomial u := by rfl

lemma permOfMonomial_one (n : ℕ) : permOfMonomial (1 : monomialProjSubgroup n) = 1 :=
  (permOfMonomialHom n).map_one

lemma permOfMonomial_mul {n : ℕ} (u v : monomialProjSubgroup n) :
    permOfMonomial (u * v) = permOfMonomial u * permOfMonomial v :=
  (permOfMonomialHom n).map_mul u v

lemma permOfMonomial_inv {n : ℕ} (u : monomialProjSubgroup n) :
    permOfMonomial u⁻¹ = (permOfMonomial u)⁻¹ :=
  (permOfMonomialHom n).map_inv u

lemma diagPhaseNorm_mul {n : ℕ} (u v : monomialProjSubgroup n) (x : Fin n → Bool) :
    diagPhaseNorm (u * v) x =
      (diagPhaseNorm u (permOfMonomial v (fun _ ↦ false)))⁻¹ *
        diagPhaseNorm u (permOfMonomial v x) * diagPhaseNorm v x := by
  have hu : ((u * v : monomialProjSubgroup n) : projUnitary n) =
      projMk n (permPhaseUnitary (permOfMonomial u * permOfMonomial v)
        (fun y ↦ diagPhaseNorm u (permOfMonomial v y) * diagPhaseNorm v y)) := by
    rw [Subgroup.coe_mul, coe_eq_projMk_permOfMonomial_diagPhaseNorm u,
      coe_eq_projMk_permOfMonomial_diagPhaseNorm v, ← projMk_mul, permPhaseUnitary_mul]
  rw [diagPhaseNorm_eq_of_eq (u * v) hu x, diagPhaseNorm_zero, mul_one, mul_assoc]

/-- Standard-basis ket action of a monomial unitary `permPhaseUnitary σ φ`:
$U |x\rangle = \varphi(x) |\sigma(x)\rangle$. -/
theorem toLinearIsometryEquiv_permPhaseUnitary_ket {n : ℕ}
    (σ : Equiv.Perm (Fin n → Bool)) (φ : (Fin n → Bool) → Circle) (x : Fin n → Bool) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (permPhaseUnitary σ φ)
      (QuantumInformation.ket x) =
      (φ x : ℂ) • QuantumInformation.ket (σ x) := by
  ext y
  rw [QuantumInformation.ket_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_single,
    PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.col_apply, coe_permPhaseUnitary,
    permPhaseMat_apply, QuantumInformation.ket_apply]
  by_cases hy : y = σ x <;> simp [hy]

end MonomialGroup

section LocalDihedralProduct

/-- Bitstring permutation flipping coordinates `i` where `k i = true`. -/
def flipMaskEquiv {n : ℕ} (k : Fin n → Bool) : Equiv.Perm (Fin n → Bool) where
  toFun x q := xor (k q) (x q)
  invFun x q := xor (k q) (x q)
  left_inv x := funext fun q ↦ by dsimp only; cases k q <;> cases x q <;> rfl
  right_inv x := funext fun q ↦ by dsimp only; cases k q <;> cases x q <;> rfl

lemma flipMaskEquiv_apply {n : ℕ} (k x : Fin n → Bool) (q : Fin n) :
    flipMaskEquiv k x q = xor (k q) (x q) := by rfl

private lemma flipMaskEquiv_false {n : ℕ} :
    flipMaskEquiv (fun _ : Fin n ↦ false) = 1 := by
  ext x q; simp [flipMaskEquiv_apply]

private lemma bitFlipEquiv_mul_flipMaskEquiv {n : ℕ} (i : Fin n) (k : Fin n → Bool) :
    QuantumInformation.bitFlipEquiv i * flipMaskEquiv k =
      flipMaskEquiv (Function.update k i (!(k i))) := by
  ext x q
  simp only [Equiv.Perm.mul_apply, QuantumInformation.bitFlipEquiv_apply]
  by_cases hqi : q = i
  · subst hqi
    rw [QuantumInformation.bitFlip_same, flipMaskEquiv_apply, flipMaskEquiv_apply,
      Function.update_self]
    cases k q <;> cases x q <;> rfl
  · rw [QuantumInformation.bitFlip_ne _ hqi, flipMaskEquiv_apply, flipMaskEquiv_apply,
      Function.update_of_ne hqi]

private def listFlipMaskEquiv {n : ℕ} (L : List (Fin n)) (k : Fin n → Bool) :
    Equiv.Perm (Fin n → Bool) :=
  flipMaskEquiv fun q ↦ decide (q ∈ L) && k q

private lemma listFlipMaskEquiv_nil {n : ℕ} (k : Fin n → Bool) :
    listFlipMaskEquiv ([] : List (Fin n)) k = 1 := by
  ext x q; simp [listFlipMaskEquiv, flipMaskEquiv_apply]

private lemma listFlipMaskEquiv_cons {n : ℕ} (i : Fin n) {L : List (Fin n)} (hiL : i ∉ L)
    (k : Fin n → Bool) :
    (if k i then QuantumInformation.bitFlipEquiv i else 1) * listFlipMaskEquiv L k =
      listFlipMaskEquiv (i :: L) k := by
  ext x q
  rw [Equiv.Perm.mul_apply, listFlipMaskEquiv, listFlipMaskEquiv]
  by_cases hqi : q = i
  · subst hqi
    have hqL : decide (q ∈ L) = false := decide_eq_false hiL
    cases hki : k q
    · simp only [Bool.false_eq_true, ite_false, Equiv.Perm.one_apply, flipMaskEquiv_apply]
      simp [hki]
    · simp only [ite_true, QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_same,
        flipMaskEquiv_apply]
      simp [hqL, hki]
  · cases hki : k i
    · simp only [Bool.false_eq_true, ite_false, Equiv.Perm.one_apply, flipMaskEquiv_apply]
      simp [hqi]
    · simp only [ite_true, QuantumInformation.bitFlipEquiv_apply,
        QuantumInformation.bitFlip_ne _ hqi, flipMaskEquiv_apply]
      simp [hqi]

private lemma listFlipMaskEquiv_apply_of_not_mem {n : ℕ} {i : Fin n} {L : List (Fin n)}
    (hiL : i ∉ L) (k : Fin n → Bool) (x : Fin n → Bool) :
    listFlipMaskEquiv L k x i = x i := by
  have hmem : decide (i ∈ L) = false := decide_eq_false hiL
  simp [listFlipMaskEquiv, flipMaskEquiv_apply, hmem]

private lemma listFlipMaskEquiv_finRange {n : ℕ} (k : Fin n → Bool) :
    listFlipMaskEquiv (List.finRange n) k = flipMaskEquiv k := by
  ext x q
  simp [listFlipMaskEquiv, flipMaskEquiv_apply, List.mem_finRange]

/-- Explicit single-qubit product operator $\prod_{i=0}^{n-1} X_i^{k_i} T_i(m)^{l_i}$. -/
noncomputable def localDihedralEval (n m : ℕ) (k : Fin n → Bool) (l : Fin n → Fin m) :
    projUnitary n :=
  ((List.finRange n).map fun i ↦
    (if k i then pX n i else 1) * pT n m i ^ (l i : ℕ)).prod

lemma localDihedralEval_def (n m : ℕ) (k : Fin n → Bool) (l : Fin n → Fin m) :
    localDihedralEval n m k l =
      ((List.finRange n).map fun i ↦
        (if k i then pX n i else 1) * pT n m i ^ (l i : ℕ)).prod := by rfl

private lemma localDihedralEval_list_eq {n m : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    (k : Fin n → Bool) (l : Fin n → Fin m) :
    (L.map fun i ↦ (if k i then pX n i else 1) * pT n m i ^ (l i : ℕ)).prod =
      projMk n (permPhaseUnitary (listFlipMaskEquiv L k)
        (fun x ↦ ∏ i ∈ L.toFinset,
          if x i then phaseRootCircle m ^ (l i : ℕ) else 1)) := by
  induction L with
  | nil =>
    simp [listFlipMaskEquiv_nil, permPhaseUnitary_one]
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨hiL, hL'⟩ := hL
    rw [List.map_cons, List.prod_cons, ih hL']
    have hfactor : (if k i then pX n i else 1) * pT n m i ^ (l i : ℕ) =
        projMk n (permPhaseUnitary (if k i then QuantumInformation.bitFlipEquiv i else 1)
          (fun x ↦ if x i then phaseRootCircle m ^ (l i : ℕ) else 1)) := by
      rw [pT_def, gateTU_def, ← projMk_pow, permPhaseUnitary_pow_diag]
      have hpow : (fun x : Fin n → Bool ↦
          (if x i then phaseRootCircle m else 1) ^ (l i : ℕ)) =
          (fun x ↦ if x i then phaseRootCircle m ^ (l i : ℕ) else 1) := by
        ext x; by_cases hx : x i <;> simp [hx]
      rw [hpow]
      cases hki : k i
      · simp
      · simp [pX_def, gateXU_def, ← projMk_mul, permPhaseUnitary_mul]
    rw [hfactor, ← projMk_mul, permPhaseUnitary_mul, listFlipMaskEquiv_cons i hiL k]
    congr 2
    ext x
    rw [listFlipMaskEquiv_apply_of_not_mem hiL k x, List.toFinset_cons,
      Finset.prod_insert (List.mem_toFinset.not.mpr hiL)]

/-- Explicit monomial representation of `localDihedralEval n m k l`. -/
theorem localDihedralEval_eq_permPhaseUnitary (n m : ℕ) (k : Fin n → Bool)
    (l : Fin n → Fin m) :
    localDihedralEval n m k l =
      projMk n (permPhaseUnitary (flipMaskEquiv k)
        (fun x ↦ ∏ i : Fin n, if x i then phaseRootCircle m ^ (l i : ℕ) else 1)) := by
  rw [localDihedralEval, localDihedralEval_list_eq (List.finRange n) (List.nodup_finRange n) k l,
    listFlipMaskEquiv_finRange]
  have hs : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp
  rw [hs]

lemma localDihedralEval_mem_localDihedralGroup (n m : ℕ) (k : Fin n → Bool)
    (l : Fin n → Fin m) :
    localDihedralEval n m k l ∈ localDihedralGroup n m := by
  rw [localDihedralEval]
  refine Subgroup.list_prod_mem _ ?_
  intro u hu
  rw [List.mem_map] at hu
  obtain ⟨i, _, rfl⟩ := hu
  refine mul_mem ?_ (pow_mem (pT_mem_localDihedral n m i) _)
  cases k i
  · simp [one_mem (localDihedralGroup n m)]
  · simp [pX_mem_localDihedral n m i]

lemma localDihedralEval_injective {n m : ℕ} (hm : 0 < m) :
    Function.Injective (fun p : (Fin n → Bool) × (Fin n → Fin m) ↦
      localDihedralEval n m p.1 p.2) := by
  rintro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ heq
  dsimp only at heq
  rw [localDihedralEval_eq_permPhaseUnitary, localDihedralEval_eq_permPhaseUnitary,
    projMk_permPhaseUnitary_eq_iff] at heq
  obtain ⟨hσ, c, hc⟩ := heq
  have hk : k₁ = k₂ := by
    ext i
    have h0 := congrArg (fun σ : Equiv.Perm (Fin n → Bool) ↦ σ (fun _ ↦ false) i) hσ
    simpa [flipMaskEquiv_apply] using h0
  subst hk
  have hc1 : c = 1 := by
    have h0 := hc (fun _ ↦ false)
    simp only [Bool.false_eq_true, ite_false, Finset.prod_const_one, mul_one] at h0
    exact h0.symm
  subst hc1
  congr 1
  ext i
  have hi := hc (fun q ↦ decide (q = i))
  have hL : (∏ q : Fin n, if decide (q = i) = true then phaseRootCircle m ^ (l₁ q : ℕ) else 1) =
      phaseRootCircle m ^ (l₁ i : ℕ) := by
    simp
  have hR : (∏ q : Fin n, if decide (q = i) = true then phaseRootCircle m ^ (l₂ q : ℕ) else 1) =
      phaseRootCircle m ^ (l₂ i : ℕ) := by
    simp
  rw [hL, hR, one_mul] at hi
  have hpow : phaseRootCircle m ^ (l₁ i : ℕ) = phaseRootCircle m ^ (l₂ i : ℕ) := hi
  have hmod : (l₁ i : ℕ) ≡ (l₂ i : ℕ) [MOD m] := by
    rw [pow_eq_pow_iff_modEq, orderOf_phaseRootCircle hm] at hpow
    exact hpow
  have hlt1 : (l₁ i : ℕ) < m := (l₁ i).isLt
  have hlt2 : (l₂ i : ℕ) < m := (l₂ i).isLt
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  exact hmod

private lemma pX_mul_localDihedralEval (n m : ℕ) (i : Fin n)
    (k : Fin n → Bool) (l : Fin n → Fin m) :
    pX n i * localDihedralEval n m k l =
      localDihedralEval n m (Function.update k i (!(k i))) l := by
  rw [localDihedralEval_eq_permPhaseUnitary, localDihedralEval_eq_permPhaseUnitary,
    pX_def, gateXU_def, ← projMk_mul, permPhaseUnitary_mul, bitFlipEquiv_mul_flipMaskEquiv]
  congr 2
  ext x
  simp

private lemma phaseRootCircle_pow_mod {m : ℕ} (hm : 0 < m) (k : ℕ) :
    phaseRootCircle m ^ (k % m) = phaseRootCircle m ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, phaseRootCircle_pow_self hm, one_pow, one_mul]

private lemma pT_mul_localDihedralEval {n m : ℕ} (hm : 0 < m) (i : Fin n)
    (k : Fin n → Bool) (l : Fin n → Fin m) :
    ∃ l' : Fin n → Fin m, pT n m i * localDihedralEval n m k l = localDihedralEval n m k l' := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  cases hki : k i
  · let l' : Fin n → Fin m := Function.update l i ⟨((l i : ℕ) + 1) % m, Nat.mod_lt _ hm⟩
    refine ⟨l', ?_⟩
    rw [localDihedralEval_eq_permPhaseUnitary, localDihedralEval_eq_permPhaseUnitary,
      pT_def, gateTU_def, ← projMk_mul, permPhaseUnitary_mul, one_mul,
      projMk_permPhaseUnitary_eq_iff]
    refine ⟨rfl, 1, fun x ↦ ?_⟩
    have hL : (if flipMaskEquiv k x i then phaseRootCircle m else 1) *
        ∏ j : Fin n, (if x j then phaseRootCircle m ^ (l j : ℕ) else 1) =
        ((if flipMaskEquiv k x i then phaseRootCircle m else 1) *
          (if x i then phaseRootCircle m ^ (l i : ℕ) else 1)) *
          ∏ j ∈ Finset.univ.erase i, (if x j then phaseRootCircle m ^ (l j : ℕ) else 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_assoc]
    have hR : (1 : Circle) *
        ∏ j : Fin n, (if x j then phaseRootCircle m ^ (l' j : ℕ) else 1) =
        (if x i then phaseRootCircle m ^ (l' i : ℕ) else 1) *
          ∏ j ∈ Finset.univ.erase i, (if x j then phaseRootCircle m ^ (l' j : ℕ) else 1) := by
      rw [one_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i,
        (if x j then phaseRootCircle m ^ (l j : ℕ) else 1) =
        ∏ j ∈ Finset.univ.erase i,
          (if x j then phaseRootCircle m ^ (l' j : ℕ) else 1) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [l', Function.update_of_ne hji]
    rw [hL, hR, hrest]
    congr 1
    have hcoord : flipMaskEquiv k x i = x i := by simp [flipMaskEquiv_apply, hki]
    rw [hcoord]
    by_cases hxi : x i
    · have hli : (l' i : ℕ) = ((l i : ℕ) + 1) % m :=
        congrArg Fin.val (Function.update_self i _ l)
      have hmod : phaseRootCircle m ^ (((l i : ℕ) + 1) % m) =
          phaseRootCircle m * phaseRootCircle m ^ (l i : ℕ) := by
        rw [phaseRootCircle_pow_mod hm, pow_succ']
      rw [hxi]
      simp only [ite_true, hli, hmod]
    · simp [hxi]
  · let l' : Fin n → Fin m := Function.update l i ⟨((l i : ℕ) + m - 1) % m, Nat.mod_lt _ hm⟩
    refine ⟨l', ?_⟩
    rw [localDihedralEval_eq_permPhaseUnitary, localDihedralEval_eq_permPhaseUnitary,
      pT_def, gateTU_def, ← projMk_mul, permPhaseUnitary_mul, one_mul,
      projMk_permPhaseUnitary_eq_iff]
    refine ⟨rfl, phaseRootCircle m, fun x ↦ ?_⟩
    have hL : (if flipMaskEquiv k x i then phaseRootCircle m else 1) *
        ∏ j : Fin n, (if x j then phaseRootCircle m ^ (l j : ℕ) else 1) =
        ((if flipMaskEquiv k x i then phaseRootCircle m else 1) *
          (if x i then phaseRootCircle m ^ (l i : ℕ) else 1)) *
          ∏ j ∈ Finset.univ.erase i, (if x j then phaseRootCircle m ^ (l j : ℕ) else 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_assoc]
    have hR : phaseRootCircle m *
        ∏ j : Fin n, (if x j then phaseRootCircle m ^ (l' j : ℕ) else 1) =
        (phaseRootCircle m * (if x i then phaseRootCircle m ^ (l' i : ℕ) else 1)) *
          ∏ j ∈ Finset.univ.erase i, (if x j then phaseRootCircle m ^ (l' j : ℕ) else 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_assoc]
    have hrest : ∏ j ∈ Finset.univ.erase i,
        (if x j then phaseRootCircle m ^ (l j : ℕ) else 1) =
        ∏ j ∈ Finset.univ.erase i,
          (if x j then phaseRootCircle m ^ (l' j : ℕ) else 1) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [l', Function.update_of_ne hji]
    rw [hL, hR, hrest]
    congr 1
    have hcoord : flipMaskEquiv k x i = !(x i) := by simp [flipMaskEquiv_apply, hki]
    rw [hcoord]
    by_cases hxi : x i
    · have hli : (l' i : ℕ) = ((l i : ℕ) + m - 1) % m :=
        congrArg Fin.val (Function.update_self i _ l)
      have hexp : (l i : ℕ) + m - 1 + 1 = (l i : ℕ) + m := by omega
      have hmod : phaseRootCircle m * phaseRootCircle m ^ (((l i : ℕ) + m - 1) % m) =
          phaseRootCircle m ^ (l i : ℕ) := by
        rw [phaseRootCircle_pow_mod hm, ← pow_succ', hexp, pow_add,
          phaseRootCircle_pow_self hm, mul_one]
      rw [hxi]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, one_mul, ite_true, hli]
      exact hmod.symm
    · simp [hxi]

private lemma localDihedralEval_one (n m : ℕ) (hm : 0 < m) :
    localDihedralEval n m (fun _ ↦ false) (fun _ ↦ ⟨0, hm⟩) = 1 := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hphi : (fun x : Fin n → Bool ↦
      ∏ i : Fin n, if x i = true then phaseRootCircle m ^ (⟨0, hm⟩ : Fin m).val else 1) =
      fun _ ↦ 1 := by
    ext x
    simp
  rw [localDihedralEval_eq_permPhaseUnitary, flipMaskEquiv_false, hphi, permPhaseUnitary_one,
    projMk_one]

/-- Every element of `localDihedralGroup n m` equals a unique `localDihedralEval n m k l` when
`0 < m`. -/
theorem exists_localDihedralEval_of_mem {n m : ℕ} (hm : 0 < m)
    {u : projUnitary n} (hu : u ∈ localDihedralGroup n m) :
    ∃ (k : Fin n → Bool) (l : Fin n → Fin m), u = localDihedralEval n m k l := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let S : Subgroup (projUnitary n) := {
    carrier := {u | ∃ (k : Fin n → Bool) (l : Fin n → Fin m), u = localDihedralEval n m k l}
    one_mem' := ⟨fun _ ↦ false, fun _ ↦ ⟨0, hm⟩, (localDihedralEval_one n m hm).symm⟩
    mul_mem' := by
      rintro a b ⟨ka, la, rfl⟩ ⟨kb, lb, rfl⟩
      rw [localDihedralEval_eq_permPhaseUnitary, localDihedralEval_eq_permPhaseUnitary,
        ← projMk_mul, permPhaseUnitary_mul]
      let k : Fin n → Bool := fun q ↦ xor (ka q) (kb q)
      let l : Fin n → Fin m := fun q ↦
        if kb q then ⟨((la q : ℕ) * (m - 1) + (lb q : ℕ)) % m, Nat.mod_lt _ hm⟩
        else ⟨((la q : ℕ) + (lb q : ℕ)) % m, Nat.mod_lt _ hm⟩
      refine ⟨k, l, ?_⟩
      rw [localDihedralEval_eq_permPhaseUnitary, projMk_permPhaseUnitary_eq_iff]
      have hperm : flipMaskEquiv ka * flipMaskEquiv kb = flipMaskEquiv k := by
        ext x q
        simp [flipMaskEquiv_apply, k]
      refine ⟨hperm, ∏ q : Fin n, (if kb q then phaseRootCircle m ^ (la q : ℕ) else 1),
        fun x ↦ ?_⟩
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      have hpow_neg : phaseRootCircle m ^ (la q : ℕ) * phaseRootCircle m ^ ((la q : ℕ) * (m - 1)) =
          1 := by
        have hexp : (la q : ℕ) + (la q : ℕ) * (m - 1) = (la q : ℕ) * m := by
          cases m with
          | zero => omega
          | succ k => simp [Nat.mul_succ, add_comm]
        rw [← pow_add, hexp, mul_comm, pow_mul, phaseRootCircle_pow_self hm, one_pow]
      cases hkb : kb q <;> cases hxq : x q
      · simp [flipMaskEquiv_apply, hkb, hxq]
      · have hmod : phaseRootCircle m ^ (((la q : ℕ) + (lb q : ℕ)) % m) =
            phaseRootCircle m ^ (la q : ℕ) * phaseRootCircle m ^ (lb q : ℕ) := by
          rw [phaseRootCircle_pow_mod hm, pow_add]
        simp [flipMaskEquiv_apply, l, hkb, hxq, hmod]
      · simp [flipMaskEquiv_apply, hkb, hxq]
      · have hmod : phaseRootCircle m ^ (((la q : ℕ) * (m - 1) + (lb q : ℕ)) % m) =
            phaseRootCircle m ^ ((la q : ℕ) * (m - 1)) * phaseRootCircle m ^ (lb q : ℕ) := by
          rw [phaseRootCircle_pow_mod hm, pow_add]
        simp only [flipMaskEquiv_apply, hkb, hxq, Bool.bne_true, Bool.not_true, Bool.false_eq_true,
          ite_false, ite_true, one_mul, l, hmod]
        rw [← mul_assoc, hpow_neg, one_mul]
    inv_mem' := by
      rintro a ⟨k, l, rfl⟩
      rw [localDihedralEval_eq_permPhaseUnitary, ← projMk_inv, permPhaseUnitary_inv]
      let l' : Fin n → Fin m := fun q ↦
        if k q then l q else ⟨((l q : ℕ) * (m - 1)) % m, Nat.mod_lt _ hm⟩
      refine ⟨k, l', ?_⟩
      rw [localDihedralEval_eq_permPhaseUnitary, projMk_permPhaseUnitary_eq_iff]
      have hperm : (flipMaskEquiv k)⁻¹ = flipMaskEquiv k := rfl
      refine ⟨hperm, (∏ q : Fin n, if k q then phaseRootCircle m ^ (l q : ℕ) else 1)⁻¹,
        fun x ↦ ?_⟩
      rw [← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      have hinv_pow : (phaseRootCircle m ^ (l q : ℕ))⁻¹ =
          phaseRootCircle m ^ (((l q : ℕ) * (m - 1)) % m) := by
        rw [phaseRootCircle_pow_mod hm]
        refine inv_eq_of_mul_eq_one_right ?_
        have hexp : (l q : ℕ) + (l q : ℕ) * (m - 1) = (l q : ℕ) * m := by
          cases m with
          | zero => omega
          | succ k => simp [Nat.mul_succ, add_comm]
        rw [← pow_add, hexp, mul_comm, pow_mul, phaseRootCircle_pow_self hm, one_pow]
      have hpermq : (flipMaskEquiv k)⁻¹ x q = xor (k q) (x q) := by
        rw [hperm, flipMaskEquiv_apply]
      cases hkq : k q <;> cases hxq : x q
      · simp [hpermq, hkq, hxq]
      · simp [hpermq, l', hkq, hxq, hinv_pow]
      · simp [hpermq, hkq, hxq]
      · simp [hpermq, l', hkq, hxq] }
  have hle : localDihedralGroup n m ≤ S := by
    rw [localDihedralGroup_def, Subgroup.closure_le]
    rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [← mul_one (pX n i), ← localDihedralEval_one n m hm, pX_mul_localDihedralEval]
      exact ⟨_, _, rfl⟩
    · obtain ⟨l', hl'⟩ := pT_mul_localDihedralEval hm i (fun _ ↦ false) (fun _ ↦ ⟨0, hm⟩)
      rw [← mul_one (pT n m i), ← localDihedralEval_one n m hm, hl']
      exact ⟨_, _, rfl⟩
  exact hle hu

/-- Explicit canonical bijection `(Fin n → Bool) × (Fin n → Fin m) ≃ localDihedralGroup n m`. -/
noncomputable def localDihedralEquiv (n m : ℕ) (hm : 0 < m) :
    (Fin n → Bool) × (Fin n → Fin m) ≃ localDihedralGroup n m :=
  Equiv.ofBijective
    (fun p ↦ ⟨localDihedralEval n m p.1 p.2, localDihedralEval_mem_localDihedralGroup n m p.1 p.2⟩)
    ⟨fun _ _ h ↦ localDihedralEval_injective hm (congrArg Subtype.val h),
     fun ⟨u, hu⟩ ↦ by
       obtain ⟨k, l, rfl⟩ := exists_localDihedralEval_of_mem hm hu
       exact ⟨(k, l), rfl⟩⟩

@[simp]
lemma localDihedralEquiv_apply (n m : ℕ) (hm : 0 < m) (p : (Fin n → Bool) × (Fin n → Fin m)) :
    (localDihedralEquiv n m hm p : projUnitary n) = localDihedralEval n m p.1 p.2 := by rfl

/-- Order of the $n$-qubit local Dihedral group: `|(localDihedralGroup n m)| = (2 * m) ^ n`. -/
theorem card_localDihedralGroup {n m : ℕ} (hm : 0 < m) :
    Nat.card (localDihedralGroup n m) = (2 * m) ^ n := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [← Nat.card_congr (localDihedralEquiv n m hm), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← mul_pow]

end LocalDihedralProduct

section PhaseCrossRatio

/-- Cross-ratio phase invariant on qubits `i, j`:
`φ(00) * φ(11) * φ(10)⁻¹ * φ(01)⁻¹`. -/
noncomputable def diagCrossRatioAt {n : ℕ} (i j : Fin n) (φ : (Fin n → Bool) → Circle) : Circle :=
  φ (fun _ ↦ false) * φ (fun q ↦ decide (q = i ∨ q = j)) *
    (φ (fun q ↦ decide (q = i)))⁻¹ * (φ (fun q ↦ decide (q = j)))⁻¹

lemma diagCrossRatioAt_const_mul {n : ℕ} (i j : Fin n) (c : Circle)
    (φ : (Fin n → Bool) → Circle) :
    diagCrossRatioAt i j (fun x ↦ c * φ x) = diagCrossRatioAt i j φ := by
  rw [diagCrossRatioAt, diagCrossRatioAt, mul_inv, mul_inv]
  calc (c * φ fun _ ↦ false) * (c * φ fun q ↦ decide (q = i ∨ q = j)) *
        (c⁻¹ * (φ fun q ↦ decide (q = i))⁻¹) * (c⁻¹ * (φ fun q ↦ decide (q = j))⁻¹)
      = (c * c⁻¹) * (c * c⁻¹) * ((φ fun _ ↦ false) * (φ fun q ↦ decide (q = i ∨ q = j)) *
          (φ fun q ↦ decide (q = i))⁻¹ * (φ fun q ↦ decide (q = j))⁻¹) := by ac_rfl
    _ = _ := by simp

private lemma diagCrossRatioAt_separable {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (f : Fin n → Bool → Circle) :
    diagCrossRatioAt i j (fun x ↦ ∏ q : Fin n, f q (x q)) = 1 := by
  rw [diagCrossRatioAt]
  have hi_ne : i ∈ Finset.univ := Finset.mem_univ i
  have hj_ne : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hprod (x : Fin n → Bool) :
      (∏ q : Fin n, f q (x q)) =
        f i (x i) * (f j (x j) * ∏ q ∈ (Finset.univ.erase i).erase j, f q (x q)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun q ↦ f q (x q)) hi_ne,
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun q ↦ f q (x q)) hj_ne]
  have hrest_const (x : Fin n → Bool)
      (hx : ∀ q ∈ (Finset.univ.erase i).erase j, x q = false) :
      ∏ q ∈ (Finset.univ.erase i).erase j, f q (x q) =
        ∏ q ∈ (Finset.univ.erase i).erase j, f q false := by
    refine Finset.prod_congr rfl fun q hq ↦ by rw [hx q hq]
  have h00 := hprod (fun _ ↦ false)
  have h11 := hprod (fun q ↦ decide (q = i ∨ q = j))
  have h10 := hprod (fun q ↦ decide (q = i))
  have h01 := hprod (fun q ↦ decide (q = j))
  have hr11 : ∏ q ∈ (Finset.univ.erase i).erase j,
      f q (decide (q = i ∨ q = j)) = ∏ q ∈ (Finset.univ.erase i).erase j, f q false :=
    hrest_const _ fun q hq ↦ by
      have hqj : q ≠ j := Finset.ne_of_mem_erase hq
      have hqi : q ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
      simp [hqi, hqj]
  have hr10 : ∏ q ∈ (Finset.univ.erase i).erase j,
      f q (decide (q = i)) = ∏ q ∈ (Finset.univ.erase i).erase j, f q false :=
    hrest_const _ fun q hq ↦ by
      have hqi : q ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
      simp [hqi]
  have hr01 : ∏ q ∈ (Finset.univ.erase i).erase j,
      f q (decide (q = j)) = ∏ q ∈ (Finset.univ.erase i).erase j, f q false :=
    hrest_const _ fun q hq ↦ by
      have hqj : q ≠ j := Finset.ne_of_mem_erase hq
      simp [hqj]
  simp only [decide_true, or_true, true_or, hij, hij.symm, decide_false] at h00 h11 h10 h01
  rw [h00, h11, h10, h01, hr11, hr10, hr01]
  let R : Circle := ∏ q ∈ (Finset.univ.erase i).erase j, f q false
  simp only [mul_inv]
  calc (f i false * (f j false * R)) * (f i true * (f j true * R)) *
        ((f i true)⁻¹ * ((f j false)⁻¹ * R⁻¹)) *
        ((f i false)⁻¹ * ((f j true)⁻¹ * R⁻¹))
      = (f i false * (f i false)⁻¹) * (f i true * (f i true)⁻¹) *
          (f j false * (f j false)⁻¹) * (f j true * (f j true)⁻¹) * (R * R⁻¹) *
          (R * R⁻¹) := by ac_rfl
    _ = 1 := by simp

lemma localDihedral_mem_monomial {n m : ℕ} {u : projUnitary n}
    (hu : u ∈ localDihedralGroup n m) : u ∈ monomialProjSubgroup n := by
  have hle : localDihedralGroup n m ≤ monomialProjSubgroup n := by
    rw [localDihedralGroup_def, Subgroup.closure_le]
    rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨QuantumInformation.bitFlipEquiv i, fun _ ↦ 1, by rw [pX_def, gateXU_def]⟩
    · exact ⟨1, fun x ↦ if x i then phaseRootCircle m else 1, by rw [pT_def, gateTU_def]⟩
  exact hle hu

lemma diagCrossRatioAt_localDihedral {n m : ℕ} (hm : 0 < m) {i j : Fin n} (hij : i ≠ j)
    {u : projUnitary n} (hu : u ∈ localDihedralGroup n m) :
    diagCrossRatioAt i j
      (diagPhaseNorm ⟨u, localDihedral_mem_monomial hu⟩) = 1 := by
  obtain ⟨k, l, rfl⟩ := exists_localDihedralEval_of_mem hm hu
  have hrep : ((⟨localDihedralEval n m k l,
      localDihedral_mem_monomial (localDihedralEval_mem_localDihedralGroup n m k l)⟩ :
      monomialProjSubgroup n) : projUnitary n) =
      projMk n (permPhaseUnitary (flipMaskEquiv k)
        (fun x ↦ ∏ q : Fin n, if x q then phaseRootCircle m ^ (l q : ℕ) else 1)) :=
    localDihedralEval_eq_permPhaseUnitary n m k l
  have hnorm : diagPhaseNorm ⟨localDihedralEval n m k l,
      localDihedral_mem_monomial (localDihedralEval_mem_localDihedralGroup n m k l)⟩ =
      fun x ↦ ∏ q : Fin n, if x q then phaseRootCircle m ^ (l q : ℕ) else 1 := by
    ext x
    rw [diagPhaseNorm_eq_of_eq _ hrep x]
    simp
  rw [hnorm]
  exact diagCrossRatioAt_separable hij (fun q b ↦ if b then phaseRootCircle m ^ (l q : ℕ) else 1)

lemma pCS_zpow_mem_monomial {n m : ℕ} {i j : Fin n} (hij : i ≠ j) (e : ℤ) :
    pCS n m hij ^ e ∈ monomialProjSubgroup n := by
  refine ⟨1, fun x ↦ if x i && x j then (phaseRootCircle m ^ 2) ^ e else 1, ?_⟩
  rw [pCS_def, ← projMk_zpow, gateCSU_pow_eq_permPhaseUnitary]

lemma diagCrossRatioAt_pCS_zpow {n m : ℕ} {i j : Fin n} (hij : i ≠ j) (e : ℤ) :
    diagCrossRatioAt i j
      (diagPhaseNorm ⟨pCS n m hij ^ e, pCS_zpow_mem_monomial hij e⟩) =
      (phaseRootCircle m ^ 2) ^ e := by
  have hrep : ((⟨pCS n m hij ^ e, pCS_zpow_mem_monomial hij e⟩ :
      monomialProjSubgroup n) : projUnitary n) =
      projMk n (permPhaseUnitary 1
        (fun x ↦ if x i && x j then (phaseRootCircle m ^ 2) ^ e else 1)) := by
    change pCS n m hij ^ e = _
    rw [pCS_def, ← projMk_zpow, gateCSU_pow_eq_permPhaseUnitary]
  have hnorm : diagPhaseNorm ⟨pCS n m hij ^ e, pCS_zpow_mem_monomial hij e⟩ =
      fun x ↦ if x i && x j then (phaseRootCircle m ^ 2) ^ e else 1 := by
    ext x
    rw [diagPhaseNorm_eq_of_eq _ hrep x]
    simp
  rw [hnorm, diagCrossRatioAt]
  simp [hij, hij.symm]

/-- Exact characterization of when `pCS n m hij ^ e` lies in `localDihedralGroup n m`. -/
theorem pCS_zpow_mem_localDihedral_iff {n m : ℕ} (hm : 0 < m) {i j : Fin n} (hij : i ≠ j)
    (e : ℤ) :
    pCS n m hij ^ e ∈ localDihedralGroup n m ↔ ((m / Nat.gcd m 2 : ℕ) : ℤ) ∣ e := by
  constructor
  · intro hmem
    have hcr := diagCrossRatioAt_localDihedral hm hij hmem
    rw [diagCrossRatioAt_pCS_zpow hij e] at hcr
    have hnat : (phaseRootCircle m ^ 2) ^ e.natAbs = 1 := by
      rcases Int.natAbs_eq e with h | h
      · have h1 : ((e.natAbs : ℕ) : ℤ) = e := h.symm
        rw [← h1, zpow_natCast] at hcr
        exact hcr
      · have hcr' := congrArg Inv.inv hcr
        rw [inv_one, ← zpow_neg] at hcr'
        have hneg : ((e.natAbs : ℕ) : ℤ) = -e := by omega
        rw [← hneg, zpow_natCast] at hcr'
        exact hcr'
    exact Int.natCast_dvd.mpr ((phaseRootCircle_sq_pow_eq_one_iff hm).mp hnat)
  · rintro ⟨k, rfl⟩
    have hq : pCS n m hij ^ ((m / Nat.gcd m 2 : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast]
      exact (pCS_pow_eq_one_iff hm hij _).mpr dvd_rfl
    rw [zpow_mul, hq, one_zpow]
    exact one_mem _

/-- Exact characterization of when `pCX * pT_j^e * pCX` lies in `localDihedralGroup n m`. -/
theorem pCX_pT_zpow_pCX_mem_localDihedral_iff {n m : ℕ} (hm : 0 < m) {i j : Fin n}
    (hij : i ≠ j) (e : ℤ) :
    pCX n hij * pT n m j ^ e * pCX n hij ∈ localDihedralGroup n m ↔
      ((m / Nat.gcd m 2 : ℕ) : ℤ) ∣ e := by
  rw [pCX_pT_zpow_pCX n m hij e]
  have hTij : pT n m i ^ e * pT n m j ^ e ∈ localDihedralGroup n m :=
    mul_mem (zpow_mem (pT_mem_localDihedral n m i) e) (zpow_mem (pT_mem_localDihedral n m j) e)
  rw [mul_assoc, mul_mem_cancel_right hTij, pCS_zpow_mem_localDihedral_iff hm hij (-e), dvd_neg]

end PhaseCrossRatio

section AffineLinearAction

/-- Convert `Bool` to `ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Convert `ZMod 2` to `Bool`. -/
def zmod2ToBool (a : ZMod 2) : Bool :=
  decide (a = 1)

@[simp]
lemma boolToZMod2_false : boolToZMod2 false = 0 := by rfl

@[simp]
lemma boolToZMod2_true : boolToZMod2 true = 1 := by rfl

@[simp]
lemma zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

@[simp]
lemma boolToZMod2_zmod2ToBool (a : ZMod 2) : boolToZMod2 (zmod2ToBool a) = a := by
  fin_cases a <;> rfl

lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- Convert a bitstring `Fin n → Bool` to a vector `Fin n → ZMod 2`. -/
def vecToZMod2 {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i ↦ boolToZMod2 (x i)

/-- Convert a vector `Fin n → ZMod 2` to a bitstring `Fin n → Bool`. -/
def zmod2ToVec {n : ℕ} (v : Fin n → ZMod 2) : Fin n → Bool :=
  fun i ↦ zmod2ToBool (v i)

@[simp]
lemma zmod2ToVec_vecToZMod2 {n : ℕ} (x : Fin n → Bool) : zmod2ToVec (vecToZMod2 x) = x :=
  funext fun i ↦ zmod2ToBool_boolToZMod2 (x i)

@[simp]
lemma vecToZMod2_zmod2ToVec {n : ℕ} (v : Fin n → ZMod 2) : vecToZMod2 (zmod2ToVec v) = v :=
  funext fun i ↦ boolToZMod2_zmod2ToBool (v i)

/-- Affine reversible permutation `x ↦ A x + b` on `Fin n → Bool`. -/
def affinePerm (n : ℕ) (A : GL (Fin n) (ZMod 2)) (b : Fin n → ZMod 2) :
    Equiv.Perm (Fin n → Bool) where
  toFun x := zmod2ToVec ((A : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ vecToZMod2 x + b)
  invFun y := zmod2ToVec (((A⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ
    (vecToZMod2 y - b))
  left_inv x := by
    dsimp only
    rw [vecToZMod2_zmod2ToVec, add_sub_cancel_right, Matrix.mulVec_mulVec,
      ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one,
      Matrix.one_mulVec, zmod2ToVec_vecToZMod2]
  right_inv y := by
    dsimp only
    rw [vecToZMod2_zmod2ToVec, Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, sub_add_cancel,
      zmod2ToVec_vecToZMod2]

lemma affinePerm_apply {n : ℕ} (A : GL (Fin n) (ZMod 2)) (b : Fin n → ZMod 2)
    (x : Fin n → Bool) :
    affinePerm n A b x = zmod2ToVec ((A : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ vecToZMod2 x + b) :=
  by rfl

lemma affinePerm_mul {n : ℕ} (A₁ A₂ : GL (Fin n) (ZMod 2)) (b₁ b₂ : Fin n → ZMod 2) :
    affinePerm n A₁ b₁ * affinePerm n A₂ b₂ =
      affinePerm n (A₁ * A₂) ((A₁ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ b₂ + b₁) := by
  ext x q
  simp only [Equiv.Perm.mul_apply, affinePerm_apply, vecToZMod2_zmod2ToVec,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.GeneralLinearGroup.coe_mul, add_assoc]

lemma affinePerm_one (n : ℕ) : affinePerm n 1 0 = 1 := by
  ext x q
  simp [affinePerm_apply]

lemma affinePerm_inv {n : ℕ} (A : GL (Fin n) (ZMod 2)) (b : Fin n → ZMod 2) :
    (affinePerm n A b)⁻¹ = affinePerm n A⁻¹
      (((A⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ (-b)) := by
  rw [inv_eq_iff_mul_eq_one, affinePerm_mul, mul_inv_cancel, Matrix.mulVec_mulVec,
    ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one,
    Matrix.one_mulVec, neg_add_cancel, affinePerm_one]

/-- Matrix of the $CX_{i,j}$ transvection `I + E_{j,i}` over `ZMod 2`. -/
def cnotTransvectionMat {n : ℕ} {i j : Fin n} (_hij : i ≠ j) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun r c ↦ if r = c then 1 else if r = j ∧ c = i then 1 else 0

lemma cnotTransvectionMat_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r c : Fin n) :
    cnotTransvectionMat hij r c = if r = c then 1 else if r = j ∧ c = i then 1 else 0 := by rfl

private lemma cnotTransvectionMat_mul_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cnotTransvectionMat hij * cnotTransvectionMat hij = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (k : Fin n) :
      cnotTransvectionMat hij r k * cnotTransvectionMat hij k c =
        (if k = r then cnotTransvectionMat hij r c else 0) +
          (if r = j ∧ k = i then cnotTransvectionMat hij i c else 0) := by
    simp only [cnotTransvectionMat, Matrix.of_apply]
    by_cases hrk : r = k
    · subst hrk
      have hne : ¬(r = j ∧ r = i) := fun ⟨h1, h2⟩ ↦ hij (h2.symm.trans h1)
      simp [hne]
    · have hkr : k ≠ r := fun h ↦ hrk h.symm
      by_cases hri : r = j ∧ k = i
      · rcases hri with ⟨rfl, rfl⟩
        simp [hkr, hij.symm]
      · simp [hrk, hkr, hri]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hrc : r = c
  · subst hrc
    by_cases hrj : r = j
    · subst hrj
      simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [cnotTransvectionMat, hij, hij.symm]
    · simp [cnotTransvectionMat, hrj]
  · by_cases hrj : r = j
    · subst hrj
      simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hci : c = i
      · subst hci
        simp only [cnotTransvectionMat, Matrix.of_apply, hrc, hij, ite_false, and_self, ite_true]
        decide
      · have hic : i ≠ c := fun h ↦ hci h.symm
        simp [cnotTransvectionMat, hrc, hci, hic]
    · simp [cnotTransvectionMat, hrc, hrj]

/-- Transvection element `I + E_{j,i} ∈ GL (Fin n) (ZMod 2)` induced by $CX_{i,j}$. -/
def cnotTransvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) : GL (Fin n) (ZMod 2) :=
  ⟨cnotTransvectionMat hij, cnotTransvectionMat hij,
    cnotTransvectionMat_mul_self hij, cnotTransvectionMat_mul_self hij⟩

lemma coe_cnotTransvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (cnotTransvection hij : Matrix (Fin n) (Fin n) (ZMod 2)) = cnotTransvectionMat hij := by rfl

lemma cnotTransvection_mul_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cnotTransvection hij * cnotTransvection hij = 1 :=
  Units.ext (cnotTransvectionMat_mul_self hij)

lemma cnotPerm_eq_affinePerm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cnotPerm hij = affinePerm n (cnotTransvection hij) 0 := by
  ext x q
  rw [affinePerm_apply, add_zero, coe_cnotTransvection]
  have hmul : (cnotTransvectionMat hij *ᵥ vecToZMod2 x) q =
      boolToZMod2 (x q) + if q = j then boolToZMod2 (x i) else 0 := by
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
    have hterm (k : Fin n) :
        cnotTransvectionMat hij q k * vecToZMod2 x k =
          (if k = q then boolToZMod2 (x q) else 0) +
            (if q = j then if k = i then boolToZMod2 (x i) else 0 else 0) := by
      simp only [cnotTransvectionMat, Matrix.of_apply, vecToZMod2]
      by_cases hqk : q = k
      · subst hqk
        by_cases hqj : q = j
        · subst hqj; simp [hij.symm]
        · simp [hqj]
      · have hkq : k ≠ q := fun h ↦ hqk h.symm
        by_cases hqj : q = j
        · subst hqj
          by_cases hki : k = i
          · subst hki; simp [hqk, hkq]
          · simp [hqk, hkq, hki]
        · simp [hqk, hkq, hqj]
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    by_cases hqj : q = j
    · subst hqj; simp [Finset.sum_ite_eq']
    · simp [hqj]
  rw [zmod2ToVec, hmul, cnotPerm_apply]
  by_cases hqj : q = j
  · subst hqj
    cases hxi : x i <;> cases hxj : x q <;>
      simp [QuantumInformation.bitFlip_same, hxj, zmod2ToBool]
  · cases hxi : x i <;> simp [QuantumInformation.bitFlip_ne _ hqj, hqj]

lemma bitFlipEquiv_eq_affinePerm {n : ℕ} (i : Fin n) :
    QuantumInformation.bitFlipEquiv i = affinePerm n 1 (Pi.single i 1) := by
  ext x q
  rw [QuantumInformation.bitFlipEquiv_apply, affinePerm_apply,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
  by_cases hqi : q = i
  · subst hqi
    cases hxq : x q <;> simp [QuantumInformation.bitFlip_same, zmod2ToVec, vecToZMod2,
      zmod2ToBool, hxq]
  · simp [QuantumInformation.bitFlip_ne _ hqi, zmod2ToVec, vecToZMod2, hqi]

/-- Linear part matrix over `ZMod 2` extracted from a bitstring permutation `σ`. -/
def linearMatrix (n : ℕ) (σ : Equiv.Perm (Fin n → Bool)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun r c ↦ boolToZMod2 (σ (fun i ↦ decide (i = c)) r) -
    boolToZMod2 (σ (fun _ ↦ false) r)

lemma linearMatrix_affinePerm {n : ℕ} (A : GL (Fin n) (ZMod 2)) (b : Fin n → ZMod 2) :
    linearMatrix n (affinePerm n A b) = (A : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  ext r c
  rw [linearMatrix, Matrix.of_apply, affinePerm_apply, affinePerm_apply]
  simp only [zmod2ToVec, boolToZMod2_zmod2ToBool, Pi.add_apply, add_sub_add_right_eq_sub]
  have hz : vecToZMod2 (fun _ : Fin n ↦ false) = 0 := funext fun _ ↦ rfl
  have he : vecToZMod2 (fun i : Fin n ↦ decide (i = c)) = Pi.single c 1 := by
    ext i
    by_cases hic : i = c <;> simp [vecToZMod2, hic]
  rw [hz, he, Matrix.mulVec_zero, Pi.zero_apply, sub_zero, Matrix.mulVec_single]
  simp

/-- Subgroup of `monomialProjSubgroup n` whose bitstring permutations are affine-linear over
`ZMod 2`. -/
noncomputable def affineMonomialSubgroup (n : ℕ) : Subgroup (projUnitary n) where
  carrier := {u : projUnitary n | ∃ (h : u ∈ monomialProjSubgroup n)
    (A : GL (Fin n) (ZMod 2)) (b : Fin n → ZMod 2),
      permOfMonomial ⟨u, h⟩ = affinePerm n A b}
  one_mem' := ⟨one_mem _, 1, 0, by rw [affinePerm_one]; exact permOfMonomial_one n⟩
  mul_mem' := by
    rintro u v ⟨hu, Au, bu, hpu⟩ ⟨hv, Av, bv, hpv⟩
    refine ⟨mul_mem hu hv, Au * Av, (Au : Matrix _ _ _) *ᵥ bv + bu, ?_⟩
    change permOfMonomial (⟨u, hu⟩ * ⟨v, hv⟩) = _
    rw [permOfMonomial_mul, hpu, hpv, affinePerm_mul]
  inv_mem' := by
    rintro u ⟨hu, A, b, hpu⟩
    refine ⟨inv_mem hu, A⁻¹, ((A⁻¹ : GL (Fin n) (ZMod 2)) : Matrix _ _ _) *ᵥ (-b), ?_⟩
    change permOfMonomial (⟨u, hu⟩)⁻¹ = _
    rw [permOfMonomial_inv, hpu, affinePerm_inv]

private lemma mem_affineMonomialSubgroup_monomial {n : ℕ} {u : projUnitary n}
    (hu : u ∈ affineMonomialSubgroup n) : u ∈ monomialProjSubgroup n :=
  hu.choose

private lemma permOfMonomial_subtype_irrel {n : ℕ} {u : projUnitary n}
    (h₁ h₂ : u ∈ monomialProjSubgroup n) :
    permOfMonomial ⟨u, h₁⟩ = permOfMonomial ⟨u, h₂⟩ := by
  have hsub : (⟨u, h₁⟩ : monomialProjSubgroup n) = ⟨u, h₂⟩ := Subtype.ext rfl
  exact congrArg permOfMonomial hsub

private lemma linearMatrix_mem_isUnit {n : ℕ} {u : projUnitary n}
    (hu : u ∈ affineMonomialSubgroup n) :
    ∃ A : GL (Fin n) (ZMod 2),
      linearMatrix n (permOfMonomial ⟨u, mem_affineMonomialSubgroup_monomial hu⟩) =
        (A : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  have hu' := hu
  obtain ⟨h, A, b, hp⟩ := hu'
  refine ⟨A, ?_⟩
  rw [permOfMonomial_subtype_irrel (mem_affineMonomialSubgroup_monomial hu) h, hp,
    linearMatrix_affinePerm]

private lemma linearPartHom_coe {n : ℕ} (u : affineMonomialSubgroup n) :
    ((linearMatrix_mem_isUnit u.2).choose : Matrix (Fin n) (Fin n) (ZMod 2)) =
      linearMatrix n (permOfMonomial ⟨u.1, mem_affineMonomialSubgroup_monomial u.2⟩) :=
  (linearMatrix_mem_isUnit u.2).choose_spec.symm

/-- Linear-part homomorphism `affineMonomialSubgroup n →* GL (Fin n) (ZMod 2)`. -/
noncomputable def linearPartHom (n : ℕ) :
    affineMonomialSubgroup n →* GL (Fin n) (ZMod 2) where
  toFun u := (linearMatrix_mem_isUnit u.2).choose
  map_one' := by
    apply Units.ext
    change ((linearMatrix_mem_isUnit (one_mem (affineMonomialSubgroup n))).choose :
      Matrix (Fin n) (Fin n) (ZMod 2)) = _
    rw [linearPartHom_coe ⟨1, one_mem _⟩,
      permOfMonomial_subtype_irrel _ (one_mem (monomialProjSubgroup n)),
      show (⟨1, one_mem (monomialProjSubgroup n)⟩ : monomialProjSubgroup n) = 1 from rfl,
      permOfMonomial_one, ← affinePerm_one, linearMatrix_affinePerm,
      Matrix.GeneralLinearGroup.coe_one]
  map_mul' u v := by
    have hu' := u.2
    have hv' := v.2
    obtain ⟨hu, Au, bu, hpu⟩ := hu'
    obtain ⟨hv, Av, bv, hpv⟩ := hv'
    apply Units.ext
    change ((linearMatrix_mem_isUnit (u * v).2).choose : Matrix (Fin n) (Fin n) (ZMod 2)) =
      (((linearMatrix_mem_isUnit u.2).choose * (linearMatrix_mem_isUnit v.2).choose :
        GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2))
    rw [Matrix.GeneralLinearGroup.coe_mul, linearPartHom_coe (u * v), linearPartHom_coe u,
      linearPartHom_coe v]
    have hmul : permOfMonomial ⟨(u * v).1, mem_affineMonomialSubgroup_monomial (u * v).2⟩ =
        affinePerm n (Au * Av) ((Au : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ bv + bu) := by
      have hcoe : ((u * v : affineMonomialSubgroup n) : projUnitary n) = u.1 * v.1 := rfl
      simp_rw [hcoe]
      rw [permOfMonomial_subtype_irrel _ (mul_mem hu hv)]
      change permOfMonomial (⟨u.1, hu⟩ * ⟨v.1, hv⟩) = _
      rw [permOfMonomial_mul, hpu, hpv, affinePerm_mul]
    rw [hmul,
      permOfMonomial_subtype_irrel (mem_affineMonomialSubgroup_monomial u.2) hu, hpu,
      permOfMonomial_subtype_irrel (mem_affineMonomialSubgroup_monomial v.2) hv, hpv,
      linearMatrix_affinePerm, linearMatrix_affinePerm, linearMatrix_affinePerm,
      Matrix.GeneralLinearGroup.coe_mul]

lemma linearPartHom_apply_of_perm {n : ℕ} (u : affineMonomialSubgroup n)
    {σ : Equiv.Perm (Fin n → Bool)} {φ : (Fin n → Bool) → Circle}
    (hu : (u : projUnitary n) = projMk n (permPhaseUnitary σ φ))
    {A : GL (Fin n) (ZMod 2)} {b : Fin n → ZMod 2} (hσ : σ = affinePerm n A b) :
    linearPartHom n u = A := by
  apply Units.ext
  change ((linearMatrix_mem_isUnit u.2).choose : Matrix (Fin n) (Fin n) (ZMod 2)) = _
  rw [linearPartHom_coe u]
  have hp := permOfMonomial_eq_of_eq ⟨u.1, mem_affineMonomialSubgroup_monomial u.2⟩ hu
  rw [hp, hσ, linearMatrix_affinePerm]

/-- Every element of `cnotDihedralGroup n m` is an affine monomial unitary. -/
theorem cnotDihedralGroup_le_affineMonomialSubgroup (n m : ℕ) :
    cnotDihedralGroup n m ≤ affineMonomialSubgroup n := by
  rw [cnotDihedralGroup_def, Subgroup.closure_le]
  rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩)
  · have hm : pX n i ∈ monomialProjSubgroup n :=
      ⟨QuantumInformation.bitFlipEquiv i, fun _ ↦ 1, by rw [pX_def, gateXU_def]⟩
    have hσ : permOfMonomial ⟨pX n i, hm⟩ = QuantumInformation.bitFlipEquiv i :=
      permOfMonomial_eq_of_eq ⟨pX n i, hm⟩ (by change pX n i = _; rw [pX_def, gateXU_def])
    exact ⟨hm, 1, Pi.single i 1, hσ.trans (bitFlipEquiv_eq_affinePerm i)⟩
  · have hm : pT n m i ∈ monomialProjSubgroup n :=
      ⟨1, fun x ↦ if x i then phaseRootCircle m else 1, by rw [pT_def, gateTU_def]⟩
    have hσ : permOfMonomial ⟨pT n m i, hm⟩ = 1 :=
      permOfMonomial_eq_of_eq ⟨pT n m i, hm⟩ (by change pT n m i = _; rw [pT_def, gateTU_def])
    exact ⟨hm, 1, 0, hσ.trans (affinePerm_one n).symm⟩
  · have hm : pCX n hij ∈ monomialProjSubgroup n :=
      ⟨cnotPerm hij, fun _ ↦ 1, by rw [pCX_def, gateCXU_def]⟩
    have hσ : permOfMonomial ⟨pCX n hij, hm⟩ = cnotPerm hij :=
      permOfMonomial_eq_of_eq ⟨pCX n hij, hm⟩ (by change pCX n hij = _; rw [pCX_def, gateCXU_def])
    exact ⟨hm, cnotTransvection hij, 0, hσ.trans (cnotPerm_eq_affinePerm hij)⟩

/-- Linear-part homomorphism `cnotDihedralGroup n m →* GL (Fin n) (ZMod 2)`. -/
noncomputable def linearPart (n m : ℕ) : cnotDihedralGroup n m →* GL (Fin n) (ZMod 2) :=
  (linearPartHom n).comp (Subgroup.inclusion (cnotDihedralGroup_le_affineMonomialSubgroup n m))

lemma linearPart_pX (n m : ℕ) (i : Fin n) :
    linearPart n m ⟨pX n i, localDihedralGroup_le_cnotDihedralGroup n m
      (pX_mem_localDihedral n m i)⟩ = 1 :=
  linearPartHom_apply_of_perm _ (by change pX n i = _; rw [pX_def, gateXU_def])
    (bitFlipEquiv_eq_affinePerm i)

lemma linearPart_pT (n m : ℕ) (i : Fin n) :
    linearPart n m ⟨pT n m i, localDihedralGroup_le_cnotDihedralGroup n m
      (pT_mem_localDihedral n m i)⟩ = 1 :=
  linearPartHom_apply_of_perm _ (by change pT n m i = _; rw [pT_def, gateTU_def])
    (affinePerm_one n).symm

lemma linearPart_pCS (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    linearPart n m ⟨pCS n m hij, pCS_mem_cnotDihedralGroup n m hij⟩ = 1 :=
  linearPartHom_apply_of_perm _
    (by change pCS n m hij = _; rw [pCS_def, gateCSU_eq_permPhaseUnitary])
    (affinePerm_one n).symm

lemma linearPart_pCX (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    linearPart n m ⟨pCX n hij, pCX_mem_cnotDihedralGroup n m hij⟩ = cnotTransvection hij :=
  linearPartHom_apply_of_perm _ (by change pCX n hij = _; rw [pCX_def, gateCXU_def])
    (cnotPerm_eq_affinePerm hij)

lemma linearPart_eq_one_of_mem_localDihedral {n m : ℕ} {g : projUnitary n}
    (hg : g ∈ localDihedralGroup n m) :
    linearPart n m ⟨g, localDihedralGroup_le_cnotDihedralGroup n m hg⟩ = 1 := by
  have hle : localDihedralGroup n m ≤
      (linearPart n m).ker.map (cnotDihedralGroup n m).subtype := by
    rw [localDihedralGroup_def, Subgroup.closure_le]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨pX n i, localDihedralGroup_le_cnotDihedralGroup n m (pX_mem_localDihedral n m i)⟩,
        linearPart_pX n m i, rfl⟩
    · exact ⟨⟨pT n m i, localDihedralGroup_le_cnotDihedralGroup n m (pT_mem_localDihedral n m i)⟩,
        linearPart_pT n m i, rfl⟩
  obtain ⟨⟨x, hx⟩, hker, hxval⟩ := hle hg
  have hx' : (⟨x, hx⟩ : cnotDihedralGroup n m) =
      ⟨g, localDihedralGroup_le_cnotDihedralGroup n m hg⟩ := Subtype.ext hxval
  rw [← hx']
  exact hker

lemma linearPart_eq_one_of_mem_csDihedral {n m : ℕ} {g : projUnitary n}
    (hg : g ∈ csDihedralGroup n m) :
    linearPart n m ⟨g, csDihedralGroup_le_cnotDihedralGroup n m hg⟩ = 1 := by
  have hle : csDihedralGroup n m ≤
      (linearPart n m).ker.map (cnotDihedralGroup n m).subtype := by
    rw [csDihedralGroup_def, Subgroup.closure_le]
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩)
    · exact ⟨⟨pX n i, _⟩, linearPart_pX n m i, rfl⟩
    · exact ⟨⟨pT n m i, _⟩, linearPart_pT n m i, rfl⟩
    · exact ⟨⟨pCS n m hij, _⟩, linearPart_pCS n m hij, rfl⟩
  obtain ⟨⟨x, hx⟩, hker, hxval⟩ := hle hg
  have hx' : (⟨x, hx⟩ : cnotDihedralGroup n m) =
      ⟨g, csDihedralGroup_le_cnotDihedralGroup n m hg⟩ := Subtype.ext hxval
  rw [← hx']
  exact hker

private lemma fin2_ne_01 : (0 : Fin 2) ≠ 1 := by decide
private lemma fin2_ne_10 : (1 : Fin 2) ≠ 0 := by decide

/-- Two-qubit $CX_{0,1}$ transvection in `GL (Fin 2) (ZMod 2)`. -/
def cnotGL01 : GL (Fin 2) (ZMod 2) := cnotTransvection fin2_ne_01

/-- Two-qubit $CX_{1,0}$ transvection in `GL (Fin 2) (ZMod 2)`. -/
def cnotGL10 : GL (Fin 2) (ZMod 2) := cnotTransvection fin2_ne_10

/-- Two-qubit SWAP matrix `cnotGL01 * cnotGL10 * cnotGL01` in `GL (Fin 2) (ZMod 2)`. -/
def swapGL : GL (Fin 2) (ZMod 2) := cnotGL01 * cnotGL10 * cnotGL01

lemma cnotGL01_def : cnotGL01 = cnotTransvection (by decide : (0 : Fin 2) ≠ 1) := by rfl
lemma cnotGL10_def : cnotGL10 = cnotTransvection (by decide : (1 : Fin 2) ≠ 0) := by rfl
lemma swapGL_def : swapGL = cnotGL01 * cnotGL10 * cnotGL01 := by rfl

lemma cnotGL01_mul_self : cnotGL01 * cnotGL01 = 1 := cnotTransvection_mul_self fin2_ne_01
lemma cnotGL10_mul_self : cnotGL10 * cnotGL10 = 1 := cnotTransvection_mul_self fin2_ne_10

lemma cnotGL_braid : cnotGL01 * cnotGL10 * cnotGL01 = cnotGL10 * cnotGL01 * cnotGL10 := by
  apply Units.ext
  ext r c
  simp only [cnotGL01, cnotGL10, Matrix.GeneralLinearGroup.coe_mul, coe_cnotTransvection]
  change (cnotTransvectionMat fin2_ne_01 * cnotTransvectionMat fin2_ne_10 *
    cnotTransvectionMat fin2_ne_01) r c =
    (cnotTransvectionMat fin2_ne_10 * cnotTransvectionMat fin2_ne_01 *
    cnotTransvectionMat fin2_ne_10) r c
  fin_cases r <;> fin_cases c <;> decide

lemma gl2_six_distinct :
    [(1 : GL (Fin 2) (ZMod 2)), cnotGL01, cnotGL10,
      cnotGL01 * cnotGL10, cnotGL10 * cnotGL01, swapGL].Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  have hne : ∀ A B : GL (Fin 2) (ZMod 2),
      (∃ r c : Fin 2, (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) r c ≠
        (B : Matrix (Fin 2) (Fin 2) (ZMod 2)) r c) → A ≠ B := by
    rintro A B ⟨r, c, h⟩ heq
    exact h (congrArg (fun M : GL (Fin 2) (ZMod 2) ↦
      (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) r c) heq)
  decide +kernel

end AffineLinearAction

end Papers.arxiv_2006_12042

