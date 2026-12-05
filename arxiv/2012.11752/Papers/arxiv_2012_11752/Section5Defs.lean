module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey A. Hogan, Joseph D. Lakey, "Some
   adjacency-invariant spaces on products of short cycles", arXiv:2012.11752,
   https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11752.Operators

/-!
# Subadjacency and Reflection Operators on $\mathcal{C}_5^N$

This module formalizes the two-level distance decomposition, subadjacencies $E_+, I_+, E_-, I_-$,
projections, reflections $R_1$, twisted commutators $\widetilde{I}_+ = [A_0, I_+]$ and
$K = [I_-, A_0]$, support transitions on $\Sigma_{p,q}$, and polynomial annihilation of $A_0$ on
$\mathcal{C}_5^N$.

## Main declarations

- `coordLevel_le_two`, `pathDist_eq_p_add_two_q`, `mem_distLevelSet_iff_exists_twoLevelSet_c5`.
- `extOuterAdjOp`, `intOuterAdjOp`, `extInnerAdjOp`, `intInnerAdjOp`, `levelOneReflectOp`,
  `twistedIntOuterAdjOp`, `intInnerNeutralCommOp`, `twoLevelProj`, `subAdjOp`.
- `neutralAdjOp_apply_coords_c5`, `neutralAdjOp_apply_c5`, `outerAdjOp_eq_ext_add_int`,
  `innerAdjOp_eq_ext_add_int`.
- `extOuterAdjOp_maps_twoLevelSet`, `intOuterAdjOp_maps_twoLevelSet`,
  `intOuterAdjOp_eq_zero_of_p_zero`, `extInnerAdjOp_maps_twoLevelSet`,
  `extInnerAdjOp_eq_zero_of_p_zero`, `intInnerAdjOp_maps_twoLevelSet`,
  `intInnerAdjOp_eq_zero_of_q_zero`, `neutralAdjOp_maps_twoLevelSet`,
  `levelOneReflectOp_maps_twoLevelSet`, `subAdjOp_eq_extOuterAdjOp`, `subAdjOp_eq_intOuterAdjOp`,
  `subAdjOp_eq_extInnerAdjOp`, `subAdjOp_eq_intInnerAdjOp`, `subAdjOp_eq_neutralAdjOp`.
- `levelOneReflectOp_comm_neutralAdjOp`, `reflectOp_comm_levelOneReflectOp`,
  `neutralAdjOp_sq_eq_self_of_supportedOn_q_one`, `neutralAdjOp_annihilatingPoly_of_supportedOn`.

## Source correspondence

`hl_jfaa_2020.tex` (`arXiv:2012.11752`), Section 5, lines 413–425
and 458, 558, 576–580.

## Formalization Notes

None for the definitions and identities in this module.
-/

public section

namespace Papers.arxiv_2012_11752.C5

open Finset

private lemma zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Every coordinate in `ZMod 5` has cyclic level at most `2`. -/
theorem coordLevel_le_two (x : ZMod 5) : coordLevel 5 x ≤ 2 := by fin_cases x <;> decide

/-- On `C_5^N`, `d(v) = p + 2q` where `p, q` count level-`1` and level-`2` coordinates of `v`. -/
theorem pathDist_eq_p_add_two_q (N : ℕ) (v : Fin N → ZMod 5) :
    pathDist 5 N v = (Finset.univ.filter fun k ↦ coordLevel 5 (v k) = 1).card +
      2 * (Finset.univ.filter fun k ↦ coordLevel 5 (v k) = 2).card := by
  rw [pathDist_def, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases zmod5_cases (v k) with hk | hk | hk | hk | hk <;> rw [hk] <;> decide

/-- Decomposition `Σ_r = ⋃_{p + 2q = r} Σ_{p,q}` of distance level sets on `C_5^N`. -/
theorem mem_distLevelSet_iff_exists_twoLevelSet_c5 (N r : ℕ) (v : Fin N → ZMod 5) :
    v ∈ distLevelSet 5 N r ↔ ∃ p q, p + 2 * q = r ∧ v ∈ twoLevelSet 5 N p q := by
  refine ⟨fun hv ↦ ?_, fun ⟨p, q, hpq, hv⟩ ↦ ?_⟩
  · rw [mem_distLevelSet_iff] at hv
    exact ⟨_, _, by rw [← pathDist_eq_p_add_two_q, hv],
      by rw [mem_twoLevelSet_iff]; exact ⟨rfl, rfl⟩⟩
  · rw [mem_twoLevelSet_iff] at hv
    rw [mem_distLevelSet_iff, pathDist_eq_p_add_two_q, hv.1, hv.2, hpq]

/-! ### 1. Subadjacency, Projection, and Reflection Operators on `C_5^N` -/

private def mkCoordStepOp (N a b₀ : ℕ) :
    ((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ) where
  toFun f v := ∑ k : Fin N, ∑ b : Bool,
    if coordLevel 5 (v k) = a ∧ coordLevel 5 (v k + signStep 5 b) = b₀ then
      f (v + Pi.single k (signStep 5 b)) else 0
  map_add' _ _ := by
    ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' _ _ := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- External outer subadjacency `E_+` on `C_5^N` (maps `Σ_{p,q}` to `Σ_{p+1,q}`). -/
def extOuterAdjOp (N : ℕ) : ((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ) :=
  mkCoordStepOp N 1 0

/-- Internal outer subadjacency `I_+` on `C_5^N` (maps `Σ_{p,q}` to `Σ_{p-1,q+1}`). -/
def intOuterAdjOp (N : ℕ) : ((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ) :=
  mkCoordStepOp N 2 1

/-- External inner subadjacency `E_-` on `C_5^N` (maps `Σ_{p,q}` to `Σ_{p-1,q}`). -/
def extInnerAdjOp (N : ℕ) : ((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ) :=
  mkCoordStepOp N 0 1

/-- Internal inner subadjacency `I_-` on `C_5^N` (maps `Σ_{p,q}` to `Σ_{p+1,q-1}`). -/
def intInnerAdjOp (N : ℕ) : ((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ) :=
  mkCoordStepOp N 1 2

/-- The level-one reflection operator `(R_1 f)(v) = ∑_{k : d_k(v) = 1} f(ṽ_k)`. -/
def levelOneReflectOp (N : ℕ) : ((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ) where
  toFun f v := ∑ k ∈ Finset.univ.filter (fun k ↦ coordLevel 5 (v k) = 1), f (coordReflect k v)
  map_add' _ _ := by ext v; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext v; simp [Finset.mul_sum]

/-- Twisted internal outer adjacency `I_+~ = A_0 I_+ - I_+ A_0`. -/
def twistedIntOuterAdjOp (N : ℕ) : ((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ) :=
  neutralAdjOp 5 N ∘ₗ intOuterAdjOp N - intOuterAdjOp N ∘ₗ neutralAdjOp 5 N

/-- Dual commutator `K = I_- A_0 - A_0 I_-` between `I_-` and `A_0`. -/
def intInnerNeutralCommOp (N : ℕ) : ((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ) :=
  intInnerAdjOp N ∘ₗ neutralAdjOp 5 N - neutralAdjOp 5 N ∘ₗ intInnerAdjOp N

/-- Restriction projection onto vertex functions supported in `Σ_{p,q}` on `C_5^N`. -/
def twoLevelProj (N p q : ℕ) : ((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ) where
  toFun f v := if v ∈ twoLevelSet 5 N p q then f v else 0
  map_add' _ _ := by ext v; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Block subadjacency `A_{(p,q) → (p',q')} = P_{p',q'} A P_{p,q}` on `C_5^N`. -/
noncomputable def subAdjOp (N p q p' q' : ℕ) :
    ((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ) :=
  twoLevelProj N p' q' ∘ₗ adjOp 5 N ∘ₗ twoLevelProj N p q

/-- Pointwise evaluation of `extOuterAdjOp`. -/
theorem extOuterAdjOp_apply (N : ℕ) (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    extOuterAdjOp N f v = ∑ k : Fin N, ∑ b : Bool,
      if coordLevel 5 (v k) = 1 ∧ coordLevel 5 (v k + signStep 5 b) = 0 then
        f (v + Pi.single k (signStep 5 b)) else 0 := by rfl

/-- Pointwise evaluation of `intOuterAdjOp`. -/
theorem intOuterAdjOp_apply (N : ℕ) (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    intOuterAdjOp N f v = ∑ k : Fin N, ∑ b : Bool,
      if coordLevel 5 (v k) = 2 ∧ coordLevel 5 (v k + signStep 5 b) = 1 then
        f (v + Pi.single k (signStep 5 b)) else 0 := by rfl

/-- Pointwise evaluation of `extInnerAdjOp`. -/
theorem extInnerAdjOp_apply (N : ℕ) (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    extInnerAdjOp N f v = ∑ k : Fin N, ∑ b : Bool,
      if coordLevel 5 (v k) = 0 ∧ coordLevel 5 (v k + signStep 5 b) = 1 then
        f (v + Pi.single k (signStep 5 b)) else 0 := by rfl

/-- Pointwise evaluation of `intInnerAdjOp`. -/
theorem intInnerAdjOp_apply (N : ℕ) (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    intInnerAdjOp N f v = ∑ k : Fin N, ∑ b : Bool,
      if coordLevel 5 (v k) = 1 ∧ coordLevel 5 (v k + signStep 5 b) = 2 then
        f (v + Pi.single k (signStep 5 b)) else 0 := by rfl

/-- Pointwise evaluation of `levelOneReflectOp`. -/
theorem levelOneReflectOp_apply (N : ℕ) (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    levelOneReflectOp N f v =
      ∑ k ∈ Finset.univ.filter (fun k ↦ coordLevel 5 (v k) = 1), f (coordReflect k v) := by rfl

/-- Operator definition of `twistedIntOuterAdjOp` as `[A_0, I_+]`. -/
theorem twistedIntOuterAdjOp_def (N : ℕ) : twistedIntOuterAdjOp N =
    neutralAdjOp 5 N ∘ₗ intOuterAdjOp N - intOuterAdjOp N ∘ₗ neutralAdjOp 5 N := by rfl

/-- Pointwise commutator expansion of `twistedIntOuterAdjOp`. -/
theorem twistedIntOuterAdjOp_apply (N : ℕ) (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    twistedIntOuterAdjOp N f v =
      neutralAdjOp 5 N (intOuterAdjOp N f) v - intOuterAdjOp N (neutralAdjOp 5 N f) v := by rfl

/-- Operator definition of `intInnerNeutralCommOp` as `[I_-, A_0]`. -/
theorem intInnerNeutralCommOp_def (N : ℕ) : intInnerNeutralCommOp N =
    intInnerAdjOp N ∘ₗ neutralAdjOp 5 N - neutralAdjOp 5 N ∘ₗ intInnerAdjOp N := by rfl

/-- Pointwise commutator expansion of `intInnerNeutralCommOp`. -/
theorem intInnerNeutralCommOp_apply (N : ℕ) (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    intInnerNeutralCommOp N f v =
      intInnerAdjOp N (neutralAdjOp 5 N f) v - neutralAdjOp 5 N (intInnerAdjOp N f) v := by rfl

/-- Pointwise evaluation of `twoLevelProj`. -/
@[simp] theorem twoLevelProj_apply (N p q : ℕ) (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    twoLevelProj N p q f v = if v ∈ twoLevelSet 5 N p q then f v else 0 := by rfl

/-- Operator definition of `subAdjOp`. -/
theorem subAdjOp_def (N p q p' q' : ℕ) :
    subAdjOp N p q p' q' = twoLevelProj N p' q' ∘ₗ adjOp 5 N ∘ₗ twoLevelProj N p q := by rfl

/-- Pointwise evaluation of `subAdjOp`. -/
theorem subAdjOp_apply (N p q p' q' : ℕ) (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    subAdjOp N p q p' q' f v =
      if v ∈ twoLevelSet 5 N p' q' then adjOp 5 N (twoLevelProj N p q f) v else 0 := by rfl

/-- Coordinate-level-`2` step formula for `A_0` on `C_5^N`. -/
theorem neutralAdjOp_apply_coords_c5 (N : ℕ) (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    neutralAdjOp 5 N f v = ∑ k : Fin N, ∑ b : Bool,
      if coordLevel 5 (v k) = 2 ∧ coordLevel 5 (v k + signStep 5 b) = 2 then
        f (v + Pi.single k (signStep 5 b)) else 0 := by
  rw [neutralAdjOp_apply_coords (by omega : 3 ≤ 5)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hiff : (coordLevel 5 (v k + signStep 5 b) = coordLevel 5 (v k)) ↔
      (coordLevel 5 (v k) = 2 ∧ coordLevel 5 (v k + signStep 5 b) = 2) := by
    rcases zmod5_cases (v k) with hk | hk | hk | hk | hk <;> rw [hk] <;> cases b <;> decide
  simp only [hiff]

/-- Explicit reflection formula `(A_0 f)(v) = ∑_{k : d_k(v) = 2} f(ṽ_k)` on `C_5^N`. -/
theorem neutralAdjOp_apply_c5 (N : ℕ) (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    neutralAdjOp 5 N f v =
      ∑ k ∈ Finset.univ.filter (fun k ↦ coordLevel 5 (v k) = 2), f (coordReflect k v) := by
  rw [neutralAdjOp_apply_coords_c5, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fintype.sum_bool]
  rcases zmod5_cases (v k) with hk | hk | hk | hk | hk
  · rw [hk]; simp
  · rw [hk]; have h : ¬coordLevel 5 (1 : ZMod 5) = 2 := (by decide); simp [h]
  · have href : v + Pi.single k (signStep 5 true) = coordReflect k v := by
      ext j; by_cases hjk : j = k
      · subst hjk; simp only [hk, signStep_true, Pi.add_apply, Pi.single_eq_same,
          coordReflect_apply_same]; decide
      · simp [Pi.single_eq_of_ne hjk, coordReflect_apply_ne hjk]
    rw [hk, href]; simp only [show coordLevel 5 (2 : ZMod 5) = 2 from by decide, true_and,
      show ¬coordLevel 5 ((2 : ZMod 5) + signStep 5 false) = 2 from by decide,
      show coordLevel 5 ((2 : ZMod 5) + signStep 5 true) = 2 from by decide, ↓reduceIte, add_zero]
  · have href : v + Pi.single k (signStep 5 false) = coordReflect k v := by
      ext j; by_cases hjk : j = k
      · subst hjk; simp only [hk, signStep_false, Pi.add_apply, Pi.single_eq_same,
          coordReflect_apply_same]; decide
      · simp [Pi.single_eq_of_ne hjk, coordReflect_apply_ne hjk]
    rw [hk, href]; simp only [show coordLevel 5 (3 : ZMod 5) = 2 from by decide, true_and,
      show coordLevel 5 ((3 : ZMod 5) + signStep 5 false) = 2 from by decide,
      show ¬coordLevel 5 ((3 : ZMod 5) + signStep 5 true) = 2 from by decide, ↓reduceIte, zero_add]
  · rw [hk]; have h : ¬coordLevel 5 (4 : ZMod 5) = 2 := (by decide); simp [h]

private lemma ite_eq_ite_add_ite {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h1 : P ↔ Q ∨ R) (h2 : ¬(Q ∧ R)) (c : ℂ) :
    (if P then c else 0) = (if Q then c else 0) + (if R then c else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> simp_all

/-- Decomposition `A_+ = E_+ + I_+` of the outer adjacency operator on `C_5^N`. -/
theorem outerAdjOp_eq_ext_add_int (N : ℕ) :
    outerAdjOp 5 N = extOuterAdjOp N + intOuterAdjOp N := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  change outerAdjOp 5 N f v = extOuterAdjOp N f v + intOuterAdjOp N f v
  rw [outerAdjOp_apply_coords (by omega : 3 ≤ 5), extOuterAdjOp_apply, intOuterAdjOp_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ite_eq_ite_add_ite ?_ (by omega) _
  rcases zmod5_cases (v k) with hk | hk | hk | hk | hk <;> rw [hk] <;> cases b <;> decide

/-- Decomposition `A_- = E_- + I_-` of the inner adjacency operator on `C_5^N`. -/
theorem innerAdjOp_eq_ext_add_int (N : ℕ) :
    innerAdjOp 5 N = extInnerAdjOp N + intInnerAdjOp N := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  change innerAdjOp 5 N f v = extInnerAdjOp N f v + intInnerAdjOp N f v
  rw [innerAdjOp_apply_coords (by omega : 3 ≤ 5), extInnerAdjOp_apply, intInnerAdjOp_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ite_eq_ite_add_ite ?_ (by omega) _
  rcases zmod5_cases (v k) with hk | hk | hk | hk | hk <;> rw [hk] <;> cases b <;> decide

/-! ### 2. Two-Level Support Transitions and Block Subadjacencies -/

private theorem card_filter_update_eq {N : ℕ} (P : ZMod 5 → Prop) [DecidablePred P]
    (v : Fin N → ZMod 5) (k : Fin N) (c : ZMod 5) :
    (Finset.univ.filter fun j ↦ P ((v + Pi.single k c : Fin N → ZMod 5) j)).card +
      (if P (v k) then 1 else 0) =
    (Finset.univ.filter fun j ↦ P (v j)).card + (if P (v k + c) then 1 else 0) := by
  let S := Finset.univ.filter fun j ↦ P (v j)
  let S' := Finset.univ.filter fun j ↦ P ((v + Pi.single k c : Fin N → ZMod 5) j)
  have hc (T : Finset (Fin N)) : T.card = (T.erase k).card + if k ∈ T then 1 else 0 := by
    by_cases hk : k ∈ T
    · simp only [hk, ↓reduceIte]; exact (Finset.card_erase_add_one hk).symm
    · simp [hk]
  have hS'_erase : S'.erase k = S.erase k := by ext j; by_cases hjk : j = k <;> simp [S', S, hjk]
  change S'.card + (if P (v k) then 1 else 0) = S.card + (if P (v k + c) then 1 else 0)
  rw [hc S', hc S, hS'_erase]
  simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.single_eq_same]
  omega

private lemma filter_coordLevel_coordReflect {N : ℕ} (k : Fin N) (v : Fin N → ZMod 5) (ℓ : ℕ) :
    (Finset.univ.filter fun j ↦ coordLevel 5 (coordReflect k v j) = ℓ) =
      Finset.univ.filter fun j ↦ coordLevel 5 (v j) = ℓ := by
  ext j; by_cases hjk : j = k <;> simp [hjk, coordLevel_neg]

private theorem coordReflect_mem_twoLevelSet_iff {N p q : ℕ} (k : Fin N) (v : Fin N → ZMod 5) :
    coordReflect k v ∈ twoLevelSet 5 N p q ↔ v ∈ twoLevelSet 5 N p q := by
  rw [mem_twoLevelSet_iff, mem_twoLevelSet_iff, filter_coordLevel_coordReflect,
    filter_coordLevel_coordReflect]

private theorem mkCoordStepOp_maps (a b₀ : ℕ) {N p q p' q' : ℕ}
    (hp : p + (if a = 1 then 1 else 0) = p' + (if b₀ = 1 then 1 else 0))
    (hq : q + (if a = 2 then 1 else 0) = q' + (if b₀ = 2 then 1 else 0))
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    mkCoordStepOp N a b₀ f ∈ supportedOn (twoLevelSet 5 N p' q') := by
  rw [mem_supportedOn_iff] at hf ⊢; intro v hv; change (∑ k : Fin N, ∑ b : Bool, _) = 0
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  split_ifs with hc
  · refine hf _ fun hv2 ↦ hv ?_
    rw [mem_twoLevelSet_iff] at hv2 ⊢
    have h1 := card_filter_update_eq (fun x ↦ coordLevel 5 x = 1) v k (signStep 5 b)
    have h2 := card_filter_update_eq (fun x ↦ coordLevel 5 x = 2) v k (signStep 5 b)
    rw [hc.1, hc.2, hv2.1] at h1; rw [hc.1, hc.2, hv2.2] at h2
    exact ⟨Nat.add_right_cancel (h1.symm.trans hp), Nat.add_right_cancel (h2.symm.trans hq)⟩
  · rfl

private theorem mkCoordStepOp_eq_zero (a b₀ : ℕ) {N p q : ℕ}
    (himp : (p = 0 ∧ a ≠ 1 ∧ b₀ = 1) ∨ (q = 0 ∧ a ≠ 2 ∧ b₀ = 2))
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    mkCoordStepOp N a b₀ f = 0 := by
  rw [mem_supportedOn_iff] at hf; ext v; change (∑ k : Fin N, ∑ b : Bool, _) = 0
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  split_ifs with hc
  · refine hf _ fun hv2 ↦ ?_
    rw [mem_twoLevelSet_iff] at hv2
    have h1 := card_filter_update_eq (fun x ↦ coordLevel 5 x = 1) v k (signStep 5 b)
    have h2 := card_filter_update_eq (fun x ↦ coordLevel 5 x = 2) v k (signStep 5 b)
    rw [hc.1, hc.2, hv2.1] at h1; rw [hc.1, hc.2, hv2.2] at h2
    rcases himp with ⟨rfl, ha, rfl⟩ | ⟨rfl, ha, rfl⟩ <;> split_ifs at h1 h2 <;> omega
  · rfl

/-- `extOuterAdjOp N` maps functions supported in `Σ_{p,q}` into `Σ_{p+1,q}`. -/
theorem extOuterAdjOp_maps_twoLevelSet {N p q : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    extOuterAdjOp N f ∈ supportedOn (twoLevelSet 5 N (p + 1) q) :=
  mkCoordStepOp_maps 1 0 rfl rfl hf

/-- For `1 ≤ p`, `intOuterAdjOp N` maps functions supported in `Σ_{p,q}` into `Σ_{p-1,q+1}`. -/
theorem intOuterAdjOp_maps_twoLevelSet {N p q : ℕ} (hp : 1 ≤ p) {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    intOuterAdjOp N f ∈ supportedOn (twoLevelSet 5 N (p - 1) (q + 1)) :=
  mkCoordStepOp_maps 2 1 (by dsimp; omega) rfl hf

/-- `intOuterAdjOp N` annihilates functions supported in `Σ_{0,q}`. -/
theorem intOuterAdjOp_eq_zero_of_p_zero {N q : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N 0 q)) : intOuterAdjOp N f = 0 :=
  mkCoordStepOp_eq_zero 2 1 (Or.inl ⟨rfl, by decide, rfl⟩) hf

/-- `neutralAdjOp 5 N` preserves support in `Σ_{p,q}`. -/
theorem neutralAdjOp_maps_twoLevelSet {N p q : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    neutralAdjOp 5 N f ∈ supportedOn (twoLevelSet 5 N p q) := by
  rw [mem_supportedOn_iff] at hf ⊢; intro v hv; rw [neutralAdjOp_apply_c5]
  exact Finset.sum_eq_zero fun k _ ↦
    hf _ fun hv2 ↦ hv ((coordReflect_mem_twoLevelSet_iff k v).1 hv2)

/-- `levelOneReflectOp N` preserves support in `Σ_{p,q}`. -/
theorem levelOneReflectOp_maps_twoLevelSet {N p q : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    levelOneReflectOp N f ∈ supportedOn (twoLevelSet 5 N p q) := by
  rw [mem_supportedOn_iff] at hf ⊢; intro v hv; rw [levelOneReflectOp_apply]
  exact Finset.sum_eq_zero fun k _ ↦
    hf _ fun hv2 ↦ hv ((coordReflect_mem_twoLevelSet_iff k v).1 hv2)

/-- For `1 ≤ p`, `extInnerAdjOp N` maps functions supported in `Σ_{p,q}` into `Σ_{p-1,q}`. -/
theorem extInnerAdjOp_maps_twoLevelSet {N p q : ℕ} (hp : 1 ≤ p) {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    extInnerAdjOp N f ∈ supportedOn (twoLevelSet 5 N (p - 1) q) :=
  mkCoordStepOp_maps 0 1 (by dsimp; omega) rfl hf

/-- `extInnerAdjOp N` annihilates functions supported in `Σ_{0,q}`. -/
theorem extInnerAdjOp_eq_zero_of_p_zero {N q : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N 0 q)) : extInnerAdjOp N f = 0 :=
  mkCoordStepOp_eq_zero 0 1 (Or.inl ⟨rfl, by decide, rfl⟩) hf

/-- For `1 ≤ q`, `intInnerAdjOp N` maps functions supported in `Σ_{p,q}` into `Σ_{p+1,q-1}`. -/
theorem intInnerAdjOp_maps_twoLevelSet {N p q : ℕ} (hq : 1 ≤ q) {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    intInnerAdjOp N f ∈ supportedOn (twoLevelSet 5 N (p + 1) (q - 1)) :=
  mkCoordStepOp_maps 1 2 rfl (by dsimp; omega) hf

/-- `intInnerAdjOp N` annihilates functions supported in `Σ_{p,0}`. -/
theorem intInnerAdjOp_eq_zero_of_q_zero {N p : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p 0)) : intInnerAdjOp N f = 0 :=
  mkCoordStepOp_eq_zero 1 2 (Or.inr ⟨rfl, by decide, rfl⟩) hf

/-- `twoLevelProj N p q` acts as the identity on functions supported in `Σ_{p,q}`. -/
theorem twoLevelProj_eq_self_of_supportedOn {N p q : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) : twoLevelProj N p q f = f := by
  rw [mem_supportedOn_iff] at hf
  ext v; rw [twoLevelProj_apply]; by_cases hv : v ∈ twoLevelSet 5 N p q <;> simp [hv, hf v]

private theorem twoLevelProj_eq_zero_of_supportedOn_ne {N p₁ q₁ p₂ q₂ : ℕ}
    (hne : p₁ ≠ p₂ ∨ q₁ ≠ q₂) {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p₁ q₁)) : twoLevelProj N p₂ q₂ f = 0 := by
  rw [mem_supportedOn_iff] at hf; ext v; rw [twoLevelProj_apply, Pi.zero_apply]
  split_ifs with hv
  · refine hf v fun hv1 ↦ ?_
    rw [mem_twoLevelSet_iff] at hv hv1
    exact hne.elim (fun hp ↦ hp (hv1.1.symm.trans hv.1)) (fun hq ↦ hq (hv1.2.symm.trans hv.2))
  · rfl

private theorem subAdjOp_expand_of_supportedOn {N p q p' q' : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    subAdjOp N p q p' q' f =
      twoLevelProj N p' q' (extOuterAdjOp N f) + twoLevelProj N p' q' (intOuterAdjOp N f) +
      twoLevelProj N p' q' (extInnerAdjOp N f) + twoLevelProj N p' q' (intInnerAdjOp N f) +
      twoLevelProj N p' q' (neutralAdjOp 5 N f) := by
  rw [subAdjOp_def, LinearMap.comp_apply, LinearMap.comp_apply,
    twoLevelProj_eq_self_of_supportedOn hf, adjOp_eq_sum, outerAdjOp_eq_ext_add_int,
    innerAdjOp_eq_ext_add_int]
  simp only [LinearMap.add_apply, map_add, add_assoc]

private theorem proj_intO_zero {N p q p' q' : ℕ} (hne : 1 ≤ p → p - 1 ≠ p' ∨ q + 1 ≠ q')
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    twoLevelProj N p' q' (intOuterAdjOp N f) = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [intOuterAdjOp_eq_zero_of_p_zero hf, map_zero]
  · exact twoLevelProj_eq_zero_of_supportedOn_ne (hne hp) (intOuterAdjOp_maps_twoLevelSet hp hf)

private theorem proj_extI_zero {N p q p' q' : ℕ} (hne : 1 ≤ p → p - 1 ≠ p' ∨ q ≠ q')
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    twoLevelProj N p' q' (extInnerAdjOp N f) = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [extInnerAdjOp_eq_zero_of_p_zero hf, map_zero]
  · exact twoLevelProj_eq_zero_of_supportedOn_ne (hne hp) (extInnerAdjOp_maps_twoLevelSet hp hf)

private theorem proj_intI_zero {N p q p' q' : ℕ} (hne : 1 ≤ q → p + 1 ≠ p' ∨ q - 1 ≠ q')
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    twoLevelProj N p' q' (intInnerAdjOp N f) = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [intInnerAdjOp_eq_zero_of_q_zero hf, map_zero]
  · exact twoLevelProj_eq_zero_of_supportedOn_ne (hne hq) (intInnerAdjOp_maps_twoLevelSet hq hf)

/-- On functions supported in `Σ_{p,q}`, `A_{(p,q) → (p+1,q)} f = E_+ f`. -/
theorem subAdjOp_eq_extOuterAdjOp {N p q : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    subAdjOp N p q (p + 1) q f = extOuterAdjOp N f := by
  rw [subAdjOp_expand_of_supportedOn hf, proj_intO_zero (fun _ ↦ Or.inr (by omega)) hf,
    twoLevelProj_eq_self_of_supportedOn (extOuterAdjOp_maps_twoLevelSet hf),
    proj_extI_zero (fun _ ↦ Or.inl (by omega)) hf, proj_intI_zero (fun _ ↦ Or.inr (by omega)) hf,
    twoLevelProj_eq_zero_of_supportedOn_ne (Or.inl (by omega)) (neutralAdjOp_maps_twoLevelSet hf)]
  simp

/-- For `1 ≤ p` and `f` supported in `Σ_{p,q}`, `A_{(p,q) → (p-1,q+1)} f = I_+ f`. -/
theorem subAdjOp_eq_intOuterAdjOp {N p q : ℕ} (hp : 1 ≤ p) {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    subAdjOp N p q (p - 1) (q + 1) f = intOuterAdjOp N f := by
  rw [subAdjOp_expand_of_supportedOn hf, proj_extI_zero (fun _ ↦ Or.inr (by omega)) hf,
    twoLevelProj_eq_zero_of_supportedOn_ne (Or.inr (by omega)) (extOuterAdjOp_maps_twoLevelSet hf),
    twoLevelProj_eq_self_of_supportedOn (intOuterAdjOp_maps_twoLevelSet hp hf),
    proj_intI_zero (fun _ ↦ Or.inr (by omega)) hf,
    twoLevelProj_eq_zero_of_supportedOn_ne (Or.inr (by omega)) (neutralAdjOp_maps_twoLevelSet hf)]
  simp

/-- For `1 ≤ p` and `f` supported in `Σ_{p,q}`, `A_{(p,q) → (p-1,q)} f = E_- f`. -/
theorem subAdjOp_eq_extInnerAdjOp {N p q : ℕ} (hp : 1 ≤ p) {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    subAdjOp N p q (p - 1) q f = extInnerAdjOp N f := by
  rw [subAdjOp_expand_of_supportedOn hf, proj_intO_zero (fun _ ↦ Or.inr (by omega)) hf,
    twoLevelProj_eq_zero_of_supportedOn_ne (Or.inl (by omega)) (extOuterAdjOp_maps_twoLevelSet hf),
    twoLevelProj_eq_self_of_supportedOn (extInnerAdjOp_maps_twoLevelSet hp hf),
    proj_intI_zero (fun _ ↦ Or.inl (by omega)) hf,
    twoLevelProj_eq_zero_of_supportedOn_ne (Or.inl (by omega)) (neutralAdjOp_maps_twoLevelSet hf)]
  simp

/-- For `1 ≤ q` and `f` supported in `Σ_{p,q}`, `A_{(p,q) → (p+1,q-1)} f = I_- f`. -/
theorem subAdjOp_eq_intInnerAdjOp {N p q : ℕ} (hq : 1 ≤ q) {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    subAdjOp N p q (p + 1) (q - 1) f = intInnerAdjOp N f := by
  rw [subAdjOp_expand_of_supportedOn hf, proj_intO_zero (fun _ ↦ Or.inr (by omega)) hf,
    twoLevelProj_eq_zero_of_supportedOn_ne (Or.inr (by omega)) (extOuterAdjOp_maps_twoLevelSet hf),
    proj_extI_zero (fun _ ↦ Or.inl (by omega)) hf,
    twoLevelProj_eq_self_of_supportedOn (intInnerAdjOp_maps_twoLevelSet hq hf),
    twoLevelProj_eq_zero_of_supportedOn_ne (Or.inl (by omega)) (neutralAdjOp_maps_twoLevelSet hf)]
  simp

/-- On functions supported in `Σ_{p,q}`, `A_{(p,q) → (p,q)} f = A_0 f`. -/
theorem subAdjOp_eq_neutralAdjOp {N p q : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) : subAdjOp N p q p q f = neutralAdjOp 5 N f := by
  rw [subAdjOp_expand_of_supportedOn hf, proj_intO_zero (fun _ ↦ Or.inr (by omega)) hf,
    twoLevelProj_eq_zero_of_supportedOn_ne (Or.inl (by omega)) (extOuterAdjOp_maps_twoLevelSet hf),
    proj_extI_zero (fun _ ↦ Or.inl (by omega)) hf, proj_intI_zero (fun _ ↦ Or.inl (by omega)) hf,
    twoLevelProj_eq_self_of_supportedOn (neutralAdjOp_maps_twoLevelSet hf)]
  simp

/-! ### 3. Reflection Commutations and Polynomial Annihilation of `A_0` on `Σ_{p,q}` -/

/-- The level-one reflection operator `R_1` commutes with the neutral adjacency `A_0`. -/
theorem levelOneReflectOp_comm_neutralAdjOp (N : ℕ) :
    levelOneReflectOp N ∘ₗ neutralAdjOp 5 N = neutralAdjOp 5 N ∘ₗ levelOneReflectOp N := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  simp only [LinearMap.comp_apply, levelOneReflectOp_apply, neutralAdjOp_apply_c5,
    filter_coordLevel_coordReflect]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [coordReflect_comm]

/-- Each coordinate reflection `ρ_k` commutes with the level-one reflection operator `R_1`. -/
theorem reflectOp_comm_levelOneReflectOp (N : ℕ) (k : Fin N) :
    reflectOp 5 N k ∘ₗ levelOneReflectOp N = levelOneReflectOp N ∘ₗ reflectOp 5 N k := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_apply, levelOneReflectOp_apply,
    filter_coordLevel_coordReflect]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coordReflect_comm]

private theorem sum_involutions_poly_eq_zero {N : ℕ} {α : Type*} (S : Finset α)
    (T : α → ((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ))
    (hinv : ∀ k ∈ S, T k ∘ₗ T k = LinearMap.id)
    (hcomm : ∀ j ∈ S, ∀ k ∈ S, T j ∘ₗ T k = T k ∘ₗ T j) :
    (((List.range (S.card + 1)).map fun (j : ℕ) ↦
      (∑ k ∈ S, T k) - (((S.card : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) • LinearMap.id) :
      List (((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ))).prod = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [List.range_succ]
  | @insert a S ha ih =>
    let A0S := ∑ k ∈ S, T k
    let G (j : ℕ) := A0S - (((S.card : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) • LinearMap.id
    let F (j : ℕ) :=
      (T a + A0S) - (((((S.card + 1 : ℕ) : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) • LinearMap.id)
    have hTa_sq : T a ∘ₗ T a = LinearMap.id := hinv a (Finset.mem_insert_self a S)
    have hTa_comm : T a ∘ₗ A0S = A0S ∘ₗ T a := by
      refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
      simp only [A0S, LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun k hk ↦ congrArg (fun M ↦ M f v)
        (hcomm a (Finset.mem_insert_self a S) k (Finset.mem_insert_of_mem hk))
    have hG_comm (j : ℕ) : G j ∘ₗ T a = T a ∘ₗ G j := by
      refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
      have hs := congrArg (fun T' ↦ T' f v) hTa_comm
      simp only [G, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
      linear_combination -hs
    have hih : ((List.range (S.card + 1)).map G).prod = 0 := ih
      (fun k hk ↦ hinv k (Finset.mem_insert_of_mem hk))
      (fun j hj k hk ↦ hcomm j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    have hstep_eig (δ : ℕ) (ε : ℂ) (hε : ε = 1 - 2 * (δ : ℂ)) (m : ℕ) :
        ∀ g : (Fin N → ZMod 5) → ℂ, T a g = ε • g →
          ((List.range m).map fun j ↦ F (j + δ)).prod g = ((List.range m).map G).prod g := by
      induction m with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro g hg; rw [List.range_succ, List.map_append, List.map_append, List.prod_append,
          List.prod_append, List.map_singleton, List.map_singleton, List.prod_singleton,
          List.prod_singleton, mul_apply_eq_comp, mul_apply_eq_comp]
        have hFG : F (m + δ) g = G m g := by
          ext x; simp only [F, G, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.id_apply, hg, hε, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          push_cast; ring
        have hTa_Gg : T a (G m g) = ε • G m g := by
          simpa only [LinearMap.comp_apply, hg, map_smul] using
            congrArg (fun M ↦ M g) (hG_comm m).symm
        rw [hFG, ihm (G m g) hTa_Gg]
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    change ((List.range (S.card + 2)).map F).prod = 0
    refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
    let gpos := (1 / 2 : ℂ) • (f + T a f); let gneg := (1 / 2 : ℂ) • (f - T a f)
    have hsq : T a (T a f) = f := congrArg (fun M ↦ M f) hTa_sq
    have hf_split : f = gpos + gneg := by
      ext x; simp only [gpos, gneg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hgpos : T a gpos = (1 : ℂ) • gpos := by
      simp only [gpos, map_smul, map_add, hsq, one_smul, add_comm]
    have hgneg : T a gneg = (-1 : ℂ) • gneg := by
      ext x; simp only [gneg, map_smul, map_sub, hsq, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]; ring
    have hTa_Fgpos : T a (F (S.card + 1) gpos) = (1 : ℂ) • F (S.card + 1) gpos := by
      have hA : T a (A0S gpos) = A0S gpos := by
        simpa only [LinearMap.comp_apply, hgpos, one_smul] using congrArg (fun M ↦ M gpos) hTa_comm
      simp only [F, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_sub, map_add, map_smul, hgpos, one_smul, hA]
    have hterm1 : ((List.range (S.card + 2)).map F).prod gpos = 0 := by
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, mul_apply_eq_comp]
      simpa only [Nat.add_zero] using
        (hstep_eig 0 1 (by norm_num) (S.card + 1) (F (S.card + 1) gpos) hTa_Fgpos).trans
          (by rw [hih, LinearMap.zero_apply])
    have hterm2 : ((List.range (S.card + 2)).map F).prod gneg = 0 := by
      have hm0 : ((List.range (S.card + 1)).map (F ∘ (· + 1))).prod gneg = 0 :=
        (hstep_eig 1 (-1) (by norm_num) (S.card + 1) gneg hgneg).trans
          (by rw [hih, LinearMap.zero_apply])
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons, mul_apply_eq_comp,
        hm0, map_zero]
    rw [hf_split, map_add, hterm1, hterm2, add_zero, LinearMap.zero_apply]

/-- On functions `f` supported in `Σ_{p,q}` on `C_5^N`, the neutral adjacency `A_0` is
annihilated by the degree-`(q + 1)` monic polynomial `∏_{j=0}^q (A_0 - (q - 2j) I)`. -/
theorem neutralAdjOp_annihilatingPoly_of_supportedOn {N p q : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    (((List.range (q + 1)).map fun (j : ℕ) ↦
      neutralAdjOp 5 N - (((q : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) • LinearMap.id) :
      List (((Fin N → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 5) → ℂ))).prod f = 0 := by
  let P₁ (j : ℕ) := neutralAdjOp 5 N - (((q : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) • LinearMap.id
  change ((List.range (q + 1)).map P₁).prod f = 0
  ext v; simp only [Pi.zero_apply]
  by_cases hv : v ∈ twoLevelSet 5 N p q
  · let S2 : Finset (Fin N) := Finset.univ.filter fun k ↦ coordLevel 5 (v k) = 2
    have hS2card : S2.card = q := ((mem_twoLevelSet_iff 5 N p q v).mp hv).2
    let P₂ (j : ℕ) :=
      (∑ k ∈ S2, reflectOp 5 N k) - (((S2.card : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) • LinearMap.id
    have hpoly_agree (m : ℕ) : ∀ h₁ h₂ : (Fin N → ZMod 5) → ℂ,
        (∀ w, (Finset.univ.filter fun k ↦ coordLevel 5 (w k) = 2) = S2 → h₁ w = h₂ w) →
        ∀ u, (Finset.univ.filter fun k ↦ coordLevel 5 (u k) = 2) = S2 →
          ((List.range m).map P₁).prod h₁ u = ((List.range m).map P₂).prod h₂ u := by
      induction m with
      | zero => intro h₁ h₂ hh u hu; exact hh u hu
      | succ m ihm =>
        intro h₁ h₂ hh u hu; rw [List.range_succ, List.map_append, List.map_append,
          List.prod_append, List.prod_append, List.map_singleton, List.map_singleton,
          List.prod_singleton, List.prod_singleton, mul_apply_eq_comp, mul_apply_eq_comp]
        refine ihm (P₁ m h₁) (P₂ m h₂) (fun w hw ↦ ?_) u hu
        have hneut_w : neutralAdjOp 5 N h₁ w = (∑ k ∈ S2, reflectOp 5 N k) h₂ w := by
          rw [neutralAdjOp_apply_c5, hw, LinearMap.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [reflectOp_apply]; exact hh (coordReflect k w)
            ((filter_coordLevel_coordReflect k w 2).trans hw)
        change (neutralAdjOp 5 N h₁ - (((q : ℤ) - 2 * (m : ℤ) : ℤ) : ℂ) • h₁) w =
          ((∑ k ∈ S2, reflectOp 5 N k) h₂ - (((S2.card : ℤ) - 2 * (m : ℤ) : ℤ) : ℂ) • h₂) w
        rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hneut_w, hh w hw, hS2card]
    rw [hpoly_agree (q + 1) f f (fun _ _ ↦ rfl) v rfl, ← hS2card,
      sum_involutions_poly_eq_zero S2 (fun k ↦ reflectOp 5 N k)
        (fun k _ ↦ reflectOp_comp_self 5 N k) (fun j _ k _ ↦ reflectOp_comm 5 N j k),
      LinearMap.zero_apply, Pi.zero_apply]
  · have hpres (m : ℕ) : ∀ h : (Fin N → ZMod 5) → ℂ, h ∈ supportedOn (twoLevelSet 5 N p q) →
        ((List.range m).map P₁).prod h ∈ supportedOn (twoLevelSet 5 N p q) := by
      induction m with
      | zero => intro h hh; simpa using hh
      | succ m ihm =>
        intro h hh; rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, mul_apply_eq_comp]
        exact ihm _ (sub_mem (neutralAdjOp_maps_twoLevelSet hh) (Submodule.smul_mem _ _ hh))
    exact (mem_supportedOn_iff.mp (hpres (q + 1) f hf)) v hv

/-- On functions supported in `Σ_{p,1}`, the neutral adjacency operator satisfies `A_0^2 f = f`. -/
theorem neutralAdjOp_sq_eq_self_of_supportedOn_q_one {N p : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p 1)) :
    neutralAdjOp 5 N (neutralAdjOp 5 N f) = f := by
  have h := neutralAdjOp_annihilatingPoly_of_supportedOn hf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.singleton_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_apply_eq_comp,
    LinearMap.sub_apply] at h
  norm_num [LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_add] at h
  exact sub_eq_zero.mp (by linear_combination h)

end Papers.arxiv_2012_11752.C5
