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

public import Papers.arxiv_2012_11752.Section5Defs

/-!
# Subadjacency Commutators on $\mathcal{C}_5^N$

This module formalizes the two-step coordinate locality principle (`two_step_local_split`,
`two_step_coord_split`), cross-commutator vanishings ($[E_-, I_+] = [I_-, E_+] = [A_0, E_+] =
[E_-, A_0] = 0$, $C = [E_-, E_+] + [I_-, I_+]$), subadjacency reflection commutations with $\rho_k$,
and the external, internal, and full commutator formulas on $\Sigma_{p,q} \subset \mathcal{C}_5^N$:
$[E_-, E_+] f = (2(N - q) - 3p) f - R_1 f$, $[I_-, I_+] f = (p - q) f$, and
$C f = (2N - 2p - 3q) f - R_1 f$.

## Main declarations

- `Papers.arxiv_2012_11752.C5.two_step_local_split`, `two_step_coord_split`.
- `Papers.arxiv_2012_11752.C5.extInnerAdjOp_comm_intOuterAdjOp`,
  `intInnerAdjOp_comm_extOuterAdjOp`, `neutralAdjOp_comm_extOuterAdjOp`,
  `extInnerAdjOp_comm_neutralAdjOp`, `commOp_eq_ext_add_int`.
- `Papers.arxiv_2012_11752.C5.reflectOp_comm_extOuterAdjOp`, `reflectOp_comm_intOuterAdjOp`,
  `reflectOp_comm_extInnerAdjOp`, `reflectOp_comm_intInnerAdjOp`.
- `Papers.arxiv_2012_11752.C5.commOp_ext_eq_of_supportedOn`, `commOp_int_eq_of_supportedOn`,
  `commOp_eq_of_supportedOn`.

## Source correspondence

`hl_jfaa_2020.tex` (`arXiv:2012.11752`), Section 5:
lines 438–472, Theorem 10, and lines 479–513, Lemma 11.

## Formalization Notes

In Theorem 10 (, lines 458, 461–472): (1) in $[E_-, E_+]$ on
$\Sigma_{p,q}$, the reflection paths through level $0$ belong to $-E_+ E_-$ rather than $+E_- E_+$,
giving $-R_1 f$; (2) in $[I_-, I_+]$ on $\Sigma_{p,q}$, $I_- I_+$ counts the $p$ level-$1$
coordinates while $I_+ I_-$ counts the $q$ level-$2$ coordinates, giving $(p - q) f$ rather than
$0$. Thus $C f = (2N - 2p - 3q) f - R_1 f$; see `README.md#formalization-notes` and
`Papers/arxiv_2012_11752/Errata.lean`.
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

/-! ### 1. Two-Step Coordinate Locality and Diagonal Reduction -/

/-- General two-step coordinate splitting for any two families of single-coordinate updates
`step₁, step₂` that leave off-diagonal coordinates unchanged and commute at distinct indices
`j ≠ k`: all off-diagonal pairs cancel in the commutator difference, leaving only `j = k`. -/
theorem two_step_local_split {N : ℕ}
    (P Q : Fin N → ZMod 5 → Bool → Prop)
    [∀ k x b, Decidable (P k x b)] [∀ k x b, Decidable (Q k x b)]
    (step₁ step₂ : Fin N → Bool → (Fin N → ZMod 5) → (Fin N → ZMod 5))
    (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5)
    (hloc₁ : ∀ (j k : Fin N) (b₁ : Bool), j ≠ k → step₁ j b₁ v k = v k)
    (hloc₂ : ∀ (j k : Fin N) (b₂ : Bool), j ≠ k → step₂ k b₂ v j = v j)
    (hcomm : ∀ (j k : Fin N) (b₁ b₂ : Bool), j ≠ k →
      step₂ k b₂ (step₁ j b₁ v) = step₁ j b₁ (step₂ k b₂ v)) :
    (∑ j : Fin N, ∑ b₁ : Bool, if P j (v j) b₁ then
      ∑ k : Fin N, ∑ b₂ : Bool,
        if Q k (step₁ j b₁ v k) b₂ then f (step₂ k b₂ (step₁ j b₁ v)) else 0 else 0) -
    (∑ k : Fin N, ∑ b₂ : Bool, if Q k (v k) b₂ then
      ∑ j : Fin N, ∑ b₁ : Bool,
        if P j (step₂ k b₂ v j) b₁ then f (step₁ j b₁ (step₂ k b₂ v)) else 0 else 0) =
    ∑ k : Fin N,
      ((∑ b₁ : Bool, ∑ b₂ : Bool,
        if P k (v k) b₁ ∧ Q k (step₁ k b₁ v k) b₂ then
          f (step₂ k b₂ (step₁ k b₁ v)) else 0) -
       (∑ b₂ : Bool, ∑ b₁ : Bool,
        if Q k (v k) b₂ ∧ P k (step₂ k b₂ v k) b₁ then
          f (step₁ k b₁ (step₂ k b₂ v)) else 0)) := by
  have hpush (R S : Fin N → ZMod 5 → Bool → Prop)
      [∀ i x b, Decidable (R i x b)] [∀ i x b, Decidable (S i x b)]
      (st₁ st₂ : Fin N → Bool → (Fin N → ZMod 5) → (Fin N → ZMod 5)) :
      (∑ j : Fin N, ∑ b₁ : Bool, if R j (v j) b₁ then
        ∑ k : Fin N, ∑ b₂ : Bool,
          if S k (st₁ j b₁ v k) b₂ then f (st₂ k b₂ (st₁ j b₁ v)) else 0 else 0) =
      ∑ j : Fin N, ∑ k : Fin N, ∑ b₁ : Bool, ∑ b₂ : Bool,
        if R j (v j) b₁ ∧ S k (st₁ j b₁ v k) b₂ then f (st₂ k b₂ (st₁ j b₁ v)) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦
      (Finset.sum_congr rfl fun b₁ _ ↦ ?_).trans Finset.sum_comm
    split_ifs with hc
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ by simp [hc]
    · simp [hc]
  rw [hpush P Q step₁ step₂, (hpush Q P step₂ step₁).trans Finset.sum_comm,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hoff_sum :
      ∑ k ∈ Finset.univ.erase j,
        ((∑ b₁ : Bool, ∑ b₂ : Bool,
          if P j (v j) b₁ ∧ Q k (step₁ j b₁ v k) b₂ then
            f (step₂ k b₂ (step₁ j b₁ v)) else 0) -
         (∑ b₂ : Bool, ∑ b₁ : Bool,
          if Q k (v k) b₂ ∧ P j (step₂ k b₂ v j) b₁ then
            f (step₁ j b₁ (step₂ k b₂ v)) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [sub_eq_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [hloc₁ j k b₁ hjk, hloc₂ j k b₂ hjk, hcomm j k b₁ b₂ hjk]
    congr 1; exact propext and_comm
  rw [hoff_sum, add_zero]

/-- Two-step coordinate splitting for additive `signStep 5` transitions on `C_5^N`: off-diagonal
step pairs `(j ≠ k)` cancel, reducing a two-step commutator sum to single-coordinate two-step
differences. -/
theorem two_step_coord_split {N : ℕ}
    (P Q : Fin N → ZMod 5 → Bool → Prop)
    [∀ k x b, Decidable (P k x b)] [∀ k x b, Decidable (Q k x b)]
    (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    (∑ j : Fin N, ∑ b₁ : Bool, if P j (v j) b₁ then
      ∑ k : Fin N, ∑ b₂ : Bool,
        if Q k ((v + Pi.single j (signStep 5 b₁) : Fin N → ZMod 5) k) b₂ then
          f (v + Pi.single j (signStep 5 b₁) + Pi.single k (signStep 5 b₂)) else 0 else 0) -
    (∑ k : Fin N, ∑ b₂ : Bool, if Q k (v k) b₂ then
      ∑ j : Fin N, ∑ b₁ : Bool,
        if P j ((v + Pi.single k (signStep 5 b₂) : Fin N → ZMod 5) j) b₁ then
          f (v + Pi.single k (signStep 5 b₂) + Pi.single j (signStep 5 b₁)) else 0 else 0) =
    ∑ k : Fin N,
      ((∑ b₁ : Bool, ∑ b₂ : Bool,
        if P k (v k) b₁ ∧ Q k (v k + signStep 5 b₁) b₂ then
          f (v + Pi.single k (signStep 5 b₁ + signStep 5 b₂)) else 0) -
       (∑ b₂ : Bool, ∑ b₁ : Bool,
        if Q k (v k) b₂ ∧ P k (v k + signStep 5 b₂) b₁ then
          f (v + Pi.single k (signStep 5 b₂ + signStep 5 b₁)) else 0)) := by
  have h := two_step_local_split P Q
    (fun j b u ↦ u + Pi.single j (signStep 5 b))
    (fun k b u ↦ u + Pi.single k (signStep 5 b)) f v
    (fun j k b₁ hjk ↦ by simp [Pi.single_eq_of_ne hjk.symm])
    (fun j k b₂ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
    (fun _ _ _ _ _ ↦ add_right_comm _ _ _)
  simpa only [Pi.add_apply, Pi.single_eq_same, Pi.single_add, add_assoc] using h

/-! ### 2. Cross-Commutator Vanishings and Subadjacency Reflection Commutations -/

private theorem coordStep_comm_of_disjoint {N : ℕ} (a₁ b₁ a₂ b₂ : ℕ)
    (h12 : b₁ ≠ a₂) (h21 : b₂ ≠ a₁) (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    (∑ j : Fin N, ∑ s₁ : Bool,
      if coordLevel 5 (v j) = a₁ ∧ coordLevel 5 (v j + signStep 5 s₁) = b₁ then
        ∑ k : Fin N, ∑ s₂ : Bool,
          if coordLevel 5 ((v + Pi.single j (signStep 5 s₁) : Fin N → ZMod 5) k) = a₂ ∧
             coordLevel 5 ((v + Pi.single j (signStep 5 s₁) : Fin N → ZMod 5) k +
               signStep 5 s₂) = b₂ then
            f (v + Pi.single j (signStep 5 s₁) + Pi.single k (signStep 5 s₂))
          else 0 else 0) -
    (∑ k : Fin N, ∑ s₂ : Bool,
      if coordLevel 5 (v k) = a₂ ∧ coordLevel 5 (v k + signStep 5 s₂) = b₂ then
        ∑ j : Fin N, ∑ s₁ : Bool,
          if coordLevel 5 ((v + Pi.single k (signStep 5 s₂) : Fin N → ZMod 5) j) = a₁ ∧
             coordLevel 5 ((v + Pi.single k (signStep 5 s₂) : Fin N → ZMod 5) j +
               signStep 5 s₁) = b₁ then
            f (v + Pi.single k (signStep 5 s₂) + Pi.single j (signStep 5 s₁))
          else 0 else 0) = 0 := by
  rw [two_step_coord_split
    (fun _ x b ↦ coordLevel 5 x = a₁ ∧ coordLevel 5 (x + signStep 5 b) = b₁)
    (fun _ x b ↦ coordLevel 5 x = a₂ ∧ coordLevel 5 (x + signStep 5 b) = b₂) f v]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hs1 : (∑ s₁ : Bool, ∑ s₂ : Bool,
      if (coordLevel 5 (v k) = a₁ ∧ coordLevel 5 (v k + signStep 5 s₁) = b₁) ∧
         (coordLevel 5 (v k + signStep 5 s₁) = a₂ ∧
          coordLevel 5 (v k + signStep 5 s₁ + signStep 5 s₂) = b₂) then
        f (v + Pi.single k (signStep 5 s₁ + signStep 5 s₂)) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h; · exact absurd (h.1.2.symm.trans h.2.1) h12
      · rfl
  have hs2 : (∑ s₂ : Bool, ∑ s₁ : Bool,
      if (coordLevel 5 (v k) = a₂ ∧ coordLevel 5 (v k + signStep 5 s₂) = b₂) ∧
         (coordLevel 5 (v k + signStep 5 s₂) = a₁ ∧
          coordLevel 5 (v k + signStep 5 s₂ + signStep 5 s₁) = b₁) then
        f (v + Pi.single k (signStep 5 s₂ + signStep 5 s₁)) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h; · exact absurd (h.1.2.symm.trans h.2.1) h21
      · rfl
  rw [hs1, hs2, sub_self]

/-- Cross-commutation `[E_-, I_+] = 0`: the mixed external-inner and internal-outer operators
commute on `C_5^N`. -/
theorem extInnerAdjOp_comm_intOuterAdjOp (N : ℕ) :
    extInnerAdjOp N ∘ₗ intOuterAdjOp N = intOuterAdjOp N ∘ₗ extInnerAdjOp N := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ sub_eq_zero.mp ?_
  simp only [LinearMap.comp_apply, extInnerAdjOp_apply, intOuterAdjOp_apply]
  exact coordStep_comm_of_disjoint 0 1 2 1 (by decide) (by decide) f v

/-- Cross-commutation `[I_-, E_+] = 0`: the mixed internal-inner and external-outer operators
commute on `C_5^N`. -/
theorem intInnerAdjOp_comm_extOuterAdjOp (N : ℕ) :
    intInnerAdjOp N ∘ₗ extOuterAdjOp N = extOuterAdjOp N ∘ₗ intInnerAdjOp N := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ sub_eq_zero.mp ?_
  simp only [LinearMap.comp_apply, intInnerAdjOp_apply, extOuterAdjOp_apply]
  exact coordStep_comm_of_disjoint 1 2 1 0 (by decide) (by decide) f v

/-- The neutral adjacency `A_0` commutes with the external outer subadjacency `E_+`. -/
theorem neutralAdjOp_comm_extOuterAdjOp (N : ℕ) :
    neutralAdjOp 5 N ∘ₗ extOuterAdjOp N = extOuterAdjOp N ∘ₗ neutralAdjOp 5 N := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ sub_eq_zero.mp ?_
  simp only [LinearMap.comp_apply, neutralAdjOp_apply_coords_c5, extOuterAdjOp_apply]
  exact coordStep_comm_of_disjoint 2 2 1 0 (by decide) (by decide) f v

/-- The external inner subadjacency `E_-` commutes with the neutral adjacency `A_0`. -/
theorem extInnerAdjOp_comm_neutralAdjOp (N : ℕ) :
    extInnerAdjOp N ∘ₗ neutralAdjOp 5 N = neutralAdjOp 5 N ∘ₗ extInnerAdjOp N := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ sub_eq_zero.mp ?_
  simp only [LinearMap.comp_apply, extInnerAdjOp_apply, neutralAdjOp_apply_coords_c5]
  exact coordStep_comm_of_disjoint 0 1 2 2 (by decide) (by decide) f v

/-- On `C_5^N`, the full commutator `C = [A_-, A_+]` decomposes into the sum of the diagonal
external commutator `[E_-, E_+]` and internal commutator `[I_-, I_+]`. -/
theorem commOp_eq_ext_add_int (N : ℕ) :
    commOp 5 N =
      (extInnerAdjOp N ∘ₗ extOuterAdjOp N - extOuterAdjOp N ∘ₗ extInnerAdjOp N) +
      (intInnerAdjOp N ∘ₗ intOuterAdjOp N - intOuterAdjOp N ∘ₗ intInnerAdjOp N) := by
  have hc1 : extInnerAdjOp N ∘ₗ intOuterAdjOp N - intOuterAdjOp N ∘ₗ extInnerAdjOp N = 0 :=
    sub_eq_zero.mpr (extInnerAdjOp_comm_intOuterAdjOp N)
  have hc2 : intInnerAdjOp N ∘ₗ extOuterAdjOp N - extOuterAdjOp N ∘ₗ intInnerAdjOp N = 0 :=
    sub_eq_zero.mpr (intInnerAdjOp_comm_extOuterAdjOp N)
  have hexpand : commOp 5 N =
      (extInnerAdjOp N ∘ₗ extOuterAdjOp N - extOuterAdjOp N ∘ₗ extInnerAdjOp N) +
      (intInnerAdjOp N ∘ₗ intOuterAdjOp N - intOuterAdjOp N ∘ₗ intInnerAdjOp N) +
      (extInnerAdjOp N ∘ₗ intOuterAdjOp N - intOuterAdjOp N ∘ₗ extInnerAdjOp N) +
      (intInnerAdjOp N ∘ₗ extOuterAdjOp N - extOuterAdjOp N ∘ₗ intInnerAdjOp N) := by
    refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
    rw [commOp_apply, innerAdjOp_eq_ext_add_int, outerAdjOp_eq_ext_add_int]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add,
      Pi.add_apply, Pi.sub_apply]
    ring
  rw [hexpand, hc1, hc2, add_zero, add_zero]

private theorem reflectOp_comm_coordStepOp {N : ℕ} (a b₀ : ℕ) (k : Fin N)
    (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    (∑ j : Fin N, ∑ b : Bool,
      if coordLevel 5 (coordReflect k v j) = a ∧
         coordLevel 5 (coordReflect k v j + signStep 5 b) = b₀ then
        f (coordReflect k v + Pi.single j (signStep 5 b)) else 0) =
    (∑ j : Fin N, ∑ b : Bool,
      if coordLevel 5 (v j) = a ∧ coordLevel 5 (v j + signStep 5 b) = b₀ then
        f (coordReflect k (v + Pi.single j (signStep 5 b))) else 0) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    have hterm (b : Bool) :
        (if coordLevel 5 (coordReflect j v j) = a ∧
            coordLevel 5 (coordReflect j v j + signStep 5 b) = b₀ then
          f (coordReflect j v + Pi.single j (signStep 5 b)) else 0) =
        (if coordLevel 5 (v j) = a ∧ coordLevel 5 (v j + signStep 5 (!b)) = b₀ then
          f (coordReflect j (v + Pi.single j (signStep 5 (!b)))) else 0) := by
      have hl1 : coordLevel 5 (coordReflect j v j) = coordLevel 5 (v j) := by
        simp [coordLevel_neg]
      have hl2 : coordLevel 5 (coordReflect j v j + signStep 5 b) =
          coordLevel 5 (v j + signStep 5 (!b)) := by
        have hneg : -(v j + signStep 5 (!b)) = coordReflect j v j + signStep 5 b := by
          cases b <;> simp only [Bool.not_true, Bool.not_false, signStep_true, signStep_false,
            coordReflect_apply_same] <;> ring
        rw [← hneg, coordLevel_neg]
      have hpt : coordReflect j v + Pi.single j (signStep 5 b) =
          coordReflect j (v + Pi.single j (signStep 5 (!b))) := by
        ext i; by_cases hij : i = j
        · subst hij; cases b <;> simp only [Bool.not_true, Bool.not_false, signStep_true,
            signStep_false, Pi.add_apply, Pi.single_eq_same, coordReflect_apply_same] <;> ring
        · simp [Pi.single_eq_of_ne hij, coordReflect_apply_ne hij]
      rw [hl1, hl2, hpt]
    rw [Fintype.sum_bool, Fintype.sum_bool, hterm true, hterm false, Bool.not_true, Bool.not_false,
      add_comm]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hpt : coordReflect k v + Pi.single j (signStep 5 b) =
        coordReflect k (v + Pi.single j (signStep 5 b)) := by
      ext i; by_cases hik : i = k
      · subst hik; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · simp [coordReflect_apply_ne hik]
    simp only [coordReflect_apply_ne hjk, hpt]

/-- Coordinate reflection `ρ_k` commutes with the external outer subadjacency `E_+`. -/
theorem reflectOp_comm_extOuterAdjOp (N : ℕ) (k : Fin N) :
    reflectOp 5 N k ∘ₗ extOuterAdjOp N = extOuterAdjOp N ∘ₗ reflectOp 5 N k := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_apply, extOuterAdjOp_apply]
  exact reflectOp_comm_coordStepOp 1 0 k f v

/-- Coordinate reflection `ρ_k` commutes with the internal outer subadjacency `I_+`. -/
theorem reflectOp_comm_intOuterAdjOp (N : ℕ) (k : Fin N) :
    reflectOp 5 N k ∘ₗ intOuterAdjOp N = intOuterAdjOp N ∘ₗ reflectOp 5 N k := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_apply, intOuterAdjOp_apply]
  exact reflectOp_comm_coordStepOp 2 1 k f v

/-- Coordinate reflection `ρ_k` commutes with the external inner subadjacency `E_-`. -/
theorem reflectOp_comm_extInnerAdjOp (N : ℕ) (k : Fin N) :
    reflectOp 5 N k ∘ₗ extInnerAdjOp N = extInnerAdjOp N ∘ₗ reflectOp 5 N k := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_apply, extInnerAdjOp_apply]
  exact reflectOp_comm_coordStepOp 0 1 k f v

/-- Coordinate reflection `ρ_k` commutes with the internal inner subadjacency `I_-`. -/
theorem reflectOp_comm_intInnerAdjOp (N : ℕ) (k : Fin N) :
    reflectOp 5 N k ∘ₗ intInnerAdjOp N = intInnerAdjOp N ∘ₗ reflectOp 5 N k := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_apply, intInnerAdjOp_apply]
  exact reflectOp_comm_coordStepOp 1 2 k f v

/-! ### 3. Diagonal External and Internal Commutators and Full Commutator on `Σ_{p,q}` -/

private lemma add_single_neg_two_mul_eq_coordReflect {N : ℕ} (k : Fin N) (v : Fin N → ZMod 5) :
    v + Pi.single k (-2 * v k) = coordReflect k v := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp only [Pi.add_apply, Pi.single_eq_same, coordReflect_apply_same]; ring
  · simp [Pi.single_eq_of_ne hjk, coordReflect_apply_ne hjk]

private lemma ext_coord_eval (x : ZMod 5) (g : ZMod 5 → ℂ) :
    ((∑ b₁ : Bool, ∑ b₂ : Bool,
      if (coordLevel 5 x = 0 ∧ coordLevel 5 (x + signStep 5 b₁) = 1) ∧
         (coordLevel 5 (x + signStep 5 b₁) = 1 ∧
          coordLevel 5 (x + signStep 5 b₁ + signStep 5 b₂) = 0) then
        g (signStep 5 b₁ + signStep 5 b₂) else 0) -
     (∑ b₂ : Bool, ∑ b₁ : Bool,
      if (coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b₂) = 0) ∧
         (coordLevel 5 (x + signStep 5 b₂) = 0 ∧
          coordLevel 5 (x + signStep 5 b₂ + signStep 5 b₁) = 1) then
        g (signStep 5 b₂ + signStep 5 b₁) else 0)) =
    if coordLevel 5 x = 0 then 2 * g 0
    else if coordLevel 5 x = 1 then -g 0 - g (-2 * x)
    else 0 := by
  simp_rw [Fintype.sum_bool]
  have s01 : signStep 5 false + signStep 5 true = 0 := by decide
  have s10 : signStep 5 true + signStep 5 false = 0 := by decide
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
  · simp +decide only [↓reduceIte]; rw [s01, s10]; ring
  · simp +decide only [↓reduceIte]
    rw [show signStep 5 false + signStep 5 false = -2 * (1 : ZMod 5) from by decide, s01]; ring
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]
    rw [s10, show signStep 5 true + signStep 5 true = -2 * (4 : ZMod 5) from by decide]; ring

private lemma int_coord_eval (x : ZMod 5) (g : ZMod 5 → ℂ) :
    ((∑ b₁ : Bool, ∑ b₂ : Bool,
      if (coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b₁) = 2) ∧
         (coordLevel 5 (x + signStep 5 b₁) = 2 ∧
          coordLevel 5 (x + signStep 5 b₁ + signStep 5 b₂) = 1) then
        g (signStep 5 b₁ + signStep 5 b₂) else 0) -
     (∑ b₂ : Bool, ∑ b₁ : Bool,
      if (coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b₂) = 1) ∧
         (coordLevel 5 (x + signStep 5 b₂) = 1 ∧
          coordLevel 5 (x + signStep 5 b₂ + signStep 5 b₁) = 2) then
        g (signStep 5 b₂ + signStep 5 b₁) else 0)) =
    if coordLevel 5 x = 1 then g 0
    else if coordLevel 5 x = 2 then -g 0
    else 0 := by
  simp_rw [Fintype.sum_bool]
  have s01 : signStep 5 false + signStep 5 true = 0 := by decide
  have s10 : signStep 5 true + signStep 5 false = 0 := by decide
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]; rw [s10]; ring
  · simp +decide only [↓reduceIte]; rw [s01]; ring
  · simp +decide only [↓reduceIte]; rw [s10]; ring
  · simp +decide only [↓reduceIte]; rw [s01]; ring

/-- External commutator formula on `Σ_{p,q}`: for `f` supported in `Σ_{p,q}`,
`[E_-, E_+] f = (2(N - q) - 3p) f - R_1 f`. -/
theorem commOp_ext_eq_of_supportedOn {N p q : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    (extInnerAdjOp N ∘ₗ extOuterAdjOp N - extOuterAdjOp N ∘ₗ extInnerAdjOp N) f =
      (((2 * ((N : ℤ) - (q : ℤ)) - 3 * (p : ℤ) : ℤ) : ℂ) • f) - levelOneReflectOp N f := by
  ext v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    extInnerAdjOp_apply, extOuterAdjOp_apply]
  rw [two_step_coord_split
    (fun _ x b ↦ coordLevel 5 x = 0 ∧ coordLevel 5 (x + signStep 5 b) = 1)
    (fun _ x b ↦ coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 0) f v]
  have hcoord (k : Fin N) :
      ((∑ b₁ : Bool, ∑ b₂ : Bool,
        if (coordLevel 5 (v k) = 0 ∧ coordLevel 5 (v k + signStep 5 b₁) = 1) ∧
           (coordLevel 5 (v k + signStep 5 b₁) = 1 ∧
            coordLevel 5 (v k + signStep 5 b₁ + signStep 5 b₂) = 0) then
          f (v + Pi.single k (signStep 5 b₁ + signStep 5 b₂)) else 0) -
       (∑ b₂ : Bool, ∑ b₁ : Bool,
        if (coordLevel 5 (v k) = 1 ∧ coordLevel 5 (v k + signStep 5 b₂) = 0) ∧
           (coordLevel 5 (v k + signStep 5 b₂) = 0 ∧
            coordLevel 5 (v k + signStep 5 b₂ + signStep 5 b₁) = 1) then
          f (v + Pi.single k (signStep 5 b₂ + signStep 5 b₁)) else 0)) =
      if coordLevel 5 (v k) = 0 then 2 * f v
      else if coordLevel 5 (v k) = 1 then -f v - f (coordReflect k v)
      else 0 := by
    have he := ext_coord_eval (v k) (fun δ ↦ f (v + Pi.single k δ))
    simpa only [Pi.single_zero, add_zero, add_single_neg_two_mul_eq_coordReflect] using he
  simp_rw [hcoord]
  by_cases hv : v ∈ twoLevelSet 5 N p q
  · rw [levelOneReflectOp_apply]
    rw [mem_twoLevelSet_iff] at hv
    let S0 := Finset.univ.filter fun k ↦ coordLevel 5 (v k) = 0
    let S1 := Finset.univ.filter fun k ↦ coordLevel 5 (v k) = 1
    let S2 := Finset.univ.filter fun k ↦ coordLevel 5 (v k) = 2
    have hsumcard : S0.card + S1.card + S2.card = N := by
      have hu : S0 ∪ S1 ∪ S2 = Finset.univ := by
        ext k; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rcases zmod5_cases (v k) with hk | hk | hk | hk | hk <;> rw [hk] <;> decide
      have d12 : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have d123 : Disjoint (S0 ∪ S1) S2 := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at h1 h2
        rcases h1 with h | h <;> omega
      have hc := Finset.card_union_of_disjoint d123
      rw [Finset.card_union_of_disjoint d12, hu, Finset.card_univ, Fintype.card_fin] at hc
      exact hc.symm
    have hc1 : S1.card = p := hv.1
    have hc2 : S2.card = q := hv.2
    have hc0 : S0.card = N - (p + q) := by omega
    have hle : p + q ≤ N := by omega
    have hsum :
        (∑ k : Fin N,
          if coordLevel 5 (v k) = 0 then 2 * f v
          else if coordLevel 5 (v k) = 1 then -f v - f (coordReflect k v)
          else 0) =
        (∑ _k ∈ S0, 2 * f v) + (∑ k ∈ S1, (-f v - f (coordReflect k v))) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases zmod5_cases (v k) with hk | hk | hk | hk | hk <;> rw [hk] <;>
        simp +decide only [↓reduceIte] <;> ring
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, hc0, hc1]
    dsimp only [S1]
    push_cast [hle]
    ring
  · have hfv0 : f v = 0 := (mem_supportedOn_iff.mp hf) v hv
    have hr0 : levelOneReflectOp N f v = 0 :=
      (mem_supportedOn_iff.mp (levelOneReflectOp_maps_twoLevelSet hf)) v hv
    have hlhs0 :
        (∑ k : Fin N,
          if coordLevel 5 (v k) = 0 then 2 * f v
          else if coordLevel 5 (v k) = 1 then -f v - f (coordReflect k v)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have href0 : f (coordReflect k v) = 0 := by
        refine (mem_supportedOn_iff.mp hf) _ fun hv2 ↦ hv ?_
        rw [mem_twoLevelSet_iff] at hv2 ⊢
        have hl (ℓ : ℕ) : (Finset.univ.filter fun j ↦ coordLevel 5 (coordReflect k v j) = ℓ) =
            Finset.univ.filter fun j ↦ coordLevel 5 (v j) = ℓ := by
          ext j; by_cases hjk : j = k <;> simp [hjk, coordLevel_neg]
        rwa [hl 1, hl 2] at hv2
      split_ifs <;> simp [hfv0, href0]
    rw [hlhs0, hfv0, hr0, mul_zero, sub_zero]

/-- Internal commutator formula on `Σ_{p,q}`: for `f` supported in `Σ_{p,q}`,
`[I_-, I_+] f = (p - q) f`. -/
theorem commOp_int_eq_of_supportedOn {N p q : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    (intInnerAdjOp N ∘ₗ intOuterAdjOp N - intOuterAdjOp N ∘ₗ intInnerAdjOp N) f =
      (((p : ℤ) - (q : ℤ) : ℤ) : ℂ) • f := by
  ext v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    intInnerAdjOp_apply, intOuterAdjOp_apply]
  rw [two_step_coord_split
    (fun _ x b ↦ coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 2)
    (fun _ x b ↦ coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b) = 1) f v]
  have hcoord (k : Fin N) :
      ((∑ b₁ : Bool, ∑ b₂ : Bool,
        if (coordLevel 5 (v k) = 1 ∧ coordLevel 5 (v k + signStep 5 b₁) = 2) ∧
           (coordLevel 5 (v k + signStep 5 b₁) = 2 ∧
            coordLevel 5 (v k + signStep 5 b₁ + signStep 5 b₂) = 1) then
          f (v + Pi.single k (signStep 5 b₁ + signStep 5 b₂)) else 0) -
       (∑ b₂ : Bool, ∑ b₁ : Bool,
        if (coordLevel 5 (v k) = 2 ∧ coordLevel 5 (v k + signStep 5 b₂) = 1) ∧
           (coordLevel 5 (v k + signStep 5 b₂) = 1 ∧
            coordLevel 5 (v k + signStep 5 b₂ + signStep 5 b₁) = 2) then
          f (v + Pi.single k (signStep 5 b₂ + signStep 5 b₁)) else 0)) =
      if coordLevel 5 (v k) = 1 then f v
      else if coordLevel 5 (v k) = 2 then -f v
      else 0 := by
    have he := int_coord_eval (v k) (fun δ ↦ f (v + Pi.single k δ))
    simpa only [Pi.single_zero, add_zero] using he
  simp_rw [hcoord]
  by_cases hv : v ∈ twoLevelSet 5 N p q
  · rw [mem_twoLevelSet_iff] at hv
    let S1 := Finset.univ.filter fun k ↦ coordLevel 5 (v k) = 1
    let S2 := Finset.univ.filter fun k ↦ coordLevel 5 (v k) = 2
    have hsum :
        (∑ k : Fin N,
          if coordLevel 5 (v k) = 1 then f v
          else if coordLevel 5 (v k) = 2 then -f v
          else 0) =
        (∑ _k ∈ S1, f v) + ∑ _k ∈ S2, (-f v) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases zmod5_cases (v k) with hk | hk | hk | hk | hk <;> rw [hk] <;>
        simp +decide only [↓reduceIte] <;> ring
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, hv.1, hv.2]
    push_cast
    ring
  · have hfv0 : f v = 0 := (mem_supportedOn_iff.mp hf) v hv
    simp [hfv0]

/-- Full commutator formula on `Σ_{p,q}` on `C_5^N`: for `f` supported in `Σ_{p,q}`,
`C f = [A_-, A_+] f = (2N - 2p - 3q) f - R_1 f`. -/
theorem commOp_eq_of_supportedOn {N p q : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) :
    commOp 5 N f =
      (((2 * (N : ℤ) - 2 * (p : ℤ) - 3 * (q : ℤ) : ℤ) : ℂ) • f) - levelOneReflectOp N f := by
  rw [commOp_eq_ext_add_int, LinearMap.add_apply,
    commOp_ext_eq_of_supportedOn hf, commOp_int_eq_of_supportedOn hf]
  ext v
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

end Papers.arxiv_2012_11752.C5
