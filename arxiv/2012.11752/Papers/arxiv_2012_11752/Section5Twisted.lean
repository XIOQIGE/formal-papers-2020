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

public import Papers.arxiv_2012_11752.Section5Commutators

/-!
# Twisted Subadjacencies and Reflection Commutators on $\mathcal{C}_5^N$

This module formalizes the coordinate-reflection evaluations of $\widetilde{I}_+ = [A_0, I_+]$ and
its dual $K = [I_-, A_0]$, the commutations of $R_1$ with $E_+$ and $I_+$
($R_1 E_+ = E_+ R_1 + E_+$, $R_1 I_+ = I_+ R_1 - \widetilde{I}_+$,
$(R_1 + A_0) I_+ = I_+ (R_1 + A_0)$), and the twisted neutral-inner commutators
($I_- \widetilde{I}_+ = (R_1 - A_0) + \widetilde{I}_+ I_-$, $K A_0 = A_0 K + I_-$,
$K E_+ = E_+ K$, and $K I_+ = I_+ K + (R_1 - A_0)$) on $\mathcal{C}_5^N$.

## Main declarations

- `Papers.arxiv_2012_11752.C5.twistedIntOuterAdjOp_apply_coords`,
  `intInnerNeutralCommOp_apply_coords`.
- `Papers.arxiv_2012_11752.C5.levelOneReflectOp_extOuterAdjOp`,
  `levelOneReflectOp_extOuterAdjOp_eigen`, `levelOneReflectOp_intOuterAdjOp`,
  `levelOneReflectOp_add_neutralAdjOp_comm_intOuterAdjOp`.
- `Papers.arxiv_2012_11752.C5.intInnerOp_twistedIntOuterAdjOp`,
  `intInnerOp_twistedIntOuterAdjOp_apply_coords`, `intInnerOp_twistedIntOuterAdjOp_of_ker`.
- `Papers.arxiv_2012_11752.C5.intInnerNeutralCommOp_comp_neutralAdjOp`,
  `intInnerNeutralCommOp_comm_extOuterAdjOp`, `intInnerNeutralCommOp_intOuterAdjOp`.

## Source correspondence

`hl_jfaa_2020.tex` (`arXiv:2012.11752`), Section 5:
lines 517–557, Lemma 12; lines 568–580; and lines 583–621,
Theorem 13.

## Formalization Notes

In Lemma 12(ii) (, lines 519, 544–556), at $w \in \Sigma_{p-1,q+1}$
with $d_k(w) = 1$, coordinate $k$ can be the coordinate lowered from level $2$ to level $1$ by
$I_+$, yielding $R_1 (I_+ f) = I_+ (R_1 f) - [A_0, I_+] f$ (`levelOneReflectOp_intOuterAdjOp`) and
$(R_1 + A_0) I_+ = I_+ (R_1 + A_0)$ (`levelOneReflectOp_add_neutralAdjOp_comm_intOuterAdjOp`); see
`README.md#formalization-notes` and `Papers/arxiv_2012_11752/Errata.lean`.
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

/-! ### 1. Coordinate-Reflection Formulas for `I_+~ = [A_0, I_+]` and `K = [I_-, A_0]` -/

private lemma coordReflect_step_add_eq {N : ℕ} (k : Fin N) (v : Fin N → ZMod 5) (s t : ZMod 5) :
    coordReflect k (v + Pi.single k s) + Pi.single k t =
      v + Pi.single k (-2 * v k - s + t) := by
  ext j; by_cases hjk : j = k
  · subst hjk
    simp only [Pi.add_apply, Pi.single_eq_same, coordReflect_apply_same]; ring
  · simp [Pi.single_eq_of_ne hjk, coordReflect_apply_ne hjk]

private lemma coordReflect_add_single_eq {N : ℕ} (k : Fin N) (v : Fin N → ZMod 5) (s : ZMod 5) :
    coordReflect k (v + Pi.single k s) = v + Pi.single k (-2 * v k - s) := by
  simpa only [Pi.single_zero, add_zero] using coordReflect_step_add_eq k v s 0

private lemma coordReflect_add_single_right_eq {N : ℕ} (k : Fin N) (v : Fin N → ZMod 5)
    (t : ZMod 5) : coordReflect k v + Pi.single k t = v + Pi.single k (-2 * v k + t) := by
  simpa only [Pi.single_zero, add_zero, sub_zero] using coordReflect_step_add_eq k v 0 t

private lemma coordReflect_eq_add_single {N : ℕ} (k : Fin N) (v : Fin N → ZMod 5) :
    coordReflect k v = v + Pi.single k (-2 * v k) := by
  simpa only [Pi.single_zero, add_zero, sub_zero] using coordReflect_step_add_eq k v 0 0

private lemma twisted_outer_coord_eval (x : ZMod 5) (g : ZMod 5 → ℂ) :
    ((∑ b₁ : Bool, ∑ b₂ : Bool,
      if (coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b₁) = 2) ∧
         (coordLevel 5 (x + signStep 5 b₁) = 2 ∧
          coordLevel 5 (x + signStep 5 b₁ + signStep 5 b₂) = 1) then
        g (signStep 5 b₁ + signStep 5 b₂) else 0) -
     (∑ b₂ : Bool, ∑ b₁ : Bool,
      if (coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b₂) = 1) ∧
         (coordLevel 5 (x + signStep 5 b₂) = 2 ∧
          coordLevel 5 (x + signStep 5 b₂ + signStep 5 b₁) = 2) then
        g (signStep 5 b₂ + signStep 5 b₁) else 0)) =
    ∑ b : Bool,
      if coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b) = 1 then
        g (-2 * x - signStep 5 b) else 0 := by
  simp_rw [Fintype.sum_bool]
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]
    rw [show signStep 5 true + signStep 5 true = -2 * (2 : ZMod 5) - signStep 5 false
      from by decide]; ring
  · simp +decide only [↓reduceIte]
    rw [show signStep 5 false + signStep 5 false = -2 * (3 : ZMod 5) - signStep 5 true
      from by decide]; ring
  · simp +decide only [↓reduceIte]; ring

/-- Coordinate-reflection evaluation of the twisted internal outer adjacency `I_+~ = [A_0, I_+]`
on `C_5^N`: `(I_+~ f)(w) = ∑_{k : d_k(w) = 2, d_k(w + s) = 1} f(coordReflect k (w + s e_k))`. -/
theorem twistedIntOuterAdjOp_apply_coords (N : ℕ) (f : (Fin N → ZMod 5) → ℂ)
    (w : Fin N → ZMod 5) :
    twistedIntOuterAdjOp N f w =
      ∑ k : Fin N, ∑ b : Bool,
        if coordLevel 5 (w k) = 2 ∧ coordLevel 5 (w k + signStep 5 b) = 1 then
          f (coordReflect k (w + Pi.single k (signStep 5 b)))
        else 0 := by
  simp only [twistedIntOuterAdjOp_apply, neutralAdjOp_apply_coords_c5, intOuterAdjOp_apply]
  rw [two_step_coord_split
      (fun _ x b ↦ coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b) = 2)
      (fun _ x b ↦ coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b) = 1) f w]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have he := twisted_outer_coord_eval (w k) (fun δ ↦ f (w + Pi.single k δ))
  simpa only [coordReflect_add_single_eq] using he

private lemma int_inner_neutral_coord_eval (x : ZMod 5) (g : ZMod 5 → ℂ) :
    ((∑ b₁ : Bool, ∑ b₂ : Bool,
      if (coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b₁) = 2) ∧
         (coordLevel 5 (x + signStep 5 b₁) = 2 ∧
          coordLevel 5 (x + signStep 5 b₁ + signStep 5 b₂) = 2) then
        g (signStep 5 b₁ + signStep 5 b₂) else 0) -
     (∑ b₂ : Bool, ∑ b₁ : Bool,
      if (coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b₂) = 2) ∧
         (coordLevel 5 (x + signStep 5 b₂) = 1 ∧
          coordLevel 5 (x + signStep 5 b₂ + signStep 5 b₁) = 2) then
        g (signStep 5 b₂ + signStep 5 b₁) else 0)) =
    ∑ b : Bool,
      if coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 2 then
        g (-2 * x - signStep 5 b) else 0 := by
  simp_rw [Fintype.sum_bool]
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]
    rw [show signStep 5 true + signStep 5 true = -2 * (1 : ZMod 5) - signStep 5 true
      from by decide]; ring
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]
    rw [show signStep 5 false + signStep 5 false = -2 * (4 : ZMod 5) - signStep 5 false
      from by decide]; ring

/-- Coordinate-reflection evaluation of the dual commutator `K = [I_-, A_0]` on `C_5^N`:
`(K f)(v) = ∑_{k : d_k(v) = 1, d_k(v + s) = 2} f(coordReflect k (v + s e_k))`. -/
theorem intInnerNeutralCommOp_apply_coords (N : ℕ) (f : (Fin N → ZMod 5) → ℂ)
    (v : Fin N → ZMod 5) :
    intInnerNeutralCommOp N f v =
      ∑ k : Fin N, ∑ b : Bool,
        if coordLevel 5 (v k) = 1 ∧ coordLevel 5 (v k + signStep 5 b) = 2 then
          f (coordReflect k (v + Pi.single k (signStep 5 b)))
        else 0 := by
  simp only [intInnerNeutralCommOp_apply, intInnerAdjOp_apply, neutralAdjOp_apply_coords_c5]
  rw [two_step_coord_split
      (fun _ x b ↦ coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 2)
      (fun _ x b ↦ coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b) = 2) f v]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have he := int_inner_neutral_coord_eval (v k) (fun δ ↦ f (v + Pi.single k δ))
  simpa only [coordReflect_add_single_eq] using he

/-! ### 2. Commutation of `R_1` with `E_+` and `I_+` -/

private lemma levelOneReflectOp_eq_double_sum {N : ℕ} (g : (Fin N → ZMod 5) → ℂ)
    (u : Fin N → ZMod 5) :
    levelOneReflectOp N g u = ∑ k : Fin N, ∑ b₁ : Bool,
      if b₁ = true ∧ coordLevel 5 (u k) = 1 then g (coordReflect k u) else 0 := by
  rw [levelOneReflectOp_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool]; simp

private theorem reflect_step_coord_split {N : ℕ} (Q₀ : ZMod 5 → Bool → Prop)
    [∀ x b, Decidable (Q₀ x b)] (f : (Fin N → ZMod 5) → ℂ) (w : Fin N → ZMod 5) :
    (levelOneReflectOp N (fun u ↦ ∑ j : Fin N, ∑ b : Bool,
        if Q₀ (u j) b then f (u + Pi.single j (signStep 5 b)) else 0) w) -
    (∑ j : Fin N, ∑ b : Bool,
      if Q₀ (w j) b then levelOneReflectOp N f (w + Pi.single j (signStep 5 b)) else 0) =
    ∑ k : Fin N,
      ((∑ b : Bool,
        if coordLevel 5 (w k) = 1 ∧ Q₀ (-w k) b then
          f (coordReflect k w + Pi.single k (signStep 5 b)) else 0) -
       (∑ b : Bool,
        if Q₀ (w k) b ∧ coordLevel 5 (w k + signStep 5 b) = 1 then
          f (coordReflect k (w + Pi.single k (signStep 5 b))) else 0)) := by
  simp_rw [levelOneReflectOp_eq_double_sum]
  have h := two_step_local_split
    (fun _ x b₁ ↦ b₁ = true ∧ coordLevel 5 x = 1)
    (fun _ x b₂ ↦ Q₀ x b₂)
    (fun j _ u ↦ coordReflect j u)
    (fun k b₂ u ↦ u + Pi.single k (signStep 5 b₂)) f w
    (fun j k _ hjk ↦ coordReflect_apply_ne hjk.symm w)
    (fun j k b₂ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
    (fun j k _ b₂ hjk ↦ by
      ext i; by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_of_ne hjk]
      · simp [coordReflect_apply_ne hij])
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [true_and, reduceCtorEq, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero,
    coordReflect_apply_same, Pi.add_apply, Pi.single_eq_same]
  congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [true_and, reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero]

private lemma r1_ext_outer_coord_eval (x : ZMod 5) (g : ZMod 5 → ℂ) :
    ((∑ b : Bool,
      if coordLevel 5 x = 1 ∧ (coordLevel 5 (-x) = 1 ∧ coordLevel 5 (-x + signStep 5 b) = 0) then
        g (-2 * x + signStep 5 b) else 0) -
     (∑ b : Bool,
      if (coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 0) ∧
         coordLevel 5 (x + signStep 5 b) = 1 then
        g (-2 * x - signStep 5 b) else 0)) =
    ∑ b : Bool,
      if coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 0 then
        g (signStep 5 b) else 0 := by
  simp_rw [Fintype.sum_bool]
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]
    rw [show -2 * (1 : ZMod 5) + signStep 5 true = signStep 5 false from by decide]; ring
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]
    rw [show -2 * (4 : ZMod 5) + signStep 5 false = signStep 5 true from by decide]; ring

/-- Commutation relation `R_1 E_+ = E_+ R_1 + E_+` (`[R_1, E_+] = E_+`) on `C_5^N`. -/
theorem levelOneReflectOp_extOuterAdjOp (N : ℕ) :
    levelOneReflectOp N ∘ₗ extOuterAdjOp N =
      extOuterAdjOp N ∘ₗ levelOneReflectOp N + extOuterAdjOp N := by
  refine LinearMap.ext fun f ↦ funext fun w ↦ sub_eq_zero.mp ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Pi.add_apply]
  rw [sub_add_eq_sub_sub]
  have hsplit := reflect_step_coord_split
    (fun x b ↦ coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 0) f w
  have hlhs : levelOneReflectOp N (extOuterAdjOp N f) w -
      extOuterAdjOp N (levelOneReflectOp N f) w =
      (levelOneReflectOp N (fun u ↦ ∑ j : Fin N, ∑ b : Bool,
          if coordLevel 5 (u j) = 1 ∧ coordLevel 5 (u j + signStep 5 b) = 0 then
            f (u + Pi.single j (signStep 5 b)) else 0) w) -
      (∑ j : Fin N, ∑ b : Bool,
        if coordLevel 5 (w j) = 1 ∧ coordLevel 5 (w j + signStep 5 b) = 0 then
          levelOneReflectOp N f (w + Pi.single j (signStep 5 b)) else 0) := by
    rw [funext (extOuterAdjOp_apply N f), extOuterAdjOp_apply N (levelOneReflectOp N f) w]
  rw [hlhs, hsplit, extOuterAdjOp_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ sub_eq_zero.mpr ?_
  have he := r1_ext_outer_coord_eval (w k) (fun δ ↦ f (w + Pi.single k δ))
  simpa only [coordReflect_add_single_right_eq, coordReflect_add_single_eq] using he

/-- If `f` is supported in `Σ_{p,q}` and satisfies `R_1 f = lam • f`, then `E_+ f` is supported in
`Σ_{p+1,q}` and satisfies `R_1 (E_+ f) = (lam + 1) • E_+ f`. -/
theorem levelOneReflectOp_extOuterAdjOp_eigen {N p q : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p q)) (hR : levelOneReflectOp N f = lam • f) :
    extOuterAdjOp N f ∈ supportedOn (twoLevelSet 5 N (p + 1) q) ∧
      levelOneReflectOp N (extOuterAdjOp N f) = (lam + 1) • extOuterAdjOp N f := by
  refine ⟨extOuterAdjOp_maps_twoLevelSet hf, ?_⟩
  have hstep := congrArg (fun T ↦ T f) (levelOneReflectOp_extOuterAdjOp N)
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at hstep
  rw [hstep, hR, map_smul, add_smul, one_smul]

/-- Commutation relation `R_1 I_+ = I_+ R_1 - I_+~` (`[R_1, I_+] = -[A_0, I_+]`) on `C_5^N`. -/
theorem levelOneReflectOp_intOuterAdjOp (N : ℕ) :
    levelOneReflectOp N ∘ₗ intOuterAdjOp N =
      intOuterAdjOp N ∘ₗ levelOneReflectOp N - twistedIntOuterAdjOp N := by
  refine LinearMap.ext fun f ↦ funext fun w ↦ sub_eq_zero.mp ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, Pi.sub_apply]
  have harrange : ∀ a b c : ℂ, a - (b - c) = (a - b) + c := fun _ _ _ ↦ by ring
  have hsplit := reflect_step_coord_split
    (fun x b ↦ coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b) = 1) f w
  have hlhs : levelOneReflectOp N (intOuterAdjOp N f) w -
      intOuterAdjOp N (levelOneReflectOp N f) w =
      (levelOneReflectOp N (fun u ↦ ∑ j : Fin N, ∑ b : Bool,
          if coordLevel 5 (u j) = 2 ∧ coordLevel 5 (u j + signStep 5 b) = 1 then
            f (u + Pi.single j (signStep 5 b)) else 0) w) -
      (∑ j : Fin N, ∑ b : Bool,
        if coordLevel 5 (w j) = 2 ∧ coordLevel 5 (w j + signStep 5 b) = 1 then
          levelOneReflectOp N f (w + Pi.single j (signStep 5 b)) else 0) := by
    rw [funext (intOuterAdjOp_apply N f), intOuterAdjOp_apply N (levelOneReflectOp N f) w]
  rw [harrange, hlhs, hsplit, twistedIntOuterAdjOp_apply_coords, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h1 : (∑ b : Bool,
      if coordLevel 5 (w k) = 1 ∧
          (coordLevel 5 (-w k) = 2 ∧ coordLevel 5 (-w k + signStep 5 b) = 1) then
        f (coordReflect k w + Pi.single k (signStep 5 b)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [coordLevel_neg]
    split_ifs with hc
    · exact absurd (hc.1.symm.trans hc.2.1) (by decide)
    · rfl
  have h2 : (∑ b : Bool,
      if (coordLevel 5 (w k) = 2 ∧ coordLevel 5 (w k + signStep 5 b) = 1) ∧
         coordLevel 5 (w k + signStep 5 b) = 1 then
        f (coordReflect k (w + Pi.single k (signStep 5 b))) else 0) =
      ∑ b : Bool,
        if coordLevel 5 (w k) = 2 ∧ coordLevel 5 (w k + signStep 5 b) = 1 then
          f (coordReflect k (w + Pi.single k (signStep 5 b))) else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1; exact propext (and_iff_left_of_imp And.right)
  rw [h1, h2]; ring

/-- The combined reflection sum `R_1 + A_0` commutes with the internal outer subadjacency `I_+`. -/
theorem levelOneReflectOp_add_neutralAdjOp_comm_intOuterAdjOp (N : ℕ) :
    (levelOneReflectOp N + neutralAdjOp 5 N) ∘ₗ intOuterAdjOp N =
      intOuterAdjOp N ∘ₗ (levelOneReflectOp N + neutralAdjOp 5 N) := by
  refine LinearMap.ext fun f ↦ funext fun w ↦ ?_
  have hR := congrArg (fun T ↦ T f w) (levelOneReflectOp_intOuterAdjOp N)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_add, Pi.add_apply,
    Pi.sub_apply, twistedIntOuterAdjOp_apply] at hR ⊢
  linear_combination hR

/-! ### 3. Twisted Neutral-Inner Commutators (`[I_-, I_+~]` and `K = [I_-, A_0]`) -/

private theorem twisted_two_step_coord_split {N : ℕ}
    (P Q : ZMod 5 → Bool → Prop) [∀ x b, Decidable (P x b)] [∀ x b, Decidable (Q x b)]
    (f : (Fin N → ZMod 5) → ℂ) (v : Fin N → ZMod 5) :
    (∑ j : Fin N, ∑ b₁ : Bool, if P (v j) b₁ then
      ∑ k : Fin N, ∑ b₂ : Bool,
        if Q ((v + Pi.single j (signStep 5 b₁) : Fin N → ZMod 5) k) b₂ then
          f (coordReflect k (v + Pi.single j (signStep 5 b₁) + Pi.single k (signStep 5 b₂)))
        else 0 else 0) -
    (∑ k : Fin N, ∑ b₂ : Bool, if Q (v k) b₂ then
      ∑ j : Fin N, ∑ b₁ : Bool,
        if P ((coordReflect k (v + Pi.single k (signStep 5 b₂)) : Fin N → ZMod 5) j) b₁ then
          f (coordReflect k (v + Pi.single k (signStep 5 b₂)) + Pi.single j (signStep 5 b₁))
        else 0 else 0) =
    ∑ k : Fin N,
      ((∑ b₁ : Bool, ∑ b₂ : Bool,
        if P (v k) b₁ ∧ Q (v k + signStep 5 b₁) b₂ then
          f (v + Pi.single k (-2 * v k - (signStep 5 b₁ + signStep 5 b₂))) else 0) -
       (∑ b₂ : Bool, ∑ b₁ : Bool,
        if Q (v k) b₂ ∧ P (-(v k + signStep 5 b₂)) b₁ then
          f (v + Pi.single k (-2 * v k - signStep 5 b₂ + signStep 5 b₁)) else 0)) := by
  have h := two_step_local_split
    (fun _ x b₁ ↦ P x b₁) (fun _ x b₂ ↦ Q x b₂)
    (fun j b₁ u ↦ u + Pi.single j (signStep 5 b₁))
    (fun k b₂ u ↦ coordReflect k (u + Pi.single k (signStep 5 b₂))) f v
    (fun j k b₁ hjk ↦ by simp [Pi.single_eq_of_ne hjk.symm])
    (fun j k b₂ hjk ↦ by simp [coordReflect_apply_ne hjk, Pi.single_eq_of_ne hjk])
    (fun j k b₁ b₂ hjk ↦ by
      ext i; by_cases hik : i = k
      · subst hik; simp [Pi.single_eq_of_ne hjk.symm]
      · simp [coordReflect_apply_ne hik, Pi.single_eq_of_ne hik])
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  · refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    simp only [Pi.add_apply, Pi.single_eq_same, add_assoc, ← Pi.single_add,
      coordReflect_add_single_eq]
  · refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
    simp only [coordReflect_apply_same, Pi.add_apply, Pi.single_eq_same,
      coordReflect_step_add_eq]

private lemma int_inner_twisted_coord_eval (x : ZMod 5) (g : ZMod 5 → ℂ) :
    ((∑ b₁ : Bool, ∑ b₂ : Bool,
      if (coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b₁) = 2) ∧
         (coordLevel 5 (x + signStep 5 b₁) = 2 ∧
          coordLevel 5 (x + signStep 5 b₁ + signStep 5 b₂) = 1) then
        g (-2 * x - (signStep 5 b₁ + signStep 5 b₂)) else 0) -
     (∑ b₂ : Bool, ∑ b₁ : Bool,
      if (coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b₂) = 1) ∧
         (coordLevel 5 (-(x + signStep 5 b₂)) = 1 ∧
          coordLevel 5 (-(x + signStep 5 b₂) + signStep 5 b₁) = 2) then
        g (-2 * x - signStep 5 b₂ + signStep 5 b₁) else 0)) =
    (if coordLevel 5 x = 1 then g (-2 * x) else 0) -
      (if coordLevel 5 x = 2 then g (-2 * x) else 0) := by
  simp_rw [Fintype.sum_bool]
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]
    rw [show -2 * (1 : ZMod 5) - (signStep 5 true + signStep 5 false) = -2 * 1
      from by decide]; ring
  · simp +decide only [↓reduceIte]
    rw [show -2 * (2 : ZMod 5) - signStep 5 false + signStep 5 false = -2 * 2
      from by decide]; ring
  · simp +decide only [↓reduceIte]
    rw [show -2 * (3 : ZMod 5) - signStep 5 true + signStep 5 true = -2 * 3
      from by decide]; ring
  · simp +decide only [↓reduceIte]
    rw [show -2 * (4 : ZMod 5) - (signStep 5 false + signStep 5 true) = -2 * 4
      from by decide]; ring

/-- Twisted commutator identity `I_- I_+~ = (R_1 - A_0) + I_+~ I_-`
(`[I_-, [A_0, I_+]] = R_1 - A_0`) on `C_5^N`. -/
theorem intInnerOp_twistedIntOuterAdjOp (N : ℕ) :
    intInnerAdjOp N ∘ₗ twistedIntOuterAdjOp N =
      (levelOneReflectOp N - neutralAdjOp 5 N) +
      twistedIntOuterAdjOp N ∘ₗ intInnerAdjOp N := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ sub_eq_zero.mp ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply,
    Pi.sub_apply]
  rw [show ∀ a b c : ℂ, a - (b + c) = (a - c) - b from fun _ _ _ ↦ by ring]
  simp only [intInnerAdjOp_apply, twistedIntOuterAdjOp_apply_coords]
  rw [twisted_two_step_coord_split
    (fun x b ↦ coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 2)
    (fun x b ↦ coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b) = 1) f v,
    levelOneReflectOp_apply, neutralAdjOp_apply_c5, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ sub_eq_zero.mpr ?_
  have he := int_inner_twisted_coord_eval (v k) (fun δ ↦ f (v + Pi.single k δ))
  simpa only [← coordReflect_eq_add_single] using he

/-- Pointwise coordinate-reflection form of `(I_- (A_0 I_+ - I_+ A_0) f)(v)` on `C_5^N`:
`(I_- [A_0, I_+] f)(v) = (R_1 f)(v) - (A_0 f)(v)` plus the reflected internal-inner sum
`∑_{ν : d_ν(v)=2, d_ν(v+s)=1} (ρ_ν I_- f)(v + s e_ν)`. -/
theorem intInnerOp_twistedIntOuterAdjOp_apply_coords (N : ℕ) (f : (Fin N → ZMod 5) → ℂ)
    (v : Fin N → ZMod 5) :
    intInnerAdjOp N (neutralAdjOp 5 N (intOuterAdjOp N f) - intOuterAdjOp N (neutralAdjOp 5 N f))
      v =
    (levelOneReflectOp N f v - neutralAdjOp 5 N f v) +
      ∑ ν : Fin N, ∑ b : Bool,
        if coordLevel 5 (v ν) = 2 ∧ coordLevel 5 (v ν + signStep 5 b) = 1 then
          reflectOp 5 N ν (intInnerAdjOp N f) (v + Pi.single ν (signStep 5 b))
        else 0 := by
  have h := congrArg (fun T ↦ T f v) (intInnerOp_twistedIntOuterAdjOp N)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply,
    Pi.sub_apply] at h
  have harg : neutralAdjOp 5 N (intOuterAdjOp N f) - intOuterAdjOp N (neutralAdjOp 5 N f) =
      twistedIntOuterAdjOp N f := by ext u; exact (twistedIntOuterAdjOp_apply N f u).symm
  rw [harg, h, twistedIntOuterAdjOp_apply_coords]
  simp_rw [reflectOp_apply]

/-- When `I_- f = 0`, `I_- (I_+~ f) = (R_1 - A_0) f`. -/
theorem intInnerOp_twistedIntOuterAdjOp_of_ker {N : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hker : intInnerAdjOp N f = 0) :
    intInnerAdjOp N (twistedIntOuterAdjOp N f) =
      (levelOneReflectOp N - neutralAdjOp 5 N) f := by
  have h := congrArg (fun T ↦ T f) (intInnerOp_twistedIntOuterAdjOp N)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, hker, map_zero, add_zero] at h
  exact h

private lemma k_comp_neutral_coord_eval (x : ZMod 5) (g : ZMod 5 → ℂ) :
    ((∑ b₂ : Bool, ∑ b₁ : Bool,
      if (coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b₂) = 2) ∧
         (coordLevel 5 (-(x + signStep 5 b₂)) = 2 ∧
          coordLevel 5 (-(x + signStep 5 b₂) + signStep 5 b₁) = 2) then
        g (-2 * x - signStep 5 b₂ + signStep 5 b₁) else 0) -
     (∑ b₁ : Bool, ∑ b₂ : Bool,
      if (coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b₁) = 2) ∧
         (coordLevel 5 (x + signStep 5 b₁) = 1 ∧
          coordLevel 5 (x + signStep 5 b₁ + signStep 5 b₂) = 2) then
        g (-2 * x - (signStep 5 b₁ + signStep 5 b₂)) else 0)) =
    ∑ b : Bool,
      if coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 2 then
        g (signStep 5 b) else 0 := by
  simp_rw [Fintype.sum_bool]
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]
    rw [show -2 * (1 : ZMod 5) - signStep 5 true + signStep 5 false = signStep 5 true
      from by decide]; ring
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]
    rw [show -2 * (4 : ZMod 5) - signStep 5 false + signStep 5 true = signStep 5 false
      from by decide]; ring

/-- Dual neutral commutator `K A_0 = A_0 K + I_-` (`[K, A_0] = I_-`) for `K = [I_-, A_0]`. -/
theorem intInnerNeutralCommOp_comp_neutralAdjOp (N : ℕ) :
    intInnerNeutralCommOp N ∘ₗ neutralAdjOp 5 N =
      neutralAdjOp 5 N ∘ₗ intInnerNeutralCommOp N + intInnerAdjOp N := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ sub_eq_zero.mp ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Pi.add_apply]
  have hsplit := twisted_two_step_coord_split
    (fun x b ↦ coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b) = 2)
    (fun x b ↦ coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 2) f v
  simp only [intInnerNeutralCommOp_apply_coords, neutralAdjOp_apply_coords_c5,
    intInnerAdjOp_apply]
  have hneg : ∀ a b c : ℂ, a - (b + c) = -((b - a) + c) := fun _ _ _ ↦ by ring
  rw [hneg, hsplit, ← Finset.sum_add_distrib, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have he := k_comp_neutral_coord_eval (v k) (fun δ ↦ f (v + Pi.single k δ))
  linear_combination -he

private lemma k_comm_ext_outer_coord_eval (x : ZMod 5) (g : ZMod 5 → ℂ) :
    ((∑ b₁ : Bool, ∑ b₂ : Bool,
      if (coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b₁) = 0) ∧
         (coordLevel 5 (x + signStep 5 b₁) = 1 ∧
          coordLevel 5 (x + signStep 5 b₁ + signStep 5 b₂) = 2) then
        g (-2 * x - (signStep 5 b₁ + signStep 5 b₂)) else 0) -
     (∑ b₂ : Bool, ∑ b₁ : Bool,
      if (coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b₂) = 2) ∧
         (coordLevel 5 (-(x + signStep 5 b₂)) = 1 ∧
          coordLevel 5 (-(x + signStep 5 b₂) + signStep 5 b₁) = 0) then
        g (-2 * x - signStep 5 b₂ + signStep 5 b₁) else 0)) = 0 := by
  simp_rw [Fintype.sum_bool]
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    simp +decide only [↓reduceIte] <;> ring

/-- Commutation `K E_+ = E_+ K` (`[K, E_+] = 0`) between `K = [I_-, A_0]` and `E_+`. -/
theorem intInnerNeutralCommOp_comm_extOuterAdjOp (N : ℕ) :
    intInnerNeutralCommOp N ∘ₗ extOuterAdjOp N =
      extOuterAdjOp N ∘ₗ intInnerNeutralCommOp N := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ (sub_eq_zero.mp <| neg_eq_zero.mp ?_)
  simp only [LinearMap.comp_apply, intInnerNeutralCommOp_apply_coords, extOuterAdjOp_apply,
    neg_sub]
  rw [twisted_two_step_coord_split
    (fun x b ↦ coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 0)
    (fun x b ↦ coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 2) f v]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have he := k_comm_ext_outer_coord_eval (v k) (fun δ ↦ f (v + Pi.single k δ))
  linear_combination he

private lemma k_int_outer_coord_eval (x : ZMod 5) (g : ZMod 5 → ℂ) :
    ((∑ b₂ : Bool, ∑ b₁ : Bool,
      if (coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b₂) = 2) ∧
         (coordLevel 5 (-(x + signStep 5 b₂)) = 2 ∧
          coordLevel 5 (-(x + signStep 5 b₂) + signStep 5 b₁) = 1) then
        g (-2 * x - signStep 5 b₂ + signStep 5 b₁) else 0) -
     (∑ b₁ : Bool, ∑ b₂ : Bool,
      if (coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b₁) = 1) ∧
         (coordLevel 5 (x + signStep 5 b₁) = 1 ∧
          coordLevel 5 (x + signStep 5 b₁ + signStep 5 b₂) = 2) then
        g (-2 * x - (signStep 5 b₁ + signStep 5 b₂)) else 0)) =
    (if coordLevel 5 x = 1 then g (-2 * x) else 0) -
      (if coordLevel 5 x = 2 then g (-2 * x) else 0) := by
  simp_rw [Fintype.sum_bool]
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
  · simp +decide only [↓reduceIte]; ring
  · simp +decide only [↓reduceIte]
    rw [show -2 * (1 : ZMod 5) - signStep 5 true + signStep 5 true = -2 * 1
      from by decide]; ring
  · simp +decide only [↓reduceIte]
    rw [show -2 * (2 : ZMod 5) - (signStep 5 false + signStep 5 true) = -2 * 2
      from by decide]; ring
  · simp +decide only [↓reduceIte]
    rw [show -2 * (3 : ZMod 5) - (signStep 5 true + signStep 5 false) = -2 * 3
      from by decide]; ring
  · simp +decide only [↓reduceIte]
    rw [show -2 * (4 : ZMod 5) - signStep 5 false + signStep 5 false = -2 * 4
      from by decide]; ring

/-- Dual internal-outer commutator `K I_+ = I_+ K + (R_1 - A_0)` (`[K, I_+] = R_1 - A_0`)
for `K = [I_-, A_0]`. -/
theorem intInnerNeutralCommOp_intOuterAdjOp (N : ℕ) :
    intInnerNeutralCommOp N ∘ₗ intOuterAdjOp N =
      intOuterAdjOp N ∘ₗ intInnerNeutralCommOp N +
      (levelOneReflectOp N - neutralAdjOp 5 N) := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ sub_eq_zero.mp ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply,
    Pi.sub_apply]
  have hsplit := twisted_two_step_coord_split
    (fun x b ↦ coordLevel 5 x = 2 ∧ coordLevel 5 (x + signStep 5 b) = 1)
    (fun x b ↦ coordLevel 5 x = 1 ∧ coordLevel 5 (x + signStep 5 b) = 2) f v
  simp only [intInnerNeutralCommOp_apply_coords, intOuterAdjOp_apply]
  have hneg : ∀ a b c : ℂ, a - (b + c) = -((b - a) + c) := fun _ _ _ ↦ by ring
  rw [hneg, hsplit, levelOneReflectOp_apply, neutralAdjOp_apply_c5, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have he := congrArg (fun z ↦ z) (k_int_outer_coord_eval (v k) (fun δ ↦ f (v + Pi.single k δ)))
  simp only [← coordReflect_eq_add_single] at he
  linear_combination -he

end Papers.arxiv_2012_11752.C5
