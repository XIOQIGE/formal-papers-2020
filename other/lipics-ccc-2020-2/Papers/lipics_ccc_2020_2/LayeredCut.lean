module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prerona Chatterjee, Mrinal Kumar, Adrian
   She, Ben Lee Volk, "A Quadratic Lower Bound for Algebraic Branching Programs",
   lipics-ccc-2020-2, DOI: https://doi.org/10.4230/LIPIcs.CCC.2020.2. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.lipics_ccc_2020_2.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer Cutting and Depth Reduction for Layered and Multilayered ABPs

This module formalizes Section 3.2 (Lemma 13, Claim 14, Lemma 15, and Claim 16) of Chatterjee,
Kumar, She, and Volk (*A Quadratic Lower Bound for Algebraic Branching Programs*, LIPIcs CCC 2020,
`doi:10.4230/LIPIcs.CCC.2020.2`).

## Main definitions

* `Papers.lipics_ccc_2020_2.MultilayeredABP.internalLayerWidth`: total number of strictly
  internal vertices at `0`-indexed layer `j` across all component layered ABPs.

## Main results

* `Papers.lipics_ccc_2020_2.claim_14_last` and `claim_14_first` (Claim 14): removing a
  penultimate (or second) layer whose incident outer edge labels are all scalar constants.
* `Papers.lipics_ccc_2020_2.lemma_13` (Lemma 13): cutting a layered ABP at an internal layer `ℓ`
  into a multilayered ABP of depth `≤ max (ℓ + 1) (d - ℓ)` and size `≤ |A|` up to `width ℓ`
  zero-constant-term product error terms and a constant shift.
* `Papers.lipics_ccc_2020_2.lemma_15_at_layer`, `lemma_15`, and `lemma_15_open_interval`
  (Lemma 15): cutting a multilayered ABP at a thin middle layer to reduce its depth to
  `≤ 2d / 3` (sharp window for `d ≥ 5`) or `≤ 2d / 3 + 1` (open interval `(d / 3, 2d / 3)`).
* `Papers.lipics_ccc_2020_2.claim_16` (Claim 16): single depth-reduction step preserving the
  power-sum + product-error + low-degree-remainder form with `0.005 * n^2 / (Δ * d)` new products.
-/

public section

namespace Papers.lipics_ccc_2020_2

/-! ### 1. Private congruence and reversal helpers for `LayeredABP` -/

section Helpers

variable {F σ : Type*} [CommSemiring F]

private theorem numLayers_eq_succ (A : LayeredABP F σ) :
    A.numLayers = A.numEdgeLayers + 1 := rfl

private theorem polyTo_eq_of_eq (A : LayeredABP F σ) {i j : Fin (A.numEdgeLayers + 1)}
    (hij : i = j) (u : Fin (A.width i)) (v : Fin (A.width j)) (huv : u.val = v.val) :
    A.polyTo i u = A.polyTo j v := by
  subst hij
  congr 1
  exact Fin.ext huv

private theorem polyFrom_eq_of_eq (A : LayeredABP F σ) {i j : Fin (A.numEdgeLayers + 1)}
    (hij : i = j) (u : Fin (A.width i)) (v : Fin (A.width j)) (huv : u.val = v.val) :
    A.polyFrom i u = A.polyFrom j v := by
  subst hij
  congr 1
  exact Fin.ext huv

private theorem weight_eq_of_eq (A : LayeredABP F σ) {i j : Fin A.numEdgeLayers}
    (hij : i = j) (u₁ : Fin (A.width i.castSucc)) (v₁ : Fin (A.width i.succ))
    (u₂ : Fin (A.width j.castSucc)) (v₂ : Fin (A.width j.succ))
    (hu : u₁.val = u₂.val) (hv : v₁.val = v₂.val) :
    A.weight i u₁ v₁ = A.weight j u₂ v₂ := by
  subst hij
  congr 1
  · exact Fin.ext hu
  · exact Fin.ext hv

private theorem toMvPolynomial_eq_polyTo_last (A : LayeredABP F σ) :
    A.toMvPolynomial =
      A.polyTo (Fin.last A.numEdgeLayers) ⟨0, by rw [A.width_end]; exact Nat.zero_lt_one⟩ := by
  rw [A.toMvPolynomial_eq_sum_layer (Fin.last A.numEdgeLayers)]
  have hcard := A.width_end
  rw [Finset.sum_eq_single ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩]
  · rw [A.polyFrom_last, mul_one]
  · intro b _ hb
    exact absurd (Fin.ext (by have := b.isLt; omega)) hb
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Reversing all layers and edges of a layered ABP preserves size, degree, and polynomial. -/
private noncomputable abbrev reverseABP (A : LayeredABP F σ) : LayeredABP F σ :=
  { numEdgeLayers := A.numEdgeLayers
    hpos := A.hpos
    width := fun i => A.width i.rev
    width_start := by simp [A.width_end]
    width_end := by simp [A.width_start]
    weight := fun i u v =>
      A.weight i.rev
        (v.cast (congrArg A.width (Fin.rev_succ i)))
        (u.cast (congrArg A.width (Fin.rev_castSucc i))) }

private theorem size_reverseABP (A : LayeredABP F σ) : (reverseABP A).size = A.size := by
  rw [LayeredABP.size_eq_sum, LayeredABP.size_eq_sum]
  exact Equiv.sum_comp Fin.revPerm A.width

private theorem hasDegLe_reverseABP {A : LayeredABP F σ} {Δ : ℕ} (hΔ : A.HasDegLe Δ) :
    (reverseABP A).HasDegLe Δ := by
  rw [LayeredABP.hasDegLe_iff] at hΔ ⊢
  intro i u v
  exact hΔ i.rev _ _

private theorem polyTo_reverseABP (A : LayeredABP F σ) (i : Fin (A.numEdgeLayers + 1))
    (u : Fin ((reverseABP A).width i)) :
    (reverseABP A).polyTo i u = A.polyFrom i.rev u := by
  induction i using Fin.induction with
  | zero =>
    rw [LayeredABP.polyTo_zero]
    have h0 : A.polyFrom (0 : Fin (A.numEdgeLayers + 1)).rev u =
        A.polyFrom (Fin.last A.numEdgeLayers)
          (u.cast (congrArg A.width (Fin.rev_zero A.numEdgeLayers))) :=
      polyFrom_eq_of_eq A (Fin.rev_zero A.numEdgeLayers) u _ rfl
    rw [h0, LayeredABP.polyFrom_last]
  | succ i ih =>
    rw [LayeredABP.polyTo_succ]
    have hsucc := polyFrom_eq_of_eq A (Fin.rev_succ i) u
      (u.cast (congrArg A.width (Fin.rev_succ i))) rfl
    rw [hsucc, LayeredABP.polyFrom_castSucc]
    refine Finset.sum_equiv (finCongr (congrArg A.width (Fin.rev_castSucc i)))
      (fun _ => by simp) (fun w _ => ?_)
    rw [ih w, mul_comm]
    have hcast := polyFrom_eq_of_eq A (Fin.rev_castSucc i) w
      (w.cast (congrArg A.width (Fin.rev_castSucc i))) rfl
    rw [hcast]
    rfl

private theorem toMvPolynomial_reverseABP (A : LayeredABP F σ) :
    (reverseABP A).toMvPolynomial = A.toMvPolynomial := by
  rw [toMvPolynomial_eq_polyTo_last, polyTo_reverseABP, LayeredABP.toMvPolynomial_eq_polyFrom_zero]
  exact polyFrom_eq_of_eq A (Fin.rev_last _) _ _ rfl

end Helpers

/-! ### 2. Claim 14: Removing a scalar outer layer -/

section Claim14

variable {F σ : Type*} [CommSemiring F]

private def contractLastWidth (M : LayeredABP F σ) (i : Fin ((M.numEdgeLayers - 1) + 1)) : ℕ :=
  if h : i.val < M.numEdgeLayers - 1 then M.width ⟨i.val, by omega⟩
  else M.width (Fin.last M.numEdgeLayers)

private noncomputable abbrev contractLastLayer (M : LayeredABP F σ) (hk : 2 ≤ M.numEdgeLayers) :
    LayeredABP F σ :=
  { numEdgeLayers := M.numEdgeLayers - 1
    hpos := by omega
    width := contractLastWidth M
    width_start := by
      have h0 : (0 : Fin ((M.numEdgeLayers - 1) + 1)).val < M.numEdgeLayers - 1 := by simp; omega
      simp only [contractLastWidth, h0, ↓reduceDIte]
      exact M.width_start
    width_end := by
      have hlast : ¬ (Fin.last (M.numEdgeLayers - 1)).val < M.numEdgeLayers - 1 := by simp
      simp only [contractLastWidth, hlast, ↓reduceDIte]
      exact M.width_end
    weight := fun i u v =>
      let u' : Fin (M.width (⟨i.val, by omega⟩ : Fin M.numEdgeLayers).castSucc) :=
        u.cast (by simp [contractLastWidth, i.isLt])
      if h : i.val + 1 < M.numEdgeLayers - 1 then
        let v' : Fin (M.width (⟨i.val, by omega⟩ : Fin M.numEdgeLayers).succ) :=
          v.cast (by simp [contractLastWidth, h])
        M.weight ⟨i.val, by omega⟩ u' v'
      else
        let iLast : Fin M.numEdgeLayers := ⟨M.numEdgeLayers - 1, by omega⟩
        let v' : Fin (M.width iLast.succ) :=
          v.cast (by
            simp only [contractLastWidth, Fin.val_succ, h, ↓reduceDIte]
            exact congrArg M.width (Fin.ext (by simp [iLast]; omega)))
        ∑ w : Fin (M.width iLast.castSucc),
          M.weight ⟨i.val, by omega⟩ u'
            (w.cast (congrArg M.width (Fin.ext (by simp [iLast]; omega)))) *
          M.weight iLast w v' }

private theorem totalDegree_sum_le {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ F) {d : ℕ}
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem hasDegLe_contractLastLayer {M : LayeredABP F σ} (hk : 2 ≤ M.numEdgeLayers)
    {Δ : ℕ} (hΔ : M.HasDegLe Δ)
    (hscalar : ∀ u v, ∃ c : F,
      M.weight ⟨M.numEdgeLayers - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) Nat.zero_lt_one⟩ u v =
        MvPolynomial.C c) :
    (contractLastLayer M hk).HasDegLe Δ := by
  rw [LayeredABP.hasDegLe_iff] at hΔ ⊢
  intro i u v
  dsimp only [contractLastLayer]
  split_ifs with h
  · exact hΔ _ _ _
  · refine totalDegree_sum_le _ _ fun w _ => ?_
    obtain ⟨c, hc⟩ := hscalar w _
    rw [hc]
    calc (M.weight _ _ _ * MvPolynomial.C c).totalDegree
        ≤ (M.weight _ _ _).totalDegree + (MvPolynomial.C c).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ Δ + 0 := Nat.add_le_add (hΔ _ _ _) (by simp)
      _ = Δ := Nat.add_zero Δ

private theorem size_contractLastLayer (M : LayeredABP F σ) (hk : 2 ≤ M.numEdgeLayers) :
    (contractLastLayer M hk).size + M.width ⟨M.numEdgeLayers - 1, by omega⟩ = M.size := by
  rw [LayeredABP.size_eq_sum, LayeredABP.size_eq_sum]
  rw [Fin.sum_univ_castSucc (n := M.numEdgeLayers - 1)]
  rw [Fin.sum_univ_castSucc (n := M.numEdgeLayers)]
  have h1 : (∑ i : Fin (M.numEdgeLayers - 1), (contractLastLayer M hk).width i.castSucc) =
      ∑ i : Fin (M.numEdgeLayers - 1), M.width ⟨i.val, by omega⟩ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [contractLastWidth, i.isLt]
  have h2 : (contractLastLayer M hk).width (Fin.last (M.numEdgeLayers - 1)) =
      M.width (Fin.last M.numEdgeLayers) := by
    simp [contractLastWidth]
  have h3 : (∑ i : Fin M.numEdgeLayers, M.width i.castSucc) =
      (∑ i : Fin (M.numEdgeLayers - 1), M.width ⟨i.val, by omega⟩) +
        M.width ⟨M.numEdgeLayers - 1, by omega⟩ := by
    have heq : M.numEdgeLayers = (M.numEdgeLayers - 1) + 1 := by omega
    rw [← Equiv.sum_comp (finCongr heq).symm]
    rw [Fin.sum_univ_castSucc]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => congrArg M.width (Fin.ext rfl))
      (congrArg M.width (Fin.ext (by simp)))
  rw [h1, h2, h3]
  omega

private theorem polyTo_contractLastLayer_lt (M : LayeredABP F σ) (hk : 2 ≤ M.numEdgeLayers)
    (i : Fin ((M.numEdgeLayers - 1) + 1)) (hi : i.val < M.numEdgeLayers - 1)
    (u : Fin ((contractLastLayer M hk).width i)) :
    (contractLastLayer M hk).polyTo i u =
      M.polyTo ⟨i.val, by omega⟩
        (u.cast (by simp only [contractLastWidth, hi, ↓reduceDIte])) := by
  induction i using Fin.induction with
  | zero =>
    rw [LayeredABP.polyTo_zero]
    symm
    exact (polyTo_eq_of_eq M (Fin.ext rfl) _
      (u.cast (by simp only [contractLastWidth, hi, ↓reduceDIte])) rfl).trans
      (LayeredABP.polyTo_zero M _)
  | succ i ih =>
    rw [LayeredABP.polyTo_succ]
    have hi' : i.castSucc.val < M.numEdgeLayers - 1 := i.isLt
    have hsucc : (⟨i.succ.val, by omega⟩ : Fin (M.numEdgeLayers + 1)) =
        (⟨i.val, by omega⟩ : Fin M.numEdgeLayers).succ := Fin.ext rfl
    have hpt := polyTo_eq_of_eq M hsucc
      (u.cast (by simp only [contractLastWidth, hi, ↓reduceDIte]))
      (u.cast (by simp only [contractLastWidth, hi, ↓reduceDIte]; rfl)) rfl
    rw [hpt, LayeredABP.polyTo_succ]
    refine Finset.sum_equiv
      (finCongr (by simp only [contractLastWidth, hi', ↓reduceDIte]; rfl :
        (contractLastLayer M hk).width i.castSucc =
          M.width (⟨i.val, by omega⟩ : Fin M.numEdgeLayers).castSucc))
      (fun _ => by simp) (fun w _ => ?_)
    rw [ih hi' w]
    have hlt : i.val + 1 < M.numEdgeLayers - 1 := hi
    dsimp only [contractLastLayer]
    simp only [hlt, ↓reduceDIte]
    congr 1

private theorem toMvPolynomial_contractLastLayer (M : LayeredABP F σ) (hk : 2 ≤ M.numEdgeLayers) :
    (contractLastLayer M hk).toMvPolynomial = M.toMvPolynomial := by
  rw [toMvPolynomial_eq_polyTo_last, toMvPolynomial_eq_polyTo_last]
  set M' := contractLastLayer M hk
  let iPrev : Fin (M.numEdgeLayers - 1) := ⟨M.numEdgeLayers - 2, by omega⟩
  let iPrevM : Fin M.numEdgeLayers := ⟨M.numEdgeLayers - 2, by omega⟩
  let iLast : Fin M.numEdgeLayers := ⟨M.numEdgeLayers - 1, by omega⟩
  have hlastM' : Fin.last M'.numEdgeLayers = iPrev.succ :=
    Fin.ext (by simp [M', iPrev]; omega)
  have hlastM : Fin.last M.numEdgeLayers = iLast.succ := Fin.ext (by simp [iLast]; omega)
  let v0' : Fin (M'.width iPrev.succ) := ⟨0, by rw [← hlastM', M'.width_end]; omega⟩
  let v0 : Fin (M.width iLast.succ) := ⟨0, by rw [← hlastM, M.width_end]; omega⟩
  rw [polyTo_eq_of_eq M' hlastM' _ v0' rfl, polyTo_eq_of_eq M hlastM _ v0 rfl]
  rw [LayeredABP.polyTo_succ M' iPrev v0', LayeredABP.polyTo_succ M iLast v0]
  have hnot : ¬ (iPrev.val + 1 < M.numEdgeLayers - 1) := by simp [iPrev]; omega
  have hlastCast : iLast.castSucc = iPrevM.succ := Fin.ext (by simp [iLast, iPrevM]; omega)
  have hiPrevLt : iPrev.castSucc.val < M.numEdgeLayers - 1 := iPrev.isLt
  have hwEqPrev : M'.width iPrev.castSucc = M.width iPrevM.castSucc := by
    simp only [M', contractLastWidth, hiPrevLt, ↓reduceDIte]
    exact congrArg M.width (Fin.ext rfl)
  have hlhs :
      (∑ u : Fin (M'.width iPrev.castSucc), M'.polyTo iPrev.castSucc u * M'.weight iPrev u v0') =
      ∑ u : Fin (M.width iPrevM.castSucc),
        M.polyTo iPrevM.castSucc u *
          ∑ w : Fin (M.width iLast.castSucc),
            M.weight iPrevM u (w.cast (congrArg M.width hlastCast)) * M.weight iLast w v0 := by
    refine Finset.sum_equiv (finCongr hwEqPrev) (fun _ => by simp) (fun u _ => ?_)
    have hpt := polyTo_contractLastLayer_lt M hk iPrev.castSucc hiPrevLt u
    rw [hpt]
    have heq1 : M.polyTo ⟨iPrev.castSucc.val, by omega⟩
        (u.cast (by dsimp only [M']; simp only [contractLastWidth, hiPrevLt, ↓reduceDIte])) =
        M.polyTo iPrevM.castSucc (u.cast hwEqPrev) := polyTo_eq_of_eq M (Fin.ext rfl) _ _ rfl
    rw [heq1]
    congr 1
    dsimp only [M', contractLastLayer]
    simp only [hnot, ↓reduceDIte]
    refine Finset.sum_congr rfl fun w _ =>
      congrArg₂ (· * ·)
        (weight_eq_of_eq M (Fin.ext rfl) _ _ _ _ rfl rfl)
        (weight_eq_of_eq M (Fin.ext rfl) _ _ _ _ rfl rfl)
  rw [hlhs]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hptw := polyTo_eq_of_eq M hlastCast w (w.cast (congrArg M.width hlastCast)) rfl
  rw [hptw, LayeredABP.polyTo_succ M iPrevM, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- **Claim 14 (last layer)**: If all edge labels between the penultimate layer and the end vertex
of a layered ABP `M` are scalar constants, the penultimate layer can be removed while preserving
the computed polynomial and edge-degree bound `Δ`. -/
theorem claim_14_last {M : LayeredABP F σ} {Δ : ℕ}
    (hk : 2 ≤ M.numEdgeLayers) (hΔ : M.HasDegLe Δ)
    (hscalar : ∀ u v, ∃ c : F,
      M.weight ⟨M.numEdgeLayers - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) Nat.zero_lt_one⟩ u v =
        MvPolynomial.C c) :
    ∃ M' : LayeredABP F σ,
      M'.numLayers = M.numLayers - 1 ∧
      M'.HasDegLe Δ ∧
      M'.size + M.width ⟨M.numEdgeLayers - 1, by omega⟩ = M.size ∧
      M'.toMvPolynomial = M.toMvPolynomial := by
  refine ⟨contractLastLayer M hk, ?_, hasDegLe_contractLastLayer hk hΔ hscalar,
    size_contractLastLayer M hk, toMvPolynomial_contractLastLayer M hk⟩
  rw [numLayers_eq_succ, numLayers_eq_succ]
  change (M.numEdgeLayers - 1) + 1 = (M.numEdgeLayers + 1) - 1
  omega

/-- **Claim 14 (first layer)**: If all edge labels between the start vertex and layer `1` of a
layered ABP `M` are scalar constants, layer `1` can be removed while preserving the computed
polynomial and edge-degree bound `Δ`. -/
theorem claim_14_first {M : LayeredABP F σ} {Δ : ℕ}
    (hk : 2 ≤ M.numEdgeLayers) (hΔ : M.HasDegLe Δ)
    (hscalar : ∀ u v, ∃ c : F,
      M.weight ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ u v = MvPolynomial.C c) :
    ∃ M' : LayeredABP F σ,
      M'.numLayers = M.numLayers - 1 ∧
      M'.HasDegLe Δ ∧
      M'.size + M.width ⟨1, by omega⟩ = M.size ∧
      M'.toMvPolynomial = M.toMvPolynomial := by
  have hscRev : ∀ u v, ∃ c : F,
      (reverseABP M).weight ⟨M.numEdgeLayers - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) Nat.zero_lt_one⟩ u v =
        MvPolynomial.C c := by
    intro u v
    have hrev : (⟨M.numEdgeLayers - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) Nat.zero_lt_one⟩ :
        Fin M.numEdgeLayers).rev = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ :=
      Fin.ext (by simp; omega)
    have hw : (reverseABP M).weight
        ⟨M.numEdgeLayers - 1,
          Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) Nat.zero_lt_one⟩ u v =
        M.weight ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩
          (v.cast (congrArg M.width (Fin.ext (by simp; omega))))
          (u.cast (congrArg M.width (Fin.ext (by simp; omega)))) :=
      weight_eq_of_eq M hrev _ _ _ _ rfl rfl
    rw [hw]
    exact hscalar _ _
  obtain ⟨M', hlayers, hM'Δ, hM'size, hM'poly⟩ :=
    claim_14_last (M := reverseABP M) hk (hasDegLe_reverseABP hΔ) hscRev
  refine ⟨M', hlayers, hM'Δ, ?_, hM'poly.trans (toMvPolynomial_reverseABP M)⟩
  have hw1 : (reverseABP M).width
      ⟨(reverseABP M).numEdgeLayers - 1,
        by change M.numEdgeLayers - 1 < M.numEdgeLayers + 1; omega⟩ =
      M.width ⟨1, by omega⟩ := by
    dsimp only [reverseABP]
    congr 1
    ext
    simp
    omega
  rw [hw1, size_reverseABP] at hM'size
  exact hM'size

end Claim14

/-! ### 3. Lemma 13: Cutting a layered ABP at an internal layer -/

section Lemma13

private def prefixWidth {F σ : Type*} [CommSemiring F]
    (A : LayeredABP F σ) (ℓ : Fin (A.numEdgeLayers + 1)) (i : Fin ((ℓ.val + 1) + 1)) : ℕ :=
  if h : i.val ≤ ℓ.val then A.width ⟨i.val, by omega⟩ else 1

private noncomputable abbrev prefixScalarABP {F σ : Type*} [CommSemiring F]
    (A : LayeredABP F σ) (ℓ : Fin (A.numEdgeLayers + 1))
    (hℓ1 : 1 ≤ ℓ.val) (hℓ2 : ℓ.val + 1 ≤ A.numEdgeLayers)
    (c : Fin (A.width ℓ) → F) : LayeredABP F σ :=
  { numEdgeLayers := ℓ.val + 1
    hpos := by omega
    width := prefixWidth A ℓ
    width_start := by
      simp only [prefixWidth, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
      exact A.width_start
    width_end := by
      have h : ¬ (Fin.last (ℓ.val + 1)).val ≤ ℓ.val := by simp
      simp only [prefixWidth, h, ↓reduceDIte]
    weight := fun i u v =>
      if h : i.val < ℓ.val then
        let u' : Fin (A.width (⟨i.val, by omega⟩ : Fin A.numEdgeLayers).castSucc) :=
          u.cast (by simp [prefixWidth, le_of_lt h])
        let v' : Fin (A.width (⟨i.val, by omega⟩ : Fin A.numEdgeLayers).succ) :=
          v.cast (by simp [prefixWidth, Nat.succ_le_of_lt h])
        A.weight ⟨i.val, by omega⟩ u' v'
      else
        let u' : Fin (A.width ℓ) :=
          u.cast (by
            have hi : i.val = ℓ.val := by omega
            have hle : i.castSucc.val ≤ ℓ.val := by simp [hi]
            simp only [prefixWidth, hle, ↓reduceDIte]
            exact congrArg A.width (Fin.ext hi))
        MvPolynomial.C (c u') }

private theorem hasDegLe_prefixScalarABP {F σ : Type*} [CommSemiring F]
    {A : LayeredABP F σ} {Δ : ℕ} (hΔ : A.HasDegLe Δ)
    (ℓ : Fin (A.numEdgeLayers + 1)) (hℓ1 : 1 ≤ ℓ.val) (hℓ2 : ℓ.val + 1 ≤ A.numEdgeLayers)
    (c : Fin (A.width ℓ) → F) :
    (prefixScalarABP A ℓ hℓ1 hℓ2 c).HasDegLe Δ := by
  rw [LayeredABP.hasDegLe_iff] at hΔ ⊢
  intro i u v
  dsimp only [prefixScalarABP]
  split_ifs with h
  · exact hΔ _ _ _
  · simp

private theorem polyTo_prefixScalarABP_le {F σ : Type*} [CommSemiring F]
    (A : LayeredABP F σ) (ℓ : Fin (A.numEdgeLayers + 1))
    (hℓ1 : 1 ≤ ℓ.val) (hℓ2 : ℓ.val + 1 ≤ A.numEdgeLayers)
    (c : Fin (A.width ℓ) → F)
    (i : Fin ((ℓ.val + 1) + 1)) (hi : i.val ≤ ℓ.val)
    (u : Fin ((prefixScalarABP A ℓ hℓ1 hℓ2 c).width i)) :
    (prefixScalarABP A ℓ hℓ1 hℓ2 c).polyTo i u =
      A.polyTo ⟨i.val, by omega⟩
        (u.cast (by simp only [prefixWidth, hi, ↓reduceDIte])) := by
  induction i using Fin.induction with
  | zero =>
    rw [LayeredABP.polyTo_zero]
    symm
    exact (polyTo_eq_of_eq A (Fin.ext rfl) _
      (u.cast (by simp only [prefixWidth, hi, ↓reduceDIte])) rfl).trans
      (LayeredABP.polyTo_zero A _)
  | succ i ih =>
    rw [LayeredABP.polyTo_succ]
    have hi' : i.castSucc.val ≤ ℓ.val := by simp; omega
    have hlt : i.val < ℓ.val := by simp at hi; omega
    have hsucc : (⟨i.succ.val, by omega⟩ : Fin (A.numEdgeLayers + 1)) =
        (⟨i.val, by omega⟩ : Fin A.numEdgeLayers).succ := Fin.ext rfl
    have hpt := polyTo_eq_of_eq A hsucc
      (u.cast (by simp only [prefixWidth, hi, ↓reduceDIte]))
      (u.cast (by simp only [prefixWidth, hi, ↓reduceDIte]; rfl)) rfl
    rw [hpt, LayeredABP.polyTo_succ]
    refine Finset.sum_equiv
      (finCongr (by simp only [prefixWidth, hi', ↓reduceDIte]; rfl :
        (prefixScalarABP A ℓ hℓ1 hℓ2 c).width i.castSucc =
          A.width (⟨i.val, by omega⟩ : Fin A.numEdgeLayers).castSucc))
      (fun _ => by simp) (fun w _ => ?_)
    rw [ih hi' w]
    dsimp only [prefixScalarABP]
    simp only [hlt, ↓reduceDIte]
    congr 1

private theorem toMvPolynomial_prefixScalarABP {F σ : Type*} [CommSemiring F]
    (A : LayeredABP F σ) (ℓ : Fin (A.numEdgeLayers + 1))
    (hℓ1 : 1 ≤ ℓ.val) (hℓ2 : ℓ.val + 1 ≤ A.numEdgeLayers)
    (c : Fin (A.width ℓ) → F) :
    (prefixScalarABP A ℓ hℓ1 hℓ2 c).toMvPolynomial =
      ∑ u : Fin (A.width ℓ), A.polyTo ℓ u * MvPolynomial.C (c u) := by
  set B := prefixScalarABP A ℓ hℓ1 hℓ2 c
  rw [toMvPolynomial_eq_polyTo_last]
  let iLast : Fin (ℓ.val + 1) := Fin.last ℓ.val
  have hlast : Fin.last B.numEdgeLayers = iLast.succ := Fin.ext (by simp [B, iLast])
  let v0 : Fin (B.width iLast.succ) := ⟨0, by rw [← hlast, B.width_end]; omega⟩
  rw [polyTo_eq_of_eq B hlast _ v0 rfl, LayeredABP.polyTo_succ]
  have hle : iLast.castSucc.val ≤ ℓ.val := by simp [iLast]
  have hwEq : B.width iLast.castSucc = A.width ℓ := by
    simp only [B, prefixWidth, hle, ↓reduceDIte]
    exact congrArg A.width (Fin.ext (by simp [iLast]))
  refine Finset.sum_equiv (finCongr hwEq) (fun _ => by simp) (fun u _ => ?_)
  rw [polyTo_prefixScalarABP_le A ℓ hℓ1 hℓ2 c iLast.castSucc hle u]
  have hnot : ¬ (iLast.val < ℓ.val) := by simp [iLast]
  dsimp only [B, prefixScalarABP]
  simp only [hnot, ↓reduceDIte]
  exact congrArg₂ (· * ·)
    (polyTo_eq_of_eq A (Fin.ext (by simp [iLast])) _ _ rfl)
    (congrArg MvPolynomial.C (congrArg c (Fin.ext rfl)))

private theorem size_prefixScalarABP {F σ : Type*} [CommSemiring F]
    (A : LayeredABP F σ) (ℓ : Fin (A.numEdgeLayers + 1))
    (hℓ1 : 1 ≤ ℓ.val) (hℓ2 : ℓ.val + 1 ≤ A.numEdgeLayers)
    (c : Fin (A.width ℓ) → F) :
    (prefixScalarABP A ℓ hℓ1 hℓ2 c).size =
      (∑ j ∈ Finset.Icc 0 ℓ.val,
        if h : j < A.numEdgeLayers + 1 then A.width ⟨j, h⟩ else 0) + 1 := by
  rw [LayeredABP.size_eq_sum, Fin.sum_univ_castSucc]
  have hlast : (prefixScalarABP A ℓ hℓ1 hℓ2 c).width (Fin.last (ℓ.val + 1)) = 1 :=
    (prefixScalarABP A ℓ hℓ1 hℓ2 c).width_end
  rw [hlast]
  congr 1
  let w : ℕ → ℕ := fun j => if h : j < A.numEdgeLayers + 1 then A.width ⟨j, h⟩ else 0
  have h1 : (∑ i : Fin (ℓ.val + 1), (prefixScalarABP A ℓ hℓ1 hℓ2 c).width i.castSucc) =
      ∑ i : Fin (ℓ.val + 1), w i.val := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.castSucc.val ≤ ℓ.val := Nat.le_of_lt_succ i.isLt
    have hiA : i.val < A.numEdgeLayers + 1 := by omega
    simp only [prefixWidth, w, hi, hiA, ↓reduceDIte]
    rfl
  rw [h1, Fin.sum_univ_eq_sum_range]
  congr 1
  ext x
  simp

private theorem contract_prefixScalarABP {F σ : Type*} [CommSemiring F]
    {A : LayeredABP F σ} {Δ : ℕ} (hΔ : A.HasDegLe Δ)
    (ℓ : Fin (A.numEdgeLayers + 1)) (hℓ1 : 1 ≤ ℓ.val) (hℓ2 : ℓ.val + 1 ≤ A.numEdgeLayers)
    (c : Fin (A.width ℓ) → F) :
    ∃ B' : LayeredABP F σ,
      B'.numLayers = ℓ.val + 1 ∧
      B'.HasDegLe Δ ∧
      B'.size + A.width ℓ =
        (∑ j ∈ Finset.Icc 0 ℓ.val,
          if h : j < A.numEdgeLayers + 1 then A.width ⟨j, h⟩ else 0) + 1 ∧
      B'.toMvPolynomial = ∑ u : Fin (A.width ℓ), A.polyTo ℓ u * MvPolynomial.C (c u) := by
  set B := prefixScalarABP A ℓ hℓ1 hℓ2 c
  have hkB : 2 ≤ B.numEdgeLayers := by simp [B]; omega
  have hscB : ∀ u v, ∃ a : F,
      B.weight ⟨B.numEdgeLayers - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hkB) Nat.zero_lt_one⟩ u v =
        MvPolynomial.C a := by
    intro u v
    dsimp only [B, prefixScalarABP]
    have hnot : ¬ (ℓ.val + 1 - 1 < ℓ.val) := by omega
    simp only [hnot, ↓reduceDIte]
    exact ⟨_, rfl⟩
  obtain ⟨B', hlayers, hB'Δ, hB'size, hB'poly⟩ :=
    claim_14_last hkB (hasDegLe_prefixScalarABP hΔ ℓ hℓ1 hℓ2 c) hscB
  refine ⟨B', ?_, hB'Δ, ?_, hB'poly.trans (toMvPolynomial_prefixScalarABP A ℓ hℓ1 hℓ2 c)⟩
  · change B'.numLayers = (ℓ.val + 1 + 1) - 1 at hlayers
    omega
  · have hwℓ : B.width ⟨B.numEdgeLayers - 1, by omega⟩ = A.width ℓ := by
      have hle : (⟨B.numEdgeLayers - 1, by omega⟩ : Fin (B.numEdgeLayers + 1)).val ≤ ℓ.val := by
        simp [B]
      simp only [B, prefixWidth, hle, ↓reduceDIte]
      exact congrArg A.width (Fin.ext (by simp))
    rw [hwℓ, size_prefixScalarABP] at hB'size
    exact hB'size

/-- **Lemma 13**: Cutting a layered ABP `A` of edge degree `≤ Δ` at a strictly internal layer `ℓ`
yields a multilayered ABP `A'` with `≤ max (ℓ + 1) (A.numLayers - ℓ)` layers and size `≤ A.size`
(in fact `A'.size + A.width ℓ = A.size`) computing
`A.toMvPolynomial - ∑ u, P u * Q u + ∑ u, C (α u * β u)`. -/
theorem lemma_13 {F σ : Type*} [CommRing F]
    (A : LayeredABP F σ) {Δ : ℕ} (hΔ : A.HasDegLe Δ)
    (ℓ : Fin (A.numEdgeLayers + 1)) (hℓ1 : 1 ≤ ℓ.val) (hℓ2 : ℓ.val + 1 ≤ A.numEdgeLayers) :
    let α : Fin (A.width ℓ) → F := fun u => MvPolynomial.constantCoeff (A.polyTo ℓ u)
    let β : Fin (A.width ℓ) → F := fun u => MvPolynomial.constantCoeff (A.polyFrom ℓ u)
    let P : Fin (A.width ℓ) → MvPolynomial σ F := fun u => A.polyTo ℓ u - MvPolynomial.C (α u)
    let Q : Fin (A.width ℓ) → MvPolynomial σ F := fun u => A.polyFrom ℓ u - MvPolynomial.C (β u)
    ∃ A' : MultilayeredABP F σ,
      A'.HasDegLe Δ ∧
      A'.numLayers ≤ max (ℓ.val + 1) (A.numLayers - ℓ.val) ∧
      A'.size + A.width ℓ ≤ A.size ∧
      A'.toMvPolynomial =
        A.toMvPolynomial - (∑ u : Fin (A.width ℓ), P u * Q u) +
          ∑ u : Fin (A.width ℓ), MvPolynomial.C (α u * β u) := by
  intro α β P Q
  obtain ⟨B', hB'layers, hB'Δ, hB'size, hB'poly⟩ :=
    contract_prefixScalarABP hΔ ℓ hℓ1 hℓ2 β
  have hℓrevVal : ℓ.rev.val = A.numEdgeLayers - ℓ.val := by
    rw [Fin.val_rev]
    omega
  have hℓrev1 : 1 ≤ ℓ.rev.val := by omega
  have hℓrev2 : ℓ.rev.val + 1 ≤ (reverseABP A).numEdgeLayers := by
    change ℓ.rev.val + 1 ≤ A.numEdgeLayers
    omega
  let αRev : Fin ((reverseABP A).width ℓ.rev) → F :=
    fun u => α (u.cast (congrArg A.width (Fin.rev_rev ℓ)))
  obtain ⟨C', hC'layers, hC'Δ, hC'size, hC'poly⟩ :=
    contract_prefixScalarABP (hasDegLe_reverseABP hΔ) ℓ.rev hℓrev1 hℓrev2 αRev
  let A' : MultilayeredABP F σ :=
    (MultilayeredABP.ofLayered B').add (MultilayeredABP.ofLayered C')
  refine ⟨A', ?_, ?_, ?_, ?_⟩
  · exact MultilayeredABP.hasDegLe_add
      (MultilayeredABP.hasDegLe_ofLayered hB'Δ) (MultilayeredABP.hasDegLe_ofLayered hC'Δ)
  · dsimp only [A']
    rw [MultilayeredABP.numLayers_add, MultilayeredABP.numLayers_ofLayered,
      MultilayeredABP.numLayers_ofLayered, hB'layers, hC'layers, hℓrevVal, numLayers_eq_succ]
    omega
  · have hA'size : A'.size + 2 = B'.size + C'.size := by
      simpa [A', MultilayeredABP.size_ofLayered] using
        MultilayeredABP.size_add (MultilayeredABP.ofLayered B') (MultilayeredABP.ofLayered C')
    have hwRev : (reverseABP A).width ℓ.rev = A.width ℓ := by simp
    rw [hwRev] at hC'size
    let w : ℕ → ℕ := fun j => if h : j < A.numEdgeLayers + 1 then A.width ⟨j, h⟩ else 0
    change B'.size + A.width ℓ = (∑ j ∈ Finset.Icc 0 ℓ.val, w j) + 1 at hB'size
    have hsumC : (∑ j ∈ Finset.Icc 0 ℓ.rev.val,
        if h : j < (reverseABP A).numEdgeLayers + 1 then (reverseABP A).width ⟨j, h⟩ else 0) =
        ∑ k ∈ Finset.Icc ℓ.val A.numEdgeLayers, w k := by
      refine Finset.sum_bij (fun j _ => A.numEdgeLayers - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨A.numEdgeLayers - k, ?_, by omega⟩
        rw [Finset.mem_Icc]
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hj1 : j < A.numEdgeLayers + 1 := by omega
        have hj2 : A.numEdgeLayers - j < A.numEdgeLayers + 1 := by omega
        simp only [w, hj1, hj2, ↓reduceDIte]
        exact congrArg A.width (Fin.ext (by rw [Fin.val_rev]; simp))
    have hsumA : A.size = ∑ j ∈ Finset.Icc 0 A.numEdgeLayers, w j := by
      rw [LayeredABP.size_eq_sum]
      have h1 : (∑ i : Fin (A.numEdgeLayers + 1), A.width i) =
          ∑ i : Fin (A.numEdgeLayers + 1), w i.val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.val < A.numEdgeLayers + 1 := i.isLt
        simp only [w, hi, ↓reduceDIte]
      rw [h1, Fin.sum_univ_eq_sum_range]
      congr 1
      ext x
      simp
    have hsplit : (∑ j ∈ Finset.Icc 0 ℓ.val, w j) + (∑ k ∈ Finset.Icc ℓ.val A.numEdgeLayers, w k) =
        A.size + A.width ℓ := by
      have hdisj : Disjoint (Finset.Icc 0 ℓ.val) (Finset.Ioc ℓ.val A.numEdgeLayers) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1
        rw [Finset.mem_Ioc] at hx2
        omega
      have hunion : Finset.Icc 0 ℓ.val ∪ Finset.Ioc ℓ.val A.numEdgeLayers =
          Finset.Icc 0 A.numEdgeLayers := by
        ext x
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      have hIcc : Finset.Icc ℓ.val A.numEdgeLayers =
          insert ℓ.val (Finset.Ioc ℓ.val A.numEdgeLayers) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
        omega
      have hnotmem : ℓ.val ∉ Finset.Ioc ℓ.val A.numEdgeLayers := by simp
      rw [hIcc, Finset.sum_insert hnotmem, hsumA, ← hunion, Finset.sum_union hdisj]
      have hwℓ : w ℓ.val = A.width ℓ := by
        have hlt : ℓ.val < A.numEdgeLayers + 1 := ℓ.isLt
        simp only [w, hlt, ↓reduceDIte]
      rw [hwℓ]
      omega
    rw [hsumC] at hC'size
    omega
  · have hC'poly' : C'.toMvPolynomial =
        ∑ u : Fin (A.width ℓ), MvPolynomial.C (α u) * A.polyFrom ℓ u := by
      rw [hC'poly]
      refine Finset.sum_equiv (finCongr (by simp : (reverseABP A).width ℓ.rev = A.width ℓ))
        (fun _ => by simp) (fun u _ => ?_)
      rw [polyTo_reverseABP, mul_comm]
      congr 1
      exact polyFrom_eq_of_eq A (Fin.rev_rev ℓ) u _ rfl
    simp only [A', MultilayeredABP.toMvPolynomial_add, MultilayeredABP.toMvPolynomial_ofLayered,
      hB'poly, hC'poly']
    rw [A.toMvPolynomial_eq_sum_layer ℓ, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [P, Q, map_mul]
    ring

end Lemma13

/-! ### 4. Internal layer width for `MultilayeredABP` -/

namespace MultilayeredABP

section InternalWidth

variable {F σ : Type*} [CommSemiring F]

/-- Total number of strictly internal vertices at `0`-indexed layer `j` across all component
layered ABPs (`0` for components where `j` is not strictly between `0` and `numLayers - 1`). -/
def internalLayerWidth (M : MultilayeredABP F σ) (j : ℕ) : ℕ :=
  (M.components.map fun A =>
    if h : 1 ≤ j ∧ j + 1 < A.numLayers then A.width ⟨j, Nat.lt_of_succ_lt h.2⟩ else 0).sum

theorem internalLayerWidth_eq (M : MultilayeredABP F σ) (j : ℕ) :
    M.internalLayerWidth j =
      (M.components.map fun A =>
        if h : 1 ≤ j ∧ j + 1 < A.numLayers then A.width ⟨j, Nat.lt_of_succ_lt h.2⟩ else 0).sum := by
  rfl

theorem internalLayerWidth_le_layerWidth (M : MultilayeredABP F σ) (j : ℕ) :
    M.internalLayerWidth j ≤ M.layerWidth j := by
  rw [internalLayerWidth_eq, layerWidth_eq]
  rcases M with ⟨cs⟩
  induction cs with
  | nil => simp
  | cons A cs ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact Nat.zero_le _
    · exact le_rfl

private theorem sum_internal_single (A : LayeredABP F σ) (S : Finset ℕ) :
    (∑ j ∈ S, if h : 1 ≤ j ∧ j + 1 < A.numLayers then A.width ⟨j, Nat.lt_of_succ_lt h.2⟩ else 0) ≤
      A.size - 2 := by
  let f : ℕ → ℕ := fun j =>
    if h : 1 ≤ j ∧ j + 1 < A.numLayers then A.width ⟨j, Nat.lt_of_succ_lt h.2⟩ else 0
  have hsub : ∑ j ∈ S, f j ≤ ∑ j ∈ Finset.Ico 1 A.numEdgeLayers, f j := by
    have hinter : ∑ j ∈ S ∩ Finset.Ico 1 A.numEdgeLayers, f j = ∑ j ∈ S, f j := by
      refine Finset.sum_subset Finset.inter_subset_left fun j hjS hjnot => ?_
      have hj : j ∉ Finset.Ico 1 A.numEdgeLayers := fun h => hjnot (Finset.mem_inter.mpr ⟨hjS, h⟩)
      simp only [Finset.mem_Ico, not_and, not_lt] at hj
      have hnot : ¬ (1 ≤ j ∧ j + 1 < A.numLayers) := by
        rw [numLayers_eq_succ]
        omega
      simp [f, hnot]
    rw [← hinter]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  refine le_trans hsub ?_
  have hAsize : A.size =
      A.width 0 + (∑ j ∈ Finset.Ico 1 A.numEdgeLayers, f j) +
        A.width (Fin.last A.numEdgeLayers) := by
    let w : ℕ → ℕ := fun j => if h : j < A.numEdgeLayers + 1 then A.width ⟨j, h⟩ else 0
    have hsum : A.size = ∑ j ∈ Finset.range (A.numEdgeLayers + 1), w j := by
      rw [LayeredABP.size_eq_sum]
      have h1 : (∑ i : Fin (A.numEdgeLayers + 1), A.width i) =
          ∑ i : Fin (A.numEdgeLayers + 1), w i.val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.val < A.numEdgeLayers + 1 := i.isLt
        simp only [w, hi, ↓reduceDIte]
      rw [h1, Fin.sum_univ_eq_sum_range]
    rw [hsum, Finset.sum_range_succ]
    have hlast : w A.numEdgeLayers = A.width (Fin.last A.numEdgeLayers) := by
      simp [w, Fin.last]
    rw [hlast]
    congr 1
    have hpos : 0 < A.numEdgeLayers := A.hpos
    have hsplit : Finset.range A.numEdgeLayers = insert 0 (Finset.Ico 1 A.numEdgeLayers) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0not : 0 ∉ Finset.Ico 1 A.numEdgeLayers := by simp
    rw [hsplit, Finset.sum_insert h0not]
    have h0 : w 0 = A.width 0 := by simp [w]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hcond : 1 ≤ j ∧ j + 1 < A.numLayers := by rw [numLayers_eq_succ]; omega
    have hjlt : j < A.numEdgeLayers + 1 := by omega
    simp only [w, f, hjlt, hcond.1, hcond.2, and_self, ↓reduceDIte]
  rw [A.width_start, A.width_end] at hAsize
  omega

theorem sum_internalLayerWidth_le_size_sub_two (M : MultilayeredABP F σ) (S : Finset ℕ) :
    ∑ j ∈ S, M.internalLayerWidth j ≤ M.size - 2 := by
  rw [M.size_eq, Nat.add_sub_cancel_left]
  rcases M with ⟨cs⟩
  induction cs with
  | nil => simp [internalLayerWidth]
  | cons A cs ih =>
    simp only [internalLayerWidth, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    exact Nat.add_le_add (sum_internal_single A S) ih

end InternalWidth

end MultilayeredABP

/-! ### 5. Lemma 15: Depth reduction for multilayered ABPs -/

section Lemma15

private theorem lemma_15_aux {F σ : Type*} [CommRing F]
    (cs : List (LayeredABP F σ)) {Δ D j₀ : ℕ}
    (hΔ : ∀ A ∈ cs, A.HasDegLe Δ)
    (hD : ∀ A ∈ cs, A.numLayers ≤ D)
    (hj1 : 1 ≤ j₀) :
    let M : MultilayeredABP F σ := ⟨cs⟩
    ∃ (M' : MultilayeredABP F σ)
      (P Q : Fin (M.internalLayerWidth j₀) → MvPolynomial σ F) (δ : F),
      M'.HasDegLe Δ ∧
      M'.numLayers ≤ max (j₀ + 1) (D - j₀) ∧
      M'.size ≤ M.size ∧
      (∀ i, HasZeroConstTerm (P i) ∧ HasZeroConstTerm (Q i)) ∧
      M'.toMvPolynomial = M.toMvPolynomial - (∑ i, P i * Q i) + MvPolynomial.C δ := by
  induction cs with
  | nil =>
    refine ⟨⟨[]⟩, Fin.elim0, Fin.elim0, 0, ?_, ?_, le_rfl, ?_, ?_⟩
    · rw [MultilayeredABP.hasDegLe_iff]; intro A hA; simp at hA
    · rw [MultilayeredABP.numLayers_le_iff (by omega)]
      intro A hA; simp at hA
    · intro i; exact i.elim0
    · simp only [MultilayeredABP.toMvPolynomial_eq, List.map_nil, List.sum_nil, map_zero, add_zero]
      have hzero : (∑ i : Fin ((⟨[]⟩ : MultilayeredABP F σ).internalLayerWidth j₀),
          (Fin.elim0 : Fin 0 → MvPolynomial σ F) i *
          (Fin.elim0 : Fin 0 → MvPolynomial σ F) i) = 0 :=
        Finset.sum_eq_zero fun i _ => i.elim0
      rw [hzero, sub_zero]
  | cons A rest ih =>
    have hAΔ : A.HasDegLe Δ := hΔ A (List.mem_cons_self ..)
    have hAD : A.numLayers ≤ D := hD A (List.mem_cons_self ..)
    obtain ⟨Mr, Pr, Qr, δr, hMrΔ, hMrlayers, hMrsize, hPQr, hMrpoly⟩ :=
      ih (fun B hB => hΔ B (List.mem_cons_of_mem _ hB))
        (fun B hB => hD B (List.mem_cons_of_mem _ hB))
    let M : MultilayeredABP F σ := ⟨A :: rest⟩
    let Mrest : MultilayeredABP F σ := ⟨rest⟩
    change Mr.size ≤ Mrest.size at hMrsize
    have hMeq : M = (MultilayeredABP.ofLayered A).add Mrest := by
      ext
      simp [M, Mrest]
    have hMsize : M.size + 2 = A.size + Mrest.size := by
      rw [hMeq, MultilayeredABP.size_add, MultilayeredABP.size_ofLayered]
    have hMpoly : M.toMvPolynomial = A.toMvPolynomial + Mrest.toMvPolynomial := by
      rw [hMeq, MultilayeredABP.toMvPolynomial_add, MultilayeredABP.toMvPolynomial_ofLayered]
    by_cases hcut : j₀ + 1 < A.numLayers
    · let ℓ : Fin (A.numEdgeLayers + 1) := ⟨j₀, Nat.lt_of_succ_lt hcut⟩
      have hℓ1 : 1 ≤ ℓ.val := hj1
      have hℓ2 : ℓ.val + 1 ≤ A.numEdgeLayers := by
        rw [numLayers_eq_succ] at hcut
        dsimp only [ℓ]
        omega
      obtain ⟨A', hA'Δ, hA'layers, hA'size, hA'poly⟩ := lemma_13 A hAΔ ℓ hℓ1 hℓ2
      let α : Fin (A.width ℓ) → F := fun u => MvPolynomial.constantCoeff (A.polyTo ℓ u)
      let β : Fin (A.width ℓ) → F := fun u => MvPolynomial.constantCoeff (A.polyFrom ℓ u)
      let PA : Fin (A.width ℓ) → MvPolynomial σ F := fun u => A.polyTo ℓ u - MvPolynomial.C (α u)
      let QA : Fin (A.width ℓ) → MvPolynomial σ F := fun u => A.polyFrom ℓ u - MvPolynomial.C (β u)
      have hwEq : M.internalLayerWidth j₀ = A.width ℓ + Mrest.internalLayerWidth j₀ := by
        simp [M, Mrest, MultilayeredABP.internalLayerWidth, hj1, hcut, ℓ]
      let P : Fin (M.internalLayerWidth j₀) → MvPolynomial σ F :=
        fun i => Fin.addCases PA Pr (i.cast hwEq)
      let Q : Fin (M.internalLayerWidth j₀) → MvPolynomial σ F :=
        fun i => Fin.addCases QA Qr (i.cast hwEq)
      refine ⟨A'.add Mr, P, Q, (∑ u : Fin (A.width ℓ), α u * β u) + δr, ?_, ?_, ?_, ?_, ?_⟩
      · exact MultilayeredABP.hasDegLe_add hA'Δ hMrΔ
      · rw [MultilayeredABP.numLayers_add]
        exact max_le (le_trans hA'layers (by simp [ℓ]; omega)) hMrlayers
      · have hsz := MultilayeredABP.size_add A' Mr
        change (A'.add Mr).size ≤ M.size
        omega
      · intro i
        refine Fin.addCases (m := A.width ℓ) (n := Mrest.internalLayerWidth j₀)
          (motive := fun k => HasZeroConstTerm (Fin.addCases PA Pr k) ∧
            HasZeroConstTerm (Fin.addCases QA Qr k))
          (fun u => by
            simp only [Fin.addCases_left, PA, QA, α, β]
            exact ⟨hasZeroConstTerm_sub_C _, hasZeroConstTerm_sub_C _⟩)
          (fun v => by
            simp only [Fin.addCases_right]
            exact hPQr v)
          (i.cast hwEq)
      · have hsum : (∑ i : Fin (M.internalLayerWidth j₀), P i * Q i) =
            (∑ u : Fin (A.width ℓ), PA u * QA u) +
              (∑ v : Fin (Mrest.internalLayerWidth j₀), Pr v * Qr v) := by
          rw [← Equiv.sum_comp (finCongr hwEq).symm]
          simp only [P, Q, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
          rw [Fin.sum_univ_add]
          simp [Fin.addCases_left, Fin.addCases_right]
        rw [MultilayeredABP.toMvPolynomial_add, hA'poly, hMrpoly, hMpoly, hsum, map_add, map_sum]
        ring
    · have hwEq : M.internalLayerWidth j₀ = Mrest.internalLayerWidth j₀ := by
        simp [M, Mrest, MultilayeredABP.internalLayerWidth, hcut]
      let P : Fin (M.internalLayerWidth j₀) → MvPolynomial σ F := fun i => Pr (i.cast hwEq)
      let Q : Fin (M.internalLayerWidth j₀) → MvPolynomial σ F := fun i => Qr (i.cast hwEq)
      refine ⟨(MultilayeredABP.ofLayered A).add Mr, P, Q, δr, ?_, ?_, ?_, ?_, ?_⟩
      · exact MultilayeredABP.hasDegLe_add (MultilayeredABP.hasDegLe_ofLayered hAΔ) hMrΔ
      · rw [MultilayeredABP.numLayers_add, MultilayeredABP.numLayers_ofLayered]
        exact max_le (by omega) hMrlayers
      · have hsz := MultilayeredABP.size_add (MultilayeredABP.ofLayered A) Mr
        rw [MultilayeredABP.size_ofLayered] at hsz
        change ((MultilayeredABP.ofLayered A).add Mr).size ≤ M.size
        omega
      · intro i
        exact hPQr (i.cast hwEq)
      · have hsum : (∑ i : Fin (M.internalLayerWidth j₀), P i * Q i) =
            ∑ v : Fin (Mrest.internalLayerWidth j₀), Pr v * Qr v :=
          Equiv.sum_comp (finCongr hwEq) (fun v => Pr v * Qr v)
        rw [MultilayeredABP.toMvPolynomial_add, MultilayeredABP.toMvPolynomial_ofLayered,
          hMrpoly, hMpoly, hsum]
        ring

/-- Single-layer cut for a multilayered ABP at any strictly internal `0`-indexed layer `j₀`. -/
theorem lemma_15_at_layer {F σ : Type*} [CommRing F]
    (M : MultilayeredABP F σ) {Δ : ℕ} (j₀ : ℕ)
    (hΔ : M.HasDegLe Δ) (hj1 : 1 ≤ j₀) (_hj2 : j₀ + 1 < M.numLayers) :
    ∃ (M' : MultilayeredABP F σ)
      (P Q : Fin (M.internalLayerWidth j₀) → MvPolynomial σ F) (δ : F),
      M'.HasDegLe Δ ∧
      M'.numLayers ≤ max (j₀ + 1) (M.numLayers - j₀) ∧
      M'.size ≤ M.size ∧
      (∀ i, HasZeroConstTerm (P i) ∧ HasZeroConstTerm (Q i)) ∧
      M'.toMvPolynomial = M.toMvPolynomial - (∑ i, P i * Q i) + MvPolynomial.C δ := by
  rcases M with ⟨cs⟩
  exact lemma_15_aux cs
    (fun A hA => (MultilayeredABP.hasDegLe_iff ⟨cs⟩ Δ).mp hΔ A hA)
    (fun A hA => MultilayeredABP.numLayers_le_of_mem (M := ⟨cs⟩) hA)
    hj1

/-- **Lemma 15 (sharp window)**: For a multilayered ABP `M` with `d = M.numLayers ≥ 5`, cutting
at a thinnest layer in the sharp window `J = [d - 2d/3, 2d/3 - 1]` reduces the number of layers
to at most `2d / 3` without increasing size or edge degree. -/
theorem lemma_15 {F σ : Type*} [CommRing F]
    (M : MultilayeredABP F σ) {Δ : ℕ}
    (hΔ : M.HasDegLe Δ) (hd : 5 ≤ M.numLayers) :
    let d := M.numLayers
    let J : Finset ℕ := Finset.Icc (d - 2 * d / 3) (2 * d / 3 - 1)
    let ℓ := J.inf' (Finset.nonempty_Icc.mpr (by omega)) (fun j => M.internalLayerWidth j)
    ∃ (M' : MultilayeredABP F σ)
      (P Q : Fin ℓ → MvPolynomial σ F) (δ : F),
      M'.HasDegLe Δ ∧
      M'.numLayers ≤ 2 * d / 3 ∧
      M'.size ≤ M.size ∧
      (∀ i, HasZeroConstTerm (P i) ∧ HasZeroConstTerm (Q i)) ∧
      M'.toMvPolynomial = M.toMvPolynomial - (∑ i, P i * Q i) + MvPolynomial.C δ := by
  intro d J ℓ
  have hJ : J.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf' hJ (fun j => M.internalLayerWidth j)
  rw [Finset.mem_Icc] at hj₀
  have hj1 : 1 ≤ j₀ := by omega
  have hj2 : j₀ + 1 < d := by omega
  obtain ⟨M', P, Q, δ, hM'Δ, hM'layers, hM'size, hPQ, hM'poly⟩ :=
    lemma_15_at_layer M j₀ hΔ hj1 hj2
  have hℓeq : ℓ = M.internalLayerWidth j₀ := hmin
  refine ⟨M', fun i => P (i.cast hℓeq), fun i => Q (i.cast hℓeq), δ, hM'Δ, ?_, hM'size, ?_, ?_⟩
  · exact le_trans hM'layers (max_le (by omega) (by omega))
  · intro i
    exact hPQ (i.cast hℓeq)
  · have hsum : (∑ i : Fin ℓ, P (i.cast hℓeq) * Q (i.cast hℓeq)) =
        ∑ i : Fin (M.internalLayerWidth j₀), P i * Q i :=
      Equiv.sum_comp (finCongr hℓeq) (fun i => P i * Q i)
    rw [hsum]
    exact hM'poly

/-- **Lemma 15 (open interval `(d / 3, 2d / 3)`)**: For `d = M.numLayers ≥ 4`, minimizing over
all `1`-indexed layers `j₁ ∈ (d / 3, 2d / 3)` (i.e. `0`-indexed `j₁ - 1`) yields a multilayered
ABP with at most `2d / 3 + 1` layers. -/
theorem lemma_15_open_interval {F σ : Type*} [CommRing F]
    (M : MultilayeredABP F σ) {Δ : ℕ}
    (hΔ : M.HasDegLe Δ) (hd : 4 ≤ M.numLayers) :
    let d := M.numLayers
    let J_open : Finset ℕ := Finset.Icc (d / 3 + 1) ((2 * d - 1) / 3)
    let r := J_open.inf' (Finset.nonempty_Icc.mpr (by omega))
      (fun j₁ => M.internalLayerWidth (j₁ - 1))
    ∃ (M' : MultilayeredABP F σ)
      (P Q : Fin r → MvPolynomial σ F) (δ : F),
      M'.HasDegLe Δ ∧
      M'.numLayers ≤ 2 * d / 3 + 1 ∧
      M'.size ≤ M.size ∧
      (∀ i, HasZeroConstTerm (P i) ∧ HasZeroConstTerm (Q i)) ∧
      M'.toMvPolynomial = M.toMvPolynomial - (∑ i, P i * Q i) + MvPolynomial.C δ := by
  intro d J_open r
  have hJ : J_open.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  obtain ⟨j₁, hj₁, hmin⟩ :=
    Finset.exists_mem_eq_inf' hJ (fun j₁ => M.internalLayerWidth (j₁ - 1))
  rw [Finset.mem_Icc] at hj₁
  have hj1 : 1 ≤ j₁ - 1 := by omega
  have hj2 : (j₁ - 1) + 1 < d := by omega
  obtain ⟨M', P, Q, δ, hM'Δ, hM'layers, hM'size, hPQ, hM'poly⟩ :=
    lemma_15_at_layer M (j₁ - 1) hΔ hj1 hj2
  have hreq : r = M.internalLayerWidth (j₁ - 1) := hmin
  refine ⟨M', fun i => P (i.cast hreq), fun i => Q (i.cast hreq), δ, hM'Δ, ?_, hM'size, ?_, ?_⟩
  · exact le_trans hM'layers (max_le (by omega) (by omega))
  · intro i
    exact hPQ (i.cast hreq)
  · have hsum : (∑ i : Fin r, P (i.cast hreq) * Q (i.cast hreq)) =
        ∑ i : Fin (M.internalLayerWidth (j₁ - 1)), P i * Q i :=
      Equiv.sum_comp (finCongr hreq) (fun i => P i * Q i)
    rw [hsum]
    exact hM'poly

end Lemma15

/-! ### 6. Claim 16: One step of iterative depth reduction -/

section Claim16

/-- **Claim 16**: Given a multilayered ABP `M` of degree `≤ Δ`, depth `d ≥ n / Δ`, and size
`≤ τ ≤ 0.001 * n^2 / Δ` computing `∑ x_i^n + ∑_{j=1}^r A_j B_j + R` (with `A_j(0) = B_j(0) = 0`
and `deg(R) ≤ n - 1`), one depth-reduction step yields a multilayered ABP `M'` with at most
`2d / 3` layers, size `≤ τ`, and at most `r + 0.005 * n^2 / (Δ * d)` product error terms. -/
theorem claim_16 {F : Type*} [CommRing F] {n Δ r τ : ℕ}
    (M : MultilayeredABP F (Fin n))
    (A B : Fin r → MvPolynomial (Fin n) F)
    (R : MvPolynomial (Fin n) F)
    (hΔpos : 1 ≤ Δ)
    (hΔn : 10 * Δ ≤ n)
    (hΔ : M.HasDegLe Δ)
    (hd : n / Δ ≤ M.numLayers)
    (hsize : M.size ≤ τ)
    (hτ : (τ : ℚ) ≤ (1 : ℚ) / 1000 * (n : ℚ) ^ 2 / (Δ : ℚ))
    (hAB : ∀ j, HasZeroConstTerm (A j) ∧ HasZeroConstTerm (B j))
    (hR : R.totalDegree ≤ n - 1)
    (hpoly : M.toMvPolynomial = powerSumPoly F n + (∑ j : Fin r, A j * B j) + R) :
    ∃ (M' : MultilayeredABP F (Fin n)) (r' : ℕ)
      (A' B' : Fin r' → MvPolynomial (Fin n) F) (R' : MvPolynomial (Fin n) F),
      M'.HasDegLe Δ ∧
      M'.numLayers ≤ 2 * M.numLayers / 3 ∧
      M'.size ≤ τ ∧
      (r' : ℚ) ≤ (r : ℚ) + (5 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (M.numLayers : ℚ)) ∧
      (∀ j, HasZeroConstTerm (A' j) ∧ HasZeroConstTerm (B' j)) ∧
      R'.totalDegree ≤ n - 1 ∧
      M'.toMvPolynomial = powerSumPoly F n + (∑ j : Fin r', A' j * B' j) + R' := by
  set d := M.numLayers
  have h10 : 10 ≤ n / Δ := (Nat.le_div_iff_mul_le (by omega)).mpr hΔn
  have hd10 : 10 ≤ d := le_trans h10 hd
  have hd5 : 5 ≤ d := by omega
  let J : Finset ℕ := Finset.Icc (d - 2 * d / 3) (2 * d / 3 - 1)
  have hJ : J.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  set ℓ := J.inf' hJ (fun j => M.internalLayerWidth j)
  obtain ⟨M', P, Q, δ, hM'Δ, hM'layers, hM'size, hPQ, hM'poly⟩ := lemma_15 M hΔ hd5
  have hJcard : d ≤ 5 * J.card := by
    have hcard : J.card = (2 * d / 3 - 1) + 1 - (d - 2 * d / 3) := Nat.card_Icc _ _
    omega
  have havgNat : J.card * ℓ ≤ τ := by
    have h1 : J.card * ℓ ≤ ∑ j ∈ J, M.internalLayerWidth j := by
      calc J.card * ℓ = ∑ _j ∈ J, ℓ := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ j ∈ J, M.internalLayerWidth j :=
          Finset.sum_le_sum fun j hj => Finset.inf'_le _ hj
    have h2 : ∑ j ∈ J, M.internalLayerWidth j ≤ M.size - 2 :=
      M.sum_internalLayerWidth_le_size_sub_two J
    omega
  have hℓbound : (ℓ : ℚ) ≤ (5 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (d : ℚ)) := by
    have hdposQ : (0 : ℚ) < (d : ℚ) := by positivity
    have hΔposQ : (0 : ℚ) < (Δ : ℚ) := by positivity
    have hJcardQ : (d : ℚ) ≤ 5 * (J.card : ℚ) := by exact_mod_cast hJcard
    have havgQ : (J.card : ℚ) * (ℓ : ℚ) ≤ (τ : ℚ) := by exact_mod_cast havgNat
    have hmul : (d : ℚ) * (ℓ : ℚ) ≤ 5 * (τ : ℚ) := by
      calc (d : ℚ) * (ℓ : ℚ) ≤ (5 * (J.card : ℚ)) * (ℓ : ℚ) :=
            mul_le_mul_of_nonneg_right hJcardQ (Nat.cast_nonneg ℓ)
        _ = 5 * ((J.card : ℚ) * (ℓ : ℚ)) := by ring
        _ ≤ 5 * (τ : ℚ) := by linarith
    have hstep : (d : ℚ) * (ℓ : ℚ) ≤ (5 : ℚ) / 1000 * (n : ℚ) ^ 2 / (Δ : ℚ) := by
      calc (d : ℚ) * (ℓ : ℚ) ≤ 5 * (τ : ℚ) := hmul
        _ ≤ 5 * ((1 : ℚ) / 1000 * (n : ℚ) ^ 2 / (Δ : ℚ)) := by linarith
        _ = (5 : ℚ) / 1000 * (n : ℚ) ^ 2 / (Δ : ℚ) := by ring
    rw [le_div_iff₀ (mul_pos hΔposQ hdposQ)]
    have hstep' : (d : ℚ) * (ℓ : ℚ) * (Δ : ℚ) ≤ (5 : ℚ) / 1000 * (n : ℚ) ^ 2 :=
      (le_div_iff₀ hΔposQ).mp hstep
    linarith
  let A' : Fin (r + ℓ) → MvPolynomial (Fin n) F := Fin.addCases A (fun i => -P i)
  let B' : Fin (r + ℓ) → MvPolynomial (Fin n) F := Fin.addCases B Q
  let R' : MvPolynomial (Fin n) F := R + MvPolynomial.C δ
  refine ⟨M', r + ℓ, A', B', R', hM'Δ, hM'layers, le_trans hM'size hsize, ?_, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · intro j
    refine Fin.addCases (m := r) (n := ℓ)
      (motive := fun k => HasZeroConstTerm (A' k) ∧ HasZeroConstTerm (B' k))
      (fun i => by simp only [A', B', Fin.addCases_left]; exact hAB i)
      (fun i => by
        simp only [A', B', Fin.addCases_right]
        exact ⟨hasZeroConstTerm_neg (hPQ i).1, (hPQ i).2⟩)
      j
  · calc (R + MvPolynomial.C δ).totalDegree
        ≤ max R.totalDegree (MvPolynomial.C δ).totalDegree := MvPolynomial.totalDegree_add _ _
      _ = R.totalDegree := by simp
      _ ≤ n - 1 := hR
  · have hsum : (∑ j : Fin (r + ℓ), A' j * B' j) =
        (∑ i : Fin r, A i * B i) - (∑ i : Fin ℓ, P i * Q i) := by
      rw [Fin.sum_univ_add]
      simp only [A', B', Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib]
      ring
    rw [hM'poly, hpoly, hsum]
    simp only [R']
    ring

end Claim16

end Papers.lipics_ccc_2020_2
