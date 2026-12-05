module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paria Abbasi, Andreas Klingler, Tim Netzer,
   "Approximate completely positive semidefinite factorizations and their ranks",
   arXiv:2012.06471, https://arxiv.org/abs/2012.06471, DOI:
   https://doi.org/10.1016/j.laa.2023.08.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06471.Defs

import PaperLib.Geometry.Convex.ApproxCaratheodory

/-!
# Proper Cones $\mathcal{CP}^n$, $\mathcal{DNN}^n$, and Full-Dimensionality of $\mathcal{CPSD}^n$

This module establishes the closedness, solidity, regularity, and cone-chain properties from
Section 2 (*Notations and preliminaries*, lines 210–236) of Paria Abbasi, Andreas Klingler, and Tim
Netzer, *Approximate Completely Positive Semidefinite Rank* (`arXiv:2012.06471`,
`main.tex`):

1. **Closedness of $\mathcal{CP}^n$**: Carathéodory compactification of unit nonnegative outer
   products proves `isClosed_isCompletelyPos_symmFrobenius` and constructs the `ProperCone`
   `cpCone`.
2. **Solidity and regularity of $\mathcal{CP}^n$ and $\mathcal{DNN}^n$**: an explicit diagonally
   dominant decomposition shows `isSolid_cpCone`, yielding `isRegular_cpCone`, `isSolid_dnnCone`,
   and `isRegular_dnnCone`.
3. **Cone chain and full-dimensionality of $\mathcal{CPSD}^n$**: `cpCone_subset_cpsdCone`,
   `cpCone_le_dnnCone`, and `interior_cpsdCone_nonempty`.

## Main declarations

- `Papers.arxiv_2012_06471.isClosed_isCompletelyPos_symmFrobenius`,
  `Papers.arxiv_2012_06471.cpCone`, `Papers.arxiv_2012_06471.isSolid_cpCone`,
  `Papers.arxiv_2012_06471.isRegular_cpCone`.
- `Papers.arxiv_2012_06471.cpCone_subset_cpsdCone`, `Papers.arxiv_2012_06471.cpCone_le_dnnCone`,
  `Papers.arxiv_2012_06471.isRegular_dnnCone`,
  `Papers.arxiv_2012_06471.interior_cpsdCone_nonempty`.

## Source correspondence

`main.tex`, Section 2 (`\label{Sec:Not}`, lines 210–236):
- Lines 210–214: `cpCone`, `isSolid_cpCone`, `isRegular_cpCone`, `isRegular_dnnCone`.
- Lines 231–236 (Eq. `(1)` and full-dimensionality): `cpCone_subset_cpsdCone`, `cpCone_le_dnnCone`,
  `interior_cpsdCone_nonempty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_06471

open Matrix ProperCone

/-! ### 1. Closedness and solidity of the completely positive cone `cpCone` -/

section CpCone

private lemma continuous_outerSelf {n : Type*} [Fintype n] :
    Continuous (Matrix.SymmFrobenius.outerSelf (n := n)) := by
  rw [continuous_iff_continuousAt]; intro v; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ u : EuclideanSpace ℝ n,
      ‖Matrix.SymmFrobenius.outerSelf u - Matrix.SymmFrobenius.outerSelf v‖ ≤
        √2 * (‖u‖ + ‖v‖) * ‖u - v‖ := fun u ↦ by
    have hsq : ‖Matrix.SymmFrobenius.outerSelf u - Matrix.SymmFrobenius.outerSelf v‖ ^ 2 ≤
        (√2 * (‖u‖ + ‖v‖) * ‖u - v‖) ^ 2 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
      have hpoint : ∀ i j : n,
          ((Matrix.SymmFrobenius.outerSelf u - Matrix.SymmFrobenius.outerSelf v).toMatrix i j) ^ 2 ≤
            2 * ((u - v).ofLp i ^ 2 * u.ofLp j ^ 2 + v.ofLp i ^ 2 * (u - v).ofLp j ^ 2) :=
        fun i j ↦ by
          simp only [map_sub, Matrix.sub_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
            WithLp.ofLp_sub, Pi.sub_apply]
          have hd : u.ofLp i * u.ofLp j - v.ofLp i * v.ofLp j =
              (u.ofLp i - v.ofLp i) * u.ofLp j + v.ofLp i * (u.ofLp j - v.ofLp j) := by ring
          rw [hd]; nlinarith [sq_nonneg ((u.ofLp i - v.ofLp i) * u.ofLp j -
            v.ofLp i * (u.ofLp j - v.ofLp j))]
      calc ∑ i : n, ∑ j : n,
              ((Matrix.SymmFrobenius.outerSelf u -
                Matrix.SymmFrobenius.outerSelf v).toMatrix i j) ^ 2
        _ ≤ ∑ i : n, ∑ j : n,
              2 * ((u - v).ofLp i ^ 2 * u.ofLp j ^ 2 + v.ofLp i ^ 2 * (u - v).ofLp j ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpoint i j
        _ = 2 * ((∑ i : n, (u - v).ofLp i ^ 2) * (∑ j : n, u.ofLp j ^ 2) +
              (∑ i : n, v.ofLp i ^ 2) * (∑ j : n, (u - v).ofLp j ^ 2)) := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul]
        _ = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) * ‖u - v‖ ^ 2 := by
            simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]; ring
        _ ≤ (√2 * (‖u‖ + ‖v‖) * ‖u - v‖) ^ 2 := by
            have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            have huv : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
            calc 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) * ‖u - v‖ ^ 2
              _ ≤ 2 * (‖u‖ + ‖v‖) ^ 2 * ‖u - v‖ ^ 2 := by nlinarith [sq_nonneg ‖u - v‖]
              _ = (√2 * (‖u‖ + ‖v‖) * ‖u - v‖) ^ 2 := by rw [mul_pow, mul_pow, h2]
    exact le_of_sq_le_sq hsq (by positivity)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have hlim : Filter.Tendsto (fun u : EuclideanSpace ℝ n ↦ √2 * (‖u‖ + ‖v‖) * ‖u - v‖)
      (nhds v) (nhds (√2 * (‖v‖ + ‖v‖) * ‖v - v‖)) :=
    ((continuous_const.mul (continuous_norm.add continuous_const)).mul
      (continuous_id.sub continuous_const).norm).continuousAt
  simpa using hlim

private lemma continuous_sum_finset {ι X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] (s : Finset ι) {f : ι → X → α}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma sum_mem_properCone {ι E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : ProperCone ℝ E) (s : Finset ι) {f : ι → E} (hf : ∀ i ∈ s, f i ∈ K) :
    ∑ i ∈ s, f i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact K.add_mem (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The set of completely positive symmetric matrices in `Matrix.SymmFrobenius n` is closed. -/
theorem isClosed_isCompletelyPos_symmFrobenius (n : Type*) [Fintype n] :
    IsClosed {X : Matrix.SymmFrobenius n | IsCompletelyPos X.toMatrix} := by
  let C : Set (Matrix.SymmFrobenius n) := {X | IsCompletelyPos X.toMatrix}
  change IsClosed C
  rcases isEmpty_or_nonempty n with h_emp | ⟨⟨i₀⟩⟩
  · have h_univ : C = Set.univ := Set.eq_univ_of_forall fun X ↦ by
      change IsCompletelyPos X.toMatrix
      rw [Subsingleton.elim X 0, map_zero]; exact IsCompletelyPos.zero
    exact h_univ ▸ isClosed_univ
  · classical
    let Spos : Set (EuclideanSpace ℝ n) :=
      Metric.sphere (0 : EuclideanSpace ℝ n) 1 ∩ (nonnegOrthant n : Set (EuclideanSpace ℝ n))
    let U : Set (Matrix.SymmFrobenius n) := Matrix.SymmFrobenius.outerSelf '' Spos
    have hU_comp : IsCompact U :=
      ((isCompact_sphere (0 : EuclideanSpace ℝ n) 1).inter_right
        (nonnegOrthant n).isClosed).image continuous_outerSelf
    let u₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (Pi.single i₀ 1)
    have hu₀ : u₀ ∈ Spos := by
      refine ⟨?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm]
        have hsq : ‖u₀‖ ^ 2 = 1 := by
          simp only [u₀, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Pi.single_apply]
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi; simp [hi]
          · exact fun h ↦ False.elim (h (Finset.mem_univ i₀))
        nlinarith [norm_nonneg u₀]
      · rw [SetLike.mem_coe, mem_nonnegOrthant_iff]
        intro i; simp only [u₀, Pi.single_apply]; split_ifs <;> norm_num
    let y₀ : Matrix.SymmFrobenius n := Matrix.SymmFrobenius.outerSelf u₀
    have hy₀ : y₀ ∈ U := ⟨u₀, hu₀, rfl⟩
    have hU_sub : U ⊆ C := by
      rintro _ ⟨u, ⟨-, hu_nn⟩, rfl⟩; rw [SetLike.mem_coe, mem_nonnegOrthant_iff] at hu_nn
      change IsCompletelyPos (Matrix.SymmFrobenius.outerSelf u).toMatrix
      rw [Matrix.SymmFrobenius.toMatrix_outerSelf]
      exact isCompletelyPos_vecMulVec_of_nonneg hu_nn
    let M : ℕ := Module.finrank ℝ (Matrix.SymmFrobenius n) + 1
    have hC_sum : ∀ {m : ℕ} (c : Fin m → ℝ) (z : Fin m → Matrix.SymmFrobenius n),
        (∀ r, 0 ≤ c r) → (∀ r, z r ∈ C) → ∑ r, c r • z r ∈ C := fun c z hc hz ↦ by
      change IsCompletelyPos (∑ r, c r • z r).toMatrix
      exact Finset.induction_on Finset.univ (by rw [Finset.sum_empty, map_zero]; exact .zero)
        fun r s hrs ih ↦ by
          rw [Finset.sum_insert hrs, map_add, map_smul]; exact ((hz r).smul (hc r)).add ih
    have hCarath : ∀ X ∈ C, ∃ (c : Fin M → ℝ) (z : Fin M → Matrix.SymmFrobenius n),
        (∀ r, 0 ≤ c r) ∧ (∑ r, c r = X.toMatrix.trace) ∧ (∀ r, z r ∈ U) ∧
          ∑ r, c r • z r = X := fun X hX ↦ by
      rcases eq_or_ne X 0 with rfl | hX0
      · exact ⟨0, fun _ ↦ y₀, fun _ ↦ le_rfl, by simp, fun _ ↦ hy₀, by simp⟩
      · obtain ⟨d, _, v, hv, hXv⟩ := isCompletelyPos_iff.mp hX
        let w : Fin d → EuclideanSpace ℝ n := fun k ↦ WithLp.toLp 2 (fun i ↦ v i k)
        have hX_eq : X = ∑ k : Fin d, Matrix.SymmFrobenius.outerSelf (w k) := by
          ext i j; rw [hXv i j, map_sum, Matrix.sum_apply]; simp [w]
        let t : ℝ := X.toMatrix.trace
        have ht_eq : t = ∑ k : Fin d, ‖w k‖ ^ 2 := by
          dsimp only [t]; rw [hX_eq, map_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Matrix.trace, Matrix.diag_apply,
            Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Real.norm_eq_abs, sq_abs]
          exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
        have ht_pos : 0 < t := by
          rcases eq_or_lt_of_le (ht_eq ▸ Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖w k‖) with ht0 | hp
          · exfalso
            have hw0 : ∀ k : Fin d, w k = 0 := fun k ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
              le_antisymm ((Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖w r‖)
                (Finset.mem_univ k)).trans (ht_eq ▸ ht0.symm.le)) (sq_nonneg _)
            exact hX0 (by simp [hX_eq, hw0])
          · exact hp
        let z_raw : Fin d → Matrix.SymmFrobenius n := fun k ↦
          if w k = 0 then y₀ else Matrix.SymmFrobenius.outerSelf (‖w k‖⁻¹ • w k)
        have hz_raw : ∀ k, z_raw k ∈ U := fun k ↦ by
          dsimp only [z_raw]; split_ifs with hwk
          · exact hy₀
          · have hn : 0 < ‖w k‖ := norm_pos_iff.mpr hwk
            refine ⟨‖w k‖⁻¹ • w k, ⟨?_, ?_⟩, rfl⟩
            · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
                inv_mul_cancel₀ hn.ne']
            · rw [SetLike.mem_coe, mem_nonnegOrthant_iff]
              exact fun i ↦ mul_nonneg (inv_nonneg.mpr hn.le) (hv i k)
        have hw_term : ∀ k : Fin d,
            Matrix.SymmFrobenius.outerSelf (w k) = (‖w k‖ ^ 2) • z_raw k := fun k ↦ by
          dsimp only [z_raw]; split_ifs with hwk
          · simp [hwk]
          · have hn : ‖w k‖ ≠ 0 := norm_ne_zero_iff.mpr hwk
            rw [Matrix.SymmFrobenius.outerSelf_smul, smul_smul, inv_pow,
              mul_inv_cancel₀ (pow_ne_zero 2 hn), one_smul]
        have hconv : t⁻¹ • X ∈ convexHull ℝ U := by
          refine mem_convexHull_of_exists_fintype (fun k : Fin d ↦ t⁻¹ * ‖w k‖ ^ 2) z_raw
            (fun _ ↦ by positivity) (by rw [← Finset.mul_sum, ← ht_eq, inv_mul_cancel₀ ht_pos.ne'])
            hz_raw ?_
          rw [hX_eq, Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hw_term k, smul_smul]
        rw [← Convex.boundedConvexHull_finrank_add_one_eq_convexHull U,
          Convex.mem_boundedConvexHull_iff] at hconv
        obtain ⟨m, hmM, p, z₀, hp₀, hp₁, hz₀, hsum₀⟩ := hconv
        let e : Fin m ⊕ Fin (M - m) ≃ Fin M :=
          finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmM))
        let c : Fin M → ℝ := fun r ↦ Sum.elim (fun q ↦ t * p q) 0 (e.symm r)
        let z : Fin M → Matrix.SymmFrobenius n := fun r ↦ Sum.elim z₀ (fun _ ↦ y₀) (e.symm r)
        refine ⟨c, z, fun r ↦ ?_, ?_, fun r ↦ ?_, ?_⟩
        · dsimp only [c]; rcases e.symm r with q | _
          · exact mul_nonneg ht_pos.le (hp₀ q)
          · exact le_rfl
        · dsimp only [c]; rw [← e.sum_comp]; simp [Fintype.sum_sum_type, ← Finset.mul_sum, hp₁, t]
        · dsimp only [z]; rcases e.symm r with q | _
          · exact hz₀ q
          · exact hy₀
        · dsimp only [c, z]; rw [← e.sum_comp]
          simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
            Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
          calc ∑ q : Fin m, (t * p q) • z₀ q
            _ = ∑ q : Fin m, t • (p q • z₀ q) :=
                Finset.sum_congr rfl fun q _ ↦ mul_smul t (p q) (z₀ q)
            _ = t • ∑ q : Fin m, p q • z₀ q := (Finset.smul_sum ..).symm
            _ = t • (t⁻¹ • X) := by rw [hsum₀]
            _ = X := smul_inv_smul₀ ht_pos.ne' X
    rw [← closure_subset_iff_isClosed]; intro X₀ hX₀
    let B : ℝ := max (X₀.toMatrix.trace + 1) 0
    let V : Set (Matrix.SymmFrobenius n) := {X | X.toMatrix.trace < B}
    have hV_open : IsOpen V := isOpen_lt
      (continuous_sum_finset Finset.univ fun i _ ↦
        Matrix.SymmFrobenius.continuous_toMatrix_apply i i) continuous_const
    have hX₀V : X₀ ∈ V := by
      change X₀.toMatrix.trace < B; exact lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    have hX₀_cl : X₀ ∈ closure (C ∩ V) := by
      rw [mem_closure_iff] at hX₀ ⊢; intro W hW hX₀W
      obtain ⟨Y, hYWV, hYC⟩ := hX₀ (W ∩ V) (hW.inter hV_open) ⟨hX₀W, hX₀V⟩
      exact ⟨Y, hYWV.1, hYC, hYWV.2⟩
    let Φ : (Fin M → ℝ) × (Fin M → Matrix.SymmFrobenius n) → Matrix.SymmFrobenius n :=
      fun p ↦ ∑ r : Fin M, p.1 r • p.2 r
    have hΦ_cont : Continuous Φ := continuous_sum_finset Finset.univ fun r _ ↦
      ((continuous_apply r).comp continuous_fst).smul ((continuous_apply r).comp continuous_snd)
    let K : Set (Matrix.SymmFrobenius n) := Φ '' ((Set.univ.pi fun _ : Fin M ↦ Set.Icc (0 : ℝ) B) ×ˢ
      (Set.univ.pi fun _ : Fin M ↦ U))
    have hK_closed : IsClosed K := (((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ hU_comp)).image hΦ_cont).isClosed
    have hCV_sub_K : C ∩ V ⊆ K := fun X ⟨hXC, hXV⟩ ↦ by
      obtain ⟨c, z, hc₀, hcsum, hzU, hXeq⟩ := hCarath X hXC
      refine ⟨(c, z), ⟨fun r _ ↦ ⟨hc₀ r, ?_⟩, fun r _ ↦ hzU r⟩, hXeq⟩
      exact (Finset.single_le_sum (fun s _ ↦ hc₀ s) (Finset.mem_univ r)).trans
        (hcsum.trans_lt hXV).le
    have hK_sub_C : K ⊆ C := by
      rintro _ ⟨⟨c, z⟩, ⟨hc, hz⟩, rfl⟩
      exact hC_sum c z (fun r ↦ (hc r (Set.mem_univ r)).1) fun r ↦ hU_sub (hz r (Set.mem_univ r))
    exact hK_sub_C (hK_closed.closure_eq ▸ closure_mono hCV_sub_K hX₀_cl)

/-- The proper cone $\mathcal{CP}^n$ of completely positive symmetric `n × n` real matrices in
`Matrix.SymmFrobenius n`. -/
noncomputable def cpCone (n : Type*) [Fintype n] : ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {X | IsCompletelyPos X.toMatrix}
  add_mem' {X Y} hX hY := by simp only [Set.mem_ofPred_eq, map_add] at hX hY ⊢; exact hX.add hY
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact IsCompletelyPos.zero
  smul_mem' c {X} hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change IsCompletelyPos ((c : ℝ) • X).toMatrix; rw [map_smul]; exact hX.smul c.2
  isClosed' := isClosed_isCompletelyPos_symmFrobenius n

/-- Definitional carrier equality for `cpCone n`. -/
lemma cpCone_def (n : Type*) [Fintype n] :
    (cpCone n : Set (Matrix.SymmFrobenius n)) = {X | IsCompletelyPos X.toMatrix} := by rfl

@[simp, grind =] lemma mem_cpCone_iff {n : Type*} [Fintype n] {X : Matrix.SymmFrobenius n} :
    X ∈ cpCone n ↔ IsCompletelyPos X.toMatrix := .rfl

/-- Every rank-one symmetric outer product `outerSelf v` of a vector `v` in the nonnegative orthant
belongs to `cpCone n`. -/
theorem outerSelf_mem_cpCone_of_nonneg {n : Type*} [Fintype n] {v : EuclideanSpace ℝ n}
    (hv : ∀ i, 0 ≤ v.ofLp i) : Matrix.SymmFrobenius.outerSelf v ∈ cpCone n := by
  rw [mem_cpCone_iff, Matrix.SymmFrobenius.toMatrix_outerSelf]
  exact isCompletelyPos_vecMulVec_of_nonneg hv

private lemma eq_cp_diag_dom_decomp {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix.SymmFrobenius n) :
    let e : n → EuclideanSpace ℝ n := fun i ↦ WithLp.toLp 2 (Pi.single i 1)
    X = ∑ i : n, ∑ j ∈ Finset.univ.erase i,
          ((1 / 2 : ℝ) * X.toMatrix i j) • Matrix.SymmFrobenius.outerSelf (e i + e j) +
        ∑ i : n, (X.toMatrix i i - ∑ j ∈ Finset.univ.erase i, X.toMatrix i j) •
          Matrix.SymmFrobenius.outerSelf (e i) := by
  intro e; ext a b
  rw [map_add, Matrix.add_apply, map_sum, map_sum, Matrix.sum_apply, Matrix.sum_apply]
  let φ (i j c : n) : ℝ := (if c = i then 1 else 0) + (if c = j then 1 else 0)
  have he_apply : ∀ i c : n, (e i).ofLp c = if c = i then (1 : ℝ) else 0 := fun i c ↦ by
    simp only [e, Pi.single_apply, eq_comm]
  have h1 : ∀ i : n,
      (∑ j ∈ Finset.univ.erase i, ((1 / 2 : ℝ) * X.toMatrix i j) •
        Matrix.SymmFrobenius.outerSelf (e i + e j)).toMatrix a b =
      ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) * X.toMatrix i j * (φ i j a * φ i j b) := fun i ↦ by
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    simp only [WithLp.ofLp_add, Pi.add_apply, he_apply, φ]
  have h2 : ∀ i : n,
      ((X.toMatrix i i - ∑ j ∈ Finset.univ.erase i, X.toMatrix i j) •
        Matrix.SymmFrobenius.outerSelf (e i)).toMatrix a b =
      (X.toMatrix i i - ∑ j ∈ Finset.univ.erase i, X.toMatrix i j) *
        ((if a = i then 1 else 0) * (if b = i then 1 else 0)) := fun i ↦ by
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      he_apply, he_apply]
  simp_rw [h1, h2]
  by_cases hab : a = b
  · subst hab
    have hdiag2 : ∑ i : n, (X.toMatrix i i - ∑ j ∈ Finset.univ.erase i, X.toMatrix i j) *
        ((if a = i then (1 : ℝ) else 0) * (if a = i then 1 else 0)) =
        X.toMatrix a a - ∑ j ∈ Finset.univ.erase a, X.toMatrix a j := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia; simp [hia.symm]
      · exact fun ha ↦ False.elim (ha (Finset.mem_univ a))
    have hdiag1 : ∑ i : n, ∑ j ∈ Finset.univ.erase i,
        (1 / 2 : ℝ) * X.toMatrix i j * (φ i j a * φ i j a) =
        ∑ j ∈ Finset.univ.erase a, X.toMatrix a j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have h_at : ∑ j ∈ Finset.univ.erase a, (1 / 2 : ℝ) * X.toMatrix a j * (φ a j a * φ a j a) =
          (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase a, X.toMatrix a j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [φ, (Finset.ne_of_mem_erase hj).symm]
      have h_away : ∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase i,
          (1 / 2 : ℝ) * X.toMatrix i j * (φ i j a * φ i j a) =
          (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.erase a, X.toMatrix a i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hai : a ≠ i := (Finset.ne_of_mem_erase hi).symm
        rw [Finset.sum_eq_single a]
        · simp [φ, hai, X.toMatrix_apply_comm i a]
        · intro j _ hja; simp [φ, hai, Ne.symm hja]
        · exact fun h ↦ False.elim (h (Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩))
      rw [h_at, h_away]; ring
    rw [hdiag1, hdiag2]; ring
  · have hoff2 : ∑ i : n, (X.toMatrix i i - ∑ j ∈ Finset.univ.erase i, X.toMatrix i j) *
        ((if a = i then (1 : ℝ) else 0) * (if b = i then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hai : a = i
      · subst hai; simp [Ne.symm hab]
      · simp [hai]
    have hoff1 : ∑ i : n, ∑ j ∈ Finset.univ.erase i,
        (1 / 2 : ℝ) * X.toMatrix i j * (φ i j a * φ i j b) = X.toMatrix a b := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase a)
        (fun i ↦ ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) * X.toMatrix i j * (φ i j a * φ i j b))
        hb_mem]
      have h_a : ∑ j ∈ Finset.univ.erase a, (1 / 2 : ℝ) * X.toMatrix a j * (φ a j a * φ a j b) =
          (1 / 2 : ℝ) * X.toMatrix a b := by
        rw [Finset.sum_eq_single b]
        · simp [φ, hab, Ne.symm hab]
        · intro j hj hjb; simp [φ, (Finset.ne_of_mem_erase hj).symm, Ne.symm hjb, Ne.symm hab]
        · exact fun h ↦ False.elim (h hb_mem)
      have h_b : ∑ j ∈ Finset.univ.erase b, (1 / 2 : ℝ) * X.toMatrix b j * (φ b j a * φ b j b) =
          (1 / 2 : ℝ) * X.toMatrix a b := by
        rw [Finset.sum_eq_single a]
        · simp [φ, hab, Ne.symm hab, X.toMatrix_apply_comm b a]
        · intro j hj hja; simp [φ, (Finset.ne_of_mem_erase hj).symm, Ne.symm hja, hab]
        · exact fun h ↦ False.elim (h (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩))
      have h_r : ∑ i ∈ (Finset.univ.erase a).erase b, ∑ j ∈ Finset.univ.erase i,
          (1 / 2 : ℝ) * X.toMatrix i j * (φ i j a * φ i j b) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hib : b ≠ i := (Finset.ne_of_mem_erase hi).symm
        have hia : a ≠ i := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)).symm
        by_cases hja : a = j
        · subst hja; simp [φ, hia, hib, Ne.symm hab]
        · simp [φ, hia, hib, hja]
      rw [h_a, h_b, h_r]; ring
    rw [hoff1, hoff2, add_zero]

/-- `cpCone n` is solid (has nonempty topological interior) for every finite index type `n`. -/
theorem isSolid_cpCone (n : Type*) [Fintype n] : (cpCone n).IsSolid := by
  classical
  let e : n → EuclideanSpace ℝ n := fun i ↦ WithLp.toLp 2 (Pi.single i 1)
  have he_nn : ∀ i k : n, 0 ≤ (e i).ofLp k := fun i k ↦ by
    simp only [e, Pi.single_apply]; split_ifs <;> norm_num
  let W : Set (Matrix.SymmFrobenius n) :=
    (⋂ (i : n) (j ∈ Finset.univ.erase i), {X : Matrix.SymmFrobenius n | 0 < X.toMatrix i j}) ∩
      ⋂ i : n, {X : Matrix.SymmFrobenius n |
        ∑ j ∈ Finset.univ.erase i, X.toMatrix i j < X.toMatrix i i}
  have hW_open : IsOpen W :=
    (isOpen_iInter_of_finite fun i ↦ isOpen_biInter_finset fun j _ ↦
      isOpen_lt continuous_const (Matrix.SymmFrobenius.continuous_toMatrix_apply i j)).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt
      (continuous_sum_finset _ fun j _ ↦ Matrix.SymmFrobenius.continuous_toMatrix_apply i j)
      (Matrix.SymmFrobenius.continuous_toMatrix_apply i i))
  have hW_sub : W ⊆ (cpCone n : Set (Matrix.SymmFrobenius n)) := by
    rintro X ⟨hoff, hdiag⟩; rw [eq_cp_diag_dom_decomp X]
    refine (cpCone n).add_mem (sum_mem_properCone (cpCone n) Finset.univ fun i _ ↦
        sum_mem_properCone (cpCone n) (Finset.univ.erase i) fun j hj ↦ ?_)
      (sum_mem_properCone (cpCone n) Finset.univ fun i _ ↦ ?_)
    · have hpos : 0 < X.toMatrix i j := Set.mem_iInter₂.mp (Set.mem_iInter.mp hoff i) j hj
      exact (cpCone n).smul_mem
        (outerSelf_mem_cpCone_of_nonneg fun k ↦ add_nonneg (he_nn i k) (he_nn j k)) (by positivity)
    · have hlt : ∑ j ∈ Finset.univ.erase i, X.toMatrix i j < X.toMatrix i i :=
        Set.mem_iInter.mp hdiag i
      exact (cpCone n).smul_mem (outerSelf_mem_cpCone_of_nonneg (he_nn i)) (sub_nonneg.mpr hlt.le)
  let A₀ : Matrix n n ℝ :=
    Matrix.of fun i j ↦ if i = j then (2 * (Fintype.card n : ℝ) + 1) else 1
  have hA₀_symm : A₀.IsSymm := by
    ext i j; simp only [A₀, Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  let X₀ : Matrix.SymmFrobenius n := Matrix.SymmFrobenius.ofIsSymm A₀ hA₀_symm
  have hX₀_mat : X₀.toMatrix = A₀ := Matrix.SymmFrobenius.toMatrix_ofIsSymm A₀ hA₀_symm
  have hX₀W : X₀ ∈ W := by
    refine ⟨Set.mem_iInter.mpr fun i ↦ Set.mem_iInter₂.mpr fun j hj ↦ ?_,
      Set.mem_iInter.mpr fun i ↦ ?_⟩
    · change 0 < X₀.toMatrix i j; rw [hX₀_mat]; simp [A₀, (Finset.ne_of_mem_erase hj).symm]
    · change ∑ j ∈ Finset.univ.erase i, X₀.toMatrix i j < X₀.toMatrix i i; rw [hX₀_mat]
      have hcongr : ∀ j ∈ Finset.univ.erase i, A₀ i j = (1 : ℝ) := fun j hj ↦ by
        simp [A₀, (Finset.ne_of_mem_erase hj).symm]
      have hsum : ∑ j ∈ Finset.univ.erase i, A₀ i j = ((Finset.univ.erase i).card : ℝ) := by
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle : ((Finset.univ.erase i).card : ℝ) ≤ Fintype.card n := by
        exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := i)).trans_eq Finset.card_univ
      have hii : A₀ i i = 2 * (Fintype.card n : ℝ) + 1 := by simp [A₀]
      rw [hsum, hii]; linarith
  exact isSolid_iff.mpr ⟨X₀, mem_interior.mpr ⟨W, hW_sub, hW_open, hX₀W⟩⟩

end CpCone

/-! ### 2. Cone chain $\mathcal{CP}^n \subseteq \mathcal{CPSD}^n \subseteq \mathcal{DNN}^n$ -/

section ConeChain
variable (n : Type*) [Fintype n]

/-- Inclusion $\mathcal{CP}^n \subseteq \mathcal{CPSD}^n$ on `Matrix.SymmFrobenius n`. -/
theorem cpCone_subset_cpsdCone :
    (cpCone n : Set (Matrix.SymmFrobenius n)) ⊆
      (cpsdCone n : Set (Matrix.SymmFrobenius n)) :=
  fun _ hX ↦ mem_cpsdCone_iff.mpr hX.isCompletelyPosSemidef

/-- Inclusion `cpCone n ≤ dnnCone n`. -/
theorem cpCone_le_dnnCone : cpCone n ≤ dnnCone n :=
  fun _ hX ↦ mem_dnnCone_iff.mpr hX.isDoublyNonneg

/-- `cpCone n` is salient (pointed). -/
theorem isSalient_cpCone : (cpCone n).IsSalient := (isSalient_dnnCone n).anti (cpCone_le_dnnCone n)

/-- `cpCone n` is regular (both salient and solid). -/
theorem isRegular_cpCone : (cpCone n).IsRegular := ⟨isSalient_cpCone n, isSolid_cpCone n⟩

/-- `dnnCone n` is solid (has nonempty topological interior). -/
theorem isSolid_dnnCone : (dnnCone n).IsSolid := (isSolid_cpCone n).mono (cpCone_le_dnnCone n)

/-- `dnnCone n` is regular (both salient and solid). -/
theorem isRegular_dnnCone : (dnnCone n).IsRegular := ⟨isSalient_dnnCone n, isSolid_dnnCone n⟩

/-- Full-dimensionality of `cpsdCone n`: its topological interior is nonempty. -/
theorem interior_cpsdCone_nonempty :
    (interior (cpsdCone n : Set (Matrix.SymmFrobenius n))).Nonempty :=
  Set.Nonempty.mono (interior_mono (cpCone_subset_cpsdCone n))
    (isSolid_cpCone n).interior_nonempty

end ConeChain

end Papers.arxiv_2012_06471
