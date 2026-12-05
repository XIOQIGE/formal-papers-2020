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
public import Papers.arxiv_2011_15094.TransferMatrix
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic `k`-Slice Marginals, Correlation Decay, and Constant-Trajectory Lower Bounds

Using the spectral decomposition of the `2 × 2` transfer matrix `tmMat a ω` from
`TransferMatrix.lean`, this module establishes exact pinned-slice formulas, single-slice and
`k`-slice spike-region probabilities, and universal constant-trajectory lower bounds:

- `cycGap`, `sum_singleSpinWeight_pinned`, `singleSpinZ_eq_add_pow`:
  exact path-integral matrix-power representation of single-spin marginals and `Z₁ = λ_+^L + λ_-^L`.
- `singleSpin_slice_prob`, `tiltedPMF_single_slice_spikeRegion`, `tiltedPMF_expect_spikeTime`,
  `tiltedPMF_expect_avgHamming`: exact single-slice `Bin(n, p_L)` law and expectations under
  `tiltedPMF` (and hence `spikelessPMF`).
- `tiltedPMF_k_slice_spikeRegion_dist_le`: additive `k`-slice correlation decay bound
  `|ℙ[∀ r, x (t r) ∈ R] - (binomSpikeProb n η p_∞)^k| ≤ n (2^k ∑ r, r^(cycGap t r) + r^L)`.
- `spikelessPartitionFn_le`, `spikelessPMF_const_ge`, `spikeless_spikeTime_moment_ge_const`,
  `spikeless_spikeTime_mgf_ge_const`: universal lower bounds `2^(-n) exp (-n β)` on constant
  trajectories, moments, and the spike-time MGF.
-/

public section

namespace Papers.arxiv_2011_15094

open scoped BigOperators Real Matrix

/-! ### Segment Sums and Cyclic `k`-Slice Matrix-Power Representation -/

private theorem matrix_pow_apply_eq_sum_paths (M : Matrix Bool Bool ℝ) (d : ℕ) (u v : Bool) :
    (M ^ d) u v =
      ∑ z : {f : Fin (d + 1) → Bool // f 0 = u ∧ f (Fin.last d) = v},
        ∏ t : Fin d, M (z.1 t.castSucc) (z.1 t.succ) := by
  induction d generalizing v with
  | zero =>
    by_cases huv : u = v
    · subst huv
      have huniq : Unique {f : Fin 1 → Bool // f 0 = u ∧ f (Fin.last 0) = u} :=
        { default := ⟨fun _ ↦ u, rfl, rfl⟩
          uniq := fun ⟨f, hf0, _⟩ ↦ by
            ext i; fin_cases i; exact hf0 }
      rw [Fintype.sum_unique]
      simp
    · have hemp : IsEmpty {f : Fin 1 → Bool // f 0 = u ∧ f (Fin.last 0) = v} :=
        ⟨fun ⟨f, hf0, hfl⟩ ↦ huv (hf0.symm.trans hfl)⟩
      rw [Fintype.sum_empty]
      simp [huv]
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    let e : (Σ w : Bool, {f : Fin (d + 1) → Bool // f 0 = u ∧ f (Fin.last d) = w}) ≃
        {f : Fin (d + 2) → Bool // f 0 = u ∧ f (Fin.last (d + 1)) = v} :=
      { toFun := fun ⟨_, ⟨f, hf0, _⟩⟩ ↦
          ⟨Fin.snoc f v, by simp [Fin.snoc, hf0], by simp⟩
        invFun := fun ⟨g, hg0, _⟩ ↦
          ⟨g (Fin.last d).castSucc, ⟨fun t ↦ g t.castSucc, hg0, rfl⟩⟩
        left_inv := fun ⟨w, ⟨f, hf0, hfw⟩⟩ ↦ by
          have hw : (Fin.snoc f v : Fin (d + 2) → Bool) (Fin.last d).castSucc = w := by
            rw [Fin.snoc_castSucc, hfw]
          refine Sigma.ext hw ?_
          rw [Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hw])]
          funext t
          simp only [Fin.snoc_castSucc]
        right_inv := fun ⟨g, hg0, hgv⟩ ↦ by
          ext t
          refine Fin.lastCases ?_ (fun j ↦ ?_) t
          · simp [hgv]
          · simp only [Fin.snoc_castSucc] }
    rw [← Fintype.sum_sigma']
    refine Fintype.sum_equiv e _ _ fun ⟨w, ⟨f, hf0, hfw⟩⟩ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      have h1 : (Fin.snoc f v : Fin (d + 2) → Bool) t.castSucc.castSucc = f t.castSucc := by
        simp only [Fin.snoc_castSucc]
      have h2 : (Fin.snoc f v : Fin (d + 2) → Bool) t.castSucc.succ = f t.succ := by
        have hidx : t.castSucc.succ = t.succ.castSucc := rfl
        rw [hidx]
        simp only [Fin.snoc_castSucc]
      rw [h1, h2]
    · have h1 : (Fin.snoc f v : Fin (d + 2) → Bool) (Fin.last d).castSucc = w := by
        rw [Fin.snoc_castSucc, hfw]
      have h2 : (Fin.snoc f v : Fin (d + 2) → Bool) (Fin.last d).succ = v := by
        have hidx : (Fin.last d).succ = Fin.last (d + 1) := rfl
        rw [hidx]; simp
      rw [h1, h2]

/-- Cyclic gap from `t r` to `t (nextSlice r)` for a strictly increasing tuple `t : Fin k → Fin L`.
-/
def cycGap {k L : ℕ} (t : Fin k → Fin L) (r : Fin k) : ℕ :=
  if h : r.val + 1 < k then
    (t ⟨r.val + 1, h⟩).val - (t r).val
  else
    L - (t r).val + (t ⟨0, lt_of_le_of_lt (Nat.zero_le _) r.isLt⟩).val

/-- Equational lemma for `cycGap`. -/
theorem cycGap_eq {k L : ℕ} (t : Fin k → Fin L) (r : Fin k) :
    cycGap t r =
      if h : r.val + 1 < k then
        (t ⟨r.val + 1, h⟩).val - (t r).val
      else
        L - (t r).val + (t ⟨0, lt_of_le_of_lt (Nat.zero_le _) r.isLt⟩).val := by
  rfl

/-- Every cyclic gap of a strictly increasing tuple is positive (`≥ 1`). -/
theorem cycGap_pos {k L : ℕ} {t : Fin k → Fin L} (ht : StrictMono t) (r : Fin k) :
    0 < cycGap t r := by
  unfold cycGap
  split_ifs with h
  · have hlt : (t r).val < (t ⟨r.val + 1, h⟩).val := ht (by change r.val < r.val + 1; omega)
    omega
  · have hlt : (t r).val < L := (t r).isLt
    omega

/-- The cyclic gaps of a nonempty strictly increasing tuple sum to `L`. -/
theorem sum_cycGap {k L : ℕ} (hk : 0 < k) {t : Fin k → Fin L} (ht : StrictMono t) :
    ∑ r : Fin k, cycGap t r = L := by
  let g : ℕ → ℕ := fun j ↦ if h : j < k then cycGap t ⟨j, h⟩ else 0
  have hprefix : ∀ m : ℕ, (hm : m < k) →
      ∑ j ∈ Finset.range m, g j = (t ⟨m, hm⟩).val - (t ⟨0, hk⟩).val := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hgm : g m = (t ⟨m + 1, hm⟩).val - (t ⟨m, by omega⟩).val := by
        dsimp only [g]
        simp only [show m < k by omega, ↓reduceDIte]
        unfold cycGap; simp [hm]
      rw [hgm]
      have h1 : (t ⟨0, hk⟩).val ≤ (t ⟨m, by omega⟩).val :=
        ht.monotone (by change 0 ≤ m; omega)
      have h2 : (t ⟨m, by omega⟩).val ≤ (t ⟨m + 1, hm⟩).val :=
        ht.monotone (by change m ≤ m + 1; omega)
      omega
  have htotal : ∑ r : Fin k, cycGap t r = ∑ j ∈ Finset.range k, g j := by
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    simp [j.isLt]
  rw [htotal]
  have hk_eq : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk_eq, Finset.sum_range_succ]
  rw [hprefix (k - 1) (by omega)]
  have hlast : g (k - 1) = L - (t ⟨k - 1, by omega⟩).val + (t ⟨0, hk⟩).val := by
    dsimp only [g]
    simp only [show k - 1 < k by omega, ↓reduceDIte]
    unfold cycGap
    have hnot : ¬ ((k - 1) + 1 < k) := by omega
    simp [hnot]
  rw [hlast]
  have h1 : (t ⟨0, hk⟩).val ≤ (t ⟨k - 1, by omega⟩).val :=
    ht.monotone (by change 0 ≤ k - 1; omega)
  have h2 : (t ⟨k - 1, by omega⟩).val < L := (t ⟨k - 1, by omega⟩).isLt
  omega

private def shiftSliceEquiv {L : ℕ} (c : ℕ) : Fin L ≃ Fin L where
  toFun i := ⟨(i.val + c) % L, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  invFun i :=
    ⟨(i.val + (L - c % L)) % L, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  left_inv i := by
    ext
    have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    change ((i.val + c) % L + (L - c % L)) % L = i.val
    have h1 : (i.val + c) % L + (L - c % L) ≡ i.val + (c % L + (L - c % L)) [MOD L] := by
      have hm := Nat.ModEq.add_right (L - c % L) (Nat.mod_modEq (i.val + c) L)
      have hm2 := Nat.ModEq.add_left i.val (Nat.mod_modEq c L).symm
      have hm3 := Nat.ModEq.add_right (L - c % L) hm2
      simpa [Nat.add_assoc] using hm.trans hm3
    have h2 : c % L + (L - c % L) = L := by have := Nat.mod_lt c hL; omega
    rw [Nat.ModEq] at h1
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    change ((i.val + (L - c % L)) % L + c) % L = i.val
    have h1 : (i.val + (L - c % L)) % L + c ≡ i.val + ((L - c % L) + c % L) [MOD L] := by
      have hm := Nat.ModEq.add_right c (Nat.mod_modEq (i.val + (L - c % L)) L)
      have hm2 := Nat.ModEq.add_left i.val (Nat.mod_modEq c L).symm
      have hm3 := Nat.ModEq.add_left (L - c % L) (Nat.mod_modEq c L).symm
      have hcomm : (i.val + (L - c % L)) + c ≡ i.val + ((L - c % L) + c % L) [MOD L] := by
        simpa [Nat.add_assoc] using Nat.ModEq.add_left i.val hm3
      exact hm.trans hcomm
    have h2 : (L - c % L) + c % L = L := by have := Nat.mod_lt c hL; omega
    rw [Nat.ModEq] at h1
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem shiftSliceEquiv_nextSlice {L : ℕ} (c : ℕ) (i : Fin L) :
    shiftSliceEquiv c (nextSlice i) = nextSlice (shiftSliceEquiv c i) := by
  ext
  change ((nextSlice i).val + c) % L = (nextSlice ⟨(i.val + c) % L, _⟩).val
  rw [nextSlice_val, nextSlice_val, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1; ring

private theorem singleSpinWeight_comp_shift {L : ℕ} (a ω : ℝ) (c : ℕ) (y : Fin L → Bool) :
    singleSpinWeight a ω (fun i ↦ y (shiftSliceEquiv c i)) = singleSpinWeight a ω y := by
  rw [singleSpinWeight_eq_prod, singleSpinWeight_eq_prod]
  refine Fintype.prod_equiv (shiftSliceEquiv c)
    (fun i ↦ tmMat a ω (y (shiftSliceEquiv c i)) (y (shiftSliceEquiv c (nextSlice i))))
    (fun i ↦ tmMat a ω (y i) (y (nextSlice i))) fun i ↦ ?_
  rw [shiftSliceEquiv_nextSlice]

private theorem sum_singleSpinWeight_pinned_zero {k L : ℕ} (hk : 0 < k)
    (a ω : ℝ) {t : Fin k → Fin L} (ht : StrictMono t) (ht0 : (t ⟨0, hk⟩).val = 0)
    (b : Fin k → Bool) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ ∀ r : Fin k, y (t r) = b r),
        singleSpinWeight a ω y =
      ∏ r : Fin k, (tmMat a ω ^ cycGap t r) (b r) (b (nextSlice r)) := by
  classical
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (t ⟨0, hk⟩).isLt
  have hhi_eq : ∀ r : Fin k,
      (t r).val + cycGap t r =
        if h : r.val + 1 < k then (t ⟨r.val + 1, h⟩).val else L := by
    intro r
    unfold cycGap
    split_ifs with h
    · have hlt : (t r).val < (t ⟨r.val + 1, h⟩).val := ht (by change r.val < r.val + 1; omega)
      omega
    · have hlt : (t r).val < L := (t r).isLt
      omega
  have hhi_le : ∀ r : Fin k, (t r).val + cycGap t r ≤ L := by
    intro r; rw [hhi_eq r]; split_ifs with h
    · exact (t ⟨r.val + 1, h⟩).isLt.le
    · exact le_rfl
  let locate : Fin L → Σ r : Fin k, Fin (cycGap t r) := fun i ↦
    let S := Finset.univ.filter (fun r : Fin k ↦ (t r).val ≤ i.val)
    have hS : S.Nonempty := ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    let r := S.max' hS
    have hr_le : (t r).val ≤ i.val := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hr_lt : i.val < (t r).val + cycGap t r := by
      rw [hhi_eq r]
      split_ifs with h
      · by_contra hge
        have hmem : ⟨r.val + 1, h⟩ ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
        have hle := Finset.le_max' S ⟨r.val + 1, h⟩ hmem
        change r.val + 1 ≤ r.val at hle
        omega
      · exact i.isLt
    ⟨r, ⟨i.val - (t r).val, by omega⟩⟩
  let segEquiv : (Σ r : Fin k, Fin (cycGap t r)) ≃ Fin L :=
    { toFun := fun ⟨r, s⟩ ↦ ⟨(t r).val + s.val, lt_of_lt_of_le (by omega) (hhi_le r)⟩
      invFun := locate
      left_inv := fun ⟨r, s⟩ ↦ by
        dsimp only [locate]
        have hs_lt : (t r).val + s.val < (t r).val + cycGap t r := by omega
        set S := Finset.univ.filter (fun r' : Fin k ↦ (t r').val ≤ (t r).val + s.val)
        have hS : S.Nonempty := ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
        have hmax : S.max' hS = r := by
          apply le_antisymm
          · refine Finset.max'_le S hS r fun r' hr' ↦ ?_
            have hr'_le : (t r').val ≤ (t r).val + s.val := (Finset.mem_filter.mp hr').2
            by_contra hgt
            have hlt : r < r' := not_le.mp hgt
            have hsucc : r.val + 1 < k := by have := r'.isLt; omega
            have hr1_le : ⟨r.val + 1, hsucc⟩ ≤ r' := by
              change r.val + 1 ≤ r'.val; exact hlt
            have h1 : (t ⟨r.val + 1, hsucc⟩).val ≤ (t r').val := ht.monotone hr1_le
            have h2 := hhi_eq r
            simp only [hsucc, ↓reduceDIte] at h2
            omega
          · exact Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hgap_eq : cycGap t (S.max' hS) = cycGap t r := congrArg (cycGap t) hmax
        refine Sigma.ext hmax ((Fin.heq_ext_iff hgap_eq).mpr ?_)
        change (t r).val + s.val - (t (S.max' hS)).val = s.val
        rw [hmax]
        omega
      right_inv := fun i ↦ by
        dsimp only [locate]
        let S := Finset.univ.filter (fun r : Fin k ↦ (t r).val ≤ i.val)
        have hS : S.Nonempty := ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
        have hr_le : (t (S.max' hS)).val ≤ i.val :=
          (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
        ext
        exact Nat.add_sub_of_le hr_le }
  let Seg (r : Fin k) :=
    {f : Fin (cycGap t r + 1) → Bool // f 0 = b r ∧ f (Fin.last (cycGap t r)) = b (nextSlice r)}
  let trajEquiv :
      {y : Fin L → Bool // ∀ r : Fin k, y (t r) = b r} ≃ (∀ r : Fin k, Seg r) :=
    { toFun := fun ⟨y, hy⟩ r ↦
        ⟨fun s ↦
          if h : s.val < cycGap t r then
            y (segEquiv ⟨r, ⟨s.val, h⟩⟩)
          else
            b (nextSlice r),
          by
            have hpos : 0 < cycGap t r := cycGap_pos ht r
            simp only [Fin.val_zero, hpos, ↓reduceDIte]
            have hseg0 : segEquiv ⟨r, ⟨0, hpos⟩⟩ = t r := by ext; simp [segEquiv]
            rw [hseg0, hy r],
          by simp⟩
      invFun := fun F ↦
        ⟨fun i ↦ (F (segEquiv.symm i).1).1 (segEquiv.symm i).2.castSucc, fun r ↦ by
          dsimp only
          have hpos : 0 < cycGap t r := cycGap_pos ht r
          have hsym : segEquiv.symm (t r) = ⟨r, ⟨0, hpos⟩⟩ := by
            rw [Equiv.symm_apply_eq]; ext; simp [segEquiv]
          rw [hsym]
          exact (F r).2.1⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        ext i
        dsimp only
        have hlt : (segEquiv.symm i).2.val < cycGap t (segEquiv.symm i).1 :=
          (segEquiv.symm i).2.isLt
        simp only [Fin.val_castSucc, hlt, ↓reduceDIte]
        have heq : (⟨(segEquiv.symm i).1, ⟨(segEquiv.symm i).2.val, hlt⟩⟩ :
            Σ r : Fin k, Fin (cycGap t r)) = segEquiv.symm i := rfl
        rw [heq, Equiv.apply_symm_apply]
      right_inv := fun F ↦ by
        funext r
        ext s
        dsimp only
        split_ifs with h
        · rw [Equiv.symm_apply_apply]
          rfl
        · have hs_last : s = Fin.last (cycGap t r) := by ext; simp; omega
          rw [hs_last, (F r).2.2] }
  have hlhs :
      ∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ ∀ r : Fin k, y (t r) = b r),
          singleSpinWeight a ω y =
        ∑ y : {y : Fin L → Bool // ∀ r : Fin k, y (t r) = b r}, singleSpinWeight a ω y.1 :=
    Finset.sum_subtype (p := fun y : Fin L → Bool ↦ ∀ r : Fin k, y (t r) = b r)
      (Finset.univ.filter fun y : Fin L → Bool ↦ ∀ r : Fin k, y (t r) = b r)
      (fun _ ↦ by simp) (fun y ↦ singleSpinWeight a ω y)
  rw [hlhs]
  simp_rw [matrix_pow_apply_eq_sum_paths, Fintype.prod_sum]
  refine Fintype.sum_equiv trajEquiv _ _ fun ⟨y, hy⟩ ↦ ?_
  rw [singleSpinWeight_eq_prod]
  rw [← Fintype.prod_equiv segEquiv
    (fun p ↦ tmMat a ω (y (segEquiv p)) (y (nextSlice (segEquiv p))))
    (fun i ↦ tmMat a ω (y i) (y (nextSlice i))) (fun _ ↦ rfl), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun s _ ↦ ?_
  dsimp only [trajEquiv, Equiv.coe_fn_mk]
  have hs1 : s.castSucc.val < cycGap t r := s.isLt
  simp only [hs1, ↓reduceDIte]
  congr 1
  by_cases hs2 : s.succ.val < cycGap t r
  · simp only [hs2, ↓reduceDIte]
    rw [Fin.val_succ] at hs2
    congr 1
    ext
    change (nextSlice ⟨(t r).val + s.val, _⟩).val = (t r).val + s.succ.val
    rw [nextSlice_val, Fin.val_succ]
    have hltL : (t r).val + s.val + 1 < L := by
      have := hhi_le r; omega
    rw [Nat.mod_eq_of_lt hltL]
    omega
  · simp only [hs2, ↓reduceDIte]
    have hs_end : s.val + 1 = cycGap t r := by simp [Fin.val_succ] at hs2; omega
    have hnext : nextSlice (segEquiv ⟨r, s⟩) = t (nextSlice r) := by
      ext
      change (nextSlice ⟨(t r).val + s.val, _⟩).val = (t (nextSlice r)).val
      rw [nextSlice_val]
      have hhi := hhi_eq r
      by_cases hrk : r.val + 1 < k
      · simp only [hrk, ↓reduceDIte] at hhi
        have hmod1 : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hrk
        have hltL : (t r).val + s.val + 1 < L := by
          have := (t ⟨r.val + 1, hrk⟩).isLt; omega
        rw [Nat.mod_eq_of_lt hltL]
        have hfin : nextSlice r = ⟨r.val + 1, hrk⟩ := by
          ext; rw [nextSlice_val, hmod1]
        rw [hfin]; omega
      · simp only [hrk, ↓reduceDIte] at hhi
        have hmod1 : (r.val + 1) % k = 0 := by
          have : r.val + 1 = k := by omega
          rw [this, Nat.mod_self]
        have hsumL : (t r).val + s.val + 1 = L := by omega
        rw [hsumL, Nat.mod_self]
        have hfin : nextSlice r = ⟨0, hk⟩ := by
          ext; rw [nextSlice_val, hmod1]
        rw [hfin, ht0]
    rw [hnext, hy (nextSlice r)]

/-- Exact pinned `k`-slice sum for a single spin along any strictly increasing tuple `t`. -/
theorem sum_singleSpinWeight_pinned {k L : ℕ} (hk : 0 < k)
    (a ω : ℝ) {t : Fin k → Fin L} (ht : StrictMono t) (b : Fin k → Bool) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ ∀ r : Fin k, y (t r) = b r),
        singleSpinWeight a ω y =
      ∏ r : Fin k, (tmMat a ω ^ cycGap t r) (b r) (b (nextSlice r)) := by
  classical
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (t ⟨0, hk⟩).isLt
  let c : ℕ := (t ⟨0, hk⟩).val
  let t' : Fin k → Fin L := fun r ↦ ⟨(t r).val - c, by have := (t r).isLt; omega⟩
  have ht'_mono : StrictMono t' := by
    intro r1 r2 hlt
    change (t r1).val - c < (t r2).val - c
    have h1 : c ≤ (t r1).val := ht.monotone (by change 0 ≤ r1.val; omega)
    have h2 : (t r1).val < (t r2).val := ht hlt
    omega
  have ht'0 : (t' ⟨0, hk⟩).val = 0 := by dsimp only [t', c]; omega
  have hgap : ∀ r : Fin k, cycGap t' r = cycGap t r := by
    intro r
    unfold cycGap
    split_ifs with h
    · dsimp only [t']
      have h1 : c ≤ (t r).val := ht.monotone (by change 0 ≤ r.val; omega)
      have h2 : (t r).val < (t ⟨r.val + 1, h⟩).val := ht (by change r.val < r.val + 1; omega)
      omega
    · dsimp only [t', c]
      have h1 : c ≤ (t r).val := ht.monotone (by change 0 ≤ r.val; omega)
      have h2 : (t r).val < L := (t r).isLt
      omega
  have hshift_t : ∀ r : Fin k, shiftSliceEquiv c (t' r) = t r := by
    intro r
    ext
    simp only [shiftSliceEquiv, Equiv.coe_fn_mk, t']
    have h1 : c ≤ (t r).val := ht.monotone (by change 0 ≤ r.val; omega)
    have h2 : (t r).val - c + c = (t r).val := by omega
    rw [h2, Nat.mod_eq_of_lt (t r).isLt]
  have hsum_eq :
      ∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ ∀ r : Fin k, y (t r) = b r),
          singleSpinWeight a ω y =
        ∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ ∀ r : Fin k, y (t' r) = b r),
          singleSpinWeight a ω y := by
    refine Finset.sum_bij (fun y _ ↦ fun i ↦ y (shiftSliceEquiv c i)) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      intro r; rw [hshift_t r]; exact hy r
    · intro y1 _ y2 _ heq
      funext i
      have h := congr_fun heq ((shiftSliceEquiv c).symm i)
      simpa using h
    · intro y' hy'
      refine ⟨fun i ↦ y' ((shiftSliceEquiv c).symm i), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
        intro r
        have h1 : (shiftSliceEquiv c).symm (t r) = t' r := by
          rw [Equiv.symm_apply_eq]; exact (hshift_t r).symm
        rw [h1]; exact hy' r
      · funext i; simp
    · intro y _
      exact (singleSpinWeight_comp_shift a ω c y).symm
  rw [hsum_eq, sum_singleSpinWeight_pinned_zero hk a ω ht'_mono ht'0 b]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [hgap r]

/-- Exact single-spin partition function identity `singleSpinZ L a ω = λ_+^L + λ_-^L`. -/
theorem singleSpinZ_eq_add_pow {L : ℕ} (hL : 0 < L) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    singleSpinZ L a ω = tmLambdaPlus a ω ^ L + tmLambdaMinus a ω ^ L := by
  classical
  let t0 : Fin 1 → Fin L := fun _ ↦ ⟨0, hL⟩
  have ht0 : StrictMono t0 := fun a b h ↦ by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _)
  have hgap0 : cycGap t0 0 = L := by unfold cycGap; simp [t0]
  have hpart :
      singleSpinZ L a ω =
        ∑ b : Bool,
          ∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ ∀ r : Fin 1, y (t0 r) = b),
            singleSpinWeight a ω y := by
    rw [singleSpinZ_eq_sum, Fintype.sum_bool, ← Finset.sum_union]
    · congr 1
      ext y
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      cases h : y ⟨0, hL⟩
      · right; intro r; fin_cases r; exact h
      · left; intro r; fin_cases r; exact h
    · rw [Finset.disjoint_left]
      intro y h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have := (h1 0).symm.trans (h2 0)
      cases this
  rw [hpart]
  have hterm : ∀ b : Bool,
      ∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ ∀ r : Fin 1, y (t0 r) = b),
          singleSpinWeight a ω y = (tmMat a ω ^ L) b b := fun b ↦ by
    have h := sum_singleSpinWeight_pinned (k := 1) Nat.zero_lt_one a ω ht0 (fun _ ↦ b)
    simpa [hgap0] using h
  simp_rw [hterm, Fintype.sum_bool, tmMat_pow_eq ha hω L]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    tmProjPlus_true_true, tmProjPlus_false_false ha hω,
    tmProjMinus_true_true ha hω, tmProjMinus_false_false]
  ring

/-- Exact single-slice single-spin probability: `ℙ[y i = b] = bernProb (tmPFinite L a ω) b`. -/
theorem singleSpin_slice_prob {L : ℕ} (hL : 0 < L) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (i : Fin L) (b : Bool) :
    (∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ y i = b), singleSpinWeight a ω y) /
        singleSpinZ L a ω =
      bernProb (tmPFinite L a ω) b := by
  classical
  let ti : Fin 1 → Fin L := fun _ ↦ i
  have hti : StrictMono ti := fun a b h ↦ by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _)
  have hgapi : cycGap ti 0 = L := by
    unfold cycGap; simp [ti]
  have hfilt :
      Finset.univ.filter (fun y : Fin L → Bool ↦ y i = b) =
        Finset.univ.filter (fun y : Fin L → Bool ↦ ∀ r : Fin 1, y (ti r) = b) := by
    ext y; simp [ti]
  rw [hfilt]
  have hnum := sum_singleSpinWeight_pinned (k := 1) Nat.zero_lt_one a ω hti (fun _ ↦ b)
  simp only [Fin.prod_univ_one, hgapi] at hnum
  rw [hnum, singleSpinZ_eq_add_pow hL ha hω, tmMat_pow_eq ha hω L]
  have hlp : 0 < tmLambdaPlus a ω := tmLambdaPlus_pos ha hω
  have hr_def : tmLambdaMinus a ω = tmRatio a ω * tmLambdaPlus a ω := by
    rw [tmRatio_eq_div]; field_simp [hlp.ne']
  have hden1 : 1 + tmRatio a ω ^ L ≠ 0 := by
    have := tmRatio_pos ha hω; positivity
  cases b
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      tmProjPlus_false_false ha hω, tmProjMinus_false_false,
      bernProb_false, tmPFinite_eq]
    rw [hr_def, mul_pow]
    field_simp [(pow_pos hlp L).ne', hden1]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      tmProjPlus_true_true, tmProjMinus_true_true ha hω,
      bernProb_true, tmPFinite_eq]
    rw [hr_def, mul_pow]
    field_simp [(pow_pos hlp L).ne', hden1]

/-! ### Exact Single-Slice Marginals and Expectations under `tiltedPMF` -/

/-- Exact single-slice spike-region probability under `tiltedPMF`: for every slice `i : Fin L`,
`ℙ[x i ∈ spikeRegion n η] = binomSpikeProb n η (tmPFinite L a ω)`. -/
theorem tiltedPMF_single_slice_spikeRegion {n L : ℕ} (hL : 0 < L) {a ω : ℝ}
    (ha : 0 < a) (hω : 0 < ω) (η : ℝ) (i : Fin L) :
    pmfProb (tiltedPMF n L ha hω) {x | x i ∈ spikeRegion n η} =
      binomSpikeProb n η (tmPFinite L a ω) := by
  classical
  rw [pmfProb_eq_sum]
  simp only [Set.mem_ofPred_eq]
  have hsum :
      ∑ x ∈ Finset.univ.filter (fun x : Fin L → Fin n → Bool ↦ x i ∈ spikeRegion n η),
          (tiltedPMF n L ha hω x).toReal =
        ∑ w : Fin n → Bool,
          if w ∈ spikeRegion n η then
            ∑ x ∈ Finset.univ.filter (fun x : Fin L → Fin n → Bool ↦ x i = w),
              (tiltedPMF n L ha hω x).toReal
          else 0 := by
    rw [← Finset.sum_filter]
    have hbi :
        Finset.univ.filter (fun x : Fin L → Fin n → Bool ↦ x i ∈ spikeRegion n η) =
          (Finset.univ.filter (fun w : Fin n → Bool ↦ w ∈ spikeRegion n η)).biUnion
            (fun w ↦ Finset.univ.filter (fun x : Fin L → Fin n → Bool ↦ x i = w)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun hx ↦ ⟨x i, hx, rfl⟩, fun ⟨w, hw, heq⟩ ↦ heq ▸ hw⟩
    rw [hbi, Finset.sum_biUnion]
    intro w1 _ w2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [hsum, ← sum_prod_bernProb_spikeRegion]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hw
  · simp_rw [tiltedPMF_apply_toReal_eq_prod]
    let e : {x : Fin L → Fin n → Bool // x i = w} ≃
        (∀ j : Fin n, {y : Fin L → Bool // y i = w j}) :=
      { toFun := fun ⟨x, hx⟩ j ↦ ⟨fun t ↦ x t j, congr_fun hx j⟩
        invFun := fun F ↦ ⟨fun t j ↦ (F j).1 t, funext fun j ↦ (F j).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun x : Fin L → Fin n → Bool ↦ x i = w),
            ∏ j : Fin n, (singleSpinWeight a ω (fun t ↦ x t j) / singleSpinZ L a ω) =
          ∑ x : {x : Fin L → Fin n → Bool // x i = w},
            ∏ j : Fin n, (singleSpinWeight a ω (fun t ↦ x.1 t j) / singleSpinZ L a ω) :=
      Finset.sum_subtype (p := fun x : Fin L → Fin n → Bool ↦ x i = w)
        (Finset.univ.filter fun x : Fin L → Fin n → Bool ↦ x i = w)
        (fun _ ↦ by simp)
        (fun x ↦ ∏ j : Fin n, (singleSpinWeight a ω (fun t ↦ x t j) / singleSpinZ L a ω))
    rw [h1, Fintype.sum_equiv e
      (fun x : {x : Fin L → Fin n → Bool // x i = w} ↦
        ∏ j : Fin n, (singleSpinWeight a ω (fun t ↦ x.1 t j) / singleSpinZ L a ω))
      (fun F ↦ ∏ j : Fin n, (singleSpinWeight a ω (F j).1 / singleSpinZ L a ω)) (fun _ ↦ rfl),
      ← Fintype.prod_sum
        (fun j : Fin n ↦ fun y : {y : Fin L → Bool // y i = w j} ↦
          singleSpinWeight a ω y.1 / singleSpinZ L a ω)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h2 :
        ∑ y : {y : Fin L → Bool // y i = w j}, (singleSpinWeight a ω y.1 / singleSpinZ L a ω) =
          (∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ y i = w j),
              singleSpinWeight a ω y) / singleSpinZ L a ω := by
      rw [Finset.sum_div]
      exact (Finset.sum_subtype (p := fun y : Fin L → Bool ↦ y i = w j)
        (Finset.univ.filter fun y : Fin L → Bool ↦ y i = w j)
        (fun _ ↦ by simp) (fun y ↦ singleSpinWeight a ω y / singleSpinZ L a ω)).symm
    rw [h2, singleSpin_slice_prob hL ha hω i (w j)]
  · rfl

/-- Exact expectation of `spikeTime` under `tiltedPMF`:
`𝔼[ST] = L * binomSpikeProb n η (tmPFinite L a ω)`. -/
theorem tiltedPMF_expect_spikeTime {n L : ℕ} (hL : 0 < L) {a ω : ℝ}
    (ha : 0 < a) (hω : 0 < ω) (η : ℝ) :
    pmfExpect (tiltedPMF n L ha hω) (fun x ↦ (spikeTime n L η x : ℝ)) =
      (L : ℝ) * binomSpikeProb n η (tmPFinite L a ω) := by
  classical
  rw [pmfExpect_eq_sum]
  simp_rw [spikeTime_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hslice : ∀ i : Fin L,
      ∑ x : Fin L → Fin n → Bool,
          (tiltedPMF n L ha hω x).toReal * (if x i ∈ spikeRegion n η then (1 : ℝ) else 0) =
        binomSpikeProb n η (tmPFinite L a ω) := by
    intro i
    rw [← tiltedPMF_single_slice_spikeRegion hL ha hω η i, pmfProb_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> ring
  simp_rw [hslice, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact expectation of the time-averaged Hamming weight `(1/L) ∑ i, |x_i|` under `tiltedPMF`:
`𝔼[H̄] = n * tmPFinite L a ω`. -/
theorem tiltedPMF_expect_avgHamming {n L : ℕ} (hL : 0 < L) {a ω : ℝ}
    (ha : 0 < a) (hω : 0 < ω) :
    pmfExpect (tiltedPMF n L ha hω)
        (fun x ↦ (∑ i : Fin L, (hammingWeight (x i) : ℝ)) / (L : ℝ)) =
      (n : ℝ) * tmPFinite L a ω := by
  classical
  have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  rw [pmfExpect_eq_sum]
  have hbit : ∀ (i : Fin L) (j : Fin n),
      ∑ x : Fin L → Fin n → Bool,
          (tiltedPMF n L ha hω x).toReal * (if x i j = true then (1 : ℝ) else 0) =
        tmPFinite L a ω := by
    intro i j
    simp_rw [tiltedPMF_apply_toReal_eq_prod]
    let e : (Fin L → Fin n → Bool) ≃ (Fin n → Fin L → Bool) := Equiv.piComm (fun _ _ ↦ Bool)
    rw [Fintype.sum_equiv e
      (fun x ↦ (∏ j' : Fin n, (singleSpinWeight a ω (fun t ↦ x t j') / singleSpinZ L a ω)) *
        (if x i j = true then (1 : ℝ) else 0))
      (fun Y ↦ (∏ j' : Fin n, (singleSpinWeight a ω (Y j') / singleSpinZ L a ω)) *
        (if Y j i = true then (1 : ℝ) else 0)) (fun _ ↦ rfl)]
    have hfactor : ∀ Y : Fin n → Fin L → Bool,
        (∏ j' : Fin n, (singleSpinWeight a ω (Y j') / singleSpinZ L a ω)) *
            (if Y j i = true then (1 : ℝ) else 0) =
          ∏ j' : Fin n,
            (singleSpinWeight a ω (Y j') / singleSpinZ L a ω) *
              (if j' = j then (if Y j' i = true then (1 : ℝ) else 0) else 1) := by
      intro Y
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single j]
      · simp
      · intro j' _ hne; simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun j' : Fin n ↦ fun y : Fin L → Bool ↦
      (singleSpinWeight a ω y / singleSpinZ L a ω) *
        (if j' = j then (if y i = true then (1 : ℝ) else 0) else 1))]
    rw [Finset.prod_eq_single j]
    · simp only [↓reduceIte]
      have h1 :
          ∑ y : Fin L → Bool,
              (singleSpinWeight a ω y / singleSpinZ L a ω) *
                (if y i = true then (1 : ℝ) else 0) =
            (∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ y i = true),
                singleSpinWeight a ω y) / singleSpinZ L a ω := by
        rw [Finset.sum_div, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> ring
      rw [h1, singleSpin_slice_prob hL ha hω i true, bernProb_true]
    · intro j' _ hne
      simp only [hne, ↓reduceIte, mul_one, ← Finset.sum_div, ← singleSpinZ_eq_sum]
      exact div_self (singleSpinZ_pos L ha hω).ne'
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hexp :
      ∑ x : Fin L → Fin n → Bool,
          (tiltedPMF n L ha hω x).toReal * ((∑ i : Fin L, (hammingWeight (x i) : ℝ)) / (L : ℝ)) =
        (∑ i : Fin L, ∑ j : Fin n,
          ∑ x : Fin L → Fin n → Bool,
            (tiltedPMF n L ha hω x).toReal * (if x i j = true then (1 : ℝ) else 0)) / (L : ℝ) := by
    rw [Finset.sum_div]
    simp_rw [mul_div_assoc', ← Finset.sum_div]
    congr 1
    simp_rw [hammingWeight_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hexp]
  simp_rw [hbit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hL_ne]

/-! ### `k`-Slice Product Telescoping and Additive Correlation Decay Bound -/

private theorem abs_prod_le_one_of_le_one {k : ℕ} (g : Fin k → ℝ) (hg : ∀ r, |g r| ≤ 1) :
    |∏ r : Fin k, g r| ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, abs_mul]
    have h1 := ih (fun r ↦ g r.castSucc) (fun r ↦ hg r.castSucc)
    have h2 := hg (Fin.last k)
    calc |∏ r : Fin k, g r.castSucc| * |g (Fin.last k)|
        ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private theorem abs_prod_sub_prod_le_sum {k : ℕ} (f g : Fin k → ℝ)
    (hf : ∀ r, |f r| ≤ 1) (hg : ∀ r, |g r| ≤ 1) :
    |∏ r : Fin k, f r - ∏ r : Fin k, g r| ≤ ∑ r : Fin k, |f r - g r| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit :
        (∏ r : Fin k, f r.castSucc) * f (Fin.last k) -
            (∏ r : Fin k, g r.castSucc) * g (Fin.last k) =
          ((∏ r : Fin k, f r.castSucc) - (∏ r : Fin k, g r.castSucc)) * f (Fin.last k) +
            (∏ r : Fin k, g r.castSucc) * (f (Fin.last k) - g (Fin.last k)) := by ring
    rw [hsplit]
    have hprod_g : |∏ r : Fin k, g r.castSucc| ≤ 1 :=
      abs_prod_le_one_of_le_one (fun r ↦ g r.castSucc) (fun r ↦ hg r.castSucc)
    have hstep1 := ih (fun r ↦ f r.castSucc) (fun r ↦ g r.castSucc)
      (fun r ↦ hf r.castSucc) (fun r ↦ hg r.castSucc)
    calc |((∏ r : Fin k, f r.castSucc) - (∏ r : Fin k, g r.castSucc)) * f (Fin.last k) +
            (∏ r : Fin k, g r.castSucc) * (f (Fin.last k) - g (Fin.last k))|
        ≤ |((∏ r : Fin k, f r.castSucc) - (∏ r : Fin k, g r.castSucc)) * f (Fin.last k)| +
            |(∏ r : Fin k, g r.castSucc) * (f (Fin.last k) - g (Fin.last k))| := abs_add_le _ _
      _ = |∏ r : Fin k, f r.castSucc - ∏ r : Fin k, g r.castSucc| * |f (Fin.last k)| +
            |∏ r : Fin k, g r.castSucc| * |f (Fin.last k) - g (Fin.last k)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (∑ r : Fin k, |f r.castSucc - g r.castSucc|) * 1 +
            1 * |f (Fin.last k) - g (Fin.last k)| :=
          add_le_add
            (mul_le_mul hstep1 (hf _) (abs_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
            (mul_le_mul_of_nonneg_right hprod_g (abs_nonneg _))
      _ = (∑ r : Fin k, |f r.castSucc - g r.castSucc|) + |f (Fin.last k) - g (Fin.last k)| := by
          ring

private theorem sum_abs_prod_sub_prod_le {α : Type*} [Fintype α] (n : ℕ) (P Q : α → ℝ)
    (hP0 : ∀ a, 0 ≤ P a) (hQ0 : ∀ a, 0 ≤ Q a)
    (hP1 : ∑ a : α, P a = 1) (hQ1 : ∑ a : α, Q a = 1) :
    ∑ w : Fin n → α, |∏ j : Fin n, P (w j) - ∏ j : Fin n, Q (w j)| ≤
      (n : ℝ) * ∑ a : α, |P a - Q a| := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun w ↦ (w 0, fun j ↦ w j.succ)
        invFun := fun ⟨a, w'⟩ ↦ Fin.cons a w'
        left_inv := fun w ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e _
      (fun p ↦ |P p.1 * (∏ j : Fin n, P (p.2 j)) - Q p.1 * (∏ j : Fin n, Q (p.2 j))|)
      (fun w ↦ by simp [e, Fin.prod_univ_succ]),
      Fintype.sum_prod_type]
    have hstep : ∀ a : α,
        ∑ w' : Fin n → α, |P a * (∏ j : Fin n, P (w' j)) - Q a * (∏ j : Fin n, Q (w' j))| ≤
          P a * (∑ w' : Fin n → α, |∏ j : Fin n, P (w' j) - ∏ j : Fin n, Q (w' j)|) +
            |P a - Q a| * (∑ w' : Fin n → α, ∏ j : Fin n, Q (w' j)) := by
      intro a
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w' _ ↦ ?_
      have hsplit : P a * (∏ j : Fin n, P (w' j)) - Q a * (∏ j : Fin n, Q (w' j)) =
          P a * (∏ j : Fin n, P (w' j) - ∏ j : Fin n, Q (w' j)) +
            (P a - Q a) * (∏ j : Fin n, Q (w' j)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hP0 a),
        abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hQ0 _)]
    have hsumQ : ∑ w' : Fin n → α, ∏ j : Fin n, Q (w' j) = 1 := by
      rw [← Fintype.prod_sum]; simp [hQ1]
    calc ∑ a : α, ∑ w' : Fin n → α,
            |P a * (∏ j : Fin n, P (w' j)) - Q a * (∏ j : Fin n, Q (w' j))|
        ≤ ∑ a : α, (P a * (∑ w' : Fin n → α, |∏ j : Fin n, P (w' j) - ∏ j : Fin n, Q (w' j)|) +
            |P a - Q a| * (∑ w' : Fin n → α, ∏ j : Fin n, Q (w' j))) :=
          Finset.sum_le_sum fun a _ ↦ hstep a
      _ = (∑ a : α, P a) * (∑ w' : Fin n → α, |∏ j : Fin n, P (w' j) - ∏ j : Fin n, Q (w' j)|) +
            (∑ a : α, |P a - Q a|) * 1 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsumQ]
      _ ≤ 1 * ((n : ℝ) * ∑ a : α, |P a - Q a|) + (∑ a : α, |P a - Q a|) * 1 := by
          rw [hP1]; linarith
      _ = ((n + 1 : ℕ) : ℝ) * ∑ a : α, |P a - Q a| := by push_cast; ring

/-- **`k`-slice correlation decay bound** for `tiltedPMF`: for any strictly increasing tuple
`t : Fin k → Fin L` (`k ≥ 1`),
`|ℙ[∀ r, x (t r) ∈ spikeRegion n η] - (binomSpikeProb n η p_∞)^k|` is bounded by
`n (2^k ∑ r, r^(cycGap t r) + r^L)`. -/
theorem tiltedPMF_k_slice_spikeRegion_dist_le {n k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (η : ℝ)
    {t : Fin k → Fin L} (ht : StrictMono t) :
    |pmfProb (tiltedPMF n L ha hω) {x | ∀ r : Fin k, x (t r) ∈ spikeRegion n η} -
        binomSpikeProb n η (tmPInf a ω) ^ k| ≤
      (n : ℝ) * ((2 : ℝ) ^ k * (∑ r : Fin k, tmRatio a ω ^ cycGap t r) + tmRatio a ω ^ L) := by
  classical
  have hlp : 0 < tmLambdaPlus a ω := tmLambdaPlus_pos ha hω
  have hr0 : 0 < tmRatio a ω := tmRatio_pos ha hω
  let Q : (Fin k → Bool) → ℝ := fun b ↦
    (∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ ∀ r : Fin k, y (t r) = b r),
        singleSpinWeight a ω y) / singleSpinZ L a ω
  let I : (Fin k → Bool) → ℝ := fun b ↦ ∏ r : Fin k, bernProb (tmPInf a ω) (b r)
  have hQ0 : ∀ b, 0 ≤ Q b := fun b ↦
    div_nonneg (Finset.sum_nonneg fun y _ ↦ (singleSpinWeight_pos ha hω y).le)
      (singleSpinZ_pos L ha hω).le
  have hI0 : ∀ b, 0 ≤ I b := fun b ↦
    Finset.prod_nonneg fun r _ ↦
      bernProb_nonneg (tmPInf_pos ha hω).le (tmPInf_lt_one ha hω).le (b r)
  have hQ1 : ∑ b : Fin k → Bool, Q b = 1 := by
    dsimp only [Q]
    rw [← Finset.sum_div]
    have hbi :
        ∑ b : Fin k → Bool,
            ∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ ∀ r : Fin k, y (t r) = b r),
              singleSpinWeight a ω y = singleSpinZ L a ω := by
      rw [singleSpinZ_eq_sum, ← Finset.sum_biUnion]
      · congr 1
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        exact ⟨fun r ↦ y (t r), fun _ ↦ rfl⟩
      · intro b1 _ b2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (funext fun r ↦ (h1 r).symm.trans (h2 r))
    rw [hbi, div_self (singleSpinZ_pos L ha hω).ne']
  have hI1 : ∑ b : Fin k → Bool, I b = 1 := by
    dsimp only [I]
    rw [← Fintype.prod_sum]
    simp_rw [sum_bernProb]
    simp
  have hL1_single :
      ∑ b : Fin k → Bool, |Q b - I b| ≤
        (2 : ℝ) ^ k * (∑ r : Fin k, tmRatio a ω ^ cycGap t r) + tmRatio a ω ^ L := by
    let N : (Fin k → Bool) → ℝ := fun b ↦
      ∏ r : Fin k, ((tmMat a ω ^ cycGap t r) (b r) (b (nextSlice r)) /
        tmLambdaPlus a ω ^ cycGap t r)
    have hN_eq : ∀ b, N b =
        (∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ ∀ r : Fin k, y (t r) = b r),
            singleSpinWeight a ω y) / tmLambdaPlus a ω ^ L := by
      intro b
      rw [sum_singleSpinWeight_pinned hk a ω ht b]
      dsimp only [N]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_cycGap hk ht]
    have hZ_div : singleSpinZ L a ω / tmLambdaPlus a ω ^ L = 1 + tmRatio a ω ^ L := by
      rw [singleSpinZ_eq_add_pow hL ha hω, add_div, div_self (pow_pos hlp L).ne',
        ← div_pow, ← tmRatio_eq_div]
    have hQ_eq : ∀ b, Q b = N b / (1 + tmRatio a ω ^ L) := by
      intro b
      dsimp only [Q]; rw [hN_eq b, ← hZ_div]
      field_simp [(pow_pos hlp L).ne', (singleSpinZ_pos L ha hω).ne']
    have hN0 : ∀ b, 0 ≤ N b := fun b ↦
      Finset.prod_nonneg fun r _ ↦ (tmMat_pow_div_mem_Icc ha hω _ _ _).1
    have hsumN : ∑ b : Fin k → Bool, N b = 1 + tmRatio a ω ^ L := by
      have h1 : (∑ b : Fin k → Bool, N b) / (1 + tmRatio a ω ^ L) = 1 := by
        rw [Finset.sum_div]; simpa only [← hQ_eq] using hQ1
      have hden : 0 < 1 + tmRatio a ω ^ L := by positivity
      rwa [div_eq_one_iff_eq hden.ne'] at h1
    have hNI : ∀ b, |N b - I b| ≤ ∑ r : Fin k, tmRatio a ω ^ cycGap t r := by
      intro b
      dsimp only [N, I]
      rw [← prod_tmProjPlus_cyclic ha hω b]
      refine (abs_prod_sub_prod_le_sum _ _ ?_ ?_).trans ?_
      · intro r
        have h := tmMat_pow_div_mem_Icc ha hω (cycGap t r) (b r) (b (nextSlice r))
        rw [abs_of_nonneg h.1]; exact h.2
      · intro r
        have h := tmProjPlus_mem_Icc ha hω (b r) (b (nextSlice r))
        rw [abs_of_nonneg h.1]; exact h.2
      · exact Finset.sum_le_sum fun r _ ↦
          abs_tmMat_pow_div_sub_tmProjPlus ha hω (cycGap t r) (b r) (b (nextSlice r))
    have hQN : ∑ b : Fin k → Bool, |Q b - N b| = tmRatio a ω ^ L := by
      have hden : 0 < 1 + tmRatio a ω ^ L := by positivity
      have hterm : ∀ b, |Q b - N b| = N b * (tmRatio a ω ^ L / (1 + tmRatio a ω ^ L)) := by
        intro b
        rw [hQ_eq b]
        have hid : N b / (1 + tmRatio a ω ^ L) - N b =
            -(N b * (tmRatio a ω ^ L / (1 + tmRatio a ω ^ L))) := by
          field_simp [hden.ne']; ring
        rw [hid, abs_neg, abs_of_nonneg (mul_nonneg (hN0 b) (by positivity))]
      simp_rw [hterm, ← Finset.sum_mul, hsumN]
      field_simp [hden.ne']
    have hsumNI :
        ∑ b : Fin k → Bool, |N b - I b| ≤
          ∑ _b : Fin k → Bool, ∑ r : Fin k, tmRatio a ω ^ cycGap t r :=
      Finset.sum_le_sum fun b _ ↦ hNI b
    calc ∑ b : Fin k → Bool, |Q b - I b|
        ≤ ∑ b : Fin k → Bool, (|Q b - N b| + |N b - I b|) :=
          Finset.sum_le_sum fun b _ ↦ abs_sub_le (Q b) (N b) (I b)
      _ = (∑ b : Fin k → Bool, |Q b - N b|) + ∑ b : Fin k → Bool, |N b - I b| :=
          Finset.sum_add_distrib
      _ ≤ tmRatio a ω ^ L + ∑ _b : Fin k → Bool, ∑ r : Fin k, tmRatio a ω ^ cycGap t r := by
          linarith [hQN, hsumNI]
      _ = (2 : ℝ) ^ k * (∑ r : Fin k, tmRatio a ω ^ cycGap t r) + tmRatio a ω ^ L := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
  let E : Set (Fin n → Fin k → Bool) := {W | ∀ r : Fin k, (fun j ↦ W j r) ∈ spikeRegion n η}
  have hP_event :
      pmfProb (tiltedPMF n L ha hω) {x | ∀ r : Fin k, x (t r) ∈ spikeRegion n η} =
        ∑ W ∈ Finset.univ.filter (· ∈ E), ∏ j : Fin n, Q (W j) := by
    rw [pmfProb_eq_sum]
    simp only [Set.mem_ofPred_eq]
    have hbi :
        Finset.univ.filter (fun x : Fin L → Fin n → Bool ↦ ∀ r : Fin k, x (t r) ∈ spikeRegion n η) =
          (Finset.univ.filter (· ∈ E)).biUnion
            (fun W ↦ Finset.univ.filter
              (fun x : Fin L → Fin n → Bool ↦ ∀ (j : Fin n) (r : Fin k), x (t r) j = W j r)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, E,
        Set.mem_ofPred_eq]
      constructor
      · intro hx
        exact ⟨fun j r ↦ x (t r) j, hx, fun _ _ ↦ rfl⟩
      · rintro ⟨W, hW, heq⟩ r
        have : x (t r) = fun j ↦ W j r := funext fun j ↦ heq j r
        rw [this]; exact hW r
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun W _ ↦ ?_
      simp_rw [tiltedPMF_apply_toReal_eq_prod]
      let e : {x : Fin L → Fin n → Bool // ∀ (j : Fin n) (r : Fin k), x (t r) j = W j r} ≃
          (∀ j : Fin n, {y : Fin L → Bool // ∀ r : Fin k, y (t r) = W j r}) :=
        { toFun := fun ⟨x, hx⟩ j ↦ ⟨fun i ↦ x i j, hx j⟩
          invFun := fun F ↦ ⟨fun i j ↦ (F j).1 i, fun j r ↦ (F j).2 r⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have h1 :
          ∑ x ∈ Finset.univ.filter
                (fun x : Fin L → Fin n → Bool ↦ ∀ (j : Fin n) (r : Fin k), x (t r) j = W j r),
              ∏ j : Fin n, (singleSpinWeight a ω (fun i ↦ x i j) / singleSpinZ L a ω) =
            ∑ x : {x : Fin L → Fin n → Bool // ∀ (j : Fin n) (r : Fin k), x (t r) j = W j r},
              ∏ j : Fin n, (singleSpinWeight a ω (fun i ↦ x.1 i j) / singleSpinZ L a ω) :=
        Finset.sum_subtype
          (p := fun x : Fin L → Fin n → Bool ↦ ∀ (j : Fin n) (r : Fin k), x (t r) j = W j r)
          (Finset.univ.filter fun x : Fin L → Fin n → Bool ↦
            ∀ (j : Fin n) (r : Fin k), x (t r) j = W j r)
          (fun _ ↦ by simp)
          (fun x ↦ ∏ j : Fin n, (singleSpinWeight a ω (fun i ↦ x i j) / singleSpinZ L a ω))
      rw [h1, Fintype.sum_equiv e
        (fun x : {x : Fin L → Fin n → Bool // ∀ (j : Fin n) (r : Fin k), x (t r) j = W j r} ↦
          ∏ j : Fin n, (singleSpinWeight a ω (fun i ↦ x.1 i j) / singleSpinZ L a ω))
        (fun F ↦ ∏ j : Fin n, (singleSpinWeight a ω (F j).1 / singleSpinZ L a ω)) (fun _ ↦ rfl),
        ← Fintype.prod_sum
          (fun j : Fin n ↦ fun y : {y : Fin L → Bool // ∀ r : Fin k, y (t r) = W j r} ↦
            singleSpinWeight a ω y.1 / singleSpinZ L a ω)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [Q]
      rw [Finset.sum_div]
      exact (Finset.sum_subtype
        (p := fun y : Fin L → Bool ↦ ∀ r : Fin k, y (t r) = W j r)
        (Finset.univ.filter fun y : Fin L → Bool ↦ ∀ r : Fin k, y (t r) = W j r)
        (fun _ ↦ by simp) (fun y ↦ singleSpinWeight a ω y / singleSpinZ L a ω)).symm
    · intro W1 _ W2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (funext fun j ↦ funext fun r ↦ (h1 j r).symm.trans (h2 j r))
  have hI_event :
      ∑ W ∈ Finset.univ.filter (· ∈ E), ∏ j : Fin n, I (W j) =
        binomSpikeProb n η (tmPInf a ω) ^ k := by
    let e : (Fin n → Fin k → Bool) ≃ (Fin k → Fin n → Bool) := Equiv.piComm (fun _ _ ↦ Bool)
    rw [Finset.sum_filter]
    rw [Fintype.sum_equiv e
      (fun W ↦ if W ∈ E then ∏ j : Fin n, I (W j) else 0)
      (fun U ↦ if ∀ r : Fin k, U r ∈ spikeRegion n η then
        ∏ r : Fin k, ∏ j : Fin n, bernProb (tmPInf a ω) (U r j) else 0)
      (fun W ↦ by
        dsimp only [E, Set.mem_ofPred_eq, e, I]
        congr 1; exact Finset.prod_comm)]
    have hprod_if : ∀ U : Fin k → Fin n → Bool,
        (if ∀ r : Fin k, U r ∈ spikeRegion n η then
          ∏ r : Fin k, ∏ j : Fin n, bernProb (tmPInf a ω) (U r j) else 0) =
        ∏ r : Fin k,
          (if U r ∈ spikeRegion n η then ∏ j : Fin n, bernProb (tmPInf a ω) (U r j) else 0) := by
      intro U
      by_cases hU : ∀ r : Fin k, U r ∈ spikeRegion n η
      · simp [hU]
      · simp only [hU, ↓reduceIte]
        push Not at hU
        obtain ⟨r0, hr0⟩ := hU
        exact (Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hr0])).symm
    simp_rw [hprod_if]
    rw [← Fintype.prod_sum (fun _ : Fin k ↦ fun w : Fin n → Bool ↦
      if w ∈ spikeRegion n η then ∏ j : Fin n, bernProb (tmPInf a ω) (w j) else 0)]
    simp_rw [sum_prod_bernProb_spikeRegion]
    simp
  rw [hP_event, ← hI_event, ← Finset.sum_sub_distrib]
  calc |∑ W ∈ Finset.univ.filter (· ∈ E), (∏ j : Fin n, Q (W j) - ∏ j : Fin n, I (W j))|
      ≤ ∑ W ∈ Finset.univ.filter (· ∈ E), |∏ j : Fin n, Q (W j) - ∏ j : Fin n, I (W j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ W : Fin n → Fin k → Bool, |∏ j : Fin n, Q (W j) - ∏ j : Fin n, I (W j)| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    _ ≤ (n : ℝ) * ∑ b : Fin k → Bool, |Q b - I b| :=
        sum_abs_prod_sub_prod_le n Q I hQ0 hI0 hQ1 hI1
    _ ≤ (n : ℝ) * ((2 : ℝ) ^ k * (∑ r : Fin k, tmRatio a ω ^ cycGap t r) + tmRatio a ω ^ L) :=
        mul_le_mul_of_nonneg_left hL1_single (Nat.cast_nonneg n)

/-! ### Universal Constant-Trajectory Lower Bounds -/

/-- Universal upper bound on the spike-less partition function:
`spikelessPartitionFn n L β s ≤ (2 * exp (β * (1 - s))) ^ n`. -/
theorem spikelessPartitionFn_le {n L : ℕ} (hL : 0 < L) {β s : ℝ}
    (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    spikelessPartitionFn n L β s ≤ (2 * Real.exp (β * (1 - s))) ^ n := by
  have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  rw [spikelessPartitionFn_eq_tiltedPartitionFn hL β s, tiltedPartitionFn_eq_pow,
    singleSpinZ_eq_add_pow hL (tmField_pos L β s) (trotterOmega_pos hL hβ hs1)]
  have ha0 : 0 < tmField L β s := tmField_pos L β s
  have ha1 : tmField L β s ≤ 1 := tmField_le_one hβ.le hs0
  have hω : 0 < trotterOmega L β s := trotterOmega_pos hL hβ hs1
  have hlp_le : tmLambdaPlus (tmField L β s) (trotterOmega L β s) ≤
      Real.exp (trotterOmega L β s) := tmLambdaPlus_le_exp ha0 ha1 hω
  have hlm_lt : tmLambdaMinus (tmField L β s) (trotterOmega L β s) <
      tmLambdaPlus (tmField L β s) (trotterOmega L β s) := tmLambdaMinus_lt_tmLambdaPlus ha0 hω
  have hpow : Real.exp (trotterOmega L β s) ^ L = Real.exp (β * (1 - s)) := by
    rw [← Real.exp_nat_mul]
    congr 1; rw [trotterOmega_eq]; field_simp [hL_ne]
  have hbase :
      tmLambdaPlus (tmField L β s) (trotterOmega L β s) ^ L +
          tmLambdaMinus (tmField L β s) (trotterOmega L β s) ^ L ≤
        2 * Real.exp (β * (1 - s)) := by
    have h1 : tmLambdaPlus (tmField L β s) (trotterOmega L β s) ^ L ≤ Real.exp (β * (1 - s)) := by
      rw [← hpow]
      exact pow_le_pow_left₀ (tmLambdaPlus_pos ha0 hω).le hlp_le L
    have h2 : tmLambdaMinus (tmField L β s) (trotterOmega L β s) ^ L ≤
        tmLambdaPlus (tmField L β s) (trotterOmega L β s) ^ L :=
      pow_le_pow_left₀ (tmLambdaMinus_pos ha0 hω).le hlm_lt.le L
    linarith
  exact pow_le_pow_left₀
    (add_nonneg (pow_nonneg (tmLambdaPlus_pos ha0 hω).le L)
      (pow_nonneg (tmLambdaMinus_pos ha0 hω).le L))
    hbase n

/-- Universal lower bound on the probability of every constant trajectory `fun _ ↦ w` under
`spikelessPMF`: `(spikelessPMF ... (fun _ ↦ w)).toReal ≥ 2^(-n) * exp (-n β)`. -/
theorem spikelessPMF_const_ge {n L : ℕ} (hL : 0 < L) {β s : ℝ}
    (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1) (w : Fin n → Bool) :
    ((2 : ℝ)⁻¹) ^ n * Real.exp (-(n : ℝ) * β) ≤
      (spikelessPMF n L hL hβ hs1 (fun _ ↦ w)).toReal := by
  have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  rw [spikelessPMF_apply_toReal]
  have hw_ge : Real.exp (-(β * s * (n : ℝ))) ≤ spikelessWeight n L β s (fun _ ↦ w) := by
    rw [spikelessWeight_eq, costWeight_eq, worldlineWeight_const, mul_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      spikelessCost_eq_hammingWeight]
    refine Real.exp_le_exp.mpr ?_
    have hhw : (hammingWeight w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hammingWeight_le w
    have h1 : -(β * s / (L : ℝ)) * ((L : ℝ) * (hammingWeight w : ℝ)) =
        -(β * s * (hammingWeight w : ℝ)) := by field_simp [hL_ne]
    rw [h1]
    nlinarith [mul_nonneg hβ.le hs0]
  have hZ_pos : 0 < spikelessPartitionFn n L β s := by
    rw [spikelessPartitionFn_eq_tiltedPartitionFn hL β s]
    exact tiltedPartitionFn_pos n L (tmField_pos L β s) (trotterOmega_pos hL hβ hs1)
  have hZ_le : spikelessPartitionFn n L β s ≤ (2 * Real.exp (β * (1 - s))) ^ n :=
    spikelessPartitionFn_le hL hβ hs0 hs1
  calc ((2 : ℝ)⁻¹) ^ n * Real.exp (-(n : ℝ) * β)
      = Real.exp (-(β * s * (n : ℝ))) / (2 * Real.exp (β * (1 - s))) ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul, inv_pow, ← div_eq_inv_mul]
        have hsum : Real.exp (-(n : ℝ) * β) =
            Real.exp (-(β * s * (n : ℝ))) / Real.exp ((n : ℝ) * (β * (1 - s))) := by
          rw [← Real.exp_sub]; congr 1; ring
        rw [hsum, div_div, mul_comm (Real.exp _)]
    _ ≤ Real.exp (-(β * s * (n : ℝ))) / spikelessPartitionFn n L β s :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hZ_pos hZ_le
    _ ≤ spikelessWeight n L β s (fun _ ↦ w) / spikelessPartitionFn n L β s :=
        div_le_div_of_nonneg_right hw_ge hZ_pos.le

/-- Universal constant-trajectory lower bound on all moments of `spikeTime`:
for `n ≥ 4`, `0 ≤ η`, `L ≥ 1`, `β > 0`, `0 ≤ s < 1`, and every `m : ℕ`,
`2^(-n) * exp (-n β) * L^m ≤ 𝔼[ST^m]`. -/
theorem spikeless_spikeTime_moment_ge_const {n L : ℕ} (hn : 4 ≤ n) (hL : 0 < L)
    {η β s : ℝ} (hη : 0 ≤ η) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1) (m : ℕ) :
    ((2 : ℝ)⁻¹) ^ n * Real.exp (-(n : ℝ) * β) * (L : ℝ) ^ m ≤
      pmfExpect (spikelessPMF n L hL hβ hs1) (fun x ↦ (spikeTime n L η x : ℝ) ^ m) := by
  obtain ⟨w, hw⟩ := spikeRegion_nonempty hn hη
  let x0 : Fin L → Fin n → Bool := fun _ ↦ w
  have hst : (spikeTime n L η x0 : ℝ) = (L : ℝ) := by
    classical
    rw [spikeTime_eq_sum]
    simp [x0, hw]
  rw [pmfExpect_eq_sum]
  have hsingle :
      (spikelessPMF n L hL hβ hs1 x0).toReal * (spikeTime n L η x0 : ℝ) ^ m ≤
        ∑ x : Fin L → Fin n → Bool,
          (spikelessPMF n L hL hβ hs1 x).toReal * (spikeTime n L η x : ℝ) ^ m :=
    Finset.single_le_sum
      (f := fun x ↦ (spikelessPMF n L hL hβ hs1 x).toReal * (spikeTime n L η x : ℝ) ^ m)
      (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity))
      (Finset.mem_univ x0)
  calc ((2 : ℝ)⁻¹) ^ n * Real.exp (-(n : ℝ) * β) * (L : ℝ) ^ m
      ≤ (spikelessPMF n L hL hβ hs1 x0).toReal * (L : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (spikelessPMF_const_ge hL hβ hs0 hs1 w) (by positivity)
    _ = (spikelessPMF n L hL hβ hs1 x0).toReal * (spikeTime n L η x0 : ℝ) ^ m := by rw [hst]
    _ ≤ ∑ x : Fin L → Fin n → Bool,
          (spikelessPMF n L hL hβ hs1 x).toReal * (spikeTime n L η x : ℝ) ^ m := hsingle

/-- Universal constant-trajectory lower bound on the MGF of `spikeTime`:
`2^(-n) * exp (-n β + λ L) ≤ 𝔼[exp (λ ST)]`. -/
theorem spikeless_spikeTime_mgf_ge_const {n L : ℕ} (hn : 4 ≤ n) (hL : 0 < L)
    {η β s : ℝ} (hη : 0 ≤ η) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1) (lam : ℝ) :
    ((2 : ℝ)⁻¹) ^ n * Real.exp (-(n : ℝ) * β + lam * (L : ℝ)) ≤
      pmfExpect (spikelessPMF n L hL hβ hs1)
        (fun x ↦ Real.exp (lam * (spikeTime n L η x : ℝ))) := by
  obtain ⟨w, hw⟩ := spikeRegion_nonempty hn hη
  let x0 : Fin L → Fin n → Bool := fun _ ↦ w
  have hst : (spikeTime n L η x0 : ℝ) = (L : ℝ) := by
    classical
    rw [spikeTime_eq_sum]
    simp [x0, hw]
  rw [pmfExpect_eq_sum]
  have hsingle :
      (spikelessPMF n L hL hβ hs1 x0).toReal * Real.exp (lam * (spikeTime n L η x0 : ℝ)) ≤
        ∑ x : Fin L → Fin n → Bool,
          (spikelessPMF n L hL hβ hs1 x).toReal * Real.exp (lam * (spikeTime n L η x : ℝ)) :=
    Finset.single_le_sum
      (f := fun x ↦
        (spikelessPMF n L hL hβ hs1 x).toReal * Real.exp (lam * (spikeTime n L η x : ℝ)))
      (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      (Finset.mem_univ x0)
  calc ((2 : ℝ)⁻¹) ^ n * Real.exp (-(n : ℝ) * β + lam * (L : ℝ))
      = ((2 : ℝ)⁻¹) ^ n * Real.exp (-(n : ℝ) * β) * Real.exp (lam * (L : ℝ)) := by
        rw [Real.exp_add]; ring
    _ ≤ (spikelessPMF n L hL hβ hs1 x0).toReal * Real.exp (lam * (L : ℝ)) :=
        mul_le_mul_of_nonneg_right (spikelessPMF_const_ge hL hβ hs0 hs1 w) (Real.exp_pos _).le
    _ = (spikelessPMF n L hL hβ hs1 x0).toReal * Real.exp (lam * (spikeTime n L η x0 : ℝ)) := by
        rw [hst]
    _ ≤ ∑ x : Fin L → Fin n → Bool,
          (spikelessPMF n L hL hβ hs1 x).toReal * Real.exp (lam * (spikeTime n L η x : ℝ)) :=
        hsingle

end Papers.arxiv_2011_15094
