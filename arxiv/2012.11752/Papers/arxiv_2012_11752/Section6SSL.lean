module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey A. Hogan and Joseph D. Lakey, "Some adjacency-invariant spaces on products of short
cycles", arXiv:2012.11752, https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2012_11752.Section6Fourier

/-!
# Level-Constant Subspace and Base-Space Dimensions on $\mathcal{C}_5^4$

This module formalizes the level-invariant subspace analysis from Section 6 of Hogan–Lakey
(`arXiv:2012.11752`) on $\mathcal{C}_5^4$:

1. **Level-constant space $\mathcal{V}_{0,0}$**:
   Constant action on strata (`eq_on_twoLevelSet_of_mem_levelConstantSpace`), adjacency invariance
   (`levelConstantSpace_invariant_adjOp`), and $\dim_{\mathbb{C}} Q(\mathcal{V}_{0,0}) = 6$
   (`finrank_spatialCutoff_levelConstantSpace`).
2. **Base-space dimensions and explicit witnesses**:
   $\dim_{\mathbb{C}} \mathcal{W}_{1,0,-1,0} = 4$ (`finrank_eigenBaseSpace_1_0_neg`),
   $\dim_{\mathbb{C}} \mathcal{W}_{1,0,1,0} = 3$ (`finrank_eigenBaseSpace_1_0_pos`),
   $\mathcal{W}_{0,1,\lambda} = \{0\}$ (`baseSpace_0_1_eq_singleton_zero`), and nonzero witnesses in
   $\mathcal{W}_{1,0,-1,0}$, $\mathcal{W}_{1,0,1,0}$, and $\mathcal{W}_{2,0,-2,0}$.

## Main declarations

- `Papers.arxiv_2012_11752.SSL.mem_baseSpace_zero_iff`, `levelConstantSpace`,
  `levelConstantSpace_le_invariantSpace`, `eq_on_twoLevelSet_of_genWord`,
  `eq_on_twoLevelSet_of_mem_levelConstantSpace`, `levelConstantSpace_invariant_adjOp`,
  `finrank_spatialCutoff_levelConstantSpace`.
- `Papers.arxiv_2012_11752.SSL.finrank_eigenBaseSpace_1_0_neg`,
  `finrank_eigenBaseSpace_1_0_pos`, `baseSpace_0_1_eq_singleton_zero`,
  `eigenBaseSpace_0_1_eq_bot`.
- `Papers.arxiv_2012_11752.SSL.baseWitnessC5_1_0_neg`, `baseWitnessC5_1_0_pos`,
  `baseWitnessC5_2_0_neg2` and their nonzero/membership theorems.

## Source correspondence

References to `hl_jfaa_2020.tex` (`arXiv:2012.11752`), Section 6:
- Lines 732–752 (algebraic base-space dimensions and vanishing matching the algebraic base strata
  of Table 2): `levelConstantSpace`, `mem_baseSpace_zero_iff`,
  `eq_on_twoLevelSet_of_mem_levelConstantSpace`, `levelConstantSpace_invariant_adjOp`,
  `finrank_spatialCutoff_levelConstantSpace`, `finrank_eigenBaseSpace_1_0_neg`,
  `finrank_eigenBaseSpace_1_0_pos`, `baseSpace_0_1_eq_singleton_zero`, `eigenBaseSpace_0_1_eq_bot`,
  `baseWitnessC5_1_0_neg`, `baseWitnessC5_1_0_pos`, `baseWitnessC5_2_0_neg2`.

## Formalization Notes

Line 750 writes "in the kernel of $A_0$" where lines 746–749 (orthogonality to constants on
$\Sigma_{1,0}$) refer to $\ker A_-$ (`extInnerAdjOp 4 f = 0`); $A_0$ vanishes identically on
$\Sigma_{1,0}$ (`finrank_eigenBaseSpace_1_0_pos`, `Errata.c5_line750_ker_a0_counterexample`).
-/

public section

namespace Papers.arxiv_2012_11752.SSL

open Finset
open Papers.arxiv_2012_11752.C5

private lemma zmod5_level1' {x : ZMod 5} : coordLevel 5 x = 1 ↔ x = 1 ∨ x = 4 := by
  revert x; decide
private lemma zmod5_level2' {x : ZMod 5} : coordLevel 5 x = 2 ↔ x = 2 ∨ x = 3 := by
  revert x; decide
private lemma zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr rfl)))]

/-! ### 3. Level-Constant Subspace `V_{0,0}` and Its Spatial Truncation -/

private lemma mem_twoLevelSet_zero_zero_iff {N : ℕ} {v : Fin N → ZMod 5} :
    v ∈ twoLevelSet 5 N 0 0 ↔ v = 0 := by
  rw [mem_twoLevelSet_iff]; refine ⟨fun ⟨hp, hq⟩ ↦ funext fun k ↦ ?_, fun hv ↦ ?_⟩
  · have h1 : coordLevel 5 (v k) ≠ 1 :=
      fun h ↦ Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩) hp
    have h2 : coordLevel 5 (v k) ≠ 2 :=
      fun h ↦ Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩) hq
    have hle := coordLevel_le_two (v k); exact (coordLevel_eq_zero_iff 5).mp (by omega)
  · subst hv; simp [coordLevel_zero]

/-- Characterization of `C5.baseSpace 4 0 0 0` as scalar multiples of the origin indicator. -/
theorem mem_baseSpace_zero_iff (f : (Fin 4 → ZMod 5) → ℂ) :
    f ∈ C5.baseSpace 4 0 0 0 ↔ f = f 0 • (fun v ↦ if v = 0 then (1 : ℂ) else 0) := by
  refine ⟨fun hf ↦ funext fun v ↦ ?_, fun hf ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hv0 : v = 0
    · subst hv0; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hv0 h).elim, mul_zero]
      exact (mem_supportedOn_iff.mp hf.1) v (mt mem_twoLevelSet_zero_zero_iff.mp hv0)
  · rw [hf]
    have hsupp : (f 0 • fun v : Fin 4 → ZMod 5 ↦ if v = 0 then (1 : ℂ) else 0) ∈
        supportedOn (twoLevelSet 5 4 0 0) :=
      mem_supportedOn_iff.mpr fun v hv ↦ by
        simp [show v ≠ 0 from fun h0 ↦ hv (mem_twoLevelSet_zero_zero_iff.mpr h0)]
    refine mem_baseSpace_q_zero_iff.mpr (mem_eigenBaseSpace_iff.mpr
      ⟨hsupp, extInnerAdjOp_eq_zero_of_p_zero hsupp, intInnerAdjOp_eq_zero_of_q_zero hsupp, ?_,
        by rw [neutralAdjOp_eq_zero_of_supportedOn_q_zero hsupp, zero_smul]⟩)
    rw [zero_smul]; ext v; rw [levelOneReflectOp_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : coordLevel 5 (v k) = 1 := (Finset.mem_filter.mp hk).2
    have hne : coordReflect k v ≠ 0 := fun heq ↦ by
      have hk0 := congrFun heq k
      simp only [coordReflect_apply_same, Pi.zero_apply, neg_eq_zero] at hk0
      rw [hk0, coordLevel_zero] at hk1; omega
    simp [hne]

private def twoLevelInd (N p q : ℕ) : (Fin N → ZMod 5) → ℂ :=
  fun v ↦ if v ∈ twoLevelSet 5 N p q then 1 else 0

private lemma twoLevelInd_mem_supportedOn (N p q : ℕ) :
    twoLevelInd N p q ∈ supportedOn (twoLevelSet 5 N p q) :=
  mem_supportedOn_iff.mpr fun v hv ↦ by simp [twoLevelInd, hv]

private theorem card_filter_level_add_single {N : ℕ} (v : Fin N → ZMod 5) (k : Fin N)
    (c : ZMod 5) (ℓ : ℕ) :
    (Finset.univ.filter fun j ↦ coordLevel 5 ((v + Pi.single k c : Fin N → ZMod 5) j) = ℓ).card +
      (if coordLevel 5 (v k) = ℓ then 1 else 0) =
    (Finset.univ.filter fun j ↦ coordLevel 5 (v j) = ℓ).card +
      (if coordLevel 5 (v k + c) = ℓ then 1 else 0) := by
  let S := Finset.univ.filter fun j ↦ coordLevel 5 (v j) = ℓ
  let S' := Finset.univ.filter fun j ↦ coordLevel 5 ((v + Pi.single k c : Fin N → ZMod 5) j) = ℓ
  have hc (T : Finset (Fin N)) : T.card = (T.erase k).card + if k ∈ T then 1 else 0 := by
    by_cases hk : k ∈ T
    · simp only [hk, ↓reduceIte]; exact (Finset.card_erase_add_one hk).symm
    · simp [hk]
  have herase : S'.erase k = S.erase k := by
    ext j; by_cases hjk : j = k
    · subst hjk; simp
    · simp [S, S', Pi.single_eq_of_ne hjk]
  change S'.card + _ = S.card + _; rw [hc S', hc S, herase]
  simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.single_eq_same]
  omega

private theorem step_op_twoLevelInd {N r s r' s' : ℕ} (T : ((Fin N → ZMod 5) → ℂ) →ₗ[ℂ]
    ((Fin N → ZMod 5) → ℂ)) (a b₀ mult : ℕ)
    (hT : ∀ f v, T f v = ∑ k : Fin N, ∑ b : Bool,
      if coordLevel 5 (v k) = a ∧ coordLevel 5 (v k + signStep 5 b) = b₀ then
        f (v + Pi.single k (signStep 5 b)) else 0)
    (hmaps : T (twoLevelInd N r s) ∈ supportedOn (twoLevelSet 5 N r' s'))
    (hp : r + (if a = 1 then 1 else 0) = r' + (if b₀ = 1 then 1 else 0))
    (hq : s + (if a = 2 then 1 else 0) = s' + (if b₀ = 2 then 1 else 0))
    (h1d : ∀ x : ZMod 5, (∑ b : Bool,
        if coordLevel 5 x = a ∧ coordLevel 5 (x + signStep 5 b) = b₀ then 1 else 0) =
      if coordLevel 5 x = a then mult else 0)
    (hcard : ∀ v ∈ twoLevelSet 5 N r' s',
      (Finset.univ.filter fun k ↦ coordLevel 5 (v k) = a).card =
        if a = 1 then r' else if a = 2 then s' else N - r' - s') :
    T (twoLevelInd N r s) =
      ((mult * (if a = 1 then r' else if a = 2 then s' else N - r' - s') : ℕ) : ℂ) •
        twoLevelInd N r' s' := by
  ext v; by_cases hv : v ∈ twoLevelSet 5 N r' s'
  · have hv' := (mem_twoLevelSet_iff 5 N r' s' v).mp hv
    have hcoord (k : Fin N) :
        (∑ b : Bool, if coordLevel 5 (v k) = a ∧ coordLevel 5 (v k + signStep 5 b) = b₀ then
          twoLevelInd N r s (v + Pi.single k (signStep 5 b)) else 0) =
        if coordLevel 5 (v k) = a then (mult : ℂ) else 0 := by
      have hc1 := congrArg (Nat.cast (R := ℂ)) (h1d (v k)); rw [Nat.cast_sum] at hc1
      have hsum : (∑ b : Bool, if coordLevel 5 (v k) = a ∧ coordLevel 5 (v k + signStep 5 b) = b₀
          then twoLevelInd N r s (v + Pi.single k (signStep 5 b)) else 0) =
          ∑ b : Bool, ((if coordLevel 5 (v k) = a ∧ coordLevel 5 (v k + signStep 5 b) = b₀ then
            1 else 0 : ℕ) : ℂ) := Finset.sum_congr rfl fun b _ ↦ by
        split_ifs with hc
        · have h1 := card_filter_level_add_single v k (signStep 5 b) 1
          have h2 := card_filter_level_add_single v k (signStep 5 b) 2
          rw [hc.1, hc.2, hv'.1] at h1; rw [hc.1, hc.2, hv'.2] at h2
          have hmem : v + Pi.single k (signStep 5 b) ∈ twoLevelSet 5 N r s :=
            (mem_twoLevelSet_iff 5 N r s _).mpr
              ⟨Nat.add_right_cancel (h1.trans hp.symm), Nat.add_right_cancel (h2.trans hq.symm)⟩
          simp [twoLevelInd, hmem]
        · simp
      rw [hsum, hc1]; split_ifs <;> simp
    rw [hT]; simp_rw [hcoord, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      hcard v hv]; simp [twoLevelInd, hv]
  · simp [(mem_supportedOn_iff.mp hmaps) v hv, twoLevelInd, hv]

private theorem extOuterAdjOp_twoLevelInd (N r s : ℕ) :
    extOuterAdjOp N (twoLevelInd N r s) = ((r + 1 : ℕ) : ℂ) • twoLevelInd N (r + 1) s := by
  simpa using step_op_twoLevelInd (extOuterAdjOp N) 1 0 1 (extOuterAdjOp_apply N)
    (extOuterAdjOp_maps_twoLevelSet (twoLevelInd_mem_supportedOn N r s)) rfl rfl
    (by intro x; revert x; decide) (fun v hv ↦ ((mem_twoLevelSet_iff 5 N _ _ v).mp hv).1)

private theorem intOuterAdjOp_twoLevelInd {N r s : ℕ} (hr : 1 ≤ r) :
    intOuterAdjOp N (twoLevelInd N r s) = ((s + 1 : ℕ) : ℂ) • twoLevelInd N (r - 1) (s + 1) := by
  simpa using step_op_twoLevelInd (intOuterAdjOp N) 2 1 1 (intOuterAdjOp_apply N)
    (intOuterAdjOp_maps_twoLevelSet hr (twoLevelInd_mem_supportedOn N r s)) (by dsimp; omega) rfl
    (by intro x; revert x; decide) (fun v hv ↦ ((mem_twoLevelSet_iff 5 N _ _ v).mp hv).2)

private theorem extInnerAdjOp_twoLevelInd (N r s : ℕ) :
    extInnerAdjOp N (twoLevelInd N (r + 1) s) =
      ((2 * (N - r - s) : ℕ) : ℂ) • twoLevelInd N r s := by
  refine step_op_twoLevelInd (extInnerAdjOp N) 0 1 2 (extInnerAdjOp_apply N)
    (extInnerAdjOp_maps_twoLevelSet (Nat.succ_pos r) (twoLevelInd_mem_supportedOn N (r + 1) s))
    rfl rfl (by intro x; revert x; decide) fun v hv ↦ ?_
  have hv' := (mem_twoLevelSet_iff 5 N r s v).mp hv
  have hpart : (Finset.univ.filter fun k ↦ coordLevel 5 (v k) = 0).card + r + s = N := by
    calc (Finset.univ.filter fun k ↦ coordLevel 5 (v k) = 0).card + r + s
        = ∑ k : Fin N, ((if coordLevel 5 (v k) = 0 then 1 else 0) +
            (if coordLevel 5 (v k) = 1 then 1 else 0) +
            (if coordLevel 5 (v k) = 2 then 1 else 0)) := by
          rw [← hv'.1, ← hv'.2]
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
      _ = ∑ _k : Fin N, 1 := Finset.sum_congr rfl fun k _ ↦ by
          rcases zmod5_cases (v k) with h | h | h | h | h <;> rw [h] <;> decide
      _ = N := by simp
  change _ = if 0 = 1 then r else if 0 = 2 then s else N - r - s
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]; omega

private theorem intInnerAdjOp_twoLevelInd (N r s : ℕ) :
    intInnerAdjOp N (twoLevelInd N r (s + 1)) = ((r + 1 : ℕ) : ℂ) • twoLevelInd N (r + 1) s := by
  simpa using step_op_twoLevelInd (intInnerAdjOp N) 1 2 1 (intInnerAdjOp_apply N)
    (intInnerAdjOp_maps_twoLevelSet (Nat.succ_pos s) (twoLevelInd_mem_supportedOn N r (s + 1)))
    rfl rfl (by intro x; revert x; decide) (fun v hv ↦ ((mem_twoLevelSet_iff 5 N _ _ v).mp hv).1)

private theorem neutralAdjOp_twoLevelInd (N r s : ℕ) :
    neutralAdjOp 5 N (twoLevelInd N r s) = ((s : ℕ) : ℂ) • twoLevelInd N r s := by
  have hsupp :=
    mem_supportedOn_iff.mp (neutralAdjOp_maps_twoLevelSet (twoLevelInd_mem_supportedOn N r s))
  ext v; by_cases hv : v ∈ twoLevelSet 5 N r s
  · rw [neutralAdjOp_apply_c5]
    have hv' := (mem_twoLevelSet_iff 5 N r s v).mp hv
    have href (k : Fin N) : coordReflect k v ∈ twoLevelSet 5 N r s := by
      have hf (ℓ : ℕ) : (Finset.univ.filter fun j ↦ coordLevel 5 (coordReflect k v j) = ℓ) =
          Finset.univ.filter fun j ↦ coordLevel 5 (v j) = ℓ := by
        ext j; by_cases hjk : j = k <;> [subst hjk; skip] <;>
          simp [coordLevel_neg, coordReflect_apply_ne, *]
      exact (mem_twoLevelSet_iff 5 N r s _).mpr ⟨(hf 1).symm ▸ hv'.1, (hf 2).symm ▸ hv'.2⟩
    rw [Finset.sum_congr rfl fun k _ ↦ show twoLevelInd N r s (coordReflect k v) = 1 by
      simp [twoLevelInd, href k]]
    simp [hv'.2, twoLevelInd, hv]
  · simp [hsupp v hv, twoLevelInd, hv]

private theorem genWord_zero_zero_eq_smul_twoLevelInd {N d r s : ℕ} {g : (Fin N → ZMod 5) → ℂ}
    (hw : C5.GenWord N 0 0 0 d r s g) : ∃ c : ℂ, g = c • twoLevelInd N r s := by
  induction hw with
  | @base f hf =>
    refine ⟨f 0, funext fun v ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, twoLevelInd]
    by_cases hv0 : v = 0
    · subst hv0; simp [mem_twoLevelSet_zero_zero_iff.mpr rfl]
    · have h0 : v ∉ twoLevelSet 5 N 0 0 := mt mem_twoLevelSet_zero_zero_iff.mp hv0
      simp [h0, (mem_supportedOn_iff.mp hf.1) v h0]
  | extOuter _ ih =>
    obtain ⟨c, rfl⟩ := ih
    exact ⟨c * ((_ + 1 : ℕ) : ℂ), by rw [map_smul, extOuterAdjOp_twoLevelInd, smul_smul]⟩
  | intOuter hr _ ih =>
    obtain ⟨c, rfl⟩ := ih
    exact ⟨c * ((_ + 1 : ℕ) : ℂ), by rw [map_smul, intOuterAdjOp_twoLevelInd hr, smul_smul]⟩
  | neutral _ ih =>
    obtain ⟨c, rfl⟩ := ih
    exact ⟨c * ((_ : ℕ) : ℂ), by rw [map_smul, neutralAdjOp_twoLevelInd, smul_smul]⟩

/-- The level-constant invariant subspace `V_{0,0}` on `(ZMod 5)^4`, spanned by words in
`{E_+, I_+, A_0}` applied to `C5.baseSpace 4 0 0 0`. -/
noncomputable def levelConstantSpace : Submodule ℂ ((Fin 4 → ZMod 5) → ℂ) :=
  Submodule.span ℂ {g | ∃ d r s, C5.GenWord 4 0 0 0 d r s g}

theorem levelConstantSpace_def :
    levelConstantSpace = Submodule.span ℂ {g | ∃ d r s, C5.GenWord 4 0 0 0 d r s g} := by rfl

/-- Inclusion `levelConstantSpace ≤ C5.invariantSpace 4 0 0 0`. -/
theorem levelConstantSpace_le_invariantSpace :
    levelConstantSpace ≤ C5.invariantSpace 4 0 0 0 := by
  rw [levelConstantSpace_def]
  exact Submodule.span_le.mpr fun _ ⟨_, _, _, hw⟩ ↦ C5.genWord_mem_invariantSpace hw

/-- Every generating word `C5.GenWord N 0 0 0 d r s g` is constant on each `twoLevelSet 5 N p q`. -/
theorem eq_on_twoLevelSet_of_genWord {N p q d r s : ℕ} {g : (Fin N → ZMod 5) → ℂ}
    (hw : C5.GenWord N 0 0 0 d r s g) {v w : Fin N → ZMod 5}
    (hv : v ∈ twoLevelSet 5 N p q) (hw_mem : w ∈ twoLevelSet 5 N p q) : g v = g w := by
  obtain ⟨c, rfl⟩ := genWord_zero_zero_eq_smul_twoLevelInd hw
  by_cases hrs : r = p ∧ s = q
  · rcases hrs with ⟨rfl, rfl⟩; simp [twoLevelInd, hv, hw_mem]
  · have hn (u : Fin N → ZMod 5) (hu : u ∈ twoLevelSet 5 N p q) : u ∉ twoLevelSet 5 N r s :=
      fun h ↦ hrs <| by
        have hu' := (mem_twoLevelSet_iff 5 N p q u).mp hu
        have h' := (mem_twoLevelSet_iff 5 N r s u).mp h
        exact ⟨h'.1.symm.trans hu'.1, h'.2.symm.trans hu'.2⟩
    simp [twoLevelInd, hn v hv, hn w hw_mem]

/-- Every `g ∈ levelConstantSpace` takes a constant value on each two-level stratum `Σ_{p,q}`. -/
theorem eq_on_twoLevelSet_of_mem_levelConstantSpace {p q : ℕ} {g : (Fin 4 → ZMod 5) → ℂ}
    (hg : g ∈ levelConstantSpace) {v w : Fin 4 → ZMod 5}
    (hv : v ∈ twoLevelSet 5 4 p q) (hw : w ∈ twoLevelSet 5 4 p q) : g v = g w := by
  let P : Submodule ℂ ((Fin 4 → ZMod 5) → ℂ) :=
    { carrier := {h | ∀ u₁ ∈ twoLevelSet 5 4 p q, ∀ u₂ ∈ twoLevelSet 5 4 p q, h u₁ = h u₂}
      add_mem' := fun ha hb u₁ hu₁ u₂ hu₂ ↦ by
        simp only [Pi.add_apply]; rw [ha u₁ hu₁ u₂ hu₂, hb u₁ hu₁ u₂ hu₂]
      zero_mem' := fun _ _ _ _ ↦ rfl
      smul_mem' := fun _ {_} ha u₁ hu₁ u₂ hu₂ ↦ by simp only [Pi.smul_apply, ha u₁ hu₁ u₂ hu₂] }
  have hle : levelConstantSpace ≤ P := by
    rw [levelConstantSpace_def]
    exact Submodule.span_le.mpr fun _ ⟨_, _, _, hword⟩ _ hu₁ _ hu₂ ↦
      eq_on_twoLevelSet_of_genWord hword hu₁ hu₂
  exact hle hg v hv w hw

private theorem twoLevelInd_mem_levelConstantSpace (p q : ℕ) :
    twoLevelInd 4 p q ∈ levelConstantSpace := by
  have h00 : C5.GenWord 4 0 0 0 0 0 0 (twoLevelInd 4 0 0) :=
    .base ((mem_baseSpace_zero_iff _).mpr <| by
      have h01 : twoLevelInd 4 0 0 0 = 1 := by simp [twoLevelInd]
      rw [h01, one_smul]; ext v; by_cases hv : v = 0
      · subst hv; simp [twoLevelInd]
      · simp [twoLevelInd, mt mem_twoLevelSet_zero_zero_iff.mp hv, hv])
  have hq0 (m : ℕ) : ∃ w, C5.GenWord 4 0 0 0 m m 0 w ∧
      w = ((Nat.factorial m : ℕ) : ℂ) • twoLevelInd 4 m 0 := by
    induction m with
    | zero => exact ⟨twoLevelInd 4 0 0, h00, by simp⟩
    | succ m ih =>
      obtain ⟨w, hw, hweq⟩ := ih; refine ⟨extOuterAdjOp 4 w, .extOuter hw, ?_⟩
      rw [hweq, map_smul, extOuterAdjOp_twoLevelInd, smul_smul, Nat.factorial_succ]
      push_cast; ring_nf
  have hall (s : ℕ) : ∀ r : ℕ, ∃ w, C5.GenWord 4 0 0 0 (r + 2 * s) r s w ∧
      w = ((Nat.factorial (r + s) * Nat.factorial s : ℕ) : ℂ) • twoLevelInd 4 r s := by
    induction s with
    | zero => intro r; obtain ⟨w, hw, hweq⟩ := hq0 r; exact ⟨w, hw, by simpa using hweq⟩
    | succ s ih =>
      intro r; obtain ⟨w, hw, hweq⟩ := ih (r + 1)
      have hlen : r + 1 + 2 * s + 1 = r + 2 * (s + 1) := by omega
      have hrsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
      refine ⟨intOuterAdjOp 4 w, hlen ▸ hrsub ▸ .intOuter (Nat.succ_pos r) hw, ?_⟩
      rw [hweq, map_smul, intOuterAdjOp_twoLevelInd (Nat.succ_pos r), hrsub,
        show r + 1 + s = r + (s + 1) by omega, smul_smul, Nat.factorial_succ]
      push_cast; ring_nf
  obtain ⟨w, hw, hweq⟩ := hall q p
  have hc : ((Nat.factorial (p + q) * Nat.factorial q : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have hmem : w ∈ levelConstantSpace := by
    rw [levelConstantSpace_def]; exact Submodule.subset_span ⟨p + 2 * q, p, q, hw⟩
  have hsmul := levelConstantSpace.smul_mem
    (((Nat.factorial (p + q) * Nat.factorial q : ℕ) : ℂ))⁻¹ hmem
  rwa [hweq, smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul

/-- Adjacency invariance of `levelConstantSpace` on `(ZMod 5)^4`. -/
theorem levelConstantSpace_invariant_adjOp {f : (Fin 4 → ZMod 5) → ℂ}
    (hf : f ∈ levelConstantSpace) : adjOp 5 4 f ∈ levelConstantSpace := by
  have hle : levelConstantSpace ≤ levelConstantSpace.comap (adjOp 5 4) := by
    rw [levelConstantSpace_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, r, s, hw⟩; obtain ⟨c, rfl⟩ := genWord_zero_zero_eq_smul_twoLevelInd hw
    rw [SetLike.mem_coe, Submodule.mem_comap, map_smul]; refine levelConstantSpace.smul_mem c ?_
    have hA := LinearMap.congr_fun (adjOp_eq_sum (m := 5) (N := 4)) (twoLevelInd 4 r s)
    rw [outerAdjOp_eq_ext_add_int, innerAdjOp_eq_ext_add_int] at hA
    simp only [LinearMap.add_apply] at hA; rw [hA]
    refine levelConstantSpace.add_mem (levelConstantSpace.add_mem ?_ ?_) ?_
    · rw [extOuterAdjOp_twoLevelInd]; refine levelConstantSpace.add_mem
        (levelConstantSpace.smul_mem _ (twoLevelInd_mem_levelConstantSpace _ _)) ?_
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [intOuterAdjOp_eq_zero_of_p_zero (twoLevelInd_mem_supportedOn 4 0 s)]
        exact levelConstantSpace.zero_mem
      · rw [intOuterAdjOp_twoLevelInd hr]
        exact levelConstantSpace.smul_mem _ (twoLevelInd_mem_levelConstantSpace _ _)
    · refine levelConstantSpace.add_mem ?_ ?_
      · rcases r with _ | r'
        · rw [extInnerAdjOp_eq_zero_of_p_zero (twoLevelInd_mem_supportedOn 4 0 s)]
          exact levelConstantSpace.zero_mem
        · rw [extInnerAdjOp_twoLevelInd]
          exact levelConstantSpace.smul_mem _ (twoLevelInd_mem_levelConstantSpace _ _)
      · rcases s with _ | s'
        · rw [intInnerAdjOp_eq_zero_of_q_zero (twoLevelInd_mem_supportedOn 4 r 0)]
          exact levelConstantSpace.zero_mem
        · rw [intInnerAdjOp_twoLevelInd]
          exact levelConstantSpace.smul_mem _ (twoLevelInd_mem_levelConstantSpace _ _)
    · rw [neutralAdjOp_twoLevelInd]
      exact levelConstantSpace.smul_mem _ (twoLevelInd_mem_levelConstantSpace _ _)
  exact hle hf

private def ballStratumPQ : Fin 6 → ℕ × ℕ := ![(0, 0), (1, 0), (2, 0), (0, 1), (3, 0), (1, 1)]
private def ballStratumRep : Fin 6 → (Fin 4 → ZMod 5) :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 1, 0, 0], ![2, 0, 0, 0], ![1, 1, 1, 0], ![1, 2, 0, 0]]

private lemma ballStratumRep_mem (i : Fin 6) :
    ballStratumRep i ∈ twoLevelSet 5 4 (ballStratumPQ i).1 (ballStratumPQ i).2 ∧
      pathDist 5 4 (ballStratumRep i) ≤ 3 := by
  fin_cases i <;>
    simp only [ballStratumRep, ballStratumPQ, mem_twoLevelSet_iff, pathDist_def] <;> decide

private lemma ballStratum_not_mem_of_ne {i j : Fin 6} (hij : j ≠ i) {v : Fin 4 → ZMod 5}
    (hi : v ∈ twoLevelSet 5 4 (ballStratumPQ i).1 (ballStratumPQ i).2) :
    v ∉ twoLevelSet 5 4 (ballStratumPQ j).1 (ballStratumPQ j).2 := fun hj ↦ by
  have hi' := (mem_twoLevelSet_iff 5 4 _ _ v).mp hi
  have hj' := (mem_twoLevelSet_iff 5 4 _ _ v).mp hj
  have heq : ballStratumPQ j = ballStratumPQ i :=
    Prod.ext (hj'.1.symm.trans hi'.1) (hj'.2.symm.trans hi'.2)
  exact hij (by fin_cases j <;> fin_cases i <;> revert heq <;> decide)

/-- The spatially truncated level-constant space `Q(V_{0,0})` on `(ZMod 5)^4` has complex
dimension `6`. -/
theorem finrank_spatialCutoff_levelConstantSpace :
    Module.finrank ℂ (Submodule.map spatialCutoffOp levelConstantSpace) = 6 := by
  have hmem (i : Fin 6) : twoLevelInd 4 (ballStratumPQ i).1 (ballStratumPQ i).2 ∈
      Submodule.map spatialCutoffOp levelConstantSpace :=
    ⟨twoLevelInd 4 (ballStratumPQ i).1 (ballStratumPQ i).2,
      twoLevelInd_mem_levelConstantSpace _ _, funext fun v ↦ by
        rw [spatialCutoffOp_apply]
        by_cases hv : v ∈ twoLevelSet 5 4 (ballStratumPQ i).1 (ballStratumPQ i).2
        · have hv' := (mem_twoLevelSet_iff 5 4 _ _ v).mp hv
          have hle : pathDist 5 4 v ≤ 3 := by
            rw [pathDist_eq_p_add_two_q, hv'.1, hv'.2]
            fin_cases i <;> dsimp [ballStratumPQ] <;> omega
          exact ite_eq_left_iff.mpr fun hn ↦ (hn hle).elim
        · simp [twoLevelInd, hv]⟩
  let e : (Fin 6 → ℂ) ≃ₗ[ℂ] Submodule.map spatialCutoffOp levelConstantSpace :=
    { toFun := fun c ↦ ⟨∑ i : Fin 6, c i • twoLevelInd 4 (ballStratumPQ i).1 (ballStratumPQ i).2,
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (hmem i)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [Finset.smul_sum, smul_smul]
      invFun := fun h i ↦ h.1 (ballStratumRep i)
      left_inv := fun c ↦ funext fun i ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp [twoLevelInd, (ballStratumRep_mem i).1]
        · intro j _ hj; simp [twoLevelInd, ballStratum_not_mem_of_ne hj (ballStratumRep_mem i).1]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      right_inv := fun ⟨h, g, hg_mem, hgh⟩ ↦ Subtype.ext <| funext fun v ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hdist : pathDist 5 4 v ≤ 3
        · have hunion : v ∈ ball3Finset := (mem_ball3Finset_iff v).mpr hdist
          rw [ball3Finset_eq_union] at hunion
          obtain ⟨i0, hi0⟩ :
              ∃ i : Fin 6, v ∈ twoLevelSet 5 4 (ballStratumPQ i).1 (ballStratumPQ i).2 := by
            simp only [Finset.mem_union, mem_twoLevelFinset_iff] at hunion
            rcases hunion with ((((h0 | h1) | h2) | h3) | h4) | h5
            exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩, ⟨3, h3⟩, ⟨4, h4⟩, ⟨5, h5⟩]
          rw [Finset.sum_eq_single i0]
          · obtain ⟨hrep_mem, hrep_dist⟩ := ballStratumRep_mem i0
            simp only [twoLevelInd, hi0, ↓reduceIte, mul_one, ← hgh, spatialCutoffOp_apply,
              hrep_dist, hdist]
            exact eq_on_twoLevelSet_of_mem_levelConstantSpace hg_mem hrep_mem hi0
          · intro j _ hj; simp [twoLevelInd, ballStratum_not_mem_of_ne hj hi0]
          · intro hi0_abs; exact (hi0_abs (Finset.mem_univ i0)).elim
        · simp only [← hgh, spatialCutoffOp_apply, hdist, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hvn : v ∉ twoLevelSet 5 4 (ballStratumPQ i).1 (ballStratumPQ i).2 := fun hvi ↦ by
            have hvi' := (mem_twoLevelSet_iff 5 4 _ _ v).mp hvi
            apply hdist; rw [pathDist_eq_p_add_two_q, hvi'.1, hvi'.2]
            fin_cases i <;> dsimp [ballStratumPQ] <;> omega
          simp [twoLevelInd, hvn] }
  rw [e.symm.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-! ### 4. Base-Space Dimensions on `Σ_{1,0}`, Vanishing on `Σ_{0,1}`, and Explicit Witnesses -/

private lemma filter_single_level_one {N : ℕ} (k : Fin N) {c : ZMod 5} (hc : coordLevel 5 c = 1) :
    (Finset.univ.filter fun j ↦ coordLevel 5 ((Pi.single k c : Fin N → ZMod 5) j) = 1) = {k} ∧
    (Finset.univ.filter fun j ↦ coordLevel 5 ((Pi.single k c : Fin N → ZMod 5) j) = 2) = ∅ := by
  constructor <;> ext j <;> by_cases hjk : j = k
  · subst hjk; simp [hc]
  · simp [hjk, Pi.single_eq_of_ne, coordLevel_zero]
  · subst hjk; simp [hc]
  · simp [hjk, Pi.single_eq_of_ne, coordLevel_zero]

private lemma single_mem_twoLevelSet_one_zero {N : ℕ} (k : Fin N) {c : ZMod 5}
    (hc : coordLevel 5 c = 1) : (Pi.single k c : Fin N → ZMod 5) ∈ twoLevelSet 5 N 1 0 := by
  obtain ⟨h1, h2⟩ := filter_single_level_one k hc
  exact (mem_twoLevelSet_iff 5 N 1 0 _).mpr ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩

private lemma mem_twoLevelSet_one_zero_iff {N : ℕ} {v : Fin N → ZMod 5} :
    v ∈ twoLevelSet 5 N 1 0 ↔ ∃ k : Fin N, v = Pi.single k 1 ∨ v = Pi.single k (-1) := by
  refine ⟨fun hv ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rcases (mem_twoLevelSet_iff 5 N 1 0 v).mp hv with ⟨h1, h2⟩
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp h1
    have hk_mem : k ∈ Finset.univ.filter fun j ↦ coordLevel 5 (v j) = 1 :=
      hk_eq ▸ Finset.mem_singleton_self k
    have hvk1 : coordLevel 5 (v k) = 1 := (Finset.mem_filter.mp hk_mem).2
    have hveq : v = Pi.single k (v k) := funext fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp
      · have hn1 : coordLevel 5 (v j) ≠ 1 := fun hl1 ↦
          hjk (Finset.mem_singleton.mp (hk_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hl1⟩))
        have hn2 : coordLevel 5 (v j) ≠ 2 := fun hl2 ↦
          Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hl2⟩) h2
        have hle := coordLevel_le_two (v j)
        have hvj0 : coordLevel 5 (v j) = 0 := by omega
        rw [(coordLevel_eq_zero_iff 5).mp hvj0, Pi.single_eq_of_ne hjk]
    rcases zmod5_level1'.mp hvk1 with h1' | h4'
    · exact ⟨k, Or.inl (hveq.trans (congrArg (Pi.single k) h1'))⟩
    · exact ⟨k, Or.inr
        (hveq.trans (congrArg (Pi.single k) (h4'.trans (by decide : (4 : ZMod 5) = -1))))⟩
  · rcases hk with rfl | rfl <;> exact single_mem_twoLevelSet_one_zero k (by decide)

private lemma pi_single_eq_iff {N : ℕ} {j k : Fin N} {c d : ZMod 5} (hc : c ≠ 0) :
    (Pi.single j c : Fin N → ZMod 5) = Pi.single k d ↔ j = k ∧ c = d := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have hj := congrFun h j; rw [Pi.single_eq_same] at hj
  by_cases hjk : j = k
  · subst hjk; rw [Pi.single_eq_same] at hj; exact ⟨rfl, hj⟩
  · rw [Pi.single_eq_of_ne hjk] at hj; exact (hc hj).elim

private lemma levelOneReflectOp_single {N : ℕ} (f : (Fin N → ZMod 5) → ℂ) (k : Fin N)
    {c : ZMod 5} (hc : coordLevel 5 c = 1) :
    levelOneReflectOp N f (Pi.single k c) = f (Pi.single k (-c)) := by
  have href : coordReflect k (Pi.single k c : Fin N → ZMod 5) = Pi.single k (-c) := by
    ext j; by_cases hjk : j = k <;> [subst hjk; skip] <;>
      simp [Pi.single_eq_of_ne, coordReflect_apply_ne, *]
  rw [levelOneReflectOp_apply, (filter_single_level_one k hc).1, Finset.sum_singleton, href]

private theorem extInnerAdjOp_eq_zero_iff_sum_one_zero {N : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N 1 0)) :
    extInnerAdjOp N f = 0 ↔ (∑ k : Fin N, (f (Pi.single k 1) + f (Pi.single k (-1)))) = 0 := by
  have hmaps := mem_supportedOn_iff.mp (extInnerAdjOp_maps_twoLevelSet (by omega : 1 ≤ 1) hf)
  have h0eval : extInnerAdjOp N f 0 = ∑ k : Fin N, (f (Pi.single k 1) + f (Pi.single k (-1))) := by
    rw [extInnerAdjOp_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [Pi.zero_apply, zero_add, coordLevel_zero, true_and, signStep_true, signStep_false,
      show coordLevel 5 (1 : ZMod 5) = 1 by decide,
      show coordLevel 5 (-1 : ZMod 5) = 1 by decide, ↓reduceIte]
  refine ⟨fun h ↦ by rw [← h0eval, h, Pi.zero_apply], fun hsum ↦ funext fun v ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; exact h0eval.trans hsum
  · exact hmaps v (mt mem_twoLevelSet_zero_zero_iff.mp hv0)

private def antisymmPairVec (N : ℕ) (k : Fin N) (v : Fin N → ZMod 5) : ℂ :=
  if v = Pi.single k 1 then 1 else if v = Pi.single k (-1) then -1 else 0

private lemma antisymmPairVec_single {N : ℕ} (k j : Fin N) :
    antisymmPairVec N k (Pi.single j 1) = (if j = k then 1 else 0) ∧
    antisymmPairVec N k (Pi.single j (-1)) = (if j = k then -1 else 0) := by
  refine ⟨?_, ?_⟩ <;> by_cases hjk : j = k
  · subst hjk; simp [antisymmPairVec]
  · simp [antisymmPairVec, pi_single_eq_iff (by decide : (1 : ZMod 5) ≠ 0), hjk]
  · subst hjk; simp [antisymmPairVec, pi_single_eq_iff (by decide : (-1 : ZMod 5) ≠ 0),
      show (-1 : ZMod 5) ≠ 1 by decide]
  · simp [antisymmPairVec, pi_single_eq_iff (by decide : (-1 : ZMod 5) ≠ 0), hjk]

private lemma antisymmPairVec_mem {N : ℕ} (k : Fin N) :
    antisymmPairVec N k ∈ C5.eigenBaseSpace N 1 0 (-1) 0 := by
  have hsupp : antisymmPairVec N k ∈ supportedOn (twoLevelSet 5 N 1 0) :=
    mem_supportedOn_iff.mpr fun v hv ↦ by
      have h1 : v ≠ Pi.single k 1 := fun h ↦ hv (h ▸ single_mem_twoLevelSet_one_zero k (by decide))
      have h2 : v ≠ Pi.single k (-1) :=
        fun h ↦ hv (h ▸ single_mem_twoLevelSet_one_zero k (by decide))
      simp [antisymmPairVec, h1, h2]
  refine mem_eigenBaseSpace_iff.mpr ⟨hsupp, ?_, intInnerAdjOp_eq_zero_of_q_zero hsupp, ?_, by
    rw [neutralAdjOp_eq_zero_of_supportedOn_q_zero hsupp, zero_smul]⟩
  · rw [extInnerAdjOp_eq_zero_iff_sum_one_zero hsupp]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [(antisymmPairVec_single k j).1, (antisymmPairVec_single k j).2]; split_ifs <;> ring
  · have href := levelOneReflectOp_maps_twoLevelSet hsupp
    ext v; by_cases hv : v ∈ twoLevelSet 5 N 1 0
    · obtain ⟨j, rfl | rfl⟩ := mem_twoLevelSet_one_zero_iff.mp hv <;>
        [rw [levelOneReflectOp_single _ j (by decide)];
          rw [levelOneReflectOp_single _ j (by decide), neg_neg]] <;>
        · rw [Pi.smul_apply, smul_eq_mul, (antisymmPairVec_single k j).1,
            (antisymmPairVec_single k j).2]; split_ifs <;> ring
    · rw [(mem_supportedOn_iff.mp href) v hv, Pi.smul_apply, (mem_supportedOn_iff.mp hsupp) v hv,
        smul_zero]

/-- On `(ZMod 5)^4`, the base eigenspace `W_{1,0,-1,0}` has complex dimension `4`. -/
theorem finrank_eigenBaseSpace_1_0_neg :
    Module.finrank ℂ (C5.eigenBaseSpace 4 1 0 (-1) 0) = 4 := by
  let e : (Fin 4 → ℂ) ≃ₗ[ℂ] C5.eigenBaseSpace 4 1 0 (-1) 0 :=
    { toFun := fun c ↦ ⟨∑ k : Fin 4, c k • antisymmPairVec 4 k,
        Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (c k) (antisymmPairVec_mem k)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [Finset.smul_sum, smul_smul]
      invFun := fun f k ↦ f.1 (Pi.single k 1)
      left_inv := fun c ↦ funext fun j ↦ by simp [Finset.sum_apply, (antisymmPairVec_single _ j).1]
      right_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun v ↦ by
        rcases mem_eigenBaseSpace_iff.mp hf with ⟨hf_supp, _, _, hf_r1, _⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hv : v ∈ twoLevelSet 5 4 1 0
        · obtain ⟨j, rfl | rfl⟩ := mem_twoLevelSet_one_zero_iff.mp hv
          · simp_rw [(antisymmPairVec_single _ j).1]; simp
          · have hanti : f (Pi.single j (-1)) = -f (Pi.single j 1) := by
              have hr := congrFun hf_r1 (Pi.single j 1)
              rwa [levelOneReflectOp_single f j (by decide), Pi.smul_apply, smul_eq_mul,
                neg_one_mul] at hr
            simp_rw [(antisymmPairVec_single _ j).2]; simp [hanti]
        · rw [(mem_supportedOn_iff.mp hf_supp) v hv]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have h1 : v ≠ Pi.single k 1 :=
            fun h ↦ hv (h ▸ single_mem_twoLevelSet_one_zero k (by decide))
          have h2 : v ≠ Pi.single k (-1) :=
            fun h ↦ hv (h ▸ single_mem_twoLevelSet_one_zero k (by decide))
          simp [antisymmPairVec, h1, h2] }
  rw [e.symm.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private def symmPairVec (N : ℕ) (k : Fin N) (v : Fin N → ZMod 5) : ℂ :=
  if v = Pi.single k 1 ∨ v = Pi.single k (-1) then 1 else 0

private lemma symmPairVec_single {N : ℕ} (k j : Fin N) :
    symmPairVec N k (Pi.single j 1) = (if j = k then 1 else 0) ∧
    symmPairVec N k (Pi.single j (-1)) = (if j = k then 1 else 0) := by
  refine ⟨?_, ?_⟩ <;> by_cases hjk : j = k
  · subst hjk; simp [symmPairVec]
  · simp [symmPairVec, pi_single_eq_iff (by decide : (1 : ZMod 5) ≠ 0), hjk]
  · subst hjk; simp [symmPairVec]
  · simp [symmPairVec, pi_single_eq_iff (by decide : (-1 : ZMod 5) ≠ 0), hjk]

private lemma symmDiffBasisVec_mem (j : Fin 3) :
    symmPairVec 4 j.succ - symmPairVec 4 0 ∈ C5.eigenBaseSpace 4 1 0 1 0 := by
  have hsupp_k (k : Fin 4) : symmPairVec 4 k ∈ supportedOn (twoLevelSet 5 4 1 0) :=
    mem_supportedOn_iff.mpr fun v hv ↦ by
      have hn : ¬(v = Pi.single k 1 ∨ v = Pi.single k (-1)) := by
        rintro (rfl | rfl) <;> exact hv (single_mem_twoLevelSet_one_zero k (by decide))
      simp [symmPairVec, hn]
  have hsupp := (supportedOn (twoLevelSet 5 4 1 0)).sub_mem (hsupp_k j.succ) (hsupp_k 0)
  refine mem_eigenBaseSpace_iff.mpr ⟨hsupp, ?_, intInnerAdjOp_eq_zero_of_q_zero hsupp, ?_, by
    rw [neutralAdjOp_eq_zero_of_supportedOn_q_zero hsupp, zero_smul]⟩
  · rw [extInnerAdjOp_eq_zero_iff_sum_one_zero hsupp]
    have hterm (k : Fin 4) :
        ((symmPairVec 4 j.succ - symmPairVec 4 0) (Pi.single k 1) +
         (symmPairVec 4 j.succ - symmPairVec 4 0) (Pi.single k (-1))) =
        (if k = j.succ then (2 : ℂ) else 0) - (if k = 0 then (2 : ℂ) else 0) := by
      simp only [Pi.sub_apply, (symmPairVec_single _ k).1, (symmPairVec_single _ k).2]
      split_ifs <;> ring
    simp_rw [hterm]; simp
  · have href := levelOneReflectOp_maps_twoLevelSet hsupp
    ext v; by_cases hv : v ∈ twoLevelSet 5 4 1 0
    · obtain ⟨k, rfl | rfl⟩ := mem_twoLevelSet_one_zero_iff.mp hv <;>
        [rw [levelOneReflectOp_single _ k (by decide)];
          rw [levelOneReflectOp_single _ k (by decide), neg_neg]] <;>
        simp only [one_smul, Pi.sub_apply, (symmPairVec_single _ k).1, (symmPairVec_single _ k).2]
    · rw [(mem_supportedOn_iff.mp href) v hv, one_smul, (mem_supportedOn_iff.mp hsupp) v hv]

/-- On `(ZMod 5)^4`, the base eigenspace `W_{1,0,1,0}` has complex dimension `3`. -/
theorem finrank_eigenBaseSpace_1_0_pos :
    Module.finrank ℂ (C5.eigenBaseSpace 4 1 0 1 0) = 3 := by
  let e : (Fin 3 → ℂ) ≃ₗ[ℂ] C5.eigenBaseSpace 4 1 0 1 0 :=
    { toFun := fun c ↦ ⟨∑ j : Fin 3, c j • (symmPairVec 4 j.succ - symmPairVec 4 0),
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j) (symmDiffBasisVec_mem j)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [Finset.smul_sum, smul_smul]
      invFun := fun f j ↦ f.1 (Pi.single j.succ 1)
      left_inv := fun c ↦ funext fun i ↦ by
        simp [Finset.sum_apply, (symmPairVec_single _ i.succ).1, Fin.succ_ne_zero, Fin.succ_inj]
      right_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun v ↦ by
        rcases mem_eigenBaseSpace_iff.mp hf with ⟨hf_supp, hf_e, _, hf_r1, _⟩
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have hsymm (k : Fin 4) : f (Pi.single k (-1)) = f (Pi.single k 1) := by
          have hr := congrFun hf_r1 (Pi.single k 1)
          rwa [levelOneReflectOp_single f k (by decide), one_smul] at hr
        have hf0 : f (Pi.single 0 1) = -∑ j : Fin 3, f (Pi.single j.succ 1) := by
          have hker := (extInnerAdjOp_eq_zero_iff_sum_one_zero hf_supp).mp hf_e
          simp_rw [hsymm, ← two_mul, ← Finset.mul_sum] at hker
          have hsum0 := (mul_eq_zero.mp hker).resolve_left two_ne_zero
          rw [Fin.sum_univ_succ] at hsum0; exact eq_neg_of_add_eq_zero_left hsum0
        have hk1 (k : Fin 4) : (∑ j : Fin 3, f (Pi.single j.succ 1) *
              ((if k = j.succ then 1 else 0) - if k = 0 then 1 else 0)) = f (Pi.single k 1) := by
          refine Fin.cases ?_ (fun i ↦ ?_) k
          · simp [(fun j : Fin 3 ↦ (Fin.succ_ne_zero j).symm), hf0]
          · simp [Fin.succ_ne_zero, Fin.succ_inj]
        by_cases hv : v ∈ twoLevelSet 5 4 1 0
        · obtain ⟨k, rfl | rfl⟩ := mem_twoLevelSet_one_zero_iff.mp hv
          · simp_rw [(symmPairVec_single _ k).1]; exact hk1 k
          · simp_rw [(symmPairVec_single _ k).2, hsymm k]; exact hk1 k
        · rw [(mem_supportedOn_iff.mp hf_supp) v hv]
          refine Finset.sum_eq_zero fun _ _ ↦ ?_
          have hn (a : Fin 4) : symmPairVec 4 a v = 0 := by
            have hnot : ¬(v = Pi.single a 1 ∨ v = Pi.single a (-1)) := by
              rintro (rfl | rfl) <;> exact hv (single_mem_twoLevelSet_one_zero a (by decide))
            simp [symmPairVec, hnot]
          rw [hn, hn, sub_zero, mul_zero] }
  rw [e.symm.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- On `(ZMod 5)^4`, there are no nonzero base vectors supported in `Σ_{0,1}`. -/
theorem baseSpace_0_1_eq_singleton_zero (lam : ℂ) : C5.baseSpace 4 0 1 lam = {0} :=
  C5.baseSpace_zero_one_eq_singleton_zero 4 lam

/-- On `(ZMod 5)^4`, every joint base eigenspace `W_{0,1,λ,μ}` is trivial. -/
theorem eigenBaseSpace_0_1_eq_bot (lam mu : ℂ) : C5.eigenBaseSpace 4 0 1 lam mu = ⊥ :=
  C5.eigenBaseSpace_zero_one_eq_bot 4 lam mu

/-- Explicit nonzero antisymmetric base vector on `Σ_{1,0}` in `(ZMod 5)^4` (`λ = -1`). -/
def baseWitnessC5_1_0_neg (v : Fin 4 → ZMod 5) : ℂ :=
  if v = Pi.single 0 1 then 1 else if v = Pi.single 0 (-1) then -1 else 0

/-- `baseWitnessC5_1_0_neg` is nonzero. -/
theorem baseWitnessC5_1_0_neg_ne_zero : baseWitnessC5_1_0_neg ≠ 0 := fun h ↦ by
  have hv := congrFun h (Pi.single 0 1); simp [baseWitnessC5_1_0_neg] at hv

/-- `baseWitnessC5_1_0_neg` belongs to `C5.eigenBaseSpace 4 1 0 (-1) 0`. -/
theorem baseWitnessC5_1_0_neg_mem_eigenBaseSpace :
    baseWitnessC5_1_0_neg ∈ C5.eigenBaseSpace 4 1 0 (-1) 0 := antisymmPairVec_mem 0

/-- `baseWitnessC5_1_0_neg` belongs to `C5.baseSpace 4 1 0 (-1)`. -/
theorem baseWitnessC5_1_0_neg_mem : baseWitnessC5_1_0_neg ∈ C5.baseSpace 4 1 0 (-1) :=
  mem_baseSpace_q_zero_iff.mpr baseWitnessC5_1_0_neg_mem_eigenBaseSpace

/-- Explicit nonzero symmetric zero-sum base vector on `Σ_{1,0}` in `(ZMod 5)^4` (`λ = 1`). -/
def baseWitnessC5_1_0_pos (v : Fin 4 → ZMod 5) : ℂ :=
  if v = Pi.single 0 1 ∨ v = Pi.single 0 (-1) then 1
  else if v = Pi.single 1 1 ∨ v = Pi.single 1 (-1) then -1 else 0

/-- `baseWitnessC5_1_0_pos` is nonzero. -/
theorem baseWitnessC5_1_0_pos_ne_zero : baseWitnessC5_1_0_pos ≠ 0 := fun h ↦ by
  have hv := congrFun h (Pi.single 0 1); simp [baseWitnessC5_1_0_pos] at hv

/-- `baseWitnessC5_1_0_pos` belongs to `C5.eigenBaseSpace 4 1 0 1 0`. -/
theorem baseWitnessC5_1_0_pos_mem_eigenBaseSpace :
    baseWitnessC5_1_0_pos ∈ C5.eigenBaseSpace 4 1 0 1 0 := by
  have heq : baseWitnessC5_1_0_pos = -(symmPairVec 4 (0 : Fin 3).succ - symmPairVec 4 0) := by
    ext v; simp only [baseWitnessC5_1_0_pos, symmPairVec, Pi.neg_apply, Pi.sub_apply,
      Fin.succ_zero_eq_one]
    by_cases h0 : v = Pi.single 0 1 ∨ v = Pi.single 0 (-1)
    · have h1 : ¬(v = Pi.single 1 1 ∨ v = Pi.single 1 (-1)) := by
        rcases h0 with rfl | rfl <;>
          simp [pi_single_eq_iff (by decide : (1 : ZMod 5) ≠ 0),
            pi_single_eq_iff (by decide : (-1 : ZMod 5) ≠ 0)]
      simp [h0, h1]
    · by_cases h1 : v = Pi.single 1 1 ∨ v = Pi.single 1 (-1) <;> simp [h0, h1]
  rw [heq]; exact (C5.eigenBaseSpace 4 1 0 1 0).neg_mem (symmDiffBasisVec_mem 0)

/-- `baseWitnessC5_1_0_pos` belongs to `C5.baseSpace 4 1 0 1`. -/
theorem baseWitnessC5_1_0_pos_mem : baseWitnessC5_1_0_pos ∈ C5.baseSpace 4 1 0 1 :=
  mem_baseSpace_q_zero_iff.mpr baseWitnessC5_1_0_pos_mem_eigenBaseSpace

private def zmod5Sign (x : ZMod 5) : ℂ := if x = 1 then 1 else if x = 4 then -1 else 0
private def zmod5Zero (x : ZMod 5) : ℂ := if x = 0 then 1 else 0

private lemma zmod5Sign_ne_zero {x : ZMod 5} (h : zmod5Sign x ≠ 0) : coordLevel 5 x = 1 := by
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
  · exfalso; apply h; simp [zmod5Sign, show (0 : ZMod 5) ≠ 1 by decide,
      show (0 : ZMod 5) ≠ 4 by decide]
  · decide
  · exfalso; apply h; simp [zmod5Sign, show (2 : ZMod 5) ≠ 1 by decide,
      show (2 : ZMod 5) ≠ 4 by decide]
  · exfalso; apply h; simp [zmod5Sign, show (3 : ZMod 5) ≠ 1 by decide,
      show (3 : ZMod 5) ≠ 4 by decide]
  · decide

private lemma zmod5Sign_reflect (x : ZMod 5) :
    (if coordLevel 5 x = 1 then zmod5Sign (-x) else 0) = -zmod5Sign x := by
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    simp [zmod5Sign, show (-1 : ZMod 5) = 4 by decide, show (-4 : ZMod 5) = 1 by decide,
      show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 4 by decide,
      show (2 : ZMod 5) ≠ 1 by decide, show (2 : ZMod 5) ≠ 4 by decide,
      show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 4 by decide,
      show (4 : ZMod 5) ≠ 1 by decide, coordLevel_zero,
      show coordLevel 5 (1 : ZMod 5) = 1 by decide, show coordLevel 5 (2 : ZMod 5) = 2 by decide,
      show coordLevel 5 (3 : ZMod 5) = 2 by decide, show coordLevel 5 (4 : ZMod 5) = 1 by decide]

private lemma zmod5Zero_level1 {x : ZMod 5} (h : coordLevel 5 x = 1) : zmod5Zero (-x) = 0 := by
  rcases zmod5_level1'.mp h with rfl | rfl <;>
    simp [zmod5Zero, show (-1 : ZMod 5) ≠ 0 by decide, show (-4 : ZMod 5) ≠ 0 by decide]

/-- Explicit nonzero doubly-antisymmetric base vector on `Σ_{2,0}` in `(ZMod 5)^4` (`λ = -2`). -/
def baseWitnessC5_2_0_neg2 (v : Fin 4 → ZMod 5) : ℂ :=
  zmod5Sign (v 0) * zmod5Sign (v 1) * zmod5Zero (v 2) * zmod5Zero (v 3)

/-- `baseWitnessC5_2_0_neg2` is nonzero. -/
theorem baseWitnessC5_2_0_neg2_ne_zero : baseWitnessC5_2_0_neg2 ≠ 0 := fun h ↦ by
  have hv := congrFun h ![1, 1, 0, 0]
  simp [baseWitnessC5_2_0_neg2, zmod5Sign, zmod5Zero] at hv

/-- `baseWitnessC5_2_0_neg2` belongs to `C5.eigenBaseSpace 4 2 0 (-2) 0`. -/
theorem baseWitnessC5_2_0_neg2_mem_eigenBaseSpace :
    baseWitnessC5_2_0_neg2 ∈ C5.eigenBaseSpace 4 2 0 (-2) 0 := by
  have hsupp : baseWitnessC5_2_0_neg2 ∈ supportedOn (twoLevelSet 5 4 2 0) :=
    mem_supportedOn_iff.mpr fun v hv ↦ by
      by_contra hne; simp only [baseWitnessC5_2_0_neg2, mul_ne_zero_iff] at hne
      have hz {x : ZMod 5} (h : zmod5Zero x ≠ 0) : x = 0 := by
        by_cases hx : x = 0 <;> simp_all [zmod5Zero]
      apply hv; rw [mem_twoLevelSet_iff, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
        Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_four, Fin.sum_univ_four,
        zmod5Sign_ne_zero hne.1.1.1, zmod5Sign_ne_zero hne.1.1.2,
        hz hne.1.2, hz hne.2, coordLevel_zero]
      decide
  refine mem_eigenBaseSpace_iff.mpr ⟨hsupp, ?_, intInnerAdjOp_eq_zero_of_q_zero hsupp, ?_, by
    rw [neutralAdjOp_eq_zero_of_supportedOn_q_zero hsupp, zero_smul]⟩
  · ext v; rw [extInnerAdjOp_apply, Pi.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hvk : v k = 0
    · rw [Fintype.sum_bool]
      have hc0 : coordLevel 5 (v k) = 0 ∧ coordLevel 5 (v k + 1) = 1 ∧
          coordLevel 5 (v k + -1) = 1 := by rw [hvk]; exact ⟨by decide, by decide, by decide⟩
      simp only [signStep_true, signStep_false, hc0.1, hc0.2.1, hc0.2.2, and_self, ↓reduceIte,
        baseWitnessC5_2_0_neg2, Pi.add_apply]
      have h1m : zmod5Sign (0 + 1) + zmod5Sign (0 + -1) = 0 := by
        simp [zmod5Sign, show (0 : ZMod 5) + -1 = 4 by decide, show (4 : ZMod 5) ≠ 1 by decide]
      have hz1 : zmod5Zero (0 + 1) = 0 ∧ zmod5Zero (0 + -1) = 0 := by
        simp [zmod5Zero, show (1 : ZMod 5) ≠ 0 by decide, show (-1 : ZMod 5) ≠ 0 by decide]
      fin_cases k
      · simp only [Fin.zero_eta, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
          Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
          Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0), add_zero]
        have hv0 : v 0 = 0 := hvk
        rw [hv0]; linear_combination zmod5Sign (v 1) * zmod5Zero (v 2) * zmod5Zero (v 3) * h1m
      · simp only [Fin.mk_one, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
          Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
          Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), add_zero]
        have hv1 : v 1 = 0 := hvk
        rw [hv1]; linear_combination zmod5Sign (v 0) * zmod5Zero (v 2) * zmod5Zero (v 3) * h1m
      · simp only [Fin.reduceFinMk, Pi.single_eq_same]
        have hv2 : v 2 = 0 := hvk; rw [hv2, hz1.1, hz1.2]; ring
      · simp only [Fin.reduceFinMk, Pi.single_eq_same]
        have hv3 : v 3 = 0 := hvk; rw [hv3, hz1.1, hz1.2]; ring
    · simp [mt (coordLevel_eq_zero_iff 5).mp hvk]
  · ext v; rw [levelOneReflectOp_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_filter,
      Fin.sum_univ_four]
    have ht0 : (if coordLevel 5 (v 0) = 1 then baseWitnessC5_2_0_neg2 (coordReflect 0 v) else 0) =
        -baseWitnessC5_2_0_neg2 v := by
      have h := congrArg (· * zmod5Sign (v 1) * zmod5Zero (v 2) * zmod5Zero (v 3))
        (zmod5Sign_reflect (v 0))
      split_ifs with hc <;> simp only [hc, ↓reduceIte, zero_mul, neg_mul] at h
      · simpa only [baseWitnessC5_2_0_neg2, coordReflect_apply_same,
          coordReflect_apply_ne (by decide : (1 : Fin 4) ≠ 0),
          coordReflect_apply_ne (by decide : (2 : Fin 4) ≠ 0),
          coordReflect_apply_ne (by decide : (3 : Fin 4) ≠ 0)] using h
      · exact h.trans (by simp [baseWitnessC5_2_0_neg2])
    have ht1 : (if coordLevel 5 (v 1) = 1 then baseWitnessC5_2_0_neg2 (coordReflect 1 v) else 0) =
        -baseWitnessC5_2_0_neg2 v := by
      have h := congrArg (fun z ↦ zmod5Sign (v 0) * z * zmod5Zero (v 2) * zmod5Zero (v 3))
        (zmod5Sign_reflect (v 1))
      split_ifs with hc <;> simp only [hc, ↓reduceIte, mul_zero, zero_mul, mul_neg, neg_mul] at h
      · simpa only [baseWitnessC5_2_0_neg2, coordReflect_apply_same,
          coordReflect_apply_ne (by decide : (0 : Fin 4) ≠ 1),
          coordReflect_apply_ne (by decide : (2 : Fin 4) ≠ 1),
          coordReflect_apply_ne (by decide : (3 : Fin 4) ≠ 1)] using h
      · exact h.trans (by simp [baseWitnessC5_2_0_neg2])
    have ht2 : (if coordLevel 5 (v 2) = 1 then baseWitnessC5_2_0_neg2 (coordReflect 2 v) else 0) =
        0 := by split_ifs with hc <;> [simp [baseWitnessC5_2_0_neg2, zmod5Zero_level1 hc]; rfl]
    have ht3 : (if coordLevel 5 (v 3) = 1 then baseWitnessC5_2_0_neg2 (coordReflect 3 v) else 0) =
        0 := by split_ifs with hc <;> [simp [baseWitnessC5_2_0_neg2, zmod5Zero_level1 hc]; rfl]
    rw [ht0, ht1, ht2, ht3]; ring

/-- `baseWitnessC5_2_0_neg2` belongs to `C5.baseSpace 4 2 0 (-2)`. -/
theorem baseWitnessC5_2_0_neg2_mem : baseWitnessC5_2_0_neg2 ∈ C5.baseSpace 4 2 0 (-2) :=
  mem_baseSpace_q_zero_iff.mpr baseWitnessC5_2_0_neg2_mem_eigenBaseSpace

end Papers.arxiv_2012_11752.SSL
