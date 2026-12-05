module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wayne W. Wheeler, "An Axiomatic Approach to
   Tensor Rank Functions", arXiv:2012.04730, https://arxiv.org/abs/2012.04730. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04730.QZCRank

/-!
# Large-Mode QZC Rank Function and Zero-Slab Counterexample

Formalizes Proposition 3.9 (`prop:add0`) and Example 3.10 (`ex:slab`) from Section 3 (`sec:QZCrank`)
of Wayne W. Wheeler, *An Axiomatic Approach to Tensor Rank Functions* (`arXiv:2012.04730`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `largeModeQZCRank`: the explicit function taking $0$ on $\mathbf{0}$, $1$ on rank-one tensors,
  matrix rank when exactly two modes have dimension $> 1$, and $\max\{I_1, \dots, I_N\}$ when at
  least three modes have dimension $> 1$.
- `IsLargeModeConditions`: the four defining conditions of Proposition 3.9 (`prop:add0`), together
  with uniqueness `existsUnique_isLargeModeConditions` and QZC rank verification
  `isQZCRankFunction_of_largeModeConditions` / `isQZCRankFunction_largeModeQZCRank`.
- `zeroSlabTensor`, `example_slab_strict_lt`: the $2 \times 2 \times 3$ zero-slab counterexample
  showing $r(\mathcal{X}) > r(\mathcal{I}_{2,3})$ after appending a slab of zeros.
-/

public section

namespace Papers.arxiv_2012_04730

/-! ### 1. Proposition 3.9 (`prop:add0`): Large-mode rank construction and characterization -/

/-- The explicit QZC rank function $r$ from Proposition 3.9: $0$ on $\mathbf{0}$, $1$ on rank-one
tensors, $\mathrm{rank}(\mathbf{X})$ when exactly two modes have dimension $> 1$, and
$\max\{I_1, \dots, I_N\}$ when at least three modes have dimension $> 1$. -/
noncomputable def largeModeQZCRank (X : RealTensor) : ℕ :=
  @ite ℕ (IsZero X) (Classical.propDecidable _) 0
    (@ite ℕ (IsRankOne X) (Classical.propDecidable _) 1
      (if h2 : (largeModes X).card = 2 then
        have hne : (largeModes X).Nonempty := Finset.card_pos.mp (by omega)
        (sliceMatrix X ((largeModes X).min' hne) ((largeModes X).max' hne)).rank
      else
        Finset.univ.sup X.dims))

theorem largeModeQZCRank_def (X : RealTensor) :
    largeModeQZCRank X =
      @ite ℕ (IsZero X) (Classical.propDecidable _) 0
        (@ite ℕ (IsRankOne X) (Classical.propDecidable _) 1
          (if h2 : (largeModes X).card = 2 then
            have hne : (largeModes X).Nonempty := Finset.card_pos.mp (by omega)
            (sliceMatrix X ((largeModes X).min' hne) ((largeModes X).max' hne)).rank
          else
            Finset.univ.sup X.dims)) := by
  unfold largeModeQZCRank
  rfl

/-- The four conditions characterizing `largeModeQZCRank` in Proposition 3.9 (`prop:add0`). -/
structure IsLargeModeConditions (r : RealTensor → ℕ) : Prop where
  /-- Condition (1): $r(\mathcal{X}) = 0 \iff \mathcal{X} = \mathbf{0}$ and
  $r(\mathcal{X}) = 1 \iff \mathcal{X}$ is rank-one. -/
  zero_one_iff : ∀ X, (r X = 0 ↔ IsZero X) ∧ (r X = 1 ↔ IsRankOne X)
  /-- Condition (2): $r$ is constant on equivalence classes under $\sim$. -/
  tensorEquiv_eq : ∀ {X Y : RealTensor}, TensorEquiv X Y → r X = r Y
  /-- Condition (3): If $\mathcal{X}$ has exactly two modes $n_1 < n_2$ with dimension $> 1$, then
  $r(\mathcal{X})$ equals the rank of the associated $I_{n_1} \times I_{n_2}$ matrix. -/
  two_modes_eq : ∀ (X : RealTensor) (n₁ n₂ : Fin X.order), n₁ < n₂ →
    1 < X.dims n₁ → 1 < X.dims n₂ → (∀ n, n ≠ n₁ → n ≠ n₂ → X.dims n = 1) →
    r X = (sliceMatrix X n₁ n₂).rank
  /-- Condition (4): If $\mathcal{X} \ne \mathbf{0}$ is not rank-one and at least three modes have
  dimension $> 1$, then $r(\mathcal{X}) = \max\{I_1, \dots, I_N\}$. -/
  three_le_modes_eq : ∀ X : RealTensor, ¬IsZero X → ¬IsRankOne X →
    3 ≤ (largeModes X).card → r X = Finset.univ.sup X.dims

private theorem largeModes_eq_pair_of_card_eq_two {X : RealTensor} (h2 : (largeModes X).card = 2) :
    let hne : (largeModes X).Nonempty := Finset.card_pos.mp (by omega)
    let n₁ := (largeModes X).min' hne
    let n₂ := (largeModes X).max' hne
    n₁ < n₂ ∧ largeModes X = {n₁, n₂} ∧ (∀ n, n ≠ n₁ → n ≠ n₂ → X.dims n = 1) := by
  intro hne n₁ n₂
  have hlt : n₁ < n₂ := by
    by_contra hle
    have heq : n₁ = n₂ := le_antisymm (Finset.min'_le _ _ (Finset.max'_mem _ hne)) (not_lt.mp hle)
    have hsub : largeModes X ⊆ {n₁} := fun m hm =>
      Finset.mem_singleton.mpr (le_antisymm (heq ▸ Finset.le_max' _ m hm) (Finset.min'_le _ m hm))
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  have hpair : largeModes X = {n₁, n₂} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro m hm
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hm1 : m = n₁
      · exact Or.inl hm1
      · right
        have hlt1 : n₁ < m := lt_of_le_of_ne (Finset.min'_le _ m hm) (Ne.symm hm1)
        by_contra hm2
        have hlt2 : m < n₂ := lt_of_le_of_ne (Finset.le_max' _ m hm) hm2
        have hsub3 : ({n₁, m, n₂} : Finset (Fin X.order)) ⊆ largeModes X := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Finset.min'_mem _ hne
          · exact hm
          · exact Finset.max'_mem _ hne
        have hc3 := Finset.card_le_card hsub3
        have h12 : n₁ ≠ m := ne_of_lt hlt1
        have h13 : n₁ ≠ n₂ := ne_of_lt hlt
        have h23 : m ≠ n₂ := ne_of_lt hlt2
        simp [h12, h13, h23] at hc3
        omega
    · simp [ne_of_lt hlt, h2]
  refine ⟨hlt, hpair, fun n hn1 hn2 => ?_⟩
  have hnot : n ∉ largeModes X := by simp [hpair, hn1, hn2]
  rw [mem_largeModes] at hnot
  have hpos := X.dims_pos n
  omega

theorem largeModeQZCRank_of_two_modes {X : RealTensor} {n₁ n₂ : Fin X.order} (hlt : n₁ < n₂)
    (h1 : ∀ n, n ≠ n₁ → n ≠ n₂ → X.dims n = 1) :
    largeModeQZCRank X = (sliceMatrix X n₁ n₂).rank := by
  by_cases h0 : IsZero X
  · simp only [largeModeQZCRank_def, h0, ↓reduceIte]
    symm
    rw [rank_eq_zero_iff_eq_zero]
    ext i j
    exact h0.entry_eq _
  · by_cases h1r : IsRankOne X
    · simp only [largeModeQZCRank_def, h0, h1r, ↓reduceIte]
      exact (sliceMatrix_rank_eq_one_of_isRankOne h1r (ne_of_lt hlt) h1).symm
    · have hcard2 : 2 ≤ (largeModes X).card := two_le_card_largeModes_of_not_isRankOne h0 h1r
      have hsub : largeModes X ⊆ {n₁, n₂} := by
        intro n hn
        rw [mem_largeModes] at hn
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        have hd1 := h1 n hnot.1 hnot.2
        omega
      have hcard_le : (largeModes X).card ≤ 2 :=
        (Finset.card_le_card hsub).trans (by simp [ne_of_lt hlt])
      have hcard : (largeModes X).card = 2 := le_antisymm hcard_le hcard2
      have hpair : largeModes X = {n₁, n₂} :=
        Finset.eq_of_subset_of_card_le hsub (by simp [ne_of_lt hlt, hcard])
      simp only [largeModeQZCRank_def, h0, h1r, hcard, ↓reduceIte, ↓reduceDIte]
      have hmin : (largeModes X).min' (Finset.card_pos.mp (by omega)) = n₁ := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (by simp [hpair])
        · refine Finset.le_min' _ _ _ fun m hm => ?_
          simp only [hpair, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact le_rfl
          · exact le_of_lt hlt
      have hmax : (largeModes X).max' (Finset.card_pos.mp (by omega)) = n₂ := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun m hm => ?_
          simp only [hpair, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact le_of_lt hlt
          · exact le_rfl
        · exact Finset.le_max' _ _ (by simp [hpair])
      rw [hmin, hmax]

theorem largeModeQZCRank_of_three_le_modes {X : RealTensor} (h0 : ¬IsZero X) (h1 : ¬IsRankOne X)
    (h3 : 3 ≤ (largeModes X).card) :
    largeModeQZCRank X = Finset.univ.sup X.dims := by
  have hne2 : (largeModes X).card ≠ 2 := by omega
  simp [largeModeQZCRank_def, h0, h1, hne2]

private theorem largeModeQZCRank_smul {α : ℝ} (hα : α ≠ 0) (X : RealTensor) :
    largeModeQZCRank (smulTensor α X) = largeModeQZCRank X := by
  by_cases h0 : IsZero X
  · have h0' : IsZero (smulTensor α X) := (isZero_smulTensor_iff hα X).mpr h0
    simp [largeModeQZCRank_def, h0, h0']
  · have h0' : ¬IsZero (smulTensor α X) := fun h => h0 ((isZero_smulTensor_iff hα X).mp h)
    by_cases h1 : IsRankOne X
    · have h1' : IsRankOne (smulTensor α X) := (isRankOne_smul_iff hα X).mpr h1
      simp [largeModeQZCRank_def, h0, h0', h1, h1']
    · have h1' : ¬IsRankOne (smulTensor α X) := fun h => h1 ((isRankOne_smul_iff hα X).mp h)
      have hcard : (largeModes (smulTensor α X)).card = (largeModes X).card := by
        refine Finset.card_bij (fun n _ => finCongr (smulTensor_order α X) n)
          (fun n hn => ?_) (fun _ _ _ _ h => (finCongr (smulTensor_order α X)).injective h)
          (fun n hn => ⟨finCongr (smulTensor_order α X).symm n, ?_, Fin.ext rfl⟩)
        · rw [mem_largeModes] at hn ⊢
          exact hn
        · rw [mem_largeModes] at hn ⊢
          exact hn
      by_cases h2 : (largeModes X).card = 2
      · obtain ⟨hltY, _, hallY⟩ :=
          largeModes_eq_pair_of_card_eq_two (X := smulTensor α X) (hcard.trans h2)
        obtain ⟨hltX, _, hallX⟩ := largeModes_eq_pair_of_card_eq_two h2
        rw [largeModeQZCRank_of_two_modes hltY hallY, largeModeQZCRank_of_two_modes hltX hallX]
        exact sliceMatrix_rank_eq_of_tensorEquiv (tensorEquiv_symm (TensorEquiv.of_smul hα X))
          (ne_of_lt hltY) hallY (ne_of_lt hltX) hallX
      · have hcard3Y : 3 ≤ (largeModes (smulTensor α X)).card := by
          have := two_le_card_largeModes_of_not_isRankOne h0' h1'
          omega
        have hcard3X : 3 ≤ (largeModes X).card := by
          have := two_le_card_largeModes_of_not_isRankOne h0 h1
          omega
        rw [largeModeQZCRank_of_three_le_modes h0' h1' hcard3Y,
          largeModeQZCRank_of_three_le_modes h0 h1 hcard3X]
        rfl

private theorem largeModeQZCRank_permuteModes (X : RealTensor) (π : Equiv.Perm (Fin X.order)) :
    largeModeQZCRank (permuteModes X π) = largeModeQZCRank X := by
  by_cases h0 : IsZero X
  · simp [largeModeQZCRank_def, h0]
  · have h0' : ¬IsZero (permuteModes X π) := fun h => h0 ((isZero_permuteModes_iff X π).mp h)
    by_cases h1 : IsRankOne X
    · simp [largeModeQZCRank_def, h0, h1]
    · have h1' : ¬IsRankOne (permuteModes X π) :=
        fun h => h1 ((isRankOne_permuteModes_iff X π).mp h)
      have hcard : (largeModes (permuteModes X π)).card = (largeModes X).card := by
        refine Finset.card_bij (fun m _ => π (finCongr (permuteModes_order X π) m))
          (fun m hm => ?_)
          (fun _ _ _ _ h => (finCongr (permuteModes_order X π)).injective (π.injective h))
          (fun n hn => ⟨finCongr (permuteModes_order X π).symm (π.symm n), ?_, ?_⟩)
        · rw [mem_largeModes] at hm ⊢
          exact hm
        · rw [mem_largeModes] at hn ⊢
          change 1 < X.dims (π (π.symm n))
          simpa using hn
        · rw [show finCongr (permuteModes_order X π)
            (finCongr (permuteModes_order X π).symm (π.symm n)) = π.symm n from Fin.ext rfl]
          exact π.apply_symm_apply n
      have hsup : Finset.univ.sup (permuteModes X π).dims = Finset.univ.sup X.dims := by
        refine le_antisymm (Finset.sup_le fun m _ => Finset.le_sup (Finset.mem_univ (π m))) ?_
        refine Finset.sup_le fun n _ => ?_
        have hle := Finset.le_sup (f := (permuteModes X π).dims) (Finset.mem_univ (π.symm n))
        rw [permuteModes_dims, π.apply_symm_apply] at hle
        exact hle
      by_cases h2 : (largeModes X).card = 2
      · obtain ⟨hltY, _, hallY⟩ :=
          largeModes_eq_pair_of_card_eq_two (X := permuteModes X π) (hcard.trans h2)
        obtain ⟨hltX, _, hallX⟩ := largeModes_eq_pair_of_card_eq_two h2
        rw [largeModeQZCRank_of_two_modes hltY hallY, largeModeQZCRank_of_two_modes hltX hallX]
        exact sliceMatrix_rank_eq_of_tensorEquiv
          (tensorEquiv_symm (TensorEquiv.of_permuteModes X π))
          (ne_of_lt hltY) hallY (ne_of_lt hltX) hallX
      · have hcard3Y : 3 ≤ (largeModes (permuteModes X π)).card := by
          have := two_le_card_largeModes_of_not_isRankOne h0' h1'
          omega
        have hcard3X : 3 ≤ (largeModes X).card := by
          have := two_le_card_largeModes_of_not_isRankOne h0 h1
          omega
        rw [largeModeQZCRank_of_three_le_modes h0' h1' hcard3Y,
          largeModeQZCRank_of_three_le_modes h0 h1 hcard3X, hsup]

/-- `largeModeQZCRank` satisfies the four defining conditions of Proposition 3.9 (`prop:add0`). -/
theorem isLargeModeConditions_largeModeQZCRank : IsLargeModeConditions largeModeQZCRank where
  zero_one_iff X := by
    refine ⟨⟨fun h => ?_, fun h => by simp [largeModeQZCRank_def, h]⟩,
      ⟨fun h => ?_, fun h => by simp [largeModeQZCRank_def, h.ne_zero, h]⟩⟩
    · by_contra h0
      by_cases h1 : IsRankOne X
      · simp [largeModeQZCRank_def, h0, h1] at h
      · by_cases h2 : (largeModes X).card = 2
        · simp only [largeModeQZCRank_def, h0, h1, h2, ↓reduceIte, ↓reduceDIte] at h
          obtain ⟨hlt, _, hall1⟩ := largeModes_eq_pair_of_card_eq_two h2
          rw [rank_eq_zero_iff_eq_zero] at h
          apply h0
          rw [isZero_def]
          intro idx
          have heq_idx : idx = fun n =>
              if h1' : n = (largeModes X).min' (Finset.card_pos.mp (by omega)) then
                h1' ▸ idx ((largeModes X).min' (Finset.card_pos.mp (by omega)))
              else if h2' : n = (largeModes X).max' (Finset.card_pos.mp (by omega)) then
                h2' ▸ idx ((largeModes X).max' (Finset.card_pos.mp (by omega)))
              else ⟨0, X.dims_pos n⟩ := by
            funext n
            by_cases hn1 : n = (largeModes X).min' (Finset.card_pos.mp (by omega))
            · subst hn1; simp
            · by_cases hn2 : n = (largeModes X).max' (Finset.card_pos.mp (by omega))
              · subst hn2; simp [hn1]
              · simp only [hn1, hn2, ↓reduceDIte]
                have hd1 := hall1 n hn1 hn2
                apply Fin.ext
                have hlt1 : (idx n).val < 1 := hd1 ▸ (idx n).isLt
                omega
          have hsl := congr_fun (congr_fun h
            (idx ((largeModes X).min' (Finset.card_pos.mp (by omega)))))
            (idx ((largeModes X).max' (Finset.card_pos.mp (by omega))))
          simp only [sliceMatrix_apply, Matrix.zero_apply] at hsl
          conv_lhs => rw [heq_idx]
          exact hsl
        · simp only [largeModeQZCRank_def, h0, h1, h2, ↓reduceIte, ↓reduceDIte] at h
          have hcard2 := two_le_card_largeModes_of_not_isRankOne h0 h1
          obtain ⟨n, hn⟩ := Finset.card_pos.mp (by omega : 0 < (largeModes X).card)
          rw [mem_largeModes] at hn
          have hle : X.dims n ≤ Finset.univ.sup X.dims := Finset.le_sup (Finset.mem_univ n)
          omega
    · by_contra h1
      by_cases h0 : IsZero X
      · simp [largeModeQZCRank_def, h0] at h
      · by_cases h2 : (largeModes X).card = 2
        · simp only [largeModeQZCRank_def, h0, h1, h2, ↓reduceIte, ↓reduceDIte] at h
          obtain ⟨hlt, _, hall1⟩ := largeModes_eq_pair_of_card_eq_two h2
          exact h1 (isRankOne_of_sliceMatrix_rank_le_one h0 (ne_of_lt hlt) hall1 (by omega))
        · simp only [largeModeQZCRank_def, h0, h1, h2, ↓reduceIte, ↓reduceDIte] at h
          have hcard2 := two_le_card_largeModes_of_not_isRankOne h0 h1
          obtain ⟨n, hn⟩ := Finset.card_pos.mp (by omega : 0 < (largeModes X).card)
          rw [mem_largeModes] at hn
          have hle : X.dims n ≤ Finset.univ.sup X.dims := Finset.le_sup (Finset.mem_univ n)
          omega
  tensorEquiv_eq {X Y} h := by
    rw [tensorEquiv_def] at h
    induction h with
    | rel A B hAB =>
      rw [tensorEquivStep_def] at hAB
      rcases hAB with ⟨α, hα, rfl⟩ | ⟨π, rfl⟩
      · exact (largeModeQZCRank_smul hα A).symm
      · exact (largeModeQZCRank_permuteModes A π).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  two_modes_eq X n₁ n₂ hlt _ _ hall := largeModeQZCRank_of_two_modes hlt hall
  three_le_modes_eq X h0 h1 h3 := largeModeQZCRank_of_three_le_modes h0 h1 h3

/-- Uniqueness in Proposition 3.9 (`prop:add0`): any function satisfying the four conditions of
Proposition 3.9 equals `largeModeQZCRank`. -/
theorem eq_largeModeQZCRank_of_conditions {r : RealTensor → ℕ} (hr : IsLargeModeConditions r) :
    r = largeModeQZCRank := by
  funext X
  by_cases hz : IsZero X
  · rw [(hr.zero_one_iff X).1.mpr hz,
      (isLargeModeConditions_largeModeQZCRank.zero_one_iff X).1.mpr hz]
  · by_cases hr1 : IsRankOne X
    · rw [(hr.zero_one_iff X).2.mpr hr1,
        (isLargeModeConditions_largeModeQZCRank.zero_one_iff X).2.mpr hr1]
    · have hcard2 := two_le_card_largeModes_of_not_isRankOne hz hr1
      by_cases hcard3 : 3 ≤ (largeModes X).card
      · rw [hr.three_le_modes_eq X hz hr1 hcard3, largeModeQZCRank_of_three_le_modes hz hr1 hcard3]
      · have hcard : (largeModes X).card = 2 := by omega
        obtain ⟨hlt, hpair, hall1⟩ := largeModes_eq_pair_of_card_eq_two hcard
        set n₁ := (largeModes X).min' (Finset.card_pos.mp (by omega))
        set n₂ := (largeModes X).max' (Finset.card_pos.mp (by omega))
        have hn₁_gt : 1 < X.dims n₁ := (mem_largeModes.mp (Finset.min'_mem _ _))
        have hn₂_gt : 1 < X.dims n₂ := (mem_largeModes.mp (Finset.max'_mem _ _))
        rw [hr.two_modes_eq X n₁ n₂ hlt hn₁_gt hn₂_gt hall1,
          largeModeQZCRank_of_two_modes hlt hall1]

/-- Consistency in Proposition 3.9 (`prop:add0`): there is a unique function satisfying the four
conditions of Proposition 3.9. -/
theorem existsUnique_isLargeModeConditions :
    ∃! r : RealTensor → ℕ, IsLargeModeConditions r :=
  ⟨largeModeQZCRank, isLargeModeConditions_largeModeQZCRank,
    fun _ hr => eq_largeModeQZCRank_of_conditions hr⟩

private theorem sliceMatrix_identityTensor_two_rank {M : ℕ} (hM : 0 < M) :
    (sliceMatrix (identityTensor M 2 hM (by omega))
        ⟨0, by rw [identityTensor_order]; omega⟩
        ⟨1, by rw [identityTensor_order]; omega⟩).rank = M := by
  have hsl :
      sliceMatrix (identityTensor M 2 hM (by omega))
          ⟨0, by rw [identityTensor_order]; omega⟩
          ⟨1, by rw [identityTensor_order]; omega⟩ =
        (1 : Matrix (Fin M) (Fin M) ℝ).submatrix
          (finCongr (congrFun (identityTensor_dims M 2 hM (by omega)) _))
          (finCongr (congrFun (identityTensor_dims M 2 hM (by omega)) _)) := by
    ext i j
    rw [sliceMatrix_apply, Matrix.submatrix_apply, Matrix.one_apply]
    by_cases hij : finCongr (congrFun (identityTensor_dims M 2 hM (by omega)) _) i =
        finCongr (congrFun (identityTensor_dims M 2 hM (by omega)) _) j
    · rw [ite_eq_left_iff.mpr fun h => absurd hij h]
      refine identityTensor_entry_of_eq fun n => ?_
      fin_cases n
      · rfl
      · exact Fin.ext (congr_arg Fin.val hij).symm
    · rw [ite_eq_right_iff.mpr fun h => absurd h hij]
      refine identityTensor_entry_of_ne fun hall => hij ?_
      have h1 := hall ⟨1, by omega⟩
      exact Fin.ext (congr_arg Fin.val h1).symm
  rw [hsl, Matrix.rank_submatrix, Matrix.rank_one, Fintype.card_fin]

/-- Proposition 3.9 (`prop:add0`): Any function $r : \mathcal{T} \to \mathbb{N}$ satisfying the
four conditions of Proposition 3.9 is a QZC rank function. -/
theorem isQZCRankFunction_of_largeModeConditions {r : RealTensor → ℕ}
    (hr : IsLargeModeConditions r) : IsQZCRankFunction r where
  zero_iff X := (hr.zero_one_iff X).1
  one_iff X := (hr.zero_one_iff X).2
  identity_eq {M N} hM hN := by
    by_cases hM1 : M = 1
    · subst hM1
      exact (hr.zero_one_iff _).2.mpr (identityTensor_one_isRankOne N (by omega))
    · have hM2 : 2 ≤ M := by omega
      by_cases hN2 : N = 2
      · subst hN2
        let I2 := identityTensor M 2 hM (by omega)
        let k0 : Fin I2.order := ⟨0, I2.order_pos⟩
        let k1 : Fin I2.order := ⟨1, by rw [identityTensor_order]; omega⟩
        have hlt : k0 < k1 := by simp [k0, k1, Fin.lt_def]
        have hr_eq := hr.two_modes_eq I2 k0 k1 hlt (by simpa) (by simpa) fun n hn0 hn1 => by
          exfalso
          have hlt2 : n.val < 2 := by rw [← identityTensor_order M 2 hM (by omega)]; exact n.isLt
          have h0v : n.val ≠ 0 := fun h => hn0 (Fin.ext h)
          have h1v : n.val ≠ 1 := fun h => hn1 (Fin.ext h)
          omega
        have hsl_rank : (sliceMatrix I2 k0 k1).rank = M :=
          sliceMatrix_identityTensor_two_rank hM
        rw [hr_eq, hsl_rank]
      · have hnot1 := not_identityTensor_isRankOne_of_two_le hM2 hN
        have hnot0 : ¬IsZero (identityTensor M N hM (by omega)) := by
          intro h0
          have he := h0.entry_eq (fun _ => ⟨0, hM⟩)
          have he1 : (identityTensor M N hM (by omega)).entry (fun _ => ⟨0, hM⟩) = 1 :=
            identityTensor_entry_of_eq (fun _ => rfl)
          exact one_ne_zero (he1.symm.trans he)
        have hcard3 : 3 ≤ (largeModes (identityTensor M N hM (by omega))).card := by
          have huniv : largeModes (identityTensor M N hM (by omega)) = Finset.univ := by
            ext n
            simp only [mem_largeModes, identityTensor_dims, Finset.mem_univ, iff_true]
            exact Nat.lt_of_lt_of_le (by omega) hM2
          rw [huniv, Finset.card_univ, Fintype.card_fin, identityTensor_order]
          omega
        rw [hr.three_le_modes_eq _ hnot0 hnot1 hcard3]
        refine le_antisymm (Finset.sup_le fun _ _ => le_rfl) ?_
        exact Finset.le_sup (f := (identityTensor M N hM (by omega)).dims)
          (Finset.mem_univ ⟨0, by rw [identityTensor_order]; omega⟩)
  embedMatrix_eq {I₁ I₂} hI₁ hI₂ N hN A := by
    let X := embedMatrix hI₁ hI₂ N hN A
    let n0 : Fin X.order := ⟨0, X.order_pos⟩
    let n1 : Fin X.order :=
      ⟨1, by change 1 < (embedMatrix hI₁ hI₂ N hN A).order; rw [embedMatrix_order]; omega⟩
    have h1 : ∀ n : Fin X.order, n ≠ n0 → n ≠ n1 → X.dims n = 1 := by
      intro n hn0 hn1
      have h0v : n.val ≠ 0 := fun h => hn0 (Fin.ext h)
      have h1v : n.val ≠ 1 := fun h => hn1 (Fin.ext h)
      exact embedMatrix_dims_ge hI₁ hI₂ N hN A (by omega)
    have hsl : sliceMatrix X n0 n1 = A := sliceMatrix_embedMatrix hI₁ hI₂ N hN A
    have hsl_rank : (sliceMatrix X n0 n1).rank = A.rank := by
      rw [hsl]
      rfl
    by_cases hA0 : A = 0
    · have hX0 : IsZero X := by
        rw [isZero_def]
        intro idx
        rw [embedMatrix_entry, hA0, Matrix.zero_apply]
      rw [(hr.zero_one_iff X).1.mpr hX0, hA0, Matrix.rank_zero]
    · by_cases hAr1 : A.rank ≤ 1
      · have hXr1 : IsRankOne X := by
          refine isRankOne_of_sliceMatrix_rank_le_one (fun h0 => hA0 ?_)
            (by simp [Fin.ext_iff, n0, n1]) h1 (by rw [hsl_rank]; exact hAr1)
          ext i j
          have he := congr_fun (congr_fun hsl i) j
          simp only [Matrix.zero_apply]
          have hcast : sliceMatrix X n0 n1 i j =
              sliceMatrix X n0 n1
                (Fin.cast (embedMatrix_dims_zero hI₁ hI₂ N hN A).symm i)
                (Fin.cast (embedMatrix_dims_one hI₁ hI₂ N hN A).symm j) := rfl
          rw [← he, hcast, sliceMatrix_apply]
          exact h0.entry_eq _
        have hAr_eq : A.rank = 1 := by
          have hne0 : A.rank ≠ 0 := fun hr0 => hA0 ((rank_eq_zero_iff_eq_zero A).mp hr0)
          omega
        rw [(hr.zero_one_iff X).2.mpr hXr1, hAr_eq]
      · have hI1_gt : 1 < X.dims n0 := by
          have hrle : A.rank ≤ I₁ := Matrix.rank_le_height A
          rw [embedMatrix_dims_zero]
          omega
        have hI2_gt : 1 < X.dims n1 := by
          have hrle : A.rank ≤ I₂ := Matrix.rank_le_width A
          rw [embedMatrix_dims_one]
          omega
        have hr_eq := hr.two_modes_eq X n0 n1 (by simp [n0, n1, Fin.lt_def])
          hI1_gt hI2_gt h1
        rw [hr_eq, hsl_rank]
  smul_eq {α} hα X := (hr.tensorEquiv_eq (TensorEquiv.of_smul hα X)).symm
  permuteModes_eq X π := (hr.tensorEquiv_eq (TensorEquiv.of_permuteModes X π)).symm
  subtensor_le {Y X} hYX := by
    by_cases hY0 : IsZero Y
    · rw [(hr.zero_one_iff Y).1.mpr hY0]
      exact Nat.zero_le _
    · have hX0 : ¬IsZero X := by
        rw [isSubtensor_def] at hYX
        rcases hYX with ⟨_, ι, _, he⟩
        intro h0
        apply hY0
        rw [isZero_def]
        intro j
        rw [he j]
        exact h0.entry_eq _
      by_cases hY1 : IsRankOne Y
      · rw [(hr.zero_one_iff Y).2.mpr hY1]
        have hne0 : r X ≠ 0 := fun hrx => hX0 ((hr.zero_one_iff X).1.mp hrx)
        omega
      · have hX1 : ¬IsRankOne X := fun h => hY1 (h.subtensor hYX hY0)
        rw [isSubtensor_def] at hYX
        rcases hYX with ⟨hN, ι, hmono, he⟩
        have hdim_le : ∀ m : Fin Y.order, Y.dims m ≤ X.dims (finCongr hN m) := by
          intro m
          have hm_eq : finCongr hN.symm (finCongr hN m) = m := Fin.ext rfl
          have hinj : Function.Injective (ι (finCongr hN m)) := (hmono _).injective
          have hcard := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin, hm_eq] at hcard
          exact hcard
        have hsup_le : Finset.univ.sup Y.dims ≤ Finset.univ.sup X.dims := by
          refine Finset.sup_le fun m _ => ?_
          exact (hdim_le m).trans (Finset.le_sup (Finset.mem_univ (finCongr hN m)))
        have hcard_le : (largeModes Y).card ≤ (largeModes X).card := by
          refine Finset.card_le_card_of_injOn (fun m => finCongr hN m) ?_ ?_
          · intro m hm
            simp only [Finset.mem_coe, mem_largeModes] at hm ⊢
            exact lt_of_lt_of_le hm (hdim_le m)
          · intro _ _ _ _ h
            exact (finCongr hN).injective h
        have hYcard2 := two_le_card_largeModes_of_not_isRankOne hY0 hY1
        by_cases hY3 : 3 ≤ (largeModes Y).card
        · rw [hr.three_le_modes_eq Y hY0 hY1 hY3,
            hr.three_le_modes_eq X hX0 hX1 (hY3.trans hcard_le)]
          exact hsup_le
        · have hY2 : (largeModes Y).card = 2 := by omega
          obtain ⟨hltY, hpairY, hallY⟩ := largeModes_eq_pair_of_card_eq_two hY2
          set m₁ := (largeModes Y).min' (Finset.card_pos.mp (by omega))
          set m₂ := (largeModes Y).max' (Finset.card_pos.mp (by omega))
          have hm₁_gt : 1 < Y.dims m₁ := mem_largeModes.mp (Finset.min'_mem _ _)
          have hm₂_gt : 1 < Y.dims m₂ := mem_largeModes.mp (Finset.max'_mem _ _)
          rw [hr.two_modes_eq Y m₁ m₂ hltY hm₁_gt hm₂_gt hallY]
          by_cases hX3 : 3 ≤ (largeModes X).card
          · rw [hr.three_le_modes_eq X hX0 hX1 hX3]
            have hle1 : (sliceMatrix Y m₁ m₂).rank ≤ Y.dims m₁ := Matrix.rank_le_height _
            exact hle1.trans ((hdim_le m₁).trans (Finset.le_sup (Finset.mem_univ (finCongr hN m₁))))
          · have hX2 : (largeModes X).card = 2 := by omega
            have hltX : finCongr hN m₁ < finCongr hN m₂ := hltY
            have hpairX : largeModes X = {finCongr hN m₁, finCongr hN m₂} := by
              refine Finset.eq_of_subset_of_card_le ?_ (by rw [hX2]; exact Finset.card_le_two)
              have hmap : (largeModes Y).map (finCongr hN).toEmbedding ⊆ largeModes X := by
                intro n hn
                rcases Finset.mem_map.mp hn with ⟨m, hm, rfl⟩
                rw [mem_largeModes] at hm ⊢
                exact lt_of_lt_of_le hm (hdim_le m)
              have heq_map : (largeModes Y).map (finCongr hN).toEmbedding = largeModes X :=
                Finset.eq_of_subset_of_card_le hmap (by simp [hY2, hX2])
              rw [← heq_map, hpairY]
              intro n hn
              simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
                Equiv.coe_toEmbedding] at hn ⊢
              rcases hn with ⟨m, rfl | rfl, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hallX : ∀ n, n ≠ finCongr hN m₁ → n ≠ finCongr hN m₂ → X.dims n = 1 := by
              intro n hn1 hn2
              have hnot : n ∉ largeModes X := by
                simp only [hpairX, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hn1, hn2⟩
              rw [mem_largeModes] at hnot
              have hpos := X.dims_pos n
              omega
            have hn₁_gt : 1 < X.dims (finCongr hN m₁) := lt_of_lt_of_le hm₁_gt (hdim_le m₁)
            have hn₂_gt : 1 < X.dims (finCongr hN m₂) := lt_of_lt_of_le hm₂_gt (hdim_le m₂)
            rw [hr.two_modes_eq X (finCongr hN m₁) (finCongr hN m₂) hltX hn₁_gt hn₂_gt hallX]
            set n₁ := finCongr hN m₁
            set n₂ := finCongr hN m₂
            have hm₁_eq : finCongr hN.symm n₁ = m₁ := Fin.ext rfl
            have hm₂_eq : finCongr hN.symm n₂ = m₂ := Fin.ext rfl
            let r_map : Fin (Y.dims m₁) → Fin (X.dims n₁) := fun i =>
              ι n₁ (Fin.cast (congrArg Y.dims hm₁_eq.symm) i)
            let c_map : Fin (Y.dims m₂) → Fin (X.dims n₂) := fun j =>
              ι n₂ (Fin.cast (congrArg Y.dims hm₂_eq.symm) j)
            have hsub_mat : sliceMatrix Y m₁ m₂ = (sliceMatrix X n₁ n₂).submatrix r_map c_map := by
              ext i j
              simp only [sliceMatrix_apply, Matrix.submatrix_apply]
              rw [he]
              congr 1
              funext n
              by_cases hn1 : n = n₁
              · subst hn1
                simp only [↓reduceDIte, r_map]
                congr 1
                apply Fin.ext
                by_cases h1' : finCongr hN.symm n₁ = m₁
                · simp only [h1', ↓reduceDIte]
                  cases hm₁_eq; rfl
                · exact absurd hm₁_eq h1'
              · by_cases hn2 : n = n₂
                · subst hn2
                  simp only [hn1, ↓reduceDIte, c_map]
                  congr 1
                  apply Fin.ext
                  have hm21 : m₂ ≠ m₁ := ne_of_gt hltY
                  by_cases h1' : finCongr hN.symm n₂ = m₁
                  · exact absurd ((finCongr hN.symm).injective (h1'.trans hm₁_eq.symm)) hn1
                  · by_cases h2' : finCongr hN.symm n₂ = m₂
                    · simp only [hm₂_eq, hm21, ↓reduceDIte]
                      cases hm₂_eq; rfl
                    · exact absurd hm₂_eq h2'
                · have hm_n1 : finCongr hN.symm n ≠ m₁ :=
                    fun h => hn1 ((finCongr hN.symm).injective (h.trans hm₁_eq.symm))
                  have hm_n2 : finCongr hN.symm n ≠ m₂ :=
                    fun h => hn2 ((finCongr hN.symm).injective (h.trans hm₂_eq.symm))
                  simp only [hn1, hn2, hm_n1, hm_n2, ↓reduceDIte]
                  have hd1 : X.dims n = 1 := hallX n hn1 hn2
                  apply Fin.ext
                  have hlt1 : (ι n ⟨0, Y.dims_pos (finCongr hN.symm n)⟩).val < 1 :=
                    hd1 ▸ (ι n ⟨0, Y.dims_pos (finCongr hN.symm n)⟩).isLt
                  omega
            rw [hsub_mat]
            exact Matrix.rank_submatrix_le _ _ _

/-- Proposition 3.9 (`prop:add0`): `largeModeQZCRank` is a QZC rank function. -/
theorem isQZCRankFunction_largeModeQZCRank : IsQZCRankFunction largeModeQZCRank :=
  isQZCRankFunction_of_largeModeConditions isLargeModeConditions_largeModeQZCRank

/-! ### 2. Example 3.10 (`ex:slab`): Appending a slab of zeros can strictly increase QZC rank -/

/-- Example 3.10 (`ex:slab`): The $2 \times 2 \times 3$ tensor $\mathcal{X}$ with
$x_{111} = x_{222} = 1$ and $0$ elsewhere, obtained by appending a slab of zeros to
$\mathcal{I}_{2, 3}$. -/
@[expose]
def zeroSlabTensor : RealTensor where
  order := 3
  order_pos := by omega
  dims := fun n => if n.val = 2 then 3 else 2
  dims_pos := fun n => by split_ifs <;> omega
  entry := fun idx =>
    if (idx 0).val = 0 ∧ (idx 1).val = 0 ∧ (idx 2).val = 0 then 1
    else if (idx 0).val = 1 ∧ (idx 1).val = 1 ∧ (idx 2).val = 1 then 1
    else 0

@[simp]
theorem zeroSlabTensor_order : zeroSlabTensor.order = 3 := rfl

@[simp]
theorem zeroSlabTensor_dims (n : Fin zeroSlabTensor.order) :
    zeroSlabTensor.dims n = if n.val = 2 then 3 else 2 := rfl

@[simp]
theorem zeroSlabTensor_entry (idx : ∀ n : Fin zeroSlabTensor.order, Fin (zeroSlabTensor.dims n)) :
    zeroSlabTensor.entry idx =
      if (idx ⟨0, by simp⟩).val = 0 ∧ (idx ⟨1, by simp⟩).val = 0 ∧
         (idx ⟨2, by simp⟩).val = 0 then 1
      else if (idx ⟨0, by simp⟩).val = 1 ∧ (idx ⟨1, by simp⟩).val = 1 ∧
         (idx ⟨2, by simp⟩).val = 1 then 1
      else 0 := rfl

theorem isSubtensor_identity_zeroSlabTensor :
    IsSubtensor (identityTensor 2 3 (by omega) (by omega)) zeroSlabTensor := by
  rw [isSubtensor_def]
  refine ⟨rfl, fun n j => ⟨j.val, ?_⟩, fun _ _ _ hab => hab, fun j => ?_⟩
  · have hj := j.isLt
    simp only [identityTensor_dims] at hj
    rw [zeroSlabTensor_dims]
    split_ifs <;> omega
  · let k0 : Fin 3 := ⟨0, by omega⟩
    let k1 : Fin 3 := ⟨1, by omega⟩
    let k2 : Fin 3 := ⟨2, by omega⟩
    have hj_eq : ∀ n : Fin 3, n = k0 ∨ n = k1 ∨ n = k2 := by
      rintro ⟨k, hk⟩
      interval_cases k
      · exact Or.inl (Fin.ext rfl)
      · exact Or.inr (Or.inl (Fin.ext rfl))
      · exact Or.inr (Or.inr (Fin.ext rfl))
    change (identityTensor 2 3 (by omega) (by omega)).entry j =
      if (j k0).val = 0 ∧ (j k1).val = 0 ∧ (j k2).val = 0 then 1
      else if (j k0).val = 1 ∧ (j k1).val = 1 ∧ (j k2).val = 1 then 1
      else 0
    by_cases hall : ∀ n : Fin 3, j n = j k0
    · have he1 : (identityTensor 2 3 (by omega) (by omega)).entry j = 1 :=
        identityTensor_entry_of_eq (M := 2) (N := 3) (hM := by omega) (hN := by omega) hall
      rw [he1]
      have hj0_lt := (j k0).isLt
      simp only [identityTensor_dims] at hj0_lt
      have hj0 : (j k0).val = 0 ∨ (j k0).val = 1 := by omega
      have h1 : (j k1).val = (j k0).val := congr_arg Fin.val (hall k1)
      have h2 : (j k2).val = (j k0).val := congr_arg Fin.val (hall k2)
      rcases hj0 with hv | hv <;> simp [hv, h1, h2]
    · have he0 : (identityTensor 2 3 (by omega) (by omega)).entry j = 0 :=
        identityTensor_entry_of_ne (M := 2) (N := 3) (hM := by omega) (hN := by omega) hall
      rw [he0]
      have hnot0 : ¬((j k0).val = 0 ∧ (j k1).val = 0 ∧ (j k2).val = 0) := by
        rintro ⟨h0, h1, h2⟩
        apply hall
        intro n
        rcases hj_eq n with rfl | rfl | rfl <;> ext <;> simp [h0, h1, h2]
      have hnot1 : ¬((j k0).val = 1 ∧ (j k1).val = 1 ∧ (j k2).val = 1) := by
        rintro ⟨h0, h1, h2⟩
        apply hall
        intro n
        rcases hj_eq n with rfl | rfl | rfl <;> ext <;> simp [h0, h1, h2]
      simp [hnot0, hnot1]

theorem largeModeQZCRank_zeroSlabTensor : largeModeQZCRank zeroSlabTensor = 3 := by
  let k0 : Fin zeroSlabTensor.order := ⟨0, zeroSlabTensor.order_pos⟩
  let k1 : Fin zeroSlabTensor.order := ⟨1, by rw [zeroSlabTensor_order]; omega⟩
  let k2 : Fin zeroSlabTensor.order := ⟨2, by rw [zeroSlabTensor_order]; omega⟩
  have hnot0 : ¬IsZero zeroSlabTensor := by
    intro h0
    have he := h0.entry_eq (fun _ => ⟨0, by rw [zeroSlabTensor_dims]; split_ifs <;> omega⟩)
    dsimp only [zeroSlabTensor] at he
    simp at he
  have hnot1 : ¬IsRankOne zeroSlabTensor := by
    rw [isRankOne_def]
    rintro ⟨a, _, hentry⟩
    let idx0 : ∀ n : Fin zeroSlabTensor.order, Fin (zeroSlabTensor.dims n) :=
      fun _ => ⟨0, by rw [zeroSlabTensor_dims]; split_ifs <;> omega⟩
    let idx1 : ∀ n : Fin zeroSlabTensor.order, Fin (zeroSlabTensor.dims n) :=
      fun _ => ⟨1, by rw [zeroSlabTensor_dims]; split_ifs <;> omega⟩
    let idxM : ∀ n : Fin zeroSlabTensor.order, Fin (zeroSlabTensor.dims n) := fun n =>
      if n = k0 then ⟨1, by rw [zeroSlabTensor_dims]; split_ifs <;> omega⟩
      else ⟨0, by rw [zeroSlabTensor_dims]; split_ifs <;> omega⟩
    have hm0 : idxM k0 = idx1 k0 :=
      ite_eq_left_iff.mpr fun h => absurd rfl h
    have h10 : k1 ≠ k0 := fun h => by have := congr_arg Fin.val h; contradiction
    have h20 : k2 ≠ k0 := fun h => by have := congr_arg Fin.val h; contradiction
    have hm1 : idxM k1 = idx0 k1 :=
      ite_eq_right_iff.mpr fun h => absurd h h10
    have hm2 : idxM k2 = idx0 k2 :=
      ite_eq_right_iff.mpr fun h => absurd h h20
    have h00 : (∏ n : Fin zeroSlabTensor.order, a n (idx0 n)) = 1 := by
      have h := (congr_fun hentry idx0).trans (Matrix.outerProd_apply a idx0)
      dsimp only [zeroSlabTensor] at h
      simp [idx0] at h
      exact h.symm
    have h11 : (∏ n : Fin zeroSlabTensor.order, a n (idx1 n)) = 1 := by
      have h := (congr_fun hentry idx1).trans (Matrix.outerProd_apply a idx1)
      dsimp only [zeroSlabTensor] at h
      simp [idx1] at h
      exact h.symm
    have hM0 : (∏ n : Fin zeroSlabTensor.order, a n (idxM n)) = 0 := by
      have h := (congr_fun hentry idxM).trans (Matrix.outerProd_apply a idxM)
      dsimp only [zeroSlabTensor] at h
      simp [idxM, k0] at h
      exact h.symm
    have ha0_1 : a k0 (idxM k0) ≠ 0 := by
      intro h0
      rw [hm0] at h0
      rw [Finset.prod_eq_zero (Finset.mem_univ k0) h0] at h11
      exact zero_ne_one h11
    have ha1_0 : a k1 (idxM k1) ≠ 0 := by
      intro h0
      rw [hm1] at h0
      rw [Finset.prod_eq_zero (Finset.mem_univ k1) h0] at h00
      exact zero_ne_one h00
    have ha2_0 : a k2 (idxM k2) ≠ 0 := by
      intro h0
      rw [hm2] at h0
      rw [Finset.prod_eq_zero (Finset.mem_univ k2) h0] at h00
      exact zero_ne_one h00
    rw [← Equiv.prod_comp (finCongr zeroSlabTensor_order.symm), Fin.prod_univ_three] at hM0
    have he0 : finCongr zeroSlabTensor_order.symm 0 = k0 := Fin.ext rfl
    have he1 : finCongr zeroSlabTensor_order.symm 1 = k1 := Fin.ext rfl
    have he2 : finCongr zeroSlabTensor_order.symm 2 = k2 := Fin.ext rfl
    rw [he0, he1, he2] at hM0
    exact mul_ne_zero (mul_ne_zero ha0_1 ha1_0) ha2_0 hM0
  have hcard3 : 3 ≤ (largeModes zeroSlabTensor).card := by
    have huniv : largeModes zeroSlabTensor = Finset.univ := by
      ext ⟨k, hk⟩
      have hk3 : k < 3 := hk
      simp only [mem_largeModes, zeroSlabTensor_dims, Finset.mem_univ, iff_true]
      interval_cases k <;> simp
    rw [huniv, Finset.card_univ, Fintype.card_fin, zeroSlabTensor_order]
  rw [largeModeQZCRank_of_three_le_modes hnot0 hnot1 hcard3]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun ⟨k, hk⟩ _ => ?_
    have hk3 : k < 3 := hk
    rw [zeroSlabTensor_dims]
    interval_cases k <;> simp
  · exact Finset.le_sup (f := zeroSlabTensor.dims) (Finset.mem_univ k2)

/-- Example 3.10 (`ex:slab`): Under the QZC rank function `largeModeQZCRank`, appending a slab
of zeros to $\mathcal{I}_{2, 3}$ strictly increases rank from $2$ to $3$. -/
theorem example_slab_strict_lt :
    largeModeQZCRank (identityTensor 2 3 (by omega) (by omega)) <
      largeModeQZCRank zeroSlabTensor := by
  rw [isQZCRankFunction_largeModeQZCRank.identity_eq (by omega) (by omega),
    largeModeQZCRank_zeroSlabTensor]
  omega

end Papers.arxiv_2012_04730
