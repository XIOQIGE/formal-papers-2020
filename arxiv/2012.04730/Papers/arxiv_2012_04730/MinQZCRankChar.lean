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

public import Papers.arxiv_2012_04730.MinQZCRank

/-!
# Characterization of the Minimum QZC Rank Function (Proposition 3.7)

Formalizes Proposition 3.7 (`prop:mincond`) from Section 3 (`sec:QZCrank`) of Wayne W. Wheeler,
*An Axiomatic Approach to Tensor Rank Functions* (`arXiv:2012.04730`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isQZCRankFunction_of_minCond`: any function satisfying Conditions (1)–(3) of Proposition 3.7 is
  a QZC rank function.
- `isQZCRankFunction_charMinQZCRank`: `charMinQZCRank` is a QZC rank function.
- `eq_minQZCRank_of_char`: Proposition 3.7 (`prop:mincond`), proving equality with `minQZCRank`.
-/

public section

namespace Papers.arxiv_2012_04730

private theorem isSparseDiagonal_identityTensor {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    ∀ (idx₁ idx₂ : Fin N → Fin M),
      (identityTensor M N hM hN).entry idx₁ ≠ 0 →
      (identityTensor M N hM hN).entry idx₂ ≠ 0 →
      idx₁ ≠ idx₂ → ∀ n : Fin N, idx₁ n ≠ idx₂ n := by
  intro idx₁ idx₂ h1 h2 hne n heq
  apply hne
  have hd1 := (isDiagonal_def _).mp (identityTensor_isDiagonal M N hM hN) idx₁ h1
  have hd2 := (isDiagonal_def _).mp (identityTensor_isDiagonal M N hM hN) idx₂ h2
  funext m
  apply Fin.ext
  rw [hd1 m n, hd2 m n]
  exact congr_arg Fin.val heq

private theorem fin_val_eqRec_dims_gen {α : Type*} (d : α → ℕ) {k₁ k₂ : α}
    (h : k₁ = k₂) (x : Fin (d k₁)) :
    (@Eq.rec α k₁ (fun k _ => Fin (d k)) x k₂ h).val = x.val := by
  subst h; rfl

private theorem piCongrLeft_val {α : Type*} (d : α → ℕ) (π : Equiv.Perm α)
    (x : ∀ m, Fin (d (π m))) (n : α) :
    (Equiv.piCongrLeft (fun k => Fin (d k)) π x n).val = (x (π.symm n)).val := by
  dsimp only [Equiv.piCongrLeft, Equiv.piCongrLeft', Equiv.coe_fn_symm_mk]
  exact fin_val_eqRec_dims_gen d (π.apply_symm_apply n) (x (π.symm n))

private theorem eqRec_fin_val {a b : ℕ} (h : a = b) (x : Fin a) :
    (@Eq.rec ℕ a (fun n _ => Fin n) x b h).val = x.val := by
  subst h; rfl

private theorem dite_val_pos_dep {α : Type*} {d : α → ℕ} {a b : α} {dec : Decidable (a = b)}
    (h : a = b) (x : Fin (d b)) (e : a ≠ b → Fin (d a)) :
    (@dite (Fin (d a)) (a = b) dec (fun h1 => h1 ▸ x) e).val = x.val := by
  subst h
  cases dec with
  | isFalse hn => exact absurd rfl hn
  | isTrue _ => rfl

private theorem dite_val_neg_dep {α : Type*} {d : α → ℕ} {a b : α} {dec : Decidable (a = b)}
    (hne : a ≠ b) (t : a = b → Fin (d a)) (e : a ≠ b → Fin (d a)) :
    (@dite (Fin (d a)) (a = b) dec t e).val = (e hne).val := by
  cases dec with
  | isFalse _ => rfl
  | isTrue h => exact absurd h hne

private theorem fin_dep_congr_val {α : Type*} {d : α → ℕ} (f : ∀ a, Fin (d a))
    {a b : α} (h : a = b) : (f a).val = (f b).val := by
  subst h; rfl

private theorem identityTensor_order_congr {M N₁ N₂ : ℕ} (hM : 0 < M)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (h : N₁ = N₂) :
    identityTensor M N₁ hM hN₁ = identityTensor M N₂ hM hN₂ := by
  subst h; rfl

private theorem sliceMatrix_transpose (X : RealTensor) {n₁ n₂ : Fin X.order} (hne : n₁ ≠ n₂) :
    Matrix.transpose (sliceMatrix X n₁ n₂) = sliceMatrix X n₂ n₁ := by
  ext i j
  simp only [Matrix.transpose_apply, sliceMatrix_apply]
  congr 1
  funext n
  by_cases h1 : n = n₂
  · subst h1; simp [hne.symm]
  · by_cases h2 : n = n₁
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem isSparseDiagonal_permuteModes {A : RealTensor} (π : Equiv.Perm (Fin A.order))
    (hA : ∀ idx₁ idx₂, A.entry idx₁ ≠ 0 → A.entry idx₂ ≠ 0 → idx₁ ≠ idx₂ → ∀ n, idx₁ n ≠ idx₂ n) :
    ∀ idx₁ idx₂, (permuteModes A π).entry idx₁ ≠ 0 → (permuteModes A π).entry idx₂ ≠ 0 →
      idx₁ ≠ idx₂ → ∀ m, idx₁ m ≠ idx₂ m := by
  intro idx₁ idx₂ h1 h2 hne m heq
  let j₁ : ∀ n : Fin A.order, Fin (A.dims n) :=
    Equiv.piCongrLeft (fun k => Fin (A.dims k)) π (fun r => idx₁ r)
  let j₂ : ∀ n : Fin A.order, Fin (A.dims n) :=
    Equiv.piCongrLeft (fun k => Fin (A.dims k)) π (fun r => idx₂ r)
  have h1' : A.entry j₁ ≠ 0 := by
    rw [← permuteModes_entry A π idx₁]
    exact h1
  have h2' : A.entry j₂ ≠ 0 := by
    rw [← permuteModes_entry A π idx₂]
    exact h2
  have hne' : j₁ ≠ j₂ := by
    intro h
    apply hne
    funext k
    apply Fin.ext
    have hval := congrArg Fin.val (congrFun h (π k))
    have hv1 := (piCongrLeft_val A.dims π (fun r => idx₁ r) (π k)).trans
      (fin_dep_congr_val idx₁ (π.symm_apply_apply k))
    have hv2 := (piCongrLeft_val A.dims π (fun r => idx₂ r) (π k)).trans
      (fin_dep_congr_val idx₂ (π.symm_apply_apply k))
    exact hv1.symm.trans (hval.trans hv2)
  have heq' : j₁ (π m) = j₂ (π m) := by
    apply Fin.ext
    have hv1 := (piCongrLeft_val A.dims π (fun r => idx₁ r) (π m)).trans
      (fin_dep_congr_val idx₁ (π.symm_apply_apply m))
    have hv2 := (piCongrLeft_val A.dims π (fun r => idx₂ r) (π m)).trans
      (fin_dep_congr_val idx₂ (π.symm_apply_apply m))
    exact hv1.trans ((congrArg Fin.val heq).trans hv2.symm)
  exact hA j₁ j₂ h1' h2' hne' (π m) heq'

private theorem tensorEquiv_isSparseDiagonal {X Y : RealTensor} (h : TensorEquiv X Y) :
    (∀ idx₁ idx₂, X.entry idx₁ ≠ 0 → X.entry idx₂ ≠ 0 → idx₁ ≠ idx₂ → ∀ n, idx₁ n ≠ idx₂ n) ↔
    (∀ idx₁ idx₂, Y.entry idx₁ ≠ 0 → Y.entry idx₂ ≠ 0 → idx₁ ≠ idx₂ → ∀ n, idx₁ n ≠ idx₂ n) := by
  rw [tensorEquiv_def] at h
  induction h with
  | rel A B hAB =>
    rw [tensorEquivStep_def] at hAB
    rcases hAB with ⟨α, hα, rfl⟩ | ⟨π, rfl⟩
    · simp [smulTensor_entry, hα]
    · refine ⟨fun hA => isSparseDiagonal_permuteModes π hA, fun hB => ?_⟩
      let B := permuteModes A π
      have heq : permuteModes B (π⁻¹ : Equiv.Perm (Fin B.order)) = A :=
        (permuteModes_permuteModes A π π⁻¹).trans (by rw [mul_inv_cancel, permuteModes_one])
      rw [← heq]
      exact isSparseDiagonal_permuteModes (π⁻¹ : Equiv.Perm (Fin B.order)) hB
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- First half of Proposition 3.7 (`prop:mincond`): any function $r : \mathcal{T} \to \mathbb{N}$
satisfying Conditions (1)–(3) is a QZC rank function. -/
theorem isQZCRankFunction_of_minCond {r : RealTensor → ℕ}
    (h1 : ∀ X, (r X = 0 ↔ IsZero X) ∧ (r X = 1 ↔ IsRankOne X))
    (h2 : ∀ {X Y : RealTensor}, TensorEquiv X Y → r X = r Y)
    (h3 : ∀ X : RealTensor, ¬IsZero X → ¬IsRankOne X →
      r X = sSup (minCondIdentitySet X ∪ minCondSubmatrixSet X ∪ {2})) :
    IsQZCRankFunction r where
  zero_iff X := (h1 X).1
  one_iff X := (h1 X).2
  identity_eq {M N} hM hN := by
    by_cases hM1 : M = 1
    · subst hM1
      exact (h1 _).2.mpr (identityTensor_one_isRankOne N (by omega))
    · have hM2 : 2 ≤ M := by omega
      let I := identityTensor M N hM (by omega)
      have hnot1 : ¬IsRankOne I := not_identityTensor_isRankOne_of_two_le hM2 hN
      have hnot0 : ¬IsZero I := fun h0 => by
        have he := h0.entry_eq (fun _ => ⟨0, by rw [identityTensor_dims]; exact hM⟩)
        have he1 : I.entry (fun _ => ⟨0, hM⟩) = 1 :=
          identityTensor_entry_of_eq (fun _ => rfl)
        exact one_ne_zero (he1.symm.trans he)
      rw [h3 I hnot0 hnot1]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨2, Or.inr rfl⟩ fun k hk => ?_
        rcases hk with (hS0 | hS1) | hk2
        · rcases mem_minCondIdentitySet.mp hS0 with ⟨hM', _, Y, hYI, hsub⟩
          rw [isSubtensor_def] at hsub
          rcases hsub with ⟨hord, ι, hmono, _⟩
          have hcard := Fintype.card_le_of_injective (ι ⟨0, Y.order_pos⟩) (hmono _).injective
          simp only [Fintype.card_fin] at hcard
          rw [identityTensor_dims] at hcard
          dsimp only at hcard
          have hsup : Y.dims ⟨0, Y.order_pos⟩ ≤ M := by
            have hle : Y.dims ⟨0, Y.order_pos⟩ ≤ Finset.univ.sup Y.dims :=
              Finset.le_sup (Finset.mem_univ _)
            rw [tensorEquiv_sup_dims_eq hYI] at hle
            exact hle.trans (Finset.sup_le fun _ _ => le_rfl)
          exact hcard.trans hsup
        · rcases mem_minCondSubmatrixSet.mp hS1 with ⟨m, l, A, Y, hYI, hsubmat, rfl⟩
          rw [isSubmatrixOf_def] at hsubmat
          rcases hsubmat with ⟨Z, hZY, hmat⟩
          by_cases hN2 : N = 2
          · subst hN2
            rw [isSubtensor_def] at hZY
            rcases hZY with ⟨hZord, ι, hmono, _⟩
            have hZ_le : ∀ n : Fin Z.order, Z.dims n ≤ M := by
              intro n
              have hcard := Fintype.card_le_of_injective (ι (finCongr hZord n)) (hmono _).injective
              have hm_eq : finCongr hZord.symm (finCongr hZord n) = n := Fin.ext rfl
              simp only [Fintype.card_fin, hm_eq] at hcard
              have hsup : Y.dims (finCongr hZord n) ≤ Finset.univ.sup Y.dims :=
                Finset.le_sup (Finset.mem_univ _)
              rw [tensorEquiv_sup_dims_eq hYI] at hsup
              exact hcard.trans (hsup.trans (Finset.sup_le fun _ _ => le_rfl))
            rcases hmat with ⟨hZ1, hm, _, _⟩ | ⟨hZ1, _, hk, _⟩ | ⟨n₁, n₂, _, hm, _, _, _⟩
            · exact (le_trans (Matrix.rank_le_height A) hm.le).trans (hZ_le _)
            · exact (le_trans (Matrix.rank_le_width A) hk.le).trans (hZ_le _)
            · exact (le_trans (Matrix.rank_le_height A) hm.le).trans (hZ_le _)
          · have hN3 : 3 ≤ N := by omega
            have hYsp :=
              (tensorEquiv_isSparseDiagonal hYI).mpr (isSparseDiagonal_identityTensor hM _)
            rw [isSubtensor_def] at hZY
            rcases hZY with ⟨hZord, ι, hmono, heZ⟩
            have hZsp : ∀ idx₁ idx₂, Z.entry idx₁ ≠ 0 → Z.entry idx₂ ≠ 0 → idx₁ ≠ idx₂ →
                ∀ n, idx₁ n ≠ idx₂ n := by
              intro idx₁ idx₂ h1e h2e hne n heq
              rw [heZ] at h1e h2e
              apply hne
              funext m
              have hm_eq : finCongr hZord.symm (finCongr hZord m) = m := Fin.ext rfl
              have hn_eq : finCongr hZord.symm (finCongr hZord n) = n := Fin.ext rfl
              have hinv : idx₁ (finCongr hZord.symm (finCongr hZord m)) =
                  idx₂ (finCongr hZord.symm (finCongr hZord m)) := by
                refine (hmono (finCongr hZord m)).injective ?_
                by_contra hne_idx
                have hne_all : (fun k => ι k (idx₁ (finCongr hZord.symm k))) ≠
                    (fun k => ι k (idx₂ (finCongr hZord.symm k))) :=
                  fun h => hne_idx (congr_fun h (finCongr hZord m))
                have hdiff_n :
                    ι (finCongr hZord n) (idx₁ (finCongr hZord.symm (finCongr hZord n))) =
                    ι (finCongr hZord n) (idx₂ (finCongr hZord.symm (finCongr hZord n))) :=
                  congrArg (ι (finCongr hZord n))
                    (Fin.ext (((fin_dep_congr_val idx₁ hn_eq).trans
                      (congrArg Fin.val heq)).trans (fin_dep_congr_val idx₂ hn_eq).symm))
                exact hYsp _ _ h1e h2e hne_all (finCongr hZord n) hdiff_n
              exact Fin.ext ((fin_dep_congr_val idx₁ hm_eq).symm.trans
                ((congrArg Fin.val hinv).trans (fin_dep_congr_val idx₂ hm_eq)))
            have hAr1 : A.rank ≤ 1 := by
              rcases hmat with ⟨_, _, hk, _⟩ | ⟨_, hm, _, _⟩ |
                  ⟨n₁, n₂, hlt, hm, hk, hall1, hAeq⟩
              · exact le_trans (Matrix.rank_le_width A) hk.le
              · exact le_trans (Matrix.rank_le_height A) hm.le
              · have hZord3 : 3 ≤ Z.order := by
                  rw [hZord, hYI.order_eq]
                  dsimp only [I]
                  rw [identityTensor_order]
                  exact hN3
                obtain ⟨n₃, hn31, hn32⟩ : ∃ n₃ : Fin Z.order, n₃ ≠ n₁ ∧ n₃ ≠ n₂ := by
                  by_contra hno
                  push Not at hno
                  have hsub : (Finset.univ : Finset (Fin Z.order)) ⊆ {n₁, n₂} := by
                    intro n _
                    by_cases h1' : n = n₁
                    · simp [h1']
                    · simp [hno n h1']
                  have hc := Finset.card_le_card hsub
                  simp [Finset.card_univ, Fintype.card_fin, ne_of_lt hlt] at hc
                  omega
                have hd3 : Z.dims n₃ = 1 := hall1 n₃ hn31 hn32
                have hA_one : ∀ i₁ j₁ i₂ j₂, A i₁ j₁ ≠ 0 → A i₂ j₂ ≠ 0 → i₁ = i₂ ∧ j₁ = j₂ := by
                  intro i₁ j₁ i₂ j₂ h1a h2a
                  rw [hAeq] at h1a h2a
                  simp only [sliceMatrix_apply] at h1a h2a
                  by_contra hne_ij
                  have hne_idx :
                      (fun n : Fin Z.order =>
                        if h1' : n = n₁ then h1' ▸ (hm ▸ i₁)
                        else if h2' : n = n₂ then h2' ▸ (hk ▸ j₁)
                        else ⟨0, Z.dims_pos n⟩) ≠
                      (fun n : Fin Z.order =>
                        if h1' : n = n₁ then h1' ▸ (hm ▸ i₂)
                        else if h2' : n = n₂ then h2' ▸ (hk ▸ j₂)
                        else ⟨0, Z.dims_pos n⟩) := by
                    intro heq_f
                    apply hne_ij
                    refine ⟨?_, ?_⟩
                    · have hf1 := congr_fun heq_f n₁
                      simp only [↓reduceDIte] at hf1
                      subst hm; exact hf1
                    · have hf2 := congr_fun heq_f n₂
                      have hne21 : n₂ ≠ n₁ := ne_of_gt hlt
                      simp only [hne21, ↓reduceDIte] at hf2
                      subst hk; exact hf2
                  have hdiff3 := hZsp _ _ h1a h2a hne_idx n₃
                  simp [hn31, hn32] at hdiff3
                by_cases hA0 : A = 0
                · rw [hA0, Matrix.rank_zero]; omega
                · obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, A i₀ j₀ ≠ 0 := by
                    by_contra h; push Not at h
                    exact hA0 (by ext i j; exact h i j)
                  rw [rank_le_one_iff_vecMulVec]
                  refine ⟨Pi.single i₀ (A i₀ j₀), Pi.single j₀ 1, ?_⟩
                  ext i j
                  simp only [Matrix.vecMulVec_apply]
                  by_cases hi : i = i₀ <;> by_cases hj : j = j₀
                  · subst hi hj; simp
                  · subst hi
                    simp only [Pi.single_eq_same, ne_eq, hj, not_false_eq_true, Pi.single_eq_of_ne,
                      mul_zero]
                    by_contra hne0
                    exact hj (hA_one i j i j₀ hne0 hij₀).2
                  · subst hj
                    simp only [ne_eq, hi, not_false_eq_true, Pi.single_eq_of_ne, Pi.single_eq_same,
                      zero_mul]
                    by_contra hne0
                    exact hi (hA_one i j i₀ j hne0 hij₀).1
                  · simp only [ne_eq, hi, not_false_eq_true, Pi.single_eq_of_ne, zero_mul]
                    by_contra hne0
                    exact hi (hA_one i j i₀ j₀ hne0 hij₀).1
            exact hAr1.trans (by omega)
        · simp only [Set.mem_singleton_iff] at hk2
          omega
      · refine le_csSup (minCondSet_bddAbove I) (Or.inl (Or.inl (mem_minCondIdentitySet.mpr
          ⟨hM, hN, I, tensorEquiv_refl I, IsSubtensor.refl I⟩)))
  embedMatrix_eq {I₁ I₂} hI₁ hI₂ N hN A := by
    let X := embedMatrix hI₁ hI₂ N hN A
    have hXord : X.order = N := embedMatrix_order hI₁ hI₂ N hN A
    let x0 : Fin X.order := ⟨0, by rw [hXord]; omega⟩
    let x1 : Fin X.order := ⟨1, by rw [hXord]; omega⟩
    have hx01 : x0 ≠ x1 := by simp [Fin.ext_iff, x0, x1]
    have h1x : ∀ n : Fin X.order, n ≠ x0 → n ≠ x1 → X.dims n = 1 := by
      intro n hn0 hn1
      have h0v : n.val ≠ 0 := fun h => hn0 (Fin.ext h)
      have h1v : n.val ≠ 1 := fun h => hn1 (Fin.ext h)
      exact embedMatrix_dims_ge hI₁ hI₂ N hN A (by omega)
    have hsl : sliceMatrix X x0 x1 = A := sliceMatrix_embedMatrix hI₁ hI₂ N hN A
    have hsl_rank : (sliceMatrix X x0 x1).rank = A.rank := by
      rw [hsl]
      rfl
    by_cases hA0 : A = 0
    · have hX0 : IsZero X := by
        rw [isZero_def]
        intro idx
        rw [embedMatrix_entry, hA0, Matrix.zero_apply]
      rw [(h1 X).1.mpr hX0, hA0, Matrix.rank_zero]
    · by_cases hAr1 : A.rank ≤ 1
      · have hXr1 : IsRankOne X := by
          refine isRankOne_of_sliceMatrix_rank_le_one (fun h0 => hA0 ?_) hx01 h1x
            (by rw [hsl_rank]; exact hAr1)
          ext i j
          have he := congr_fun (congr_fun hsl i) j
          simp only [Matrix.zero_apply]
          have hcast : sliceMatrix X x0 x1 i j =
              sliceMatrix X x0 x1
                (Fin.cast (embedMatrix_dims_zero hI₁ hI₂ N hN A).symm i)
                (Fin.cast (embedMatrix_dims_one hI₁ hI₂ N hN A).symm j) := rfl
          rw [← he, hcast, sliceMatrix_apply]
          exact h0.entry_eq _
        have hAr_eq : A.rank = 1 := by
          have hne0 : A.rank ≠ 0 := fun hr0 => hA0 ((rank_eq_zero_iff_eq_zero A).mp hr0)
          omega
        rw [(h1 X).2.mpr hXr1, hAr_eq]
      · have hXnot0 : ¬IsZero X := fun h0 => hA0 (by
          ext i j
          have he := congr_fun (congr_fun hsl i) j
          simp only [Matrix.zero_apply]
          have hcast : sliceMatrix X x0 x1 i j =
              sliceMatrix X x0 x1
                (Fin.cast (embedMatrix_dims_zero hI₁ hI₂ N hN A).symm i)
                (Fin.cast (embedMatrix_dims_one hI₁ hI₂ N hN A).symm j) := rfl
          rw [← he, hcast, sliceMatrix_apply]
          exact h0.entry_eq _)
        have hXnot1 : ¬IsRankOne X := fun hr1 => hAr1 (by
          rw [← hsl_rank, sliceMatrix_rank_eq_one_of_isRankOne hr1 hx01 h1x])
        rw [h3 X hXnot0 hXnot1]
        refine le_antisymm ?_ ?_
        · refine csSup_le ⟨2, Or.inr rfl⟩ fun k hk => ?_
          rcases hk with (hS0 | hS1) | hk2
          · rcases mem_minCondIdentitySet.mp hS0 with ⟨hM, hX2, Y, hYX, hsub⟩
            by_cases hM1 : k ≤ 1
            · omega
            · have hM2 : 2 ≤ k := by omega
              obtain ⟨q₁, q₂, hq, hYq⟩ := (tensorEquiv_two_active_modes (tensorEquiv_symm hYX)).mp
                ⟨x0, x1, hx01, h1x⟩
              rw [isSubtensor_def] at hsub
              rcases hsub with ⟨hord, ι, hmono, he⟩
              let I_id := identityTensor k X.order hM (by omega)
              have hY_ge2 : ∀ m : Fin Y.order, 2 ≤ Y.dims m := by
                intro m
                have hcard := Fintype.card_le_of_injective (ι m) (hmono m).injective
                simp only [Fintype.card_fin] at hcard
                rw [identityTensor_dims] at hcard
                dsimp only at hcard
                exact hM2.trans hcard
              have hrY : (sliceMatrix Y q₁ q₂).rank = A.rank := by
                rw [← hsl_rank]
                exact (sliceMatrix_rank_eq_of_tensorEquiv (tensorEquiv_symm hYX)
                  hx01 h1x hq hYq).symm
              rw [← hrY]
              let r_map : Fin k → Fin (Y.dims q₁) := fun i =>
                ι q₁ (Fin.cast (congrFun (identityTensor_dims k X.order hM _) _).symm i)
              let c_map : Fin k → Fin (Y.dims q₂) := fun j =>
                ι q₂ (Fin.cast (congrFun (identityTensor_dims k X.order hM _) _).symm j)
              have hsub_id : (1 : Matrix (Fin k) (Fin k) ℝ) =
                  (sliceMatrix Y q₁ q₂).submatrix r_map c_map := by
                ext i j
                simp only [Matrix.one_apply, Matrix.submatrix_apply, sliceMatrix_apply]
                let idx : ∀ m : Fin I_id.order, Fin (I_id.dims m) := fun m =>
                  if finCongr hord m = q₁ then
                    Fin.cast (congrFun (identityTensor_dims k X.order hM _) _).symm i
                  else
                    Fin.cast (congrFun (identityTensor_dims k X.order hM _) _).symm j
                have hidx_val : ∀ m : Fin I_id.order,
                    (idx m).val = if finCongr hord m = q₁ then i.val else j.val := fun m => by
                  dsimp only [idx]
                  split_ifs <;> rfl
                have hsl_eq :
                    Y.entry (fun n => if h1' : n = q₁ then h1' ▸ r_map i
                      else if h2' : n = q₂ then h2' ▸ c_map j else ⟨0, Y.dims_pos n⟩) =
                    I_id.entry idx := by
                  rw [he idx]
                  congr 1
                  funext n
                  have hn_mem : n = q₁ ∨ n = q₂ := by
                    by_contra hnot
                    push Not at hnot
                    have hd1 := hYq n hnot.1 hnot.2
                    have hd2 := hY_ge2 n
                    omega
                  have hn_eq : finCongr hord (finCongr hord.symm n) = n := Fin.ext rfl
                  rcases hn_mem with rfl | rfl
                  · simp only [↓reduceDIte, r_map]
                    congr 1
                    apply Fin.ext
                    simp only [Fin.val_cast, hidx_val, hn_eq, ↓reduceIte]
                  · simp only [hq.symm, ↓reduceDIte, c_map]
                    congr 1
                    apply Fin.ext
                    simp only [Fin.val_cast, hidx_val, hn_eq, hq.symm, ↓reduceIte]
                rw [hsl_eq]
                by_cases hij : i = j
                · subst hij
                  rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
                  symm
                  refine identityTensor_entry_of_eq fun m => ?_
                  apply Fin.ext
                  dsimp only [idx]
                  split_ifs <;> simp
                · rw [ite_eq_right_iff.mpr fun h => absurd h hij]
                  symm
                  refine identityTensor_entry_of_ne fun hall => hij ?_
                  have h1' := congrArg Fin.val (hall (finCongr hord.symm q₁))
                  have h2' := congrArg Fin.val (hall (finCongr hord.symm q₂))
                  have hq1_eq : finCongr hord (finCongr hord.symm q₁) = q₁ := Fin.ext rfl
                  have hq2_eq : finCongr hord (finCongr hord.symm q₂) = q₂ := Fin.ext rfl
                  rw [hidx_val, hq1_eq] at h1'
                  rw [hidx_val, hq2_eq] at h2'
                  simp only [↓reduceIte, hq.symm] at h1' h2'
                  exact Fin.ext (h1'.trans h2'.symm)
              have hr1 := Matrix.rank_submatrix_le (sliceMatrix Y q₁ q₂) r_map c_map
              rw [← hsub_id, Matrix.rank_one, Fintype.card_fin] at hr1
              exact hr1
          · rcases mem_minCondSubmatrixSet.mp hS1 with ⟨m, l, B, Y, hYX, hsubmat, rfl⟩
            rw [isSubmatrixOf_def] at hsubmat
            rcases hsubmat with ⟨Z, hZY, hmat⟩
            obtain ⟨q₁, q₂, hq, hYq⟩ := (tensorEquiv_two_active_modes (tensorEquiv_symm hYX)).mp
              ⟨x0, x1, hx01, h1x⟩
            have hrY : (sliceMatrix Y q₁ q₂).rank = A.rank := by
              rw [← hsl_rank]
              exact (sliceMatrix_rank_eq_of_tensorEquiv (tensorEquiv_symm hYX)
                hx01 h1x hq hYq).symm
            rw [← hrY]
            rw [isSubtensor_def] at hZY
            rcases hZY with ⟨hZord, ι, hmono, heZ⟩
            have hZ_le_Y : ∀ n : Fin Z.order, Z.dims n ≤ Y.dims (finCongr hZord n) := by
              intro n
              have hcard := Fintype.card_le_of_injective (ι (finCongr hZord n)) (hmono _).injective
              have hm_eq : finCongr hZord.symm (finCongr hZord n) = n := Fin.ext rfl
              simp only [Fintype.card_fin, hm_eq] at hcard
              exact hcard
            rcases hmat with ⟨_, _, hk, _⟩ | ⟨_, hm, _, _⟩ | ⟨n₁, n₂, hlt, hm, hk, hall1, hBeq⟩
            · exact (le_trans (Matrix.rank_le_width B) hk.le).trans (by rw [hrY]; omega)
            · exact (le_trans (Matrix.rank_le_height B) hm.le).trans (by rw [hrY]; omega)
            · by_cases hn1_in : finCongr hZord n₁ ∈ ({q₁, q₂} : Finset _)
              · by_cases hn2_in : finCongr hZord n₂ ∈ ({q₁, q₂} : Finset _)
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hn1_in hn2_in
                  have hne_fin : finCongr hZord n₁ ≠ finCongr hZord n₂ :=
                    fun h => ne_of_lt hlt ((finCongr hZord).injective h)
                  let r_map : Fin m → Fin (Y.dims (finCongr hZord n₁)) := fun i =>
                    ι (finCongr hZord n₁) (Fin.cast (by
                      have hm_eq : finCongr hZord.symm (finCongr hZord n₁) = n₁ := Fin.ext rfl
                      rw [hm_eq]; exact hm) i)
                  let c_map : Fin l → Fin (Y.dims (finCongr hZord n₂)) := fun j =>
                    ι (finCongr hZord n₂) (Fin.cast (by
                      have hm_eq : finCongr hZord.symm (finCongr hZord n₂) = n₂ := Fin.ext rfl
                      rw [hm_eq]; exact hk) j)
                  have hsub_B : B =
                      (sliceMatrix Y (finCongr hZord n₁) (finCongr hZord n₂)).submatrix
                        r_map c_map := by
                    ext i j
                    rw [hBeq i j]
                    simp only [sliceMatrix_apply, Matrix.submatrix_apply]
                    rw [heZ]
                    congr 1
                    funext p
                    by_cases hp1 : p = finCongr hZord n₁
                    · subst hp1
                      have hm_eq : finCongr hZord.symm (finCongr hZord n₁) = n₁ := Fin.ext rfl
                      simp only [↓reduceDIte, r_map]
                      congr 1
                      apply Fin.ext
                      exact ((dite_val_pos_dep (d := Z.dims) hm_eq (hm ▸ i) _).trans
                        (eqRec_fin_val hm i)).trans (Fin.val_cast _ i).symm
                    · by_cases hp2 : p = finCongr hZord n₂
                      · subst hp2
                        have hm_eq : finCongr hZord.symm (finCongr hZord n₂) = n₂ := Fin.ext rfl
                        have hne21 : finCongr hZord.symm (finCongr hZord n₂) ≠ n₁ :=
                          fun h => ne_of_gt hlt (hm_eq.symm.trans h)
                        simp only [hp1, ↓reduceDIte, c_map]
                        congr 1
                        apply Fin.ext
                        exact (((dite_val_neg_dep (d := Z.dims) hne21 _ _).trans
                          (dite_val_pos_dep (d := Z.dims) hm_eq (hk ▸ j) _)).trans
                          (eqRec_fin_val hk j)).trans (Fin.val_cast _ j).symm
                      · have hm1 : finCongr hZord.symm p ≠ n₁ :=
                          fun h => hp1 ((finCongr hZord.symm).injective (h.trans (Fin.ext rfl)))
                        have hm2 : finCongr hZord.symm p ≠ n₂ :=
                          fun h => hp2 ((finCongr hZord.symm).injective (h.trans (Fin.ext rfl)))
                        simp only [hp1, hp2, hm1, hm2, ↓reduceDIte]
                        have hd1 : Y.dims p = 1 := by
                          apply hYq p
                          · intro hq1; subst hq1
                            rcases hn1_in with h1' | h1' <;> rcases hn2_in with h2' | h2'
                            · exact absurd (h1'.trans h2'.symm) hne_fin
                            · exact hp1 h1'.symm
                            · exact hp2 h2'.symm
                            · exact absurd (h1'.trans h2'.symm) hne_fin
                          · intro hq2; subst hq2
                            rcases hn1_in with h1' | h1' <;> rcases hn2_in with h2' | h2'
                            · exact absurd (h1'.trans h2'.symm) hne_fin
                            · exact hp2 h2'.symm
                            · exact hp1 h1'.symm
                            · exact absurd (h1'.trans h2'.symm) hne_fin
                        apply Fin.ext
                        have hlt1 : (ι p ⟨0, Z.dims_pos (finCongr hZord.symm p)⟩).val < 1 :=
                          hd1 ▸ (ι p ⟨0, Z.dims_pos (finCongr hZord.symm p)⟩).isLt
                        omega
                  have hrB := Matrix.rank_submatrix_le
                    (sliceMatrix Y (finCongr hZord n₁) (finCongr hZord n₂)) r_map c_map
                  rw [← hsub_B] at hrB
                  rcases hn1_in with h1' | h1' <;> rcases hn2_in with h2' | h2'
                  · exact absurd (h1'.trans h2'.symm) hne_fin
                  · rw [h1', h2'] at hrB; exact hrB
                  · rw [h1', h2', ← sliceMatrix_transpose Y hq, Matrix.rank_transpose] at hrB
                    exact hrB
                  · exact absurd (h1'.trans h2'.symm) hne_fin
                · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn2_in
                  have hd1 : Z.dims n₂ = 1 := by
                    have hle1 := (hZ_le_Y n₂).trans_eq (hYq _ hn2_in.1 hn2_in.2)
                    have hpos := Z.dims_pos n₂
                    omega
                  exact (le_trans (Matrix.rank_le_width B) hk.le).trans (by rw [hd1, hrY]; omega)
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn1_in
                have hd1 : Z.dims n₁ = 1 := by
                  have hle1 := (hZ_le_Y n₁).trans_eq (hYq _ hn1_in.1 hn1_in.2)
                  have hpos := Z.dims_pos n₁
                  omega
                exact (le_trans (Matrix.rank_le_height B) hm.le).trans (by rw [hd1, hrY]; omega)
          · simp only [Set.mem_singleton_iff] at hk2
            omega
        · refine le_csSup (minCondSet_bddAbove X) (Or.inl (Or.inr (mem_minCondSubmatrixSet.mpr ?_)))
          refine ⟨I₁, I₂, A, X, tensorEquiv_refl X, ?_, rfl⟩
          rw [isSubmatrixOf_def]
          refine ⟨X, IsSubtensor.refl X, Or.inr (Or.inr ⟨x0, x1,
            by simp [Fin.lt_def, x0, x1], rfl, rfl, h1x, fun i j => ?_⟩)⟩
          rw [hsl]
  smul_eq {α} hα X := (h2 (TensorEquiv.of_smul hα X)).symm
  permuteModes_eq X π := (h2 (TensorEquiv.of_permuteModes X π)).symm
  subtensor_le {Y X} hYX := by
    by_cases hY0 : IsZero Y
    · rw [(h1 Y).1.mpr hY0]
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
      · rw [(h1 Y).2.mpr hY1]
        have hne0 : r X ≠ 0 := fun hrx => hX0 ((h1 X).1.mp hrx)
        omega
      · have hX1 : ¬IsRankOne X := fun h => hY1 (h.subtensor hYX hY0)
        rw [h3 Y hY0 hY1, h3 X hX0 hX1]
        refine csSup_le_csSup (minCondSet_bddAbove X) ⟨2, Or.inr rfl⟩ fun k hk => ?_
        rcases hk with (hS0 | hS1) | hk2
        · rcases mem_minCondIdentitySet.mp hS0 with ⟨hM, hN, Y', hY'Y, hsub⟩
          have hord := ((isSubtensor_def _ _).mp hYX).1
          obtain ⟨X', hXX', hsub'⟩ := exists_tensorEquiv_isSubtensor (tensorEquiv_symm hY'Y) hYX
          refine Or.inl (Or.inl (mem_minCondIdentitySet.mpr
            ⟨hM, hord ▸ hN, X', tensorEquiv_symm hXX', ?_⟩))
          rw [← identityTensor_order_congr hM (by omega) (by omega) hord]
          exact hsub.trans hsub'
        · rcases mem_minCondSubmatrixSet.mp hS1 with ⟨m, l, A, Y', hY'Y, hsubmat, rfl⟩
          rw [isSubmatrixOf_def] at hsubmat
          rcases hsubmat with ⟨Z, hZY', hmat⟩
          obtain ⟨X', hXX', hsub'⟩ := exists_tensorEquiv_isSubtensor (tensorEquiv_symm hY'Y) hYX
          refine Or.inl (Or.inr (mem_minCondSubmatrixSet.mpr
            ⟨m, l, A, X', tensorEquiv_symm hXX', ?_, rfl⟩))
          rw [isSubmatrixOf_def]
          exact ⟨Z, hZY'.trans hsub', hmat⟩
        · exact Or.inr hk2

/-- `charMinQZCRank` is a QZC rank function. -/
theorem isQZCRankFunction_charMinQZCRank : IsQZCRankFunction charMinQZCRank := by
  refine isQZCRankFunction_of_minCond
    (fun X => ⟨⟨fun h => ?_, fun h => by rw [charMinQZCRank_of_isZero h]⟩,
      ⟨fun h => ?_, fun h => by rw [charMinQZCRank_of_isRankOne h]⟩⟩)
    charMinQZCRank_tensorEquiv (fun X hz hr1 => charMinQZCRank_of_not hz hr1)
  · by_contra h0
    by_cases h1 : IsRankOne X
    · rw [charMinQZCRank_of_isRankOne h1] at h; omega
    · have h2 := two_le_charMinQZCRank_of_not_isRankOne h0 h1; omega
  · by_contra h1
    by_cases h0 : IsZero X
    · rw [charMinQZCRank_of_isZero h0] at h; omega
    · have h2 := two_le_charMinQZCRank_of_not_isRankOne h0 h1; omega

/-- Proposition 3.7 (`prop:mincond`): Any function $r : \mathcal{T} \to \mathbb{N}$ satisfying
Conditions (1)–(3) of Proposition 3.7 equals the minimum QZC rank function $\mu$. -/
theorem eq_minQZCRank_of_char {r : RealTensor → ℕ}
    (h1 : ∀ X, (r X = 0 ↔ IsZero X) ∧ (r X = 1 ↔ IsRankOne X))
    (h2 : ∀ {X Y : RealTensor}, TensorEquiv X Y → r X = r Y)
    (h3 : ∀ X : RealTensor, ¬IsZero X → ¬IsRankOne X →
      r X = sSup (minCondIdentitySet X ∪ minCondSubmatrixSet X ∪ {2})) :
    r = minQZCRank := by
  have hr : IsQZCRankFunction r := isQZCRankFunction_of_minCond h1 h2 h3
  funext X
  refine le_antisymm ?_ ((qzcRankLE_def _ _).mp (minQZCRank_le hr) X)
  by_cases hz : IsZero X
  · rw [(h1 X).1.mpr hz, (isQZCRankFunction_minQZCRank.zero_iff X).mpr hz]
  · by_cases hr1 : IsRankOne X
    · rw [(h1 X).2.mpr hr1, (isQZCRankFunction_minQZCRank.one_iff X).mpr hr1]
    · rw [h3 X hz hr1]
      refine csSup_le ⟨2, Or.inr rfl⟩ fun k hk => ?_
      rcases hk with (hS0 | hS1) | hk2
      · rcases mem_minCondIdentitySet.mp hS0 with ⟨hM, hN, Y, hYX, hsub⟩
        calc k = minQZCRank (identityTensor k X.order hM (by omega)) :=
              (isQZCRankFunction_minQZCRank.identity_eq hM hN).symm
          _ ≤ minQZCRank Y := isQZCRankFunction_minQZCRank.subtensor_le hsub
          _ = minQZCRank X := isQZCRankFunction_minQZCRank.of_tensorEquiv hYX
      · rcases mem_minCondSubmatrixSet.mp hS1 with ⟨m, l, A, Y, hYX, hsubmat, rfl⟩
        rw [isSubmatrixOf_def] at hsubmat
        rcases hsubmat with ⟨Z, hZY, hmat⟩
        have hAY : A.rank ≤ minQZCRank Y := by
          rcases hmat with ⟨_, _, hk, hAeq⟩ | ⟨_, hm, _, hAeq⟩ |
              ⟨n₁, n₂, hlt, hm, hk, hall1, hAeq⟩
          · by_cases hA0 : A = 0
            · rw [hA0, Matrix.rank_zero]
              exact Nat.zero_le _
            · obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, A i j ≠ 0 := by
                by_contra h; push Not at h
                exact hA0 (by ext i j; exact h i j)
              have hY0 : ¬IsZero Y := by
                rw [isSubtensor_def] at hZY
                rcases hZY with ⟨_, ι, _, heZ⟩
                intro hzero
                apply hij₀
                rw [hAeq i₀ j₀, heZ]
                exact hzero.entry_eq _
              have hne0 : minQZCRank Y ≠ 0 := by
                rw [ne_eq, isQZCRankFunction_minQZCRank.zero_iff]
                exact hY0
              have hrank1 : A.rank ≤ 1 := le_trans (Matrix.rank_le_width A) hk.le
              omega
          · by_cases hA0 : A = 0
            · rw [hA0, Matrix.rank_zero]
              exact Nat.zero_le _
            · obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, A i j ≠ 0 := by
                by_contra h; push Not at h
                exact hA0 (by ext i j; exact h i j)
              have hY0 : ¬IsZero Y := by
                rw [isSubtensor_def] at hZY
                rcases hZY with ⟨_, ι, _, heZ⟩
                intro hzero
                apply hij₀
                rw [hAeq i₀ j₀, heZ]
                exact hzero.entry_eq _
              have hne0 : minQZCRank Y ≠ 0 := by
                rw [ne_eq, isQZCRankFunction_minQZCRank.zero_iff]
                exact hY0
              have hrank1 : A.rank ≤ 1 := le_trans (Matrix.rank_le_height A) hm.le
              omega
          · have hZord : 2 ≤ Z.order := by
              have h1' := n₁.isLt
              have h2' := n₂.isLt
              omega
            let π0 : Equiv.Perm (Fin Z.order) := Equiv.swap ⟨0, by omega⟩ n₁
            let n₂' : Fin Z.order := π0.symm n₂
            have hn₂'_ne0 : n₂' ≠ ⟨0, by omega⟩ := by
              intro h
              have h_eq : n₂ = π0 ⟨0, by omega⟩ := π0.symm_apply_eq.mp h
              simp only [π0, Equiv.swap_apply_left] at h_eq
              exact ne_of_gt hlt h_eq
            let π : Equiv.Perm (Fin Z.order) := (Equiv.swap ⟨1, by omega⟩ n₂').trans π0
            have hπ0 : π ⟨0, by omega⟩ = n₁ := by
              have hsw : Equiv.swap ⟨1, by omega⟩ n₂' ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
                Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) hn₂'_ne0.symm
              change π0 (Equiv.swap ⟨1, by omega⟩ n₂' ⟨0, by omega⟩) = n₁
              rw [hsw]
              exact Equiv.swap_apply_left _ _
            have hπ1 : π ⟨1, by omega⟩ = n₂ := by
              change π0 (Equiv.swap ⟨1, by omega⟩ n₂' ⟨1, by omega⟩) = n₂
              rw [Equiv.swap_apply_left]
              exact π0.apply_symm_apply n₂
            let Z' := permuteModes Z π
            have hZ'ord : Z'.order = Z.order := permuteModes_order Z π
            let z0 : Fin Z'.order := ⟨0, by rw [hZ'ord]; omega⟩
            let z1 : Fin Z'.order := ⟨1, by rw [hZ'ord]; omega⟩
            have hZ'1 : ∀ p : Fin Z'.order, 2 ≤ p.val → Z'.dims p = 1 := by
              intro p hp2
              have hp0 : p ≠ ⟨0, by omega⟩ := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              have hp1 : p ≠ ⟨1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              have hpn1 : π p ≠ n₁ := fun h => hp0 (π.injective (h.trans hπ0.symm))
              have hpn2 : π p ≠ n₂ := fun h => hp1 (π.injective (h.trans hπ1.symm))
              exact hall1 (π p) hpn1 hpn2
            have hA_slice : A.rank = (sliceMatrix Z' z0 z1).rank := by
              have hm' : m = Z'.dims z0 :=
                hm.trans (show Z.dims n₁ = Z'.dims z0 from by
                  change Z.dims n₁ = Z.dims (π z0)
                  congr 1
                  exact hπ0.symm)
              have hk' : l = Z'.dims z1 :=
                hk.trans (show Z.dims n₂ = Z'.dims z1 from by
                  change Z.dims n₂ = Z.dims (π z1)
                  congr 1
                  exact hπ1.symm)
              have hsub_A : A = (sliceMatrix Z' z0 z1).submatrix
                  (finCongr hm') (finCongr hk') := by
                ext i j
                rw [hAeq i j, Matrix.submatrix_apply, sliceMatrix_apply, sliceMatrix_apply]
                change Z.entry _ = (permuteModes Z π).entry _
                rw [permuteModes_entry]
                congr 1
                funext n
                apply Fin.ext
                refine Eq.trans ?_ (piCongrLeft_val Z.dims π _ n).symm
                have hπsymm0 : π.symm n₁ = z0 :=
                  Fin.ext (congrArg Fin.val (π.symm_apply_eq.mpr hπ0.symm))
                have hπsymm1 : π.symm n₂ = z1 :=
                  Fin.ext (congrArg Fin.val (π.symm_apply_eq.mpr hπ1.symm))
                have hz10 : z1 ≠ z0 := by simp [Fin.ext_iff, z0, z1]
                by_cases hn1 : n = n₁
                · have hsymm : π.symm n = z0 := (congrArg π.symm hn1).trans hπsymm0
                  refine ((dite_val_pos_dep (d := Z.dims) hn1 (hm ▸ i) _).trans
                    (eqRec_fin_val hm i)).trans ?_
                  exact (Fin.val_cast hm' i).symm.trans
                    (dite_val_pos_dep (d := Z'.dims) hsymm (finCongr hm' i) _).symm
                · by_cases hn2 : n = n₂
                  · have hsymm1 : π.symm n = z1 := (congrArg π.symm hn2).trans hπsymm1
                    have hsymm0 : π.symm n ≠ z0 := fun h => hz10 (hsymm1.symm.trans h)
                    refine (((dite_val_neg_dep (d := Z.dims) hn1 _ _).trans
                      (dite_val_pos_dep (d := Z.dims) hn2 (hk ▸ j) _)).trans
                      (eqRec_fin_val hk j)).trans ?_
                    refine (Fin.val_cast hk' j).symm.trans ?_
                    exact ((dite_val_neg_dep (d := Z'.dims) hsymm0 _ _).trans
                      (dite_val_pos_dep (d := Z'.dims) hsymm1 (finCongr hk' j) _)).symm
                  · have hn'0 : π.symm n ≠ z0 := fun h =>
                      hn1 ((π.symm_apply_eq.mp (h.trans (Fin.ext rfl))).trans hπ0)
                    have hn'1 : π.symm n ≠ z1 := fun h =>
                      hn2 ((π.symm_apply_eq.mp (h.trans (Fin.ext rfl))).trans hπ1)
                    refine ((dite_val_neg_dep (d := Z.dims) hn1 _ _).trans
                      (dite_val_neg_dep (d := Z.dims) hn2 _ _)).trans ?_
                    exact ((dite_val_neg_dep (d := Z'.dims) hn'0 _ _).trans
                      (dite_val_neg_dep (d := Z'.dims) hn'1 _ _)).symm
              rw [hsub_A, Matrix.rank_submatrix]
            have hZ'ord2 : 2 ≤ Z'.order := by rw [hZ'ord]; exact hZord
            calc A.rank = (sliceMatrix Z' z0 z1).rank := hA_slice
              _ = minQZCRank Z' :=
                (isQZCRankFunction_minQZCRank.sliceMatrix_eq_of_dims_eq_one hZ'ord2 hZ'1).symm
              _ = minQZCRank Z := isQZCRankFunction_minQZCRank.permuteModes_eq Z π
              _ ≤ minQZCRank Y := isQZCRankFunction_minQZCRank.subtensor_le hZY
        exact hAY.trans_eq (isQZCRankFunction_minQZCRank.of_tensorEquiv hYX)
      · simp only [Set.mem_singleton_iff] at hk2
        rw [hk2]
        have hne0 : minQZCRank X ≠ 0 := by
          rw [ne_eq, isQZCRankFunction_minQZCRank.zero_iff]
          exact hz
        have hne1 : minQZCRank X ≠ 1 := by
          rw [ne_eq, isQZCRankFunction_minQZCRank.one_iff]
          exact hr1
        omega

end Papers.arxiv_2012_04730
