module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saúl A. Blanco, Charles Buehrle,
   "Presentations of Coxeter groups of type $A$, $B$, and $D$ using prefix-reversal generators",
   arXiv:2010.13274, https://arxiv.org/abs/2010.13274. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.CoxeterD
public import Papers.arxiv_2010_13274.TypeA

/-!
# Prefix-Reversal Presentation of the Even-Signed Coxeter Group $D_n$

This module formalizes the prefix-reversal presentation of the even-signed hyperoctahedral
subgroup $D_n$ (`SignedPerm.typeDSubgroup n`) on the generator set
$\{\overline{r}_2, r_2, r_3, \dots, r_n\}$ (`GenD n`) with defining relator set `(Rd1)`–`(Rd10)`
(`prefixReversalRelatorsD n`) for $n > 3$, together with the standard Coxeter presentation on
$\{s_0', s_1, \dots, s_{n-1}\}$ (`coxeterRelatorsD n`) for $n \ge 3$.

## Main declarations

* `Papers.arxiv_2010_13274.coxeterGenD_eq_typeDSimpleRev`,
  `Papers.arxiv_2010_13274.coxeterPresentationD`,
  `Papers.arxiv_2010_13274.coxeterPresentedEquivTypeD`: identification of `coxeterGenD` with
  `SignedPerm.typeDSimpleRev`, standard Coxeter presentation of `SignedPerm.typeDSubgroup n` on
  `coxeterRelatorsD n` for $3 \le n$, and induced group isomorphism
  `PresentedGroup (coxeterRelatorsD n) ≃* SignedPerm.typeDSubgroup n`.
* `Papers.arxiv_2010_13274.permEmbedToTypeDHom`,
  `Papers.arxiv_2010_13274.prefixReversalD_conj_zero`,
  `Papers.arxiv_2010_13274.prefixRevProd_coxeterGenD_succ`,
  `Papers.arxiv_2010_13274.lift_genDVal_eq_one`: canonical injective embedding
  `Equiv.Perm (Fin n) →* SignedPerm.typeDSubgroup n`, concrete conjugation and rewrite evaluations,
  and verification that every relator in `prefixReversalRelatorsD n` evaluates to `1` in
  `SignedPerm.typeDSubgroup n`.
* `Papers.arxiv_2010_13274.prefixReversalD_conj_four_three`,
  `Papers.arxiv_2010_13274.prefixReversalD_conj_rel_of_le_pred`,
  `Papers.arxiv_2010_13274.lift_prefixReversalRelatorsA_eq_one_of_relatorsD`,
  `Papers.arxiv_2010_13274.embedPresentedAtoD`,
  `Papers.arxiv_2010_13274.embedPermToPresentedD`: algebraic derivation of the $k = \ell - 1$
  conjugation case $r_\ell r_3 r_2 r_3 r_\ell = r_{\ell - 1} r_2 r_{\ell - 1}$ from involutivity,
  the length-$7$ step relation, and the $k \le \ell - 2$ conjugation relations, yielding canonical
  embeddings of `PresentedGroup (prefixReversalRelatorsA n)` and `Equiv.Perm (Fin n)` into
  `PresentedGroup (prefixReversalRelatorsD n)` for $3 < n$.
* `Papers.arxiv_2010_13274.coxeterToPrefixWordD`,
  `Papers.arxiv_2010_13274.prefixToCoxeterWordD`,
  `Papers.arxiv_2010_13274.coxeterRelatorsD_mem_normalClosure_prefixReversalRelatorsD`,
  `Papers.arxiv_2010_13274.prefixReversalRelatorsD_mem_normalClosure_coxeterRelatorsD`:
  mutually inverse word dictionaries between Coxeter and prefix-reversal generators and mutual
  derivability of the relator sets.
* `Papers.arxiv_2010_13274.prefixReversalPresentationD`,
  `Papers.arxiv_2010_13274.prefixReversalPresentedEquivTypeD`,
  `Papers.arxiv_2010_13274.isFiniteTietzeEquivD`,
  `Papers.arxiv_2010_13274.isFinitelyPresented_typeDSubgroup_of_prefixReversal`,
  `Papers.arxiv_2010_13274.prefixReversalPresentationD_witness_four`,
  `Papers.arxiv_2010_13274.prefixReversalPresentationD_witness_five`: finite
  presentation of `SignedPerm.typeDSubgroup n` on `genDVal` with relators
  `prefixReversalRelatorsD n`, group isomorphism
  `PresentedGroup (prefixReversalRelatorsD n) ≃* SignedPerm.typeDSubgroup n`, finite Tietze
  equivalence with `coxeterRelatorsD n` for $3 < n$, and concrete witnesses at $n = 4$ and $n = 5$.

## Source correspondence

*  (–) — `coxeterPresentationD`,
  `coxeterPresentedEquivTypeD`, `isFinitelyPresented_typeDSubgroup_of_coxeter`.
* ,  (–, ,
  ) — `lift_genDVal_eq_one`, `prefixReversalD_conj_rel_of_le_pred`,
  `lift_prefixReversalRelatorsA_eq_one_of_relatorsD`, `embedPresentedAtoD`,
  `embedPermToPresentedD`, `coxeterToPrefixWordD`, `prefixToCoxeterWordD`,
  `coxeterRelatorsD_mem_normalClosure_prefixReversalRelatorsD`,
  `prefixReversalRelatorsD_mem_normalClosure_coxeterRelatorsD`, `prefixReversalPresentationD`,
  `prefixReversalPresentedEquivTypeD`, `isFiniteTietzeEquivD`,
  `isFinitelyPresented_typeDSubgroup_of_prefixReversal`,
  `prefixReversalPresentationD_witness_four`, `prefixReversalPresentationD_witness_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_13274

/-! ### Section 1: Standard Coxeter Presentation of $D_n$ -/

/-- The ambient signed permutation underlying `signedPairReversalD` coincides with the fork
reflection `SignedPerm.forkGen`. -/
theorem coe_signedPairReversalD_eq_forkGen {n : ℕ} (hn : 2 ≤ n) :
    (signedPairReversalD hn : SignedPerm n) = SignedPerm.forkGen hn :=
  coe_signedPairReversalD hn

/-- `signedPairReversalD` is its own inverse in `SignedPerm.typeDSubgroup n`. -/
@[simp, grind =]
theorem signedPairReversalD_inv {n : ℕ} (hn : 2 ≤ n) :
    (signedPairReversalD hn)⁻¹ = signedPairReversalD hn :=
  inv_eq_iff_mul_eq_one.mpr (signedPairReversalD_mul_self hn)

/-- Every embedded unsigned prefix reversal `prefixReversalD i` is its own inverse in
`SignedPerm.typeDSubgroup n`. -/
@[simp, grind =]
theorem prefixReversalD_inv {n : ℕ} (i : Fin (n - 1)) :
    (prefixReversalD i)⁻¹ = prefixReversalD i :=
  inv_eq_iff_mul_eq_one.mpr (prefixReversalD_mul_self i)

/-- The Coxeter generator family `coxeterGenD hn` agrees elementwise with the reversed simple
reflection family `SignedPerm.typeDSimpleRev hn`. -/
theorem coxeterGenD_eq_typeDSimpleRev {n : ℕ} (hn : 2 ≤ n) :
    coxeterGenD hn = SignedPerm.typeDSimpleRev hn := by
  funext i
  ext : 1
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi0, coxeterGenD_zero, coe_signedPairReversalD_eq_forkGen,
      SignedPerm.coe_typeDSimpleRev_zero]
  · let k : Fin (n - 1) := ⟨i.val - 1, by omega⟩
    have hik : i = ⟨k.val + 1, by have := k.isLt; omega⟩ := Fin.ext (by dsimp only [k]; omega)
    rw [hik, coe_coxeterGenD_succ, SignedPerm.coe_typeDSimpleRev_succ]

/-- Every type-$D$ Coxeter generator squares to `1` in `SignedPerm.typeDSubgroup n`. -/
@[simp, grind =]
theorem coxeterGenD_mul_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    coxeterGenD hn i * coxeterGenD hn i = 1 := by
  rw [coxeterGenD_eq_typeDSimpleRev]
  exact SignedPerm.typeDSimpleRev_mul_self hn i

/-- Every type-$D$ Coxeter generator is its own inverse in `SignedPerm.typeDSubgroup n`. -/
@[simp, grind =]
theorem coxeterGenD_inv {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (coxeterGenD hn i)⁻¹ = coxeterGenD hn i :=
  inv_eq_iff_mul_eq_one.mpr (coxeterGenD_mul_self hn i)

private lemma inv_conj_pow_mem_normalClosureD {α : Type*} {R : Set (FreeGroup α)} {a b : α}
    (ha : (FreeGroup.of a) ^ 2 ∈ Subgroup.normalClosure R)
    (hb : (FreeGroup.of b) ^ 2 ∈ Subgroup.normalClosure R)
    {m : ℕ} (hab : (FreeGroup.of a * FreeGroup.of b) ^ m ∈ Subgroup.normalClosure R) :
    (FreeGroup.of b * FreeGroup.of a) ^ m ∈ Subgroup.normalClosure R := by
  rw [← PresentedGroup.mk_eq_one_iff] at ha hb hab ⊢
  have ha_inv : (PresentedGroup.mk R (FreeGroup.of a))⁻¹ =
      PresentedGroup.mk R (FreeGroup.of a) :=
    inv_eq_of_mul_eq_one_right (by simpa [sq] using ha)
  have hb_inv : (PresentedGroup.mk R (FreeGroup.of b))⁻¹ =
      PresentedGroup.mk R (FreeGroup.of b) :=
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hb)
  rw [map_pow, map_mul, ← hb_inv, ← ha_inv, ← mul_inv_rev, inv_pow, ← map_mul, ← map_pow, hab,
    inv_one]

private lemma coxeterMatrixD_reindex_apply {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    ((TauCeti.DynkinType.D n).coxeterMatrix).reindex (SignedPerm.typeDRevEquiv n) a b =
      if a = b then 1
      else if (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) then 3
      else if (1 ≤ a.val ∧ a.val + 1 = b.val) ∨ (1 ≤ b.val ∧ b.val + 1 = a.val) then 3
      else 2 := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases hab : a = b
  · subst hab; simp
  rw [ite_eq_right hab, CoxeterMatrix.reindex_apply]
  have hrev_ne : (SignedPerm.typeDRevEquiv n).symm a ≠ (SignedPerm.typeDRevEquiv n).symm b :=
    fun h ↦ hab ((SignedPerm.typeDRevEquiv n).symm.injective h)
  rw [TauCeti.DynkinType.coxeterMatrix_D_apply n hrev_ne]
  change (if CartanMatrix.D n a.rev b.rev = 0 then 2 else 3) = _
  simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> grind

private lemma normalClosure_coxeterRelatorsD_eq_reindex {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.normalClosure (coxeterRelatorsD n) =
      Subgroup.normalClosure
        (((TauCeti.DynkinType.D n).coxeterMatrix).reindex
          (SignedPerm.typeDRevEquiv n)).relationsSet := by
  let M : CoxeterMatrix (Fin n) :=
    ((TauCeti.DynkinType.D n).coxeterMatrix).reindex (SignedPerm.typeDRevEquiv n)
  have hsq : ∀ a : Fin n,
      (FreeGroup.of a) ^ 2 ∈ Subgroup.normalClosure (coxeterRelatorsD n) := fun a ↦ by
    rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
    · refine Subgroup.subset_normalClosure ?_
      rw [coxeterRelatorsD_def]
      refine Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨by omega, ?_⟩
      have ha' : (⟨0, by omega⟩ : Fin n) = a := Fin.ext ha0.symm
      rw [ha']
    · refine Subgroup.subset_normalClosure ?_
      rw [coxeterRelatorsD_def]
      exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl
        ⟨a.val, ⟨hapos, by have := a.isLt; omega⟩, rfl⟩
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
  · intro w hw
    rw [coxeterRelatorsD_def] at hw
    rcases hw with (((((⟨i, hi, rfl⟩ | ⟨h1, rfl⟩) | ⟨h3, rfl⟩) | ⟨i, hi, rfl⟩) |
        ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩)
    · let a : Fin n := ⟨i, by simp [Set.mem_Icc] at hi; omega⟩
      have hmem : (FreeGroup.of a * FreeGroup.of a) ^ M a a ∈ M.relationsSet := ⟨(a, a), rfl⟩
      simpa [sq, M, a] using Subgroup.subset_normalClosure hmem
    · let a : Fin n := ⟨0, h1⟩
      have hmem : (FreeGroup.of a * FreeGroup.of a) ^ M a a ∈ M.relationsSet := ⟨(a, a), rfl⟩
      simpa [sq, M, a] using Subgroup.subset_normalClosure hmem
    · have hm : M ⟨0, by omega⟩ ⟨2, by omega⟩ = 3 := by
        dsimp only [M]; rw [coxeterMatrixD_reindex_apply hn]; simp
      have hmem : (FreeGroup.of (⟨0, by omega⟩ : Fin n) * FreeGroup.of ⟨2, by omega⟩) ^
          M ⟨0, by omega⟩ ⟨2, by omega⟩ ∈ M.relationsSet :=
        ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), rfl⟩
      rw [hm] at hmem; exact Subgroup.subset_normalClosure hmem
    · simp only [Set.mem_Icc] at hi
      have hm : M ⟨i, by omega⟩ ⟨i + 1, by omega⟩ = 3 := by
        dsimp only [M]; rw [coxeterMatrixD_reindex_apply hn]
        simp only [Fin.ext_iff]; split_ifs <;> grind
      have hmem : (FreeGroup.of (⟨i, by omega⟩ : Fin n) * FreeGroup.of ⟨i + 1, by omega⟩) ^
          M ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ∈ M.relationsSet :=
        ⟨(⟨i, by omega⟩, ⟨i + 1, by omega⟩), rfl⟩
      rw [hm] at hmem; exact Subgroup.subset_normalClosure hmem
    · simp only [Set.mem_Icc] at hi
      have hm : M ⟨0, by omega⟩ ⟨i, by omega⟩ = 2 := by
        dsimp only [M]; rw [coxeterMatrixD_reindex_apply hn]
        simp only [Fin.ext_iff]; split_ifs <;> grind
      have hmem : (FreeGroup.of (⟨0, by omega⟩ : Fin n) * FreeGroup.of ⟨i, by omega⟩) ^
          M ⟨0, by omega⟩ ⟨i, by omega⟩ ∈ M.relationsSet :=
        ⟨(⟨0, by omega⟩, ⟨i, by omega⟩), rfl⟩
      rw [hm] at hmem; exact Subgroup.subset_normalClosure hmem
    · simp only [Set.mem_Icc] at hi hj
      have hm : M ⟨i, by omega⟩ ⟨j, by omega⟩ = 2 := by
        dsimp only [M]; rw [coxeterMatrixD_reindex_apply hn]
        simp only [Fin.ext_iff]; split_ifs <;> grind
      have hmem : (FreeGroup.of (⟨i, by omega⟩ : Fin n) * FreeGroup.of ⟨j, by omega⟩) ^
          M ⟨i, by omega⟩ ⟨j, by omega⟩ ∈ M.relationsSet :=
        ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), rfl⟩
      rw [hm] at hmem; exact Subgroup.subset_normalClosure hmem
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    change (FreeGroup.of a * FreeGroup.of b) ^ M a b ∈ _
    have ha := a.isLt
    have hb := b.isLt
    dsimp only [M]
    rw [coxeterMatrixD_reindex_apply hn]
    by_cases hab : a = b
    · subst hab; simpa [sq] using hsq a
    rw [ite_eq_right hab]
    have hv : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    by_cases h02 : (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2)
    · rw [ite_eq_left h02]
      rcases h02 with ⟨ha0, hb2⟩ | ⟨hb0, ha2⟩
      · refine Subgroup.subset_normalClosure ?_
        rw [coxeterRelatorsD_def]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨hn, by
          have ha' : (⟨0, by omega⟩ : Fin n) = a := Fin.ext ha0.symm
          have hb' : (⟨2, by omega⟩ : Fin n) = b := Fin.ext hb2.symm
          rw [ha', hb']⟩
      · refine inv_conj_pow_mem_normalClosureD (hsq b) (hsq a) (Subgroup.subset_normalClosure ?_)
        rw [coxeterRelatorsD_def]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨hn, by
          have hb' : (⟨0, by omega⟩ : Fin n) = b := Fin.ext hb0.symm
          have ha' : (⟨2, by omega⟩ : Fin n) = a := Fin.ext ha2.symm
          rw [hb', ha']⟩
    · rw [ite_eq_right h02]
      by_cases hadj : (1 ≤ a.val ∧ a.val + 1 = b.val) ∨ (1 ≤ b.val ∧ b.val + 1 = a.val)
      · rw [ite_eq_left hadj]
        rcases hadj with ⟨ha1, hab1⟩ | ⟨hb1, hba1⟩
        · refine Subgroup.subset_normalClosure ?_
          rw [coxeterRelatorsD_def]
          exact Or.inl <| Or.inl <| Or.inr ⟨a.val, ⟨ha1, by omega⟩, by
            have hb' : (⟨a.val + 1, by omega⟩ : Fin n) = b := Fin.ext hab1
            simp [hb']⟩
        · refine inv_conj_pow_mem_normalClosureD (hsq b) (hsq a) (Subgroup.subset_normalClosure ?_)
          rw [coxeterRelatorsD_def]
          exact Or.inl <| Or.inl <| Or.inr ⟨b.val, ⟨hb1, by omega⟩, by
            have ha' : (⟨b.val + 1, by omega⟩ : Fin n) = a := Fin.ext hba1
            simp [ha']⟩
      · rw [ite_eq_right hadj]
        rcases lt_or_gt_of_ne hv with hlt | hgt
        · rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
          · have hb_ne2 : b.val ≠ 2 := fun hb2 ↦ h02 (Or.inl ⟨ha0, hb2⟩)
            have hbi : (b.val = 1 ∧ 2 ≤ n) ∨ b.val ∈ Set.Icc 3 (n - 1) := by
              rcases (by omega : b.val = 1 ∨ 3 ≤ b.val) with hb1 | hb3
              · exact Or.inl ⟨hb1, by omega⟩
              · exact Or.inr ⟨hb3, by omega⟩
            refine Subgroup.subset_normalClosure ?_
            rw [coxeterRelatorsD_def]
            exact Or.inl <| Or.inr ⟨b.val, hbi, by
              have ha' : (⟨0, by omega⟩ : Fin n) = a := Fin.ext ha0.symm
              rw [ha']⟩
          · refine Subgroup.subset_normalClosure ?_
            rw [coxeterRelatorsD_def]
            exact Or.inr ⟨a.val, ⟨hapos, by omega⟩, b.val, ⟨by omega, by omega⟩, by simp⟩
        · refine inv_conj_pow_mem_normalClosureD (hsq b) (hsq a) (Subgroup.subset_normalClosure ?_)
          rw [coxeterRelatorsD_def]
          rcases Nat.eq_zero_or_pos b.val with hb0 | hbpos
          · have ha_ne2 : a.val ≠ 2 := fun ha2 ↦ h02 (Or.inr ⟨hb0, ha2⟩)
            have hai : (a.val = 1 ∧ 2 ≤ n) ∨ a.val ∈ Set.Icc 3 (n - 1) := by
              rcases (by omega : a.val = 1 ∨ 3 ≤ a.val) with ha1 | ha3
              · exact Or.inl ⟨ha1, by omega⟩
              · exact Or.inr ⟨ha3, by omega⟩
            exact Or.inl <| Or.inr ⟨a.val, hai, by
              have hb' : (⟨0, by omega⟩ : Fin n) = b := Fin.ext hb0.symm
              rw [hb']⟩
          · exact Or.inr ⟨b.val, ⟨hbpos, by omega⟩, a.val, ⟨by omega, by omega⟩, by simp⟩

/-- Standard Coxeter presentation of `SignedPerm.typeDSubgroup n` for $3 \le n$ with generators
`coxeterGenD` ($s_0', s_1, \dots, s_{n-1}$) and relators `coxeterRelatorsD n` (`(Cd1)`–`(Cd6)`). -/
noncomputable def coxeterPresentationD {n : ℕ} (hn : 3 ≤ n) :
    Group.Presentation (SignedPerm.typeDSubgroup n) (Fin n) :=
  let hn2 : 2 ≤ n := by omega
  let M := ((TauCeti.DynkinType.D n).coxeterMatrix).reindex (SignedPerm.typeDRevEquiv n)
  let e : PresentedGroup M.relationsSet ≃* SignedPerm.typeDSubgroup n :=
    (SignedPerm.typeDCoxeterSystemRev hn2).mulEquiv.symm
  have hsimple : (SignedPerm.typeDCoxeterSystemRev hn2).simple = coxeterGenD hn2 :=
    funext fun i ↦
      (SignedPerm.typeDCoxeterSystemRev_simple hn2 i).trans
        (congrFun (coxeterGenD_eq_typeDSimpleRev hn2) i).symm
  let gen : Group.Generators (SignedPerm.typeDSubgroup n) (Fin n) :=
    { val := coxeterGenD hn2
      closure_eq_top :=
        hsimple ▸ (SignedPerm.typeDCoxeterSystemRev hn2).subgroupClosure_range_simple }
  { toGenerators := gen
    rel := coxeterRelatorsD n
    lift_ker_eq_normalClosure := by
      have hlift : gen.lift =
          (e : PresentedGroup M.relationsSet →* SignedPerm.typeDSubgroup n).comp
            (PresentedGroup.mk M.relationsSet) :=
        FreeGroup.ext_hom _ _ fun i ↦ by
          rw [Group.Generators.lift, FreeGroup.lift_apply_of, MonoidHom.comp_apply]
          exact (congrFun hsimple i).symm
      rw [hlift, MonoidHom.ker_mulEquiv_comp, normalClosure_coxeterRelatorsD_eq_reindex hn]
      ext w
      exact PresentedGroup.mk_eq_one_iff }

@[simp, grind =]
theorem coxeterPresentationD_val {n : ℕ} (hn : 3 ≤ n) :
    (coxeterPresentationD hn).val = coxeterGenD (by omega) := (rfl)

@[simp, grind =]
theorem coxeterPresentationD_rel {n : ℕ} (hn : 3 ≤ n) :
    (coxeterPresentationD hn).rel = coxeterRelatorsD n := (rfl)

/-- Canonical group isomorphism `PresentedGroup (coxeterRelatorsD n) ≃* SignedPerm.typeDSubgroup n`
for $3 \le n$, sending `PresentedGroup.of i` to `coxeterGenD _ i`. -/
noncomputable def coxeterPresentedEquivTypeD {n : ℕ} (hn : 3 ≤ n) :
    PresentedGroup (coxeterRelatorsD n) ≃* SignedPerm.typeDSubgroup n :=
  (coxeterPresentationD hn).presentedGroupEquiv

@[simp, grind =]
theorem coxeterPresentedEquivTypeD_of {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    coxeterPresentedEquivTypeD hn (PresentedGroup.of i) = coxeterGenD (by omega) i :=
  (coxeterPresentationD hn).presentedGroupEquiv_of i

@[simp, grind =]
theorem coxeterPresentedEquivTypeD_mk {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin n)) :
    coxeterPresentedEquivTypeD hn (PresentedGroup.mk (coxeterRelatorsD n) w) =
      FreeGroup.lift (coxeterGenD (by omega)) w := by
  change (coxeterPresentationD hn).presentedGroupEquiv
    (PresentedGroup.mk (coxeterPresentationD hn).rel w) = _
  rw [Group.Presentation.presentedGroupEquiv_mk]
  have h := FreeGroup.ext_hom (coxeterPresentationD hn).lift
    (FreeGroup.lift (coxeterGenD (by omega)))
    fun i ↦ by rw [Group.Presentation.lift_of, coxeterPresentationD_val, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun h w

/-- `SignedPerm.typeDSubgroup n` is finitely presented via its standard Coxeter presentation for
$3 \le n$. -/
theorem isFinitelyPresented_typeDSubgroup_of_coxeter {n : ℕ} (hn : 3 ≤ n) :
    Group.IsFinitelyPresented (SignedPerm.typeDSubgroup n) :=
  (coxeterPresentationD hn).isFinitelyPresented (coxeterRelatorsD_finite n)

/-! ### Section 2: Concrete Evaluation of `GenD n` in `SignedPerm.typeDSubgroup n` -/

/-- Canonical injective group homomorphism embedding `Equiv.Perm (Fin n)` into the even-signed
subgroup `SignedPerm.typeDSubgroup n` as unsigned permutations. -/
def permEmbedToTypeDHom (n : ℕ) : Equiv.Perm (Fin n) →* SignedPerm.typeDSubgroup n where
  toFun σ := ⟨SignedPerm.permEmbedHom n σ, SignedPerm.permEmbedHom_mem_typeDSubgroup σ⟩
  map_one' := Subtype.ext (map_one (SignedPerm.permEmbedHom n))
  map_mul' σ τ := Subtype.ext (map_mul (SignedPerm.permEmbedHom n) σ τ)

/-- Unfolding lemma for `permEmbedToTypeDHom`. -/
theorem permEmbedToTypeDHom_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permEmbedToTypeDHom n σ =
      ⟨SignedPerm.permEmbedHom n σ, SignedPerm.permEmbedHom_mem_typeDSubgroup σ⟩ := (rfl)

@[simp, grind =]
theorem coe_permEmbedToTypeDHom_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permEmbedToTypeDHom n σ : SignedPerm n) = SignedPerm.permEmbedHom n σ := (rfl)

/-- The unsigned subgroup embedding `permEmbedToTypeDHom n` is injective. -/
theorem permEmbedToTypeDHom_injective (n : ℕ) : Function.Injective (permEmbedToTypeDHom n) :=
  fun _ _ h ↦ SignedPerm.permEmbedHom_injective n (congrArg Subtype.val h)

@[simp, grind =]
theorem permEmbedToTypeDHom_prefixReversalA {n : ℕ} (i : Fin (n - 1)) :
    permEmbedToTypeDHom n (prefixReversalA i) = prefixReversalD i := by
  ext : 1
  rw [coe_permEmbedToTypeDHom_apply, coe_prefixReversalD]

@[simp, grind =]
theorem permEmbedToTypeDHom_adjTransposition {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    permEmbedToTypeDHom n (adjTransposition i) =
      coxeterGenD hn ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  ext : 1
  rw [coe_permEmbedToTypeDHom_apply, coe_coxeterGenD_succ]
  refine SignedPerm.ext (Equiv.Perm.ext fun x ↦ Fin.ext ?_) (funext fun _ ↦ rfl)
  rw [SignedPerm.permEmbedHom_perm, adjTransposition_def,
    TauCeti.BraidGroup.val_transposition_apply, SignedPerm.val_swapGen_perm]

/-- In `SignedPerm.typeDSubgroup n`, conjugating `prefixReversalD 0` ($r_2$) by `prefixReversalD i`
($r_{i+2}$) yields the embedded adjacent transposition `coxeterGenD hn ⟨i + 1, _⟩` ($s_{i+1}$). -/
theorem prefixReversalD_conj_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    prefixReversalD i * prefixReversalD ⟨0, by have := i.isLt; omega⟩ * prefixReversalD i =
      coxeterGenD hn ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  have h := congrArg (permEmbedToTypeDHom n) (prefixReversalA_conj_zero i)
  simpa only [map_mul, permEmbedToTypeDHom_prefixReversalA,
    permEmbedToTypeDHom_adjTransposition hn] using h

/-- At index `0`, `prefixReversalD 0` ($r_2$) equals `coxeterGenD hn ⟨1, _⟩` ($s_1$). -/
theorem prefixReversalD_zero_eq_coxeterGenD_one {n : ℕ} (hn : 2 ≤ n) :
    prefixReversalD ⟨0, by omega⟩ = coxeterGenD hn ⟨1, by omega⟩ := by
  have h := prefixReversalD_conj_zero hn ⟨0, by omega⟩
  rwa [prefixReversalD_mul_self, one_mul] at h

/-- In `SignedPerm.typeDSubgroup n`, the rewrite product `prefixRevProd` on the adjacent swaps
`j ↦ coxeterGenD hn ⟨j + 1, _⟩` evaluates to `prefixReversalD i`. -/
theorem prefixRevProd_coxeterGenD_succ {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    prefixRevProd
        (fun j : Fin (n - 1) ↦ coxeterGenD hn ⟨j.val + 1, by have := j.isLt; omega⟩)
        (i.val + 1) (by have := i.isLt; omega) =
      prefixReversalD i := by
  have h := congrArg (permEmbedToTypeDHom n) (prefixRevProd_adjTransposition i)
  rw [map_prefixRevProd, permEmbedToTypeDHom_prefixReversalA] at h
  have hcomp : permEmbedToTypeDHom n ∘ adjTransposition (n := n) =
      fun j : Fin (n - 1) ↦ coxeterGenD hn ⟨j.val + 1, by have := j.isLt; omega⟩ :=
    funext fun j ↦ permEmbedToTypeDHom_adjTransposition hn j
  rwa [hcomp] at h

/-- In `SignedPerm.typeDSubgroup n`, `signedPairReversalD` ($\overline{r}_2 = s_0'$) commutes with
`prefixReversalD 0` ($r_2 = s_1$). -/
theorem signedPairReversalD_comm_prefixReversalD_zero {n : ℕ} (hn : 2 ≤ n) :
    signedPairReversalD hn * prefixReversalD ⟨0, by omega⟩ =
      prefixReversalD ⟨0, by omega⟩ * signedPairReversalD hn := by
  rw [prefixReversalD_zero_eq_coxeterGenD_one hn]
  ext : 1
  have h1 : (coxeterGenD hn ⟨1, by omega⟩ : SignedPerm n) =
      SignedPerm.swapGen ⟨0, by omega⟩ := coe_coxeterGenD_succ hn ⟨0, by omega⟩
  simp only [Subgroup.coe_mul, coe_signedPairReversalD_eq_forkGen, h1]
  exact SignedPerm.forkGen_mul_swapGen_comm hn (by simp)

/-- Every relator in `prefixReversalRelatorsD n` evaluates to `1` in `SignedPerm.typeDSubgroup n`
under `genDVal`. -/
theorem lift_genDVal_eq_one {n : ℕ} (hn : 2 ≤ n) {w : FreeGroup (GenD n)}
    (hw : w ∈ prefixReversalRelatorsD n) :
    FreeGroup.lift (genDVal hn) w = 1 := by
  have hUnsigned : ∀ {u : FreeGroup (Fin (n - 1))}, u ∈ prefixReversalRelatorsA n →
      FreeGroup.lift (genDVal hn) (FreeGroup.map GenD.r u) = 1 := by
    intro u hu
    have hhom : (FreeGroup.lift (genDVal hn)).comp (FreeGroup.map GenD.r) =
        (permEmbedToTypeDHom n).comp (FreeGroup.lift prefixReversalA) :=
      FreeGroup.ext_hom _ _ fun i ↦ by simp
    change ((FreeGroup.lift (genDVal hn)).comp (FreeGroup.map GenD.r)) u = 1
    rw [hhom, MonoidHom.comp_apply, lift_prefixReversalA_eq_one n hu, map_one]
  rw [prefixReversalRelatorsD_def] at hw
  rcases hw with (((((((((rfl | ⟨k, hk, rfl⟩) | ⟨_, rfl⟩) | ⟨h3, rfl⟩) | ⟨k, hk, rfl⟩) |
      ⟨h3, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨ℓ, hℓ, k, hk, rfl⟩)
  · simp [sq]
  · simp [sq]
  · simp only [r2BarWordD_def, rWordD_def, sq, map_mul, FreeGroup.lift_apply_of, genDVal_r2Bar,
      genDVal_r]
    calc signedPairReversalD hn * prefixReversalD ⟨0, by omega⟩ *
          (signedPairReversalD hn * prefixReversalD ⟨0, by omega⟩)
      _ = signedPairReversalD hn *
            (prefixReversalD ⟨0, by omega⟩ * signedPairReversalD hn) *
            prefixReversalD ⟨0, by omega⟩ := by simp only [mul_assoc]
      _ = (signedPairReversalD hn * signedPairReversalD hn) *
            (prefixReversalD ⟨0, by omega⟩ * prefixReversalD ⟨0, by omega⟩) := by
          rw [← signedPairReversalD_comm_prefixReversalD_zero hn]; simp only [mul_assoc]
      _ = 1 := by simp
  · refine (?_ : _ = FreeGroup.lift (genDVal hn)
      (FreeGroup.map GenD.r ((rWordA 2 (by omega) * rWordA 3 (by omega)) ^ 3))).trans
      (hUnsigned (by
        rw [prefixReversalRelatorsA_def]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨h3, rfl⟩))
    simp [rWordD_def, rWordA_def]
  · refine (?_ : _ = FreeGroup.lift (genDVal hn)
      (FreeGroup.map GenD.r
        ((rWordA 2 (by simp only [Set.mem_Icc] at *; omega) *
          rWordA k (by simp only [Set.mem_Icc] at *; omega)) ^ 4))).trans
      (hUnsigned (by
        rw [prefixReversalRelatorsA_def]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨k, hk, rfl⟩))
    simp [rWordD_def, rWordA_def]
  · simp only [r2BarWordD_def, rWordD_def, map_pow, map_mul, FreeGroup.lift_apply_of,
      genDVal_r2Bar, genDVal_r]
    have hconj : signedPairReversalD hn * prefixReversalD ⟨1, by omega⟩ *
        prefixReversalD ⟨0, by omega⟩ * prefixReversalD ⟨1, by omega⟩ =
        signedPairReversalD hn * coxeterGenD hn ⟨2, by omega⟩ := by
      rw [mul_assoc (signedPairReversalD hn), mul_assoc (signedPairReversalD hn),
        prefixReversalD_conj_zero hn ⟨1, by omega⟩]
    rw [hconj]
    ext : 1
    have h2 : (coxeterGenD hn ⟨2, by omega⟩ : SignedPerm n) =
        SignedPerm.swapGen ⟨1, by omega⟩ := coe_coxeterGenD_succ hn ⟨1, by omega⟩
    simp only [Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_one,
      coe_signedPairReversalD_eq_forkGen, h2]
    have hbraid := SignedPerm.forkGen_swapGen_one_braid h3
    dsimp only at hbraid
    calc (SignedPerm.forkGen hn * SignedPerm.swapGen ⟨1, by omega⟩) ^ 3
      _ = (SignedPerm.forkGen hn * SignedPerm.swapGen ⟨1, by omega⟩ * SignedPerm.forkGen hn) *
            (SignedPerm.swapGen ⟨1, by omega⟩ * SignedPerm.forkGen hn *
              SignedPerm.swapGen ⟨1, by omega⟩) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (SignedPerm.forkGen hn * SignedPerm.swapGen ⟨1, by omega⟩ * SignedPerm.forkGen hn) *
            (SignedPerm.forkGen hn * SignedPerm.swapGen ⟨1, by omega⟩ *
              SignedPerm.forkGen hn) := by rw [hbraid]
      _ = SignedPerm.forkGen hn * SignedPerm.swapGen ⟨1, by omega⟩ *
            (SignedPerm.forkGen hn * SignedPerm.forkGen hn) *
            SignedPerm.swapGen ⟨1, by omega⟩ * SignedPerm.forkGen hn := by simp only [mul_assoc]
      _ = SignedPerm.forkGen hn *
            (SignedPerm.swapGen ⟨1, by omega⟩ * SignedPerm.swapGen ⟨1, by omega⟩) *
            SignedPerm.forkGen hn := by
          rw [SignedPerm.forkGen_mul_self, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [SignedPerm.swapGen_mul_self, mul_one, SignedPerm.forkGen_mul_self]
  · simp only [Set.mem_Icc] at hk
    simp only [r2BarWordD_def, rWordD_def, sq, map_mul, FreeGroup.lift_apply_of,
      genDVal_r2Bar, genDVal_r]
    have hconj : signedPairReversalD hn * prefixReversalD ⟨k - 2, by omega⟩ *
        prefixReversalD ⟨0, by omega⟩ * prefixReversalD ⟨k - 2, by omega⟩ =
        signedPairReversalD hn * coxeterGenD hn ⟨k - 2 + 1, by omega⟩ := by
      rw [mul_assoc (signedPairReversalD hn), mul_assoc (signedPairReversalD hn),
        prefixReversalD_conj_zero hn ⟨k - 2, by omega⟩]
    rw [hconj]
    ext : 1
    have hj : (coxeterGenD hn ⟨k - 2 + 1, by omega⟩ : SignedPerm n) =
        SignedPerm.swapGen ⟨k - 2, by omega⟩ := coe_coxeterGenD_succ hn ⟨k - 2, by omega⟩
    have hcomm : SignedPerm.forkGen hn * SignedPerm.swapGen ⟨k - 2, by omega⟩ =
        SignedPerm.swapGen ⟨k - 2, by omega⟩ * SignedPerm.forkGen hn :=
      SignedPerm.forkGen_mul_swapGen_comm hn (by dsimp only; omega)
    simp only [Subgroup.coe_mul, Subgroup.coe_one, coe_signedPairReversalD_eq_forkGen, hj]
    calc SignedPerm.forkGen hn * SignedPerm.swapGen ⟨k - 2, by omega⟩ *
          (SignedPerm.forkGen hn * SignedPerm.swapGen ⟨k - 2, by omega⟩)
      _ = SignedPerm.forkGen hn *
            (SignedPerm.swapGen ⟨k - 2, by omega⟩ * SignedPerm.forkGen hn) *
            SignedPerm.swapGen ⟨k - 2, by omega⟩ := by simp only [mul_assoc]
      _ = (SignedPerm.forkGen hn * SignedPerm.forkGen hn) *
            (SignedPerm.swapGen ⟨k - 2, by omega⟩ * SignedPerm.swapGen ⟨k - 2, by omega⟩) := by
          rw [← hcomm]; simp only [mul_assoc]
      _ = 1 := by simp
  · refine (?_ : _ = FreeGroup.lift (genDVal hn)
      (FreeGroup.map GenD.r
        (rWordA k (by simp only [Set.mem_Icc] at *; omega) *
          rWordA (k - 1) (by simp only [Set.mem_Icc] at *; omega) *
          rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
          rWordA 2 (by simp only [Set.mem_Icc] at *; omega) *
          rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
          rWordA k (by simp only [Set.mem_Icc] at *; omega) *
          rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega)))).trans
      (hUnsigned (by
        rw [prefixReversalRelatorsA_def]
        exact Or.inl <| Or.inr ⟨k, hk, rfl⟩))
    simp [rWordD_def, rWordA_def]
  · refine (?_ : _ = FreeGroup.lift (genDVal hn)
      (FreeGroup.map GenD.r
        ((rWordA k (by simp only [Set.mem_Icc] at *; omega) *
          rWordA (k - 1) (by simp only [Set.mem_Icc] at *; omega)) ^ 2 *
          rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
          rWordA 3 (by simp only [Set.mem_Icc] at *; omega) *
          rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
          rWordA (k - 1) (by simp only [Set.mem_Icc] at *; omega) *
          rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega)))).trans
      (hUnsigned (by
        rw [prefixReversalRelatorsA_def]
        exact Or.inr ⟨k, hk, rfl⟩))
    simp [rWordD_def, rWordA_def]
  · have hk' : k ∈ Set.Icc 3 (ℓ - 1) := by
      simp only [Set.mem_Icc] at hℓ hk ⊢; omega
    refine (?_ : _ = FreeGroup.lift (genDVal hn)
      (FreeGroup.map GenD.r
        (rWordA ℓ (by simp only [Set.mem_Icc] at *; omega) *
          rWordA (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
          rWordA 2 (by simp only [Set.mem_Icc] at *; omega) *
          rWordA (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
          rWordA ℓ (by simp only [Set.mem_Icc] at *; omega) *
          rWordA k (by simp only [Set.mem_Icc] at *; omega) *
          rWordA 2 (by simp only [Set.mem_Icc] at *; omega) *
          rWordA k (by simp only [Set.mem_Icc] at *; omega)))).trans
      (hUnsigned (by
        rw [prefixReversalRelatorsA_def]
        exact Or.inl <| Or.inl <| Or.inr ⟨ℓ, hℓ, k, hk', rfl⟩))
    simp [rWordD_def, rWordA_def]

/-! ### Section 3: Algebraic Derivation of the $k = \ell - 1$ Conjugation Case -/

private lemma r2BarWordD_sq_mem (n : ℕ) :
    (r2BarWordD (n := n)) ^ 2 ∈ prefixReversalRelatorsD n := by
  rw [prefixReversalRelatorsD_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
    Or.inl <| Or.inl <| Or.inl rfl

private lemma rWordD_sq_mem {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n) :
    (rWordD (n := n) k hk) ^ 2 ∈ prefixReversalRelatorsD n := by
  rw [prefixReversalRelatorsD_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
    Or.inl <| Or.inl <| Or.inr ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma r2Bar_rWordD_two_mem {n : ℕ} (h2 : 2 ≤ n) :
    (r2BarWordD (n := n) * rWordD 2 (by omega)) ^ 2 ∈ prefixReversalRelatorsD n := by
  rw [prefixReversalRelatorsD_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
    Or.inl <| Or.inr ⟨h2, rfl⟩

private lemma rWordD_two_three_mem {n : ℕ} (h3 : 3 ≤ n) :
    (rWordD (n := n) 2 (by omega) * rWordD 3 (by omega)) ^ 3 ∈ prefixReversalRelatorsD n := by
  rw [prefixReversalRelatorsD_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
    Or.inr ⟨h3, rfl⟩

private lemma rWordD_two_k_mem {n : ℕ} (k : ℕ) (hk : 4 ≤ k ∧ k ≤ n) :
    (rWordD (n := n) 2 (by omega) * rWordD k (by omega)) ^ 4 ∈ prefixReversalRelatorsD n := by
  rw [prefixReversalRelatorsD_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
    Or.inr ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma r2Bar_rWordD_three_mem {n : ℕ} (h3 : 3 ≤ n) :
    (r2BarWordD (n := n) * rWordD 3 (by omega) * rWordD 2 (by omega) *
      rWordD 3 (by omega)) ^ 3 ∈ prefixReversalRelatorsD n := by
  rw [prefixReversalRelatorsD_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨h3, rfl⟩

private lemma r2Bar_rWordD_k_mem {n : ℕ} (k : ℕ) (hk : 4 ≤ k ∧ k ≤ n) :
    (r2BarWordD (n := n) * rWordD k (by omega) * rWordD 2 (by omega) *
      rWordD k (by omega)) ^ 2 ∈ prefixReversalRelatorsD n := by
  rw [prefixReversalRelatorsD_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma rWordD_eight_mem {n : ℕ} (k : ℕ) (hk : 3 ≤ k ∧ k ≤ n - 1) :
    rWordD (n := n) k (by omega) * rWordD (k - 1) (by omega) *
      rWordD (k + 1) (by omega) * rWordD 2 (by omega) *
      rWordD (k + 1) (by omega) * rWordD k (by omega) *
      rWordD (k + 1) (by omega) ∈ prefixReversalRelatorsD n := by
  rw [prefixReversalRelatorsD_def]
  exact Or.inl <| Or.inl <| Or.inr ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma rWordD_nine_mem {n : ℕ} (k : ℕ) (hk : 3 ≤ k ∧ k ≤ n - 1) :
    (rWordD (n := n) k (by omega) * rWordD (k - 1) (by omega)) ^ 2 *
      rWordD (k + 1) (by omega) * rWordD 3 (by omega) *
      rWordD (k + 1) (by omega) * rWordD (k - 1) (by omega) *
      rWordD (k + 1) (by omega) ∈ prefixReversalRelatorsD n := by
  rw [prefixReversalRelatorsD_def]
  exact Or.inl <| Or.inr ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma rWordD_ten_mem {n : ℕ} (ℓ : ℕ) (hℓ : 4 ≤ ℓ ∧ ℓ ≤ n) (k : ℕ)
    (hk : 3 ≤ k ∧ k ≤ ℓ - 2) :
    rWordD (n := n) ℓ (by omega) * rWordD (ℓ - k + 2) (by omega) *
      rWordD 2 (by omega) * rWordD (ℓ - k + 2) (by omega) *
      rWordD ℓ (by omega) * rWordD k (by omega) *
      rWordD 2 (by omega) * rWordD k (by omega) ∈ prefixReversalRelatorsD n := by
  rw [prefixReversalRelatorsD_def]
  exact Or.inr ⟨ℓ, Set.mem_Icc.mpr hℓ, k, Set.mem_Icc.mpr hk, rfl⟩

/-- In any group, if $r_2, r_3, r_4$ are involutions satisfying the length-$7$ step relation
$r_3 r_2 r_4 r_2 r_4 r_3 r_4 = 1$, then $r_4$ centralizes $r_3 r_2 r_3$, i.e.,
$r_4 r_3 r_2 r_3 r_4 r_3 r_2 r_3 = 1$. -/
theorem prefixReversalD_conj_four_three {G : Type*} [Group G] {r2 r3 r4 : G}
    (hr2 : r2 * r2 = 1) (hr3 : r3 * r3 = 1) (hr4 : r4 * r4 = 1)
    (hstep : r3 * r2 * r4 * r2 * r4 * r3 * r4 = 1) :
    r4 * r3 * r2 * r3 * r4 * r3 * r2 * r3 = 1 := by
  have hi2 : r2⁻¹ = r2 := inv_eq_of_mul_eq_one_right hr2
  have hi3 : r3⁻¹ = r3 := inv_eq_of_mul_eq_one_right hr3
  have hi4 : r4⁻¹ = r4 := inv_eq_of_mul_eq_one_right hr4
  have hA : r3 * r2 * r4 * r2 * r4 * r3 = r4 := by
    calc r3 * r2 * r4 * r2 * r4 * r3
      _ = r3 * r2 * r4 * r2 * r4 * r3 * (r4 * r4) := by rw [hr4, mul_one]
      _ = (r3 * r2 * r4 * r2 * r4 * r3 * r4) * r4 := by simp only [mul_assoc]
      _ = r4 := by rw [hstep, one_mul]
  have hB' : r2 * r4 * r2 * r4 = r3 * r4 * r3 := by
    calc r2 * r4 * r2 * r4
      _ = (r3 * r3) * r2 * r4 * r2 * r4 * (r3 * r3) := by rw [hr3, one_mul, mul_one]
      _ = r3 * (r3 * r2 * r4 * r2 * r4 * r3) * r3 := by simp only [mul_assoc]
      _ = r3 * r4 * r3 := by rw [hA]
  have hB : r3 * r4 * r3 = r4 * r2 * r4 * r2 := by
    have hinv := congrArg Inv.inv hB'.symm
    simpa only [mul_inv_rev, hi2, hi3, hi4, mul_assoc] using hinv
  calc r4 * r3 * r2 * r3 * r4 * r3 * r2 * r3
    _ = r4 * r3 * r2 * (r3 * r4 * r3) * r2 * r3 := by simp only [mul_assoc]
    _ = r4 * r3 * r2 * (r4 * r2 * r4 * r2) * r2 * r3 := by rw [hB]
    _ = r4 * r3 * r2 * r4 * r2 * r4 * (r2 * r2) * r3 := by simp only [mul_assoc]
    _ = r4 * (r3 * r2 * r4 * r2 * r4 * r3) := by rw [hr2, mul_one]; simp only [mul_assoc]
    _ = r4 * r4 := by rw [hA]
    _ = 1 := hr4

/-- Full conjugation relation for $k \in [3, \ell - 1]$ (extending the $k \in [3, \ell - 2]$ range
of `(Rd10)` to include $k = \ell - 1$), derived from involutivity `(Rd2)`, the length-$7$ step
relation `(Rd8)` at $k = 3$, and `(Rd10)` at $k = 3$ for $\ell \ge 5$. -/
theorem prefixReversalD_conj_rel_of_le_pred {G : Type*} [Group G] {n : ℕ} (hn : 3 < n)
    (r : Fin (n - 1) → G)
    (hr_sq : ∀ i : Fin (n - 1), r i * r i = 1)
    (hr_step3 :
      r ⟨1, by omega⟩ * r ⟨0, by omega⟩ * r ⟨2, by omega⟩ * r ⟨0, by omega⟩ *
        r ⟨2, by omega⟩ * r ⟨1, by omega⟩ * r ⟨2, by omega⟩ = 1)
    (hr_conj : ∀ (ℓ : ℕ) (hℓ : 4 ≤ ℓ ∧ ℓ ≤ n) (k : ℕ) (hk : 3 ≤ k ∧ k ≤ ℓ - 2),
      r ⟨ℓ - 2, by omega⟩ * r ⟨ℓ - k, by omega⟩ * r ⟨0, by omega⟩ *
        r ⟨ℓ - k, by omega⟩ * r ⟨ℓ - 2, by omega⟩ * r ⟨k - 2, by omega⟩ *
        r ⟨0, by omega⟩ * r ⟨k - 2, by omega⟩ = 1)
    (ℓ : ℕ) (hℓ : 4 ≤ ℓ ∧ ℓ ≤ n) (k : ℕ) (hk : 3 ≤ k ∧ k ≤ ℓ - 1) :
    r ⟨ℓ - 2, by omega⟩ * r ⟨ℓ - k, by omega⟩ * r ⟨0, by omega⟩ *
      r ⟨ℓ - k, by omega⟩ * r ⟨ℓ - 2, by omega⟩ * r ⟨k - 2, by omega⟩ *
      r ⟨0, by omega⟩ * r ⟨k - 2, by omega⟩ = 1 := by
  rcases (by omega : k ≤ ℓ - 2 ∨ k = ℓ - 1) with hk_le | rfl
  · exact hr_conj ℓ hℓ k ⟨hk.1, hk_le⟩
  · rcases (by omega : ℓ = 4 ∨ 5 ≤ ℓ) with rfl | hℓ5
    · exact prefixReversalD_conj_four_three
        (hr_sq ⟨0, by omega⟩) (hr_sq ⟨1, by omega⟩) (hr_sq ⟨2, by omega⟩) hr_step3
    · have hinv : ∀ i : Fin (n - 1), (r i)⁻¹ = r i :=
        fun i ↦ inv_eq_of_mul_eq_one_right (hr_sq i)
      have h3 := hr_conj ℓ hℓ 3 ⟨le_rfl, by omega⟩
      have hidx1 : (⟨ℓ - (ℓ - 1), by omega⟩ : Fin (n - 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hidx2 : (⟨ℓ - 1 - 2, by omega⟩ : Fin (n - 1)) = ⟨ℓ - 3, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hidx3 : (⟨3 - 2, by omega⟩ : Fin (n - 1)) = ⟨1, by omega⟩ := rfl
      rw [hidx1, hidx2]
      rw [hidx3] at h3
      have hinv3 := congrArg Inv.inv h3
      simp only [inv_one, mul_inv_rev, hinv, mul_assoc] at hinv3
      calc r ⟨ℓ - 2, by omega⟩ * r ⟨1, by omega⟩ * r ⟨0, by omega⟩ *
            r ⟨1, by omega⟩ * r ⟨ℓ - 2, by omega⟩ * r ⟨ℓ - 3, by omega⟩ *
            r ⟨0, by omega⟩ * r ⟨ℓ - 3, by omega⟩
        _ = r ⟨ℓ - 2, by omega⟩ * r ⟨1, by omega⟩ * r ⟨0, by omega⟩ *
              r ⟨1, by omega⟩ * r ⟨ℓ - 2, by omega⟩ * r ⟨ℓ - 3, by omega⟩ *
              r ⟨0, by omega⟩ * r ⟨ℓ - 3, by omega⟩ *
              (r ⟨ℓ - 2, by omega⟩ * r ⟨ℓ - 2, by omega⟩) := by
            rw [hr_sq, mul_one]
        _ = r ⟨ℓ - 2, by omega⟩ *
              (r ⟨1, by omega⟩ * (r ⟨0, by omega⟩ * (r ⟨1, by omega⟩ *
                (r ⟨ℓ - 2, by omega⟩ * (r ⟨ℓ - 3, by omega⟩ * (r ⟨0, by omega⟩ *
                  (r ⟨ℓ - 3, by omega⟩ * r ⟨ℓ - 2, by omega⟩))))))) *
              r ⟨ℓ - 2, by omega⟩ := by simp only [mul_assoc]
        _ = r ⟨ℓ - 2, by omega⟩ * 1 * r ⟨ℓ - 2, by omega⟩ := by rw [hinv3]
        _ = 1 := by rw [mul_one, hr_sq]

/-- Any group assignment `f : GenD n → G` killing `prefixReversalRelatorsD n` restricts on the
unsigned prefix-reversal generators `i ↦ f (.r i)` to kill `prefixReversalRelatorsA n` for
$3 < n$. -/
theorem lift_prefixReversalRelatorsA_eq_one_of_relatorsD {G : Type*} [Group G] {n : ℕ}
    (hn : 3 < n) {f : GenD n → G}
    (hf : ∀ w ∈ prefixReversalRelatorsD n, FreeGroup.lift f w = 1) :
    ∀ u ∈ prefixReversalRelatorsA n, FreeGroup.lift (fun i ↦ f (.r i)) u = 1 := by
  let r : Fin (n - 1) → G := fun i ↦ f (.r i)
  have hr_sq : ∀ i : Fin (n - 1), r i * r i = 1 := fun i ↦ by
    have h := hf _ (rWordD_sq_mem (i.val + 2) ⟨by omega, by have := i.isLt; omega⟩)
    simpa [rWordD_def, sq, r] using h
  have hr_step3 :
      r ⟨1, by omega⟩ * r ⟨0, by omega⟩ * r ⟨2, by omega⟩ * r ⟨0, by omega⟩ *
        r ⟨2, by omega⟩ * r ⟨1, by omega⟩ * r ⟨2, by omega⟩ = 1 := by
    have h := hf _ (rWordD_eight_mem 3 ⟨le_rfl, by omega⟩)
    simpa [rWordD_def, r, mul_assoc] using h
  have hr_conj : ∀ (ℓ : ℕ) (hℓ : 4 ≤ ℓ ∧ ℓ ≤ n) (k : ℕ) (hk : 3 ≤ k ∧ k ≤ ℓ - 2),
      r ⟨ℓ - 2, by omega⟩ * r ⟨ℓ - k, by omega⟩ * r ⟨0, by omega⟩ *
        r ⟨ℓ - k, by omega⟩ * r ⟨ℓ - 2, by omega⟩ * r ⟨k - 2, by omega⟩ *
        r ⟨0, by omega⟩ * r ⟨k - 2, by omega⟩ = 1 := by
    intro ℓ hℓ k hk
    have h := hf _ (rWordD_ten_mem ℓ hℓ k hk)
    simp only [rWordD_def, map_mul, FreeGroup.lift_apply_of] at h
    have hidx : (⟨ℓ - k + 2 - 2, by omega⟩ : Fin (n - 1)) = ⟨ℓ - k, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simpa only [hidx, r, mul_assoc] using h
  intro u hu
  rw [prefixReversalRelatorsA_def] at hu
  rcases hu with (((((⟨k, hk, rfl⟩ | ⟨h3, rfl⟩) | ⟨k, hk, rfl⟩) |
      ⟨ℓ, hℓ, k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
  · have h := hf _ (rWordD_sq_mem k (Set.mem_Icc.mp hk))
    simpa [rWordA_def, rWordD_def] using h
  · have h := hf _ (rWordD_two_three_mem h3)
    simpa [rWordA_def, rWordD_def] using h
  · have h := hf _ (rWordD_two_k_mem k (Set.mem_Icc.mp hk))
    simpa [rWordA_def, rWordD_def] using h
  · have hℓ' := Set.mem_Icc.mp hℓ
    have hk' := Set.mem_Icc.mp hk
    have hfull := prefixReversalD_conj_rel_of_le_pred hn r hr_sq hr_step3 hr_conj ℓ hℓ' k hk'
    simp only [rWordA_def, map_mul, FreeGroup.lift_apply_of]
    have hidx : (⟨ℓ - k + 2 - 2, by omega⟩ : Fin (n - 1)) = ⟨ℓ - k, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simpa only [hidx, r, mul_assoc] using hfull
  · have h := hf _ (rWordD_eight_mem k (Set.mem_Icc.mp hk))
    simpa [rWordA_def, rWordD_def] using h
  · have h := hf _ (rWordD_nine_mem k (Set.mem_Icc.mp hk))
    simpa [rWordA_def, rWordD_def] using h

private lemma lift_of_prefixReversalRelatorsD_eq_one {n : ℕ} {w : FreeGroup (GenD n)}
    (hw : w ∈ prefixReversalRelatorsD n) :
    FreeGroup.lift (PresentedGroup.of : GenD n → PresentedGroup (prefixReversalRelatorsD n))
      w = 1 := by
  have hlift :
      FreeGroup.lift (PresentedGroup.of : GenD n → PresentedGroup (prefixReversalRelatorsD n)) =
        PresentedGroup.mk (prefixReversalRelatorsD n) :=
    FreeGroup.ext_hom _ _ fun _ ↦ rfl
  rw [hlift]
  exact PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hw)

/-- Canonical group homomorphism from `PresentedGroup (prefixReversalRelatorsA n)` into
`PresentedGroup (prefixReversalRelatorsD n)` for $3 < n$, mapping `PresentedGroup.of i` to
`PresentedGroup.of (.r i)`. -/
noncomputable def embedPresentedAtoD {n : ℕ} (hn : 3 < n) :
    PresentedGroup (prefixReversalRelatorsA n) →* PresentedGroup (prefixReversalRelatorsD n) :=
  PresentedGroup.toGroup <|
    lift_prefixReversalRelatorsA_eq_one_of_relatorsD hn
      fun _ hw ↦ lift_of_prefixReversalRelatorsD_eq_one hw

@[simp, grind =]
theorem embedPresentedAtoD_of {n : ℕ} (hn : 3 < n) (i : Fin (n - 1)) :
    embedPresentedAtoD hn (PresentedGroup.of i) = PresentedGroup.of (.r i) :=
  PresentedGroup.toGroup.of _

/-- Canonical group homomorphism `Equiv.Perm (Fin n) →* PresentedGroup (prefixReversalRelatorsD n)`
for $3 < n$, induced by composing `(prefixReversalPresentedEquivPerm hn).symm` with
`embedPresentedAtoD hn`. -/
noncomputable def embedPermToPresentedD {n : ℕ} (hn : 3 < n) :
    Equiv.Perm (Fin n) →* PresentedGroup (prefixReversalRelatorsD n) :=
  (embedPresentedAtoD hn).comp (prefixReversalPresentedEquivPerm hn).symm.toMonoidHom

/-- Unfolding lemma for `embedPermToPresentedD`. -/
theorem embedPermToPresentedD_def {n : ℕ} (hn : 3 < n) :
    embedPermToPresentedD hn =
      (embedPresentedAtoD hn).comp (prefixReversalPresentedEquivPerm hn).symm.toMonoidHom := (rfl)

@[simp, grind =]
theorem embedPermToPresentedD_prefixReversalA {n : ℕ} (hn : 3 < n) (i : Fin (n - 1)) :
    embedPermToPresentedD hn (prefixReversalA i) = PresentedGroup.of (.r i) := by
  have hsymm : (prefixReversalPresentedEquivPerm hn).symm (prefixReversalA i) =
      PresentedGroup.of i := by
    apply (prefixReversalPresentedEquivPerm hn).injective
    simp
  simp [embedPermToPresentedD, hsymm]

@[simp, grind =]
theorem embedPermToPresentedD_adjTransposition {n : ℕ} (hn : 3 < n) (i : Fin (n - 1)) :
    embedPermToPresentedD hn (adjTransposition i) =
      PresentedGroup.of (.r i) * PresentedGroup.of (.r ⟨0, by omega⟩) *
        PresentedGroup.of (.r i) := by
  rw [← prefixReversalA_conj_zero i, map_mul, map_mul,
    embedPermToPresentedD_prefixReversalA, embedPermToPresentedD_prefixReversalA]

/-! ### Section 4: Word Dictionaries and Mutual Relator Derivability -/

/-- Free-group substitution from type-$D$ Coxeter generators `Fin n` to prefix-reversal generators
`GenD n` (`2 ≤ n`), mapping `0` ($s_0'$) to $\overline{r}_2$ and `i > 0` ($s_i$) to
$r_{i+1} r_2 r_{i+1}$. -/
def coxeterToPrefixWordD {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : FreeGroup (GenD n) :=
  if _ : i.val = 0 then
    FreeGroup.of .r2Bar
  else
    FreeGroup.of (.r ⟨i.val - 1, by omega⟩) * FreeGroup.of (.r ⟨0, by omega⟩) *
      FreeGroup.of (.r ⟨i.val - 1, by omega⟩)

/-- Unfolding lemma for `coxeterToPrefixWordD`. -/
theorem coxeterToPrefixWordD_def {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    coxeterToPrefixWordD hn i =
      if _ : i.val = 0 then
        FreeGroup.of .r2Bar
      else
        FreeGroup.of (.r ⟨i.val - 1, by omega⟩) * FreeGroup.of (.r ⟨0, by omega⟩) *
          FreeGroup.of (.r ⟨i.val - 1, by omega⟩) := (rfl)

@[simp, grind =]
theorem coxeterToPrefixWordD_zero {n : ℕ} (hn : 2 ≤ n) (h0 : 0 < n) :
    coxeterToPrefixWordD hn ⟨0, h0⟩ = FreeGroup.of .r2Bar := by
  simp [coxeterToPrefixWordD]

@[simp, grind =]
theorem coxeterToPrefixWordD_succ {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) (hk : k.val + 1 < n) :
    coxeterToPrefixWordD hn ⟨k.val + 1, hk⟩ =
      FreeGroup.of (.r k) * FreeGroup.of (.r ⟨0, by omega⟩) * FreeGroup.of (.r k) := by
  simp [coxeterToPrefixWordD]

/-- Free-group substitution from type-$D$ prefix-reversal generators `GenD n` to Coxeter generators
`Fin n` (`1 ≤ n`), mapping $\overline{r}_2$ to `0` ($s_0'$) and $r_{i+2}$ to the rewrite product
$s_1 (s_2 s_1) \cdots (s_{i+1} \cdots s_1)$. -/
def prefixToCoxeterWordD {n : ℕ} (hn : 1 ≤ n) : GenD n → FreeGroup (Fin n)
  | .r2Bar => FreeGroup.of ⟨0, hn⟩
  | .r i =>
    prefixRevProd (fun j : Fin (n - 1) ↦ FreeGroup.of ⟨j.val + 1, by have := j.isLt; omega⟩)
      (i.val + 1) (by have := i.isLt; omega)

@[simp, grind =]
theorem prefixToCoxeterWordD_r2Bar {n : ℕ} (hn : 1 ≤ n) :
    prefixToCoxeterWordD hn .r2Bar = FreeGroup.of ⟨0, hn⟩ := (rfl)

@[simp, grind =]
theorem prefixToCoxeterWordD_r {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    prefixToCoxeterWordD hn (.r i) =
      prefixRevProd (fun j : Fin (n - 1) ↦ FreeGroup.of ⟨j.val + 1, by have := j.isLt; omega⟩)
        (i.val + 1) (by have := i.isLt; omega) := (rfl)

private lemma lift_adjTransposition_eq_one {n : ℕ} {w : FreeGroup (Fin (n - 1))}
    (hw : w ∈ coxeterRelatorsA n) :
    FreeGroup.lift (adjTransposition (n := n)) w = 1 := by
  have hlift : FreeGroup.lift (adjTransposition (n := n)) = (coxeterPresentationA n).lift :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      rw [Group.Presentation.lift_of, coxeterPresentationA_val, FreeGroup.lift_apply_of]
  rw [hlift, ← MonoidHom.mem_ker, (coxeterPresentationA n).ker_lift, coxeterPresentationA_rel]
  exact Subgroup.subset_normalClosure hw

private lemma lift_coxeterGenD_prefixToCoxeterWordD {n : ℕ} (hn : 2 ≤ n) :
    (FreeGroup.lift (coxeterGenD hn)).comp (FreeGroup.lift (prefixToCoxeterWordD (by omega))) =
      FreeGroup.lift (genDVal hn) :=
  FreeGroup.ext_hom _ _ fun g ↦ by
    cases g with
    | r2Bar =>
      simp
    | r i =>
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, prefixToCoxeterWordD_r,
        map_prefixRevProd, genDVal_r]
      have hcomp :
          FreeGroup.lift (coxeterGenD hn) ∘
              (fun j : Fin (n - 1) ↦ FreeGroup.of ⟨j.val + 1, by have := j.isLt; omega⟩) =
            fun j : Fin (n - 1) ↦ coxeterGenD hn ⟨j.val + 1, by have := j.isLt; omega⟩ :=
        funext fun _ ↦ FreeGroup.lift_apply_of
      rw [hcomp, prefixRevProd_coxeterGenD_succ hn i]

/-- Every Coxeter relator in `coxeterRelatorsD n` maps under `coxeterToPrefixWordD` into the normal
closure of `prefixReversalRelatorsD n` when $3 < n$. -/
theorem coxeterRelatorsD_mem_normalClosure_prefixReversalRelatorsD {n : ℕ} (hn : 3 < n) :
    ∀ w ∈ coxeterRelatorsD n,
      FreeGroup.lift (coxeterToPrefixWordD (by omega)) w ∈
        Subgroup.normalClosure (prefixReversalRelatorsD n) := by
  let Q := PresentedGroup (prefixReversalRelatorsD n)
  let s : Fin n → Q := fun a ↦
    PresentedGroup.mk (prefixReversalRelatorsD n) (coxeterToPrefixWordD (by omega) a)
  have hmk_lift : ∀ w : FreeGroup (Fin n),
      PresentedGroup.mk (prefixReversalRelatorsD n)
        (FreeGroup.lift (coxeterToPrefixWordD (by omega)) w) = FreeGroup.lift s w := fun w ↦
    DFunLike.congr_fun
      (FreeGroup.ext_hom
        ((PresentedGroup.mk (prefixReversalRelatorsD n)).comp
          (FreeGroup.lift (coxeterToPrefixWordD (by omega))))
        (FreeGroup.lift s) fun _ ↦ by simp [s]) w
  have hs_zero : ∀ h0 : 0 < n, s ⟨0, h0⟩ = PresentedGroup.of .r2Bar := fun h0 ↦ by
    simp [s, PresentedGroup.of]
  have hs_pos : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n),
      s ⟨m, hmn⟩ = embedPermToPresentedD hn (adjTransposition ⟨m - 1, by omega⟩) := by
    intro m hm1 hmn
    dsimp only [s]
    rw [coxeterToPrefixWordD_def, dite_eq_right (by dsimp only; omega), map_mul, map_mul,
      embedPermToPresentedD_adjTransposition]
    rfl
  have hr_rel : ∀ u ∈ prefixReversalRelatorsD n,
      PresentedGroup.mk (prefixReversalRelatorsD n) u = 1 :=
    fun _ hu ↦ PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hu)
  intro w hw
  rw [← PresentedGroup.mk_eq_one_iff, hmk_lift]
  rw [coxeterRelatorsD_def] at hw
  rcases hw with (((((⟨i, hi, rfl⟩ | ⟨h1, rfl⟩) | ⟨h3, rfl⟩) | ⟨i, hi, rfl⟩) |
      ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩)
  · have hi' := Set.mem_Icc.mp hi
    simp only [map_pow, FreeGroup.lift_apply_of]
    rw [hs_pos i hi'.1 (by omega), ← map_pow, sq, adjTransposition_mul_self, map_one]
  · simp only [map_pow, FreeGroup.lift_apply_of, hs_zero h1]
    simpa [r2BarWordD_def, PresentedGroup.of] using hr_rel _ (r2BarWordD_sq_mem n)
  · simp only [map_pow, map_mul, FreeGroup.lift_apply_of, hs_zero (by omega)]
    have hs2 : s ⟨2, by omega⟩ =
        PresentedGroup.of (.r ⟨1, by omega⟩) * PresentedGroup.of (.r ⟨0, by omega⟩) *
          PresentedGroup.of (.r ⟨1, by omega⟩) := by
      dsimp only [s]
      rw [coxeterToPrefixWordD_def, dite_eq_right (by dsimp only; omega), map_mul, map_mul]
      rfl
    rw [hs2]
    simpa [r2BarWordD_def, rWordD_def, PresentedGroup.of, mul_assoc] using
      hr_rel _ (r2Bar_rWordD_three_mem h3)
  · have hi' := Set.mem_Icc.mp hi
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    rw [hs_pos i hi'.1 (by omega), hs_pos (i + 1) (by omega) (by omega), ← map_mul, ← map_pow]
    have hperm :
        (adjTransposition (n := n) ⟨i - 1, by omega⟩ *
          adjTransposition ⟨i + 1 - 1, by omega⟩) ^ 3 = 1 := by
      have h := lift_adjTransposition_eq_one
        (w := (FreeGroup.of (⟨i - 1, by omega⟩ : Fin (n - 1)) *
          FreeGroup.of ⟨i, by omega⟩) ^ 3)
        (by rw [coxeterRelatorsA_def]; exact Or.inl <| Or.inr ⟨i, hi, rfl⟩)
      simpa only [map_pow, map_mul, FreeGroup.lift_apply_of, Nat.add_sub_cancel] using h
    rw [hperm, map_one]
  · simp only [map_pow, map_mul, FreeGroup.lift_apply_of, hs_zero (by omega)]
    rcases hi with ⟨rfl, _⟩ | hi3
    · have hs1 : s ⟨1, by omega⟩ = PresentedGroup.of (.r ⟨0, by omega⟩) := by
        have hr0_sq : (PresentedGroup.of (.r ⟨0, by omega⟩) : Q) *
            PresentedGroup.of (.r ⟨0, by omega⟩) = 1 := by
          simpa [rWordD_def, sq, PresentedGroup.of] using
            hr_rel _ (rWordD_sq_mem 2 ⟨le_rfl, by omega⟩)
        dsimp only [s]
        rw [show (⟨1, by omega⟩ : Fin n) = ⟨(⟨0, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩
          from rfl, coxeterToPrefixWordD_succ, map_mul, map_mul]
        change (PresentedGroup.of (GenD.r ⟨0, by omega⟩) : Q) *
          PresentedGroup.of (GenD.r ⟨0, by omega⟩) *
          PresentedGroup.of (GenD.r ⟨0, by omega⟩) = _
        rw [hr0_sq, one_mul]
      rw [hs1]
      simpa [r2BarWordD_def, rWordD_def, PresentedGroup.of] using
        hr_rel _ (r2Bar_rWordD_two_mem (by omega))
    · have hi3' := Set.mem_Icc.mp hi3
      have hsi : s ⟨i, by omega⟩ =
          PresentedGroup.of (.r ⟨i - 1, by omega⟩) * PresentedGroup.of (.r ⟨0, by omega⟩) *
            PresentedGroup.of (.r ⟨i - 1, by omega⟩) := by
        dsimp only [s]
        rw [coxeterToPrefixWordD_def, dite_eq_right (by dsimp only; omega), map_mul, map_mul]
        rfl
      rw [hsi]
      have hmem := hr_rel _ (r2Bar_rWordD_k_mem (i + 1) ⟨by omega, by omega⟩)
      have hidx : (⟨i + 1 - 2, by omega⟩ : Fin (n - 1)) = ⟨i - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      simpa [r2BarWordD_def, rWordD_def, hidx, PresentedGroup.of, mul_assoc] using hmem
  · have hi' := Set.mem_Icc.mp hi
    have hj' := Set.mem_Icc.mp hj
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    rw [hs_pos i hi'.1 (by omega), hs_pos j (by omega) (by omega), ← map_mul, ← map_pow]
    have hperm :
        (adjTransposition (n := n) ⟨i - 1, by omega⟩ *
          adjTransposition ⟨j - 1, by omega⟩) ^ 2 = 1 := by
      have h := lift_adjTransposition_eq_one
        (w := (FreeGroup.of (⟨i - 1, by omega⟩ : Fin (n - 1)) *
          FreeGroup.of ⟨j - 1, by omega⟩) ^ 2)
        (by
          rw [coxeterRelatorsA_def]
          exact Or.inr ⟨i, Set.mem_Icc.mpr ⟨hi'.1, by omega⟩, j, hj, rfl⟩)
      simpa only [map_pow, map_mul, FreeGroup.lift_apply_of] using h
    rw [hperm, map_one]

/-- Every prefix-reversal relator in `prefixReversalRelatorsD n` maps under `prefixToCoxeterWordD`
into the normal closure of `coxeterRelatorsD n` when $3 \le n$. -/
theorem prefixReversalRelatorsD_mem_normalClosure_coxeterRelatorsD {n : ℕ} (hn : 3 ≤ n) :
    ∀ w ∈ prefixReversalRelatorsD n,
      FreeGroup.lift (prefixToCoxeterWordD (by omega)) w ∈
        Subgroup.normalClosure (coxeterRelatorsD n) := by
  have hP_lift : (coxeterPresentationD hn).lift = FreeGroup.lift (coxeterGenD (by omega)) :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      rw [Group.Presentation.lift_of, coxeterPresentationD_val, FreeGroup.lift_apply_of]
  intro w hw
  rw [← coxeterPresentationD_rel hn, ← (coxeterPresentationD hn).ker_lift, MonoidHom.mem_ker,
    hP_lift]
  exact (DFunLike.congr_fun (lift_coxeterGenD_prefixToCoxeterWordD (by omega)) w).trans
    (lift_genDVal_eq_one (by omega) hw)

/-! ### Section 5: Prefix-Reversal Presentation and Finite Tietze Equivalence for $D_n$ -/

/-- Finite presentation of the even-signed Coxeter group `SignedPerm.typeDSubgroup n` on `genDVal`
($\overline{r}_2, r_2, \dots, r_n$) with relators `prefixReversalRelatorsD n` (`(Rd1)`–`(Rd10)`)
for $3 < n$, constructed via `Group.Presentation.ofGeneratorWords` from
`coxeterPresentationD`. -/
noncomputable def prefixReversalPresentationD {n : ℕ} (hn : 3 < n) :
    Group.Presentation (SignedPerm.typeDSubgroup n) (GenD n) :=
  let hn3 : 3 ≤ n := by omega
  let hn2 : 2 ≤ n := by omega
  let hn1 : 1 ≤ n := by omega
  have hP_lift : (coxeterPresentationD hn3).lift = FreeGroup.lift (coxeterGenD hn2) :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      rw [Group.Presentation.lift_of, coxeterPresentationD_val, FreeGroup.lift_apply_of]
  have hext_v :
      (FreeGroup.lift (coxeterGenD hn2)).comp (FreeGroup.lift (prefixToCoxeterWordD hn1)) =
        FreeGroup.lift (genDVal hn2) :=
    lift_coxeterGenD_prefixToCoxeterWordD hn2
  let P₀ := (coxeterPresentationD hn3).ofGeneratorWords
    (coxeterToPrefixWordD hn2) (prefixToCoxeterWordD hn1)
    (fun r hr ↦ by
      rw [coxeterPresentationD_rel] at hr
      exact PresentedGroup.mk_eq_one_iff.mpr
        (coxeterRelatorsD_mem_normalClosure_prefixReversalRelatorsD hn r hr))
    (fun s hs ↦ by
      rw [hP_lift]
      exact (DFunLike.congr_fun hext_v s).trans (lift_genDVal_eq_one hn2 hs))
    (fun a ↦ by
      rw [hP_lift, coxeterPresentationD_val]
      refine (DFunLike.congr_fun hext_v (coxeterToPrefixWordD hn2 a)).trans ?_
      by_cases ha0 : a.val = 0
      · have ha : a = ⟨0, hn1⟩ := Fin.ext ha0
        subst ha
        simp
      · rw [coxeterToPrefixWordD_def, dite_eq_right ha0, map_mul, map_mul]
        simp only [FreeGroup.lift_apply_of, genDVal_r]
        have hconj := prefixReversalD_conj_zero hn2 ⟨a.val - 1, by omega⟩
        have ha_eq : (⟨(⟨a.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) = a :=
          Fin.ext (by dsimp only; omega)
        rwa [ha_eq] at hconj)
    (fun b ↦ by
      cases b with
      | r2Bar =>
        simp [PresentedGroup.of]
      | r i =>
        let φ : FreeGroup (Fin n) →* PresentedGroup (prefixReversalRelatorsD n) :=
          (PresentedGroup.mk (prefixReversalRelatorsD n)).comp
            (FreeGroup.lift (coxeterToPrefixWordD hn2))
        change φ (prefixToCoxeterWordD hn1 (.r i)) = PresentedGroup.of (.r i)
        rw [prefixToCoxeterWordD_r, map_prefixRevProd]
        have hcomp :
            φ ∘ (fun j : Fin (n - 1) ↦ FreeGroup.of ⟨j.val + 1, by have := j.isLt; omega⟩) =
              embedPermToPresentedD hn ∘ adjTransposition (n := n) := by
          funext j
          simp [φ, PresentedGroup.of, embedPermToPresentedD_adjTransposition]
        rw [hcomp, ← map_prefixRevProd, prefixRevProd_adjTransposition,
          embedPermToPresentedD_prefixReversalA])
  have hval : P₀.val = genDVal hn2 := by
    funext g
    dsimp only [P₀]
    rw [Group.Presentation.ofGeneratorWords_val, hP_lift]
    have hg := DFunLike.congr_fun hext_v (FreeGroup.of g)
    simpa only [MonoidHom.comp_apply, FreeGroup.lift_apply_of] using hg
  let gen : Group.Generators (SignedPerm.typeDSubgroup n) (GenD n) :=
    { val := genDVal hn2
      closure_eq_top := hval ▸ P₀.closure_eq_top }
  { toGenerators := gen
    rel := prefixReversalRelatorsD n
    lift_ker_eq_normalClosure := by
      have hlift : gen.lift = P₀.lift :=
        FreeGroup.ext_hom _ _ fun g ↦ by
          rw [Group.Generators.lift, Group.Generators.lift, FreeGroup.lift_apply_of,
            FreeGroup.lift_apply_of]
          exact (congrFun hval g).symm
      rw [hlift, P₀.ker_lift, Group.Presentation.ofGeneratorWords_rel] }

@[simp, grind =]
theorem prefixReversalPresentationD_val {n : ℕ} (hn : 3 < n) :
    (prefixReversalPresentationD hn).val = genDVal (by omega) := (rfl)

@[simp, grind =]
theorem prefixReversalPresentationD_rel {n : ℕ} (hn : 3 < n) :
    (prefixReversalPresentationD hn).rel = prefixReversalRelatorsD n := (rfl)

/-- Canonical group isomorphism
`PresentedGroup (prefixReversalRelatorsD n) ≃* SignedPerm.typeDSubgroup n` for $3 < n$, sending
`PresentedGroup.of g` to `genDVal _ g`. -/
noncomputable def prefixReversalPresentedEquivTypeD {n : ℕ} (hn : 3 < n) :
    PresentedGroup (prefixReversalRelatorsD n) ≃* SignedPerm.typeDSubgroup n :=
  (prefixReversalPresentationD hn).presentedGroupEquiv

@[simp, grind =]
theorem prefixReversalPresentedEquivTypeD_of {n : ℕ} (hn : 3 < n) (g : GenD n) :
    prefixReversalPresentedEquivTypeD hn (PresentedGroup.of g) = genDVal (by omega) g :=
  (prefixReversalPresentationD hn).presentedGroupEquiv_of g

@[simp, grind =]
theorem prefixReversalPresentedEquivTypeD_mk {n : ℕ} (hn : 3 < n) (w : FreeGroup (GenD n)) :
    prefixReversalPresentedEquivTypeD hn (PresentedGroup.mk (prefixReversalRelatorsD n) w) =
      FreeGroup.lift (genDVal (by omega)) w := by
  change (prefixReversalPresentationD hn).presentedGroupEquiv
    (PresentedGroup.mk (prefixReversalPresentationD hn).rel w) = _
  rw [Group.Presentation.presentedGroupEquiv_mk]
  have h := FreeGroup.ext_hom (prefixReversalPresentationD hn).lift
    (FreeGroup.lift (genDVal (by omega)))
    fun g ↦ by
      rw [Group.Presentation.lift_of, prefixReversalPresentationD_val, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun h w

/-- Explicit finite Tietze equivalence between the standard Coxeter relators `coxeterRelatorsD n`
(`(Cd1)`–`(Cd6)`) and the prefix-reversal relators `prefixReversalRelatorsD n` (`(Rd1)`–`(Rd10)`)
for $3 < n$. -/
theorem isFiniteTietzeEquivD {n : ℕ} (hn : 3 < n) :
    PresentedGroup.IsFiniteTietzeEquiv
      (coxeterRelatorsD n) (prefixReversalRelatorsD n) :=
  PresentedGroup.isFiniteTietzeEquiv_of_mulEquiv
    (coxeterRelatorsD_finite n)
    (prefixReversalRelatorsD_finite n)
    ((coxeterPresentedEquivTypeD (by omega)).trans (prefixReversalPresentedEquivTypeD hn).symm)

/-- `SignedPerm.typeDSubgroup n` is certified as finitely presented via
`prefixReversalPresentationD` for $3 < n$. -/
theorem isFinitelyPresented_typeDSubgroup_of_prefixReversal {n : ℕ} (hn : 3 < n) :
    Group.IsFinitelyPresented (SignedPerm.typeDSubgroup n) :=
  (prefixReversalPresentationD hn).isFinitelyPresented (prefixReversalRelatorsD_finite n)

/-! ### Section 6: Intended-Domain Non-Vacuity Witnesses ($n = 4$ and $n = 5$) -/

/-- Non-vacuity witness at $n = 4$: `PresentedGroup (prefixReversalRelatorsD 4)` has cardinality
$2^3 \cdot 4! = 192$, the generators $\overline{r}_2$ and $r_3$ do not commute in $D_4$, and
`genDVal` generates all of `SignedPerm.typeDSubgroup 4`. -/
theorem prefixReversalPresentationD_witness_four :
    Nat.card (PresentedGroup (prefixReversalRelatorsD 4)) = 192 ∧
      signedPairReversalD (n := 4) (by omega) * prefixReversalD (n := 4) 1 ≠
        prefixReversalD (n := 4) 1 * signedPairReversalD (n := 4) (by omega) ∧
      Subgroup.closure (Set.range (genDVal (n := 4) (by omega))) = ⊤ := by
  refine ⟨?_, ?_, (prefixReversalPresentationD (by omega : 3 < 4)).closure_eq_top⟩
  · rw [Nat.card_congr (prefixReversalPresentedEquivTypeD (by omega : 3 < 4)).toEquiv,
      SignedPerm.natCard_typeDSubgroup (by omega : 1 ≤ 4)]
    decide
  · intro hcomm
    have h0 := congrArg (fun x : SignedPerm.typeDSubgroup 4 ↦ ((x : SignedPerm 4).perm 0).val)
      hcomm
    simp [SignedPerm.val_revRangePerm, Fin.le_def, val_prefixReversalA_apply] at h0

/-- Non-vacuity witness at $n = 5$: `PresentedGroup (prefixReversalRelatorsD 5)` has cardinality
$2^4 \cdot 5! = 1920$, and `genDVal` generates all of `SignedPerm.typeDSubgroup 5`. -/
theorem prefixReversalPresentationD_witness_five :
    Nat.card (PresentedGroup (prefixReversalRelatorsD 5)) = 1920 ∧
      Subgroup.closure (Set.range (genDVal (n := 5) (by omega))) = ⊤ := by
  refine ⟨?_, (prefixReversalPresentationD (by omega : 3 < 5)).closure_eq_top⟩
  rw [Nat.card_congr (prefixReversalPresentedEquivTypeD (by omega : 3 < 5)).toEquiv,
    SignedPerm.natCard_typeDSubgroup (by omega : 1 ≤ 5)]
  decide

end Papers.arxiv_2010_13274
