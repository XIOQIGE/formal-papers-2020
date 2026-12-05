module
/- Source paper attribution (adapted work):
   Adapted from: Melvyn B. Nathanson, "Multiplicative representations of integers and
   Ramsey's theorem", arXiv:2011.13513 (v2), https://arxiv.org/abs/2011.13513
   (in: Combinatorial and Additive Number Theory IV, Springer, 2021, pp. 409-423,
   DOI: 10.1007/978-3-030-67996-5). Copyright (c) 2020 Melvyn B. Nathanson, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.Ramsey.InfiniteRamsey
public import Papers.arxiv_2011_13513.Defs

/-!
# Multiplicative Systems and Doubly Iterated Ramsey Theory

This module formalizes Sections 5 and 6 of Melvyn B. Nathanson, *Multiplicative representations of
integers and Ramsey's theorem* (`arXiv:2011.13513v2`), characterizing all asymptotic
`(liminf, limsup)` pairs realized by multiplicative systems of order `h ≥ 2` and establishing the
threshold-`2` unboundedness dichotomy.

## Main declarations

All paper-specific declarations live in `namespace Papers.arxiv_2011_13513`:

* **Boolean distributivity and doubly iterated Ramsey**: `eq_biUnion_pi_biInter_of_forall_eq`
  (together with `Set.iUnion_pi_iInter_eq_univ`),
  `exists_antitone_infinite_kSubsets_subset_family_univ`
  (together with `Finset.kSubsets_antitone_subset_family`).
* **Set-system partition unboundedness**: `exists_finset_nat_le_setSysRepFunc`,
  `exists_finset_le_setSysRepFunc`.
* **Prime bounds, witness families, and limit-pair classification**: `mulSysRepFunc_prime_le`,
  `liminf_mulSysRepFunc_le`, `twoPowBoundedMulSystem`, `mulSysRepFunc_twoPowBoundedMulSystem`,
  `isMulSystem_twoPowBoundedMulSystem`, `liminf_twoPowBoundedMulSystem`,
  `limsup_twoPowBoundedMulSystem`, `one_natCast_mem_mulSysLimitPairs`, `twoPowUnboundedMulSystem`,
  `mulSysRepFunc_twoPowUnboundedMulSystem`, `isMulSystem_twoPowUnboundedMulSystem`,
  `liminf_twoPowUnboundedMulSystem`, `limsup_twoPowUnboundedMulSystem`,
  `one_top_mem_mulSysLimitPairs`, `primeSlotMulSystem`, `isMulSystem_primeSlotMulSystem`,
  `le_mulSysRepFunc_primeSlotMulSystem`, `mulSysRepFunc_primeSlotMulSystem_prime`,
  `liminf_primeSlotMulSystem`, `limsup_mulSysRepFunc_eq_top_of_two_le_liminf_of_two_le`,
  `limsup_primeSlotMulSystem`, `natCast_top_mem_mulSysLimitPairs`, `mem_mulSysLimitPairs_iff`,
  `mulSysLimitPairs_eq`, `limsup_mulSysRepFunc_eq_top_of_two_le_liminf`,
  `primeSlotMulSystem_three_two_spec`.

## Source correspondence

* `arXiv:2011.13513v2`, Section 5, Lemma 1: `Set.iUnion_pi_iInter_eq_univ` and
  `eq_biUnion_pi_biInter_of_forall_eq`.
* `arXiv:2011.13513v2`, Section 5, Theorem 6: `exists_antitone_infinite_kSubsets_subset_family_univ`
  and `Finset.kSubsets_antitone_subset_family`.
* `arXiv:2011.13513v2`, Section 5, Theorem 7: `exists_finset_le_setSysRepFunc` and
  `exists_finset_nat_le_setSysRepFunc`.
* `arXiv:2011.13513v2`, Section 6, Theorem 8: `mulSysLimitPairs_eq`, `mem_mulSysLimitPairs_iff`,
  `liminf_mulSysRepFunc_le`, `one_natCast_mem_mulSysLimitPairs`, `one_top_mem_mulSysLimitPairs`,
  `natCast_top_mem_mulSysLimitPairs`, and `limsup_mulSysRepFunc_eq_top_of_two_le_liminf_of_two_le`.
* `arXiv:2011.13513v2`, Section 6, Corollary 1: `limsup_mulSysRepFunc_eq_top_of_two_le_liminf`.
-/

public section

namespace Papers.arxiv_2011_13513

/-! ### Section 5: Boolean Distributivity and Doubly Iterated Ramsey's Theorem -/

/-- Boolean distributivity of indexed covers of an ambient set `Y : Set α`: if `I : Set β` is
nonempty and `Y = ⋃ j ∈ J i, C i j` for every `i ∈ I`, then `Y` equals the union over all choice
functions `f ∈ Set.pi I J` of `⋂ i ∈ I, C i (f i)`. -/
theorem eq_biUnion_pi_biInter_of_forall_eq {α β γ : Type*} {Y : Set α} {I : Set β}
    (hI : I.Nonempty) {J : β → Set γ} (C : β → γ → Set α)
    (hC : ∀ i ∈ I, Y = ⋃ j ∈ J i, C i j) :
    Y = ⋃ f ∈ Set.pi I J, ⋂ i ∈ I, C i (f i) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  ext y
  simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_iInter]
  constructor
  · intro hy
    have hex : ∀ i ∈ I, ∃ j ∈ J i, y ∈ C i j := fun i hi ↦ by
      have hy' : y ∈ ⋃ j ∈ J i, C i j := hC i hi ▸ hy
      simpa only [Set.mem_iUnion, exists_prop] using hy'
    obtain ⟨j₀, -, -⟩ := hex i₀ hi₀
    let f : β → γ := fun i ↦ if hi : i ∈ I then (hex i hi).choose else j₀
    refine ⟨f, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [f, hi, ↓reduceDIte]
      exact (hex i hi).choose_spec.1
    · simp only [f, hi, ↓reduceDIte]
      exact (hex i hi).choose_spec.2
  · rintro ⟨f, hfJ, hfC⟩
    rw [hC i₀ hi₀]
    exact Set.mem_biUnion (hfJ i₀ hi₀) (hfC i₀ hi₀)

/-- Doubly iterated infinite Ramsey's theorem on `[Infinite X]`: given finite index types `I k`
and `J k i` and covers `Finset.kSubsets Set.univ k = ⋃ j, C k i j` for every `k : ℕ` and `i : I k`,
there exist an antitone sequence `Xseq : ℕ → Set X` of infinite subsets and choices
`ε : ∀ k (i : I k), J k i` such that `Finset.kSubsets (Xseq k) k ⊆ C k i (ε k i)` for all `k`
and `i`. -/
theorem exists_antitone_infinite_kSubsets_subset_family_univ {X : Type*} [Infinite X]
    {I : ℕ → Type*} {J : ∀ k, I k → Type*} [∀ k, Finite (I k)] [∀ k i, Finite (J k i)]
    (C : ∀ k (i : I k), J k i → Set (Finset X))
    (hC : ∀ k i, Finset.kSubsets (Set.univ : Set X) k = ⋃ j, C k i j) :
    ∃ (Xseq : ℕ → Set X) (ε : ∀ k (i : I k), J k i),
      Antitone Xseq ∧ (∀ k, (Xseq k).Infinite) ∧
        ∀ k i, Finset.kSubsets (Xseq k) k ⊆ C k i (ε k i) := by
  obtain ⟨Xseq, ε, -, hanti, hinf, hsub⟩ :=
    Finset.exists_antitone_infinite_kSubsets_subset_family Set.infinite_univ C fun k i ↦
      (hC k i).subset
  exact ⟨Xseq, ε, hanti, hinf, hsub⟩

/-! ### Section 5: Unboundedness of Set-System Partition Functions -/

private lemma disjoint_iUnion_eq_subset_and_sum_card {X : Type*} {h : ℕ} {B : Fin h → Finset X}
    {S : Finset X} (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hunion : (⋃ i, (B i : Set X)) = (S : Set X)) :
    (∀ i, B i ⊆ S) ∧ ∑ i, (B i).card = S.card := by
  classical
  have hbiUnion : Finset.univ.biUnion B = S := by
    rw [← Finset.coe_inj, Finset.coe_biUnion]
    simpa using hunion
  refine ⟨fun i ↦ hbiUnion ▸ Finset.subset_biUnion_of_mem B (Finset.mem_univ i), ?_⟩
  rw [← hbiUnion, Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]

private lemma eq_self_and_eq_empty_of_card_eq {X : Type*} {h : ℕ} {B : Fin h → Finset X}
    {S : Finset X} (hsub : ∀ l, B l ⊆ S) (hsum : ∑ l, (B l).card = S.card)
    {r : Fin h} (hr : (B r).card = S.card) :
    B r = S ∧ ∀ l ≠ r, B l = ∅ := by
  classical
  refine ⟨Finset.eq_of_subset_of_card_le (hsub r) hr.ge, fun l hlr ↦ ?_⟩
  have herase : ∑ u ∈ Finset.univ.erase r, (B u).card = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun u ↦ (B u).card) (Finset.mem_univ r)
    omega
  have hl0 : (B l).card = 0 :=
    Finset.sum_eq_zero_iff.mp herase l (Finset.mem_erase.mpr ⟨hlr, Finset.mem_univ l⟩)
  exact Finset.card_eq_zero.mp hl0

private lemma multinomial_eq_one_of_forall_zero {α : Type*} (s : Finset α) {f : α → ℕ}
    (hf : ∀ x ∈ s, f x = 0) : Nat.multinomial s f = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Nat.multinomial_empty f
  | insert a s ha ih =>
    have ha0 : f a = 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ x ∈ s, f x = 0 := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    rw [Nat.multinomial_insert ha, ha0, Finset.sum_eq_zero hs0, ih hs0]
    simp

/-- For `2 ≤ h`, an infinite type `X`, an `h`-tuple `𝒜 : Fin h → Set (Finset X)`, and an infinite
set `W : Set ℕ+` such that for every `m ∈ W` all but finitely many `m`-element subsets `S` of `X`
satisfy `2 ≤ setSysRepFunc 𝒜 (S : Set X)`, for every `n : ℕ` there exists `S : Finset X` with
`n ≤ setSysRepFunc 𝒜 (S : Set X)`. -/
theorem exists_finset_nat_le_setSysRepFunc {X : Type*} [Infinite X] {h : ℕ} (hh : 2 ≤ h)
    (𝒜 : Fin h → Set (Finset X)) {W : Set ℕ+} (hWinf : W.Infinite)
    (hW : ∀ m ∈ W, {S ∈ Finset.kSubsets (Set.univ : Set X) (m : ℕ) |
      setSysRepFunc 𝒜 (S : Set X) < 2}.Finite)
    (n : ℕ) :
    ∃ S : Finset X, n ≤ setSysRepFunc 𝒜 (S : Set X) := by
  classical
  let C : ℕ → Fin h → Fin 2 → Set (Finset X) := fun k i j ↦
    if j = 1 then Finset.kSubsets Set.univ k ∩ 𝒜 i
    else Finset.kSubsets Set.univ k \ (Finset.kSubsets Set.univ k ∩ 𝒜 i)
  have hCcov : ∀ k : ℕ, ∀ i ∈ (Set.univ : Set (Fin h)),
      Finset.kSubsets (Set.univ : Set X) k = ⋃ j ∈ (Set.univ : Set (Fin 2)), C k i j := by
    intro k i _
    ext T
    simp only [Set.mem_iUnion, Set.mem_univ, Set.iUnion_true, C]
    refine ⟨fun hT ↦ ?_, ?_⟩
    · by_cases hT𝒜 : T ∈ 𝒜 i
      · exact ⟨1, by simp [hT, hT𝒜]⟩
      · exact ⟨0, by simp [hT, hT𝒜]⟩
    · rintro ⟨j, hj⟩
      split_ifs at hj
      · exact hj.1
      · exact hj.1
  have hInonempty : (Set.univ : Set (Fin h)).Nonempty := ⟨⟨1, hh⟩, Set.mem_univ _⟩
  have hDcov : ∀ k : ℕ, Finset.kSubsets (Set.univ : Set X) k ⊆
      ⋃ f : Fin h → Fin 2, ⋂ i : Fin h, C k i (f i) := by
    intro k T hT
    rw [eq_biUnion_pi_biInter_of_forall_eq hInonempty (C k) (hCcov k)] at hT
    obtain ⟨f, -, hf⟩ := Set.mem_iUnion₂.mp hT
    exact Set.mem_iUnion.mpr
      ⟨f, Set.mem_iInter.mpr fun i ↦ Set.mem_iInter₂.mp hf i (Set.mem_univ i)⟩
  obtain ⟨Xseq, ε, -, hanti, hinf, hsub⟩ :=
    Finset.exists_antitone_infinite_kSubsets_subset Set.infinite_univ
      (fun k (f : Fin h → Fin 2) ↦ ⋂ i : Fin h, C k i (f i)) hDcov
  have hstab : ∀ {m d : ℕ} (hdm : d ≤ m) (i : Fin h) {T : Finset X},
      (T : Set X) ⊆ Xseq m → T.card = d → T ∈ 𝒜 i →
      Finset.kSubsets (Xseq m) d ⊆ 𝒜 i := by
    intro m d hdm i T hTX hTd hT𝒜
    have hsub_di : Finset.kSubsets (Xseq m) d ⊆ C d i (ε d i) :=
      (Finset.kSubsets_antitone_subset hanti hsub hdm).trans (Set.iInter_subset _ i)
    have hTC : T ∈ C d i (ε d i) := hsub_di (Finset.mem_kSubsets.mpr ⟨hTX, hTd⟩)
    have hTu : T ∈ Finset.kSubsets (Set.univ : Set X) d :=
      Finset.mem_kSubsets.mpr ⟨Set.subset_univ _, hTd⟩
    have hε1 : ε d i = 1 := by
      by_contra hne
      simp only [C, hne, ↓reduceIte, Set.mem_sdiff, Set.mem_inter_iff, not_and] at hTC
      exact hTC.2 hTu hT𝒜
    exact hsub_di.trans (by simp only [C, hε1, ↓reduceIte]; exact Set.inter_subset_right)
  have hWfin_lt : ((fun m : ℕ+ ↦ (m : ℕ)) ⁻¹' Set.Iio n).Finite :=
    (Set.finite_Iio n).preimage PNat.coe_injective.injOn
  obtain ⟨m, hmW, hmn_raw⟩ := (hWinf.sdiff hWfin_lt).nonempty
  have hnm : n ≤ (m : ℕ) := not_lt.mp hmn_raw
  have hm_inf : (Finset.kSubsets (Xseq m) (m : ℕ)).Infinite :=
    Finset.infinite_kSubsets (hinf m) m.pos
  obtain ⟨S, hSXm, hSgood⟩ := (hm_inf.sdiff (hW m hmW)).nonempty
  obtain ⟨hSsubX, hScard⟩ := Finset.mem_kSubsets.mp hSXm
  have hSu : S ∈ Finset.kSubsets (Set.univ : Set X) (m : ℕ) :=
    Finset.mem_kSubsets.mpr ⟨Set.subset_univ _, hScard⟩
  have hSrep : 2 ≤ setSysRepFunc 𝒜 (S : Set X) := by
    by_contra hlt
    exact hSgood ⟨hSu, not_le.mp hlt⟩
  obtain ⟨A, hA, A', hA', hAA'⟩ := two_le_setSysRepFunc_iff.mp hSrep
  obtain ⟨hA_mem, hA_disj, hA_union⟩ := mem_setSysRepSet.mp hA
  obtain ⟨hA'_mem, hA'_disj, hA'_union⟩ := mem_setSysRepSet.mp hA'
  obtain ⟨hA_sub, hA_sum⟩ := disjoint_iUnion_eq_subset_and_sum_card hA_disj hA_union
  obtain ⟨hA'_sub, hA'_sum⟩ := disjoint_iUnion_eq_subset_and_sum_card hA'_disj hA'_union
  let k : Fin h → ℕ := fun i ↦ (A i).card
  let k' : Fin h → ℕ := fun i ↦ (A' i).card
  have hk_sum : ∑ i, k i = (m : ℕ) := hA_sum.trans hScard
  have hk'_sum : ∑ i, k' i = (m : ℕ) := hA'_sum.trans hScard
  have hk_le : ∀ i, k i ≤ (m : ℕ) := fun i ↦
    hk_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hk'_le : ∀ i, k' i ≤ (m : ℕ) := fun i ↦
    hk'_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hk_stab : ∀ i, Finset.kSubsets (Xseq m) (k i) ⊆ 𝒜 i := fun i ↦
    hstab (hk_le i) i ((Finset.coe_subset.mpr (hA_sub i)).trans hSsubX) rfl (hA_mem i)
  have hk'_stab : ∀ i, Finset.kSubsets (Xseq m) (k' i) ⊆ 𝒜 i := fun i ↦
    hstab (hk'_le i) i ((Finset.coe_subset.mpr (hA'_sub i)).trans hSsubX) rfl (hA'_mem i)
  by_cases hk_lt : ∀ i, k i < (m : ℕ)
  · refine ⟨S, hnm.trans ((le_multinomial_of_sum_eq_of_forall_lt hk_sum m.pos hk_lt).trans ?_)⟩
    exact multinomial_le_setSysRepFunc (hk_sum.trans hScard.symm) fun i B hBS hBk ↦
      hk_stab i (Finset.mem_kSubsets.mpr ⟨(Finset.coe_subset.mpr hBS).trans hSsubX, hBk⟩)
  · by_cases hk'_lt : ∀ i, k' i < (m : ℕ)
    · refine ⟨S, hnm.trans
        ((le_multinomial_of_sum_eq_of_forall_lt hk'_sum m.pos hk'_lt).trans ?_)⟩
      exact multinomial_le_setSysRepFunc (hk'_sum.trans hScard.symm) fun i B hBS hBk' ↦
        hk'_stab i (Finset.mem_kSubsets.mpr ⟨(Finset.coe_subset.mpr hBS).trans hSsubX, hBk'⟩)
    · push Not at hk_lt hk'_lt
      obtain ⟨i, hi_ge⟩ := hk_lt
      obtain ⟨j, hj_ge⟩ := hk'_lt
      have hki : k i = (m : ℕ) := le_antisymm (hk_le i) hi_ge
      have hk'j : k' j = (m : ℕ) := le_antisymm (hk'_le j) hj_ge
      obtain ⟨hAi_eq, hA_empty⟩ :=
        eq_self_and_eq_empty_of_card_eq hA_sub hA_sum (hki.trans hScard.symm)
      obtain ⟨hA'j_eq, hA'_empty⟩ :=
        eq_self_and_eq_empty_of_card_eq hA'_sub hA'_sum (hk'j.trans hScard.symm)
      have hij : i ≠ j := by
        rintro rfl
        apply hAA'
        ext l
        by_cases hli : l = i
        · rw [hli, hAi_eq, hA'j_eq]
        · rw [hA_empty l hli, hA'_empty l hli]
      have hempty_mem : ∀ l : Fin h, (∅ : Finset X) ∈ 𝒜 l := fun l ↦ by
        by_cases hli : l = i
        · subst hli
          exact hA'_empty l hij ▸ hA'_mem l
        · exact hA_empty l hli ▸ hA_mem l
      obtain ⟨S_star, hS_star_mem⟩ := Finset.nonempty_kSubsets (hinf m) (2 * (m : ℕ))
      obtain ⟨hS_star_sub, hS_star_card⟩ := Finset.mem_kSubsets.mp hS_star_mem
      let k_star : Fin h → ℕ := fun l ↦
        if l = i then (m : ℕ) else if l = j then (m : ℕ) else 0
      have hj_erase : j ∈ (Finset.univ : Finset (Fin h)).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hrest_zero : ∀ l ∈ ((Finset.univ : Finset (Fin h)).erase i).erase j, k_star l = 0 := by
        intro l hl
        obtain ⟨hlj, hl'⟩ := Finset.mem_erase.mp hl
        obtain ⟨hli, -⟩ := Finset.mem_erase.mp hl'
        simp [k_star, hli, hlj]
      have herase_i_sum : ∑ l ∈ Finset.univ.erase i, k_star l = (m : ℕ) := by
        rw [← Finset.add_sum_erase _ _ hj_erase, Finset.sum_eq_zero hrest_zero]
        simp [k_star, hij.symm]
      have hk_star_sum : ∑ l, k_star l = 2 * (m : ℕ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), herase_i_sum]
        simp [k_star]
        omega
      have hk_star_mult : Nat.multinomial Finset.univ k_star = (2 * (m : ℕ)).choose (m : ℕ) := by
        rw [← Finset.insert_erase (Finset.mem_univ i),
          Nat.multinomial_insert (Finset.notMem_erase i Finset.univ), herase_i_sum,
          ← Finset.insert_erase hj_erase,
          Nat.multinomial_insert (Finset.notMem_erase j _),
          Finset.sum_eq_zero hrest_zero, multinomial_eq_one_of_forall_zero _ hrest_zero]
        simp only [k_star, ↓reduceIte, hij.symm, add_zero, Nat.choose_self, mul_one,
          show (m : ℕ) + (m : ℕ) = 2 * (m : ℕ) by omega]
      have hle_rep : Nat.multinomial Finset.univ k_star ≤ setSysRepFunc 𝒜 (S_star : Set X) := by
        refine multinomial_le_setSysRepFunc (hk_star_sum.trans hS_star_card.symm)
          fun l B hBS hBk ↦ ?_
        have hBX : (B : Set X) ⊆ Xseq m := (Finset.coe_subset.mpr hBS).trans hS_star_sub
        by_cases hli : l = i
        · subst hli
          have hBm : B.card = k l := by simpa [k_star, hki] using hBk
          exact hk_stab l (Finset.mem_kSubsets.mpr ⟨hBX, hBm⟩)
        · by_cases hlj : l = j
          · subst hlj
            have hBm : B.card = k' l := by simpa [k_star, hli, hk'j] using hBk
            exact hk'_stab l (Finset.mem_kSubsets.mpr ⟨hBX, hBm⟩)
          · have hB0 : B.card = 0 := by simpa [k_star, hli, hlj] using hBk
            exact Finset.card_eq_zero.mp hB0 ▸ hempty_mem l
      refine ⟨S_star, ?_⟩
      have hlt_binom := lt_centralBinom_of_one_le m.pos
      rw [← hk_star_mult] at hlt_binom
      omega

/-- For `2 ≤ h`, an infinite type `X`, an `h`-tuple `𝒜 : Fin h → Set (Finset X)`, and an infinite
set `W : Set ℕ+` such that for every `m ∈ W` all but finitely many `m`-element subsets `S` of `X`
satisfy `2 ≤ setSysRepFunc 𝒜 (S : Set X)`, for every `n : ℤ` there exists `S : Finset X` with
`n ≤ (setSysRepFunc 𝒜 (S : Set X) : ℤ)`. -/
theorem exists_finset_le_setSysRepFunc {X : Type*} [Infinite X] {h : ℕ} (hh : 2 ≤ h)
    (𝒜 : Fin h → Set (Finset X)) {W : Set ℕ+} (hWinf : W.Infinite)
    (hW : ∀ m ∈ W, {S ∈ Finset.kSubsets (Set.univ : Set X) (m : ℕ) |
      setSysRepFunc 𝒜 (S : Set X) < 2}.Finite)
    (n : ℤ) :
    ∃ S : Finset X, n ≤ (setSysRepFunc 𝒜 (S : Set X) : ℤ) := by
  obtain ⟨S, hS⟩ := exists_finset_nat_le_setSysRepFunc hh 𝒜 hWinf hW n.toNat
  exact ⟨S, by omega⟩

/-! ### Section 6: Representation Functions of Multiplicative Systems -/

private lemma coe_prod_pnat {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    ((∏ i ∈ s, f i : ℕ+) : ℕ) = ∏ i ∈ s, (f i : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, PNat.mul_coe, ih]

private lemma exists_unique_slot_of_prod_eq_prime {h : ℕ} {b : Fin h → ℕ+} {p : ℕ+}
    (hp : (p : ℕ).Prime) (hprod : ∏ i, b i = p) :
    ∃ j : Fin h, b j = p ∧ ∀ i ≠ j, b i = 1 := by
  have hprod_nat : ∏ i : Fin h, (b i : ℕ) = (p : ℕ) := by rw [← coe_prod_pnat, hprod]
  have hdvd_prod : (p : ℕ) ∣ ∏ i ∈ Finset.univ, (b i : ℕ) := hprod_nat ▸ dvd_rfl
  obtain ⟨j, -, hjdvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd_prod
  obtain ⟨c, hc⟩ := hjdvd
  have hsplit : (b j : ℕ) * ∏ i ∈ Finset.univ.erase j, (b i : ℕ) = (p : ℕ) := by
    rw [Finset.mul_prod_erase Finset.univ (fun i ↦ (b i : ℕ)) (Finset.mem_univ j), hprod_nat]
  have hmul1 : c * ∏ i ∈ Finset.univ.erase j, (b i : ℕ) = 1 := by
    apply mul_left_cancel₀ hp.ne_zero
    calc (p : ℕ) * (c * ∏ i ∈ Finset.univ.erase j, (b i : ℕ))
        = ((p : ℕ) * c) * ∏ i ∈ Finset.univ.erase j, (b i : ℕ) := (mul_assoc _ _ _).symm
      _ = (p : ℕ) * 1 := by rw [← hc, hsplit, mul_one]
  have hc1 : c = 1 := Nat.eq_one_of_mul_eq_one_right hmul1
  have herase1 : ∏ i ∈ Finset.univ.erase j, (b i : ℕ) = 1 := Nat.eq_one_of_mul_eq_one_left hmul1
  refine ⟨j, PNat.coe_inj.mp (by rw [hc, hc1, mul_one]), fun i hij ↦ PNat.coe_inj.mp ?_⟩
  exact Nat.eq_one_of_dvd_one (herase1 ▸ Finset.dvd_prod_of_mem _
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))

/-- For any `h`-tuple `ℬ : Fin h → Set ℕ+` and any `p : ℕ+` with `(p : ℕ).Prime`, the
representation count `mulSysRepFunc ℬ p` is at most `h`. -/
theorem mulSysRepFunc_prime_le {h : ℕ} (ℬ : Fin h → Set ℕ+) {p : ℕ+} (hp : (p : ℕ).Prime) :
    mulSysRepFunc ℬ p ≤ h := by
  classical
  let g : Fin h → (Fin h → ℕ+) := fun j i ↦ if i = j then p else 1
  have hsub : mulSysRepSet ℬ p ⊆ g '' (Set.univ : Set (Fin h)) := by
    intro b hb
    obtain ⟨-, hprod⟩ := mem_mulSysRepSet.mp hb
    obtain ⟨j, hbj, hbi⟩ := exists_unique_slot_of_prod_eq_prime hp hprod
    refine ⟨j, Set.mem_univ j, ?_⟩
    ext i
    dsimp only [g]
    split_ifs with hij
    · exact hij ▸ hbj.symm
    · exact (hbi i hij).symm
  rw [mulSysRepFunc_def]
  calc (mulSysRepSet ℬ p).ncard
      ≤ (g '' (Set.univ : Set (Fin h))).ncard :=
        Set.ncard_le_ncard hsub ((Set.toFinite _).image g)
    _ ≤ (Set.univ : Set (Fin h)).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = h := by simp

/-- For any `h`-tuple `ℬ : Fin h → Set ℕ+`, the `ℕ∞`-valued `liminf` of `mulSysRepFunc ℬ` at
infinity is at most `h`. -/
theorem liminf_mulSysRepFunc_le {h : ℕ} (ℬ : Fin h → Set ℕ+) :
    Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop ≤ h := by
  rw [liminf_natCast_le_iff, Filter.frequently_atTop]
  intro n₀
  obtain ⟨p, hn₀p, hp⟩ := Nat.exists_infinite_primes (n₀ : ℕ)
  exact ⟨⟨p, hp.pos⟩, hn₀p, mulSysRepFunc_prime_le ℬ hp⟩

/-! #### Bounded Powers-of-`2` Witness Family -/

/-- For `h : ℕ` and `t : ℕ+`, the `h`-tuple of sets of positive integers with component `0` equal
to `Set.univ`, component `1` equal to `{2 ^ k | k < t}`, and components `i ≥ 2` equal to `{1}`,
realizing `(liminf, limsup) = (1, t)` for `2 ≤ h`. -/
@[expose] def twoPowBoundedMulSystem (h : ℕ) (t : ℕ+) : Fin h → Set ℕ+ :=
  fun i ↦
    if i.1 = 0 then Set.univ
    else if i.1 = 1 then {n : ℕ+ | ∃ k < (t : ℕ), (n : ℕ) = 2 ^ k}
    else {1}

theorem twoPowBoundedMulSystem_def (h : ℕ) (t : ℕ+) :
    twoPowBoundedMulSystem h t = fun i ↦
      if i.1 = 0 then Set.univ
      else if i.1 = 1 then {n : ℕ+ | ∃ k < (t : ℕ), (n : ℕ) = 2 ^ k}
      else {1} := rfl

@[simp, grind =]
theorem twoPowBoundedMulSystem_apply (h : ℕ) (t : ℕ+) (i : Fin h) :
    twoPowBoundedMulSystem h t i =
      if i.1 = 0 then Set.univ
      else if i.1 = 1 then {n : ℕ+ | ∃ k < (t : ℕ), (n : ℕ) = 2 ^ k}
      else {1} := rfl

/-- For `2 ≤ h`, `t : ℕ+`, and `n : ℕ+`, `mulSysRepFunc (twoPowBoundedMulSystem h t) n` equals
`min ((n : ℕ).factorization 2 + 1) (t : ℕ)`. -/
theorem mulSysRepFunc_twoPowBoundedMulSystem {h : ℕ} (hh : 2 ≤ h) (t : ℕ+) (n : ℕ+) :
    mulSysRepFunc (twoPowBoundedMulSystem h t) n =
      min ((n : ℕ).factorization 2 + 1) (t : ℕ) := by
  let i₀ : Fin h := ⟨0, by omega⟩
  let i₁ : Fin h := ⟨1, hh⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  let L : ℕ := min ((n : ℕ).factorization 2 + 1) (t : ℕ)
  let φ : Fin L → (Fin h → ℕ+) := fun k i ↦
    have hk_le : k.1 ≤ (n : ℕ).factorization 2 := by omega
    have hdvd : 2 ^ k.1 ∣ (n : ℕ) :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two n.ne_zero).mpr hk_le
    if i.1 = 0 then ⟨(n : ℕ) / 2 ^ k.1, Nat.div_pos (Nat.le_of_dvd n.pos hdvd) (by positivity)⟩
    else if i.1 = 1 then ⟨2 ^ k.1, by positivity⟩
    else 1
  have hφ_prod : ∀ k : Fin L, ∏ i : Fin h, φ k i = n := fun k ↦ by
    have hk_le : k.1 ≤ (n : ℕ).factorization 2 := by omega
    have hdvd : 2 ^ k.1 ∣ (n : ℕ) :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two n.ne_zero).mpr hk_le
    rw [← PNat.coe_inj, coe_prod_pnat]
    have hj_erase : i₁ ∈ (Finset.univ : Finset (Fin h)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
    have hrest : ∀ i ∈ ((Finset.univ : Finset (Fin h)).erase i₀).erase i₁,
        (φ k i : ℕ) = 1 := by
      intro i hi
      obtain ⟨hii₁, hi'⟩ := Finset.mem_erase.mp hi
      obtain ⟨hii₀, -⟩ := Finset.mem_erase.mp hi'
      have h0 : i.1 ≠ 0 := fun h0 ↦ hii₀ (Fin.ext h0)
      have h1 : i.1 ≠ 1 := fun h1 ↦ hii₁ (Fin.ext h1)
      simp [φ, h0, h1]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ hj_erase, Finset.prod_eq_one hrest, mul_one]
    change ((n : ℕ) / 2 ^ k.1) * 2 ^ k.1 = (n : ℕ)
    exact Nat.div_mul_cancel hdvd
  have hφ_mem : ∀ k : Fin L, φ k ∈ mulSysRepSet (twoPowBoundedMulSystem h t) n := by
    intro k
    rw [mem_mulSysRepSet]
    refine ⟨fun i ↦ ?_, hφ_prod k⟩
    rw [twoPowBoundedMulSystem_apply]
    split_ifs with h0 h1
    · exact Set.mem_univ _
    · exact ⟨k.1, by omega, by simp [φ, h1]⟩
    · simp [φ, h0, h1]
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ heq
    have h1 : (φ k₁ i₁ : ℕ) = (φ k₂ i₁ : ℕ) :=
      congrArg (fun f : Fin h → ℕ+ ↦ (f i₁ : ℕ)) heq
    dsimp only [φ, i₁] at h1
    simp only [Nat.one_ne_zero, ↓reduceIte, PNat.mk_coe] at h1
    exact Fin.ext (Nat.pow_right_injective (by decide : 1 < 2) h1)
  have hsurj : mulSysRepSet (twoPowBoundedMulSystem h t) n = Set.range φ := by
    refine Set.Subset.antisymm (fun b hb ↦ ?_) (Set.range_subset_iff.mpr hφ_mem)
    obtain ⟨hb_mem, hb_prod⟩ := mem_mulSysRepSet.mp hb
    have hb₁_mem := hb_mem i₁
    simp only [twoPowBoundedMulSystem_apply, i₁, Nat.one_ne_zero, ↓reduceIte,
      Set.mem_ofPred_eq] at hb₁_mem
    obtain ⟨k, hkt, hbk⟩ := hb₁_mem
    have hprod_nat : ∏ i : Fin h, (b i : ℕ) = (n : ℕ) := by rw [← coe_prod_pnat, hb_prod]
    have hj_erase : i₁ ∈ (Finset.univ : Finset (Fin h)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
    have hrest : ∀ i ∈ ((Finset.univ : Finset (Fin h)).erase i₀).erase i₁, (b i : ℕ) = 1 := by
      intro i hi
      obtain ⟨hii₁, hi'⟩ := Finset.mem_erase.mp hi
      obtain ⟨hii₀, -⟩ := Finset.mem_erase.mp hi'
      have h0 : i.1 ≠ 0 := fun h0 ↦ hii₀ (Fin.ext h0)
      have h1 : i.1 ≠ 1 := fun h1 ↦ hii₁ (Fin.ext h1)
      have hbi := hb_mem i
      simp only [twoPowBoundedMulSystem_apply, h0, h1, ↓reduceIte, Set.mem_singleton_iff] at hbi
      simp [hbi]
    have hmul : (b i₀ : ℕ) * 2 ^ k = (n : ℕ) := by
      rw [← hprod_nat, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase _ _ hj_erase, Finset.prod_eq_one hrest, mul_one, hbk]
    have hdvd : 2 ^ k ∣ (n : ℕ) := dvd_of_mul_left_eq (b i₀ : ℕ) hmul
    have hk_le : k ≤ (n : ℕ).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two n.ne_zero).mp hdvd
    have hkL : k < L := by omega
    refine ⟨⟨k, hkL⟩, ?_⟩
    ext i
    rw [← PNat.coe_inj]
    by_cases h0 : i.1 = 0
    · have hi : i = i₀ := Fin.ext h0
      subst hi
      simp only [φ, i₀, ↓reduceIte, PNat.mk_coe]
      exact (Nat.eq_div_of_mul_eq_left (by positivity) hmul).symm
    · by_cases h1 : i.1 = 1
      · have hi : i = i₁ := Fin.ext h1
        subst hi
        simp [φ, i₁, hbk]
      · have hbi := hb_mem i
        simp only [twoPowBoundedMulSystem_apply, h0, h1, ↓reduceIte, Set.mem_singleton_iff] at hbi
        simp [φ, h0, h1, hbi]
  rw [mulSysRepFunc_def, hsurj, Set.ncard_range_of_injective hφ_inj, Nat.card_fin]

/-- For `2 ≤ h` and `t : ℕ+`, `twoPowBoundedMulSystem h t` is a multiplicative system of order
`h`. -/
theorem isMulSystem_twoPowBoundedMulSystem {h : ℕ} (hh : 2 ≤ h) (t : ℕ+) :
    IsMulSystem (twoPowBoundedMulSystem h t) := by
  rw [isMulSystem_iff]
  intro n
  rw [mulSysRepFunc_twoPowBoundedMulSystem hh t n]
  have ht : 1 ≤ (t : ℕ) := t.pos
  omega

/-- For `2 ≤ h` and `t : ℕ+`, the `ℕ∞`-valued `liminf` of
`mulSysRepFunc (twoPowBoundedMulSystem h t)` at infinity equals `1`. -/
theorem liminf_twoPowBoundedMulSystem {h : ℕ} (hh : 2 ≤ h) (t : ℕ+) :
    Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc (twoPowBoundedMulSystem h t) n : ℕ∞))
      Filter.atTop = (1 : ℕ∞) := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, liminf_natCast_eq_iff]
  refine ⟨Filter.Eventually.of_forall
      (isMulSystem_iff.mp (isMulSystem_twoPowBoundedMulSystem hh t)),
    Filter.frequently_atTop.mpr fun n₀ ↦ ?_⟩
  let m : ℕ+ := ⟨2 * (n₀ : ℕ) + 1, by positivity⟩
  have hm_ge : n₀ ≤ m := by change (n₀ : ℕ) ≤ 2 * (n₀ : ℕ) + 1; omega
  have hnot_dvd : ¬ (2 ∣ (m : ℕ)) := by change ¬ (2 ∣ 2 * (n₀ : ℕ) + 1); omega
  refine ⟨m, hm_ge, ?_⟩
  rw [mulSysRepFunc_twoPowBoundedMulSystem hh t m, Nat.factorization_eq_zero_of_not_dvd hnot_dvd]
  omega

/-- For `2 ≤ h` and `t : ℕ+`, the `ℕ∞`-valued `limsup` of
`mulSysRepFunc (twoPowBoundedMulSystem h t)` at infinity equals `(t : ℕ∞)`. -/
theorem limsup_twoPowBoundedMulSystem {h : ℕ} (hh : 2 ≤ h) (t : ℕ+) :
    Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc (twoPowBoundedMulSystem h t) n : ℕ∞))
      Filter.atTop = (t : ℕ∞) := by
  rw [limsup_natCast_eq_iff]
  refine ⟨Filter.Eventually.of_forall fun n ↦ ?_, Filter.frequently_atTop.mpr fun n₀ ↦ ?_⟩
  · rw [mulSysRepFunc_twoPowBoundedMulSystem hh t n]
    exact min_le_right _ _
  · let m : ℕ+ := ⟨2 ^ ((t : ℕ) - 1) * (2 * (n₀ : ℕ) + 1), by positivity⟩
    have hm_ge : n₀ ≤ m := by
      change (n₀ : ℕ) ≤ 2 ^ ((t : ℕ) - 1) * (2 * (n₀ : ℕ) + 1)
      have hpow : 1 ≤ 2 ^ ((t : ℕ) - 1) := Nat.one_le_pow _ 2 (by decide)
      nlinarith
    have hdvd : 2 ^ ((t : ℕ) - 1) ∣ (m : ℕ) := ⟨2 * (n₀ : ℕ) + 1, rfl⟩
    have hfac : (t : ℕ) - 1 ≤ (m : ℕ).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two m.ne_zero).mp hdvd
    refine ⟨m, hm_ge, ?_⟩
    rw [mulSysRepFunc_twoPowBoundedMulSystem hh t m]
    have ht : 1 ≤ (t : ℕ) := t.pos
    omega

/-- For `2 ≤ h` and every `t : ℕ+`, `(1, (t : ℕ∞)) ∈ mulSysLimitPairs h`. -/
theorem one_natCast_mem_mulSysLimitPairs {h : ℕ} (hh : 2 ≤ h) (t : ℕ+) :
    ((1 : ℕ∞), (t : ℕ∞)) ∈ mulSysLimitPairs h :=
  mem_mulSysLimitPairs.mpr ⟨twoPowBoundedMulSystem h t,
    (isMulSystem_twoPowBoundedMulSystem hh t).isAsymptoticMulSystem,
    (liminf_twoPowBoundedMulSystem hh t).symm,
    (limsup_twoPowBoundedMulSystem hh t).symm⟩

/-! #### Unbounded Powers-of-`2` Witness Family -/

/-- For `h : ℕ`, the `h`-tuple of sets of positive integers with component `0` equal to `Set.univ`,
component `1` equal to `{2 ^ k | k : ℕ}`, and components `i ≥ 2` equal to `{1}`, realizing
`(liminf, limsup) = (1, ⊤)` for `2 ≤ h`. -/
@[expose] def twoPowUnboundedMulSystem (h : ℕ) : Fin h → Set ℕ+ := fun i ↦
  if i.1 = 0 then Set.univ else if i.1 = 1 then {n : ℕ+ | ∃ k : ℕ, (n : ℕ) = 2 ^ k} else {1}

theorem twoPowUnboundedMulSystem_def (h : ℕ) :
    twoPowUnboundedMulSystem h = fun i ↦
      if i.1 = 0 then Set.univ
      else if i.1 = 1 then {n : ℕ+ | ∃ k : ℕ, (n : ℕ) = 2 ^ k} else {1} := rfl

@[simp, grind =]
theorem twoPowUnboundedMulSystem_apply (h : ℕ) (i : Fin h) :
    twoPowUnboundedMulSystem h i =
      if i.1 = 0 then Set.univ
      else if i.1 = 1 then {n : ℕ+ | ∃ k : ℕ, (n : ℕ) = 2 ^ k} else {1} := rfl

private lemma mulSysRepSet_twoPowUnboundedMulSystem_eq (h : ℕ) (n : ℕ+) :
    mulSysRepSet (twoPowUnboundedMulSystem h) n =
      mulSysRepSet (twoPowBoundedMulSystem h (n + 1)) n := by
  ext b
  simp only [mem_mulSysRepSet]
  refine ⟨fun ⟨hb, hprod⟩ ↦ ⟨fun i ↦ ?_, hprod⟩, fun ⟨hb, hprod⟩ ↦ ⟨fun i ↦ ?_, hprod⟩⟩
  · have hbi := hb i
    rw [twoPowUnboundedMulSystem_apply] at hbi
    rw [twoPowBoundedMulSystem_apply]
    split_ifs at hbi ⊢ with h0 h1
    · exact Set.mem_univ _
    · obtain ⟨k, hk⟩ := hbi
      have hprod_nat : ∏ j : Fin h, (b j : ℕ) = (n : ℕ) := by rw [← coe_prod_pnat, hprod]
      have hdvd : 2 ^ k ∣ (n : ℕ) := hk ▸ hprod_nat ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hle : 2 ^ k ≤ (n : ℕ) := Nat.le_of_dvd n.pos hdvd
      have hlt : k < 2 ^ k := Nat.lt_two_pow_self
      exact ⟨k, by rw [PNat.add_coe, PNat.one_coe]; omega, hk⟩
    · exact hbi
  · have hbi := hb i
    rw [twoPowBoundedMulSystem_apply] at hbi
    rw [twoPowUnboundedMulSystem_apply]
    split_ifs at hbi ⊢ with h0 h1
    · exact Set.mem_univ _
    · obtain ⟨k, -, hk⟩ := hbi
      exact ⟨k, hk⟩
    · exact hbi

/-- For `2 ≤ h` and `n : ℕ+`, `mulSysRepFunc (twoPowUnboundedMulSystem h) n` equals
`(n : ℕ).factorization 2 + 1`. -/
theorem mulSysRepFunc_twoPowUnboundedMulSystem {h : ℕ} (hh : 2 ≤ h) (n : ℕ+) :
    mulSysRepFunc (twoPowUnboundedMulSystem h) n = (n : ℕ).factorization 2 + 1 := by
  rw [mulSysRepFunc_def, mulSysRepSet_twoPowUnboundedMulSystem_eq, ← mulSysRepFunc_def,
    mulSysRepFunc_twoPowBoundedMulSystem hh, PNat.add_coe, PNat.one_coe]
  have hdvd : 2 ^ ((n : ℕ).factorization 2) ∣ (n : ℕ) := Nat.ordProj_dvd (n : ℕ) 2
  have hle : 2 ^ ((n : ℕ).factorization 2) ≤ (n : ℕ) := Nat.le_of_dvd n.pos hdvd
  have hlt : (n : ℕ).factorization 2 < 2 ^ ((n : ℕ).factorization 2) := Nat.lt_two_pow_self
  omega

/-- For `2 ≤ h`, `twoPowUnboundedMulSystem h` is a multiplicative system of order `h`. -/
theorem isMulSystem_twoPowUnboundedMulSystem {h : ℕ} (hh : 2 ≤ h) :
    IsMulSystem (twoPowUnboundedMulSystem h) := by
  rw [isMulSystem_iff]; intro n; rw [mulSysRepFunc_twoPowUnboundedMulSystem hh n]; omega

/-- For `2 ≤ h`, the `ℕ∞`-valued `liminf` of `mulSysRepFunc (twoPowUnboundedMulSystem h)` at
infinity equals `1`. -/
theorem liminf_twoPowUnboundedMulSystem {h : ℕ} (hh : 2 ≤ h) :
    Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc (twoPowUnboundedMulSystem h) n : ℕ∞))
      Filter.atTop = (1 : ℕ∞) := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, liminf_natCast_eq_iff]
  refine ⟨Filter.Eventually.of_forall
      (isMulSystem_iff.mp (isMulSystem_twoPowUnboundedMulSystem hh)),
    Filter.frequently_atTop.mpr fun n₀ ↦ ?_⟩
  let m : ℕ+ := ⟨2 * (n₀ : ℕ) + 1, by positivity⟩
  have hm_ge : n₀ ≤ m := by change (n₀ : ℕ) ≤ 2 * (n₀ : ℕ) + 1; omega
  have hnot_dvd : ¬ (2 ∣ (m : ℕ)) := by change ¬ (2 ∣ 2 * (n₀ : ℕ) + 1); omega
  refine ⟨m, hm_ge, ?_⟩
  rw [mulSysRepFunc_twoPowUnboundedMulSystem hh m, Nat.factorization_eq_zero_of_not_dvd hnot_dvd]

/-- For `2 ≤ h`, the `ℕ∞`-valued `limsup` of `mulSysRepFunc (twoPowUnboundedMulSystem h)` at
infinity equals `⊤`. -/
theorem limsup_twoPowUnboundedMulSystem {h : ℕ} (hh : 2 ≤ h) :
    Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc (twoPowUnboundedMulSystem h) n : ℕ∞))
      Filter.atTop = ⊤ := by
  rw [limsup_natCast_eq_top_iff]; intro M
  let n : ℕ+ := ⟨2 ^ M, by positivity⟩
  refine ⟨n, ?_⟩; rw [mulSysRepFunc_twoPowUnboundedMulSystem hh n]
  change M ≤ (2 ^ M).factorization 2 + 1
  rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]; omega

/-- For `2 ≤ h`, `(1, ⊤) ∈ mulSysLimitPairs h`. -/
theorem one_top_mem_mulSysLimitPairs {h : ℕ} (hh : 2 ≤ h) :
    ((1 : ℕ∞), (⊤ : ℕ∞)) ∈ mulSysLimitPairs h :=
  mem_mulSysLimitPairs.mpr ⟨twoPowUnboundedMulSystem h,
    (isMulSystem_twoPowUnboundedMulSystem hh).isAsymptoticMulSystem,
    (liminf_twoPowUnboundedMulSystem hh).symm,
    (limsup_twoPowUnboundedMulSystem hh).symm⟩

/-! #### Threshold-`2` Unboundedness Dichotomy -/

/-- For `2 ≤ h` and any `h`-tuple `ℬ : Fin h → Set ℕ+`, if
`(2 : ℕ∞) ≤ Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop`, then
`Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop = ⊤`. -/
theorem limsup_mulSysRepFunc_eq_top_of_two_le_liminf_of_two_le {h : ℕ} (hh : 2 ≤ h)
    {ℬ : Fin h → Set ℕ+}
    (hlim : (2 : ℕ∞) ≤ Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop) :
    Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop = ⊤ := by
  have hev : ∀ᶠ n : ℕ+ in Filter.atTop, 2 ≤ mulSysRepFunc ℬ n :=
    natCast_le_liminf_iff.mp hlim
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let P := {p : ℕ // p.Prime}
  have hPinf : Infinite P := Nat.infinite_setOfPred_prime.to_subtype
  let 𝒜 : Fin h → Set (Finset P) :=
    fun i ↦ squarefreeEquivPrimeFinset '' {b : {q : ℕ+ // Squarefree (q : ℕ)} | b.1 ∈ ℬ i}
  have hW : ∀ m ∈ (Set.univ : Set ℕ+),
      {S ∈ Finset.kSubsets (Set.univ : Set P) (m : ℕ) |
        setSysRepFunc 𝒜 (S : Set P) < 2}.Finite := by
    intro m _
    refine (finite_primeFinsets_card_prod_lt (m : ℕ) (N₀ : ℕ)).subset fun S ⟨hSm, hSlt⟩ ↦ ?_
    obtain ⟨-, hScard⟩ := Finset.mem_kSubsets.mp hSm
    refine ⟨hScard, ?_⟩
    by_contra hge
    have hq_ge : N₀ ≤ (squarefreeEquivPrimeFinset.symm S).1 := not_lt.mp hge
    have h2le : 2 ≤ mulSysRepFunc ℬ (squarefreeEquivPrimeFinset.symm S).1 := hN₀ _ hq_ge
    rw [mulSysRepFunc_squarefree_eq_setSysRepFunc ℬ (squarefreeEquivPrimeFinset.symm S),
      squarefreeEquivPrimeFinset.apply_symm_apply] at h2le
    change 2 ≤ setSysRepFunc 𝒜 (S : Set P) at h2le
    omega
  rw [limsup_natCast_eq_top_iff]
  intro M
  obtain ⟨S, hS⟩ :=
    exists_finset_nat_le_setSysRepFunc hh 𝒜 Set.infinite_univ hW M
  refine ⟨(squarefreeEquivPrimeFinset.symm S).1, ?_⟩
  rwa [mulSysRepFunc_squarefree_eq_setSysRepFunc ℬ (squarefreeEquivPrimeFinset.symm S),
    squarefreeEquivPrimeFinset.apply_symm_apply]

/-! #### Prime-Slot Witness Family -/

/-- For `h, s : ℕ`, the `h`-tuple of sets of positive integers with component `0` equal to
`Set.univ`, components `1 ≤ i.1 < s` equal to `{p : ℕ+ | (p : ℕ).Prime} ∪ {1}`, and components
`s ≤ i.1` equal to `{1}`, realizing `(liminf, limsup) = (s, ⊤)` for `2 ≤ s ≤ h`. -/
@[expose] def primeSlotMulSystem (h s : ℕ) : Fin h → Set ℕ+ := fun i ↦
  if i.1 = 0 then Set.univ else if i.1 < s then {p : ℕ+ | (p : ℕ).Prime} ∪ {1} else {1}

theorem primeSlotMulSystem_def (h s : ℕ) :
    primeSlotMulSystem h s = fun i ↦
      if i.1 = 0 then Set.univ else if i.1 < s then {p : ℕ+ | (p : ℕ).Prime} ∪ {1} else {1} := rfl

@[simp, grind =]
theorem primeSlotMulSystem_apply (h s : ℕ) (i : Fin h) :
    primeSlotMulSystem h s i =
      if i.1 = 0 then Set.univ else if i.1 < s then {p : ℕ+ | (p : ℕ).Prime} ∪ {1} else {1} := rfl

/-- For `2 ≤ s` and `s ≤ h`, `primeSlotMulSystem h s` is a multiplicative system of order `h`. -/
theorem isMulSystem_primeSlotMulSystem {h s : ℕ} (hs : 2 ≤ s) (hsh : s ≤ h) :
    IsMulSystem (primeSlotMulSystem h s) := by
  rw [isMulSystem_iff_forall_exists_prod]
  intro n
  let i₀ : Fin h := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (hs.trans hsh)⟩
  let b : Fin h → ℕ+ := fun i ↦ if i.1 = 0 then n else 1
  refine ⟨b, fun i ↦ ?_, ?_⟩
  · rw [primeSlotMulSystem_apply]
    split_ifs with h0 hlt
    · exact Set.mem_univ _
    · exact Or.inr (by simp [b, h0])
    · simp [b, h0]
  · rw [← PNat.coe_inj, coe_prod_pnat,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : ∀ i ∈ (Finset.univ : Finset (Fin h)).erase i₀, (b i : ℕ) = 1 := by
      intro i hi
      obtain ⟨hii₀, -⟩ := Finset.mem_erase.mp hi
      have h0 : i.1 ≠ 0 := fun h0 ↦ hii₀ (Fin.ext h0)
      simp [b, h0]
    rw [Finset.prod_eq_one hrest, mul_one]
    simp [b, i₀]

/-- For `2 ≤ s`, `s ≤ h`, and every `n : ℕ+` with `2 ≤ n`,
`s ≤ mulSysRepFunc (primeSlotMulSystem h s) n`. -/
theorem le_mulSysRepFunc_primeSlotMulSystem {h s : ℕ} (hs : 2 ≤ s) (hsh : s ≤ h) {n : ℕ+}
    (hn : 2 ≤ n) :
    s ≤ mulSysRepFunc (primeSlotMulSystem h s) n := by
  classical
  have hn_ne1 : (n : ℕ) ≠ 1 := by
    have hn' : 2 ≤ (n : ℕ) := hn
    omega
  let p : ℕ := (n : ℕ).minFac
  have hp : p.Prime := Nat.minFac_prime hn_ne1
  have hp_dvd : p ∣ (n : ℕ) := Nat.minFac_dvd (n : ℕ)
  let p' : ℕ+ := ⟨p, hp.pos⟩
  let q : ℕ+ := ⟨(n : ℕ) / p, Nat.div_pos (Nat.le_of_dvd n.pos hp_dvd) hp.pos⟩
  let i₀ : Fin h := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (hs.trans hsh)⟩
  let φ : Fin s → (Fin h → ℕ+) := fun r i ↦
    if r.1 = 0 then (if i.1 = 0 then n else 1)
    else (if i.1 = 0 then q else if i.1 = r.1 then p' else 1)
  have hφ_mem : ∀ r : Fin s, φ r ∈ mulSysRepSet (primeSlotMulSystem h s) n := by
    intro r
    rw [mem_mulSysRepSet]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [primeSlotMulSystem_apply]
      by_cases hr0 : r.1 = 0
      · simp only [φ, hr0, ↓reduceIte]
        split_ifs with h0
        · exact Set.mem_univ _
        · exact Or.inr rfl
        · rfl
      · simp only [φ, hr0, ↓reduceIte]
        by_cases h0 : i.1 = 0
        · simp [h0]
        · by_cases his : i.1 < s
          · simp only [h0, his, ↓reduceIte]
            by_cases hir : i.1 = r.1
            · simp only [hir, ↓reduceIte]; exact Or.inl hp
            · simp [hir]
          · have hir : i.1 ≠ r.1 := fun heq ↦ his (heq ▸ r.2)
            simp [h0, his, hir]
    · rw [← PNat.coe_inj, coe_prod_pnat]
      by_cases hr0 : r.1 = 0
      · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hrest : ∀ i ∈ (Finset.univ : Finset (Fin h)).erase i₀, (φ r i : ℕ) = 1 := by
          intro i hi
          obtain ⟨hii₀, -⟩ := Finset.mem_erase.mp hi
          have h0 : i.1 ≠ 0 := fun h0 ↦ hii₀ (Fin.ext h0)
          simp [φ, hr0, h0]
        rw [Finset.prod_eq_one hrest, mul_one]
        simp [φ, hr0, i₀]
      · let ir : Fin h := ⟨r.1, r.2.trans_le hsh⟩
        have hir₀ : ir ≠ i₀ := fun heq ↦ hr0 (congrArg Fin.val heq)
        have hir_erase : ir ∈ (Finset.univ : Finset (Fin h)).erase i₀ :=
          Finset.mem_erase.mpr ⟨hir₀, Finset.mem_univ ir⟩
        have hrest : ∀ i ∈ ((Finset.univ : Finset (Fin h)).erase i₀).erase ir,
            (φ r i : ℕ) = 1 := by
          intro i hi
          obtain ⟨hiir, hi'⟩ := Finset.mem_erase.mp hi
          obtain ⟨hii₀, -⟩ := Finset.mem_erase.mp hi'
          have h0 : i.1 ≠ 0 := fun h0 ↦ hii₀ (Fin.ext h0)
          have hr' : i.1 ≠ r.1 := fun hr' ↦ hiir (Fin.ext hr')
          simp [φ, hr0, h0, hr']
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase _ _ hir_erase, Finset.prod_eq_one hrest, mul_one]
        simp only [φ, hr0, ↓reduceIte, i₀, ir]
        exact Nat.div_mul_cancel hp_dvd
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ heq
    have hq_lt : (q : ℕ) < (n : ℕ) := Nat.div_lt_self n.pos hp.one_lt
    have h0_eq : (φ r₁ i₀ : ℕ) = (φ r₂ i₀ : ℕ) :=
      congrArg (fun f : Fin h → ℕ+ ↦ (f i₀ : ℕ)) heq
    by_cases hr₁ : r₁.1 = 0
    · by_cases hr₂ : r₂.1 = 0
      · exact Fin.ext (hr₁.trans hr₂.symm)
      · simp only [φ, hr₁, hr₂, ↓reduceIte, i₀] at h0_eq; omega
    · by_cases hr₂ : r₂.1 = 0
      · simp only [φ, hr₁, hr₂, ↓reduceIte, i₀] at h0_eq; omega
      · let ir₁ : Fin h := ⟨r₁.1, r₁.2.trans_le hsh⟩
        have h1_eq : (φ r₁ ir₁ : ℕ) = (φ r₂ ir₁ : ℕ) :=
          congrArg (fun f : Fin h → ℕ+ ↦ (f ir₁ : ℕ)) heq
        simp only [φ, hr₁, hr₂, ↓reduceIte, ir₁] at h1_eq
        by_cases h12 : r₁.1 = r₂.1
        · exact Fin.ext h12
        · simp only [h12, ↓reduceIte, PNat.one_coe] at h1_eq; exact False.elim (hp.ne_one h1_eq)
  rw [mulSysRepFunc_def]
  calc s = (Set.range φ).ncard := by
        rw [Set.ncard_range_of_injective hφ_inj, Nat.card_fin]
    _ ≤ (mulSysRepSet (primeSlotMulSystem h s) n).ncard :=
        Set.ncard_le_ncard (Set.range_subset_iff.mpr hφ_mem)
          (finite_mulSysRepSet (primeSlotMulSystem h s) n)

/-- For `2 ≤ s`, `s ≤ h`, and any `p : ℕ+` with `(p : ℕ).Prime`,
`mulSysRepFunc (primeSlotMulSystem h s) p = s`. -/
theorem mulSysRepFunc_primeSlotMulSystem_prime {h s : ℕ} (hs : 2 ≤ s) (hsh : s ≤ h) {p : ℕ+}
    (hp : (p : ℕ).Prime) :
    mulSysRepFunc (primeSlotMulSystem h s) p = s := by
  classical
  refine le_antisymm ?_ (le_mulSysRepFunc_primeSlotMulSystem hs hsh hp.two_le)
  let g : Fin s → (Fin h → ℕ+) := fun r i ↦ if i.1 = r.1 then p else 1
  have hsub : mulSysRepSet (primeSlotMulSystem h s) p ⊆ g '' (Set.univ : Set (Fin s)) := by
    intro b hb
    obtain ⟨hb_mem, hprod⟩ := mem_mulSysRepSet.mp hb
    obtain ⟨j, hbj, hbi⟩ := exists_unique_slot_of_prod_eq_prime hp hprod
    have hjs : j.1 < s := by
      by_contra hge
      have hj0 : j.1 ≠ 0 := by omega
      have hnot_lt : ¬ j.1 < s := hge
      have hbj_mem := hb_mem j
      simp only [primeSlotMulSystem_apply, hj0, hnot_lt, ↓reduceIte,
        Set.mem_singleton_iff] at hbj_mem
      exact hp.ne_one (congrArg PNat.val (hbj.symm.trans hbj_mem))
    refine ⟨⟨j.1, hjs⟩, Set.mem_univ _, ?_⟩
    ext i
    dsimp only [g]
    split_ifs with hij
    · have hij' : i = j := Fin.ext hij
      exact hij' ▸ hbj.symm
    · have hij' : i ≠ j := fun h' ↦ hij (congrArg Fin.val h')
      exact (hbi i hij').symm
  rw [mulSysRepFunc_def]
  calc (mulSysRepSet (primeSlotMulSystem h s) p).ncard
      ≤ (g '' (Set.univ : Set (Fin s))).ncard :=
        Set.ncard_le_ncard hsub ((Set.toFinite _).image g)
    _ ≤ (Set.univ : Set (Fin s)).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = s := by simp

/-- For `2 ≤ s` and `s ≤ h`, the `ℕ∞`-valued `liminf` of
`mulSysRepFunc (primeSlotMulSystem h s)` at infinity equals `(s : ℕ∞)`. -/
theorem liminf_primeSlotMulSystem {h s : ℕ} (hs : 2 ≤ s) (hsh : s ≤ h) :
    Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc (primeSlotMulSystem h s) n : ℕ∞))
      Filter.atTop = (s : ℕ∞) := by
  rw [liminf_natCast_eq_iff]
  refine ⟨Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ le_mulSysRepFunc_primeSlotMulSystem hs hsh hn⟩,
    Filter.frequently_atTop.mpr fun n₀ ↦ ?_⟩
  obtain ⟨p, hn₀p, hp⟩ := Nat.exists_infinite_primes (n₀ : ℕ)
  exact ⟨⟨p, hp.pos⟩, hn₀p,
    (mulSysRepFunc_primeSlotMulSystem_prime hs hsh (p := ⟨p, hp.pos⟩) hp).le⟩

/-- For `2 ≤ s` and `s ≤ h`, the `ℕ∞`-valued `limsup` of
`mulSysRepFunc (primeSlotMulSystem h s)` at infinity equals `⊤`. -/
theorem limsup_primeSlotMulSystem {h s : ℕ} (hs : 2 ≤ s) (hsh : s ≤ h) :
    Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc (primeSlotMulSystem h s) n : ℕ∞))
      Filter.atTop = ⊤ := by
  have hlim : (2 : ℕ∞) ≤ Filter.liminf
      (fun n : ℕ+ ↦ (mulSysRepFunc (primeSlotMulSystem h s) n : ℕ∞)) Filter.atTop := by
    rw [liminf_primeSlotMulSystem hs hsh]
    exact Nat.cast_le.mpr hs
  exact limsup_mulSysRepFunc_eq_top_of_two_le_liminf_of_two_le (hs.trans hsh) hlim

/-- For `2 ≤ s` and `s ≤ h`, `((s : ℕ∞), ⊤) ∈ mulSysLimitPairs h`. -/
theorem natCast_top_mem_mulSysLimitPairs {h s : ℕ} (hs : 2 ≤ s) (hsh : s ≤ h) :
    ((s : ℕ∞), (⊤ : ℕ∞)) ∈ mulSysLimitPairs h :=
  mem_mulSysLimitPairs.mpr ⟨primeSlotMulSystem h s,
    (isMulSystem_primeSlotMulSystem hs hsh).isAsymptoticMulSystem,
    (liminf_primeSlotMulSystem hs hsh).symm,
    (limsup_primeSlotMulSystem hs hsh).symm⟩

/-! #### Complete Classification of `M(h)` and Threshold-`2` Corollary -/

/-- For `2 ≤ h`, a pair `(s, t) : ℕ∞ × ℕ∞` belongs to `mulSysLimitPairs h` iff either
`s = 1 ∧ 1 ≤ t` or `s = (k : ℕ∞) ∧ t = ⊤` for some `k ∈ Set.Icc 2 h`. -/
theorem mem_mulSysLimitPairs_iff {h : ℕ} (hh : 2 ≤ h) {s t : ℕ∞} :
    (s, t) ∈ mulSysLimitPairs h ↔
      (s = 1 ∧ 1 ≤ t) ∨ (∃ k ∈ Set.Icc 2 h, s = (k : ℕ∞) ∧ t = ⊤) := by
  constructor
  · intro hmem
    obtain ⟨ℬ, hℬ, rfl, rfl⟩ := mem_mulSysLimitPairs.mp hmem
    have h1L : (1 : ℕ∞) ≤
        Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop :=
      isAsymptoticMulSystem_iff_one_le_liminf.mp hℬ
    have hLh : Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop ≤ (h : ℕ∞) :=
      liminf_mulSysRepFunc_le ℬ
    have hLU : Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop ≤
        Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop :=
      Filter.liminf_le_limsup
    have hLne : Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop ≠ ⊤ :=
      (lt_of_le_of_lt hLh (WithTop.coe_lt_top h)).ne
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hLne
    have h1k : 1 ≤ k := by exact_mod_cast hk.symm ▸ h1L
    have hkh : k ≤ h := by exact_mod_cast hk.symm ▸ hLh
    rcases eq_or_ne k 1 with rfl | hk1
    · exact Or.inl ⟨by simpa using hk.symm, h1L.trans hLU⟩
    · have hk2 : 2 ≤ k := by omega
      have h2L : (2 : ℕ∞) ≤
          Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop := by
        rw [← hk]
        exact Nat.cast_le.mpr hk2
      exact Or.inr ⟨k, ⟨hk2, hkh⟩, hk.symm,
        limsup_mulSysRepFunc_eq_top_of_two_le_liminf_of_two_le hh h2L⟩
  · rintro (⟨rfl, h1t⟩ | ⟨k, ⟨hk2, hkh⟩, rfl, rfl⟩)
    · rcases eq_or_ne t ⊤ with rfl | ht
      · exact one_top_mem_mulSysLimitPairs hh
      · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ht
        have hm1 : 1 ≤ m := by exact_mod_cast h1t
        exact one_natCast_mem_mulSysLimitPairs hh ⟨m, hm1⟩
    · exact natCast_top_mem_mulSysLimitPairs hk2 hkh

/-- Complete characterization of `mulSysLimitPairs h` for `2 ≤ h`:
`M(h) = {(1, t) | t ∈ ℕ+} ∪ {(1, ⊤)} ∪ {(s, ⊤) | s ∈ [2, h]}`. -/
theorem mulSysLimitPairs_eq {h : ℕ} (hh : 2 ≤ h) :
    mulSysLimitPairs h =
      ({p : ℕ∞ × ℕ∞ | ∃ t : ℕ+, p = (1, (t : ℕ∞))} ∪ {(1, ⊤)}) ∪
        {p : ℕ∞ × ℕ∞ | ∃ s ∈ Set.Icc 2 h, p = ((s : ℕ∞), ⊤)} := by
  ext ⟨s, t⟩
  rw [mem_mulSysLimitPairs_iff hh]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, h1t⟩ | ⟨k, hk, rfl, rfl⟩)
    · rcases eq_or_ne t ⊤ with rfl | ht
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ht
        have hm1 : 1 ≤ m := by exact_mod_cast h1t
        exact Or.inl (Or.inl ⟨⟨m, hm1⟩, rfl, rfl⟩)
    · exact Or.inr ⟨k, hk, rfl, rfl⟩
  · rintro ((⟨t', rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨k, hk, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, by exact_mod_cast t'.pos⟩
    · exact Or.inl ⟨rfl, le_top⟩
    · exact Or.inr ⟨k, hk, rfl, rfl⟩

/-- For any asymptotic multiplicative system `ℬ : Fin h → Set ℕ+` of any order `h : ℕ`, if
`(2 : ℕ∞) ≤ Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop`, then
`Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop = ⊤`. -/
theorem limsup_mulSysRepFunc_eq_top_of_two_le_liminf {h : ℕ} {ℬ : Fin h → Set ℕ+}
    (hℬ : IsAsymptoticMulSystem ℬ)
    (hlim : (2 : ℕ∞) ≤ Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop) :
    Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop = ⊤ := by
  have hh : 2 ≤ h := Nat.cast_le.mp (hlim.trans (liminf_mulSysRepFunc_le ℬ))
  have hmem : (Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop,
      Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop) ∈
      mulSysLimitPairs h :=
    mem_mulSysLimitPairs.mpr ⟨ℬ, hℬ, rfl, rfl⟩
  rcases (mem_mulSysLimitPairs_iff hh).mp hmem with ⟨h1, -⟩ | ⟨_, _, -, htop⟩
  · exfalso
    have h21 : (2 : ℕ∞) ≤ 1 := h1 ▸ hlim
    norm_num at h21
  · exact htop

/-- Concrete intended-domain witness at order `h = 3` and `s = 2`: `primeSlotMulSystem 3 2` is
simultaneously a multiplicative system and an asymptotic multiplicative system with `liminf = 2`
and `limsup = ⊤`. -/
theorem primeSlotMulSystem_three_two_spec :
    IsMulSystem (primeSlotMulSystem 3 2) ∧
      IsAsymptoticMulSystem (primeSlotMulSystem 3 2) ∧
      Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc (primeSlotMulSystem 3 2) n : ℕ∞)) Filter.atTop =
        2 ∧
      Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc (primeSlotMulSystem 3 2) n : ℕ∞)) Filter.atTop =
        ⊤ := by
  have hs : 2 ≤ 2 := le_rfl
  have hsh : 2 ≤ 3 := by decide
  have hmul : IsMulSystem (primeSlotMulSystem 3 2) := isMulSystem_primeSlotMulSystem hs hsh
  exact ⟨hmul, hmul.isAsymptoticMulSystem,
    by simpa using liminf_primeSlotMulSystem hs hsh,
    limsup_primeSlotMulSystem hs hsh⟩

end Papers.arxiv_2011_13513
