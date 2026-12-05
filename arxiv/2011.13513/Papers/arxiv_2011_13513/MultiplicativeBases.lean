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
# Iterated Ramsey Theory and Unboundedness of Asymptotic Multiplicative Bases

This module formalizes the set-partition unboundedness theorem of Nešetřil–Rödl and the resulting
unboundedness of multiplicative representation functions for asymptotic multiplicative bases of
order `h ≥ 2` from Melvyn B. Nathanson, *Multiplicative representations of integers and Ramsey's
theorem* (`arXiv:2011.13513v2`), under standard Lean axioms:

1. **Interval-indexed infinite and iterated Ramsey theorems**: Specializations of infinite and
   iterated Ramsey's theorem to finite covers of `Finset.kSubsets Set.univ k` indexed by
   `Set.Iic r` (`exists_infinite_kSubsets_subset_iic` and
   `exists_antitone_infinite_kSubsets_subset_iic`), together with downward persistence along
   antitone chains via `Finset.kSubsets_antitone_subset`.
2. **Unboundedness of disjoint set-partition representations**: For `2 ≤ h`, an infinite ground
   type `X`, any family `𝒜 : Set (Finset X)`, and an infinite set `W : Set ℕ+` of cardinalities at
   which all but finitely many `m`-element subsets admit at least one disjoint `h`-partition in
   `𝒜`, the representation function `setBasisRepFunc 𝒜 h` is unbounded
   (`exists_finset_nat_le_setBasisRepFunc` and `exists_finset_le_setBasisRepFunc`).
3. **Unboundedness of asymptotic multiplicative bases**: Via the squarefree prime-finset bijection
   `squarefreeEquivPrimeFinset`, every asymptotic multiplicative basis `B : Set ℕ+` of order
   `2 ≤ h` has unbounded multiplicative representation function `mulRepFunc B h`
   (`exists_le_mulRepFunc`, `not_bddAbove_range_mulRepFunc`, `limsup_mulRepFunc_eq_top`), yielding
   Erdős's order-`2` theorem (`not_bddAbove_range_mulRepFunc_two`, `limsup_mulRepFunc_two_eq_top`),
   alongside order-`1` sharpness counterexamples and intended-domain witnesses on `Set.univ`.

## Main declarations

All paper-specific declarations live in `namespace Papers.arxiv_2011_13513`:

* **Interval-indexed Ramsey theorems**: `exists_infinite_kSubsets_subset_iic`,
  `exists_antitone_infinite_kSubsets_subset_iic` (with persistence for `k ≤ n` provided by
  `Finset.kSubsets_antitone_subset`).
* **Set-partition unboundedness**: `exists_finset_nat_le_setBasisRepFunc`,
  `exists_finset_le_setBasisRepFunc`.
* **Asymptotic multiplicative bases of order `h ≥ 2` and `h = 2`**: `exists_le_mulRepFunc`,
  `not_bddAbove_range_mulRepFunc`, `limsup_mulRepFunc_eq_top`,
  `not_bddAbove_range_mulRepFunc_two`, `limsup_mulRepFunc_two_eq_top`.
* **Order-`1` sharpness and non-vacuity witnesses**: `mulRepFunc_univ_one`, `isMulBasis_univ_one`,
  `limsup_mulRepFunc_univ_one`, `isMulBasis_univ`, `limsup_mulRepFunc_univ_eq_top`.

## Source correspondence

* `arXiv:2011.13513v2`, Section 3, Theorem 1: `not_bddAbove_range_mulRepFunc_two`,
  `limsup_mulRepFunc_two_eq_top`.
* `arXiv:2011.13513v2`, Section 4, Theorems 2 and 3: `exists_infinite_kSubsets_subset_iic`,
  `exists_antitone_infinite_kSubsets_subset_iic`, `Finset.kSubsets_antitone_subset`.
* `arXiv:2011.13513v2`, Section 4, Theorem 4: `exists_finset_le_setBasisRepFunc`,
  `exists_finset_nat_le_setBasisRepFunc`.
* `arXiv:2011.13513v2`, Section 4, Theorem 5: `exists_le_mulRepFunc`,
  `not_bddAbove_range_mulRepFunc`, `limsup_mulRepFunc_eq_top`, `isMulBasis_univ`,
  `limsup_mulRepFunc_univ_eq_top`.

## Formalization notes

* **Explicit order hypothesis `2 ≤ h` in Theorem 5**: The displayed statement of Theorem 5 in
  `arXiv:2011.13513v2` omits the assumption `h ≥ 2` (which appears in the Section 3 preview and in
  Theorem 4, on which its proof depends). At `h = 1`, the full positive-integer set `B = Set.univ`
  is a multiplicative basis of order `1` satisfying `mulRepFunc Set.univ 1 n = 1` for every
  `n : ℕ+`, so `mulRepFunc Set.univ 1` is bounded with `liminf = limsup = 1`; see
  `mulRepFunc_univ_one`, `isMulBasis_univ_one`, and `limsup_mulRepFunc_univ_one`.
-/

public section

namespace Papers.arxiv_2011_13513

/-! ### Section 4: Infinite and Iterated Ramsey's Theorem Indexed by `Set.Iic` -/

/-- Infinite Ramsey's theorem for covers indexed by `{0, ..., r}`: if `X` is infinite and
`Finset.kSubsets Set.univ k` equals the union of `C j` over `j ∈ Set.Iic r`, then there exist an
infinite subset `Xk : Set X` and an index `ε ∈ Set.Iic r` such that
`Finset.kSubsets Xk k ⊆ C ε`. -/
theorem exists_infinite_kSubsets_subset_iic {X : Type*} [Infinite X] {k r : ℕ}
    (C : ℕ → Set (Finset X))
    (hC : Finset.kSubsets (Set.univ : Set X) k = ⋃ j ∈ Set.Iic r, C j) :
    ∃ Xk : Set X, Xk.Infinite ∧ ∃ ε ∈ Set.Iic r, Finset.kSubsets Xk k ⊆ C ε := by
  have : Finite (Set.Iic r) := (Set.finite_Iic r).to_subtype
  have hcov : Finset.kSubsets (Set.univ : Set X) k ⊆ ⋃ j : Set.Iic r, C j.1 := by
    rw [hC, Set.biUnion_eq_iUnion]
  obtain ⟨Xk, hXkinf, ⟨ε, hε⟩, hsub⟩ :=
    Finset.exists_infinite_kSubsets_subset_univ (fun j : Set.Iic r ↦ C j.1) hcov
  exact ⟨Xk, hXkinf, ε, hε, hsub⟩

/-- Iterated infinite Ramsey's theorem for covers indexed by `{0, ..., r k}` across all arities
`k : ℕ`: if `X` is infinite and `Finset.kSubsets Set.univ k = ⋃ j ∈ Set.Iic (r k), C k j` for every
`k`, then there exist an antitone sequence `Xseq : ℕ → Set X` of infinite subsets and a sequence
`ε : ℕ → ℕ` with `ε k ≤ r k` and `Finset.kSubsets (Xseq k) k ⊆ C k (ε k)` for all `k : ℕ`. -/
theorem exists_antitone_infinite_kSubsets_subset_iic {X : Type*} [Infinite X] (r : ℕ → ℕ)
    (C : ℕ → ℕ → Set (Finset X))
    (hC : ∀ k, Finset.kSubsets (Set.univ : Set X) k = ⋃ j ∈ Set.Iic (r k), C k j) :
    ∃ (Xseq : ℕ → Set X) (ε : ℕ → ℕ),
      Antitone Xseq ∧ (∀ k, (Xseq k).Infinite) ∧ (∀ k, ε k ≤ r k) ∧
        ∀ k, Finset.kSubsets (Xseq k) k ⊆ C k (ε k) := by
  have : ∀ k, Finite (Set.Iic (r k)) := fun k ↦ (Set.finite_Iic (r k)).to_subtype
  have hcov : ∀ k, Finset.kSubsets (Set.univ : Set X) k ⊆ ⋃ j : Set.Iic (r k), C k j.1 :=
    fun k ↦ by rw [hC k, Set.biUnion_eq_iUnion]
  obtain ⟨Xseq, ε, -, hanti, hinf, hsub⟩ :=
    Finset.exists_antitone_infinite_kSubsets_subset (Set.infinite_univ (α := X))
      (fun k (j : Set.Iic (r k)) ↦ C k j.1) hcov
  exact ⟨Xseq, fun k ↦ (ε k).1, hanti, hinf, fun k ↦ Set.mem_Iic.mp (ε k).2, hsub⟩

/-! ### Section 4: Unboundedness of Disjoint Set-Partition Representations -/

private lemma two_slots_sum_and_multinomial {h d : ℕ} (hh : 2 ≤ h) :
    ((∑ i : Fin h, if i.1 = 0 ∨ i.1 = 1 then d else 0) = 2 * d) ∧
      (2 * d).choose d ≤
        Nat.multinomial Finset.univ (fun i : Fin h ↦ if i.1 = 0 ∨ i.1 = 1 then d else 0) := by
  classical
  let f : Fin h → ℕ := fun i ↦ if i.1 = 0 ∨ i.1 = 1 then d else 0
  let i₀ : Fin h := ⟨0, by omega⟩
  let i₁ : Fin h := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun hEq ↦ by simpa [i₀, i₁] using congrArg Fin.val hEq
  let u₀ : Finset (Fin h) := Finset.univ.erase i₀
  have hi₁u₀ : i₁ ∈ u₀ := Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
  let u₁ : Finset (Fin h) := u₀.erase i₁
  have hf_zero : ∀ i ∈ u₁, f i = 0 := by
    intro i hi
    obtain ⟨hi₁, hi₀⟩ := Finset.mem_erase.mp hi
    obtain ⟨hi₀', -⟩ := Finset.mem_erase.mp hi₀
    have h0 : i.1 ≠ 0 := fun hEq ↦ hi₀' (Fin.ext hEq)
    have h1 : i.1 ≠ 1 := fun hEq ↦ hi₁ (Fin.ext hEq)
    simp [f, h0, h1]
  have hf₀ : f i₀ = d := by simp [f, i₀]
  have hf₁ : f i₁ = d := by simp [f, i₁]
  have hsum_u₁ : ∑ i ∈ u₁, f i = 0 := Finset.sum_eq_zero hf_zero
  have hsum_u₀ : ∑ i ∈ u₀, f i = d := by
    rw [← Finset.insert_erase hi₁u₀, Finset.sum_insert (Finset.notMem_erase i₁ u₀), hf₁, hsum_u₁,
      Nat.add_zero]
  have hsum_univ : ∑ i ∈ Finset.univ, f i = 2 * d := by
    rw [← Finset.insert_erase (Finset.mem_univ i₀),
      Finset.sum_insert (Finset.notMem_erase i₀ Finset.univ)]
    change f i₀ + ∑ i ∈ u₀, f i = 2 * d
    rw [hf₀, hsum_u₀]
    omega
  refine ⟨hsum_univ, ?_⟩
  have hmult_univ : Nat.multinomial Finset.univ f =
      (2 * d).choose d * Nat.multinomial u₀ f := by
    rw [← Finset.insert_erase (Finset.mem_univ i₀),
      Nat.multinomial_insert (Finset.notMem_erase i₀ Finset.univ)]
    change (f i₀ + ∑ i ∈ u₀, f i).choose (f i₀) * Nat.multinomial u₀ f = _
    rw [hf₀, hsum_u₀, show d + d = 2 * d by omega]
  change (2 * d).choose d ≤ Nat.multinomial Finset.univ f
  rw [hmult_univ]
  exact Nat.le_mul_of_pos_right _ (Nat.multinomial_pos u₀ f)

/-- Natural-number unboundedness of `setBasisRepFunc`: if `2 ≤ h`, `X` is infinite,
`𝒜 : Set (Finset X)` is a family of finite subsets of `X`, and `W : Set ℕ+` is an infinite set of
positive integers such that for every `m ∈ W` all but finitely many `m`-element subsets of `X`
satisfy `1 ≤ setBasisRepFunc 𝒜 h S`, then for every `n : ℕ` there exists `S : Finset X` with
`n ≤ setBasisRepFunc 𝒜 h S`. -/
theorem exists_finset_nat_le_setBasisRepFunc {X : Type*} [Infinite X] {h : ℕ} (hh : 2 ≤ h)
    (𝒜 : Set (Finset X)) {W : Set ℕ+} (hWinf : W.Infinite)
    (hW : ∀ m ∈ W,
      {S ∈ Finset.kSubsets (Set.univ : Set X) (m : ℕ) | setBasisRepFunc 𝒜 h S < 1}.Finite)
    (n : ℕ) :
    ∃ S : Finset X, n ≤ setBasisRepFunc 𝒜 h S := by
  classical
  let C : ℕ → ℕ → Set (Finset X) := fun k j ↦
    if j = 1 then Finset.kSubsets Set.univ k ∩ 𝒜 else Finset.kSubsets Set.univ k \ 𝒜
  have hC : ∀ k, Finset.kSubsets (Set.univ : Set X) k = ⋃ j ∈ Set.Iic 1, C k j := by
    intro k
    ext S
    simp only [Set.mem_iUnion, Set.mem_Iic, C]
    refine ⟨fun hS ↦ ?_, ?_⟩
    · by_cases hS𝒜 : S ∈ 𝒜
      · exact ⟨1, le_rfl, by simp [hS, hS𝒜]⟩
      · exact ⟨0, Nat.zero_le 1, by simp [hS, hS𝒜]⟩
    · rintro ⟨j, -, hj⟩
      split_ifs at hj <;> exact hj.1
  obtain ⟨Xseq, ε, hanti, hXinf, -, hXsub⟩ :=
    exists_antitone_infinite_kSubsets_subset_iic (fun _ ↦ 1) C hC
  have h_hom : ∀ {d k : ℕ}, k ≤ d →
      (∃ B : Finset X, (B : Set X) ⊆ Xseq d ∧ B.card = k ∧ B ∈ 𝒜) →
        Finset.kSubsets (Xseq d) k ⊆ 𝒜 := by
    rintro d k hkd ⟨B, hBX, hBcard, hB𝒜⟩
    have hsub : Finset.kSubsets (Xseq d) k ⊆ C k (ε k) :=
      Finset.kSubsets_antitone_subset hanti hXsub hkd
    have hBC : B ∈ C k (ε k) := hsub (Finset.mem_kSubsets.mpr ⟨hBX, hBcard⟩)
    have hε1 : ε k = 1 := by
      by_contra hne
      have hBC' : B ∈ Finset.kSubsets Set.univ k \ 𝒜 := by simpa [C, hne] using hBC
      exact hBC'.2 hB𝒜
    exact hsub.trans (by simp [C, hε1])
  have hBlt : (Subtype.val ⁻¹' Set.Iio n : Set ℕ+).Finite :=
    (Set.finite_Iio n).preimage Subtype.val_injective.injOn
  obtain ⟨m, hmW, hmn⟩ := (hWinf.sdiff hBlt).nonempty
  let d : ℕ := (m : ℕ)
  have hd1 : 1 ≤ d := m.2
  have hnd : n ≤ d := not_lt.mp hmn
  have hkS_inf : (Finset.kSubsets (Xseq d) d).Infinite := Finset.infinite_kSubsets (hXinf d) hd1
  obtain ⟨S, hSX, hSgood⟩ := (hkS_inf.sdiff (hW m hmW)).nonempty
  obtain ⟨hSsubX, hScard⟩ := Finset.mem_kSubsets.mp hSX
  have hSuniv : S ∈ Finset.kSubsets (Set.univ : Set X) d :=
    Finset.mem_kSubsets.mpr ⟨Set.subset_univ _, hScard⟩
  have h1le : 1 ≤ setBasisRepFunc 𝒜 h S := by
    by_contra hlt
    exact hSgood ⟨hSuniv, not_le.mp hlt⟩
  obtain ⟨A, hA𝒜, hAdisj, hAunion⟩ := one_le_setBasisRepFunc_iff.mp h1le
  let k : Fin h → ℕ := fun i ↦ (A i).card
  have hAS : ∀ i, A i ⊆ S := fun i ↦
    Finset.coe_subset.mp (hAunion ▸ Set.subset_iUnion (fun j : Fin h ↦ (A j : Set X)) i)
  have hbiU : Finset.univ.biUnion A = S := by
    rw [← Finset.coe_inj, Finset.coe_biUnion]
    simpa using hAunion
  have hk_sum : ∑ i, k i = d := by
    have hpd : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin h)) : Set (Fin h)) A :=
      fun i _ j _ hij ↦ hAdisj hij
    rw [← hScard, ← hbiU, Finset.card_biUnion hpd]
  have hk_le : ∀ i, k i ≤ d := fun i ↦ hScard ▸ Finset.card_le_card (hAS i)
  have hk_hom : ∀ i, Finset.kSubsets (Xseq d) (k i) ⊆ 𝒜 := fun i ↦
    h_hom (hk_le i) ⟨A i, (Finset.coe_subset.mpr (hAS i)).trans hSsubX, rfl, hA𝒜 i⟩
  by_cases hlt : ∀ i, k i < d
  · refine ⟨S, hnd.trans ((le_multinomial_of_sum_eq_of_forall_lt hk_sum hd1 hlt).trans ?_)⟩
    refine multinomial_le_setBasisRepFunc (hk_sum.trans hScard.symm) fun i B hBS hBk ↦ ?_
    exact hk_hom i (Finset.mem_kSubsets.mpr ⟨(Finset.coe_subset.mpr hBS).trans hSsubX, hBk⟩)
  · push Not at hlt
    obtain ⟨j₀, hj₀⟩ := hlt
    have hkj₀ : k j₀ = d := le_antisymm (hk_le j₀) hj₀
    let j₁ : Fin h := if j₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj₁₀ : j₁ ≠ j₀ := by
      dsimp only [j₁]
      split_ifs with h0
      · intro hEq
        have hval : 1 = j₀.1 := congrArg Fin.val hEq
        omega
      · intro hEq
        exact h0 (congrArg Fin.val hEq).symm
    have hkj₁ : k j₁ = 0 := by
      have hpair : k j₀ + k j₁ ≤ ∑ i, k i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        exact Nat.add_le_add_left
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hj₁₀, Finset.mem_univ j₁⟩)) _
      omega
    have hd_sub : Finset.kSubsets (Xseq d) d ⊆ 𝒜 := hkj₀ ▸ hk_hom j₀
    have hempty_mem : (∅ : Finset X) ∈ 𝒜 := (hkj₁ ▸ hk_hom j₁) (by simp)
    obtain ⟨S', hS'⟩ := Finset.nonempty_kSubsets (hXinf d) (2 * d)
    obtain ⟨hS'subX, hS'card⟩ := Finset.mem_kSubsets.mp hS'
    let k' : Fin h → ℕ := fun i ↦ if i.1 = 0 ∨ i.1 = 1 then d else 0
    obtain ⟨hsum_two, hcb_le⟩ := two_slots_sum_and_multinomial (d := d) hh
    have hk'_sum : ∑ i, k' i = S'.card := hsum_two.trans hS'card.symm
    have hmult' : Nat.multinomial Finset.univ k' ≤ setBasisRepFunc 𝒜 h S' := by
      refine multinomial_le_setBasisRepFunc hk'_sum fun i B hBS' hBk' ↦ ?_
      dsimp only [k'] at hBk'
      split_ifs at hBk'
      · exact hd_sub (Finset.mem_kSubsets.mpr ⟨(Finset.coe_subset.mpr hBS').trans hS'subX, hBk'⟩)
      · exact Finset.card_eq_zero.mp hBk' ▸ hempty_mem
    refine ⟨S', hnd.trans ((le_centralBinom_of_one_le hd1).trans ?_)⟩
    exact hcb_le.trans hmult'

/-- Unboundedness of `setBasisRepFunc` over all integers `n : ℤ`: if `2 ≤ h`, `X` is infinite,
`𝒜 : Set (Finset X)` is a family of finite subsets of `X`, and `W : Set ℕ+` is an infinite set of
positive integers such that for every `m ∈ W` all but finitely many `m`-element subsets of `X`
satisfy `1 ≤ setBasisRepFunc 𝒜 h S`, then for every `n : ℤ` there exists `S : Finset X` with
`n ≤ (setBasisRepFunc 𝒜 h S : ℤ)`. -/
theorem exists_finset_le_setBasisRepFunc {X : Type*} [Infinite X] {h : ℕ} (hh : 2 ≤ h)
    (𝒜 : Set (Finset X)) {W : Set ℕ+} (hWinf : W.Infinite)
    (hW : ∀ m ∈ W,
      {S ∈ Finset.kSubsets (Set.univ : Set X) (m : ℕ) | setBasisRepFunc 𝒜 h S < 1}.Finite)
    (n : ℤ) :
    ∃ S : Finset X, n ≤ (setBasisRepFunc 𝒜 h S : ℤ) := by
  rcases le_or_gt n 0 with hn | hn
  · exact ⟨∅, hn.trans (Nat.cast_nonneg _)⟩
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    obtain ⟨S, hS⟩ := exists_finset_nat_le_setBasisRepFunc hh 𝒜 hWinf hW m
    exact ⟨S, by exact_mod_cast hS⟩

/-! ### Sections 3–4: Unboundedness of Asymptotic Multiplicative Bases -/

/-- For every `2 ≤ h`, asymptotic multiplicative basis `B : Set ℕ+` of order `h`, and bound `M : ℕ`,
there exists a positive integer `n : ℕ+` with `M ≤ mulRepFunc B h n`. -/
theorem exists_le_mulRepFunc {B : Set ℕ+} {h : ℕ} (hh : 2 ≤ h) (hB : IsAsymptoticMulBasis B h)
    (M : ℕ) :
    ∃ n : ℕ+, M ≤ mulRepFunc B h n := by
  have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  have : Infinite ℕ+ := Infinite.of_injective (fun k : ℕ ↦ (⟨k + 1, Nat.succ_pos k⟩ : ℕ+))
    fun a b hEq ↦ by simpa using congrArg Subtype.val hEq
  let 𝒜 : Set (Finset {p : ℕ // p.Prime}) := squarefreeEquivPrimeFinset '' {b | b.1 ∈ B}
  obtain ⟨n₀, hn₀⟩ := isAsymptoticMulBasis_iff_exists_n₀.mp hB
  have hW : ∀ m ∈ (Set.univ : Set ℕ+),
      {S ∈ Finset.kSubsets (Set.univ : Set {p : ℕ // p.Prime}) (m : ℕ) |
        setBasisRepFunc 𝒜 h S < 1}.Finite := by
    intro m _
    refine (finite_primeFinsets_card_prod_lt (m : ℕ) (n₀ : ℕ)).subset fun S ⟨hSk, hSlt⟩ ↦ ?_
    refine ⟨(Finset.mem_kSubsets.mp hSk).2, not_le.mp fun hge ↦ ?_⟩
    let q : {q : ℕ+ // Squarefree (q : ℕ)} := squarefreeEquivPrimeFinset.symm S
    have hq_ge : n₀ ≤ q.1 := hge
    have h1le : 1 ≤ mulRepFunc B h q.1 := hn₀ q.1 hq_ge
    rw [mulRepFunc_squarefree_eq_setBasisRepFunc B h q,
      squarefreeEquivPrimeFinset.apply_symm_apply] at h1le
    exact not_lt_of_ge h1le hSlt
  obtain ⟨S, hS⟩ := exists_finset_nat_le_setBasisRepFunc hh 𝒜 Set.infinite_univ hW M
  refine ⟨(squarefreeEquivPrimeFinset.symm S).1, ?_⟩
  rwa [mulRepFunc_squarefree_eq_setBasisRepFunc B h (squarefreeEquivPrimeFinset.symm S),
    squarefreeEquivPrimeFinset.apply_symm_apply]

/-- For every `2 ≤ h`, the multiplicative representation function `mulRepFunc B h` of any
asymptotic multiplicative basis `B : Set ℕ+` of order `h` is not bounded above. -/
theorem not_bddAbove_range_mulRepFunc {B : Set ℕ+} {h : ℕ} (hh : 2 ≤ h)
    (hB : IsAsymptoticMulBasis B h) :
    ¬ BddAbove (Set.range (mulRepFunc B h)) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_le_mulRepFunc hh hB (M + 1)
  have hle : mulRepFunc B h n ≤ M := hM (Set.mem_range_self n)
  omega

/-- For every `2 ≤ h` and `B : Set ℕ+`, if the `ℕ∞`-valued `liminf` of `mulRepFunc B h` at infinity
is at least `1`, then its `ℕ∞`-valued `limsup` at infinity equals `⊤`. -/
theorem limsup_mulRepFunc_eq_top {B : Set ℕ+} {h : ℕ} (hh : 2 ≤ h)
    (hlim : (1 : ℕ∞) ≤ Filter.liminf (fun n : ℕ+ ↦ (mulRepFunc B h n : ℕ∞)) Filter.atTop) :
    Filter.limsup (fun n : ℕ+ ↦ (mulRepFunc B h n : ℕ∞)) Filter.atTop = ⊤ :=
  limsup_natCast_eq_top_iff.mpr
    (exists_le_mulRepFunc hh (isAsymptoticMulBasis_iff_one_le_liminf.mpr hlim))

/-! ### Order-`1` Sharpness Counterexample -/

/-- At order `1`, every positive integer `n : ℕ+` has a unique multiplicative representation in
`Set.univ`. -/
theorem mulRepFunc_univ_one (n : ℕ+) : mulRepFunc Set.univ 1 n = 1 := by
  have heq : mulRepSet Set.univ 1 n = {fun _ : Fin 1 ↦ n} := by
    ext b
    simp only [mem_mulRepSet, Set.mem_univ, implies_true, true_and, Fin.prod_univ_one,
      Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one]
  rw [mulRepFunc_def, heq, Set.ncard_singleton]

/-- `Set.univ` is a multiplicative basis of `ℕ+` of order `1`. -/
theorem isMulBasis_univ_one : IsMulBasis Set.univ 1 := by
  rw [isMulBasis_iff]
  intro n
  rw [mulRepFunc_univ_one]

/-- Sharpness of `2 ≤ h` in `not_bddAbove_range_mulRepFunc` and
`limsup_mulRepFunc_eq_top`: at `h = 1`, `B = Set.univ` has `liminf = 1`, `limsup = 1`, and
bounded range. -/
theorem limsup_mulRepFunc_univ_one :
    Filter.liminf (fun n : ℕ+ ↦ (mulRepFunc Set.univ 1 n : ℕ∞)) Filter.atTop = 1 ∧
      Filter.limsup (fun n : ℕ+ ↦ (mulRepFunc Set.univ 1 n : ℕ∞)) Filter.atTop = 1 ∧
      BddAbove (Set.range (mulRepFunc Set.univ 1)) := by
  refine ⟨?_, ?_, 1, ?_⟩
  · simp_rw [mulRepFunc_univ_one, Nat.cast_one]
    exact Filter.liminf_const (1 : ℕ∞)
  · simp_rw [mulRepFunc_univ_one, Nat.cast_one]
    exact Filter.limsup_const (1 : ℕ∞)
  · rintro _ ⟨n, rfl⟩
    rw [mulRepFunc_univ_one]

/-! ### Order-`2` Specialization (Erdős) and Intended-Domain Witnesses -/

/-- The multiplicative representation function `mulRepFunc B 2` of any asymptotic multiplicative
basis `B : Set ℕ+` of order `2` is not bounded above. -/
theorem not_bddAbove_range_mulRepFunc_two {B : Set ℕ+} (hB : IsAsymptoticMulBasis B 2) :
    ¬ BddAbove (Set.range (mulRepFunc B 2)) :=
  not_bddAbove_range_mulRepFunc le_rfl hB

/-- For any `B : Set ℕ+`, if the `ℕ∞`-valued `liminf` of `mulRepFunc B 2` at infinity is at least
`1`, then its `ℕ∞`-valued `limsup` at infinity equals `⊤`. -/
theorem limsup_mulRepFunc_two_eq_top {B : Set ℕ+}
    (hlim : (1 : ℕ∞) ≤ Filter.liminf (fun n : ℕ+ ↦ (mulRepFunc B 2 n : ℕ∞)) Filter.atTop) :
    Filter.limsup (fun n : ℕ+ ↦ (mulRepFunc B 2 n : ℕ∞)) Filter.atTop = ⊤ :=
  limsup_mulRepFunc_eq_top le_rfl hlim

/-- For every `1 ≤ h`, `Set.univ` is a multiplicative basis of `ℕ+` of order `h`. -/
theorem isMulBasis_univ {h : ℕ} (hh : 1 ≤ h) : IsMulBasis Set.univ h := by
  rw [isMulBasis_iff_forall_exists_prod]
  intro n
  let i₀ : Fin h := ⟨0, hh⟩
  refine ⟨fun i ↦ if i.1 = 0 then n else 1, fun _ ↦ Set.mem_univ _, ?_⟩
  rw [Finset.prod_eq_single i₀]
  · simp [i₀]
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun hEq ↦ hi (Fin.ext hEq)
    simp [hi0]
  · intro hi₀
    exact False.elim (hi₀ (Finset.mem_univ i₀))

/-- Non-vacuity witness for `2 ≤ h`: `mulRepFunc Set.univ h` has `ℕ∞`-valued `limsup` equal to `⊤`
at infinity. -/
theorem limsup_mulRepFunc_univ_eq_top {h : ℕ} (hh : 2 ≤ h) :
    Filter.limsup (fun n : ℕ+ ↦ (mulRepFunc Set.univ h n : ℕ∞)) Filter.atTop = ⊤ :=
  limsup_mulRepFunc_eq_top hh
    (isAsymptoticMulBasis_iff_one_le_liminf.mp (isMulBasis_univ (by omega)).isAsymptoticMulBasis)

end Papers.arxiv_2011_13513
