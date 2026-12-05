module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2011_08357.Superalgebra

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Superdifferential Operator Grading, Canonical Pairing, and Order Filtration

Formalizes homogeneous constant-coefficient differential operators `𝒟^k(V)`, the canonical
non-degenerate pairing `diffPairing` inducing `𝒟^k(V) ≃ₗ[ℂ] Module.Dual ℂ (𝒫^k(V))`, the
monomial basis of `𝒫𝒟(V)` decomposing it into bidegree components `𝒫^k(V) · 𝒟^l(V)`, the
isomorphism `𝒫𝒟^k(V) ≃ₗ[ℂ] Module.End ℂ (𝒫^k(V))`, the order filtration `⨁_{k=0}^d 𝒫𝒟^k(V)`,
Euler-commutation decomposition, multiplication compatibility, and `gosp(1|2n)`-supercommutator
closure from Sections 2 and 4 of Dene Lepine, *Explicit formulas for Eigenvalues of Capelli
operators for the Lie superalgebra `\frak{osp}(1|2n)`*
(`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- `constTerm`, `diffMonom`, `diffConstHomog`, `diffConstHomog_mul_mem`,
  `diffConstHomog_apply_homog_eq_smul`.
- `diffPairing`, `diffConstHomogToDual`, `diffConstHomogEquivDual`, `mulLeftOp`,
  `mulLeftOp_mem_polyDiffOp`.
- `monomDiffOp`, `linearIndependent_monomDiffOp`, `linearIndependent_diffMonom`,
  `span_monomDiffOp_eq_polyDiffOp`, `polyDiffBasis`, `polyDiffComponent`, `polyDiffHomog`,
  `polyDiffOrderLe`, `polyDiffHomogEquivEnd`, `eulerOp_comm_polyDiffComponent`,
  `mem_iSup_polyDiffHomog_of_comm_euler`, `polyDiffHomog_iSupIndep`.
- `polyDiffHomog_mul_mem_orderLe`, `polyDiffOrderLe_mul_mem`, `glAction_mem_polyDiffHomog_one`,
  `eulerOp_mem_polyDiffHomog_one`, `polyDiffHomog_mul_left_right`,
  `homogeneousPart_mem_polyDiffHomog`, `supercommutator_gospAction_mem_polyDiffHomog`,
  `mem_polyDiffInvariant_iff_on_homog`.

## Source correspondence

- `CdCalculation.tex` (`arXiv:2011.08357v1`), Section 2
  (lines 183, 194, 246–257, Eq. (2.4), Eq. (2.6)) and Section 4 (line 944).
-/

public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2011_08357

/-! ### Constant term, monomial differential operators, and `𝒟^k(V)` -/

section DiffConstGrading

private lemma units_smul_mem {M : Type*} [AddCommGroup M] [Module ℂ M]
    {S : Submodule ℂ M} {u : ℤˣ} {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rw [Units.smul_def]; exact zsmul_mem hx _

/-- Constant-term linear functional extracting the `(0, ∅)` coefficient of a superpolynomial. -/
noncomputable def constTerm (n : ℕ) : SuperPoly n →ₗ[ℂ] ℂ :=
  (superPolyBasis n).coord (0, ∅)

theorem constTerm_def (n : ℕ) : constTerm n = (superPolyBasis n).coord (0, ∅) := by rfl

@[simp, grind =] theorem constTerm_monom (n a : ℕ) (S : Finset (Fin (2 * n))) :
    constTerm n (monom n a S) = if a = 0 ∧ S = ∅ then 1 else 0 := by
  rw [constTerm_def, monom_def, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]; simp [Prod.mk.injEq]

@[simp, grind =] theorem constTerm_one (n : ℕ) : constTerm n 1 = 1 := by
  rw [← monom_zero_empty, constTerm_monom]; simp

private noncomputable def diffXList (n : ℕ) (L : List (Fin (2 * n))) :
    Module.End ℂ (SuperPoly n) :=
  L.foldr (fun i acc ↦ acc ∘ₗ derivX n i) 1

private lemma foldr_derivX_eq (n : ℕ) (D : Module.End ℂ (SuperPoly n))
    (L : List (Fin (2 * n))) :
    L.foldr (fun i acc ↦ acc ∘ₗ derivX n i) D = D ∘ₗ diffXList n L := by
  induction L with
  | nil => rw [List.foldr_nil, diffXList, List.foldr_nil, Module.End.one_eq_id, LinearMap.comp_id]
  | cons i t ih => simp only [List.foldr_cons, ih, diffXList, LinearMap.comp_assoc]

private lemma derivY_pow_comp_diffXList (n a : ℕ) (L : List (Fin (2 * n))) :
    (derivY n ^ a) ∘ₗ diffXList n L = diffXList n L ∘ₗ (derivY n ^ a) := by
  have h1 : derivY n ∘ₗ diffXList n L = diffXList n L ∘ₗ derivY n := by
    induction L with
    | nil => simp [diffXList, Module.End.one_eq_id]
    | cons i t ih =>
      simp only [diffXList, List.foldr_cons] at ih ⊢
      rw [← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, derivY_comp_derivX,
        ← LinearMap.comp_assoc]
  induction a with
  | zero => simp [Module.End.one_eq_id]
  | succ a ih =>
    rw [pow_succ, ← Module.End.mul_eq_comp, mul_assoc, Module.End.mul_eq_comp (derivY n), h1,
      ← Module.End.mul_eq_comp, ← mul_assoc, Module.End.mul_eq_comp (derivY n ^ a), ih,
      ← Module.End.mul_eq_comp, mul_assoc, Module.End.mul_eq_comp]

private lemma derivY_pow_monom (n a b : ℕ) (S : Finset (Fin (2 * n))) :
    (derivY n ^ a) (monom n b S) =
      if b < a then 0 else ((b.descFactorial a : ℕ) : ℂ) • monom n (b - a) S := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, mul_apply_eq_comp, derivY_monom]
    rcases b with _ | b
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        map_smul, ih b, Nat.add_lt_add_iff_right]
      split_ifs
      · simp
      · rw [smul_smul, ← Nat.cast_mul, ← Nat.succ_descFactorial_succ, Nat.succ_sub_succ]

private lemma diffXList_monom_of_not_subset (n b : ℕ) {L : List (Fin (2 * n))}
    {T : Finset (Fin (2 * n))} (h : ∃ i ∈ L, i ∉ T) :
    diffXList n L (monom n b T) = 0 := by
  induction L generalizing T with
  | nil => rcases h with ⟨_, hm, _⟩; simp at hm
  | cons i t ih =>
    change diffXList n t (derivX n i (monom n b T)) = 0
    by_cases hi : i ∈ T
    · rw [derivX_monom_of_mem hi, map_zsmul]
      obtain ⟨j, hjL, hjT⟩ := h
      rw [ih ⟨j, (List.mem_cons.mp hjL).resolve_left fun hji ↦ hjT (hji ▸ hi),
        fun hm ↦ hjT (Finset.mem_of_mem_erase hm)⟩, smul_zero]
    · rw [derivX_monom_of_notMem hi, map_zero]

private lemma diffXList_monom_of_pairwise (n b : ℕ) {L : List (Fin (2 * n))}
    (hpw : L.Pairwise (· < ·)) {T : Finset (Fin (2 * n))} (hsub : ∀ i ∈ L, i ∈ T) :
    ∃ c : ℤ, diffXList n L (monom n b T) = c • monom n b (T \ L.toFinset) := by
  induction L generalizing T with
  | nil => exact ⟨1, by simp [diffXList]⟩
  | cons i t ih =>
    rw [List.pairwise_cons] at hpw
    change ∃ c : ℤ, diffXList n t (derivX n i (monom n b T)) = _
    rw [derivX_monom_of_mem (hsub i (List.mem_cons_self ..)), map_zsmul]
    obtain ⟨c, hc⟩ := ih hpw.2 fun j hj ↦
      Finset.mem_erase.mpr ⟨(hpw.1 j hj).ne', hsub j (List.mem_cons_of_mem i hj)⟩
    refine ⟨((-1 : ℤˣ) ^ (T.filter (· < i)).card : ℤ) * c, ?_⟩
    have hsdiff : T.erase i \ t.toFinset = T \ (i :: t).toFinset := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
      tauto
    rw [hc, smul_smul, hsdiff]

private lemma diffXList_monom_self (n b : ℕ) {L : List (Fin (2 * n))} (hpw : L.Pairwise (· < ·)) :
    diffXList n L (monom n b L.toFinset) = monom n b ∅ := by
  induction L with
  | nil => simp [diffXList]
  | cons i t ih =>
    rw [List.pairwise_cons] at hpw
    have hfilt : (i :: t).toFinset.filter (· < i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x hx
      simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx
      rcases hx with rfl | hxt
      exacts [lt_irrefl _, not_lt.mpr (hpw.1 x hxt).le]
    have herase : (i :: t).toFinset.erase i = t.toFinset := by
      rw [List.toFinset_cons, Finset.erase_insert]
      exact fun hi ↦ lt_irrefl i (hpw.1 i (List.mem_toFinset.mp hi))
    change diffXList n t (derivX n i (monom n b (i :: t).toFinset)) = _
    rw [derivX_monom_of_mem (by simp), hfilt, herase]; simpa using ih hpw.2

private lemma derivX_comp_derivX_swap (n : ℕ) (i j : Fin (2 * n)) :
    derivX n i ∘ₗ derivX n j = -(derivX n j ∘ₗ derivX n i) :=
  eq_neg_of_add_eq_zero_left (derivX_comp_derivX_add n i j)

private lemma derivX_comp_diffXList_swap (n : ℕ) (i : Fin (2 * n)) (L : List (Fin (2 * n))) :
    derivX n i ∘ₗ diffXList n L = ((-1 : ℤ) ^ L.length) • (diffXList n L ∘ₗ derivX n i) := by
  induction L with
  | nil => simp [diffXList, Module.End.one_eq_id]
  | cons j t ih =>
    change derivX n i ∘ₗ (diffXList n t ∘ₗ derivX n j) = _
    rw [← LinearMap.comp_assoc, ih, LinearMap.smul_comp, LinearMap.comp_assoc,
      derivX_comp_derivX_swap n i j, LinearMap.comp_neg, smul_neg, ← LinearMap.comp_assoc,
      List.length_cons, pow_succ, mul_neg_one, neg_smul]; rfl

private lemma diffXList_comp_derivX_left (n : ℕ) (i : Fin (2 * n)) (L : List (Fin (2 * n)))
    (G : Module.End ℂ (SuperPoly n)) :
    diffXList n L ∘ₗ (derivX n i ∘ₗ G) =
      ((-1 : ℤ) ^ L.length) • (derivX n i ∘ₗ (diffXList n L ∘ₗ G)) := by
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, derivX_comp_diffXList_swap,
    LinearMap.smul_comp, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

private lemma derivX_comp_diffXList_of_mem (n : ℕ) {i : Fin (2 * n)} {L : List (Fin (2 * n))}
    (hi : i ∈ L) : derivX n i ∘ₗ diffXList n L = 0 := by
  have hself : derivX n i ∘ₗ derivX n i = 0 :=
    (smul_eq_zero.mp (by rw [two_smul ℂ]; exact derivX_comp_derivX_add n i i)).resolve_left
      (by norm_num)
  induction L with
  | nil => simp at hi
  | cons j t ih =>
    change derivX n i ∘ₗ (diffXList n t ∘ₗ derivX n j) = 0; rw [← LinearMap.comp_assoc]
    rcases List.mem_cons.mp hi with rfl | hit
    · rw [derivX_comp_diffXList_swap, LinearMap.smul_comp, LinearMap.comp_assoc, hself,
        LinearMap.comp_zero, smul_zero]
    · rw [ih hit, LinearMap.zero_comp]

private lemma derivX_comp_diffXList_insert (n : ℕ) {i : Fin (2 * n)} {L : List (Fin (2 * n))}
    (hpw : L.Pairwise (· < ·)) (hi : i ∉ L) :
    ∃ L' : List (Fin (2 * n)), L'.Pairwise (· < ·) ∧ L'.toFinset = insert i L.toFinset ∧
      ∃ c : ℤ, derivX n i ∘ₗ diffXList n L = c • diffXList n L' := by
  induction L with
  | nil =>
    exact ⟨[i], List.pairwise_singleton _ _, by simp, 1, by simp [diffXList, Module.End.one_eq_id]⟩
  | cons j t ih =>
    rw [List.pairwise_cons] at hpw
    rcases lt_or_gt_of_ne (fun (h : i = j) ↦ hi (h ▸ List.mem_cons_self ..)) with hlt | hgt
    · refine ⟨i :: j :: t, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr hpw⟩,
        by simp, (-1 : ℤ) ^ (j :: t).length, derivX_comp_diffXList_swap n i (j :: t)⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      exacts [hlt, hlt.trans (hpw.1 x hxt)]
    · obtain ⟨L₁, hL₁pw, hL₁set, c, hc⟩ := ih hpw.2 fun h ↦ hi (List.mem_cons_of_mem j h)
      refine ⟨j :: L₁, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hL₁pw⟩, ?_, c, ?_⟩
      · rcases Finset.mem_insert.mp (hL₁set ▸ List.mem_toFinset.mpr hx) with rfl | hxt
        exacts [hgt, hpw.1 x (List.mem_toFinset.mp hxt)]
      · rw [List.toFinset_cons, hL₁set, List.toFinset_cons, Finset.insert_comm]
      · change (derivX n i ∘ₗ diffXList n t) ∘ₗ derivX n j = _
        rw [hc, LinearMap.smul_comp]; rfl

private lemma sort_pairwise_lt (n : ℕ) (S : Finset (Fin (2 * n))) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

private lemma sort_toFinset_eq (n : ℕ) (S : Finset (Fin (2 * n))) :
    (S.sort (· ≤ ·)).toFinset = S := by ext i; simp

/-- Monomial constant-coefficient superdifferential operator `∂_y^a ∂_{i_r} ⋯ ∂_{i_1}` for
`S = {i_1 < ⋯ < i_r}`, applying `derivX n i_1` innermost and `derivY n ^ a` outermost. -/
noncomputable def diffMonom (n a : ℕ) (S : Finset (Fin (2 * n))) :
    Module.End ℂ (SuperPoly n) :=
  (S.sort (· ≤ ·)).foldr (fun i acc ↦ acc ∘ₗ derivX n i) (derivY n ^ a)

theorem diffMonom_def (n a : ℕ) (S : Finset (Fin (2 * n))) :
    diffMonom n a S = (S.sort (· ≤ ·)).foldr (fun i acc ↦ acc ∘ₗ derivX n i) (derivY n ^ a) := by
  rfl

private lemma diffMonom_eq_pow_comp_diffXList (n a : ℕ) (S : Finset (Fin (2 * n))) :
    diffMonom n a S = (derivY n ^ a) ∘ₗ diffXList n (S.sort (· ≤ ·)) :=
  foldr_derivX_eq n (derivY n ^ a) (S.sort (· ≤ ·))

@[simp, grind =] theorem diffMonom_zero_empty (n : ℕ) : diffMonom n 0 ∅ = 1 := by
  simp [diffMonom_def]

@[simp, grind =] theorem diffMonom_one_empty (n : ℕ) : diffMonom n 1 ∅ = derivY n := by
  simp [diffMonom_def]

@[simp, grind =] theorem diffMonom_zero_singleton (n : ℕ) (i : Fin (2 * n)) :
    diffMonom n 0 {i} = derivX n i := by simp [diffMonom_def, Module.End.one_eq_id]

theorem diffMonom_monom_eq_zero_of_lt {n a b : ℕ} {S T : Finset (Fin (2 * n))} (h : b < a) :
    diffMonom n a S (monom n b T) = 0 := by
  rw [diffMonom_eq_pow_comp_diffXList, derivY_pow_comp_diffXList, LinearMap.comp_apply,
    derivY_pow_monom, ite_eq_left_iff.mpr fun hn ↦ absurd h hn, map_zero]

theorem diffMonom_monom_eq_zero_of_not_subset {n a b : ℕ} {S T : Finset (Fin (2 * n))}
    (h : ¬ S ⊆ T) : diffMonom n a S (monom n b T) = 0 := by
  rw [diffMonom_eq_pow_comp_diffXList, LinearMap.comp_apply]
  obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp h
  rw [diffXList_monom_of_not_subset n b ⟨i, (Finset.mem_sort _).mpr hiS, hiT⟩, map_zero]

theorem diffMonom_monom_self (n a : ℕ) (S : Finset (Fin (2 * n))) :
    diffMonom n a S (monom n a S) = (a.factorial : ℂ) • monom n 0 ∅ := by
  rw [diffMonom_eq_pow_comp_diffXList, LinearMap.comp_apply]
  have hself := diffXList_monom_self n a (sort_pairwise_lt n S)
  rw [sort_toFinset_eq] at hself; rw [hself, derivY_pow_monom]; simp [Nat.descFactorial_self]

theorem diffMonom_monom_eq_zero_of_deg_lt {n a b : ℕ} {S T : Finset (Fin (2 * n))}
    (h : b + T.card < a + S.card) : diffMonom n a S (monom n b T) = 0 := by
  by_cases hba : b < a
  · exact diffMonom_monom_eq_zero_of_lt hba
  · exact diffMonom_monom_eq_zero_of_not_subset fun hST ↦ by have := Finset.card_le_card hST; omega

theorem diffMonom_monom_of_eq_deg {n a b : ℕ} {S T : Finset (Fin (2 * n))}
    (h : a + S.card = b + T.card) :
    diffMonom n a S (monom n b T) =
      if a = b ∧ S = T then (a.factorial : ℂ) • monom n 0 ∅ else 0 := by
  split_ifs with heq
  · rcases heq with ⟨rfl, rfl⟩; exact diffMonom_monom_self n a S
  · by_cases hba : b < a
    · exact diffMonom_monom_eq_zero_of_lt hba
    · refine diffMonom_monom_eq_zero_of_not_subset fun hST ↦ heq ?_
      have := Finset.card_le_card hST
      exact ⟨by omega, Finset.eq_of_subset_of_card_le hST (by omega)⟩

theorem diffMonom_monom_mem_homog {n a b : ℕ} {S T : Finset (Fin (2 * n))}
    (h : a + S.card ≤ b + T.card) :
    diffMonom n a S (monom n b T) ∈ superPolyHomog n (b + T.card - (a + S.card)) := by
  by_cases hST : S ⊆ T
  · by_cases hba : b < a
    · rw [diffMonom_monom_eq_zero_of_lt hba]; exact zero_mem _
    · rw [diffMonom_eq_pow_comp_diffXList, LinearMap.comp_apply]
      obtain ⟨c, hc⟩ := diffXList_monom_of_pairwise n b (sort_pairwise_lt n S) fun i hi ↦
        hST ((Finset.mem_sort _).mp hi)
      rw [hc, sort_toFinset_eq, map_zsmul, derivY_pow_monom,
        ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hba]
      have hdeg : b - a + (T \ S).card = b + T.card - (a + S.card) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST]
        have := Finset.card_le_card hST; omega
      exact zsmul_mem (Submodule.smul_mem _ _ (hdeg ▸ monom_mem_superPolyHomog n (b - a) (T \ S))) _
  · rw [diffMonom_monom_eq_zero_of_not_subset hST]; exact zero_mem _

theorem isHomogeneous_diffMonom (n a : ℕ) (S : Finset (Fin (2 * n))) :
    TauCeti.LinearMap.IsHomogeneous (diffMonom n a S)
      (superPolyParityGrading n) (superPolyParityGrading n) (S.card : ZMod 2) := by
  have hY : TauCeti.LinearMap.IsHomogeneous (derivY n ^ a)
      (superPolyParityGrading n) (superPolyParityGrading n) 0 := by
    induction a with
    | zero => rw [pow_zero, Module.End.one_eq_id]; exact TauCeti.LinearMap.isHomogeneous_id _
    | succ a ih =>
      rw [pow_succ, Module.End.mul_eq_comp]
      simpa using ih.comp (isSuperderivation_derivY n).isHomogeneous
  have hX (L : List (Fin (2 * n))) : TauCeti.LinearMap.IsHomogeneous (diffXList n L)
      (superPolyParityGrading n) (superPolyParityGrading n) (L.length : ZMod 2) := by
    induction L with
    | nil =>
      rw [diffXList, List.foldr_nil, Module.End.one_eq_id, List.length_nil, Nat.cast_zero]
      exact TauCeti.LinearMap.isHomogeneous_id _
    | cons i t ih =>
      simpa [diffXList, add_comm] using ih.comp (isSuperderivation_derivX n i).isHomogeneous
  rw [diffMonom_eq_pow_comp_diffXList]
  have hXS := hX (S.sort (· ≤ ·)); rw [Finset.length_sort] at hXS; simpa using hY.comp hXS

theorem diffMonom_mem_diffConst (n a : ℕ) (S : Finset (Fin (2 * n))) :
    diffMonom n a S ∈ DiffConst n := by
  have hX (L : List (Fin (2 * n))) : diffXList n L ∈ DiffConst n := by
    induction L with
    | nil => exact one_mem _
    | cons i t ih => exact mul_mem ih (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  rw [diffMonom_eq_pow_comp_diffXList, ← Module.End.mul_eq_comp]
  exact mul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) a) (hX _)

/-- Homogeneous degree-`k` subspace `𝒟^k(V)` of constant-coefficient differential operators. -/
noncomputable def diffConstHomog (n k : ℕ) : Submodule ℂ (Module.End ℂ (SuperPoly n)) :=
  Submodule.span ℂ
    (Set.range fun q : {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k} ↦
      diffMonom n q.1.1 q.1.2)

theorem diffConstHomog_def (n k : ℕ) :
    diffConstHomog n k = Submodule.span ℂ
      (Set.range fun q : {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k} ↦
        diffMonom n q.1.1 q.1.2) := by rfl

theorem diffMonom_mem_diffConstHomog (n a : ℕ) (S : Finset (Fin (2 * n))) :
    diffMonom n a S ∈ diffConstHomog n (a + S.card) :=
  Submodule.subset_span ⟨⟨(a, S), rfl⟩, rfl⟩

theorem derivY_mem_diffConstHomog_one (n : ℕ) : derivY n ∈ diffConstHomog n 1 := by
  simpa only [diffMonom_one_empty, Finset.card_empty, add_zero] using
    diffMonom_mem_diffConstHomog n 1 ∅

theorem derivX_mem_diffConstHomog_one (n : ℕ) (i : Fin (2 * n)) :
    derivX n i ∈ diffConstHomog n 1 := by
  simpa only [diffMonom_zero_singleton, Finset.card_singleton, zero_add] using
    diffMonom_mem_diffConstHomog n 0 {i}

theorem diffConstHomog_le_diffConst (n k : ℕ) :
    (diffConstHomog n k : Set (Module.End ℂ (SuperPoly n))) ⊆ DiffConst n := by
  change diffConstHomog n k ≤ (DiffConst n).toSubmodule
  rw [diffConstHomog_def, Submodule.span_le]
  rintro _ ⟨⟨⟨a, S⟩, _⟩, rfl⟩; exact diffMonom_mem_diffConst n a S

private lemma derivY_comp_diffMonom (n a : ℕ) (S : Finset (Fin (2 * n))) :
    derivY n ∘ₗ diffMonom n a S = diffMonom n (a + 1) S := by
  rw [diffMonom_eq_pow_comp_diffXList, diffMonom_eq_pow_comp_diffXList, ← LinearMap.comp_assoc,
    ← Module.End.mul_eq_comp (derivY n), ← pow_succ']

private lemma derivX_comp_diffMonom_eq (n a : ℕ) (i : Fin (2 * n)) (S : Finset (Fin (2 * n))) :
    (i ∈ S → derivX n i ∘ₗ diffMonom n a S = 0) ∧
    (i ∉ S → ∃ c : ℤ, derivX n i ∘ₗ diffMonom n a S = c • diffMonom n a (insert i S)) := by
  have hyx : derivX n i ∘ₗ (derivY n ^ a) = (derivY n ^ a) ∘ₗ derivX n i := by
    simpa [diffXList, Module.End.one_eq_id] using (derivY_pow_comp_diffXList n a [i]).symm
  have hcomm : derivX n i ∘ₗ diffMonom n a S =
      (derivY n ^ a) ∘ₗ (derivX n i ∘ₗ diffXList n (S.sort (· ≤ ·))) := by
    rw [diffMonom_eq_pow_comp_diffXList, ← LinearMap.comp_assoc, hyx, LinearMap.comp_assoc]
  refine ⟨fun hi ↦ by
    rw [hcomm, derivX_comp_diffXList_of_mem n ((Finset.mem_sort _).mpr hi), LinearMap.comp_zero],
    fun hi ↦ ?_⟩
  obtain ⟨L', hL'pw, hL'set, c, hc⟩ :=
    derivX_comp_diffXList_insert n (sort_pairwise_lt n S) (by simpa)
  have h2 := sort_pairwise_lt n (insert i S)
  have hL'eq : L' = (insert i S).sort (· ≤ ·) :=
    ((List.perm_ext_iff_of_nodup (hL'pw.imp ne_of_lt) (h2.imp ne_of_lt)).mpr fun x ↦ by
      have hs : L'.toFinset = ((insert i S).sort (· ≤ ·)).toFinset := by
        rw [hL'set, sort_toFinset_eq, sort_toFinset_eq]
      simpa using Finset.ext_iff.mp hs x).eq_of_pairwise
        (fun _ _ _ _ ↦ le_antisymm) (hL'pw.imp le_of_lt) (h2.imp le_of_lt)
  exact ⟨c, by rw [hcomm, hc, hL'eq, LinearMap.comp_smul, diffMonom_eq_pow_comp_diffXList]⟩

private lemma coordDeriv_comp_diffConstHomog_mem {n k : ℕ} (c : Fin (2 * n + 1))
    {D : Module.End ℂ (SuperPoly n)} (hD : D ∈ diffConstHomog n k) :
    coordDeriv n c ∘ₗ D ∈ diffConstHomog n (k + 1) := by
  refine (Submodule.span_le.mpr ?_ :
    diffConstHomog n k ≤ (diffConstHomog n (k + 1)).comap (LinearMap.mulLeft ℂ (coordDeriv n c))) hD
  rintro _ ⟨⟨⟨a, S⟩, hdeg⟩, rfl⟩; dsimp only at hdeg ⊢
  change coordDeriv n c ∘ₗ diffMonom n a S ∈ diffConstHomog n (k + 1)
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨i, rfl⟩
  · rw [coordDeriv_zero, derivY_comp_diffMonom]
    exact (show a + 1 + S.card = k + 1 by omega) ▸ diffMonom_mem_diffConstHomog n (a + 1) S
  · rw [coordDeriv_succ]
    by_cases hi : i ∈ S
    · rw [(derivX_comp_diffMonom_eq n a i S).1 hi]; exact zero_mem _
    · obtain ⟨s, hs⟩ := (derivX_comp_diffMonom_eq n a i S).2 hi; rw [hs]
      have hdeg' : a + (insert i S).card = k + 1 := by rw [Finset.card_insert_of_notMem hi]; omega
      exact zsmul_mem (hdeg' ▸ diffMonom_mem_diffConstHomog n a (insert i S)) _

private lemma diffConstHomog_comp_of_step {n : ℕ}
    (P : ℕ → Submodule ℂ (Module.End ℂ (SuperPoly n))) {G : Module.End ℂ (SuperPoly n)}
    (h0 : G ∈ P 0) (hstep : ∀ r α {H}, H ∈ P r → coordDeriv n α ∘ₗ H ∈ P (r + 1))
    {r : ℕ} {D : Module.End ℂ (SuperPoly n)} (hD : D ∈ diffConstHomog n r) :
    D ∘ₗ G ∈ P r := by
  refine (Submodule.span_le.mpr ?_ :
    diffConstHomog n r ≤ (P r).comap (LinearMap.mulRight ℂ G)) hD
  rintro _ ⟨⟨⟨a, S⟩, hdeg⟩, rfl⟩; dsimp only at hdeg ⊢
  change diffMonom n a S ∘ₗ G ∈ P r
  rw [diffMonom_eq_pow_comp_diffXList, LinearMap.comp_assoc]
  have hX (L : List (Fin (2 * n))) : diffXList n L ∘ₗ G ∈ P L.length := by
    induction L with
    | nil => simpa [diffXList, Module.End.one_eq_id] using h0
    | cons i t ih =>
      change diffXList n t ∘ₗ (derivX n i ∘ₗ G) ∈ P (t.length + 1)
      rw [diffXList_comp_derivX_left]; exact zsmul_mem (hstep t.length i.succ ih) _
  have hX' := hX (S.sort (· ≤ ·)); rw [Finset.length_sort] at hX'
  have hY (m : ℕ) : (derivY n ^ m) ∘ₗ (diffXList n (S.sort (· ≤ ·)) ∘ₗ G) ∈ P (m + S.card) := by
    induction m with
    | zero => simpa [Module.End.one_eq_id] using hX'
    | succ m ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]
      exact (show m + S.card + 1 = m + 1 + S.card by omega) ▸ hstep _ 0 ih
  exact hdeg ▸ hY a

theorem diffConstHomog_mul_mem {n k l : ℕ} {D₁ D₂ : Module.End ℂ (SuperPoly n)}
    (h₁ : D₁ ∈ diffConstHomog n k) (h₂ : D₂ ∈ diffConstHomog n l) :
    D₁ * D₂ ∈ diffConstHomog n (k + l) :=
  diffConstHomog_comp_of_step (fun r ↦ diffConstHomog n (r + l)) (by simpa using h₂)
    (fun r α _ hH ↦ (show r + l + 1 = r + 1 + l by omega) ▸
      coordDeriv_comp_diffConstHomog_mem α hH) h₁

theorem diffConstHomog_mapsTo_homog_sub {n k m : ℕ} {D : Module.End ℂ (SuperPoly n)}
    (hD : D ∈ diffConstHomog n k) (hkm : k ≤ m) :
    Set.MapsTo D (superPolyHomog n m) (superPolyHomog n (m - k)) := by
  intro p hp
  refine (Submodule.span_le.mpr ?_ :
    diffConstHomog n k ≤ (superPolyHomog n (m - k)).comap (LinearMap.applyₗ p)) hD
  rintro _ ⟨⟨⟨a, S⟩, hdeg⟩, rfl⟩; dsimp only at hdeg ⊢
  refine (Submodule.span_le.mpr ?_ :
    superPolyHomog n m ≤ (superPolyHomog n (m - k)).comap (diffMonom n a S)) hp
  rintro _ ⟨⟨⟨b, T⟩, hdeg'⟩, rfl⟩; dsimp only at hdeg' ⊢
  change diffMonom n a S (monom n b T) ∈ superPolyHomog n (m - k)
  rw [← hdeg, ← hdeg']; exact diffMonom_monom_mem_homog (by omega)

theorem diffConstHomog_apply_homog_eq_zero_of_lt {n k m : ℕ} {D : Module.End ℂ (SuperPoly n)}
    (hD : D ∈ diffConstHomog n k) {p : SuperPoly n} (hp : p ∈ superPolyHomog n m)
    (hmk : m < k) : D p = 0 := by
  refine (Submodule.span_le.mpr ?_ :
    diffConstHomog n k ≤ LinearMap.ker (LinearMap.applyₗ p)) hD
  rintro _ ⟨⟨⟨a, S⟩, hdeg⟩, rfl⟩; dsimp only at hdeg ⊢
  refine (Submodule.span_le.mpr ?_ : superPolyHomog n m ≤ LinearMap.ker (diffMonom n a S)) hp
  rintro _ ⟨⟨⟨b, T⟩, hdeg'⟩, rfl⟩; dsimp only at hdeg' ⊢
  exact diffMonom_monom_eq_zero_of_deg_lt (by omega)

theorem diffConstHomog_apply_homog_eq_smul {n k : ℕ} {D : Module.End ℂ (SuperPoly n)}
    (hD : D ∈ diffConstHomog n k) {p : SuperPoly n} (hp : p ∈ superPolyHomog n k) :
    D p = constTerm n (D p) • monom n 0 ∅ := by
  have hu : D p ∈ superPolyHomog n 0 := by
    simpa [Nat.sub_self] using diffConstHomog_mapsTo_homog_sub hD le_rfl hp
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, add_smul, ← hx, ← hy])
    (fun c _ _ hx ↦ by rw [map_smul, smul_eq_mul, mul_smul, ← hx]) hu
  rintro _ ⟨⟨⟨a, S⟩, hdeg⟩, rfl⟩; dsimp only at hdeg ⊢
  obtain rfl : a = 0 := by omega
  obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [← monom_def]; simp

end DiffConstGrading

/-! ### Canonical duality pairing `diffPairing` and `𝒟^k(V) ≃ₗ[ℂ] 𝒫^k(V)^*` -/

section CanonicalPairing

/-- Canonical pairing `(D, p) ↦ constTerm (D p)` between differential operators and polynomials. -/
noncomputable def diffPairing (n : ℕ) :
    Module.End ℂ (SuperPoly n) →ₗ[ℂ] SuperPoly n →ₗ[ℂ] ℂ where
  toFun D := (constTerm n).comp D
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

theorem diffPairing_def (n : ℕ) (D : Module.End ℂ (SuperPoly n)) :
    diffPairing n D = (constTerm n).comp D := by rfl

@[simp, grind =] theorem diffPairing_apply (n : ℕ) (D : Module.End ℂ (SuperPoly n))
    (p : SuperPoly n) : diffPairing n D p = constTerm n (D p) := by rfl

theorem diffPairing_diffMonom_monom {n a b : ℕ} {S T : Finset (Fin (2 * n))}
    (h : a + S.card = b + T.card) :
    diffPairing n (diffMonom n a S) (monom n b T) =
      if a = b ∧ S = T then (a.factorial : ℂ) else 0 := by
  rw [diffPairing_apply, diffMonom_monom_of_eq_deg h]; split_ifs <;> simp

private lemma finite_homog_idx (n k : ℕ) :
    Finite {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k} :=
  Finite.of_injective (fun q ↦ ((⟨q.1.1, by have := q.2; omega⟩ : Fin (k + 1)), q.1.2))
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h; exact Subtype.ext (Prod.ext h.1 h.2)

/-- Canonical linear map `𝒟^k(V) →ₗ[ℂ] Module.Dual ℂ (𝒫^k(V))` induced by `diffPairing`. -/
noncomputable def diffConstHomogToDual (n k : ℕ) :
    diffConstHomog n k →ₗ[ℂ] Module.Dual ℂ (superPolyHomog n k) where
  toFun D := (diffPairing n D.1).comp (superPolyHomog n k).subtype
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

@[simp, grind =] theorem diffConstHomogToDual_apply (n k : ℕ) (D : diffConstHomog n k)
    (p : superPolyHomog n k) :
    diffConstHomogToDual n k D p = diffPairing n D.1 p.1 := by rfl

private theorem diffConstHomogToDual_bijective (n k : ℕ) :
    Function.Bijective (diffConstHomogToDual n k) := by
  classical
  have : Finite {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k} := finite_homog_idx n k
  let _ : Fintype {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k} := Fintype.ofFinite _
  let inv (φ : Module.Dual ℂ (superPolyHomog n k)) : diffConstHomog n k :=
    ⟨∑ q : {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k},
      (φ (superPolyHomogBasis n k q) * (q.1.1.factorial : ℂ)⁻¹) • diffMonom n q.1.1 q.1.2,
      Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun ⟨D, hD⟩ ↦ Subtype.ext ?_, fun φ ↦ ?_⟩
  · simp only [inv, diffConstHomogToDual_apply, coe_superPolyHomogBasis]
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by
        simp only [map_add, LinearMap.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
        rw [hx, hy])
      (fun c _ _ hx ↦ by
        conv_rhs => rw [← hx, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc, smul_smul]) hD
    rintro _ ⟨q₀, rfl⟩
    rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ by
      rw [diffPairing_diffMonom_monom (q₀.2.trans q.2.symm),
        ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (Subtype.ext (Prod.ext h1 h2)) hq.symm,
        zero_mul, zero_smul]) (fun hn ↦ absurd (Finset.mem_univ q₀) hn),
      diffPairing_diffMonom_monom rfl, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨rfl, rfl⟩ hn,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
  · refine (superPolyHomogBasis n k).ext fun q₀ ↦ ?_
    rw [diffConstHomogToDual_apply, coe_superPolyHomogBasis]
    simp only [inv, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ by
      rw [diffPairing_diffMonom_monom (q.2.trans q₀.2.symm),
        ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (Subtype.ext (Prod.ext h1 h2)) hq, mul_zero])
      (fun hn ↦ absurd (Finset.mem_univ q₀) hn), diffPairing_diffMonom_monom rfl,
      ite_eq_left_iff.mpr fun hn ↦ absurd ⟨rfl, rfl⟩ hn, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_one]

/-- Canonical `ℂ`-linear isomorphism `𝒟^k(V) ≃ₗ[ℂ] Module.Dual ℂ (𝒫^k(V))`. -/
noncomputable def diffConstHomogEquivDual (n k : ℕ) :
    diffConstHomog n k ≃ₗ[ℂ] Module.Dual ℂ (superPolyHomog n k) :=
  LinearEquiv.ofBijective (diffConstHomogToDual n k) (diffConstHomogToDual_bijective n k)

@[simp, grind =] theorem diffConstHomogEquivDual_apply (n k : ℕ) (D : diffConstHomog n k)
    (p : superPolyHomog n k) :
    diffConstHomogEquivDual n k D p = diffPairing n D.1 p.1 := by rfl

/-- Left multiplication operator `p ↦ (q ↦ p * q)` on `SuperPoly n`. -/
noncomputable def mulLeftOp (n : ℕ) : SuperPoly n →ₗ[ℂ] Module.End ℂ (SuperPoly n) :=
  LinearMap.mul ℂ (SuperPoly n)

theorem mulLeftOp_def (n : ℕ) : mulLeftOp n = LinearMap.mul ℂ (SuperPoly n) := by rfl

@[simp, grind =] theorem mulLeftOp_apply (n : ℕ) (p q : SuperPoly n) :
    mulLeftOp n p q = p * q := by rfl

private lemma mulLeftOp_one (n : ℕ) : mulLeftOp n 1 = 1 := LinearMap.ext fun _ ↦ one_mul _
private lemma mulLeftOp_mul (n : ℕ) (p q : SuperPoly n) :
    mulLeftOp n (p * q) = mulLeftOp n p ∘ₗ mulLeftOp n q := LinearMap.ext fun _ ↦ mul_assoc p q _
private lemma mulLeftOp_genY (n : ℕ) : mulLeftOp n (genY n) = mulY n :=
  LinearMap.ext fun _ ↦ (mulY_apply n _).symm
private lemma mulLeftOp_genX (n : ℕ) (i : Fin (2 * n)) : mulLeftOp n (genX n i) = mulX n i :=
  LinearMap.ext fun _ ↦ (mulX_apply n i _).symm

theorem mulLeftOp_mem_polyDiffOp (n : ℕ) (p : SuperPoly n) :
    mulLeftOp n p ∈ PolyDiffOp n := by
  have hmon0 (S : Finset (Fin (2 * n))) : mulLeftOp n (monom n 0 S) ∈ PolyDiffOp n := by
    induction S using Finset.induction with
    | empty => rw [monom_zero_empty, mulLeftOp_one]; exact one_mem _
    | insert i S hi ih =>
      have hx := mulX_monom n i 0 S
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, mulX_apply, Units.val_neg, Units.val_one] at hx
      have hmon : monom n 0 (insert i S) =
          ((-1 : ℤ) ^ (S.filter (· < i)).card) • (genX n i * monom n 0 S) := by
        rw [hx, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
      rw [hmon, map_zsmul, mulLeftOp_mul, mulLeftOp_genX, ← Module.End.mul_eq_comp]
      exact zsmul_mem (mul_mem (mulX_mem_polyDiffOp n i) ih) _
  have hmon (a : ℕ) (S : Finset (Fin (2 * n))) : mulLeftOp n (monom n a S) ∈ PolyDiffOp n := by
    induction a with
    | zero => exact hmon0 S
    | succ a ih =>
      rw [show monom n (a + 1) S = genY n * monom n a S by rw [← mulY_apply, mulY_monom],
        mulLeftOp_mul, mulLeftOp_genY, ← Module.End.mul_eq_comp]
      exact mul_mem (mulY_mem_polyDiffOp n) ih
  rw [← (superPolyBasis n).linearCombination_repr p, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  exact Subalgebra.sum_mem _ fun q _ ↦ by
    rw [map_smul, ← monom_def]; exact Subalgebra.smul_mem _ (hmon q.1 q.2) _

end CanonicalPairing

/-! ### Bidegree decomposition, `𝒫𝒟^k(V) ≃ End(𝒫^k(V))`, and order filtration -/

section BidegreeAndFiltration

/-- Monomial differential operator `L_{monom p} ∘ diffMonom q` on `SuperPoly n`. -/
noncomputable def monomDiffOp (n : ℕ) (p q : ℕ × Finset (Fin (2 * n))) :
    Module.End ℂ (SuperPoly n) :=
  mulLeftOp n (monom n p.1 p.2) ∘ₗ diffMonom n q.1 q.2

theorem monomDiffOp_def (n : ℕ) (p q : ℕ × Finset (Fin (2 * n))) :
    monomDiffOp n p q = mulLeftOp n (monom n p.1 p.2) ∘ₗ diffMonom n q.1 q.2 := by rfl

@[simp, grind =] theorem monomDiffOp_apply (n : ℕ) (p q : ℕ × Finset (Fin (2 * n)))
    (u : SuperPoly n) :
    monomDiffOp n p q u = monom n p.1 p.2 * diffMonom n q.1 q.2 u := by rfl

theorem monomDiffOp_mem_polyDiffOp (n : ℕ) (p q : ℕ × Finset (Fin (2 * n))) :
    monomDiffOp n p q ∈ PolyDiffOp n := by
  rw [monomDiffOp_def, ← Module.End.mul_eq_comp]
  exact mul_mem (mulLeftOp_mem_polyDiffOp n _)
    (diffConst_le_polyDiffOp n (diffMonom_mem_diffConst n q.1 q.2))

theorem isHomogeneous_monomDiffOp (n : ℕ) (p q : ℕ × Finset (Fin (2 * n))) :
    TauCeti.LinearMap.IsHomogeneous (monomDiffOp n p q)
      (superPolyParityGrading n) (superPolyParityGrading n)
      ((p.2.card + q.2.card : ℕ) : ZMod 2) := by
  have h1 : TauCeti.LinearMap.IsHomogeneous (mulLeftOp n (monom n p.1 p.2))
      (superPolyParityGrading n) (superPolyParityGrading n) (p.2.card : ZMod 2) := by
    rw [TauCeti.LinearMap.isHomogeneous_def]; intro k u hu
    rw [mulLeftOp_apply, add_comm k]
    exact superPolyParityGrading_mul_mem (monom_mem_superPolyParityGrading n p.1 p.2) hu
  rw [monomDiffOp_def]; simpa [add_comm] using h1.comp (isHomogeneous_diffMonom n q.1 q.2)

theorem linearIndependent_monomDiffOp (n : ℕ) :
    LinearIndependent ℂ
      (fun pq : (ℕ × Finset (Fin (2 * n))) × (ℕ × Finset (Fin (2 * n))) ↦
        monomDiffOp n pq.1 pq.2) := by
  classical
  rw [linearIndependent_iff']; intro s c hsum
  by_contra hne; push Not at hne; obtain ⟨pq, hpqs, hcpq⟩ := hne
  let t := s.filter fun pq ↦ c pq ≠ 0
  obtain ⟨pq₀, hpq₀t, hmin⟩ := Finset.exists_min_image t (fun pq ↦ pq.2.1 + pq.2.2.card)
    ⟨pq, Finset.mem_filter.mpr ⟨hpqs, hcpq⟩⟩
  have heval := LinearMap.congr_fun hsum (monom n pq₀.2.1 pq₀.2.2)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at heval
  let tf := t.filter fun pq ↦ pq.2 = pq₀.2
  have hsub : (∑ pq ∈ s, c pq • monomDiffOp n pq.1 pq.2 (monom n pq₀.2.1 pq₀.2.2)) =
      ∑ pq ∈ tf, (c pq * (pq₀.2.1.factorial : ℂ)) • superPolyBasis n pq.1 := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun pq ↦ c pq ≠ 0) s) (fun x hx hnt ↦ by
      have : c x = 0 := by by_contra hc; exact hnt (Finset.mem_filter.mpr ⟨hx, hc⟩)
      simp [this]), ← Finset.sum_subset (Finset.filter_subset (fun pq ↦ pq.2 = pq₀.2) t)]
    · refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      rw [monomDiffOp_apply, (Finset.mem_filter.mp hpq).2, diffMonom_monom_self, mul_smul_comm,
        monom_zero_empty, mul_one, smul_smul, ← monom_def]
    · intro pq hpqt hntf
      have hqne : pq.2 ≠ pq₀.2 := fun h ↦ hntf (Finset.mem_filter.mpr ⟨hpqt, h⟩)
      rw [monomDiffOp_apply]
      rcases lt_or_eq_of_le (hmin pq hpqt) with hlt | heq
      · rw [diffMonom_monom_eq_zero_of_deg_lt hlt, mul_zero, smul_zero]
      · rw [diffMonom_monom_of_eq_deg heq.symm,
          ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (Prod.ext h1 h2) hqne, mul_zero, smul_zero]
  have himg : (∑ pq ∈ tf, (c pq * (pq₀.2.1.factorial : ℂ)) • superPolyBasis n pq.1) =
      ∑ p ∈ tf.image Prod.fst, (c (p, pq₀.2) * (pq₀.2.1.factorial : ℂ)) • superPolyBasis n p := by
    rw [Finset.sum_image (fun x hx y hy hfst ↦
      Prod.ext hfst ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))]
    exact Finset.sum_congr rfl fun pq hpq ↦ by
      rw [show (pq.1, pq₀.2) = pq from Prod.ext rfl (Finset.mem_filter.mp hpq).2.symm]
  rw [hsub, himg] at heval
  have hcoeff := (linearIndependent_iff'.mp (superPolyBasis n).linearIndependent)
    (tf.image Prod.fst) (fun p ↦ c (p, pq₀.2) * (pq₀.2.1.factorial : ℂ)) heval pq₀.1
    (Finset.mem_image.mpr ⟨pq₀, Finset.mem_filter.mpr ⟨hpq₀t, rfl⟩, rfl⟩)
  exact (Finset.mem_filter.mp hpq₀t).2
    ((mul_eq_zero.mp hcoeff).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

theorem linearIndependent_diffMonom (n : ℕ) :
    LinearIndependent ℂ (fun q : ℕ × Finset (Fin (2 * n)) ↦ diffMonom n q.1 q.2) := by
  have h := (linearIndependent_monomDiffOp n).comp (fun q ↦ ((0, ∅), q))
    (fun _ _ h ↦ (Prod.mk.inj h).2)
  convert h using 1; ext q
  simp [monomDiffOp_def, monom_zero_empty, mulLeftOp_one, Module.End.one_eq_id]

private lemma derivY_comp_mulLeftOp (n : ℕ) (p : SuperPoly n) :
    derivY n ∘ₗ mulLeftOp n p = mulLeftOp n (derivY n p) + mulLeftOp n p ∘ₗ derivY n := by
  refine LinearMap.ext fun u ↦ ?_
  have hl (d : ZMod 2) (v : SuperPoly n) (hv : v ∈ superPolyParityGrading n d) :
      derivY n (v * u) = derivY n v * u + v * derivY n u := by
    simpa [Superalgebra.koszulSign_zero_left] using (isSuperderivation_derivY n).leibniz hv u
  simp only [LinearMap.comp_apply, LinearMap.add_apply, mulLeftOp_apply]
  conv_lhs => rw [← Superalgebra.proj_zero_add_proj_one (superPolyParityGrading n) p]
  conv_rhs => rw [← Superalgebra.proj_zero_add_proj_one (superPolyParityGrading n) p]
  rw [add_mul, map_add, map_add, add_mul, add_mul,
    hl 0 _ (Superalgebra.proj_mem _ 0 p), hl 1 _ (Superalgebra.proj_mem _ 1 p)]; abel

private lemma derivX_comp_mulLeftOp {n : ℕ} (i : Fin (2 * n)) {d : ZMod 2} {p : SuperPoly n}
    (hp : p ∈ superPolyParityGrading n d) :
    derivX n i ∘ₗ mulLeftOp n p =
      mulLeftOp n (derivX n i p) + Superalgebra.koszulSign 1 d • (mulLeftOp n p ∘ₗ derivX n i) :=
  LinearMap.ext fun u ↦ by simpa [mulLeftOp_apply] using (isSuperderivation_derivX n i).leibniz hp u

theorem span_monomDiffOp_eq_polyDiffOp (n : ℕ) :
    Submodule.span ℂ
      (Set.range fun pq : (ℕ × Finset (Fin (2 * n))) × (ℕ × Finset (Fin (2 * n))) ↦
        monomDiffOp n pq.1 pq.2) = (PolyDiffOp n).toSubmodule := by
  let M : Submodule ℂ (Module.End ℂ (SuperPoly n)) := Submodule.span ℂ
    (Set.range fun pq : (ℕ × Finset (Fin (2 * n))) × (ℕ × Finset (Fin (2 * n))) ↦
      monomDiffOp n pq.1 pq.2)
  refine le_antisymm
    (Submodule.span_le.mpr (by rintro _ ⟨pq, rfl⟩; exact monomDiffOp_mem_polyDiffOp n _ _)) ?_
  let L : Subalgebra ℂ (Module.End ℂ (SuperPoly n)) :=
    { carrier := {T | ∀ F ∈ M, T * F ∈ M}
      mul_mem' := fun hA hB F hF ↦ by rw [mul_assoc]; exact hA _ (hB F hF)
      one_mem' := fun F hF ↦ by rwa [one_mul]
      add_mem' := fun hA hB F hF ↦ by rw [add_mul]; exact add_mem (hA F hF) (hB F hF)
      zero_mem' := fun F _ ↦ by rw [zero_mul]; exact zero_mem M
      algebraMap_mem' := fun c F hF ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact Submodule.smul_mem M c hF }
  have hgen (T : Module.End ℂ (SuperPoly n)) (hT : ∀ p q, T ∘ₗ monomDiffOp n p q ∈ M) : T ∈ L :=
    fun F hF ↦ (Submodule.span_le.mpr (by rintro _ ⟨⟨p, q⟩, rfl⟩; exact hT p q) :
      M ≤ M.comap (LinearMap.mulLeft ℂ T)) hF
  have hmem (p q : ℕ × Finset (Fin (2 * n))) : monomDiffOp n p q ∈ M :=
    Submodule.subset_span ⟨(p, q), rfl⟩
  have hPoly_le : PolyDiffOp n ≤ L := by
    refine Algebra.adjoin_le_iff.mpr ?_
    rintro g (rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hgen (mulY n) fun p q ↦ by
        rw [monomDiffOp_def, ← LinearMap.comp_assoc, ← mulLeftOp_genY, ← mulLeftOp_mul,
          ← mulY_apply, mulY_monom]; exact hmem (p.1 + 1, p.2) q
    · exact hgen (derivY n) fun p q ↦ by
        rw [monomDiffOp_def, ← LinearMap.comp_assoc, derivY_comp_mulLeftOp, LinearMap.add_comp,
          LinearMap.comp_assoc, derivY_comp_diffMonom, derivY_monom]
        refine add_mem ?_ (by rw [← monomDiffOp_def n p (q.1 + 1, q.2)]; exact hmem _ _)
        split_ifs
        · rw [map_zero, LinearMap.zero_comp]; exact zero_mem M
        · rw [map_smul, LinearMap.smul_comp, ← monomDiffOp_def n (p.1 - 1, p.2) q]
          exact Submodule.smul_mem M _ (hmem _ q)
    · exact hgen (mulX n i) fun p q ↦ by
        rw [monomDiffOp_def, ← LinearMap.comp_assoc, ← mulLeftOp_genX, ← mulLeftOp_mul,
          ← mulX_apply, mulX_monom]
        split_ifs
        · rw [map_zero, LinearMap.zero_comp]; exact zero_mem M
        · rw [map_zsmul, LinearMap.smul_comp, ← monomDiffOp_def n (p.1, insert i p.2) q]
          exact zsmul_mem (hmem _ q) _
    · exact hgen (derivX n i) fun p q ↦ by
        rw [monomDiffOp_def, ← LinearMap.comp_assoc,
          derivX_comp_mulLeftOp i (monom_mem_superPolyParityGrading n p.1 p.2),
          LinearMap.add_comp, LinearMap.smul_comp, LinearMap.comp_assoc]
        refine add_mem ?_ (units_smul_mem ?_)
        · by_cases hi : i ∈ p.2
          · rw [derivX_monom_of_mem hi, map_zsmul, LinearMap.smul_comp,
              ← monomDiffOp_def n (p.1, p.2.erase i) q]
            exact zsmul_mem (hmem _ q) _
          · rw [derivX_monom_of_notMem hi, map_zero, LinearMap.zero_comp]; exact zero_mem M
        · by_cases hi : i ∈ q.2
          · rw [(derivX_comp_diffMonom_eq n q.1 i q.2).1 hi, LinearMap.comp_zero]; exact zero_mem M
          · obtain ⟨c, hc⟩ := (derivX_comp_diffMonom_eq n q.1 i q.2).2 hi
            rw [hc, LinearMap.comp_smul, ← monomDiffOp_def n p (q.1, insert i q.2)]
            exact zsmul_mem (hmem p _) _
  intro F hF
  have h1 : (1 : Module.End ℂ (SuperPoly n)) ∈ M :=
    (show monomDiffOp n (0, ∅) (0, ∅) = 1 by
      rw [monomDiffOp_def, monom_zero_empty, mulLeftOp_one, diffMonom_zero_empty,
        Module.End.one_eq_id, LinearMap.comp_id]) ▸ hmem (0, ∅) (0, ∅)
  simpa only [mul_one] using hPoly_le hF 1 h1

/-- Canonical monomial basis of `PolyDiffOp n`. -/
noncomputable def polyDiffBasis (n : ℕ) :
    Module.Basis ((ℕ × Finset (Fin (2 * n))) × (ℕ × Finset (Fin (2 * n)))) ℂ (PolyDiffOp n) :=
  (Module.Basis.span (linearIndependent_monomDiffOp n)).map
    (LinearEquiv.ofEq _ _ (span_monomDiffOp_eq_polyDiffOp n))

@[simp, grind =] theorem coe_polyDiffBasis (n : ℕ)
    (pq : (ℕ × Finset (Fin (2 * n))) × (ℕ × Finset (Fin (2 * n)))) :
    (polyDiffBasis n pq : Module.End ℂ (SuperPoly n)) = monomDiffOp n pq.1 pq.2 := by
  simp [polyDiffBasis]; rfl

private lemma coe_eq_sum_polyDiffBasis (n : ℕ) (f : PolyDiffOp n) :
    (f : Module.End ℂ (SuperPoly n)) =
      ∑ pq ∈ ((polyDiffBasis n).repr f).support,
        (polyDiffBasis n).repr f pq • monomDiffOp n pq.1 pq.2 := by
  change (PolyDiffOp n).val f = _
  conv_lhs =>
    rw [← (polyDiffBasis n).linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun pq _ ↦ by
    rw [map_smul]; exact congrArg (_ • ·) (coe_polyDiffBasis n pq)

/-- Bidegree `(k, l)` subspace `𝒫^k(V) · 𝒟^l(V)` of `Module.End ℂ (SuperPoly n)`. -/
noncomputable def polyDiffComponent (n k l : ℕ) : Submodule ℂ (Module.End ℂ (SuperPoly n)) :=
  Submodule.span ℂ
    (Set.range fun pq :
      {pq : (ℕ × Finset (Fin (2 * n))) × (ℕ × Finset (Fin (2 * n))) //
        pq.1.1 + pq.1.2.card = k ∧ pq.2.1 + pq.2.2.card = l} ↦
      monomDiffOp n pq.1.1 pq.1.2)

theorem polyDiffComponent_def (n k l : ℕ) :
    polyDiffComponent n k l = Submodule.span ℂ
      (Set.range fun pq :
        {pq : (ℕ × Finset (Fin (2 * n))) × (ℕ × Finset (Fin (2 * n))) //
          pq.1.1 + pq.1.2.card = k ∧ pq.2.1 + pq.2.2.card = l} ↦
        monomDiffOp n pq.1.1 pq.1.2) := by rfl

theorem monomDiffOp_mem_polyDiffComponent (n : ℕ) (p q : ℕ × Finset (Fin (2 * n))) :
    monomDiffOp n p q ∈ polyDiffComponent n (p.1 + p.2.card) (q.1 + q.2.card) :=
  Submodule.subset_span ⟨⟨(p, q), ⟨rfl, rfl⟩⟩, rfl⟩

theorem mulLeftOp_comp_mem_polyDiffComponent {n k l : ℕ} {p : SuperPoly n}
    {D : Module.End ℂ (SuperPoly n)} (hp : p ∈ superPolyHomog n k)
    (hD : D ∈ diffConstHomog n l) :
    mulLeftOp n p ∘ₗ D ∈ polyDiffComponent n k l := by
  refine (Submodule.span_le.mpr ?_ :
    superPolyHomog n k ≤ (polyDiffComponent n k l).comap
      ((LinearMap.mulRight ℂ D).comp (mulLeftOp n))) hp
  rintro _ ⟨⟨⟨a, S⟩, hdegp⟩, rfl⟩; dsimp only at hdegp ⊢
  refine (Submodule.span_le.mpr ?_ :
    diffConstHomog n l ≤ (polyDiffComponent n k l).comap
      (LinearMap.mulLeft ℂ (mulLeftOp n (monom n a S)))) hD
  rintro _ ⟨⟨⟨b, T⟩, hdegq⟩, rfl⟩; dsimp only at hdegq ⊢
  exact Submodule.subset_span ⟨⟨((a, S), (b, T)), ⟨hdegp, hdegq⟩⟩, rfl⟩

theorem polyDiffComponent_le_polyDiffOp (n k l : ℕ) :
    (polyDiffComponent n k l : Set (Module.End ℂ (SuperPoly n))) ⊆ PolyDiffOp n := by
  change polyDiffComponent n k l ≤ (PolyDiffOp n).toSubmodule
  rw [polyDiffComponent_def, Submodule.span_le]
  rintro _ ⟨⟨⟨p, q⟩, _⟩, rfl⟩; exact monomDiffOp_mem_polyDiffOp n p q

/-- Diagonal degree-`k` differential operators `𝒫𝒟^k(V) = 𝒫^k(V) · 𝒟^k(V)`. -/
noncomputable def polyDiffHomog (n k : ℕ) : Submodule ℂ (Module.End ℂ (SuperPoly n)) :=
  polyDiffComponent n k k

theorem polyDiffHomog_def (n k : ℕ) : polyDiffHomog n k = polyDiffComponent n k k := by rfl

theorem polyDiffHomog_le_polyDiffOp (n k : ℕ) :
    (polyDiffHomog n k : Set (Module.End ℂ (SuperPoly n))) ⊆ PolyDiffOp n :=
  polyDiffComponent_le_polyDiffOp n k k

/-- Order filtration `⨁_{k=0}^d 𝒫𝒟^k(V)` of diagonal differential operators of order `≤ d`. -/
noncomputable def polyDiffOrderLe (n d : ℕ) : Submodule ℂ (Module.End ℂ (SuperPoly n)) :=
  ⨆ k ∈ Finset.range (d + 1), polyDiffHomog n k

theorem polyDiffOrderLe_def (n d : ℕ) :
    polyDiffOrderLe n d = ⨆ k ∈ Finset.range (d + 1), polyDiffHomog n k := by rfl

theorem polyDiffHomog_le_polyDiffOrderLe {n k d : ℕ} (hkd : k ≤ d) :
    polyDiffHomog n k ≤ polyDiffOrderLe n d :=
  le_biSup (polyDiffHomog n) (Finset.mem_range.mpr (by omega))

theorem polyDiffOrderLe_le_polyDiffOp (n d : ℕ) :
    (polyDiffOrderLe n d : Set (Module.End ℂ (SuperPoly n))) ⊆ PolyDiffOp n := by
  change polyDiffOrderLe n d ≤ (PolyDiffOp n).toSubmodule
  rw [polyDiffOrderLe_def]; exact iSup₂_le fun k _ ↦ polyDiffHomog_le_polyDiffOp n k

theorem polyDiffHomog_apply_homog_eq_zero_of_lt {n k m : ℕ} {F : Module.End ℂ (SuperPoly n)}
    (hF : F ∈ polyDiffHomog n k) {p : SuperPoly n} (hp : p ∈ superPolyHomog n m) (hmk : m < k) :
    F p = 0 := by
  refine (Submodule.span_le.mpr ?_ : polyDiffHomog n k ≤ LinearMap.ker (LinearMap.applyₗ p)) hF
  rintro _ ⟨⟨⟨a, b⟩, ⟨_, hb⟩⟩, rfl⟩; dsimp only at hb ⊢
  change monomDiffOp n a b p = 0
  rw [monomDiffOp_apply,
    diffConstHomog_apply_homog_eq_zero_of_lt (hb ▸ diffMonom_mem_diffConstHomog n b.1 b.2) hp hmk,
    mul_zero]

theorem polyDiffHomog_mapsTo_homog {n k m : ℕ} {F : Module.End ℂ (SuperPoly n)}
    (hF : F ∈ polyDiffHomog n k) :
    Set.MapsTo F (superPolyHomog n m) (superPolyHomog n m) := by
  intro p hp
  by_cases hmk : m < k
  · rw [polyDiffHomog_apply_homog_eq_zero_of_lt hF hp hmk]; exact zero_mem _
  · have hkm : k ≤ m := not_lt.mp hmk
    refine (Submodule.span_le.mpr ?_ :
      polyDiffHomog n k ≤ (superPolyHomog n m).comap (LinearMap.applyₗ p)) hF
    rintro _ ⟨⟨⟨a, b⟩, ⟨ha, hb⟩⟩, rfl⟩; dsimp only at ha hb ⊢
    change monomDiffOp n a b p ∈ superPolyHomog n m
    rw [monomDiffOp_apply]
    have hmul := superPolyHomog_mul_mem (ha ▸ monom_mem_superPolyHomog n a.1 a.2)
      (diffConstHomog_mapsTo_homog_sub (hb ▸ diffMonom_mem_diffConstHomog n b.1 b.2) hkm hp)
    rwa [Nat.add_sub_of_le hkm] at hmul

/-- Restriction map `𝒫𝒟^k(V) →ₗ[ℂ] Module.End ℂ (𝒫^k(V))`. -/
noncomputable def polyDiffHomogRestrict (n k : ℕ) :
    polyDiffHomog n k →ₗ[ℂ] Module.End ℂ (superPolyHomog n k) where
  toFun F := F.1.restrict (polyDiffHomog_mapsTo_homog F.2)
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl

@[simp, grind =] theorem polyDiffHomogRestrict_apply (n k : ℕ) (F : polyDiffHomog n k)
    (p : superPolyHomog n k) :
    (polyDiffHomogRestrict n k F p : SuperPoly n) = F.1 p.1 := by rfl

theorem polyDiffHomog_restrict_bijective (n k : ℕ) :
    Function.Bijective (polyDiffHomogRestrict n k) := by
  classical
  have : Finite {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k} := finite_homog_idx n k
  let _ : Fintype {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k} := Fintype.ofFinite _
  let ι := {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k}
  have hrepr_eq (v : superPolyHomog n k) (p : ι) :
      (superPolyHomogBasis n k).repr v p = (superPolyBasis n).repr v.1 p.1 := by
    change _ = (superPolyBasis n).coord p.1 v.1
    conv_rhs => rw [← (superPolyHomogBasis n k).sum_repr v, Submodule.coe_sum, map_sum]
    rw [Finset.sum_eq_single p (fun r _ hr ↦ by
      rw [SetLike.val_smul, coe_superPolyHomogBasis, monom_def, map_smul,
        Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (fun h ↦ hr (Subtype.ext h.symm)), smul_zero])
      (fun hn ↦ absurd (Finset.mem_univ p) hn), SetLike.val_smul, coe_superPolyHomogBasis,
      monom_def, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  let inv (T : Module.End ℂ (superPolyHomog n k)) : polyDiffHomog n k :=
    ⟨∑ p : ι, ∑ q : ι, ((superPolyBasis n).repr (T (superPolyHomogBasis n k q)).1 p.1 *
        (q.1.1.factorial : ℂ)⁻¹) • monomDiffOp n p.1 q.1,
      Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun q _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(p.1, q.1), ⟨p.2, q.2⟩⟩, rfl⟩)⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun ⟨F, hF⟩ ↦ Subtype.ext ?_, fun T ↦ ?_⟩
  · simp only [inv, polyDiffHomogRestrict_apply, coe_superPolyHomogBasis]
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by
        simp only [LinearMap.add_apply, map_add, Finsupp.add_apply, add_mul, add_smul,
          Finset.sum_add_distrib]
        rw [hx, hy])
      (fun c _ _ hx ↦ by
        conv_rhs => rw [← hx, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc,
          smul_smul]) hF
    rintro _ ⟨⟨⟨⟨u1, u2⟩, ⟨v1, v2⟩⟩, ⟨hu, hv⟩⟩, rfl⟩; dsimp only at hu hv ⊢
    let p₀ : ι := ⟨(u1, u2), hu⟩; let q₀ : ι := ⟨(v1, v2), hv⟩
    rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [monomDiffOp_apply, diffMonom_monom_of_eq_deg (hv.trans q.2.symm)]
      split_ifs with heq
      · rw [mul_smul_comm, monom_zero_empty, mul_one, monom_def, map_smul, Finsupp.smul_apply,
          Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (show p.1 ≠ (u1, u2) from fun h ↦ hp (Subtype.ext h)),
          smul_zero, zero_mul, zero_smul]
      · simp) (fun hn ↦ absurd (Finset.mem_univ p₀) hn),
      Finset.sum_eq_single q₀ (fun q _ hq ↦ by
        rw [monomDiffOp_apply, diffMonom_monom_of_eq_deg (hv.trans q.2.symm),
          ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (Subtype.ext (Prod.ext h1 h2)) hq.symm,
          mul_zero, map_zero, Finsupp.zero_apply, zero_mul, zero_smul])
        (fun hn ↦ absurd (Finset.mem_univ q₀) hn)]
    rw [monomDiffOp_apply, diffMonom_monom_self, mul_smul_comm, monom_zero_empty, mul_one,
      monom_def, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      one_smul]
  · refine (superPolyHomogBasis n k).ext fun q₀ ↦ Subtype.ext ?_
    rw [polyDiffHomogRestrict_apply, coe_superPolyHomogBasis]
    simp only [inv, LinearMap.sum_apply, LinearMap.smul_apply]
    have hinner (p : ι) : (∑ q : ι, ((superPolyBasis n).repr (T (superPolyHomogBasis n k q)).1 p.1 *
        (q.1.1.factorial : ℂ)⁻¹) • monomDiffOp n p.1 q.1 (monom n q₀.1.1 q₀.1.2)) =
        (superPolyHomogBasis n k).repr (T (superPolyHomogBasis n k q₀)) p •
          monom n p.1.1 p.1.2 := by
      rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ by
        rw [monomDiffOp_apply, diffMonom_monom_of_eq_deg (q.2.trans q₀.2.symm),
          ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (Subtype.ext (Prod.ext h1 h2)) hq,
          mul_zero, smul_zero]) (fun hn ↦ absurd (Finset.mem_univ q₀) hn),
        monomDiffOp_apply, diffMonom_monom_self, mul_smul_comm, monom_zero_empty, mul_one,
        smul_smul, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
        mul_one, hrepr_eq]
    simp_rw [hinner]
    conv_rhs => rw [← (superPolyHomogBasis n k).sum_repr (T (superPolyHomogBasis n k q₀))]
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [SetLike.val_smul, coe_superPolyHomogBasis]

/-- Canonical `ℂ`-linear isomorphism `𝒫𝒟^k(V) ≃ₗ[ℂ] Module.End ℂ (𝒫^k(V))`. -/
noncomputable def polyDiffHomogEquivEnd (n k : ℕ) :
    polyDiffHomog n k ≃ₗ[ℂ] Module.End ℂ (superPolyHomog n k) :=
  LinearEquiv.ofBijective (polyDiffHomogRestrict n k) (polyDiffHomog_restrict_bijective n k)

@[simp, grind =] theorem polyDiffHomogEquivEnd_apply (n k : ℕ) (F : polyDiffHomog n k)
    (p : superPolyHomog n k) :
    (polyDiffHomogEquivEnd n k F p : SuperPoly n) = F.1 p.1 := by rfl

/-- The Euler operator acts on `polyDiffComponent n k l` by commutator eigenvalue `k - l`. -/
theorem eulerOp_comm_polyDiffComponent {n k l : ℕ} {F : Module.End ℂ (SuperPoly n)}
    (hF : F ∈ polyDiffComponent n k l) :
    eulerOp n * F - F * eulerOp n = ((k : ℂ) - (l : ℂ)) • F := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [mul_add, add_mul, smul_add, ← hx, ← hy]; abel)
    (fun c _ _ hx ↦ by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hx, smul_comm]) hF
  rintro _ ⟨⟨⟨p, q⟩, ⟨hp, hq⟩⟩, rfl⟩; dsimp only at hp hq ⊢
  refine (superPolyBasis n).ext fun ⟨b, T⟩ ↦ ?_
  change (eulerOp n * monomDiffOp n p q - monomDiffOp n p q * eulerOp n) (monom n b T) =
    (((k : ℂ) - (l : ℂ)) • monomDiffOp n p q) (monom n b T)
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply,
    eulerOp_monom, map_smul]
  by_cases hlt : b + T.card < l
  · have hzero : diffMonom n q.1 q.2 (monom n b T) = 0 :=
      diffMonom_monom_eq_zero_of_deg_lt (by omega)
    simp [monomDiffOp_apply, hzero]
  · have hle : l ≤ b + T.card := not_lt.mp hlt
    have hmem : monomDiffOp n p q (monom n b T) ∈ superPolyHomog n (k + (b + T.card - l)) := by
      rw [monomDiffOp_apply]
      have hd := diffMonom_monom_mem_homog (n := n) (a := q.1) (b := b) (S := q.2) (T := T)
        (by omega)
      rw [hq] at hd; exact superPolyHomog_mul_mem (hp ▸ monom_mem_superPolyHomog n p.1 p.2) hd
    rw [eulerOp_apply_of_mem_homog hmem, ← sub_smul]; congr 1
    rw [Nat.cast_add, Nat.cast_sub hle]; ring

theorem polyDiffBasis_repr_eq_zero_of_comm_euler {n : ℕ} {F : PolyDiffOp n}
    (hcomm : eulerOp n * (F : Module.End ℂ (SuperPoly n)) =
      (F : Module.End ℂ (SuperPoly n)) * eulerOp n)
    {pq : (ℕ × Finset (Fin (2 * n))) × (ℕ × Finset (Fin (2 * n)))}
    (hne : pq.1.1 + pq.1.2.card ≠ pq.2.1 + pq.2.2.card) :
    (polyDiffBasis n).repr F pq = 0 := by
  let s := ((polyDiffBasis n).repr F).support
  have h1 (c : ℂ) (p q : ℕ × Finset (Fin (2 * n))) :
      eulerOp n * (c • monomDiffOp n p q) - (c • monomDiffOp n p q) * eulerOp n =
        (c * (((p.1 + p.2.card : ℕ) : ℂ) - ((q.1 + q.2.card : ℕ) : ℂ))) •
          monomDiffOp n p q := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub,
      eulerOp_comm_polyDiffComponent (monomDiffOp_mem_polyDiffComponent n p q), smul_smul]
  have h0 : eulerOp n * (F : Module.End ℂ (SuperPoly n)) -
      (F : Module.End ℂ (SuperPoly n)) * eulerOp n = 0 := sub_eq_zero.mpr hcomm
  rw [coe_eq_sum_polyDiffBasis, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib] at h0
  simp_rw [h1] at h0
  by_cases hmem : pq ∈ s
  · have hcoeff := (linearIndependent_iff'.mp (linearIndependent_monomDiffOp n)) s _ h0 pq hmem
    exact (mul_eq_zero.mp hcoeff).resolve_right (sub_ne_zero.mpr (by exact_mod_cast hne))
  · exact Finsupp.notMem_support_iff.mp hmem

theorem mem_iSup_polyDiffHomog_of_comm_euler {n : ℕ} {F : Module.End ℂ (SuperPoly n)}
    (hF : F ∈ PolyDiffOp n) (hcomm : eulerOp n * F = F * eulerOp n) :
    F ∈ ⨆ k : ℕ, polyDiffHomog n k := by
  let f : PolyDiffOp n := ⟨F, hF⟩
  rw [show F = (f : Module.End ℂ (SuperPoly n)) from rfl, coe_eq_sum_polyDiffBasis]
  refine Submodule.sum_mem _ fun pq hpq ↦ Submodule.smul_mem _ _ ?_
  have heq : pq.1.1 + pq.1.2.card = pq.2.1 + pq.2.2.card := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hpq (polyDiffBasis_repr_eq_zero_of_comm_euler hcomm hne)
  exact Submodule.mem_iSup_of_mem (pq.1.1 + pq.1.2.card)
    (heq ▸ monomDiffOp_mem_polyDiffComponent n pq.1 pq.2)

theorem polyDiffHomog_iSupIndep (n : ℕ) : iSupIndep (polyDiffHomog n) := by
  rw [iSupIndep_def]; intro k
  let val := (PolyDiffOp n).toSubmodule.subtype
  have hmap (S : Set ((ℕ × Finset (Fin (2 * n))) × (ℕ × Finset (Fin (2 * n)))))
      {F : Module.End ℂ (SuperPoly n)}
      (hF : F ∈ (Submodule.span ℂ (polyDiffBasis n '' S)).map val) :
      ∃ hP : F ∈ PolyDiffOp n, ∀ pq, (polyDiffBasis n).repr ⟨F, hP⟩ pq ≠ 0 → pq ∈ S := by
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hF
    refine ⟨f.2, fun pq hpq ↦ ?_⟩
    exact ((polyDiffBasis n).mem_span_image.mp hf) (Finsupp.mem_support_iff.mpr hpq)
  have hcomp (j : ℕ) (S : Set ((ℕ × Finset (Fin (2 * n))) × (ℕ × Finset (Fin (2 * n)))))
      (hS : ∀ pq, pq.1.1 + pq.1.2.card = j → pq ∈ S) :
      polyDiffHomog n j ≤ (Submodule.span ℂ (polyDiffBasis n '' S)).map val := by
    rw [polyDiffHomog_def, polyDiffComponent_def, Submodule.span_le]
    rintro _ ⟨⟨pq, ⟨hp, _⟩⟩, rfl⟩
    exact ⟨polyDiffBasis n pq, Submodule.subset_span ⟨pq, hS pq hp, rfl⟩, coe_polyDiffBasis n pq⟩
  rw [disjoint_iff, Submodule.eq_bot_iff]; intro F ⟨hFk, hFne⟩
  obtain ⟨hP₁, h₁⟩ := hmap {pq | pq.1.1 + pq.1.2.card = k} (hcomp k _ (fun _ h ↦ h) hFk)
  obtain ⟨_, h₂⟩ := hmap {pq | pq.1.1 + pq.1.2.card ≠ k}
    ((iSup₂_le fun j hjk ↦ hcomp j _ fun pq hp ↦ by
      change pq.1.1 + pq.1.2.card ≠ k; rw [hp]; exact hjk) hFne)
  exact congrArg Subtype.val ((polyDiffBasis n).repr.injective <| by
    rw [map_zero]; refine Finsupp.ext fun pq ↦ ?_
    by_contra h; exact h₂ pq h (h₁ pq h) : (⟨F, hP₁⟩ : PolyDiffOp n) = 0)

end BidegreeAndFiltration

/-! ### Multiplication compatibility, `glAction`, parity, and `gosp(1|2n)`-invariance -/

section FiltrationAndInvariance

private lemma coordDeriv_comp_polyDiffComponent {n a b : ℕ} (c : Fin (2 * n + 1))
    {G : Module.End ℂ (SuperPoly n)} (hG : G ∈ polyDiffComponent n a b) :
    coordDeriv n c ∘ₗ G ∈
      (if 1 ≤ a then polyDiffComponent n (a - 1) b else ⊥) ⊔ polyDiffComponent n a (b + 1) := by
  refine (Submodule.span_le.mpr ?_ : polyDiffComponent n a b ≤
    ((if 1 ≤ a then polyDiffComponent n (a - 1) b else ⊥) ⊔ polyDiffComponent n a (b + 1)).comap
      (LinearMap.mulLeft ℂ (coordDeriv n c))) hG
  rintro _ ⟨⟨⟨p, q⟩, ⟨hp, hq⟩⟩, rfl⟩; dsimp only at hp hq ⊢
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, Module.End.mul_eq_comp]
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨i, rfl⟩
  · rw [coordDeriv_zero, monomDiffOp_def, ← LinearMap.comp_assoc, derivY_comp_mulLeftOp,
      LinearMap.add_comp, LinearMap.comp_assoc, derivY_comp_diffMonom]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [derivY_monom]; split_ifs with ha hp0
      · simp
      · rw [map_smul, LinearMap.smul_comp, ← monomDiffOp_def n (p.1 - 1, p.2) q]
        exact Submodule.smul_mem _ _
          ((show p.1 - 1 + p.2.card = a - 1 by omega) ▸ hq ▸
            monomDiffOp_mem_polyDiffComponent n (p.1 - 1, p.2) q)
      · simp
      · omega
    · rw [← monomDiffOp_def n p (q.1 + 1, q.2)]
      exact hp ▸ (show q.1 + 1 + q.2.card = b + 1 by omega) ▸
        monomDiffOp_mem_polyDiffComponent n p (q.1 + 1, q.2)
  · rw [coordDeriv_succ, monomDiffOp_def, ← LinearMap.comp_assoc,
      derivX_comp_mulLeftOp i (monom_mem_superPolyParityGrading n p.1 p.2),
      LinearMap.add_comp, LinearMap.smul_comp, LinearMap.comp_assoc]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (units_smul_mem ?_))
    · by_cases hi : i ∈ p.2
      · rw [derivX_monom_of_mem hi, map_zsmul, LinearMap.smul_comp,
          ← monomDiffOp_def n (p.1, p.2.erase i) q]
        have hcard := Finset.card_erase_add_one hi
        have ha : 1 ≤ a := by have := Finset.card_pos.mpr ⟨i, hi⟩; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
        exact zsmul_mem ((show p.1 + (p.2.erase i).card = a - 1 by omega) ▸ hq ▸
          monomDiffOp_mem_polyDiffComponent n (p.1, p.2.erase i) q) _
      · rw [derivX_monom_of_notMem hi, map_zero, LinearMap.zero_comp]; exact zero_mem _
    · exact mulLeftOp_comp_mem_polyDiffComponent (hp ▸ monom_mem_superPolyHomog n p.1 p.2)
        (coordDeriv_comp_diffConstHomog_mem i.succ (hq ▸ diffMonom_mem_diffConstHomog n q.1 q.2))

theorem polyDiffHomog_mul_mem_orderLe {n k₁ k₂ : ℕ} {F G : Module.End ℂ (SuperPoly n)}
    (hF : F ∈ polyDiffHomog n k₁) (hG : G ∈ polyDiffHomog n k₂) :
    F * G ∈ polyDiffOrderLe n (k₁ + k₂) := by
  refine (Submodule.span_le.mpr ?_ :
    polyDiffHomog n k₁ ≤ (polyDiffOrderLe n (k₁ + k₂)).comap (LinearMap.mulRight ℂ G)) hF
  rintro _ ⟨⟨⟨p, q⟩, ⟨hp, hq⟩⟩, rfl⟩; dsimp only at hp hq ⊢
  change monomDiffOp n p q * G ∈ polyDiffOrderLe n (k₁ + k₂)
  rw [Module.End.mul_eq_comp, monomDiffOp_def, LinearMap.comp_assoc]
  have hDG := diffConstHomog_comp_of_step
    (fun r ↦ ⨆ j ∈ Finset.range (min r k₂ + 1), polyDiffComponent n (k₂ - j) (k₂ + (r - j)))
    (le_biSup (fun j ↦ polyDiffComponent n (k₂ - j) (k₂ + (0 - j)))
      (Finset.mem_range.mpr (Nat.zero_lt_succ _)) (by simpa [polyDiffHomog_def] using hG))
    (fun r α _ hH ↦ (iSup₂_le fun j hj K hK ↦ by
      have hj' : j ≤ r ∧ j ≤ k₂ := by have := Finset.mem_range.mp hj; omega
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, Module.End.mul_eq_comp]
      refine IsConcreteLE.le_iff.mp (sup_le ?_ ?_) (coordDeriv_comp_polyDiffComponent α hK)
      · split_ifs with h1
        · refine le_trans ?_ (le_biSup (fun j' ↦ polyDiffComponent n (k₂ - j') (k₂ + (r + 1 - j')))
            (Finset.mem_range.mpr (show j + 1 < min (r + 1) k₂ + 1 by omega)))
          rw [show k₂ - j - 1 = k₂ - (j + 1) by omega,
            show k₂ + (r - j) = k₂ + (r + 1 - (j + 1)) by omega]
        · exact bot_le
      · refine le_trans ?_ (le_biSup (fun j' ↦ polyDiffComponent n (k₂ - j') (k₂ + (r + 1 - j')))
          (Finset.mem_range.mpr (show j < min (r + 1) k₂ + 1 by omega)))
        rw [show k₂ + (r - j) + 1 = k₂ + (r + 1 - j) by omega] :
      (⨆ j ∈ Finset.range (min r k₂ + 1), polyDiffComponent n (k₂ - j) (k₂ + (r - j))) ≤
        (⨆ j ∈ Finset.range (min (r + 1) k₂ + 1),
          polyDiffComponent n (k₂ - j) (k₂ + (r + 1 - j))).comap
          (LinearMap.mulLeft ℂ (coordDeriv n α))) hH)
    (hq ▸ diffMonom_mem_diffConstHomog n q.1 q.2)
  refine (iSup₂_le fun j hj H hH ↦ ?_ :
    (⨆ j ∈ Finset.range (min k₁ k₂ + 1), polyDiffComponent n (k₂ - j) (k₂ + (k₁ - j))) ≤
      (polyDiffOrderLe n (k₁ + k₂)).comap
        (LinearMap.mulLeft ℂ (mulLeftOp n (monom n p.1 p.2)))) hDG
  have hj' : j ≤ k₁ ∧ j ≤ k₂ := by have := Finset.mem_range.mp hj; omega
  have hmul : mulLeftOp n (monom n p.1 p.2) ∘ₗ H ∈
      polyDiffComponent n (k₁ + (k₂ - j)) (k₂ + (k₁ - j)) := by
    refine (Submodule.span_le.mpr ?_ : polyDiffComponent n (k₂ - j) (k₂ + (k₁ - j)) ≤
      (polyDiffComponent n (k₁ + (k₂ - j)) (k₂ + (k₁ - j))).comap
        (LinearMap.mulLeft ℂ (mulLeftOp n (monom n p.1 p.2)))) hH
    rintro _ ⟨⟨⟨u, v⟩, ⟨hu, hv⟩⟩, rfl⟩; dsimp only at hu hv ⊢
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, Module.End.mul_eq_comp]
    rw [monomDiffOp_def, ← LinearMap.comp_assoc, ← mulLeftOp_mul]
    exact mulLeftOp_comp_mem_polyDiffComponent
      (superPolyHomog_mul_mem (hp ▸ monom_mem_superPolyHomog n p.1 p.2)
        (hu ▸ monom_mem_superPolyHomog n u.1 u.2))
      (hv ▸ diffMonom_mem_diffConstHomog n v.1 v.2)
  rw [show k₁ + (k₂ - j) = k₁ + k₂ - j by omega,
    show k₂ + (k₁ - j) = k₁ + k₂ - j by omega] at hmul
  exact polyDiffHomog_le_polyDiffOrderLe (by omega) hmul

theorem polyDiffOrderLe_mul_mem {n d₁ d₂ : ℕ} {F G : Module.End ℂ (SuperPoly n)}
    (hF : F ∈ polyDiffOrderLe n d₁) (hG : G ∈ polyDiffOrderLe n d₂) :
    F * G ∈ polyDiffOrderLe n (d₁ + d₂) := by
  refine (iSup₂_le fun k₁ hk₁ F₁ hF₁ ↦ (iSup₂_le fun k₂ hk₂ G₂ hG₂ ↦ ?_ :
      polyDiffOrderLe n d₂ ≤ (polyDiffOrderLe n (d₁ + d₂)).comap (LinearMap.mulLeft ℂ F₁)) hG :
    polyDiffOrderLe n d₁ ≤ (polyDiffOrderLe n (d₁ + d₂)).comap (LinearMap.mulRight ℂ G)) hF
  have hk₁' : k₁ ≤ d₁ := by have := Finset.mem_range.mp hk₁; omega
  have hk₂' : k₂ ≤ d₂ := by have := Finset.mem_range.mp hk₂; omega
  exact (iSup₂_le fun k hk ↦ polyDiffHomog_le_polyDiffOrderLe
    (by have := Finset.mem_range.mp hk; omega) :
    polyDiffOrderLe n (k₁ + k₂) ≤ polyDiffOrderLe n (d₁ + d₂))
    (polyDiffHomog_mul_mem_orderLe hF₁ hG₂)

theorem glAction_mem_polyDiffHomog_one (n : ℕ)
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    glAction n M ∈ polyDiffHomog n 1 := by
  rw [glAction_apply]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ ?_
  have hb : coordDeriv n b ∈ diffConstHomog n 1 := by
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨i, rfl⟩
    exacts [derivY_mem_diffConstHomog_one n, derivX_mem_diffConstHomog_one n i]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · rw [coordMul_zero, ← mulLeftOp_genY]
    exact mulLeftOp_comp_mem_polyDiffComponent
      (by rw [genY_eq_monom]; exact monom_mem_superPolyHomog n 1 ∅) hb
  · rw [coordMul_succ, ← mulLeftOp_genX]
    exact mulLeftOp_comp_mem_polyDiffComponent
      (by rw [genX_eq_monom]; exact monom_mem_superPolyHomog n 0 {i}) hb

theorem eulerOp_mem_polyDiffHomog_one (n : ℕ) : eulerOp n ∈ polyDiffHomog n 1 := by
  rw [eulerOp_eq_glAction_one]; exact glAction_mem_polyDiffHomog_one n 1

theorem gospAction_mem_polyDiffHomog_one (n : ℕ) (x : Gosp n) :
    gospAction n x ∈ polyDiffHomog n 1 := by
  rw [gospAction_apply]
  exact add_mem (Submodule.smul_mem _ _ (eulerOp_mem_polyDiffHomog_one n))
    (glAction_mem_polyDiffHomog_one n x.2.1)

theorem polyDiffHomog_mul_left_right {n a k : ℕ} {p : SuperPoly n}
    {F D : Module.End ℂ (SuperPoly n)} (hp : p ∈ superPolyHomog n a)
    (hF : F ∈ polyDiffHomog n k) (hD : D ∈ diffConstHomog n a) :
    mulLeftOp n p ∘ₗ F ∘ₗ D ∈ polyDiffHomog n (k + a) := by
  refine (Submodule.span_le.mpr ?_ : polyDiffHomog n k ≤ (polyDiffHomog n (k + a)).comap
    ((LinearMap.mulLeft ℂ (mulLeftOp n p)).comp (LinearMap.mulRight ℂ D))) hF
  rintro _ ⟨⟨⟨u, v⟩, ⟨hu, hv⟩⟩, rfl⟩; dsimp only at hu hv ⊢
  change mulLeftOp n p ∘ₗ (monomDiffOp n u v ∘ₗ D) ∈ polyDiffHomog n (k + a)
  rw [monomDiffOp_def, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← mulLeftOp_mul,
    LinearMap.comp_assoc, ← Module.End.mul_eq_comp (diffMonom n v.1 v.2)]
  exact mulLeftOp_comp_mem_polyDiffComponent
    (by
      rw [add_comm k a]
      exact superPolyHomog_mul_mem hp (hu ▸ monom_mem_superPolyHomog n u.1 u.2))
    (diffConstHomog_mul_mem (hv ▸ diffMonom_mem_diffConstHomog n v.1 v.2) hD)

theorem homogeneousPart_mem_polyDiffComponent {n k l : ℕ} {F : Module.End ℂ (SuperPoly n)}
    (hF : F ∈ polyDiffComponent n k l) (d : ZMod 2) :
    Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) d F ∈
      polyDiffComponent n k l := by
  let P := Superalgebra.proj (TauCeti.LinearMap.homogeneousSubmodule
    (R := ℂ) (S := ℂ) (superPolyParityGrading n) (superPolyParityGrading n)) d
  have hP (G) : Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n)
      d G = P G := (Superalgebra.proj_homogeneousSubmodule_apply _ _ d G).symm
  rw [hP]
  refine (Submodule.span_le.mpr ?_ : polyDiffComponent n k l ≤ (polyDiffComponent n k l).comap P) hF
  rintro _ ⟨⟨⟨p, q⟩, ⟨hp, hq⟩⟩, rfl⟩; dsimp only at hp hq ⊢
  rw [SetLike.mem_coe, Submodule.mem_comap, ← hP]
  by_cases hd : ((p.2.card + q.2.card : ℕ) : ZMod 2) = d
  · rw [Superalgebra.homogeneousPart_of_isHomogeneous _ _ (hd ▸ isHomogeneous_monomDiffOp n p q)]
    exact Submodule.subset_span ⟨⟨(p, q), ⟨hp, hq⟩⟩, rfl⟩
  · rw [Superalgebra.homogeneousPart_eq_zero_of_isHomogeneous_ne _ _
      (isHomogeneous_monomDiffOp n p q) hd]; exact zero_mem _

theorem homogeneousPart_mem_polyDiffHomog {n k : ℕ} {F : Module.End ℂ (SuperPoly n)}
    (hF : F ∈ polyDiffHomog n k) (d : ZMod 2) :
    Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) d F ∈
      polyDiffHomog n k :=
  homogeneousPart_mem_polyDiffComponent hF d

private lemma supercommutator_mulLeftOp_coord (n : ℕ) (a b : Fin (2 * n + 1)) {r : ZMod 2}
    {u : SuperPoly n} (hu : u ∈ superPolyParityGrading n r) :
    Superalgebra.supercommutator r (idxParity a + idxParity b)
        (mulLeftOp n u) (coordMul n a ∘ₗ coordDeriv n b) =
      -(Superalgebra.koszulSign r (idxParity a + idxParity b) •
        mulLeftOp n ((coordMul n a ∘ₗ coordDeriv n b) u)) := by
  have hleib (v : SuperPoly n) : coordDeriv n b (u * v) =
      coordDeriv n b u * v + Superalgebra.koszulSign (idxParity b) r • (u * coordDeriv n b v) := by
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨i, rfl⟩
    · simpa [coordDeriv_zero, idxParity_zero] using (isSuperderivation_derivY n).leibniz hu v
    · simpa [coordDeriv_succ, idxParity_succ] using (isSuperderivation_derivX n i).leibniz hu v
  have hcmul (w : SuperPoly n) : coordMul n a (u * w) =
      Superalgebra.koszulSign (idxParity a) r • (u * coordMul n a w) := by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · rw [coordMul_zero, idxParity_zero, Superalgebra.koszulSign_zero_left, one_smul,
        mulY_apply, mulY_apply, ← mul_assoc,
        Superalgebra.IsSuperCommutative.mul_comm_koszul (genY_mem_superPolyParityGrading n) hu,
        Superalgebra.koszulSign_zero_left, one_smul, mul_assoc]
    · rw [coordMul_succ, idxParity_succ, mulX_apply, mulX_apply, ← mul_assoc,
        Superalgebra.IsSuperCommutative.mul_comm_koszul (genX_mem_superPolyParityGrading n i) hu,
        smul_mul_assoc, mul_assoc]
  refine LinearMap.ext fun v ↦ ?_
  simp only [Superalgebra.supercommutator_linearMap_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, mulLeftOp_apply, LinearMap.comp_apply]
  have hms (w : SuperPoly n) : coordMul n a (Superalgebra.koszulSign (idxParity b) r • w) =
      Superalgebra.koszulSign (idxParity b) r • coordMul n a w := by
    rcases Int.units_eq_one_or (Superalgebra.koszulSign (idxParity b) r) with h | h <;> simp [h]
  have h1 : coordMul n a (coordDeriv n b u * v) = coordMul n a (coordDeriv n b u) * v := by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;> simp [mulY_apply, mulX_apply, mul_assoc]
  have hsign : Superalgebra.koszulSign r (idxParity a + idxParity b) *
      Superalgebra.koszulSign (idxParity b) r * Superalgebra.koszulSign (idxParity a) r = 1 := by
    rcases Superalgebra.eq_zero_or_eq_one r with hr | hr <;>
      rcases Superalgebra.eq_zero_or_eq_one (idxParity a) with ha | ha <;>
      rcases Superalgebra.eq_zero_or_eq_one (idxParity b) with hb | hb <;>
      simp only [hr, ha, hb] <;> decide
  rw [hleib v, map_add, hms, hcmul, smul_add, smul_smul, smul_smul, h1, hsign, one_smul]; abel

private lemma supercommutator_coordDeriv_coord (n : ℕ) (c a b : Fin (2 * n + 1)) :
    Superalgebra.supercommutator (idxParity c) (idxParity a + idxParity b)
        (coordDeriv n c) (coordMul n a ∘ₗ coordDeriv n b) =
      if c = a then coordDeriv n b else 0 := by
  have hcm : coordDeriv n c ∘ₗ coordMul n a = (if c = a then 1 else 0) +
      Superalgebra.koszulSign (idxParity c) (idxParity a) • (coordMul n a ∘ₗ coordDeriv n c) := by
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
    · simpa using eq_add_of_sub_eq (derivY_comp_mulY_sub n)
    · simp [derivY_comp_mulX, (Fin.succ_ne_zero j).symm]
    · simp [derivX_comp_mulY, Fin.succ_ne_zero i]
    · simp only [coordDeriv_succ, coordMul_succ, idxParity_succ, Superalgebra.koszulSign_one_one,
        Fin.succ_inj]
      have h := eq_sub_of_add_eq (derivX_comp_mulX_add n i j); rw [sub_eq_add_neg] at h
      split_ifs at h ⊢ <;> simpa using h
  have hcd : coordDeriv n c ∘ₗ coordDeriv n b =
      Superalgebra.koszulSign (idxParity c) (idxParity b) • (coordDeriv n b ∘ₗ coordDeriv n c) := by
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · simp
    · simp [derivY_comp_derivX]
    · simp [derivY_comp_derivX]
    · rw [coordDeriv_succ, coordDeriv_succ, idxParity_succ, idxParity_succ,
        Superalgebra.koszulSign_one_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
      exact derivX_comp_derivX_swap n i j
  rw [Superalgebra.supercommutator_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← LinearMap.comp_assoc, hcm, LinearMap.add_comp, LinearMap.smul_comp, LinearMap.comp_assoc,
    hcd, LinearMap.comp_smul, smul_smul, ← Superalgebra.koszulSign_add_right,
    ← LinearMap.comp_assoc, add_sub_cancel_right]
  split_ifs <;> simp [Module.End.one_eq_id]

private lemma supercommutator_diffMonom_coord (n m : ℕ) (S : Finset (Fin (2 * n)))
    (a b : Fin (2 * n + 1)) :
    Superalgebra.supercommutator (S.card : ZMod 2) (idxParity a + idxParity b)
        (diffMonom n m S) (coordMul n a ∘ₗ coordDeriv n b) ∈ diffConstHomog n (m + S.card) := by
  let X := coordMul n a ∘ₗ coordDeriv n b; let d := idxParity a + idxParity b
  have hcb : coordDeriv n b ∈ diffConstHomog n 1 := by
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨i, rfl⟩
    exacts [derivY_mem_diffConstHomog_one n, derivX_mem_diffConstHomog_one n i]
  have h1c (c : Fin (2 * n + 1)) :
      Superalgebra.supercommutator (idxParity c) d (coordDeriv n c) X ∈ diffConstHomog n 1 := by
    rw [supercommutator_coordDeriv_coord n c a b]; split_ifs; exacts [hcb, zero_mem _]
  have hpow (k : ℕ) : derivY n ^ k ∈ diffConstHomog n k := by
    simpa [diffMonom_eq_pow_comp_diffXList, diffXList, Module.End.one_eq_id] using
      diffMonom_mem_diffConstHomog n k ∅
  have hdt (L : List (Fin (2 * n))) : diffXList n L ∈ diffConstHomog n L.length := by
    induction L with
    | nil => simpa [diffXList] using diffMonom_mem_diffConstHomog n 0 ∅
    | cons j s ihs => exact diffConstHomog_mul_mem ihs (derivX_mem_diffConstHomog_one n j)
  have hY (k : ℕ) : Superalgebra.supercommutator 0 d (derivY n ^ k) X ∈ diffConstHomog n k := by
    induction k with
    | zero => simp [Superalgebra.supercommutator_zero_left, zero_mem]
    | succ k ih =>
      rw [pow_succ, ← zero_add (0 : ZMod 2), Superalgebra.supercommutator_mul_left]
      exact add_mem (diffConstHomog_mul_mem (hpow k) (by simpa using h1c 0))
        (units_smul_mem (diffConstHomog_mul_mem ih (derivY_mem_diffConstHomog_one n)))
  have hX (L : List (Fin (2 * n))) :
      Superalgebra.supercommutator (L.length : ZMod 2) d (diffXList n L) X ∈
        diffConstHomog n L.length := by
    induction L with
    | nil => simp [diffXList, Superalgebra.supercommutator_zero_left, zero_mem]
    | cons i t ih =>
      change Superalgebra.supercommutator ((t.length + 1 : ℕ) : ZMod 2) d
        (diffXList n t * derivX n i) X ∈ diffConstHomog n (t.length + 1)
      rw [Nat.cast_add, Nat.cast_one, Superalgebra.supercommutator_mul_left]
      exact add_mem (diffConstHomog_mul_mem (hdt t) (by simpa using h1c i.succ))
        (units_smul_mem (diffConstHomog_mul_mem ih (derivX_mem_diffConstHomog_one n i)))
  rw [diffMonom_eq_pow_comp_diffXList, ← Module.End.mul_eq_comp, ← zero_add (S.card : ZMod 2),
    Superalgebra.supercommutator_mul_left]
  have hX' := hX (S.sort (· ≤ ·)); have hdt' := hdt (S.sort (· ≤ ·))
  rw [Finset.length_sort] at hX' hdt'
  exact add_mem (diffConstHomog_mul_mem (hpow m) hX')
    (units_smul_mem (diffConstHomog_mul_mem (hY m) hdt'))

theorem supercommutator_gospAction_mem_polyDiffHomog {n k : ℕ} {p d : ZMod 2}
    {F : Module.End ℂ (SuperPoly n)} (hF : F ∈ polyDiffHomog n k)
    (hFp : TauCeti.LinearMap.IsHomogeneous F (superPolyParityGrading n)
      (superPolyParityGrading n) p)
    {x : Gosp n} (hx : x ∈ gospGrading n d) :
    Superalgebra.supercommutator p d F (gospAction n x) ∈ polyDiffHomog n k := by
  have hcoord (a b : Fin (2 * n + 1)) :
      Superalgebra.supercommutator p (idxParity a + idxParity b)
        (Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) p F)
        (coordMul n a ∘ₗ coordDeriv n b) ∈ polyDiffHomog n k := by
    let P := Superalgebra.proj (TauCeti.LinearMap.homogeneousSubmodule
      (R := ℂ) (S := ℂ) (superPolyParityGrading n) (superPolyParityGrading n)) p
    have hP (G) : Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n)
        p G = P G := (Superalgebra.proj_homogeneousSubmodule_apply _ _ p G).symm
    rw [hP]
    refine Submodule.span_induction ?_
      (by rw [map_zero, Superalgebra.supercommutator_zero_arg_left]; exact zero_mem _)
      (fun _ _ _ _ hx hy ↦ by
        rw [map_add, Superalgebra.supercommutator_add_left]; exact add_mem hx hy)
      (fun c _ _ hx ↦ by
        rw [map_smul, Superalgebra.supercommutator_smul_left]; exact Submodule.smul_mem _ c hx) hF
    rintro _ ⟨⟨⟨u, v⟩, ⟨hu, hv⟩⟩, rfl⟩; dsimp only at hu hv ⊢; rw [← hP]
    by_cases hp : ((u.2.card + v.2.card : ℕ) : ZMod 2) = p
    · rw [Superalgebra.homogeneousPart_of_isHomogeneous _ _ (hp ▸ isHomogeneous_monomDiffOp n u v),
        ← hp, Nat.cast_add, monomDiffOp_def, ← Module.End.mul_eq_comp,
        Superalgebra.supercommutator_mul_left]
      refine add_mem (mulLeftOp_comp_mem_polyDiffComponent (hu ▸ monom_mem_superPolyHomog n u.1 u.2)
          (hv ▸ supercommutator_diffMonom_coord n v.1 v.2 a b)) (units_smul_mem ?_)
      rw [supercommutator_mulLeftOp_coord n a b (monom_mem_superPolyParityGrading n u.1 u.2),
        neg_mul, smul_mul_assoc, Module.End.mul_eq_comp]
      have h1 : coordMul n a ∘ₗ coordDeriv n b ∈ polyDiffHomog n 1 := by
        simpa [glAction_single] using glAction_mem_polyDiffHomog_one n (Matrix.single a b 1)
      exact neg_mem (units_smul_mem (mulLeftOp_comp_mem_polyDiffComponent
        (polyDiffHomog_mapsTo_homog h1 (hu ▸ monom_mem_superPolyHomog n u.1 u.2))
        (hv ▸ diffMonom_mem_diffConstHomog n v.1 v.2)))
    · rw [Superalgebra.homogeneousPart_eq_zero_of_isHomogeneous_ne _ _
        (isHomogeneous_monomDiffOp n u v) hp, Superalgebra.supercommutator_zero_arg_left]
      exact zero_mem _
  have hsc_sum (s : Finset (Fin (2 * n + 1))) (g : Fin (2 * n + 1) → Module.End ℂ (SuperPoly n)) :
      Superalgebra.supercommutator p d F (∑ i ∈ s, g i) =
        ∑ i ∈ s, Superalgebra.supercommutator p d F (g i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Superalgebra.supercommutator_add_right, ih, Finset.sum_insert ha]
  have hgl {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ} (hM : M ∈ glGrading n d) :
      Superalgebra.supercommutator p d F (glAction n M) ∈ polyDiffHomog n k := by
    rw [glAction_apply, hsc_sum]
    refine Submodule.sum_mem _ fun a _ ↦ ?_; rw [hsc_sum]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    by_cases hab : idxParity a + idxParity b = d
    · rw [Superalgebra.supercommutator_smul_right]
      refine Submodule.smul_mem _ _ ?_
      rw [← Superalgebra.homogeneousPart_of_isHomogeneous _ _ hFp, ← hab]; exact hcoord a b
    · rw [hM a b hab, zero_smul, Superalgebra.supercommutator_zero_arg_right]; exact zero_mem _
  rw [gospAction_apply, Superalgebra.supercommutator_add_right,
    Superalgebra.supercommutator_smul_right, eulerOp_eq_glAction_one]
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
  · exact add_mem (Submodule.smul_mem _ _ (hgl (SetLike.one_mem_graded _)))
      (hgl (Superalgebra.mem_subGrading_iff.mp (mem_gospGrading_zero_iff.mp hx)))
  · obtain ⟨hx1, hx2⟩ := mem_gospGrading_one_iff.mp hx; rw [hx1, zero_smul, zero_add]
    exact hgl (Superalgebra.mem_subGrading_iff.mp hx2)

/-- An operator in `𝒫𝒟^k(V)` is `gosp(1|2n)`-invariant iff its even and odd parts supercommute
with `gospAction` on `𝒫^k(V)`. -/
theorem mem_polyDiffInvariant_iff_on_homog {n k : ℕ} {F : Module.End ℂ (SuperPoly n)}
    (hF : F ∈ polyDiffHomog n k) :
    (⟨F, polyDiffHomog_le_polyDiffOp n k hF⟩ : PolyDiffOp n) ∈ polyDiffInvariant n ↔
      ∀ (d : ZMod 2) (x : Gosp n), x ∈ gospGrading n d →
        (∀ p ∈ superPolyHomog n k,
          Superalgebra.supercommutator 0 d
            (Superalgebra.homogeneousPart (superPolyParityGrading n)
              (superPolyParityGrading n) 0 F) (gospAction n x) p = 0) ∧
        (∀ p ∈ superPolyHomog n k,
          Superalgebra.supercommutator 1 d
            (Superalgebra.homogeneousPart (superPolyParityGrading n)
              (superPolyParityGrading n) 1 F) (gospAction n x) p = 0) := by
  rw [mem_polyDiffInvariant_iff]
  refine ⟨fun h d x hx ↦ ⟨fun p _ ↦ by rw [(h d x hx).1]; rfl, fun p _ ↦ by rw [(h d x hx).2]; rfl⟩,
    fun h d x hx ↦ ?_⟩
  have hkill (r : ZMod 2) (hr : ∀ p ∈ superPolyHomog n k,
      Superalgebra.supercommutator r d (Superalgebra.homogeneousPart (superPolyParityGrading n)
        (superPolyParityGrading n) r F) (gospAction n x) p = 0) :
      Superalgebra.supercommutator r d (Superalgebra.homogeneousPart (superPolyParityGrading n)
        (superPolyParityGrading n) r F) (gospAction n x) = 0 := by
    have hmem := supercommutator_gospAction_mem_polyDiffHomog
      (homogeneousPart_mem_polyDiffHomog hF r)
      (Superalgebra.isHomogeneous_homogeneousPart _ _ r F) hx
    exact congrArg Subtype.val ((polyDiffHomog_restrict_bijective n k).injective
      ((LinearMap.ext fun p ↦ Subtype.ext (hr p.1 p.2)).trans (map_zero _).symm) :
      (⟨_, hmem⟩ : polyDiffHomog n k) = 0)
  exact ⟨hkill 0 (h d x hx).1, hkill 1 (h d x hx).2⟩

end FiltrationAndInvariance

end Papers.arxiv_2011_08357
