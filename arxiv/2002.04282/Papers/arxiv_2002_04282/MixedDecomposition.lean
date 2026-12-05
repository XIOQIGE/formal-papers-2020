module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Bès, Christian Choffrut, "Theories
   of real addition with and without a predicate for integers", arXiv:2002.04282 (v1),
   https://arxiv.org/abs/2002.04282, DOI: https://doi.org/10.23638/LMCS-17(2:18)2021. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Papers.arxiv_2002_04282.MixedQE

/-!
# Canonical Integer-Fractional Separation, Bounded Restrictions, and Local Translations

Canonical separation of integer and fractional parts for $\langle \mathbb{R}, +, <, \mathbb{Z}
\rangle$-definable sets, $\langle \mathbb{R}, +, <, 1 \rangle$-definability of bounded
restrictions, and local translation indistinguishability of neighborhoods between
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$ and $\langle \mathbb{R}, +, <, 1 \rangle$ for Alexis
Bès and Christian Choffrut, *"Theories of real addition with and without a predicate for integers"*
(`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `IsIntOrderDefinable.isLargeDefinable_intCast`, `IsLargeDefinable.of_intRealSum`: converse
  definability of embedded $\langle \mathbb{Z}, +, < \rangle$-definable relations and mixed sums
  $I + F$ in $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$.
- `fracTileAt`, `IsCanonicalIntFracDecomp`, `IsLargeDefinable.exists_partition_int_frac_decomp`,
  `IsLargeDefinable.exists_canonicalIntFracDecomp`, `IsCanonicalIntFracDecomp.unique`: existence and
  uniqueness of the canonical integer-fractional decomposition
  $X = \bigcup_{k=1}^K (X_k^{(I)} + X_k^{(F)})$ (`\label{th:separation-integer-fractional}`).
- `ratClosedBox`, `IsLargeDefinable.inter_ratClosedBox_isSmallDefinable`,
  `IsLargeDefinable.inter_bounded_isSmallDefinable`: $\langle \mathbb{R}, +, <, 1
  \rangle$-definability of bounded restrictions (`\label{le:restriction-to-bounded-domain}`).
- `IsLargeDefinable.exists_smallDefinable_local_translation`: local translation correspondence
  between neighborhoods of $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable and
  $\langle \mathbb{R}, +, <, 1 \rangle$-definable relations (`\label{le:Ss-Ls-neighborhoods}`).

## Source correspondence

- Section 2 (`\label{sec:prelim}`): Theorem `\label{th:separation-integer-fractional}`, Lemma
  `\label{le:restriction-to-bounded-domain}`, and Lemma `\label{le:Ss-Ls-neighborhoods}`.
-/

public section

namespace Papers.arxiv_2002_04282

open FirstOrder FirstOrder.Language Set

/-! ### Converse Definability of Mixed Sums in $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$ -/

private lemma realize_onTerm_intCast {β : Type*} (t : smallLang.Term β) (w : β → ℤ) :
    (smallToLargeLHom.onTerm t).realize (fun b ↦ (w b : ℝ)) = ((t.realize w : ℤ) : ℝ) := by
  induction t with
  | var b => rfl
  | func f ts ih =>
    cases f with
    | one => exact Int.cast_one.symm
    | add =>
      change (smallToLargeLHom.onTerm (ts 0)).realize _ +
          (smallToLargeLHom.onTerm (ts 1)).realize _ =
        (((ts 0).realize w + (ts 1).realize w : ℤ) : ℝ)
      rw [ih 0, ih 1, Int.cast_add]

private def relativizeIntBoundedFormula {α : Type*} :
    ∀ {k : ℕ}, smallLang.BoundedFormula α k → largeLang.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (smallToLargeLHom.onTerm t₁) (smallToLargeLHom.onTerm t₂)
  | _, .rel .lt ts => .rel LargeLangRel.lt (fun i ↦ smallToLargeLHom.onTerm (ts i))
  | _, .imp f₁ f₂ => (relativizeIntBoundedFormula f₁).imp (relativizeIntBoundedFormula f₂)
  | k, .all f =>
      ((BoundedFormula.rel LargeLangRel.isInt (fun _ ↦ .var (Sum.inr (Fin.last k)))).imp
        (relativizeIntBoundedFormula f)).all

private lemma sumElim_intCast {α : Type*} {k : ℕ} (v : α → ℤ) (xs : Fin k → ℤ) :
    Sum.elim (fun a ↦ (v a : ℝ)) (fun j ↦ (xs j : ℝ)) =
      fun x ↦ ((Sum.elim v xs x : ℤ) : ℝ) := by
  ext x; cases x <;> rfl

private lemma realize_relativizeIntBoundedFormula {α : Type*} {k : ℕ}
    (φ : smallLang.BoundedFormula α k) (v : α → ℤ) (xs : Fin k → ℤ) :
    (relativizeIntBoundedFormula φ).Realize (fun a ↦ (v a : ℝ)) (fun j ↦ (xs j : ℝ)) ↔
      φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change (smallToLargeLHom.onTerm t₁).realize _ = (smallToLargeLHom.onTerm t₂).realize _ ↔
      t₁.realize _ = t₂.realize _
    rw [sumElim_intCast, realize_onTerm_intCast, realize_onTerm_intCast, Int.cast_inj]
  | rel R ts =>
    cases R with
    | lt =>
      change (smallToLargeLHom.onTerm (ts 0)).realize _ <
          (smallToLargeLHom.onTerm (ts 1)).realize _ ↔
        (ts 0).realize _ < (ts 1).realize _
      rw [sumElim_intCast, realize_onTerm_intCast, realize_onTerm_intCast, Int.cast_lt]
  | imp f₁ f₂ ih₁ ih₂ => exact imp_congr (ih₁ xs) (ih₂ xs)
  | @all k f ih =>
    simp only [relativizeIntBoundedFormula, BoundedFormula.Realize, largeLang_relMap_isInt,
      Term.realize_var, Sum.elim_inr, Fin.snoc_last]
    have hsnoc (z : ℤ) :
        @Fin.snoc k (fun _ ↦ ℝ) (fun j ↦ (xs j : ℝ)) (z : ℝ) =
          fun j ↦ (@Fin.snoc k (fun _ ↦ ℤ) xs z j : ℝ) := by
      ext j; exact Fin.lastCases (by simp) (fun i ↦ by simp) j
    refine ⟨fun h z ↦ ?_, fun h r ⟨z, hr⟩ ↦ ?_⟩
    · exact (ih (Fin.snoc xs z)).mp (hsnoc z ▸ h (z : ℝ) ⟨z, rfl⟩)
    · rw [hr, hsnoc z]; exact (ih (Fin.snoc xs z)).mpr (h z)

private lemma realize_relativizeIntFormula {n : ℕ} (φ : smallLang.Formula (Fin n))
    (z : Fin n → ℤ) :
    Formula.Realize (L := largeLang) (relativizeIntBoundedFormula φ) (intCastVec z) ↔
      φ.Realize z := by
  rw [Formula.Realize, Formula.Realize, intCastVec_def]
  exact (iff_of_eq (congr rfl (Subsingleton.elim _ _))).trans
    ((realize_relativizeIntBoundedFormula φ z Fin.elim0).trans
      (iff_of_eq (congr rfl (Subsingleton.elim _ _))))

/-- For every $\langle \mathbb{Z}, +, < \rangle$-definable relation $I \subseteq \mathbb{Z}^n$, its
embedded image `intCastVec '' I` in $\mathbb{R}^n$ is $\langle \mathbb{R}, +, <, \mathbb{Z}
\rangle$-definable. -/
theorem IsIntOrderDefinable.isLargeDefinable_intCast {n : ℕ} {I : Set (Fin n → ℤ)}
    (hI : IsIntOrderDefinable I) : IsLargeDefinable (intCastVec '' I) := by
  rcases isIntOrderDefinable_iff.mp hI with ⟨φ, rfl⟩
  let ψ : largeLang.Formula (Fin n) := relativizeIntBoundedFormula φ
  let S₁ : Set (Fin n → ℝ) := Set.ofPred ψ.Realize
  let S₂ : Set (Fin n → ℝ) :=
    ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x ∘ fun _ : Fin 1 ↦ i) ⁻¹' intRealSet
  have hS₁ : IsLargeDefinable S₁ := isLargeDefinable_iff.mpr ⟨ψ, rfl⟩
  have hS₂ : IsLargeDefinable S₂ :=
    isLargeDefinable_iInter_of_finite fun i ↦ isLargeDefinable_intRealSet.preimage_comp _
  suffices intCastVec '' Set.ofPred φ.Realize = S₁ ∩ S₂ by
    rw [this]; exact hS₁.inter hS₂
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, S₁, S₂, Set.mem_iInter,
    Set.mem_preimage, mem_intRealSet_iff, Function.comp_apply]
  refine ⟨fun ⟨z, hz, hx⟩ ↦ ?_, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
  · subst hx
    exact ⟨(realize_relativizeIntFormula φ z).mpr hz, fun i ↦ ⟨z i, intCastVec_apply z i⟩⟩
  · choose z hz using hx₂
    have hxz : intCastVec z = x := funext fun i ↦ (intCastVec_apply z i).trans (hz i).symm
    exact ⟨z, (realize_relativizeIntFormula φ z).mp (hxz.symm ▸ hx₁), hxz⟩

/-- If $I \subseteq \mathbb{Z}^n$ is $\langle \mathbb{Z}, +, < \rangle$-definable and
$F \subseteq \mathbb{R}^n$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable, then the mixed sum
$I + F \subseteq \mathbb{R}^n$ is $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable. -/
theorem IsLargeDefinable.of_intRealSum {n : ℕ} {I : Set (Fin n → ℤ)} {F : Set (Fin n → ℝ)}
    (hI : IsIntOrderDefinable I) (hF : IsSmallDefinable F) :
    IsLargeDefinable (intRealSum I F) := by
  let idx0 (i : Fin n) : Fin (3 * n) := ⟨i.1, by omega⟩
  let idx1 (i : Fin n) : Fin (3 * n) := ⟨n + i.1, by omega⟩
  let idx2 (i : Fin n) : Fin (3 * n) := ⟨2 * n + i.1, by omega⟩
  let S_I : Set (Fin (3 * n) → ℝ) := (fun w ↦ w ∘ idx1) ⁻¹' (intCastVec '' I)
  let S_F : Set (Fin (3 * n) → ℝ) := (fun w ↦ w ∘ idx2) ⁻¹' F
  let eqCoord (i : Fin n) : Set (Fin (3 * n) → ℝ) :=
    Set.ofPred
      (Formula.Realize (L := largeLang)
        (.equal (.var (Sum.inl (idx0 i)))
          (.func .add ![.var (Sum.inl (idx1 i)), .var (Sum.inl (idx2 i))])))
  have hS_I : IsLargeDefinable S_I := hI.isLargeDefinable_intCast.preimage_comp idx1
  have hS_F : IsLargeDefinable S_F := hF.isLargeDefinable.preimage_comp idx2
  have hEqCoord : ∀ i, IsLargeDefinable (eqCoord i) := fun i ↦ isLargeDefinable_iff.mpr ⟨_, rfl⟩
  have hProj : intRealSum I F =
      (fun w : Fin (3 * n) → ℝ ↦ w ∘ idx0) '' (S_I ∩ S_F ∩ ⋂ i : Fin n, eqCoord i) := by
    ext x
    simp only [mem_intRealSum_iff, Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, S_I, S_F,
      eqCoord, Set.mem_preimage, Set.mem_ofPred_eq]
    have hRealize (w : Fin (3 * n) → ℝ) (i : Fin n) :
        Formula.Realize (L := largeLang)
          (.equal (.var (Sum.inl (idx0 i)))
            (.func .add ![.var (Sum.inl (idx1 i)), .var (Sum.inl (idx2 i))])) w ↔
          w (idx0 i) = w (idx1 i) + w (idx2 i) := by
      rfl
    simp only [hRealize]
    refine ⟨fun ⟨z, hz, f, hf, hx⟩ ↦ ?_, fun ⟨w, ⟨⟨⟨z, hz, hwz⟩, hwf⟩, hweq⟩, hwx⟩ ↦ ?_⟩
    · let w : Fin (3 * n) → ℝ := fun k ↦
        if hk1 : k.1 < n then x ⟨k.1, hk1⟩
        else if hk2 : k.1 < 2 * n then (z ⟨k.1 - n, by omega⟩ : ℝ)
        else f ⟨k.1 - 2 * n, by omega⟩
      have hw0 : w ∘ idx0 = x := by ext i; simp [w, idx0, i.2]
      have hw1 : w ∘ idx1 = intCastVec z := by
        ext i
        have h1 : ¬ (n + i.1 < n) := by omega
        have h2 : n + i.1 < 2 * n := by omega
        simp [w, idx1, h1, h2]
      have hw2 : w ∘ idx2 = f := by
        ext i
        have h1 : ¬ (2 * n + i.1 < n) := by omega
        have h2 : ¬ (2 * n + i.1 < 2 * n) := by omega
        have hsub : 2 * n + i.1 - 2 * n = i.1 := by omega
        simp [w, idx2, h1, h2, hsub]
      refine ⟨w, ⟨⟨⟨z, hz, hw1.symm⟩, hw2.symm ▸ hf⟩, fun i ↦ ?_⟩, hw0⟩
      have h0i := congr_fun hw0 i
      have h1i := congr_fun hw1 i
      have h2i := congr_fun hw2 i
      simp only [Function.comp_apply, intCastVec_apply] at h0i h1i h2i
      rw [h0i, h1i, h2i, hx]; simp
    · refine ⟨z, hz, w ∘ idx2, hwf, ?_⟩
      ext i
      have hwzi := congr_fun hwz i
      simp only [Function.comp_apply] at hwzi
      rw [← hwx]
      simp only [Function.comp_apply, Pi.add_apply, hweq i, hwzi]
  rw [hProj]
  exact ((hS_I.inter hS_F).inter (isLargeDefinable_iInter_of_finite hEqCoord)).image_comp idx0

/-! ### Theorem 2.3: Canonical Separation of Integer and Fractional Parts -/

/-- The fractional tile of $X \subseteq \mathbb{R}^n$ at $z \in \mathbb{Z}^n$, consisting of all
$f \in [0, 1)^n$ such that $z + f \in X$. -/
def fracTileAt {n : ℕ} (X : Set (Fin n → ℝ)) (z : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {f ∈ unitHalfOpenCube n | intCastVec z + f ∈ X}

lemma fracTileAt_def {n : ℕ} (X : Set (Fin n → ℝ)) (z : Fin n → ℤ) :
    fracTileAt X z = {f ∈ unitHalfOpenCube n | intCastVec z + f ∈ X} := by rfl

@[simp, grind =]
lemma mem_fracTileAt_iff {n : ℕ} {X : Set (Fin n → ℝ)} {z : Fin n → ℤ} {f : Fin n → ℝ} :
    f ∈ fracTileAt X z ↔ f ∈ unitHalfOpenCube n ∧ intCastVec z + f ∈ X := by rfl

/-- Canonical non-redundant integer-fractional decomposition $X = \bigcup_{k=1}^K (X_k^{(I)} +
X_k^{(F)})$ (`\label{th:separation-integer-fractional}`), where the $X_k^{(I)}$ are nonempty,
pairwise disjoint, and $\langle \mathbb{Z}, +, < \rangle$-definable, and the $X_k^{(F)}$ are
nonempty, pairwise distinct subsets of $[0, 1)^n$ that are $\langle \mathbb{R}, +, <, 1
\rangle$-definable. -/
def IsCanonicalIntFracDecomp {n K : ℕ} (X : Set (Fin n → ℝ))
    (XI : Fin K → Set (Fin n → ℤ)) (XF : Fin K → Set (Fin n → ℝ)) : Prop :=
  Pairwise (fun j k ↦ Disjoint (XI j) (XI k)) ∧
    (∀ k, (XI k).Nonempty) ∧
    (∀ k, IsIntOrderDefinable (XI k)) ∧
    Function.Injective XF ∧
    (∀ k, XF k ⊆ unitHalfOpenCube n) ∧
    (∀ k, (XF k).Nonempty) ∧
    (∀ k, IsSmallDefinable (XF k)) ∧
    X = ⋃ k, intRealSum (XI k) (XF k)

lemma isCanonicalIntFracDecomp_def {n K : ℕ} (X : Set (Fin n → ℝ))
    (XI : Fin K → Set (Fin n → ℤ)) (XF : Fin K → Set (Fin n → ℝ)) :
    IsCanonicalIntFracDecomp X XI XF =
      (Pairwise (fun j k ↦ Disjoint (XI j) (XI k)) ∧
        (∀ k, (XI k).Nonempty) ∧
        (∀ k, IsIntOrderDefinable (XI k)) ∧
        Function.Injective XF ∧
        (∀ k, XF k ⊆ unitHalfOpenCube n) ∧
        (∀ k, (XF k).Nonempty) ∧
        (∀ k, IsSmallDefinable (XF k)) ∧
        X = ⋃ k, intRealSum (XI k) (XF k)) := by rfl

lemma isCanonicalIntFracDecomp_iff {n K : ℕ} {X : Set (Fin n → ℝ)}
    {XI : Fin K → Set (Fin n → ℤ)} {XF : Fin K → Set (Fin n → ℝ)} :
    IsCanonicalIntFracDecomp X XI XF ↔
      Pairwise (fun j k ↦ Disjoint (XI j) (XI k)) ∧
        (∀ k, (XI k).Nonempty) ∧
        (∀ k, IsIntOrderDefinable (XI k)) ∧
        Function.Injective XF ∧
        (∀ k, XF k ⊆ unitHalfOpenCube n) ∧
        (∀ k, (XF k).Nonempty) ∧
        (∀ k, IsSmallDefinable (XF k)) ∧
        X = ⋃ k, intRealSum (XI k) (XF k) := by rfl

private lemma fracTileAt_eq_of_mem_disjoint {n K : ℕ} {X : Set (Fin n → ℝ)}
    {XI : Fin K → Set (Fin n → ℤ)} {XF : Fin K → Set (Fin n → ℝ)}
    (hdisj : Pairwise (fun j k ↦ Disjoint (XI j) (XI k)))
    (hsub : ∀ k, XF k ⊆ unitHalfOpenCube n)
    (hX_eq : X = ⋃ k, intRealSum (XI k) (XF k))
    {k : Fin K} {z : Fin n → ℤ} (hz : z ∈ XI k) :
    fracTileAt X z = XF k := by
  ext f
  simp only [mem_fracTileAt_iff, hX_eq, Set.mem_iUnion, mem_intRealSum_iff]
  refine ⟨fun ⟨hfcube, j, z', hz', f', hf', heq⟩ ↦ ?_, fun hf ↦ ⟨hsub k hf, k, z, hz, f, hf, rfl⟩⟩
  have hzf1 := eq_floor_and_fract_of_mem_unitHalfOpenCube hfcube (rfl : intCastVec z + f = _)
  have hzf2 := eq_floor_and_fract_of_mem_unitHalfOpenCube (hsub j hf') heq
  have hzz : z = z' := hzf1.1.trans hzf2.1.symm
  have hff : f = f' := hzf1.2.trans hzf2.2.symm
  subst hzz hff
  by_cases hjk : j = k
  · subst hjk; exact hf'
  · exact False.elim (Set.disjoint_left.mp (hdisj hjk) hz' hz)

/-- Partition form of Theorem `\label{th:separation-integer-fractional}`: every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$ admits
a finite decomposition $X = \bigcup_{k=1}^K (X_k^{(I)} + X_k^{(F)})$ where $(X_k^{(I)})_k$ is a
partition of $\mathbb{Z}^n$ into nonempty $\langle \mathbb{Z}, +, < \rangle$-definable pieces and
the tiles $X_k^{(F)} \subseteq [0, 1)^n$ are pairwise distinct and
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem IsLargeDefinable.exists_partition_int_frac_decomp {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    ∃ (K : ℕ) (XI : Fin K → Set (Fin n → ℤ)) (XF : Fin K → Set (Fin n → ℝ)),
      Pairwise (fun j k ↦ Disjoint (XI j) (XI k)) ∧
        (⋃ k, XI k) = Set.univ ∧
        (∀ k, (XI k).Nonempty) ∧
        (∀ k, IsIntOrderDefinable (XI k)) ∧
        Function.Injective XF ∧
        (∀ k, XF k ⊆ unitHalfOpenCube n) ∧
        (∀ k, IsSmallDefinable (XF k)) ∧
        X = ⋃ k, intRealSum (XI k) (XF k) := by
  classical
  rcases hX.exists_raw_int_frac_union with ⟨m, A, B, hA, hB_sub, hB, hX_eq⟩
  let cellI (mask : Fin m → Bool) : Set (Fin n → ℤ) :=
    ⋂ j : Fin m, if mask j then A j else (A j)ᶜ
  let cellF (mask : Fin m → Bool) : Set (Fin n → ℝ) :=
    ⋃ j ∈ Finset.univ.filter (fun j ↦ mask j = true), B j
  let maskOf (z : Fin n → ℤ) : Fin m → Bool := fun j ↦ decide (z ∈ A j)
  have hcellI_def (mask : Fin m → Bool) : IsIntOrderDefinable (cellI mask) :=
    isIntOrderDefinable_iInter_of_finite fun j ↦ by
      split_ifs
      · exact hA j
      · exact (hA j).compl
  have hcellF_def (mask : Fin m → Bool) : IsSmallDefinable (cellF mask) :=
    isSmallDefinable_biUnion_finset hB _
  have hcellF_sub (mask : Fin m → Bool) : cellF mask ⊆ unitHalfOpenCube n :=
    Set.iUnion₂_subset fun j _ ↦ hB_sub j
  have hmem_cellI (z : Fin n → ℤ) (mask : Fin m → Bool) :
      z ∈ cellI mask ↔ mask = maskOf z := by
    simp only [cellI, maskOf, Set.mem_iInter, funext_iff]
    refine forall_congr' fun j ↦ ?_
    cases mask j <;> simp
  have hfrac_eq (z : Fin n → ℤ) : fracTileAt X z = cellF (maskOf z) := by
    ext f
    simp only [mem_fracTileAt_iff, cellF, maskOf, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, Set.mem_iUnion, hX_eq, mem_intRealSum_iff]
    refine ⟨fun ⟨hfcube, j, z', hz', f', hf', heq⟩ ↦ ?_,
      fun ⟨j, hzj, hfj⟩ ↦ ⟨hB_sub j hfj, j, z, hzj, f, hfj, rfl⟩⟩
    have h1 := eq_floor_and_fract_of_mem_unitHalfOpenCube hfcube (rfl : intCastVec z + f = _)
    have h2 := eq_floor_and_fract_of_mem_unitHalfOpenCube (hB_sub j hf') heq
    have hzz : z = z' := h1.1.trans h2.1.symm
    have hff : f = f' := h1.2.trans h2.2.symm
    subst hzz hff
    exact ⟨j, hz', hf'⟩
  let activeMasks : Finset (Fin m → Bool) :=
    Finset.univ.filter (fun mask ↦ (cellI mask).Nonempty)
  let tiles : Finset (Set (Fin n → ℝ)) := activeMasks.image cellF
  let e : Fin tiles.card ≃ tiles := tiles.equivFin.symm
  let XF (k : Fin tiles.card) : Set (Fin n → ℝ) := (e k).1
  let XI (k : Fin tiles.card) : Set (Fin n → ℤ) :=
    ⋃ mask ∈ activeMasks.filter (fun mask ↦ cellF mask = XF k), cellI mask
  have hXF_inj : Function.Injective XF := Subtype.val_injective.comp e.injective
  have hXF_mem (k : Fin tiles.card) : ∃ mask ∈ activeMasks, cellF mask = XF k :=
    Finset.mem_image.mp (e k).2
  have hdisj : Pairwise (fun j k ↦ Disjoint (XI j) (XI k)) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro z hzj hzk
    simp only [XI, Set.mem_iUnion, Finset.mem_filter] at hzj hzk
    rcases hzj with ⟨m₁, ⟨_, hm₁⟩, hz₁⟩
    rcases hzk with ⟨m₂, ⟨_, hm₂⟩, hz₂⟩
    rw [hmem_cellI] at hz₁ hz₂
    exact hjk (hXF_inj (hm₁.symm.trans ((congr_arg cellF (hz₁.trans hz₂.symm)).trans hm₂)))
  have huniv : (⋃ k, XI k) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hact : maskOf z ∈ activeMasks :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, (hmem_cellI z _).mpr rfl⟩
    have htile : cellF (maskOf z) ∈ tiles := Finset.mem_image_of_mem cellF hact
    let k : Fin tiles.card := e.symm ⟨cellF (maskOf z), htile⟩
    have hXFk : XF k = cellF (maskOf z) := by simp [XF, k]
    refine ⟨k, ?_⟩
    simp only [XI, Set.mem_iUnion, Finset.mem_filter]
    exact ⟨maskOf z, ⟨hact, hXFk.symm⟩, (hmem_cellI z _).mpr rfl⟩
  have hXI_ne (k : Fin tiles.card) : (XI k).Nonempty := by
    rcases hXF_mem k with ⟨mask, hmask, hF⟩
    rcases (Finset.mem_filter.mp hmask).2 with ⟨z, hz⟩
    exact ⟨z, Set.mem_biUnion (Finset.mem_filter.mpr ⟨hmask, hF⟩) hz⟩
  have hXI_def (k : Fin tiles.card) : IsIntOrderDefinable (XI k) :=
    isIntOrderDefinable_biUnion_finset hcellI_def _
  have hXF_sub (k : Fin tiles.card) : XF k ⊆ unitHalfOpenCube n := by
    rcases hXF_mem k with ⟨mask, _, hF⟩; exact hF ▸ hcellF_sub mask
  have hXF_def (k : Fin tiles.card) : IsSmallDefinable (XF k) := by
    rcases hXF_mem k with ⟨mask, _, hF⟩; exact hF ▸ hcellF_def mask
  refine ⟨tiles.card, XI, XF, hdisj, huniv, hXI_ne, hXI_def, hXF_inj, hXF_sub, hXF_def, ?_⟩
  ext x
  simp only [Set.mem_iUnion, mem_intRealSum_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨k, z, hz, f, hf, hx_eq⟩ ↦ ?_⟩
  · let z : Fin n → ℤ := fun i ↦ ⌊x i⌋
    let f : Fin n → ℝ := fun i ↦ Int.fract (x i)
    have hfcube : f ∈ unitHalfOpenCube n :=
      mem_unitHalfOpenCube_iff.mpr fun i ↦ ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩
    have hxzf : x = intCastVec z + f := by ext i; simp [z, f, Int.floor_add_fract]
    have hfz : f ∈ cellF (maskOf z) := by
      rw [← hfrac_eq z, mem_fracTileAt_iff]; exact ⟨hfcube, hxzf ▸ hx⟩
    rcases Set.mem_iUnion.mp (huniv ▸ Set.mem_univ z) with ⟨k, hzk⟩
    have hXFk : XF k = cellF (maskOf z) := by
      simp only [XI, Set.mem_iUnion, Finset.mem_filter] at hzk
      rcases hzk with ⟨mask, ⟨_, hF⟩, hzm⟩
      rw [hmem_cellI] at hzm
      exact hF.symm.trans (congr_arg cellF hzm)
    exact ⟨k, z, hzk, f, hXFk.symm ▸ hfz, hxzf⟩
  · simp only [XI, Set.mem_iUnion, Finset.mem_filter] at hz
    rcases hz with ⟨mask, ⟨_, hF⟩, hzm⟩
    rw [hmem_cellI] at hzm
    have hfz : f ∈ fracTileAt X z := by
      rw [hfrac_eq z, ← hzm, hF]; exact hf
    exact hx_eq.symm ▸ (mem_fracTileAt_iff.mp hfz).2

/-- Existence half of Theorem `\label{th:separation-integer-fractional}`: every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$ admits
a canonical integer-fractional decomposition. -/
theorem IsLargeDefinable.exists_canonicalIntFracDecomp {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    ∃ (K : ℕ) (XI : Fin K → Set (Fin n → ℤ)) (XF : Fin K → Set (Fin n → ℝ)),
      IsCanonicalIntFracDecomp X XI XF := by
  classical
  rcases hX.exists_partition_int_frac_decomp with
    ⟨K, XI, XF, hdisj, _, hXI_ne, hXI_def, hXF_inj, hXF_sub, hXF_def, hX_eq⟩
  let S : Finset (Fin K) := Finset.univ.filter (fun k ↦ (XF k).Nonempty)
  let e : Fin S.card ≃ S := S.equivFin.symm
  let XI' (i : Fin S.card) : Set (Fin n → ℤ) := XI (e i).1
  let XF' (i : Fin S.card) : Set (Fin n → ℝ) := XF (e i).1
  refine ⟨S.card, XI', XF', ?_, fun i ↦ hXI_ne (e i).1, fun i ↦ hXI_def (e i).1,
    hXF_inj.comp (Subtype.val_injective.comp e.injective), fun i ↦ hXF_sub (e i).1,
    fun i ↦ (Finset.mem_filter.mp (e i).2).2, fun i ↦ hXF_def (e i).1, ?_⟩
  · intro i j hij
    exact hdisj fun h ↦ hij (e.injective (Subtype.ext h))
  · rw [hX_eq]
    ext x
    simp only [Set.mem_iUnion, mem_intRealSum_iff]
    refine ⟨fun ⟨k, z, hz, f, hf, hx⟩ ↦ ?_,
      fun ⟨i, z, hz, f, hf, hx⟩ ↦ ⟨(e i).1, z, hz, f, hf, hx⟩⟩
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, f, hf⟩
    let i : Fin S.card := e.symm ⟨k, hkS⟩
    have hei : (e i).1 = k := by simp [i]
    exact ⟨i, z, by simpa [XI', hei] using hz, f, by simpa [XF', hei] using hf, hx⟩

private lemma mem_XI_iff_fracTileAt_eq {n K : ℕ} {X : Set (Fin n → ℝ)}
    {XI : Fin K → Set (Fin n → ℤ)} {XF : Fin K → Set (Fin n → ℝ)}
    (h : IsCanonicalIntFracDecomp X XI XF) (k : Fin K) (z : Fin n → ℤ) :
    z ∈ XI k ↔ fracTileAt X z = XF k := by
  rcases h with ⟨hdisj, _, _, hXF_inj, hXF_sub, hXF_ne, _, hX_eq⟩
  refine ⟨fracTileAt_eq_of_mem_disjoint hdisj hXF_sub hX_eq, fun htile ↦ ?_⟩
  rcases hXF_ne k with ⟨f, hf⟩
  have hfz : f ∈ fracTileAt X z := htile.symm ▸ hf
  rcases mem_fracTileAt_iff.mp hfz with ⟨hfcube, hzx⟩
  rw [hX_eq] at hzx
  rcases Set.mem_iUnion.mp hzx with ⟨j, hzj⟩
  rcases mem_intRealSum_iff.mp hzj with ⟨z', hz', f', hf', heq⟩
  have h1 := eq_floor_and_fract_of_mem_unitHalfOpenCube hfcube (rfl : intCastVec z + f = _)
  have h2 := eq_floor_and_fract_of_mem_unitHalfOpenCube (hXF_sub j hf') heq
  have hzz : z = z' := h1.1.trans h2.1.symm
  subst hzz
  have htile_j : fracTileAt X z = XF j :=
    fracTileAt_eq_of_mem_disjoint hdisj hXF_sub hX_eq hz'
  have hjk : j = k := hXF_inj (htile_j.symm.trans htile)
  exact hjk ▸ hz'

private lemma exists_tile_eq_of_canonical {n K₁ K₂ : ℕ} {X : Set (Fin n → ℝ)}
    {XI₁ : Fin K₁ → Set (Fin n → ℤ)} {XF₁ : Fin K₁ → Set (Fin n → ℝ)}
    {XI₂ : Fin K₂ → Set (Fin n → ℤ)} {XF₂ : Fin K₂ → Set (Fin n → ℝ)}
    (h₁ : IsCanonicalIntFracDecomp X XI₁ XF₁) (h₂ : IsCanonicalIntFracDecomp X XI₂ XF₂)
    (k₁ : Fin K₁) : ∃ k₂ : Fin K₂, XF₁ k₁ = XF₂ k₂ := by
  rcases h₁.2.1 k₁ with ⟨z, hz⟩
  have htile₁ : fracTileAt X z = XF₁ k₁ := (mem_XI_iff_fracTileAt_eq h₁ k₁ z).mp hz
  rcases h₁.2.2.2.2.2.1 k₁ with ⟨f, hf⟩
  have hfz : f ∈ fracTileAt X z := htile₁.symm ▸ hf
  rcases mem_fracTileAt_iff.mp hfz with ⟨hfcube, hzx⟩
  rw [h₂.2.2.2.2.2.2.2] at hzx
  rcases Set.mem_iUnion.mp hzx with ⟨k₂, hk₂⟩
  rcases mem_intRealSum_iff.mp hk₂ with ⟨z', hz', f', hf', heq⟩
  have e1 := eq_floor_and_fract_of_mem_unitHalfOpenCube hfcube (rfl : intCastVec z + f = _)
  have e2 := eq_floor_and_fract_of_mem_unitHalfOpenCube (h₂.2.2.2.2.1 k₂ hf') heq
  have hzz : z = z' := e1.1.trans e2.1.symm
  subst hzz
  exact ⟨k₂, htile₁.symm.trans ((mem_XI_iff_fracTileAt_eq h₂ k₂ z).mp hz')⟩

/-- Uniqueness half of Theorem `\label{th:separation-integer-fractional}`: any two canonical
integer-fractional decompositions of $X \subseteq \mathbb{R}^n$ agree up to a unique permutation of
their index sets. -/
theorem IsCanonicalIntFracDecomp.unique {n K₁ K₂ : ℕ} {X : Set (Fin n → ℝ)}
    {XI₁ : Fin K₁ → Set (Fin n → ℤ)} {XF₁ : Fin K₁ → Set (Fin n → ℝ)}
    {XI₂ : Fin K₂ → Set (Fin n → ℤ)} {XF₂ : Fin K₂ → Set (Fin n → ℝ)}
    (h₁ : IsCanonicalIntFracDecomp X XI₁ XF₁)
    (h₂ : IsCanonicalIntFracDecomp X XI₂ XF₂) :
    ∃ σ : Fin K₁ ≃ Fin K₂, (∀ k, XI₁ k = XI₂ (σ k)) ∧ (∀ k, XF₁ k = XF₂ (σ k)) := by
  choose to₂ hto₂ using exists_tile_eq_of_canonical h₁ h₂
  choose to₁ hto₁ using exists_tile_eq_of_canonical h₂ h₁
  let σ : Fin K₁ ≃ Fin K₂ :=
    { toFun := to₂
      invFun := to₁
      left_inv := fun k₁ ↦ h₁.2.2.2.1 ((hto₁ (to₂ k₁)).symm.trans (hto₂ k₁).symm)
      right_inv := fun k₂ ↦ h₂.2.2.2.1 ((hto₂ (to₁ k₂)).symm.trans (hto₁ k₂).symm) }
  refine ⟨σ, fun k ↦ ?_, hto₂⟩
  ext z
  have hσk : σ k = to₂ k := rfl
  rw [mem_XI_iff_fracTileAt_eq h₁ k z, mem_XI_iff_fracTileAt_eq h₂ (σ k) z, hσk, hto₂ k]

/-- Every relation admitting a canonical integer-fractional decomposition is definable in
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$. -/
theorem IsCanonicalIntFracDecomp.isLargeDefinable {n K : ℕ} {X : Set (Fin n → ℝ)}
    {XI : Fin K → Set (Fin n → ℤ)} {XF : Fin K → Set (Fin n → ℝ)}
    (h : IsCanonicalIntFracDecomp X XI XF) : IsLargeDefinable X := by
  rw [h.2.2.2.2.2.2.2]
  exact isLargeDefinable_iUnion_of_finite fun k ↦
    IsLargeDefinable.of_intRealSum (h.2.2.1 k) (h.2.2.2.2.2.2.1 k)

/-! ### Lemma 2.4: Restriction to Bounded Domains -/

/-- The closed rational box $[a_1, b_1] \times \cdots \times [a_n, b_n] \subseteq \mathbb{R}^n$. -/
def ratClosedBox {n : ℕ} (a b : Fin n → ℚ) : Set (Fin n → ℝ) :=
  {x | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (b i : ℝ)}

lemma ratClosedBox_def {n : ℕ} (a b : Fin n → ℚ) :
    ratClosedBox a b = {x | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (b i : ℝ)} := by rfl

@[simp, grind =]
lemma mem_ratClosedBox_iff {n : ℕ} {a b : Fin n → ℚ} {x : Fin n → ℝ} :
    x ∈ ratClosedBox a b ↔ ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (b i : ℝ) := by rfl

/-- Every closed rational box $[a_1, b_1] \times \cdots \times [a_n, b_n]$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
lemma isSmallDefinable_ratClosedBox {n : ℕ} (a b : Fin n → ℚ) :
    IsSmallDefinable (ratClosedBox a b) := by
  have hEq : ratClosedBox a b = ⋂ i : Fin n,
      ratWeakHalfSpace (-Pi.single i 1) (-a i) ∩ ratWeakHalfSpace (Pi.single i 1) (b i) := by
    ext x
    simp only [mem_ratClosedBox_iff, Set.mem_iInter, Set.mem_inter_iff, mem_ratWeakHalfSpace_iff,
      evalRatLinear_neg, evalRatLinear_single, Rat.cast_one, one_mul, Rat.cast_neg]
    exact forall_congr' fun i ↦ and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ Iff.rfl
  rw [hEq]
  exact isSmallDefinable_iInter_of_finite fun i ↦
    (isSmallDefinable_ratWeakHalfSpace _ _).inter (isSmallDefinable_ratWeakHalfSpace _ _)

private lemma isSmallDefinable_intRealSum_singleton {n : ℕ} (z : Fin n → ℤ) {F : Set (Fin n → ℝ)}
    (hF : IsSmallDefinable F) : IsSmallDefinable (intRealSum {z} F) := by
  have hEq : intRealSum {z} F =
      {x : Fin n → ℝ | (fun j ↦ evalRatLinear (Pi.single j 1) x + ((-z j : ℚ) : ℝ)) ∈ F} := by
    ext x
    simp only [mem_intRealSum_iff, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq,
      evalRatLinear_single, Rat.cast_one, one_mul, Rat.cast_neg, Rat.cast_intCast]
    refine ⟨fun ⟨f, hf, hx⟩ ↦ ?_, fun hx ↦ ⟨fun j ↦ x j + -(z j : ℝ), hx, ?_⟩⟩
    · convert hf using 1; ext j; simp [hx]
    · ext j; simp
  rw [hEq]
  exact hF.preimage_ratAffine (fun j ↦ Pi.single j 1) (fun j ↦ (-z j : ℚ))

private def intIccFinset (lo hi : ℤ) : Finset ℤ :=
  ((List.range (hi - lo + 1).toNat).map fun d : ℕ ↦ lo + (d : ℤ)).toFinset

private lemma mem_intIccFinset {lo hi t : ℤ} :
    t ∈ intIccFinset lo hi ↔ lo ≤ t ∧ t ≤ hi := by
  simp only [intIccFinset, List.mem_toFinset, List.mem_map, List.mem_range]
  exact ⟨fun ⟨d, hd, htd⟩ ↦ by omega, fun h ↦ ⟨(t - lo).toNat, by omega, by omega⟩⟩

private def intBoxFinset : ∀ {n : ℕ}, (Fin n → ℤ) → (Fin n → ℤ) → Finset (Fin n → ℤ)
  | 0, _, _ => {0}
  | m + 1, lo, hi =>
      ((intBoxFinset (Fin.init lo) (Fin.init hi)) ×ˢ
        intIccFinset (lo (Fin.last m)) (hi (Fin.last m))).image fun p ↦ Fin.snoc p.1 p.2

private lemma mem_intBoxFinset {n : ℕ} {lo hi z : Fin n → ℤ} :
    z ∈ intBoxFinset lo hi ↔ ∀ i, lo i ≤ z i ∧ z i ≤ hi i := by
  induction n with
  | zero =>
    simp [intBoxFinset, Subsingleton.elim z 0]
  | succ m ih =>
    simp only [intBoxFinset, Finset.mem_image, Finset.mem_product, Prod.exists, ih,
      mem_intIccFinset]
    refine ⟨fun ⟨u, t, ⟨hu, ht⟩, hsnoc⟩ ↦ ?_, fun hz ↦ ?_⟩
    · subst hsnoc
      intro i
      exact Fin.lastCases (by simpa using ht) (fun j ↦ by simpa [Fin.init] using hu j) i
    · refine ⟨Fin.init z, z (Fin.last m), ⟨fun j ↦ ?_, hz (Fin.last m)⟩, Fin.snoc_init_self z⟩
      simpa [Fin.init] using hz j.castSucc

/-- Lemma `\label{le:restriction-to-bounded-domain}`: for every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$ and all
$a, b \in \mathbb{Q}^n$, the restriction $X \cap ([a_1, b_1] \times \cdots \times [a_n, b_n])$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem IsLargeDefinable.inter_ratClosedBox_isSmallDefinable {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) (a b : Fin n → ℚ) :
    IsSmallDefinable (X ∩ ratClosedBox a b) := by
  classical
  rcases hX.exists_partition_int_frac_decomp with
    ⟨K, XI, XF, _, _, _, _, _, hXF_sub, hXF_def, hX_eq⟩
  let A_int (i : Fin n) : ℤ := ⌊(a i : ℝ)⌋
  let B_int (i : Fin n) : ℤ := ⌈(b i : ℝ)⌉
  let T (k : Fin K) : Finset (Fin n → ℤ) :=
    (intBoxFinset A_int B_int).filter (fun z ↦ z ∈ XI k)
  let S : Set (Fin n → ℝ) := ⋃ k : Fin K, ⋃ z ∈ T k, intRealSum {z} (XF k)
  have hS : IsSmallDefinable S :=
    isSmallDefinable_iUnion_of_finite fun k ↦
      isSmallDefinable_biUnion_finset
        (fun z ↦ isSmallDefinable_intRealSum_singleton z (hXF_def k)) (T k)
  have hEq : X ∩ ratClosedBox a b = S ∩ ratClosedBox a b := by
    ext x
    simp only [Set.mem_inter_iff]
    refine and_congr_left fun hbox ↦ ?_
    simp only [hX_eq, S, Set.mem_iUnion, mem_intRealSum_iff, Set.mem_singleton_iff, exists_eq_left]
    refine ⟨fun ⟨k, z, hz, f, hf, hx⟩ ↦ ⟨k, z, ?_, f, hf, hx⟩,
      fun ⟨k, z, hzT, f, hf, hx⟩ ↦ ⟨k, z, (Finset.mem_filter.mp hzT).2, f, hf, hx⟩⟩
    rw [Finset.mem_filter, mem_intBoxFinset]
    refine ⟨fun i ↦ ?_, hz⟩
    have hfi := mem_unitHalfOpenCube_iff.mp (hXF_sub k hf) i
    have hxi : x i = (z i : ℝ) + f i := by simp [hx]
    have hboxi := mem_ratClosedBox_iff.mp hbox i
    have hlo_r : (A_int i : ℝ) < (z i : ℝ) + 1 := by
      have := Int.floor_le (a i : ℝ); dsimp [A_int]; linarith
    have hlo : A_int i < z i + 1 := by exact_mod_cast hlo_r
    have hhi_r : (z i : ℝ) ≤ (B_int i : ℝ) := by
      have := Int.le_ceil (b i : ℝ); dsimp [B_int]; linarith
    have hhi : z i ≤ B_int i := by exact_mod_cast hhi_r
    exact ⟨by omega, hhi⟩
  rw [hEq]
  exact hS.inter (isSmallDefinable_ratClosedBox a b)

/-- Corollary of Lemma `\label{le:restriction-to-bounded-domain}`: the intersection of any
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$ with a
bounded $\langle \mathbb{R}, +, <, 1 \rangle$-definable set $B \subseteq \mathbb{R}^n$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem IsLargeDefinable.inter_bounded_isSmallDefinable {n : ℕ} {X B : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) (hB : IsSmallDefinable B)
    (hbdd : ∃ M : ℚ, ∀ x ∈ B, ‖x‖ ≤ (M : ℝ)) :
    IsSmallDefinable (X ∩ B) := by
  rcases hbdd with ⟨M, hM⟩
  have hSub : B ⊆ ratClosedBox (fun _ ↦ -M) (fun _ ↦ M) := by
    intro x hx i
    have hle : |x i| ≤ (M : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact le_trans (norm_le_pi_norm x i) (hM x hx)
    simpa [Rat.cast_neg] using abs_le.mp hle
  have hEq : X ∩ B = (X ∩ ratClosedBox (fun _ ↦ -M) (fun _ ↦ M)) ∩ B := by
    ext x
    simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨hx, hxB⟩ ↦ ⟨⟨hx, hSub hxB⟩, hxB⟩, fun ⟨⟨hx, _⟩, hxB⟩ ↦ ⟨hx, hxB⟩⟩
  rw [hEq]
  exact (hX.inter_ratClosedBox_isSmallDefinable _ _).inter hB

/-! ### Lemma 2.5: Indistinguishability of Neighborhoods via Local Translations -/

private lemma isSmallDefinable_ball_zero_nat (n : ℕ) {N : ℕ} (hN : 0 < N) :
    IsSmallDefinable (Metric.ball (0 : Fin n → ℝ) (N : ℝ)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hEq : Metric.ball (0 : Fin n → ℝ) (N : ℝ) = ⋂ i : Fin n,
      ratStrictHalfSpace (-Pi.single i 1) (N : ℚ) ∩
        ratStrictHalfSpace (Pi.single i 1) (N : ℚ) := by
    ext x
    rw [mem_ball_zero_iff, pi_norm_lt_iff hNr]
    simp only [Real.norm_eq_abs, abs_lt, Set.mem_iInter, Set.mem_inter_iff,
      mem_ratStrictHalfSpace_iff, evalRatLinear_neg, evalRatLinear_single, Rat.cast_one, one_mul,
      Rat.cast_natCast]
    exact forall_congr' fun i ↦ and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ Iff.rfl
  rw [hEq]
  exact isSmallDefinable_iInter_of_finite fun i ↦
    (isSmallDefinable_ratStrictHalfSpace _ _).inter (isSmallDefinable_ratStrictHalfSpace _ _)

/-- Lemma `\label{le:Ss-Ls-neighborhoods}`: for every $\langle \mathbb{R}, +, <, \mathbb{Z}
\rangle$-definable relation $X \subseteq \mathbb{R}^n$, there exists an
$\langle \mathbb{R}, +, <, 1 \rangle$-definable relation $Y \subseteq \mathbb{R}^n$ such that for
every $x \in \mathbb{R}^n$, there exist $y \in \mathbb{R}^n$ and $r > 0$ for which the translation
$u \mapsto u + y - x$ maps $B(x, r) \cap X$ bijectively onto $B(y, r) \cap Y$. -/
theorem IsLargeDefinable.exists_smallDefinable_local_translation {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    ∃ Y : Set (Fin n → ℝ), IsSmallDefinable Y ∧
      ∀ x : Fin n → ℝ, ∃ y : Fin n → ℝ, ∃ r > 0,
        Set.BijOn (fun u ↦ u + y - x) (Metric.ball x r ∩ X) (Metric.ball y r ∩ Y) ∧
        ∀ t : Fin n → ℝ, ‖t‖ < r → (x + t ∈ X ↔ y + t ∈ Y) := by
  classical
  rcases hX.exists_partition_int_frac_decomp with
    ⟨K, XI, XF, hdisj, huniv, _, _, _, hXF_sub, _, hX_eq⟩
  have hex_idx : ∀ z : Fin n → ℤ, ∃ k : Fin K, z ∈ XI k :=
    fun z ↦ Set.mem_iUnion.mp (huniv ▸ Set.mem_univ z)
  choose idxOf hidxOf using hex_idx
  have hmemX_iff (u : Fin n → ℝ) :
      u ∈ X ↔ (fun i ↦ Int.fract (u i)) ∈ XF (idxOf (fun i ↦ ⌊u i⌋)) := by
    have htile := fracTileAt_eq_of_mem_disjoint hdisj hXF_sub hX_eq (hidxOf (fun i ↦ ⌊u i⌋))
    rw [← htile, mem_fracTileAt_iff]
    have hfcube : (fun i ↦ Int.fract (u i)) ∈ unitHalfOpenCube n :=
      mem_unitHalfOpenCube_iff.mpr fun i ↦ ⟨Int.fract_nonneg (u i), Int.fract_lt_one (u i)⟩
    have hsum : intCastVec (fun i ↦ ⌊u i⌋) + (fun i ↦ Int.fract (u i)) = u := by
      ext i; simp [Int.floor_add_fract]
    rw [hsum]
    exact ⟨fun hu ↦ ⟨hfcube, hu⟩, fun ⟨_, hu⟩ ↦ hu⟩
  let Sig := (Fin n → Fin 3) → Fin K
  let sig (a : Fin n → ℤ) : Sig := fun δ ↦ idxOf (fun i ↦ a i + ((δ i : ℕ) : ℤ) - 1)
  let C : Set (Fin n → ℝ) := {v | ∀ i, -1 ≤ v i ∧ v i < 2}
  have hpattern_eq {a z : Fin n → ℤ} (hsig : sig a = sig z) {v : Fin n → ℝ} (hv : v ∈ C) :
      intCastVec a + v ∈ X ↔ intCastVec z + v ∈ X := by
    have hδ_lt (i : Fin n) : (⌊v i⌋ + 1).toNat < 3 := by
      have hvi := hv i
      have hlo : (-1 : ℤ) ≤ ⌊v i⌋ := Int.le_floor.mpr (by norm_num [hvi.1])
      have hhi_r : (⌊v i⌋ : ℝ) < (2 : ℤ) :=
        lt_of_le_of_lt (Int.floor_le (v i)) (by norm_num [hvi.2])
      have hhi : ⌊v i⌋ < 2 := Int.cast_lt.mp hhi_r
      omega
    let δ : Fin n → Fin 3 := fun i ↦ ⟨(⌊v i⌋ + 1).toNat, hδ_lt i⟩
    have hδ_val (i : Fin n) : ((δ i : ℕ) : ℤ) - 1 = ⌊v i⌋ := by
      have hlo : (-1 : ℤ) ≤ ⌊v i⌋ := Int.le_floor.mpr (by norm_num [(hv i).1])
      dsimp [δ]; omega
    have hfl (b : Fin n → ℤ) :
        (fun i ↦ ⌊(intCastVec b + v) i⌋) = fun i ↦ b i + ((δ i : ℕ) : ℤ) - 1 := by
      ext i
      simp only [Pi.add_apply, intCastVec_apply, Int.floor_intCast_add, hδ_val i, add_sub_assoc]
    have hfr (b : Fin n → ℤ) :
        (fun i ↦ Int.fract ((intCastVec b + v) i)) = fun i ↦ Int.fract (v i) := by
      ext i
      simp only [Pi.add_apply, intCastVec_apply, Int.fract_intCast_add]
    rw [hmemX_iff (intCastVec a + v), hmemX_iff (intCastVec z + v), hfl a, hfl z, hfr a, hfr z]
    have hidx : sig a δ = sig z δ := congr_fun hsig δ
    dsimp [sig] at hidx
    rw [hidx]
  let _ : Fintype Sig := Fintype.ofFinite Sig
  let activeSigs : Finset Sig := Finset.univ.filter (fun s ↦ ∃ z : Fin n → ℤ, sig z = s)
  have hrep : ∀ s : Sig, s ∈ activeSigs → ∃ z : Fin n → ℤ, sig z = s :=
    fun s hs ↦ (Finset.mem_filter.mp hs).2
  let rep (s : Sig) : Fin n → ℤ :=
    if hs : s ∈ activeSigs then Classical.choose (hrep s hs) else 0
  have hrep_sig {s : Sig} (hs : s ∈ activeSigs) : sig (rep s) = s := by
    simp only [rep, hs, ↓reduceDIte]
    exact Classical.choose_spec (hrep s hs)
  let rowSup (s : Sig) : ℕ := (Finset.univ : Finset (Fin n)).sup fun i ↦ (rep s i).natAbs
  let M_int : ℕ := activeSigs.sup rowSup
  let N : ℕ := M_int + 3
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hrep_in_ball {s : Sig} (hs : s ∈ activeSigs) {v : Fin n → ℝ} (hv : v ∈ C) :
      intCastVec (rep s) + v ∈ Metric.ball (0 : Fin n → ℝ) (N : ℝ) := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hNr_pos]
    intro i
    rw [Real.norm_eq_abs]
    have hnat_le : (rep s i).natAbs ≤ M_int :=
      le_trans (Finset.le_sup (f := fun j ↦ (rep s j).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := rowSup) hs)
    have habs_z : |(rep s i : ℝ)| ≤ (M_int : ℝ) := by
      have hcast : |(rep s i : ℝ)| = ((rep s i).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast]; exact_mod_cast hnat_le
    have hvi := hv i
    have hNr_eq : (N : ℝ) = (M_int : ℝ) + 3 := by exact_mod_cast rfl
    simp only [Pi.add_apply, intCastVec_apply, hNr_eq, abs_lt]
    rcases abs_le.mp habs_z with ⟨hz1, hz2⟩
    exact ⟨by linarith [hvi.1], by linarith [hvi.2]⟩
  let Y : Set (Fin n → ℝ) := X ∩ Metric.ball (0 : Fin n → ℝ) (N : ℝ)
  have hY_def : IsSmallDefinable Y :=
    hX.inter_bounded_isSmallDefinable (isSmallDefinable_ball_zero_nat n hN_pos)
      ⟨(N : ℚ), fun u hu ↦ le_of_lt (by simpa [Rat.cast_natCast] using mem_ball_zero_iff.mp hu)⟩
  refine ⟨Y, hY_def, fun x ↦ ?_⟩
  let w : Fin n → ℤ := fun i ↦ ⌊x i⌋
  let f : Fin n → ℝ := fun i ↦ Int.fract (x i)
  have hs_mem : sig w ∈ activeSigs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, rfl⟩
  let z : Fin n → ℤ := rep (sig w)
  have hsig_zw : sig w = sig z := (hrep_sig hs_mem).symm
  let y : Fin n → ℝ := intCastVec z + f
  have hx_eq : x = intCastVec w + f := by ext i; simp [w, f, Int.floor_add_fract]
  have hlocal : ∀ t : Fin n → ℝ, ‖t‖ < (1 : ℝ) → (x + t ∈ X ↔ y + t ∈ Y) := by
    intro t ht
    have ht_coord : ∀ i : Fin n, |t i| < 1 := by
      have h := (pi_norm_lt_iff zero_lt_one).mp ht
      simpa [Real.norm_eq_abs] using h
    have hft_C : f + t ∈ C := by
      intro i
      rcases abs_lt.mp (ht_coord i) with ⟨ht1, ht2⟩
      have hf1 : 0 ≤ f i := Int.fract_nonneg (x i)
      have hf2 : f i < 1 := Int.fract_lt_one (x i)
      change -1 ≤ f i + t i ∧ f i + t i < 2
      exact ⟨by linarith, by linarith⟩
    have hx_add : x + t = intCastVec w + (f + t) := by rw [hx_eq, add_assoc]
    have hy_add : y + t = intCastVec z + (f + t) := by dsimp [y]; rw [add_assoc]
    have hy_ball : y + t ∈ Metric.ball (0 : Fin n → ℝ) (N : ℝ) :=
      hy_add ▸ hrep_in_ball hs_mem hft_C
    have hyY : y + t ∈ Y ↔ y + t ∈ X := ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy_ball⟩⟩
    rw [hyY, hx_add, hy_add]
    exact hpattern_eq hsig_zw hft_C
  refine ⟨y, 1, zero_lt_one, ⟨?_, ?_, ?_⟩, hlocal⟩
  · rintro u ⟨hu_ball, huX⟩
    dsimp only
    have ht_lt : ‖u - x‖ < 1 := mem_ball_iff_norm.mp hu_ball
    have hu_shift : u + y - x = y + (u - x) := by abel
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm]
      have hdiff : u + y - x - y = u - x := by abel
      rw [hdiff]; exact ht_lt
    · rw [hu_shift, ← hlocal (u - x) ht_lt, add_sub_cancel]
      exact huX
  · intro u₁ _ u₂ _ heq
    ext i
    have hi := congr_fun heq i
    simp only [Pi.sub_apply, Pi.add_apply] at hi
    linarith
  · rintro v ⟨hv_ball, hvY⟩
    have ht_lt : ‖v - y‖ < 1 := mem_ball_iff_norm.mp hv_ball
    refine ⟨v + x - y, ⟨?_, ?_⟩, by dsimp only; abel⟩
    · rw [mem_ball_iff_norm]
      have hdiff : v + x - y - x = v - y := by abel
      rw [hdiff]; exact ht_lt
    · have hv_shift : v + x - y = x + (v - y) := by abel
      rw [hv_shift, hlocal (v - y) ht_lt, add_sub_cancel]
      exact hvY

end Papers.arxiv_2002_04282
