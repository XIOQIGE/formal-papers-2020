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

public import Papers.arxiv_2002_04282.Defs

/-!
# Rational Linear Forms, Half-Spaces, and Polyhedra

Rational and integer linear forms, strict and weak half-spaces, rational polyhedra, finite unions
of rational polyhedra, Boolean closure properties, and $\langle \mathbb{R}, +, <, 1 \rangle$
definability of rational polyhedra for Alexis Bès and Christian Choffrut, *"Theories of real
addition with and without a predicate for integers"* (`arXiv:2002.04282v1`), under standard Lean
axioms.

## Main declarations

- `evalRatLinear`, `evalIntLinear`: rational and integer linear forms on $\mathbb{R}^n$.
- `ratStrictHalfSpace`, `ratWeakHalfSpace`: open and closed rational half-spaces in $\mathbb{R}^n$.
- `IsRatPolyhedron`, `IsFiniteUnionRatPolyhedra`: rational polyhedra and finite unions of rational
  polyhedra, together with intersection, union, and complementation closure.
- `intLinearLtFormula`, `isIntOrderDefinable_intLinearLt`, `isIntOrderDefinable_intLinearEq`:
  definability of integer linear inequalities and equalities in $\langle \mathbb{Z}, +, < \rangle$.
- `IsRatPolyhedron.isSmallDefinable`, `IsFiniteUnionRatPolyhedra.isSmallDefinable`: every finite
  union of rational polyhedra is $\langle \mathbb{R}, +, <, 1 \rangle$-definable.

## Source correspondence

- Section 2 (`\label{sec:prelim}`): geometric representation of
  $\langle \mathbb{R}, +, <, 1 \rangle$-formulas by rational linear inequalities and polyhedra
  (`\label{th:quantifier-elimination-for-R-plus}`, sufficiency direction).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2002_04282

open FirstOrder FirstOrder.Language Set

/-! ### Rational Linear Forms, Half-Spaces, and Polyhedra -/

/-- Rational linear form $\sum_{i=1}^n a_i x_i$ on $\mathbb{R}^n$. -/
def evalRatLinear {n : ℕ} (a : Fin n → ℚ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (a i : ℝ) * x i

/-- Integer linear form $\sum_{i=1}^n a_i x_i$ on $\mathbb{R}^n$. -/
def evalIntLinear {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (a i : ℝ) * x i

lemma evalRatLinear_def {n : ℕ} (a : Fin n → ℚ) (x : Fin n → ℝ) :
    evalRatLinear a x = ∑ i, (a i : ℝ) * x i := by rfl

lemma evalIntLinear_def {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) :
    evalIntLinear a x = ∑ i, (a i : ℝ) * x i := by rfl

@[simp, grind =]
lemma evalRatLinear_zero {n : ℕ} (x : Fin n → ℝ) :
    evalRatLinear (0 : Fin n → ℚ) x = 0 := by simp [evalRatLinear]

@[simp, grind =]
lemma evalRatLinear_zero_right {n : ℕ} (a : Fin n → ℚ) :
    evalRatLinear a (0 : Fin n → ℝ) = 0 := by simp [evalRatLinear]

@[simp, grind =]
lemma evalRatLinear_add {n : ℕ} (a b : Fin n → ℚ) (x : Fin n → ℝ) :
    evalRatLinear (a + b) x = evalRatLinear a x + evalRatLinear b x := by
  simp [evalRatLinear, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
lemma evalRatLinear_add_right {n : ℕ} (a : Fin n → ℚ) (x y : Fin n → ℝ) :
    evalRatLinear a (x + y) = evalRatLinear a x + evalRatLinear a y := by
  simp [evalRatLinear, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
lemma evalRatLinear_neg {n : ℕ} (a : Fin n → ℚ) (x : Fin n → ℝ) :
    evalRatLinear (-a) x = -evalRatLinear a x := by
  simp [evalRatLinear, Finset.sum_neg_distrib]

@[simp, grind =]
lemma evalRatLinear_sub {n : ℕ} (a b : Fin n → ℚ) (x : Fin n → ℝ) :
    evalRatLinear (a - b) x = evalRatLinear a x - evalRatLinear b x := by
  simp [evalRatLinear, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
lemma evalRatLinear_sub_right {n : ℕ} (a : Fin n → ℚ) (x y : Fin n → ℝ) :
    evalRatLinear a (x - y) = evalRatLinear a x - evalRatLinear a y := by
  simp [evalRatLinear, mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
lemma evalRatLinear_smul {n : ℕ} (c : ℚ) (a : Fin n → ℚ) (x : Fin n → ℝ) :
    evalRatLinear (c • a) x = (c : ℝ) * evalRatLinear a x := by
  simp [evalRatLinear, Finset.mul_sum, mul_assoc]

@[simp, grind =]
lemma evalRatLinear_smul_right {n : ℕ} (a : Fin n → ℚ) (c : ℝ) (x : Fin n → ℝ) :
    evalRatLinear a (c • x) = c * evalRatLinear a x := by
  simp [evalRatLinear, Finset.mul_sum, mul_left_comm]

@[simp, grind =]
lemma evalRatLinear_single {n : ℕ} (i : Fin n) (c : ℚ) (x : Fin n → ℝ) :
    evalRatLinear (Pi.single i c) x = (c : ℝ) * x i := by
  classical
  rw [evalRatLinear, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp, grind =]
lemma evalIntLinear_eq_evalRatLinear {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) :
    evalIntLinear a x = evalRatLinear (fun i ↦ (a i : ℚ)) x := by
  simp [evalIntLinear, evalRatLinear]

lemma evalRatLinear_snoc {n : ℕ} (a : Fin (n + 1) → ℚ) (x : Fin n → ℝ) (t : ℝ) :
    evalRatLinear a (Fin.snoc x t) =
      evalRatLinear (Fin.init a) x + (a (Fin.last n) : ℝ) * t := by
  rw [evalRatLinear, Fin.sum_univ_castSucc]
  simp [evalRatLinear, Fin.init]

/-- Open rational half-space $\{x \in \mathbb{R}^n \mid a \cdot x < b\}$. -/
def ratStrictHalfSpace {n : ℕ} (a : Fin n → ℚ) (b : ℚ) : Set (Fin n → ℝ) :=
  {x | evalRatLinear a x < (b : ℝ)}

/-- Closed rational half-space $\{x \in \mathbb{R}^n \mid a \cdot x \le b\}$. -/
def ratWeakHalfSpace {n : ℕ} (a : Fin n → ℚ) (b : ℚ) : Set (Fin n → ℝ) :=
  {x | evalRatLinear a x ≤ (b : ℝ)}

@[simp, grind =]
lemma mem_ratStrictHalfSpace_iff {n : ℕ} {a : Fin n → ℚ} {b : ℚ} {x : Fin n → ℝ} :
    x ∈ ratStrictHalfSpace a b ↔ evalRatLinear a x < (b : ℝ) := by rfl

@[simp, grind =]
lemma mem_ratWeakHalfSpace_iff {n : ℕ} {a : Fin n → ℚ} {b : ℚ} {x : Fin n → ℝ} :
    x ∈ ratWeakHalfSpace a b ↔ evalRatLinear a x ≤ (b : ℝ) := by rfl

@[simp]
lemma compl_ratStrictHalfSpace {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    (ratStrictHalfSpace a b)ᶜ = ratWeakHalfSpace (-a) (-b) := by
  ext x
  simp only [Set.mem_compl_iff, mem_ratStrictHalfSpace_iff, mem_ratWeakHalfSpace_iff,
    evalRatLinear_neg, Rat.cast_neg, not_lt]
  exact neg_le_neg_iff.symm

@[simp]
lemma compl_ratWeakHalfSpace {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    (ratWeakHalfSpace a b)ᶜ = ratStrictHalfSpace (-a) (-b) := by
  ext x
  simp only [Set.mem_compl_iff, mem_ratWeakHalfSpace_iff, mem_ratStrictHalfSpace_iff,
    evalRatLinear_neg, Rat.cast_neg, not_le]
  exact neg_lt_neg_iff.symm

/-- A subset $P \subseteq \mathbb{R}^n$ is a rational polyhedron if it is a finite intersection
of open and closed rational half-spaces. -/
def IsRatPolyhedron {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  ∃ (S W : Finset ((Fin n → ℚ) × ℚ)),
    P = (⋂ p ∈ S, ratStrictHalfSpace p.1 p.2) ∩ (⋂ p ∈ W, ratWeakHalfSpace p.1 p.2)

/-- A subset $X \subseteq \mathbb{R}^n$ is a finite union of rational polyhedra if there exists a
finite family of rational polyhedra whose union is $X$. -/
def IsFiniteUnionRatPolyhedra {n : ℕ} (X : Set (Fin n → ℝ)) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Set (Fin n → ℝ)),
    (∀ i, IsRatPolyhedron (P i)) ∧ X = ⋃ i, P i

lemma isRatPolyhedron_def {n : ℕ} (P : Set (Fin n → ℝ)) :
    IsRatPolyhedron P =
      ∃ (S W : Finset ((Fin n → ℚ) × ℚ)),
        P = (⋂ p ∈ S, ratStrictHalfSpace p.1 p.2) ∩ (⋂ p ∈ W, ratWeakHalfSpace p.1 p.2) := by
  rfl

lemma isFiniteUnionRatPolyhedra_def {n : ℕ} (X : Set (Fin n → ℝ)) :
    IsFiniteUnionRatPolyhedra X =
      ∃ (k : ℕ) (P : Fin k → Set (Fin n → ℝ)),
        (∀ i, IsRatPolyhedron (P i)) ∧ X = ⋃ i, P i := by rfl

@[grind =]
lemma isRatPolyhedron_iff {n : ℕ} {P : Set (Fin n → ℝ)} :
    IsRatPolyhedron P ↔
      ∃ (S W : Finset ((Fin n → ℚ) × ℚ)),
        P = (⋂ p ∈ S, ratStrictHalfSpace p.1 p.2) ∩ (⋂ p ∈ W, ratWeakHalfSpace p.1 p.2) := by
  rfl

@[grind =]
lemma isFiniteUnionRatPolyhedra_iff {n : ℕ} {X : Set (Fin n → ℝ)} :
    IsFiniteUnionRatPolyhedra X ↔
      ∃ (k : ℕ) (P : Fin k → Set (Fin n → ℝ)),
        (∀ i, IsRatPolyhedron (P i)) ∧ X = ⋃ i, P i := by rfl

lemma isRatPolyhedron_ratStrictHalfSpace {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    IsRatPolyhedron (ratStrictHalfSpace a b) :=
  ⟨{(a, b)}, ∅, by simp⟩

lemma isRatPolyhedron_ratWeakHalfSpace {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    IsRatPolyhedron (ratWeakHalfSpace a b) :=
  ⟨∅, {(a, b)}, by simp⟩

@[simp] lemma isRatPolyhedron_univ {n : ℕ} : IsRatPolyhedron (Set.univ : Set (Fin n → ℝ)) :=
  ⟨∅, ∅, by simp⟩

@[simp] lemma isRatPolyhedron_empty {n : ℕ} : IsRatPolyhedron (∅ : Set (Fin n → ℝ)) := by
  have h : (∅ : Set (Fin n → ℝ)) = ratStrictHalfSpace 0 0 := by ext x; simp
  exact h ▸ isRatPolyhedron_ratStrictHalfSpace 0 0

lemma IsRatPolyhedron.inter {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hP : IsRatPolyhedron P) (hQ : IsRatPolyhedron Q) : IsRatPolyhedron (P ∩ Q) := by
  classical
  rcases hP with ⟨S₁, W₁, rfl⟩
  rcases hQ with ⟨S₂, W₂, rfl⟩
  refine ⟨S₁ ∪ S₂, W₁ ∪ W₂, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
  aesop

lemma IsRatPolyhedron.isFiniteUnionRatPolyhedra {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsRatPolyhedron P) : IsFiniteUnionRatPolyhedra P :=
  ⟨1, fun _ ↦ P, fun _ ↦ hP, by ext x; simp⟩

@[simp] lemma isFiniteUnionRatPolyhedra_empty {n : ℕ} :
    IsFiniteUnionRatPolyhedra (∅ : Set (Fin n → ℝ)) :=
  isRatPolyhedron_empty.isFiniteUnionRatPolyhedra

@[simp] lemma isFiniteUnionRatPolyhedra_univ {n : ℕ} :
    IsFiniteUnionRatPolyhedra (Set.univ : Set (Fin n → ℝ)) :=
  isRatPolyhedron_univ.isFiniteUnionRatPolyhedra

lemma IsFiniteUnionRatPolyhedra.union {n : ℕ} {X Y : Set (Fin n → ℝ)}
    (hX : IsFiniteUnionRatPolyhedra X) (hY : IsFiniteUnionRatPolyhedra Y) :
    IsFiniteUnionRatPolyhedra (X ∪ Y) := by
  rcases hX with ⟨k₁, P₁, hP₁, rfl⟩
  rcases hY with ⟨k₂, P₂, hP₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.addCases P₁ P₂, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa using hP₁ i₁
    · simpa using hP₂ i₂
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd k₂ i, by simpa using hi⟩
      · exact ⟨Fin.natAdd k₁ j, by simpa using hj⟩
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.addCases
        (fun i₁ h ↦ Or.inl ⟨i₁, by simpa using h⟩)
        (fun i₂ h ↦ Or.inr ⟨i₂, by simpa using h⟩) i

lemma isFiniteUnionRatPolyhedra_biUnion_finset {n : ℕ} {ι : Type*}
    {f : ι → Set (Fin n → ℝ)} (s : Finset ι)
    (hf : ∀ i ∈ s, IsFiniteUnionRatPolyhedra (f i)) :
    IsFiniteUnionRatPolyhedra (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma isFiniteUnionRatPolyhedra_iUnion_of_finite {n : ℕ} {ι : Type*} [Finite ι]
    {f : ι → Set (Fin n → ℝ)} (hf : ∀ i, IsFiniteUnionRatPolyhedra (f i)) :
    IsFiniteUnionRatPolyhedra (⋃ i, f i) := by
  cases nonempty_fintype ι
  simpa using isFiniteUnionRatPolyhedra_biUnion_finset Finset.univ (fun i _ ↦ hf i)

lemma IsFiniteUnionRatPolyhedra.inter {n : ℕ} {X Y : Set (Fin n → ℝ)}
    (hX : IsFiniteUnionRatPolyhedra X) (hY : IsFiniteUnionRatPolyhedra Y) :
    IsFiniteUnionRatPolyhedra (X ∩ Y) := by
  rcases hX with ⟨k₁, P₁, hP₁, rfl⟩
  rcases hY with ⟨k₂, P₂, hP₂, rfl⟩
  have h : (⋃ i, P₁ i) ∩ (⋃ j, P₂ j) = ⋃ p : Fin k₁ × Fin k₂, P₁ p.1 ∩ P₂ p.2 := by
    ext x; simp
  rw [h]
  exact isFiniteUnionRatPolyhedra_iUnion_of_finite fun p ↦
    ((hP₁ p.1).inter (hP₂ p.2)).isFiniteUnionRatPolyhedra

lemma isFiniteUnionRatPolyhedra_biInter_finset {n : ℕ} {ι : Type*}
    {f : ι → Set (Fin n → ℝ)} (s : Finset ι)
    (hf : ∀ i ∈ s, IsFiniteUnionRatPolyhedra (f i)) :
    IsFiniteUnionRatPolyhedra (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hf a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma isFiniteUnionRatPolyhedra_iInter_of_finite {n : ℕ} {ι : Type*} [Finite ι]
    {f : ι → Set (Fin n → ℝ)} (hf : ∀ i, IsFiniteUnionRatPolyhedra (f i)) :
    IsFiniteUnionRatPolyhedra (⋂ i, f i) := by
  cases nonempty_fintype ι
  simpa using isFiniteUnionRatPolyhedra_biInter_finset Finset.univ (fun i _ ↦ hf i)

lemma IsRatPolyhedron.compl_isFiniteUnionRatPolyhedra {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsRatPolyhedron P) : IsFiniteUnionRatPolyhedra Pᶜ := by
  rcases hP with ⟨S, W, rfl⟩
  rw [Set.compl_inter, Set.compl_iInter₂, Set.compl_iInter₂]
  refine (isFiniteUnionRatPolyhedra_biUnion_finset S fun p _ ↦ ?_).union
    (isFiniteUnionRatPolyhedra_biUnion_finset W fun p _ ↦ ?_)
  · rw [compl_ratStrictHalfSpace]
    exact (isRatPolyhedron_ratWeakHalfSpace _ _).isFiniteUnionRatPolyhedra
  · rw [compl_ratWeakHalfSpace]
    exact (isRatPolyhedron_ratStrictHalfSpace _ _).isFiniteUnionRatPolyhedra

lemma IsFiniteUnionRatPolyhedra.compl {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsFiniteUnionRatPolyhedra X) : IsFiniteUnionRatPolyhedra Xᶜ := by
  rcases hX with ⟨k, P, hP, rfl⟩
  rw [Set.compl_iUnion]
  exact isFiniteUnionRatPolyhedra_iInter_of_finite fun i ↦
    (hP i).compl_isFiniteUnionRatPolyhedra

/-! ### Definability of Rational Half-Spaces and Polyhedra in `smallLang` -/

private def natPlusOneTerm {α : Type*} : ℕ → smallLang.Term α
  | 0 => Constants.term (L := smallLang) SmallLangFunc.one
  | d + 1 =>
      Functions.apply₂ (L := smallLang) SmallLangFunc.add
        (natPlusOneTerm d) (Constants.term (L := smallLang) SmallLangFunc.one)

private lemma realize_natPlusOneTerm {M : Type*} [AddCommMonoidWithOne M] [LT M]
    {α : Type*} (d : ℕ) (v : α → M) :
    (natPlusOneTerm d).realize v = (d : M) + 1 := by
  induction d with
  | zero => simp [natPlusOneTerm, Constants.term]
  | succ d ih =>
    simp [natPlusOneTerm, Term.realize_functions_apply₂, ih, Constants.term, add_assoc]

private def addVarCopies {α : Type*} (t : smallLang.Term α) (a : α) : ℕ → smallLang.Term α
  | 0 => t
  | k + 1 => Functions.apply₂ (L := smallLang) SmallLangFunc.add (addVarCopies t a k) (.var a)

private lemma realize_addVarCopies {M : Type*} [AddCommMonoidWithOne M] [LT M]
    {α : Type*} (t : smallLang.Term α) (a : α) (k : ℕ) (v : α → M) :
    (addVarCopies t a k).realize v = t.realize v + k • v a := by
  induction k with
  | zero => simp [addVarCopies]
  | succ k ih =>
    simp [addVarCopies, Term.realize_functions_apply₂, ih, succ_nsmul, add_assoc]

private lemma realize_foldl_addVarCopies {M : Type*} [AddCommMonoidWithOne M] [LT M]
    {α : Type*} (l : List α) (c : α → ℕ) (t : smallLang.Term α) (v : α → M) :
    (l.foldl (fun acc a ↦ addVarCopies acc a (c a)) t).realize v =
      t.realize v + (l.map fun a ↦ c a • v a).sum := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    simp [List.foldl_cons, ih, realize_addVarCopies, add_assoc]

private def posAffineTerm {n : ℕ} (c : Fin n → ℕ) (d : ℕ) : smallLang.Term (Fin n) :=
  (List.finRange n).foldl (fun acc i ↦ addVarCopies acc i (c i)) (natPlusOneTerm d)

private lemma realize_posAffineTerm {M : Type*} [AddCommMonoidWithOne M] [LT M]
    {n : ℕ} (c : Fin n → ℕ) (d : ℕ) (v : Fin n → M) :
    (posAffineTerm c d).realize v = (d : M) + 1 + ∑ i : Fin n, c i • v i := by
  rw [posAffineTerm, realize_foldl_addVarCopies, realize_natPlusOneTerm, ← Fin.sum_univ_def]

/-- First-order `smallLang` formula expressing $\sum_{i=1}^n a_i x_i < b$ for
$a_i, b \in \mathbb{Z}$. -/
def intLinearLtFormula {n : ℕ} (a : Fin n → ℤ) (b : ℤ) : smallLang.Formula (Fin n) :=
  Relations.formula₂ (L := smallLang) OrderLtRel.lt
    (posAffineTerm (fun i ↦ (a i).toNat) (-b).toNat)
    (posAffineTerm (fun i ↦ (-a i).toNat) b.toNat)

lemma realize_intLinearLtFormula_int {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (v : Fin n → ℤ) :
    (intLinearLtFormula a b).Realize v ↔ ∑ i, a i * v i < b := by
  rw [intLinearLtFormula, Formula.realize_rel₂, smallLang_relMap_lt, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, realize_posAffineTerm, realize_posAffineTerm]
  simp only [nsmul_eq_mul]
  have hsum : (∑ i : Fin n, ((a i).toNat : ℤ) * v i) -
      (∑ i : Fin n, ((-a i).toNat : ℤ) * v i) = ∑ i : Fin n, a i * v i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_mul]
    have hi : ((a i).toNat : ℤ) - ((-a i).toNat : ℤ) = a i := by omega
    rw [hi]
  have hb : (b.toNat : ℤ) - ((-b).toNat : ℤ) = b := by omega
  omega

lemma realize_intLinearLtFormula_real {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (x : Fin n → ℝ) :
    (intLinearLtFormula a b).Realize x ↔ evalIntLinear a x < (b : ℝ) := by
  rw [intLinearLtFormula, Formula.realize_rel₂, smallLang_relMap_lt, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, realize_posAffineTerm, realize_posAffineTerm]
  simp only [nsmul_eq_mul, evalIntLinear]
  have hsum : (∑ i : Fin n, ((a i).toNat : ℝ) * x i) -
      (∑ i : Fin n, ((-a i).toNat : ℝ) * x i) = ∑ i : Fin n, (a i : ℝ) * x i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_mul]
    have hi : ((a i).toNat : ℤ) - ((-a i).toNat : ℤ) = a i := by omega
    exact congr (congr rfl (by exact_mod_cast hi)) rfl
  have hb : ((b.toNat : ℝ) - ((-b).toNat : ℝ)) = (b : ℝ) := by
    have hb' : (b.toNat : ℤ) - ((-b).toNat : ℤ) = b := by omega
    exact_mod_cast hb'
  constructor <;> intro h <;> linarith

lemma isIntOrderDefinable_intLinearLt {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    IsIntOrderDefinable {v : Fin n → ℤ | ∑ i, a i * v i < b} := by
  rw [isIntOrderDefinable_iff]
  refine ⟨intLinearLtFormula a b, ?_⟩
  ext v; simp [realize_intLinearLtFormula_int]

lemma isIntOrderDefinable_intLinearEq {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    IsIntOrderDefinable {v : Fin n → ℤ | ∑ i, a i * v i = b} := by
  have h : {v : Fin n → ℤ | ∑ i, a i * v i = b} =
      {v : Fin n → ℤ | ∑ i, a i * v i < b}ᶜ ∩
        {v : Fin n → ℤ | ∑ i, (-a) i * v i < -b}ᶜ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib]
    omega
  rw [h]
  exact (isIntOrderDefinable_intLinearLt a b).compl.inter
    (isIntOrderDefinable_intLinearLt (-a) (-b)).compl

/-- Clear denominators of a rational linear form $a \in \mathbb{Q}^n$ and constant
$b \in \mathbb{Q}$ via a positive natural common denominator $D > 0$. -/
lemma exists_int_clear_den {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    ∃ (D : ℕ) (A : Fin n → ℤ) (B : ℤ),
      0 < D ∧ (∀ i, (A i : ℚ) = (D : ℚ) * a i) ∧ (B : ℚ) = (D : ℚ) * b := by
  let D : ℕ := (∏ i : Fin n, (a i).den) * b.den
  have hD : 0 < D := Nat.mul_pos
    (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (a i).den_nz)) b.pos
  let A : Fin n → ℤ := fun i ↦ (a i).num * ((D / (a i).den : ℕ) : ℤ)
  let B : ℤ := b.num * ((D / b.den : ℕ) : ℤ)
  refine ⟨D, A, B, hD, fun i ↦ ?_, ?_⟩
  · have hdvd : (a i).den ∣ D :=
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    have hmul : ((D / (a i).den : ℕ) : ℚ) * ((a i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hcast : (A i : ℚ) = ((a i).num : ℚ) * ((D / (a i).den : ℕ) : ℚ) := by
      dsimp only [A]; push_cast; rfl
    calc
      (A i : ℚ) = ((a i).num : ℚ) * ((D / (a i).den : ℕ) : ℚ) := hcast
      _ = (a i * ((a i).den : ℚ)) * ((D / (a i).den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (((D / (a i).den : ℕ) : ℚ) * ((a i).den : ℚ)) * a i := by ring
      _ = (D : ℚ) * a i := by rw [hmul]
  · have hdvd : b.den ∣ D := dvd_mul_left b.den _
    have hmul : ((D / b.den : ℕ) : ℚ) * (b.den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hcast : (B : ℚ) = (b.num : ℚ) * ((D / b.den : ℕ) : ℚ) := by
      dsimp only [B]; push_cast; rfl
    calc
      (B : ℚ) = (b.num : ℚ) * ((D / b.den : ℕ) : ℚ) := hcast
      _ = (b * (b.den : ℚ)) * ((D / b.den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (((D / b.den : ℕ) : ℚ) * (b.den : ℚ)) * b := by ring
      _ = (D : ℚ) * b := by rw [hmul]

lemma isSmallDefinable_ratStrictHalfSpace {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    IsSmallDefinable (ratStrictHalfSpace a b) := by
  rcases exists_int_clear_den a b with ⟨D, A, B, hD, hA, hB⟩
  rw [isSmallDefinable_iff]
  refine ⟨intLinearLtFormula A B, ?_⟩
  ext x
  simp only [mem_ratStrictHalfSpace_iff, Set.mem_ofPred_eq, realize_intLinearLtFormula_real]
  have hD_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hAx : evalIntLinear A x = (D : ℝ) * evalRatLinear a x := by
    rw [evalIntLinear_eq_evalRatLinear, evalRatLinear, evalRatLinear, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hAi : ((A i : ℚ) : ℝ) = (D : ℝ) * (a i : ℝ) := by exact_mod_cast hA i
    rw [hAi, mul_assoc]
  have hBr : (B : ℝ) = (D : ℝ) * (b : ℝ) := by exact_mod_cast hB
  rw [hAx, hBr, mul_lt_mul_iff_right₀ hD_real]

lemma isSmallDefinable_ratWeakHalfSpace {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    IsSmallDefinable (ratWeakHalfSpace a b) := by
  have h : ratWeakHalfSpace a b = (ratStrictHalfSpace (-a) (-b))ᶜ := by
    rw [compl_ratStrictHalfSpace, neg_neg, neg_neg]
  rw [h]
  exact (isSmallDefinable_ratStrictHalfSpace (-a) (-b)).compl

lemma IsRatPolyhedron.isSmallDefinable {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsRatPolyhedron P) : IsSmallDefinable P := by
  classical
  rcases hP with ⟨S, W, rfl⟩
  have hS : IsSmallDefinable (⋂ p ∈ S, ratStrictHalfSpace p.1 p.2) := by
    induction S using Finset.induction with
    | empty =>
      have hempty : (⋂ p ∈ (∅ : Finset ((Fin n → ℚ) × ℚ)), ratStrictHalfSpace p.1 p.2) =
          Set.univ := by ext x; simp
      rw [hempty]
      exact isSmallDefinable_univ
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact (isSmallDefinable_ratStrictHalfSpace a.1 a.2).inter ih
  have hW : IsSmallDefinable (⋂ p ∈ W, ratWeakHalfSpace p.1 p.2) := by
    induction W using Finset.induction with
    | empty =>
      have hempty : (⋂ p ∈ (∅ : Finset ((Fin n → ℚ) × ℚ)), ratWeakHalfSpace p.1 p.2) =
          Set.univ := by ext x; simp
      rw [hempty]
      exact isSmallDefinable_univ
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact (isSmallDefinable_ratWeakHalfSpace a.1 a.2).inter ih
  exact hS.inter hW

lemma IsFiniteUnionRatPolyhedra.isSmallDefinable {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsFiniteUnionRatPolyhedra X) : IsSmallDefinable X := by
  rcases hX with ⟨k, P, hP, rfl⟩
  exact isSmallDefinable_iUnion_of_finite (f := P) fun i ↦ (hP i).isSmallDefinable

end Papers.arxiv_2002_04282
