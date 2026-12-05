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

public import Papers.arxiv_2002_04282.Polyhedra

/-!
# Quantifier Elimination for $\langle \mathbb{R}, +, <, 1 \rangle$ and Rational Points

Ferrante–Rackoff quantifier elimination for $\langle \mathbb{R}, +, <, 1 \rangle$, rational
interval characterization in dimension $1$, undefinability of $\mathbb{Z}$ in
$\langle \mathbb{R}, +, <, 1 \rangle$, and existence of rational points in nonempty
$\langle \mathbb{R}, +, <, 1 \rangle$-definable sets for Alexis Bès and Christian Choffrut,
*"Theories of real addition with and without a predicate for integers"* (`arXiv:2002.04282v1`),
under standard Lean axioms.

## Main declarations

- `IsRatPolyhedron.projLast`, `IsFiniteUnionRatPolyhedra.projLast`: Fourier–Motzkin projection of
  rational polyhedra and finite unions of rational polyhedra.
- `isSmallDefinable_iff_isFiniteUnionRatPolyhedra`,
  `exists_boolean_linear_formula_equiv_smallLang`: geometric and syntactic quantifier elimination
  for $\langle \mathbb{R}, +, <, 1 \rangle$ (`\label{th:quantifier-elimination-for-R-plus}`).
- `IsRatInterval`, `IsFiniteUnionRatIntervals`,
  `isSmallDefinable_fin1_iff_isFiniteUnionRatIntervals`, `not_isSmallDefinable_intRealSet`:
  1D rational-interval characterization and undefinability of $\mathbb{Z}$ in
  $\langle \mathbb{R}, +, <, 1 \rangle$ (`\label{cor:basicSsFacts}(1)`).
- `IsSmallDefinable.exists_rat_mem`: every nonempty $\langle \mathbb{R}, +, <, 1 \rangle$-definable
  subset of $\mathbb{R}^n$ contains a point of $\mathbb{Q}^n$ (`\label{cor:basicSsFacts}(2)`).

## Source correspondence

- Section 2 (`\label{sec:prelim}`): Theorem `\label{th:quantifier-elimination-for-R-plus}` and
  Corollary `\label{cor:basicSsFacts}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2002_04282

open FirstOrder FirstOrder.Language Set

/-! ### 1D Fourier–Motzkin Elimination and Projection of Rational Polyhedra -/

private def satisfiesLower (p : ℝ × Bool) (t : ℝ) : Prop :=
  if p.2 then p.1 < t else p.1 ≤ t

private def satisfiesUpper (q : ℝ × Bool) (t : ℝ) : Prop :=
  if q.2 then t < q.1 else t ≤ q.1

private def compatLowerUpper (p q : ℝ × Bool) : Prop :=
  if p.2 || q.2 then p.1 < q.1 else p.1 ≤ q.1

private lemma satisfiesLower_total (p₁ p₂ : ℝ × Bool) :
    (∀ t, satisfiesLower p₁ t → satisfiesLower p₂ t) ∨
      (∀ t, satisfiesLower p₂ t → satisfiesLower p₁ t) := by
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · right
    intro t ht
    cases b₁ <;> cases b₂ <;>
      simp only [satisfiesLower, ↓reduceIte, Bool.false_eq_true] at ht ⊢ <;> linarith
  · cases b₁ <;> cases b₂
    · left; intro t ht; exact ht
    · right; intro t ht
      simp only [satisfiesLower, ↓reduceIte, Bool.false_eq_true] at ht ⊢; linarith
    · left; intro t ht
      simp only [satisfiesLower, ↓reduceIte, Bool.false_eq_true] at ht ⊢; linarith
    · left; intro t ht; exact ht
  · left
    intro t ht
    cases b₁ <;> cases b₂ <;>
      simp only [satisfiesLower, ↓reduceIte, Bool.false_eq_true] at ht ⊢ <;> linarith

private lemma satisfiesUpper_total (q₁ q₂ : ℝ × Bool) :
    (∀ t, satisfiesUpper q₁ t → satisfiesUpper q₂ t) ∨
      (∀ t, satisfiesUpper q₂ t → satisfiesUpper q₁ t) := by
  rcases q₁ with ⟨a₁, b₁⟩
  rcases q₂ with ⟨a₂, b₂⟩
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · left
    intro t ht
    cases b₁ <;> cases b₂ <;>
      simp only [satisfiesUpper, ↓reduceIte, Bool.false_eq_true] at ht ⊢ <;> linarith
  · cases b₁ <;> cases b₂
    · left; intro t ht; exact ht
    · right; intro t ht
      simp only [satisfiesUpper, ↓reduceIte, Bool.false_eq_true] at ht ⊢; linarith
    · left; intro t ht
      simp only [satisfiesUpper, ↓reduceIte, Bool.false_eq_true] at ht ⊢; linarith
    · left; intro t ht; exact ht
  · right
    intro t ht
    cases b₁ <;> cases b₂ <;>
      simp only [satisfiesUpper, ↓reduceIte, Bool.false_eq_true] at ht ⊢ <;> linarith

private lemma exists_dominating_lower {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ × Bool) :
    ∃ i₀ ∈ s, ∀ i ∈ s, ∀ t : ℝ, satisfiesLower (f i₀) t → satisfiesLower (f i) t := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, fun i hi t ht ↦ by
      rw [Finset.mem_singleton.mp hi]; exact ht⟩
  | cons a s _ _ ih =>
    rcases ih with ⟨i₀, hi₀, hdom⟩
    rcases satisfiesLower_total (f a) (f i₀) with ha₀ | h₀a
    · refine ⟨a, Finset.mem_cons_self a s, fun i hi t ht ↦ ?_⟩
      rcases Finset.mem_cons.mp hi with rfl | his
      · exact ht
      · exact hdom i his t (ha₀ t ht)
    · refine ⟨i₀, Finset.mem_cons_of_mem hi₀, fun i hi t ht ↦ ?_⟩
      rcases Finset.mem_cons.mp hi with rfl | his
      · exact h₀a t ht
      · exact hdom i his t ht

private lemma exists_dominating_upper {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ × Bool) :
    ∃ j₀ ∈ s, ∀ j ∈ s, ∀ t : ℝ, satisfiesUpper (f j₀) t → satisfiesUpper (f j) t := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, fun j hj t ht ↦ by
      rw [Finset.mem_singleton.mp hj]; exact ht⟩
  | cons a s _ _ ih =>
    rcases ih with ⟨j₀, hj₀, hdom⟩
    rcases satisfiesUpper_total (f a) (f j₀) with ha₀ | h₀a
    · refine ⟨a, Finset.mem_cons_self a s, fun j hj t ht ↦ ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hjs
      · exact ht
      · exact hdom j hjs t (ha₀ t ht)
    · refine ⟨j₀, Finset.mem_cons_of_mem hj₀, fun j hj t ht ↦ ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hjs
      · exact h₀a t ht
      · exact hdom j hjs t ht

private lemma exists_satisfiesLower_satisfiesUpper_pair (p q : ℝ × Bool) :
    (∃ t : ℝ, satisfiesLower p t ∧ satisfiesUpper q t) ↔ compatLowerUpper p q := by
  rcases p with ⟨a, bp⟩
  rcases q with ⟨b, bq⟩
  cases bp <;> cases bq <;> simp only [satisfiesLower, satisfiesUpper, compatLowerUpper,
    Bool.or_false, Bool.or_true, ↓reduceIte, Bool.false_eq_true]
  · exact ⟨fun ⟨t, h1, h2⟩ ↦ le_trans h1 h2, fun h ↦ ⟨a, le_rfl, h⟩⟩
  · exact ⟨fun ⟨t, h1, h2⟩ ↦ lt_of_le_of_lt h1 h2,
      fun h ↦ ⟨(a + b) / 2, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨t, h1, h2⟩ ↦ lt_of_lt_of_le h1 h2,
      fun h ↦ ⟨(a + b) / 2, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨t, h1, h2⟩ ↦ lt_trans h1 h2,
      fun h ↦ ⟨(a + b) / 2, by linarith, by linarith⟩⟩

private lemma exists_real_satisfiesLower_satisfiesUpper_iff {ι₁ ι₂ : Type*}
    (L : Finset ι₁) (U : Finset ι₂) (fL : ι₁ → ℝ × Bool) (fU : ι₂ → ℝ × Bool) :
    (∃ t : ℝ, (∀ i ∈ L, satisfiesLower (fL i) t) ∧ (∀ j ∈ U, satisfiesUpper (fU j) t)) ↔
      ∀ i ∈ L, ∀ j ∈ U, compatLowerUpper (fL i) (fU j) := by
  constructor
  · rintro ⟨t, hL, hU⟩ i hi j hj
    exact (exists_satisfiesLower_satisfiesUpper_pair (fL i) (fU j)).mp
      ⟨t, hL i hi, hU j hj⟩
  · intro hcompat
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · rcases U.eq_empty_or_nonempty with rfl | hUne
      · exact ⟨0, by simp, by simp⟩
      · rcases exists_dominating_upper U hUne fU with ⟨j₀, _, hdomU⟩
        refine ⟨(fU j₀).1 - 1, by simp, fun j hj ↦ hdomU j hj _ ?_⟩
        rcases fU j₀ with ⟨b, bq⟩
        cases bq <;> simp [satisfiesUpper]
    · rcases exists_dominating_lower L hLne fL with ⟨i₀, hi₀, hdomL⟩
      rcases U.eq_empty_or_nonempty with rfl | hUne
      · refine ⟨(fL i₀).1 + 1, fun i hi ↦ hdomL i hi _ ?_, by simp⟩
        rcases fL i₀ with ⟨a, bp⟩
        cases bp <;> simp [satisfiesLower]
      · rcases exists_dominating_upper U hUne fU with ⟨j₀, hj₀, hdomU⟩
        rcases (exists_satisfiesLower_satisfiesUpper_pair (fL i₀) (fU j₀)).mpr
          (hcompat i₀ hi₀ j₀ hj₀) with ⟨t, htL, htU⟩
        exact ⟨t, fun i hi ↦ hdomL i hi t htL, fun j hj ↦ hdomU j hj t htU⟩

private def fmBoundCoeff {n : ℕ} (p : (Fin (n + 1) → ℚ) × ℚ) : (Fin n → ℚ) × ℚ :=
  let c := p.1 (Fin.last n)
  ((-c⁻¹) • Fin.init p.1, p.2 / c)

private lemma mul_evalRatLinear_fmBoundCoeff {n : ℕ} (p : (Fin (n + 1) → ℚ) × ℚ)
    (hc : p.1 (Fin.last n) ≠ 0) (x : Fin n → ℝ) :
    (p.1 (Fin.last n) : ℝ) *
        (evalRatLinear (fmBoundCoeff p).1 x + ((fmBoundCoeff p).2 : ℝ)) =
      (p.2 : ℝ) - evalRatLinear (Fin.init p.1) x := by
  have hcr : (p.1 (Fin.last n) : ℝ) ≠ 0 := by exact_mod_cast hc
  simp only [fmBoundCoeff, evalRatLinear_smul, Rat.cast_neg, Rat.cast_inv, Rat.cast_div]
  field_simp [hcr]
  ring

private lemma ratConstraint_snoc_iff {n : ℕ} (p : (Fin (n + 1) → ℚ) × ℚ) (s : Bool)
    (x : Fin n → ℝ) (t : ℝ) :
    (if s then evalRatLinear p.1 (Fin.snoc x t) < (p.2 : ℝ)
      else evalRatLinear p.1 (Fin.snoc x t) ≤ (p.2 : ℝ)) ↔
      (p.1 (Fin.last n) = 0 →
        if s then evalRatLinear (Fin.init p.1) x < (p.2 : ℝ)
        else evalRatLinear (Fin.init p.1) x ≤ (p.2 : ℝ)) ∧
      (0 < p.1 (Fin.last n) →
        satisfiesUpper
          (evalRatLinear (fmBoundCoeff p).1 x + ((fmBoundCoeff p).2 : ℝ), s) t) ∧
      (p.1 (Fin.last n) < 0 →
        satisfiesLower
          (evalRatLinear (fmBoundCoeff p).1 x + ((fmBoundCoeff p).2 : ℝ), s) t) := by
  rw [evalRatLinear_snoc]
  have hmul : p.1 (Fin.last n) ≠ 0 →
      (p.1 (Fin.last n) : ℝ) *
          (evalRatLinear (fmBoundCoeff p).1 x + ((fmBoundCoeff p).2 : ℝ)) =
        (p.2 : ℝ) - evalRatLinear (Fin.init p.1) x :=
    fun hc ↦ mul_evalRatLinear_fmBoundCoeff p hc x
  set c : ℚ := p.1 (Fin.last n)
  rcases lt_trichotomy c 0 with hneg | hzero | hpos
  · have hno0 : ¬(c = 0) := ne_of_lt hneg
    have hnopos : ¬(0 < c) := not_lt_of_gt hneg
    have hcr : (c : ℝ) < 0 := by exact_mod_cast hneg
    have hncr : (0 : ℝ) < -(c : ℝ) := neg_pos.mpr hcr
    have hmul' := hmul hno0
    simp only [hno0, IsEmpty.forall_iff, hnopos, hneg, forall_true_left, true_and,
      satisfiesLower]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true]
    · constructor
      · intro h
        have h1 : (-(c : ℝ)) *
            (evalRatLinear (fmBoundCoeff p).1 x + ((fmBoundCoeff p).2 : ℝ)) ≤
          (-(c : ℝ)) * t := by linarith
        exact le_of_mul_le_mul_left h1 hncr
      · intro h
        have h1 := mul_le_mul_of_nonneg_left h (le_of_lt hncr)
        linarith
    · constructor
      · intro h
        have h1 : (-(c : ℝ)) *
            (evalRatLinear (fmBoundCoeff p).1 x + ((fmBoundCoeff p).2 : ℝ)) <
          (-(c : ℝ)) * t := by linarith
        exact lt_of_mul_lt_mul_left h1 (le_of_lt hncr)
      · intro h
        have h1 := mul_lt_mul_of_pos_left h hncr
        linarith
  · simp [hzero]
  · have hno0 : ¬(c = 0) := ne_of_gt hpos
    have hnoneg : ¬(c < 0) := not_lt_of_gt hpos
    have hcr : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hpos
    have hmul' := hmul hno0
    simp only [hno0, IsEmpty.forall_iff, hpos, forall_true_left, hnoneg, and_true, true_and,
      satisfiesUpper]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true]
    · constructor
      · intro h
        have h1 : (c : ℝ) * t ≤
            (c : ℝ) * (evalRatLinear (fmBoundCoeff p).1 x + ((fmBoundCoeff p).2 : ℝ)) := by
          linarith
        exact le_of_mul_le_mul_left h1 hcr
      · intro h
        have h1 := mul_le_mul_of_nonneg_left h (le_of_lt hcr)
        linarith
    · constructor
      · intro h
        have h1 : (c : ℝ) * t <
            (c : ℝ) * (evalRatLinear (fmBoundCoeff p).1 x + ((fmBoundCoeff p).2 : ℝ)) := by
          linarith
        exact lt_of_mul_lt_mul_left h1 (le_of_lt hcr)
      · intro h
        have h1 := mul_lt_mul_of_pos_left h hcr
        linarith

/-- Existential projection of a rational polyhedron $P \subseteq \mathbb{R}^{n+1}$ along the last
coordinate is again a rational polyhedron in $\mathbb{R}^n$ (Fourier–Motzkin elimination). -/
theorem IsRatPolyhedron.projLast {n : ℕ} {P : Set (Fin (n + 1) → ℝ)}
    (hP : IsRatPolyhedron P) :
    IsRatPolyhedron {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ P} := by
  classical
  rcases isRatPolyhedron_iff.mp hP with ⟨S, W, rfl⟩
  let C : Finset (((Fin (n + 1) → ℚ) × ℚ) × Bool) :=
    S.image (fun p ↦ (p, true)) ∪ W.image (fun p ↦ (p, false))
  have hmemP : ∀ (x : Fin n → ℝ) (t : ℝ),
      Fin.snoc x t ∈ (⋂ p ∈ S, ratStrictHalfSpace p.1 p.2) ∩
        (⋂ p ∈ W, ratWeakHalfSpace p.1 p.2) ↔
      ∀ q ∈ C, (if q.2 then evalRatLinear q.1.1 (Fin.snoc x t) < (q.1.2 : ℝ)
        else evalRatLinear q.1.1 (Fin.snoc x t) ≤ (q.1.2 : ℝ)) := by
    intro x t
    constructor
    · rintro ⟨hS, hW⟩ q hq
      rcases Finset.mem_union.mp hq with hqS | hqW
      · rcases Finset.mem_image.mp hqS with ⟨p, hp, rfl⟩
        simpa using Set.mem_iInter₂.mp hS p hp
      · rcases Finset.mem_image.mp hqW with ⟨p, hp, rfl⟩
        simpa using Set.mem_iInter₂.mp hW p hp
    · intro h
      refine ⟨Set.mem_iInter₂.mpr fun p hp ↦ ?_, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
      · simpa using h (p, true) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
      · simpa using h (p, false) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  let C₀ := C.filter (fun q ↦ q.1.1 (Fin.last n) = 0)
  let C_pos := C.filter (fun q ↦ 0 < q.1.1 (Fin.last n))
  let C_neg := C.filter (fun q ↦ q.1.1 (Fin.last n) < 0)
  let H₀ (q : ((Fin (n + 1) → ℚ) × ℚ) × Bool) : Set (Fin n → ℝ) :=
    if q.2 then ratStrictHalfSpace (Fin.init q.1.1) q.1.2
    else ratWeakHalfSpace (Fin.init q.1.1) q.1.2
  let H_pair (p q : ((Fin (n + 1) → ℚ) × ℚ) × Bool) : Set (Fin n → ℝ) :=
    let bL := fmBoundCoeff p.1
    let bU := fmBoundCoeff q.1
    if p.2 || q.2 then ratStrictHalfSpace (bL.1 - bU.1) (bU.2 - bL.2)
    else ratWeakHalfSpace (bL.1 - bU.1) (bU.2 - bL.2)
  have hH₀ : ∀ q, IsRatPolyhedron (H₀ q) := by
    intro q; dsimp [H₀]; split_ifs
    · exact isRatPolyhedron_ratStrictHalfSpace _ _
    · exact isRatPolyhedron_ratWeakHalfSpace _ _
  have hH_pair : ∀ p q, IsRatPolyhedron (H_pair p q) := by
    intro p q; dsimp [H_pair]; split_ifs
    · exact isRatPolyhedron_ratStrictHalfSpace _ _
    · exact isRatPolyhedron_ratWeakHalfSpace _ _
  have hmemH₀ : ∀ (q : ((Fin (n + 1) → ℚ) × ℚ) × Bool) (x : Fin n → ℝ),
      x ∈ H₀ q ↔
        (if q.2 then evalRatLinear (Fin.init q.1.1) x < (q.1.2 : ℝ)
          else evalRatLinear (Fin.init q.1.1) x ≤ (q.1.2 : ℝ)) := by
    intro q x; dsimp [H₀]; cases q.2 <;> simp
  have hEq : {x : Fin n → ℝ | ∃ t : ℝ,
      Fin.snoc x t ∈ (⋂ p ∈ S, ratStrictHalfSpace p.1 p.2) ∩
        (⋂ p ∈ W, ratWeakHalfSpace p.1 p.2)} =
      (⋂ q ∈ C₀, H₀ q) ∩ (⋂ r ∈ C_neg ×ˢ C_pos, H_pair r.1 r.2) := by
    ext x
    simp only [Set.mem_ofPred_eq, hmemP]
    have hsplit : ∀ t : ℝ,
        (∀ q ∈ C, (if q.2 then evalRatLinear q.1.1 (Fin.snoc x t) < (q.1.2 : ℝ)
          else evalRatLinear q.1.1 (Fin.snoc x t) ≤ (q.1.2 : ℝ))) ↔
        (∀ q ∈ C₀, x ∈ H₀ q) ∧
          (∀ p ∈ C_neg, satisfiesLower
            (evalRatLinear (fmBoundCoeff p.1).1 x + ((fmBoundCoeff p.1).2 : ℝ), p.2) t) ∧
          (∀ q ∈ C_pos, satisfiesUpper
            (evalRatLinear (fmBoundCoeff q.1).1 x + ((fmBoundCoeff q.1).2 : ℝ), q.2) t) := by
      intro t
      simp only [C₀, C_neg, C_pos, Finset.mem_filter, hmemH₀]
      constructor
      · intro h
        refine ⟨fun q ⟨hq, hq0⟩ ↦ ((ratConstraint_snoc_iff q.1 q.2 x t).mp (h q hq)).1 hq0,
          fun p ⟨hp, hpn⟩ ↦ ((ratConstraint_snoc_iff p.1 p.2 x t).mp (h p hp)).2.2 hpn,
          fun q ⟨hq, hqp⟩ ↦ ((ratConstraint_snoc_iff q.1 q.2 x t).mp (h q hq)).2.1 hqp⟩
      · rintro ⟨h0, hn, hp⟩ q hq
        rw [ratConstraint_snoc_iff]
        exact ⟨fun hq0 ↦ h0 q ⟨hq, hq0⟩, fun hqp ↦ hp q ⟨hq, hqp⟩, fun hqn ↦ hn q ⟨hq, hqn⟩⟩
    rw [exists_congr hsplit, exists_and_left]
    rw [exists_real_satisfiesLower_satisfiesUpper_iff C_neg C_pos
      (fun p ↦ (evalRatLinear (fmBoundCoeff p.1).1 x + ((fmBoundCoeff p.1).2 : ℝ), p.2))
      (fun q ↦ (evalRatLinear (fmBoundCoeff q.1).1 x + ((fmBoundCoeff q.1).2 : ℝ), q.2))]
    have hpair : ∀ p q,
        compatLowerUpper
          (evalRatLinear (fmBoundCoeff p.1).1 x + ((fmBoundCoeff p.1).2 : ℝ), p.2)
          (evalRatLinear (fmBoundCoeff q.1).1 x + ((fmBoundCoeff q.1).2 : ℝ), q.2) ↔
        x ∈ H_pair p q := by
      intro p q
      dsimp [compatLowerUpper, H_pair]
      cases p.2 || q.2 <;> simp only [↓reduceIte, Bool.false_eq_true, mem_ratStrictHalfSpace_iff,
        mem_ratWeakHalfSpace_iff, evalRatLinear_sub, Rat.cast_sub] <;>
        (constructor <;> intro h <;> linarith)
    simp only [hpair, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_product]
    exact and_congr Iff.rfl
      ⟨fun h r hr ↦ h r.1 hr.1 r.2 hr.2, fun h p hp q hq ↦ h (p, q) ⟨hp, hq⟩⟩
  rw [hEq]
  have hpoly_biInter : ∀ {ι : Type} (s : Finset ι) (g : ι → Set (Fin n → ℝ)),
      (∀ i ∈ s, IsRatPolyhedron (g i)) → IsRatPolyhedron (⋂ i ∈ s, g i) := by
    intro ι s g hg
    induction s using Finset.induction with
    | empty =>
      have hempty : (⋂ i ∈ (∅ : Finset ι), g i) = Set.univ := by ext x; simp
      rw [hempty]
      exact isRatPolyhedron_univ
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact (hg a (Finset.mem_insert_self a s)).inter
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  exact (hpoly_biInter C₀ H₀ fun q _ ↦ hH₀ q).inter
    (hpoly_biInter (C_neg ×ˢ C_pos) (fun r ↦ H_pair r.1 r.2) fun r _ ↦ hH_pair r.1 r.2)

/-- Existential projection of a finite union of rational polyhedra along the last coordinate is
again a finite union of rational polyhedra. -/
theorem IsFiniteUnionRatPolyhedra.projLast {n : ℕ} {X : Set (Fin (n + 1) → ℝ)}
    (hX : IsFiniteUnionRatPolyhedra X) :
    IsFiniteUnionRatPolyhedra {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ X} := by
  rcases isFiniteUnionRatPolyhedra_iff.mp hX with ⟨k, P, hP, rfl⟩
  have h : {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ ⋃ i, P i} =
      ⋃ i, {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ P i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact exists_comm
  rw [h]
  exact isFiniteUnionRatPolyhedra_iUnion_of_finite fun i ↦
    (hP i).projLast.isFiniteUnionRatPolyhedra

/-! ### Theorem 2.1: Quantifier Elimination for $\langle \mathbb{R}, +, <, 1 \rangle$ -/

private lemma smallLang_term_eq_evalRatLinear {m : ℕ} (t : smallLang.Term (Fin m)) :
    ∃ (a : Fin m → ℚ) (b : ℚ), ∀ x : Fin m → ℝ,
      t.realize x = evalRatLinear a x + (b : ℝ) := by
  induction t with
  | var i =>
    exact ⟨Pi.single i 1, 0, fun x ↦ by simp⟩
  | func f ts ih =>
    cases f with
    | one =>
      exact ⟨0, 1, fun x ↦ by simp [Term.realize]⟩
    | add =>
      rcases ih 0 with ⟨a₀, b₀, h₀⟩
      rcases ih 1 with ⟨a₁, b₁, h₁⟩
      refine ⟨a₀ + a₁, b₀ + b₁, fun x ↦ ?_⟩
      change (ts 0).realize x + (ts 1).realize x = _
      rw [h₀ x, h₁ x, evalRatLinear_add, Rat.cast_add]
      ring

private lemma isFiniteUnionRatPolyhedra_boundedFormula {n k : ℕ}
    (φ : smallLang.BoundedFormula (Fin n) k) :
    IsFiniteUnionRatPolyhedra
      {x : Fin (n + k) → ℝ | φ.Realize (x ∘ Fin.castAdd k) (x ∘ Fin.natAdd n)} := by
  induction φ with
  | falsum =>
    exact isFiniteUnionRatPolyhedra_empty
  | @equal m t₁ t₂ =>
    let e := finSumFinEquiv (m := n) (n := m)
    rcases smallLang_term_eq_evalRatLinear (t₁.relabel e) with ⟨a₁, b₁, h₁⟩
    rcases smallLang_term_eq_evalRatLinear (t₂.relabel e) with ⟨a₂, b₂, h₂⟩
    have hterm : ∀ (t : smallLang.Term (Fin n ⊕ Fin m)) (x : Fin (n + m) → ℝ),
        t.realize (Sum.elim (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)) =
          (t.relabel e).realize x := by
      intro t x
      rw [Term.realize_relabel]
      refine congr (congr rfl (funext fun u ↦ ?_)) rfl
      rcases u with i | j <;> simp [e]
    have hset : {x : Fin (n + m) → ℝ |
        (BoundedFormula.equal t₁ t₂).Realize (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)} =
        ratWeakHalfSpace (a₁ - a₂) (b₂ - b₁) ∩ ratWeakHalfSpace (a₂ - a₁) (b₁ - b₂) := by
      ext x
      simp only [Set.mem_ofPred_eq, BoundedFormula.Realize, hterm, h₁, h₂, Set.mem_inter_iff,
        mem_ratWeakHalfSpace_iff, evalRatLinear_sub, Rat.cast_sub]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
    rw [hset]
    exact ((isRatPolyhedron_ratWeakHalfSpace _ _).inter
      (isRatPolyhedron_ratWeakHalfSpace _ _)).isFiniteUnionRatPolyhedra
  | @rel m l R ts =>
    cases R with
    | lt =>
      let e := finSumFinEquiv (m := n) (n := m)
      rcases smallLang_term_eq_evalRatLinear ((ts 0).relabel e) with ⟨a₁, b₁, h₁⟩
      rcases smallLang_term_eq_evalRatLinear ((ts 1).relabel e) with ⟨a₂, b₂, h₂⟩
      have hterm : ∀ (t : smallLang.Term (Fin n ⊕ Fin m)) (x : Fin (n + m) → ℝ),
          t.realize (Sum.elim (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)) =
            (t.relabel e).realize x := by
        intro t x
        rw [Term.realize_relabel]
        refine congr (congr rfl (funext fun u ↦ ?_)) rfl
        rcases u with i | j <;> simp [e]
      have hset : {x : Fin (n + m) → ℝ |
          (BoundedFormula.rel OrderLtRel.lt ts).Realize
            (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)} =
          ratStrictHalfSpace (a₁ - a₂) (b₂ - b₁) := by
        ext x
        simp only [Set.mem_ofPred_eq, BoundedFormula.Realize, smallLang_relMap_lt, hterm, h₁, h₂,
          mem_ratStrictHalfSpace_iff, evalRatLinear_sub, Rat.cast_sub]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hset]
      exact (isRatPolyhedron_ratStrictHalfSpace _ _).isFiniteUnionRatPolyhedra
  | imp f₁ f₂ ih₁ ih₂ =>
    have hset : {x : Fin (n + _) → ℝ |
        (f₁.imp f₂).Realize (x ∘ Fin.castAdd _) (x ∘ Fin.natAdd n)} =
        {x : Fin (n + _) → ℝ | f₁.Realize (x ∘ Fin.castAdd _) (x ∘ Fin.natAdd n)}ᶜ ∪
          {x : Fin (n + _) → ℝ | f₂.Realize (x ∘ Fin.castAdd _) (x ∘ Fin.natAdd n)} := by
      ext x; simp [imp_iff_not_or]
    rw [hset]
    exact ih₁.compl.union ih₂
  | @all m f ih =>
    have hset : {x : Fin (n + m) → ℝ |
        f.all.Realize (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)} =
        {x : Fin (n + m) → ℝ | ∃ t : ℝ,
          Fin.snoc x t ∈
            {y : Fin (n + (m + 1)) → ℝ |
              f.Realize (y ∘ Fin.castAdd (m + 1)) (y ∘ Fin.natAdd n)}ᶜ}ᶜ := by
      ext x
      simp only [BoundedFormula.Realize, Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists,
        Classical.not_not]
      refine forall_congr' fun t ↦ iff_of_eq (congr (congr rfl ?_) ?_)
      · ext i
        change x (Fin.castAdd m i) =
          @Fin.snoc (n + m) (fun _ ↦ ℝ) x t (Fin.castAdd m i).castSucc
        rw [Fin.snoc_castSucc]
      · ext j
        refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · change @Fin.snoc m (fun _ ↦ ℝ) (x ∘ Fin.natAdd n) t (Fin.last m) =
            @Fin.snoc (n + m) (fun _ ↦ ℝ) x t (Fin.natAdd n (Fin.last m))
          rw [Fin.snoc_last]
          have hlast : (Fin.natAdd n (Fin.last m) : Fin (n + m + 1)) = Fin.last (n + m) := by
            ext; simp [Fin.natAdd]
          rw [hlast, Fin.snoc_last]
        · change @Fin.snoc m (fun _ ↦ ℝ) (x ∘ Fin.natAdd n) t j₀.castSucc =
            @Fin.snoc (n + m) (fun _ ↦ ℝ) x t (Fin.natAdd n j₀.castSucc)
          rw [Fin.snoc_castSucc]
          have hcast : (Fin.natAdd n j₀.castSucc : Fin (n + m + 1)) =
              (Fin.natAdd n j₀).castSucc := by
            ext; simp [Fin.natAdd]
          rw [hcast, Fin.snoc_castSucc]
          rfl
    rw [hset]
    exact ih.compl.projLast.compl

/-- Quantifier elimination for $\langle \mathbb{R}, +, <, 1 \rangle$: a relation
$X \subseteq \mathbb{R}^n$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable if and only if it is
a finite union of rational polyhedra (`\label{th:quantifier-elimination-for-R-plus}`). -/
theorem isSmallDefinable_iff_isFiniteUnionRatPolyhedra {n : ℕ} {X : Set (Fin n → ℝ)} :
    IsSmallDefinable X ↔ IsFiniteUnionRatPolyhedra X := by
  constructor
  · rw [isSmallDefinable_iff]
    rintro ⟨φ, rfl⟩
    have h := isFiniteUnionRatPolyhedra_boundedFormula φ
    convert h using 1
    ext x
    simp only [Set.mem_ofPred_eq, Formula.Realize]
    refine iff_of_eq (congr (congr rfl ?_) (Subsingleton.elim _ _))
    ext i; rfl
  · exact IsFiniteUnionRatPolyhedra.isSmallDefinable

/-- Syntactic quantifier elimination for $\langle \mathbb{R}, +, <, 1 \rangle$: every first-order
formula $\varphi(x_1, \dots, x_n)$ in `smallLang` is equivalent over $\mathbb{R}$ to a finite
disjunction of finite conjunctions of strict and weak integer linear inequalities
(`\label{th:quantifier-elimination-for-R-plus}`). -/
theorem exists_boolean_linear_formula_equiv_smallLang {n : ℕ}
    (φ : smallLang.Formula (Fin n)) :
    ∃ (k : ℕ) (S W : Fin k → Finset ((Fin n → ℤ) × ℤ)),
      ∀ x : Fin n → ℝ,
        φ.Realize x ↔
          ∃ i : Fin k,
            (∀ p ∈ S i, evalIntLinear p.1 x < (p.2 : ℝ)) ∧
            (∀ q ∈ W i, evalIntLinear q.1 x ≤ (q.2 : ℝ)) := by
  have hdef : IsSmallDefinable (Set.ofPred φ.Realize) := by
    rw [isSmallDefinable_iff]; exact ⟨φ, rfl⟩
  rcases isFiniteUnionRatPolyhedra_iff.mp
    (isSmallDefinable_iff_isFiniteUnionRatPolyhedra.mp hdef) with ⟨k, P, hP, hEq⟩
  have hP' : ∀ i, ∃ (Sq Wq : Finset ((Fin n → ℚ) × ℚ)),
      P i = (⋂ p ∈ Sq, ratStrictHalfSpace p.1 p.2) ∩ (⋂ p ∈ Wq, ratWeakHalfSpace p.1 p.2) :=
    fun i ↦ isRatPolyhedron_iff.mp (hP i)
  choose Sq Wq hPq using hP'
  have hclear : ∀ (p : (Fin n → ℚ) × ℚ),
      ∃ q : (Fin n → ℤ) × ℤ,
        (∀ x : Fin n → ℝ,
          evalRatLinear p.1 x < (p.2 : ℝ) ↔ evalIntLinear q.1 x < (q.2 : ℝ)) ∧
        (∀ x : Fin n → ℝ,
          evalRatLinear p.1 x ≤ (p.2 : ℝ) ↔ evalIntLinear q.1 x ≤ (q.2 : ℝ)) := by
    intro p
    rcases exists_int_clear_den p.1 p.2 with ⟨D, A, B, hD, hA, hB⟩
    have hD_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hAx : ∀ x : Fin n → ℝ, evalIntLinear A x = (D : ℝ) * evalRatLinear p.1 x := by
      intro x
      rw [evalIntLinear_eq_evalRatLinear, evalRatLinear_def, evalRatLinear_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hAi : ((A i : ℚ) : ℝ) = (D : ℝ) * (p.1 i : ℝ) := by exact_mod_cast hA i
      rw [hAi, mul_assoc]
    have hBr : (B : ℝ) = (D : ℝ) * (p.2 : ℝ) := by exact_mod_cast hB
    refine ⟨(A, B), fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hAx x, hBr, mul_lt_mul_iff_right₀ hD_real]
    · rw [hAx x, hBr, mul_le_mul_iff_right₀ hD_real]
  choose toInt htoInt_lt htoInt_le using hclear
  classical
  refine ⟨k, fun i ↦ (Sq i).image toInt, fun i ↦ (Wq i).image toInt, fun x ↦ ?_⟩
  have hx : φ.Realize x ↔ x ∈ ⋃ i, P i := by rw [← hEq, Set.mem_ofPred_eq]
  rw [hx, Set.mem_iUnion]
  refine exists_congr fun i ↦ ?_
  rw [hPq i]
  simp only [Set.mem_inter_iff, Set.mem_iInter, mem_ratStrictHalfSpace_iff,
    mem_ratWeakHalfSpace_iff, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ← htoInt_lt, ← htoInt_le]

/-- Preimage of a rational polyhedron along a rational affine map
$x \mapsto (j \mapsto \sum_i A_{j,i} x_i + c_j)$ is a rational polyhedron. -/
theorem IsRatPolyhedron.preimage_ratAffine {m n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsRatPolyhedron P) (A : Fin n → Fin m → ℚ) (c : Fin n → ℚ) :
    IsRatPolyhedron
      {x : Fin m → ℝ | (fun j ↦ evalRatLinear (A j) x + (c j : ℝ)) ∈ P} := by
  classical
  rcases isRatPolyhedron_iff.mp hP with ⟨S, W, rfl⟩
  let pullCoeff (a : Fin n → ℚ) : Fin m → ℚ := fun i ↦ ∑ j, a j * A j i
  let pullRhs (a : Fin n → ℚ) (b : ℚ) : ℚ := b - ∑ j, a j * c j
  have hcast_sum : ∀ (f : Fin n → ℚ) (g : Fin n → ℚ),
      ((∑ j : Fin n, f j * g j : ℚ) : ℝ) = ∑ j : Fin n, (f j : ℝ) * (g j : ℝ) := by
    intro f g
    have h : ∀ s : Finset (Fin n),
        ((∑ j ∈ s, f j * g j : ℚ) : ℝ) = ∑ j ∈ s, (f j : ℝ) * (g j : ℝ) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, Rat.cast_add, Rat.cast_mul, ih]
    exact h Finset.univ
  have hlin : ∀ (a : Fin n → ℚ) (x : Fin m → ℝ),
      evalRatLinear a (fun j ↦ evalRatLinear (A j) x + (c j : ℝ)) =
        evalRatLinear (pullCoeff a) x + (∑ j, (a j : ℝ) * (c j : ℝ)) := by
    intro a x
    simp only [evalRatLinear_def, pullCoeff, mul_add, Finset.sum_add_distrib]
    congr 1
    calc
      ∑ j : Fin n, (a j : ℝ) * ∑ i : Fin m, (A j i : ℝ) * x i
        = ∑ j : Fin n, ∑ i : Fin m, ((a j : ℝ) * (A j i : ℝ)) * x i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin m, ∑ j : Fin n, ((a j : ℝ) * (A j i : ℝ)) * x i := Finset.sum_comm
      _ = ∑ i : Fin m, ((∑ j : Fin n, a j * A j i : ℚ) : ℝ) * x i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul, hcast_sum a (fun j ↦ A j i)]
  refine isRatPolyhedron_iff.mpr
    ⟨S.image (fun p ↦ (pullCoeff p.1, pullRhs p.1 p.2)),
     W.image (fun p ↦ (pullCoeff p.1, pullRhs p.1 p.2)), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_ratStrictHalfSpace_iff,
    mem_ratWeakHalfSpace_iff, hlin, pullRhs, Rat.cast_sub, hcast_sum]
  exact and_congr
    (forall_congr' fun p ↦ forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    (forall_congr' fun p ↦ forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

/-- Preimage of an $\langle \mathbb{R}, +, <, 1 \rangle$-definable set along a rational affine map
is $\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem IsSmallDefinable.preimage_ratAffine {m n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) (A : Fin n → Fin m → ℚ) (c : Fin n → ℚ) :
    IsSmallDefinable
      {x : Fin m → ℝ | (fun j ↦ evalRatLinear (A j) x + (c j : ℝ)) ∈ X} := by
  rcases isFiniteUnionRatPolyhedra_iff.mp
    (isSmallDefinable_iff_isFiniteUnionRatPolyhedra.mp hX) with ⟨k, P, hP, rfl⟩
  rw [isSmallDefinable_iff_isFiniteUnionRatPolyhedra]
  have hEq : {x : Fin m → ℝ | (fun j ↦ evalRatLinear (A j) x + (c j : ℝ)) ∈ ⋃ i, P i} =
      ⋃ i, {x : Fin m → ℝ | (fun j ↦ evalRatLinear (A j) x + (c j : ℝ)) ∈ P i} := by
    ext x; simp
  rw [hEq]
  exact isFiniteUnionRatPolyhedra_iUnion_of_finite fun i ↦
    ((hP i).preimage_ratAffine A c).isFiniteUnionRatPolyhedra

/-- Existential projection along `Fin.snoc` preserves `IsSmallDefinable`. -/
theorem IsSmallDefinable.projLast {n : ℕ} {X : Set (Fin (n + 1) → ℝ)}
    (hX : IsSmallDefinable X) :
    IsSmallDefinable {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ X} :=
  isSmallDefinable_iff_isFiniteUnionRatPolyhedra.mpr
    ((isSmallDefinable_iff_isFiniteUnionRatPolyhedra.mp hX).projLast)

/-! ### Corollary 2.2: 1D Rational Intervals and Rational Points in Nonempty Sets -/

/-- A subset $I \subseteq \mathbb{R}$ is a rational-endpoint interval if it is $\mathbb{R}$, a
bounded open/closed/half-open interval with rational endpoints, or a rational ray. -/
def IsRatInterval (I : Set ℝ) : Prop :=
  I = Set.univ ∨
  (∃ b : ℚ, I = Set.Iio (b : ℝ) ∨ I = Set.Iic (b : ℝ)) ∨
  (∃ a : ℚ, I = Set.Ioi (a : ℝ) ∨ I = Set.Ici (a : ℝ)) ∨
  (∃ a b : ℚ, I = Set.Ioo (a : ℝ) (b : ℝ) ∨ I = Set.Ico (a : ℝ) (b : ℝ) ∨
    I = Set.Ioc (a : ℝ) (b : ℝ) ∨ I = Set.Icc (a : ℝ) (b : ℝ))

/-- A subset $S \subseteq \mathbb{R}$ is a finite union of intervals with rational endpoints. -/
def IsFiniteUnionRatIntervals (S : Set ℝ) : Prop :=
  ∃ (k : ℕ) (I : Fin k → Set ℝ), (∀ j, IsRatInterval (I j)) ∧ S = ⋃ j, I j

lemma isRatInterval_def (I : Set ℝ) :
    IsRatInterval I =
      (I = Set.univ ∨
      (∃ b : ℚ, I = Set.Iio (b : ℝ) ∨ I = Set.Iic (b : ℝ)) ∨
      (∃ a : ℚ, I = Set.Ioi (a : ℝ) ∨ I = Set.Ici (a : ℝ)) ∨
      (∃ a b : ℚ, I = Set.Ioo (a : ℝ) (b : ℝ) ∨ I = Set.Ico (a : ℝ) (b : ℝ) ∨
        I = Set.Ioc (a : ℝ) (b : ℝ) ∨ I = Set.Icc (a : ℝ) (b : ℝ))) := by rfl

lemma isFiniteUnionRatIntervals_def (S : Set ℝ) :
    IsFiniteUnionRatIntervals S =
      ∃ (k : ℕ) (I : Fin k → Set ℝ), (∀ j, IsRatInterval (I j)) ∧ S = ⋃ j, I j := by rfl

lemma isRatInterval_empty : IsRatInterval (∅ : Set ℝ) :=
  Or.inr <| Or.inr <| Or.inr ⟨0, 0, Or.inl (by simp)⟩

private lemma isRatInterval_of_polyhedron_fin1 {P : Set (Fin 1 → ℝ)}
    (hP : IsRatPolyhedron P) : IsRatInterval {t : ℝ | (fun _ ↦ t) ∈ P} := by
  classical
  rcases isRatPolyhedron_iff.mp hP with ⟨S, W, rfl⟩
  let C : Finset (((Fin 1 → ℚ) × ℚ) × Bool) :=
    S.image (fun p ↦ (p, true)) ∪ W.image (fun p ↦ (p, false))
  have hmemP : ∀ t : ℝ,
      (fun _ : Fin 1 ↦ t) ∈ (⋂ p ∈ S, ratStrictHalfSpace p.1 p.2) ∩
        (⋂ p ∈ W, ratWeakHalfSpace p.1 p.2) ↔
      ∀ q ∈ C, (if q.2 then (q.1.1 0 : ℝ) * t < (q.1.2 : ℝ)
        else (q.1.1 0 : ℝ) * t ≤ (q.1.2 : ℝ)) := by
    intro t
    have heval : ∀ a : Fin 1 → ℚ, evalRatLinear a (fun _ ↦ t) = (a 0 : ℝ) * t := by
      intro a; simp [evalRatLinear_def]
    constructor
    · rintro ⟨hS, hW⟩ q hq
      rcases Finset.mem_union.mp hq with hqS | hqW
      · rcases Finset.mem_image.mp hqS with ⟨p, hp, rfl⟩
        simpa [heval] using Set.mem_iInter₂.mp hS p hp
      · rcases Finset.mem_image.mp hqW with ⟨p, hp, rfl⟩
        simpa [heval] using Set.mem_iInter₂.mp hW p hp
    · intro h
      refine ⟨Set.mem_iInter₂.mpr fun p hp ↦ ?_, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
      · simpa [heval] using h (p, true) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
      · simpa [heval] using h (p, false) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  let C₀ := C.filter (fun q ↦ q.1.1 0 = 0)
  by_cases h0 : ∀ q ∈ C₀, (if q.2 then (0 : ℝ) < (q.1.2 : ℝ) else (0 : ℝ) ≤ (q.1.2 : ℝ))
  · let C_pos := C.filter (fun q ↦ 0 < q.1.1 0)
    let C_neg := C.filter (fun q ↦ q.1.1 0 < 0)
    let fL (p : ((Fin 1 → ℚ) × ℚ) × Bool) : ℚ × Bool := (p.1.2 / p.1.1 0, p.2)
    let fU (q : ((Fin 1 → ℚ) × ℚ) × Bool) : ℚ × Bool := (q.1.2 / q.1.1 0, q.2)
    have hEq : {t : ℝ | (fun _ : Fin 1 ↦ t) ∈
        (⋂ p ∈ S, ratStrictHalfSpace p.1 p.2) ∩ (⋂ p ∈ W, ratWeakHalfSpace p.1 p.2)} =
        {t : ℝ | (∀ p ∈ C_neg, satisfiesLower ((fL p).1, (fL p).2) t) ∧
          (∀ q ∈ C_pos, satisfiesUpper ((fU q).1, (fU q).2) t)} := by
      ext t
      simp only [Set.mem_ofPred_eq, hmemP]
      constructor
      · intro ht
        refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
        · rcases Finset.mem_filter.mp hp with ⟨hpC, hneg⟩
          have h := ht p hpC
          have hcr : (p.1.1 0 : ℝ) < 0 := by exact_mod_cast hneg
          have hncr : (0 : ℝ) < -(p.1.1 0 : ℝ) := neg_pos.mpr hcr
          have hdiv : ((fL p).1 : ℝ) * (-(p.1.1 0 : ℝ)) = -(p.1.2 : ℝ) := by
            dsimp [fL]; push_cast
            have hne : (p.1.1 0 : ℝ) ≠ 0 := ne_of_lt hcr
            field_simp [hne]
          cases hb : p.2 <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, fL,
            satisfiesLower] at h ⊢
          · exact le_of_mul_le_mul_right (by linarith) hncr
          · exact lt_of_mul_lt_mul_right (by linarith) (le_of_lt hncr)
        · rcases Finset.mem_filter.mp hq with ⟨hqC, hpos⟩
          have h := ht q hqC
          have hcr : (0 : ℝ) < (q.1.1 0 : ℝ) := by exact_mod_cast hpos
          have hdiv : (q.1.1 0 : ℝ) * ((fU q).1 : ℝ) = (q.1.2 : ℝ) := by
            dsimp [fU]; push_cast
            have hne : (q.1.1 0 : ℝ) ≠ 0 := ne_of_gt hcr
            field_simp [hne]
          cases hb : q.2 <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, fU,
            satisfiesUpper] at h ⊢
          · exact le_of_mul_le_mul_left (by linarith) hcr
          · exact lt_of_mul_lt_mul_left (by linarith) (le_of_lt hcr)
      · rintro ⟨hL, hU⟩ q hqC
        rcases lt_trichotomy (q.1.1 0) 0 with hneg | hzero | hpos
        · have h := hL q (Finset.mem_filter.mpr ⟨hqC, hneg⟩)
          have hcr : (q.1.1 0 : ℝ) < 0 := by exact_mod_cast hneg
          have hncr : (0 : ℝ) < -(q.1.1 0 : ℝ) := neg_pos.mpr hcr
          have hdiv : ((fL q).1 : ℝ) * (-(q.1.1 0 : ℝ)) = -(q.1.2 : ℝ) := by
            dsimp [fL]; push_cast; field_simp [ne_of_lt hcr]
          cases hb : q.2 <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, fL,
            satisfiesLower] at h ⊢
          · have hm := mul_le_mul_of_nonneg_right h (le_of_lt hncr); linarith
          · have hm := mul_lt_mul_of_pos_right h hncr; linarith
        · have h := h0 q (Finset.mem_filter.mpr ⟨hqC, hzero⟩)
          simpa [hzero] using h
        · have h := hU q (Finset.mem_filter.mpr ⟨hqC, hpos⟩)
          have hcr : (0 : ℝ) < (q.1.1 0 : ℝ) := by exact_mod_cast hpos
          have hdiv : (q.1.1 0 : ℝ) * ((fU q).1 : ℝ) = (q.1.2 : ℝ) := by
            dsimp [fU]; push_cast; field_simp [ne_of_gt hcr]
          cases hb : q.2 <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, fU,
            satisfiesUpper] at h ⊢
          · have hm := mul_le_mul_of_nonneg_left h (le_of_lt hcr); linarith
          · have hm := mul_lt_mul_of_pos_left h hcr; linarith
    rw [hEq]
    rcases C_neg.eq_empty_or_nonempty with hL_emp | hL_ne
    · rcases C_pos.eq_empty_or_nonempty with hU_emp | hU_ne
      · left; ext t; simp [hL_emp, hU_emp]
      · rcases exists_dominating_upper C_pos hU_ne (fun q ↦ ((fU q).1, (fU q).2)) with
          ⟨q₀, hq₀, hdomU⟩
        have hset : {t : ℝ | (∀ p ∈ C_neg, satisfiesLower ((fL p).1, (fL p).2) t) ∧
            (∀ q ∈ C_pos, satisfiesUpper ((fU q).1, (fU q).2) t)} =
            {t : ℝ | satisfiesUpper ((fU q₀).1, (fU q₀).2) t} := by
          ext t; simp only [hL_emp, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
            true_and, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h q₀ hq₀, fun h q hq ↦ hdomU q hq t h⟩
        rw [hset]
        right; left; refine ⟨(fU q₀).1, ?_⟩
        cases hb : (fU q₀).2
        · right; ext t; simp [satisfiesUpper]
        · left; ext t; simp [satisfiesUpper]
    · rcases exists_dominating_lower C_neg hL_ne (fun p ↦ ((fL p).1, (fL p).2)) with
        ⟨p₀, hp₀, hdomL⟩
      rcases C_pos.eq_empty_or_nonempty with hU_emp | hU_ne
      · have hset : {t : ℝ | (∀ p ∈ C_neg, satisfiesLower ((fL p).1, (fL p).2) t) ∧
            (∀ q ∈ C_pos, satisfiesUpper ((fU q).1, (fU q).2) t)} =
            {t : ℝ | satisfiesLower ((fL p₀).1, (fL p₀).2) t} := by
          ext t; simp only [hU_emp, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
            and_true, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h p₀ hp₀, fun h p hp ↦ hdomL p hp t h⟩
        rw [hset]
        right; right; left; refine ⟨(fL p₀).1, ?_⟩
        cases hb : (fL p₀).2
        · right; ext t; simp [satisfiesLower]
        · left; ext t; simp [satisfiesLower]
      · rcases exists_dominating_upper C_pos hU_ne (fun q ↦ ((fU q).1, (fU q).2)) with
          ⟨q₀, hq₀, hdomU⟩
        have hset : {t : ℝ | (∀ p ∈ C_neg, satisfiesLower ((fL p).1, (fL p).2) t) ∧
            (∀ q ∈ C_pos, satisfiesUpper ((fU q).1, (fU q).2) t)} =
            {t : ℝ | satisfiesLower ((fL p₀).1, (fL p₀).2) t ∧
              satisfiesUpper ((fU q₀).1, (fU q₀).2) t} := by
          ext t; simp only [Set.mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 p₀ hp₀, h2 q₀ hq₀⟩,
            fun ⟨h1, h2⟩ ↦ ⟨fun p hp ↦ hdomL p hp t h1, fun q hq ↦ hdomU q hq t h2⟩⟩
        rw [hset]
        right; right; right; refine ⟨(fL p₀).1, (fU q₀).1, ?_⟩
        cases hbL : (fL p₀).2 <;> cases hbU : (fU q₀).2
        · right; right; right; ext t; simp [satisfiesLower, satisfiesUpper]
        · right; left; ext t; simp [satisfiesLower, satisfiesUpper]
        · right; right; left; ext t; simp [satisfiesLower, satisfiesUpper]
        · left; ext t; simp [satisfiesLower, satisfiesUpper]
  · push Not at h0
    rcases h0 with ⟨q, hq₀, hfalse⟩
    rcases Finset.mem_filter.mp hq₀ with ⟨hqC, hq0⟩
    have hemp : {t : ℝ | (fun _ : Fin 1 ↦ t) ∈
        (⋂ p ∈ S, ratStrictHalfSpace p.1 p.2) ∩ (⋂ p ∈ W, ratWeakHalfSpace p.1 p.2)} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hmemP]
      intro hall
      have h := hall q hqC
      rw [hq0, Rat.cast_zero, zero_mul] at h
      exact hfalse h
    rw [hemp]
    exact isRatInterval_empty

private lemma isRatPolyhedron_of_isRatInterval {I : Set ℝ} (hI : IsRatInterval I) :
    IsRatPolyhedron {x : Fin 1 → ℝ | x 0 ∈ I} := by
  have heval1 : ∀ x : Fin 1 → ℝ, evalRatLinear (fun _ ↦ (1 : ℚ)) x = x 0 := fun x ↦ by
    simp [evalRatLinear_def]
  have hevaln : ∀ x : Fin 1 → ℝ, evalRatLinear (fun _ ↦ (-1 : ℚ)) x = -x 0 := fun x ↦ by
    simp [evalRatLinear_def]
  have hIio : ∀ b : ℚ, IsRatPolyhedron {x : Fin 1 → ℝ | x 0 < (b : ℝ)} := fun b ↦ by
    convert isRatPolyhedron_ratStrictHalfSpace (fun _ : Fin 1 ↦ (1 : ℚ)) b using 1
    ext x; simp [heval1]
  have hIic : ∀ b : ℚ, IsRatPolyhedron {x : Fin 1 → ℝ | x 0 ≤ (b : ℝ)} := fun b ↦ by
    convert isRatPolyhedron_ratWeakHalfSpace (fun _ : Fin 1 ↦ (1 : ℚ)) b using 1
    ext x; simp [heval1]
  have hIoi : ∀ a : ℚ, IsRatPolyhedron {x : Fin 1 → ℝ | (a : ℝ) < x 0} := fun a ↦ by
    convert isRatPolyhedron_ratStrictHalfSpace (fun _ : Fin 1 ↦ (-1 : ℚ)) (-a) using 1
    ext x; simp [hevaln, neg_lt_neg_iff]
  have hIci : ∀ a : ℚ, IsRatPolyhedron {x : Fin 1 → ℝ | (a : ℝ) ≤ x 0} := fun a ↦ by
    convert isRatPolyhedron_ratWeakHalfSpace (fun _ : Fin 1 ↦ (-1 : ℚ)) (-a) using 1
    ext x; simp [hevaln, neg_le_neg_iff]
  rcases hI with rfl | ⟨b, rfl | rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨a, b, rfl | rfl | rfl | rfl⟩
  · simp
  · exact hIio b
  · exact hIic b
  · exact hIoi a
  · exact hIci a
  · exact (hIoi a).inter (hIio b)
  · exact (hIci a).inter (hIio b)
  · exact (hIoi a).inter (hIic b)
  · exact (hIci a).inter (hIic b)

/-- Corollary 2.2(1) (`\label{cor:basicSsFacts}`): a subset $X \subseteq \mathbb{R}^1$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable if and only if $\{t \in \mathbb{R} \mid (t) \in X\}$
is a finite union of intervals whose endpoints are rational numbers (or $\pm\infty$). -/
theorem isSmallDefinable_fin1_iff_isFiniteUnionRatIntervals {X : Set (Fin 1 → ℝ)} :
    IsSmallDefinable X ↔ IsFiniteUnionRatIntervals {t : ℝ | (fun _ ↦ t) ∈ X} := by
  rw [isSmallDefinable_iff_isFiniteUnionRatPolyhedra, isFiniteUnionRatPolyhedra_iff]
  constructor
  · rintro ⟨k, P, hP, rfl⟩
    refine ⟨k, fun j ↦ {t : ℝ | (fun _ ↦ t) ∈ P j},
      fun j ↦ isRatInterval_of_polyhedron_fin1 (hP j), ?_⟩
    ext t; simp
  · rintro ⟨k, I, hI, hEq⟩
    refine ⟨k, fun j ↦ {x : Fin 1 → ℝ | x 0 ∈ I j},
      fun j ↦ isRatPolyhedron_of_isRatInterval (hI j), ?_⟩
    ext x
    have hx : x = fun _ : Fin 1 ↦ x 0 := by ext i; rw [Subsingleton.elim i 0]
    conv_lhs => rw [hx]
    have hmem : (fun _ : Fin 1 ↦ x 0) ∈ X ↔ x 0 ∈ ⋃ j, I j := by
      rw [← hEq]; rfl
    rw [hmem]
    simp

private lemma isRatInterval_subsingleton_or_exists_Ioo {I : Set ℝ} (hI : IsRatInterval I) :
    I.Subsingleton ∨ ∃ p q : ℝ, p < q ∧ Set.Ioo p q ⊆ I := by
  rcases hI with rfl | ⟨b, rfl | rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨a, b, rfl | rfl | rfl | rfl⟩
  · right; exact ⟨0, 1, zero_lt_one, Set.subset_univ _⟩
  · right; exact ⟨(b : ℝ) - 1, b, by linarith, fun t ht ↦ ht.2⟩
  · right; exact ⟨(b : ℝ) - 1, b, by linarith, fun t ht ↦ le_of_lt ht.2⟩
  · right; exact ⟨a, (a : ℝ) + 1, by linarith, fun t ht ↦ ht.1⟩
  · right; exact ⟨a, (a : ℝ) + 1, by linarith, fun t ht ↦ le_of_lt ht.1⟩
  · rcases lt_or_ge (a : ℝ) (b : ℝ) with hlt | hge
    · right; exact ⟨a, b, hlt, Subset.rfl⟩
    · left; intro u hu; linarith [hu.1, hu.2]
  · rcases lt_or_ge (a : ℝ) (b : ℝ) with hlt | hge
    · right; exact ⟨a, b, hlt, Set.Ioo_subset_Ico_self⟩
    · left; intro u hu; linarith [hu.1, hu.2]
  · rcases lt_or_ge (a : ℝ) (b : ℝ) with hlt | hge
    · right; exact ⟨a, b, hlt, Set.Ioo_subset_Ioc_self⟩
    · left; intro u hu; linarith [hu.1, hu.2]
  · rcases lt_or_ge (a : ℝ) (b : ℝ) with hlt | hge
    · right; exact ⟨a, b, hlt, Set.Ioo_subset_Icc_self⟩
    · left; intro u hu v hv; linarith [hu.1, hu.2, hv.1, hv.2]

/-- Corollary 2.2(1) (`\label{cor:basicSsFacts}`): $\mathbb{Z}$ (`intRealSet`) is not definable in
$\langle \mathbb{R}, +, <, 1 \rangle$. -/
theorem not_isSmallDefinable_intRealSet : ¬ IsSmallDefinable intRealSet := by
  rw [isSmallDefinable_fin1_iff_isFiniteUnionRatIntervals]
  rintro ⟨k, I, hI, hEq⟩
  have hsub : ∀ j : Fin k, (I j).Subsingleton := by
    intro j
    rcases isRatInterval_subsingleton_or_exists_Ioo (hI j) with hss | ⟨p, q, hpq, hIoo⟩
    · exact hss
    · exfalso
      let δ : ℝ := min ((q - p) / 3) (1 / 3)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_le1 : δ ≤ (q - p) / 3 := min_le_left _ _
      have hδ_le2 : δ ≤ 1 / 3 := min_le_right _ _
      have hm1 : p + δ ∈ {t : ℝ | (fun _ ↦ t) ∈ intRealSet} := by
        rw [hEq]; exact Set.mem_iUnion.mpr ⟨j, hIoo ⟨by linarith, by linarith⟩⟩
      have hm2 : p + 2 * δ ∈ {t : ℝ | (fun _ ↦ t) ∈ intRealSet} := by
        rw [hEq]; exact Set.mem_iUnion.mpr ⟨j, hIoo ⟨by linarith, by linarith⟩⟩
      rcases mem_intRealSet_iff.mp hm1 with ⟨z₁, hz₁⟩
      rcases mem_intRealSet_iff.mp hm2 with ⟨z₂, hz₂⟩
      have hdiff : ((z₂ - z₁ : ℤ) : ℝ) = δ := by push_cast; linarith
      have hpos_z : (0 : ℤ) < z₂ - z₁ := by
        exact_mod_cast (hdiff.symm ▸ hδ_pos : (0 : ℝ) < ((z₂ - z₁ : ℤ) : ℝ))
      have hle_z : 3 * (z₂ - z₁) ≤ 1 := by
        have hr : (3 : ℝ) * ((z₂ - z₁ : ℤ) : ℝ) ≤ (1 : ℝ) := by linarith
        exact_mod_cast hr
      omega
  have hmem_nat : ∀ m : Fin (k + 1), ∃ j : Fin k, (m.1 : ℝ) ∈ I j := by
    intro m
    have hm : (m.1 : ℝ) ∈ {t : ℝ | (fun _ ↦ t) ∈ intRealSet} :=
      mem_intRealSet_iff.mpr ⟨m.1, by simp⟩
    rw [hEq] at hm
    exact Set.mem_iUnion.mp hm
  choose idx hidx using hmem_nat
  by_cases hinj : Function.Injective idx
  · have hcard := Fintype.card_le_of_injective idx hinj
    simp at hcard
  · unfold Function.Injective at hinj
    push Not at hinj
    rcases hinj with ⟨m₁, m₂, hsame, hne⟩
    have heq_real : (m₁.1 : ℝ) = (m₂.1 : ℝ) := hsub (idx m₁) (hidx m₁) (hsame ▸ hidx m₂)
    exact hne (Fin.ext (by exact_mod_cast heq_real))

private lemma exists_rat_mem_of_isRatInterval {I : Set ℝ} (hI : IsRatInterval I)
    (hne : I.Nonempty) : ∃ q : ℚ, (q : ℝ) ∈ I := by
  rcases hI with rfl | ⟨b, rfl | rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨a, b, rfl | rfl | rfl | rfl⟩
  · exact ⟨0, trivial⟩
  · exact ⟨b - 1, Set.mem_Iio.mpr (by push_cast; linarith)⟩
  · exact ⟨b, Set.mem_Iic.mpr le_rfl⟩
  · exact ⟨a + 1, Set.mem_Ioi.mpr (by push_cast; linarith)⟩
  · exact ⟨a, Set.mem_Ici.mpr le_rfl⟩
  · rcases hne with ⟨t, ht₁, ht₂⟩
    have hab : (a : ℝ) < (b : ℝ) := lt_trans ht₁ ht₂
    exact ⟨(a + b) / 2, Set.mem_Ioo.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · rcases hne with ⟨t, ht₁, ht₂⟩
    exact ⟨a, Set.mem_Ico.mpr ⟨le_rfl, lt_of_le_of_lt ht₁ ht₂⟩⟩
  · rcases hne with ⟨t, ht₁, ht₂⟩
    exact ⟨b, Set.mem_Ioc.mpr ⟨lt_of_lt_of_le ht₁ ht₂, le_rfl⟩⟩
  · rcases hne with ⟨t, ht₁, ht₂⟩
    exact ⟨a, Set.mem_Icc.mpr ⟨le_rfl, le_trans ht₁ ht₂⟩⟩

/-- Corollary 2.2(2) (`\label{cor:basicSsFacts}`): every nonempty
$\langle \mathbb{R}, +, <, 1 \rangle$-definable relation $X \subseteq \mathbb{R}^n$ contains an
element of $\mathbb{Q}^n$. -/
theorem IsSmallDefinable.exists_rat_mem {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) (hne : X.Nonempty) :
    ∃ q : Fin n → ℚ, (fun i ↦ (q i : ℝ)) ∈ X := by
  induction n with
  | zero =>
    rcases hne with ⟨x, hx⟩
    refine ⟨Fin.elim0, ?_⟩
    rwa [Subsingleton.elim (fun i : Fin 0 ↦ ((Fin.elim0 : Fin 0 → ℚ) i : ℝ)) x]
  | succ n ih =>
    let X_proj : Set (Fin n → ℝ) := {x | ∃ t : ℝ, Fin.snoc x t ∈ X}
    have hproj_def : IsSmallDefinable X_proj := hX.projLast
    have hproj_ne : X_proj.Nonempty := by
      rcases hne with ⟨y, hy⟩
      exact ⟨Fin.init y, y (Fin.last n), by simpa using hy⟩
    rcases ih hproj_def hproj_ne with ⟨q₀, t₀, ht₀⟩
    let slice : Set (Fin 1 → ℝ) := {u | Fin.snoc (fun i ↦ (q₀ i : ℝ)) (u 0) ∈ X}
    have hslice_def : IsSmallDefinable slice := by
      let A : Fin (n + 1) → Fin 1 → ℚ :=
        Fin.snoc (fun _ _ ↦ 0) (fun _ ↦ 1)
      let c : Fin (n + 1) → ℚ := Fin.snoc q₀ 0
      convert hX.preimage_ratAffine A c using 1
      ext u
      simp only [slice, Set.mem_ofPred_eq]
      refine iff_of_eq (congr rfl (funext fun j ↦ ?_))
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [A, c, evalRatLinear_def]
      · simp [A, c, evalRatLinear_def]
    rcases isSmallDefinable_fin1_iff_isFiniteUnionRatIntervals.mp hslice_def with
      ⟨k, I, hI, hI_eq⟩
    have ht₀_mem : t₀ ∈ ⋃ j, I j := by
      rw [← hI_eq]; exact ht₀
    rcases Set.mem_iUnion.mp ht₀_mem with ⟨j, hj⟩
    rcases exists_rat_mem_of_isRatInterval (hI j) ⟨t₀, hj⟩ with ⟨q_last, hq_last⟩
    refine ⟨Fin.snoc q₀ q_last, ?_⟩
    have hmem_slice : Fin.snoc (fun i ↦ (q₀ i : ℝ)) (q_last : ℝ) ∈ X := by
      have hq_u : (q_last : ℝ) ∈ ⋃ j', I j' := Set.mem_iUnion.mpr ⟨j, hq_last⟩
      rwa [← hI_eq] at hq_u
    have hfun : (fun j : Fin (n + 1) ↦ ((Fin.snoc q₀ q_last : Fin (n + 1) → ℚ) j : ℝ)) =
        Fin.snoc (fun i ↦ (q₀ i : ℝ)) (q_last : ℝ) := by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
    rwa [hfun]

end Papers.arxiv_2002_04282
