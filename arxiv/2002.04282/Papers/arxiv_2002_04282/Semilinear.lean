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

public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
public import Papers.arxiv_2002_04282.Polyhedra

/-!
# Semilinear Characterization of $\langle \mathbb{Z}, +, < \rangle$-Definable Relations

Equivalence between parameter-free $\langle \mathbb{Z}, +, < \rangle$-definability
(`IsIntOrderDefinable`) on $\mathbb{Z}^n$ and Mathlib's `IsSemilinearSet`, together with the
existence of infinite arithmetic rays inside infinite semilinear subsets of $\mathbb{Z}^n$, for
Alexis Bès and Christian Choffrut, *"Theories of real addition with and without a predicate for
integers"* (`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `isIntOrderDefinable_iff_isSemilinearSet`: a relation $X \subseteq \mathbb{Z}^n$ is definable in
  $\langle \mathbb{Z}, +, < \rangle$ if and only if `IsSemilinearSet X`.
- `IsSemilinearSet.exists_ray_of_infinite`: every infinite semilinear subset $S \subseteq
  \mathbb{Z}^n$ contains an infinite ray $\{u + k \cdot v \mid k \in \mathbb{N}\}$ with $v \ne 0$.

## Source correspondence

- Section 2 (`\label{sec:prelim}`), Section 7 (`\label{pr:special-ultimately-periodic-sets}`), and
  Section 8 (`\label{le:}`): Presburger / Ginsburg–Spanier semilinear structure of
  $\langle \mathbb{Z}, +, < \rangle$-definable subsets of $\mathbb{Z}^n$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2002_04282

open FirstOrder FirstOrder.Language Set
open scoped Pointwise

/-! ### Semilinear Characterization of $\langle \mathbb{Z}, +, < \rangle$-Definable Sets -/

private lemma addMonoid_fg_fin_int (m : ℕ) : AddMonoid.FG (Fin m → ℤ) := by
  let f : (Fin m ⊕ Fin m → ℕ) →+ (Fin m → ℤ) :=
    { toFun := fun w i ↦ (w (.inl i) : ℤ) - (w (.inr i) : ℤ)
      map_zero' := by ext i; simp
      map_add' := fun u v ↦ by
        ext i; simp only [Pi.add_apply]; push_cast; ring }
  refine AddMonoid.fg_of_surjective f fun z ↦ ?_
  refine ⟨Sum.elim (fun i ↦ (z i).toNat) (fun i ↦ (-z i).toNat), ?_⟩
  ext i; dsimp [f]; omega

private lemma isSemilinearSet_intLinearLt {m : ℕ} (a : Fin m → ℤ) (b : ℤ) :
    IsSemilinearSet {x : Fin m → ℤ | ∑ i, a i * x i < b} := by
  let h : (Unit ⊕ (Fin m ⊕ Fin m) → ℕ) →+ (Fin m → ℤ) :=
    { toFun := fun w i ↦ (w (.inr (.inl i)) : ℤ) - (w (.inr (.inr i)) : ℤ)
      map_zero' := by ext i; simp
      map_add' := fun u v ↦ by
        ext i; simp only [Pi.add_apply]; push_cast; ring }
  let f : (Unit ⊕ (Fin m ⊕ Fin m) → ℕ) →+ ℕ :=
    { toFun := fun w ↦ w (.inl ()) +
        ∑ i : Fin m, ((a i).toNat * w (.inr (.inl i)) + (-a i).toNat * w (.inr (.inr i)))
      map_zero' := by simp
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply]
        have hs : ∑ i : Fin m, ((a i).toNat * (u (.inr (.inl i)) + v (.inr (.inl i))) +
            (-a i).toNat * (u (.inr (.inr i)) + v (.inr (.inr i)))) =
          (∑ i : Fin m, ((a i).toNat * u (.inr (.inl i)) + (-a i).toNat * u (.inr (.inr i)))) +
          (∑ i : Fin m, ((a i).toNat * v (.inr (.inl i)) + (-a i).toNat * v (.inr (.inr i)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hs]; ring }
  let g : (Unit ⊕ (Fin m ⊕ Fin m) → ℕ) →+ ℕ :=
    { toFun := fun w ↦
        ∑ i : Fin m, ((-a i).toNat * w (.inr (.inl i)) + (a i).toNat * w (.inr (.inr i)))
      map_zero' := by simp
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  have hsemiM :
      IsSemilinearSet
        {w : Unit ⊕ (Fin m ⊕ Fin m) → ℕ | (1 + (-b).toNat) + f w = b.toNat + g w} :=
    isSemilinearSet_setOfPred_eq (1 + (-b).toNat) b.toNat f g
  have hEq : {x : Fin m → ℤ | ∑ i, a i * x i < b} =
      h '' {w : Unit ⊕ (Fin m ⊕ Fin m) → ℕ | (1 + (-b).toNat) + f w = b.toNat + g w} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hx
      let w : Unit ⊕ (Fin m ⊕ Fin m) → ℕ :=
        Sum.elim (fun _ ↦ (b - 1 - ∑ i, a i * x i).toNat)
          (Sum.elim (fun i ↦ (x i).toNat) (fun i ↦ (-x i).toNat))
      refine ⟨w, ?_, ?_⟩
      · have hcast : (((1 + (-b).toNat) + f w : ℕ) : ℤ) = ((b.toNat + g w : ℕ) : ℤ) := by
          dsimp [f, g, w]
          push_cast
          have hs : ((b - 1 - ∑ i, a i * x i).toNat : ℤ) = b - 1 - ∑ i, a i * x i := by omega
          have hb' : ((-b).toNat : ℤ) - (b.toNat : ℤ) = -b := by omega
          have hsum : (∑ i : Fin m, (((a i).toNat : ℤ) * ((x i).toNat : ℤ) +
              ((-a i).toNat : ℤ) * ((-x i).toNat : ℤ))) -
            (∑ i : Fin m, (((-a i).toNat : ℤ) * ((x i).toNat : ℤ) +
              ((a i).toNat : ℤ) * ((-x i).toNat : ℤ))) = ∑ i : Fin m, a i * x i := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have ha : ((a i).toNat : ℤ) - ((-a i).toNat : ℤ) = a i := by omega
            have hxi : ((x i).toNat : ℤ) - ((-x i).toNat : ℤ) = x i := by omega
            calc
              (((a i).toNat : ℤ) * ((x i).toNat : ℤ) +
                  ((-a i).toNat : ℤ) * ((-x i).toNat : ℤ)) -
                (((-a i).toNat : ℤ) * ((x i).toNat : ℤ) +
                  ((a i).toNat : ℤ) * ((-x i).toNat : ℤ))
                = (((a i).toNat : ℤ) - ((-a i).toNat : ℤ)) *
                    (((x i).toNat : ℤ) - ((-x i).toNat : ℤ)) := by ring
              _ = a i * x i := by rw [ha, hxi]
          linarith
        exact_mod_cast hcast
      · ext i; dsimp [h, w]; omega
    · rintro ⟨w, hw, rfl⟩
      have hcast : (((1 + (-b).toNat) + f w : ℕ) : ℤ) = ((b.toNat + g w : ℕ) : ℤ) := by
        exact_mod_cast hw
      dsimp [f, g, h] at hcast ⊢
      push_cast at hcast
      have hb' : ((-b).toNat : ℤ) - (b.toNat : ℤ) = -b := by omega
      have hsum : (∑ i : Fin m, (((a i).toNat : ℤ) * (w (.inr (.inl i)) : ℤ) +
          ((-a i).toNat : ℤ) * (w (.inr (.inr i)) : ℤ))) -
        (∑ i : Fin m, (((-a i).toNat : ℤ) * (w (.inr (.inl i)) : ℤ) +
          ((a i).toNat : ℤ) * (w (.inr (.inr i)) : ℤ))) =
        ∑ i : Fin m, a i * ((w (.inr (.inl i)) : ℤ) - (w (.inr (.inr i)) : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have ha : ((a i).toNat : ℤ) - ((-a i).toNat : ℤ) = a i := by omega
        calc
          (((a i).toNat : ℤ) * (w (.inr (.inl i)) : ℤ) +
              ((-a i).toNat : ℤ) * (w (.inr (.inr i)) : ℤ)) -
            (((-a i).toNat : ℤ) * (w (.inr (.inl i)) : ℤ) +
              ((a i).toNat : ℤ) * (w (.inr (.inr i)) : ℤ))
            = (((a i).toNat : ℤ) - ((-a i).toNat : ℤ)) *
                ((w (.inr (.inl i)) : ℤ) - (w (.inr (.inr i)) : ℤ)) := by ring
          _ = a i * ((w (.inr (.inl i)) : ℤ) - (w (.inr (.inr i)) : ℤ)) := by rw [ha]
      have hw0 : (0 : ℤ) ≤ (w (.inl ()) : ℤ) := Nat.cast_nonneg _
      linarith
  rw [hEq]
  exact hsemiM.image h

private lemma smallLang_int_term_eq_linear {m : ℕ} (t : smallLang.Term (Fin m)) :
    ∃ (a : Fin m → ℤ) (b : ℤ), ∀ x : Fin m → ℤ,
      t.realize x = ∑ i, a i * x i + b := by
  induction t with
  | var i =>
    refine ⟨Pi.single i 1, 0, fun x ↦ ?_⟩
    classical
    rw [add_zero, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  | func f ts ih =>
    cases f with
    | one =>
      exact ⟨0, 1, fun x ↦ by simp [Term.realize]⟩
    | add =>
      rcases ih 0 with ⟨a₀, b₀, h₀⟩
      rcases ih 1 with ⟨a₁, b₁, h₁⟩
      refine ⟨a₀ + a₁, b₀ + b₁, fun x ↦ ?_⟩
      change (ts 0).realize x + (ts 1).realize x = _
      rw [h₀ x, h₁ x]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring

private lemma isSemilinearSet_int_boundedFormula {n k : ℕ}
    (φ : smallLang.BoundedFormula (Fin n) k) :
    IsSemilinearSet
      {x : Fin (n + k) → ℤ | φ.Realize (x ∘ Fin.castAdd k) (x ∘ Fin.natAdd n)} := by
  induction φ with
  | falsum =>
    exact IsSemilinearSet.empty
  | @equal m t₁ t₂ =>
    have : AddMonoid.FG (Fin (n + m) → ℤ) := addMonoid_fg_fin_int (n + m)
    let e := finSumFinEquiv (m := n) (n := m)
    rcases smallLang_int_term_eq_linear (t₁.relabel e) with ⟨a₁, b₁, h₁⟩
    rcases smallLang_int_term_eq_linear (t₂.relabel e) with ⟨a₂, b₂, h₂⟩
    have hterm : ∀ (t : smallLang.Term (Fin n ⊕ Fin m)) (x : Fin (n + m) → ℤ),
        t.realize (Sum.elim (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)) =
          (t.relabel e).realize x := by
      intro t x
      rw [Term.realize_relabel]
      refine congr (congr rfl (funext fun u ↦ ?_)) rfl
      rcases u with i | j <;> simp [e]
    have hset : {x : Fin (n + m) → ℤ |
        (BoundedFormula.equal t₁ t₂).Realize (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)} =
        {x : Fin (n + m) → ℤ | ∑ i, (a₁ - a₂) i * x i < b₂ - b₁}ᶜ ∩
          {x : Fin (n + m) → ℤ | ∑ i, (a₂ - a₁) i * x i < b₁ - b₂}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, BoundedFormula.Realize, hterm, h₁, h₂, Set.mem_inter_iff,
        Set.mem_compl_iff, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      omega
    rw [hset]
    exact (isSemilinearSet_intLinearLt _ _).compl.inter (isSemilinearSet_intLinearLt _ _).compl
  | @rel m l R ts =>
    cases R with
    | lt =>
      let e := finSumFinEquiv (m := n) (n := m)
      rcases smallLang_int_term_eq_linear ((ts 0).relabel e) with ⟨a₁, b₁, h₁⟩
      rcases smallLang_int_term_eq_linear ((ts 1).relabel e) with ⟨a₂, b₂, h₂⟩
      have hterm : ∀ (t : smallLang.Term (Fin n ⊕ Fin m)) (x : Fin (n + m) → ℤ),
          t.realize (Sum.elim (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)) =
            (t.relabel e).realize x := by
        intro t x
        rw [Term.realize_relabel]
        refine congr (congr rfl (funext fun u ↦ ?_)) rfl
        rcases u with i | j <;> simp [e]
      have hset : {x : Fin (n + m) → ℤ |
          (BoundedFormula.rel OrderLtRel.lt ts).Realize
            (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)} =
          {x : Fin (n + m) → ℤ | ∑ i, (a₁ - a₂) i * x i < b₂ - b₁} := by
        ext x
        simp only [Set.mem_ofPred_eq, BoundedFormula.Realize, smallLang_relMap_lt, hterm, h₁, h₂,
          Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        omega
      rw [hset]
      exact isSemilinearSet_intLinearLt _ _
  | @imp m f₁ f₂ ih₁ ih₂ =>
    have : AddMonoid.FG (Fin (n + m) → ℤ) := addMonoid_fg_fin_int (n + m)
    have hset : {x : Fin (n + m) → ℤ |
        (f₁.imp f₂).Realize (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)} =
        {x : Fin (n + m) → ℤ | f₁.Realize (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)}ᶜ ∪
          {x : Fin (n + m) → ℤ | f₂.Realize (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)} := by
      ext x; simp [imp_iff_not_or]
    rw [hset]
    exact ih₁.compl.union ih₂
  | @all m f ih =>
    have : AddMonoid.FG (Fin (n + (m + 1)) → ℤ) := addMonoid_fg_fin_int (n + (m + 1))
    have : AddMonoid.FG (Fin (n + m) → ℤ) := addMonoid_fg_fin_int (n + m)
    let initHom : (Fin (n + (m + 1)) → ℤ) →+ (Fin (n + m) → ℤ) :=
      { toFun := fun y i ↦ y i.castSucc
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hsnoc_realize : ∀ (x : Fin (n + m) → ℤ) (t : ℤ),
        f.Realize (x ∘ Fin.castAdd m) (Fin.snoc (x ∘ Fin.natAdd n) t) ↔
          f.Realize (Fin.snoc x t ∘ Fin.castAdd (m + 1)) (Fin.snoc x t ∘ Fin.natAdd n) := by
      intro x t
      refine iff_of_eq (congr (congr rfl ?_) ?_)
      · ext i
        change x (Fin.castAdd m i) =
          @Fin.snoc (n + m) (fun _ ↦ ℤ) x t (Fin.castAdd m i).castSucc
        rw [Fin.snoc_castSucc]
      · ext j
        refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · change @Fin.snoc m (fun _ ↦ ℤ) (x ∘ Fin.natAdd n) t (Fin.last m) =
            @Fin.snoc (n + m) (fun _ ↦ ℤ) x t (Fin.natAdd n (Fin.last m))
          rw [Fin.snoc_last]
          have hlast : (Fin.natAdd n (Fin.last m) : Fin (n + m + 1)) = Fin.last (n + m) := by
            ext; simp [Fin.natAdd]
          rw [hlast, Fin.snoc_last]
        · change @Fin.snoc m (fun _ ↦ ℤ) (x ∘ Fin.natAdd n) t j₀.castSucc =
            @Fin.snoc (n + m) (fun _ ↦ ℤ) x t (Fin.natAdd n j₀.castSucc)
          rw [Fin.snoc_castSucc]
          have hcast : (Fin.natAdd n j₀.castSucc : Fin (n + m + 1)) =
              (Fin.natAdd n j₀).castSucc := by
            ext; simp [Fin.natAdd]
          rw [hcast, Fin.snoc_castSucc]; rfl
    have hset : {x : Fin (n + m) → ℤ |
        f.all.Realize (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n)} =
        (initHom ''
          {y : Fin (n + (m + 1)) → ℤ |
            f.Realize (y ∘ Fin.castAdd (m + 1)) (y ∘ Fin.natAdd n)}ᶜ)ᶜ := by
      ext x
      constructor
      · intro hx hmem
        rcases hmem with ⟨y, hy_not, hy_eq⟩
        apply hy_not
        have hy_snoc : y = Fin.snoc x (y (Fin.last (n + m))) := by
          ext j
          refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp
          · rw [Fin.snoc_castSucc]
            exact congr_fun hy_eq j₀
        rw [Set.mem_ofPred_eq, hy_snoc, ← hsnoc_realize]
        exact hx (y (Fin.last (n + m)))
      · intro hx t
        rw [hsnoc_realize]
        by_contra hnot
        apply hx
        exact ⟨Fin.snoc x t, hnot, by ext j; simp [initHom]⟩
    rw [hset]
    exact (ih.compl.image initHom).compl

private lemma isIntOrderDefinable_proj_fin {n k : ℕ}
    {S : Set (Fin (n + k) → ℤ)} (hS : IsIntOrderDefinable S) :
    IsIntOrderDefinable {x : Fin n → ℤ | ∃ u : Fin k → ℤ, Fin.append x u ∈ S} := by
  rw [isIntOrderDefinable_iff] at hS ⊢
  rcases hS with ⟨φ, rfl⟩
  let e : Fin (n + k) ≃ Fin n ⊕ Fin k := finSumFinEquiv.symm
  refine ⟨(φ.relabel e).iExs (Fin k), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Formula.realize_iExs, Formula.realize_relabel]
  refine exists_congr fun u ↦ iff_of_eq (congr rfl ?_)
  ext j
  rcases h : e j with i₀ | j₀
  · have hj : Fin.castAdd k i₀ = j := (Equiv.eq_symm_apply finSumFinEquiv).mp h.symm
    subst hj; simp [e, Fin.append_left]
  · have hj : Fin.natAdd n j₀ = j := (Equiv.eq_symm_apply finSumFinEquiv).mp h.symm
    subst hj; simp [e, Fin.append_right]

/-- Ginsburg–Spanier characterization on $\mathbb{Z}^n$: a relation $X \subseteq \mathbb{Z}^n$ is
$\langle \mathbb{Z}, +, < \rangle$-definable (`IsIntOrderDefinable`) if and only if it is
semilinear (`IsSemilinearSet`). -/
theorem isIntOrderDefinable_iff_isSemilinearSet {n : ℕ} {X : Set (Fin n → ℤ)} :
    IsIntOrderDefinable X ↔ IsSemilinearSet X := by
  constructor
  · rw [isIntOrderDefinable_iff]
    rintro ⟨φ, rfl⟩
    have h := isSemilinearSet_int_boundedFormula φ
    convert h using 1
    ext x
    simp only [Set.mem_ofPred_eq, Formula.Realize]
    refine iff_of_eq (congr (congr rfl ?_) (Subsingleton.elim _ _))
    ext i; rfl
  · intro hX
    rcases isSemilinearSet_iff.mp hX with ⟨S, hlin, rfl⟩
    rw [Set.sUnion_eq_biUnion]
    have hbi : ∀ (F : Finset (Set (Fin n → ℤ))),
        (∀ L ∈ F, IsIntOrderDefinable L) → IsIntOrderDefinable (⋃ L ∈ F, L) := by
      intro F hF
      classical
      induction F using Finset.induction with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact (hF a (Finset.mem_insert_self a s)).union
          (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))
    refine hbi S fun L hLS ↦ ?_
    rcases isLinearSet_iff_exists_fin_addMonoidHom.mp (hlin L hLS) with ⟨a, k, f, rfl⟩
    classical
    let g (j : Fin k) : Fin n → ℤ := f (Pi.single j 1)
    have hf_apply : ∀ u : Fin k → ℕ, f u = ∑ j : Fin k, (u j : ℤ) • g j := by
      intro u
      have hu : u = ∑ j : Fin k, u j • Pi.single j 1 := by
        ext j'
        rw [Finset.sum_apply, Finset.sum_eq_single j']
        · simp
        · intro j _ hjj'; simp [Pi.single_eq_of_ne hjj'.symm]
        · intro hj'; exact (hj' (Finset.mem_univ j')).elim
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_nsmul]; ext i; simp [g]
    let negUnit (j : Fin k) : Fin (n + k) → ℤ := -Pi.single (Fin.natAdd n j) (1 : ℤ)
    let rowVec (i : Fin n) : Fin (n + k) → ℤ :=
      Fin.append (Pi.single i (1 : ℤ)) (fun j ↦ -g j i)
    let T : Set (Fin (n + k) → ℤ) :=
      (⋂ j : Fin k, {w | ∑ l : Fin (n + k), negUnit j l * w l < 1}) ∩
      (⋂ i : Fin n, {w | ∑ l : Fin (n + k), rowVec i l * w l = a i})
    have hT : IsIntOrderDefinable T := by
      have h1 : IsIntOrderDefinable
          (⋂ j : Fin k, {w : Fin (n + k) → ℤ | ∑ l, negUnit j l * w l < 1}) :=
        isIntOrderDefinable_iInter_of_finite fun j ↦ isIntOrderDefinable_intLinearLt (negUnit j) 1
      have h2 : IsIntOrderDefinable
          (⋂ i : Fin n, {w : Fin (n + k) → ℤ | ∑ l, rowVec i l * w l = a i}) :=
        isIntOrderDefinable_iInter_of_finite fun i ↦
          isIntOrderDefinable_intLinearEq (rowVec i) (a i)
      exact h1.inter h2
    have hEq : a +ᵥ Set.range f = {x : Fin n → ℤ | ∃ u : Fin k → ℤ, Fin.append x u ∈ T} := by
      ext x
      simp only [Set.mem_vadd_set, Set.mem_range, vadd_eq_add, Set.mem_ofPred_eq, T,
        Set.mem_inter_iff, Set.mem_iInter]
      have hnonneg : ∀ (u : Fin k → ℤ) (j : Fin k),
          (∑ l : Fin (n + k), negUnit j l * (Fin.append x u) l < 1) ↔ 0 ≤ u j := by
        intro u j
        rw [Finset.sum_eq_single (Fin.natAdd n j)]
        · simp only [negUnit, Pi.neg_apply, Pi.single_eq_same, Fin.append_right, neg_mul, one_mul]
          omega
        · intro l _ hlj; simp [negUnit, Pi.single_eq_of_ne hlj]
        · intro hj; exact (hj (Finset.mem_univ _)).elim
      have heq_coord : ∀ (u : Fin k → ℤ) (i : Fin n),
          (∑ l : Fin (n + k), rowVec i l * (Fin.append x u) l = a i) ↔
            x i = a i + ∑ j : Fin k, u j * g j i := by
        intro u i
        dsimp [rowVec]
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib]
        have hlhs : ∑ i' : Fin n, (Pi.single i (1 : ℤ) : Fin n → ℤ) i' * x i' = x i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro i' _ hii'; simp [Pi.single_eq_of_ne hii']
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hlhs]
        have hrhs : ∑ j : Fin k, g j i * u j = ∑ j : Fin k, u j * g j i :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hrhs]
        omega
      constructor
      · rintro ⟨_, ⟨u_nat, rfl⟩, rfl⟩
        refine ⟨fun j ↦ (u_nat j : ℤ), fun j ↦ (hnonneg _ j).mpr (Nat.cast_nonneg _),
          fun i ↦ (heq_coord _ i).mpr ?_⟩
        rw [Pi.add_apply, hf_apply u_nat, Finset.sum_apply]; rfl
      · rintro ⟨u, hu_pos, hu_eq⟩
        let u_nat : Fin k → ℕ := fun j ↦ (u j).toNat
        have hu_cast : ∀ j, (u_nat j : ℤ) = u j := fun j ↦
          Int.toNat_of_nonneg ((hnonneg u j).mp (hu_pos j))
        refine ⟨f u_nat, ⟨u_nat, rfl⟩, ?_⟩
        ext i
        rw [Pi.add_apply, hf_apply u_nat, Finset.sum_apply]
        simpa [hu_cast] using ((heq_coord u i).mp (hu_eq i)).symm
    rw [hEq]
    exact isIntOrderDefinable_proj_fin hT

/-- Every infinite semilinear subset $S \subseteq \mathbb{Z}^n$ contains an infinite ray
$\{u + k \cdot v \mid k \in \mathbb{N}\}$ with $v \ne 0$ (used in Section 8, `\label{le:}`). -/
theorem IsSemilinearSet.exists_ray_of_infinite {n : ℕ} {S : Set (Fin n → ℤ)}
    (hS : IsSemilinearSet S) (hinf : S.Infinite) :
    ∃ u v : Fin n → ℤ, v ≠ 0 ∧ ∀ k : ℕ, u + k • v ∈ S := by
  rcases isSemilinearSet_iff.mp hS with ⟨F, hF, rfl⟩
  have hex : ∃ L ∈ F, L.Infinite := by
    by_contra hno
    push Not at hno
    exact hinf (F.finite_toSet.sUnion fun L hL ↦ hno L hL)
  rcases hex with ⟨L, hLF, hL_inf⟩
  rcases isLinearSet_iff.mp (hF L hLF) with ⟨u, t, rfl⟩
  have hv_ex : ∃ v ∈ t, v ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hsub :
        (u +ᵥ (AddSubmonoid.closure (t : Set (Fin n → ℤ)) : Set (Fin n → ℤ)) :
          Set (Fin n → ℤ)) ⊆ {u} := by
      rintro _ ⟨w, hw, rfl⟩
      have hw0 : w = 0 := by
        refine AddSubmonoid.closure_induction (fun z hz ↦ hzero z hz) rfl
          (fun _ _ _ _ hx hy ↦ by rw [hx, hy, add_zero]) hw
      simp [hw0]
    exact hL_inf ((Set.finite_singleton u).subset hsub)
  rcases hv_ex with ⟨v, hvt, hv0⟩
  refine ⟨u, v, hv0, fun k ↦ Set.mem_sUnion.mpr ⟨_, hLF, ?_⟩⟩
  exact ⟨k • v, nsmul_mem (AddSubmonoid.subset_closure hvt) k, by simp [vadd_eq_add]⟩

end Papers.arxiv_2002_04282
