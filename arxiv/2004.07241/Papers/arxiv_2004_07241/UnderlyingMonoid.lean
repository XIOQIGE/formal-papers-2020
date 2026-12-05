module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Liu, "Finite Hyperfields of Order
   $n\leq 5$", arXiv:2004.07241 (v1), https://arxiv.org/abs/2004.07241v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Multiring
public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2004_07241.Basic

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The Underlying Monoid of a Finite Hyperfield (Section 1.3)

Formalization of Section 1.3 (*The Underlying Monoid of a Finite Hyperfield*) of Ziqi Liu's
*Finite Hyperfields of Order $n\leq 5$* (`arXiv:2004.07241v1`), together with the multiplicative
unit-group bridge and order `≤ 4` finite abelian group classifications used in Section 2:

1. **Finite hyperfields and basic examples (L180–188)**: non-existence of hyperfields of order `1`,
   `Fintype.card KrasnerTwo = 2`, embedding of finite fields as discrete finite hyperfields, and
   existence of Liu's weak hyperfields `WeakHyperfieldWithInv (Multiplicative (ZMod (n - 1))) 1`
   (`W(C_{n-1}, 1)`) of every finite order `n > 1`.
2. **Parity criterion (`Proposition \ref{lemma0}`, L190–201)**: when `1 ≠ -1` in a finite
   hyperfield `F`, both `Fintype.card F` and `(HyperAdd.hadd a (-a)).ncard` (for every `a : F`)
   are odd, via the fixed-point-free negation involution on nonzero elements.
3. **Fundamental Theorem of Finite Abelian Groups (`Theorem \ref{FTA}`, L204–208)**: additive and
   multiplicative existence and uniqueness up to factor permutation, proved from
   `PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm`.
4. **Abelian groups of order 27 (L209–217)**: exhaustive classification of order-27 abelian groups
   into `ZMod 27`, `ZMod 9 × ZMod 3`, and `ZMod 3 × ZMod 3 × ZMod 3`, and their pairwise
   non-isomorphism.
5. **Underlying multiplicative monoid and order `≤ 4` unit groups**: canonical monoid-with-zero
   equivalence `K ≃* WithZero Kˣ`, unit cardinality `Fintype.card Kˣ + 1 = Fintype.card K`, and
   classification of commutative groups of orders `1`, `2`, `3`, and `4`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2004_07241

/-! ### 1. Finite Hyperfields and Basic Examples (L180–188) -/

/-- Any finite Krasner hyperfield has cardinality at least `2`, since `0 ≠ 1`. -/
theorem two_le_card_of_krasnerHyperfield (F : Type*) [Fintype F] [KrasnerHyperfield F] :
    2 ≤ Fintype.card F :=
  Fintype.one_lt_card_iff_nontrivial.mpr inferInstance

/-- There is no finite Krasner hyperfield of order `1`. -/
theorem no_krasnerHyperfield_card_one (F : Type*) [Fintype F] [KrasnerHyperfield F] :
    Fintype.card F ≠ 1 :=
  Nat.ne_of_gt (two_le_card_of_krasnerHyperfield F)

/-- Canonical bijection between `KrasnerTwo` and `Bool`. -/
def krasnerTwoEquivBool : KrasnerTwo ≃ Bool where
  toFun x := match x with | .zero => false | .one => true
  invFun b := match b with | false => .zero | true => .one
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Definitional unfolding of `krasnerTwoEquivBool`. -/
theorem krasnerTwoEquivBool_def :
    krasnerTwoEquivBool =
      ⟨fun x ↦ match x with | .zero => false | .one => true,
       fun b ↦ match b with | false => .zero | true => .one,
       fun x ↦ by cases x <;> rfl,
       fun b ↦ by cases b <;> rfl⟩ := by rfl

/-- Forward evaluation of `krasnerTwoEquivBool`. -/
@[simp] theorem krasnerTwoEquivBool_apply (x : KrasnerTwo) :
    krasnerTwoEquivBool x = match x with | .zero => false | .one => true := by rfl

/-- Inverse evaluation of `krasnerTwoEquivBool`. -/
@[simp] theorem krasnerTwoEquivBool_symm_apply (b : Bool) :
    krasnerTwoEquivBool.symm b = match b with | false => .zero | true => .one := by rfl

/-- Canonical `Fintype` instance on `KrasnerTwo`. -/
scoped instance instFintypeKrasnerTwo : Fintype KrasnerTwo :=
  Fintype.ofEquiv Bool krasnerTwoEquivBool.symm

/-- The Krasner hyperfield `KrasnerTwo` is a finite hyperfield of order `2`. -/
theorem krasnerTwo_card : Fintype.card KrasnerTwo = 2 := by
  rw [Fintype.card_congr krasnerTwoEquivBool, Fintype.card_bool]

/-- Canonical `Fintype` instance on `DiscreteHyper α` when `α` is finite. -/
scoped instance instFintypeDiscreteHyper {α : Type*} [Fintype α] :
    Fintype (DiscreteHyper α) :=
  Fintype.ofEquiv α DiscreteHyper.equiv

/-- Cardinality of `DiscreteHyper α` agrees with the cardinality of `α`. -/
theorem discreteHyper_card (α : Type*) [Fintype α] :
    Fintype.card (DiscreteHyper α) = Fintype.card α :=
  Fintype.card_congr DiscreteHyper.equiv.symm

/-- Every finite field `F` yields a finite Krasner hyperfield `DiscreteHyper F` of the same
order. -/
theorem discreteHyper_finite_field (F : Type*) [Field F] [Fintype F] :
    ∃ (hF : Fintype (DiscreteHyper F)) (_ : KrasnerHyperfield (DiscreteHyper F)),
      @Fintype.card (DiscreteHyper F) hF = Fintype.card F :=
  ⟨inferInstance, inferInstance, discreteHyper_card F⟩

/-- For every integer `n > 1`, there exists a finite Krasner hyperfield `K` of cardinality `n`
isomorphic (`KrasnerEquiv`) to a weak hyperfield `WeakHyperfieldWithInv G e` (`e * e = 1`),
witnessed by Liu's `W(C_{n-1}, 1)` (`WeakHyperfieldWithInv (Multiplicative (ZMod (n - 1))) 1`). -/
theorem exists_weakHyperfield_card_eq (n : ℕ) (hn : 1 < n) :
    ∃ (K : Type) (_ : Fintype K) (_ : KrasnerHyperfield K)
      (G : Type) (_ : CommGroup G) (e : G),
      e * e = 1 ∧ Fintype.card K = n ∧ Nonempty (KrasnerEquiv K (WeakHyperfieldWithInv G e)) := by
  have hne : NeZero (n - 1) := ⟨by omega⟩
  let inst : KrasnerHyperfield (WeakHyperfieldWithInv (Multiplicative (ZMod (n - 1))) 1) :=
    { hadd_nonempty := WeakHyperfieldWithInv.hadd_nonempty
      hadd_assoc := WeakHyperfieldWithInv.hadd_assoc_of_mul_self (one_mul 1)
      zero_hadd := WeakHyperfieldWithInv.zero_hadd
      hadd_zero := WeakHyperfieldWithInv.hadd_zero
      mem_hadd_rev := WeakHyperfieldWithInv.mem_hadd_rev_of_mul_self (one_mul 1)
      hadd_comm := WeakHyperfieldWithInv.hadd_comm_of_mul_self (one_mul 1)
      mul_hadd := WeakHyperfieldWithInv.mul_hadd
      hadd_mul := WeakHyperfieldWithInv.hadd_mul }
  refine ⟨WeakHyperfieldWithInv (Multiplicative (ZMod (n - 1))) 1, inferInstance, inst,
    Multiplicative (ZMod (n - 1)), inferInstance, 1,
    one_mul 1, ?_, ⟨KrasnerEquiv.refl _⟩⟩
  rw [WeakHyperfieldWithInv.Fintype.card_eq_succ, Fintype.card_multiplicative, ZMod.card]
  omega

/-! ### 2. Parity Criterion (`Proposition \ref{lemma0}`, L190–201) -/

private lemma even_card_of_involutive_ne {α : Type*}
    (f : α → α) (s : Finset α)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [← hcard]; simp
    · have hfx : f x ∈ s := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let s' : Finset α := (s.erase x).erase (f x)
      have hcard_s' : s'.card + 2 = s.card := by
        have hfx_erase : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
        rw [Finset.card_erase_of_mem hfx_erase, Finset.card_erase_of_mem hx]
        have hs2 : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨x, hx, f x, hfx, hne_x.symm⟩
        omega
      have hs'_mem : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy2 : y ∈ s.erase x := (Finset.mem_erase.mp hy).2
        have hy3 : y ≠ x := (Finset.mem_erase.mp hy2).1
        have hy_s : y ∈ s := (Finset.mem_erase.mp hy2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy_s⟩⟩
        · intro hfy
          apply hy3
          rw [← hinv y hy_s, hfy, hinv x hx]
        · intro hfy
          apply hy1
          rw [← hinv y hy_s, hfy]
      have heven_s' : Even s'.card :=
        ih s'.card (by omega) s' hs'_mem
          (fun y hy ↦ hinv y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy)))
          (fun y hy ↦ hne y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy)))
          rfl
      rw [← hcard, ← hcard_s']
      exact heven_s'.add ⟨1, rfl⟩

private lemma polygroup_neg_ne_zero {F : Type*} [Polygroup F] {x : F} (hx : x ≠ 0) : -x ≠ 0 :=
  fun h ↦ hx (by rw [← neg_neg x, h, Polygroup.neg_zero])

private lemma neg_ne_self_of_ne_zero {F : Type*} [KrasnerHyperfield F]
    (h : (1 : F) ≠ -1) {x : F} (hx : x ≠ 0) : -x ≠ x := by
  intro hneg
  apply h
  have hmul : x * 1 = x * (-1) := by
    calc
      x * 1 = x := mul_one x
      _ = -x := hneg.symm
      _ = x * (-1) := (KrasnerHyperring.mul_neg_one x).symm
  exact mul_left_cancel₀ hx hmul

private lemma neg_mem_hadd_neg {F : Type*} [AddCanonicalHypergroup F] {a x : F}
    (hx : x ∈ HyperAdd.hadd a (-a)) : -x ∈ HyperAdd.hadd a (-a) := by
  have himg : (-x) ∈ (- ·) '' HyperAdd.hadd a (-a) := ⟨x, hx, rfl⟩
  rw [AddCanonicalHypergroup.image_neg_hadd, neg_neg, AddCanonicalHypergroup.hadd_comm] at himg
  exact himg

/-- In a finite Krasner hyperfield with `1 ≠ -1`, the cardinality of `F` is odd. -/
theorem odd_card_of_one_ne_neg_one {F : Type*} [Fintype F] [KrasnerHyperfield F]
    (h : (1 : F) ≠ -1) : Odd (Fintype.card F) := by
  classical
  let s : Finset F := Finset.univ.erase 0
  have heven : Even s.card := by
    refine even_card_of_involutive_ne (- ·) s ?_ (fun x _ ↦ neg_neg x) ?_
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      exact Finset.mem_erase.mpr ⟨polygroup_neg_ne_zero hx0, Finset.mem_univ _⟩
    · intro x hx
      exact neg_ne_self_of_ne_zero h (Finset.mem_erase.mp hx).1
  have hcard : s.card + 1 = Fintype.card F := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    exact Nat.sub_add_cancel Fintype.card_pos
  rw [← hcard]
  exact heven.add_one

/-- `Finset.card` variant of `odd_ncard_hadd_neg_of_one_ne_neg_one`. -/
theorem odd_card_toFinset_hadd_neg_of_one_ne_neg_one {F : Type*}
    [KrasnerHyperfield F] (h : (1 : F) ≠ -1) (a : F) [Fintype (HyperAdd.hadd a (-a))] :
    Odd (HyperAdd.hadd a (-a)).toFinset.card := by
  classical
  let S : Finset F := (HyperAdd.hadd a (-a)).toFinset
  have h0 : (0 : F) ∈ S := Set.mem_toFinset.mpr (Polygroup.zero_mem_hadd_neg a)
  have heven : Even (S.erase 0).card := by
    refine even_card_of_involutive_ne (- ·) (S.erase 0) ?_ (fun x _ ↦ neg_neg x) ?_
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hx0, hxS⟩
      refine Finset.mem_erase.mpr ⟨polygroup_neg_ne_zero hx0, ?_⟩
      exact Set.mem_toFinset.mpr (neg_mem_hadd_neg (Set.mem_toFinset.mp hxS))
    · intro x hx
      exact neg_ne_self_of_ne_zero h (Finset.mem_erase.mp hx).1
  have hcard : (S.erase 0).card + 1 = S.card := by
    rw [Finset.card_erase_of_mem h0]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0⟩)
  exact hcard ▸ heven.add_one

/-- In a finite Krasner hyperfield with `1 ≠ -1`, the hypersum `a ⊞ (-a)` has odd cardinality
for every `a : F`. -/
theorem odd_ncard_hadd_neg_of_one_ne_neg_one {F : Type*} [Finite F] [KrasnerHyperfield F]
    (h : (1 : F) ≠ -1) (a : F) : Odd (HyperAdd.hadd a (-a)).ncard := by
  let _ := Fintype.ofFinite F
  classical
  rw [Set.ncard_eq_toFinset_card']
  exact odd_card_toFinset_hadd_neg_of_one_ne_neg_one h a

/-! ### 3. Fundamental Theorem of Finite Abelian Groups (`Theorem \ref{FTA}`, L204–208) -/

/-- **Fundamental Theorem of Finite Abelian Groups (Existence, additive)**: every finite additive
abelian group is isomorphic to a finite direct product of cyclic groups of prime power order. -/
theorem fta_finite_addCommGroup_exists (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (p e : ι → ℕ),
      (∀ i, (p i).Prime) ∧ (∀ i, 0 < e i) ∧
        Nonempty (G ≃+ ∀ i, ZMod (p i ^ e i)) := by
  obtain ⟨ι, p, e, hfin, hp, he, ⟨iso⟩⟩ :=
    AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv G
  exact ⟨ι, Fintype.ofFinite ι, p, e, hp, he, ⟨iso⟩⟩

/-- **Fundamental Theorem of Finite Abelian Groups (Uniqueness, additive)**: in any two prime-power
cyclic decompositions of an additive abelian group `G`, the index sets are in bijection preserving
both prime bases and exponents (and hence factor orders). -/
theorem fta_finite_addCommGroup_unique {G : Type*} [AddCommGroup G]
    {ι κ : Type*} [Finite ι] [Finite κ] {p : ι → ℕ} {q : κ → ℕ} {e : ι → ℕ} {f : κ → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime) (he : ∀ i, 0 < e i) (hf : ∀ j, 0 < f j)
    (iso₁ : G ≃+ ∀ i, ZMod (p i ^ e i)) (iso₂ : G ≃+ ∀ j, ZMod (q j ^ f j)) :
    ∃ σ : ι ≃ κ, ∀ i, p i = q (σ i) ∧ e i = f (σ i) ∧ p i ^ e i = q (σ i) ^ f (σ i) := by
  obtain ⟨σ, hσ⟩ :=
    AddCommGroup.exists_equiv_prime_pow_of_addEquiv hp hq he hf (iso₁.symm.trans iso₂)
  exact ⟨σ, fun i ↦ ⟨(hσ i).1, (hσ i).2, by rw [(hσ i).1, (hσ i).2]⟩⟩

private def mulEquivPiMultiplicativeEquiv (G : Type*) [CommGroup G] {ι : Type*} (n : ι → ℕ) :
    (G ≃* ∀ i, Multiplicative (ZMod (n i))) ≃ (Additive G ≃+ ∀ i, ZMod (n i)) where
  toFun e := (MulEquiv.toAdditive e).trans
    (MulEquiv.piMultiplicative fun i : ι ↦ ZMod (n i)).symm.toAdditiveLeft
  invFun e := (MulEquiv.toAdditive.symm e).trans
    (MulEquiv.piMultiplicative fun i : ι ↦ ZMod (n i))
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext _ _; rfl

/-- **Fundamental Theorem of Finite Abelian Groups (Existence, multiplicative)**: every finite
commutative group is isomorphic to a finite direct product of multiplicative cyclic groups of
prime power order. -/
theorem fta_finite_commGroup_exists (G : Type*) [CommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (p e : ι → ℕ),
      (∀ i, (p i).Prime) ∧ (∀ i, 0 < e i) ∧
        Nonempty (G ≃* ∀ i, Multiplicative (ZMod (p i ^ e i))) := by
  obtain ⟨ι, hι, p, e, hp, he, ⟨iso⟩⟩ := fta_finite_addCommGroup_exists (Additive G)
  exact ⟨ι, hι, p, e, hp, he, ⟨(mulEquivPiMultiplicativeEquiv G _).symm iso⟩⟩

/-- **Fundamental Theorem of Finite Abelian Groups (Uniqueness, multiplicative)**: in any two
prime-power cyclic decompositions of a commutative group `G`, the index sets are in bijection
preserving both prime bases and exponents (and hence factor orders). -/
theorem fta_finite_commGroup_unique {G : Type*} [CommGroup G]
    {ι κ : Type*} [Finite ι] [Finite κ] {p : ι → ℕ} {q : κ → ℕ} {e : ι → ℕ} {f : κ → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime) (he : ∀ i, 0 < e i) (hf : ∀ j, 0 < f j)
    (iso₁ : G ≃* ∀ i, Multiplicative (ZMod (p i ^ e i)))
    (iso₂ : G ≃* ∀ j, Multiplicative (ZMod (q j ^ f j))) :
    ∃ σ : ι ≃ κ, ∀ i, p i = q (σ i) ∧ e i = f (σ i) ∧ p i ^ e i = q (σ i) ^ f (σ i) :=
  fta_finite_addCommGroup_unique hp hq he hf
    (mulEquivPiMultiplicativeEquiv G _ iso₁)
    (mulEquivPiMultiplicativeEquiv G _ iso₂)

/-! ### 4. Abelian Groups of Order 27 (L209–217) -/

private def piFinOneAddEquiv {α : Fin 1 → Type*} [∀ i, AddCommMonoid (α i)] :
    (∀ i, α i) ≃+ α 0 where
  toFun f := f 0
  invFun x i := (Fin.eq_zero i).symm ▸ x
  left_inv f := funext fun i ↦ by obtain rfl := Fin.eq_zero i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piFinTwoAddEquiv {α : Fin 2 → Type*} [∀ i, AddCommMonoid (α i)] :
    (∀ i, α i) ≃+ α 0 × α 1 where
  toFun f := (f 0, f 1)
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piFinThreeAddEquiv {α : Fin 3 → Type*} [∀ i, AddCommMonoid (α i)] :
    (∀ i, α i) ≃+ α 0 × α 1 × α 2 where
  toFun f := (f 0, f 1, f 2)
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Classification of finite additive abelian groups of order `27`: every such group is
isomorphic to `ZMod 27`, `ZMod 9 × ZMod 3`, or `ZMod 3 × ZMod 3 × ZMod 3`. -/
theorem addCommGroup_card_27_classification {G : Type*} [AddCommGroup G] [Fintype G]
    (hcard : Fintype.card G = 27) :
    Nonempty (G ≃+ ZMod 27) ∨ Nonempty (G ≃+ (ZMod 9 × ZMod 3)) ∨
      Nonempty (G ≃+ (ZMod 3 × ZMod 3 × ZMod 3)) := by
  obtain ⟨ι, hι, p, e, hp, he, ⟨iso⟩⟩ := fta_finite_addCommGroup_exists G
  have hne : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have hprod : ∏ i : ι, p i ^ e i = 27 := by
    have hnat : Nat.card G = 27 := by simpa [Nat.card_eq_fintype_card] using hcard
    rw [Nat.card_congr iso.toEquiv, Nat.card_pi] at hnat
    simpa [Nat.card_zmod] using hnat
  have hp3 : ∀ i : ι, p i = 3 := fun i ↦ by
    have hdvd27 : p i ∣ 27 := dvd_trans (dvd_pow_self _ (he i).ne')
      (hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hdvd3pow : p i ∣ 3 ^ 3 := by
      simpa only [show (3 ^ 3 : ℕ) = 27 by norm_num] using hdvd27
    have hdvd3 : p i ∣ 3 := (hp i).dvd_of_dvd_pow hdvd3pow
    exact (Nat.prime_dvd_prime_iff_eq (hp i) Nat.prime_three).mp hdvd3
  have hsum : ∑ i : ι, e i = 3 := by
    have hpow : 3 ^ (∑ i : ι, e i) = 3 ^ 3 := by
      rw [← Finset.prod_pow_eq_pow_sum]
      calc
        ∏ i : ι, 3 ^ e i = ∏ i : ι, p i ^ e i :=
          Finset.prod_congr rfl fun i _ ↦ by rw [hp3 i]
        _ = 27 := hprod
        _ = 3 ^ 3 := by norm_num
    exact Nat.pow_right_injective (by decide) hpow
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra h0
    have h0' : Fintype.card ι = 0 := by omega
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0'
    simp at hsum
  have hcard_le : Fintype.card ι ≤ 3 := by
    calc
      Fintype.card ι = ∑ _ : ι, 1 := by simp
      _ ≤ ∑ i : ι, e i := Finset.sum_le_sum fun i _ ↦ he i
      _ = 3 := hsum
  have hcases : Fintype.card ι = 1 ∨ Fintype.card ι = 2 ∨ Fintype.card ι = 3 := by omega
  rcases hcases with hc1 | hc2 | hc3
  · left
    let σ : ι ≃ Fin 1 := Fintype.equivFinOfCardEq hc1
    have hiso1 : G ≃+ ZMod (p (σ.symm 0) ^ e (σ.symm 0)) :=
      iso.trans ((RingEquiv.piCongrLeft (fun i : ι ↦ ZMod (p i ^ e i)) σ.symm).toAddEquiv.symm.trans
        piFinOneAddEquiv)
    have hsum1 : e (σ.symm 0) = 3 := by
      have hs := (Equiv.sum_comp σ.symm e).trans hsum
      simpa [Fin.sum_univ_one] using hs
    have h27 : p (σ.symm 0) ^ e (σ.symm 0) = 27 := by
      rw [hp3 (σ.symm 0), hsum1]; norm_num
    exact ⟨hiso1.trans (ZMod.ringEquivCongr h27).toAddEquiv⟩
  · right; left
    let σ : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hc2
    have hiso2 : G ≃+
        (ZMod (p (σ.symm 0) ^ e (σ.symm 0)) × ZMod (p (σ.symm 1) ^ e (σ.symm 1))) :=
      iso.trans ((RingEquiv.piCongrLeft (fun i : ι ↦ ZMod (p i ^ e i)) σ.symm).toAddEquiv.symm.trans
        piFinTwoAddEquiv)
    have hsum2 : e (σ.symm 0) + e (σ.symm 1) = 3 := by
      have hs := (Equiv.sum_comp σ.symm e).trans hsum
      simpa [Fin.sum_univ_two] using hs
    have he0 : 0 < e (σ.symm 0) := he (σ.symm 0)
    have he1 : 0 < e (σ.symm 1) := he (σ.symm 1)
    have hpair : (e (σ.symm 0) = 2 ∧ e (σ.symm 1) = 1) ∨
        (e (σ.symm 0) = 1 ∧ e (σ.symm 1) = 2) := by omega
    rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have ha : p (σ.symm 0) ^ e (σ.symm 0) = 9 := by rw [hp3, h0]; norm_num
      have hb : p (σ.symm 1) ^ e (σ.symm 1) = 3 := by rw [hp3, h1]; norm_num
      exact ⟨hiso2.trans ((ZMod.ringEquivCongr ha).toAddEquiv.prodCongr
        (ZMod.ringEquivCongr hb).toAddEquiv)⟩
    · have ha : p (σ.symm 0) ^ e (σ.symm 0) = 3 := by rw [hp3, h0]; norm_num
      have hb : p (σ.symm 1) ^ e (σ.symm 1) = 9 := by rw [hp3, h1]; norm_num
      exact ⟨(hiso2.trans ((ZMod.ringEquivCongr ha).toAddEquiv.prodCongr
        (ZMod.ringEquivCongr hb).toAddEquiv)).trans AddEquiv.prodComm⟩
  · right; right
    let σ : ι ≃ Fin 3 := Fintype.equivFinOfCardEq hc3
    have hiso3 : G ≃+
        (ZMod (p (σ.symm 0) ^ e (σ.symm 0)) × ZMod (p (σ.symm 1) ^ e (σ.symm 1)) ×
          ZMod (p (σ.symm 2) ^ e (σ.symm 2))) :=
      iso.trans ((RingEquiv.piCongrLeft (fun i : ι ↦ ZMod (p i ^ e i)) σ.symm).toAddEquiv.symm.trans
        piFinThreeAddEquiv)
    have hsum3 : e (σ.symm 0) + e (σ.symm 1) + e (σ.symm 2) = 3 := by
      have hs := (Equiv.sum_comp σ.symm e).trans hsum
      simpa [Fin.sum_univ_three, add_assoc] using hs
    have he0 : 0 < e (σ.symm 0) := he (σ.symm 0)
    have he1 : 0 < e (σ.symm 1) := he (σ.symm 1)
    have he2 : 0 < e (σ.symm 2) := he (σ.symm 2)
    have h0 : e (σ.symm 0) = 1 := by omega
    have h1 : e (σ.symm 1) = 1 := by omega
    have h2 : e (σ.symm 2) = 1 := by omega
    have ha : p (σ.symm 0) ^ e (σ.symm 0) = 3 := by rw [hp3, h0]; norm_num
    have hb : p (σ.symm 1) ^ e (σ.symm 1) = 3 := by rw [hp3, h1]; norm_num
    have hc : p (σ.symm 2) ^ e (σ.symm 2) = 3 := by rw [hp3, h2]; norm_num
    exact ⟨hiso3.trans ((ZMod.ringEquivCongr ha).toAddEquiv.prodCongr
      ((ZMod.ringEquivCongr hb).toAddEquiv.prodCongr (ZMod.ringEquivCongr hc).toAddEquiv))⟩

private lemma ulmInvariant_zmod_27 : AddCommGroup.ulmInvariant (ZMod 27) 3 0 = 0 := by
  have heqv : ZMod 27 ≃+ ZMod (3 ^ 3) := (ZMod.ringEquivCongr (by norm_num)).toAddEquiv
  rw [AddCommGroup.ulmInvariant_congr heqv 3 0,
    AddCommGroup.ulmInvariant_zmod_prime_pow Nat.prime_three Nat.prime_three 3 0]
  simp

private lemma ulmInvariant_zmod_9_prod_zmod_3 :
    AddCommGroup.ulmInvariant (ZMod 9 × ZMod 3) 3 0 = 1 := by
  have heqv9 : ZMod 9 ≃+ ZMod (3 ^ 2) := (ZMod.ringEquivCongr (by norm_num)).toAddEquiv
  have heqv3 : ZMod 3 ≃+ ZMod (3 ^ 1) := (ZMod.ringEquivCongr (by norm_num)).toAddEquiv
  rw [AddCommGroup.ulmInvariant_prod Nat.prime_three 0,
    AddCommGroup.ulmInvariant_congr heqv9 3 0,
    AddCommGroup.ulmInvariant_congr heqv3 3 0,
    AddCommGroup.ulmInvariant_zmod_prime_pow Nat.prime_three Nat.prime_three 2 0,
    AddCommGroup.ulmInvariant_zmod_prime_pow Nat.prime_three Nat.prime_three 1 0]
  simp

private lemma ulmInvariant_zmod_3_cube :
    AddCommGroup.ulmInvariant (ZMod 3 × ZMod 3 × ZMod 3) 3 0 = 3 := by
  have heqv3 : ZMod 3 ≃+ ZMod (3 ^ 1) := (ZMod.ringEquivCongr (by norm_num)).toAddEquiv
  rw [AddCommGroup.ulmInvariant_prod Nat.prime_three 0,
    AddCommGroup.ulmInvariant_prod Nat.prime_three 0,
    AddCommGroup.ulmInvariant_congr heqv3 3 0,
    AddCommGroup.ulmInvariant_zmod_prime_pow Nat.prime_three Nat.prime_three 1 0]
  simp

/-- `ZMod 27` and `ZMod 9 × ZMod 3` are not additively isomorphic. -/
theorem isEmpty_addEquiv_zmod_27_zmod_9_prod_3 :
    IsEmpty (ZMod 27 ≃+ ZMod 9 × ZMod 3) := by
  refine ⟨fun e ↦ ?_⟩
  have h := AddCommGroup.ulmInvariant_congr e 3 0
  rw [ulmInvariant_zmod_27, ulmInvariant_zmod_9_prod_zmod_3] at h
  omega

/-- `ZMod 27` and `ZMod 3 × ZMod 3 × ZMod 3` are not additively isomorphic. -/
theorem isEmpty_addEquiv_zmod_27_zmod_3_cube :
    IsEmpty (ZMod 27 ≃+ ZMod 3 × ZMod 3 × ZMod 3) := by
  refine ⟨fun e ↦ ?_⟩
  have h := AddCommGroup.ulmInvariant_congr e 3 0
  rw [ulmInvariant_zmod_27, ulmInvariant_zmod_3_cube] at h
  omega

/-- `ZMod 9 × ZMod 3` and `ZMod 3 × ZMod 3 × ZMod 3` are not additively isomorphic. -/
theorem isEmpty_addEquiv_zmod_9_prod_3_zmod_3_cube :
    IsEmpty (ZMod 9 × ZMod 3 ≃+ ZMod 3 × ZMod 3 × ZMod 3) := by
  refine ⟨fun e ↦ ?_⟩
  have h := AddCommGroup.ulmInvariant_congr e 3 0
  rw [ulmInvariant_zmod_9_prod_zmod_3, ulmInvariant_zmod_3_cube] at h
  omega

/-! ### 5. Multiplicative Unit Group and Order `1..4` Group Classifications -/

/-- Canonical multiplicative isomorphism (hence monoid-with-zero isomorphism) identifying the
underlying monoid of a Krasner hyperfield `K` with `WithZero Kˣ`. -/
noncomputable def krasnerUnitsMulWithZeroEquiv (K : Type*) [KrasnerHyperfield K] :
    K ≃* WithZero Kˣ :=
  let _ : DecidablePred (fun a : K ↦ a = 0) := Classical.decPred _
  WithZero.withZeroUnitsEquiv.symm

/-- Definitional unfolding of `krasnerUnitsMulWithZeroEquiv`. -/
theorem krasnerUnitsMulWithZeroEquiv_def (K : Type*) [KrasnerHyperfield K] :
    krasnerUnitsMulWithZeroEquiv K =
      (@WithZero.withZeroUnitsEquiv K _ (Classical.decPred _)).symm := by rfl

/-- Evaluation of `(krasnerUnitsMulWithZeroEquiv K).symm` on an element of `WithZero Kˣ`. -/
@[simp] theorem krasnerUnitsMulWithZeroEquiv_symm_apply {K : Type*} [KrasnerHyperfield K]
    (x : WithZero Kˣ) :
    (krasnerUnitsMulWithZeroEquiv K).symm x = WithZero.recZeroCoe 0 Units.val x := by rfl

/-- Evaluation of `krasnerUnitsMulWithZeroEquiv` on a unit `u : Kˣ`. -/
@[simp] theorem krasnerUnitsMulWithZeroEquiv_coe {K : Type*} [KrasnerHyperfield K] (u : Kˣ) :
    krasnerUnitsMulWithZeroEquiv K (u : K) = (u : WithZero Kˣ) := by
  rw [krasnerUnitsMulWithZeroEquiv_def]
  exact @WithZero.withZeroUnitsEquiv_symm_apply_coe K _ (Classical.decPred _) u

/-- Evaluation of `krasnerUnitsMulWithZeroEquiv` on any nonzero element `x ≠ 0`. -/
theorem krasnerUnitsMulWithZeroEquiv_apply_ne_zero {K : Type*} [KrasnerHyperfield K]
    {x : K} (hx : x ≠ 0) :
    krasnerUnitsMulWithZeroEquiv K x = ((Units.mk0 x hx : Kˣ) : WithZero Kˣ) := by
  simpa using krasnerUnitsMulWithZeroEquiv_coe (Units.mk0 x hx)

/-- Evaluation of `krasnerUnitsMulWithZeroEquiv` on `x : K` under any decidability instance
for `x = 0`. -/
theorem krasnerUnitsMulWithZeroEquiv_apply {K : Type*} [KrasnerHyperfield K] (x : K)
    [Decidable (x = 0)] :
    krasnerUnitsMulWithZeroEquiv K x =
      if h : x = 0 then (0 : WithZero Kˣ) else ((Units.mk0 x h : Kˣ) : WithZero Kˣ) := by
  by_cases hx : x = 0
  · subst hx; simp
  · split_ifs
    exact krasnerUnitsMulWithZeroEquiv_apply_ne_zero hx

/-- In a finite Krasner hyperfield `K`, `Nat.card Kˣ + 1 = Nat.card K`. -/
theorem natCard_units_add_one (K : Type*) [Finite K] [KrasnerHyperfield K] :
    Nat.card Kˣ + 1 = Nat.card K := by
  rw [← @Nat.card_eq_card_units_add_one K _ _]

/-- In a finite Krasner hyperfield `K`, `Fintype.card Kˣ + 1 = Fintype.card K`. -/
theorem card_units_add_one (K : Type*) [Fintype K] [KrasnerHyperfield K] [Fintype Kˣ] :
    Fintype.card Kˣ + 1 = Fintype.card K := by
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, natCard_units_add_one]

/-- Every commutative group of order `1` is isomorphic to `Multiplicative (ZMod 1)`. -/
theorem commGroup_card_one_equiv {G : Type*} [CommGroup G] [Fintype G]
    (hcard : Fintype.card G = 1) :
    Nonempty (G ≃* Multiplicative (ZMod 1)) := by
  have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  exact ⟨{
    toFun := fun _ ↦ 1
    invFun := fun _ ↦ 1
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ Subsingleton.elim _ _
    map_mul' := fun _ _ ↦ (mul_one 1).symm }⟩

/-- Every commutative group of order `2` is isomorphic to `Multiplicative (ZMod 2)`. -/
theorem commGroup_card_two_equiv {G : Type*} [CommGroup G] [Fintype G]
    (hcard : Fintype.card G = 2) :
    Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnat : Nat.card G = 2 := by simpa [Nat.card_eq_fintype_card] using hcard
  have hcyc : IsCyclic G := isCyclic_of_prime_card hnat
  exact ⟨(zmodCyclicMulEquiv hcyc).symm.trans
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hnat).toAddEquiv)⟩

/-- Every commutative group of order `3` is isomorphic to `Multiplicative (ZMod 3)`. -/
theorem commGroup_card_three_equiv {G : Type*} [CommGroup G] [Fintype G]
    (hcard : Fintype.card G = 3) :
    Nonempty (G ≃* Multiplicative (ZMod 3)) := by
  have hp : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnat : Nat.card G = 3 := by simpa [Nat.card_eq_fintype_card] using hcard
  have hcyc : IsCyclic G := isCyclic_of_prime_card hnat
  exact ⟨(zmodCyclicMulEquiv hcyc).symm.trans
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hnat).toAddEquiv)⟩

/-- Every commutative group of order `4` is isomorphic to either `Multiplicative (ZMod 4)` or
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
theorem commGroup_card_four_equiv {G : Type*} [CommGroup G] [Fintype G]
    (hcard : Fintype.card G = 4) :
    Nonempty (G ≃* Multiplicative (ZMod 4)) ∨
      Nonempty (G ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) := by
  obtain ⟨ι, hι, p, e, hp, he, ⟨iso⟩⟩ := fta_finite_commGroup_exists G
  have hne : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have hprod : ∏ i : ι, p i ^ e i = 4 := by
    have hnat : Nat.card G = 4 := by simpa [Nat.card_eq_fintype_card] using hcard
    rw [Nat.card_congr iso.toEquiv, Nat.card_pi] at hnat
    simpa [Nat.card_zmod] using hnat
  have hp2 : ∀ i : ι, p i = 2 := fun i ↦ by
    have hdvd4 : p i ∣ 4 := dvd_trans (dvd_pow_self _ (he i).ne')
      (hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hdvd2pow : p i ∣ 2 ^ 2 := by
      simpa only [show (2 ^ 2 : ℕ) = 4 by norm_num] using hdvd4
    have hdvd2 : p i ∣ 2 := (hp i).dvd_of_dvd_pow hdvd2pow
    exact (Nat.prime_dvd_prime_iff_eq (hp i) Nat.prime_two).mp hdvd2
  have hsum : ∑ i : ι, e i = 2 := by
    have hpow : 2 ^ (∑ i : ι, e i) = 2 ^ 2 := by
      rw [← Finset.prod_pow_eq_pow_sum]
      calc
        ∏ i : ι, 2 ^ e i = ∏ i : ι, p i ^ e i :=
          Finset.prod_congr rfl fun i _ ↦ by rw [hp2 i]
        _ = 4 := hprod
        _ = 2 ^ 2 := by norm_num
    exact Nat.pow_right_injective (by decide) hpow
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra h0
    have h0' : Fintype.card ι = 0 := by omega
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0'
    simp at hsum
  have hcard_le : Fintype.card ι ≤ 2 := by
    calc
      Fintype.card ι = ∑ _ : ι, 1 := by simp
      _ ≤ ∑ i : ι, e i := Finset.sum_le_sum fun i _ ↦ he i
      _ = 2 := hsum
  have hadd : Additive G ≃+ ∀ i : ι, ZMod (p i ^ e i) := mulEquivPiMultiplicativeEquiv G _ iso
  have hcases : Fintype.card ι = 1 ∨ Fintype.card ι = 2 := by omega
  rcases hcases with hc1 | hc2
  · left
    let σ : ι ≃ Fin 1 := Fintype.equivFinOfCardEq hc1
    have hiso1 : Additive G ≃+ ZMod (p (σ.symm 0) ^ e (σ.symm 0)) :=
      hadd.trans
        ((RingEquiv.piCongrLeft (fun i : ι ↦ ZMod (p i ^ e i)) σ.symm).toAddEquiv.symm.trans
          piFinOneAddEquiv)
    have hsum1 : e (σ.symm 0) = 2 := by
      have hs := (Equiv.sum_comp σ.symm e).trans hsum
      simpa [Fin.sum_univ_one] using hs
    have h4 : p (σ.symm 0) ^ e (σ.symm 0) = 4 := by
      rw [hp2 (σ.symm 0), hsum1]; norm_num
    have hadd4 : Additive G ≃+ ZMod 4 := hiso1.trans (ZMod.ringEquivCongr h4).toAddEquiv
    exact ⟨MulEquiv.toAdditive.symm (hadd4.trans (AddEquiv.additiveMultiplicative (ZMod 4)).symm)⟩
  · right
    let σ : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hc2
    have hiso2 : Additive G ≃+
        (ZMod (p (σ.symm 0) ^ e (σ.symm 0)) × ZMod (p (σ.symm 1) ^ e (σ.symm 1))) :=
      hadd.trans
        ((RingEquiv.piCongrLeft (fun i : ι ↦ ZMod (p i ^ e i)) σ.symm).toAddEquiv.symm.trans
          piFinTwoAddEquiv)
    have hsum2 : e (σ.symm 0) + e (σ.symm 1) = 2 := by
      have hs := (Equiv.sum_comp σ.symm e).trans hsum
      simpa [Fin.sum_univ_two] using hs
    have he0 : 0 < e (σ.symm 0) := he (σ.symm 0)
    have he1 : 0 < e (σ.symm 1) := he (σ.symm 1)
    have h0 : e (σ.symm 0) = 1 := by omega
    have h1 : e (σ.symm 1) = 1 := by omega
    have ha : p (σ.symm 0) ^ e (σ.symm 0) = 2 := by rw [hp2, h0]; norm_num
    have hb : p (σ.symm 1) ^ e (σ.symm 1) = 2 := by rw [hp2, h1]; norm_num
    have hadd22 : Additive G ≃+ (ZMod 2 × ZMod 2) :=
      hiso2.trans ((ZMod.ringEquivCongr ha).toAddEquiv.prodCongr
        (ZMod.ringEquivCongr hb).toAddEquiv)
    have hadd_mul : (ZMod 2 × ZMod 2) ≃+
        Additive (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
      ((AddEquiv.additiveMultiplicative (ZMod 2)).symm.prodCongr
        (AddEquiv.additiveMultiplicative (ZMod 2)).symm).trans
        (AddEquiv.prodAdditive (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).symm
    exact ⟨MulEquiv.toAdditive.symm (hadd22.trans hadd_mul)⟩

/-- `Multiplicative (ZMod 4)` and `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` are not
multiplicatively isomorphic. -/
theorem isEmpty_mulEquiv_zmod4_v4 :
    IsEmpty (Multiplicative (ZMod 4) ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) := by
  refine ⟨fun e ↦ ?_⟩
  have hadd : ZMod 4 ≃+ (ZMod 2 × ZMod 2) :=
    ((AddEquiv.additiveMultiplicative (ZMod 4)).symm.trans (MulEquiv.toAdditive e)).trans
      ((AddEquiv.prodAdditive (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).trans
        ((AddEquiv.additiveMultiplicative (ZMod 2)).prodCongr
          (AddEquiv.additiveMultiplicative (ZMod 2))))
  exact AddCommGroup.isEmpty_addEquiv_zmod_four_prod_zmod_two.false hadd

end Papers.arxiv_2004_07241

end
