module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Ilyuta, "The generalized
   Gassert-Shor formula as combinatorial Stokes theorem", arXiv:2012.11505 (v1),
   https://arxiv.org/abs/2012.11505. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11505.Defs
public import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Data.Sym.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Symmetric Function Identities Along the Canonical Path

This file formalizes Sections 3.1–3.5 (`main.tex` lines 140–262) of Gennadiy Ilyuta,
*"The generalized Gassert-Shor formula as combinatorial Stokes theorem"* (`arXiv:2012.11505v1`):

1. **Equation (6)**: The general subset-sum telescoping formula along the canonical path for
   `H(S_i) = ∑_{I ⊆ S_i^{(m)}, |I| = p} F(f{I})`, its `p = m` specialization, and its explicit
   `p`-variable permutation-invariant specialization `sum_canonicalSharedApery_symmFun_sub`.
2. **Proposition 1 and Equation (7)**: The product identity for `F(x_1, …, x_p) = ∏ (z + x_j)`
   and its `p = m` specialization.
3. **Proposition 2 and Equation (8)**: The rational product identity for
   `F(x_1, …, x_p) = ∏ (z - x_j)⁻¹` and its `p = m` specialization under the sharp local
   non-vanishing hypothesis on `residueRange m ∪ (gapFinset S).image (· + m)`.
4. **Proposition 3**: The elementary symmetric function identity (`Multiset.esymm`, `esymm_zero`,
   `esymm_one`), its `p = m` and `k = 1` specializations recovering Equation (3), and both the
   difference-recurrence proof and the `Polynomial R` coefficient-comparison proof via Prop. 1.
5. **Proposition 4**: The complete homogeneous symmetric function (`Multiset.hsymm`) identity, its
   `p = m` and `k = 1` specializations recovering Equation (3), and the `PowerSeries R`
   generating-function identity.
-/

namespace Multiset
export PaperLib.Multiset (hsymm hsymm_zero_degree hsymm_one_degree hsymm_cons
  mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X
  mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one)
end Multiset

public section

open scoped BigOperators

namespace Papers.arxiv_2012_11505

/-! ## Section 3.1: General Subset-Sum Formula Along the Canonical Path (Equation (6)) -/

/-- Decomposition of a sum over `p`-element subsets of `insert x A` (`x ∉ A`, `1 ≤ p`) into subsets
of `A` of cardinality `p` and subsets containing `x` formed from `(p - 1)`-element subsets of `A`
(`main.tex` lines 146–151). -/
theorem sum_powersetCard_insert {α β G : Type*} [DecidableEq α] [AddCommMonoid G]
    (F : Multiset β → G) (f : α → β) {A : Finset α} {x : α} (hx : x ∉ A) {p : ℕ}
    (hp : 1 ≤ p) :
    ∑ I ∈ (insert x A).powersetCard p, F (I.val.map f) =
      (∑ I ∈ A.powersetCard p, F (I.val.map f)) +
        ∑ J ∈ A.powersetCard (p - 1), F (f x ::ₘ J.val.map f) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [Nat.add_sub_cancel, Finset.powersetCard_succ_insert hx k]
  have hdisj : Disjoint (A.powersetCard (k + 1)) ((A.powersetCard k).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro I hI₁ hI₂
    rcases Finset.mem_image.mp hI₂ with ⟨J, _, rfl⟩
    exact hx ((Finset.mem_powersetCard.mp hI₁).1 (Finset.mem_insert_self x J))
  rw [Finset.sum_union hdisj]; congr 1
  have hinj : Set.InjOn (insert x) (A.powersetCard k : Set (Finset α)) := by
    intro J₁ hJ₁ J₂ hJ₂ hEq
    have hx₁ : x ∉ J₁ := fun h ↦ hx ((Finset.mem_powersetCard.mp hJ₁).1 h)
    have hx₂ : x ∉ J₂ := fun h ↦ hx ((Finset.mem_powersetCard.mp hJ₂).1 h)
    have herase := congrArg (fun S : Finset α ↦ S.erase x) hEq
    rwa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] at herase
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [Finset.insert_val_of_notMem (fun h ↦ hx ((Finset.mem_powersetCard.mp hJ).1 h)),
    Multiset.map_cons]

/-- Difference of `p`-element subset sums when replacing `x ∉ A` by `y ∉ A` (`1 ≤ p`). -/
theorem sum_powersetCard_insert_sub {α β G : Type*} [DecidableEq α] [AddCommGroup G]
    (F : Multiset β → G) (f : α → β) {A : Finset α} {x y : α} (hx : x ∉ A) (hy : y ∉ A)
    {p : ℕ} (hp : 1 ≤ p) :
    (∑ I ∈ (insert y A).powersetCard p, F (I.val.map f)) -
        (∑ I ∈ (insert x A).powersetCard p, F (I.val.map f)) =
      ∑ J ∈ A.powersetCard (p - 1),
        (F (f y ::ₘ J.val.map f) - F (f x ::ₘ J.val.map f)) := by
  rw [sum_powersetCard_insert F f hy hp, sum_powersetCard_insert F f hx hp,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]

private lemma sum_powersetCard_of_card_eq {α G : Type*} [AddCommMonoid G]
    {A : Finset α} {k : ℕ} (hk : A.card = k) (g : Finset α → G) :
    ∑ I ∈ A.powersetCard k, g I = g A := by
  subst hk
  rw [Finset.powersetCard_self, Finset.sum_singleton]

/-- The canonical-path vertex function `H(V) = ∑_{I ⊆ V^{(m)}, |I| = p} F(f{I})`
(`main.tex` line 146). -/
noncomputable def canonicalSubsetSum {α G : Type*} [AddCommGroup G] (F : Multiset α → G)
    (f : ℕ → α) (m p : ℕ) (V : AddSubmonoid ℕ) : G :=
  ∑ I ∈ (aperyFinset V m).powersetCard p, F (I.val.map f)

theorem canonicalSubsetSum_def {α G : Type*} [AddCommGroup G] (F : Multiset α → G)
    (f : ℕ → α) (m p : ℕ) (V : AddSubmonoid ℕ) :
    canonicalSubsetSum F f m p V =
      ∑ I ∈ (aperyFinset V m).powersetCard p, F (I.val.map f) := by rfl

/-- Single-step difference of `canonicalSubsetSum` along the canonical path (`1 ≤ i ≤ n`, `1 ≤ p`,
`main.tex` lines 146–151). -/
theorem canonicalSubsetSum_canonicalPath_sub {α G : Type*} [AddCommGroup G]
    (F : Multiset α → G) (f : ℕ → α) {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) {p : ℕ} (hp : 1 ≤ p) {i : ℕ} (hi_pos : 1 ≤ i)
    (hi : i ≤ S.numericalGenus) :
    canonicalSubsetSum F f m p (canonicalPath S i) -
        canonicalSubsetSum F f m p (canonicalPath S (i - 1)) =
      ∑ J ∈ (canonicalSharedApery S m i).powersetCard (p - 1),
        (F (f (canonicalGap S i + m) ::ₘ J.val.map f) -
          F (f (canonicalGap S i) ::ₘ J.val.map f)) := by
  rw [canonicalSubsetSum_def, canonicalSubsetSum_def,
    aperyFinset_canonicalPath_eq_insert hS hm_pos hi_pos hi,
    aperyFinset_canonicalPath_sub_one_eq_insert hS hm hm_pos hi_pos hi]
  exact sum_powersetCard_insert_sub F f
    (canonicalGap_notMem_canonicalSharedApery hS hm hm_pos hi_pos hi)
    (canonicalGap_add_notMem_canonicalSharedApery S m i) hp

/-- **Equation (6)** (`main.tex` lines 150–153): general `p`-subset difference identity along the
canonical path of a numerical semigroup `S`. -/
theorem sum_canonicalSharedApery_powersetCard_sub {α G : Type*} [AddCommGroup G]
    (F : Multiset α → G) (f : ℕ → α) {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) {p : ℕ} (hp : 1 ≤ p) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        ∑ J ∈ (canonicalSharedApery S m i).powersetCard (p - 1),
          (F (f (canonicalGap S i + m) ::ₘ J.val.map f) -
            F (f (canonicalGap S i) ::ₘ J.val.map f)) =
      (∑ I ∈ (aperyFinset S m).powersetCard p, F (I.val.map f)) -
        ∑ I ∈ (residueRange m).powersetCard p, F (I.val.map f) := by
  have h5 := sum_Icc_canonicalPath_diff hS (canonicalSubsetSum F f m p)
  rw [canonicalSubsetSum_def, canonicalSubsetSum_def, aperyFinset_top] at h5
  rw [← h5]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  exact (canonicalSubsetSum_canonicalPath_sub F f hS hm hm_pos hp hi.1 hi.2).symm

/-- **Specialization of Equation (6) to `p = m`** (`main.tex` lines 155–161):
`∑_{i=1}^n (F(f{T_i}, f(c_i + m)) - F(f{T_i}, f(c_i))) = F(f{S^{(m)}}) - F(f{I_m})`. -/
theorem sum_canonicalSharedApery_sub_of_eq {α G : Type*} [AddCommGroup G]
    (F : Multiset α → G) (f : ℕ → α) {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (F (f (canonicalGap S i + m) ::ₘ (canonicalSharedApery S m i).val.map f) -
          F (f (canonicalGap S i) ::ₘ (canonicalSharedApery S m i).val.map f)) =
      F ((aperyFinset S m).val.map f) - F ((residueRange m).val.map f) := by
  have h6 := sum_canonicalSharedApery_powersetCard_sub F f hS hm hm_pos hm_pos
  rw [sum_powersetCard_of_card_eq (card_aperyFinset hS hm),
    sum_powersetCard_of_card_eq (card_residueRange m)] at h6
  rw [← h6]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [sum_powersetCard_of_card_eq (card_canonicalSharedApery hS hm hm_pos hi.1 hi.2)]

/-- Descent of a `p`-variable function `F : (Fin p → α) → G` to unordered `p`-tuples `Sym α p`
via a section of `Sym.ofFn`. -/
noncomputable def symLift {α G : Type*} {p : ℕ} (F : (Fin p → α) → G) (s : Sym α p) : G :=
  F (Classical.choose (Sym.ofFn_surjective s))

theorem symLift_def {α G : Type*} {p : ℕ} (F : (Fin p → α) → G) (s : Sym α p) :
    symLift F s = F (Classical.choose (Sym.ofFn_surjective s)) := by rfl

/-- When `F` is invariant under permutations of `Fin p`, `symLift F (Sym.ofFn x) = F x`. -/
theorem symLift_ofFn {α G : Type*} {p : ℕ} {F : (Fin p → α) → G}
    (hF : ∀ (σ : Equiv.Perm (Fin p)) (x : Fin p → α), F (x ∘ σ) = F x) (x : Fin p → α) :
    symLift F (Sym.ofFn x) = F x := by
  obtain ⟨σ, hσ⟩ :=
    Sym.ofFn_eq_ofFn_iff.mp (Classical.choose_spec (Sym.ofFn_surjective (Sym.ofFn x)))
  calc
    symLift F (Sym.ofFn x) = F (Classical.choose (Sym.ofFn_surjective (Sym.ofFn x))) := rfl
    _ = F (Classical.choose (Sym.ofFn_surjective (Sym.ofFn x)) ∘ σ) := (hF σ _).symm
    _ = F x := congrArg F hσ

private lemma coe_sym_ofFn_orderEmbOfFin {α : Type*} (I : Finset ℕ) {p : ℕ}
    (hI : I.card = p) (f : ℕ → α) :
    (Sym.ofFn (fun k : Fin p ↦ f (I.orderEmbOfFin hI k)) : Multiset α) = I.val.map f := by
  rw [Sym.coe_ofFn]
  have hlist : List.ofFn (I.orderEmbOfFin hI) = I.sort (· ≤ ·) :=
    List.ext_get (by simp [Finset.length_sort, hI]) fun i _ _ ↦ by
      simp [Finset.orderEmbOfFin_apply]
  have hcomp :
      List.ofFn (fun k : Fin p ↦ f (I.orderEmbOfFin hI k)) =
        (List.ofFn (I.orderEmbOfFin hI)).map f := List.ofFn_comp' _ _
  rw [hcomp, hlist]
  exact congrArg (Multiset.map f) (I.sort_eq (· ≤ ·))

private lemma coe_sym_ofFn_snoc_orderEmbOfFin {α : Type*} (J : Finset ℕ) :
    ∀ {p : ℕ} (_hp : 1 ≤ p) (hJ : J.card = p - 1) (f : ℕ → α) (y : ℕ),
      (Sym.ofFn (fun k : Fin p ↦
          Fin.snoc (α := fun _ ↦ α) (fun j ↦ f (J.orderEmbOfFin hJ j)) (f y)
            (k.cast (by omega))) : Multiset α) =
        f y ::ₘ J.val.map f
  | 0, hp, _, _, _ => by omega
  | q + 1, _, hJ, f, y => by
    change (Sym.ofFn (Fin.snoc (α := fun _ ↦ α)
      (fun j : Fin q ↦ f (J.orderEmbOfFin hJ j)) (f y)) : Multiset α) = _
    rw [Sym.coe_ofFn]
    have hsnoc :
        List.ofFn (Fin.snoc (α := fun _ ↦ α) (fun j : Fin q ↦ f (J.orderEmbOfFin hJ j)) (f y)) =
          List.ofFn (fun j : Fin q ↦ f (J.orderEmbOfFin hJ j)) ++ [f y] := by
      refine List.ext_get (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn] at hi₁ ⊢
      by_cases hlt : i < q
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
        exact Fin.snoc_castSucc (α := fun _ ↦ α) _ _ ⟨i, hlt⟩
      · have hiq : i = q := by omega
        have hlast : (⟨i, hi₁⟩ : Fin (q + 1)) = Fin.last q := Fin.ext hiq
        rw [List.getElem_append_right (by simp [hiq]), hlast, Fin.snoc_last (α := fun _ ↦ α)]
        simp [hiq]
    rw [hsnoc, ← Multiset.coe_eq_coe.mpr List.perm_append_comm, List.singleton_append,
      ← Multiset.cons_coe, ← Sym.coe_ofFn]
    exact congrArg (Multiset.cons (f y)) (coe_sym_ofFn_orderEmbOfFin J hJ f)

/-- **Equation (6) for explicit `p`-variable symmetric functions** (`main.tex` lines 144–153):
any permutation-invariant `F : (Fin p → α) → G` descends along `Sym α p` and satisfies the
canonical-path `p`-subset difference identity. -/
theorem sum_canonicalSharedApery_symmFun_sub {α G : Type*} [AddCommGroup G]
    {p : ℕ} (hp : 1 ≤ p) (F : (Fin p → α) → G)
    (hF : ∀ (σ : Equiv.Perm (Fin p)) (x : Fin p → α), F (x ∘ σ) = F x)
    (f : ℕ → α) {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        ∑ J ∈ ((canonicalSharedApery S m i).powersetCard (p - 1)).attach,
          (F (fun k : Fin p ↦ Fin.snoc (α := fun _ ↦ α)
                (fun j ↦ f (J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2 j))
                (f (canonicalGap S i + m)) (k.cast (by omega))) -
           F (fun k : Fin p ↦ Fin.snoc (α := fun _ ↦ α)
                (fun j ↦ f (J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2 j))
                (f (canonicalGap S i)) (k.cast (by omega)))) =
      (∑ I ∈ ((aperyFinset S m).powersetCard p).attach,
        F (fun k : Fin p ↦ f (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 k))) -
      ∑ I ∈ ((residueRange m).powersetCard p).attach,
        F (fun k : Fin p ↦ f (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 k)) := by
  let H : Multiset α → G := fun s ↦
    @dite _ (s.card = p) (Classical.propDecidable _) (fun hs ↦ symLift F (Sym.mk s hs)) (fun _ ↦ 0)
  have hH : ∀ (s : Multiset α) (hs : s.card = p), H s = symLift F (Sym.mk s hs) :=
    fun s hs ↦ by dsimp [H]; simp [hs]
  have hF_I : ∀ A : Finset ℕ,
      (∑ I ∈ (A.powersetCard p).attach,
          F (fun k : Fin p ↦ f (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2 k))) =
        ∑ I ∈ A.powersetCard p, H (I.val.map f) := fun A ↦ by
    rw [← Finset.sum_attach (A.powersetCard p) (fun I ↦ H (I.val.map f))]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [hH _ (by rw [Multiset.card_map,
      ← Finset.card_def]; exact (Finset.mem_powersetCard.mp I.2).2),
      ← symLift_ofFn hF]
    exact congrArg (symLift F) <| Sym.coe_injective
      (coe_sym_ofFn_orderEmbOfFin I.1 (Finset.mem_powersetCard.mp I.2).2 f)
  have hF_J : ∀ i : ℕ,
      (∑ J ∈ ((canonicalSharedApery S m i).powersetCard (p - 1)).attach,
          (F (fun k : Fin p ↦ Fin.snoc (α := fun _ ↦ α)
                (fun j ↦ f (J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2 j))
                (f (canonicalGap S i + m)) (k.cast (by omega))) -
           F (fun k : Fin p ↦ Fin.snoc (α := fun _ ↦ α)
                (fun j ↦ f (J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2 j))
                (f (canonicalGap S i)) (k.cast (by omega))))) =
        ∑ J ∈ (canonicalSharedApery S m i).powersetCard (p - 1),
          (H (f (canonicalGap S i + m) ::ₘ J.val.map f) -
            H (f (canonicalGap S i) ::ₘ J.val.map f)) := fun i ↦ by
    rw [← Finset.sum_attach ((canonicalSharedApery S m i).powersetCard (p - 1))]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hJc : J.1.card = p - 1 := (Finset.mem_powersetCard.mp J.2).2
    have hc1 : (f (canonicalGap S i + m) ::ₘ J.1.val.map f).card = p := by
      rw [Multiset.card_cons, Multiset.card_map, ← Finset.card_def, hJc]; omega
    have hc2 : (f (canonicalGap S i) ::ₘ J.1.val.map f).card = p := by
      rw [Multiset.card_cons, Multiset.card_map, ← Finset.card_def, hJc]; omega
    rw [hH _ hc1, hH _ hc2, ← symLift_ofFn hF, ← symLift_ofFn hF]
    congr 2
    · exact Sym.coe_injective (coe_sym_ofFn_snoc_orderEmbOfFin J.1 hp hJc f _)
    · exact Sym.coe_injective (coe_sym_ofFn_snoc_orderEmbOfFin J.1 hp hJc f _)
  simp_rw [hF_J]
  rw [hF_I (aperyFinset S m), hF_I (residueRange m)]
  exact sum_canonicalSharedApery_powersetCard_sub H f hS hm hm_pos hp

/-! ## Section 3.2: Proposition 1 and Equation (7) -/

/-- **Proposition 1 / Equation (7)** (`main.tex` lines 165–171): specializing Equation (6) to
`F(x_1, …, x_p) = (z + x_1) ⋯ (z + x_p)`. -/
theorem prop1_prod_add {R : Type*} [CommRing R] (f : ℕ → R) (z : R)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    {p : ℕ} (hp : 1 ≤ p) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (f (canonicalGap S i + m) - f (canonicalGap S i)) *
          ∑ J ∈ (canonicalSharedApery S m i).powersetCard (p - 1), ∏ a ∈ J, (z + f a) =
      (∑ I ∈ (aperyFinset S m).powersetCard p, ∏ a ∈ I, (z + f a)) -
        ∑ I ∈ (residueRange m).powersetCard p, ∏ a ∈ I, (z + f a) := by
  let F : Multiset R → R := fun s ↦ (s.map (fun x ↦ z + x)).prod
  have hF_finset : ∀ I : Finset ℕ, F (I.val.map f) = ∏ a ∈ I, (z + f a) := fun I ↦ by
    dsimp [F]; rw [Multiset.map_map]; rfl
  have h6 := sum_canonicalSharedApery_powersetCard_sub F f hS hm hm_pos hp
  simp_rw [hF_finset] at h6
  rw [← h6]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  dsimp [F]
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
    Multiset.map_map]
  change (f (canonicalGap S i + m) - f (canonicalGap S i)) * ∏ a ∈ J, (z + f a) =
    (z + f (canonicalGap S i + m)) * (∏ a ∈ J, (z + f a)) -
      (z + f (canonicalGap S i)) * ∏ a ∈ J, (z + f a)
  ring

/-- **Specialization of Proposition 1 to `p = m`** (`main.tex` lines 172–178). -/
theorem prop1_prod_add_full {R : Type*} [CommRing R] (f : ℕ → R) (z : R)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (f (canonicalGap S i + m) - f (canonicalGap S i)) *
          ∏ a ∈ canonicalSharedApery S m i, (z + f a) =
      (∏ a ∈ aperyFinset S m, (z + f a)) - ∏ a ∈ residueRange m, (z + f a) := by
  have h7 := prop1_prod_add f z hS hm hm_pos hm_pos
  rw [sum_powersetCard_of_card_eq (card_aperyFinset hS hm),
    sum_powersetCard_of_card_eq (card_residueRange m)] at h7
  rw [← h7]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [sum_powersetCard_of_card_eq (card_canonicalSharedApery hS hm hm_pos hi.1 hi.2)]

/-! ## Section 3.3: Proposition 2 and Equation (8) -/

/-- Every element of `aperyFinset (canonicalPath S i) m` lies in
`residueRange m ∪ (gapFinset S).image (· + m)`. -/
theorem mem_residueRange_union_image_gapFinset_of_mem_aperyFinset_canonicalPath
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m i a : ℕ}
    (_hi : i ≤ S.numericalGenus) (ha : a ∈ aperyFinset (canonicalPath S i) m) :
    a ∈ residueRange m ∪ (gapFinset S).image (· + m) := by
  have hSi := isNumericalSemigroup_canonicalPath hS i
  rw [mem_aperyFinset_iff hSi, AddSubmonoid.mem_aperySet_iff_sub_notMem] at ha
  rw [Finset.mem_union, mem_residueRange_iff, Finset.mem_image]
  by_cases hlt : a < m
  · exact Or.inl hlt
  · have hle : m ≤ a := Nat.le_of_not_lt hlt
    exact Or.inr ⟨a - m, (mem_gapFinset_iff hS).mpr
      (fun hmem ↦ ha.2 hle (le_canonicalPath S i hmem)), Nat.sub_add_cancel hle⟩

/-- For `1 ≤ i ≤ S.numericalGenus`, `canonicalGap S i` lies in
`residueRange m ∪ (gapFinset S).image (· + m)`. -/
theorem canonicalGap_mem_residueRange_union_image_gapFinset
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    canonicalGap S i ∈ residueRange m ∪ (gapFinset S).image (· + m) :=
  mem_residueRange_union_image_gapFinset_of_mem_aperyFinset_canonicalPath hS
    (Nat.le_trans (Nat.sub_le i 1) hi) <| by
      rw [aperyFinset_canonicalPath_sub_one_eq_insert hS hm hm_pos hi_pos hi]
      exact Finset.mem_insert_self _ _

/-- For `1 ≤ i ≤ S.numericalGenus`, `canonicalGap S i + m` lies in
`residueRange m ∪ (gapFinset S).image (· + m)`. -/
theorem canonicalGap_add_mem_residueRange_union_image_gapFinset
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (m : ℕ)
    {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    canonicalGap S i + m ∈ residueRange m ∪ (gapFinset S).image (· + m) := by
  rw [Finset.mem_union, Finset.mem_image]
  refine Or.inr ⟨canonicalGap S i, ?_, rfl⟩
  rw [gapFinset_eq_image_Icc hS, Finset.mem_image]
  exact ⟨i, Finset.mem_Icc.mpr ⟨hi_pos, hi⟩, rfl⟩

/-- **Proposition 2 / Equation (8)** (`main.tex` lines 183–189): specializing Equation (6) to
`F(x_1, …, x_p) = (z - x_1)⁻¹ ⋯ (z - x_p)⁻¹` under the sharp local non-vanishing hypothesis on
`residueRange m ∪ (gapFinset S).image (· + m)`. -/
theorem prop2_prod_sub_inv {K : Type*} [Field K] (f : ℕ → K) (z : K)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    (hz : ∀ a ∈ residueRange m ∪ (gapFinset S).image (· + m), z - f a ≠ 0)
    {p : ℕ} (hp : 1 ≤ p) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        ((f (canonicalGap S i + m) - f (canonicalGap S i)) /
          ((z - f (canonicalGap S i)) * (z - f (canonicalGap S i + m)))) *
          ∑ J ∈ (canonicalSharedApery S m i).powersetCard (p - 1), ∏ a ∈ J, (z - f a)⁻¹ =
      (∑ I ∈ (aperyFinset S m).powersetCard p, ∏ a ∈ I, (z - f a)⁻¹) -
        ∑ I ∈ (residueRange m).powersetCard p, ∏ a ∈ I, (z - f a)⁻¹ := by
  let F : Multiset K → K := fun s ↦ (s.map (fun x ↦ (z - x)⁻¹)).prod
  have hF_finset : ∀ I : Finset ℕ, F (I.val.map f) = ∏ a ∈ I, (z - f a)⁻¹ := fun I ↦ by
    dsimp [F]; rw [Multiset.map_map]; rfl
  have h6 := sum_canonicalSharedApery_powersetCard_sub F f hS hm hm_pos hp
  simp_rw [hF_finset] at h6
  rw [← h6]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  dsimp [F]
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
    Multiset.map_map]
  have h1 := hz _ (canonicalGap_mem_residueRange_union_image_gapFinset hS hm hm_pos hi.1 hi.2)
  have h2 := hz _ (canonicalGap_add_mem_residueRange_union_image_gapFinset hS m hi.1 hi.2)
  change ((f (canonicalGap S i + m) - f (canonicalGap S i)) /
      ((z - f (canonicalGap S i)) * (z - f (canonicalGap S i + m)))) *
      (∏ a ∈ J, (z - f a)⁻¹) =
    (z - f (canonicalGap S i + m))⁻¹ * (∏ a ∈ J, (z - f a)⁻¹) -
      (z - f (canonicalGap S i))⁻¹ * ∏ a ∈ J, (z - f a)⁻¹
  rw [← sub_mul]; congr 1; field_simp [h1, h2]; ring

/-- **Specialization of Proposition 2 to `p = m`** (`main.tex` lines 190–196). -/
theorem prop2_prod_sub_inv_full {K : Type*} [Field K] (f : ℕ → K) (z : K)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    (hz : ∀ a ∈ residueRange m ∪ (gapFinset S).image (· + m), z - f a ≠ 0) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        ((f (canonicalGap S i + m) - f (canonicalGap S i)) /
          ((z - f (canonicalGap S i)) * (z - f (canonicalGap S i + m)))) *
          ∏ a ∈ canonicalSharedApery S m i, (z - f a)⁻¹ =
      (∏ a ∈ aperyFinset S m, (z - f a)⁻¹) - ∏ a ∈ residueRange m, (z - f a)⁻¹ := by
  have h8 := prop2_prod_sub_inv f z hS hm hm_pos hz hm_pos
  rw [sum_powersetCard_of_card_eq (card_aperyFinset hS hm),
    sum_powersetCard_of_card_eq (card_residueRange m)] at h8
  rw [← h8]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [sum_powersetCard_of_card_eq (card_canonicalSharedApery hS hm hm_pos hi.1 hi.2)]

/-! ## Section 3.4: Elementary Symmetric Functions and Proposition 3 -/

private lemma esymm_eq_sum_map_prod {R : Type*} [CommSemiring R] (s : Multiset R) (n : ℕ) :
    s.esymm n = ((s.powersetCard n).map Multiset.prod).sum := rfl

/-- `e_0(s) = 1` (`main.tex` line 208). -/
theorem esymm_zero {R : Type*} [CommSemiring R] (s : Multiset R) :
    s.esymm 0 = 1 :=
  Multiset.esymm_zero s

/-- `e_1(s) = ∑_{x ∈ s} x` (`main.tex` line 211). -/
theorem esymm_one {R : Type*} [CommSemiring R] (s : Multiset R) :
    s.esymm 1 = s.sum := by
  rw [esymm_eq_sum_map_prod, Multiset.powersetCard_one, Multiset.map_map]
  have hcomp : (Multiset.prod ∘ ({·} : R → Multiset R)) = id :=
    funext Multiset.prod_singleton
  rw [hcomp, Multiset.map_id]

/-- Addition-of-variable recurrence for elementary symmetric functions:
`e_{k+1}(x ::ₘ s) = e_{k+1}(s) + x e_k(s)`. -/
theorem esymm_cons {R : Type*} [CommSemiring R] (s : Multiset R) (x : R) (k : ℕ) :
    (x ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + x * s.esymm k := by
  rw [esymm_eq_sum_map_prod, Multiset.powersetCard_cons, Multiset.map_add,
    Multiset.sum_add, ← esymm_eq_sum_map_prod, Multiset.map_map]
  congr 1
  have hcomp : (Multiset.prod ∘ Multiset.cons x) = ((fun y ↦ x * y) ∘ Multiset.prod) := by
    ext t; simp
  rw [hcomp, ← Multiset.map_map, Multiset.sum_map_mul_left, Multiset.map_id',
    ← esymm_eq_sum_map_prod]

/-- Difference recurrence for elementary symmetric functions (`main.tex` line 231): for `1 ≤ k`,
`e_k(y ::ₘ s) - e_k(x ::ₘ s) = (y - x) e_{k-1}(s)`. -/
theorem esymm_cons_sub_esymm_cons {R : Type*} [CommRing R] (s : Multiset R) (x y : R)
    {k : ℕ} (hk : 1 ≤ k) :
    (y ::ₘ s).esymm k - (x ::ₘ s).esymm k = (y - x) * s.esymm (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [esymm_cons, esymm_cons, Nat.add_sub_cancel]; ring

/-- Generating polynomial relation for elementary symmetric functions (`main.tex` line 235):
`∏_{a ∈ I} (z + f(a)) = ∑_{k=0}^{|I|} e_k(f{I}) z^{|I| - k}`. -/
theorem prod_add_eq_sum_esymm {R : Type*} [CommSemiring R] (I : Finset ℕ) (f : ℕ → R) (z : R) :
    ∏ a ∈ I, (z + f a) =
      ∑ k ∈ Finset.range (I.card + 1), (I.val.map f).esymm k * z ^ (I.card - k) := by
  have h := congrArg (Polynomial.evalRingHom z)
    (Multiset.prod_X_add_C_eq_sum_esymm (I.val.map f))
  rw [map_multiset_prod, map_sum, Multiset.map_map, Multiset.map_map, Multiset.card_map] at h
  rw [Finset.prod_eq_multiset_prod, Finset.card_def]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 2; ext a; simp
  · exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- **Proposition 3** (`main.tex` lines 214–220): elementary symmetric function identity along the
canonical path for `1 ≤ p` and `1 ≤ k`. -/
theorem prop3_esymm {R : Type*} [CommRing R] (f : ℕ → R)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (f (canonicalGap S i + m) - f (canonicalGap S i)) *
          ∑ J ∈ (canonicalSharedApery S m i).powersetCard (p - 1), (J.val.map f).esymm (k - 1) =
      (∑ I ∈ (aperyFinset S m).powersetCard p, (I.val.map f).esymm k) -
        ∑ I ∈ (residueRange m).powersetCard p, (I.val.map f).esymm k := by
  rw [← sum_canonicalSharedApery_powersetCard_sub
    (fun s : Multiset R ↦ s.esymm k) f hS hm hm_pos hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun J _ ↦ (esymm_cons_sub_esymm_cons (J.val.map f)
    (f (canonicalGap S i)) (f (canonicalGap S i + m)) hk).symm

/-- **Second proof of Proposition 3 via Proposition 1 over `Polynomial R`**
(`main.tex` lines 233–237): expanding `∏ (X + C (f a))` via `prod_add_eq_sum_esymm` and
comparing the coefficient of `X^(p - k)` for `1 ≤ k ≤ p`. -/
theorem prop3_esymm_via_prop1 {R : Type*} [CommRing R] (f : ℕ → R)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (hkp : k ≤ p) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (f (canonicalGap S i + m) - f (canonicalGap S i)) *
          ∑ J ∈ (canonicalSharedApery S m i).powersetCard (p - 1), (J.val.map f).esymm (k - 1) =
      (∑ I ∈ (aperyFinset S m).powersetCard p, (I.val.map f).esymm k) -
        ∑ I ∈ (residueRange m).powersetCard p, (I.val.map f).esymm k := by
  have hcoeff_prod : ∀ (A : Finset ℕ) (n d : ℕ) (_hd : d ≤ n),
      (∑ I ∈ A.powersetCard n, ∏ a ∈ I, (Polynomial.X + Polynomial.C (f a))).coeff (n - d) =
        ∑ I ∈ A.powersetCard n, (I.val.map f).esymm d := by
    intro A n d hd
    rw [← Polynomial.lcoeff_apply (R := R) (n - d), map_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hIn : I.card = n := (Finset.mem_powersetCard.mp hI).2
    rw [Polynomial.lcoeff_apply, prod_add_eq_sum_esymm I (fun a ↦ Polynomial.C (f a)) Polynomial.X,
      hIn, ← Polynomial.lcoeff_apply (R := R) (n - d), map_sum]
    have hes : ∀ j, (I.val.map (fun a ↦ Polynomial.C (f a))).esymm j =
        Polynomial.C ((I.val.map f).esymm j) := fun j ↦ by
      rw [Finset.esymm_map_val, Finset.esymm_map_val, map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ (map_prod (Polynomial.C : R →+* Polynomial R) f t).symm
    rw [Finset.sum_eq_single d]
    · simp [Polynomial.lcoeff_apply, hes d]
    · intro j hj _
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [Polynomial.lcoeff_apply, hes j, show n - d ≠ n - j by omega]
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim
  have hpoly := congrArg (fun P : Polynomial R ↦ P.coeff (p - k))
    (prop1_prod_add (fun a ↦ Polynomial.C (f a)) Polynomial.X hS hm hm_pos hp)
  rw [Polynomial.coeff_sub, ← Polynomial.lcoeff_apply (R := R) (p - k), map_sum] at hpoly
  simp_rw [Polynomial.lcoeff_apply, ← RingHom.map_sub (Polynomial.C : R →+* Polynomial R),
    Polynomial.coeff_C_mul] at hpoly
  have hpk : p - k = (p - 1) - (k - 1) := by omega
  rw [hcoeff_prod (aperyFinset S m) p k hkp, hcoeff_prod (residueRange m) p k hkp] at hpoly
  rw [← hpoly]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hpk, hcoeff_prod (canonicalSharedApery S m i) (p - 1) (k - 1) (by omega)]

/-- **Specialization of Proposition 3 to `p = m`** (`main.tex` lines 221–225). -/
theorem prop3_esymm_full {R : Type*} [CommRing R] (f : ℕ → R)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (f (canonicalGap S i + m) - f (canonicalGap S i)) *
          ((canonicalSharedApery S m i).val.map f).esymm (k - 1) =
      ((aperyFinset S m).val.map f).esymm k - ((residueRange m).val.map f).esymm k := by
  rw [← sum_canonicalSharedApery_sub_of_eq (fun s : Multiset R ↦ s.esymm k) f hS hm hm_pos]
  exact Finset.sum_congr rfl fun i _ ↦ (esymm_cons_sub_esymm_cons _ _ _ hk).symm

/-- **Specialization of Proposition 3 to `p = m` and `k = 1`, recovering Equation (3)**
(`main.tex` line 226). -/
theorem prop3_esymm_full_one {R : Type*} [CommRing R] (f : ℕ → R)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (f (canonicalGap S i + m) - f (canonicalGap S i)) =
      (∑ a ∈ aperyFinset S m, f a) - ∑ i ∈ residueRange m, f i := by
  have h := prop3_esymm_full f hS hm hm_pos le_rfl
  simp only [Nat.sub_self, esymm_zero, mul_one, esymm_one] at h
  rwa [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum] at h

/-! ## Section 3.5: Complete Homogeneous Symmetric Functions (`Multiset.hsymm`) and Proposition 4 -/

/-- `h_0(s) = 1` (`main.tex` line 208). -/
theorem hsymm_zero {R : Type*} [CommSemiring R] (s : Multiset R) :
    s.hsymm 0 = 1 :=
  Multiset.hsymm_zero_degree s

/-- `h_1(s) = ∑_{x ∈ s} x` (`main.tex` line 211). -/
theorem hsymm_one {R : Type*} [CommSemiring R] (s : Multiset R) :
    s.hsymm 1 = s.sum :=
  Multiset.hsymm_one_degree s

private lemma hsymm_cons_sub_aux {R : Type*} [CommRing R] (s : Multiset R) (x y : R) :
    ∀ j : ℕ, (y ::ₘ s).hsymm (j + 1) - (x ::ₘ s).hsymm (j + 1) =
      (y - x) * (x ::ₘ y ::ₘ s).hsymm j
  | 0 => by
    rw [Multiset.hsymm_cons y s 0, Multiset.hsymm_cons x s 0, Multiset.hsymm_zero_degree,
      Multiset.hsymm_zero_degree, Multiset.hsymm_zero_degree]
    ring
  | j + 1 => by
    have ih := hsymm_cons_sub_aux s x y j
    rw [Multiset.hsymm_cons y s (j + 1), Multiset.hsymm_cons x s (j + 1),
      Multiset.hsymm_cons x (y ::ₘ s) j]
    linear_combination x * ih

/-- Difference recurrence for complete homogeneous symmetric functions (`main.tex` line 256):
for `1 ≤ k`, `h_k(y ::ₘ s) - h_k(x ::ₘ s) = (y - x) h_{k-1}(x ::ₘ y ::ₘ s)`. -/
theorem hsymm_cons_sub_hsymm_cons {R : Type*} [CommRing R] (s : Multiset R)
    (x y : R) {k : ℕ} (hk : 1 ≤ k) :
    (y ::ₘ s).hsymm k - (x ::ₘ s).hsymm k =
      (y - x) * (x ::ₘ y ::ₘ s).hsymm (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  exact hsymm_cons_sub_aux s x y j

/-- Generating-function identity for complete homogeneous symmetric functions (`main.tex` line 260)
in `PowerSeries R`:
`∏_{a ∈ I} (1 - f(a) X) · ∑_{k ≥ 0} h_k(f{I}) X^k = 1`. -/
theorem prod_one_sub_C_mul_X_mul_mk_hsymm_eq_one {R : Type*} [CommRing R]
    (I : Finset ℕ) (f : ℕ → R) :
    (∏ a ∈ I, (1 - PowerSeries.C (f a) * PowerSeries.X)) *
        PowerSeries.mk (fun k ↦ (I.val.map f).hsymm k) = 1 := by
  have hprod :
      (∏ a ∈ I, (1 - PowerSeries.C (f a) * PowerSeries.X)) =
        ((I.val.map f).map fun x ↦ 1 - PowerSeries.C x * PowerSeries.X).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod, ← Multiset.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X, mul_comm]
  exact Multiset.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one (I.val.map f)

/-- **Proposition 4** (`main.tex` lines 239–245): complete homogeneous symmetric function identity
along the canonical path for `1 ≤ p` and `1 ≤ k`. -/
theorem prop4_completeSymm {R : Type*} [CommRing R] (f : ℕ → R)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (f (canonicalGap S i + m) - f (canonicalGap S i)) *
          ∑ J ∈ (canonicalSharedApery S m i).powersetCard (p - 1),
            (f (canonicalGap S i) ::ₘ f (canonicalGap S i + m) ::ₘ J.val.map f).hsymm (k - 1) =
      (∑ I ∈ (aperyFinset S m).powersetCard p, (I.val.map f).hsymm k) -
        ∑ I ∈ (residueRange m).powersetCard p, (I.val.map f).hsymm k := by
  have h6 := sum_canonicalSharedApery_powersetCard_sub
    (fun s : Multiset R ↦ s.hsymm k) f hS hm hm_pos hp
  rw [← h6]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  exact (hsymm_cons_sub_hsymm_cons (J.val.map f) (f (canonicalGap S i))
    (f (canonicalGap S i + m)) hk).symm

/-- **Specialization of Proposition 4 to `p = m`** (`main.tex` lines 246–250). -/
theorem prop4_completeSymm_full {R : Type*} [CommRing R] (f : ℕ → R)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (f (canonicalGap S i + m) - f (canonicalGap S i)) *
          (f (canonicalGap S i) ::ₘ f (canonicalGap S i + m) ::ₘ
            (canonicalSharedApery S m i).val.map f).hsymm (k - 1) =
      ((aperyFinset S m).val.map f).hsymm k -
        ((residueRange m).val.map f).hsymm k := by
  rw [← sum_canonicalSharedApery_sub_of_eq (fun s : Multiset R ↦ s.hsymm k) f hS hm hm_pos]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (hsymm_cons_sub_hsymm_cons _ _ _ hk).symm

/-- **Specialization of Proposition 4 to `p = m` and `k = 1`, recovering Equation (3)**
(`main.tex` line 251). -/
theorem prop4_completeSymm_full_one {R : Type*} [CommRing R] (f : ℕ → R)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (f (canonicalGap S i + m) - f (canonicalGap S i)) =
      (∑ a ∈ aperyFinset S m, f a) - ∑ i ∈ residueRange m, f i := by
  have h := prop4_completeSymm_full f hS hm hm_pos le_rfl
  simp only [Nat.sub_self, Multiset.hsymm_zero_degree, mul_one, Multiset.hsymm_one_degree] at h
  rwa [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum] at h

end Papers.arxiv_2012_11505
