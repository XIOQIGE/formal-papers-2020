module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Gates, Robert Kelvey, "Relator
   Games on Groups", arXiv:2011.08915v2, https://arxiv.org/abs/2011.08915v2, DOI:
   https://doi.org/10.5281/zenodo.10939703. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2011_08915.DicyclicRAV
public import Papers.arxiv_2011_08915.DihedralSquares
public import Papers.arxiv_2011_08915.Games

import Mathlib.Tactic.FinCases

/-!
# Formalization Notes and Sharp Repairs for *Relator Games on Groups*

Formalizes counterexamples on genuine carriers and sharp repaired statements for the two statement
discrepancies identified in Zachary Gates and Robert Kelvey, *Relator Games on Groups*
(`arXiv:2011.08915v2`):

1. **Incomplete presentation for $\mathrm{Dic}_n$ (Section 4.1, `RelatorGames.tex:698`)**:
   The paper writes $\mathrm{Dic}_n = \langle a, x \mid a^{2n} = x^4 = x^{-1}axa = e \rangle$,
   omitting the relation $x^2 = a^n$. For every $n \geq 1$, the resulting presented group surjects
   onto the semidirect product $\mathbb{Z}_{2n} \rtimes \mathbb{Z}_4$ of order $8n$ in which
   $\mathbb{Z}_4$ acts by parity inversion, so $x^2 \neq a^n$ in `PaperDicyclicGroup n` and
   `PaperDicyclicGroup n` is not isomorphic to `QuaternionGroup n` (of order $4n$). Inserting
   $x^2 a^{-n}$ yields `repairedDicyclicRels n`, whose presented group is explicitly isomorphic to
   `QuaternionGroup n` for every $n \geq 1$.
2. **Omitted hypotheses in Lemma 3.7 (Section 3.1, `RelatorGames.tex:366-373`)**:
   The lemma states that if all moves in $\mathrm{REL}(D_n, \{r, s\})$ have occurred on squares
   $1$ through $k - 3$ ($5 \leq k \leq n$) and a player enters Square $k - 3$ at $r^{k-4} s$
   (respectively $r^{k-4}$), then they can guarantee entering Square $k$ at $r^{k-1}$
   (respectively $r^{k-1} s$), and its proof claims entry at $r^{k-4} s$ must occur via
   $r^{-1}$. Two additional hypotheses are required:
   (a) when $k = n$, no edge of Square $n$ (in particular $\{e, s\}$, shared between Square $1$
   and Square $n$) has been traversed (`threeForwardK5State` at $n = k = 5$); and
   (b) Square $k - 3$ is entered along the forward generator $r^{-1}$ at $r^{k-4} s$ or $r$ at
   $r^{k-4}$ rather than via $s$ (`threeForwardSState` at $n = 6, k = 5$).
   The sharp repaired theorems `three_forward_one_over_sr` and `three_forward_one_over_r` are
   proved in `Papers.arxiv_2011_08915.DihedralSquares`.

## Main declarations

* `Papers.arxiv_2011_08915.paperDicyclicRels`,
  `Papers.arxiv_2011_08915.PaperDicyclicGroup`: the incomplete two-generator presentation from
  Section 4.1 (`RelatorGames.tex:698`).
* `Papers.arxiv_2011_08915.dicyclicCoverHom`,
  `Papers.arxiv_2011_08915.paperDicyclicToCover`,
  `Papers.arxiv_2011_08915.paperDicyclicToCover_surjective`: order-$8n$ semidirect-product cover
  and surjective homomorphism from `PaperDicyclicGroup n`.
* `Papers.arxiv_2011_08915.paperDicyclicGroup_x_sq_ne_a_pow_n`,
  `Papers.arxiv_2011_08915.isEmpty_paperDicyclicGroup_mulEquiv_quaternionGroup`,
  `Papers.arxiv_2011_08915.isEmpty_paperDicyclicGroup_two_mulEquiv_quaternionGroup_two`: proofs
  that $x^2 \neq a^n$ and `PaperDicyclicGroup n` is never isomorphic to `QuaternionGroup n`
  for $n \geq 1$.
* `Papers.arxiv_2011_08915.repairedDicyclicRels`,
  `Papers.arxiv_2011_08915.repairedDicyclicGroupEquiv`: repaired presentation with $x^2 = a^n$
  and explicit isomorphism with `QuaternionGroup n`.
* `Papers.arxiv_2011_08915.threeForwardK5State`,
  `Papers.arxiv_2011_08915.threeForwardK5State_p1_wins`,
  `Papers.arxiv_2011_08915.threeForwardK5State_not_canForce`: counterexample at $n = k = 5$
  showing Square $n$ wraparound blocks Lemma 3.7 along $e \to s \to rs$.
* `Papers.arxiv_2011_08915.threeForwardSState`,
  `Papers.arxiv_2011_08915.threeForwardSState_p2_wins`,
  `Papers.arxiv_2011_08915.threeForwardSState_not_canForce`: counterexample at $n = 6, k = 5$
  entering Square $2$ at $r$ via $s$ rather than $r$, where Player 2 wins immediately via $r^{-1}$.

## Source correspondence

* Section 4.1 incomplete dicyclic presentation (`RelatorGames.tex:698`).
* Lemma 3.7 (`RelatorGames.tex:366-373`).

## Implementation notes

This module provides the formal counterexample witnesses and presentation repairs summarized in
`README.md` (`## Formalization Notes`), paired with the sharp repaired theorems
`three_forward_one_over_sr` and `three_forward_one_over_r` in `DihedralSquares.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2011_08915

/-! ### 1. Incomplete Dicyclic Presentation and Order-`8n` Cover -/

section DicyclicPresentationErratum

/-- The incomplete relator set `{a^(2n), x^4, x⁻¹ a x a}` on `Fin 2` (`0` for `a`, `1` for `x`)
stated in the paper's presentation of the dicyclic group. -/
def paperDicyclicRels (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  { (FreeGroup.of (0 : Fin 2)) ^ (2 * n),
    (FreeGroup.of (1 : Fin 2)) ^ 4,
    (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of (0 : Fin 2) *
      FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2) }

/-- Definitional unfolding of `paperDicyclicRels`. -/
lemma paperDicyclicRels_def (n : ℕ) :
    paperDicyclicRels n =
      { (FreeGroup.of (0 : Fin 2)) ^ (2 * n),
        (FreeGroup.of (1 : Fin 2)) ^ 4,
        (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of (0 : Fin 2) *
          FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2) } :=
  rfl

/-- The group presented by the paper's incomplete dicyclic relators `paperDicyclicRels n`. -/
abbrev PaperDicyclicGroup (n : ℕ) := PresentedGroup (paperDicyclicRels n)

/-- Parity inversion action of `Multiplicative (ZMod 4)` on `Multiplicative (ZMod (2 * n))`,
sending elements with odd exponent (such as `ofAdd 1`) to inversion `x ↦ x⁻¹`. -/
def dicyclicCoverHom (n : ℕ) :
    Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod (2 * n))) where
  toFun g :=
    if (Multiplicative.toAdd g).val % 2 = 0 then 1
    else MulEquiv.inv (Multiplicative (ZMod (2 * n)))
  map_one' := by simp
  map_mul' a b := by
    have hp : ∀ i j : ZMod 4,
        ((i + j).val % 2 = 0) ↔ (i.val % 2 = 0 ↔ j.val % 2 = 0) := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    ext x
    simp only [toAdd_mul, MulAut.mul_apply]
    have h := hp (Multiplicative.toAdd a) (Multiplicative.toAdd b)
    by_cases ha : (Multiplicative.toAdd a).val % 2 = 0 <;>
      by_cases hb : (Multiplicative.toAdd b).val % 2 = 0
    · have hab : (Multiplicative.toAdd a + Multiplicative.toAdd b).val % 2 = 0 :=
        h.mpr (iff_of_true ha hb)
      simp only [ha, hb, hab, ↓reduceIte, MulAut.one_apply]
    · have hab : (Multiplicative.toAdd a + Multiplicative.toAdd b).val % 2 ≠ 0 := by
        simpa [ha, hb] using h.not
      simp only [ha, hb, hab, ↓reduceIte, MulAut.one_apply, MulEquiv.inv_apply]
    · have hab : (Multiplicative.toAdd a + Multiplicative.toAdd b).val % 2 ≠ 0 := by
        simpa [ha, hb] using h.not
      simp only [ha, hb, hab, ↓reduceIte, MulAut.one_apply, MulEquiv.inv_apply]
    · have hab : (Multiplicative.toAdd a + Multiplicative.toAdd b).val % 2 = 0 :=
        h.mpr (iff_of_false ha hb)
      simp only [ha, hb, hab, ↓reduceIte, MulAut.one_apply, MulEquiv.inv_apply, inv_inv]

/-- Definitional unfolding of `dicyclicCoverHom`. -/
lemma dicyclicCoverHom_def (n : ℕ) (g : Multiplicative (ZMod 4)) :
    dicyclicCoverHom n g =
      if (Multiplicative.toAdd g).val % 2 = 0 then 1
      else MulEquiv.inv (Multiplicative (ZMod (2 * n))) :=
  rfl

/-- Evaluation formula for `dicyclicCoverHom`. -/
lemma dicyclicCoverHom_apply (n : ℕ) (g : Multiplicative (ZMod 4))
    (x : Multiplicative (ZMod (2 * n))) :
    dicyclicCoverHom n g x =
      if (Multiplicative.toAdd g).val % 2 = 0 then x else x⁻¹ := by
  rw [dicyclicCoverHom_def]
  split_ifs <;> rfl

/-- `dicyclicCoverHom n` sends `ofAdd 1` to inversion on `Multiplicative (ZMod (2 * n))`. -/
@[simp, grind =]
lemma dicyclicCoverHom_ofAdd_one (n : ℕ) (x : Multiplicative (ZMod (2 * n))) :
    dicyclicCoverHom n (Multiplicative.ofAdd 1) x = x⁻¹ := by
  rw [dicyclicCoverHom_apply, toAdd_ofAdd, ite_eq_right (by decide : (1 : ZMod 4).val % 2 ≠ 0)]

/-- The order-`8 * n` semidirect product `(ZMod (2 * n)) ⋊ (ZMod 4)` acting as a non-trivial
quotient of `PaperDicyclicGroup n`. -/
abbrev DicyclicCover (n : ℕ) :=
  SemidirectProduct (Multiplicative (ZMod (2 * n))) (Multiplicative (ZMod 4))
    (dicyclicCoverHom n)

/-- Canonical group homomorphism from `PaperDicyclicGroup n` onto the order-`8 * n` semidirect
product `DicyclicCover n`. -/
def paperDicyclicToCover (n : ℕ) : PaperDicyclicGroup n →* DicyclicCover n :=
  PresentedGroup.toGroup
    (f := fun
      | (0 : Fin 2) => SemidirectProduct.inl (Multiplicative.ofAdd 1)
      | (1 : Fin 2) => SemidirectProduct.inr (Multiplicative.ofAdd 1))
    (by
      intro r hr
      rw [paperDicyclicRels_def] at hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · simp only [map_pow, FreeGroup.lift_apply_of]
        rw [← map_pow]
        have hpow : (Multiplicative.ofAdd (1 : ZMod (2 * n))) ^ (2 * n) = 1 := by
          change Multiplicative.ofAdd ((2 * n) • (1 : ZMod (2 * n))) = 1
          rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
          rfl
        rw [hpow, map_one]
      · simp only [map_pow, FreeGroup.lift_apply_of]
        rw [← map_pow]
        have hpow : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 := by
          change Multiplicative.ofAdd ((4 : ℕ) • (1 : ZMod 4)) = 1
          rw [nsmul_eq_mul, mul_one]
          have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
          rw [h4]
          rfl
        rw [hpow, map_one]
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        have hconj :
            (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) : DicyclicCover n)⁻¹ *
              SemidirectProduct.inl (Multiplicative.ofAdd 1) *
              SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) =
            (SemidirectProduct.inl (Multiplicative.ofAdd 1) : DicyclicCover n)⁻¹ := by
          rw [← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut_inv,
            ← map_inv (dicyclicCoverHom n), dicyclicCoverHom_apply, toAdd_inv, toAdd_ofAdd,
            ite_eq_right (by decide : (-(1 : ZMod 4)).val % 2 ≠ 0), map_inv]
        rw [hconj, inv_mul_cancel])

/-- `paperDicyclicToCover n` maps generator `0` (`a`) to `inl (ofAdd 1)`. -/
@[simp, grind =]
lemma paperDicyclicToCover_of_zero (n : ℕ) :
    paperDicyclicToCover n (PresentedGroup.of (0 : Fin 2)) =
      SemidirectProduct.inl (Multiplicative.ofAdd 1) := by
  dsimp [paperDicyclicToCover]
  rw [PresentedGroup.toGroup.of]

/-- `paperDicyclicToCover n` maps generator `1` (`x`) to `inr (ofAdd 1)`. -/
@[simp, grind =]
lemma paperDicyclicToCover_of_one (n : ℕ) :
    paperDicyclicToCover n (PresentedGroup.of (1 : Fin 2)) =
      SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
  dsimp [paperDicyclicToCover]
  rw [PresentedGroup.toGroup.of]

private lemma zmod_intCast_surj (m : ℕ) (x : ZMod m) : ∃ k : ℤ, (k : ZMod m) = x := by
  cases m with
  | zero => exact ⟨x, rfl⟩
  | succ m' => exact ⟨(x.val : ℤ), by simp⟩

/-- `paperDicyclicToCover n` is surjective onto `DicyclicCover n`. -/
theorem paperDicyclicToCover_surjective (n : ℕ) :
    Function.Surjective (paperDicyclicToCover n) := by
  intro g
  obtain ⟨k, hk⟩ := zmod_intCast_surj (2 * n) (Multiplicative.toAdd g.left)
  let m : ℕ := (Multiplicative.toAdd g.right).val
  refine ⟨(PresentedGroup.of (0 : Fin 2)) ^ k * (PresentedGroup.of (1 : Fin 2)) ^ m, ?_⟩
  rw [map_mul, map_zpow, map_pow, paperDicyclicToCover_of_zero, paperDicyclicToCover_of_one]
  have hl : (Multiplicative.ofAdd (1 : ZMod (2 * n))) ^ k = g.left := by
    change Multiplicative.ofAdd (k • (1 : ZMod (2 * n))) = g.left
    rw [zsmul_eq_mul, mul_one, hk]
    rfl
  have hr : (Multiplicative.ofAdd (1 : ZMod 4)) ^ m = g.right := by
    change Multiplicative.ofAdd (m • (1 : ZMod 4)) = g.right
    rw [nsmul_eq_mul, mul_one]
    change Multiplicative.ofAdd (((Multiplicative.toAdd g.right).val : ZMod 4)) = g.right
    rw [ZMod.natCast_zmod_val]
    rfl
  rw [← map_zpow, hl, ← map_pow, hr, SemidirectProduct.inl_left_mul_inr_right]

/-- For `n ≥ 1`, `DicyclicCover n` has cardinality `8 * n`. -/
theorem natCard_dicyclicCover (n : ℕ) [NeZero n] :
    Nat.card (DicyclicCover n) = 8 * n := by
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  rw [SemidirectProduct.card]
  have h1 : Nat.card (Multiplicative (ZMod (2 * n))) = 2 * n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  have h2 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  rw [h1, h2]
  ring

/-- In `PaperDicyclicGroup n`, the relation `x^2 = a^n` fails to hold. -/
theorem paperDicyclicGroup_x_sq_ne_a_pow_n (n : ℕ) :
    (PresentedGroup.of (rels := paperDicyclicRels n) 1) ^ 2 ≠
      (PresentedGroup.of (rels := paperDicyclicRels n) 0) ^ n := by
  intro h
  have hcov := congrArg (paperDicyclicToCover n) h
  simp only [map_pow, paperDicyclicToCover_of_one, paperDicyclicToCover_of_zero] at hcov
  have hright := congrArg SemidirectProduct.rightHom hcov
  simp only [map_pow, SemidirectProduct.rightHom_inr, SemidirectProduct.rightHom_inl,
    one_pow] at hright
  have h2 : ((2 : ℕ) : ZMod 4) = 0 := by
    change Multiplicative.ofAdd ((2 : ℕ) • (1 : ZMod 4)) = Multiplicative.ofAdd 0 at hright
    have h' := Multiplicative.ofAdd.injective hright
    simpa [nsmul_eq_mul] using h'
  exact absurd h2 (by decide)

/-- For every `n ≥ 1`, `PaperDicyclicGroup n` is not isomorphic to `QuaternionGroup n`. -/
theorem isEmpty_paperDicyclicGroup_mulEquiv_quaternionGroup (n : ℕ) [NeZero n] :
    IsEmpty (PaperDicyclicGroup n ≃* QuaternionGroup n) := by
  refine ⟨fun e ↦ ?_⟩
  have hsurj :
      Function.Surjective ((paperDicyclicToCover n).comp e.symm.toMonoidHom) :=
    (paperDicyclicToCover_surjective n).comp e.symm.surjective
  have hle : Nat.card (DicyclicCover n) ≤ Nat.card (QuaternionGroup n) :=
    Nat.card_le_card_of_surjective _ hsurj
  rw [natCard_dicyclicCover n, Nat.card_eq_fintype_card, QuaternionGroup.card] at hle
  have hpos : 0 < n := NeZero.pos n
  omega

/-- Concrete `n = 2` witness: `PaperDicyclicGroup 2` is not isomorphic to `QuaternionGroup 2`. -/
theorem isEmpty_paperDicyclicGroup_two_mulEquiv_quaternionGroup_two :
    IsEmpty (PaperDicyclicGroup 2 ≃* QuaternionGroup 2) :=
  isEmpty_paperDicyclicGroup_mulEquiv_quaternionGroup 2

end DicyclicPresentationErratum

/-! ### 2. Repaired Dicyclic Presentation and Explicit Isomorphism -/

section RepairedDicyclicPresentation

/-- The sharp repaired dicyclic relator set obtained by adjoining `x^2 * (a^n)⁻¹` to
`paperDicyclicRels n`. -/
def repairedDicyclicRels (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  insert ((FreeGroup.of (1 : Fin 2)) ^ 2 * ((FreeGroup.of (0 : Fin 2)) ^ n)⁻¹)
    (paperDicyclicRels n)

/-- Definitional unfolding of `repairedDicyclicRels`. -/
lemma repairedDicyclicRels_def (n : ℕ) :
    repairedDicyclicRels n =
      insert ((FreeGroup.of (1 : Fin 2)) ^ 2 * ((FreeGroup.of (0 : Fin 2)) ^ n)⁻¹)
        (paperDicyclicRels n) :=
  rfl

/-- Explicit isomorphism between the repaired presentation `PresentedGroup (repairedDicyclicRels n)`
and `QuaternionGroup n` for all `n ≥ 1`. -/
def repairedDicyclicGroupEquiv (n : ℕ) [NeZero n] :
    PresentedGroup (repairedDicyclicRels n) ≃* QuaternionGroup n :=
  let fwd : PresentedGroup (repairedDicyclicRels n) →* QuaternionGroup n :=
    PresentedGroup.toGroup
      (f := fun
        | (0 : Fin 2) => aGen n
        | (1 : Fin 2) => xGen n)
      (by
        intro r hr
        rw [repairedDicyclicRels_def, paperDicyclicRels_def] at hr
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, xGen_sq, aGen_pow,
            mul_inv_cancel]
        · simp only [map_pow, FreeGroup.lift_apply_of, aGen_pow_two_mul]
        · simp only [map_pow, FreeGroup.lift_apply_of, xGen_pow_four]
        · simp only [map_mul, map_inv, FreeGroup.lift_apply_of,
            xGen_inv_mul_aGen_mul_xGen_mul_aGen])
  let bwd : QuaternionGroup n →* PresentedGroup (repairedDicyclicRels n) :=
    { toFun := fun
        | QuaternionGroup.a k => (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ k.val
        | QuaternionGroup.xa k =>
            PresentedGroup.of (rels := repairedDicyclicRels n) 1 *
              (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ k.val
      map_one' := by
        change (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^
          (0 : ZMod (2 * n)).val = 1
        simp
      map_mul' := by
        intro g h
        have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
        have ha2n : (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ (2 * n) = 1 := by
          have hr : (FreeGroup.of (0 : Fin 2)) ^ (2 * n) ∈ repairedDicyclicRels n := by
            rw [repairedDicyclicRels_def, paperDicyclicRels_def]
            simp
          have hrel := PresentedGroup.one_of_mem hr
          rw [map_pow] at hrel
          exact hrel
        have hx2 :
            (PresentedGroup.of (rels := repairedDicyclicRels n) 1) ^ 2 =
              (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ n := by
          have hr : (FreeGroup.of (1 : Fin 2)) ^ 2 * ((FreeGroup.of (0 : Fin 2)) ^ n)⁻¹ ∈
              repairedDicyclicRels n := by
            rw [repairedDicyclicRels_def]
            simp
          have hrel := PresentedGroup.one_of_mem hr
          simp only [PresentedGroup.mk, map_mul, map_pow, map_inv] at hrel
          exact eq_of_mul_inv_eq_one hrel
        have hax :
            PresentedGroup.of (rels := repairedDicyclicRels n) 0 *
                PresentedGroup.of (rels := repairedDicyclicRels n) 1 =
              PresentedGroup.of (rels := repairedDicyclicRels n) 1 *
                (PresentedGroup.of (rels := repairedDicyclicRels n) 0)⁻¹ := by
          have hr : (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of (0 : Fin 2) *
              FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2) ∈
              repairedDicyclicRels n := by
            rw [repairedDicyclicRels_def, paperDicyclicRels_def]
            simp
          have hrel := PresentedGroup.one_of_mem hr
          simp only [PresentedGroup.mk, map_mul, map_inv] at hrel
          change (PresentedGroup.of (rels := repairedDicyclicRels n) 1)⁻¹ *
            PresentedGroup.of (rels := repairedDicyclicRels n) 0 *
            PresentedGroup.of (rels := repairedDicyclicRels n) 1 *
            PresentedGroup.of (rels := repairedDicyclicRels n) 0 = 1 at hrel
          have hconj := eq_inv_of_mul_eq_one_left hrel
          calc
            PresentedGroup.of (rels := repairedDicyclicRels n) 0 *
                PresentedGroup.of (rels := repairedDicyclicRels n) 1
                = PresentedGroup.of 1 *
                    ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 1) := by
                  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
            _ = PresentedGroup.of (rels := repairedDicyclicRels n) 1 *
                  (PresentedGroup.of (rels := repairedDicyclicRels n) 0)⁻¹ := by
                  rw [hconj]
        have hapow_x : ∀ k : ℕ,
            (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ k *
                PresentedGroup.of (rels := repairedDicyclicRels n) 1 =
              PresentedGroup.of (rels := repairedDicyclicRels n) 1 *
                ((PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ k)⁻¹ := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
              calc
                (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ (k + 1) *
                    PresentedGroup.of (rels := repairedDicyclicRels n) 1
                    = PresentedGroup.of 0 ^ k * (PresentedGroup.of 0 * PresentedGroup.of 1) := by
                      rw [pow_succ, mul_assoc]
                _ = PresentedGroup.of 0 ^ k * (PresentedGroup.of 1 * (PresentedGroup.of 0)⁻¹) := by
                      rw [hax]
                _ = (PresentedGroup.of 0 ^ k * PresentedGroup.of 1) * (PresentedGroup.of 0)⁻¹ := by
                      rw [mul_assoc]
                _ = PresentedGroup.of 1 *
                      ((PresentedGroup.of 0 ^ k)⁻¹ * (PresentedGroup.of 0)⁻¹) := by
                      rw [ih, mul_assoc]
                _ = PresentedGroup.of 1 * (PresentedGroup.of 0 ^ (k + 1))⁻¹ := by
                      rw [← mul_inv_rev, ← pow_succ']
        have hmod : ∀ m : ℕ,
            (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ m =
              (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ (m % (2 * n)) := by
          intro m
          conv_lhs => rw [← Nat.div_add_mod m (2 * n)]
          rw [pow_add, pow_mul, ha2n, one_pow, one_mul]
        have hadd : ∀ i j : ZMod (2 * n),
            (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ (i + j).val =
              (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ i.val *
                (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ j.val := by
          intro i j
          rw [ZMod.val_add, ← hmod, pow_add]
        have hneg : ∀ i : ZMod (2 * n),
            (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ (-i).val =
              ((PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ i.val)⁻¹ := by
          intro i
          apply eq_inv_of_mul_eq_one_right
          rw [← hadd, add_neg_cancel]
          simp
        rcases g with i | i <;> rcases h with j | j
        · simp only [QuaternionGroup.a_mul_a, hadd]
        · simp only [QuaternionGroup.a_mul_xa]
          calc
            PresentedGroup.of (rels := repairedDicyclicRels n) 1 *
                (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ (j - i).val
                = PresentedGroup.of 1 *
                    (((PresentedGroup.of 0) ^ i.val)⁻¹ * (PresentedGroup.of 0) ^ j.val) := by
                  rw [← hneg, ← hadd, neg_add_eq_sub]
            _ = ((PresentedGroup.of 0) ^ i.val * PresentedGroup.of 1) *
                  (PresentedGroup.of 0) ^ j.val := by
                  rw [hapow_x, mul_assoc]
            _ = (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ i.val *
                  (PresentedGroup.of (rels := repairedDicyclicRels n) 1 *
                    (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ j.val) := by
                  rw [mul_assoc]
        · simp only [QuaternionGroup.xa_mul_a, mul_assoc, hadd]
        · simp only [QuaternionGroup.xa_mul_xa]
          have hn_lt : n < 2 * n := by
            have hpos : 0 < n := NeZero.pos n
            omega
          have hn_val : (n : ZMod (2 * n)).val = n := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn_lt]
          calc
            (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^
                ((n : ZMod (2 * n)) + j - i).val
                = (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^
                      (n : ZMod (2 * n)).val *
                    (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ (j - i).val := by
                  rw [← hadd, add_sub_assoc]
            _ = (PresentedGroup.of 1 * PresentedGroup.of 1) *
                  (((PresentedGroup.of 0) ^ i.val)⁻¹ * (PresentedGroup.of 0) ^ j.val) := by
                  rw [← sq, hx2, hn_val, ← hneg, ← hadd, neg_add_eq_sub]
            _ = PresentedGroup.of 1 * ((PresentedGroup.of 0) ^ i.val * PresentedGroup.of 1) *
                  (PresentedGroup.of 0) ^ j.val := by
                  rw [hapow_x]
                  simp only [mul_assoc]
            _ = (PresentedGroup.of (rels := repairedDicyclicRels n) 1 *
                    (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ i.val) *
                  (PresentedGroup.of (rels := repairedDicyclicRels n) 1 *
                    (PresentedGroup.of (rels := repairedDicyclicRels n) 0) ^ j.val) := by
                  simp only [mul_assoc] }
  MonoidHom.toMulEquiv fwd bwd
    (by
      apply PresentedGroup.ext
      intro i
      fin_cases i
      · have h1_lt : 1 < 2 * n := by
          have hpos : 0 < n := NeZero.pos n
          omega
        have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
        have h1_val : (1 : ZMod (2 * n)).val = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt]
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd,
          PresentedGroup.toGroup.of, aGen_def, bwd, MonoidHom.coe_mk, OneHom.coe_mk, h1_val,
          pow_one]
        rfl
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd,
          PresentedGroup.toGroup.of, xGen_def, bwd, MonoidHom.coe_mk, OneHom.coe_mk,
          ZMod.val_zero, pow_zero, mul_one]
        rfl)
    (by
      ext q
      cases q with
      | a k =>
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, bwd, MonoidHom.coe_mk,
            OneHom.coe_mk, map_pow, fwd, PresentedGroup.toGroup.of, aGen_pow,
            ZMod.natCast_zmod_val]
      | xa k =>
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, bwd, MonoidHom.coe_mk,
            OneHom.coe_mk, map_mul, map_pow, fwd, PresentedGroup.toGroup.of, aGen_pow,
            ZMod.natCast_zmod_val, xGen_def, QuaternionGroup.xa_mul_a, zero_add])

/-- `repairedDicyclicGroupEquiv n` sends generator `0` (`a`) to `aGen n`. -/
@[simp, grind =]
lemma repairedDicyclicGroupEquiv_of_zero (n : ℕ) [NeZero n] :
    repairedDicyclicGroupEquiv n (PresentedGroup.of (0 : Fin 2)) = aGen n := by
  dsimp [repairedDicyclicGroupEquiv]
  rw [MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of]

/-- `repairedDicyclicGroupEquiv n` sends generator `1` (`x`) to `xGen n`. -/
@[simp, grind =]
lemma repairedDicyclicGroupEquiv_of_one (n : ℕ) [NeZero n] :
    repairedDicyclicGroupEquiv n (PresentedGroup.of (1 : Fin 2)) = xGen n := by
  dsimp [repairedDicyclicGroupEquiv]
  rw [MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of]

end RepairedDicyclicPresentation

/-! ### 3. Counterexamples to the Unguarded Statement of Lemma 3.7 -/

section ThreeForwardOneOverErratum

private lemma not_entersSquare_of_mem_traversedEdges {n i : ℕ} {g : DihedralGroup n}
    {prev : RelatorState (DihedralGroup n)} {s : DihedralGroup n}
    {e : Sym2 (DihedralGroup n)} (he : e ∈ traversedEdges prev) (hesq : e ∈ squareEdges n i) :
    ¬ entersSquare n i g (prev.step s) := by
  rintro ⟨prev', _, hstep, _, _, _, hprev_edges⟩
  have hp : prev' = prev := by
    have hms := congrArg RelatorState.moves hstep
    simp only [RelatorState.step_moves, List.cons.injEq] at hms
    exact RelatorState.ext hms.2.symm
  subst hp
  exact hprev_edges e he hesq

private lemma not_entersSquare_of_word_ne {n i : ℕ} {g : DihedralGroup n}
    {st : RelatorState (DihedralGroup n)} (hne : st.word ≠ g) :
    ¬ entersSquare n i g st := by
  rintro ⟨_, _, _, _, hword, _, _⟩
  exact hne hword

private lemma dihedral_legal_of_last_r_one' {n : ℕ} (hn : 3 ≤ n)
    {st : RelatorState (DihedralGroup n)} (hlast : st.lastMove = some (DihedralGroup.r 1))
    {s : DihedralGroup n} :
    st.IsLegalMove (dihedralGenSet n) s ↔ s = DihedralGroup.r 1 ∨ s = DihedralGroup.sr 0 := by
  simpa [ladderStep_def] using
    dihedral_legal_of_last_ladderStep hn false (by simpa [ladderStep_def] using hlast)

/-- Counterexample state (`n = 5, k = 5`) for the unguarded statement of Lemma 3.7:
play proceeds `e → s → r s` (`sr (-1)`), entering Square `2` (`k - 3`) at `r^{5-4} s`
via `r⁻¹` with every move in Square `1`. -/
def threeForwardK5State : RelatorState (DihedralGroup 5) :=
  ((initialState (DihedralGroup 5)).step (DihedralGroup.sr 0)).step (DihedralGroup.r (-1))

/-- `threeForwardK5State` is repeat-free. -/
theorem threeForwardK5State_isNoRepeat : threeForwardK5State.IsNoRepeat := by
  dsimp only [threeForwardK5State]
  refine RelatorState.isNoRepeat_step_iff.mpr ⟨?_,
    RelatorState.isNoRepeat_step_iff.mpr ⟨?_, RelatorState.isNoRepeat_initial⟩⟩
  · simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
      one_mul, RelatorState.visited_step, RelatorState.visited_initial, List.mem_cons,
      List.not_mem_nil, or_false]
    rw [DihedralGroup.one_def]
    decide
  · simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    rw [DihedralGroup.one_def]
    decide

/-- `threeForwardK5State` occurs at turn `2` (Player 2 just moved). -/
theorem threeForwardK5State_turn : threeForwardK5State.turn = 2 := rfl

/-- `threeForwardK5State` ends with `r⁻¹`. -/
theorem threeForwardK5State_lastMove :
    threeForwardK5State.lastMove = some (DihedralGroup.r (-1)) := rfl

/-- Both moves forming `threeForwardK5State` are legal moves of `REL(D_5, {r, s})`. -/
theorem threeForwardK5State_legal :
    (initialState (DihedralGroup 5)).IsLegalMove (dihedralGenSet 5) (DihedralGroup.sr 0) ∧
      ((initialState (DihedralGroup 5)).step (DihedralGroup.sr 0)).IsLegalMove
        (dihedralGenSet 5) (DihedralGroup.r (-1)) := by
  refine ⟨?_, ?_⟩
  · simp [RelatorState.isLegalMove_initial_iff]
  · rw [dihedral_legal_of_last_sr_zero rfl]
    exact Or.inr rfl

/-- All edges traversed in `threeForwardK5State` lie in Square `1` (`1 ≤ 1 ≤ 5 - 3`). -/
theorem threeForwardK5State_edges :
    ∀ e ∈ traversedEdges threeForwardK5State, ∃ i, 1 ≤ i ∧ i ≤ 5 - 3 ∧ e ∈ squareEdges 5 i := by
  intro e he
  dsimp only [threeForwardK5State] at he
  simp only [traversedEdges_step, traversedEdges_initial, RelatorState.word_step,
    RelatorState.word_initial, one_mul, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨1, le_rfl, by omega, ?_⟩
    rw [mem_squareEdges]
    decide
  · refine ⟨1, le_rfl, by omega, ?_⟩
    rw [DihedralGroup.one_def, mem_squareEdges]
    decide

/-- `threeForwardK5State` enters Square `2` (`k - 3`) at `r^{5-4} s` (`sr (-1)`). -/
theorem threeForwardK5State_enters :
    entersSquare 5 (5 - 3) (DihedralGroup.sr (-((5 - 4 : ℕ) : ZMod 5))) threeForwardK5State := by
  refine ⟨(initialState (DihedralGroup 5)).step (DihedralGroup.sr 0), DihedralGroup.r (-1), rfl,
    threeForwardK5State_legal.2, ?_, ?_, ?_⟩
  · simp [threeForwardK5State]
  · rw [mem_squareVertices]
    decide
  · intro e he
    simp only [traversedEdges_step, traversedEdges_initial, RelatorState.word_initial, one_mul,
      List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    rw [DihedralGroup.one_def, mem_squareEdges]
    decide

/-- The opening edge `{e, s}` of `threeForwardK5State` lies in both Square `1` and Square `5`. -/
theorem threeForwardK5State_sharedEdge :
    s((1 : DihedralGroup 5), DihedralGroup.sr 0) ∈ traversedEdges threeForwardK5State ∧
      s((1 : DihedralGroup 5), DihedralGroup.sr 0) ∈ squareEdges 5 5 := by
  constructor
  · dsimp only [threeForwardK5State]
    simp [traversedEdges_step]
  · rw [DihedralGroup.one_def, mem_squareEdges]
    decide

/-- From `threeForwardK5State`, Player 1 (to move on turn `3`) has a forced win in
`REL(D_5, {r, s})`. -/
theorem threeForwardK5State_p1_wins :
    currentWinsREL (dihedralGenSet 5) threeForwardK5State := by
  set st0 := threeForwardK5State
  set st1 := st0.step (DihedralGroup.r (-1))
  have hno0 : st0.IsNoRepeat := threeForwardK5State_isNoRepeat
  have hleg0 : st0.IsLegalMove (dihedralGenSet 5) (DihedralGroup.r (-1)) := by
    rw [dihedral_legal_of_last_r_neg_one (by decide) rfl]
    exact Or.inl rfl
  have hnotrel0 : ¬ st0.IsRelatorMove (DihedralGroup.r (-1)) := by
    dsimp only [st0, threeForwardK5State]
    simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
      one_mul, RelatorState.visited_step, RelatorState.visited_initial, List.mem_cons,
      List.not_mem_nil, or_false]
    rw [DihedralGroup.one_def]
    decide
  have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel0, hno0⟩
  rw [currentWinsREL_iff hno0]
  refine ⟨DihedralGroup.r (-1), hleg0, Or.inr ?_⟩
  rw [currentWinsREL_iff hno1]
  rintro ⟨s2, hs2_leg, hs2_win⟩
  rw [dihedral_legal_of_last_r_neg_one (by decide) rfl] at hs2_leg
  rcases hs2_leg with rfl | rfl
  · have hnotrel1 : ¬ st1.IsRelatorMove (DihedralGroup.r (-1)) := by
      dsimp only [st1, st0, threeForwardK5State]
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
        one_mul, RelatorState.visited_step, RelatorState.visited_initial, List.mem_cons,
        List.not_mem_nil, or_false]
      rw [DihedralGroup.one_def]
      decide
    set st2 := st1.step (DihedralGroup.r (-1))
    have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel1, hno1⟩
    have hleg2 : st2.IsLegalMove (dihedralGenSet 5) (DihedralGroup.sr 0) := by
      rw [dihedral_legal_of_last_r_neg_one (by decide) rfl]
      exact Or.inr rfl
    have hnotrel2 : ¬ st2.IsRelatorMove (DihedralGroup.sr 0) := by
      dsimp only [st2, st1, st0, threeForwardK5State]
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
        one_mul, RelatorState.visited_step, RelatorState.visited_initial, List.mem_cons,
        List.not_mem_nil, or_false]
      rw [DihedralGroup.one_def]
      decide
    set st3 := st2.step (DihedralGroup.sr 0)
    have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2, hno2⟩
    apply hs2_win.resolve_left hnotrel1
    rw [currentWinsREL_iff hno2]
    refine ⟨DihedralGroup.sr 0, hleg2, Or.inr ?_⟩
    rw [currentWinsREL_iff hno3]
    rintro ⟨s4, hs4_leg, hs4_win⟩
    rw [dihedral_legal_of_last_sr_zero rfl] at hs4_leg
    rcases hs4_leg with rfl | rfl
    · have hnotrel3 : ¬ st3.IsRelatorMove (DihedralGroup.r 1) := by
        dsimp only [st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      set st4 := st3.step (DihedralGroup.r 1)
      have hno4 : st4.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel3, hno3⟩
      have hleg4 : st4.IsLegalMove (dihedralGenSet 5) (DihedralGroup.r 1) := by
        rw [dihedral_legal_of_last_r_one' (by decide) rfl]
        exact Or.inl rfl
      have hrel4 : st4.IsRelatorMove (DihedralGroup.r 1) := by
        dsimp only [st4, st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      exact hs4_win.resolve_left hnotrel3 ((currentWinsREL_iff hno4).mpr
        ⟨DihedralGroup.r 1, hleg4, Or.inl hrel4⟩)
    · have hnotrel3 : ¬ st3.IsRelatorMove (DihedralGroup.r (-1)) := by
        dsimp only [st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      set st4 := st3.step (DihedralGroup.r (-1))
      have hno4 : st4.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel3, hno3⟩
      have hleg4 : st4.IsLegalMove (dihedralGenSet 5) (DihedralGroup.sr 0) := by
        rw [dihedral_legal_of_last_r_neg_one (by decide) rfl]
        exact Or.inr rfl
      have hrel4 : st4.IsRelatorMove (DihedralGroup.sr 0) := by
        dsimp only [st4, st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      exact hs4_win.resolve_left hnotrel3 ((currentWinsREL_iff hno4).mpr
        ⟨DihedralGroup.sr 0, hleg4, Or.inl hrel4⟩)
  · have hnotrel1 : ¬ st1.IsRelatorMove (DihedralGroup.sr 0) := by
      dsimp only [st1, st0, threeForwardK5State]
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
        one_mul, RelatorState.visited_step, RelatorState.visited_initial, List.mem_cons,
        List.not_mem_nil, or_false]
      rw [DihedralGroup.one_def]
      decide
    set st2 := st1.step (DihedralGroup.sr 0)
    have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel1, hno1⟩
    have hleg2 : st2.IsLegalMove (dihedralGenSet 5) (DihedralGroup.r 1) := by
      rw [dihedral_legal_of_last_sr_zero rfl]
      exact Or.inl rfl
    have hnotrel2 : ¬ st2.IsRelatorMove (DihedralGroup.r 1) := by
      dsimp only [st2, st1, st0, threeForwardK5State]
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
        one_mul, RelatorState.visited_step, RelatorState.visited_initial, List.mem_cons,
        List.not_mem_nil, or_false]
      rw [DihedralGroup.one_def]
      decide
    set st3 := st2.step (DihedralGroup.r 1)
    have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2, hno2⟩
    apply hs2_win.resolve_left hnotrel1
    rw [currentWinsREL_iff hno2]
    refine ⟨DihedralGroup.r 1, hleg2, Or.inr ?_⟩
    rw [currentWinsREL_iff hno3]
    rintro ⟨s4, hs4_leg, hs4_win⟩
    rw [dihedral_legal_of_last_r_one' (by decide) rfl] at hs4_leg
    rcases hs4_leg with rfl | rfl
    · have hnotrel3 : ¬ st3.IsRelatorMove (DihedralGroup.r 1) := by
        dsimp only [st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      set st4 := st3.step (DihedralGroup.r 1)
      have hno4 : st4.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel3, hno3⟩
      have hleg4 : st4.IsLegalMove (dihedralGenSet 5) (DihedralGroup.r 1) := by
        rw [dihedral_legal_of_last_r_one' (by decide) rfl]
        exact Or.inl rfl
      have hrel4 : st4.IsRelatorMove (DihedralGroup.r 1) := by
        dsimp only [st4, st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      exact hs4_win.resolve_left hnotrel3 ((currentWinsREL_iff hno4).mpr
        ⟨DihedralGroup.r 1, hleg4, Or.inl hrel4⟩)
    · have hnotrel3 : ¬ st3.IsRelatorMove (DihedralGroup.sr 0) := by
        dsimp only [st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      set st4 := st3.step (DihedralGroup.sr 0)
      have hno4 : st4.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel3, hno3⟩
      have hleg4 : st4.IsLegalMove (dihedralGenSet 5) (DihedralGroup.r 1) := by
        rw [dihedral_legal_of_last_sr_zero rfl]
        exact Or.inl rfl
      have hrel4 : st4.IsRelatorMove (DihedralGroup.r 1) := by
        dsimp only [st4, st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      exact hs4_win.resolve_left hnotrel3 ((currentWinsREL_iff hno4).mpr
        ⟨DihedralGroup.r 1, hleg4, Or.inl hrel4⟩)

/-- Counterexample to the unguarded `k ≤ n` statement of Lemma 3.7: from
`threeForwardK5State` (`n = k = 5`), Player 2 satisfies every literal hypothesis of
`three_forward_one_over_sr` (including `lastMove = some (r (-1))`) except `hk_edge`, yet cannot
force either winning `REL(D_5, {r, s})` or entering Square `5` at `r^4`. -/
theorem threeForwardK5State_not_canForce :
    ¬ CanForceREL (dihedralGenSet 5) 1
      (fun st' ↦ entersSquare 5 5 (DihedralGroup.r ((5 - 1 : ℕ) : ZMod 5)) st')
      threeForwardK5State := by
  intro hforce
  set st0 := threeForwardK5State
  set st1 := st0.step (DihedralGroup.r (-1))
  have hno0 : st0.IsNoRepeat := threeForwardK5State_isNoRepeat
  have hshared := threeForwardK5State_sharedEdge
  have hng0 : ¬ entersSquare 5 5 (DihedralGroup.r ((5 - 1 : ℕ) : ZMod 5)) st0 :=
    not_entersSquare_of_word_ne (by simp [st0, threeForwardK5State])
  rw [canForceREL_iff hno0] at hforce
  have hplay0 := hforce.resolve_left hng0
  simp only [show st0.turn % 2 ≠ (1 : Fin 2).val by decide, ↓reduceIte] at hplay0
  have hleg0 : st0.IsLegalMove (dihedralGenSet 5) (DihedralGroup.r (-1)) := by
    rw [dihedral_legal_of_last_r_neg_one (by decide) rfl]
    exact Or.inl rfl
  obtain ⟨hnotrel0, hforce1⟩ := hplay0 (DihedralGroup.r (-1)) hleg0
  have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel0, hno0⟩
  have hng1 : ¬ entersSquare 5 5 (DihedralGroup.r ((5 - 1 : ℕ) : ZMod 5)) st1 :=
    not_entersSquare_of_word_ne (by
      simp [st1, st0, threeForwardK5State, DihedralGroup.sr_mul_r])
  rw [canForceREL_iff hno1] at hforce1
  have hplay1 := hforce1.resolve_left hng1
  simp only [show st1.turn % 2 = (1 : Fin 2).val by decide, ↓reduceIte] at hplay1
  obtain ⟨s2, hs2_leg, hs2_win⟩ := hplay1
  rw [dihedral_legal_of_last_r_neg_one (by decide) rfl] at hs2_leg
  rcases hs2_leg with rfl | rfl
  · have hnotrel1 : ¬ st1.IsRelatorMove (DihedralGroup.r (-1)) := by
      dsimp only [st1, st0, threeForwardK5State]
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
        one_mul, RelatorState.visited_step, RelatorState.visited_initial, List.mem_cons,
        List.not_mem_nil, or_false]
      rw [DihedralGroup.one_def]
      decide
    have hforce2 := hs2_win.resolve_left hnotrel1
    set st2 := st1.step (DihedralGroup.r (-1))
    have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel1, hno1⟩
    have hng2 : ¬ entersSquare 5 5 (DihedralGroup.r ((5 - 1 : ℕ) : ZMod 5)) st2 :=
      not_entersSquare_of_word_ne (by
        simp [st2, st1, st0, threeForwardK5State, DihedralGroup.sr_mul_r])
    rw [canForceREL_iff hno2] at hforce2
    have hplay2 := hforce2.resolve_left hng2
    simp only [show st2.turn % 2 ≠ (1 : Fin 2).val by decide, ↓reduceIte] at hplay2
    have hleg2 : st2.IsLegalMove (dihedralGenSet 5) (DihedralGroup.sr 0) := by
      rw [dihedral_legal_of_last_r_neg_one (by decide) rfl]
      exact Or.inr rfl
    obtain ⟨hnotrel2, hforce3⟩ := hplay2 (DihedralGroup.sr 0) hleg2
    set st3 := st2.step (DihedralGroup.sr 0)
    have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2, hno2⟩
    have hng3 : ¬ entersSquare 5 5 (DihedralGroup.r ((5 - 1 : ℕ) : ZMod 5)) st3 :=
      not_entersSquare_of_word_ne (by decide)
    rw [canForceREL_iff hno3] at hforce3
    have hplay3 := hforce3.resolve_left hng3
    simp only [show st3.turn % 2 = (1 : Fin 2).val by decide, ↓reduceIte] at hplay3
    obtain ⟨s4, hs4_leg, hs4_win⟩ := hplay3
    rw [dihedral_legal_of_last_sr_zero rfl] at hs4_leg
    rcases hs4_leg with rfl | rfl
    · have hnotrel3 : ¬ st3.IsRelatorMove (DihedralGroup.r 1) := by
        dsimp only [st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      have hforce4 := hs4_win.resolve_left hnotrel3
      set st4 := st3.step (DihedralGroup.r 1)
      have hno4 : st4.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel3, hno3⟩
      have hmem4 : s((1 : DihedralGroup 5), DihedralGroup.sr 0) ∈ traversedEdges st3 := by
        dsimp only [st3, st2, st1]
        rw [traversedEdges_step, traversedEdges_step, traversedEdges_step]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hshared.1))
      have hng4 : ¬ entersSquare 5 5 (DihedralGroup.r ((5 - 1 : ℕ) : ZMod 5)) st4 :=
        not_entersSquare_of_mem_traversedEdges hmem4 hshared.2
      rw [canForceREL_iff hno4] at hforce4
      have hplay4 := hforce4.resolve_left hng4
      simp only [show st4.turn % 2 ≠ (1 : Fin 2).val by decide, ↓reduceIte] at hplay4
      have hleg4 : st4.IsLegalMove (dihedralGenSet 5) (DihedralGroup.r 1) := by
        rw [dihedral_legal_of_last_r_one' (by decide) rfl]
        exact Or.inl rfl
      have hrel4 : st4.IsRelatorMove (DihedralGroup.r 1) := by
        dsimp only [st4, st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      exact (hplay4 (DihedralGroup.r 1) hleg4).1 hrel4
    · have hnotrel3 : ¬ st3.IsRelatorMove (DihedralGroup.r (-1)) := by
        dsimp only [st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      have hforce4 := hs4_win.resolve_left hnotrel3
      set st4 := st3.step (DihedralGroup.r (-1))
      have hno4 : st4.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel3, hno3⟩
      have hng4 : ¬ entersSquare 5 5 (DihedralGroup.r ((5 - 1 : ℕ) : ZMod 5)) st4 :=
        not_entersSquare_of_word_ne (by decide)
      rw [canForceREL_iff hno4] at hforce4
      have hplay4 := hforce4.resolve_left hng4
      simp only [show st4.turn % 2 ≠ (1 : Fin 2).val by decide, ↓reduceIte] at hplay4
      have hleg4 : st4.IsLegalMove (dihedralGenSet 5) (DihedralGroup.sr 0) := by
        rw [dihedral_legal_of_last_r_neg_one (by decide) rfl]
        exact Or.inr rfl
      have hrel4 : st4.IsRelatorMove (DihedralGroup.sr 0) := by
        dsimp only [st4, st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      exact (hplay4 (DihedralGroup.sr 0) hleg4).1 hrel4
  · have hnotrel1 : ¬ st1.IsRelatorMove (DihedralGroup.sr 0) := by
      dsimp only [st1, st0, threeForwardK5State]
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
        one_mul, RelatorState.visited_step, RelatorState.visited_initial, List.mem_cons,
        List.not_mem_nil, or_false]
      rw [DihedralGroup.one_def]
      decide
    have hforce2 := hs2_win.resolve_left hnotrel1
    set st2 := st1.step (DihedralGroup.sr 0)
    have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel1, hno1⟩
    have hng2 : ¬ entersSquare 5 5 (DihedralGroup.r ((5 - 1 : ℕ) : ZMod 5)) st2 :=
      not_entersSquare_of_word_ne (by decide)
    rw [canForceREL_iff hno2] at hforce2
    have hplay2 := hforce2.resolve_left hng2
    simp only [show st2.turn % 2 ≠ (1 : Fin 2).val by decide, ↓reduceIte] at hplay2
    have hleg2 : st2.IsLegalMove (dihedralGenSet 5) (DihedralGroup.r 1) := by
      rw [dihedral_legal_of_last_sr_zero rfl]
      exact Or.inl rfl
    obtain ⟨hnotrel2, hforce3⟩ := hplay2 (DihedralGroup.r 1) hleg2
    set st3 := st2.step (DihedralGroup.r 1)
    have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2, hno2⟩
    have hng3 : ¬ entersSquare 5 5 (DihedralGroup.r ((5 - 1 : ℕ) : ZMod 5)) st3 :=
      not_entersSquare_of_word_ne (by decide)
    rw [canForceREL_iff hno3] at hforce3
    have hplay3 := hforce3.resolve_left hng3
    simp only [show st3.turn % 2 = (1 : Fin 2).val by decide, ↓reduceIte] at hplay3
    obtain ⟨s4, hs4_leg, hs4_win⟩ := hplay3
    rw [dihedral_legal_of_last_r_one' (by decide) rfl] at hs4_leg
    rcases hs4_leg with rfl | rfl
    · have hnotrel3 : ¬ st3.IsRelatorMove (DihedralGroup.r 1) := by
        dsimp only [st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      have hforce4 := hs4_win.resolve_left hnotrel3
      set st4 := st3.step (DihedralGroup.r 1)
      have hno4 : st4.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel3, hno3⟩
      have hmem4 : s((1 : DihedralGroup 5), DihedralGroup.sr 0) ∈ traversedEdges st3 := by
        dsimp only [st3, st2, st1]
        rw [traversedEdges_step, traversedEdges_step, traversedEdges_step]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hshared.1))
      have hng4 : ¬ entersSquare 5 5 (DihedralGroup.r ((5 - 1 : ℕ) : ZMod 5)) st4 :=
        not_entersSquare_of_mem_traversedEdges hmem4 hshared.2
      rw [canForceREL_iff hno4] at hforce4
      have hplay4 := hforce4.resolve_left hng4
      simp only [show st4.turn % 2 ≠ (1 : Fin 2).val by decide, ↓reduceIte] at hplay4
      have hleg4 : st4.IsLegalMove (dihedralGenSet 5) (DihedralGroup.r 1) := by
        rw [dihedral_legal_of_last_r_one' (by decide) rfl]
        exact Or.inl rfl
      have hrel4 : st4.IsRelatorMove (DihedralGroup.r 1) := by
        dsimp only [st4, st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      exact (hplay4 (DihedralGroup.r 1) hleg4).1 hrel4
    · have hnotrel3 : ¬ st3.IsRelatorMove (DihedralGroup.sr 0) := by
        dsimp only [st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      have hforce4 := hs4_win.resolve_left hnotrel3
      set st4 := st3.step (DihedralGroup.sr 0)
      have hno4 : st4.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel3, hno3⟩
      have hng4 : ¬ entersSquare 5 5 (DihedralGroup.r ((5 - 1 : ℕ) : ZMod 5)) st4 :=
        not_entersSquare_of_word_ne (by
          simp [st4, st3, st2, st1, st0, threeForwardK5State, DihedralGroup.sr_mul_r,
            DihedralGroup.sr_mul_sr])
      rw [canForceREL_iff hno4] at hforce4
      have hplay4 := hforce4.resolve_left hng4
      simp only [show st4.turn % 2 ≠ (1 : Fin 2).val by decide, ↓reduceIte] at hplay4
      have hleg4 : st4.IsLegalMove (dihedralGenSet 5) (DihedralGroup.r 1) := by
        rw [dihedral_legal_of_last_sr_zero rfl]
        exact Or.inl rfl
      have hrel4 : st4.IsRelatorMove (DihedralGroup.r 1) := by
        dsimp only [st4, st3, st2, st1, st0, threeForwardK5State]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
        rw [DihedralGroup.one_def]
        decide
      exact (hplay4 (DihedralGroup.r 1) hleg4).1 hrel4

/-- Counterexample state (`n = 6, k = 5`, `k < n`) for the unguarded statement and proof claim of
Lemma 3.7: play proceeds `e → s → r s → r`, entering Square `2` (`k - 3`) at
`r^{5-4}` via `s` (`sr 0`) with all traversed edges in Square `1` and no edge in Square `5`. -/
def threeForwardSState : RelatorState (DihedralGroup 6) :=
  (((initialState (DihedralGroup 6)).step (DihedralGroup.sr 0)).step
    (DihedralGroup.r (-1))).step (DihedralGroup.sr 0)

/-- `threeForwardSState` is repeat-free. -/
theorem threeForwardSState_isNoRepeat : threeForwardSState.IsNoRepeat := by
  dsimp only [threeForwardSState]
  refine RelatorState.isNoRepeat_step_iff.mpr ⟨?_,
    RelatorState.isNoRepeat_step_iff.mpr ⟨?_,
      RelatorState.isNoRepeat_step_iff.mpr ⟨?_, RelatorState.isNoRepeat_initial⟩⟩⟩
  · simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
      one_mul, DihedralGroup.sr_mul_r, zero_add, RelatorState.visited_step,
      RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false]
    rw [DihedralGroup.one_def]
    decide
  · simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
      one_mul, RelatorState.visited_step, RelatorState.visited_initial, List.mem_cons,
      List.not_mem_nil, or_false]
    rw [DihedralGroup.one_def]
    decide
  · simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    rw [DihedralGroup.one_def]
    decide

/-- `threeForwardSState` occurs at turn `3` (Player 1 just moved). -/
theorem threeForwardSState_turn : threeForwardSState.turn = 3 := rfl

/-- `threeForwardSState` ends with `sr 0` (contradicting the proof claim at
`RelatorGames.tex:373` that entry must occur via `r` or `r⁻¹`). -/
theorem threeForwardSState_lastMove :
    threeForwardSState.lastMove = some (DihedralGroup.sr 0) := rfl

/-- All edges traversed in `threeForwardSState` lie in Square `1` (`1 ≤ 1 ≤ 5 - 3`), and none
lie in Square `5`. -/
theorem threeForwardSState_edges :
    (∀ e ∈ traversedEdges threeForwardSState, ∃ i, 1 ≤ i ∧ i ≤ 5 - 3 ∧ e ∈ squareEdges 6 i) ∧
      (∀ e ∈ traversedEdges threeForwardSState, e ∉ squareEdges 6 5) := by
  have hall : ∀ e ∈ traversedEdges threeForwardSState, e ∈ squareEdges 6 1 := by
    intro e he
    dsimp only [threeForwardSState] at he
    simp only [traversedEdges_step, traversedEdges_initial, RelatorState.word_step,
      RelatorState.word_initial, one_mul, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [mem_squareEdges]; decide
    · rw [mem_squareEdges]; decide
    · rw [DihedralGroup.one_def, mem_squareEdges]; decide
  refine ⟨fun e he ↦ ⟨1, le_rfl, by omega, hall e he⟩, fun e he he5 ↦ ?_⟩
  have h1 := hall e he
  rw [mem_squareEdges] at h1 he5
  rcases h1 with rfl | rfl | rfl | rfl <;> · revert he5; decide

/-- `threeForwardSState` enters Square `2` (`k - 3`) at `r^{5-4}` (`r 1`). -/
theorem threeForwardSState_enters :
    entersSquare 6 (5 - 3) (DihedralGroup.r ((5 - 4 : ℕ) : ZMod 6)) threeForwardSState := by
  refine ⟨((initialState (DihedralGroup 6)).step (DihedralGroup.sr 0)).step
    (DihedralGroup.r (-1)), DihedralGroup.sr 0, rfl, ?_, ?_, ?_, ?_⟩
  · rw [dihedral_legal_of_last_r_neg_one (by decide) rfl]
    exact Or.inr rfl
  · simp [threeForwardSState]
  · rw [mem_squareVertices]
    decide
  · intro e he
    simp only [traversedEdges_step, traversedEdges_initial, RelatorState.word_initial, one_mul,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rw [mem_squareEdges]
      decide
    · rw [DihedralGroup.one_def, mem_squareEdges]
      decide

/-- From `threeForwardSState`, Player 2 wins in one move by playing `r⁻¹` back to `1`. -/
theorem threeForwardSState_p2_wins :
    currentWinsREL (dihedralGenSet 6) threeForwardSState := by
  rw [currentWinsREL_iff threeForwardSState_isNoRepeat]
  refine ⟨DihedralGroup.r (-1), ?_, Or.inl ?_⟩
  · rw [dihedral_legal_of_last_sr_zero rfl]
    exact Or.inr rfl
  · dsimp only [threeForwardSState]
    simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
      one_mul, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, zero_add, sub_neg_eq_add,
      DihedralGroup.r_mul_r, add_neg_cancel]
    rw [← DihedralGroup.one_def]
    exact RelatorState.one_mem_visited _

/-- Counterexample to the unguarded `lastMove` statement of Lemma 3.7 even when
`5 ≤ k < n`: from `threeForwardSState` (`n = 6, k = 5`), Player 1 satisfies every hypothesis of
`three_forward_one_over_r` except `lastMove = some (r 1)`, yet cannot force either winning
`REL(D_6, {r, s})` or entering Square `5` at `r^4 s`. -/
theorem threeForwardSState_not_canForce :
    ¬ CanForceREL (dihedralGenSet 6) 0
      (fun st' ↦ entersSquare 6 5 (DihedralGroup.sr (-((5 - 1 : ℕ) : ZMod 6))) st')
      threeForwardSState := by
  intro hforce
  have hng : ¬ entersSquare 6 5 (DihedralGroup.sr (-((5 - 1 : ℕ) : ZMod 6)))
      threeForwardSState :=
    not_entersSquare_of_word_ne (by simp [threeForwardSState])
  rw [canForceREL_iff threeForwardSState_isNoRepeat] at hforce
  have hplay := hforce.resolve_left hng
  simp only [show threeForwardSState.turn % 2 ≠ (0 : Fin 2).val by decide, ↓reduceIte] at hplay
  have hleg : threeForwardSState.IsLegalMove (dihedralGenSet 6) (DihedralGroup.r (-1)) := by
    rw [dihedral_legal_of_last_sr_zero rfl]
    exact Or.inr rfl
  have hrel : threeForwardSState.IsRelatorMove (DihedralGroup.r (-1)) := by
    dsimp only [threeForwardSState]
    simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
      one_mul, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, zero_add, sub_neg_eq_add,
      DihedralGroup.r_mul_r, add_neg_cancel]
    rw [← DihedralGroup.one_def]
    exact RelatorState.one_mem_visited _
  exact (hplay (DihedralGroup.r (-1)) hleg).1 hrel

end ThreeForwardOneOverErratum

end Papers.arxiv_2011_08915
