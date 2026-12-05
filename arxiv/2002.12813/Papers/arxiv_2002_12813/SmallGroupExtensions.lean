module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Papers.arxiv_2002_12813.GroupGlossaryAndExact
public import TauCeti.GroupTheory.Perm.FinFour.Alternating
public import TauCeti.GroupTheory.Perm.FinFour.Matching
public import TauCeti.GroupTheory.Perm.FinThree.Alternating
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Sign

/-!
# Small Groups and Split Exact Sequences (`Cₙ`, `Σₙ`, `V`, `Σ₃`, `A₄`, `Σ₄`)

This module formalizes the finite and cyclic small-group decompositions in the glossary:
cyclic quotients `0 → ℤ →ⁿ ℤ → ZMod n → 0`, symmetric group cardinalities `|Σₙ| = n!`,
the Klein four-group `V = {1, I, J, K} ⊂ A₄` and its non-unique isomorphism `C₂ × C₂ ≃* V`,
split extensions for `Σ₃ ≅ C₃ ⋊ C₂`, `A₄ ≅ V ⋊ C₃`, and `Σ₄ ≅ V ⋊ Σ₃`, the exercise identity
`(I σ²) · (I σ²) = J σ`, and the commutative ladder relating `A₄` and `Σ₄`.

## Main declarations

* `Papers.arxiv_2002_12813.zmodAddExtension`, `Papers.arxiv_2002_12813.card_zmod`:
  `0 → ℤ →ⁿ ℤ → ZMod n → 0` (`AddGroupExtension`) and order `n` for `1 ≤ n`.
* `Papers.arxiv_2002_12813.card_perm_fin`: order `n!` of `Equiv.Perm (Fin n)`.
* `Papers.arxiv_2002_12813.kleinI`, `kleinJ`, `kleinK`, `c2ProdEquivKleinFour`,
  `exists_ne_c2ProdEquivKleinFour`: the Klein four-group `V ⊂ A₄` and non-uniqueness of
  `C₂ × C₂ ≃* V`.
* `Papers.arxiv_2002_12813.sym3Incl`, `sym3SignHom`, `sym3Section`, `sym3Extension`,
  `sym3Splitting`, `sym3EquivSemidirectProduct`: `1 → C₃ → Σ₃ → C₂ → 1` and `Σ₃ ≃* C₃ ⋊ C₂`.
* `Papers.arxiv_2002_12813.alt4Section`, `alt4Extension`, `alt4Splitting`,
  `alt4EquivSemidirectProduct`, `alt4_exercise_mul`: `1 → V → A₄ → C₃ → 1`, `A₄ ≃* V ⋊ C₃`, and
  `(I σ²) · (I σ²) = J σ`.
* `Papers.arxiv_2002_12813.kleinFourEquivKerMatching`, `sym4Section`, `sym4Extension`,
  `sym4Splitting`, `sym4EquivSemidirectProduct`, `alt4_sym4_ladder_commutes`:
  `1 → V → Σ₄ → Σ₃ → 1`, `Σ₄ ≃* V ⋊ Σ₃`, and commutativity of the `A₄ → Σ₄` ladder diagram.

## Source correspondence

Formalizes `main.tex` (`arXiv:2002.12813v1`):
* §3.3 Exercise (ii)–(iii) (lines 392–400): `kleinI`, `kleinJ`, `kleinK`,
  `c2ProdEquivKleinFour`, `exists_ne_c2ProdEquivKleinFour`, `alt4_exercise_mul`.
* §3.4.1 (lines 408–448): `zmodAddExtension`, `card_zmod`, `card_perm_fin`,
  `sym3Extension`, `sym3Splitting`, `alt4Extension`, `alt4Splitting`, `sym4Extension`,
  `sym4Splitting`, `alt4_sym4_ladder_commutes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_12813

/-! ### 1. Cyclic groups `Cₙ` and symmetric groups `Σₙ` -/

/-- For every `n ≥ 1`, multiplication by `n` and reduction modulo `n` form an additive group
extension `0 → ℤ → ℤ → ZMod n → 0`. -/
def zmodAddExtension {n : ℕ} (hn : 1 ≤ n) : AddGroupExtension ℤ ℤ (ZMod n) where
  inl := zmultiplesHom ℤ (n : ℤ)
  rightHom := Int.castAddHom (ZMod n)
  inl_injective := zmultiplesHom_injective (Int.natCast_ne_zero.mpr (by omega))
  range_inl_eq_ker_rightHom := by
    rw [AddSubgroup.range_zmultiplesHom, ZMod.ker_intCastAddHom]
  rightHom_surjective := fun x ↦ by
    let _ : NeZero n := ⟨by omega⟩
    exact ⟨(x.val : ℤ), by simp⟩

@[simp]
theorem zmodAddExtension_inl {n : ℕ} (hn : 1 ≤ n) :
    (zmodAddExtension hn).inl = zmultiplesHom ℤ (n : ℤ) :=
  (rfl)

@[simp]
theorem zmodAddExtension_rightHom {n : ℕ} (hn : 1 ≤ n) :
    (zmodAddExtension hn).rightHom = Int.castAddHom (ZMod n) :=
  (rfl)

/-- For every `n ≥ 1`, the cyclic group `ZMod n` has cardinality `n`. -/
theorem card_zmod {n : ℕ} (hn : 1 ≤ n) : Nat.card (ZMod n) = n := by
  let _ : NeZero n := ⟨by omega⟩
  exact Nat.card_zmod n

/-- The symmetric group on `Fin n` has order `n!`. -/
theorem card_perm_fin (n : ℕ) : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-! ### 2. The Klein four-group `V ⊂ A₄` -/

private theorem matching_mem_kleinFour (m : Fin 3) :
    (⟨TauCeti.symmetricGroupFourMatching m,
      TauCeti.symmetricGroupFourMatching_mem_alternatingGroup m⟩ : alternatingGroup (Fin 4)) ∈
      alternatingGroup.kleinFour (Fin 4) := by
  have hker : TauCeti.symmetricGroupFourMatching m ∈ TauCeti.symmetricGroupFourMatchingHom.ker :=
    TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff.mpr (Or.inr ⟨m, rfl⟩)
  rw [TauCeti.ker_symmetricGroupFourMatchingHom] at hker
  obtain ⟨g, hg, hg_eq⟩ := hker
  have hg' : g = ⟨TauCeti.symmetricGroupFourMatching m,
      TauCeti.symmetricGroupFourMatching_mem_alternatingGroup m⟩ :=
    Subtype.ext hg_eq
  exact hg' ▸ hg

/-- The element `I = (0 1)(2 3)` of the Klein four-subgroup of `A₄`. -/
def kleinI : alternatingGroup.kleinFour (Fin 4) :=
  ⟨⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
      rw [← TauCeti.symmetricGroupFourMatching_zero]
      exact TauCeti.symmetricGroupFourMatching_mem_alternatingGroup 0⟩, by
    simpa [TauCeti.symmetricGroupFourMatching_zero] using matching_mem_kleinFour 0⟩

/-- The element `J = (0 2)(1 3)` of the Klein four-subgroup of `A₄`. -/
def kleinJ : alternatingGroup.kleinFour (Fin 4) :=
  ⟨⟨Equiv.swap 0 2 * Equiv.swap 1 3, by
      rw [← TauCeti.symmetricGroupFourMatching_two]
      exact TauCeti.symmetricGroupFourMatching_mem_alternatingGroup 2⟩, by
    simpa [TauCeti.symmetricGroupFourMatching_two] using matching_mem_kleinFour 2⟩

/-- The element `K = (0 3)(1 2)` of the Klein four-subgroup of `A₄`. -/
def kleinK : alternatingGroup.kleinFour (Fin 4) :=
  ⟨⟨Equiv.swap 0 3 * Equiv.swap 1 2, by
      rw [← TauCeti.symmetricGroupFourMatching_one]
      exact TauCeti.symmetricGroupFourMatching_mem_alternatingGroup 1⟩, by
    simpa [TauCeti.symmetricGroupFourMatching_one] using matching_mem_kleinFour 1⟩

@[simp]
theorem coe_kleinI : ((kleinI : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) =
    Equiv.swap 0 1 * Equiv.swap 2 3 :=
  (rfl)

@[simp]
theorem coe_kleinJ : ((kleinJ : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) =
    Equiv.swap 0 2 * Equiv.swap 1 3 :=
  (rfl)

@[simp]
theorem coe_kleinK : ((kleinK : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) =
    Equiv.swap 0 3 * Equiv.swap 1 2 :=
  (rfl)

@[simp]
theorem kleinI_sq : kleinI ^ 2 = 1 := by
  apply Subtype.ext; apply Subtype.ext; rw [Subgroup.coe_pow, Subgroup.coe_pow, coe_kleinI]; decide

@[simp]
theorem kleinJ_sq : kleinJ ^ 2 = 1 := by
  apply Subtype.ext; apply Subtype.ext; rw [Subgroup.coe_pow, Subgroup.coe_pow, coe_kleinJ]; decide

@[simp]
theorem kleinK_sq : kleinK ^ 2 = 1 := by
  apply Subtype.ext; apply Subtype.ext; rw [Subgroup.coe_pow, Subgroup.coe_pow, coe_kleinK]; decide

@[simp]
theorem kleinI_mul_kleinJ : kleinI * kleinJ = kleinK := by
  apply Subtype.ext; apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_kleinI, coe_kleinJ, coe_kleinK]; decide

@[simp]
theorem kleinJ_mul_kleinI : kleinJ * kleinI = kleinK := by
  apply Subtype.ext; apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_kleinJ, coe_kleinI, coe_kleinK]; decide

@[simp]
theorem kleinJ_mul_kleinK : kleinJ * kleinK = kleinI := by
  apply Subtype.ext; apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_kleinJ, coe_kleinK, coe_kleinI]; decide

@[simp]
theorem kleinK_mul_kleinJ : kleinK * kleinJ = kleinI := by
  apply Subtype.ext; apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_kleinK, coe_kleinJ, coe_kleinI]; decide

@[simp]
theorem kleinK_mul_kleinI : kleinK * kleinI = kleinJ := by
  apply Subtype.ext; apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_kleinK, coe_kleinI, coe_kleinJ]; decide

@[simp]
theorem kleinI_mul_kleinK : kleinI * kleinK = kleinJ := by
  apply Subtype.ext; apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_kleinI, coe_kleinK, coe_kleinJ]; decide

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem fin3_cases (m : Fin 3) : m = 0 ∨ m = 1 ∨ m = 2 := by
  fin_cases m
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem mem_kleinFour_eq_cases (v : alternatingGroup.kleinFour (Fin 4)) :
    v = 1 ∨ v = kleinI ∨ v = kleinJ ∨ v = kleinK := by
  have hv : ((v : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) ∈
      TauCeti.symmetricGroupFourMatchingHom.ker := by
    rw [TauCeti.ker_symmetricGroupFourMatchingHom]
    exact Subgroup.mem_map_of_mem _ v.2
  rw [TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff] at hv
  rcases hv with h1 | ⟨m, hm⟩
  · left; exact Subtype.ext (Subtype.ext h1)
  · rcases fin3_cases m with rfl | rfl | rfl
    · right; left
      rw [TauCeti.symmetricGroupFourMatching_zero, ← coe_kleinI] at hm
      exact Subtype.ext (Subtype.ext hm)
    · right; right; right
      rw [TauCeti.symmetricGroupFourMatching_one, ← coe_kleinK] at hm
      exact Subtype.ext (Subtype.ext hm)
    · right; right; left
      rw [TauCeti.symmetricGroupFourMatching_two, ← coe_kleinJ] at hm
      exact Subtype.ext (Subtype.ext hm)

/-- Enumeration of the four elements `{1, I, J, K}` of `alternatingGroup.kleinFour (Fin 4)`. -/
theorem eq_one_or_kleinI_or_kleinJ_or_kleinK (v : alternatingGroup.kleinFour (Fin 4)) :
    v = 1 ∨ v = kleinI ∨ v = kleinJ ∨ v = kleinK :=
  mem_kleinFour_eq_cases v

/-- The explicit group isomorphism `C₂ × C₂ ≃* V` sending `(1, 0) ↦ I`, `(0, 1) ↦ J`,
`(1, 1) ↦ K`, and `(0, 0) ↦ 1`. -/
noncomputable def c2ProdEquivKleinFour :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ≃* alternatingGroup.kleinFour (Fin 4) := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  let f : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →*
      alternatingGroup.kleinFour (Fin 4) :=
    { toFun := fun p ↦ kleinI ^ (Multiplicative.toAdd p.1).val *
        kleinJ ^ (Multiplicative.toAdd p.2).val
      map_one' := by simp
      map_mul' := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        rcases Multiplicative.ofAdd.surjective a₁ with ⟨a₁, rfl⟩
        rcases Multiplicative.ofAdd.surjective b₁ with ⟨b₁, rfl⟩
        rcases Multiplicative.ofAdd.surjective a₂ with ⟨a₂, rfl⟩
        rcases Multiplicative.ofAdd.surjective b₂ with ⟨b₂, rfl⟩
        rcases zmod2_cases a₁ with rfl | rfl <;>
        rcases zmod2_cases b₁ with rfl | rfl <;>
        rcases zmod2_cases a₂ with rfl | rfl <;>
        rcases zmod2_cases b₂ with rfl | rfl
        all_goals
          apply Subtype.ext; apply Subtype.ext
          rw [Prod.mk_mul_mk]
          dsimp only
          repeat rw [← ofAdd_add]
          repeat rw [toAdd_ofAdd]
          try rw [show (1 + 1 : ZMod 2) = 0 from rfl]
          try rw [show (1 + 0 : ZMod 2) = 1 from rfl]
          try rw [show (0 + 1 : ZMod 2) = 1 from rfl]
          try rw [show (0 + 0 : ZMod 2) = 0 from rfl]
          repeat first | rw [hv0] | rw [hv1]
          repeat first
            | rw [pow_zero]
            | rw [pow_one]
            | rw [Subgroup.coe_mul]
            | rw [Subgroup.coe_one]
            | rw [coe_kleinI]
            | rw [coe_kleinJ]
          decide }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hpq
    rcases Multiplicative.ofAdd.surjective a₁ with ⟨a₁, rfl⟩
    rcases Multiplicative.ofAdd.surjective b₁ with ⟨b₁, rfl⟩
    rcases Multiplicative.ofAdd.surjective a₂ with ⟨a₂, rfl⟩
    rcases Multiplicative.ofAdd.surjective b₂ with ⟨b₂, rfl⟩
    rcases zmod2_cases a₁ with rfl | rfl <;>
    rcases zmod2_cases b₁ with rfl | rfl <;>
    rcases zmod2_cases a₂ with rfl | rfl <;>
    rcases zmod2_cases b₂ with rfl | rfl
    all_goals
      first
      | rfl
      | (exfalso
         have hcoe := congrArg (fun v : alternatingGroup.kleinFour (Fin 4) ↦
           ((v : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4))) hpq
         dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk] at hcoe
         repeat rw [toAdd_ofAdd] at hcoe
         repeat first | rw [hv0] at hcoe | rw [hv1] at hcoe
         repeat first
           | rw [pow_zero] at hcoe
           | rw [pow_one] at hcoe
           | rw [Subgroup.coe_mul] at hcoe
           | rw [Subgroup.coe_one] at hcoe
           | rw [coe_kleinI] at hcoe
           | rw [coe_kleinJ] at hcoe
         exact absurd hcoe (by decide))
  · intro v
    rcases mem_kleinFour_eq_cases v with rfl | rfl | rfl | rfl
    · exact ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 0), by simp [f]⟩
    · refine ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 0), ?_⟩
      dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [toAdd_ofAdd, toAdd_ofAdd, hv1, hv0, pow_one, pow_zero, mul_one]
    · refine ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 1), ?_⟩
      dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [toAdd_ofAdd, toAdd_ofAdd, hv0, hv1, pow_zero, pow_one, one_mul]
    · refine ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 1), ?_⟩
      dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [toAdd_ofAdd, hv1, pow_one, pow_one, kleinI_mul_kleinJ]

theorem c2ProdEquivKleinFour_one_zero :
    c2ProdEquivKleinFour (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) = kleinI := by
  change kleinI ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val *
    kleinJ ^ (Multiplicative.toAdd (Multiplicative.ofAdd (0 : ZMod 2))).val = kleinI
  rw [toAdd_ofAdd, toAdd_ofAdd, show (1 : ZMod 2).val = 1 from rfl,
    show (0 : ZMod 2).val = 0 from rfl, pow_one, pow_zero, mul_one]

@[simp]
theorem c2ProdEquivKleinFour_ofAdd_one_one :
    c2ProdEquivKleinFour (Multiplicative.ofAdd 1, 1) = kleinI :=
  c2ProdEquivKleinFour_one_zero

theorem c2ProdEquivKleinFour_zero_one :
    c2ProdEquivKleinFour (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) = kleinJ := by
  change kleinI ^ (Multiplicative.toAdd (Multiplicative.ofAdd (0 : ZMod 2))).val *
    kleinJ ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val = kleinJ
  rw [toAdd_ofAdd, toAdd_ofAdd, show (0 : ZMod 2).val = 0 from rfl,
    show (1 : ZMod 2).val = 1 from rfl, pow_zero, pow_one, one_mul]

@[simp]
theorem c2ProdEquivKleinFour_one_ofAdd_one :
    c2ProdEquivKleinFour (1, Multiplicative.ofAdd 1) = kleinJ :=
  c2ProdEquivKleinFour_zero_one

@[simp]
theorem c2ProdEquivKleinFour_one_one :
    c2ProdEquivKleinFour (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) = kleinK := by
  change kleinI ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val *
    kleinJ ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val = kleinK
  rw [toAdd_ofAdd, show (1 : ZMod 2).val = 1 from rfl, pow_one, pow_one, kleinI_mul_kleinJ]

/-- The isomorphism `C₂ × C₂ ≃* V` is not unique (swapping factors yields a distinct isomorphism).
-/
theorem exists_ne_c2ProdEquivKleinFour :
    ∃ e : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ≃*
      alternatingGroup.kleinFour (Fin 4), e ≠ c2ProdEquivKleinFour := by
  refine ⟨MulEquiv.prodComm.trans c2ProdEquivKleinFour, ?_⟩
  intro h
  have h10 := congrArg (fun e : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ≃*
      alternatingGroup.kleinFour (Fin 4) ↦
    ((e (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) :
      alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4))) h
  have hswap : MulEquiv.prodComm
      (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)) =
      (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) := rfl
  rw [MulEquiv.trans_apply, hswap, c2ProdEquivKleinFour_zero_one, c2ProdEquivKleinFour_one_zero,
    coe_kleinJ, coe_kleinI] at h10
  exact (by decide : Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 ≠
    Equiv.swap 0 1 * Equiv.swap 2 3) h10

/-! ### 3. The symmetric group `Σ₃ ≅ C₃ ⋊ C₂` -/

/-- The canonical inclusion `C₃ →* Σ₃` via `A₃`. -/
noncomputable def sym3Incl : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3) :=
  (alternatingGroup (Fin 3)).subtype.comp TauCeti.alternatingGroupFinThreeZModMulEquiv.toMonoidHom

@[simp]
theorem sym3Incl_apply (r : Multiplicative (ZMod 3)) :
    sym3Incl r = [0, 1, 2].formPerm ^ (Multiplicative.toAdd r).val :=
  TauCeti.coe_alternatingGroupFinThreeZModMulEquiv r

private def unitsIntToC2 : ℤˣ →* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    decide

private theorem unitsIntToC2_eq_one_iff (u : ℤˣ) : unitsIntToC2 u = 1 ↔ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- The sign homomorphism `Σ₃ →* C₂` into `Multiplicative (ZMod 2)`. -/
def sym3SignHom : Equiv.Perm (Fin 3) →* Multiplicative (ZMod 2) :=
  unitsIntToC2.comp Equiv.Perm.sign

@[simp]
theorem sym3SignHom_eq_one_iff {σ : Equiv.Perm (Fin 3)} :
    sym3SignHom σ = 1 ↔ σ ∈ alternatingGroup (Fin 3) := by
  rw [sym3SignHom, MonoidHom.comp_apply, unitsIntToC2_eq_one_iff, Equiv.Perm.mem_alternatingGroup]

private theorem sym3SignHom_swap_01 :
    sym3SignHom (Equiv.swap 0 1) = Multiplicative.ofAdd 1 := by
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  change unitsIntToC2 (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1)) = Multiplicative.ofAdd 1
  rw [hsign]
  decide

/-- The splitting homomorphism `C₂ →* Σ₃` sending the nontrivial element to `(0 1)`. -/
def sym3Section : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3) where
  toFun c := Equiv.swap (0 : Fin 3) 1 ^ (Multiplicative.toAdd c).val
  map_one' := by simp
  map_mul' a b := by
    rcases Multiplicative.ofAdd.surjective a with ⟨a, rfl⟩
    rcases Multiplicative.ofAdd.surjective b with ⟨b, rfl⟩
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · rw [← ofAdd_add, toAdd_ofAdd]; decide
    · rw [← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd]; decide
    · rw [← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd]; decide
    · rw [← ofAdd_add, toAdd_ofAdd]; decide

@[simp]
theorem sym3Section_apply_one :
    sym3Section (Multiplicative.ofAdd 1) = Equiv.swap (0 : Fin 3) 1 := by
  change Equiv.swap (0 : Fin 3) 1 ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val =
    Equiv.swap (0 : Fin 3) 1
  rw [toAdd_ofAdd, show (1 : ZMod 2).val = 1 from rfl, pow_one]

/-- The group extension `1 → C₃ → Σ₃ → C₂ → 1`. -/
noncomputable def sym3Extension :
    GroupExtension (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2)) where
  inl := sym3Incl
  rightHom := sym3SignHom
  inl_injective := (alternatingGroup (Fin 3)).subtype_injective.comp
    TauCeti.alternatingGroupFinThreeZModMulEquiv.injective
  range_inl_eq_ker_rightHom := by
    ext σ
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, sym3SignHom_eq_one_iff]
    constructor
    · rintro ⟨r, rfl⟩
      exact (TauCeti.alternatingGroupFinThreeZModMulEquiv r).2
    · intro hσ
      refine ⟨TauCeti.alternatingGroupFinThreeZModMulEquiv.symm ⟨σ, hσ⟩, ?_⟩
      simp [sym3Incl]
  rightHom_surjective c := by
    rcases Multiplicative.ofAdd.surjective c with ⟨c, rfl⟩
    rcases zmod2_cases c with rfl | rfl
    · exact ⟨1, map_one sym3SignHom⟩
    · exact ⟨Equiv.swap 0 1, sym3SignHom_swap_01⟩

@[simp]
theorem sym3Extension_inl : sym3Extension.inl = sym3Incl :=
  (rfl)

@[simp]
theorem sym3Extension_rightHom : sym3Extension.rightHom = sym3SignHom :=
  (rfl)

/-- The splitting homomorphism `sym3Section : C₂ →* Σ₃` as a `GroupExtension.Splitting` of
`sym3Extension`. -/
noncomputable def sym3Splitting : sym3Extension.Splitting where
  toMonoidHom := sym3Section
  rightInverse_rightHom c := by
    change sym3SignHom (sym3Section c) = c
    rcases Multiplicative.ofAdd.surjective c with ⟨c, rfl⟩
    rcases zmod2_cases c with rfl | rfl
    · change sym3SignHom (sym3Section 1) = 1
      rw [map_one, map_one]
    · rw [sym3Section_apply_one, sym3SignHom_swap_01]

@[simp]
theorem sym3Splitting_apply (c : Multiplicative (ZMod 2)) : sym3Splitting c = sym3Section c :=
  (rfl)

/-- The semidirect product isomorphism `C₃ ⋊ C₂ ≃* Σ₃`. -/
noncomputable def sym3EquivSemidirectProduct :
    Multiplicative (ZMod 3) ⋊[sym3Splitting.conjAct] Multiplicative (ZMod 2) ≃*
      Equiv.Perm (Fin 3) :=
  sym3Splitting.semidirectProductMulEquiv

/-! ### 4. Alternating group `A₄ ≅ V ⋊ C₃`, symmetric group `Σ₄ ≅ V ⋊ Σ₃`, and ladder -/

private def cycle012Alt4 : alternatingGroup (Fin 4) :=
  ⟨[0, 1, 2].formPerm, by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide⟩

/-- The splitting homomorphism `C₃ →* A₄` sending the generator to the 3-cycle `(0 1 2)`. -/
def alt4Section : Multiplicative (ZMod 3) →* alternatingGroup (Fin 4) where
  toFun r := cycle012Alt4 ^ (Multiplicative.toAdd r).val
  map_one' := by simp
  map_mul' a b := by
    rcases Multiplicative.ofAdd.surjective a with ⟨a, rfl⟩
    rcases Multiplicative.ofAdd.surjective b with ⟨b, rfl⟩
    rcases zmod3_cases a with rfl | rfl | rfl <;>
    rcases zmod3_cases b with rfl | rfl | rfl
    all_goals
      apply Subtype.ext
      rw [← ofAdd_add, Subgroup.coe_mul]
      repeat rw [Subgroup.coe_pow]
      repeat rw [toAdd_ofAdd]
      dsimp only [cycle012Alt4]
      decide

@[simp]
theorem coe_alt4Section (r : Multiplicative (ZMod 3)) :
    (alt4Section r : Equiv.Perm (Fin 4)) = [0, 1, 2].formPerm ^ (Multiplicative.toAdd r).val :=
  (rfl)

/-- The group extension `1 → V → A₄ → C₃ → 1`. -/
noncomputable def alt4Extension :
    GroupExtension (alternatingGroup.kleinFour (Fin 4)) (alternatingGroup (Fin 4))
      (Multiplicative (ZMod 3)) where
  inl := (alternatingGroup.kleinFour (Fin 4)).subtype
  rightHom := TauCeti.alternatingGroupFourZModThreeHom
  inl_injective := Subgroup.subtype_injective _
  range_inl_eq_ker_rightHom := by
    rw [Subgroup.range_subtype, TauCeti.ker_alternatingGroupFourZModThreeHom]
  rightHom_surjective := TauCeti.alternatingGroupFourZModThreeHom_surjective

@[simp]
theorem alt4Extension_inl :
    alt4Extension.inl = (alternatingGroup.kleinFour (Fin 4)).subtype :=
  (rfl)

@[simp]
theorem alt4Extension_rightHom :
    alt4Extension.rightHom = TauCeti.alternatingGroupFourZModThreeHom :=
  (rfl)

/-- The splitting homomorphism `alt4Section : C₃ →* A₄` as a `GroupExtension.Splitting` of
`alt4Extension`. -/
noncomputable def alt4Splitting : alt4Extension.Splitting where
  toMonoidHom := alt4Section
  rightInverse_rightHom r := by
    change TauCeti.alternatingGroupFourZModThreeHom (alt4Section r) = r
    rw [TauCeti.alternatingGroupFourZModThreeHom_eq_iff, coe_alt4Section, map_pow,
      TauCeti.symmetricGroupFourMatchingHom_formPerm_zero_one_two]

@[simp]
theorem alt4Splitting_apply (r : Multiplicative (ZMod 3)) : alt4Splitting r = alt4Section r :=
  (rfl)

/-- The semidirect product isomorphism `V ⋊ C₃ ≃* A₄`. -/
noncomputable def alt4EquivSemidirectProduct :
    alternatingGroup.kleinFour (Fin 4) ⋊[alt4Splitting.conjAct] Multiplicative (ZMod 3) ≃*
      alternatingGroup (Fin 4) :=
  alt4Splitting.semidirectProductMulEquiv

/-- In `A₄ ≅ V ⋊ C₃`, with `σ = (0 2 1)` cycling `I ↦ J ↦ K ↦ I` by conjugation, we have
`(I σ²) · (I σ²) = J σ`. -/
theorem alt4_exercise_mul :
    let σ : alternatingGroup (Fin 4) := alt4Section (Multiplicative.ofAdd 2)
    σ * (kleinI : alternatingGroup (Fin 4)) * σ⁻¹ = (kleinJ : alternatingGroup (Fin 4)) ∧
      σ * (kleinJ : alternatingGroup (Fin 4)) * σ⁻¹ = (kleinK : alternatingGroup (Fin 4)) ∧
      σ * (kleinK : alternatingGroup (Fin 4)) * σ⁻¹ = (kleinI : alternatingGroup (Fin 4)) ∧
      ((kleinI : alternatingGroup (Fin 4)) * σ ^ 2) *
        ((kleinI : alternatingGroup (Fin 4)) * σ ^ 2) =
        (kleinJ : alternatingGroup (Fin 4)) * σ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply Subtype.ext; simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow,
      coe_alt4Section, coe_kleinI, coe_kleinJ, coe_kleinK, toAdd_ofAdd]; decide)

/-- Canonical isomorphism `V ≃* TauCeti.symmetricGroupFourMatchingHom.ker` identifying
`alternatingGroup.kleinFour (Fin 4)` with the kernel of `Σ₄ →* Σ₃`. -/
noncomputable def kleinFourEquivKerMatching :
    alternatingGroup.kleinFour (Fin 4) ≃* TauCeti.symmetricGroupFourMatchingHom.ker :=
  ((alternatingGroup.kleinFour (Fin 4)).equivMapOfInjective (alternatingGroup (Fin 4)).subtype
    (alternatingGroup (Fin 4)).subtype_injective).trans
    (MulEquiv.subgroupCongr TauCeti.ker_symmetricGroupFourMatchingHom.symm)

@[simp]
theorem coe_kleinFourEquivKerMatching (v : alternatingGroup.kleinFour (Fin 4)) :
    (kleinFourEquivKerMatching v : Equiv.Perm (Fin 4)) =
      ((v : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) :=
  (rfl)

private def fin3ToFin4Equiv : Fin 3 ≃ {x : Fin 4 // x ≠ 3} where
  toFun
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩
  invFun x :=
    if x.1 = 0 then 1 else if x.1 = 1 then 2 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv := by
    rintro ⟨x, hx⟩
    fin_cases x
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hx

private def fin3PermToSubPermHom : Equiv.Perm (Fin 3) →* Equiv.Perm {x : Fin 4 // x ≠ 3} where
  toFun τ := fin3ToFin4Equiv.symm.trans (τ.trans fin3ToFin4Equiv)
  map_one' := by ext ⟨x, hx⟩; simp
  map_mul' σ τ := by ext ⟨x, hx⟩; simp [Equiv.Perm.mul_apply]

/-- The splitting homomorphism `Σ₃ →* Σ₄` fixing `3` and embedding `Σ₃` on `{0, 1, 2}` so that
`TauCeti.symmetricGroupFourMatchingHom ∘ sym4Section = id`. -/
def sym4Section : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 4) :=
  Equiv.Perm.ofSubtype.comp fin3PermToSubPermHom

private theorem sym4Section_swap_12 : sym4Section (Equiv.swap 1 2) = Equiv.swap 0 1 := by
  decide

private theorem sym4Section_formPerm :
    sym4Section [0, 1, 2].formPerm = [0, 1, 2].formPerm := by
  decide

@[simp]
theorem symmetricGroupFourMatchingHom_sym4Section (τ : Equiv.Perm (Fin 3)) :
    TauCeti.symmetricGroupFourMatchingHom (sym4Section τ) = τ := by
  have hhom : TauCeti.symmetricGroupFourMatchingHom.comp sym4Section =
      MonoidHom.id (Equiv.Perm (Fin 3)) := by
    have hgen : Subgroup.closure
        ({Equiv.swap 1 2, [0, 1, 2].formPerm} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have hall : ∀ g : Equiv.Perm (Fin 3),
          g = 1 ∨ g = Equiv.swap 1 2 ∨ g = [0, 1, 2].formPerm ∨
            g = [0, 1, 2].formPerm * [0, 1, 2].formPerm ∨
            g = Equiv.swap 1 2 * [0, 1, 2].formPerm ∨
            g = [0, 1, 2].formPerm * Equiv.swap 1 2 := by
        decide
      have hs : Equiv.swap (1 : Fin 3) 2 ∈
          Subgroup.closure ({Equiv.swap 1 2, [0, 1, 2].formPerm} : Set (Equiv.Perm (Fin 3))) :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have hc : ([0, 1, 2].formPerm : Equiv.Perm (Fin 3)) ∈
          Subgroup.closure ({Equiv.swap 1 2, [0, 1, 2].formPerm} : Set (Equiv.Perm (Fin 3))) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases hall g with rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact hs
      · exact hc
      · exact mul_mem hc hc
      · exact mul_mem hs hc
      · exact mul_mem hc hs
    refine MonoidHom.eq_of_eqOn_dense hgen ?_
    rintro σ (rfl | rfl)
    · rw [MonoidHom.comp_apply, sym4Section_swap_12, MonoidHom.id_apply,
        TauCeti.symmetricGroupFourMatchingHom_swap_zero_one]
    · rw [MonoidHom.comp_apply, sym4Section_formPerm, MonoidHom.id_apply,
        TauCeti.symmetricGroupFourMatchingHom_formPerm_zero_one_two]
  exact DFunLike.congr_fun hhom τ

/-- The group extension `1 → V → Σ₄ → Σ₃ → 1`, with kernel `alternatingGroup.kleinFour (Fin 4)`
identified via `kleinFourEquivKerMatching`. -/
noncomputable def sym4Extension :
    GroupExtension (alternatingGroup.kleinFour (Fin 4)) (Equiv.Perm (Fin 4))
      (Equiv.Perm (Fin 3)) :=
  GroupExtension.ofMulEquivKer TauCeti.symmetricGroupFourMatchingHom_surjective
    kleinFourEquivKerMatching

@[simp]
theorem sym4Extension_inl (v : alternatingGroup.kleinFour (Fin 4)) :
    sym4Extension.inl v = ((v : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) := by
  rw [sym4Extension, GroupExtension.ofMulEquivKer_inl, MonoidHom.comp_apply,
    Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, coe_kleinFourEquivKerMatching]

@[simp]
theorem sym4Extension_rightHom :
    sym4Extension.rightHom = TauCeti.symmetricGroupFourMatchingHom :=
  GroupExtension.ofMulEquivKer_rightHom _ _

/-- The splitting homomorphism `sym4Section : Σ₃ →* Σ₄` as a `GroupExtension.Splitting` of
`sym4Extension`. -/
noncomputable def sym4Splitting : sym4Extension.Splitting where
  toMonoidHom := sym4Section
  rightInverse_rightHom τ := by
    change sym4Extension.rightHom (sym4Section τ) = τ
    rw [sym4Extension_rightHom, symmetricGroupFourMatchingHom_sym4Section]

@[simp]
theorem sym4Splitting_apply (τ : Equiv.Perm (Fin 3)) : sym4Splitting τ = sym4Section τ :=
  (rfl)

/-- The semidirect product isomorphism `V ⋊ Σ₃ ≃* Σ₄`. -/
noncomputable def sym4EquivSemidirectProduct :
    alternatingGroup.kleinFour (Fin 4) ⋊[sym4Splitting.conjAct] Equiv.Perm (Fin 3) ≃*
      Equiv.Perm (Fin 4) :=
  sym4Splitting.semidirectProductMulEquiv

/-- The two-row commutative ladder diagram connecting the split extensions
`1 → V → A₄ → C₃ → 1` and `1 → V → Σ₄ → Σ₃ → 1`, with `id : V →* V` on the kernel column. -/
theorem alt4_sym4_ladder_commutes :
    sym4Extension.inl.comp (MonoidHom.id (alternatingGroup.kleinFour (Fin 4))) =
      (alternatingGroup (Fin 4)).subtype.comp alt4Extension.inl ∧
    sym4Extension.rightHom.comp (alternatingGroup (Fin 4)).subtype =
      sym3Incl.comp alt4Extension.rightHom ∧
    sym4Splitting.toMonoidHom.comp sym3Incl =
      (alternatingGroup (Fin 4)).subtype.comp alt4Splitting.toMonoidHom := by
  refine ⟨?_, ?_, ?_⟩
  · refine DFunLike.ext _ _ fun v ↦ ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Subgroup.coe_subtype,
      sym4Extension_inl, alt4Extension_inl]
  · refine DFunLike.ext _ _ fun g ↦ ?_
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, sym4Extension_rightHom,
      alt4Extension_rightHom, sym3Incl_apply]
    exact TauCeti.symmetricGroupFourMatchingHom_coe_eq_pow g
  · refine DFunLike.ext _ _ fun r ↦ ?_
    change sym4Section (sym3Incl r) = (alt4Section r : Equiv.Perm (Fin 4))
    simp only [sym3Incl_apply, coe_alt4Section, map_pow, sym4Section_formPerm]

end Papers.arxiv_2002_12813
