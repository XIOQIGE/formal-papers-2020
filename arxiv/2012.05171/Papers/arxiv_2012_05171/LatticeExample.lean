module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Bouc, "Germs in a poset",
   arXiv:2012.05171 (v1), https://arxiv.org/abs/2012.05171v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Cover
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2012_05171.LatticeGerms

import Mathlib.Tactic.FinCases

/-!
# The Twelve-Element Lattice Example and Hasse Diagrams

This module formalizes Paragraph 8 of Section 5 of Serge Bouc, *"Germs in a poset"*
(`arXiv:2012.05171v1`), constructing the twelve-element bounded lattice $T$ (`Lattice12`) together
with complete covering-relation (`CovBy`) certifications of all three Hasse diagrams displayed in
the paper: $T$ (12 vertices, 15 cover edges), its 7-element poset $U = \mathrm{Irr}(T)$ of
join-irreducible elements (6 cover edges), and its 10-element germ closure $G(U) \simeq G_T$
(13 cover edges, 3 germs, and 7 base elements), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_05171.Lattice12`, `Papers.arxiv_2012_05171.lattice12EquivFin12`,
  `Papers.arxiv_2012_05171.lattice12Mask`, `Papers.arxiv_2012_05171.lattice12OfMask`,
  `Papers.arxiv_2012_05171.lattice12Sup`, `Papers.arxiv_2012_05171.lattice12_card`,
  `Papers.arxiv_2012_05171.lattice12_fintype_card`,
  `Papers.arxiv_2012_05171.lattice12_covBy_iff`: the twelve-element bounded lattice $T$ and the
  exact 15-edge covering characterization of its Hasse diagram.
- `Papers.arxiv_2012_05171.lattice12_germPairs`, `Papers.arxiv_2012_05171.lattice12_germSet`,
  `Papers.arxiv_2012_05171.lattice12_cogerms`, `Papers.arxiv_2012_05171.lattice12_irrSet`,
  `Papers.arxiv_2012_05171.lattice12_irrSet_card`,
  `Papers.arxiv_2012_05171.lattice12_irrSet_covBy_iff`: the three germs $\{0, \mathrm{mid}, 1\}$
  of $T$ with their cogerms, the seven join-irreducibles $U = \mathrm{Irr}(T)$, and the exact
  6-edge covering characterization of the Hasse diagram of $U$.
- `Papers.arxiv_2012_05171.lattice12_germLatticeSet`,
  `Papers.arxiv_2012_05171.lattice12_germLatticeSet_covBy_iff`,
  `Papers.arxiv_2012_05171.lattice12_germClosure_iso`,
  `Papers.arxiv_2012_05171.lattice12_germClosure_covBy_iff`,
  `Papers.arxiv_2012_05171.lattice12_germClosure_irr`: the ten-element lattice germ set $G_T$,
  the isomorphism $G(U) \simeq G_T$, the exact 13-edge covering characterizations of $G_T$ and
  $G(U)$, and the identification of the three germs and seven base vertices of $G(U)$.

## Source correspondence

- `main.tex` (Section 5, , lines 722–756,
  `arXiv:2012.05171v1`): Paragraph 8 and its three Hasse diagrams ($T$, $U$, and $G(U)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_05171

private lemma card_subtype_of_nodup_list {α : Type*} [Finite α]
    (s : Set α) (l : List α) (hSet : s = {x | x ∈ l}) (hNodup : l.Nodup) :
    Nat.card s = l.length := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  rw [Nat.card_eq_fintype_card]
  have mem_iff : ∀ x : α, x ∈ s ↔ x ∈ l := fun x ↦ by rw [hSet]; rfl
  let e : Fin l.length ≃ s :=
    { toFun := fun i ↦ ⟨l[i], (mem_iff l[i]).mpr (List.getElem_mem i.isLt)⟩
      invFun := fun x ↦ ⟨l.idxOf x.1, List.idxOf_lt_length_iff.mpr ((mem_iff x.1).mp x.2)⟩
      left_inv := fun i ↦ Fin.ext (hNodup.idxOf_getElem (i := i.1) i.2)
      right_inv := fun x ↦
        Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((mem_iff x.1).mp x.2))) }
  exact (Fintype.card_congr e.symm).trans (Fintype.card_fin l.length)

section Lattice12Carrier

/-- The twelve-element bounded lattice $T$ from Section 5 of Bouc's *"Germs in a poset"*, with
three germs (`bot`, `mid`, `top`), seven join-irreducible elements (`a₁`, `a₂`, `b₁`, `b₂`, `c`,
`d₁`, `d₂`), and two remaining elements (`y₁ = b₁ ⊔ c`, `y₂ = c ⊔ b₂`). -/
inductive Lattice12 : Type
  | bot | a₁ | a₂ | mid | c | b₁ | b₂ | y₁ | y₂ | d₁ | d₂ | top
  deriving DecidableEq

/-- Explicit equivalence `Lattice12 ≃ Fin 12`. -/
def lattice12EquivFin12 : Lattice12 ≃ Fin 12 where
  toFun
    | .bot => 0 | .a₁ => 1 | .a₂ => 2 | .mid => 3 | .c => 4 | .b₁ => 5
    | .b₂ => 6 | .y₁ => 7 | .y₂ => 8 | .d₁ => 9 | .d₂ => 10 | .top => 11
  invFun
    | 0 => .bot | 1 => .a₁ | 2 => .a₂ | 3 => .mid | 4 => .c | 5 => .b₁
    | 6 => .b₂ | 7 => .y₁ | 8 => .y₂ | 9 => .d₁ | 10 => .d₂ | 11 => .top
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeLattice12 : Fintype Lattice12 where
  elems := {.bot, .a₁, .a₂, .mid, .c, .b₁, .b₂, .y₁, .y₂, .d₁, .d₂, .top}
  complete x := by cases x <;> simp

/-- Bitmask encoding of elements of `Lattice12` by subsets of its seven join-irreducibles. -/
def lattice12Mask : Lattice12 → Nat
  | .bot => 0 | .a₁ => 1 | .a₂ => 2 | .mid => 3 | .c => 7 | .b₁ => 8
  | .b₂ => 16 | .y₁ => 15 | .y₂ => 23 | .d₁ => 47 | .d₂ => 87 | .top => 127

/-- Decoding of a 7-bit join-irreducible mask into `Lattice12`. -/
def lattice12OfMask : Nat → Lattice12
  | 0 => .bot | 1 => .a₁ | 2 => .a₂ | 3 => .mid | 7 => .c | 8 => .b₁
  | 16 => .b₂ | 15 => .y₁ | 23 => .y₂ | 47 => .d₁ | 87 => .d₂ | _ => .top

/-- Binary join operation on `Lattice12`. -/
def lattice12Sup (x y : Lattice12) : Lattice12 :=
  let m := lattice12Mask x ||| lattice12Mask y
  if (m &&& 8) != 0 && (m &&& 16) != 0 then .top
  else if (m &&& 32) != 0 then .d₁
  else if (m &&& 64) != 0 then .d₂
  else if (m &&& 8) != 0 && (m &&& 7) != 0 then .y₁
  else if (m &&& 16) != 0 && (m &&& 7) != 0 then .y₂
  else lattice12OfMask m

instance instLELattice12 : LE Lattice12 where
  le x y := (lattice12Mask x &&& lattice12Mask y) = lattice12Mask x

instance instDecidableRelLELattice12 : DecidableRel (· ≤ · : Lattice12 → Lattice12 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable ((lattice12Mask x &&& lattice12Mask y) = lattice12Mask x))

private lemma lattice12Mask_injective : Function.Injective lattice12Mask := by
  have h : ∀ x y : Lattice12, lattice12Mask x = lattice12Mask y → x = y := by decide
  exact h

private lemma lattice12Mask_inf (x y : Lattice12) :
    lattice12Mask (lattice12OfMask (lattice12Mask x &&& lattice12Mask y)) =
      lattice12Mask x &&& lattice12Mask y := by
  have h : ∀ u v : Lattice12,
      lattice12Mask (lattice12OfMask (lattice12Mask u &&& lattice12Mask v)) =
        lattice12Mask u &&& lattice12Mask v := by decide
  exact h x y

instance instPartialOrderLattice12 : PartialOrder Lattice12 where
  le_refl x := Nat.and_self (lattice12Mask x)
  le_trans x y z hxy hyz := by
    change (lattice12Mask x &&& lattice12Mask z) = lattice12Mask x
    change (lattice12Mask x &&& lattice12Mask y) = lattice12Mask x at hxy
    change (lattice12Mask y &&& lattice12Mask z) = lattice12Mask y at hyz
    rw [← hxy, Nat.and_assoc, hyz]
  le_antisymm x y hxy hyx := by
    change (lattice12Mask x &&& lattice12Mask y) = lattice12Mask x at hxy
    change (lattice12Mask y &&& lattice12Mask x) = lattice12Mask y at hyx
    exact lattice12Mask_injective (by rw [← hxy, Nat.and_comm, hyx])
  lt x y := x ≤ y ∧ ¬ y ≤ x
  lt_iff_le_not_ge _ _ := Iff.rfl

instance instDecidableRelLTLattice12 : DecidableRel (· < · : Lattice12 → Lattice12 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

instance instLatticeLattice12 : Lattice Lattice12 where
  sup := lattice12Sup
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le x y z hxz hyz := by
    have hMid : ∀ w : Lattice12, (.a₁ ≤ w ∧ .a₂ ≤ w) → .mid ≤ w := by decide
    have hY1 : ∀ w : Lattice12, ((.a₁ ≤ w ∨ .a₂ ≤ w) ∧ .b₁ ≤ w) → .y₁ ≤ w := by decide
    have hY2 : ∀ w : Lattice12, ((.a₁ ≤ w ∨ .a₂ ≤ w) ∧ .b₂ ≤ w) → .y₂ ≤ w := by decide
    have hTop : ∀ w : Lattice12, (.b₁ ≤ w ∧ .b₂ ≤ w) → .top ≤ w := by decide
    have hCases : ∀ u v : Lattice12,
        lattice12Sup u v = u ∨ lattice12Sup u v = v ∨
        (lattice12Sup u v = .mid ∧ (.a₁ ≤ u ∨ .a₁ ≤ v) ∧ (.a₂ ≤ u ∨ .a₂ ≤ v)) ∨
        (lattice12Sup u v = .y₁ ∧ (.a₁ ≤ u ∨ .a₁ ≤ v ∨ .a₂ ≤ u ∨ .a₂ ≤ v) ∧
          (.b₁ ≤ u ∨ .b₁ ≤ v)) ∨
        (lattice12Sup u v = .y₂ ∧ (.a₁ ≤ u ∨ .a₁ ≤ v ∨ .a₂ ≤ u ∨ .a₂ ≤ v) ∧
          (.b₂ ≤ u ∨ .b₂ ≤ v)) ∨
        (lattice12Sup u v = .top ∧ (.b₁ ≤ u ∨ .b₁ ≤ v) ∧ (.b₂ ≤ u ∨ .b₂ ≤ v)) := by decide
    change lattice12Sup x y ≤ z
    rcases hCases x y with
        h | h | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> rw [h]
    · exact hxz
    · exact hyz
    · exact hMid z ⟨h1.elim (·.trans hxz) (·.trans hyz), h2.elim (·.trans hxz) (·.trans hyz)⟩
    · refine hY1 z ⟨?_, h2.elim (·.trans hxz) (·.trans hyz)⟩
      rcases h1 with h0 | h0 | h0 | h0 <;>
        [exact Or.inl (h0.trans hxz); exact Or.inl (h0.trans hyz);
         exact Or.inr (h0.trans hxz); exact Or.inr (h0.trans hyz)]
    · refine hY2 z ⟨?_, h2.elim (·.trans hxz) (·.trans hyz)⟩
      rcases h1 with h0 | h0 | h0 | h0 <;>
        [exact Or.inl (h0.trans hxz); exact Or.inl (h0.trans hyz);
         exact Or.inr (h0.trans hxz); exact Or.inr (h0.trans hyz)]
    · exact hTop z ⟨h1.elim (·.trans hxz) (·.trans hyz), h2.elim (·.trans hxz) (·.trans hyz)⟩
  inf x y := lattice12OfMask (lattice12Mask x &&& lattice12Mask y)
  inf_le_left x y := by
    change (lattice12Mask (lattice12OfMask (lattice12Mask x &&& lattice12Mask y)) &&&
      lattice12Mask x) = lattice12Mask (lattice12OfMask (lattice12Mask x &&& lattice12Mask y))
    rw [lattice12Mask_inf, Nat.and_comm, ← Nat.and_assoc, Nat.and_self]
  inf_le_right x y := by
    change (lattice12Mask (lattice12OfMask (lattice12Mask x &&& lattice12Mask y)) &&&
      lattice12Mask y) = lattice12Mask (lattice12OfMask (lattice12Mask x &&& lattice12Mask y))
    rw [lattice12Mask_inf, Nat.and_assoc, Nat.and_self]
  le_inf x y z hxy hxz := by
    change (lattice12Mask x &&&
      lattice12Mask (lattice12OfMask (lattice12Mask y &&& lattice12Mask z))) = lattice12Mask x
    change (lattice12Mask x &&& lattice12Mask y) = lattice12Mask x at hxy
    change (lattice12Mask x &&& lattice12Mask z) = lattice12Mask x at hxz
    rw [lattice12Mask_inf, ← Nat.and_assoc, hxy, hxz]

instance instBoundedOrderLattice12 : BoundedOrder Lattice12 where
  top := .top
  le_top := by decide
  bot := .bot
  bot_le := by decide

/-- The lattice `Lattice12` has `Fintype` cardinality `12`. -/
theorem lattice12_fintype_card : Fintype.card Lattice12 = 12 := by
  simpa using Fintype.card_congr lattice12EquivFin12

/-- The lattice `Lattice12` has `Nat.card` cardinality `12`. -/
theorem lattice12_card : Nat.card Lattice12 = 12 := by
  rw [Nat.card_eq_fintype_card, lattice12_fintype_card]

/-- Exact covering-relation characterization of the Hasse diagram of `Lattice12`, certifying all
`15` cover edges displayed in the first diagram of Paragraph 8. -/
theorem lattice12_covBy_iff (x y : Lattice12) :
    x ⋖ y ↔ (x, y) ∈
      [(.bot, .a₁), (.bot, .a₂), (.bot, .b₁), (.bot, .b₂),
       (.a₁, .mid), (.a₂, .mid), (.mid, .c),
       (.b₁, .y₁), (.c, .y₁), (.c, .y₂), (.b₂, .y₂),
       (.y₁, .d₁), (.y₂, .d₂), (.d₁, .top), (.d₂, .top)] := by
  have hDec : ∀ a b : Lattice12,
      (a < b ∧ ∀ z : Lattice12, a < z → ¬ z < b) ↔
        (a, b) ∈ [(.bot, .a₁), (.bot, .a₂), (.bot, .b₁), (.bot, .b₂),
          (.a₁, .mid), (.a₂, .mid), (.mid, .c),
          (.b₁, .y₁), (.c, .y₁), (.c, .y₂), (.b₂, .y₂),
          (.y₁, .d₁), (.y₂, .d₂), (.d₁, .top), (.d₂, .top)] := by decide
  exact hDec x y

private lemma covBy_subtype_iff_of_list {S : Set Lattice12} {l : List Lattice12}
    (hS : ∀ z : Lattice12, z ∈ S ↔ z ∈ l) (edges : List (Lattice12 × Lattice12))
    (hDec : ∀ a ∈ l, ∀ b ∈ l,
      ((a < b ∧ ∀ z ∈ l, a < z → ¬ z < b) ↔ (a, b) ∈ edges))
    (x y : ↥S) :
    x ⋖ y ↔ ((x : Lattice12), (y : Lattice12)) ∈ edges := by
  have hIff : x ⋖ y ↔ ((x : Lattice12) < (y : Lattice12) ∧
      ∀ z ∈ l, (x : Lattice12) < z → ¬ z < (y : Lattice12)) :=
    and_congr_right' ⟨fun h z hzl hxz ↦ @h ⟨z, (hS z).mpr hzl⟩ hxz,
      fun h z hxz ↦ h z.1 ((hS z.1).mp z.2) hxz⟩
  exact hIff.trans (hDec x.1 ((hS x.1).mp x.2) y.1 ((hS y.1).mp y.2))

end Lattice12Carrier

section GermsAndJoinIrreducibles

private lemma lattice12_isLUB_of_pair {u a b : Lattice12}
    (ha : a < u) (hb : b < u) (hSup : u ≤ a ⊔ b) : IsLUB (Set.Iio u) u :=
  ⟨mem_upperBounds.mpr fun _ hx ↦ hx.le, mem_lowerBounds.mpr fun _ hw ↦
    hSup.trans (sup_le (mem_upperBounds.mp hw a ha) (mem_upperBounds.mp hw b hb))⟩

private lemma lattice12_isGLB_of_pair {v a b : Lattice12}
    (ha : v < a) (hb : v < b) (hInf : a ⊓ b ≤ v) : IsGLB (Set.Ioi v) v :=
  ⟨mem_lowerBounds.mpr fun _ hx ↦ hx.le, mem_upperBounds.mpr fun _ hw ↦
    (le_inf (mem_lowerBounds.mp hw a ha) (mem_lowerBounds.mp hw b hb)).trans hInf⟩

/-- Explicit germ pairs `(.bot, .bot)`, `(.mid, .c)`, and `(.top, .top)` in `Lattice12`. -/
theorem lattice12_germPairs :
    IsGermPair Lattice12.bot .bot ∧
      IsGermPair Lattice12.mid .c ∧
      IsGermPair Lattice12.top .top := by
  have hBot : IsGermPair Lattice12.bot .bot :=
    isGermPair_iff.mpr ⟨le_rfl,
      ⟨mem_upperBounds.mpr fun _ hx ↦ hx.le, mem_lowerBounds.mpr fun _ _ ↦ bot_le⟩,
      lattice12_isGLB_of_pair (a := .a₁) (b := .b₁) (by decide) (by decide) (by decide),
      by decide, by decide, fun x hx y hy _ ↦
        (by decide : ∀ u v : Lattice12, u ∈ Set.Icc Lattice12.bot .bot →
          v ∈ Set.Icc Lattice12.bot .bot → u ≤ v ∨ v ≤ u) x y hx hy⟩
  have hMid : IsGermPair Lattice12.mid .c :=
    isGermPair_iff.mpr ⟨by decide,
      lattice12_isLUB_of_pair (a := .a₁) (b := .a₂) (by decide) (by decide) (by decide),
      lattice12_isGLB_of_pair (a := .y₁) (b := .y₂) (by decide) (by decide) (by decide),
      by decide, by decide, fun x hx y hy _ ↦
        (by decide : ∀ u v : Lattice12, u ∈ Set.Icc Lattice12.mid .c →
          v ∈ Set.Icc Lattice12.mid .c → u ≤ v ∨ v ≤ u) x y hx hy⟩
  have hTop : IsGermPair Lattice12.top .top :=
    isGermPair_iff.mpr ⟨le_rfl,
      lattice12_isLUB_of_pair (a := .d₁) (b := .d₂) (by decide) (by decide) (by decide),
      ⟨mem_lowerBounds.mpr fun _ hx ↦ hx.le, mem_upperBounds.mpr fun _ _ ↦ le_top⟩,
      by decide, by decide, fun x hx y hy _ ↦
        (by decide : ∀ u v : Lattice12, u ∈ Set.Icc Lattice12.top .top →
          v ∈ Set.Icc Lattice12.top .top → u ≤ v ∨ v ≤ u) x y hx hy⟩
  exact ⟨hBot, hMid, hTop⟩

/-- The set of germs of `Lattice12` is `{.bot, .mid, .top}`. -/
theorem lattice12_germSet : germSet Lattice12 = {.bot, .mid, .top} := by
  obtain ⟨hBotPair, hMidPair, hTopPair⟩ := lattice12_germPairs
  have hNotUB : ∀ u b : Lattice12, (∀ x : Lattice12, x < u → x ≤ b) → ¬ u ≤ b → ¬ IsGerm u :=
    fun _ b hIio hNotLe hu ↦
      hNotLe (mem_lowerBounds.mp hu.isLUB_Iio.2 b (mem_upperBounds.mpr hIio))
  ext u
  rw [mem_germSet_iff]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · cases u
    · exact Set.mem_insert _ _
    · exact False.elim (hNotUB .a₁ .bot (by decide) (by decide) hu)
    · exact False.elim (hNotUB .a₂ .bot (by decide) (by decide) hu)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact False.elim (hNotUB .c .mid (by decide) (by decide) hu)
    · exact False.elim (hNotUB .b₁ .bot (by decide) (by decide) hu)
    · exact False.elim (hNotUB .b₂ .bot (by decide) (by decide) hu)
    · obtain ⟨v, hv⟩ := isGerm_iff.mp hu
      have hvCases : v = .y₁ ∨ v = .d₁ ∨ v = .top :=
        (by decide : ∀ w : Lattice12, .y₁ ≤ w → w = .y₁ ∨ w = .d₁ ∨ w = .top) v hv.le
      rcases hvCases with rfl | rfl | rfl
      · exact False.elim ((by decide : ¬ Lattice12.d₁ ≤ .y₁)
          (mem_upperBounds.mp hv.isGLB_Ioi.2 .d₁ (mem_lowerBounds.mpr fun x hx ↦
            (by decide : ∀ u : Lattice12, .y₁ < u → .d₁ ≤ u) x hx)))
      · exact False.elim ((by decide : ¬ Lattice12.top ≤ .d₁)
          (mem_upperBounds.mp hv.isGLB_Ioi.2 .top (mem_lowerBounds.mpr fun x hx ↦
            (by decide : ∀ u : Lattice12, .d₁ < u → .top ≤ u) x hx)))
      · exact False.elim ((by decide : ¬ (Lattice12.b₂ < .y₁ ∨ Lattice12.y₁ ≤ .b₂))
          (hv.lt_or_le_of_le (by decide : Lattice12.b₂ ≤ .top)))
    · obtain ⟨v, hv⟩ := isGerm_iff.mp hu
      have hvCases : v = .y₂ ∨ v = .d₂ ∨ v = .top :=
        (by decide : ∀ w : Lattice12, .y₂ ≤ w → w = .y₂ ∨ w = .d₂ ∨ w = .top) v hv.le
      rcases hvCases with rfl | rfl | rfl
      · exact False.elim ((by decide : ¬ Lattice12.d₂ ≤ .y₂)
          (mem_upperBounds.mp hv.isGLB_Ioi.2 .d₂ (mem_lowerBounds.mpr fun x hx ↦
            (by decide : ∀ u : Lattice12, .y₂ < u → .d₂ ≤ u) x hx)))
      · exact False.elim ((by decide : ¬ Lattice12.top ≤ .d₂)
          (mem_upperBounds.mp hv.isGLB_Ioi.2 .top (mem_lowerBounds.mpr fun x hx ↦
            (by decide : ∀ u : Lattice12, .d₂ < u → .top ≤ u) x hx)))
      · exact False.elim ((by decide : ¬ (Lattice12.b₁ < .y₂ ∨ Lattice12.y₂ ≤ .b₁))
          (hv.lt_or_le_of_le (by decide : Lattice12.b₁ ≤ .top)))
    · exact False.elim (hNotUB .d₁ .y₁ (by decide) (by decide) hu)
    · exact False.elim (hNotUB .d₂ .y₂ (by decide) (by decide) hu)
    · simp
  · rintro (rfl | rfl | rfl) <;>
      [exact isGerm_iff.mpr ⟨.bot, hBotPair⟩; exact isGerm_iff.mpr ⟨.c, hMidPair⟩;
       exact isGerm_iff.mpr ⟨.top, hTopPair⟩]

/-- Cogerms of the three germs of `Lattice12`: `cogerm(.bot) = .bot`, `cogerm(.mid) = .c`, and
`cogerm(.top) = .top`. -/
theorem lattice12_cogerms
    (hBot : IsGerm Lattice12.bot) (hMid : IsGerm Lattice12.mid) (hTop : IsGerm Lattice12.top) :
    cogerm hBot = .bot ∧ cogerm hMid = .c ∧ cogerm hTop = .top :=
  ⟨(cogerm_unique hBot lattice12_germPairs.1).symm,
    (cogerm_unique hMid lattice12_germPairs.2.1).symm,
    (cogerm_unique hTop lattice12_germPairs.2.2).symm⟩

private lemma lattice12_supIrred_of_dec {e : Lattice12}
    (hNotBot : ¬ e ≤ .bot)
    (hIrr : ∀ a b : Lattice12, a ⊔ b = e → a = e ∨ b = e) : SupIrred e :=
  ⟨fun hMin ↦ hNotBot (hMin bot_le), fun a b hab ↦ hIrr a b hab⟩

/-- The set of join-irreducible elements of `Lattice12` is
`{.a₁, .a₂, .b₁, .b₂, .c, .d₁, .d₂}`. -/
theorem lattice12_irrSet :
    joinIrreducibleSet Lattice12 = {.a₁, .a₂, .b₁, .b₂, .c, .d₁, .d₂} := by
  ext u
  rw [mem_joinIrreducibleSet_iff]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · cases u
    · exact False.elim (hu.not_isMin isMin_bot)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rcases hu.2 (by decide : Lattice12.a₁ ⊔ .a₂ = .mid) with h | h <;>
        exact False.elim (by revert h; decide)
    · simp
    · simp
    · simp
    · rcases hu.2 (by decide : Lattice12.b₁ ⊔ .c = .y₁) with h | h <;>
        exact False.elim (by revert h; decide)
    · rcases hu.2 (by decide : Lattice12.c ⊔ .b₂ = .y₂) with h | h <;>
        exact False.elim (by revert h; decide)
    · simp
    · simp
    · rcases hu.2 (by decide : Lattice12.d₁ ⊔ .d₂ = .top) with h | h <;>
        exact False.elim (by revert h; decide)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact lattice12_supIrred_of_dec (by decide) (by decide)

/-- The join-irreducible poset `U = ↥(joinIrreducibleSet Lattice12)` has cardinality `7`. -/
theorem lattice12_irrSet_card : Nat.card ↥(joinIrreducibleSet Lattice12) = 7 :=
  card_subtype_of_nodup_list (joinIrreducibleSet Lattice12)
    [.a₁, .a₂, .b₁, .b₂, .c, .d₁, .d₂]
    (by rw [lattice12_irrSet]; ext x; cases x <;> decide) (by decide)

/-- Exact covering-relation characterization of the Hasse diagram of the join-irreducible subposet
`U = ↥(joinIrreducibleSet Lattice12)`, certifying all `6` cover edges displayed in the second
diagram of Paragraph 8. -/
theorem lattice12_irrSet_covBy_iff (x y : ↥(joinIrreducibleSet Lattice12)) :
    x ⋖ y ↔ ((x : Lattice12), (y : Lattice12)) ∈
      [(.a₁, .c), (.a₂, .c), (.b₁, .d₁), (.c, .d₁), (.c, .d₂), (.b₂, .d₂)] :=
  covBy_subtype_iff_of_list (l := [.a₁, .a₂, .b₁, .b₂, .c, .d₁, .d₂])
    (fun z ↦ by rw [lattice12_irrSet]; cases z <;> decide)
    [(.a₁, .c), (.a₂, .c), (.b₁, .d₁), (.c, .d₁), (.c, .d₂), (.b₂, .d₂)] (by decide) x y

end GermsAndJoinIrreducibles

section GermClosureAndGermLattice

private lemma lattice12_irr_mem_iff (e : Lattice12) :
    e ∈ joinIrreducibleSet Lattice12 ↔
      e = .a₁ ∨ e = .a₂ ∨ e = .b₁ ∨ e = .b₂ ∨ e = .c ∨ e = .d₁ ∨ e = .d₂ := by
  rw [lattice12_irrSet]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma lattice12_irrUpperMeet_eq {t m : Lattice12}
    (hLB : ∀ e : Lattice12,
      (e = .a₁ ∨ e = .a₂ ∨ e = .b₁ ∨ e = .b₂ ∨ e = .c ∨ e = .d₁ ∨ e = .d₂) → t < e → m ≤ e)
    (hUB : irrUpperMeet t ≤ m) : irrUpperMeet t = m := by
  refine le_antisymm hUB ?_
  rw [irrUpperMeet_def]
  refine Finset.le_inf fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, lattice12_irr_mem_iff] at he
  exact hLB e he.1 he.2

private lemma lattice12_irrLowerJoin_eq {t j : Lattice12}
    (hUB : ∀ e : Lattice12,
      (e = .a₁ ∨ e = .a₂ ∨ e = .b₁ ∨ e = .b₂ ∨ e = .c ∨ e = .d₁ ∨ e = .d₂) → e < t → e ≤ j)
    (hLB : j ≤ irrLowerJoin t) : irrLowerJoin t = j := by
  refine le_antisymm ?_ hLB
  rw [irrLowerJoin_def]
  refine Finset.sup_le fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, lattice12_irr_mem_iff] at he
  exact hUB e he.1 he.2

/-- The lattice germ set `G_{Lattice12}` equals
`joinIrreducibleSet Lattice12 ∪ {.bot, .mid, .top}`, consisting of `10` elements (excluding `.y₁`
and `.y₂`). -/
theorem lattice12_germLatticeSet :
    germLatticeSet Lattice12 = joinIrreducibleSet Lattice12 ∪ {.bot, .mid, .top} := by
  rw [germLatticeSet_def]
  have hIrrMem : ∀ e : Lattice12,
      (e = .a₁ ∨ e = .a₂ ∨ e = .b₁ ∨ e = .b₂ ∨ e = .c ∨ e = .d₁ ∨ e = .d₂) →
      e ∈ joinIrreducibleSet Lattice12 := fun e he ↦ (lattice12_irr_mem_iff e).mpr he
  have hNotIrr : ∀ u : Lattice12, (u = .bot ∨ u = .mid ∨ u = .y₁ ∨ u = .y₂ ∨ u = .top) →
      u ∉ joinIrreducibleSet Lattice12 := by
    intro u hu hIrr
    rw [lattice12_irr_mem_iff] at hIrr
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> revert hIrr <;> decide
  have hBotSharp : Lattice12.bot ∈ germSharpLatticeSet Lattice12 := by
    refine irrMeetClosure_sdiff_joinIrreducibleSet_subset_germSharpLatticeSet ⟨?_, ?_⟩
    · refine irrMeetClosure_iff_exists_subset.mpr ⟨{.a₁, .b₁}, fun x hx ↦ ?_, ?_⟩
      · rcases hx with rfl | rfl <;> exact hIrrMem _ (by decide)
      · have hFin : (({Lattice12.a₁, .b₁} : Set Lattice12).toFinite.toFinset) = {.a₁, .b₁} := by
          ext x; simp
        rw [hFin, Finset.inf_insert, Finset.inf_singleton]; decide
    · exact hNotIrr .bot (by decide)
  have hTopMeet : Lattice12.top ∈ irrMeetClosure Lattice12 :=
    irrMeetClosure_iff_exists_subset.mpr ⟨∅, Set.empty_subset _, by simp; rfl⟩
  have hTopSharp : Lattice12.top ∈ germSharpLatticeSet Lattice12 :=
    irrMeetClosure_sdiff_joinIrreducibleSet_subset_germSharpLatticeSet
      ⟨hTopMeet, hNotIrr .top (by decide)⟩
  have hUpperC : irrUpperMeet Lattice12.c = .c := by
    refine lattice12_irrUpperMeet_eq (by decide) ?_
    have hm1 : irrUpperMeet Lattice12.c ≤ .d₁ := by
      rw [irrUpperMeet_def]
      exact Finset.inf_le (f := id)
        ((Set.Finite.mem_toFinset _).mpr ⟨hIrrMem .d₁ (by decide), by decide⟩)
    have hm2 : irrUpperMeet Lattice12.c ≤ .d₂ := by
      rw [irrUpperMeet_def]
      exact Finset.inf_le (f := id)
        ((Set.Finite.mem_toFinset _).mpr ⟨hIrrMem .d₂ (by decide), by decide⟩)
    exact (le_inf hm1 hm2).trans (by decide)
  have hUpperMid : irrUpperMeet Lattice12.mid = .c := by
    refine lattice12_irrUpperMeet_eq (by decide) ?_
    rw [irrUpperMeet_def]
    exact Finset.inf_le (f := id)
      ((Set.Finite.mem_toFinset _).mpr ⟨hIrrMem .c (by decide), by decide⟩)
  have hLowerC : irrLowerJoin Lattice12.c = .mid := by
    refine lattice12_irrLowerJoin_eq (by decide) ?_
    have hj1 : Lattice12.a₁ ≤ irrLowerJoin Lattice12.c := by
      rw [irrLowerJoin_def]
      exact Finset.le_sup (f := id)
        ((Set.Finite.mem_toFinset _).mpr ⟨hIrrMem .a₁ (by decide), by decide⟩)
    have hj2 : Lattice12.a₂ ≤ irrLowerJoin Lattice12.c := by
      rw [irrLowerJoin_def]
      exact Finset.le_sup (f := id)
        ((Set.Finite.mem_toFinset _).mpr ⟨hIrrMem .a₂ (by decide), by decide⟩)
    exact (by decide : Lattice12.mid ≤ .a₁ ⊔ .a₂).trans (sup_le hj1 hj2)
  have hMidSharp : Lattice12.mid ∈ germSharpLatticeSet Lattice12 := by
    rw [mem_germSharpLatticeSet_iff]
    have hLimU : irrUpperMeetLimit Lattice12.mid = .c := by
      rw [← irrUpperMeetLimit_irrUpperMeet Lattice12.mid, hUpperMid,
        irrUpperMeetLimit_of_eq hUpperC]
    have hLimL : irrLowerJoinLimit Lattice12.c = .mid := by
      rw [← irrLowerJoinLimit_irrLowerJoin Lattice12.c, hLowerC,
        irrLowerJoinLimit_eq_self_of_notMem (hNotIrr .mid (by decide))]
    rw [hLimU, hLimL]
  have hUpperD1 : irrUpperMeet Lattice12.d₁ = .top := lattice12_irrUpperMeet_eq (by decide) le_top
  have hUpperD2 : irrUpperMeet Lattice12.d₂ = .top := lattice12_irrUpperMeet_eq (by decide) le_top
  have hUpperY1 : irrUpperMeet Lattice12.y₁ = .d₁ := by
    refine lattice12_irrUpperMeet_eq (by decide) ?_
    rw [irrUpperMeet_def]
    exact Finset.inf_le (f := id)
      ((Set.Finite.mem_toFinset _).mpr ⟨hIrrMem .d₁ (by decide), by decide⟩)
  have hUpperY2 : irrUpperMeet Lattice12.y₂ = .d₂ := by
    refine lattice12_irrUpperMeet_eq (by decide) ?_
    rw [irrUpperMeet_def]
    exact Finset.inf_le (f := id)
      ((Set.Finite.mem_toFinset _).mpr ⟨hIrrMem .d₂ (by decide), by decide⟩)
  have hLimTop : irrUpperMeetLimit Lattice12.top = .top :=
    irrUpperMeetLimit_eq_self_of_mem_sdiff hTopMeet (hNotIrr .top (by decide))
  have hNotY1 : Lattice12.y₁ ∉ germSharpLatticeSet Lattice12 := by
    rw [mem_germSharpLatticeSet_iff]
    have hLim : irrUpperMeetLimit Lattice12.y₁ = .top := by
      rw [← irrUpperMeetLimit_irrUpperMeet Lattice12.y₁, hUpperY1,
        ← irrUpperMeetLimit_irrUpperMeet Lattice12.d₁, hUpperD1, hLimTop]
    rw [hLim, irrLowerJoinLimit_eq_self_of_notMem (hNotIrr .top (by decide))]; decide
  have hNotY2 : Lattice12.y₂ ∉ germSharpLatticeSet Lattice12 := by
    rw [mem_germSharpLatticeSet_iff]
    have hLim : irrUpperMeetLimit Lattice12.y₂ = .top := by
      rw [← irrUpperMeetLimit_irrUpperMeet Lattice12.y₂, hUpperY2,
        ← irrUpperMeetLimit_irrUpperMeet Lattice12.d₂, hUpperD2, hLimTop]
    rw [hLim, irrLowerJoinLimit_eq_self_of_notMem (hNotIrr .top (by decide))]; decide
  have hSharpEq : germSharpLatticeSet Lattice12 = {.bot, .mid, .top} := by
    ext u; refine ⟨fun hu ↦ ?_, ?_⟩
    · have huNotIrr : u ∉ joinIrreducibleSet Lattice12 :=
        Set.disjoint_right.mp disjoint_joinIrreducibleSet_germSharpLatticeSet hu
      cases u
      · exact Set.mem_insert _ _
      · exact False.elim (huNotIrr (hIrrMem .a₁ (by decide)))
      · exact False.elim (huNotIrr (hIrrMem .a₂ (by decide)))
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact False.elim (huNotIrr (hIrrMem .c (by decide)))
      · exact False.elim (huNotIrr (hIrrMem .b₁ (by decide)))
      · exact False.elim (huNotIrr (hIrrMem .b₂ (by decide)))
      · exact False.elim (hNotY1 hu)
      · exact False.elim (hNotY2 hu)
      · exact False.elim (huNotIrr (hIrrMem .d₁ (by decide)))
      · exact False.elim (huNotIrr (hIrrMem .d₂ (by decide)))
      · simp
    · rintro (rfl | rfl | rfl) <;> [exact hBotSharp; exact hMidSharp; exact hTopSharp]
  rw [hSharpEq]

/-- Exact covering-relation characterization of the Hasse diagram of `↥(germLatticeSet Lattice12)`,
certifying all `13` cover edges displayed in the third diagram of Paragraph 8. -/
theorem lattice12_germLatticeSet_covBy_iff (x y : ↥(germLatticeSet Lattice12)) :
    x ⋖ y ↔ ((x : Lattice12), (y : Lattice12)) ∈
      [(.bot, .a₁), (.bot, .a₂), (.bot, .b₁), (.bot, .b₂),
       (.a₁, .mid), (.a₂, .mid), (.mid, .c),
       (.b₁, .d₁), (.c, .d₁), (.c, .d₂), (.b₂, .d₂),
       (.d₁, .top), (.d₂, .top)] :=
  covBy_subtype_iff_of_list
    (l := [.bot, .a₁, .a₂, .mid, .c, .b₁, .b₂, .d₁, .d₂, .top])
    (fun z ↦ by rw [lattice12_germLatticeSet, lattice12_irrSet]; cases z <;> decide)
    [(.bot, .a₁), (.bot, .a₂), (.bot, .b₁), (.bot, .b₂),
     (.a₁, .mid), (.a₂, .mid), (.mid, .c),
     (.b₁, .d₁), (.c, .d₁), (.c, .d₂), (.b₂, .d₂),
     (.d₁, .top), (.d₂, .top)] (by decide) x y

/-- Order isomorphism `G(\mathrm{Irr}(Lattice12)) ≃o G_{Lattice12}`. -/
noncomputable def lattice12_germClosure_iso :
    GermClosure ↥(joinIrreducibleSet Lattice12) ≃o ↥(germLatticeSet Lattice12) :=
  germClosureJoinIrreducibleIso Lattice12

/-- Definitional unfolding of `lattice12_germClosure_iso`. -/
theorem lattice12_germClosure_iso_def :
    lattice12_germClosure_iso = germClosureJoinIrreducibleIso Lattice12 := by rfl

@[simp]
lemma coe_lattice12_germClosure_iso_apply
    (s : GermClosure ↥(joinIrreducibleSet Lattice12)) :
    ((lattice12_germClosure_iso s : ↥(germLatticeSet Lattice12)) : Lattice12) =
      germJoinMap (joinIrreducibleSet Lattice12) s :=
  germClosureJoinIrreducibleIso_apply s

/-- Exact `13`-edge covering-relation characterization of the Hasse diagram of
`G(\mathrm{Irr}(Lattice12))` via `germJoinMap`. -/
theorem lattice12_germClosure_covBy_iff
    (s t : GermClosure ↥(joinIrreducibleSet Lattice12)) :
    s ⋖ t ↔ (germJoinMap (joinIrreducibleSet Lattice12) s,
      germJoinMap (joinIrreducibleSet Lattice12) t) ∈
      [(.bot, .a₁), (.bot, .a₂), (.bot, .b₁), (.bot, .b₂),
       (.a₁, .mid), (.a₂, .mid), (.mid, .c),
       (.b₁, .d₁), (.c, .d₁), (.c, .d₂), (.b₂, .d₂),
       (.d₁, .top), (.d₂, .top)] := by
  let e := lattice12_germClosure_iso
  have hIso : s ⋖ t ↔ e s ⋖ e t :=
    ⟨fun h ↦ ⟨e.lt_iff_lt.mpr h.1, fun z hsz hzt ↦ @h.2 (e.symm z)
        (e.lt_iff_lt.mp (by rwa [e.apply_symm_apply]))
        (e.lt_iff_lt.mp (by rwa [e.apply_symm_apply]))⟩,
     fun h ↦ ⟨e.lt_iff_lt.mp h.1, fun z hsz hzt ↦ @h.2 (e z)
        (e.lt_iff_lt.mpr hsz) (e.lt_iff_lt.mpr hzt)⟩⟩
  rw [hIso, lattice12_germLatticeSet_covBy_iff, coe_lattice12_germClosure_iso_apply,
    coe_lattice12_germClosure_iso_apply]

/-- For `U := joinIrreducibleSet Lattice12`, the germ closure `G(U)` has cardinality `10`, is
order-isomorphic to `↥(germLatticeSet Lattice12)`, maps its embedded base `germBase U` onto `U`,
and maps its germs `germSet (GermClosure U)` bijectively onto `{.bot, .mid, .top}`. -/
theorem lattice12_germClosure_irr :
    let U := joinIrreducibleSet Lattice12
    Nat.card (GermClosure U) = 10 ∧
      Nonempty (GermClosure U ≃o ↥(germLatticeSet Lattice12)) ∧
      germJoinMap U '' germSet (GermClosure U) =
        ({Lattice12.bot, Lattice12.mid, Lattice12.top} : Set Lattice12) ∧
      germJoinMap U '' germBase U = U ∧
      Nonempty (↥(germSet (GermClosure U)) ≃
        ({Lattice12.bot, Lattice12.mid, Lattice12.top} : Set Lattice12)) := by
  classical
  intro U
  have hGLCard : Nat.card ↥(germLatticeSet Lattice12) = 10 :=
    card_subtype_of_nodup_list (germLatticeSet Lattice12)
      [.bot, .a₁, .a₂, .mid, .c, .b₁, .b₂, .d₁, .d₂, .top]
      (by rw [lattice12_germLatticeSet, lattice12_irrSet]; ext x; cases x <;> decide) (by decide)
  have hCard10 : Nat.card (GermClosure U) = 10 :=
    (Nat.card_congr lattice12_germClosure_iso.toEquiv).trans hGLCard
  have hImgEq : germClosureImage U = germLatticeSet Lattice12 :=
    germClosureImage_joinIrreducible_eq
  have hExt : IsGermExtensible U := isGermExtensible_joinIrreducible
  have hInj : Function.Injective (germJoinMap U) := isGermExtensible_iff_injective.mp hExt
  have hGermBase : germSet (GermClosure U) = (germBase U)ᶜ := by
    rw [germBase_eq_compl_germSet, compl_compl]
  have hGermMemIff : ∀ s : GermClosure U,
      s ∈ germSet (GermClosure U) ↔
        germJoinMap U s ∈ ({Lattice12.bot, Lattice12.mid, Lattice12.top} : Set Lattice12) := by
    intro s
    rw [hGermBase, Set.mem_compl_iff, mem_germBase_iff]
    have hInGL : germJoinMap U s ∈ germLatticeSet Lattice12 := by
      rw [← hImgEq, mem_germClosureImage_iff]; exact ⟨s, rfl⟩
    rw [lattice12_germLatticeSet, Set.mem_union] at hInGL
    have hNotInU : germJoinMap U s ∉ U ↔
        germJoinMap U s ∈ ({Lattice12.bot, Lattice12.mid, Lattice12.top} : Set Lattice12) := by
      refine ⟨fun hNot ↦ hInGL.resolve_left hNot, fun hMem hU ↦ ?_⟩
      change germJoinMap U s ∈ joinIrreducibleSet Lattice12 at hU
      rw [lattice12_irrSet] at hU
      rcases hMem with h | h | h <;> rw [h] at hU <;> revert hU <;> decide
    rw [← hNotInU]
    refine not_congr ⟨?_, fun hU ↦ ⟨⟨germJoinMap U s, hU⟩,
      hInj (germJoinMap_germEmbed U ⟨germJoinMap U s, hU⟩)⟩⟩
    rintro ⟨u, rfl⟩; rw [germJoinMap_germEmbed]; exact u.2
  have hImageGerms : germJoinMap U '' germSet (GermClosure U) =
      ({Lattice12.bot, Lattice12.mid, Lattice12.top} : Set Lattice12) := by
    ext t; refine ⟨?_, fun ht ↦ ?_⟩
    · rintro ⟨s, hs, rfl⟩; exact (hGermMemIff s).mp hs
    · have htGL : t ∈ germLatticeSet Lattice12 := by
        rw [lattice12_germLatticeSet]; exact Or.inr ht
      rw [← hImgEq, mem_germClosureImage_iff] at htGL
      obtain ⟨s, rfl⟩ := htGL
      exact ⟨s, (hGermMemIff s).mpr ht, rfl⟩
  have hImageBase : germJoinMap U '' germBase U = U := by
    ext t; refine ⟨?_, fun ht ↦ ⟨germEmbed U ⟨t, ht⟩, mem_germBase_iff.mpr ⟨⟨t, ht⟩, rfl⟩,
      germJoinMap_germEmbed U ⟨t, ht⟩⟩⟩
    rintro ⟨s, hs, rfl⟩
    obtain ⟨u, rfl⟩ := mem_germBase_iff.mp hs
    rw [germJoinMap_germEmbed]; exact u.2
  let iso := germClosureImageIso hExt
  have htImg : ∀ t ∈ ({Lattice12.bot, Lattice12.mid, Lattice12.top} : Set Lattice12),
      t ∈ germClosureImage U := fun t ht ↦ by
    rw [hImgEq, lattice12_germLatticeSet]; exact Or.inr ht
  let bij : ↥(germSet (GermClosure U)) ≃
      ({Lattice12.bot, Lattice12.mid, Lattice12.top} : Set Lattice12) :=
    { toFun := fun s ↦ ⟨germJoinMap U s.1, (hGermMemIff s.1).mp s.2⟩
      invFun := fun t ↦ ⟨iso.symm ⟨t.1, htImg t.1 t.2⟩, (hGermMemIff _).mpr (by
        have h1 := congrArg Subtype.val (iso.apply_symm_apply ⟨t.1, htImg t.1 t.2⟩)
        rw [coe_germClosureImageIso_apply] at h1
        rw [h1]; exact t.2)⟩
      left_inv := fun s ↦ Subtype.ext (by
        dsimp only
        have hEq : (⟨germJoinMap U s.1, htImg _ ((hGermMemIff s.1).mp s.2)⟩ :
            germClosureImage U) = iso s.1 :=
          Subtype.ext (coe_germClosureImageIso_apply hExt s.1).symm
        rw [hEq, iso.symm_apply_apply])
      right_inv := fun t ↦ Subtype.ext (by
        have h1 := congrArg Subtype.val (iso.apply_symm_apply ⟨t.1, htImg t.1 t.2⟩)
        rwa [coe_germClosureImageIso_apply] at h1) }
  exact ⟨hCard10, ⟨lattice12_germClosure_iso⟩, hImageGerms, hImageBase, ⟨bij⟩⟩

end GermClosureAndGermLattice

end Papers.arxiv_2012_05171
