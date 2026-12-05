module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Kim, "On $k$-rainbow domination in
   middle graphs", arXiv:2011.08635 (v1), https://arxiv.org/abs/2011.08635v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2011_08635.Defs

/-!
# Middle 3-Rainbow Domination Number of Stars and Double Stars (`arXiv:2011.08635v1`)

Exact evaluations of $\gamma_{r3}^\star$ on canonical stars `SimpleGraph.starGraph` ($K_{1,n-1}$,
$n \ge 2$) and double stars `SimpleGraph.doubleStar` ($DS_{p,q}$, $p, q \ge 1$), used in the
base cases of Section 2 (`thm:tree-order`) and Section 4 (`thm:trees`).

## Main declarations

- `Papers.arxiv_2011_08635.middleRainbowDomNumber_starGraph`
- `Papers.arxiv_2011_08635.middleRainbowDomNumber_doubleStar`

## Source correspondence

- `main.tex` (`arXiv:2011.08635v1`), Section 2 (lines 346–348)
  and Section 4 (lines 919–921).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08635

open SimpleGraph Finset

section StarsAndDoubleStars

/-- For every star $K_{1, n-1}$ (`starGraph r`) on $n \ge 2$ vertices,
$\gamma_{r3}^\star(K_{1, n-1}) = n + 1$. -/
theorem middleRainbowDomNumber_starGraph {V : Type*} [Fintype V] (r : V)
    (hV : 2 ≤ Fintype.card V) [Fintype (starGraph r).edgeSet] :
    middleRainbowDomNumber (starGraph r) 3 = Fintype.card V + 1 := by
  classical
  have ⟨l₀, hl₀⟩ : ∃ l₀ : V, l₀ ≠ r := by
    have h1 : 1 < Fintype.card V := hV
    rw [Fintype.one_lt_card_iff] at h1
    rcases h1 with ⟨a, b, hab⟩
    by_cases ha : a = r
    · exact ⟨b, ha ▸ hab.symm⟩
    · exact ⟨a, ha⟩
  apply le_antisymm
  · let e₀ : (starGraph r).edgeSet := ⟨s(r, l₀), by simp [starGraph_adj, hl₀.symm]⟩
    let g : V ⊕ (starGraph r).edgeSet → Finset (Fin 3) := fun
      | Sum.inl v => if v = r ∨ v = l₀ then ∅ else {0}
      | Sum.inr e => if e = e₀ then Finset.univ else ∅
    have hg : IsMiddleRainbowDomFun (starGraph r) 3 g := by
      rw [isMiddleRainbowDomFun_iff]
      refine ⟨fun v hv c ↦ ?_, fun e he c ↦ ?_⟩
      · have hvr : v = r ∨ v = l₀ := by
          by_contra hnot
          simp [g, hnot] at hv
        rcases hvr with rfl | rfl
        · exact ⟨e₀, by simp [e₀], by simp [g]⟩
        · exact ⟨e₀, by simp [e₀], by simp [g]⟩
      · have hee₀ : e ≠ e₀ := by
          intro heq
          simp only [g, heq, ↓reduceIte] at he
          exact Finset.univ_nonempty.ne_empty he
        have hr_mem : r ∈ (e : Sym2 V) := by
          rcases e with ⟨s, hs⟩
          induction s using Sym2.ind with | _ a b =>
          rw [mem_edgeSet, starGraph_adj] at hs
          simp only [Sym2.mem_iff]
          simpa [eq_comm] using hs.2
        exact Or.inr ⟨e₀, hee₀.symm, ⟨r, hr_mem, by simp [e₀]⟩, by simp [g]⟩
    have hw : middleRainbowDomWeight g = Fintype.card V + 1 := by
      rw [middleRainbowDomWeight_eq_add]
      have hv_sum : ∑ v : V, (g (Sum.inl v)).card = Fintype.card V - 2 := by
        calc
          ∑ v : V, (g (Sum.inl v)).card
              = ∑ v : V, (if ¬(v = r ∨ v = l₀) then 1 else 0) := by
                  refine Finset.sum_congr rfl fun v _ ↦ ?_
                  by_cases h : v = r ∨ v = l₀ <;> simp [g, h]
          _ = (Finset.univ.filter fun v : V ↦ ¬ (v = r ∨ v = l₀)).card :=
              (Finset.card_filter _ _).symm
          _ = (Finset.univ \ ({r, l₀} : Finset V)).card := by
              congr 1; ext v; simp
          _ = Fintype.card V - 2 := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                Finset.card_pair hl₀.symm]
      have he_sum : ∑ e : (starGraph r).edgeSet, (g (Sum.inr e)).card = 3 := by
        calc
          ∑ e : (starGraph r).edgeSet, (g (Sum.inr e)).card
              = ∑ e : (starGraph r).edgeSet, (if e = e₀ then 3 else 0) := by
                  refine Finset.sum_congr rfl fun e _ ↦ ?_
                  by_cases h : e = e₀ <;> simp [g, h]
          _ = 3 := by simp
      rw [hv_sum, he_sum]
      omega
    exact (middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg).trans_eq hw
  · obtain ⟨f, hf, hw⟩ := exists_isMiddleRainbowDomFun_weight_eq (starGraph r) 3
    rw [← hw, middleRainbowDomWeight_eq_add]
    have hm := (isMiddleRainbowDomFun_iff_middleGraph (starGraph r) 3 f).mp hf
    let edgeOf : {v : V // v ≠ r} → (starGraph r).edgeSet := fun v ↦
      ⟨s(r, v.1), by simp [starGraph_adj, v.2.symm]⟩
    have hedgeOf_inj : Function.Injective edgeOf := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
      have hval : s(r, a) = s(r, b) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨_, hab⟩ | ⟨hra, _⟩
      · exact Subtype.ext hab
      · exact absurd hra.symm hb
    have hedgeOf_surj : Function.Surjective edgeOf := by
      rintro ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      rw [mem_edgeSet, starGraph_adj] at hs
      rcases hs.2 with rfl | rfl
      · exact ⟨⟨b, hs.1.symm⟩, rfl⟩
      · exact ⟨⟨a, hs.1⟩, Subtype.ext Sym2.eq_swap⟩
    let eqv : {v : V // v ≠ r} ≃ (starGraph r).edgeSet :=
      Equiv.ofBijective edgeOf ⟨hedgeOf_inj, hedgeOf_surj⟩
    have he_sum : ∑ e : (starGraph r).edgeSet, (f (Sum.inr e)).card =
        ∑ v : {v : V // v ≠ r}, (f (Sum.inr (edgeOf v))).card :=
      (Fintype.sum_equiv eqv (fun v ↦ (f (Sum.inr (edgeOf v))).card)
        (fun e ↦ (f (Sum.inr e)).card) fun _ ↦ rfl).symm
    have hv_sum : ∑ v : V, (f (Sum.inl v)).card =
        (f (Sum.inl r)).card + ∑ v : {v : V // v ≠ r}, (f (Sum.inl v.1)).card := by
      rw [← Finset.add_sum_erase Finset.univ (fun v ↦ (f (Sum.inl v)).card) (Finset.mem_univ r)]
      congr 1
      rw [← Finset.sum_coe_sort (Finset.univ.erase r)]
      let eqvV : {v : V // v ≠ r} ≃ (Finset.univ.erase r : Finset V) :=
        { toFun := fun v ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩
          invFun := fun v ↦ ⟨v.1, (Finset.mem_erase.mp v.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Fintype.sum_equiv eqvV
        (fun v ↦ (f (Sum.inl v.1)).card) (fun v ↦ (f (Sum.inl v.1)).card) fun _ ↦ rfl).symm
    have hcard_sub : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpair_ge : ∀ v : {v : V // v ≠ r},
        1 ≤ (f (Sum.inl v.1)).card + (f (Sum.inr (edgeOf v))).card := fun v ↦ by
      by_cases hfv : f (Sum.inl v.1) = ∅
      · have hadj : ∀ x, (starGraph r).middleGraph.Adj (Sum.inl v.1) x →
            x = Sum.inr (edgeOf v) := by
          intro x hx
          cases x with
          | inl u => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hx)
          | inr e =>
            have hmem : v.1 ∈ (e : Sym2 V) := (middleGraph_adj_inl_inr _ _ _).mp hx
            rcases hedgeOf_surj e with ⟨w, rfl⟩
            have hmem' : v.1 ∈ s(r, w.1) := hmem
            rw [Sym2.mem_iff] at hmem'
            rcases hmem' with hvr | hvw
            · exact absurd hvr v.2
            · have hweq : w = v := Subtype.ext hvw.symm
              subst hweq
              rfl
        have h3 : (f (Sum.inr (edgeOf v))).card = 3 := by
          have hsub : Finset.univ ⊆ f (Sum.inr (edgeOf v)) := fun c _ ↦ by
            obtain ⟨x, hx, hcx⟩ := hm (Sum.inl v.1) hfv c
            rwa [hadj x hx] at hcx
          exact le_antisymm (by simpa using Finset.card_le_univ (f (Sum.inr (edgeOf v))))
            (by simpa using Finset.card_le_card hsub)
        omega
      · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfv)
        omega
    rw [hv_sum, he_sum]
    by_cases h3edge : ∃ v : {v : V // v ≠ r}, (f (Sum.inr (edgeOf v))).card = 3
    · obtain ⟨v₀, hv₀⟩ := h3edge
      have hrest : ∑ v ∈ Finset.univ.erase v₀,
          ((f (Sum.inl v.1)).card + (f (Sum.inr (edgeOf v))).card) ≥
            Fintype.card V - 2 := by
        calc
          ∑ v ∈ Finset.univ.erase v₀,
              ((f (Sum.inl v.1)).card + (f (Sum.inr (edgeOf v))).card)
              ≥ ∑ _v ∈ Finset.univ.erase v₀, 1 :=
                  Finset.sum_le_sum fun v _ ↦ hpair_ge v
          _ = (Finset.univ.erase v₀).card := by simp
          _ = Fintype.card V - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_sub]
              omega
      have hsplit :
          ∑ v : {v : V // v ≠ r},
              ((f (Sum.inl v.1)).card + (f (Sum.inr (edgeOf v))).card)
            = ((f (Sum.inl v₀.1)).card + (f (Sum.inr (edgeOf v₀))).card) +
              ∑ v ∈ Finset.univ.erase v₀,
                ((f (Sum.inl v.1)).card + (f (Sum.inr (edgeOf v))).card) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      have hsum_add :
          (f (Sum.inl r)).card + ∑ v : {v : V // v ≠ r}, (f (Sum.inl v.1)).card +
              ∑ v : {v : V // v ≠ r}, (f (Sum.inr (edgeOf v))).card
            = (f (Sum.inl r)).card +
              ∑ v : {v : V // v ≠ r},
                ((f (Sum.inl v.1)).card + (f (Sum.inr (edgeOf v))).card) := by
        rw [Finset.sum_add_distrib, add_assoc]
      omega
    · push Not at h3edge
      have hv_ne : ∀ v : {v : V // v ≠ r}, f (Sum.inl v.1) ≠ ∅ := fun v hv ↦ by
        have h3 : (f (Sum.inr (edgeOf v))).card = 3 := by
          have hsub : Finset.univ ⊆ f (Sum.inr (edgeOf v)) := fun c _ ↦ by
            obtain ⟨x, hx, hcx⟩ := hm (Sum.inl v.1) hv c
            cases x with
            | inl u => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hx)
            | inr e =>
              rcases hedgeOf_surj e with ⟨w, rfl⟩
              have hmem : v.1 ∈ s(r, w.1) := (middleGraph_adj_inl_inr _ _ _).mp hx
              rw [Sym2.mem_iff] at hmem
              rcases hmem with hvr | hvw
              · exact absurd hvr v.2
              · have hweq : w = v := Subtype.ext hvw.symm
                subst hweq
                exact hcx
          exact le_antisymm (by simpa using Finset.card_le_univ (f (Sum.inr (edgeOf v))))
            (by simpa using Finset.card_le_card hsub)
        exact h3edge v h3
      have hv_ge1 : ∀ v : {v : V // v ≠ r}, 1 ≤ (f (Sum.inl v.1)).card := fun v ↦
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hv_ne v))
      have hv_all : ∑ v : {v : V // v ≠ r}, (f (Sum.inl v.1)).card ≥ Fintype.card V - 1 := by
        calc
          ∑ v : {v : V // v ≠ r}, (f (Sum.inl v.1)).card
              ≥ ∑ _v : {v : V // v ≠ r}, 1 := Finset.sum_le_sum fun v _ ↦ hv_ge1 v
          _ = Fintype.card {v : V // v ≠ r} := by simp
          _ = Fintype.card V - 1 := hcard_sub
      by_cases hfr : f (Sum.inl r) = ∅
      · have hcov : (Finset.univ : Finset (Fin 3)) ⊆
            Finset.univ.biUnion fun v : {v : V // v ≠ r} ↦ f (Sum.inr (edgeOf v)) := by
          intro c _
          obtain ⟨x, hx, hcx⟩ := hm (Sum.inl r) hfr c
          cases x with
          | inl u => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hx)
          | inr e =>
            rcases hedgeOf_surj e with ⟨w, rfl⟩
            exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hcx⟩
        have h3_edges : 3 ≤ ∑ v : {v : V // v ≠ r}, (f (Sum.inr (edgeOf v))).card := by
          calc
            3 = (Finset.univ : Finset (Fin 3)).card := (Finset.card_fin 3).symm
            _ ≤ (Finset.univ.biUnion fun v : {v : V // v ≠ r} ↦
                  f (Sum.inr (edgeOf v))).card := Finset.card_le_card hcov
            _ ≤ ∑ v : {v : V // v ≠ r}, (f (Sum.inr (edgeOf v))).card := Finset.card_biUnion_le
        omega
      · have hfr_pos : 1 ≤ (f (Sum.inl r)).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfr)
        by_cases hall_ne : ∀ v : {v : V // v ≠ r}, f (Sum.inr (edgeOf v)) ≠ ∅
        · have he_all :
              ∑ v : {v : V // v ≠ r}, (f (Sum.inr (edgeOf v))).card ≥ Fintype.card V - 1 := by
            calc
              ∑ v : {v : V // v ≠ r}, (f (Sum.inr (edgeOf v))).card
                  ≥ ∑ _v : {v : V // v ≠ r}, 1 := Finset.sum_le_sum fun v _ ↦
                      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hall_ne v))
              _ = Fintype.card V - 1 := by simp [hcard_sub]
          omega
        · push Not at hall_ne
          obtain ⟨v₀, hv₀⟩ := hall_ne
          have hcov : (Finset.univ : Finset (Fin 3)) ⊆
              f (Sum.inl r) ∪ f (Sum.inl v₀.1) ∪
                (Finset.univ.erase v₀).biUnion fun w : {v : V // v ≠ r} ↦
                  f (Sum.inr (edgeOf w)) := by
            intro c _
            obtain ⟨x, hx, hcx⟩ := hm (Sum.inr (edgeOf v₀)) hv₀ c
            cases x with
            | inl z =>
              have hz : z = r ∨ z = v₀.1 := by
                simpa [edgeOf, Sym2.mem_iff] using (middleGraph_adj_inr_inl _ _ _).mp hx
              rcases hz with rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hcx)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hcx)
            | inr e =>
              rcases hedgeOf_surj e with ⟨w, rfl⟩
              have hne : w ≠ v₀ := by
                intro hweq
                subst hweq
                exact ((middleGraph_adj_inr_inr _ _ _).mp hx).1 rfl
              exact Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hcx⟩)
          have h3_le : 3 ≤ (f (Sum.inl r)).card + (f (Sum.inl v₀.1)).card +
              ∑ w ∈ Finset.univ.erase v₀, (f (Sum.inr (edgeOf w))).card := by
            calc
              3 = (Finset.univ : Finset (Fin 3)).card := (Finset.card_fin 3).symm
              _ ≤ (f (Sum.inl r) ∪ f (Sum.inl v₀.1) ∪
                    (Finset.univ.erase v₀).biUnion fun w : {v : V // v ≠ r} ↦
                      f (Sum.inr (edgeOf w))).card := Finset.card_le_card hcov
              _ ≤ (f (Sum.inl r) ∪ f (Sum.inl v₀.1)).card +
                    ((Finset.univ.erase v₀).biUnion fun w : {v : V // v ≠ r} ↦
                      f (Sum.inr (edgeOf w))).card := Finset.card_union_le _ _
              _ ≤ ((f (Sum.inl r)).card + (f (Sum.inl v₀.1)).card) +
                    ∑ w ∈ Finset.univ.erase v₀, (f (Sum.inr (edgeOf w))).card := by
                  gcongr
                  · exact Finset.card_union_le _ _
                  · exact Finset.card_biUnion_le
          have hv_rest : ∑ v ∈ Finset.univ.erase v₀, (f (Sum.inl v.1)).card ≥
              Fintype.card V - 2 := by
            calc
              ∑ v ∈ Finset.univ.erase v₀, (f (Sum.inl v.1)).card
                  ≥ ∑ _v ∈ Finset.univ.erase v₀, 1 := Finset.sum_le_sum fun v _ ↦ hv_ge1 v
              _ = (Finset.univ.erase v₀).card := by simp
              _ = Fintype.card V - 2 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_sub]
                  omega
          have hv_split : ∑ v : {v : V // v ≠ r}, (f (Sum.inl v.1)).card =
              (f (Sum.inl v₀.1)).card +
                ∑ v ∈ Finset.univ.erase v₀, (f (Sum.inl v.1)).card := by
            rw [← Finset.add_sum_erase Finset.univ
              (fun v : {v : V // v ≠ r} ↦ (f (Sum.inl v.1)).card) (Finset.mem_univ v₀)]
          have he_split : ∑ w : {v : V // v ≠ r}, (f (Sum.inr (edgeOf w))).card =
              (f (Sum.inr (edgeOf v₀))).card +
                ∑ w ∈ Finset.univ.erase v₀, (f (Sum.inr (edgeOf w))).card := by
            rw [← Finset.add_sum_erase Finset.univ
              (fun w : {v : V // v ≠ r} ↦ (f (Sum.inr (edgeOf w))).card) (Finset.mem_univ v₀)]
          omega

/-- For every double star $DS_{p,q}$ (`doubleStar p q`) with $p, q \ge 1$ (order $n = p + q + 2$),
$\gamma_{r3}^\star(DS_{p,q}) = p + q + 3$. -/
theorem middleRainbowDomNumber_doubleStar {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    middleRainbowDomNumber (doubleStar p q) 3 = p + q + 3 := by
  classical
  let mid : (doubleStar p q).edgeSet := ⟨s(.inl none, .inr none), by simp⟩
  let leftE : Fin p → (doubleStar p q).edgeSet :=
    fun i ↦ ⟨s(.inl none, .inl (some i)), by simp⟩
  let rightE : Fin q → (doubleStar p q).edgeSet :=
    fun j ↦ ⟨s(.inr none, .inr (some j)), by simp⟩
  have hleftE_inj : Function.Injective leftE := fun i₁ i₂ h ↦ by
    have hval : s((Sum.inl none : Option (Fin p) ⊕ Option (Fin q)), .inl (some i₁)) =
        s(.inl none, .inl (some i₂)) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hval
    rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Option.some.inj (Sum.inl.inj h2)
    · simp at h1
  have hrightE_inj : Function.Injective rightE := fun j₁ j₂ h ↦ by
    have hval : s((Sum.inr none : Option (Fin p) ⊕ Option (Fin q)), .inr (some j₁)) =
        s(.inr none, .inr (some j₂)) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hval
    rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Option.some.inj (Sum.inr.inj h2)
    · simp at h1
  let edgeSum : (Fin p ⊕ Fin q) ⊕ Unit → (doubleStar p q).edgeSet := fun
    | Sum.inl (Sum.inl i) => leftE i
    | Sum.inl (Sum.inr j) => rightE j
    | Sum.inr () => mid
  have hedgeSum_bij : Function.Bijective edgeSum := by
    refine ⟨?_, ?_⟩
    · rintro ((i₁ | j₁) | ⟨⟩) ((i₂ | j₂) | ⟨⟩) heq
      · exact congrArg (Sum.inl ∘ Sum.inl) (hleftE_inj heq)
      · have hval := congrArg Subtype.val heq
        simp [edgeSum, leftE, rightE] at hval
      · have hval := congrArg Subtype.val heq
        simp [edgeSum, leftE, mid] at hval
      · have hval := congrArg Subtype.val heq
        simp [edgeSum, leftE, rightE] at hval
      · exact congrArg (Sum.inl ∘ Sum.inr) (hrightE_inj heq)
      · have hval := congrArg Subtype.val heq
        simp [edgeSum, rightE, mid] at hval
      · have hval := congrArg Subtype.val heq
        simp [edgeSum, leftE, mid] at hval
      · have hval := congrArg Subtype.val heq
        simp [edgeSum, rightE, mid] at hval
      · rfl
    · rintro ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      rw [mem_edgeSet] at hs
      rcases a with (_ | i) | (_ | j) <;> rcases b with (_ | i') | (_ | j')
      · simp at hs
      · exact ⟨Sum.inl (Sum.inl i'), rfl⟩
      · exact ⟨Sum.inr (), rfl⟩
      · simp at hs
      · exact ⟨Sum.inl (Sum.inl i), Subtype.ext Sym2.eq_swap⟩
      · simp at hs
      · simp at hs
      · simp at hs
      · exact ⟨Sum.inr (), Subtype.ext Sym2.eq_swap⟩
      · simp at hs
      · simp at hs
      · exact ⟨Sum.inl (Sum.inr j'), rfl⟩
      · simp at hs
      · simp at hs
      · exact ⟨Sum.inl (Sum.inr j), Subtype.ext Sym2.eq_swap⟩
      · simp at hs
  let eqv := Equiv.ofBijective edgeSum hedgeSum_bij
  apply le_antisymm
  · let g : (Option (Fin p) ⊕ Option (Fin q)) ⊕ (doubleStar p q).edgeSet → Finset (Fin 3) :=
      fun
      | Sum.inl (.inl none) | Sum.inl (.inr none) => ∅
      | Sum.inl (.inl (some _)) | Sum.inl (.inr (some _)) => {0}
      | Sum.inr e => if e = mid then Finset.univ else ∅
    have hg : IsMiddleRainbowDomFun (doubleStar p q) 3 g := by
      rw [isMiddleRainbowDomFun_iff]
      refine ⟨fun v hv c ↦ ?_, fun e he c ↦ ?_⟩
      · rcases v with (_ | i) | (_ | j)
        · exact ⟨mid, by simp [mid], by simp [g]⟩
        · simp [g] at hv
        · exact ⟨mid, by simp [mid], by simp [g]⟩
        · simp [g] at hv
      · have hne : e ≠ mid := fun h ↦ by
          simp only [g, h, ↓reduceIte] at he
          exact Finset.univ_nonempty.ne_empty he
        rcases hedgeSum_bij.2 e with ⟨(i | j) | ⟨⟩, rfl⟩
        · exact Or.inr ⟨mid, hne.symm, ⟨.inl none, by simp [edgeSum, leftE],
            by simp [mid]⟩, by simp [g]⟩
        · exact Or.inr
            ⟨mid, hne.symm, ⟨.inr none, by simp [edgeSum, rightE],
              by simp [mid]⟩, by simp [g]⟩
        · exact absurd rfl hne
    have hw : middleRainbowDomWeight g = p + q + 3 := by
      rw [middleRainbowDomWeight_eq_add]
      have hv_sum : ∑ v : Option (Fin p) ⊕ Option (Fin q), (g (Sum.inl v)).card = p + q := by
        rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
        simp [g]
      have he_sum : ∑ e : (doubleStar p q).edgeSet, (g (Sum.inr e)).card = 3 := by
        calc
          ∑ e : (doubleStar p q).edgeSet, (g (Sum.inr e)).card
              = ∑ e : (doubleStar p q).edgeSet, (if e = mid then 3 else 0) := by
                  refine Finset.sum_congr rfl fun e _ ↦ ?_
                  by_cases h : e = mid <;> simp [g, h]
          _ = 3 := by simp
      rw [hv_sum, he_sum]
    exact (middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg).trans_eq hw
  · obtain ⟨f, hf, hw⟩ := exists_isMiddleRainbowDomFun_weight_eq (doubleStar p q) 3
    rw [← hw, middleRainbowDomWeight_eq_add]
    have hm := (isMiddleRainbowDomFun_iff_middleGraph (doubleStar p q) 3 f).mp hf
    have hv_sum : ∑ v : Option (Fin p) ⊕ Option (Fin q), (f (Sum.inl v)).card =
        (f (Sum.inl (.inl none))).card + (f (Sum.inl (.inr none))).card +
          ∑ i : Fin p, (f (Sum.inl (.inl (some i)))).card +
          ∑ j : Fin q, (f (Sum.inl (.inr (some j)))).card := by
      rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
      omega
    have he_sum : ∑ e : (doubleStar p q).edgeSet, (f (Sum.inr e)).card =
        (f (Sum.inr mid)).card +
          ∑ i : Fin p, (f (Sum.inr (leftE i))).card +
          ∑ j : Fin q, (f (Sum.inr (rightE j))).card := by
      rw [← Fintype.sum_equiv eqv (fun x ↦ (f (Sum.inr (edgeSum x))).card)
        (fun e ↦ (f (Sum.inr e)).card) fun _ ↦ rfl]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hunit : ∑ u : Unit, (f (Sum.inr (edgeSum (Sum.inr u)))).card =
          (f (Sum.inr mid)).card := Fintype.sum_unique _
      rw [hunit]
      dsimp only [edgeSum]
      omega
    have hl_empty_edge : ∀ i : Fin p, f (Sum.inl (.inl (some i))) = ∅ →
        (f (Sum.inr (leftE i))).card = 3 := fun i hi ↦ by
      have hsub : Finset.univ ⊆ f (Sum.inr (leftE i)) := fun c _ ↦ by
        obtain ⟨x, hx, hcx⟩ := hm (Sum.inl (.inl (some i))) hi c
        cases x with
        | inl u => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hx)
        | inr e =>
          rcases hedgeSum_bij.2 e with ⟨(i' | j') | ⟨⟩, rfl⟩
          · have hmem : (Sum.inl (some i) : Option (Fin p) ⊕ Option (Fin q)) ∈
                (leftE i' : Sym2 _) := (middleGraph_adj_inl_inr _ _ _).mp hx
            simp only [leftE, Sym2.mem_iff, Sum.inl.injEq, Option.some.injEq, reduceCtorEq,
              false_or] at hmem
            subst hmem; exact hcx
          · have hmem : (Sum.inl (some i) : Option (Fin p) ⊕ Option (Fin q)) ∈
                (rightE j' : Sym2 _) := (middleGraph_adj_inl_inr _ _ _).mp hx
            simp [rightE, Sym2.mem_iff] at hmem
          · have hmem : (Sum.inl (some i) : Option (Fin p) ⊕ Option (Fin q)) ∈
                (mid : Sym2 _) := (middleGraph_adj_inl_inr _ _ _).mp hx
            simp [mid, Sym2.mem_iff] at hmem
      exact le_antisymm (by simpa using Finset.card_le_univ (f (Sum.inr (leftE i))))
        (by simpa using Finset.card_le_card hsub)
    have hr_empty_edge : ∀ j : Fin q, f (Sum.inl (.inr (some j))) = ∅ →
        (f (Sum.inr (rightE j))).card = 3 := fun j hj ↦ by
      have hsub : Finset.univ ⊆ f (Sum.inr (rightE j)) := fun c _ ↦ by
        obtain ⟨x, hx, hcx⟩ := hm (Sum.inl (.inr (some j))) hj c
        cases x with
        | inl u => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hx)
        | inr e =>
          rcases hedgeSum_bij.2 e with ⟨(i' | j') | ⟨⟩, rfl⟩
          · have hmem : (Sum.inr (some j) : Option (Fin p) ⊕ Option (Fin q)) ∈
                (leftE i' : Sym2 _) := (middleGraph_adj_inl_inr _ _ _).mp hx
            simp [leftE, Sym2.mem_iff] at hmem
          · have hmem : (Sum.inr (some j) : Option (Fin p) ⊕ Option (Fin q)) ∈
                (rightE j' : Sym2 _) := (middleGraph_adj_inl_inr _ _ _).mp hx
            simp only [rightE, Sym2.mem_iff, Sum.inr.injEq, Option.some.injEq, reduceCtorEq,
              false_or] at hmem
            subst hmem; exact hcx
          · have hmem : (Sum.inr (some j) : Option (Fin p) ⊕ Option (Fin q)) ∈
                (mid : Sym2 _) := (middleGraph_adj_inl_inr _ _ _).mp hx
            simp [mid, Sym2.mem_iff] at hmem
      exact le_antisymm (by simpa using Finset.card_le_univ (f (Sum.inr (rightE j))))
        (by simpa using Finset.card_le_card hsub)
    have hl_pair_ge : ∀ i : Fin p,
        1 ≤ (f (Sum.inl (.inl (some i)))).card + (f (Sum.inr (leftE i))).card := fun i ↦ by
      by_cases hi : f (Sum.inl (.inl (some i))) = ∅
      · rw [hl_empty_edge i hi]; omega
      · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hi); omega
    have hr_pair_ge : ∀ j : Fin q,
        1 ≤ (f (Sum.inl (.inr (some j)))).card + (f (Sum.inr (rightE j))).card := fun j ↦ by
      by_cases hj : f (Sum.inl (.inr (some j))) = ∅
      · rw [hr_empty_edge j hj]; omega
      · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hj); omega
    let leftPairs :=
      ∑ i : Fin p, ((f (Sum.inl (.inl (some i)))).card + (f (Sum.inr (leftE i))).card)
    let rightPairs :=
      ∑ j : Fin q, ((f (Sum.inl (.inr (some j)))).card + (f (Sum.inr (rightE j))).card)
    have hleft_ge : p ≤ leftPairs := by
      calc
        p = ∑ _i : Fin p, 1 := by simp
        _ ≤ leftPairs := Finset.sum_le_sum fun i _ ↦ hl_pair_ge i
    have hright_ge : q ≤ rightPairs := by
      calc
        q = ∑ _j : Fin q, 1 := by simp
        _ ≤ rightPairs := Finset.sum_le_sum fun j _ ↦ hr_pair_ge j
    have h_center_right :
        1 ≤ (f (Sum.inl (.inr none))).card + (f (Sum.inr mid)).card + rightPairs - q := by
      by_cases hre : ∃ j : Fin q, f (Sum.inl (.inr (some j))) = ∅
      · obtain ⟨j₀, hj₀⟩ := hre
        have h3 := hr_empty_edge j₀ hj₀
        have hrest : q - 1 ≤ ∑ j ∈ Finset.univ.erase j₀,
            ((f (Sum.inl (.inr (some j)))).card + (f (Sum.inr (rightE j))).card) := by
          calc
            q - 1 = (Finset.univ.erase j₀ : Finset (Fin q)).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin]
            _ = ∑ _j ∈ Finset.univ.erase j₀, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hr_pair_ge j
        have hsp := Finset.add_sum_erase Finset.univ
          (fun j : Fin q ↦
            (f (Sum.inl (.inr (some j)))).card + (f (Sum.inr (rightE j))).card)
          (Finset.mem_univ j₀)
        omega
      · push Not at hre
        have hr_ne : ∀ j : Fin q, 1 ≤ (f (Sum.inl (.inr (some j)))).card := fun j ↦
          Finset.card_pos.mpr (hre j)
        have hsum_r_leaf : q ≤ ∑ j : Fin q, (f (Sum.inl (.inr (some j)))).card := by
          calc
            q = ∑ _j : Fin q, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hr_ne j
        by_cases hcr : (f (Sum.inl (.inr none))).card + (f (Sum.inr mid)).card +
            ∑ j : Fin q, (f (Sum.inr (rightE j))).card = 0
        · have hfcR : f (Sum.inl (.inr none)) = ∅ := by
            rw [← Finset.card_eq_zero]; omega
          obtain ⟨x, hx, hcx⟩ := hm (Sum.inl (.inr none)) hfcR 0
          exfalso
          cases x with
          | inl u => exact ((middleGraph_adj_inl_inl _ _ _).mp hx)
          | inr e =>
            rcases hedgeSum_bij.2 e with ⟨(i | j) | ⟨⟩, rfl⟩
            · have hmem : (Sum.inr none : Option (Fin p) ⊕ Option (Fin q)) ∈
                  (leftE i : Sym2 _) := (middleGraph_adj_inl_inr _ _ _).mp hx
              simp [leftE, Sym2.mem_iff] at hmem
            · have hc0 : 0 < (f (Sum.inr (rightE j))).card := Finset.card_pos.mpr ⟨0, hcx⟩
              have hle : (f (Sum.inr (rightE j))).card ≤ ∑ j' : Fin q,
                  (f (Sum.inr (rightE j'))).card :=
                Finset.single_le_sum (fun j' _ ↦ Nat.zero_le ((f (Sum.inr (rightE j'))).card))
                  (Finset.mem_univ j)
              omega
            · have hc0 : 0 < (f (Sum.inr mid)).card := Finset.card_pos.mpr ⟨0, hcx⟩
              omega
        · dsimp only [rightPairs]
          rw [Finset.sum_add_distrib]
          omega
    have h_center_left :
        1 ≤ (f (Sum.inl (.inl none))).card + (f (Sum.inr mid)).card + leftPairs - p := by
      by_cases hle : ∃ i : Fin p, f (Sum.inl (.inl (some i))) = ∅
      · obtain ⟨i₀, hi₀⟩ := hle
        have h3 := hl_empty_edge i₀ hi₀
        have hrest : p - 1 ≤ ∑ i ∈ Finset.univ.erase i₀,
            ((f (Sum.inl (.inl (some i)))).card + (f (Sum.inr (leftE i))).card) := by
          calc
            p - 1 = (Finset.univ.erase i₀ : Finset (Fin p)).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin]
            _ = ∑ _i ∈ Finset.univ.erase i₀, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hl_pair_ge i
        have hsp := Finset.add_sum_erase Finset.univ
          (fun i : Fin p ↦ (f (Sum.inl (.inl (some i)))).card + (f (Sum.inr (leftE i))).card)
          (Finset.mem_univ i₀)
        omega
      · push Not at hle
        have hl_ne : ∀ i : Fin p, 1 ≤ (f (Sum.inl (.inl (some i)))).card := fun i ↦
          Finset.card_pos.mpr (hle i)
        have hsum_l_leaf : p ≤ ∑ i : Fin p, (f (Sum.inl (.inl (some i)))).card := by
          calc
            p = ∑ _i : Fin p, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hl_ne i
        by_cases hcl : (f (Sum.inl (.inl none))).card + (f (Sum.inr mid)).card +
            ∑ i : Fin p, (f (Sum.inr (leftE i))).card = 0
        · have hfcL : f (Sum.inl (.inl none)) = ∅ := by
            rw [← Finset.card_eq_zero]; omega
          obtain ⟨x, hx, hcx⟩ := hm (Sum.inl (.inl none)) hfcL 0
          exfalso
          cases x with
          | inl u => exact ((middleGraph_adj_inl_inl _ _ _).mp hx)
          | inr e =>
            rcases hedgeSum_bij.2 e with ⟨(i | j) | ⟨⟩, rfl⟩
            · have hc0 : 0 < (f (Sum.inr (leftE i))).card := Finset.card_pos.mpr ⟨0, hcx⟩
              have hle' : (f (Sum.inr (leftE i))).card ≤ ∑ i' : Fin p,
                  (f (Sum.inr (leftE i'))).card :=
                Finset.single_le_sum (fun i' _ ↦ Nat.zero_le ((f (Sum.inr (leftE i'))).card))
                  (Finset.mem_univ i)
              omega
            · have hmem : (Sum.inl none : Option (Fin p) ⊕ Option (Fin q)) ∈
                  (rightE j : Sym2 _) := (middleGraph_adj_inl_inr _ _ _).mp hx
              simp [rightE, Sym2.mem_iff] at hmem
            · have hc0 : 0 < (f (Sum.inr mid)).card := Finset.card_pos.mpr ⟨0, hcx⟩
              omega
        · dsimp only [leftPairs]
          rw [Finset.sum_add_distrib]
          omega
    by_cases hl_emp : ∃ i : Fin p, f (Sum.inl (.inl (some i))) = ∅
    · obtain ⟨i₀, hi₀⟩ := hl_emp
      have h3 := hl_empty_edge i₀ hi₀
      have hrest : p - 1 ≤ ∑ i ∈ Finset.univ.erase i₀,
          ((f (Sum.inl (.inl (some i)))).card + (f (Sum.inr (leftE i))).card) := by
        calc
          p - 1 = (Finset.univ.erase i₀ : Finset (Fin p)).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin]
          _ = ∑ _i ∈ Finset.univ.erase i₀, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hl_pair_ge i
      have hsp := Finset.add_sum_erase Finset.univ
        (fun i : Fin p ↦ (f (Sum.inl (.inl (some i)))).card + (f (Sum.inr (leftE i))).card)
        (Finset.mem_univ i₀)
      rw [hv_sum, he_sum]
      have hlp : leftPairs = ∑ i : Fin p, (f (Sum.inl (.inl (some i)))).card +
          ∑ i : Fin p, (f (Sum.inr (leftE i))).card := Finset.sum_add_distrib
      have hrp : rightPairs = ∑ j : Fin q, (f (Sum.inl (.inr (some j)))).card +
          ∑ j : Fin q, (f (Sum.inr (rightE j))).card := Finset.sum_add_distrib
      omega
    · by_cases hr_emp : ∃ j : Fin q, f (Sum.inl (.inr (some j))) = ∅
      · obtain ⟨j₀, hj₀⟩ := hr_emp
        have h3 := hr_empty_edge j₀ hj₀
        have hrest : q - 1 ≤ ∑ j ∈ Finset.univ.erase j₀,
            ((f (Sum.inl (.inr (some j)))).card + (f (Sum.inr (rightE j))).card) := by
          calc
            q - 1 = (Finset.univ.erase j₀ : Finset (Fin q)).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin]
            _ = ∑ _j ∈ Finset.univ.erase j₀, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hr_pair_ge j
        have hsp := Finset.add_sum_erase Finset.univ
          (fun j : Fin q ↦ (f (Sum.inl (.inr (some j)))).card + (f (Sum.inr (rightE j))).card)
          (Finset.mem_univ j₀)
        rw [hv_sum, he_sum]
        have hlp : leftPairs = ∑ i : Fin p, (f (Sum.inl (.inl (some i)))).card +
            ∑ i : Fin p, (f (Sum.inr (leftE i))).card := Finset.sum_add_distrib
        have hrp : rightPairs = ∑ j : Fin q, (f (Sum.inl (.inr (some j)))).card +
            ∑ j : Fin q, (f (Sum.inr (rightE j))).card := Finset.sum_add_distrib
        omega
      · push Not at hl_emp hr_emp
        have hsum_l_leaf : p ≤ ∑ i : Fin p, (f (Sum.inl (.inl (some i)))).card := by
          calc
            p = ∑ _i : Fin p, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr (hl_emp i)
        have hsum_r_leaf : q ≤ ∑ j : Fin q, (f (Sum.inl (.inr (some j)))).card := by
          calc
            q = ∑ _j : Fin q, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun j _ ↦ Finset.card_pos.mpr (hr_emp j)
        let midCluster := (f (Sum.inl (.inl none))).card + (f (Sum.inl (.inr none))).card +
          (f (Sum.inr mid)).card + ∑ i : Fin p, (f (Sum.inr (leftE i))).card +
          ∑ j : Fin q, (f (Sum.inr (rightE j))).card
        have hmid_ge3 : 3 ≤ midCluster := by
          by_contra hlt
          have hle2 : midCluster ≤ 2 := by omega
          by_cases hmid0 : f (Sum.inr mid) = ∅
          · have hcov : (Finset.univ : Finset (Fin 3)) ⊆
                f (Sum.inl (.inl none)) ∪ f (Sum.inl (.inr none)) ∪
                  Finset.univ.biUnion (fun i : Fin p ↦ f (Sum.inr (leftE i))) ∪
                  Finset.univ.biUnion (fun j : Fin q ↦ f (Sum.inr (rightE j))) := by
              intro c _
              obtain ⟨x, hx, hcx⟩ := hm (Sum.inr mid) hmid0 c
              cases x with
              | inl u =>
                have hu : u = .inl none ∨ u = .inr none := by
                  simpa [mid, Sym2.mem_iff] using (middleGraph_adj_inr_inl _ _ _).mp hx
                rcases hu with rfl | rfl
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_left _ hcx))
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ hcx))
              | inr e =>
                rcases hedgeSum_bij.2 e with ⟨(i | j) | ⟨⟩, rfl⟩
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hcx⟩))
                · exact Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hcx⟩)
                · exact absurd rfl ((middleGraph_adj_inr_inr _ _ _).mp hx).1
            have hcard_cov := Finset.card_le_card hcov
            have h3 : 3 ≤ (f (Sum.inl (.inl none))).card + (f (Sum.inl (.inr none))).card +
                ∑ i : Fin p, (f (Sum.inr (leftE i))).card +
                ∑ j : Fin q, (f (Sum.inr (rightE j))).card := by
              calc
                3 = (Finset.univ : Finset (Fin 3)).card := (Finset.card_fin 3).symm
                _ ≤ _ := hcard_cov
                _ ≤ _ := by
                  refine (Finset.card_union_le _ _).trans ?_
                  gcongr
                  · refine (Finset.card_union_le _ _).trans ?_
                    gcongr
                    · exact Finset.card_union_le _ _
                    · exact Finset.card_biUnion_le
                  · exact Finset.card_biUnion_le
            omega
          · have hmid_pos : 1 ≤ (f (Sum.inr mid)).card :=
              Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hmid0)
            have hcL_cov : f (Sum.inl (.inl none)) = ∅ →
                3 ≤ (f (Sum.inr mid)).card + ∑ i : Fin p, (f (Sum.inr (leftE i))).card :=
              fun hc ↦ by
              have hcov : (Finset.univ : Finset (Fin 3)) ⊆ f (Sum.inr mid) ∪
                  Finset.univ.biUnion (fun i : Fin p ↦ f (Sum.inr (leftE i))) := by
                intro c _
                obtain ⟨x, hx, hcx⟩ := hm (Sum.inl (.inl none)) hc c
                cases x with
                | inl u => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hx)
                | inr e =>
                  rcases hedgeSum_bij.2 e with ⟨(i | j) | ⟨⟩, rfl⟩
                  · exact Finset.mem_union_right _
                      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hcx⟩)
                  · have hmem : (Sum.inl none : Option (Fin p) ⊕ Option (Fin q)) ∈
                        (rightE j : Sym2 _) := (middleGraph_adj_inl_inr _ _ _).mp hx
                    simp [rightE, Sym2.mem_iff] at hmem
                  · exact Finset.mem_union_left _ hcx
              calc
                3 = (Finset.univ : Finset (Fin 3)).card := (Finset.card_fin 3).symm
                _ ≤ _ := Finset.card_le_card hcov
                _ ≤ (f (Sum.inr mid)).card +
                    (Finset.univ.biUnion fun i : Fin p ↦ f (Sum.inr (leftE i))).card :=
                    Finset.card_union_le _ _
                _ ≤ _ := by gcongr; exact Finset.card_biUnion_le
            have hcR_cov : f (Sum.inl (.inr none)) = ∅ →
                3 ≤ (f (Sum.inr mid)).card + ∑ j : Fin q, (f (Sum.inr (rightE j))).card :=
              fun hc ↦ by
              have hcov : (Finset.univ : Finset (Fin 3)) ⊆ f (Sum.inr mid) ∪
                  Finset.univ.biUnion (fun j : Fin q ↦ f (Sum.inr (rightE j))) := by
                intro c _
                obtain ⟨x, hx, hcx⟩ := hm (Sum.inl (.inr none)) hc c
                cases x with
                | inl u => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hx)
                | inr e =>
                  rcases hedgeSum_bij.2 e with ⟨(i | j) | ⟨⟩, rfl⟩
                  · have hmem : (Sum.inr none : Option (Fin p) ⊕ Option (Fin q)) ∈
                        (leftE i : Sym2 _) := (middleGraph_adj_inl_inr _ _ _).mp hx
                    simp [leftE, Sym2.mem_iff] at hmem
                  · exact Finset.mem_union_right _
                      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hcx⟩)
                  · exact Finset.mem_union_left _ hcx
              calc
                3 = (Finset.univ : Finset (Fin 3)).card := (Finset.card_fin 3).symm
                _ ≤ _ := Finset.card_le_card hcov
                _ ≤ (f (Sum.inr mid)).card +
                    (Finset.univ.biUnion fun j : Fin q ↦ f (Sum.inr (rightE j))).card :=
                    Finset.card_union_le _ _
                _ ≤ _ := by gcongr; exact Finset.card_biUnion_le
            by_cases hcL0 : f (Sum.inl (.inl none)) = ∅
            · have := hcL_cov hcL0; omega
            · by_cases hcR0 : f (Sum.inl (.inr none)) = ∅
              · have := hcR_cov hcR0; omega
              · have hposL := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hcL0)
                have hposR := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hcR0)
                omega
        rw [hv_sum, he_sum]
        omega

end StarsAndDoubleStars

end Papers.arxiv_2011_08635

end
