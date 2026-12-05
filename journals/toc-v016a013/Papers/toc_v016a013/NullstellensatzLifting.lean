module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Garg, Mika Göös, Pritish Kamath,
   Dmitry Sokolov, "Monotone Circuit Lower Bounds from Resolution", toc-v016a013, DOI:
   https://doi.org/10.4086/toc.2020.v016a013. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import Papers.toc_v016a013.Defs
public import Papers.toc_v016a013.GraphPHP
public import Papers.toc_v016a013.Translations
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Logics.Propositional.Algebraic.Boolean
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Combination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nullstellensatz Refutation of Onto-Functional Graph PHP and Unary-Lifting (`paper.md:142-145`)

This module formalizes the algebraic half of Corollary 3.5:

* `ns_refutableInDegree_ontoFuncGraphPHP`: degree-`≤ d` Nullstellensatz refutation of
  `BipartitePHP.formula` over any commutative ring `R`.
* `bsTree`: binary-search partition of unity of degree `≤ Nat.clog 2 m` over the `x'` variables of
  `unaryLiftedCNF`, divisible by the `x'`-prefix of every `goodClause`.
* `ns_refutableInDegree_unaryLifted` and `ns_refutableInDegree_rename`: lifting of degree-`d`
  Nullstellensatz refutations to `unaryLiftedCNF m F` in degree `≤ d * (Nat.clog 2 m + 2)`.
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic

/-! ### Part 3: Binary-search partition of unity (`bsTree`) and degree-`O(log m)` Nullstellensatz -/

section NullstellensatzLifting

variable {R : Type*} [CommRing R]

/-- Auxiliary degree bound for polynomial substitution `MvPolynomial.aeval f p`: if every
`f v` has `totalDegree ≤ D`, then `(aeval f p).totalDegree ≤ p.totalDegree * D`. -/
private theorem totalDegree_aeval_le {σ τ : Type*} (f : σ → MvPolynomial τ R) {D : ℕ}
    (hf : ∀ v, (f v).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : (algebraMap R (MvPolynomial τ R) (p.coeff m)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  rw [hC, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ v ∈ m.support, (MvPolynomial.aeval f (MvPolynomial.X v ^ m v)).totalDegree
      ≤ ∑ v ∈ m.support, m v * D := by
        refine sum_le_sum fun v _ => ?_
        rw [map_pow, MvPolynomial.aeval_X]
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf v))
    _ = (∑ v ∈ m.support, m v) * D := (Finset.sum_mul _ _ _).symm
    _ = m.degree * D := rfl
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right D (MvPolynomial.le_totalDegree hm)

/-- Expansion of `∏_{e ∈ S} (1 - X e) = ∑_{T ⊆ S} (-1)^|T| ∏_{e ∈ T} X e`. -/
private theorem prod_one_sub_X {σ : Type*} (S : Finset σ) :
    ∏ e ∈ S, (1 - MvPolynomial.X e : MvPolynomial σ R) =
      ∑ T ∈ S.powerset, ((-1 : MvPolynomial σ R) ^ T.card) * ∏ e ∈ T, MvPolynomial.X e := by
  classical
  have h1 : ∏ e ∈ S, (1 - MvPolynomial.X e : MvPolynomial σ R) =
      ∏ e ∈ S, ((-MvPolynomial.X e : MvPolynomial σ R) + 1) := by
    refine prod_congr rfl fun e _ => by ring
  rw [h1, Finset.prod_add]
  refine sum_congr rfl fun T _ => ?_
  simp only [prod_const_one, mul_one]
  rw [show (∏ e ∈ T, (-MvPolynomial.X e : MvPolynomial σ R)) =
      ∏ e ∈ T, ((-1 : MvPolynomial σ R) * MvPolynomial.X e) from
    prod_congr rfl fun e _ => by ring]
  rw [Finset.prod_mul_distrib, prod_const]

/-- `toBoolPoly` of a list of positive literals `S.toList.map (·, true)` equals
`∏_{e ∈ S} (1 - X e)`. -/
private theorem toBoolPoly_pos_list {σ : Type*} (S : Finset σ) :
    Clause.toBoolPoly R (S.toList.map fun e => (e, true)) =
      ∏ e ∈ S, (1 - MvPolynomial.X e : MvPolynomial σ R) := by
  classical
  have hgen : ∀ L : List σ,
      Clause.toBoolPoly R (L.map fun e => (e, true)) =
        (L.map fun e => (1 - MvPolynomial.X e : MvPolynomial σ R)).prod := by
    intro L
    induction L with
    | nil => simp [Clause.toBoolPoly_nil]
    | cons a tl ih =>
      simp only [List.map_cons, Clause.toBoolPoly_cons, Literal.truthPoly,
        ↓reduceIte, List.prod_cons, ih]
  rw [hgen, Finset.prod_eq_multiset_prod, ← Finset.coe_toList S, Multiset.map_coe,
    Multiset.prod_coe]

/-- `toBoolPoly` of `[(e₁, false), (e₂, false)]` equals `X e₁ * X e₂`. -/
private theorem toBoolPoly_pair_false {σ : Type*} (e₁ e₂ : σ) :
    Clause.toBoolPoly R [(e₁, false), (e₂, false)] =
      (MvPolynomial.X e₁ * MvPolynomial.X e₂ : MvPolynomial σ R) := by
  simp [Clause.toBoolPoly_cons, Clause.toBoolPoly_nil, Literal.truthPoly]

/-- **Unlifted Nullstellensatz refutation of `G.formula`** over ANY commutative ring `R` in degree
at most `d` (`2 ≤ d`, `∀ u, deg u ≤ d`, `∀ v, deg v ≤ d`), using ONLY `G.formula.toBoolPolys R`
(no `boolAxioms` needed). -/
theorem ns_refutableInDegree_ontoFuncGraphPHP {n d : ℕ} (hd : 2 ≤ d) (G : BipartitePHP n)
    (hL : ∀ u, (G.incL u).card ≤ d) (hR : ∀ v, (G.incR v).card ≤ d) :
    NS.RefutableInDegree (G.formula.toBoolPolys R) d := by
  classical
  let V := {e : Fin (n + 1) × Fin n // e ∈ G.edges}
  -- Helper: for any subset `S : Finset V` with `|S| ≤ d` whose positive clause and negative pair
  -- clauses belong to `G.formula`, `1 - ∑_{e ∈ S} X e` has an NS proof from `G.formula.toBoolPolys
  -- R`
  -- of degree `≤ d`.
  have hstar : ∀ (S : Finset V), S.card ≤ d →
      (S.toList.map fun e => (e, true)) ∈ G.formula →
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → [(e₁, false), (e₂, false)] ∈ G.formula) →
      ∃ P : Fin (G.formula.toBoolPolys R).length → MvPolynomial V R,
        NS.IsProof (G.formula.toBoolPolys R) P (1 - ∑ e ∈ S, MvPolynomial.X e) ∧
        NS.degree (G.formula.toBoolPolys R) P ≤ d := by
    intro S hSd hpos hpair
    -- Identity: `1 - ∑_{e ∈ S} X e = ∏_{e ∈ S} (1 - X e) - ∑_{T ⊆ S, |T| ≥ 2} (-1)^|T| ∏_{e ∈ T} X
    -- e`.
    let bigT := S.powerset.filter fun T => 2 ≤ T.card
    have hid : (1 - ∑ e ∈ S, (MvPolynomial.X e : MvPolynomial V R)) =
        (∏ e ∈ S, (1 - MvPolynomial.X e)) +
          ∑ T ∈ bigT, (-((-1 : MvPolynomial V R) ^ T.card)) * ∏ e ∈ T, MvPolynomial.X e := by
      have hexp := prod_one_sub_X (R := R) S
      -- Partition `S.powerset` into `|T| = 0`, `|T| = 1`, and `|T| ≥ 2`.
      have hpart : ∑ T ∈ S.powerset, ((-1 : MvPolynomial V R) ^ T.card) * ∏ e ∈ T,
        MvPolynomial.X e =
          1 - (∑ e ∈ S, MvPolynomial.X e) +
            ∑ T ∈ bigT, ((-1 : MvPolynomial V R) ^ T.card) * ∏ e ∈ T, MvPolynomial.X e := by
        let small01 := S.powerset.filter fun T => T.card < 2
        have hdisj : Disjoint small01 bigT := by
          rw [Finset.disjoint_left]; intro T h1 h2
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hunion : small01 ∪ bigT = S.powerset := by
          ext T
          simp only [mem_union, small01, bigT, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            by_cases hlt : T.card < 2
            · exact .inl ⟨h, hlt⟩
            · exact .inr ⟨h, by omega⟩
        rw [← hunion, sum_union hdisj]
        congr 1
        have h01 : small01 = insert ∅ (S.image fun e => ({e} : Finset V)) := by
          ext T
          simp only [small01, mem_filter, mem_powerset, mem_insert, mem_image]
          constructor
          · rintro ⟨hTS, hlt⟩
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
            · left; exact card_eq_zero.mp h0
            · obtain ⟨e, rfl⟩ := card_eq_one.mp h1
              exact .inr ⟨e, hTS (mem_singleton_self e), rfl⟩
          · rintro (rfl | ⟨e, heS, rfl⟩)
            · exact ⟨empty_subset _, by simp⟩
            · exact ⟨singleton_subset_iff.mpr heS, by simp⟩
        rw [h01, sum_insert (by simp), sum_image (fun _ _ _ _ h => singleton_injective h)]
        simp [sub_eq_add_neg, Finset.sum_neg_distrib]
      rw [hexp, hpart]
      have hneg : ∑ T ∈ bigT, (-((-1 : MvPolynomial V R) ^ T.card)) * ∏ e ∈ T, MvPolynomial.X e =
          - ∑ T ∈ bigT, ((-1 : MvPolynomial V R) ^ T.card) * ∏ e ∈ T, MvPolynomial.X e := by
        rw [← Finset.sum_neg_distrib]
        exact sum_congr rfl fun T _ => by ring
      rw [hneg]; ring
    -- Build index set `Option bigT`: `none` for positive clause, `some T` for each `T ∈ bigT`.
    have hpick (T : Finset V) (hT : T ∈ bigT) :
        ∃ (e₁ e₂ : V), e₁ ∈ T ∧ e₂ ∈ T ∧ e₁ ≠ e₂ := by
      have h2 : 1 < T.card := by have := (mem_filter.mp hT).2; omega
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h2
      exact ⟨e₁, e₂, he₁, he₂, hne⟩
    let idxSet : Finset (Option (Finset V)) := insert none (bigT.image some)
    let fIdx : Option (Finset V) → MvPolynomial V R
      | none => Clause.toBoolPoly R (S.toList.map fun e => (e, true))
      | some T =>
        if hT : T ∈ bigT then
          let e₁ := (hpick T hT).choose
          let e₂ := (hpick T hT).choose_spec.choose
          Clause.toBoolPoly R [(e₁, false), (e₂, false)]
        else 0
    let gIdx : Option (Finset V) → MvPolynomial V R
      | none => 1
      | some T =>
        if hT : T ∈ bigT then
          let e₁ := (hpick T hT).choose
          let e₂ := (hpick T hT).choose_spec.choose
          (-((-1 : MvPolynomial V R) ^ T.card)) * ∏ e ∈ (T.erase e₁).erase e₂, MvPolynomial.X e
        else 0
    have hsum_eq : ∑ t ∈ idxSet, fIdx t * gIdx t = 1 - ∑ e ∈ S, MvPolynomial.X e := by
      rw [hid, show idxSet = insert none (bigT.image some) from rfl,
        sum_insert (by simp), sum_image (fun _ _ _ _ h => Option.some.inj h)]
      simp only [fIdx, gIdx, mul_one, toBoolPoly_pos_list]
      congr 1
      refine sum_congr rfl fun T hT => ?_
      simp only [hT, ↓reduceDIte, toBoolPoly_pair_false]
      set e₁ := (hpick T hT).choose
      set e₂ := (hpick T hT).choose_spec.choose
      have he₁ : e₁ ∈ T := (hpick T hT).choose_spec.choose_spec.1
      have he₂ : e₂ ∈ T := (hpick T hT).choose_spec.choose_spec.2.1
      have hne : e₁ ≠ e₂ := (hpick T hT).choose_spec.choose_spec.2.2
      have he₂' : e₂ ∈ T.erase e₁ := mem_erase.mpr ⟨hne.symm, he₂⟩
      have hprod : MvPolynomial.X e₁ * MvPolynomial.X e₂ *
          ∏ e ∈ (T.erase e₁).erase e₂, (MvPolynomial.X e : MvPolynomial V R) =
          ∏ e ∈ T, MvPolynomial.X e := by
        rw [mul_assoc, Finset.mul_prod_erase (T.erase e₁) _ he₂', Finset.mul_prod_erase T _ he₁]
      calc (MvPolynomial.X e₁ * MvPolynomial.X e₂) *
            ((-((-1 : MvPolynomial V R) ^ T.card)) * ∏ e ∈ (T.erase e₁).erase e₂, MvPolynomial.X e)
          = (-((-1 : MvPolynomial V R) ^ T.card)) *
              (MvPolynomial.X e₁ * MvPolynomial.X e₂ *
                ∏ e ∈ (T.erase e₁).erase e₂, MvPolynomial.X e) := by ring
        _ = (-((-1 : MvPolynomial V R) ^ T.card)) * ∏ e ∈ T, MvPolynomial.X e := by rw [hprod]
    obtain ⟨P, hPproof, hPdeg⟩ := NS.exists_isProof_of_sum (F := G.formula.toBoolPolys R)
      idxSet fIdx gIdx
      (fun t ht => by
        rcases mem_insert.mp ht with rfl | ht'
        · exact List.mem_map.mpr ⟨_, hpos, rfl⟩
        · obtain ⟨T, hT, rfl⟩ := mem_image.mp ht'
          simp only [fIdx, hT, ↓reduceDIte]
          have hTS : T ⊆ S := mem_powerset.mp (mem_filter.mp hT).1
          have h1 := (hpick T hT).choose_spec.choose_spec
          exact List.mem_map.mpr ⟨_, hpair _ (hTS h1.1) _ (hTS h1.2.1) h1.2.2, rfl⟩)
      (d := d)
      (fun t ht _ => by
        rcases mem_insert.mp ht with rfl | ht'
        · simp only [fIdx, gIdx, MvPolynomial.totalDegree_one, add_zero]
          refine (Clause.totalDegree_toBoolPoly_le _).trans ?_
          simpa using hSd
        · obtain ⟨T, hT, rfl⟩ := mem_image.mp ht'
          simp only [fIdx, gIdx, hT, ↓reduceDIte]
          have hTS : T ⊆ S := mem_powerset.mp (mem_filter.mp hT).1
          have hTle : T.card ≤ d := (card_le_card hTS).trans hSd
          have hTge2 : 2 ≤ T.card := (mem_filter.mp hT).2
          have h1 := (hpick T hT).choose_spec.choose_spec
          have hf_deg : (Clause.toBoolPoly R [((hpick T hT).choose, false),
              ((hpick T hT).choose_spec.choose, false)]).totalDegree ≤ 2 :=
            (Clause.totalDegree_toBoolPoly_le _).trans (by simp)
          have hsign_deg : (-((-1 : MvPolynomial V R) ^ T.card)).totalDegree = 0 := by
            rw [MvPolynomial.totalDegree_neg]
            have h1' : (-1 : MvPolynomial V R) ^ T.card = MvPolynomial.C ((-1 : R) ^ T.card) := by
              rw [map_pow, map_neg, map_one]
            rw [h1', MvPolynomial.totalDegree_C]
          have hprod_deg :
              (∏ e ∈ (T.erase (hpick T hT).choose).erase (hpick T hT).choose_spec.choose,
                (MvPolynomial.X e : MvPolynomial V R)).totalDegree ≤ T.card - 2 := by
            refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
            calc ∑ e ∈ (T.erase _).erase _, (MvPolynomial.X e : MvPolynomial V R).totalDegree
                ≤ ∑ _e ∈ (T.erase _).erase _, 1 :=
                  sum_le_sum fun _ _ => MvPolynomial.totalDegree_X_le _
              _ = ((T.erase (hpick T hT).choose).erase (hpick T hT).choose_spec.choose).card := by
                simp
              _ = T.card - 2 := by
                have he₂' : (hpick T hT).choose_spec.choose ∈ T.erase (hpick T hT).choose :=
                  mem_erase.mpr ⟨h1.2.2.symm, h1.2.1⟩
                rw [card_erase_of_mem he₂', card_erase_of_mem h1.1]; omega
          have hg_deg : ((-((-1 : MvPolynomial V R) ^ T.card)) *
              ∏ e ∈ (T.erase (hpick T hT).choose).erase (hpick T hT).choose_spec.choose,
                MvPolynomial.X e).totalDegree ≤ T.card - 2 := by
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [hsign_deg, zero_add]; exact hprod_deg
          omega)
    rw [hsum_eq] at hPproof
    exact ⟨P, hPproof, hPdeg⟩
  -- Apply `hstar` to every pigeon `u : Fin (n + 1)` and every hole `v : Fin n`, then sum!
  have hL_proof (u : Fin (n + 1)) := hstar (G.incL u) (hL u)
    (G.pigeonClause_mem_formula u)
    (fun _ he₁ _ he₂ hne => G.funcClause_mem_formula u he₁ he₂ hne)
  have hR_proof (v : Fin n) := hstar (G.incR v) (hR v)
    (G.ontoClause_mem_formula v)
    (fun _ he₁ _ he₂ hne => G.injClause_mem_formula v he₁ he₂ hne)
  let PL (u : Fin (n + 1)) := (hL_proof u).choose
  let PR (v : Fin n) := (hR_proof v).choose
  let Ptot : Fin (G.formula.toBoolPolys R).length → MvPolynomial V R := fun i =>
    (∑ u : Fin (n + 1), PL u i) - ∑ v : Fin n, PR v i
  refine ⟨Ptot, ?_, ?_⟩
  · -- Verify `∑ i, F_i * Ptot i = 1`.
    unfold NS.IsProof
    have hsum1 : ∑ i : Fin (G.formula.toBoolPolys R).length,
        (G.formula.toBoolPolys R).get i * Ptot i =
        (∑ u : Fin (n + 1), ∑ i, (G.formula.toBoolPolys R).get i * PL u i) -
          (∑ v : Fin n, ∑ i, (G.formula.toBoolPolys R).get i * PR v i) := by
      simp only [Ptot, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
    rw [hsum1]
    have h1 : ∀ u, ∑ i, (G.formula.toBoolPolys R).get i * PL u i =
        1 - ∑ e ∈ G.incL u, MvPolynomial.X e := fun u => (hL_proof u).choose_spec.1
    have h2 : ∀ v, ∑ i, (G.formula.toBoolPolys R).get i * PR v i =
        1 - ∑ e ∈ G.incR v, MvPolynomial.X e := fun v => (hR_proof v).choose_spec.1
    simp only [h1, h2, Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hedgeL : ∑ u : Fin (n + 1), ∑ e ∈ G.incL u, (MvPolynomial.X e : MvPolynomial V R) =
        ∑ e : V, MvPolynomial.X e := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext e; simp
      · intro u₁ _ u₂ _ hne
        change Disjoint (G.incL u₁) (G.incL u₂)
        rw [Finset.disjoint_left]
        intro e ha hb
        rw [BipartitePHP.mem_incL] at ha hb
        exact hne (ha.symm.trans hb)
    have hedgeR : ∑ v : Fin n, ∑ e ∈ G.incR v, (MvPolynomial.X e : MvPolynomial V R) =
        ∑ e : V, MvPolynomial.X e := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext e; simp
      · intro v₁ _ v₂ _ hne
        change Disjoint (G.incR v₁) (G.incR v₂)
        rw [Finset.disjoint_left]
        intro e ha hb
        rw [BipartitePHP.mem_incR] at ha hb
        exact hne (ha.symm.trans hb)
    rw [hedgeL, hedgeR]
    push_cast; ring
  · -- Verify degree `≤ d`.
    rw [NS.degree_le_iff]
    intro i _
    have hPL_deg (u : Fin (n + 1)) :
        PL u i = 0 ∨ ((G.formula.toBoolPolys R).get i).totalDegree + (PL u i).totalDegree ≤ d := by
      by_cases hz : PL u i = 0
      · exact .inl hz
      · exact .inr ((NS.degree_le_iff.mp (hL_proof u).choose_spec.2) i hz)
    have hPR_deg (v : Fin n) :
        PR v i = 0 ∨ ((G.formula.toBoolPolys R).get i).totalDegree + (PR v i).totalDegree ≤ d := by
      by_cases hz : PR v i = 0
      · exact .inl hz
      · exact .inr ((NS.degree_le_iff.mp (hR_proof v).choose_spec.2) i hz)
    -- Bound `(Ptot i).totalDegree ≤ d - ((G.formula.toBoolPolys R).get i).totalDegree` whenever
    -- `Ptot i ≠ 0`!
    have hdeg_le_fi : ((G.formula.toBoolPolys R).get i).totalDegree ≤ d := by
      have hmem : (G.formula.toBoolPolys R).get i ∈ G.formula.toBoolPolys R := List.get_mem _ i
      obtain ⟨c, hcF, hceq⟩ := List.mem_map.mp hmem
      rw [← hceq]
      exact (Clause.totalDegree_toBoolPoly_le c).trans
        ((BipartitePHP.formula_nodup_and_length hd G hL hR c hcF).2)
    have hPtot_deg : (Ptot i).totalDegree ≤ d - ((G.formula.toBoolPolys R).get i).totalDegree := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun u _ => ?_)
        rcases hPL_deg u with hz | hle
        · rw [hz, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
        · omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ => ?_)
        rcases hPR_deg v with hz | hle
        · rw [hz, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
        · omega
    omega

/-- Binary-search partition of unity `bsTree e l r j` over the `x'` variables of `LiftedVar n m`
for interval `[l, r)` (`0 ≤ l < r ≤ m`). -/
noncomputable def bsTree {n m : ℕ} (e : Fin n) (l r : ℕ) (hlr : l < r) (hrm : r ≤ m) :
    Fin m → MvPolynomial (LiftedVar n m) R :=
  if h1 : l + 1 = r then
    fun j => if j.val = l then 1 else 0
  else
    let mid := (l + r) / 2
    let xMid : MvPolynomial (LiftedVar n m) R := MvPolynomial.X (.inl (.inr (e, ⟨mid, by omega⟩)))
    fun j => xMid * bsTree e l mid (by omega) (by omega) j +
      (1 - xMid) * bsTree e mid r (by omega) hrm j
termination_by r - l

/-- `bsTree e l r j = 0` outside `[l, r)`. -/
private theorem bsTree_eq_zero_of_not_mem {n m : ℕ} (e : Fin n) (l r : ℕ) (hlr : l < r)
    (hrm : r ≤ m) (j : Fin m) (hj : j.val < l ∨ r ≤ j.val) :
    bsTree (R := R) e l r hlr hrm j = 0 := by
  by_cases h1 : l + 1 = r
  · rw [bsTree]; simp only [h1, ↓reduceDIte]
    have : j.val ≠ l := by omega
    simp [this]
  · rw [bsTree]; simp only [h1, ↓reduceDIte]
    set mid := (l + r) / 2
    have hL := bsTree_eq_zero_of_not_mem e l mid (by omega) (by omega) j (by omega)
    have hR := bsTree_eq_zero_of_not_mem e mid r (by omega) hrm j (by omega)
    rw [hL, hR]; ring
termination_by r - l

/-- `bsTree e l r` forms a partition of unity: `∑ j : Fin m, bsTree e l r j = 1`. -/
private theorem sum_bsTree {n m : ℕ} (e : Fin n) (l r : ℕ) (hlr : l < r) (hrm : r ≤ m) :
    ∑ j : Fin m, bsTree (R := R) e l r hlr hrm j = 1 := by
  by_cases h1 : l + 1 = r
  · have hbs : bsTree (R := R) e l r hlr hrm = fun j => if j.val = l then 1 else 0 := by
      rw [bsTree]; simp only [h1, ↓reduceDIte]
    rw [hbs]
    have hmem : (⟨l, by omega⟩ : Fin m) ∈ (univ : Finset (Fin m)) := mem_univ _
    rw [Finset.sum_eq_single ⟨l, by omega⟩]
    · simp
    · intro j _ hne
      have : j.val ≠ l := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact (h hmem).elim
  · have hbs : bsTree (R := R) e l r hlr hrm =
        let mid := (l + r) / 2
        let xMid : MvPolynomial (LiftedVar n m) R :=
          MvPolynomial.X (.inl (.inr (e, ⟨mid, by omega⟩)))
        fun j => xMid * bsTree e l mid (by omega) (by omega) j +
          (1 - xMid) * bsTree e mid r (by omega) hrm j := by
      rw [bsTree]; simp only [h1, ↓reduceDIte]
    rw [hbs]
    dsimp only
    set mid := (l + r) / 2
    have hL := sum_bsTree (m := m) e l mid (by omega) (by omega)
    have hR := sum_bsTree (m := m) e mid r (by omega) hrm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hL, hR]
    ring
termination_by r - l

/-- Helper: `Nat.clog 2 ((d + 1) / 2) + 1 = Nat.clog 2 d` for `2 ≤ d`. -/
private theorem clog_two_step {d : ℕ} (hd : 2 ≤ d) :
    Nat.clog 2 ((d + 1) / 2) + 1 = Nat.clog 2 d := by
  rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < d),
    show d + 2 - 1 = d + 1 by omega]

/-- Degree bound: `(bsTree e l r j).totalDegree ≤ Nat.clog 2 (r - l)`. -/
private theorem totalDegree_bsTree_le {n m : ℕ} (e : Fin n) (l r : ℕ) (hlr : l < r) (hrm : r ≤ m)
    (j : Fin m) :
    (bsTree (R := R) e l r hlr hrm j).totalDegree ≤ Nat.clog 2 (r - l) := by
  by_cases h1 : l + 1 = r
  · rw [bsTree]; simp only [h1, ↓reduceDIte]
    split_ifs <;> simp
  · rw [bsTree]; simp only [h1, ↓reduceDIte]
    set mid := (l + r) / 2
    set xMid : MvPolynomial (LiftedVar n m) R := MvPolynomial.X (.inl (.inr (e, ⟨mid, by omega⟩)))
    change (xMid * bsTree (R := R) e l mid (by omega) (by omega) j +
        (1 - xMid) * bsTree (R := R) e mid r (by omega) hrm j).totalDegree ≤ Nat.clog 2 (r - l)
    have hL := totalDegree_bsTree_le e l mid (by omega) (by omega) j
    have hR := totalDegree_bsTree_le e mid r (by omega) hrm j
    have hstep := clog_two_step (d := r - l) (by omega)
    have hcL : Nat.clog 2 (mid - l) ≤ Nat.clog 2 ((r - l + 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hcR : Nat.clog 2 (r - mid) ≤ Nat.clog 2 ((r - l + 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hx1 : xMid.totalDegree ≤ 1 := MvPolynomial.totalDegree_X_le _
    have hx2 : (1 - xMid).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hx1)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
termination_by r - l

/-- Exact boundary divisibility of `bsTree e l r j` for `l ≤ j.val < r`: `bsTree e l r j` is a
multiple of `(if j = l then 1 else 1 - X'_{e, j}) * (if j + 1 = r then 1 else X'_{e, j + 1})`
whose quotient + boundary degrees sum to at most `Nat.clog 2 (r - l)`. -/
private theorem bsTree_factor {n m : ℕ} (e : Fin n) (l r : ℕ) (hlr : l < r) (hrm : r ≤ m)
    (j : Fin m) (hjl : l ≤ j.val) (hjr : j.val < r) :
    ∃ Q : MvPolynomial (LiftedVar n m) R,
      bsTree (R := R) e l r hlr hrm j =
        Q * (if j.val = l then 1 else 1 - MvPolynomial.X (.inl (.inr (e, j)))) *
          (if h : j.val + 1 < r then MvPolynomial.X (.inl (.inr (e, ⟨j.val +
            1, by omega⟩))) else 1) ∧
      Q.totalDegree + (if j.val = l then 0 else 1) + (if j.val + 1 < r then 1 else 0) ≤
        Nat.clog 2 (r - l) := by
  by_cases h1 : l + 1 = r
  · rw [bsTree]; simp only [h1, ↓reduceDIte]
    have hjeq : j.val = l := by omega
    have hnot : ¬ (l + 1 < r) := by omega
    refine ⟨1, ?_, ?_⟩
    · simp [hjeq, hnot]
    · simp [hjeq, hnot]
  · rw [bsTree]; simp only [h1, ↓reduceDIte]
    set mid := (l + r) / 2
    set xMid : MvPolynomial (LiftedVar n m) R := MvPolynomial.X (.inl (.inr (e, ⟨mid, by omega⟩)))
    have hstep := clog_two_step (d := r - l) (by omega)
    have hcL : Nat.clog 2 (mid - l) ≤ Nat.clog 2 ((r - l + 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hcR : Nat.clog 2 (r - mid) ≤ Nat.clog 2 ((r - l + 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hx1 : xMid.totalDegree ≤ 1 := MvPolynomial.totalDegree_X_le _
    have hx2 : (1 - xMid).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hx1)
    by_cases hjmid : j.val < mid
    · -- Right branch vanishes!
      have hzR := bsTree_eq_zero_of_not_mem (R := R) e mid r (by omega) hrm j (.inl hjmid)
      rw [hzR, mul_zero, add_zero]
      obtain ⟨Q, hQeq, hQdeg⟩ := bsTree_factor e l mid (by omega) (by omega) j hjl hjmid
      rw [hQeq]
      have hjr' : j.val + 1 < r := by omega
      by_cases hjmid1 : j.val + 1 < mid
      · refine ⟨xMid * Q, ?_, ?_⟩
        · simp only [hjmid1, hjr', ↓reduceDIte]; ring
        · have hm := MvPolynomial.totalDegree_mul xMid Q
          simp only [hjmid1, hjr', ↓reduceIte] at hQdeg ⊢
          omega
      · have hjeq_mid : j.val + 1 = mid := by omega
        have hxMid_eq : xMid = MvPolynomial.X (.inl (.inr (e, ⟨j.val + 1, by omega⟩))) := by
          dsimp only [xMid]; congr 3; exact Prod.ext rfl (Fin.ext hjeq_mid.symm)
        refine ⟨Q, ?_, ?_⟩
        · simp only [hjmid1, hjr', ↓reduceDIte, mul_one, hxMid_eq]; ring
        · simp only [hjmid1, hjr', ↓reduceIte] at hQdeg ⊢
          omega
    · -- Left branch vanishes!
      have hjmid_ge : mid ≤ j.val := by omega
      have hzL := bsTree_eq_zero_of_not_mem (R := R) e l mid (by omega) (by omega) j (.inr hjmid_ge)
      rw [hzL, mul_zero, zero_add]
      obtain ⟨Q, hQeq, hQdeg⟩ := bsTree_factor e mid r (by omega) hrm j hjmid_ge hjr
      rw [hQeq]
      have hjl_ne : j.val ≠ l := by omega
      by_cases hjm_eq : j.val = mid
      · have hml_ne : mid ≠ l := by omega
        have hxMid_eq : xMid = MvPolynomial.X (.inl (.inr (e, j))) := by
          dsimp only [xMid]; congr 3; exact Prod.ext rfl (Fin.ext hjm_eq.symm)
        refine ⟨Q, ?_, ?_⟩
        · simp only [hjm_eq, hml_ne, ↓reduceIte, mul_one, hxMid_eq]; ring
        · simp only [hjm_eq, hml_ne, ↓reduceIte] at hQdeg ⊢
          omega
      · refine ⟨(1 - xMid) * Q, ?_, ?_⟩
        · simp only [hjm_eq, hjl_ne, ↓reduceIte]; ring
        · have hm := MvPolynomial.totalDegree_mul (1 - xMid) Q
          simp only [hjm_eq, hjl_ne, ↓reduceIte] at hQdeg ⊢
          omega
termination_by r - l

/-- Exact `goodClause` divisibility: `bsTree e 0 m j * (1 - X_{e,j}) =
Q * (goodClause e j).toBoolPoly R` with
`Q.totalDegree + (goodClause e j).toBoolPoly.totalDegree ≤ Nat.clog 2 m + 1`. -/
private theorem bsTree_mul_goodClause {n m : ℕ} (hm : 1 ≤ m) (e : Fin n) (j : Fin m) :
    ∃ Q : MvPolynomial (LiftedVar n m) R,
      bsTree (R := R) e 0 m (by omega) le_rfl j *
          (1 - MvPolynomial.X (.inl (.inl (e, j)))) =
        Q * Clause.toBoolPoly R (goodClause e j) ∧
      Q.totalDegree + (Clause.toBoolPoly R (goodClause e j)).totalDegree ≤ Nat.clog 2 m + 1 := by
  obtain ⟨Q, hQeq, hQdeg⟩ := bsTree_factor (R := R) e 0 m (by omega) le_rfl j (Nat.zero_le _) j.isLt
  have hgc_eq : Clause.toBoolPoly R (goodClause e j) =
      (if j.val = 0 then 1 else 1 - MvPolynomial.X (.inl (.inr (e, j)))) *
        (if h : j.val + 1 < m then MvPolynomial.X (.inl (.inr (e, ⟨j.val + 1, h⟩))) else 1) *
        (1 - MvPolynomial.X (.inl (.inl (e, j)))) := by
    by_cases hj0 : j.val = 0
    · by_cases hjm : j.val + 1 < m
      · rw [goodClause_zero_lt e j hj0 hjm]
        simp only [hjm, ↓reduceDIte]
        simp only [hj0, ↓reduceIte, Clause.toBoolPoly_cons, Clause.toBoolPoly_nil,
          Literal.truthPoly, Bool.false_eq_true, sub_sub_cancel, one_mul, mul_one]
      · rw [goodClause_zero_ge e j hj0 hjm]
        simp only [hjm, ↓reduceDIte]
        simp only [hj0, ↓reduceIte, Clause.toBoolPoly_cons, Clause.toBoolPoly_nil,
          Literal.truthPoly, one_mul, mul_one]
    · by_cases hjm : j.val + 1 < m
      · rw [goodClause_pos_lt e j hj0 hjm]
        simp only [hj0, hjm, ↓reduceIte, ↓reduceDIte, Clause.toBoolPoly_cons,
          Clause.toBoolPoly_nil, Literal.truthPoly, Bool.false_eq_true, sub_sub_cancel,
          mul_one, mul_assoc]
      · rw [goodClause_pos_ge e j hj0 hjm]
        simp only [hj0, hjm, ↓reduceIte, ↓reduceDIte, Clause.toBoolPoly_cons,
          Clause.toBoolPoly_nil, Literal.truthPoly, mul_one]
  have hgc_deg : (Clause.toBoolPoly R (goodClause e j)).totalDegree ≤
      (if j.val = 0 then 0 else 1) + (if j.val + 1 < m then 1 else 0) + 1 :=
    (Clause.totalDegree_toBoolPoly_le _).trans (goodClause_length e j).le
  refine ⟨Q, ?_, ?_⟩
  · rw [hQeq, hgc_eq]; ring
  · simp only [Nat.sub_zero] at hQdeg
    omega

/-- Telescoping product identity:
`∏_{i : Fin k} (G i + H i) = ∏ i, H i + ∑ r, (∏_{i < r} (G i + H i)) * G r * (∏_{i > r} H i)`. -/
private theorem fin_prod_add_eq {α : Type*} [CommRing α] :
    ∀ {k : ℕ} (G H : Fin k → α),
      (∏ i : Fin k, (G i + H i)) = (∏ i : Fin k, H i) +
        ∑ r : Fin k,
          (∏ i ∈ univ.filter (fun i : Fin k => i.val < r.val), (G i + H i)) *
            G r *
            (∏ i ∈ univ.filter (fun i : Fin k => r.val < i.val), H i) := by
  intro k
  induction k with
  | zero => intro G H; simp
  | succ k ih =>
    intro G H
    rw [Fin.prod_univ_castSucc, ih (fun i => G i.castSucc) (fun i => H i.castSucc)]
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    -- Split the `r = Fin.last k` term cleanly.
    have hlast_lt : univ.filter (fun i : Fin (k + 1) => i.val < (Fin.last k).val) =
        univ.image Fin.castSucc := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_image, Fin.val_last]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    have hlast_gt : univ.filter (fun i : Fin (k + 1) => (Fin.last k).val < i.val) = ∅ := by
      ext i; simp only [mem_filter, mem_univ, true_and, Fin.val_last, notMem_empty, iff_false]
      have := i.isLt; omega
    have hlast_prod : ∏ i ∈ univ.filter (fun i : Fin (k + 1) => i.val < (Fin.last k).val), (G i +
      H i) =
        ∏ i : Fin k, (G i.castSucc + H i.castSucc) := by
      rw [hlast_lt, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective k h)]
    have hcast_lt (r : Fin k) :
        ∏ i ∈ univ.filter (fun i : Fin (k + 1) => i.val < r.castSucc.val), (G i + H i) =
        ∏ i ∈ univ.filter (fun i : Fin k => i.val < r.val), (G i.castSucc + H i.castSucc) := by
      have heq : univ.filter (fun i : Fin (k + 1) => i.val < r.castSucc.val) =
          (univ.filter fun i : Fin k => i.val < r.val).image Fin.castSucc := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_image, Fin.val_castSucc]
        constructor
        · intro hi; exact ⟨⟨i.val, by omega⟩, hi, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact hj
      rw [heq, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective k h)]
    have hcast_gt (r : Fin k) :
        ∏ i ∈ univ.filter (fun i : Fin (k + 1) => r.castSucc.val < i.val), H i =
        (∏ i ∈ univ.filter (fun i : Fin k => r.val < i.val), H i.castSucc) * H (Fin.last k) := by
      have heq : univ.filter (fun i : Fin (k + 1) => r.castSucc.val < i.val) =
          insert (Fin.last k) ((univ.filter fun i : Fin k => r.val < i.val).image Fin.castSucc)
            := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, Fin.val_castSucc]
        constructor
        · intro hi
          by_cases hlt : i.val < k
          · exact .inr ⟨⟨i.val, hlt⟩, hi, rfl⟩
          · have : i.val < k + 1 := i.isLt
            exact .inl (Fin.ext (by simp only [Fin.val_last]; omega))
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · simp [Fin.val_last]
          · exact hj
      have hnot : Fin.last k ∉ (univ.filter fun i : Fin k => r.val < i.val).image Fin.castSucc := by
        simp only [mem_image, not_exists, not_and]
        intro j _ h; have := congrArg Fin.val h; simp at this; omega
      rw [heq, Finset.prod_insert hnot,
        Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective k h), mul_comm]
    simp only [hlast_prod, hlast_gt, prod_empty, mul_one, hcast_lt, hcast_gt]
    have hih_prod := ih (fun i => G i.castSucc) (fun i => H i.castSucc)
    have hmul_sum :
        (∑ r : Fin k,
          (∏ i ∈ univ.filter (fun i : Fin k => i.val < r.val), (G i.castSucc + H i.castSucc)) *
            G r.castSucc *
            ((∏ i ∈ univ.filter (fun i : Fin k => r.val < i.val),
              H i.castSucc) * H (Fin.last k))) =
        (∑ r : Fin k,
          (∏ i ∈ univ.filter (fun i : Fin k => i.val < r.val), (G i.castSucc + H i.castSucc)) *
            G r.castSucc *
            (∏ i ∈ univ.filter (fun i : Fin k => r.val < i.val),
              H i.castSucc)) * H (Fin.last k) := by
      rw [Finset.sum_mul]; refine sum_congr rfl fun r _ => by ring
    rw [hmul_sum, hih_prod]
    ring

/-- When a clause `c` has pairwise distinct variables,
`(Clause.toBoolPoly R c).totalDegree = c.length` over any nontrivial commutative ring `R`. -/
private theorem totalDegree_toBoolPoly_eq_length {V : Type*} [Nontrivial R]
    (c : Clause V) (hvar : (c.map Prod.fst).Nodup) :
    (Clause.toBoolPoly R c).totalDegree = c.length := by
  classical
  have hcoeff : ∀ (c : Clause V), (c.map Prod.fst).Nodup →
      (∀ m ∈ (Clause.toBoolPoly R c).support, ∀ v ∈ m.support, v ∈ c.map Prod.fst) ∧
      ∃ s : Bool, (Clause.toBoolPoly R c).coeff
        (∑ v ∈ (c.map Prod.fst).toFinset, Finsupp.single v 1) = if s then -1 else 1 := by
    intro c
    induction c with
    | nil =>
      intro _
      refine ⟨fun m hm v hv => ?_, false, ?_⟩
      · have hm0 : m = 0 := by simpa [Clause.toBoolPoly_nil] using hm
        subst hm0; simp at hv
      · simp [Clause.toBoolPoly_nil]
    | cons l tl ih =>
      intro hnd
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hnot, hnd_tl⟩ := hnd
      obtain ⟨hsupp_tl, s, hs⟩ := ih hnd_tl
      have hlin : (1 - Literal.truthPoly R l : MvPolynomial V R) =
          (if l.2 then (-1 : MvPolynomial V R) else 1) * MvPolynomial.X l.1 +
          (if l.2 then 1 else 0) := by
        rcases l with ⟨v, b⟩
        cases b
        · simp [Literal.truthPoly]
        · simp [Literal.truthPoly]; ring
      refine ⟨fun m hm v hv => ?_, xor s l.2, ?_⟩
      · rw [Clause.toBoolPoly_cons, hlin, add_mul] at hm
        have hmem := Finset.mem_union.mp (MvPolynomial.support_add hm)
        rcases hmem with h1 | h2
        · rw [mul_assoc] at h1
          have h1' : m ∈
              ((MvPolynomial.X l.1 : MvPolynomial V R) * Clause.toBoolPoly R tl).support := by
            cases hb : l.2
            · simpa [hb] using h1
            · simpa [hb, neg_mul] using h1
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1')
          have hm1_eq : m1 = Finsupp.single l.1 1 := by
            have := MvPolynomial.support_X (R := R) (n := l.1)
            rw [this] at hm1; exact Finset.mem_singleton.mp hm1
          subst hm1_eq
          have hv' : v ∈ (Finsupp.single l.1 1).support ∪ m2.support :=
            Finsupp.support_add hv
          rcases Finset.mem_union.mp hv' with hv1 | hv2
          · rw [Finsupp.support_single l.1 one_ne_zero, Finset.mem_singleton] at hv1
            subst hv1; simp
          · exact List.mem_cons_of_mem _ (hsupp_tl m2 hm2 v hv2)
        · cases hb : l.2
          · simp [hb] at h2
          · simp only [hb, ↓reduceIte, one_mul] at h2
            exact List.mem_cons_of_mem _ (hsupp_tl m h2 v hv)
      · set m_tl : V →₀ ℕ := ∑ v ∈ (tl.map Prod.fst).toFinset, Finsupp.single v 1
        have hnot_fin : l.1 ∉ (tl.map Prod.fst).toFinset := by simpa using hnot
        have hm_eq : ∑ v ∈ ((l :: tl).map Prod.fst).toFinset, Finsupp.single v 1 =
            Finsupp.single l.1 1 + m_tl := by
          rw [List.map_cons, List.toFinset_cons, Finset.sum_insert hnot_fin]
        rw [hm_eq, Clause.toBoolPoly_cons, hlin, add_mul, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply]
        have hl_in_supp : l.1 ∈ (Finsupp.single l.1 1 + m_tl).support := by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
          omega
        have hzero_tl :
            (Clause.toBoolPoly R tl).coeff (Finsupp.single l.1 1 + m_tl) = 0 := by
          by_contra hne
          have hmem : Finsupp.single l.1 1 + m_tl ∈ (Clause.toBoolPoly R tl).support :=
            MvPolynomial.mem_support_iff.mpr hne
          exact hnot (hsupp_tl _ hmem l.1 hl_in_supp)
        have hconst_zero :
            ((if l.2 then (1 : MvPolynomial V R) else 0) * Clause.toBoolPoly R tl).coeff
              (Finsupp.single l.1 1 + m_tl) = 0 := by
          cases l.2 <;> simp [hzero_tl]
        rw [hconst_zero, add_zero, mul_assoc]
        have hXmul :
            ((MvPolynomial.X l.1 : MvPolynomial V R) * Clause.toBoolPoly R tl).coeff
              (Finsupp.single l.1 1 + m_tl) = (Clause.toBoolPoly R tl).coeff m_tl :=
          MvPolynomial.coeff_X_mul m_tl l.1 (Clause.toBoolPoly R tl)
        cases l.2 <;> cases hs_b : s <;>
          simp [hs_b, hXmul, hs, neg_mul]
  refine le_antisymm (Clause.totalDegree_toBoolPoly_le c) ?_
  obtain ⟨_, s, hs⟩ := hcoeff c hvar
  set m_c : V →₀ ℕ := ∑ v ∈ (c.map Prod.fst).toFinset, Finsupp.single v 1
  have hne : (Clause.toBoolPoly R c).coeff m_c ≠ 0 := by
    rw [hs]; cases s <;> simp
  have hmem : m_c ∈ (Clause.toBoolPoly R c).support := MvPolynomial.mem_support_iff.mpr hne
  have hm_deg : m_c.degree = c.length := by
    have hdeg_add (f g : V →₀ ℕ) : (f + g).degree = f.degree + g.degree := by
      change (f + g).sum (fun _ n => n) = f.sum (fun _ n => n) + g.sum (fun _ n => n)
      exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    have hsum_deg : ∀ (S : Finset V), (∑ v ∈ S, (Finsupp.single v 1 : V →₀ ℕ)).degree = S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hdeg_add, ih]
        change (Finsupp.single a 1).sum (fun _ n => n) + S.card = S.card + 1
        rw [Finsupp.sum_single_index rfl]
        omega
    rw [hsum_deg, List.toFinset_card_of_nodup hvar, List.length_map]
  exact hm_deg ▸ MvPolynomial.le_totalDegree hmem

/-- Helper: lifting a single clause `c ∈ F` under `Z e = ∑ j, bt e j * X_{e,j} * Y_{e,j}` yields a
degree-`≤ c.length * (Nat.clog 2 m + 2)` Nullstellensatz consequence of
`(unaryLiftedCNF m F).toBoolPolys R`. -/
private theorem ns_lift_clause {n m : ℕ} {F : CNF (Fin n)}
    (bt : Fin n → Fin m → MvPolynomial (LiftedVar n m) R)
    (hbt_sum : ∀ e, ∑ j : Fin m, bt e j = 1)
    (hbt_deg : ∀ e j, (bt e j).totalDegree ≤ Nat.clog 2 m)
    (hbt_good : ∀ e j, ∃ Q : MvPolynomial (LiftedVar n m) R,
      bt e j * (1 - MvPolynomial.X (.inl (.inl (e, j)))) =
        Q * Clause.toBoolPoly R (goodClause e j) ∧
      Q.totalDegree + (Clause.toBoolPoly R (goodClause e j)).totalDegree ≤ Nat.clog 2 m + 1)
    (c : Clause (Fin n)) (hcF : c ∈ F) (hc_nodup : c.Nodup) :
    let Z : Fin n → MvPolynomial (LiftedVar n m) R := fun e =>
      ∑ j : Fin m, bt e j * MvPolynomial.X (.inl (.inl (e, j))) * MvPolynomial.X (.inr (e, j))
    ∃ Qc : Fin ((unaryLiftedCNF m F).toBoolPolys R).length → MvPolynomial (LiftedVar n m) R,
      NS.IsProof ((unaryLiftedCNF m F).toBoolPolys R) Qc
        (MvPolynomial.aeval Z (Clause.toBoolPoly R c)) ∧
      NS.degree ((unaryLiftedCNF m F).toBoolPolys R) Qc ≤ c.length * (Nat.clog 2 m + 2) := by
  classical
  intro Z
  let D := Nat.clog 2 m + 2
  have hZ_deg (e : Fin n) : (Z e).totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    have h1 := hbt_deg e j
    have h2 : (MvPolynomial.X (.inl (.inl (e, j))) : MvPolynomial (LiftedVar n m) R).totalDegree ≤
      1 := MvPolynomial.totalDegree_X_le _
    have h3 : (MvPolynomial.X (.inr (e, j)) : MvPolynomial (LiftedVar n m) R).totalDegree ≤ 1 :=
      MvPolynomial.totalDegree_X_le _
    have h4 := MvPolynomial.totalDegree_mul
      (bt e j * MvPolynomial.X (.inl (.inl (e, j)))) (MvPolynomial.X (.inr (e, j)))
    have h5 := MvPolynomial.totalDegree_mul (bt e j) (MvPolynomial.X (.inl (.inl (e, j))))
    omega
  have htoBool_prod : Clause.toBoolPoly R c =
      ∏ t : Fin c.length, (1 - (c.get t).truthPoly R) := by
    clear hcF hc_nodup
    induction c with
    | nil => simp [Clause.toBoolPoly_nil]
    | cons l tl ih =>
      rw [Clause.toBoolPoly_cons, ih]
      simp only [List.length_cons, Fin.prod_univ_succ]
      rfl
  let G (t : Fin c.length) : MvPolynomial (LiftedVar n m) R :=
    if (c.get t).2 then
      ∑ j : Fin m, bt (c.get t).1 j * (1 - MvPolynomial.X (.inl (.inl ((c.get t).1, j))))
    else 0
  let H (t : Fin c.length) : MvPolynomial (LiftedVar n m) R :=
    ∑ j : Fin m, bt (c.get t).1 j *
      (MvPolynomial.X (.inl (.inl ((c.get t).1, j))) *
        (1 - Literal.truthPoly R (.inr ((c.get t).1, j), (c.get t).2)))
  have hlit_eq (t : Fin c.length) :
      MvPolynomial.aeval Z (1 - (c.get t).truthPoly R) = G t + H t := by
    cases hb : (c.get t).2 with
    | false =>
      simp only [G, H, hb, Bool.false_eq_true, ↓reduceIte, zero_add, Literal.truthPoly,
        sub_sub_cancel, MvPolynomial.aeval_X, Z]
      refine sum_congr rfl fun j _ => by ring
    | true =>
      simp only [G, H, hb, ↓reduceIte, Literal.truthPoly, map_sub, map_one, MvPolynomial.aeval_X, Z]
      conv_lhs => rw [← hbt_sum (c.get t).1]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun j _ => by ring
  have hH_deg (t : Fin c.length) : (H t).totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    have h1 := hbt_deg (c.get t).1 j
    have h2 : (MvPolynomial.X (.inl (.inl ((c.get t).1, j))) :
        MvPolynomial (LiftedVar n m) R).totalDegree ≤ 1 := MvPolynomial.totalDegree_X_le _
    have h3 : (1 - Literal.truthPoly R ((.inr ((c.get t).1, j) : LiftedVar n m),
        (c.get t).2)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp) (Literal.totalDegree_truthPoly_le _))
    have h4 := MvPolynomial.totalDegree_mul (bt (c.get t).1 j)
      (MvPolynomial.X (.inl (.inl ((c.get t).1, j))) *
        (1 - Literal.truthPoly R ((.inr ((c.get t).1, j) : LiftedVar n m), (c.get t).2)))
    have h5 := MvPolynomial.totalDegree_mul
      (MvPolynomial.X (.inl (.inl ((c.get t).1, j))) : MvPolynomial (LiftedVar n m) R)
      (1 - Literal.truthPoly R ((.inr ((c.get t).1, j) : LiftedVar n m), (c.get t).2))
    omega
  have hGH_deg (t : Fin c.length) : (G t + H t).totalDegree ≤ D := by
    rw [← hlit_eq t]
    cases hb : (c.get t).2
    · simp only [Literal.truthPoly, hb, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel,
        MvPolynomial.aeval_X]
      exact hZ_deg (c.get t).1
    · simp only [Literal.truthPoly, hb, ↓reduceIte, map_sub, map_one, MvPolynomial.aeval_X]
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hZ_deg (c.get t).1))
  have hlift_poly (p : Fin c.length → Fin m) :
      Clause.toBoolPoly R (liftClause c p) =
        ∏ t : Fin c.length,
          (MvPolynomial.X (.inl (.inl ((c.get t).1, p t))) *
            (1 - Literal.truthPoly R (.inr ((c.get t).1, p t), (c.get t).2))) := by
    have htoBool : ∀ D : Clause (LiftedVar n m),
        Clause.toBoolPoly R D = (D.map fun l => 1 - Literal.truthPoly R l).prod := by
      intro D
      induction D with
      | nil => simp [Clause.toBoolPoly_nil]
      | cons l tl ih => simp [Clause.toBoolPoly_cons, ih]
    rw [htoBool, liftClause_map_prod]
    refine prod_congr rfl fun t _ => ?_
    simp [Literal.truthPoly]
  have hprodH_eq : (∏ t : Fin c.length, H t) =
      ∑ p : Fin c.length → Fin m,
        Clause.toBoolPoly R (liftClause c p) * (∏ t : Fin c.length, bt (c.get t).1 (p t)) := by
    simp only [H]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib, hlift_poly p, mul_comm]
  obtain ⟨PH, hPH_proof, hPH_deg⟩ := NS.exists_isProof_of_sum
    (F := (unaryLiftedCNF m F).toBoolPolys R)
    (univ : Finset (Fin c.length → Fin m))
    (fun p => Clause.toBoolPoly R (liftClause c p))
    (fun p => ∏ t : Fin c.length, bt (c.get t).1 (p t))
    (fun p _ => List.mem_map.mpr ⟨liftClause c p,
      mem_unaryLiftedCNF_of_mem_liftClausesOf hcF (liftClause_mem_liftClausesOf hc_nodup p), rfl⟩)
    (d := c.length * D)
    (fun p _ _ => by
      have h1 : (Clause.toBoolPoly R (liftClause c p)).totalDegree ≤ 2 * c.length :=
        (Clause.totalDegree_toBoolPoly_le _).trans (liftClause_length c p).le
      have h2 : (∏ t : Fin c.length, bt (c.get t).1 (p t)).totalDegree ≤
          c.length * Nat.clog 2 m := by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        calc ∑ t : Fin c.length, (bt (c.get t).1 (p t)).totalDegree
            ≤ ∑ _t : Fin c.length, Nat.clog 2 m := sum_le_sum fun t _ => hbt_deg _ _
          _ = c.length * Nat.clog 2 m := by simp
      dsimp only [D]; nlinarith)
  let remTerm (r : Fin c.length) : MvPolynomial (LiftedVar n m) R :=
    (∏ i ∈ univ.filter (fun i : Fin c.length => i.val < r.val), (G i + H i)) *
      (∏ i ∈ univ.filter (fun i : Fin c.length => r.val < i.val), H i)
  have hremTerm_deg (r : Fin c.length) : (remTerm r).totalDegree ≤ (c.length - 1) * D := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (∏ i ∈ univ.filter (fun i : Fin c.length => i.val < r.val), (G i +
      H i)).totalDegree ≤
        (univ.filter (fun i : Fin c.length => i.val < r.val)).card * D := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ i ∈ univ.filter _, (G i + H i).totalDegree
          ≤ ∑ _i ∈ univ.filter _, D := sum_le_sum fun i _ => hGH_deg i
        _ = (univ.filter _).card * D := by simp
    have h2 : (∏ i ∈ univ.filter (fun i : Fin c.length => r.val < i.val), H i).totalDegree ≤
        (univ.filter (fun i : Fin c.length => r.val < i.val)).card * D := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ i ∈ univ.filter _, (H i).totalDegree
          ≤ ∑ _i ∈ univ.filter _, D := sum_le_sum fun i _ => hH_deg i
        _ = (univ.filter _).card * D := by simp
    have hcards : (univ.filter (fun i : Fin c.length => i.val < r.val)).card +
        (univ.filter (fun i : Fin c.length => r.val < i.val)).card = c.length - 1 := by
      have hdisj : Disjoint (univ.filter (fun i : Fin c.length => i.val < r.val))
          (univ.filter (fun i : Fin c.length => r.val < i.val)) := by
        rw [Finset.disjoint_left]; intro i ha hb
        have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega
      have hun : (univ.filter (fun i : Fin c.length => i.val < r.val)) ∪
          (univ.filter (fun i : Fin c.length => r.val < i.val)) = univ.erase r := by
        ext i; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
        constructor
        · rintro (h | h) <;> intro heq <;> subst heq <;> omega
        · intro hne
          have : i.val ≠ r.val := fun h => hne (Fin.ext h)
          omega
      rw [← card_union_of_disjoint hdisj, hun, card_erase_of_mem (mem_univ r), card_univ,
        Fintype.card_fin]
    calc (∏ i ∈ univ.filter _, (G i + H i)).totalDegree +
          (∏ i ∈ univ.filter _, H i).totalDegree
        ≤ (univ.filter (fun i : Fin c.length => i.val < r.val)).card * D +
          (univ.filter (fun i : Fin c.length => r.val < i.val)).card * D := Nat.add_le_add h1 h2
      _ = ((univ.filter (fun i : Fin c.length => i.val < r.val)).card +
          (univ.filter (fun i : Fin c.length => r.val < i.val)).card) * D :=
            (Nat.add_mul _ _ _).symm
      _ = (c.length - 1) * D := by rw [hcards]
  obtain ⟨PG, hPG_proof, hPG_deg⟩ := NS.exists_isProof_of_sum
    (F := (unaryLiftedCNF m F).toBoolPolys R)
    (univ : Finset (Fin c.length × Fin m))
    (fun p => Clause.toBoolPoly R (goodClause (c.get p.1).1 p.2))
    (fun p => if (c.get p.1).2 then
        remTerm p.1 * (hbt_good (c.get p.1).1 p.2).choose
      else 0)
    (fun p _ => List.mem_map.mpr ⟨goodClause (c.get p.1).1 p.2,
      goodClause_mem_unaryLiftedCNF m F (c.get p.1).1 p.2, rfl⟩)
    (d := c.length * D)
    (fun p _ hne => by
      have ht : (c.get p.1).2 = true := by
        cases hb : (c.get p.1).2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hne
          exact (hne rfl).elim
        · rfl
      simp only [ht, ↓reduceIte]
      have hgc : ((hbt_good (c.get p.1).1 p.2).choose).totalDegree +
          (Clause.toBoolPoly R (goodClause (c.get p.1).1 p.2)).totalDegree ≤ D := by
        have := (hbt_good (c.get p.1).1 p.2).choose_spec.2
        dsimp only [D]; omega
      have hrt := hremTerm_deg p.1
      have hmul := MvPolynomial.totalDegree_mul (remTerm p.1) (hbt_good (c.get p.1).1 p.2).choose
      have hcpos : 1 ≤ c.length := Nat.pos_of_ne_zero fun hz => by have := p.1.isLt; omega
      have hcl : (c.length - 1) * D + D = c.length * D := by
        calc (c.length - 1) * D + D = (c.length - 1 + 1) * D := by ring
          _ = c.length * D := by rw [Nat.sub_add_cancel hcpos]
      omega)
  refine ⟨fun i => PH i + PG i, ?_, ?_⟩
  · have hcomb := hPH_proof.add hPG_proof
    have htarget : (∑ p : Fin c.length → Fin m,
          Clause.toBoolPoly R (liftClause c p) * ∏ t : Fin c.length, bt (c.get t).1 (p t)) +
        (∑ p : Fin c.length × Fin m,
          Clause.toBoolPoly R (goodClause (c.get p.1).1 p.2) *
            (if (c.get p.1).2 then remTerm p.1 * (hbt_good (c.get p.1).1 p.2).choose else 0)) =
        MvPolynomial.aeval Z (Clause.toBoolPoly R c) := by
      rw [htoBool_prod, map_prod]
      simp only [hlit_eq]
      rw [fin_prod_add_eq G H, ← hprodH_eq]
      congr 1
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun r _ => ?_
      cases hb : (c.get r).2 with
      | false =>
        simp only [G, hb, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, sum_const_zero]
      | true =>
        simp only [G, hb, ↓reduceIte]
        have h1 : (∏ i ∈ univ.filter (fun i : Fin c.length => i.val < r.val), (G i + H i)) *
            (∑ j : Fin m, bt (c.get r).1 j * (1 - MvPolynomial.X (.inl (.inl ((c.get r).1, j))))) *
            (∏ i ∈ univ.filter (fun i : Fin c.length => r.val < i.val), H i) =
            ∑ j : Fin m, remTerm r *
              (bt (c.get r).1 j * (1 - MvPolynomial.X (.inl (.inl ((c.get r).1, j))))) := by
          simp only [remTerm, Finset.mul_sum, Finset.sum_mul]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_assoc,
            mul_comm _ (∏ i ∈ univ.filter (fun i : Fin c.length => r.val < i.val), H i),
            ← mul_assoc]
        rw [h1]
        refine sum_congr rfl fun j _ => ?_
        have heq := (hbt_good (c.get r).1 j).choose_spec.1
        rw [mul_left_comm, mul_comm (Clause.toBoolPoly R _), ← heq]
    rwa [htarget] at hcomb
  · rw [NS.degree_le_iff]
    intro i hne
    have h1 : PH i = 0 ∨ (((unaryLiftedCNF m F).toBoolPolys R).get i).totalDegree +
        (PH i).totalDegree ≤ c.length * D := by
      by_cases hz : PH i = 0
      · exact .inl hz
      · exact .inr ((NS.degree_le_iff.mp hPH_deg) i hz)
    have h2 : PG i = 0 ∨ (((unaryLiftedCNF m F).toBoolPolys R).get i).totalDegree +
        (PG i).totalDegree ≤ c.length * D := by
      by_cases hz : PG i = 0
      · exact .inl hz
      · exact .inr ((NS.degree_le_iff.mp hPG_deg) i hz)
    have hadd := MvPolynomial.totalDegree_add (PH i) (PG i)
    change (((unaryLiftedCNF m F).toBoolPolys R).get i).totalDegree +
      (PH i + PG i).totalDegree ≤ c.length * D
    rcases h1 with hz1 | hle1 <;> rcases h2 with hz2 | hle2
    · exact absurd (by simp [hz1, hz2]) hne
    · rw [hz1, zero_add]; exact hle2
    · rw [hz2, add_zero]; exact hle1
    · omega

/-- **Nullstellensatz lifting for `unaryLiftedCNF`** over ANY commutative ring `R`:
if `F : CNF (Fin n)` has a degree-`d` Nullstellensatz refutation from `F.toBoolPolys R` (with all
clauses of `F` having pairwise distinct variables), then `unaryLiftedCNF m F` (`1 ≤ m`) has a
Nullstellensatz refutation of degree at most `d * (Nat.clog 2 m + 2)` from
`(unaryLiftedCNF m F).toBoolPolys R`! -/
theorem ns_refutableInDegree_unaryLifted {n m d : ℕ} (hm : 1 ≤ m) {F : CNF (Fin n)}
    (hvar : ∀ c ∈ F, (c.map Prod.fst).Nodup) (href : NS.RefutableInDegree (F.toBoolPolys R) d) :
    NS.RefutableInDegree ((unaryLiftedCNF m F).toBoolPolys R) (d * (Nat.clog 2 m + 2)) := by
  classical
  let D := Nat.clog 2 m + 2
  let bt (e : Fin n) (j : Fin m) : MvPolynomial (LiftedVar n m) R :=
    bsTree (R := R) e 0 m (by omega) le_rfl j
  have hbt_sum (e : Fin n) : ∑ j : Fin m, bt e j = 1 :=
    sum_bsTree (R := R) e 0 m (by omega) le_rfl
  have hbt_deg (e : Fin n) (j : Fin m) : (bt e j).totalDegree ≤ Nat.clog 2 m := by
    simpa [bt] using totalDegree_bsTree_le (R := R) e 0 m (by omega) le_rfl j
  have hbt_good (e : Fin n) (j : Fin m) :
      ∃ Q : MvPolynomial (LiftedVar n m) R,
        bt e j * (1 - MvPolynomial.X (.inl (.inl (e, j)))) =
          Q * Clause.toBoolPoly R (goodClause e j) ∧
        Q.totalDegree + (Clause.toBoolPoly R (goodClause e j)).totalDegree ≤ Nat.clog 2 m + 1 :=
    bsTree_mul_goodClause (R := R) hm e j
  let Z (e : Fin n) : MvPolynomial (LiftedVar n m) R :=
    ∑ j : Fin m, bt e j * MvPolynomial.X (.inl (.inl (e, j))) * MvPolynomial.X (.inr (e, j))
  have hZ_deg (e : Fin n) : (Z e).totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    have h1 := hbt_deg e j
    have h2 : (MvPolynomial.X (.inl (.inl (e, j))) : MvPolynomial (LiftedVar n m) R).totalDegree ≤
      1 := MvPolynomial.totalDegree_X_le _
    have h3 : (MvPolynomial.X (.inr (e, j)) : MvPolynomial (LiftedVar n m) R).totalDegree ≤ 1 :=
      MvPolynomial.totalDegree_X_le _
    have h4 := MvPolynomial.totalDegree_mul
      (bt e j * MvPolynomial.X (.inl (.inl (e, j)))) (MvPolynomial.X (.inr (e, j)))
    have h5 := MvPolynomial.totalDegree_mul (bt e j) (MvPolynomial.X (.inl (.inl (e, j))))
    omega
  have hclause_lift (c : Clause (Fin n)) (hcF : c ∈ F) :
      ∃ Qc : Fin ((unaryLiftedCNF m F).toBoolPolys R).length → MvPolynomial (LiftedVar n m) R,
        NS.IsProof ((unaryLiftedCNF m F).toBoolPolys R) Qc
          (MvPolynomial.aeval Z (Clause.toBoolPoly R c)) ∧
        NS.degree ((unaryLiftedCNF m F).toBoolPolys R) Qc ≤ c.length * D :=
    ns_lift_clause (R := R) bt hbt_sum hbt_deg hbt_good c hcF
      (List.Nodup.of_map Prod.fst (hvar c hcF))
  -- Substitute `Z` into the base refutation `∑ idx, (F.toBoolPolys R).get idx * P idx = 1`!
  obtain ⟨Pbase, hPbase_proof, hPbase_deg⟩ := href
  have hlen_eq : (F.toBoolPolys R).length = F.length := List.length_map _
  let getClause (idx : Fin (F.toBoolPolys R).length) : Clause (Fin n) :=
    F.get ⟨idx.val, hlen_eq ▸ idx.isLt⟩
  have hget_poly (idx : Fin (F.toBoolPolys R).length) :
      (F.toBoolPolys R).get idx = Clause.toBoolPoly R (getClause idx) := by
    rw [List.get_eq_getElem]
    simp only [CNF.toBoolPolys, getClause, List.get_eq_getElem, List.getElem_map]
  have hget_mem (idx : Fin (F.toBoolPolys R).length) : getClause idx ∈ F :=
    List.get_mem F ⟨idx.val, hlen_eq ▸ idx.isLt⟩
  by_cases hsub : Subsingleton R
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · exact Subsingleton.elim _ _
    · rw [NS.degree_le_iff]; intro i hi; exact absurd rfl hi
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
    let Qc (idx : Fin (F.toBoolPolys R).length) :=
      (hclause_lift (getClause idx) (hget_mem idx)).choose
    let Pfinal : Fin ((unaryLiftedCNF m F).toBoolPolys R).length → MvPolynomial (LiftedVar n m) R :=
      fun i => ∑ idx : Fin (F.toBoolPolys R).length, Qc idx i * MvPolynomial.aeval Z (Pbase idx)
    refine ⟨Pfinal, ?_, ?_⟩
    · unfold NS.IsProof
      calc ∑ i, ((unaryLiftedCNF m F).toBoolPolys R).get i * Pfinal i
          = ∑ idx : Fin (F.toBoolPolys R).length,
              (∑ i, ((unaryLiftedCNF m F).toBoolPolys R).get i * Qc idx i) *
                MvPolynomial.aeval Z (Pbase idx) := by
            simp only [Pfinal, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine sum_congr rfl fun idx _ => sum_congr rfl fun i _ => by ring
        _ = ∑ idx : Fin (F.toBoolPolys R).length,
              MvPolynomial.aeval Z ((F.toBoolPolys R).get idx) * MvPolynomial.aeval Z (Pbase idx)
                := by
            refine sum_congr rfl fun idx _ => by
              rw [(hclause_lift (getClause idx) (hget_mem idx)).choose_spec.1, hget_poly idx]
        _ = MvPolynomial.aeval Z (∑ idx : Fin (F.toBoolPolys R).length,
              (F.toBoolPolys R).get idx * Pbase idx) := by
            rw [map_sum]; refine sum_congr rfl fun idx _ => (map_mul _ _ _).symm
        _ = 1 := by rw [hPbase_proof, map_one]
    · rw [NS.degree_le_iff]
      intro i hPne
      have hdeg_term (idx : Fin (F.toBoolPolys R).length) :
          Qc idx i * MvPolynomial.aeval Z (Pbase idx) = 0 ∨
          (((unaryLiftedCNF m F).toBoolPolys R).get i).totalDegree +
            (Qc idx i * MvPolynomial.aeval Z (Pbase idx)).totalDegree ≤ d * D := by
        by_cases h0 : Qc idx i = 0 ∨ Pbase idx = 0
        · left; rcases h0 with h | h <;> simp [h]
        · push Not at h0
          right
          have hQc_deg : (((unaryLiftedCNF m F).toBoolPolys R).get i).totalDegree +
              (Qc idx i).totalDegree ≤ (getClause idx).length * D :=
            (NS.degree_le_iff.mp
              (hclause_lift (getClause idx) (hget_mem idx)).choose_spec.2) i h0.1
          have hPb_deg := (NS.degree_le_iff.mp hPbase_deg) idx h0.2
          have hlen_eq_deg : (getClause idx).length = ((F.toBoolPolys R).get idx).totalDegree := by
            rw [hget_poly idx, totalDegree_toBoolPoly_eq_length _ (hvar _ (hget_mem idx))]
          have haeval_deg := totalDegree_aeval_le Z hZ_deg (Pbase idx)
          have hmul_deg :=
            MvPolynomial.totalDegree_mul (Qc idx i) (MvPolynomial.aeval Z (Pbase idx))
          have hsum_deg : (getClause idx).length * D + (Pbase idx).totalDegree * D ≤ d * D := by
            rw [← Nat.add_mul, hlen_eq_deg]
            exact Nat.mul_le_mul_right D hPb_deg
          omega
      have hfi_le : (((unaryLiftedCNF m F).toBoolPolys R).get i).totalDegree ≤ d * D := by
        have hex : ∃ idx, Qc idx i * MvPolynomial.aeval Z (Pbase idx) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hPne (Finset.sum_eq_zero fun idx _ => hall idx)
        obtain ⟨idx, hidx⟩ := hex
        have h := (hdeg_term idx).resolve_left hidx
        omega
      have hsum_deg : (Pfinal i).totalDegree ≤
          d * D - (((unaryLiftedCNF m F).toBoolPolys R).get i).totalDegree := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun idx _ => ?_)
        rcases hdeg_term idx with hz | hle
        · rw [hz, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
        · omega
      change (((unaryLiftedCNF m F).toBoolPolys R).get i).totalDegree + (Pfinal i).totalDegree ≤
        d * D
      omega

/-- Transport `NS.RefutableInDegree (F.toBoolPolys R) d` along a variable bijection `e : V₁ ≃ V₂`.
-/
theorem ns_refutableInDegree_rename {V₁ V₂ : Type*} (e : V₁ ≃ V₂) {F : CNF V₁} {d : ℕ}
    (h : NS.RefutableInDegree (F.toBoolPolys R) d) :
    NS.RefutableInDegree ((F.relabel e).toBoolPolys R) d := by
  classical
  obtain ⟨P, hPproof, hPdeg⟩ := h
  let F₂ := F.relabel e
  have hlen : (F₂.toBoolPolys R).length = (F.toBoolPolys R).length := by
    simp [F₂, CNF.relabel, CNF.toBoolPolys]
  have hrename_clause (c : Clause V₁) :
      MvPolynomial.rename e (Clause.toBoolPoly R c) =
        Clause.toBoolPoly R (c.relabel e) := by
    induction c with
    | nil => simp [Clause.relabel, Clause.toBoolPoly_nil]
    | cons l tl ih =>
      simp only [Clause.relabel, List.map_cons, Clause.toBoolPoly_cons, map_mul, map_sub, map_one,
        ih]
      congr 2; rcases l with ⟨v, b⟩; cases b <;> simp [Literal.truthPoly]
  have hget (i : Fin (F₂.toBoolPolys R).length) :
      (F₂.toBoolPolys R).get i =
        MvPolynomial.rename e ((F.toBoolPolys R).get ⟨i.val, hlen ▸ i.isLt⟩) := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [F₂, CNF.relabel, CNF.toBoolPolys, List.getElem_map, hrename_clause]
  let P₂ : Fin (F₂.toBoolPolys R).length → MvPolynomial V₂ R := fun i =>
    MvPolynomial.rename e (P ⟨i.val, hlen ▸ i.isLt⟩)
  refine ⟨P₂, ?_, ?_⟩
  · unfold NS.IsProof
    calc ∑ i : Fin (F₂.toBoolPolys R).length, (F₂.toBoolPolys R).get i * P₂ i
        = ∑ i : Fin (F₂.toBoolPolys R).length,
            MvPolynomial.rename e ((F.toBoolPolys R).get ⟨i.val, hlen ▸ i.isLt⟩ *
              P ⟨i.val, hlen ▸ i.isLt⟩) := by
          refine sum_congr rfl fun i _ => by rw [hget i, map_mul]
      _ = MvPolynomial.rename e (∑ j : Fin (F.toBoolPolys R).length,
            (F.toBoolPolys R).get j * P j) := by
          rw [map_sum]
          exact Finset.sum_bij (fun i _ => ⟨i.val, hlen ▸ i.isLt⟩)
            (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => by injection h with hv; exact Fin.ext hv)
            (fun j _ => ⟨⟨j.val, hlen.symm ▸ j.isLt⟩, mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
      _ = 1 := by rw [hPproof, map_one]
  · rw [NS.degree_le_iff]
    intro i hne
    have hPne : P ⟨i.val, hlen ▸ i.isLt⟩ ≠ 0 := fun hz => hne (by simp [P₂, hz])
    have h1 := (NS.degree_le_iff.mp hPdeg) ⟨i.val, hlen ▸ i.isLt⟩ hPne
    have hdeg1 : ((F₂.toBoolPolys R).get i).totalDegree ≤
        ((F.toBoolPolys R).get ⟨i.val, hlen ▸ i.isLt⟩).totalDegree := by
      rw [hget i]; exact MvPolynomial.totalDegree_rename_le _ _
    have hdeg2 : (P₂ i).totalDegree ≤ (P ⟨i.val, hlen ▸ i.isLt⟩).totalDegree :=
      MvPolynomial.totalDegree_rename_le _ _
    dsimp only [F₂] at hdeg1
    omega

end NullstellensatzLifting

end Papers.toc_v016a013
