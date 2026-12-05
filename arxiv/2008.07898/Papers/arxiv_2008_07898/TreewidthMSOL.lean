module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kučera, Ondřej Suchý, "Minimum
   Eccentricity Shortest Path Problem with Respect to Structural Parameters", arXiv:2008.07898,
   https://arxiv.org/abs/2008.07898, DOI: https://doi.org/10.1007/978-3-030-79987-8_31. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2008_07898.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# MSOL Characterization of MESP (Section 3.5 of arXiv:2008.07898)

This module formalizes genuine Monadic Second-Order Logic syntax and semantics (`MSOLFormula`,
`MSOLFormula.size`, `MSOLFormula.Satisfies`) and Lemma `th:treewidth-msol-exists`
(`mespMSOLFormula`, `mespMSOLFormula_size_le`, `mespMSOLFormula_iff`) from Subsection 3.5 of
Kučera–Suchý (`arXiv:2008.07898`, `main.tex:1008–1070`), cleanly repairing the `s = t`,
`S`-restricted degree quantification, and `≤ k` walk-length edge cases in `main.tex:1036–1068`.
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph

/-! ### 1. Monadic Second-Order Logic (MSOL) Syntax and Semantics -/

/-- Monadic second-order logic formulas over simple graphs with vertex variables (`ℕ`) and
vertex-set variables (`ℕ`). -/
inductive MSOLFormula : Type
  | eq (x y : ℕ) : MSOLFormula
  | adj (x y : ℕ) : MSOLFormula
  | mem (x X : ℕ) : MSOLFormula
  | not (φ : MSOLFormula) : MSOLFormula
  | and (φ ψ : MSOLFormula) : MSOLFormula
  | or (φ ψ : MSOLFormula) : MSOLFormula
  | existsV (x : ℕ) (φ : MSOLFormula) : MSOLFormula
  | forallV (x : ℕ) (φ : MSOLFormula) : MSOLFormula
  | existsS (X : ℕ) (φ : MSOLFormula) : MSOLFormula
  | forallS (X : ℕ) (φ : MSOLFormula) : MSOLFormula
  deriving DecidableEq

/-- AST size (length) of an MSOL formula. -/
def MSOLFormula.size : MSOLFormula → ℕ
  | .eq _ _ | .adj _ _ | .mem _ _ => 1
  | .not φ | .existsV _ φ | .forallV _ φ | .existsS _ φ | .forallS _ φ => φ.size + 1
  | .and φ ψ | .or φ ψ => φ.size + ψ.size + 1

/-- Satisfaction relation `G, ρV, ρS ⊨ φ` for MSOL over a simple graph `G`. -/
def MSOLFormula.Satisfies {V : Type*} (G : SimpleGraph V) (ρV : ℕ → V) (ρS : ℕ → Set V) :
    MSOLFormula → Prop
  | .eq x y => ρV x = ρV y
  | .adj x y => G.Adj (ρV x) (ρV y)
  | .mem x X => ρV x ∈ ρS X
  | .not φ => ¬φ.Satisfies G ρV ρS
  | .and φ ψ => φ.Satisfies G ρV ρS ∧ ψ.Satisfies G ρV ρS
  | .or φ ψ => φ.Satisfies G ρV ρS ∨ ψ.Satisfies G ρV ρS
  | .existsV x φ => ∃ v : V, φ.Satisfies G (Function.update ρV x v) ρS
  | .forallV x φ => ∀ v : V, φ.Satisfies G (Function.update ρV x v) ρS
  | .existsS X φ => ∃ S : Set V, φ.Satisfies G ρV (Function.update ρS X S)
  | .forallS X φ => ∀ S : Set V, φ.Satisfies G ρV (Function.update ρS X S)

/-! ### 2. Lemma `th:treewidth-msol-exists` (`main.tex:1024–1070`) -/

/-- `O(k)`-length MSOL formula expressing `edistSet G (ρV uVar) (ρS sSetVar) ≤ k` via walks of
length at most `k` (repairing `main.tex:1067`'s exact-length-`k` formulation). -/
def walkLeMSOL : ℕ → ℕ → ℕ → MSOLFormula
  | 0, uVar, sSetVar => .mem uVar sSetVar
  | k + 1, uVar, sSetVar =>
    .or (.mem uVar sSetVar)
      (.existsV (uVar + 1) (.and (.adj uVar (uVar + 1)) (walkLeMSOL k (uVar + 1) sSetVar)))

/-- Size of `walkLeMSOL k u s` is exactly `5 * k + 1`. -/
theorem walkLeMSOL_size (k u s : ℕ) : (walkLeMSOL k u s).size = 5 * k + 1 := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [walkLeMSOL, MSOLFormula.size, ih]
    omega

/-- Exact semantics of `walkLeMSOL`: `G ⊨ walkLeMSOL k u S` iff `edistSet G (ρV u) (ρS S) ≤ k`. -/
theorem walkLeMSOL_satisfies_iff {V : Type*} (G : SimpleGraph V) (ρV : ℕ → V) (ρS : ℕ → Set V)
    (k uVar sSetVar : ℕ) :
    (walkLeMSOL k uVar sSetVar).Satisfies G ρV ρS ↔
      ∃ w ∈ ρS sSetVar, G.edist (ρV uVar) w ≤ k := by
  induction k generalizing uVar ρV with
  | zero =>
    simp only [walkLeMSOL, MSOLFormula.Satisfies, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff]
    exact ⟨fun h => ⟨ρV uVar, h, rfl⟩, fun ⟨_, hw, heq⟩ => heq ▸ hw⟩
  | succ k ih =>
    simp only [walkLeMSOL, MSOLFormula.Satisfies]
    constructor
    · rintro (hu | ⟨v, huv, hrest⟩)
      · exact ⟨ρV uVar, hu, by simp⟩
      · rw [ih] at hrest
        obtain ⟨w, hw, hd⟩ := hrest
        simp only [Function.update_self, Function.update_of_ne (by omega : uVar ≠ uVar + 1)] at huv
        refine ⟨w, hw, (SimpleGraph.edist_triangle (v := v)).trans ?_⟩
        simp only [Function.update_self] at hd
        have h1 : G.edist (ρV uVar) v ≤ 1 :=
          (SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl huv)
        calc G.edist (ρV uVar) v + G.edist v w ≤ 1 + (k : ℕ∞) := add_le_add h1 hd
          _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]
    · rintro ⟨w, hw, hd⟩
      by_cases h0 : G.edist (ρV uVar) w = 0
      · left; exact (SimpleGraph.edist_eq_zero_iff.mp h0).symm ▸ hw
      · right
        have hne_top : G.edist (ρV uVar) w ≠ ⊤ := ne_top_of_le_ne_top (by simp) hd
        have hreach := SimpleGraph.edist_ne_top_iff_reachable.mp hne_top
        obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach
        rw [← SimpleGraph.Reachable.coe_dist_eq_edist hreach, ← hp, Nat.cast_le] at hd
        cases hp0 : p with
        | nil => simp at h0
        | @cons _ v _ huv q =>
          refine ⟨v, ?_, (ih _ _).mpr ⟨w, hw, ?_⟩⟩
          · simpa [Function.update_self, Function.update_of_ne (by omega : uVar ≠
            uVar + 1)] using huv
          · simp only [Function.update_self]
            have hq_le : G.edist v w ≤ q.length := SimpleGraph.edist_le q
            have hlen : q.length ≤ k := by simp [hp0] at hd; omega
            exact hq_le.trans (by exact_mod_cast hlen)

/-- MSOL helper: vertex `u` has no neighbors in set `X`. -/
private def degZeroMSOL (u v X : ℕ) : MSOLFormula :=
  .forallV v (.or (.not (.mem v X)) (.not (.adj u v)))

/-- MSOL helper: vertex `u` has at least `1` neighbor in set `X`. -/
private def degGeOneMSOL (u v X : ℕ) : MSOLFormula :=
  .existsV v (.and (.mem v X) (.adj u v))

/-- MSOL helper: vertex `u` has at most `1` neighbor in set `X`. -/
private def degLeOneMSOL (u v w X : ℕ) : MSOLFormula :=
  .forallV v (.forallV w
    (.or (.eq v w) (.or (.not (.mem v X)) (.or (.not (.mem w X))
      (.or (.not (.adj u v)) (.not (.adj u w)))))))

/-- MSOL helper: vertex `u` has at least `2` distinct neighbors in set `X`. -/
private def degGeTwoMSOL (u v w X : ℕ) : MSOLFormula :=
  .existsV v (.existsV w (.and (.not (.eq v w))
    (.and (.mem v X) (.and (.mem w X) (.and (.adj u v) (.adj u w))))))

/-- MSOL helper: vertex `u` has at most `2` distinct neighbors in set `X`. -/
private def degLeTwoMSOL (u v w x X : ℕ) : MSOLFormula :=
  .forallV v (.forallV w (.forallV x
    (.or (.eq v w) (.or (.eq v x) (.or (.eq w x)
      (.or (.not (.mem v X)) (.or (.not (.mem w X)) (.or (.not (.mem x X))
        (.or (.not (.adj u v)) (.or (.not (.adj u w)) (.not (.adj u x))))))))))))

/-- The `O(k)`-length MSOL formula `φ(S)` of Lemma `th:treewidth-msol-exists` (`main.tex:1024–1070`)
with free vertex variables `0 = s`, `1 = t` and free vertex-set variable `0 = S`:
- (1) `s ∈ S ∧ t ∈ S`,
- (2) `∀ u ∈ S, u = s ∨ u = t ∨ deg_S(u) = 2`,
- (3) if `s = t` then `deg_S(s) = 0`, else `deg_S(s) = 1 ∧ deg_S(t) = 1`,
- (4) `∀ u ∈ V, edist(u, S) ≤ k`. -/
def mespMSOLFormula (k : ℕ) : MSOLFormula :=
  let cond1 : MSOLFormula := .and (.mem 0 0) (.mem 1 0)
  let cond2 : MSOLFormula :=
    .forallV 2 (.or (.not (.mem 2 0))
      (.or (.eq 2 0) (.or (.eq 2 1) (.and (degGeTwoMSOL 2 3 4 0) (degLeTwoMSOL 2 3 4 5 0)))))
  let cond3 : MSOLFormula :=
    .or (.and (.eq 0 1) (degZeroMSOL 0 3 0))
      (.and (.not (.eq 0 1))
        (.and (.and (degGeOneMSOL 0 3 0) (degLeOneMSOL 0 3 4 0))
          (.and (degGeOneMSOL 1 3 0) (degLeOneMSOL 1 3 4 0))))
  let cond4 : MSOLFormula := .forallV 2 (walkLeMSOL k 2 0)
  .and cond1 (.and cond2 (.and cond3 cond4))

/-- **Lemma `th:treewidth-msol-exists` — Linear Formula Length**:
`(mespMSOLFormula k).size = 5 * k + O(1)` (specifically `≤ 5 * k + 120`). -/
theorem mespMSOLFormula_size_le (k : ℕ) : (mespMSOLFormula k).size ≤ 5 * k + 120 := by
  unfold mespMSOLFormula degZeroMSOL degGeOneMSOL degLeOneMSOL degGeTwoMSOL degLeTwoMSOL
  simp only [MSOLFormula.size, walkLeMSOL_size]
  omega

/-- Semantic unpacking of `mespMSOLFormula` on a finite `Finset V`. -/
theorem mespMSOLFormula_satisfies_iff {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] (s t : V) (k : ℕ) (S : Finset V) :
    (mespMSOLFormula k).Satisfies G (fun i => if i = 0 then s else t) (fun _ => (S : Set V)) ↔
      s ∈ S ∧ t ∈ S ∧
      (∀ u ∈ S, u ≠ s → u ≠ t → (S.filter (G.Adj u)).card = 2) ∧
      (s = t → (S.filter (G.Adj s)).card = 0) ∧
      (s ≠ t → (S.filter (G.Adj s)).card = 1 ∧ (S.filter (G.Adj t)).card = 1) ∧
      HasEccentricityLe G (S : Set V) k := by
  classical
  have hdeg0 : ∀ u : V, (degZeroMSOL 0 3 0).Satisfies G
      (Function.update (fun i => if i = 0 then s else t) 0 u) (fun _ => (S : Set V)) ↔
      (S.filter (G.Adj u)).card = 0 := fun u => by
    simp only [degZeroMSOL, MSOLFormula.Satisfies, Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_coe]
    exact ⟨fun h x hx hux => (h x).elim (fun h1 => h1 hx) (fun h2 => h2 hux),
      fun h x => if hx : x ∈ S then Or.inr (h hx) else Or.inl hx⟩
  have hdegGe1 : ∀ u : V,
      ((degGeOneMSOL 0 3 0).Satisfies G (Function.update (fun i => if i = 0 then s else t) 0 u)
        (fun _ => (S : Set V)) ∧
       (degLeOneMSOL 0 3 4 0).Satisfies G (Function.update (fun i => if i = 0 then s else t) 0 u)
        (fun _ => (S : Set V))) ↔ (S.filter (G.Adj u)).card = 1 := fun u => by
    simp only [degGeOneMSOL, degLeOneMSOL, MSOLFormula.Satisfies, Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 4), Finset.mem_coe]
    constructor
    · rintro ⟨⟨v, hvS, huv⟩, hle⟩
      have hsub : S.filter (G.Adj u) = {v} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hwS, huw⟩ => ?_, fun h => h ▸ ⟨hvS, huv⟩⟩
        by_contra hne
        rcases hle v w with h1 | h2 | h3 | h4 | h5
        · exact hne h1.symm
        · exact h2 hvS
        · exact h3 hwS
        · exact h4 huv
        · exact h5 huw
      rw [hsub, Finset.card_singleton]
    · intro h1
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      have hv_mem : v ∈ S.filter (G.Adj u) := by rw [hv]; simp
      obtain ⟨hvS, huv⟩ := Finset.mem_filter.mp hv_mem
      refine ⟨⟨v, hvS, huv⟩, fun a b => ?_⟩
      by_cases ha : a ∈ S ∧ G.Adj u a
      · by_cases hb : b ∈ S ∧ G.Adj u b
        · left
          have ha' : a = v := Finset.mem_singleton.mp (hv ▸ Finset.mem_filter.mpr ha)
          have hb' : b = v := Finset.mem_singleton.mp (hv ▸ Finset.mem_filter.mpr hb)
          exact ha'.trans hb'.symm
        · tauto
      · tauto
  have hdeg2 : ∀ u : V,
      ((degGeTwoMSOL 2 3 4 0).Satisfies G (Function.update (fun i => if i = 0 then s else t) 2 u)
        (fun _ => (S : Set V)) ∧
       (degLeTwoMSOL 2 3 4 5 0).Satisfies G (Function.update (fun i => if i = 0 then s else t) 2 u)
        (fun _ => (S : Set V))) ↔ (S.filter (G.Adj u)).card = 2 := fun u => by
    simp only [degGeTwoMSOL, degLeTwoMSOL, MSOLFormula.Satisfies, Function.update_self,
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 5), Finset.mem_coe]
    constructor
    · rintro ⟨⟨v, w, hvw, hvS, hwS, huv, huw⟩, hle⟩
      have hsub : S.filter (G.Adj u) = {v, w} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hxS, hux⟩ => ?_, fun h => h.elim (· ▸ ⟨hvS, huv⟩) (· ▸ ⟨hwS, huw⟩)⟩
        by_contra hne; push Not at hne
        rcases hle v w x with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
        · exact hvw h1
        · exact hne.1 h2.symm
        · exact hne.2 h3.symm
        · exact h4 hvS
        · exact h5 hwS
        · exact h6 hxS
        · exact h7 huv
        · exact h8 huw
        · exact h9 hux
      rw [hsub, Finset.card_pair hvw]
    · intro h2
      obtain ⟨v, w, hvw, hset⟩ := Finset.card_eq_two.mp h2
      have hv_m : v ∈ S.filter (G.Adj u) := by rw [hset]; simp
      have hw_m : w ∈ S.filter (G.Adj u) := by rw [hset]; simp
      obtain ⟨hvS, huv⟩ := Finset.mem_filter.mp hv_m
      obtain ⟨hwS, huw⟩ := Finset.mem_filter.mp hw_m
      refine ⟨⟨v, w, hvw, hvS, hwS, huv, huw⟩, fun a b c => ?_⟩
      by_cases ha : a ∈ S ∧ G.Adj u a
      · by_cases hb : b ∈ S ∧ G.Adj u b
        · by_cases hc : c ∈ S ∧ G.Adj u c
          · have ha' : a = v ∨ a = w := by simpa [hset] using Finset.mem_filter.mpr ha
            have hb' : b = v ∨ b = w := by simpa [hset] using Finset.mem_filter.mpr hb
            have hc' : c = v ∨ c = w := by simpa [hset] using Finset.mem_filter.mpr hc
            rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
              rcases hc' with rfl | rfl <;> tauto
          · tauto
        · tauto
      · tauto
  have hcond4 : (∀ v : V, (walkLeMSOL k 2 0).Satisfies G
      (Function.update (fun i => if i = 0 then s else t) 2 v) (fun _ => (S : Set V))) ↔
      HasEccentricityLe G (S : Set V) k := by
    rw [hasEccentricityLe_iff]
    simp only [walkLeMSOL_satisfies_iff, Function.update_self, Finset.mem_coe]
  have hupd0 : Function.update (fun i : ℕ => if i = 0 then s else t) 0 s =
      (fun i : ℕ => if i = 0 then s else t) := by
    ext i; by_cases hi : i = 0 <;> simp [hi]
  unfold mespMSOLFormula
  simp only [MSOLFormula.Satisfies, Finset.mem_coe]
  constructor
  · rintro ⟨⟨hs, ht⟩, hc2, hc3, hc4⟩
    refine ⟨hs, ht, fun u hu hus hut => ?_, fun hst => ?_, fun hst => ?_, hcond4.mp hc4⟩
    · have hu' := hc2 u
      simp only [Function.update_self] at hu'
      rcases hu' with hnot | h0 | h1 | hdeg
      · exact (hnot hu).elim
      · exact (hus h0).elim
      · exact (hut h1).elim
      · exact (hdeg2 u).mp hdeg
    · rcases hc3 with ⟨_, hz⟩ | ⟨hne, _⟩
      · exact (hdeg0 s).mp (by rwa [hupd0])
      · exact (hne hst).elim
    · rcases hc3 with ⟨heq, _⟩ | ⟨_, hs1, ht1⟩
      · exact (hst heq).elim
      · refine ⟨(hdegGe1 s).mp ?_, (hdegGe1 t).mp ?_⟩
        · rwa [hupd0]
        · have h1 : (degGeOneMSOL 1 3 0).Satisfies G (fun i => if i = 0 then s else t)
              (fun _ => (S : Set V)) ↔ (degGeOneMSOL 0 3 0).Satisfies G
              (Function.update (fun i => if i = 0 then s else t) 0 t) (fun _ => (S : Set V)) := by
            simp [degGeOneMSOL, MSOLFormula.Satisfies]
          have h2 : (degLeOneMSOL 1 3 4 0).Satisfies G (fun i => if i = 0 then s else t)
              (fun _ => (S : Set V)) ↔ (degLeOneMSOL 0 3 4 0).Satisfies G
              (Function.update (fun i => if i = 0 then s else t) 0 t) (fun _ => (S : Set V)) := by
            simp [degLeOneMSOL, MSOLFormula.Satisfies]
          exact ⟨h1.mp ht1.1, h2.mp ht1.2⟩
  · rintro ⟨hs, ht, h2, h0, h1, hc4⟩
    refine ⟨⟨hs, ht⟩, fun u => ?_, ?_, hcond4.mpr hc4⟩
    · simp only [Function.update_self]
      by_cases hu : u ∈ S
      · by_cases hus : u = s
        · exact Or.inr (Or.inl hus)
        · by_cases hut : u = t
          · exact Or.inr (Or.inr (Or.inl hut))
          · exact Or.inr (Or.inr (Or.inr ((hdeg2 u).mpr (h2 u hu hus hut))))
      · exact Or.inl hu
    · by_cases hst : s = t
      · left
        refine ⟨hst, ?_⟩
        have := (hdeg0 s).mpr (h0 hst)
        rwa [hupd0] at this
      · right
        refine ⟨hst, ?_, ?_⟩
        · have := (hdegGe1 s).mpr (h1 hst).1
          rwa [hupd0] at this
        · have := (hdegGe1 t).mpr (h1 hst).2
          have h1' : (degGeOneMSOL 1 3 0).Satisfies G (fun i => if i = 0 then s else t)
              (fun _ => (S : Set V)) ↔ (degGeOneMSOL 0 3 0).Satisfies G
              (Function.update (fun i => if i = 0 then s else t) 0 t) (fun _ => (S : Set V)) := by
            simp [degGeOneMSOL, MSOLFormula.Satisfies]
          have h2' : (degLeOneMSOL 1 3 4 0).Satisfies G (fun i => if i = 0 then s else t)
              (fun _ => (S : Set V)) ↔ (degLeOneMSOL 0 3 4 0).Satisfies G
              (Function.update (fun i => if i = 0 then s else t) 0 t) (fun _ => (S : Set V)) := by
            simp [degLeOneMSOL, MSOLFormula.Satisfies]
          exact ⟨h1'.mpr this.1, h2'.mpr this.2⟩

/-- Walk-extraction helper for Lemma `th:treewidth-msol-exists`: inside a finite vertex set `S`
containing `s ≠ t` where `deg_S(s) = deg_S(t) = 1` and `deg_S(u) = 2` for all `u ∈ S \ {s, t}`,
there exists a simple `s`-`t` path whose vertices all lie in `S`. -/
theorem exists_path_in_deg_two_set {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {s t : V}
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (hdeg_s : (S.filter (G.Adj s)).card = 1)
    (hdeg_int : ∀ u ∈ S, u ≠ s → u ≠ t → (S.filter (G.Adj u)).card = 2) :
    ∃ p : G.Walk s t, p.IsPath ∧ ∀ w ∈ p.support, w ∈ S := by
  classical
  -- Grow a simple path starting at `s` inside `S`; at every step `u ≠ t` we have a fresh neighbor!
  suffices ∀ (m : ℕ) (u : V) (p : G.Walk s u),
      p.IsPath → (∀ w ∈ p.support, w ∈ S) → S.card - p.support.length = m →
      ∃ q : G.Walk s t, q.IsPath ∧ ∀ w ∈ q.support, w ∈ S by
    exact this (S.card - 1) s Walk.nil Walk.IsPath.nil
      (fun w hw => by rw [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hs) (by simp)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u p hp hsub hm
    by_cases htp : t ∈ p.support
    · exact ⟨p.takeUntil t htp, hp.takeUntil htp,
        fun w hw => hsub w (Walk.support_takeUntil_subset_support p htp hw)⟩
    · have hut : u ≠ t := fun h => htp (h ▸ Walk.end_mem_support p)
      have huS : u ∈ S := hsub u (Walk.end_mem_support p)
      have hlen_le : p.support.length ≤ S.card := by
        rw [← List.toFinset_card_of_nodup hp.support_nodup]
        exact Finset.card_le_card fun w hw => hsub w (List.mem_toFinset.mp hw)
      have hex_next : ∃ v ∈ S, G.Adj u v ∧ v ∉ p.support := by
        by_cases hus : u = s
        · subst hus
          have hp_nil : p = Walk.nil := by
            cases p with
            | nil => rfl
            | cons _ _ =>
                exact ((List.nodup_cons.mp hp.support_nodup).1 (Walk.end_mem_support _)).elim
          obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdeg_s
          have hvm : v ∈ S.filter (G.Adj u) := by rw [hv]; simp
          obtain ⟨hvS, huv⟩ := Finset.mem_filter.mp hvm
          exact ⟨v, hvS, huv, by simp [hp_nil, huv.ne.symm]⟩
        · -- `u` is an internal vertex of `p` (`u ≠ s`, `u ≠ t`); extract its predecessor `prev`:
          cases hr : p.reverse with
          | nil =>
            exact (hus (walk_eq_of_length_zero (by rw [← Walk.length_reverse, hr]; rfl)).symm).elim
          | @cons _ prev _ huprev r_rest =>
            have hprev_in : prev ∈ p.support := by
              have : prev ∈ p.reverse.support := by simp [hr]
              simpa [Walk.support_reverse] using this
            have hdeg2 := hdeg_int u huS hus hut
            obtain ⟨v₁, v₂, hv12, hset⟩ := Finset.card_eq_two.mp hdeg2
            have hv1m : v₁ ∈ S.filter (G.Adj u) := by rw [hset]; simp
            have hv2m : v₂ ∈ S.filter (G.Adj u) := by rw [hset]; simp
            obtain ⟨hv1S, huv1⟩ := Finset.mem_filter.mp hv1m
            obtain ⟨hv2S, huv2⟩ := Finset.mem_filter.mp hv2m
            have hnot_other : ∀ v ∈ S, G.Adj u v → v ≠ prev → v ∉ p.support ∨ v = t := by
              intro v hvS huv hvprev
              by_cases hvt : v = t
              · exact Or.inr hvt
              · left; intro hvp
                by_cases hvs : v = s
                · rcases hvs with rfl
                  cases hp0 : p with
                  | nil => exact hus rfl
                  | @cons _ w _ hsw q =>
                    have hw_ne_u : w ≠ u := by
                      intro hwu; subst hwu
                      cases hq : q with
                      | nil =>
                        have h1 : p.reverse.getVert 1 = v := by simp [hp0, hq]
                        rw [hr, Walk.getVert_cons_succ, Walk.getVert_zero] at h1
                        exact hvprev h1.symm
                      | cons _ _ =>
                        have hnd := hp.support_nodup; rw [hp0, hq] at hnd
                        exact (List.nodup_cons.mp (List.nodup_cons.mp
                          hnd).2).1 (Walk.end_mem_support _)
                    have h2le : 2 ≤ (S.filter (G.Adj v)).card := by
                      have hpair : ({w, u} : Finset V) ⊆ S.filter (G.Adj v) := fun z hz => by
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        refine Finset.mem_filter.mpr (hz.elim (· ▸ ⟨hsub w (by simp [hp0]), hsw⟩)
                          (· ▸ ⟨huS, huv.symm⟩))
                      exact (Finset.card_pair hw_ne_u).symm ▸ Finset.card_le_card hpair
                    omega
                · have hv_ne_u : v ≠ u := huv.ne.symm
                  let htake := p.takeUntil v hvp
                  let hdrop := p.dropUntil v hvp
                  cases htr : htake.reverse with
                  | nil =>
                    exact hvs
                      (walk_eq_of_length_zero (by rw [← Walk.length_reverse, htr]; rfl)).symm
                  | @cons _ a _ hva _ =>
                    cases hdr : hdrop with
                    | nil => exact hv_ne_u (walk_eq_of_length_zero (p := hdrop) (by rw [hdr]; rfl))
                    | @cons _ b _ hvb q_after =>
                      have ha_in : a ∈ p.support := Walk.support_takeUntil_subset_support p hvp
                        (by have : a ∈ htake.reverse.support := by rw [htr]; simp
                            simpa [Walk.support_reverse] using this)
                      have hb_in : b ∈ p.support :=
                        Walk.support_dropUntil_subset_support p hvp
                          (show b ∈ hdrop.support by rw [hdr]; simp)
                      have hab : a ≠ b := by
                        intro heq
                        have hnd := hp.support_nodup
                        have hsp := congrArg Walk.support (Walk.take_spec p hvp)
                        rw [Walk.support_append] at hsp; rw [← hsp] at hnd
                        exact (List.nodup_append.mp hnd).2.2 a
                          (by have : a ∈ htake.reverse.support := by rw [htr]; simp
                              simpa [Walk.support_reverse] using this)
                          b (show b ∈ hdrop.support.tail by rw [hdr]; simp) heq
                      have hau : a ≠ u := by
                        intro heq
                        have hnd := hp.support_nodup
                        have hsp := congrArg Walk.support (Walk.take_spec p hvp)
                        rw [Walk.support_append] at hsp; rw [← hsp] at hnd
                        have hu_d : u ∈ hdrop.support.tail := by
                          have hm := Walk.end_mem_support hdrop
                          rw [walk_support_eq_cons] at hm; exact (List.mem_cons.mp
                            hm).resolve_left hv_ne_u.symm
                        exact (List.nodup_append.mp hnd).2.2 a
                          (by have : a ∈ htake.reverse.support := by rw [htr]; simp
                              simpa [Walk.support_reverse] using this)
                          u hu_d heq
                      have hbu : b ≠ u := by
                        intro heq; subst heq
                        have hq_nil : q_after = Walk.nil := by
                          cases hq : q_after with
                          | nil => rfl
                          | cons _ _ =>
                            have hnd := (hp.dropUntil hvp).support_nodup
                            rw [show p.dropUntil v hvp = hdrop from rfl, hdr, hq] at hnd
                            exact ((List.nodup_cons.mp (List.nodup_cons.mp
                              hnd).2).1 (Walk.end_mem_support _)).elim
                        have hp_eq : p = htake.append (Walk.cons hvb Walk.nil) := by
                          rw [← Walk.take_spec p hvp, show p.dropUntil v hvp =
                            Walk.cons hvb Walk.nil by change hdrop = _; rw [hdr, hq_nil]]
                        have h1 : p.reverse.getVert 1 = v := by
                          rw [hp_eq, Walk.reverse_append]; simp
                        rw [hr, Walk.getVert_cons_succ, Walk.getVert_zero] at h1
                        exact hvprev h1.symm
                      have h3le : 3 ≤ (S.filter (G.Adj v)).card := by
                        have htri : ({a, b, u} : Finset V) ⊆ S.filter (G.Adj v) := fun z hz => by
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                          refine Finset.mem_filter.mpr ?_
                          rcases hz with rfl | rfl | rfl
                          · exact ⟨hsub z ha_in, hva⟩
                          · exact ⟨hsub z hb_in, hvb⟩
                          · exact ⟨huS, huv.symm⟩
                        have hcard3 : ({a, b, u} : Finset V).card = 3 := by
                          rw [Finset.card_insert_of_notMem (by simp [hab, hau]),
                            Finset.card_pair hbu]
                        exact hcard3 ▸ Finset.card_le_card htri
                      have := hdeg_int v hvS hvs hvt; omega
            by_cases h1 : v₁ = prev
            · rcases hnot_other v₂ hv2S huv2 (h1 ▸ hv12.symm) with hnot | rfl
              · exact ⟨v₂, hv2S, huv2, hnot⟩
              · exact ⟨v₂, hv2S, huv2, htp⟩
            · rcases hnot_other v₁ hv1S huv1 h1 with hnot | rfl
              · exact ⟨v₁, hv1S, huv1, hnot⟩
              · exact ⟨v₁, hv1S, huv1, htp⟩
      obtain ⟨v, hvS, huv, hv_not⟩ := hex_next
      let p' : G.Walk s v := p.concat huv
      have hp'_path : p'.IsPath := hp.concat hv_not huv
      have hp'_sub : ∀ w ∈ p'.support, w ∈ S := fun w hw => by
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
        exact hw.elim (hsub w) (fun h => h ▸ hvS)
      have hm' : S.card - p'.support.length < m := by
        rw [Walk.support_concat, List.length_append, List.length_singleton, ← hm]
        have : p.support.length < S.card := by
          have hnd' := hp'_path.support_nodup
          have hle' : p'.support.length ≤ S.card := by
            rw [← List.toFinset_card_of_nodup hnd']
            exact Finset.card_le_card fun w hw => hp'_sub w (List.mem_toFinset.mp hw)
          rw [Walk.support_concat, List.length_append, List.length_singleton] at hle'; omega
        omega
      exact ih (S.card - p'.support.length) hm' v p' hp'_path hp'_sub rfl

/-- **Lemma `th:treewidth-msol-exists` (`main.tex:1024–1070`)**:
for any finite connected graph `G`, target eccentricity `k`, endpoints `s, t`, and vertex set `S`,
`S` is the vertex set of a shortest `s`-`t` path of eccentricity at most `k` if and only if
`G ⊨ mespMSOLFormula k` at `(s, t, S)` and `S.card = G.dist s t + 1`. -/
theorem mespMSOLFormula_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hConn : G.Connected) (s t : V) (k : ℕ)
    (S : Finset V) :
    (∃ p : G.Walk s t, IsShortestPath G p ∧ HasEccentricityLe G {x | x ∈ p.support} k ∧
      p.support.toFinset = S) ↔
      (mespMSOLFormula k).Satisfies G (fun i => if i = 0 then s else t) (fun _ => (S : Set V)) ∧
      S.card = G.dist s t + 1 := by
  classical
  rw [mespMSOLFormula_satisfies_iff]
  constructor
  · rintro ⟨p, hp_sp, hp_ecc, rfl⟩
    have hnd := hp_sp.isPath.support_nodup
    have hset : (p.support.toFinset : Set V) = {x | x ∈ p.support} := by ext x; simp
    refine ⟨⟨by simp, by simp, fun u hu hus hut => ?_, fun hst => ?_, fun hst => ?_,
      hset ▸ hp_ecc⟩, ?_⟩
    · have huP : u ∈ p.support := List.mem_toFinset.mp hu
      let htake := p.takeUntil u huP
      let hdrop := p.dropUntil u huP
      cases htr : htake.reverse with
      | nil =>
        exact (hus (walk_eq_of_length_zero (by rw [← Walk.length_reverse, htr]; rfl)).symm).elim
      | @cons _ a _ hua _ =>
        cases hdr : hdrop with
        | nil => exact (hut (walk_eq_of_length_zero (p := hdrop) (by rw [hdr]; rfl))).elim
        | @cons _ b _ hub _ =>
          have ha_in : a ∈ p.support :=
            Walk.support_takeUntil_subset_support p huP
              (by have : a ∈ htake.reverse.support := by rw [htr]; simp
                  simpa [Walk.support_reverse] using this)
          have hb_in : b ∈ p.support :=
            Walk.support_dropUntil_subset_support p huP
              (show b ∈ hdrop.support by rw [hdr]; simp)
          have hab : a ≠ b := by
            intro heq
            have hsp := congrArg Walk.support (Walk.take_spec p huP)
            rw [Walk.support_append] at hsp; rw [← hsp] at hnd
            exact (List.nodup_append.mp hnd).2.2 a
              (by have : a ∈ htake.reverse.support := by rw [htr]; simp
                  simpa [Walk.support_reverse] using this)
              b (show b ∈ hdrop.support.tail by rw [hdr]; simp) heq
          have hfilt : p.support.toFinset.filter (G.Adj u) = {a, b} := by
            ext z; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert,
              Finset.mem_singleton]
            refine ⟨fun ⟨hzP, huz⟩ => ?_, fun h => h.elim (· ▸ ⟨ha_in, hua⟩) (· ▸ ⟨hb_in, hub⟩)⟩
            have hidx_u := hp_sp.dist_getVert (show p.support.idxOf u ≤ p.length by
              have := List.idxOf_lt_length_of_mem huP; rw [Walk.length_support] at this; omega)
            have hidx_z := hp_sp.dist_getVert (show p.support.idxOf z ≤ p.length by
              have := List.idxOf_lt_length_of_mem hzP; rw [Walk.length_support] at this; omega)
            have hgu : p.getVert (p.support.idxOf u) = u := by
              rw [Walk.getVert_eq_support_getElem p (by
                have := List.idxOf_lt_length_of_mem huP; rw [Walk.length_support] at this; omega),
                List.getElem_idxOf]
            have hgz : p.getVert (p.support.idxOf z) = z := by
              rw [Walk.getVert_eq_support_getElem p (by
                have := List.idxOf_lt_length_of_mem hzP; rw [Walk.length_support] at this; omega),
                List.getElem_idxOf]
            rw [hgu] at hidx_u; rw [hgz] at hidx_z
            have htri1 := SimpleGraph.Reachable.dist_triangle_left (hConn s u) z
            have htri2 := SimpleGraph.Reachable.dist_triangle_left (hConn s z) u
            have hd1 : G.dist u z ≤ 1 := (G.dist_le (Walk.cons huz Walk.nil)).trans (by simp)
            have hd2 : G.dist z u ≤ 1 := (G.dist_le (Walk.cons huz.symm Walk.nil)).trans (by simp)
            have ha_d : G.dist s a + 1 = G.dist s u := by
              have hlen_t := isShortestPath_iff.mp (hp_sp.takeUntil huP)
              have hta : (htake.reverse).length = htake.length := Walk.length_reverse _
              have hda : G.dist s a = htake.length - 1 := by
                have := (hp_sp.takeUntil huP).dist_getVert
                  (show (p.takeUntil u huP).length - 1 ≤ (p.takeUntil u huP).length by omega)
                have hgt : htake.getVert (htake.length - 1) = a := by
                  have hrev_g := Walk.getVert_reverse htake 1
                  simpa [htr] using hrev_g.symm
                rw [hgt] at this; exact this
              have hdu : G.dist s u = htake.length := hlen_t.symm
              have hpos : 1 ≤ htake.length := by rw [← hta, htr]; simp
              omega
            have hb_d : G.dist s u + 1 = G.dist s b := by
              have hspec := congrArg Walk.length (Walk.take_spec p huP)
              rw [Walk.length_append] at hspec
              have hdl : 1 ≤ hdrop.length := by rw [hdr]; simp
              have h1 := hp_sp.dist_getVert
                (show htake.length + 1 ≤ p.length by
                  change htake.length + hdrop.length = p.length at hspec; omega)
              have hgb : p.getVert (htake.length + 1) = b := by
                rw [← Walk.take_spec p huP, Walk.getVert_append,
                  ite_eq_right (show ¬(htake.length + 1 < htake.length) by omega)]
                have hsub1 : htake.length + 1 - htake.length = 1 := by omega
                change hdrop.getVert (htake.length + 1 - htake.length) = b
                rw [hsub1, hdr]; simp
              rw [hgb] at h1
              have hdu : G.dist s u = htake.length :=
                (isShortestPath_iff.mp (hp_sp.takeUntil huP)).symm
              omega
            have hne_zu : z ≠ u := huz.ne.symm
            have hdz_ne : G.dist s z ≠ G.dist s u := fun h => hne_zu
              (eq_of_mem_support_shortest_of_dist_eq hp_sp hzP huP h)
            rcases (show G.dist s z = G.dist s a ∨ G.dist s z = G.dist s b by omega) with h | h
            · left; exact eq_of_mem_support_shortest_of_dist_eq hp_sp hzP ha_in h
            · right; exact eq_of_mem_support_shortest_of_dist_eq hp_sp hzP hb_in h
          rw [hfilt, Finset.card_pair hab]
    · subst hst
      have hp_nil : p = Walk.nil := by
        cases p with
        | nil => rfl
        | cons _ _ => exact ((List.nodup_cons.mp hnd).1 (Walk.end_mem_support _)).elim
      simp [hp_nil]
    · have hs_deg : (p.support.toFinset.filter (G.Adj s)).card = 1 := by
        cases hp0 : p with
        | nil => exact (hst rfl).elim
        | @cons _ w _ hsw q =>
          have hfilt : (Walk.cons hsw q).support.toFinset.filter (G.Adj s) = {w} := by
            ext z; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
            refine ⟨fun ⟨hzP, hsz⟩ => ?_, by rintro rfl; exact ⟨by simp, hsw⟩⟩
            have hdsz : G.dist s z = 1 := by
              have hle : G.dist s z ≤ 1 := (G.dist_le (Walk.cons hsz Walk.nil)).trans (by simp)
              have hpos := dist_pos_of_reachable_ne (hConn s z) hsz.ne; omega
            have hdsw : G.dist s w = 1 := by
              have := (hp0 ▸ hp_sp).dist_getVert (show 1 ≤ (Walk.cons hsw q).length by simp)
              simpa using this
            exact eq_of_mem_support_shortest_of_dist_eq (hp0 ▸ hp_sp) hzP (by simp)
              (hdsz.trans hdsw.symm)
          rw [hfilt, Finset.card_singleton]
      have ht_deg : (p.support.toFinset.filter (G.Adj t)).card = 1 := by
        cases hr0 : p.reverse with
        | nil =>
          exact (hst (walk_eq_of_length_zero (by rw [← Walk.length_reverse, hr0]; rfl)).symm).elim
        | @cons _ w _ htw q =>
          have hw_in : w ∈ p.support := by
            have : w ∈ p.reverse.support := by rw [hr0]; simp
            simpa [Walk.support_reverse] using this
          have hfilt : p.support.toFinset.filter (G.Adj t) = {w} := by
            ext z; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
            refine ⟨fun ⟨hzP, htz⟩ => ?_, fun h => h ▸ ⟨hw_in, htw⟩⟩
            have hdtz : G.dist t z = 1 := by
              have hle : G.dist t z ≤ 1 := (G.dist_le (Walk.cons htz Walk.nil)).trans (by simp)
              have hpos := dist_pos_of_reachable_ne (hConn t z) htz.ne; omega
            have hdtw : G.dist t w = 1 := by
              have := hp_sp.reverse.dist_getVert (show 1 ≤ p.reverse.length by simp [hr0])
              simpa [hr0] using this
            exact eq_of_mem_support_shortest_of_dist_eq hp_sp.reverse
              (by simpa [Walk.support_reverse] using hzP)
              (by simpa [Walk.support_reverse] using hw_in) (hdtz.trans hdtw.symm)
          rw [hfilt, Finset.card_singleton]
      exact ⟨hs_deg, ht_deg⟩
    · rw [List.toFinset_card_of_nodup hnd, Walk.length_support, isShortestPath_iff.mp hp_sp]
  · rintro ⟨⟨hs, ht, h2, h0, h1, hecc⟩, hcard⟩
    by_cases hst : s = t
    · subst hst
      have hcard1 : S.card = 1 := by simpa using hcard
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
      have hsu : s = u := Finset.mem_singleton.mp (hu ▸ hs)
      subst hsu
      refine ⟨Walk.nil, isShortestPath_iff.mpr (by simp), ?_, by simp [hu]⟩
      simpa [hu] using hecc
    · obtain ⟨p, hp_path, hp_sub⟩ := exists_path_in_deg_two_set hs ht hst (h1 hst).1 h2
      have hp_sub_fin : p.support.toFinset ⊆ S := fun w hw => hp_sub w (List.mem_toFinset.mp hw)
      have hlen_ge : G.dist s t ≤ p.length := G.dist_le p
      have hlen_le : p.length + 1 ≤ S.card := by
        rw [← Walk.length_support, ← List.toFinset_card_of_nodup hp_path.support_nodup]
        exact Finset.card_le_card hp_sub_fin
      have hp_sp : IsShortestPath G p := isShortestPath_iff.mpr (by omega)
      have hsup_eq : p.support.toFinset = S :=
        Finset.eq_of_subset_of_card_le hp_sub_fin
          (by rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support]; omega)
      have hset : {x | x ∈ p.support} = (S : Set V) := by
        ext x; rw [← hsup_eq]; simp
      exact ⟨p, hp_sp, hset ▸ hecc, hsup_eq⟩

/-- Counterexample demonstrating why the three boundary details in the proof formula of Lemma
`th:treewidth-msol-exists` (`main.tex:1054–1067`, `arXiv:2008.07898`) require the repairs applied
in `mespMSOLFormula`: (1) on a `1`-vertex graph with `s = t`, a shortest path has `S`-degree `0`
(not `1`); (2) on `K_3`, a shortest `0`-`1` path `S = {0, 1}` has `2` neighbors in `V` for `0`
even though its `S`-degree is `1`; and (3) exact walk length `k = 1` rejects `u ∈ S` on `K_1`
when `k = 1`. -/
theorem treewidth_msol_literal_proof_counterexample :
    let G1 : SimpleGraph (Fin 1) := ⊥
    let S1 : Finset (Fin 1) := {0}
    (S1.filter (G1.Adj 0)).card ≠ 1 ∧
    let G3 : SimpleGraph (Fin 3) := ⊤
    let S3 : Finset (Fin 3) := {0, 1}
    (Finset.univ.filter (G3.Adj 0)).card ≠ 1 ∧
    (S3.filter (G3.Adj 0)).card = 1 ∧
    ¬(∃ v : Fin 1, G1.Adj 0 v ∧ v ∈ (S1 : Set (Fin 1))) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨v, hv, _⟩
  exact hv

end Papers.arxiv_2008_07898
