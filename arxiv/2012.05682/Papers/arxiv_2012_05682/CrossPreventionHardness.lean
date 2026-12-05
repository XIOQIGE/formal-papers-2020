module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Johannes Greiner, Jakub
   Rydval, "Tractable Combinations of Temporal CSPs", arXiv:2012.05682,
   https://arxiv.org/abs/2012.05682, DOI: https://doi.org/10.46298/lmcs-18(2:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05682.DefinabilityDichotomy
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cross-Prevention NP-Hardness for Generic Combinations with $(\mathbb{Q}; <, J)$

This module formalizes the first part of Section 6 and Theorem 1.3 of Bodirsky, Greiner, and Rydval
(*Tractable Combinations of Temporal CSPs*, `arXiv:2012.05682`, `LMCS` 18(2:11), 2022):

* **Proposition 6.1 (`thm:ecsp-hard`)**: recall of `npHard_structureCSP_of_isEssentiallyUnary`.
* **Definition 6.2**: half-open rays `rayH`, constancy coordinates `constCoords`, and the class
  `opClassK` of operations, together with examples (`opMin`, `opMi`, `opMix`, `opMx`, `opPp`,
  unary operations) and non-examples (`dualOp opMin`, `opLl`).
* **Lemma 6.3 (`thm:PolJInK`)**: every polymorphism of $(\mathbb{Q}; J)$ belongs to `opClassK`.
* **Lemma 6.4 (`thm:backwardPropagationOfRays`)**: strict and non-strict backward propagation of
  constancy coordinates along `<`-preserving operations in `opClassK`.
* **Theorem 1.3 (`thm:JPreventCrossesHard`)**: every polymorphism of a generic combination of
  $(\mathbb{Q}; <, J)$ with an $\omega$-categorical structure without algebraicity that can prevent
  crosses is essentially unary, so the combined CSP is `NPHard` (with a non-degenerate witness on
  $(\mathbb{Q}; <, J) * (\mathbb{Q}; <)$).
-/

public section

namespace Papers.arxiv_2012_05682

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing.MultiTapeTM
open PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal PaperLib.CSP

universe u v w

section Section6ClassK

/-- **Proposition 6.1 (`thm:ecsp-hard`, Bodirsky Corollary 6.1.23,
`LMCS-Revision.tex:1764–1766`).** -/
theorem prop_ecsp_hard {L : Language.{0, 0}} [L.IsRelational] [Finite (AtomSym L)]
    {M : Type} [Infinite M] [L.Structure M]
    (enc : AtomSym L ↪ List Bool)
    (hcat : IsOmegaCategorical L M)
    (hconst : ¬HasConstantEndomorphism L M)
    (hunary : ∀ (m : ℕ), 1 ≤ m → ∀ f : (Fin m → M) → M,
      IsStructurePolymorphism L f → IsEssentiallyUnary f) :
    NPHard (encCSP enc encNat) (StructureCSP L M) :=
  npHard_structureCSP_of_isEssentiallyUnary enc hcat hconst hunary

/-- **Definition 6.2 (`LMCS-Revision.tex:1770–1778`).**
The ray `H(a, i) = {b ∈ ℚⁿ | b_i = a_i ∧ ∀ j ≠ i, b_j > a_j}`. -/
@[expose] def rayH {n : ℕ} (a : Fin n → ℚ) (i : Fin n) : Set (Fin n → ℚ) :=
  {b | b i = a i ∧ ∀ j : Fin n, j ≠ i → a j < b j}

/-- **Definition 6.2 (`LMCS-Revision.tex:1770–1778`).**
The set `I_f(a)` of coordinates `i` such that `f` is constant on `H(a, i)`. -/
@[expose] def constCoords {n : ℕ} (f : (Fin n → ℚ) → ℚ) (a : Fin n → ℚ) : Set (Fin n) :=
  {i | ∀ b ∈ rayH a i, ∀ c ∈ rayH a i, f b = f c}

/-- **Definition 6.2 (`LMCS-Revision.tex:1770–1778`).**
The class `𝒦` of operations `f : ℚⁿ → ℚ` ($n \ge 1$) such that `I_f(a)` is nonempty for every
`a ∈ ℚⁿ`. -/
@[expose] def opClassK {n : ℕ} (f : (Fin n → ℚ) → ℚ) : Prop :=
  1 ≤ n ∧ ∀ a : Fin n → ℚ, (constCoords f a).Nonempty

/-- Example after Definition 6.2 (`LMCS-Revision.tex:1781`): every unary operation lies in `𝒦`. -/
theorem opClassK_unary (f : (Fin 1 → ℚ) → ℚ) : opClassK f := by
  refine ⟨le_rfl, fun a => ⟨0, fun b hb c hc => ?_⟩⟩
  have hbc : b = c := by
    ext j
    rw [Fin.eq_zero j]
    exact hb.1.trans hc.1.symm
  rw [hbc]

/-- **Lemma 6.3 (`thm:PolJInK`, `LMCS-Revision.tex:1787–1812`).**
Every polymorphism `f : ℚⁿ → ℚ` ($n \ge 1$) of $(\mathbb{Q}; J)$ belongs to `opClassK`. -/
theorem lemma_polJ_in_K : ∀ {n : ℕ}, 1 ≤ n → ∀ {f : (Fin n → ℚ) → ℚ},
    IsPolymorphism f relJ → opClassK f := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ f hfJ
    cases m with
    | zero => exact opClassK_unary f
    | succ m' =>
      refine ⟨Nat.succ_pos _, fun c => ?_⟩
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hpair : ∀ k : Fin (m' + 2), ∃ a b : Fin (m' + 2) → ℚ,
          a ∈ rayH c k ∧ b ∈ rayH c k ∧ f a < f b := by
        intro k
        have hk : k ∉ constCoords f c := by rw [hempty]; exact Set.notMem_empty k
        dsimp only [constCoords, Set.mem_ofPred_eq] at hk
        push Not at hk
        obtain ⟨u, hu, v, hv, hne⟩ := hk
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨u, v, hu, hv, hlt⟩
        · exact ⟨v, u, hv, hu, hgt⟩
      choose a b ha_ray hb_ray hab_lt using hpair
      obtain ⟨k₀, _, hk₀_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin (m' + 2))) (fun k => f (b k))
          Finset.univ_nonempty
      have hupd_eq : ∀ (k : Fin (m' + 2)), k ≠ k₀ → ∀ (u : Fin (m' + 2) → ℚ),
          u ∈ rayH c k → f u ≤ f (b k₀) → ∀ e : ℚ, c k₀ < e →
          f (Function.update u k₀ e) = f u := by
        intro k hkne u hu hule e he
        have hrows : ∀ j : Fin (m' + 2),
            ![u j, Function.update u k₀ e j, b k₀ j] ∈ relJ := by
          intro j
          by_cases hjk : j = k₀
          · right
            have hbk : b k₀ k₀ = c k₀ := (hb_ray k₀).1
            have huk : c k₀ < u k₀ := hu.2 k₀ hkne.symm
            simp only [hjk, Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            exact ⟨hbk ▸ huk, hbk ▸ he⟩
          · left
            simp [Function.update_of_ne hjk]
        have hres := hfJ (fun j => ![u j, Function.update u k₀ e j, b k₀ j]) hrows
        have h0 : (fun i : Fin 3 =>
            f (fun j => (![u j, Function.update u k₀ e j, b k₀ j] : Fin 3 → ℚ) i)) 0 = f u := rfl
        have h1 : (fun i : Fin 3 =>
            f (fun j => (![u j, Function.update u k₀ e j, b k₀ j] : Fin 3 → ℚ) i)) 1 =
            f (Function.update u k₀ e) := rfl
        have h2 : (fun i : Fin 3 =>
            f (fun j => (![u j, Function.update u k₀ e j, b k₀ j] : Fin 3 → ℚ) i)) 2 =
            f (b k₀) := rfl
        rcases hres with hEq | ⟨hlt, _⟩
        · rw [h0, h1] at hEq; exact hEq.symm
        · rw [h2, h0] at hlt; linarith
      let e : ℚ := c k₀ + 1
      have he : c k₀ < e := by dsimp [e]; linarith
      let f' : (Fin (m' + 1) → ℚ) → ℚ := fun x => f (k₀.insertNth e x)
      have hf'J : IsPolymorphism f' relJ := by
        intro rows hrows
        have hrows' : ∀ j : Fin (m' + 2),
            (fun i : Fin 3 =>
              Fin.insertNth (α := fun _ => ℚ) k₀ e (fun l => rows l i) j) ∈ relJ := by
          intro j
          by_cases hjk : j = k₀
          · subst hjk
            left
            simp [Fin.insertNth_apply_same]
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hjk
            have hvec :
                (fun i : Fin 3 =>
                  Fin.insertNth (α := fun _ => ℚ) k₀ e (fun l' => rows l' i) (k₀.succAbove l)) =
                rows l := by
              ext i; simp [Fin.insertNth_apply_succAbove]
            rw [hvec]; exact hrows l
        have hres := hfJ
          (fun j i => Fin.insertNth (α := fun _ => ℚ) k₀ e (fun l => rows l i) j) hrows'
        convert hres using 1
      have hK' : opClassK f' := ih (Nat.succ_pos m') hf'J
      obtain ⟨j, hj⟩ := hK'.2 (c ∘ k₀.succAbove)
      let k : Fin (m' + 2) := k₀.succAbove j
      have hkne : k ≠ k₀ := Fin.succAbove_ne k₀ j
      have ha'_ray : a k ∘ k₀.succAbove ∈ rayH (c ∘ k₀.succAbove) j := by
        refine ⟨(ha_ray k).1, fun j' hj' => ?_⟩
        exact (ha_ray k).2 (k₀.succAbove j') (fun h => hj' (Fin.succAbove_right_injective h))
      have hb'_ray : b k ∘ k₀.succAbove ∈ rayH (c ∘ k₀.succAbove) j := by
        refine ⟨(hb_ray k).1, fun j' hj' => ?_⟩
        exact (hb_ray k).2 (k₀.succAbove j') (fun h => hj' (Fin.succAbove_right_injective h))
      have heq' : f' (a k ∘ k₀.succAbove) = f' (b k ∘ k₀.succAbove) :=
        hj _ ha'_ray _ hb'_ray
      have hins : ∀ u : Fin (m' + 2) → ℚ,
          k₀.insertNth e (u ∘ k₀.succAbove) = Function.update u k₀ e := by
        intro u
        ext l
        by_cases hlk : l = k₀
        · subst hlk; simp [Fin.insertNth_apply_same]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hlk
          simp [Fin.insertNth_apply_succAbove]
      have hfa : f' (a k ∘ k₀.succAbove) = f (a k) := by
        dsimp only [f']
        rw [hins]
        exact hupd_eq k hkne (a k) (ha_ray k)
          ((hab_lt k).le.trans (hk₀_max k (Finset.mem_univ k))) e he
      have hfb : f' (b k ∘ k₀.succAbove) = f (b k) := by
        dsimp only [f']
        rw [hins]
        exact hupd_eq k hkne (b k) (hb_ray k) (hk₀_max k (Finset.mem_univ k)) e he
      linarith [hab_lt k]

/-- Examples after Definition 6.2 (`LMCS-Revision.tex:1781`): `opMin`, `opMi`, `opMix`, `opMx`, and
`opPp` all belong to `opClassK`. -/
theorem opClassK_canonical_examples :
    opClassK opMin ∧ opClassK opMi ∧ opClassK opMix ∧ opClassK opMx ∧ opClassK opPp :=
  ⟨lemma_polJ_in_K (by decide) isPolymorphism_opMin_relJ,
   lemma_polJ_in_K (by decide) isPolymorphism_opMi_relJ,
   lemma_polJ_in_K (by decide) (relJn_three_eq_relJ ▸ isPolymorphism_opMix_relJn 3 le_rfl),
   lemma_polJ_in_K (by decide) isPolymorphism_opMx_relJ,
   lemma_polJ_in_K (by decide) isPolymorphism_opPp_relJ⟩

/-- Non-examples after Definition 6.2 (`LMCS-Revision.tex:1783`): `max` (`dualOp opMin`) and `opLl`
do not belong to `opClassK`. -/
theorem not_opClassK_max_and_opLl : ¬opClassK (dualOp opMin) ∧ ¬opClassK opLl := by
  constructor
  · intro hK
    obtain ⟨i, hi⟩ := hK.2 ![0, 0]
    fin_cases i
    · have h1 : (![0, 1] : Fin 2 → ℚ) ∈ rayH ![0, 0] 0 := ⟨rfl, fun j hj => by
        fin_cases j
        · exact absurd rfl hj
        · norm_num⟩
      have h2 : (![0, 2] : Fin 2 → ℚ) ∈ rayH ![0, 0] 0 := ⟨rfl, fun j hj => by
        fin_cases j
        · exact absurd rfl hj
        · norm_num⟩
      have heq := hi _ h1 _ h2
      simp [dualOp_eq, opMin_eq] at heq
    · have h1 : (![1, 0] : Fin 2 → ℚ) ∈ rayH ![0, 0] 1 := ⟨rfl, fun j hj => by
        fin_cases j
        · norm_num
        · exact absurd rfl hj⟩
      have h2 : (![2, 0] : Fin 2 → ℚ) ∈ rayH ![0, 0] 1 := ⟨rfl, fun j hj => by
        fin_cases j
        · norm_num
        · exact absurd rfl hj⟩
      have heq := hi _ h1 _ h2
      simp [dualOp_eq, opMin_eq] at heq
  · intro hK
    obtain ⟨i, hi⟩ := hK.2 ![0, 0]
    fin_cases i
    · have h1 : (![0, 1] : Fin 2 → ℚ) ∈ rayH ![0, 0] 0 := ⟨rfl, fun j hj => by
        fin_cases j
        · exact absurd rfl hj
        · norm_num⟩
      have h2 : (![0, 2] : Fin 2 → ℚ) ∈ rayH ![0, 0] 0 := ⟨rfl, fun j hj => by
        fin_cases j
        · exact absurd rfl hj
        · norm_num⟩
      have hvec := injective_opLl (hi _ h1 _ h2)
      have hc := congrFun hvec 1
      norm_num at hc
    · have h1 : (![1, 0] : Fin 2 → ℚ) ∈ rayH ![0, 0] 1 := ⟨rfl, fun j hj => by
        fin_cases j
        · norm_num
        · exact absurd rfl hj⟩
      have h2 : (![2, 0] : Fin 2 → ℚ) ∈ rayH ![0, 0] 1 := ⟨rfl, fun j hj => by
        fin_cases j
        · norm_num
        · exact absurd rfl hj⟩
      have hvec := injective_opLl (hi _ h1 _ h2)
      have hc := congrFun hvec 0
      norm_num at hc

/-- **Lemma 6.4(1) (`thm:backwardPropagationOfRays`, `case:strictlyBackwards`,
`LMCS-Revision.tex:1817–1837`).** -/
theorem lemma_backwardPropagationOfRays_strict {n : ℕ} {f : (Fin n → ℚ) → ℚ}
    (hfK : opClassK f) (hflt : IsPolymorphism f relLt)
    {a b : Fin n → ℚ} {i : Fin n} (hi : i ∈ constCoords f a)
    (hbi : b i < a i) (hbk : ∀ k : Fin n, k ≠ i → a k < b k) :
    constCoords f b = {i} := by
  have hsub : constCoords f b ⊆ {i} := by
    intro j hj
    by_contra hji
    let c : Fin n → ℚ := fun k =>
      if k = j then b j else if k = i then (b i + a i) / 2 else b k + 1
    let d : Fin n → ℚ := fun k =>
      if k = j then c j else if k = i then a i else c k + 1
    let e : Fin n → ℚ := fun k =>
      if k = i then a i else d k + 1
    have hc_bj : c ∈ rayH b j := by
      refine ⟨by simp [c], fun k hkj => ?_⟩
      dsimp only [c]
      simp only [hkj, ↓reduceIte]
      split_ifs with hki
      · subst hki; linarith
      · linarith
    have hd_bj : d ∈ rayH b j := by
      refine ⟨by simp [d, c], fun k hkj => ?_⟩
      dsimp only [d]
      simp only [hkj, ↓reduceIte]
      split_ifs with hki
      · subst hki; exact hbi
      · dsimp only [c]; simp only [hkj, hki, ↓reduceIte]; linarith
    have hd_ai : d ∈ rayH a i := by
      refine ⟨by simp [d, Ne.symm hji], fun k hki => ?_⟩
      dsimp only [d]
      split_ifs with hkj
      · subst hkj; simp only [c, ↓reduceIte]; exact hbk k hki
      · dsimp only [c]; simp only [hkj, hki, ↓reduceIte]; linarith [hbk k hki]
    have he_ai : e ∈ rayH a i := by
      refine ⟨by simp [e], fun k hki => ?_⟩
      dsimp only [e]; simp only [hki, ↓reduceIte]
      linarith [hd_ai.2 k hki]
    have hce : ∀ k : Fin n, c k < e k := by
      intro k
      by_cases hki : k = i
      · subst hki
        dsimp only [c, e]
        simp only [Ne.symm hji, ↓reduceIte]
        linarith
      · dsimp only [e]; simp only [hki, ↓reduceIte]
        dsimp only [d]
        split_ifs with hkj
        · subst hkj; linarith
        · linarith
    have hfc_fd : f c = f d := hj c hc_bj d hd_bj
    have hfd_fe : f d = f e := hi d hd_ai e he_ai
    have hlt := hflt (fun k => ![c k, e k]) (fun k => hce k)
    have h0 : (fun l : Fin 2 => f (fun k => (![c k, e k] : Fin 2 → ℚ) l)) 0 = f c := rfl
    have h1 : (fun l : Fin 2 => f (fun k => (![c k, e k] : Fin 2 → ℚ) l)) 1 = f e := rfl
    change f c < f e at hlt
    linarith
  obtain ⟨j, hj⟩ := hfK.2 b
  have hji : j = i := hsub hj
  subst hji
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hj)

/-- **Lemma 6.4(2) (`thm:backwardPropagationOfRays`, `case:nonStrictlyBackwards`,
`LMCS-Revision.tex:1817–1841`).** -/
theorem lemma_backwardPropagationOfRays_le {n : ℕ} {f : (Fin n → ℚ) → ℚ}
    (hfK : opClassK f) (hflt : IsPolymorphism f relLt)
    {a b : Fin n → ℚ} {i : Fin n} (hi : i ∈ constCoords f a)
    (hbi : b i ≤ a i) (hbk : ∀ k : Fin n, k ≠ i → a k ≤ b k) :
    i ∈ constCoords f b := by
  rcases lt_or_eq_of_le hbi with hlt | heq
  · intro u hu v hv
    let b' : Fin n → ℚ := fun k => if k = i then b i else (b k + min (u k) (v k)) / 2
    have hb'i : b' i < a i := by simpa [b'] using hlt
    have hb'k : ∀ k, k ≠ i → a k < b' k := fun k hki => by
      dsimp only [b']; simp only [hki, ↓reduceIte]
      have hmin : b k < min (u k) (v k) := lt_min (hu.2 k hki) (hv.2 k hki)
      linarith [hbk k hki]
    have hconst' : constCoords f b' = {i} :=
      lemma_backwardPropagationOfRays_strict hfK hflt hi hb'i hb'k
    have hi' : i ∈ constCoords f b' := by rw [hconst']; exact Set.mem_singleton i
    have hu' : u ∈ rayH b' i := by
      refine ⟨by simpa [b'] using hu.1, fun k hki => ?_⟩
      dsimp only [b']; simp only [hki, ↓reduceIte]
      have hmin : b k < min (u k) (v k) := lt_min (hu.2 k hki) (hv.2 k hki)
      linarith [min_le_left (u k) (v k)]
    have hv' : v ∈ rayH b' i := by
      refine ⟨by simpa [b'] using hv.1, fun k hki => ?_⟩
      dsimp only [b']; simp only [hki, ↓reduceIte]
      have hmin : b k < min (u k) (v k) := lt_min (hu.2 k hki) (hv.2 k hki)
      linarith [min_le_right (u k) (v k)]
    exact hi' u hu' v hv'
  · intro u hu v hv
    have hu' : u ∈ rayH a i :=
      ⟨hu.1.trans heq, fun k hki => lt_of_le_of_lt (hbk k hki) (hu.2 k hki)⟩
    have hv' : v ∈ rayH a i :=
      ⟨hv.1.trans heq, fun k hki => lt_of_le_of_lt (hbk k hki) (hv.2 k hki)⟩
    exact hi u hu' v hv'

end Section6ClassK

section Section6Theorem1_3

/-- In an $\omega$-categorical relational structure with no algebraicity over a countable
signature, any finite tuple can be moved off any finite set `S` by an automorphism. -/
private theorem exists_aut_disjoint_finset {L : Language.{u, v}} [hrel : L.IsRelational]
    [Countable (Σ l, L.Relations l)] {M : Type w} [L.Structure M]
    (hcat : IsOmegaCategorical L M) (hna : HasNoAlgebraicity L M)
    (S : Finset M) {r : ℕ} (w : Fin r → M) :
    ∃ g : M ≃[L] M, ∀ j : Fin r, g (w j) ∉ S := by
  classical
  let _ : IsEmpty (Σ l, L.Functions l) := ⟨fun p => (hrel p.1).false p.2⟩
  suffices hrec : ∀ k : ℕ, k ≤ r →
      ∃ g : M ≃[L] M, ∀ j : Fin r, j.1 < k → g (w j) ∉ S from
    let ⟨g, hg⟩ := hrec r le_rfl
    ⟨g, fun j => hg j j.2⟩
  intro k
  induction k with
  | zero => intro _; exact ⟨Language.Equiv.refl L M, fun _ h => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨g, hg⟩ := ih (Nat.le_of_succ_le hk)
    let u : M := g (w ⟨k, hk⟩)
    by_cases huS : u ∈ S
    · let c : Fin k → M := fun i => g (w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)
      have hu_not_c : u ∉ Set.range c := by
        rintro ⟨i, hi⟩
        dsimp only [c] at hi
        exact hg ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ i.2 (hi ▸ huS)
      have hinf := hna.infinite_stabilizer_orbit hcat c hu_not_c
      obtain ⟨b, ⟨h, hfix, hhu⟩, hbS⟩ := hinf.exists_notMem_finset S
      refine ⟨h.comp g, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hfix_j : h (g (w j)) = g (w j) := by
          have := congrFun hfix ⟨j.1, hlt⟩
          simpa [c] using this
        change h (g (w j)) ∉ S
        rw [hfix_j]
        exact hg j hlt
      · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
        subst hj_eq
        change h u ∉ S
        rw [hhu]
        exact hbS
    · refine ⟨g, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hg j hlt
      · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
        subst hj_eq
        exact huS

private theorem ppFormula_realize_map_equiv {L : Language.{u, v}} {M₁ : Type w} {M₂ : Type w}
    [L.Structure M₁] [L.Structure M₂] (e : M₁ ≃[L] M₂) {V : Type}
    (φ : PPFormula L V) (a : V → M₁) :
    φ.Realize M₂ (e ∘ a) ↔ φ.Realize M₁ a := by
  have hatom : ∀ {W : Type} (at_ : PPAtom L W) (v : W → M₁),
      at_.Realize M₂ (e ∘ v) ↔ at_.Realize M₁ v := by
    intro W at_ v
    cases at_ with
    | falsum => exact Iff.rfl
    | varEq x y => simp
    | rel r xs =>
      change Structure.RelMap r (e ∘ (v ∘ xs)) ↔ Structure.RelMap r (v ∘ xs)
      exact e.map_rel r (v ∘ xs)
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨e.symm ∘ w, fun at_ hat => ?_⟩
    have hcomp : e ∘ Sum.elim a (e.symm ∘ w) = Sum.elim (e ∘ a) w := by
      ext z; cases z <;> simp
    exact (hatom at_ (Sum.elim a (e.symm ∘ w))).mp (hcomp ▸ hw at_ hat)
  · rintro ⟨w, hw⟩
    refine ⟨e ∘ w, fun at_ hat => ?_⟩
    have hcomp : e ∘ Sum.elim a w = Sum.elim (e ∘ a) (e ∘ w) := by
      ext z; cases z <;> simp
    exact hcomp ▸ (hatom at_ (Sum.elim a w)).mpr (hw at_ hat)

/-- Core algebraic step of Theorem 1.3 (`LMCS-Revision.tex:1848–1911`): every polymorphism of a
generic combination of $(\mathbb{Q}; <, J)$ with a countable-signature $\omega$-categorical
structure `(L, M)` having no algebraicity and cross prevention is essentially unary. -/
theorem every_pol_genericCombination_ratLtJ_isEssentiallyUnary
    {L : Language.{0, 0}} [L.IsRelational] [Countable (Σ l, L.Relations l)]
    {M : Type} [stM : L.Structure M]
    (hcatM : IsOmegaCategorical L M) (hnaM : HasNoAlgebraicity L M)
    (hcrossM : CanPreventCrosses L M)
    {B : Type} [stB : (RatLtJLang.sum L).Structure B]
    (hgc : IsGenericCombination RatLtJLang L ℚ M B) :
    ∀ (n : ℕ), 1 ≤ n → ∀ f : (Fin n → B) → B,
      IsStructurePolymorphism (RatLtJLang.sum L) f → IsEssentiallyUnary f := by
  classical
  have hcatQ : IsOmegaCategorical RatLtJLang ℚ := by
    let _ : IsTemporalStructure RatLtJLang := isTemporalStructure_ratLtJ
    exact IsTemporalStructure.isOmegaCategorical RatLtJLang
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := hgc.reduct_equivs hcatQ hcatM
  let _ : RatLtJLang.Structure B := leftReduct RatLtJLang L B
  let _ : L.Structure B := rightReduct RatLtJLang L B
  -- Transport everything to `ℚ` via `e₁ : B ≃[RatLtJLang] ℚ`
  let stR : L.Structure ℚ :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun r xs => @Structure.RelMap L B (rightReduct RatLtJLang L B) _ r (e₁.symm ∘ xs) }
  let _ : L.Structure ℚ := stR
  let eQM : @Language.Equiv L ℚ M stR stM :=
    { toEquiv := e₁.toEquiv.symm.trans e₂.toEquiv
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun r xs => by
        change @Structure.RelMap L M stM _ r (e₂ ∘ (e₁.symm ∘ xs)) ↔
          @Structure.RelMap L B (rightReduct RatLtJLang L B) _ r (e₁.symm ∘ xs)
        exact e₂.map_rel' r (e₁.symm ∘ xs) }
  have hcatR : @IsOmegaCategorical L ℚ stR := by
    refine ⟨inferInstance, inferInstance, fun N _ _ _ hN => ?_⟩
    have hNM : N ⊨ L.completeTheory M := by
      rw [Theory.model_iff]
      intro σ hσ
      have hQσ : σ ∈ @Language.completeTheory L ℚ stR :=
        (StrongHomClass.realize_sentence eQM σ).mpr hσ
      exact hN.realize_of_mem σ hQσ
    obtain ⟨eNM⟩ := hcatM.2.2 N hNM
    exact ⟨eQM.symm.comp eNM⟩
  have hnaR : @HasNoAlgebraicity L ℚ stR := by
    apply hasNoAlgebraicity_of_infinite_stabilizer_orbit
    intro F a haF
    let cM : Fin F.card → M := fun i => eQM (F.equivFin.symm i).1
    have haM : eQM a ∉ Set.range cM := by
      rintro ⟨i, hi⟩
      have hEq : (F.equivFin.symm i).1 = a := eQM.toEquiv.injective hi
      exact haF (hEq ▸ (F.equivFin.symm i).2)
    have hinfM := hnaM.infinite_stabilizer_orbit hcatM cM haM
    refine (hinfM.image (f := eQM.symm) eQM.symm.toEquiv.injective.injOn).mono ?_
    rintro y ⟨yM, ⟨gM, hfixM, hgMa⟩, rfl⟩
    refine ⟨(eQM.symm.comp gM).comp eQM, fun p hp => ?_, ?_⟩
    · have hi := congrFun hfixM (F.equivFin ⟨p, hp⟩)
      have hgp : gM (eQM p) = eQM p := by simpa [cM] using hi
      change eQM.symm (gM (eQM p)) = p
      rw [hgp]; simp
    · change eQM.symm (gM (eQM a)) = eQM.symm yM
      rw [hgMa]
  obtain ⟨φM, hφM1, hφM2, hφM3⟩ := hcrossM
  have hφR : @IsCrossPreventionFormula L ℚ stR φM := by
    have htr : ∀ x y u v : ℚ, φM.Realize ℚ ![x, y, u, v] ↔
        φM.Realize M ![eQM x, eQM y, eQM u, eQM v] := by
      intro x y u v
      have hcomp : eQM ∘ ![x, y, u, v] = ![eQM x, eQM y, eQM u, eQM v] := by
        ext i; fin_cases i <;> rfl
      rw [← hcomp]
      exact (ppFormula_realize_map_equiv eQM φM ![x, y, u, v]).symm
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨x, y, u, v, hsat, hxy, huv, hxu, hxv⟩ := hφM1
      refine ⟨eQM.symm x, eQM.symm y, eQM.symm u, eQM.symm v,
        (htr _ _ _ _).mpr (by simpa using hsat), congrArg eQM.symm hxy,
        fun h => huv (eQM.symm.toEquiv.injective h),
        fun h => hxu (eQM.symm.toEquiv.injective h),
        fun h => hxv (eQM.symm.toEquiv.injective h)⟩
    · obtain ⟨x, y, u, v, hsat, hxy, huv, hxu, hyu⟩ := hφM2
      refine ⟨eQM.symm x, eQM.symm y, eQM.symm u, eQM.symm v,
        (htr _ _ _ _).mpr (by simpa using hsat),
        fun h => hxy (eQM.symm.toEquiv.injective h), congrArg eQM.symm huv,
        fun h => hxu (eQM.symm.toEquiv.injective h),
        fun h => hyu (eQM.symm.toEquiv.injective h)⟩
    · rintro ⟨x, y, u, v, hsat, hxy, huv⟩
      exact hφM3 ⟨eQM x, eQM y, eQM u, eQM v, (htr _ _ _ _).mp hsat,
        congrArg eQM hxy, congrArg eQM huv⟩
  -- Now prove essential unarity for any polymorphism `f` of `B`
  intro n hn f hf_pol
  let fQ : (Fin n → ℚ) → ℚ := fun x => e₁ (f (fun i => e₁.symm (x i)))
  have hfQ_lt : IsPolymorphism fQ relLt := by
    intro rows hrows
    have hpol := (isStructurePolymorphism_iff_forall_rel (L := RatLtJLang.sum L)).mp hf_pol
      (Sum.inl RatLtJRel.lt) (fun i => e₁.symm ∘ rows i) (fun i => by
        change @Structure.RelMap RatLtJLang B (leftReduct RatLtJLang L B) 2 RatLtJRel.lt
          (e₁.symm ∘ rows i)
        exact (e₁.symm.map_rel' RatLtJRel.lt (rows i)).mpr (hrows i))
    have hmap := (e₁.map_rel' RatLtJRel.lt _).mpr hpol
    exact hmap
  have hfQ_J : IsPolymorphism fQ relJ := by
    intro rows hrows
    have hpol := (isStructurePolymorphism_iff_forall_rel (L := RatLtJLang.sum L)).mp hf_pol
      (Sum.inl RatLtJRel.relJ) (fun i => e₁.symm ∘ rows i) (fun i => by
        change @Structure.RelMap RatLtJLang B (leftReduct RatLtJLang L B) 3 RatLtJRel.relJ
          (e₁.symm ∘ rows i)
        exact (e₁.symm.map_rel' RatLtJRel.relJ (rows i)).mpr (hrows i))
    have hmap := (e₁.map_rel' RatLtJRel.relJ _).mpr hpol
    exact hmap
  have hfQ_R : @IsStructurePolymorphism L ℚ stR n fQ := by
    rw [isStructurePolymorphism_iff_forall_rel (L := L)]
    intro k r rows hrows
    have hpol := (isStructurePolymorphism_iff_forall_rel (L := RatLtJLang.sum L)).mp hf_pol
      (Sum.inr r) (fun i => e₁.symm ∘ rows i) (fun i => hrows i)
    change @Structure.RelMap L B (rightReduct RatLtJLang L B) k r (e₁.symm ∘ _)
    have hcomp : e₁.symm ∘ (fun j => fQ (fun i => rows i j)) =
        fun j => f (fun i => e₁.symm (rows i j)) := by
      ext j; simp [fQ]
    rw [hcomp]; exact hpol
  have hfQ_K : opClassK fQ := lemma_polJ_in_K hn hfQ_J
  -- Show `constCoords fQ` is globally the same singleton `{i₀}`
  have huniq : ∀ (a b : Fin n → ℚ) (i j : Fin n),
      i ∈ constCoords fQ a → j ∈ constCoords fQ b → i = j := by
    intro a b i j hi hj
    by_contra hij
    let _ : NeZero n := ⟨by omega⟩
    let c : Fin (n + n) → ℚ := Fin.append a b
    let S : Finset ℚ := Finset.univ.image c
    have hS_ne : S.Nonempty := (Finset.univ_nonempty (α := Fin (n + n))).image c
    let lo : ℚ := S.inf' hS_ne id - 1
    let hiQ : ℚ := S.sup' hS_ne id + 1
    have hlo_lt : ∀ z ∈ S, lo < z := fun z hz => by
      have hle : S.inf' hS_ne id ≤ z := Finset.inf'_le (f := id) hz
      dsimp [lo]; linarith
    have hhi_gt : ∀ z ∈ S, z < hiQ := fun z hz => by
      have hle : z ≤ S.sup' hS_ne id := Finset.le_sup' (f := id) hz
      dsimp [hiQ]; linarith
    have ha_mem : ∀ k : Fin n, a k ∈ S := fun k =>
      Finset.mem_image.mpr ⟨Fin.castAdd n k, Finset.mem_univ _, by simp [c]⟩
    have hb_mem : ∀ k : Fin n, b k ∈ S := fun k =>
      Finset.mem_image.mpr ⟨Fin.natAdd n k, Finset.mem_univ _, by
        simpa [c] using Fin.append_right a b k⟩
    obtain ⟨x1, y1, u1, v1, hsat1, hxy1, huv1, hxu1, hxv1⟩ := hφR.1
    obtain ⟨x2, y2, u2, v2, hsat2, hxy2, huv2, hxu2, hyu2⟩ := hφR.2.1
    -- For each coordinate `k`, build `s k : Fin 4 → ℚ` satisfying both `ψ^k` and `φM`
    have hex_s : ∀ k : Fin n, ∃ s : Fin 4 → ℚ,
        φM.Realize ℚ s ∧
        (if k = i then s 0 < a i ∧ s 0 = s 1 else a k < s 0 ∧ a k < s 1) ∧
        (if k = j then s 2 < b j ∧ s 2 = s 3 else b k < s 2 ∧ b k < s 3) := by
      intro k
      let t₁ : Fin 4 → ℚ :=
        if k = i then ![lo, lo, hiQ, hiQ + 1]
        else if k = j then ![hiQ, hiQ + 1, lo, lo]
        else ![hiQ, hiQ + 1, hiQ + 2, hiQ + 2]
      let w₂ : Fin 4 → ℚ := if k = i then ![x1, y1, u1, v1] else ![x2, y2, u2, v2]
      obtain ⟨gR, hgR_disj⟩ :=
        @exists_aut_disjoint_finset L _ _ ℚ stR hcatR hnaR S 4 w₂
      let t₂ : Fin 4 → ℚ := gR ∘ w₂
      have ht₁_disj : ∀ r : Fin 4, e₁.symm (t₁ r) ∉ Set.range (e₁.symm ∘ c) := by
        intro r ⟨p, hp⟩
        have heq : c p = t₁ r := e₁.symm.toEquiv.injective hp
        have hmem : t₁ r ∈ S := heq ▸ Finset.mem_image_of_mem c (Finset.mem_univ p)
        dsimp only [t₁] at hmem
        split_ifs at hmem with hki hkj
        · fin_cases r
          · have h : lo ∈ S := hmem; linarith [hlo_lt _ h]
          · have h : lo ∈ S := hmem; linarith [hlo_lt _ h]
          · have h : hiQ ∈ S := hmem; linarith [hhi_gt _ h]
          · have h : hiQ + 1 ∈ S := hmem; linarith [hhi_gt _ h]
        · fin_cases r
          · have h : hiQ ∈ S := hmem; linarith [hhi_gt _ h]
          · have h : hiQ + 1 ∈ S := hmem; linarith [hhi_gt _ h]
          · have h : lo ∈ S := hmem; linarith [hlo_lt _ h]
          · have h : lo ∈ S := hmem; linarith [hlo_lt _ h]
        · fin_cases r
          · have h : hiQ ∈ S := hmem; linarith [hhi_gt _ h]
          · have h : hiQ + 1 ∈ S := hmem; linarith [hhi_gt _ h]
          · have h : hiQ + 2 ∈ S := hmem; linarith [hhi_gt _ h]
          · have h : hiQ + 2 ∈ S := hmem; linarith [hhi_gt _ h]
      have ht₂_disj : ∀ r : Fin 4, e₁.symm (t₂ r) ∉ Set.range (e₁.symm ∘ c) := by
        intro r ⟨p, hp⟩
        have heq : c p = t₂ r := e₁.symm.toEquiv.injective hp
        have hmem : t₂ r ∈ S := heq ▸ Finset.mem_image_of_mem c (Finset.mem_univ p)
        exact hgR_disj r hmem
      have hlo_lt_hi : lo < hiQ := lt_trans (hlo_lt _ (ha_mem k)) (hhi_gt _ (ha_mem k))
      have hker : ∀ r₁ r₂ : Fin 4,
          e₁.symm (t₁ r₁) = e₁.symm (t₁ r₂) ↔ e₁.symm (t₂ r₁) = e₁.symm (t₂ r₂) := by
        intro r₁ r₂
        simp only [EquivLike.apply_eq_iff_eq]
        change t₁ r₁ = t₁ r₂ ↔ gR (w₂ r₁) = gR (w₂ r₂)
        simp only [EquivLike.apply_eq_iff_eq]
        dsimp only [t₁, w₂]
        split_ifs with hki hkj
        · rw [← hxy1]
          fin_cases r₁ <;> fin_cases r₂ <;>
            simp [huv1, huv1.symm, hxu1, hxu1.symm, hxv1, hxv1.symm,
              hlo_lt_hi.ne, hlo_lt_hi.ne', (by linarith : lo ≠ hiQ + 1),
              (by linarith : hiQ + 1 ≠ lo), (by linarith : hiQ ≠ hiQ + 1),
              (by linarith : hiQ + 1 ≠ hiQ)]
        · rw [← huv2]
          fin_cases r₁ <;> fin_cases r₂ <;>
            simp [hxy2, hxy2.symm, hxu2, hxu2.symm, hyu2, hyu2.symm,
              hlo_lt_hi.ne, hlo_lt_hi.ne', (by linarith : lo ≠ hiQ + 1),
              (by linarith : hiQ + 1 ≠ lo), (by linarith : hiQ ≠ hiQ + 1),
              (by linarith : hiQ + 1 ≠ hiQ)]
        · rw [← huv2]
          fin_cases r₁ <;> fin_cases r₂ <;>
            simp [hxy2, hxy2.symm, hxu2, hxu2.symm, hyu2, hyu2.symm,
              (by linarith : hiQ ≠ hiQ + 1), (by linarith : hiQ + 1 ≠ hiQ),
              (by linarith : hiQ ≠ hiQ + 2), (by linarith : hiQ + 2 ≠ hiQ),
              (by linarith : hiQ + 1 ≠ hiQ + 2), (by linarith : hiQ + 2 ≠ hiQ + 1)]
      obtain ⟨g₁, g₂, hfix₁, _, hmatch⟩ :=
        hgc.exists_orbit_inter_over_params (e₁.symm ∘ c) (e₁.symm ∘ t₁) (e₁.symm ∘ t₂)
          ht₁_disj ht₂_disj hker
      let s : Fin 4 → ℚ := fun r => e₁ (g₁ (e₁.symm (t₁ r)))
      have hs_eq2 : s = fun r => e₁ (g₂ (e₁.symm (t₂ r))) := by
        ext r; exact congrArg e₁ (congrFun hmatch r)
      have hfix_a : ∀ l : Fin n, e₁ (g₁ (e₁.symm (a l))) = a l := fun l => by
        have h1 := congrFun hfix₁ (Fin.castAdd n l)
        simp only [Function.comp_apply, c, Fin.append_left] at h1
        rw [h1]; simp
      have hfix_b : ∀ l : Fin n, e₁ (g₁ (e₁.symm (b l))) = b l := fun l => by
        have h1 := congrFun hfix₁ (Fin.natAdd n l)
        simp only [Function.comp_apply, c, Fin.append_right] at h1
        rw [h1]; simp
      have hord : ∀ x y : ℚ, x < y → e₁ (g₁ (e₁.symm x)) < e₁ (g₁ (e₁.symm y)) := fun x y hxy => by
        have h1 : @Structure.RelMap RatLtJLang B (leftReduct RatLtJLang L B) 2 RatLtJRel.lt
            ![e₁.symm x, e₁.symm y] := by
          have := (e₁.symm.map_rel' RatLtJRel.lt ![x, y]).mpr hxy
          convert this using 1; ext idx; fin_cases idx <;> rfl
        have h2 := (g₁.map_rel' RatLtJRel.lt ![e₁.symm x, e₁.symm y]).mpr h1
        have h3 := (e₁.map_rel' RatLtJRel.lt (g₁ ∘ ![e₁.symm x, e₁.symm y])).mpr h2
        exact h3
      have hs_φ : φM.Realize ℚ s := by
        let gR2 : @Language.Equiv L ℚ ℚ stR stR :=
          { toEquiv := e₁.toEquiv.symm.trans (g₂.toEquiv.trans e₁.toEquiv)
            map_fun' := fun f => isEmptyElim f
            map_rel' := fun r xs => by
              change @Structure.RelMap L B (rightReduct RatLtJLang L B) _ r
                  (e₁.symm ∘ (fun idx => e₁ (g₂ (e₁.symm (xs idx))))) ↔
                @Structure.RelMap L B (rightReduct RatLtJLang L B) _ r (e₁.symm ∘ xs)
              have hcomp : e₁.symm ∘ (fun idx => e₁ (g₂ (e₁.symm (xs idx)))) =
                  g₂ ∘ (e₁.symm ∘ xs) := by ext idx; simp
              rw [hcomp]
              exact g₂.map_rel' r (e₁.symm ∘ xs) }
        have hw_sat : φM.Realize ℚ w₂ := by
          dsimp only [w₂]; split_ifs <;> assumption
        have ht2_sat : φM.Realize ℚ t₂ :=
          (@ppFormula_realize_map_equiv L ℚ ℚ stR stR gR (Fin 4) φM w₂).mpr hw_sat
        have hs_gR2 : s = gR2 ∘ t₂ := hs_eq2
        rw [hs_gR2]
        exact (@ppFormula_realize_map_equiv L ℚ ℚ stR stR gR2 (Fin 4) φM t₂).mpr ht2_sat
      refine ⟨s, hs_φ, ?_, ?_⟩
      · split_ifs with hki
        · subst hki
          have hs0 : s 0 = e₁ (g₁ (e₁.symm lo)) := by simp [s, t₁]
          have hs1 : s 1 = e₁ (g₁ (e₁.symm lo)) := by simp [s, t₁]
          exact ⟨by rw [hs0, ← hfix_a k]; exact hord lo (a k) (hlo_lt _ (ha_mem k)),
            hs0.trans hs1.symm⟩
        · have hs0 : s 0 = e₁ (g₁ (e₁.symm hiQ)) := by
            dsimp only [s, t₁]; simp only [hki, ↓reduceIte]; split_ifs <;> rfl
          have hs1 : s 1 = e₁ (g₁ (e₁.symm (hiQ + 1))) := by
            dsimp only [s, t₁]; simp only [hki, ↓reduceIte]; split_ifs <;> rfl
          exact ⟨by rw [hs0, ← hfix_a k]; exact hord (a k) hiQ (hhi_gt _ (ha_mem k)),
            by rw [hs1, ← hfix_a k]; exact hord (a k) (hiQ + 1) (by linarith [hhi_gt _ (ha_mem k)])⟩
      · split_ifs with hkj
        · subst hkj
          have hki : k ≠ i := Ne.symm hij
          have hs2 : s 2 = e₁ (g₁ (e₁.symm lo)) := by
            dsimp only [s, t₁]; simp only [hki, ↓reduceIte]; rfl
          have hs3 : s 3 = e₁ (g₁ (e₁.symm lo)) := by
            dsimp only [s, t₁]; simp only [hki, ↓reduceIte]; rfl
          exact ⟨by rw [hs2, ← hfix_b k]; exact hord lo (b k) (hlo_lt _ (hb_mem k)),
            hs2.trans hs3.symm⟩
        · by_cases hki : k = i
          · have hs2 : s 2 = e₁ (g₁ (e₁.symm hiQ)) := by
              dsimp only [s, t₁]; simp only [hki, ↓reduceIte]; rfl
            have hs3 : s 3 = e₁ (g₁ (e₁.symm (hiQ + 1))) := by
              dsimp only [s, t₁]; simp only [hki, ↓reduceIte]; rfl
            refine ⟨?_, ?_⟩
            · rw [hs2, ← hfix_b k]; exact hord (b k) hiQ (hhi_gt _ (hb_mem k))
            · rw [hs3, ← hfix_b k]
              exact hord (b k) (hiQ + 1) (by linarith [hhi_gt _ (hb_mem k)])
          · have hs2 : s 2 = e₁ (g₁ (e₁.symm (hiQ + 2))) := by
              dsimp only [s, t₁]; simp only [hki, hkj, ↓reduceIte]; rfl
            have hs3 : s 3 = e₁ (g₁ (e₁.symm (hiQ + 2))) := by
              dsimp only [s, t₁]; simp only [hki, hkj, ↓reduceIte]; rfl
            refine ⟨?_, ?_⟩
            · rw [hs2, ← hfix_b k]
              exact hord (b k) (hiQ + 2) (by linarith [hhi_gt _ (hb_mem k)])
            · rw [hs3, ← hfix_b k]
              exact hord (b k) (hiQ + 2) (by linarith [hhi_gt _ (hb_mem k)])
    choose s hs_φ hs_a hs_b using hex_s
    let sx : Fin n → ℚ := fun k => s k 0
    let sy : Fin n → ℚ := fun k => s k 1
    let su : Fin n → ℚ := fun k => s k 2
    let sv : Fin n → ℚ := fun k => s k 3
    let a' : Fin n → ℚ := fun k => min (a k) (min (sx k) (sy k))
    let b' : Fin n → ℚ := fun k => min (b k) (min (su k) (sv k))
    have ha'_i : a' i ≤ a i := min_le_left _ _
    have ha'_k : ∀ k, k ≠ i → a k ≤ a' k := fun k hki => by
      have hk := hs_a k; simp only [hki, ↓reduceIte] at hk
      exact le_min le_rfl (le_min hk.1.le hk.2.le)
    have hb'_j : b' j ≤ b j := min_le_left _ _
    have hb'_k : ∀ k, k ≠ j → b k ≤ b' k := fun k hkj => by
      have hk := hs_b k; simp only [hkj, ↓reduceIte] at hk
      exact le_min le_rfl (le_min hk.1.le hk.2.le)
    have hi' : i ∈ constCoords fQ a' :=
      lemma_backwardPropagationOfRays_le hfQ_K hfQ_lt hi ha'_i ha'_k
    have hj' : j ∈ constCoords fQ b' :=
      lemma_backwardPropagationOfRays_le hfQ_K hfQ_lt hj hb'_j hb'_k
    have hsx_ray : sx ∈ rayH a' i := by
      have hi_a := hs_a i; simp only [↓reduceIte] at hi_a
      refine ⟨by
          dsimp [a', sx, sy]; rw [← hi_a.2, min_self, min_eq_right hi_a.1.le],
        fun k hki => ?_⟩
      have hk := hs_a k; simp only [hki, ↓reduceIte] at hk
      have ha'eq : a' k = a k := min_eq_left (le_min hk.1.le hk.2.le)
      rw [ha'eq]; exact hk.1
    have hsy_ray : sy ∈ rayH a' i := by
      have hi_a := hs_a i; simp only [↓reduceIte] at hi_a
      refine ⟨by
          dsimp [a', sx, sy]; rw [← hi_a.2, min_self, min_eq_right hi_a.1.le],
        fun k hki => ?_⟩
      have hk := hs_a k; simp only [hki, ↓reduceIte] at hk
      have ha'eq : a' k = a k := min_eq_left (le_min hk.1.le hk.2.le)
      rw [ha'eq]; exact hk.2
    have hsu_ray : su ∈ rayH b' j := by
      have hj_b := hs_b j; simp only [↓reduceIte] at hj_b
      refine ⟨by
          dsimp [b', su, sv]; rw [← hj_b.2, min_self, min_eq_right hj_b.1.le],
        fun k hkj => ?_⟩
      have hk := hs_b k; simp only [hkj, ↓reduceIte] at hk
      have hb'eq : b' k = b k := min_eq_left (le_min hk.1.le hk.2.le)
      rw [hb'eq]; exact hk.1
    have hsv_ray : sv ∈ rayH b' j := by
      have hj_b := hs_b j; simp only [↓reduceIte] at hj_b
      refine ⟨by
          dsimp [b', su, sv]; rw [← hj_b.2, min_self, min_eq_right hj_b.1.le],
        fun k hkj => ?_⟩
      have hk := hs_b k; simp only [hkj, ↓reduceIte] at hk
      have hb'eq : b' k = b k := min_eq_left (le_min hk.1.le hk.2.le)
      rw [hb'eq]; exact hk.2
    have hfx_eq : fQ sx = fQ sy := hi' sx hsx_ray sy hsy_ray
    have hfu_eq : fQ su = fQ sv := hj' su hsu_ray sv hsv_ray
    have hφ_def : IsPPDefinable L ℚ {x : Fin 4 → ℚ | φM.Realize ℚ x} :=
      ⟨φM, rfl⟩
    have hφ_res := hφ_def.isPolymorphism hn hfQ_R s hs_φ
    have hvec : (fun r : Fin 4 => fQ (fun k => s k r)) = ![fQ sx, fQ sy, fQ su, fQ sv] := by
      ext r; fin_cases r <;> rfl
    rw [Set.mem_ofPred_eq, hvec] at hφ_res
    exact hφR.2.2 ⟨fQ sx, fQ sy, fQ su, fQ sv, hφ_res, hfx_eq, hfu_eq⟩
  -- Deduce `fQ` depends only on a single coordinate `i₀`, hence so does `f`
  obtain ⟨i₀, hi₀⟩ := hfQ_K.2 (fun _ => 0)
  have hfQ_dep : ∀ a b : Fin n → ℚ, a i₀ = b i₀ → fQ a = fQ b := by
    intro a b hab
    let c : Fin n → ℚ := fun k => if k = i₀ then a i₀ else min (a k) (b k) - 1
    obtain ⟨j, hj⟩ := hfQ_K.2 c
    have hji : j = i₀ := huniq c (fun _ => 0) j i₀ hj hi₀
    rw [hji] at hj
    have ha_ray : a ∈ rayH c i₀ := ⟨by simp [c], fun k hki => by
      dsimp only [c]; simp only [hki, ↓reduceIte]; linarith [min_le_left (a k) (b k)]⟩
    have hb_ray : b ∈ rayH c i₀ := ⟨by simp [c, hab], fun k hki => by
      dsimp only [c]; simp only [hki, ↓reduceIte]; linarith [min_le_right (a k) (b k)]⟩
    exact hj a ha_ray b hb_ray
  refine Or.inr ⟨i₀, fun x => f (fun _ => x), fun xs => ?_⟩
  have h1 : fQ (fun i => e₁ (xs i)) = fQ (fun _ => e₁ (xs i₀)) :=
    hfQ_dep _ _ rfl
  have h2 : fQ (fun i => e₁ (xs i)) = e₁ (f xs) := by
    dsimp only [fQ]; congr 1; congr 1; ext i; simp
  have h3 : fQ (fun _ => e₁ (xs i₀)) = e₁ (f (fun _ => xs i₀)) := by
    dsimp only [fQ]; congr 1; congr 1; ext i; simp
  rw [h2, h3] at h1
  exact e₁.toEquiv.injective h1

/-- If `AtomSym L₁` and `AtomSym L₂` are finite, then so is `AtomSym (L₁.sum L₂)`. -/
theorem finite_atomSym_sum {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)] : Finite (AtomSym (L₁.sum L₂)) := by
  let f : AtomSym (L₁.sum L₂) → AtomSym L₁ ⊕ AtomSym L₂
    | .falsum => Sum.inl .falsum
    | .eq => Sum.inl .eq
    | .rel k (Sum.inl r) => Sum.inl (.rel k r)
    | .rel k (Sum.inr r) => Sum.inr (.rel k r)
  refine Finite.of_injective f fun a b hab => ?_
  cases a with
  | falsum => cases b with
    | falsum => rfl
    | eq => simp [f] at hab
    | rel k r => cases r <;> simp [f] at hab
  | eq => cases b with
    | falsum => simp [f] at hab
    | eq => rfl
    | rel k r => cases r <;> simp [f] at hab
  | rel k₁ r₁ => cases r₁ with
    | inl r₁ => cases b with
      | falsum => simp [f] at hab
      | eq => simp [f] at hab
      | rel k₂ r₂ => cases r₂ with
        | inl r₂ =>
          simp only [f, Sum.inl.injEq, AtomSym.rel.injEq] at hab
          obtain ⟨rfl, h⟩ := hab; cases h; rfl
        | inr r₂ => simp [f] at hab
    | inr r₁ => cases b with
      | falsum => simp [f] at hab
      | eq => simp [f] at hab
      | rel k₂ r₂ => cases r₂ with
        | inl r₂ => simp [f] at hab
        | inr r₂ =>
          simp only [f, Sum.inr.injEq, AtomSym.rel.injEq] at hab
          obtain ⟨rfl, h⟩ := hab; cases h; rfl

/-- **Theorem 1.3 (`thm:JPreventCrossesHard`, `LMCS-Revision.tex:367–374`, `1848–1911`).**
Let `(L, M)` be a finite-signature countably infinite $\omega$-categorical relational structure
without algebraicity that can prevent crosses. Then the CSP of the union theory
$\mathrm{Th}(\mathbb{Q}; <, J) \cup \mathrm{Th}(M)$ is `NPHard`. -/
theorem thm_JPreventCrossesHard
    {L : Language.{0, 0}} [L.IsRelational] [Finite (AtomSym L)]
    {M : Type} [Infinite M] [L.Structure M]
    (encSum : AtomSym (RatLtJLang.sum L) ↪ List Bool)
    (hcatM : IsOmegaCategorical L M) (hnaM : HasNoAlgebraicity L M)
    (hcrossM : CanPreventCrosses L M) :
    NPHard (encCSP encSum encNat)
      (TheoryCSP (RatLtJLang.sum L)
        (unionOfTheories (RatLtJLang.completeTheory ℚ) (L.completeTheory M))) := by
  let _ : Finite (AtomSym (RatLtJLang.sum L)) := finite_atomSym_sum
  have hcntL : Countable (Σ l, L.Relations l) := by
    have : Finite (Σ l, L.Relations l) :=
      Finite.of_injective (fun p : Σ l, L.Relations l => AtomSym.rel p.1 p.2) fun a b h => by
        rcases a with ⟨k1, r1⟩; rcases b with ⟨k2, r2⟩
        cases h; rfl
    infer_instance
  have hcntQ : Countable (Σ l, RatLtJLang.Relations l) := by
    let g : (Σ l, RatLtJRel l) → Fin 2
      | ⟨_, .lt⟩ => 0 | ⟨_, .relJ⟩ => 1
    refine Function.Injective.countable (f := g) fun a b hab => ?_
    rcases a with ⟨_, r1⟩; rcases b with ⟨_, r2⟩
    cases r1 <;> cases r2 <;> simp [g] at hab <;> rfl
  let _ : IsTemporalStructure RatLtJLang := isTemporalStructure_ratLtJ
  have hcatQ : IsOmegaCategorical RatLtJLang ℚ :=
    IsTemporalStructure.isOmegaCategorical RatLtJLang
  have hnaQ : HasNoAlgebraicity RatLtJLang ℚ :=
    IsTemporalStructure.hasNoAlgebraicity RatLtJLang
  obtain ⟨B, stB, hgc⟩ :=
    (exists_isGenericCombination_iff (L₁ := RatLtJLang) (L₂ := L) ℚ M hcatQ hcatM).mpr
      (Or.inl ⟨hnaQ, hnaM⟩)
  let _ : Countable B := hgc.countable
  let _ : Nonempty B := hgc.nonempty
  obtain ⟨⟨e₁⟩, _⟩ := hgc.reduct_equivs hcatQ hcatM
  let _ : RatLtJLang.Structure B := leftReduct RatLtJLang L B
  let _ : Infinite B := Infinite.of_injective (⇑e₁.symm.toEquiv) e₁.symm.toEquiv.injective
  have hcatB : IsOmegaCategorical (RatLtJLang.sum L) B := hgc.isOmegaCategorical hcatQ hcatM
  have hconstB : ¬HasConstantEndomorphism (RatLtJLang.sum L) B := by
    rintro ⟨c, hc⟩
    have h01 : @Structure.RelMap RatLtJLang B (leftReduct RatLtJLang L B) 2 RatLtJRel.lt
        ![e₁.symm 0, e₁.symm 1] := by
      have := (e₁.symm.map_rel' RatLtJRel.lt ![(0 : ℚ), 1]).mpr (by change (0 : ℚ) < 1; norm_num)
      convert this using 1; ext idx; fin_cases idx <;> rfl
    have hcc := (isStructurePolymorphism_iff_forall_rel (L := RatLtJLang.sum L)).mp hc
      (Sum.inl RatLtJRel.lt) (fun _ => ![e₁.symm 0, e₁.symm 1]) (fun _ => h01)
    have hlt := (e₁.map_rel' RatLtJRel.lt _).mpr hcc
    exact lt_irrefl (e₁ c) hlt
  have hunaryB := every_pol_genericCombination_ratLtJ_isEssentiallyUnary hcatM hnaM hcrossM hgc
  have hhardB : NPHard (encCSP encSum encNat) (StructureCSP (RatLtJLang.sum L) B) :=
    prop_ecsp_hard encSum hcatB hconstB hunaryB
  rwa [structureCSP_genericCombination_eq_union hcatQ hcatM hgc] at hhardB

/-- Non-degenerate joint-hypothesis witness for Theorem 1.3 (`thm_JPreventCrossesHard`):
$(\mathbb{Q}; <)$ satisfies all hypotheses of Theorem 1.3, so
$\mathrm{CSP}(\mathrm{Th}(\mathbb{Q}; <, J) \cup \mathrm{Th}(\mathbb{Q}; <))$ is `NPHard`. -/
theorem witness_thm_JPreventCrossesHard
    (encSum : AtomSym (RatLtJLang.sum RatLtLang) ↪ List Bool) :
    NPHard (encCSP encSum encNat)
      (TheoryCSP (RatLtJLang.sum RatLtLang)
        (unionOfTheories (RatLtJLang.completeTheory ℚ) (RatLtLang.completeTheory ℚ))) := by
  let _ : IsTemporalStructure RatLtLang := isTemporalStructure_ratLt
  have hcnt : Countable (Σ l, RatLtLang.Relations l) := by
    have : Finite (Σ l, RatLtLang.Relations l) :=
      Finite.of_injective (fun p : Σ l, RatLtLang.Relations l => AtomSym.rel p.1 p.2)
        fun a b h => by
          rcases a with ⟨_, r1⟩; rcases b with ⟨_, r2⟩; cases h; rfl
    infer_instance
  exact thm_JPreventCrossesHard encSum
    (IsTemporalStructure.isOmegaCategorical RatLtLang)
    (IsTemporalStructure.hasNoAlgebraicity RatLtLang)
    canPreventCrosses_ratLt

end Section6Theorem1_3

end Papers.arxiv_2012_05682
