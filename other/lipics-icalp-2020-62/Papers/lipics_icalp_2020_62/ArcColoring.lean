module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami and Sai Sandeep,
   "$\boldsymbol{d}$-To-1 Hardness of Coloring $\mathbf{3}$-Colorable Graphs with $O(1)$ Colors",
   lipics-icalp-2020-62, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.62. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Arc-Graph Coloring Reductions and Lemma 8 (Poljak–Rödl and KOWZ)

This module formalizes the promise graph-coloring problem `GapColoring c t`, the Poljak–Rödl
binomial function `poljakRodlB n = Nat.choose n (n / 2)`, a self-contained symmetric chain
decomposition of the Boolean lattice `Finset (Fin n)`, polynomial-time arc-graph reductions
`arcGraph` and `arcGraph2`, an explicit verified 3-coloring of `δ²(K₄)`, and **Lemma 8**:
if `O(1)`-coloring `q`-colorable graphs is NP-hard for some constant `q`, then `O(1)`-coloring
`3`-colorable graphs is NP-hard.

## Main definitions

* `Papers.lipics_icalp_2020_62.GapColoring`: promise problem separating `c`-colorable graphs from
  non-`t`-colorable graphs.
* `Papers.lipics_icalp_2020_62.poljakRodlB`: `b(n) = Nat.choose n (n / 2)`.
* `Papers.lipics_icalp_2020_62.arcGraph` and `Papers.lipics_icalp_2020_62.arcGraph2`:
  one-step and two-step Poljak–Rödl arc-graph constructions on `Cslib.Complexity.Graph`.

## Main results

* `Papers.lipics_icalp_2020_62.exists_comparable_partition_poljakRodlB`: symmetric chain
  partition of `Finset (Fin n)` into `poljakRodlB n` chains.
* `Papers.lipics_icalp_2020_62.polyTimeReducible_gapColoring_arcGraph`: polynomial-time reduction
  from `GapColoring (poljakRodlB c) (poljakRodlB t)` to `GapColoring c t`.
* `Papers.lipics_icalp_2020_62.polyTimeReducible_gapColoring_four_to_three`: polynomial-time
  reduction from `GapColoring 4 (poljakRodlB (2 ^ t))` to `GapColoring 3 t`.
* `Papers.lipics_icalp_2020_62.gapColoring_three_npHard_of_exists_q`: **Lemma 8**.
-/

public section

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace Papers.lipics_icalp_2020_62

/-! ### Promise graph coloring and Poljak–Rödl binomial bounds -/

/-- `KColoring` is monotone in the number of colors. -/
theorem KColoring_mono {c t : ℕ} (h : c ≤ t) : KColoring c ⊆ KColoring t := by
  intro G hG
  rw [mem_KColoring_iff] at hG ⊢
  obtain ⟨col, hlt, hadj⟩ := hG
  exact ⟨col, fun v hv => lt_of_lt_of_le (hlt v hv) h, hadj⟩

/-- The promise problem `GapColoring c t` (`Graph-Coloring(t, c)` in the paper): distinguish
`c`-colorable graphs (`yes`) from graphs that are not `max c t`-colorable (`no`). When `c ≤ t`,
`no = (KColoring t)ᶜ`. -/
def GapColoring (c t : ℕ) : PromiseProblem Cslib.Complexity.Graph where
  yes := KColoring c
  no := (KColoring (max c t))ᶜ
  disjoint := Disjoint.mono_left (KColoring_mono (le_max_left c t)) disjoint_compl_right

theorem mem_yes_GapColoring {c t : ℕ} {G : Cslib.Complexity.Graph} :
    G ∈ (GapColoring c t).yes ↔ G ∈ KColoring c :=
  Iff.rfl

theorem mem_no_GapColoring_of_le {c t : ℕ} (h : c ≤ t) {G : Cslib.Complexity.Graph} :
    G ∈ (GapColoring c t).no ↔ G ∉ KColoring t := by
  simp [GapColoring, max_eq_right h]

theorem GapColoring_mono {c c' t t' : ℕ} (hc : c ≤ c') (ht : t' ≤ t) (hct : c ≤ t)
    (hct' : c' ≤ t') :
    (GapColoring c t).yes ⊆ (GapColoring c' t').yes ∧
      (GapColoring c t).no ⊆ (GapColoring c' t').no := by
  refine ⟨KColoring_mono hc, fun G hG => ?_⟩
  rw [mem_no_GapColoring_of_le hct] at hG
  rw [mem_no_GapColoring_of_le hct']
  exact fun h => hG (KColoring_mono ht h)

/-- The Poljak–Rödl binomial function `b(n) = Nat.choose n (n / 2)`. -/
def poljakRodlB (n : ℕ) : ℕ :=
  Nat.choose n (n / 2)

theorem poljakRodlB_eq_choose (n : ℕ) : poljakRodlB n = Nat.choose n (n / 2) := by
  rw [poljakRodlB]

theorem poljakRodlB_mono : Monotone poljakRodlB := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [poljakRodlB_eq_choose, poljakRodlB_eq_choose]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k + 1) / 2 = k := by omega
    rw [h1, h2]
    cases k with
    | zero => simp
    | succ k =>
      have hsucc : Nat.choose (k + 1 + (k + 1) + 1) (k + 1) =
          Nat.choose (k + 1 + (k + 1)) k + Nat.choose (k + 1 + (k + 1)) (k + 1) :=
        Nat.choose_succ_succ (k + 1 + (k + 1)) k
      omega
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    have hsucc : Nat.choose (2 * k + 1 + 1) (k + 1) =
        Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) :=
      Nat.choose_succ_succ (2 * k + 1) k
    omega

theorem lt_poljakRodlB_of_four_le {n : ℕ} (hn : 4 ≤ n) : n < poljakRodlB n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero =>
    rw [add_zero, poljakRodlB_eq_choose]
    decide
  | succ m ih =>
    have hstep : poljakRodlB (4 + m) + 1 ≤ poljakRodlB (4 + m + 1) := by
      rw [poljakRodlB_eq_choose, poljakRodlB_eq_choose]
      rcases Nat.even_or_odd (4 + m) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h1 : (4 + m) / 2 = k := by omega
        have h2 : (4 + m + 1) / 2 = k := by omega
        rw [h1, h2]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hsucc : Nat.choose (4 + m + 1) (j + 1) =
            Nat.choose (4 + m) j + Nat.choose (4 + m) (j + 1) :=
          Nat.choose_succ_succ (4 + m) j
        have hpos : 0 < Nat.choose (4 + m) j := Nat.choose_pos (by omega)
        omega
      · have h1 : (4 + m) / 2 = k := by omega
        have h2 : (4 + m + 1) / 2 = k + 1 := by omega
        rw [h1, h2]
        have hsucc : Nat.choose (4 + m + 1) (k + 1) =
            Nat.choose (4 + m) k + Nat.choose (4 + m) (k + 1) :=
          Nat.choose_succ_succ (4 + m) k
        have hpos : 0 < Nat.choose (4 + m) (k + 1) := Nat.choose_pos (by omega)
        omega
    rw [show 4 + (m + 1) = 4 + m + 1 by omega]
    omega

theorem four_le_iterate_poljakRodlB (k : ℕ) : 4 ≤ poljakRodlB^[k] 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (le_of_lt (lt_poljakRodlB_of_four_le ih)).trans' (by omega)

theorem exists_iterate_poljakRodlB_ge (q : ℕ) : ∃ k : ℕ, q ≤ poljakRodlB^[k] 4 := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    have h4 : 4 ≤ poljakRodlB^[k] 4 := four_le_iterate_poljakRodlB k
    have hlt : poljakRodlB^[k] 4 < poljakRodlB (poljakRodlB^[k] 4) :=
      lt_poljakRodlB_of_four_le h4
    omega

/-! ### Symmetric chain decomposition of `Finset (Fin n)` -/

/-- A symmetric chain in the Boolean lattice `Finset (Fin n)`: a nonempty list of subsets rising
by `1` element at each step, with `|head| + |last| = n`. -/
private structure SymChain (n : ℕ) where
  elems : List (Finset (Fin n))
  nonempty : elems ≠ []
  step : ∀ i (hi : i + 1 < elems.length),
    elems[i] ⊆ elems[i + 1] ∧ (elems[i + 1]).card = (elems[i]).card + 1
  sym : (elems.head nonempty).card + (elems.getLast nonempty).card = n

private theorem SymChain.getElem_subset_getElem {n : ℕ} (C : SymChain n)
    {i j : ℕ} (hi : i < C.elems.length) (hj : j < C.elems.length) (hij : i ≤ j) :
    C.elems[i] ⊆ C.elems[j] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
    have hlt : i + d < C.elems.length := by omega
    exact (ih hlt (by omega)).trans (C.step (i + d) (by omega)).1

private theorem SymChain.comparable {n : ℕ} (C : SymChain n)
    {A B : Finset (Fin n)} (hA : A ∈ C.elems) (hB : B ∈ C.elems) :
    A ⊆ B ∨ B ⊆ A := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hB
  rcases le_total i j with hij | hji
  · exact Or.inl (C.getElem_subset_getElem hi hj hij)
  · exact Or.inr (C.getElem_subset_getElem hj hi hji)

private theorem SymChain.card_getElem {n : ℕ} (C : SymChain n) (i : ℕ) (hi : i < C.elems.length) :
    (C.elems[i]).card = (C.elems.head C.nonempty).card + i := by
  induction i with
  | zero =>
    rw [add_zero]
    congr 1
    exact (List.head_eq_getElem_zero C.nonempty).symm
  | succ i ih =>
    have hstep := (C.step i hi).2
    rw [hstep, ih (by omega)]
    omega

private theorem SymChain.nodup {n : ℕ} (C : SymChain n) : C.elems.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hci := C.card_getElem i.1 i.2
  have hcj := C.card_getElem j.1 j.2
  have hcard : (C.elems[i.1]).card = (C.elems[j.1]).card := congrArg Finset.card hij
  exact Fin.ext (by omega)

private theorem SymChain.exists_mid {n : ℕ} (C : SymChain n) :
    ∃ S ∈ C.elems, S.card = n / 2 := by
  have hlen : 0 < C.elems.length := List.length_pos_of_ne_nil C.nonempty
  have hlast_eq : C.elems.getLast C.nonempty = C.elems[C.elems.length - 1] :=
    List.getLast_eq_getElem C.nonempty
  have hlast_card := C.card_getElem (C.elems.length - 1) (by omega)
  rw [← hlast_eq] at hlast_card
  have hsym := C.sym
  set a := (C.elems.head C.nonempty).card
  have hidx : n / 2 - a < C.elems.length := by omega
  refine ⟨C.elems[n / 2 - a], List.getElem_mem hidx, ?_⟩
  rw [C.card_getElem (n / 2 - a) hidx]
  omega

private def lift0 {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.map Fin.castSuccEmb

private def lift1 {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (lift0 S)

private theorem notMem_lift0_last {n : ℕ} (S : Finset (Fin n)) : Fin.last n ∉ lift0 S := by
  simp only [lift0, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro x _ hx
  exact (Fin.castSucc_lt_last x).ne hx

private theorem card_lift0 {n : ℕ} (S : Finset (Fin n)) : (lift0 S).card = S.card :=
  Finset.card_map _

private theorem card_lift1 {n : ℕ} (S : Finset (Fin n)) : (lift1 S).card = S.card + 1 := by
  rw [lift1, Finset.card_insert_of_notMem (notMem_lift0_last S), card_lift0]

private theorem lift0_subset_lift0 {n : ℕ} {A B : Finset (Fin n)} (h : A ⊆ B) :
    lift0 A ⊆ lift0 B :=
  Finset.map_subset_map.mpr h

private theorem lift1_subset_lift1 {n : ℕ} {A B : Finset (Fin n)} (h : A ⊆ B) :
    lift1 A ⊆ lift1 B :=
  Finset.insert_subset_insert _ (lift0_subset_lift0 h)

private theorem lift0_injective {n : ℕ} : Function.Injective (lift0 (n := n)) := by
  intro A B h
  ext x
  have hx := Finset.ext_iff.mp h (Fin.castSucc x)
  simpa [lift0] using hx

private theorem lift1_injective {n : ℕ} : Function.Injective (lift1 (n := n)) := by
  intro A B h
  apply lift0_injective
  ext y
  by_cases hy : y = Fin.last n
  · subst hy; simp [notMem_lift0_last]
  · have := Finset.ext_iff.mp h y
    simpa [lift1, hy] using this

private theorem lift0_ne_lift1 {n : ℕ} (A B : Finset (Fin n)) : lift0 A ≠ lift1 B := by
  intro h
  have hmem : Fin.last n ∈ lift0 A := h ▸ Finset.mem_insert_self _ _
  exact notMem_lift0_last A hmem

private def SymChain.extendLong {n : ℕ} (C : SymChain n) : SymChain (n + 1) where
  elems := C.elems.map lift0 ++ [lift1 (C.elems.getLast C.nonempty)]
  nonempty := by simp
  step i hi := by
    simp only [List.length_append, List.length_map, List.length_singleton] at hi
    by_cases hlt : i + 1 < C.elems.length
    · have h1 : (C.elems.map lift0 ++ [lift1 (C.elems.getLast C.nonempty)])[i] =
          lift0 C.elems[i] := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_map]
      have h2 : (C.elems.map lift0 ++ [lift1 (C.elems.getLast C.nonempty)])[i + 1] =
          lift0 C.elems[i + 1] := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_map]
      rw [h1, h2, card_lift0, card_lift0]
      exact ⟨lift0_subset_lift0 (C.step i hlt).1, (C.step i hlt).2⟩
    · have hi_eq : i + 1 = C.elems.length := by omega
      have h1 : (C.elems.map lift0 ++ [lift1 (C.elems.getLast C.nonempty)])[i] =
          lift0 (C.elems.getLast C.nonempty) := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_map,
          List.getLast_eq_getElem C.nonempty]
        congr 2; omega
      have h2 : (C.elems.map lift0 ++ [lift1 (C.elems.getLast C.nonempty)])[i + 1] =
          lift1 (C.elems.getLast C.nonempty) := by
        rw [List.getElem_append_right (by simp; omega)]
        simp [hi_eq]
      rw [h1, h2, card_lift0, card_lift1]
      exact ⟨Finset.subset_insert _ _, rfl⟩
  sym := by
    have hhead : (C.elems.map lift0 ++ [lift1 (C.elems.getLast C.nonempty)]).head (by simp) =
        lift0 (C.elems.head C.nonempty) := by
      have hne : C.elems.map lift0 ≠ [] := by simp [C.nonempty]
      rw [List.head_append_of_ne_nil hne, List.head_map]
    have hlast : (C.elems.map lift0 ++ [lift1 (C.elems.getLast C.nonempty)]).getLast (by simp) =
        lift1 (C.elems.getLast C.nonempty) := by
      rw [List.getLast_append_singleton]
    rw [hhead, hlast, card_lift0, card_lift1]
    have := C.sym
    omega

private def SymChain.extendShort {n : ℕ} (C : SymChain n) (h2 : 2 ≤ C.elems.length) :
    SymChain (n + 1) where
  elems := C.elems.dropLast.map lift1
  nonempty := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_dropLast, List.length_nil] at hlen
    omega
  step i hi := by
    simp only [List.length_map, List.length_dropLast] at hi
    have h1 : (C.elems.dropLast.map lift1)[i] = lift1 C.elems[i] := by
      rw [List.getElem_map, List.getElem_dropLast]
    have h2' : (C.elems.dropLast.map lift1)[i + 1] = lift1 C.elems[i + 1] := by
      rw [List.getElem_map, List.getElem_dropLast]
    rw [h1, h2', card_lift1, card_lift1]
    exact ⟨lift1_subset_lift1 (C.step i (by omega)).1, by rw [(C.step i (by omega)).2]⟩
  sym := by
    have hne : C.elems.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hne' : C.elems.dropLast.map lift1 ≠ [] := by
      intro h; exact hne (List.map_eq_nil_iff.mp h)
    have hhead : (C.elems.dropLast.map lift1).head hne' =
        lift1 (C.elems.head C.nonempty) := by
      rw [List.head_map, List.head_eq_getElem_zero hne, List.getElem_dropLast,
        List.head_eq_getElem_zero C.nonempty]
    have hlast : (C.elems.dropLast.map lift1).getLast hne' =
        lift1 (C.elems[C.elems.length - 2]'(by omega)) := by
      rw [List.getLast_map hne', List.getLast_eq_getElem hne, List.getElem_dropLast]
      congr 2
      simp only [List.length_dropLast]
      omega
    rw [hhead, hlast, card_lift1, card_lift1]
    have hcard_prev := C.card_getElem (C.elems.length - 2) (by omega)
    have hcard_last := C.card_getElem (C.elems.length - 1) (by omega)
    rw [← List.getLast_eq_getElem C.nonempty] at hcard_last
    have hsym := C.sym
    omega

private def SymChain.extendList {n : ℕ} (C : SymChain n) : List (SymChain (n + 1)) :=
  if h2 : 2 ≤ C.elems.length then [C.extendLong, C.extendShort h2] else [C.extendLong]

private theorem exists_symChain_decomp (n : ℕ) :
    ∃ L : List (SymChain n),
      (∀ S : Finset (Fin n), ∃ C ∈ L, S ∈ C.elems) ∧
      L.Pairwise (fun C₁ C₂ => ∀ S, S ∈ C₁.elems → S ∉ C₂.elems) := by
  induction n with
  | zero =>
    let C0 : SymChain 0 :=
      { elems := [∅]
        nonempty := by simp
        step := fun i hi => by simp at hi
        sym := by simp }
    refine ⟨[C0], fun S => ⟨C0, by simp, ?_⟩, by simp⟩
    have hS : S = ∅ := Subsingleton.elim S ∅
    simp [C0, hS]
  | succ n ih =>
    obtain ⟨L, hcov, hdisj⟩ := ih
    refine ⟨L.flatMap SymChain.extendList, ?_, ?_⟩
    · intro T
      let S : Finset (Fin n) := Finset.univ.filter fun x => Fin.castSucc x ∈ T
      obtain ⟨C, hCL, hSC⟩ := hcov S
      by_cases hlast : Fin.last n ∈ T
      · have hT : T = lift1 S := by
          ext y
          by_cases hy : y = Fin.last n
          · subst hy; simp [lift1, hlast]
          · obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr hy
            simp [lift1, lift0, S, hy]
        rw [hT]
        by_cases hSlast : S = C.elems.getLast C.nonempty
        · refine ⟨C.extendLong, List.mem_flatMap.mpr ⟨C, hCL, ?_⟩, ?_⟩
          · unfold SymChain.extendList; split_ifs <;> simp
          · simp [SymChain.extendLong, hSlast]
        · have h2 : 2 ≤ C.elems.length := by
            by_contra hlt
            have hlen1 : C.elems.length = 1 := by
              have := List.length_pos_of_ne_nil C.nonempty; omega
            obtain ⟨i, hi, hSi⟩ := List.mem_iff_getElem.mp hSC
            have hi0 : i = 0 := by omega
            subst hi0
            apply hSlast
            rw [← hSi, List.getLast_eq_getElem C.nonempty]
            congr 1; omega
          have hmem_drop : S ∈ C.elems.dropLast := by
            have hdecomp := List.dropLast_append_getLast C.nonempty
            have hSC' : S ∈ C.elems.dropLast ++ [C.elems.getLast C.nonempty] := hdecomp.symm ▸ hSC
            rcases List.mem_append.mp hSC' with h | h
            · exact h
            · exact absurd (List.mem_singleton.mp h) hSlast
          refine ⟨C.extendShort h2, List.mem_flatMap.mpr ⟨C, hCL, ?_⟩, ?_⟩
          · simp [SymChain.extendList, h2]
          · exact List.mem_map.mpr ⟨S, hmem_drop, rfl⟩
      · have hT : T = lift0 S := by
          ext y
          by_cases hy : y = Fin.last n
          · subst hy; simp [hlast, notMem_lift0_last]
          · obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr hy
            simp [lift0, S]
        rw [hT]
        refine ⟨C.extendLong, List.mem_flatMap.mpr ⟨C, hCL, ?_⟩, ?_⟩
        · unfold SymChain.extendList; split_ifs <;> simp
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨S, hSC, rfl⟩)
    · have hpair_in (C : SymChain n) :
          C.extendList.Pairwise (fun D₁ D₂ => ∀ T, T ∈ D₁.elems → T ∉ D₂.elems) := by
        unfold SymChain.extendList
        split_ifs with h2
        · rw [List.pairwise_cons]
          refine ⟨fun D hD T hT1 hT2 => ?_, List.pairwise_singleton _ _⟩
          rw [List.mem_singleton] at hD
          subst hD
          obtain ⟨A, hAdrop, rfl⟩ := List.mem_map.mp hT2
          rcases List.mem_append.mp hT1 with hL | hR
          · obtain ⟨B, _, hB⟩ := List.mem_map.mp hL
            exact lift0_ne_lift1 B A hB
          · have hAeq : A = C.elems.getLast C.nonempty :=
              lift1_injective (List.mem_singleton.mp hR)
            have hnodup := C.nodup
            rw [← List.dropLast_append_getLast C.nonempty] at hnodup
            have := (List.nodup_append.mp hnodup).2.2 A hAdrop (C.elems.getLast C.nonempty)
              (List.mem_singleton.mpr rfl)
            exact this hAeq
        · simp
      have hmem_src {C : SymChain n} {D : SymChain (n + 1)} (hD : D ∈ C.extendList)
          {T : Finset (Fin (n + 1))} (hT : T ∈ D.elems) :
          ∃ S ∈ C.elems, T = lift0 S ∨ T = lift1 S := by
        unfold SymChain.extendList at hD
        split_ifs at hD with h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
          rcases hD with rfl | rfl
          · rcases List.mem_append.mp hT with hL | hR
            · obtain ⟨S, hSC, rfl⟩ := List.mem_map.mp hL
              exact ⟨S, hSC, Or.inl rfl⟩
            · exact ⟨C.elems.getLast C.nonempty, List.getLast_mem C.nonempty,
                Or.inr (List.mem_singleton.mp hR)⟩
          · obtain ⟨S, hSd, rfl⟩ := List.mem_map.mp hT
            exact ⟨S, List.dropLast_subset C.elems hSd, Or.inr rfl⟩
        · simp only [List.mem_singleton] at hD
          subst hD
          rcases List.mem_append.mp hT with hL | hR
          · obtain ⟨S, hSC, rfl⟩ := List.mem_map.mp hL
            exact ⟨S, hSC, Or.inl rfl⟩
          · exact ⟨C.elems.getLast C.nonempty, List.getLast_mem C.nonempty,
              Or.inr (List.mem_singleton.mp hR)⟩
      rw [List.pairwise_flatMap]
      refine ⟨fun C _ => hpair_in C, hdisj.imp fun {C₁ C₂} hC₁₂ D₁ hD₁ D₂ hD₂ T hT₁ hT₂ => ?_⟩
      obtain ⟨S₁, hS₁, hT₁'⟩ := hmem_src hD₁ hT₁
      obtain ⟨S₂, hS₂, hT₂'⟩ := hmem_src hD₂ hT₂
      rcases hT₁' with rfl | rfl <;> rcases hT₂' with h | h
      · exact hC₁₂ S₁ hS₁ (lift0_injective h ▸ hS₂)
      · exact lift0_ne_lift1 S₁ S₂ h
      · exact lift0_ne_lift1 S₂ S₁ h.symm
      · exact hC₁₂ S₁ hS₁ (lift1_injective h ▸ hS₂)

/-- **Symmetric chain partition theorem**: for every `n : ℕ`, `Finset (Fin n)` can be partitioned
into `poljakRodlB n = Nat.choose n (n / 2)` chains (any two subsets receiving the same color are
comparable under `⊆`). -/
theorem exists_comparable_partition_poljakRodlB (n : ℕ) :
    ∃ χ : Finset (Fin n) → Fin (poljakRodlB n),
      ∀ A B : Finset (Fin n), χ A = χ B → A ⊆ B ∨ B ⊆ A := by
  classical
  obtain ⟨L, hcov, hdisj⟩ := exists_symChain_decomp n
  have hmid : ∀ i : Fin L.length, ∃ S ∈ (L[i.1]).elems, S.card = n / 2 :=
    fun i => (L[i.1]).exists_mid
  let Pmid : Finset (Finset (Fin n)) := Finset.powersetCard (n / 2) Finset.univ
  let f : Fin L.length → ↥Pmid := fun i =>
    ⟨(hmid i).choose, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hmid i).choose_spec.2⟩⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hmem_i : (hmid i).choose ∈ (L[i.1]).elems := (hmid i).choose_spec.1
    have hmem_j : (hmid i).choose ∈ (L[j.1]).elems := by
      have heq : (hmid i).choose = (hmid j).choose := congrArg Subtype.val hij
      rw [heq]; exact (hmid j).choose_spec.1
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hdisj i.1 j.1 i.2 j.2 hlt) _ hmem_i hmem_j
    · exact (List.pairwise_iff_getElem.mp hdisj j.1 i.1 j.2 i.2 hgt) _ hmem_j hmem_i
  have hlen_le : L.length ≤ poljakRodlB n := by
    calc L.length = Fintype.card (Fin L.length) := (Fintype.card_fin L.length).symm
      _ ≤ Fintype.card ↥Pmid := Fintype.card_le_of_injective f hf_inj
      _ = Pmid.card := Fintype.card_coe Pmid
      _ = poljakRodlB n := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, poljakRodlB_eq_choose]
  have hidx (S : Finset (Fin n)) : ∃ i : Fin L.length, S ∈ (L[i.1]).elems := by
    obtain ⟨C, hCL, hSC⟩ := hcov S
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hCL
    exact ⟨⟨i, hi⟩, hSC⟩
  refine ⟨fun S => Fin.castLE hlen_le (hidx S).choose, fun A B hAB => ?_⟩
  let iA := (hidx A).choose
  let iB := (hidx B).choose
  have hfin : iA = iB := Fin.ext (by simpa [iA, iB] using congrArg Fin.val hAB)
  have hA : A ∈ (L[iA.1]).elems := (hidx A).choose_spec
  have hB : B ∈ (L[iA.1]).elems := by simpa [hfin] using (hidx B).choose_spec
  exact (L[iA.1]).comparable hA hB

/-! ### One-step Poljak–Rödl arc-graph construction and reduction -/

/-- The Poljak–Rödl one-step arc graph `δ(G)`: its vertices are directed arcs `Nat.pair u v` of `G`
and its edges join `(u, v)` to `(v, w)`. -/
def arcGraph (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph where
  vertices :=
    G.vertices.flatMap fun u =>
      (G.vertices.filter fun v => G.adjBool u v).map fun v => Nat.pair u v
  edges :=
    G.vertices.flatMap fun u =>
      (G.vertices.filter fun v => G.adjBool u v).flatMap fun v =>
        (G.vertices.filter fun w => G.adjBool v w).map fun w => (Nat.pair u v, Nat.pair v w)

theorem mem_arcGraph_vertices {G : Cslib.Complexity.Graph} {x : ℕ} :
    x ∈ (arcGraph G).vertices ↔
      ∃ u ∈ G.vertices, ∃ v ∈ G.vertices, G.toSimpleGraph.Adj u v ∧ x = Nat.pair u v := by
  simp only [arcGraph, List.mem_flatMap, List.mem_map, List.mem_filter,
    Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩
    exact ⟨u, hu, v, hv, hadj, rfl⟩
  · rintro ⟨u, hu, v, hv, hadj, rfl⟩
    exact ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩

theorem mem_arcGraph_edges {G : Cslib.Complexity.Graph} {e : ℕ × ℕ} :
    e ∈ (arcGraph G).edges ↔
      ∃ u ∈ G.vertices, ∃ v ∈ G.vertices, ∃ w ∈ G.vertices,
        G.toSimpleGraph.Adj u v ∧ G.toSimpleGraph.Adj v w ∧ e = (Nat.pair u v, Nat.pair v w) := by
  simp only [arcGraph, List.mem_flatMap, List.mem_map, List.mem_filter,
    Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, huv⟩, w, ⟨hw, hvw⟩, rfl⟩
    exact ⟨u, hu, v, hv, w, hw, huv, hvw, rfl⟩
  · rintro ⟨u, hu, v, hv, w, hw, huv, hvw, rfl⟩
    exact ⟨u, hu, v, ⟨hv, huv⟩, w, ⟨hw, hvw⟩, rfl⟩

/-- Computing the one-step arc graph `arcGraph G` is polynomial-time. -/
theorem computableInPolyTime_arcGraph : ComputableInPolyTime arcGraph encGraph encGraph := by
  have hV : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.vertices) encGraph
      (encList encNat) := by fun_prop
  have hadj1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1.adjBool p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool :=
    Graph.computableInPolyTime_adjBool.comp (by fun_prop)
  have hneigh : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.vertices.filter fun v => p.1.adjBool p.2 v)
      (encPair encGraph encNat) (encList encNat) :=
    filterWithInput (by fun_prop) hadj1
  have hverts : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => (arcGraph G).vertices)
      encGraph (encList encNat) := by
    refine flatMapWithInput hV ?_
    exact mapWith binary_pair (snd encGraph encNat) hneigh
  have hedges : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => (arcGraph G).edges)
      encGraph (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hV ?_
    refine flatMapWithInput hneigh ?_
    have hproj : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => (q.1.1, q.2))
        (encPair (encPair encGraph encNat) encNat) (encPair encGraph encNat) := by fun_prop
    have hneigh2 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
          q.1.1.vertices.filter fun w => q.1.1.adjBool q.2 w)
        (encPair (encPair encGraph encNat) encNat) (encList encNat) :=
      hneigh.comp hproj
    have hmap : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ =>
          (Nat.pair r.1.1.2 r.1.2, Nat.pair r.1.2 r.2))
        (encPair (encPair (encPair encGraph encNat) encNat) encNat) (encPair encNat encNat) := by
      fun_prop
    exact mapWith hmap id' hneigh2
  exact encGraph_mk_polyTime hverts hedges

/-- **One-step arc-graph completeness**: if `G` is `poljakRodlB c`-colorable, then `arcGraph G` is
`c`-colorable. -/
theorem arcGraph_mem_KColoring {G : Cslib.Complexity.Graph} {c : ℕ}
    (hG : G ∈ KColoring (poljakRodlB c)) : arcGraph G ∈ KColoring c := by
  classical
  rw [mem_KColoring_iff] at hG ⊢
  obtain ⟨κ, hκ_lt, hκ_adj⟩ := hG
  let Pmid : Finset (Finset (Fin c)) := Finset.powersetCard (c / 2) Finset.univ
  have hcard : Fintype.card (Fin (poljakRodlB c)) = Fintype.card ↥Pmid := by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, poljakRodlB_eq_choose]
  let e : Fin (poljakRodlB c) ≃ ↥Pmid := Fintype.equivOfCardEq hcard
  let subsetOf (v : ℕ) : Finset (Fin c) :=
    if hv : κ v < poljakRodlB c then (e ⟨κ v, hv⟩).1 else ∅
  have hsub_ne {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices)
      (huv : G.toSimpleGraph.Adj u v) : (subsetOf u \ subsetOf v).Nonempty := by
    have hku := hκ_lt u hu
    have hkv := hκ_lt v hv
    have hne_idx : (⟨κ u, hku⟩ : Fin (poljakRodlB c)) ≠ ⟨κ v, hkv⟩ :=
      fun h => hκ_adj u hu v hv huv (congrArg Fin.val h)
    have hne_sub : subsetOf u ≠ subsetOf v := by
      simp only [subsetOf, hku, hkv, dite_true]
      intro h
      exact hne_idx (e.injective (Subtype.ext h))
    have hcard_u : (subsetOf u).card = c / 2 := by
      simp only [subsetOf, hku, dite_true]
      exact (Finset.mem_powersetCard.mp (e ⟨κ u, hku⟩).2).2
    have hcard_v : (subsetOf v).card = c / 2 := by
      simp only [subsetOf, hkv, dite_true]
      exact (Finset.mem_powersetCard.mp (e ⟨κ v, hkv⟩).2).2
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hne_sub (Finset.eq_of_subset_of_card_le hsub (by omega))
  let col : ℕ → ℕ := fun x =>
    let p := Nat.unpair x
    if h : (subsetOf p.1 \ subsetOf p.2).Nonempty then (h.choose : Fin c).1 else 0
  have hcol_mem {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices)
      (huv : G.toSimpleGraph.Adj u v) :
      ∃ h : (subsetOf u \ subsetOf v).Nonempty,
        col (Nat.pair u v) = (h.choose : Fin c).1 := by
    have hne := hsub_ne hu hv huv
    refine ⟨hne, ?_⟩
    simp [col, Nat.unpair_pair, hne]
  refine ⟨col, fun x hx => ?_, fun x _ y _ hxy => ?_⟩
  · obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_arcGraph_vertices.mp hx
    obtain ⟨hne, hval⟩ := hcol_mem hu hv huv
    rw [hval]
    exact hne.choose.2
  · rw [Graph.toSimpleGraph_adj] at hxy
    have hdir (u v w : ℕ) (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) (hw : w ∈ G.vertices)
        (huv : G.toSimpleGraph.Adj u v) (hvw : G.toSimpleGraph.Adj v w) :
        col (Nat.pair u v) ≠ col (Nat.pair v w) := by
      obtain ⟨h1, hv1⟩ := hcol_mem hu hv huv
      obtain ⟨h2, hv2⟩ := hcol_mem hv hw hvw
      intro heq
      rw [hv1, hv2] at heq
      have hfin : h1.choose = h2.choose := Fin.ext heq
      have hnotv : h1.choose ∉ subsetOf v := (Finset.mem_sdiff.mp h1.choose_spec).2
      have hinv : h2.choose ∈ subsetOf v := (Finset.mem_sdiff.mp h2.choose_spec).1
      exact hnotv (hfin ▸ hinv)
    rcases hxy.2 with h1 | h2
    · obtain ⟨u, hu, v, hv, w, hw, huv, hvw, he⟩ := mem_arcGraph_edges.mp h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hdir u v w hu hv hw huv hvw
    · obtain ⟨u, hu, v, hv, w, hw, huv, hvw, he⟩ := mem_arcGraph_edges.mp h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact (hdir u v w hu hv hw huv hvw).symm

/-- **One-step arc-graph soundness**: if `arcGraph G` is `t`-colorable, then `G` is
`poljakRodlB t`-colorable. -/
theorem mem_KColoring_of_arcGraph {G : Cslib.Complexity.Graph} {t : ℕ}
    (hG : arcGraph G ∈ KColoring t) : G ∈ KColoring (poljakRodlB t) := by
  classical
  rw [mem_KColoring_iff] at hG ⊢
  obtain ⟨γ, hγ_lt, hγ_adj⟩ := hG
  obtain ⟨χ, hχ_comp⟩ := exists_comparable_partition_poljakRodlB t
  let outColors (u : ℕ) : Finset (Fin t) :=
    Finset.univ.filter fun c =>
      ∃ w ∈ G.vertices, G.toSimpleGraph.Adj u w ∧ γ (Nat.pair u w) = c.1
  refine ⟨fun u => (χ (outColors u)).1, fun u _ => (χ (outColors u)).2,
    fun u hu v hv huv => ?_⟩
  have hnot_sub (a b : ℕ) (ha : a ∈ G.vertices) (hb : b ∈ G.vertices)
      (hab : G.toSimpleGraph.Adj a b) : ¬outColors a ⊆ outColors b := by
    have hab_mem : Nat.pair a b ∈ (arcGraph G).vertices :=
      mem_arcGraph_vertices.mpr ⟨a, ha, b, hb, hab, rfl⟩
    let c₀ : Fin t := ⟨γ (Nat.pair a b), hγ_lt _ hab_mem⟩
    have hc₀_in : c₀ ∈ outColors a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb, hab, rfl⟩
    intro hsub
    have hc₀_b := hsub hc₀_in
    obtain ⟨w, hw, hbw, hγw⟩ := (Finset.mem_filter.mp hc₀_b).2
    have hbw_mem : Nat.pair b w ∈ (arcGraph G).vertices :=
      mem_arcGraph_vertices.mpr ⟨b, hb, w, hw, hbw, rfl⟩
    have hne_pair : Nat.pair a b ≠ Nat.pair b w := by
      intro h
      exact hab.ne (Nat.pair_eq_pair.mp h).1
    have hadj_arc : (arcGraph G).toSimpleGraph.Adj (Nat.pair a b) (Nat.pair b w) := by
      rw [Graph.toSimpleGraph_adj]
      exact ⟨hne_pair, Or.inl (mem_arcGraph_edges.mpr ⟨a, ha, b, hb, w, hw, hab, hbw, rfl⟩)⟩
    exact hγ_adj _ hab_mem _ hbw_mem hadj_arc hγw.symm
  intro heq
  rcases hχ_comp (outColors u) (outColors v) (Fin.ext heq) with h1 | h2
  · exact hnot_sub u v hu hv huv h1
  · exact hnot_sub v u hv hu huv.symm h2

/-- Polynomial-time reduction from `GapColoring (poljakRodlB c) (poljakRodlB t)` to
`GapColoring c t`. -/
theorem polyTimeReducible_gapColoring_arcGraph {c t : ℕ} (hct : c ≤ t) :
    PromiseProblem.PolyTimeReducible encGraph encGraph
      (GapColoring (poljakRodlB c) (poljakRodlB t)) (GapColoring c t) := by
  refine ⟨arcGraph, computableInPolyTime_arcGraph, fun G hG => arcGraph_mem_KColoring hG,
    fun G hG => ?_⟩
  rw [mem_no_GapColoring_of_le (poljakRodlB_mono hct)] at hG
  rw [mem_no_GapColoring_of_le hct]
  exact fun h => hG (mem_KColoring_of_arcGraph h)

/-! ### Two-step directed arc-graph construction and `4 → 3` reduction -/

/-- Explicit 3-coloring of the two-step directed arc graph `δ²(K₄)`: maps every directed 2-walk
`(a, b, c)` with `a ≠ b` and `b ≠ c` in `Fin 4` to `Fin 3` so adjacent 2-walks `(a, b, c)` and
`(b, c, d)` receive distinct colors. -/
private def k4Arc2Color (a b c : Fin 4) : Fin 3 :=
  match a.1, b.1, c.1 with
  | 0, 1, _ => 0
  | 0, 2, 1 => 1
  | 0, 2, _ => 0
  | 0, 3, 1 => 1
  | 0, 3, 2 => 1
  | 0, 3, _ => 0
  | 1, 0, 1 => 1
  | 1, 0, _ => 2
  | 1, 2, 3 => 2
  | 1, 2, _ => 1
  | 1, 3, _ => 1
  | 2, 0, _ => 2
  | 2, 1, _ => 0
  | 2, 3, _ => 1
  | 3, 0, _ => 2
  | 3, 1, _ => 0
  | 3, 2, 1 => 2
  | 3, 2, _ => 0
  | _, _, _ => 0

private theorem k4Arc2Color_valid :
    ∀ a b c d : Fin 4, a ≠ b → b ≠ c → c ≠ d →
      k4Arc2Color a b c ≠ k4Arc2Color b c d := by
  decide

/-- The two-step Poljak–Rödl directed arc graph `δ²(G)` (underlying undirected simple graph):
vertices are directed 2-walks `Nat.pair u (Nat.pair v w)` with `Adj u v` and `Adj v w`, and edges
join `(u, v, w)` to `(v, w, x)`. -/
def arcGraph2 (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph where
  vertices :=
    G.vertices.flatMap fun u =>
      (G.vertices.filter fun v => G.adjBool u v).flatMap fun v =>
        (G.vertices.filter fun w => G.adjBool v w).map fun w =>
          Nat.pair u (Nat.pair v w)
  edges :=
    G.vertices.flatMap fun u =>
      (G.vertices.filter fun v => G.adjBool u v).flatMap fun v =>
        (G.vertices.filter fun w => G.adjBool v w).flatMap fun w =>
          (G.vertices.filter fun x => G.adjBool w x).map fun x =>
            (Nat.pair u (Nat.pair v w), Nat.pair v (Nat.pair w x))

theorem mem_arcGraph2_vertices {G : Cslib.Complexity.Graph} {p : ℕ} :
    p ∈ (arcGraph2 G).vertices ↔
      ∃ u ∈ G.vertices, ∃ v ∈ G.vertices, ∃ w ∈ G.vertices,
        G.toSimpleGraph.Adj u v ∧ G.toSimpleGraph.Adj v w ∧
        p = Nat.pair u (Nat.pair v w) := by
  simp only [arcGraph2, List.mem_flatMap, List.mem_map, List.mem_filter,
    Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, huv⟩, w, ⟨hw, hvw⟩, rfl⟩
    exact ⟨u, hu, v, hv, w, hw, huv, hvw, rfl⟩
  · rintro ⟨u, hu, v, hv, w, hw, huv, hvw, rfl⟩
    exact ⟨u, hu, v, ⟨hv, huv⟩, w, ⟨hw, hvw⟩, rfl⟩

theorem mem_arcGraph2_edges {G : Cslib.Complexity.Graph} {e : ℕ × ℕ} :
    e ∈ (arcGraph2 G).edges ↔
      ∃ u ∈ G.vertices, ∃ v ∈ G.vertices, ∃ w ∈ G.vertices, ∃ x ∈ G.vertices,
        G.toSimpleGraph.Adj u v ∧ G.toSimpleGraph.Adj v w ∧ G.toSimpleGraph.Adj w x ∧
        e = (Nat.pair u (Nat.pair v w), Nat.pair v (Nat.pair w x)) := by
  simp only [arcGraph2, List.mem_flatMap, List.mem_map, List.mem_filter,
    Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, huv⟩, w, ⟨hw, hvw⟩, x, ⟨hx, hwx⟩, rfl⟩
    exact ⟨u, hu, v, hv, w, hw, x, hx, huv, hvw, hwx, rfl⟩
  · rintro ⟨u, hu, v, hv, w, hw, x, hx, huv, hvw, hwx, rfl⟩
    exact ⟨u, hu, v, ⟨hv, huv⟩, w, ⟨hw, hvw⟩, x, ⟨hx, hwx⟩, rfl⟩

/-- Computing the two-step arc graph `arcGraph2 G` is polynomial-time. -/
theorem computableInPolyTime_arcGraph2 : ComputableInPolyTime arcGraph2 encGraph encGraph := by
  have hV : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.vertices) encGraph
      (encList encNat) := by fun_prop
  have hadj1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1.adjBool p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool :=
    Graph.computableInPolyTime_adjBool.comp (by fun_prop)
  have hneigh : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.vertices.filter fun v => p.1.adjBool p.2 v)
      (encPair encGraph encNat) (encList encNat) :=
    filterWithInput (by fun_prop) hadj1
  have hproj2 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => (q.1.1, q.2))
      (encPair (encPair encGraph encNat) encNat) (encPair encGraph encNat) := by fun_prop
  have hneigh2 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        q.1.1.vertices.filter fun w => q.1.1.adjBool q.2 w)
      (encPair (encPair encGraph encNat) encNat) (encList encNat) :=
    hneigh.comp hproj2
  have hverts : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => (arcGraph2 G).vertices)
      encGraph (encList encNat) := by
    refine flatMapWithInput hV ?_
    refine flatMapWithInput hneigh ?_
    have hmap : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ =>
          Nat.pair r.1.1.2 (Nat.pair r.1.2 r.2))
        (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat := by
      fun_prop
    exact mapWith hmap id' hneigh2
  have hedges : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => (arcGraph2 G).edges)
      encGraph (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hV ?_
    refine flatMapWithInput hneigh ?_
    refine flatMapWithInput hneigh2 ?_
    have hproj3 : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => (r.1.1.1, r.2))
        (encPair (encPair (encPair encGraph encNat) encNat) encNat)
        (encPair encGraph encNat) := by fun_prop
    have hneigh3 : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ =>
          r.1.1.1.vertices.filter fun x => r.1.1.1.adjBool r.2 x)
        (encPair (encPair (encPair encGraph encNat) encNat) encNat) (encList encNat) :=
      hneigh.comp hproj3
    have hmap : ComputableInPolyTime
        (fun s : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ =>
          (Nat.pair s.1.1.1.2 (Nat.pair s.1.1.2 s.1.2),
            Nat.pair s.1.1.2 (Nat.pair s.1.2 s.2)))
        (encPair (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat)
        (encPair encNat encNat) := by
      fun_prop
    exact mapWith hmap id' hneigh3
  exact encGraph_mk_polyTime hverts hedges

/-- **Two-step arc-graph completeness (`4 → 3`)**: if `G` is `4`-colorable, then `arcGraph2 G` is
`3`-colorable. -/
theorem arcGraph2_mem_KColoring_three_of_four {G : Cslib.Complexity.Graph}
    (hG : G ∈ KColoring 4) : arcGraph2 G ∈ KColoring 3 := by
  rw [mem_KColoring_iff] at hG ⊢
  obtain ⟨κ, hκ_lt, hκ_adj⟩ := hG
  let fin4Of (v : ℕ) : Fin 4 := if h : κ v < 4 then ⟨κ v, h⟩ else 0
  have hfin4_ne {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices)
      (huv : G.toSimpleGraph.Adj u v) : fin4Of u ≠ fin4Of v := by
    have hku := hκ_lt u hu
    have hkv := hκ_lt v hv
    simp only [fin4Of, hku, hkv, dite_true]
    intro h
    exact hκ_adj u hu v hv huv (congrArg Fin.val h)
  let col : ℕ → ℕ := fun p =>
    let a := (Nat.unpair p).1
    let bc := Nat.unpair (Nat.unpair p).2
    (k4Arc2Color (fin4Of a) (fin4Of bc.1) (fin4Of bc.2)).1
  have hcol_eq (u v w : ℕ) :
      col (Nat.pair u (Nat.pair v w)) = (k4Arc2Color (fin4Of u) (fin4Of v) (fin4Of w)).1 := by
    simp [col, Nat.unpair_pair]
  refine ⟨col, fun p _ => (k4Arc2Color _ _ _).2, fun p _ q _ hpq => ?_⟩
  rw [Graph.toSimpleGraph_adj] at hpq
  have hdir (u v w x : ℕ) (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) (hw : w ∈ G.vertices)
      (hx : x ∈ G.vertices) (huv : G.toSimpleGraph.Adj u v) (hvw : G.toSimpleGraph.Adj v w)
      (hwx : G.toSimpleGraph.Adj w x) :
      col (Nat.pair u (Nat.pair v w)) ≠ col (Nat.pair v (Nat.pair w x)) := by
    rw [hcol_eq, hcol_eq]
    intro heq
    exact k4Arc2Color_valid _ _ _ _ (hfin4_ne hu hv huv) (hfin4_ne hv hw hvw)
      (hfin4_ne hw hx hwx) (Fin.ext heq)
  rcases hpq.2 with h1 | h2
  · obtain ⟨u, hu, v, hv, w, hw, x, hx, huv, hvw, hwx, he⟩ := mem_arcGraph2_edges.mp h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hdir u v w x hu hv hw hx huv hvw hwx
  · obtain ⟨u, hu, v, hv, w, hw, x, hx, huv, hvw, hwx, he⟩ := mem_arcGraph2_edges.mp h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (hdir u v w x hu hv hw hx huv hvw hwx).symm

/-- **Two-step arc-graph soundness**: if `arcGraph2 G` is `t`-colorable, then `G` is
`poljakRodlB (2 ^ t)`-colorable. -/
theorem mem_KColoring_of_arcGraph2 {G : Cslib.Complexity.Graph} {t : ℕ}
    (hG : arcGraph2 G ∈ KColoring t) : G ∈ KColoring (poljakRodlB (2 ^ t)) := by
  classical
  refine mem_KColoring_of_arcGraph ?_
  rw [mem_KColoring_iff] at hG ⊢
  obtain ⟨γ, hγ_lt, hγ_adj⟩ := hG
  have hcard : Fintype.card (Finset (Fin t)) = Fintype.card (Fin (2 ^ t)) := by
    rw [Fintype.card_finset, Fintype.card_fin, Fintype.card_fin]
  let e : Finset (Fin t) ≃ Fin (2 ^ t) := Fintype.equivOfCardEq hcard
  let out2 (u v : ℕ) : Finset (Fin t) :=
    Finset.univ.filter fun c =>
      ∃ w ∈ G.vertices, G.toSimpleGraph.Adj v w ∧ γ (Nat.pair u (Nat.pair v w)) = c.1
  let col (p : ℕ) : ℕ := (e (out2 (Nat.unpair p).1 (Nat.unpair p).2)).1
  have hcol_eq (u v : ℕ) : col (Nat.pair u v) = (e (out2 u v)).1 := by
    simp [col, Nat.unpair_pair]
  refine ⟨col, fun p _ => (e _).2, fun p _ q _ hpq => ?_⟩
  rw [Graph.toSimpleGraph_adj] at hpq
  have hdir (u v w : ℕ) (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) (hw : w ∈ G.vertices)
      (huv : G.toSimpleGraph.Adj u v) (hvw : G.toSimpleGraph.Adj v w) :
      col (Nat.pair u v) ≠ col (Nat.pair v w) := by
    rw [hcol_eq, hcol_eq]
    intro heq
    have hset : out2 u v = out2 v w := e.injective (Fin.ext heq)
    have hmem2 : Nat.pair u (Nat.pair v w) ∈ (arcGraph2 G).vertices :=
      mem_arcGraph2_vertices.mpr ⟨u, hu, v, hv, w, hw, huv, hvw, rfl⟩
    let c₀ : Fin t := ⟨γ (Nat.pair u (Nat.pair v w)), hγ_lt _ hmem2⟩
    have hc₀_in : c₀ ∈ out2 u v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hvw, rfl⟩
    have hc₀_vw : c₀ ∈ out2 v w := hset ▸ hc₀_in
    obtain ⟨x, hx, hwx, hγx⟩ := (Finset.mem_filter.mp hc₀_vw).2
    have hmem2' : Nat.pair v (Nat.pair w x) ∈ (arcGraph2 G).vertices :=
      mem_arcGraph2_vertices.mpr ⟨v, hv, w, hw, x, hx, hvw, hwx, rfl⟩
    have hne : Nat.pair u (Nat.pair v w) ≠ Nat.pair v (Nat.pair w x) := by
      intro h
      exact huv.ne (Nat.pair_eq_pair.mp h).1
    have hadj : (arcGraph2 G).toSimpleGraph.Adj
        (Nat.pair u (Nat.pair v w)) (Nat.pair v (Nat.pair w x)) := by
      rw [Graph.toSimpleGraph_adj]
      exact ⟨hne, Or.inl (mem_arcGraph2_edges.mpr
        ⟨u, hu, v, hv, w, hw, x, hx, huv, hvw, hwx, rfl⟩)⟩
    exact hγ_adj _ hmem2 _ hmem2' hadj hγx.symm
  rcases hpq.2 with h1 | h2
  · obtain ⟨u, hu, v, hv, w, hw, huv, hvw, he⟩ := mem_arcGraph_edges.mp h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hdir u v w hu hv hw huv hvw
  · obtain ⟨u, hu, v, hv, w, hw, huv, hvw, he⟩ := mem_arcGraph_edges.mp h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (hdir u v w hu hv hw huv hvw).symm

/-- Polynomial-time reduction from `GapColoring 4 (poljakRodlB (2 ^ t))` to `GapColoring 3 t` for
every `t ≥ 3`. -/
theorem polyTimeReducible_gapColoring_four_to_three {t : ℕ} (ht : 3 ≤ t) :
    PromiseProblem.PolyTimeReducible encGraph encGraph
      (GapColoring 4 (poljakRodlB (2 ^ t))) (GapColoring 3 t) := by
  have h2t : 4 ≤ 2 ^ t := by
    calc 4 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have h4le : 4 ≤ poljakRodlB (2 ^ t) :=
    h2t.trans (le_of_lt (lt_poljakRodlB_of_four_le h2t))
  refine ⟨arcGraph2, computableInPolyTime_arcGraph2,
    fun G hG => arcGraph2_mem_KColoring_three_of_four hG, fun G hG => ?_⟩
  rw [mem_no_GapColoring_of_le h4le] at hG
  rw [mem_no_GapColoring_of_le ht]
  exact fun h => hG (mem_KColoring_of_arcGraph2 h)

/-! ### Lemma 8: Reducing chromatic number from any constant `q` to `3` -/

/-- **Lemma 8** (Krokhin–Opršal–Wrochna–Živný / Poljak–Rödl): if there exists a constant `q` such
that `GapColoring q t` is NP-hard for every `t ≥ q`, then `GapColoring 3 t` is NP-hard for every
`t ≥ 3`. -/
theorem gapColoring_three_npHard_of_exists_q
    (hq : ∃ q : ℕ, ∀ t : ℕ, q ≤ t → PromiseProblem.NPHard encGraph (GapColoring q t)) :
    ∀ t : ℕ, 3 ≤ t → PromiseProblem.NPHard encGraph (GapColoring 3 t) := by
  obtain ⟨q, hq⟩ := hq
  -- Step 1: reduce `q` down to `4` via iterated `arcGraph`
  have hfour : ∀ s : ℕ, 4 ≤ s → PromiseProblem.NPHard encGraph (GapColoring 4 s) := by
    obtain ⟨k, hk⟩ := exists_iterate_poljakRodlB_ge q
    have hiter : ∀ (j : ℕ) (s : ℕ), 4 ≤ s →
        PromiseProblem.PolyTimeReducible encGraph encGraph
          (GapColoring (poljakRodlB^[j] 4) (poljakRodlB^[j] s)) (GapColoring 4 s) := by
      intro j
      induction j with
      | zero =>
        intro s _
        exact PromiseProblem.PolyTimeReducible.refl encGraph _
      | succ j ih =>
        intro s hs
        have hstep := polyTimeReducible_gapColoring_arcGraph (c := poljakRodlB^[j] 4)
          (t := poljakRodlB^[j] s) (poljakRodlB_mono.iterate j hs)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hstep.trans (ih s hs)
    intro s hs
    have hle_s : poljakRodlB^[k] 4 ≤ poljakRodlB^[k] s := poljakRodlB_mono.iterate k hs
    have hhard_q : PromiseProblem.NPHard encGraph (GapColoring q (poljakRodlB^[k] s)) :=
      hq (poljakRodlB^[k] s) (hk.trans hle_s)
    have hmono := GapColoring_mono hk le_rfl (hk.trans hle_s) hle_s
    exact (hhard_q.mono hmono.1 hmono.2).trans (hiter k s hs)
  -- Step 2: reduce `4` to `3` via `arcGraph2`
  intro t ht
  have h2t : 4 ≤ 2 ^ t := by
    calc 4 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have h4le : 4 ≤ poljakRodlB (2 ^ t) :=
    h2t.trans (le_of_lt (lt_poljakRodlB_of_four_le h2t))
  exact (hfour (poljakRodlB (2 ^ t)) h4le).trans (polyTimeReducible_gapColoring_four_to_three ht)

end Papers.lipics_icalp_2020_62
