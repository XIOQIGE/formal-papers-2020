module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agnishom Chattopadhyay, Filip Mazowiecki,
   Anca Muscholl, Cristian Riveros, "Pumping lemmas for weighted automata", arXiv:2001.06272,
   https://arxiv.org/abs/2001.06272. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2001_06272.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-!
# Finite Monoid Idempotents, Matrix Abstractions, and Trimming

This module formalizes Section 2.2 (`lemma:ramsey`) and the trimming / abstraction primitives
of `arXiv:2001.06272` (*Pumping lemmas for weighted automata*):

* `lemma_ramsey` (`lemma:ramsey`): every sufficiently long sequence in a finite monoid admits
  a factorisation containing a non-empty idempotent infix.
* `exists_idempotent_word_factor`: bounded-length idempotent factorisation for words mapped into
  a finite monoid.
* Matrix abstractions via `RingHom.mapMatrix` and path-reachability characterisations.
* `WeightedAutomaton.trim`: trimming preserves output (`eval`) and exact accepting-run counts.
-/

public section

namespace Papers.arxiv_2001_06272

/-! ### Multicolor Triangle Ramsey and Finite Monoid Idempotents (`lemma:ramsey`) -/

/-- Recursive multicolor Ramsey bound `R_c(3, …, 3)` for monochromatic triangles in `c` colors. -/
def ramseyBound : ℕ → ℕ
  | 0 => 2
  | c + 1 => (c + 1) * (ramseyBound c - 1) + 2

theorem two_le_ramseyBound (c : ℕ) : 2 ≤ ramseyBound c := by
  cases c <;> simp [ramseyBound]

theorem ramseyBound_pos (c : ℕ) : 0 < ramseyBound c :=
  lt_of_lt_of_le (by decide : 0 < 2) (two_le_ramseyBound c)

/-- Multicolor Ramsey theorem for triangles on a finite linearly ordered set `Fin N`. -/
theorem exists_monochromatic_triangle.{u} {C : Type u} [Fintype C] {N : ℕ}
    (hN : ramseyBound (Fintype.card C) ≤ N) (χ : ∀ i j : Fin N, i < j → C) :
    ∃ (i j k : Fin N) (hij : i < j) (hjk : j < k),
      χ i j hij = χ j k hjk ∧ χ j k hjk = χ i k (hij.trans hjk) := by
  classical
  suffices h : ∀ (c : ℕ) {C : Type u} [Fintype C], Fintype.card C = c →
      ∀ {N : ℕ}, ramseyBound c ≤ N →
      ∀ (χ : ∀ i j : Fin N, i < j → C),
        ∃ (i j k : Fin N) (hij : i < j) (hjk : j < k),
          χ i j hij = χ j k hjk ∧ χ j k hjk = χ i k (hij.trans hjk) from
    h (Fintype.card C) rfl hN χ
  intro c
  induction c with
  | zero =>
    intro C _ hc N hN χ
    have h2 : 2 ≤ N := le_trans (two_le_ramseyBound 0) hN
    have h01 : (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ := by simp
    have hne : Nonempty C := ⟨χ ⟨0, by omega⟩ ⟨1, by omega⟩ h01⟩
    have hpos : 0 < Fintype.card C := Fintype.card_pos
    omega
  | succ c ih =>
    intro C _ hc N hN χ
    have hN2 : 2 ≤ N := le_trans (two_le_ramseyBound (c + 1)) hN
    have hCpos : 0 < Fintype.card C := by omega
    obtain ⟨c₀⟩ := Fintype.card_pos_iff.mp hCpos
    let zeroFin : Fin N := ⟨0, by omega⟩
    let rest : Finset (Fin N) := Finset.univ.erase zeroFin
    have hrest_card : rest.card = N - 1 := by
      simp [rest, Finset.card_erase_of_mem]
    let f : Fin N → C := fun x ↦ if hx : zeroFin < x then χ zeroFin x hx else c₀
    have hmul_lt : (Finset.univ : Finset C).card * (ramseyBound c - 1) < rest.card := by
      rw [Finset.card_univ, hc, hrest_card]
      simp only [ramseyBound] at hN
      omega
    have hcol_ex : ∃ col : C, ramseyBound c - 1 < (rest.filter (fun x ↦ f x = col)).card := by
      by_contra h
      push Not at h
      have hsum : rest.card = ∑ col : C, (rest.filter (fun x ↦ f x = col)).card := by
        simpa using Finset.card_eq_sum_card_fiberwise (f := f) (s := rest) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)
      have hle : rest.card ≤ (Finset.univ : Finset C).card * (ramseyBound c - 1) := by
        rw [hsum]
        calc
          ∑ col : C, (rest.filter (fun x ↦ f x = col)).card
              ≤ ∑ _col : C, (ramseyBound c - 1) := Finset.sum_le_sum fun col _ ↦ h col
          _ = (Finset.univ : Finset C).card * (ramseyBound c - 1) := by simp
      omega
    obtain ⟨col, hcol_card⟩ := hcol_ex
    let S : Finset (Fin N) := rest.filter (fun x ↦ f x = col)
    have hS_ge : ramseyBound c ≤ S.card := by
      have h2 := two_le_ramseyBound c
      change ramseyBound c - 1 < S.card at hcol_card
      omega
    have hS_pos : ∀ x ∈ S, zeroFin < x := by
      intro x hx
      have hx' : x ≠ zeroFin := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
      exact Nat.pos_of_ne_zero fun h ↦ hx' (Fin.ext h)
    have hS_col : ∀ (x : Fin N) (hx : x ∈ S), χ zeroFin x (hS_pos x hx) = col := by
      intro x hx
      have hfx := (Finset.mem_filter.mp hx).2
      simpa only [f, hS_pos x hx, ↓reduceDIte] using hfx
    by_cases hhit : ∃ (x : Fin N) (_ : x ∈ S) (y : Fin N) (_ : y ∈ S) (hxy : x < y),
        χ x y hxy = col
    · obtain ⟨x, hx, y, hy, hxy, hcolxy⟩ := hhit
      refine ⟨zeroFin, x, y, hS_pos x hx, hxy, ?_, ?_⟩
      · rw [hS_col x hx, hcolxy]
      · rw [hcolxy, hS_col y hy]
    · push Not at hhit
      let C' := {a : C // a ≠ col}
      have hC'_card : Fintype.card C' = c := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]
        omega
      let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
      let χ' : ∀ i j : Fin S.card, i < j → C' := fun i j hij ↦
        ⟨χ (e i).1 (e j).1 (e.strictMono hij),
          hhit (e i).1 (e i).2 (e j).1 (e j).2 (e.strictMono hij)⟩
      obtain ⟨i, j, k, hij, hjk, h1, h2⟩ := ih hC'_card hS_ge χ'
      refine ⟨(e i).1, (e j).1, (e k).1, e.strictMono hij, e.strictMono hjk, ?_, ?_⟩
      · exact congrArg Subtype.val h1
      · exact congrArg Subtype.val h2

private theorem list_slice_append {M : Type*} (l : List M) {a b d : ℕ}
    (hab : a ≤ b) (hbd : b ≤ d) :
    (l.drop a).take (b - a) ++ (l.drop b).take (d - b) = (l.drop a).take (d - a) := by
  have hsum : (b - a) + (d - b) = d - a := by omega
  rw [← hsum, List.take_add, List.drop_drop]
  have hadd : a + (b - a) = b := by omega
  rw [hadd]

private theorem list_factor_eq {M : Type*} (l : List M) {i j : ℕ} (hij : i ≤ j) :
    l.take i ++ (l.drop i).take (j - i) ++ l.drop j = l := by
  have h1 : l.take i ++ (l.drop i).take (j - i) = l.take j := by
    have hsum : i + (j - i) = j := by omega
    calc
      l.take i ++ (l.drop i).take (j - i) = l.take (i + (j - i)) := (List.take_add).symm
      _ = l.take j := by rw [hsum]
  rw [h1, List.take_append_drop]

/-- **Lemma 2.1 (`lemma:ramsey`)**: For every finite monoid `M`, there exists `N > 0` such that
every sequence `m₁, …, mₙ` of length `n ≥ N` has a non-empty infix `m_{i+1} ⋯ m_j` (`i < j ≤ n`)
whose product is an idempotent in `M`. -/
theorem lemma_ramsey {M : Type*} [Monoid M] [Finite M] :
    ∃ N : ℕ, 0 < N ∧ ∀ (l : List M), N ≤ l.length →
      ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧
        IsIdempotentElem ((l.drop i).take (j - i)).prod := by
  have : Fintype M := Fintype.ofFinite M
  refine ⟨ramseyBound (Fintype.card M), ramseyBound_pos _, fun l hl ↦ ?_⟩
  have hN : ramseyBound (Fintype.card M) ≤ l.length + 1 := by omega
  let χ : ∀ a b : Fin (l.length + 1), a < b → M :=
    fun a b _ ↦ ((l.drop a.1).take (b.1 - a.1)).prod
  obtain ⟨a, b, d, hab, hbd, h1, h2⟩ := exists_monochromatic_triangle hN χ
  refine ⟨a.1, b.1, hab, by omega, ?_⟩
  change χ a b hab * χ a b hab = χ a b hab
  have hmul : χ a b hab * χ b d hbd = χ a d (hab.trans hbd) := by
    simp only [χ, ← List.prod_append, list_slice_append l (le_of_lt hab) (le_of_lt hbd)]
  calc
    χ a b hab * χ a b hab = χ a b hab * χ b d hbd := by rw [h1]
    _ = χ a d (hab.trans hbd) := hmul
    _ = χ b d hbd := h2.symm
    _ = χ a b hab := h1.symm

/-- Bounded-length idempotent factorisation corollary of `lemma_ramsey`: any word `v` of length
at least `N` admits a factorisation `v = x ++ y ++ z` with `y ≠ []`, `y.length ≤ N`, and
`(y.map φ).prod` idempotent in the finite monoid `M`. -/
theorem exists_idempotent_word_factor {α M : Type*} [Monoid M] [Finite M] (φ : α → M) :
    ∃ N : ℕ, 0 < N ∧ ∀ (v : List α), N ≤ v.length →
      ∃ x y z : List α, x ++ y ++ z = v ∧ y ≠ [] ∧ y.length ≤ N ∧
        IsIdempotentElem (y.map φ).prod := by
  obtain ⟨N, hNpos, hRamsey⟩ := lemma_ramsey (M := M)
  refine ⟨N, hNpos, fun v hv ↦ ?_⟩
  let l := (v.take N).map φ
  have hl : N ≤ l.length := by simp [l, hv]
  obtain ⟨i, j, hij, hjl, hidem⟩ := hRamsey l hl
  have hjN : j ≤ N := by
    have : l.length = N := by simp [l, hv]
    omega
  refine ⟨v.take i, (v.drop i).take (j - i), v.drop j, list_factor_eq v (le_of_lt hij), ?_, ?_, ?_⟩
  · intro hy
    have hlen : ((v.drop i).take (j - i)).length = j - i := by
      rw [List.length_take, List.length_drop]
      omega
    rw [hy, List.length_nil] at hlen
    omega
  · rw [List.length_take]
    exact le_trans (Nat.min_le_left _ _) (by omega)
  · have hslice : ((v.drop i).take (j - i)).map φ = (l.drop i).take (j - i) := by
      simp only [l, ← List.map_drop, ← List.map_take]
      congr 1
      have h1 : (v.take N).drop i = (v.drop i).take (N - i) := List.drop_take
      rw [h1, List.take_take, Nat.min_eq_left (by omega)]
    rwa [hslice]

/-! ### Matrix Abstractions and Idempotents -/

theorem IsIdempotentElem.pow_eq {M : Type*} [Monoid M] {e : M} (he : IsIdempotentElem e)
    {k : ℕ} (hk : 1 ≤ k) : e ^ k = e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ, ih (by omega), he]

/-- Predicate expressing that `D ∈ ℕ_{+,×}^{Q × Q}` is idempotent in `𝔹_∞^{Q × Q}`. -/
def IsIdempotentNatInf {Q : Type*} [Fintype Q] [DecidableEq Q] (D : Matrix Q Q ENat) : Prop :=
  IsIdempotentElem (natInfToBoolInf.mapMatrix D)

theorem isIdempotentNatInf_iff {Q : Type*} [Fintype Q] [DecidableEq Q] (D : Matrix Q Q ENat) :
    IsIdempotentNatInf D ↔ IsIdempotentElem (natInfToBoolInf.mapMatrix D) := by rfl

/-- Predicate expressing that `D ∈ ℕ_{min,+}^{Q × Q}` is idempotent in `𝔹^{Q × Q}`. -/
def IsIdempotentMinPlus {Q : Type*} [Fintype Q] [DecidableEq Q]
    (D : Matrix Q Q (MinTropical ENat)) : Prop :=
  IsIdempotentElem (minPlusToBool.mapMatrix D)

theorem isIdempotentMinPlus_iff {Q : Type*} [Fintype Q] [DecidableEq Q]
    (D : Matrix Q Q (MinTropical ENat)) :
    IsIdempotentMinPlus D ↔ IsIdempotentElem (minPlusToBool.mapMatrix D) := by rfl

/-- Predicate expressing that `D ∈ ℕ_{max,+}^{Q × Q}` is idempotent in `𝔹^{Q × Q}`. -/
def IsIdempotentMaxPlus {Q : Type*} [Fintype Q] [DecidableEq Q]
    (D : Matrix Q Q MaxPlusNat) : Prop :=
  IsIdempotentElem (maxPlusToBool.mapMatrix D)

theorem isIdempotentMaxPlus_iff {Q : Type*} [Fintype Q] [DecidableEq Q]
    (D : Matrix Q Q MaxPlusNat) :
    IsIdempotentMaxPlus D ↔ IsIdempotentElem (maxPlusToBool.mapMatrix D) := by rfl

theorem mapMatrix_wordMatrix {Q α S T : Type*} [Fintype Q] [DecidableEq Q]
    [Semiring S] [Semiring T] (h : S →+* T) (A : WeightedAutomaton Q α S) (w : List α) :
    h.mapMatrix (A.wordMatrix w) = (w.map fun a ↦ h.mapMatrix (A.trans a)).prod := by
  rw [WeightedAutomaton.wordMatrix_eq_list_prod, map_list_prod, List.map_map]
  rfl

theorem wordMatrix_ne_zero_iff_hasPath {Q α S : Type*} [Fintype Q] [DecidableEq Q]
    [CommSemiring S]
    (A : WeightedAutomaton Q α S) (w : List α) (p q : Q)
    (h10 : (1 : S) ≠ 0)
    (hmul0 : ∀ a b : S, a * b = 0 → a = 0 ∨ b = 0)
    (hsum0 : ∀ {s : Finset (Fin (w.length + 1) → Q)} {f : (Fin (w.length + 1) → Q) → S},
      ∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0) :
    A.wordMatrix w p q ≠ 0 ↔ A.HasPath w p q := by
  have : NoZeroDivisors S := ⟨fun {a b} h ↦ hmul0 a b h⟩
  have : Nontrivial S := ⟨⟨1, 0, h10⟩⟩
  rw [WeightedAutomaton.wordMatrix_apply_eq_sum_paths, ne_eq, hsum0]
  push Not
  rw [WeightedAutomaton.hasPath_iff]
  constructor
  · rintro ⟨r, _, hr⟩
    split_ifs at hr with h
    · refine ⟨r, h.1, h.2, ?_⟩
      rw [WeightedAutomaton.isPath_iff]
      intro i hi
      apply hr
      rw [WeightedAutomaton.pathWeight_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    · exact absurd rfl hr
  · rintro ⟨r, h0, hlast, hpath⟩
    refine ⟨r, Finset.mem_univ _, ?_⟩
    simp only [h0, hlast, and_self, ↓reduceIte]
    rw [WeightedAutomaton.pathWeight_eq_prod, Finset.prod_ne_zero_iff]
    intro i _
    exact (WeightedAutomaton.isPath_iff A w r).mp hpath i

theorem minPlusToBool_wordMatrix_eq_one_iff {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α (MinTropical ENat)) (w : List α) (p q : Q) :
    (minPlusToBool.mapMatrix (A.wordMatrix w)) p q = 1 ↔ A.HasPath w p q := by
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, minPlusToBool_eq_one_iff]
  refine wordMatrix_ne_zero_iff_hasPath A w p q
    (fun h ↦ by have := congrArg minPlusToBool h; simp at this)
    (fun a b h ↦ MinTropical.mul_eq_zero_iff.mp h) ?_
  intro s f
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← minPlusToBool_eq_zero_iff, map_add, BoolSR.add_eq_zero_iff,
      minPlusToBool_eq_zero_iff, minPlusToBool_eq_zero_iff, ih]
    simp

theorem maxPlusToBool_wordMatrix_eq_one_iff {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α MaxPlusNat) (w : List α) (p q : Q) :
    (maxPlusToBool.mapMatrix (A.wordMatrix w)) p q = 1 ↔ A.HasPath w p q := by
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, maxPlusToBool_eq_one_iff]
  exact wordMatrix_ne_zero_iff_hasPath A w p q
    (fun h ↦ by have := congrArg maxPlusToBool h; simp at this)
    (fun a b h ↦ eq_zero_or_eq_zero_of_mul_eq_zero h)
    (fun {s f} ↦ MaxPlusNat.sum_eq_zero_iff)

/-! ### Trimming Weighted Automata (Section 2.1) -/

namespace WeightedAutomaton

variable {Q α S : Type*}

/-- Subtype of states of `A` that are both accessible and co-accessible. -/
abbrev TrimState [Zero S] (A : WeightedAutomaton Q α S) : Type _ :=
  {q : Q // A.IsAccessible q ∧ A.IsCoaccessible q}

/-- The trimmed weighted automaton obtained by restricting `A` to accessible and co-accessible
states. -/
def trim [Zero S] (A : WeightedAutomaton Q α S) : WeightedAutomaton A.TrimState α S where
  trans a p q := A.trans a p.1 q.1
  init q := A.init q.1
  final q := A.final q.1

@[simp]
theorem trim_trans [Zero S] (A : WeightedAutomaton Q α S) (a : α) (p q : A.TrimState) :
    A.trim.trans a p q = A.trans a p.1 q.1 := by rfl

@[simp]
theorem trim_init [Zero S] (A : WeightedAutomaton Q α S) (q : A.TrimState) :
    A.trim.init q = A.init q.1 := by rfl

@[simp]
theorem trim_final [Zero S] (A : WeightedAutomaton Q α S) (q : A.TrimState) :
    A.trim.final q = A.final q.1 := by rfl

private theorem hasPath_prefix_suffix [Zero S] (A : WeightedAutomaton Q α S) {w : List α}
    {r : Fin (w.length + 1) → Q} (hr : A.IsPath w r) (k : Fin (w.length + 1)) :
    A.HasPath (w.take k.1) (r 0) (r k) ∧
      A.HasPath (w.drop k.1) (r k) (r (Fin.last w.length)) := by
  have hk_le : k.1 ≤ w.length := Nat.lt_succ_iff.mp k.2
  have hr' := (isPath_iff A w r).mp hr
  constructor
  · rw [hasPath_iff]
    have hlen : (w.take k.1).length = k.1 := List.length_take_of_le hk_le
    refine ⟨fun i ↦ r ⟨i.1, by omega⟩, rfl, ?_, ?_⟩
    · dsimp only; congr 1; ext; simp [hlen]
    · rw [isPath_iff]
      intro i
      have hi : i.1 < w.length := by omega
      have hget : (w.take k.1).get i = w.get ⟨i.1, hi⟩ := by
        simp [List.getElem_take]
      rw [hget]
      exact hr' ⟨i.1, hi⟩
  · rw [hasPath_iff]
    have hlen : (w.drop k.1).length = w.length - k.1 := List.length_drop
    refine ⟨fun i ↦ r ⟨k.1 + i.1, by omega⟩, ?_, ?_, ?_⟩
    · dsimp only; congr 1
    · dsimp only; congr 1; ext; simp [hlen]; omega
    · rw [isPath_iff]
      intro i
      have hi : k.1 + i.1 < w.length := by omega
      have hget : (w.drop k.1).get i = w.get ⟨k.1 + i.1, hi⟩ := by
        simp [List.getElem_drop]
      rw [hget]
      have h1 : (⟨k.1 + i.1, hi⟩ : Fin w.length).castSucc = ⟨k.1 + i.castSucc.1, by omega⟩ := by
        ext; simp
      have h2 : (⟨k.1 + i.1, hi⟩ : Fin w.length).succ = ⟨k.1 + i.succ.1, by omega⟩ := by
        ext; simp; omega
      have hri := hr' ⟨k.1 + i.1, hi⟩
      rw [h1, h2] at hri
      exact hri

theorem isAccessible_and_isCoaccessible_of_acceptingRun [Zero S] (A : WeightedAutomaton Q α S)
    {w : List α} {r : Fin (w.length + 1) → Q} (hr : A.IsAcceptingRun w r)
    (k : Fin (w.length + 1)) : A.IsAccessible (r k) ∧ A.IsCoaccessible (r k) := by
  obtain ⟨hinit, hpath, hfin⟩ := (isAcceptingRun_iff A w r).mp hr
  obtain ⟨hpre, hsuf⟩ := hasPath_prefix_suffix A hpath k
  rw [isAccessible_iff, isCoaccessible_iff]
  exact ⟨⟨w.take k.1, r 0, hinit, hpre⟩, ⟨w.drop k.1, r (Fin.last w.length), hsuf, hfin⟩⟩

/-- Every state of `A.trim` is accessible and co-accessible in `A.trim`. -/
theorem trim_isTrim [Zero S] (A : WeightedAutomaton Q α S) : A.trim.IsTrim := by
  rw [isTrim_iff]
  rintro ⟨q, hacc, hco⟩
  obtain ⟨w₁, p, hp, hpath₁_ex⟩ := (isAccessible_iff A q).mp hacc
  obtain ⟨r₁, hr₁0, hr₁l, hpath₁⟩ := (hasPath_iff A w₁ p q).mp hpath₁_ex
  obtain ⟨w₂, f, hpath₂_ex, hf⟩ := (isCoaccessible_iff A q).mp hco
  obtain ⟨r₂, hr₂0, hr₂l, hpath₂⟩ := (hasPath_iff A w₂ q f).mp hpath₂_ex
  constructor
  · rw [isAccessible_iff]
    have hmem : ∀ k : Fin (w₁.length + 1), A.IsAccessible (r₁ k) ∧ A.IsCoaccessible (r₁ k) := by
      intro k
      obtain ⟨hpre, hsuf⟩ := hasPath_prefix_suffix A hpath₁ k
      rw [isAccessible_iff, isCoaccessible_iff]
      refine ⟨⟨w₁.take k.1, p, hp, hr₁0 ▸ hpre⟩, ?_⟩
      refine ⟨w₁.drop k.1 ++ w₂, f, ?_, hf⟩
      rw [hasPath_append]
      exact ⟨q, hr₁l ▸ hsuf, (hasPath_iff A w₂ q f).mpr ⟨r₂, hr₂0, hr₂l, hpath₂⟩⟩
    refine ⟨w₁, ⟨p, hr₁0 ▸ hmem 0⟩, hp, ?_⟩
    rw [hasPath_iff]
    refine ⟨fun k ↦ ⟨r₁ k, hmem k⟩, Subtype.ext hr₁0, Subtype.ext hr₁l, ?_⟩
    rw [isPath_iff]
    intro i
    exact (isPath_iff A w₁ r₁).mp hpath₁ i
  · rw [isCoaccessible_iff]
    have hmem : ∀ k : Fin (w₂.length + 1), A.IsAccessible (r₂ k) ∧ A.IsCoaccessible (r₂ k) := by
      intro k
      obtain ⟨hpre, hsuf⟩ := hasPath_prefix_suffix A hpath₂ k
      rw [isAccessible_iff, isCoaccessible_iff]
      refine ⟨?_, ⟨w₂.drop k.1, f, hr₂l ▸ hsuf, hf⟩⟩
      refine ⟨w₁ ++ w₂.take k.1, p, hp, ?_⟩
      rw [hasPath_append]
      exact ⟨q, (hasPath_iff A w₁ p q).mpr ⟨r₁, hr₁0, hr₁l, hpath₁⟩, hr₂0 ▸ hpre⟩
    refine ⟨w₂, ⟨f, hr₂l ▸ hmem (Fin.last w₂.length)⟩, ?_, hf⟩
    rw [hasPath_iff]
    refine ⟨fun k ↦ ⟨r₂ k, hmem k⟩, Subtype.ext hr₂0, Subtype.ext hr₂l, ?_⟩
    rw [isPath_iff]
    intro i
    exact (isPath_iff A w₂ r₂).mp hpath₂ i

/-- Trimming preserves the exact output `⟦𝒜⟧(w)` on every word. -/
theorem eval_trim [Fintype Q] [DecidableEq Q] [CommSemiring S]
    (A : WeightedAutomaton Q α S) [Fintype A.TrimState] [DecidableEq A.TrimState]
    (w : List α) :
    A.trim.eval w = A.eval w := by
  rw [eval_eq_sum_acceptingRuns, eval_eq_sum_acceptingRuns]
  refine Finset.sum_bij (fun r _ ↦ fun i ↦ (r i).1) ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_acceptingRuns, isAcceptingRun_iff, isPath_iff] at hr ⊢
    exact hr
  · intro r₁ _ r₂ _ h
    funext i
    exact Subtype.ext (congrFun h i)
  · intro r hr
    rw [mem_acceptingRuns] at hr
    refine ⟨fun i ↦ ⟨r i, isAccessible_and_isCoaccessible_of_acceptingRun A hr i⟩, ?_, rfl⟩
    rw [mem_acceptingRuns, isAcceptingRun_iff, isPath_iff]
    exact (isAcceptingRun_iff A w r).mp hr |>.imp_right fun ⟨h1, h2⟩ ↦
      ⟨(isPath_iff A w r).mp h1, h2⟩
  · intro r _
    rw [runWeight_eq_mul, runWeight_eq_mul, pathWeight_eq_prod, pathWeight_eq_prod]
    rfl

/-- Trimming preserves the exact number of accepting runs on every word. -/
theorem card_acceptingRuns_trim [Fintype Q] [Zero S]
    (A : WeightedAutomaton Q α S) [Fintype A.TrimState] (w : List α) :
    (A.trim.acceptingRuns w).card = (A.acceptingRuns w).card := by
  refine Finset.card_bij (fun r _ ↦ fun i ↦ (r i).1) ?_ ?_ ?_
  · intro r hr
    rw [mem_acceptingRuns, isAcceptingRun_iff, isPath_iff] at hr ⊢
    exact hr
  · intro r₁ _ r₂ _ h
    funext i
    exact Subtype.ext (congrFun h i)
  · intro r hr
    rw [mem_acceptingRuns] at hr
    refine ⟨fun i ↦ ⟨r i, isAccessible_and_isCoaccessible_of_acceptingRun A hr i⟩, ?_, rfl⟩
    rw [mem_acceptingRuns, isAcceptingRun_iff, isPath_iff]
    exact (isAcceptingRun_iff A w r).mp hr |>.imp_right fun ⟨h1, h2⟩ ↦
      ⟨(isPath_iff A w r).mp h1, h2⟩

/-- Reindexing preserves trimness. -/
theorem isTrim_reindex {Q' : Type*} [Zero S] {A : WeightedAutomaton Q α S}
    (hTrim : A.IsTrim) (e : Q ≃ Q') : (A.reindex e).IsTrim := by
  rw [isTrim_iff] at hTrim ⊢
  intro q'
  obtain ⟨hacc, hco⟩ := hTrim (e.symm q')
  obtain ⟨w₁, p, hp, hpath₁_ex⟩ := (isAccessible_iff A (e.symm q')).mp hacc
  obtain ⟨r₁, hr₁0, hr₁l, hpath₁⟩ := (hasPath_iff A w₁ p (e.symm q')).mp hpath₁_ex
  obtain ⟨w₂, f, hpath₂_ex, hf⟩ := (isCoaccessible_iff A (e.symm q')).mp hco
  obtain ⟨r₂, hr₂0, hr₂l, hpath₂⟩ := (hasPath_iff A w₂ (e.symm q') f).mp hpath₂_ex
  constructor
  · rw [isAccessible_iff]
    refine ⟨w₁, e p, by simpa using hp, ?_⟩
    rw [hasPath_iff]
    refine ⟨e ∘ r₁, by simp [hr₁0], by simp [hr₁l], ?_⟩
    rw [isPath_iff]
    intro i
    simpa using (isPath_iff A w₁ r₁).mp hpath₁ i
  · rw [isCoaccessible_iff]
    refine ⟨w₂, e f, ?_, by simpa using hf⟩
    rw [hasPath_iff]
    refine ⟨e ∘ r₂, by simp [hr₂0], by simp [hr₂l], ?_⟩
    rw [isPath_iff]
    intro i
    simpa using (isPath_iff A w₂ r₂).mp hpath₂ i

/-- Every weighted automaton on `Fin n` admits a trim equivalent on some `Fin n'` with identical
outputs and identical accepting-run counts on every word. -/
theorem exists_trim_equiv [CommSemiring S] {n : ℕ} (A : WeightedAutomaton (Fin n) α S) :
    ∃ (n' : ℕ) (B : WeightedAutomaton (Fin n') α S),
      B.IsTrim ∧ (∀ w, B.eval w = A.eval w) ∧
        ∀ w, (B.acceptingRuns w).card = (A.acceptingRuns w).card := by
  classical
  let e := Fintype.equivFin A.TrimState
  refine ⟨Fintype.card A.TrimState, A.trim.reindex e, isTrim_reindex A.trim_isTrim e,
    fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [eval_reindex, eval_trim]
  · rw [card_acceptingRuns_reindex, card_acceptingRuns_trim]

end WeightedAutomaton

end Papers.arxiv_2001_06272
