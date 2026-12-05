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


public import Papers.arxiv_2001_06272.Semirings
public import Papers.arxiv_2001_06272.Defs
public import Papers.arxiv_2001_06272.Monoids
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Max

/-!
# Shared Alphabets, Combinators, and Linear Growth Bounds for Examples

Shared infrastructure for all concrete examples and hierarchy separations over `ℕ_{+,×}`,
`ℕ_{min,+}`, and `ℕ_{max,+}` in arXiv:2001.06272.

## Main definitions

* `TwoLetter`, `ThreeLetter`, `TwoLetter.toThree`: alphabets `{a, b}` and `{a, b, #}`.
* `splitHash`, `joinHash`, `hashIter`: `#`-separated segment splitting and automaton iteration.
* `bBlocksAux`, `bBlocks`: maximal contiguous `b`-block lengths in a word over `{a, b}`.
* `expTwo`: the exponential function `w ↦ 2^|w|` (Section 2.1, L398).

## Main results

* `isPolynomiallyAmbiguous_of_monotone`: monotonicity criterion for polynomial ambiguity.
* `eval_hashIter`: exact evaluation of `hashIter A` across `#`-separated segments.
* `pumpWord_eq_assemble_factors`, `assemble_paired_hash`, `paired_partition`: refinement helpers.
* `exists_linear_bound_minPlus`, `exists_linear_bound_maxPlus`: linear upper bounds over
  `ℕ_{min,+}` and `ℕ_{max,+}`.
* `expTwo_isRecognisableNatInf`, `expTwo_not_isRecognisableMinPlus`,
  `expTwo_not_isRecognisableMaxPlus`.
-/

public section

namespace Papers.arxiv_2001_06272

section AlphabetsAndUtilities

/-- Two-letter alphabet `{a, b}` used in Examples 2.2–2.5 and Section 6. -/
inductive TwoLetter : Type
  | a
  | b
  deriving DecidableEq

instance : Fintype TwoLetter where
  elems := {.a, .b}
  complete x := by cases x <;> simp

/-- Three-letter alphabet `{a, b, #}` used in Examples 2.6, 5.2, 5.3, and 6.5–6.6. -/
inductive ThreeLetter : Type
  | a
  | b
  | hash
  deriving DecidableEq

instance : Fintype ThreeLetter where
  elems := {.a, .b, .hash}
  complete x := by cases x <;> simp

/-- Embed `{a, b}` into `{a, b, #}`. -/
def TwoLetter.toThree : TwoLetter → ThreeLetter
  | .a => .a
  | .b => .b

@[simp]
theorem TwoLetter.toThree_a : TwoLetter.toThree .a = .a := by rfl

@[simp]
theorem TwoLetter.toThree_b : TwoLetter.toThree .b = .b := by rfl

theorem count_wordPow {α : Type*} [DecidableEq α] (c : α) (w : List α) (k : ℕ) :
    (wordPow w k).count c = k * w.count c := by
  induction k with
  | zero => simp [wordPow_zero]
  | succ k ih =>
    rw [wordPow_succ, List.count_append, ih, Nat.succ_mul]
    omega

theorem wordPow_replicate {α : Type*} (c : α) (m k : ℕ) :
    wordPow (List.replicate m c) k = List.replicate (k * m) c := by
  induction k with
  | zero => simp [wordPow_zero]
  | succ k ih =>
    rw [wordPow_succ, ih, ← List.replicate_add, Nat.succ_mul, add_comm]

/-- Any non-empty factorisation `x ++ y ++ z = c^N` splits `N` into `a + b + d` with `b ≥ 1`
and `x = c^a`, `y = c^b`, `z = c^d`. -/
theorem refine_replicate {α : Type*} {c : α} {N : ℕ} {x y z : List α}
    (hxyz : x ++ y ++ z = List.replicate N c) (hy : y ≠ []) :
    ∃ a b d : ℕ, 1 ≤ b ∧ a + b + d = N ∧
      x = List.replicate a c ∧ y = List.replicate b c ∧ z = List.replicate d c := by
  have hall : ∀ l : List α, (∀ t ∈ l, t = c) → l = List.replicate l.length c :=
    fun l hl ↦ List.eq_replicate_iff.mpr ⟨rfl, hl⟩
  have hx : x = List.replicate x.length c := hall x fun t ht ↦ by
    have hmem : t ∈ List.replicate N c := hxyz ▸ List.mem_append_left z (List.mem_append_left y ht)
    exact (List.mem_replicate.mp hmem).2
  have hy_eq : y = List.replicate y.length c := hall y fun t ht ↦ by
    have hmem : t ∈ List.replicate N c := hxyz ▸ List.mem_append_left z (List.mem_append_right x ht)
    exact (List.mem_replicate.mp hmem).2
  have hz : z = List.replicate z.length c := hall z fun t ht ↦ by
    have hmem : t ∈ List.replicate N c := hxyz ▸ List.mem_append_right (x ++ y) ht
    exact (List.mem_replicate.mp hmem).2
  have hlen : x.length + y.length + z.length = N := by
    have := congrArg List.length hxyz
    simp only [List.length_append, List.length_replicate] at this
    omega
  exact ⟨x.length, y.length, z.length, List.length_pos_of_ne_nil hy, hlen, hx, hy_eq, hz⟩

/-- Any weighted automaton on `Fin q` whose nonzero transitions are monotone (`p ≤ r`) is
polynomially ambiguous, with at most `(w.length + 2) ^ q` accepting runs on `w`. -/
theorem isPolynomiallyAmbiguous_of_monotone {α S : Type*} [Zero S] {q : ℕ}
    (A : WeightedAutomaton (Fin q) α S)
    (hmono : ∀ a (p r : Fin q), A.trans a p r ≠ 0 → p ≤ r) :
    A.IsPolynomiallyAmbiguous := by
  classical
  rw [WeightedAutomaton.isPolynomiallyAmbiguous_iff]
  refine ⟨(Polynomial.X + Polynomial.C 2) ^ q, fun w ↦ ?_⟩
  have heval : ((Polynomial.X + Polynomial.C 2) ^ q).eval w.length = (w.length + 2) ^ q := by
    simp
  rw [heval]
  let enc : (Fin (w.length + 1) → Fin q) → (Fin q → Fin (w.length + 2)) :=
    fun π s ↦ ⟨(Finset.univ.filter fun t : Fin (w.length + 1) ↦ π t < s).card, by
      have hle : (Finset.univ.filter fun t : Fin (w.length + 1) ↦ π t < s).card ≤
          (Finset.univ : Finset (Fin (w.length + 1))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega⟩
  have hrun_mono : ∀ π ∈ A.acceptingRuns w, Monotone π := by
    intro π hπ
    have hpath := ((WeightedAutomaton.isAcceptingRun_iff A w π).mp
      ((WeightedAutomaton.mem_acceptingRuns A w π).mp hπ)).2.1
    have hstep := (WeightedAutomaton.isPath_iff A w π).mp hpath
    have hsucc : ∀ i : Fin w.length, π i.castSucc ≤ π i.succ := fun i ↦
      hmono (w.get i) (π i.castSucc) (π i.succ) (hstep i)
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    have hfin : ∀ (k : ℕ) (hk : i.1 + k < w.length + 1), π i ≤ π ⟨i.1 + k, hk⟩ := by
      intro k
      induction k with
      | zero => intro hk; exact le_rfl
      | succ k ih =>
        intro hk
        have hk1 : i.1 + k < w.length := by omega
        exact le_trans (ih (by omega)) (hsucc ⟨i.1 + k, hk1⟩)
    have hj_eq : j = ⟨i.1 + d, by omega⟩ := Fin.ext hd
    rw [hj_eq]
    exact hfin d (by omega)
  have hlt_iff : ∀ (π : Fin (w.length + 1) → Fin q), Monotone π → ∀ (t : Fin (w.length + 1))
      (s : Fin q), π t < s ↔ t.1 < (enc π s).1 := by
    intro π hpm t s
    let F := Finset.univ.filter fun u : Fin (w.length + 1) ↦ π u < s
    have hdown : ∀ u : Fin (w.length + 1), u ∈ F → ∀ v : Fin (w.length + 1), v ≤ u → v ∈ F := by
      intro u hu v hvu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        lt_of_le_of_lt (hpm hvu) (Finset.mem_filter.mp hu).2⟩
    constructor
    · intro hts
      have hsub : (Finset.univ.filter fun v : Fin (w.length + 1) ↦ v ≤ t) ⊆ F := by
        intro v hv
        exact hdown t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hts⟩) v
          (Finset.mem_filter.mp hv).2
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter fun v : Fin (w.length + 1) ↦ v ≤ t).card = t.1 + 1 := by
        have hbij : (Finset.univ.filter fun v : Fin (w.length + 1) ↦ v ≤ t).card =
            (Finset.univ : Finset (Fin (t.1 + 1))).card := by
          refine Finset.card_bij (fun v hv ↦ ⟨v.1, by
            have : v.1 ≤ t.1 := (Finset.mem_filter.mp hv).2; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun v₁ _ v₂ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun u _ ↦ ⟨⟨u.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change u.1 ≤ t.1; omega⟩, Fin.ext rfl⟩)
        simpa using hbij
      change t.1 < F.card
      omega
    · intro hlt
      by_contra hge
      have hsub : F ⊆ Finset.univ.filter fun v : Fin (w.length + 1) ↦ v.1 < t.1 := by
        intro v hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        by_contra hvge
        have htv : t ≤ v := by change t.1 ≤ v.1; omega
        exact hge (lt_of_le_of_lt (hpm htv) (Finset.mem_filter.mp hv).2)
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter fun v : Fin (w.length + 1) ↦ v.1 < t.1).card = t.1 := by
        have hbij : (Finset.univ.filter fun v : Fin (w.length + 1) ↦ v.1 < t.1).card =
            (Finset.univ : Finset (Fin t.1)).card := by
          refine Finset.card_bij (fun v hv ↦ ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun v₁ _ v₂ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun u _ ↦ ⟨⟨u.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩,
              Fin.ext rfl⟩)
        simpa using hbij
      change t.1 < F.card at hlt
      omega
  have hinj : Set.InjOn enc (A.acceptingRuns w : Set _) := by
    intro π₁ h₁ π₂ h₂ heq
    have hm1 := hrun_mono π₁ (Finset.mem_coe.mp h₁)
    have hm2 := hrun_mono π₂ (Finset.mem_coe.mp h₂)
    funext t
    have hlt_eq : ∀ s : Fin q, π₁ t < s ↔ π₂ t < s := fun s ↦ by
      rw [hlt_iff π₁ hm1 t s, hlt_iff π₂ hm2 t s, heq]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl (π₂ t) ((hlt_eq (π₂ t)).mp hlt)
    · exact lt_irrefl (π₁ t) ((hlt_eq (π₁ t)).mpr hgt)
  have hle := Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa using hle

/-- Split a word over `{a, b, #}` into `#`-separated segments over `{a, b}`. -/
def splitHash : List ThreeLetter → List (List TwoLetter)
  | [] => [[]]
  | .a :: w =>
    match splitHash w with
    | [] => [[.a]]
    | seg :: rest => (.a :: seg) :: rest
  | .b :: w =>
    match splitHash w with
    | [] => [[.b]]
    | seg :: rest => (.b :: seg) :: rest
  | .hash :: w => [] :: splitHash w

theorem splitHash_lift (u : List TwoLetter) :
    splitHash (u.map TwoLetter.toThree) = [u] := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    cases c <;> simp [splitHash, ih]

theorem splitHash_append_hash (u : List TwoLetter) (w : List ThreeLetter) :
    splitHash (u.map TwoLetter.toThree ++ .hash :: w) = u :: splitHash w := by
  induction u with
  | nil => simp [splitHash]
  | cons c u ih =>
    cases c <;> simp [splitHash, ih]

/-- Generic `#`-reset automaton combinator: given `A` over `{a, b}` and any `CommSemiring S`,
`hashIter A` resets via `trans .hash p q = A.final p * A.init q`, so its value on
`w₀ # w₁ # ⋯ # wₖ` is `∏ᵢ A.eval wᵢ`. -/
def hashIter {Q S : Type*} [Mul S] (A : WeightedAutomaton Q TwoLetter S) :
    WeightedAutomaton Q ThreeLetter S where
  init := A.init
  final := A.final
  trans c p q :=
    match c with
    | .a => A.trans .a p q
    | .b => A.trans .b p q
    | .hash => A.final p * A.init q

theorem eval_hashIter {Q S : Type*} [Fintype Q] [DecidableEq Q] [CommSemiring S]
    (A : WeightedAutomaton Q TwoLetter S) (w : List ThreeLetter) :
    (hashIter A).eval w = ((splitHash w).map A.eval).prod := by
  suffices h : ∀ (n : ℕ) (w : List ThreeLetter), w.length = n →
      (hashIter A).eval w = ((splitHash w).map A.eval).prod from h w.length w rfl
  have hmat_lift : ∀ u : List TwoLetter,
      (hashIter A).wordMatrix (u.map TwoLetter.toThree) = A.wordMatrix u := by
    intro u
    induction u with
    | nil => simp
    | cons c u ih =>
      cases c <;>
        (rw [List.map_cons, WeightedAutomaton.wordMatrix_cons, WeightedAutomaton.wordMatrix_cons,
          ih]; rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw
    have hsplit : (∃ u : List TwoLetter, w = u.map TwoLetter.toThree) ∨
        ∃ (u : List TwoLetter) (rest : List ThreeLetter),
          w = u.map TwoLetter.toThree ++ .hash :: rest := by
      clear ih hw n
      induction w with
      | nil => exact Or.inl ⟨[], rfl⟩
      | cons c w ihw =>
        cases c with
        | a =>
          rcases ihw with ⟨u, rfl⟩ | ⟨u, rest, rfl⟩
          · exact Or.inl ⟨.a :: u, rfl⟩
          · exact Or.inr ⟨.a :: u, rest, rfl⟩
        | b =>
          rcases ihw with ⟨u, rfl⟩ | ⟨u, rest, rfl⟩
          · exact Or.inl ⟨.b :: u, rfl⟩
          · exact Or.inr ⟨.b :: u, rest, rfl⟩
        | hash => exact Or.inr ⟨[], w, rfl⟩
    rcases hsplit with ⟨u, rfl⟩ | ⟨u, rest, rfl⟩
    · rw [splitHash_lift, List.map_singleton, List.prod_singleton,
        WeightedAutomaton.eval_eq_dotProduct, WeightedAutomaton.eval_eq_dotProduct, hmat_lift]
      rfl
    · rw [splitHash_append_hash, List.map_cons, List.prod_cons]
      have hrest_lt : rest.length < n := by
        simp only [List.length_append, List.length_map, List.length_cons] at hw; omega
      rw [← ih rest.length hrest_lt rest rfl]
      rw [WeightedAutomaton.eval_eq_dotProduct, WeightedAutomaton.wordMatrix_append,
        WeightedAutomaton.wordMatrix_cons, hmat_lift]
      let H : Matrix Q Q S := Matrix.of fun p q ↦ A.final p * A.init q
      have hhash : (hashIter A).trans .hash = H := rfl
      rw [hhash, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hrank1 : ∀ v : Q → S, H.mulVec v = (dotProduct A.init v) • A.final := by
        intro v
        funext p
        simp only [H, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
        rw [mul_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hrank1, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm,
        WeightedAutomaton.eval_eq_dotProduct, WeightedAutomaton.eval_eq_dotProduct]
      rfl

/-- Assemble `m` blocks `seg 0, …, seg (m-1)` separated by `#` (no trailing `#`). -/
def joinHash {m : ℕ} (seg : Fin m → List TwoLetter) : List ThreeLetter :=
  match m with
  | 0 => []
  | 1 => (seg 0).map TwoLetter.toThree
  | k + 2 =>
    (seg 0).map TwoLetter.toThree ++ .hash ::
      joinHash (m := k + 1) (fun j ↦ seg j.succ)

theorem splitHash_joinHash {m : ℕ} (hm : 1 ≤ m) (seg : Fin m → List TwoLetter) :
    splitHash (joinHash seg) = List.ofFn seg := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [joinHash, splitHash_lift]
    | succ k' =>
      simp only [joinHash, splitHash_append_hash]
      rw [ih (by omega) (fun j ↦ seg j.succ), ← List.ofFn_succ]

/-- Regrouping identity for any pumping refinement: `ref.pumpWord T i` simply replaces each
`r.v k` by `ref.x k ++ (y_k^i or y_k) ++ ref.z k` inside `PumpingRep.assemble r.u`. -/
theorem pumpWord_eq_assemble_factors {α : Type*} {n : ℕ} {r : PumpingRep α n}
    (ref : PumpingRefinement r) (T : Finset (Fin n)) (i : ℕ) :
    ref.pumpWord T i = PumpingRep.assemble r.u
      (fun k ↦ ref.x k ++ (if k ∈ T then wordPow (ref.y k) i else ref.y k) ++ ref.z k) := by
  rw [PumpingRefinement.pumpWord_eq, PumpingRep.pumpWord_eq_assemble]
  have hpref : ∀ (t : ℕ) (ht : t ≤ n),
      PumpingRep.assemble (fun k : Fin (t + 1) ↦ ref.u' ⟨k.1, by omega⟩)
        (fun k : Fin t ↦ if (⟨k.1, by omega⟩ : Fin n) ∈ T then
          wordPow (ref.y ⟨k.1, by omega⟩) i else ref.y ⟨k.1, by omega⟩) =
      PumpingRep.assemble (fun k : Fin (t + 1) ↦ r.u ⟨k.1, by omega⟩)
        (fun k : Fin t ↦
          ref.x ⟨k.1, by omega⟩ ++
          (if (⟨k.1, by omega⟩ : Fin n) ∈ T then
            wordPow (ref.y ⟨k.1, by omega⟩) i else ref.y ⟨k.1, by omega⟩) ++
          ref.z ⟨k.1, by omega⟩) ++
        (if h : t < n then ref.x ⟨t, h⟩ else []) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [PumpingRep.assemble_zero, PumpingRep.assemble_zero, PumpingRefinement.u'_eq]
      simp
    | succ t ih =>
      intro ht
      rw [PumpingRep.assemble_succ]
      simp only [Fin.val_castSucc]
      rw [ih (by omega), PumpingRep.assemble_succ, PumpingRefinement.u'_eq]
      simp only [Fin.val_last, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
        show t < n by omega, List.append_assoc]
      rfl
  have hfull := hpref n le_rfl
  simp only [lt_self_iff_false, ↓reduceDIte, List.append_nil] at hfull
  rw [PumpingRefinement.toPumpingRep_u, PumpingRefinement.toPumpingRep_v]
  exact hfull

/-- Helper: assembling `2 * m` blocks with `u (2*j+1) = sep` and `u (2*j+2) = [#]` (except
`u (2*m) = []`) yields `joinHash` of the `m` segments `seg (2*j) ++ sep ++ seg (2*j+1)`. -/
theorem assemble_paired_hash {m : ℕ} (hm : 1 ≤ m) (sep : List TwoLetter)
    (seg : Fin (2 * m) → List TwoLetter) :
    PumpingRep.assemble
      (fun k : Fin (2 * m + 1) ↦
        if k.1 = 0 ∨ k.1 = 2 * m then []
        else if k.1 % 2 = 1 then sep.map TwoLetter.toThree
        else [.hash])
      (fun k : Fin (2 * m) ↦ (seg k).map TwoLetter.toThree) =
    joinHash fun j : Fin m ↦
      seg ⟨2 * j.1, by omega⟩ ++ sep ++ seg ⟨2 * j.1 + 1, by omega⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [PumpingRep.assemble_succ, PumpingRep.assemble_succ, PumpingRep.assemble_zero]
      simp [joinHash, List.map_append]
    | succ m' =>
      -- Peel the last pair `(2*(m'+1), 2*(m'+1)+1)` from `assemble` and `joinHash`.
      have hjoin_snoc : ∀ (k : ℕ) (hk : 1 ≤ k) (s : Fin (k + 1) → List TwoLetter),
          joinHash s =
            joinHash (fun j : Fin k ↦ s j.castSucc) ++
              .hash :: (s (Fin.last k)).map TwoLetter.toThree := by
        intro k hk
        induction k with
        | zero => omega
        | succ k' ihk =>
          intro s
          cases k' with
          | zero => simp [joinHash]
          | succ k'' =>
            change (s 0).map TwoLetter.toThree ++
              .hash :: joinHash (fun j : Fin (k'' + 2) ↦ s j.succ) = _
            rw [ihk (by omega) (fun j ↦ s j.succ)]
            simp [joinHash, List.append_assoc]
      rw [hjoin_snoc (m' + 1) (by omega)]
      rw [PumpingRep.assemble_succ, PumpingRep.assemble_succ]
      have hih := ih (by omega) (fun k : Fin (2 * (m' + 1)) ↦ seg ⟨k.1, by omega⟩)
      -- Compare `u` on `Fin (2 * (m' + 1) + 1)`: only the last entry differs (`[]` vs `[#]`).
      have hpref_split : ∀ (t : ℕ) (u₁ u₂ : Fin (t + 2) → List ThreeLetter)
          (w : Fin (t + 1) → List ThreeLetter),
          (∀ k : Fin (t + 1), u₁ k.castSucc = u₂ k.castSucc) →
          u₁ (Fin.last (t + 1)) = [.hash] → u₂ (Fin.last (t + 1)) = [] →
          PumpingRep.assemble u₁ w = PumpingRep.assemble u₂ w ++ [.hash] := by
        intro t u₁ u₂ w hagree h1 h2
        rw [PumpingRep.assemble_succ u₁ w, PumpingRep.assemble_succ u₂ w, h1, h2, List.append_nil,
          show (fun k : Fin (t + 1) ↦ u₁ k.castSucc) = (fun k : Fin (t + 1) ↦ u₂ k.castSucc) from
            funext hagree]
      have hu_eq : PumpingRep.assemble
          (fun k : Fin (2 * (m' + 1) + 1) ↦
            if k.castSucc.castSucc.1 = 0 ∨ k.castSucc.castSucc.1 = 2 * (m' + 1 + 1) then []
            else if k.castSucc.castSucc.1 % 2 = 1 then sep.map TwoLetter.toThree
            else [.hash])
          (fun k : Fin (2 * (m' + 1)) ↦ (seg k.castSucc.castSucc).map TwoLetter.toThree) =
        PumpingRep.assemble
          (fun k : Fin (2 * (m' + 1) + 1) ↦
            if k.1 = 0 ∨ k.1 = 2 * (m' + 1) then []
            else if k.1 % 2 = 1 then sep.map TwoLetter.toThree
            else [.hash])
          (fun k : Fin (2 * (m' + 1)) ↦ (seg ⟨k.1, by omega⟩).map TwoLetter.toThree) ++
            [.hash] := by
        refine hpref_split (2 * m' + 1) _ _ _ ?_ ?_ ?_
        · intro k
          simp only [Fin.val_castSucc]
          have hlt : k.1 < 2 * (m' + 1) := k.2
          have hne1 : k.1 ≠ 2 * (m' + 1 + 1) := by omega
          have hne2 : k.1 ≠ 2 * (m' + 1) := by omega
          simp [hne1, hne2]
        · simp only [Fin.val_castSucc, Fin.val_last]
          have h2 : ¬ (2 * m' + 1 + 1) % 2 = 1 := by omega
          have h3 : 2 * m' + 1 + 1 ≠ 2 * (m' + 1 + 1) := by omega
          simp [h2, h3]
        · simp only [Fin.val_last]
          have : 2 * m' + 1 + 1 = 2 * (m' + 1) := by omega
          simp [this]
      have hmid : (if (Fin.last (2 * (m' + 1) + 1)).castSucc.1 = 0 ∨
          (Fin.last (2 * (m' + 1) + 1)).castSucc.1 = 2 * (m' + 1 + 1) then ([] : List ThreeLetter)
          else if (Fin.last (2 * (m' + 1) + 1)).castSucc.1 % 2 = 1 then sep.map TwoLetter.toThree
          else [.hash]) = sep.map TwoLetter.toThree := by
        simp only [Fin.val_castSucc, Fin.val_last]
        have h1 : 2 * (m' + 1) + 1 ≠ 2 * (m' + 1 + 1) := by omega
        have h2 : (2 * (m' + 1) + 1) % 2 = 1 := by omega
        simp [h1, h2]
      have hend : (if (Fin.last (2 * (m' + 1) + 1 + 1)).1 = 0 ∨
          (Fin.last (2 * (m' + 1) + 1 + 1)).1 = 2 * (m' + 1 + 1) then ([] : List ThreeLetter)
          else if (Fin.last (2 * (m' + 1) + 1 + 1)).1 % 2 = 1 then sep.map TwoLetter.toThree
          else [.hash]) = [] := by
        simp only [Fin.val_last]
        have h2 : 2 * (m' + 1) + 1 + 1 = 2 * (m' + 1 + 1) := by omega
        simp [h2]
      have hcomb := congrArg (fun x ↦
          ((x ++ (seg (Fin.last (2 * (m' + 1))).castSucc).map TwoLetter.toThree ++
            sep.map TwoLetter.toThree) ++
            (seg (Fin.last (2 * (m' + 1) + 1))).map TwoLetter.toThree) ++ [])
          (hu_eq.trans (congrArg (· ++ [.hash]) hih))
      refine Eq.trans ?_ (hcomb.trans ?_)
      · congr 1; congr 1; congr 1
      · simp only [List.append_nil, List.append_assoc, List.singleton_append, List.map_append]
        rfl

/-- Partition of `Fin (2 * m)` into `m` pairs `S j = {2*j, 2*j + 1}`. -/
theorem paired_partition (m : ℕ) (hm : 1 ≤ m) :
    let S : Fin m → Finset (Fin (2 * m)) := fun j ↦ {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩}
    IsPartition (2 * m) m S ∧ maxBlockSize S = 2 := by
  intro S
  have hcard2 : ∀ j : Fin m, (S j).card = 2 := fun j ↦ by
    refine Finset.card_pair ?_
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  refine ⟨(isPartition_iff (2 * m) m S).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j; exact ⟨⟨2 * j.1, by omega⟩, by simp [S]⟩
  · intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk1 hk2
    exact hne (Fin.ext (by omega))
  · ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, S,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    refine ⟨⟨k.1 / 2, by omega⟩, ?_⟩
    dsimp only; omega
  · rw [maxBlockSize_eq]
    apply le_antisymm
    · exact Finset.sup_le fun j _ ↦ le_of_eq (hcard2 j)
    · exact le_trans (le_of_eq (hcard2 ⟨0, hm⟩).symm)
        (Finset.le_sup (f := fun j ↦ (S j).card) (Finset.mem_univ (⟨0, hm⟩ : Fin m)))


/-- Lengths of maximal non-empty contiguous blocks of `b`'s in `w`, tracked with an accumulator. -/
def bBlocksAux : ℕ → List TwoLetter → List ℕ
  | 0, [] => []
  | k + 1, [] => [k + 1]
  | 0, .a :: w => bBlocksAux 0 w
  | k + 1, .a :: w => (k + 1) :: bBlocksAux 0 w
  | k, .b :: w => bBlocksAux (k + 1) w

/-- Lengths of all maximal non-empty contiguous blocks of `b`'s in `w`. -/
def bBlocks (w : List TwoLetter) : List ℕ := bBlocksAux 0 w


private theorem bBlocksAux_append_a (k : ℕ) (u v : List TwoLetter) :
    bBlocksAux k (u ++ .a :: v) = bBlocksAux k u ++ bBlocksAux 0 v := by
  induction u generalizing k with
  | nil => cases k <;> simp [bBlocksAux]
  | cons c u ih =>
    cases c with
    | a => cases k <;> simp [bBlocksAux, ih]
    | b => simp [bBlocksAux, ih]

theorem bBlocks_append_a (u v : List TwoLetter) :
    bBlocks (u ++ .a :: v) = bBlocks u ++ bBlocks v :=
  bBlocksAux_append_a 0 u v


theorem bBlocksAux_replicate_b (k m : ℕ) :
    bBlocksAux k (List.replicate m .b) = if k + m = 0 then [] else [k + m] := by
  induction m generalizing k with
  | zero => cases k <;> simp [bBlocksAux]
  | succ m ih =>
    rw [List.replicate_succ, bBlocksAux, ih (k + 1)]
    have : k + 1 + m = k + (m + 1) := by omega
    rw [this]

theorem bBlocks_nil : bBlocks [] = [] := by rfl

theorem bBlocks_replicate_b (m : ℕ) :
    bBlocks (List.replicate m .b) = if m = 0 then [] else [m] := by
  simpa [bBlocks] using bBlocksAux_replicate_b 0 m


end AlphabetsAndUtilities

section LinearBoundsAndExpTwo

/-- **Section 2.1 (L398)**: Every recognisable function over `ℕ_{min,+}` on a finite alphabet
is bounded above by a linear function of word length wherever it is finite. -/
theorem exists_linear_bound_minPlus {α : Type*} [Finite α] {f : List α → ENat}
    (hf : IsRecognisableMinPlus f) :
    ∃ C D : ℕ, ∀ w : List α, f w ≠ ⊤ → f w ≤ ((C * w.length + D : ℕ) : ENat) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨n, A, hfA⟩ := (isRecognisableMinPlus_iff f).mp hf
  let C : ℕ := ((Finset.univ : Finset (α × Fin n × Fin n)).sup
    fun t ↦ (A.trans t.1 t.2.1 t.2.2).untrop.toNat)
  let Di : ℕ := (Finset.univ : Finset (Fin n)).sup fun p ↦ (A.init p).untrop.toNat
  let Df : ℕ := (Finset.univ : Finset (Fin n)).sup fun q ↦ (A.final q).untrop.toNat
  have hC : ∀ a p q, A.trans a p q ≠ 0 → (A.trans a p q).untrop ≤ (C : ENat) := by
    intro a p q hne
    have hnt : (A.trans a p q).untrop ≠ ⊤ := fun h ↦ hne (MinTropical.untrop_injective h)
    rw [← ENat.natCast_toNat_eq_self.mpr hnt]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun t : α × Fin n × Fin n ↦
      (A.trans t.1 t.2.1 t.2.2).untrop.toNat) (b := (a, p, q)) (Finset.mem_univ _))
  have hmat : ∀ (w : List α) (p q : Fin n),
      A.wordMatrix w p q ≠ 0 → (A.wordMatrix w p q).untrop ≤ ((C * w.length : ℕ) : ENat) := by
    intro w
    induction w with
    | nil =>
      intro p q hne
      simp only [WeightedAutomaton.wordMatrix_nil, Matrix.one_apply] at hne ⊢
      split_ifs at hne ⊢
      · simp
      · exact absurd rfl hne
    | cons a w ih =>
      intro p q hne
      rw [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply] at hne ⊢
      have hex : ∃ r : Fin n, A.trans a p r * A.wordMatrix w r q ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne (Finset.sum_eq_zero fun r _ ↦ hall r)
      obtain ⟨r, hr⟩ := hex
      have h1 : A.trans a p r ≠ 0 := fun h ↦ hr (by simp [h])
      have h2 : A.wordMatrix w r q ≠ 0 := fun h ↦ hr (by simp [h])
      have hle_sum : ∀ (s : Finset (Fin n)) (g : Fin n → MinTropical ENat) (x : Fin n),
          x ∈ s → (∑ y ∈ s, g y).untrop ≤ (g x).untrop := by
        intro s g x hx
        induction s using Finset.induction_on with
        | empty => simp at hx
        | insert u t hut iht =>
          rw [Finset.sum_insert hut, MinTropical.untrop_add]
          rcases Finset.mem_insert.mp hx with rfl | hxt
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (iht hxt)
      refine le_trans (hle_sum Finset.univ _ r (Finset.mem_univ r)) ?_
      rw [MinTropical.untrop_mul]
      calc
        (A.trans a p r).untrop + (A.wordMatrix w r q).untrop
            ≤ (C : ENat) + ((C * w.length : ℕ) : ENat) := add_le_add (hC a p r h1) (ih r q h2)
        _ = ((C * (a :: w).length : ℕ) : ENat) := by
            rw [← Nat.cast_add]; congr 1; simp [List.length_cons]; ring
  refine ⟨C, Di + Df, fun w hfin ↦ ?_⟩
  rw [hfA] at hfin ⊢
  have hne : A.eval w ≠ 0 := fun h ↦ hfin (by rw [h, MinTropical.untrop_zero])
  rw [WeightedAutomaton.eval_eq_dotProduct] at hne ⊢
  have hex : ∃ p q : Fin n, A.init p ≠ 0 ∧ A.wordMatrix w p q ≠ 0 ∧ A.final q ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hI : A.init p = 0
    · simp [hI]
    · simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_zero, mul_zero]
      intro q _
      by_cases hM : A.wordMatrix w p q = 0
      · simp [hM]
      · simp [hall p q hI hM]
  obtain ⟨p, q, hI, hM, hF⟩ := hex
  have hle_sum : ∀ (s : Finset (Fin n)) (g : Fin n → MinTropical ENat) (x : Fin n),
      x ∈ s → (∑ y ∈ s, g y).untrop ≤ (g x).untrop := by
    intro s g x hx
    induction s using Finset.induction_on with
    | empty => simp at hx
    | insert u t hut iht =>
      rw [Finset.sum_insert hut, MinTropical.untrop_add]
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (iht hxt)
  have h1 : (dotProduct A.init ((A.wordMatrix w).mulVec A.final)).untrop ≤
      (A.init p * (A.wordMatrix w p q * A.final q)).untrop := by
    refine le_trans (hle_sum Finset.univ _ p (Finset.mem_univ p)) ?_
    rw [MinTropical.untrop_mul, MinTropical.untrop_mul]
    exact add_le_add le_rfl (hle_sum Finset.univ _ q (Finset.mem_univ q))
  refine le_trans h1 ?_
  rw [MinTropical.untrop_mul, MinTropical.untrop_mul]
  have hI_le : (A.init p).untrop ≤ (Di : ENat) := by
    have hnt : (A.init p).untrop ≠ ⊤ := fun h ↦ hI (MinTropical.untrop_injective h)
    rw [← ENat.natCast_toNat_eq_self.mpr hnt]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun r : Fin n ↦ (A.init r).untrop.toNat)
      (Finset.mem_univ p))
  have hF_le : (A.final q).untrop ≤ (Df : ENat) := by
    have hnt : (A.final q).untrop ≠ ⊤ := fun h ↦ hF (MinTropical.untrop_injective h)
    rw [← ENat.natCast_toNat_eq_self.mpr hnt]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun r : Fin n ↦ (A.final r).untrop.toNat)
      (Finset.mem_univ q))
  calc
    (A.init p).untrop + ((A.wordMatrix w p q).untrop + (A.final q).untrop)
        ≤ (Di : ENat) + (((C * w.length : ℕ) : ENat) + (Df : ENat)) :=
          add_le_add hI_le (add_le_add (hmat w p q hM) hF_le)
    _ = ((C * w.length + (Di + Df) : ℕ) : ENat) := by
          rw [← Nat.cast_add, ← Nat.cast_add]; congr 1; ring

/-- **Section 2.1 (L398)**: Every recognisable function over `ℕ_{max,+}` on a finite alphabet
is bounded above by a linear function of word length. -/
theorem exists_linear_bound_maxPlus {α : Type*} [Finite α] {f : List α → WithBot ℕ}
    (hf : IsRecognisableMaxPlus f) :
    ∃ C D : ℕ, ∀ w : List α, f w ≤ ((C * w.length + D : ℕ) : WithBot ℕ) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨n, A, hfA⟩ := (isRecognisableMaxPlus_iff f).mp hf
  let wt : MaxPlusNat → ℕ := fun x ↦ match x.untrop with | ⊥ => 0 | (m : ℕ) => m
  have hle_wt : ∀ x : MaxPlusNat, x.untrop ≤ (wt x : WithBot ℕ) := by
    intro x
    cases h : x.untrop with
    | bot => exact bot_le
    | coe m => simp only [wt, h]; exact le_rfl
  let C : ℕ := (Finset.univ : Finset (α × Fin n × Fin n)).sup fun t ↦ wt (A.trans t.1 t.2.1 t.2.2)
  let Di : ℕ := (Finset.univ : Finset (Fin n)).sup fun p ↦ wt (A.init p)
  let Df : ℕ := (Finset.univ : Finset (Fin n)).sup fun q ↦ wt (A.final q)
  have hmat : ∀ (w : List α) (p q : Fin n),
      (A.wordMatrix w p q).untrop ≤ ((C * w.length : ℕ) : WithBot ℕ) := by
    intro w
    induction w with
    | nil =>
      intro p q
      simp only [WeightedAutomaton.wordMatrix_nil, Matrix.one_apply, List.length_nil, mul_zero]
      split_ifs
      · simp
      · simp
    | cons a w ih =>
      intro p q
      rw [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, MaxPlusNat.untrop_sum]
      refine Finset.sup_le fun r _ ↦ ?_
      rw [MaxPlusNat.untrop_mul]
      have h1 : (A.trans a p r).untrop ≤ (C : WithBot ℕ) :=
        le_trans (hle_wt _) (WithBot.coe_le_coe.mpr (Finset.le_sup
          (f := fun t : α × Fin n × Fin n ↦ wt (A.trans t.1 t.2.1 t.2.2))
          (b := (a, p, r)) (Finset.mem_univ _)))
      have h2 := ih r q
      have hadd := add_le_add h1 h2
      refine le_trans hadd ?_
      change ((C + C * w.length : ℕ) : WithBot ℕ) ≤ ((C * (a :: w).length : ℕ) : WithBot ℕ)
      exact WithBot.coe_le_coe.mpr (by simp [List.length_cons]; ring_nf; omega)
  refine ⟨C, Di + Df, fun w ↦ ?_⟩
  rw [hfA, WeightedAutomaton.eval_eq_dotProduct, dotProduct, MaxPlusNat.untrop_sum]
  refine Finset.sup_le fun p _ ↦ ?_
  rw [MaxPlusNat.untrop_mul, Matrix.mulVec, dotProduct, MaxPlusNat.untrop_sum]
  have hI : (A.init p).untrop ≤ (Di : WithBot ℕ) :=
    le_trans (hle_wt _) (WithBot.coe_le_coe.mpr
      (Finset.le_sup (f := fun r : Fin n ↦ wt (A.init r)) (Finset.mem_univ p)))
  have hR : Finset.univ.sup (fun q : Fin n ↦ (A.wordMatrix w p q * A.final q).untrop) ≤
      ((C * w.length + Df : ℕ) : WithBot ℕ) := by
    refine Finset.sup_le fun q _ ↦ ?_
    rw [MaxPlusNat.untrop_mul]
    have hF : (A.final q).untrop ≤ (Df : WithBot ℕ) :=
      le_trans (hle_wt _) (WithBot.coe_le_coe.mpr
        (Finset.le_sup (f := fun r : Fin n ↦ wt (A.final r)) (Finset.mem_univ q)))
    have hadd := add_le_add (hmat w p q) hF
    exact hadd
  refine le_trans (add_le_add hI hR) ?_
  have hadd_eq : (Di : WithBot ℕ) + ((C * w.length + Df : ℕ) : WithBot ℕ) =
      ((Di + (C * w.length + Df) : ℕ) : WithBot ℕ) := rfl
  rw [hadd_eq]
  have hle_nat : Di + (C * w.length + Df) ≤ C * w.length + (Di + Df) := by omega
  exact WithBot.coe_le_coe.mpr hle_nat

/-- The exponential function `w ↦ 2^|w|` from Section 2.1 (L398). -/
@[expose] def expTwo (w : List TwoLetter) : ENat := ((2 ^ w.length : ℕ) : ENat)

/-- `expTwo` is recognisable over `ℕ_{+,×}` via a 1-state automaton with transition weight `2`. -/
theorem expTwo_isRecognisableNatInf : IsRecognisableNatInf expTwo := by
  rw [isRecognisableNatInf_iff]
  let A : WeightedAutomaton (Fin 1) TwoLetter ENat :=
    { init := fun _ ↦ 1
      final := fun _ ↦ 1
      trans := fun _ _ _ ↦ 2 }
  refine ⟨1, A, fun w ↦ ?_⟩
  have hmat : ∀ u : List TwoLetter, A.wordMatrix u 0 0 = ((2 ^ u.length : ℕ) : ENat) := by
    intro u
    induction u with
    | nil => simp
    | cons _ u ih =>
      rw [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_one, ih]
      change (2 : ENat) * ((2 ^ u.length : ℕ) : ENat) = ((2 ^ (u.length + 1) : ℕ) : ENat)
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  rw [WeightedAutomaton.eval_eq_dotProduct, dotProduct, Fin.sum_univ_one]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hmat, A, expTwo, one_mul, mul_one]

private theorem sq_lt_two_pow (k : ℕ) (hk : 5 ≤ k) : k * k < 2 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => decide
  | succ d ih =>
    have hpow : 2 ^ (5 + (d + 1)) = 2 * 2 ^ (5 + d) := by
      rw [show 5 + (d + 1) = (5 + d) + 1 by omega, pow_succ']
    rw [hpow]
    nlinarith

/-- **Section 2.1 (L398)**: `expTwo` is not recognisable over `ℕ_{min,+}`. -/
theorem expTwo_not_isRecognisableMinPlus : ¬ IsRecognisableMinPlus expTwo := by
  intro hf
  obtain ⟨C, D, hbd⟩ := exists_linear_bound_minPlus hf
  let k := max (C + D + 1) 5
  have hk1 : C + D + 1 ≤ k := le_max_left _ _
  have hk5 : 5 ≤ k := le_max_right _ _
  have hle := hbd (List.replicate k .a) (by simp [expTwo])
  simp only [expTwo, List.length_replicate, Nat.cast_le] at hle
  have hsq : k * k < 2 ^ k := sq_lt_two_pow k hk5
  have hlin : C * k + D < k * k := by nlinarith
  omega

/-- **Section 2.1 (L398)**: `w ↦ 2^|w|` is not recognisable over `ℕ_{max,+}`. -/
theorem expTwo_not_isRecognisableMaxPlus :
    ¬ IsRecognisableMaxPlus (fun w : List TwoLetter ↦ ((2 ^ w.length : ℕ) : WithBot ℕ)) := by
  intro hf
  obtain ⟨C, D, hbd⟩ := exists_linear_bound_maxPlus hf
  let k := max (C + D + 1) 5
  have hk1 : C + D + 1 ≤ k := le_max_left _ _
  have hk5 : 5 ≤ k := le_max_right _ _
  have hle := hbd (List.replicate k .a)
  simp only [List.length_replicate] at hle
  have hle' : 2 ^ k ≤ C * k + D := WithBot.coe_le_coe.mp hle
  have hsq : k * k < 2 ^ k := sq_lt_two_pow k hk5
  have hlin : C * k + D < k * k := by nlinarith
  omega

end LinearBoundsAndExpTwo

end Papers.arxiv_2001_06272
