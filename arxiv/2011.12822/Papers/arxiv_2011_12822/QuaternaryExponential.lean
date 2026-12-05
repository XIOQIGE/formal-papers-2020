module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Szymon Stankiewicz,
   "Square-free reducts of words", arXiv:2011.12822, https://arxiv.org/abs/2011.12822v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Words.SquareReduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2011_12822.Quaternary

import Mathlib.Tactic.Positivity

/-!
# Quaternary Words: Exponential Lower Bound

Formalization of the exponential lower bound in Section 2.2 ("Words over four letters") of
*Square-free reducts of words* (`arXiv:2011.12822v1`) by Jarosław Grytczuk and Szymon Stankiewicz.

Using the infinite `{a, b, y}`-word `wInf` and index sequence `yIndex` from
`Papers.arxiv_2011_12822.Quaternary`, we construct separator blocks `wordT i`, interleaved block
words `wordV U j = U T_0 U T_1 ... U T_{j-1}`, prove `r(wordV U j) = r(U)^j`, deduce the general
exponential lower bound `theorem_four_letters_exponential`, and instantiate it on the length-`14`
witness `wordU4 = xabaxababxbabx` (`r(wordU4) = 4`, growth base `4 ^ (1 / 19)`).

## Main declarations

- `Papers.arxiv_2011_12822.midT`, `wordT`, `evalV`, `wordV`: separator blocks and iterated
  block construction `V_j = U T_0 ... U T_{j-1}`.
- `Papers.arxiv_2011_12822.length_wordV_le`, `squareReductCount_wordV`,
  `theorem_four_letters_exponential`: length bound, exact reduct count `r(V_j) = r(U)^j`, and
  exponential lower bound for `List.maxSquareReductCount 4`.
- `Papers.arxiv_2011_12822.wordU4`, `wordU4_length_eq`, `wordU4_squareReductCount_eq`,
  `wordU4_exponential_lower_bound`: explicit length-`14` witness giving base `4 ^ (1 / 19)`.

## Source correspondence

- `main.tex`:
  - Section 2.2 (`lines 259–271`, exponential lower bound): `midT`, `wordT`, `evalV`, `wordV`,
    `length_wordV_le`, `squareReductCount_wordV`, `theorem_four_letters_exponential`, `wordU4`,
    `wordU4_length_eq`, `wordU4_squareReductCount_eq`, `wordU4_exponential_lower_bound`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2011_12822

section ExponentialGrowthFourLetters

/-- Interior factor between `wInf (yIndex i)` and `wInf (yIndex (i + 1))` over `{0, 1}`. -/
def midT (i : ℕ) : List (Fin 4) :=
  List.infSlice wInf (yIndex i + 1) (yIndex (i + 1) - yIndex i - 1)

/-- Definitional unfolding of `midT`. -/
lemma midT_def (i : ℕ) :
    midT i = List.infSlice wInf (yIndex i + 1) (yIndex (i + 1) - yIndex i - 1) := rfl

/-- Separator block `T_i = [3] ++ midT i ++ [3]` of length `3..5`. -/
def wordT (i : ℕ) : List (Fin 4) := [3] ++ midT i ++ [3]

/-- Definitional unfolding of `wordT`. -/
lemma wordT_def (i : ℕ) : wordT i = [3] ++ midT i ++ [3] := rfl

private lemma length_midT (i : ℕ) : 1 ≤ (midT i).length ∧ (midT i).length ≤ 3 := by
  have h1 := two_add_yIndex_le_succ i; have h2 := yIndex_succ_le_add_four i
  rw [midT, List.length_infSlice]; omega

private lemma length_wordT (i : ℕ) : 3 ≤ (wordT i).length ∧ (wordT i).length ≤ 5 := by
  have := length_midT i; simp [wordT]; omega

private lemma three_not_mem_midT (i : ℕ) : (3 : Fin 4) ∉ midT i := by
  rw [midT, List.mem_infSlice]; rintro ⟨j, hj, hj_eq⟩
  exact wInf_ne_three_between (i := i) (by omega) (by omega) hj_eq

private lemma two_not_mem_wordT (i : ℕ) : (2 : Fin 4) ∉ wordT i := by
  simp only [wordT, List.mem_append, List.mem_singleton, midT, List.mem_infSlice]
  rintro ((h | ⟨j, _, hj_eq⟩) | h)
  · exact absurd h (by decide)
  · exact wInf_ne_two _ hj_eq
  · exact absurd h (by decide)

private lemma head?_wordT (i : ℕ) : (wordT i).head? = some 3 := rfl
private lemma getLast?_wordT (i : ℕ) : (wordT i).getLast? = some 3 := by
  rw [wordT, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
private lemma wordT_ne_nil (i : ℕ) : wordT i ≠ [] := by simp [wordT]

private lemma list_infSlice_one (a : ℕ) : List.infSlice wInf a 1 = [wInf a] := by
  rw [List.infSlice_eq_ofFn]; simp

private lemma wordT_eq_infSlice (i : ℕ) :
    wordT i = List.infSlice wInf (yIndex i) (yIndex (i + 1) - yIndex i + 1) := by
  have h1 := two_add_yIndex_le_succ i
  rw [show yIndex (i + 1) - yIndex i + 1 = (1 + (yIndex (i + 1) - yIndex i - 1)) + 1 by omega,
    List.infSlice_add, List.infSlice_add, list_infSlice_one, wInf_yIndex,
    show yIndex i + (1 + (yIndex (i + 1) - yIndex i - 1)) = yIndex (i + 1) by omega,
    list_infSlice_one, wInf_yIndex]
  rfl

private lemma isSquareFree_wordT (i : ℕ) : (wordT i).IsSquareFree := by
  let to2 : Fin 4 → Fin 2 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0
  let from2 : Fin 2 → Fin 4 | 0 => 0 | 1 => 1
  have hmid_sf : (midT i).IsSquareFree :=
    ((InfiniteWord.isSquareFree_iff_forall_infPrefix.mp isSquareFree_wInf) _).of_infix
      (List.infSlice_infix_infPrefix _ _ _)
  have hmap : ((midT i).map to2).map from2 = midT i := by
    rw [List.map_map]; refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id _)
    rw [midT, List.mem_infSlice] at ha; rcases ha with ⟨j, hj, rfl⟩
    have hj_ne2 : wInf (yIndex i + 1 + j) ≠ 2 := wInf_ne_two _
    have hj_ne3 : wInf (yIndex i + 1 + j) ≠ 3 := wInf_ne_three_between (i := i) (by omega)
      (by have := length_midT i; rw [midT, List.length_infSlice] at *; omega)
    match hval : wInf (yIndex i + 1 + j) with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact absurd hval hj_ne2
    | 3 => exact absurd hval hj_ne3
  have hsf2 : ((midT i).map to2).IsSquareFree := by
    rw [← hmap] at hmid_sf; exact hmid_sf.of_map
  have hmem : (midT i).map to2 ∈ List.binarySquareFreeWords :=
    (List.isSquareFree_fin_two_iff_mem (by
      have := (length_midT i).1; exact List.ne_nil_of_length_pos (by simp; omega))).mp hsf2
  rw [wordT, ← hmap]; rw [List.binarySquareFreeWords_def] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h <;> rw [h] <;> decide

private def evalT (s : ℕ) : ℕ → List (Fin 4)
  | 0 => []
  | j + 1 => wordT s ++ evalT (s + 1) j

private lemma evalT_succ_right (s : ℕ) : ∀ j : ℕ, evalT s (j + 1) = evalT s j ++ wordT (s + j)
  | 0 => by simp [evalT]
  | j + 1 => by
    rw [evalT, evalT_succ_right (s + 1) j, evalT, show s + (j + 1) = s + 1 + j by omega,
      List.append_assoc]

private lemma getLast?_evalT (s j : ℕ) : (evalT s (j + 1)).getLast? = some 3 := by
  rw [evalT_succ_right, List.getLast?_append_of_ne_nil _ (wordT_ne_nil _), getLast?_wordT]

private def skelT (s j : ℕ) : List (Fin 4) :=
  List.infSlice wInf (yIndex s) (yIndex (s + j) - yIndex s + 1)

private lemma isSquareFree_skelT (s j : ℕ) : (skelT s j).IsSquareFree :=
  ((InfiniteWord.isSquareFree_iff_forall_infPrefix.mp isSquareFree_wInf) _).of_infix
    (List.infSlice_infix_infPrefix _ _ _)

private lemma collapse_append_dup {α : Type*} [DecidableEq α] (A : List α) (a : α) (B : List α) :
    (A ++ a :: a :: B).collapse = (A ++ a :: B).collapse := by
  induction A using List.twoStepInduction with
  | nil => simp
  | singleton _ => simp only [List.singleton_append, List.collapse_cons_cons]; split_ifs <;> simp
  | cons_cons x y xs _ ih =>
    have ih' := ih y
    change (x :: y :: (xs ++ a :: a :: B)).collapse = (x :: y :: (xs ++ a :: B)).collapse
    rw [List.collapse_cons_cons, List.collapse_cons_cons]
    split_ifs
    · exact ih'
    · exact congrArg (x :: ·) ih'

private lemma collapse_append_of_getLast?_ne_head? {α : Type*} [DecidableEq α]
    (A B : List α) (h : A.getLast? ≠ B.head?) : (A ++ B).collapse = A.collapse ++ B.collapse := by
  induction A using List.twoStepInduction with
  | nil => simp
  | singleton a =>
    cases B with
    | nil => simp
    | cons b t =>
      simp only [List.getLast?_singleton, List.head?_cons, ne_eq, Option.some.injEq] at h
      rw [List.singleton_append, List.collapse_cons_cons, ite_eq_right h,
        List.collapse_singleton, List.singleton_append]
  | cons_cons _ a₂ t _ ih =>
    have ih' := ih a₂ (by simpa [List.getLast?_cons_cons] using h)
    rw [List.cons_append, List.cons_append, List.collapse_cons_cons, List.collapse_cons_cons]
    split_ifs
    · exact ih'
    · rw [show a₂ :: (t ++ B) = (a₂ :: t) ++ B from rfl, ih', List.cons_append]

private lemma collapse_evalT (s : ℕ) : ∀ j : ℕ, (evalT s (j + 1)).collapse = skelT s (j + 1)
  | 0 => by
    simpa [evalT, skelT, wordT_eq_infSlice] using
      (List.collapse_eq_self_iff (wordT s)).mpr (isSquareFree_wordT s).isChain_ne
  | j + 1 => by
    rw [evalT_succ_right]
    obtain ⟨eInit, heInit⟩ := List.getLast?_eq_some_iff.mp (getLast?_evalT s j)
    have hmid_ne : midT (s + j + 1) ≠ [] :=
      List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (length_midT (s + j + 1)).1)
    have hmid_hd : (midT (s + j + 1) ++ [3]).head? ≠ some 3 := by
      rcases List.exists_cons_of_ne_nil hmid_ne with ⟨c, cs, hcs⟩
      intro h3; rw [hcs, List.cons_append, List.head?_cons, Option.some.injEq] at h3
      exact three_not_mem_midT (s + j + 1) (hcs ▸ h3 ▸ by simp)
    have hsj : s + (j + 1) = s + j + 1 := by omega
    have hsplit : evalT s (j + 1) ++ wordT (s + (j + 1)) =
        eInit ++ 3 :: 3 :: (midT (s + j + 1) ++ [3]) := by
      rw [heInit, hsj, wordT]; simp [List.append_assoc]
    rw [hsplit, collapse_append_dup, show eInit ++ 3 :: (midT (s + j + 1) ++ [3]) =
        evalT s (j + 1) ++ (midT (s + j + 1) ++ [3]) by rw [heInit]; simp [List.append_assoc],
      collapse_append_of_getLast?_ne_head? _ _ (by rw [getLast?_evalT]; exact hmid_hd.symm),
      collapse_evalT s j, (List.collapse_eq_self_iff _).mpr
        ((isSquareFree_wordT (s + j + 1)).of_infix ⟨[3], [], by simp [wordT]⟩).isChain_ne]
    have hy1 := yIndex_strictMono.monotone (show s ≤ s + j + 1 by omega)
    have hy2 : yIndex (s + j + 1) + 2 ≤ yIndex (s + j + 2) := by
      simpa [show s + j + 1 + 1 = s + j + 2 by omega] using two_add_yIndex_le_succ (s + j + 1)
    have hlen1 : yIndex (s + j + 2) - yIndex s + 1 =
        (yIndex (s + j + 1) - yIndex s + 1) +
          (yIndex (s + j + 2) - yIndex (s + j + 1) - 1) + 1 := by omega
    have hidx1 : yIndex s + (yIndex (s + j + 1) - yIndex s + 1) = yIndex (s + j + 1) + 1 := by omega
    have hidx2 : yIndex s +
        (yIndex (s + j + 1) - yIndex s + 1 + (yIndex (s + j + 2) - yIndex (s + j + 1) - 1)) =
        yIndex (s + j + 2) := by omega
    conv_lhs => rw [skelT, hsj]
    conv_rhs =>
      rw [skelT, show s + (j + 1 + 1) = s + j + 2 by omega, hlen1,
        List.infSlice_add, List.infSlice_add, hidx1, hidx2, list_infSlice_one, wInf_yIndex]
    simp [midT, List.append_assoc]

private lemma not_prefix_two_three_evalT (s j : ℕ) (B : List (Fin 4)) :
    evalT s j ≠ [3, 3] ++ B := by
  cases j with
  | zero => simp [evalT]
  | succ _ =>
    intro heq
    have hm_ne : midT s ≠ [] :=
      List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (length_midT s).1)
    rcases List.exists_cons_of_ne_nil hm_ne with ⟨c, cs, hcs⟩
    rw [evalT, wordT, hcs] at heq
    simp only [List.cons_append, List.append_assoc] at heq
    exact three_not_mem_midT s (hcs ▸ ((List.cons.inj (List.cons.inj heq).2).1 ▸ by simp))

private lemma no_three_three_three_evalT : ∀ s j : ℕ, ¬ ([3, 3, 3] <:+: evalT s j)
  | s, 0, ⟨A, B, h⟩ => by have := congrArg List.length h; simp [evalT] at this
  | s, j + 1, ⟨A, B, h⟩ => by
    rw [evalT, wordT, List.append_assoc, List.append_assoc, List.append_assoc] at h
    rcases A with _ | ⟨_, A'⟩
    · have hm_ne : midT s ≠ [] :=
        List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (length_midT s).1)
      rcases List.exists_cons_of_ne_nil hm_ne with ⟨c, cs, hcs⟩
      rw [hcs] at h
      simp only [List.nil_append, List.cons_append] at h
      exact three_not_mem_midT s (hcs ▸ ((List.cons.inj (List.cons.inj h).2).1.symm ▸ by simp))
    · have h'₀ : A' ++ ([3, 3, 3] ++ B) = midT s ++ ([3] ++ evalT (s + 1) j) := by
        simpa [List.append_assoc] using (List.cons.inj (by simpa [List.append_assoc] using h)).2
      have hlen : (midT s).length ≤ A'.length := by
        by_contra! hlt
        obtain ⟨r, hr⟩ := prefix_of_append_eq h'₀ hlt.le
        have hr_ne : r ≠ [] := fun hnil ↦ by
          rw [hnil, List.append_nil] at hr; have := congrArg List.length hr; omega
        have h1 : A' ++ ([3, 3, 3] ++ B) = A' ++ (r ++ ([3] ++ evalT (s + 1) j)) := by
          simpa [← hr, List.append_assoc] using h'₀
        have hhd := congrArg List.head? (List.append_cancel_left h1)
        rw [List.head?_append_of_ne_nil _ hr_ne] at hhd
        exact three_not_mem_midT s (hr ▸ List.mem_append_right _ (List.mem_of_mem_head? hhd.symm))
      obtain ⟨A'', hA''⟩ := prefix_of_append_eq h'₀.symm hlen
      have h'' : A'' ++ [3, 3, 3] ++ B = [3] ++ evalT (s + 1) j := by
        have h1 : midT s ++ (A'' ++ ([3, 3, 3] ++ B)) = midT s ++ ([3] ++ evalT (s + 1) j) := by
          rwa [← List.append_assoc, hA'']
        simpa [List.append_assoc] using List.append_cancel_left h1
      cases A'' with
      | nil => exact not_prefix_two_three_evalT (s + 1) j B (List.cons.inj h'').2.symm
      | cons c A''' =>
        have hc3 : c = 3 := (List.cons.inj h'').1
        subst hc3
        exact no_three_three_three_evalT (s + 1) j ⟨A''', B, (List.cons.inj h'').2⟩

/-- Interleave block words `rs` with consecutive separator blocks `wordT s`, `wordT (s + 1)`, ... -/
def evalV (s : ℕ) : List (List (Fin 4)) → List (Fin 4)
  | [] => []
  | R :: rest => R ++ wordT s ++ evalV (s + 1) rest

/-- Definitional unfolding of `evalV` on `[]`. -/
@[simp] lemma evalV_nil (s : ℕ) : evalV s [] = [] := rfl

/-- Definitional unfolding of `evalV` on `R :: rest`. -/
@[simp] lemma evalV_cons (s : ℕ) (R : List (Fin 4)) (rest : List (List (Fin 4))) :
    evalV s (R :: rest) = R ++ wordT s ++ evalV (s + 1) rest := rfl

private def evalVTagged (s : ℕ) : List (List (Fin 4)) → List (Fin 4 × Bool)
  | [] => []
  | R :: rest => R.map (·, false) ++ (wordT s).map (·, true) ++ evalVTagged (s + 1) rest

private lemma map_fst_evalVTagged (s : ℕ) (rs : List (List (Fin 4))) :
    (evalVTagged s rs).map Prod.fst = evalV s rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons R rest ih => simp [evalVTagged, evalV, List.map_map, Function.comp_def, ih]

private lemma filter_snd_evalVTagged (s : ℕ) (rs : List (List (Fin 4))) :
    ((evalVTagged s rs).filter Prod.snd).map Prod.fst = evalT s rs.length := by
  induction rs generalizing s with
  | nil => rfl
  | cons R rest ih =>
    simp [evalVTagged, evalT, List.filter_append, List.filter_map, ih,
      List.map_map, Function.comp_def]

private def ValidTag (p : Fin 4 × Bool) : Prop := (p.1 = 2 → p.2 = false) ∧ (p.1 = 3 → p.2 = true)
private def AdjTag (p q : Fin 4 × Bool) : Prop :=
  p.2 ≠ q.2 → (p.1 = 2 ∧ q.1 = 3) ∨ (p.1 = 3 ∧ q.1 = 2)

private lemma validTag_evalVTagged (s : ℕ) {rs : List (List (Fin 4))}
    (hrs : ∀ R ∈ rs, (3 : Fin 4) ∉ R ∧ R.head? = some 2 ∧ R.getLast? = some 2) :
    ∀ p ∈ evalVTagged s rs, ValidTag p := by
  induction rs generalizing s with
  | nil => simp [evalVTagged]
  | cons R rest ih =>
    intro p hp; simp only [evalVTagged, List.mem_append, List.mem_map] at hp
    rcases hp with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | hp
    · exact ⟨fun _ ↦ rfl, fun h3 ↦ absurd (h3 ▸ ha) (hrs R (by simp)).1⟩
    · exact ⟨fun h2 ↦ absurd (h2 ▸ ha) (two_not_mem_wordT s), fun _ ↦ rfl⟩
    · exact ih (s + 1) (fun Q hQ ↦ hrs Q (by simp [hQ])) p hp

private lemma isChain_const_snd (l : List (Fin 4)) (b : Bool) : (l.map (·, b)).IsChain AdjTag := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton _ => simp
  | cons_cons _ _ _ _ ih => exact List.isChain_cons_cons.mpr ⟨fun h ↦ absurd rfl h, ih _⟩

private lemma isChain_evalVTagged (s : ℕ) {rs : List (List (Fin 4))}
    (hrs : ∀ R ∈ rs, (3 : Fin 4) ∉ R ∧ R.head? = some 2 ∧ R.getLast? = some 2) :
    (evalVTagged s rs).IsChain AdjTag := by
  induction rs generalizing s with
  | nil => exact .nil
  | cons R rest ih =>
    have hR := hrs R (by simp)
    have hrest := ih (s := s + 1) (fun Q hQ ↦ hrs Q (by simp [hQ]))
    have hc12 : (R.map (·, false) ++ (wordT s).map (·, true)).IsChain AdjTag := by
      rw [List.isChain_append]
      refine ⟨isChain_const_snd R false, isChain_const_snd (wordT s) true, fun x hx y hy ↦ ?_⟩
      rw [List.getLast?_map, hR.2.2, Option.map_some, Option.mem_def] at hx
      rw [List.head?_map, head?_wordT, Option.map_some, Option.mem_def] at hy
      have hx' : x = (2, false) := Option.some.inj hx.symm
      have hy' : y = (3, true) := Option.some.inj hy.symm
      subst hx' hy'; exact fun _ ↦ Or.inl ⟨rfl, rfl⟩
    rw [evalVTagged, List.isChain_append]
    refine ⟨hc12, hrest, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_append_of_ne_nil _ (by simp [wordT_ne_nil]),
      List.getLast?_map, getLast?_wordT, Option.map_some, Option.mem_def] at hx
    have hx' : x = (3, true) := Option.some.inj hx.symm
    cases rest with
    | nil => simp [evalVTagged] at hy
    | cons R₂ _ =>
      have hR₂ := hrs R₂ (by simp)
      rw [evalVTagged, List.append_assoc,
        List.head?_append_of_ne_nil _ (by
          simp [List.ne_nil_of_mem (List.mem_of_mem_head? hR₂.2.1)]),
        List.head?_map, hR₂.2.1, Option.map_some, Option.mem_def] at hy
      have hy' : y = (2, false) := Option.some.inj hy.symm
      subst hx' hy'; exact fun _ ↦ Or.inr ⟨rfl, rfl⟩

private lemma isChain_of_infix {α : Type*} {R : α → α → Prop} {A X B L : List α}
    (hL : L.IsChain R) (h : A ++ X ++ B = L) : X.IsChain R := by
  subst h; rw [List.isChain_append] at hL; exact (List.isChain_append.mp hL.1).2.1

private lemma adjTag_unique_right {p q₁ q₂ : Fin 4 × Bool} (hq₁ : ValidTag q₁) (hq₂ : ValidTag q₂)
    (h₁ : AdjTag p q₁) (h₂ : AdjTag p q₂) (hfst : q₁.1 = q₂.1) : q₁ = q₂ := by
  apply Prod.ext hfst; by_contra hne
  rcases eq_or_ne q₁.2 p.2 with hqp | hqp
  · rcases h₂ (hqp ▸ hne) with ⟨_, h3⟩ | ⟨_, h2⟩
    · exact hne (by rw [hq₁.2 (hfst.trans h3), hq₂.2 h3])
    · exact hne (by rw [hq₁.1 (hfst.trans h2), hq₂.1 h2])
  · rcases h₁ (Ne.symm hqp) with ⟨_, h3⟩ | ⟨_, h2⟩
    · exact hne (by rw [hq₁.2 h3, hq₂.2 (hfst.symm.trans h3)])
    · exact hne (by rw [hq₁.1 h2, hq₂.1 (hfst.symm.trans h2)])

private lemma adjTag_unique_left {p₁ p₂ q : Fin 4 × Bool} (hp₁ : ValidTag p₁) (hp₂ : ValidTag p₂)
    (h₁ : AdjTag p₁ q) (h₂ : AdjTag p₂ q) (hfst : p₁.1 = p₂.1) : p₁ = p₂ := by
  apply Prod.ext hfst; by_contra hne
  rcases eq_or_ne p₁.2 q.2 with hpq | hpq
  · rcases h₂ (hpq ▸ Ne.symm hne) with ⟨h2, _⟩ | ⟨h3, _⟩
    · exact hne (by rw [hp₁.1 (hfst.trans h2), hp₂.1 h2])
    · exact hne (by rw [hp₁.2 (hfst.trans h3), hp₂.2 h3])
  · rcases h₁ hpq with ⟨h2, _⟩ | ⟨h3, _⟩
    · exact hne (by rw [hp₁.1 h2, hp₂.1 (hfst.symm.trans h2)])
    · exact hne (by rw [hp₁.2 h3, hp₂.2 (hfst.symm.trans h3)])

private lemma eq_tail_of_adjTag_head : ∀ {a : Fin 4 × Bool} {t₁ t₂ : List (Fin 4 × Bool)},
    t₁.map Prod.fst = t₂.map Prod.fst →
    (∀ p ∈ t₁, ValidTag p) → (∀ p ∈ t₂, ValidTag p) →
    (a :: t₁).IsChain AdjTag → (a :: t₂).IsChain AdjTag → t₁ = t₂
  | _, [], [], _, _, _, _, _ => rfl
  | _, q₁ :: s₁, q₂ :: s₂, hmap, hv1, hv2, hc1, hc2 => by
    have hq12 : q₁ = q₂ := adjTag_unique_right (hv1 q₁ (by simp)) (hv2 q₂ (by simp))
      (List.isChain_cons_cons.mp hc1).1 (List.isChain_cons_cons.mp hc2).1
      (List.cons.inj hmap).1
    subst hq12; congr 1
    exact eq_tail_of_adjTag_head (List.cons.inj hmap).2
      (fun p hp ↦ hv1 p (by simp [hp])) (fun p hp ↦ hv2 p (by simp [hp]))
      (List.isChain_cons_cons.mp hc1).2 (List.isChain_cons_cons.mp hc2).2

private lemma eq_of_adjTag : ∀ {X₁ X₂ : List (Fin 4 × Bool)},
    X₁.map Prod.fst = X₂.map Prod.fst →
    (∀ p ∈ X₁, ValidTag p) → (∀ p ∈ X₂, ValidTag p) →
    X₁.IsChain AdjTag → X₂.IsChain AdjTag → (2 : Fin 4) ∈ X₁.map Prod.fst → X₁ = X₂
  | [], [], _, _, _, _, _, h2 => by simp at h2
  | a₁ :: t₁, a₂ :: t₂, hmap, hv1, hv2, hc1, hc2, h2 => by
    have hfst : a₁.1 = a₂.1 := (List.cons.inj hmap).1
    by_cases ha2 : a₁.1 = 2
    · have ha12 : a₁ = a₂ := Prod.ext hfst
        (by rw [(hv1 a₁ (by simp)).1 ha2, (hv2 a₂ (by simp)).1 (hfst ▸ ha2)])
      subst ha12; congr 1
      exact eq_tail_of_adjTag_head (List.cons.inj hmap).2
        (fun p hp ↦ hv1 p (by simp [hp])) (fun p hp ↦ hv2 p (by simp [hp])) hc1 hc2
    · have ht2 : (2 : Fin 4) ∈ t₁.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h2; exact h2.resolve_left (Ne.symm ha2)
      have ht_eq := eq_of_adjTag (List.cons.inj hmap).2
        (fun p hp ↦ hv1 p (by simp [hp])) (fun p hp ↦ hv2 p (by simp [hp]))
        hc1.tail hc2.tail ht2
      subst ht_eq
      rcases @List.exists_cons_of_ne_nil _ t₁ (by intro h; rw [h] at ht2; simp at ht2) with
        ⟨q, s, hqs⟩
      rw [hqs] at hc1 hc2
      have ha12 : a₁ = a₂ := adjTag_unique_left (hv1 a₁ (by simp)) (hv2 a₂ (by simp))
        (List.isChain_cons_cons.mp hc1).1 (List.isChain_cons_cons.mp hc2).1 hfst
      subst ha12; rfl

private lemma not_ftf_of_false_true_append {A B C L₁ L₂ : List (Fin 4 × Bool)}
    {x₀ x₁ x₂ : Fin 4 × Bool} (hx₀ : x₀.2 = false) (hx₁ : x₁.2 = true) (hx₂ : x₂.2 = false)
    (hA : ∀ a ∈ A, a.2 = false) (hB : ∀ b ∈ B, b.2 = true) (hB_len : 2 ≤ B.length)
    (heq : L₁ ++ [x₀, x₁, x₂] ++ L₂ = A ++ B ++ C) : [x₀, x₁, x₂] <:+: C := by
  have heq' : L₁ ++ x₀ :: x₁ :: x₂ :: L₂ = A ++ (B ++ C) := by
    simpa [List.append_assoc] using heq
  have hL₁_ge : A.length ≤ L₁.length := by
    by_contra! hlt
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt1 | heq1
    · have h1 := congrArg (·[L₁.length + 1]?) heq'
      rw [List.getElem?_append_right (by omega), List.getElem?_append_left hlt1,
        show L₁.length + 1 - L₁.length = 1 by omega, List.getElem?_eq_getElem hlt1] at h1
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
      have hbad := congrArg Prod.snd h1
      rw [hx₁, hA _ (List.getElem_mem hlt1)] at hbad; exact absurd hbad (by decide)
    · have h2 := congrArg (·[L₁.length + 2]?) heq'
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega), show L₁.length + 2 - L₁.length = 2 by omega,
        show L₁.length + 2 - A.length = 1 by omega,
        List.getElem?_eq_getElem (by omega : 1 < B.length)] at h2
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
      have hbad := congrArg Prod.snd h2
      rw [hx₂, hB _ (List.getElem_mem (by omega : 1 < B.length))] at hbad
      exact absurd hbad (by decide)
  obtain ⟨M₁, hM₁⟩ := prefix_of_append_eq heq'.symm hL₁_ge
  have hmid : M₁ ++ x₀ :: x₁ :: x₂ :: L₂ = B ++ C :=
    List.append_cancel_left (by rwa [← hM₁, List.append_assoc] at heq')
  have hM₁_ge : B.length ≤ M₁.length := by
    by_contra! hlt
    have h0 := congrArg (·[M₁.length]?) hmid
    rw [List.getElem?_append_right le_rfl, List.getElem?_append_left hlt, Nat.sub_self,
      List.getElem?_eq_getElem hlt] at h0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    have hbad := congrArg Prod.snd h0
    rw [hx₀, hB _ (List.getElem_mem hlt)] at hbad; exact absurd hbad (by decide)
  obtain ⟨M₂, hM₂⟩ := prefix_of_append_eq hmid.symm hM₁_ge
  have hfin : B ++ (M₂ ++ [x₀, x₁, x₂] ++ L₂) = B ++ C := by
    simpa [← hM₂, List.append_assoc] using hmid
  exact ⟨M₂, L₂, List.append_cancel_left hfin⟩

private lemma no_ftf_evalVTagged (s : ℕ) (rs : List (List (Fin 4))) {x₀ x₁ x₂ : Fin 4 × Bool}
    (hx₀ : x₀.2 = false) (hx₁ : x₁.2 = true) (hx₂ : x₂.2 = false) :
    ¬ ([x₀, x₁, x₂] <:+: evalVTagged s rs) := by
  induction rs generalizing s with
  | nil => rintro ⟨_, _, h⟩; have := congrArg List.length h; simp [evalVTagged] at this
  | cons R rest ih =>
    rintro ⟨L₁, L₂, h⟩
    exact ih (s + 1) (not_ftf_of_false_true_append (A := R.map (·, false))
      (B := (wordT s).map (·, true)) (C := evalVTagged (s + 1) rest) hx₀ hx₁ hx₂
      (fun a ha ↦ by rw [List.mem_map] at ha; rcases ha with ⟨_, _, rfl⟩; rfl)
      (fun b hb ↦ by rw [List.mem_map] at hb; rcases hb with ⟨_, _, rfl⟩; rfl)
      (by rw [List.length_map]; exact le_trans (by decide) (length_wordT s).1)
      (by simpa [evalVTagged, List.append_assoc] using h))

private lemma split_filter_singleton_true {l : List (Fin 4 × Bool)} {q : Fin 4 × Bool}
    (h : l.filter Prod.snd = [q]) :
    ∃ A B, l = A ++ [q] ++ B ∧ (∀ a ∈ A, a.2 = false) ∧ (∀ b ∈ B, b.2 = false) := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    rw [List.filter_cons] at h; split_ifs at h with hx
    · obtain ⟨rfl, ht⟩ := List.cons.inj h
      exact ⟨[], t, rfl, by simp, fun b hb ↦ Bool.eq_false_iff.mpr fun hbt ↦ by
        simpa [ht] using List.mem_filter.mpr ⟨hb, hbt⟩⟩
    · obtain ⟨A, B, rfl, hA, hB⟩ := ih h
      exact ⟨x :: A, B, rfl, fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | ha' <;>
          [exact Bool.eq_false_of_not_eq_true hx; exact hA a ha'], hB⟩

private lemma not_two_three_squareStep_evalV {s : ℕ} {rs : List (List (Fin 4))}
    (hrs : ∀ R ∈ rs, (3 : Fin 4) ∉ R ∧ R.head? = some 2 ∧ R.getLast? = some 2)
    {u x v : List (Fin 4)} (hx2 : (2 : Fin 4) ∈ x) (hx3 : (3 : Fin 4) ∈ x)
    (heq : evalV s rs = u ++ x ++ x ++ v) : False := by
  rw [← map_fst_evalVTagged] at heq
  obtain ⟨UX₂, V, hsp1, h1, _⟩ := List.map_eq_append_iff.mp heq
  obtain ⟨UX₁, X₂, hsp2, h2, hX₂⟩ := List.map_eq_append_iff.mp h1
  obtain ⟨U', X₁, hsp3, _, hX₁⟩ := List.map_eq_append_iff.mp h2
  have hsp : evalVTagged s rs = U' ++ X₁ ++ X₂ ++ V := by
    rw [hsp1, hsp2, hsp3]
  have hVT := validTag_evalVTagged s hrs; have hCh := isChain_evalVTagged s hrs
  have hX₁_eq_X₂ : X₁ = X₂ := eq_of_adjTag (hX₁.trans hX₂.symm)
    (fun p hp ↦ hVT p (hsp ▸ by simp [hp])) (fun p hp ↦ hVT p (hsp ▸ by simp [hp]))
    (isChain_of_infix (A := U') (X := X₁) (B := X₂ ++ V) hCh
      (by rw [hsp]; simp [List.append_assoc]))
    (isChain_of_infix (A := U' ++ X₁) (X := X₂) (B := V) hCh
      (by rw [hsp]))
    (hX₁ ▸ hx2)
  subst hX₁_eq_X₂
  let t := (X₁.filter Prod.snd).map Prod.fst
  have ht_inf : t ++ t <:+: evalT s rs.length := by
    rw [← filter_snd_evalVTagged, hsp]
    exact ⟨(U'.filter Prod.snd).map Prod.fst, (V.filter Prod.snd).map Prod.fst,
      by simp [t, List.filter_append, List.map_append, List.append_assoc]⟩
  have h3_X₁ : (3, true) ∈ X₁ := by
    rcases List.mem_map.mp (hX₁ ▸ hx3) with ⟨p, hp, hp3⟩
    rwa [show p = (3, true) from Prod.ext hp3 ((hVT p (hsp ▸ by simp [hp])).2 hp3)] at hp
  have ht3 : (3 : Fin 4) ∈ t := List.mem_map.mpr ⟨(3, true), List.mem_filter.mpr ⟨h3_X₁, rfl⟩, rfl⟩
  have ht_ne : t ≠ [] := List.ne_nil_of_mem ht3
  have hrs_ne : rs.length ≠ 0 := fun h0 ↦ by
    have := ht_inf.length_le; rw [h0] at this; simp [evalT] at this; exact ht_ne (by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hrs_ne; rw [hm] at ht_inf
  let c := (evalT s (m + 1)).collapse
  have hc_sf : c.IsSquareFree := by
    rw [show c = (evalT s (m + 1)).collapse from rfl, collapse_evalT s m]
    exact isSquareFree_skelT s (m + 1)
  let ρ : Fin c.length → ℕ := fun i ↦
    (evalT s (m + 1)).runLengths[i.1]'(by rw [List.runLengths_length]; exact i.isLt)
  have hexp : List.expandRuns c ρ = evalT s (m + 1) := by
    simp [c, ρ]
  obtain ⟨idx, k, hk_pos, hrep⟩ := lemma_form_of_squares hc_sf
    (fun i ↦ List.one_le_of_mem_runLengths _ (List.getElem_mem _)) ht_ne (hexp ▸ ht_inf)
  have hc3 : c[idx] = 3 := by rw [hrep] at ht3; exact (List.mem_replicate.mp ht3).2.symm
  rw [hc3] at hrep
  have hk1 : k = 1 := by
    by_contra! hne
    have hrep3 : [3, 3, 3] <:+: t ++ t := by
      rw [hrep, ← List.replicate_add]
      exact ⟨[], List.replicate (k + k - 3) 3, by
        rw [List.nil_append, show ([3, 3, 3] : List (Fin 4)) = List.replicate 3 3 from rfl,
          ← List.replicate_add]; congr 1; omega⟩
    exact no_three_three_three_evalT s (m + 1) (hrep3.trans ht_inf)
  subst hk1; simp only [List.replicate_one] at hrep
  have hfilt_eq : X₁.filter Prod.snd = [(3, true)] := by
    rcases hfx : X₁.filter Prod.snd with _ | ⟨q, _ | ⟨q₂, _⟩⟩
    · simp [t, hfx] at hrep
    · have hq1 : q.1 = 3 := by simpa [t, hfx] using congrArg List.head? hrep
      have hq2 : q.2 = true := (List.mem_filter.mp (by rw [hfx]; simp)).2
      have hq_eq : q = (3, true) := Prod.ext hq1 hq2
      rw [hq_eq]
    · simp [t, hfx] at hrep
  obtain ⟨A, B, rfl, hA, hB⟩ := split_filter_singleton_true hfilt_eq
  have h2_X₁ : (2, false) ∈ A ++ [(3, true)] ++ B := by
    rcases List.mem_map.mp (hX₁ ▸ hx2) with ⟨p, hp, hp2⟩
    have hp_mem : p ∈ evalVTagged s rs :=
      hsp ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))
    rwa [show p = (2, false) from Prod.ext hp2 ((hVT p hp_mem).1 hp2)] at hp
  have hAB_ne : A ≠ [] ∨ B ≠ [] := by
    by_contra! hboth; rcases hboth with ⟨rfl, rfl⟩; simp at h2_X₁
  have hfull : evalVTagged s rs =
      (U' ++ A) ++ [(3, true)] ++ (B ++ A) ++ [(3, true)] ++ (B ++ V) := by
    rw [hsp]; simp [List.append_assoc]
  rcases eq_or_ne A [] with rfl | hA_ne
  · have hB_ne := hAB_ne.resolve_left (by simp)
    obtain ⟨b, Br, hBr⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hB_ne)
    have hB_snoc : B = Br.reverse ++ [b] := by
      simpa [List.reverse_cons] using congrArg List.reverse hBr
    obtain ⟨b₀, B₀, hB_cons⟩ := List.exists_cons_of_ne_nil hB_ne
    have hb : b.2 = false := hB b (hB_snoc ▸ by simp)
    have hb₀ : b₀.2 = false := hB b₀ (hB_cons ▸ by simp)
    refine no_ftf_evalVTagged s rs (x₁ := (3, true)) hb rfl hb₀
      ⟨U' ++ [(3, true)] ++ Br.reverse, B₀ ++ V, ?_⟩
    calc (U' ++ [(3, true)] ++ Br.reverse) ++ [b, (3, true), b₀] ++ (B₀ ++ V)
        = U' ++ [(3, true)] ++ (Br.reverse ++ [b]) ++ [(3, true)] ++ (b₀ :: B₀) ++ V := by
          simp [List.append_assoc]
      _ = (U' ++ []) ++ [(3, true)] ++ (B ++ []) ++ [(3, true)] ++ (B ++ V) := by
          rw [← hB_snoc, ← hB_cons]; simp [List.append_assoc]
      _ = evalVTagged s rs := hfull.symm
  · obtain ⟨a, Ar, hAr⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hA_ne)
    have hA_snoc : A = Ar.reverse ++ [a] := by
      simpa [List.reverse_cons] using congrArg List.reverse hAr
    have hBA_ne : B ++ A ≠ [] := by simp [hA_ne]
    obtain ⟨c, BA', hBA_cons⟩ := List.exists_cons_of_ne_nil hBA_ne
    have ha : a.2 = false := hA a (hA_snoc ▸ by simp)
    have hc : c.2 = false := by
      have hc_mem : c ∈ B ++ A := hBA_cons ▸ by simp
      rcases List.mem_append.mp hc_mem with hcB | hcA
      · exact hB c hcB
      · exact hA c hcA
    refine no_ftf_evalVTagged s rs (x₁ := (3, true)) ha rfl hc
      ⟨U' ++ Ar.reverse, BA' ++ [(3, true)] ++ (B ++ V), ?_⟩
    calc (U' ++ Ar.reverse) ++ [a, (3, true), c] ++ (BA' ++ [(3, true)] ++ (B ++ V))
        = (U' ++ (Ar.reverse ++ [a])) ++ [(3, true)] ++ (c :: BA') ++ [(3, true)] ++ (B ++ V) := by
          simp [List.append_assoc]
      _ = (U' ++ A) ++ [(3, true)] ++ (B ++ A) ++ [(3, true)] ++ (B ++ V) := by
          rw [← hA_snoc, ← hBA_cons]
      _ = evalVTagged s rs := hfull.symm

private def zipT (s : ℕ) : List (List (Fin 4)) → List (List (Fin 4) × List (Fin 4))
  | [] => [] | R :: rest => (R, wordT s) :: zipT (s + 1) rest

private lemma evalV_eq_evalPairs (s : ℕ) (rs : List (List (Fin 4))) :
    evalV s rs = evalPairs (zipT s rs) := by
  induction rs generalizing s with
  | nil => rw [evalV_nil, zipT, evalPairs_nil]
  | cons R rest ih => simp [evalV, zipT, evalPairs_cons, ih]

private lemma mem_zipT {s : ℕ} {rs : List (List (Fin 4))} {q : List (Fin 4) × List (Fin 4)}
    (hq : q ∈ zipT s rs) : ∃ R ∈ rs, ∃ k, q = (R, wordT k) := by
  induction rs generalizing s with
  | nil => simp [zipT] at hq
  | cons R rest ih =>
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨R, by simp, s, rfl⟩
    · obtain ⟨Q, hQ, k, rfl⟩ := ih hq'; exact ⟨Q, by simp [hQ], k, rfl⟩

private lemma split_zipT : ∀ {s : ℕ} {rs : List (List (Fin 4))}
    {ps₁ ps₂ : List (List (Fin 4) × List (Fin 4))} {q : List (Fin 4) × List (Fin 4)},
    zipT s rs = ps₁ ++ q :: ps₂ → ∃ rs₁ R rs₂, rs = rs₁ ++ R :: rs₂ ∧ ps₁ = zipT s rs₁ ∧
      q = (R, wordT (s + rs₁.length)) ∧ ps₂ = zipT (s + rs₁.length + 1) rs₂
  | _, [], _, _, _, h => by simp [zipT] at h
  | s, R :: rest, [], ps₂, q, h => by
    simp only [zipT, List.nil_append, List.cons.injEq] at h
    exact ⟨[], R, rest, rfl, rfl, h.1.symm, by simpa using h.2.symm⟩
  | s, R :: rest, p₁ :: ps₁', ps₂, q, h => by
    simp only [zipT, List.cons_append, List.cons.injEq] at h
    obtain ⟨rs₁, Q, rs₂, rfl, rfl, rfl, rfl⟩ := split_zipT h.2
    refine ⟨R :: rs₁, Q, rs₂, rfl, by simp [zipT, h.1], ?_, ?_⟩ <;>
      rw [show s + (R :: rs₁).length = s + 1 + rs₁.length by simp; omega]

private lemma evalV_append (s : ℕ) (rs₁ rs₂ : List (List (Fin 4))) :
    evalV s (rs₁ ++ rs₂) = evalV s rs₁ ++ evalV (s + rs₁.length) rs₂ := by
  induction rs₁ generalizing s with
  | nil => simp [evalV]
  | cons R rest ih =>
    simp [evalV, ih, show s + 1 + rest.length = s + (rest.length + 1) by omega, List.append_assoc]

private lemma squareStep_evalV {s : ℕ} {rs : List (List (Fin 4))}
    (hrs : ∀ R ∈ rs, (3 : Fin 4) ∉ R ∧ R.head? = some 2 ∧ R.getLast? = some 2)
    {w' : List (Fin 4)} (hstep : List.SquareStep (evalV s rs) w') :
    ∃ rs₁ R R' rs₂, rs = rs₁ ++ R :: rs₂ ∧ List.SquareStep R R' ∧
      w' = evalV s (rs₁ ++ R' :: rs₂) := by
  rcases hstep with ⟨u, x, v, hx_ne, hweq, rfl⟩
  by_cases h23 : (2 : Fin 4) ∈ x ∧ (3 : Fin 4) ∈ x
  · exact absurd hweq (not_two_three_squareStep_evalV hrs h23.1 h23.2)
  · have hnot23 : (2 : Fin 4) ∉ x ∨ (3 : Fin 4) ∉ x := by tauto
    rw [evalV_eq_evalPairs] at hweq
    obtain ⟨ps₁, q, ps₂, hps, hc⟩ := hnot23.elim
      (fun h2 ↦ split_evalPairs_of_two_not_mem (List.append_ne_nil_of_left_ne_nil hx_ne x)
        (by simpa [List.mem_append] using h2) (zipT s rs) (fun q hq ↦ by
          obtain ⟨R, hR, _, rfl⟩ := mem_zipT hq; exact ⟨(hrs R hR).2.1, (hrs R hR).2.2⟩)
        (by simpa [List.append_assoc] using hweq))
      (fun h3 ↦ split_evalPairs_of_three_not_mem (List.append_ne_nil_of_left_ne_nil hx_ne x)
        (by simpa [List.mem_append] using h3) (zipT s rs) (fun q hq ↦ by
          obtain ⟨R, hR, k, rfl⟩ := mem_zipT hq; exact ⟨head?_wordT k, getLast?_wordT k⟩)
        (by simpa [List.append_assoc] using hweq))
    obtain ⟨rs₁, R, rs₂, rfl, rfl, rfl, rfl⟩ := split_zipT hps
    rcases hc with ⟨u', v', hR, rfl, rfl⟩ | ⟨u', v', hT, _, _⟩
    · refine ⟨rs₁, R, u' ++ x ++ v', rs₂, rfl,
        ⟨u', x, v', hx_ne, by simpa [List.append_assoc] using hR, rfl⟩, ?_⟩
      simp [← evalV_eq_evalPairs, evalV_append, evalV, List.append_assoc]
    · exact absurd ⟨u', v', by simpa [List.append_assoc] using hT.symm⟩
        (isSquareFree_wordT (s + rs₁.length) x hx_ne)

private lemma preserve_of_squareReduces {R R' : List (Fin 4)}
    (hR : (3 : Fin 4) ∉ R ∧ R.head? = some 2 ∧ R.getLast? = some 2)
    (hred : List.SquareReduces R R') :
    (3 : Fin 4) ∉ R' ∧ R'.head? = some 2 ∧ R'.getLast? = some 2 :=
  ⟨fun h ↦ hR.1 ((hred.mem_iff 3).mp h), hred.head?.trans hR.2.1, hred.getLast?.trans hR.2.2⟩

private lemma forall₂_refl_squareReduces : ∀ rs : List (List (Fin 4)),
    List.Forall₂ List.SquareReduces rs rs
  | [] => .nil
  | _ :: t => .cons (.refl _) (forall₂_refl_squareReduces t)

private lemma forall₂_update_squareReduces :
    ∀ {rs rs' : List (List (Fin 4))}, List.Forall₂ List.SquareReduces rs rs' →
      ∀ {rs₁ rs₂ : List (List (Fin 4))} {R R' : List (Fin 4)},
        rs' = rs₁ ++ R :: rs₂ → List.SquareStep R R' →
        List.Forall₂ List.SquareReduces rs (rs₁ ++ R' :: rs₂)
  | [], [], .nil, _, _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, .cons hR hrest, [], _, _, _, h, hstep => by
    cases h; exact .cons (hR.tail hstep) hrest
  | _ :: _, _ :: _, .cons hP hrest, _ :: _, _, _, _, h, hstep => by
    cases h; exact .cons hP (forall₂_update_squareReduces hrest rfl hstep)

private lemma evalV_reduces {s : ℕ} {rs : List (List (Fin 4))}
    (hrs : ∀ R ∈ rs, (3 : Fin 4) ∉ R ∧ R.head? = some 2 ∧ R.getLast? = some 2)
    {w' : List (Fin 4)} (hred : List.SquareReduces (evalV s rs) w') :
    ∃ rs', List.Forall₂ List.SquareReduces rs rs' ∧ w' = evalV s rs' := by
  induction hred with
  | refl => exact ⟨rs, forall₂_refl_squareReduces rs, rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨rs', hfa, rfl⟩
    obtain ⟨hlen_eq, hget⟩ := List.forall₂_iff_get.mp hfa
    have hrs' : ∀ Q ∈ rs', (3 : Fin 4) ∉ Q ∧ Q.head? = some 2 ∧ Q.getLast? = some 2 := by
      intro Q hQ; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hQ
      exact preserve_of_squareReduces (hrs _ (List.getElem_mem (hlen_eq ▸ hi)))
        (hget i (hlen_eq ▸ hi) hi)
    obtain ⟨rs₁, R, R', rs₂, hrs_eq, hRstep, rfl⟩ := squareStep_evalV hrs' hstep
    exact ⟨rs₁ ++ R' :: rs₂, forall₂_update_squareReduces hfa hrs_eq hRstep, rfl⟩

private lemma evalV_reduces_of_forall₂ : ∀ {s : ℕ} {rs rs' : List (List (Fin 4))},
    List.Forall₂ List.SquareReduces rs rs' → List.SquareReduces (evalV s rs) (evalV s rs')
  | _, [], [], .nil => .refl _
  | s, _, _, .cons hR hrest => by
    simp only [evalV]; exact (hR.append_right (wordT s)).append (evalV_reduces_of_forall₂ hrest)

private lemma isSquareFree_evalV {s : ℕ} {rs : List (List (Fin 4))}
    (hrs : ∀ R ∈ rs, ((3 : Fin 4) ∉ R ∧ R.head? = some 2 ∧ R.getLast? = some 2) ∧ R.IsSquareFree) :
    (evalV s rs).IsSquareFree := by
  rw [← not_not (a := (evalV s rs).IsSquareFree), List.not_isSquareFree_iff_exists_squareStep]
  rintro ⟨w', hw'⟩
  obtain ⟨_, R, R', _, hrs_eq, hstep, _⟩ := squareStep_evalV (fun Q hQ ↦ (hrs Q hQ).1) hw'
  exact List.not_isSquareFree_of_squareStep hstep (hrs R (hrs_eq ▸ by simp)).2

private lemma evalV_inj : ∀ {s : ℕ} {rs₁ rs₂ : List (List (Fin 4))},
    rs₁.length = rs₂.length →
    (∀ R ∈ rs₁, (3 : Fin 4) ∉ R ∧ R.head? = some 2 ∧ R.getLast? = some 2) →
    (∀ R ∈ rs₂, (3 : Fin 4) ∉ R ∧ R.head? = some 2 ∧ R.getLast? = some 2) →
    evalV s rs₁ = evalV s rs₂ → rs₁ = rs₂
  | _, [], [], _, _, _, _ => rfl
  | s, R₁ :: t₁, R₂ :: t₂, hlen, h1, h2, heq => by
    simp only [evalV, List.append_assoc] at heq
    have hB1 : (wordT s ++ evalV (s + 1) t₁).head? = some 3 := by
      rw [List.head?_append_of_ne_nil _ (wordT_ne_nil s), head?_wordT]
    have hD1 : (wordT s ++ evalV (s + 1) t₂).head? = some 3 := by
      rw [List.head?_append_of_ne_nil _ (wordT_ne_nil s), head?_wordT]
    have hR : R₁ = R₂ :=
      eq_of_append_head?_eq (h1 R₁ (by simp)).1 (h2 R₂ (by simp)).1 hB1 hD1 heq
    subst hR
    have heq' : R₁ ++ (wordT s ++ evalV (s + 1) t₁) = R₁ ++ (wordT s ++ evalV (s + 1) t₂) := by
      simpa [List.append_assoc] using heq
    have htail : evalV (s + 1) t₁ = evalV (s + 1) t₂ :=
      List.append_cancel_left (List.append_cancel_left heq')
    congr 1; exact evalV_inj (by simpa using hlen)
      (fun Q hQ ↦ h1 Q (by simp [hQ])) (fun Q hQ ↦ h2 Q (by simp [hQ])) htail

/-- Iterated block construction `V_j = U T_0 U T_1 ... U T_{j-1}` used in the exponential lower
bound for `Fin 4`. -/
def wordV (U : List (Fin 4)) (j : ℕ) : List (Fin 4) := evalV 0 (List.replicate j U)

/-- Definitional unfolding of `wordV`. -/
lemma wordV_def (U : List (Fin 4)) (j : ℕ) : wordV U j = evalV 0 (List.replicate j U) := rfl

private lemma length_evalV (s : ℕ) (rs : List (List (Fin 4))) {Ulen : ℕ}
    (hU : ∀ R ∈ rs, R.length = Ulen) : (evalV s rs).length ≤ rs.length * (Ulen + 5) := by
  induction rs generalizing s with
  | nil => simp [evalV]
  | cons R rest ih =>
    have hT := (length_wordT s).2; have hR := hU R (by simp)
    have hrest := ih (s + 1) fun Q hQ ↦ hU Q (by simp [hQ])
    simp only [evalV, List.length_append, List.length_cons, Nat.succ_mul]; omega

private lemma length_evalV_ge (s : ℕ) (rs : List (List (Fin 4))) :
    3 * rs.length ≤ (evalV s rs).length := by
  induction rs generalizing s with
  | nil => simp [evalV]
  | cons R rest ih =>
    have hT := (length_wordT s).1; have := ih (s + 1)
    simp only [evalV, List.length_append, List.length_cons]; omega

/-- Upper bound on the length of `wordV U j`: `|V_j| ≤ j * (|U| + 5)`. -/
theorem length_wordV_le (U : List (Fin 4)) (j : ℕ) : (wordV U j).length ≤ j * (U.length + 5) := by
  simpa [wordV, List.length_replicate] using
    length_evalV 0 (List.replicate j U) fun R hR ↦ by rw [List.mem_replicate.mp hR |>.2]

private lemma infix_evalV_of_mem : ∀ {s : ℕ} {rs : List (List (Fin 4))} {R : List (Fin 4)},
    R ∈ rs → R <:+: evalV s rs
  | _, [], _, hR => by simp at hR
  | s, Q :: rest, R, hR => by
    rcases List.mem_cons.mp hR with rfl | hR'
    · exact ⟨[], wordT s ++ evalV (s + 1) rest, by simp [evalV, List.append_assoc]⟩
    · exact (infix_evalV_of_mem (s := s + 1) hR').trans
        ⟨Q ++ wordT s, [], by simp [evalV, List.append_assoc]⟩

/-- Exact number of square-free reducts of `wordV U j`: `r(wordV U j) = r(U)^j`. -/
theorem squareReductCount_wordV {U : List (Fin 4)} (hU3 : (3 : Fin 4) ∉ U)
    (hUh : U.head? = some 2) (hUl : U.getLast? = some 2) (j : ℕ) :
    (wordV U j).squareReductCount = U.squareReductCount ^ j := by
  let S := U.squareReductFinset
  let g : (Fin j → S) → List (Fin 4) := fun f ↦ evalV 0 (List.ofFn fun i ↦ (f i).1)
  have hS_prop : ∀ R : S, ((3 : Fin 4) ∉ R.1 ∧ R.1.head? = some 2 ∧ R.1.getLast? = some 2) ∧
      R.1.IsSquareFree := fun R ↦ by
    have hmem : R.1 ∈ U.squareReducts := List.mem_squareReductFinset_iff.mp R.2
    rw [List.mem_squareReducts_iff] at hmem
    exact ⟨preserve_of_squareReduces ⟨hU3, hUh, hUl⟩ hmem.1, hmem.2⟩
  have hUprop : ∀ R ∈ List.replicate j U,
      (3 : Fin 4) ∉ R ∧ R.head? = some 2 ∧ R.getLast? = some 2 :=
    fun R hR ↦ by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hR; exact ⟨hU3, hUh, hUl⟩
  have hrange : (wordV U j).squareReducts = Set.range g := by
    ext w; rw [List.mem_squareReducts_iff, Set.mem_range]
    constructor
    · rintro ⟨hred, hsf⟩
      rw [wordV] at hred
      obtain ⟨rs', hfa, rfl⟩ := evalV_reduces hUprop hred
      have hlen : rs'.length = j := by simpa [List.length_replicate] using hfa.length_eq.symm
      obtain ⟨_, hfa_get⟩ := List.forall₂_iff_get.mp hfa
      have hrs'_mem : ∀ i : Fin j, rs'[i.1]'(by omega) ∈ S := fun i ↦ by
        rw [List.mem_squareReductFinset_iff]
        have hred_i : List.SquareReduces U (rs'[i.1]'(by omega)) := by
          have h1 := hfa_get i.1 (by simp [i.2]) (by omega)
          simpa [List.get_eq_getElem] using h1
        exact ⟨hred_i, hsf.of_infix (infix_evalV_of_mem (List.getElem_mem (by omega)))⟩
      refine ⟨fun i ↦ ⟨rs'[i.1]'(by omega), hrs'_mem i⟩, ?_⟩
      dsimp only [g]; congr 1
      exact List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
        simp only [List.getElem_ofFn]
    · rintro ⟨f, rfl⟩
      refine ⟨?_, isSquareFree_evalV fun R hR ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hR; exact hS_prop (f i)⟩
      rw [wordV]
      refine evalV_reduces_of_forall₂ (List.forall₂_iff_get.mpr ⟨by simp, fun i hi _ ↦ ?_⟩)
      simp only [List.get_eq_getElem, List.getElem_replicate, List.getElem_ofFn]
      exact (List.mem_squareReductFinset_iff.mp (f ⟨i, by simpa using hi⟩).2).1
  have hginj : Function.Injective g := fun f₁ f₂ heq ↦ by
    have hrs := evalV_inj (by simp)
      (fun R hR ↦ by obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hR; exact (hS_prop (f₁ i)).1)
      (fun R hR ↦ by obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hR; exact (hS_prop (f₂ i)).1) heq
    funext i; exact Subtype.ext (congrFun (List.ofFn_injective hrs) i)
  rw [List.squareReductCount_def, hrange, ← Set.image_univ, hginj.injOn.ncard_image,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, List.card_squareReductFinset]

/-- Exponential lower bound for `Fin 4`: for any `U` over `{0, 1, 2}` starting and ending with `2`,
there exists `c > 0` such that `c * (r(U) ^ (1 / (|U| + 5))) ^ n ≤ f_4(n)` for all `n`. -/
theorem theorem_four_letters_exponential {U : List (Fin 4)} (hU3 : (3 : Fin 4) ∉ U)
    (hUh : U.head? = some 2) (hUl : U.getLast? = some 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c * (((U.squareReductCount : ℝ) ^ (1 / ((U.length : ℝ) + 5)))) ^ n ≤
        (List.maxSquareReductCount 4 n : ℝ) := by
  let L : ℝ := (U.length : ℝ) + 5
  let r : ℝ := U.squareReductCount
  let α : ℝ := r ^ (1 / L)
  have hr1 : 1 ≤ r := by
    have hpos : 1 ≤ U.squareReductCount := Nat.succ_le_of_lt (List.squareReductCount_pos U)
    have hcast : (1 : ℝ) ≤ (U.squareReductCount : ℝ) := by exact_mod_cast hpos
    exact hcast
  have hLpos : 0 < L := by positivity
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by linarith) _
  have hα_ge1 : 1 ≤ α := Real.one_le_rpow hr1 (by positivity)
  refine ⟨α ^ (-L), Real.rpow_pos_of_pos hα_pos _, fun n ↦ ?_⟩
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun j ↦ (wordV U j).length ≤ n
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), by simp [wordV]⟩
  let j := S.max' ⟨0, h0S⟩
  have hj_le : (wordV U j).length ≤ n := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
  have hj_lt : n < (wordV U (j + 1)).length := by
    by_contra! hle
    have hj_ge : j + 1 ≤ (wordV U (j + 1)).length := by
      have := length_evalV_ge 0 (List.replicate (j + 1) U); simp [wordV] at this ⊢; omega
    exact absurd (S.le_max' (j + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)) (by omega)
  have hn_bound : (n : ℝ) ≤ ((j : ℝ) + 1) * L := by
    have h1 : n ≤ (j + 1) * (U.length + 5) :=
      (lt_of_lt_of_le hj_lt (length_wordV_le U (j + 1))).le
    have h2 : (n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((U.length + 5 : ℕ) : ℝ) := by exact_mod_cast h1
    simpa [L, Nat.cast_add] using h2
  calc α ^ (-L) * α ^ n
      = α ^ (-L) * α ^ (n : ℝ) := by rw [Real.rpow_natCast]
    _ = α ^ ((n : ℝ) - L) := by rw [← Real.rpow_add hα_pos, neg_add_eq_sub]
    _ ≤ α ^ ((j : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le hα_ge1 (by linarith)
    _ = r ^ ((1 / L) * ((j : ℝ) * L)) := by rw [← Real.rpow_mul (by linarith)]
    _ = r ^ (j : ℝ) := by congr 1; field_simp
    _ = ((wordV U j).squareReductCount : ℝ) := by
      rw [Real.rpow_natCast, squareReductCount_wordV hU3 hUh hUl j]; push_cast; rfl
    _ ≤ (List.maxSquareReductCount 4 (wordV U j).length : ℝ) := by
      exact_mod_cast List.squareReductCount_le_maxSquareReductCount (rfl : (wordV U j).length = _)
    _ ≤ (List.maxSquareReductCount 4 n : ℝ) := by
      exact_mod_cast List.maxSquareReductCount_mono (by decide : 0 < 4) hj_le

/-- Explicit length-`14` witness `U_4 = xabaxababxbabx` giving growth base `4^(1/19)`. -/
def wordU4 : List (Fin 4) := [2, 0, 1, 0, 2, 0, 1, 0, 1, 2, 1, 0, 1, 2]

/-- Definitional unfolding of `wordU4`. -/
lemma wordU4_def : wordU4 = [2, 0, 1, 0, 2, 0, 1, 0, 1, 2, 1, 0, 1, 2] := rfl

/-- `wordU4` has length `14`. -/
theorem wordU4_length_eq : wordU4.length = 14 := rfl

private def nodesU4 : List (List (Fin 4)) :=
  [ wordU4,
    [2, 0, 1, 0, 1, 2, 1, 0, 1, 2],
    [2, 0, 1, 0, 2, 0, 1, 0, 1, 2],
    [2, 0, 1, 0, 1, 2],
    [2, 0, 1, 2],
    [2, 0, 1, 2, 1, 0, 1, 2],
    [2, 0, 1, 0, 2, 0, 1, 2],
    [2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2] ]

private lemma nodesU4_closed :
    ∀ w ∈ nodesU4, ∀ w' ∈ w.squareStepList, w' ∈ nodesU4 := by decide

private lemma mem_nodesU4_of_squareReduces {r : List (Fin 4)}
    (h : wordU4.SquareReduces r) : r ∈ nodesU4 := by
  induction h with
  | refl => simp [nodesU4]
  | tail _ hs ih => exact nodesU4_closed _ ih _ (List.mem_squareStepList_iff.mpr hs)

/-- `wordU4` has exactly `4` distinct square-free reducts. -/
theorem wordU4_squareReductCount_eq : wordU4.squareReductCount = 4 := by
  let m₁ : List (Fin 4) := [2, 0, 1, 0, 1, 2, 1, 0, 1, 2]
  let m₂ : List (Fin 4) := [2, 0, 1, 0, 2, 0, 1, 0, 1, 2]
  let m₃ : List (Fin 4) := [2, 0, 1, 0, 1, 2]
  let r₁ : List (Fin 4) := [2, 0, 1, 2]
  let r₂ : List (Fin 4) := [2, 0, 1, 2, 1, 0, 1, 2]
  let r₃ : List (Fin 4) := [2, 0, 1, 0, 2, 0, 1, 2]
  let r₄ : List (Fin 4) := [2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2]
  have h1 : wordU4.SquareReduces r₁ :=
    (List.SquareReduces.single (w' := m₁) (List.mem_squareStepList_iff.mp (by decide))).trans
      ((List.SquareReduces.single (w' := m₃) (List.mem_squareStepList_iff.mp (by decide))).trans
        (List.SquareReduces.single (w' := r₁) (List.mem_squareStepList_iff.mp (by decide))))
  have h2 : wordU4.SquareReduces r₂ :=
    (List.SquareReduces.single (w' := m₁) (List.mem_squareStepList_iff.mp (by decide))).trans
      (List.SquareReduces.single (w' := r₂) (List.mem_squareStepList_iff.mp (by decide)))
  have h3 : wordU4.SquareReduces r₃ :=
    (List.SquareReduces.single (w' := m₂) (List.mem_squareStepList_iff.mp (by decide))).trans
      (List.SquareReduces.single (w' := r₃) (List.mem_squareStepList_iff.mp (by decide)))
  have h4 : wordU4.SquareReduces r₄ :=
    List.SquareReduces.single (w' := r₄) (List.mem_squareStepList_iff.mp (by decide))
  have hsf : r₁.IsSquareFree ∧ r₂.IsSquareFree ∧ r₃.IsSquareFree ∧ r₄.IsSquareFree := by decide
  have hnsf : ¬ wordU4.IsSquareFree ∧ ¬ m₁.IsSquareFree ∧
      ¬ m₂.IsSquareFree ∧ ¬ m₃.IsSquareFree := by decide
  have hset : wordU4.squareReducts = (({r₁, r₂, r₃, r₄} : Finset (List (Fin 4))) : Set _) := by
    ext w; rw [List.mem_squareReducts_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hred, hwsf⟩
      have hmem := mem_nodesU4_of_squareReduces hred
      simp only [nodesU4, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hwsf hnsf.1
      · exact absurd hwsf hnsf.2.1
      · exact absurd hwsf hnsf.2.2.1
      · exact absurd hwsf hnsf.2.2.2
      · simp [r₁]
      · simp [r₂]
      · simp [r₃]
      · simp [r₄]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨h1, hsf.1⟩
      · exact ⟨h2, hsf.2.1⟩
      · exact ⟨h3, hsf.2.2.1⟩
      · exact ⟨h4, hsf.2.2.2⟩
  rw [List.squareReductCount_def, hset, Set.ncard_coe_finset]
  decide

/-- Concrete exponential lower bound `f_4(n) ≥ c * (4^(1/19))^n`. -/
theorem wordU4_exponential_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c * ((4 : ℝ) ^ ((1 : ℝ) / 19)) ^ n ≤ (List.maxSquareReductCount 4 n : ℝ) := by
  simpa [wordU4_length_eq, wordU4_squareReductCount_eq, show (14 : ℝ) + 5 = 19 by norm_num] using
    theorem_four_letters_exponential (U := wordU4) (by decide) rfl rfl

end ExponentialGrowthFourLetters

end Papers.arxiv_2011_12822
