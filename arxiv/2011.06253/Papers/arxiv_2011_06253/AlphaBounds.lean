module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Precise estimation on the
   order of local testability of deterministic finite automaton", arXiv:2011.06253,
   https://arxiv.org/abs/2011.06253. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06253.KMM
import Mathlib.Data.Nat.Find

/-!
# Path Bounds on `ΓΓ`: Lemmas 3.2–3.6

This module formalizes Lemmas 3.2 through 3.6 of Section 3 of A. N. Trahtman,
*"Precise estimation on the order of local testability of deterministic finite automaton"*
(`arXiv:2011.06253`, LNCS 1436, 1998):

* Word-lifting helpers (`semigpWord`, `evalFrom_eq_listProd_ofSymbol`,
  `evalFrom_listProd_semigpWord`, `evalFrom_prefix_isSome`).
* `lemma_3_2_path` and `lemma_3_2_alpha` (**Lemma 3.2**, `main.tex:288-301`): violation of `α_r`
  forces a simple path of length `m * r + p` on `ΓΓ`; absence of simple paths of length `k - 1`
  implies all identities `α_r` for `k`-testability.
* `lemma_3_3` and `lemma_3_3_automaton` (**Lemma 3.3**, `main.tex:349-356`): an `r`-periodic path
  of length `k + r - 1` refutes `α_r` and `k`-testability.
* `lemma_3_4` and `lemma_3_4_automaton` (**Lemma 3.4**, `main.tex:373-383`): an `SCC`-restricted
  path of length `k - 1` refutes `β` and `k`-testability.
* `lemma_3_5` (**Lemma 3.5**, `main.tex:429-437`): on an `SCC`-semirestricted path, all second
  components lie in one `SCC` of `Γ`, and the path is strongly simple.
* `lemma_3_6` and `lemma_3_6_automaton` (**Lemma 3.6**, `main.tex:453-463`): an
  `SCC`-semirestricted path of length `k - 1` refutes `β` and `k`-testability.
-/

public section

universe u v

namespace Papers.arxiv_2011_06253

variable {α : Type u} {Q : Type v}

/-! ## Word Lifting and Semigroup Helpers -/

/-- Choose a nonempty input word representing an element `s` of the transition semigroup. -/
noncomputable def semigpWord {A : PartialDFA α Q}
    (s : PartialDFA.TransitionSemigroup A) : List α :=
  freeWordToList s.mem.choose

theorem semigpWord_ne_nil {A : PartialDFA α Q}
    (s : PartialDFA.TransitionSemigroup A) : semigpWord s ≠ [] :=
  freeWordToList_ne_nil _

theorem evalFrom_semigpWord {A : PartialDFA α Q}
    (s : PartialDFA.TransitionSemigroup A) (q : Q) :
    A.evalFrom q (semigpWord s) = s.toFun q := by
  have h := congrFun s.mem.choose_spec q
  rw [A.action_apply] at h
  exact h

/-- Product of `ofSymbol A` over a nonempty list of letters evaluates identically to `evalFrom`. -/
theorem evalFrom_eq_listProd_ofSymbol {A : PartialDFA α Q} (w : List α) (hw : w ≠ []) (q : Q) :
    (listProd (w.map (PartialDFA.TransitionSemigroup.ofSymbol A)) (by simpa using hw)).toFun q =
      A.evalFrom q w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a t =>
    induction t generalizing a q with
    | nil => simp
    | cons b t ih =>
      simp only [List.map_cons, listProd_cons_cons, PartialDFA.TransitionSemigroup.mul_toFun,
        PartialDFA.TransitionSemigroup.ofSymbol_toFun, PartialDFA.evalFrom_cons]
      cases A.step q a with
      | none => rfl
      | some q' =>
        simpa only [Option.bind_some, List.map_cons, PartialDFA.evalFrom_cons] using
          ih q' b (List.cons_ne_nil b t)

theorem evalFrom_mulList_semigpWord {A : PartialDFA α Q}
    (x : PartialDFA.TransitionSemigroup A) (xs : List (PartialDFA.TransitionSemigroup A)) (q : Q) :
    A.evalFrom q (semigpWord x ++ (xs.map semigpWord).flatten) = (mulList x xs).toFun q := by
  induction xs generalizing x q with
  | nil =>
    simp [evalFrom_semigpWord]
  | cons a t ih =>
    rw [List.map_cons, List.flatten_cons, ← List.append_assoc, mulList_cons]
    have h1 := ih (x * a) q
    rw [A.evalFrom_append, evalFrom_semigpWord] at h1
    rw [A.evalFrom_append, A.evalFrom_append, evalFrom_semigpWord]
    have hbind : ((x.toFun q).bind fun q' => A.evalFrom q' (semigpWord a)) = (x * a).toFun q := by
      simp only [evalFrom_semigpWord]
      exact (PartialDFA.TransitionSemigroup.mul_toFun x a q).symm
    rw [hbind]
    exact h1

theorem evalFrom_listProd_semigpWord {A : PartialDFA α Q}
    (xs : List (PartialDFA.TransitionSemigroup A)) (hxs : xs ≠ []) (q : Q) :
    A.evalFrom q ((xs.map semigpWord).flatten) = (listProd xs hxs).toFun q := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons a t =>
    rw [List.map_cons, List.flatten_cons, listProd_cons_eq_mulList]
    exact evalFrom_mulList_semigpWord a t q

theorem evalFrom_replicate_semigpWord {A : PartialDFA α Q}
    (w : List α) (s : PartialDFA.TransitionSemigroup A)
    (hw : ∀ q, A.evalFrom q w = s.toFun q) (n : ℕ) (q : Q) :
    A.evalFrom q (List.replicate (n + 1) w).flatten = (powSucc s n).toFun q := by
  induction n generalizing q with
  | zero =>
    simp [powSucc_zero, hw]
  | succ n ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, A.evalFrom_append, ih, powSucc_succ,
      PartialDFA.TransitionSemigroup.mul_toFun]
    cases (powSucc s n).toFun q with
    | none => rfl
    | some q' => exact hw q'

theorem length_flatten_semigpWord {A : PartialDFA α Q}
    (xs : List (PartialDFA.TransitionSemigroup A)) :
    xs.length ≤ (xs.map semigpWord).flatten.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append]
    have hpos : 1 ≤ (semigpWord a).length := List.length_pos_of_ne_nil (semigpWord_ne_nil a)
    omega

theorem evalFrom_prefix_isSome {A : PartialDFA α Q} {q r : Q} {w : List α}
    (hw : A.evalFrom q w = some r) (i : ℕ) :
    ∃ p : Q, A.evalFrom q (w.take i) = some p ∧ A.evalFrom p (w.drop i) = some r := by
  have hsplit : w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
  rw [hsplit, A.evalFrom_append] at hw
  cases h1 : A.evalFrom q (w.take i) with
  | none => rw [h1, Option.bind_none] at hw; cases hw
  | some p =>
    rw [h1, Option.bind_some] at hw
    exact ⟨p, rfl, hw⟩

/-! ## Lemma 3.2: Simple Path from Non-Validity of `α_r` -/

private theorem replicate_drop_periodic {w : List α} {M N : ℕ} (hMN : M ≤ N) (i : ℕ)
    (hi : i + w.length ≤ M * w.length) :
    ((List.replicate N w).flatten.drop (i + w.length)).take (M * w.length - (i + w.length)) =
      ((List.replicate N w).flatten.drop i).take (M * w.length - (i + w.length)) := by
  have hlen_rep : ∀ k : ℕ, (List.replicate k w).flatten.length = k * w.length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
  by_cases hw0 : w.length = 0
  · simp [hw0] at hi ⊢
  · have hwpos : 0 < w.length := Nat.pos_of_ne_zero hw0
    have hget : ∀ (k j : ℕ) (hj : j < (List.replicate k w).flatten.length),
        (List.replicate k w).flatten[j]'hj = w[j % w.length]'(Nat.mod_lt _ hwpos) := by
      intro k
      induction k with
      | zero => intro j hj; simp at hj
      | succ k ih =>
        intro j hj
        simp only [List.replicate_succ, List.flatten_cons]
        by_cases hlt : j < w.length
        · rw [List.getElem_append_left hlt]
          congr 1
          exact (Nat.mod_eq_of_lt hlt).symm
        · push Not at hlt
          rw [List.getElem_append_right hlt]
          have hsub : j - w.length < (List.replicate k w).flatten.length := by
            simp only [List.replicate_succ, List.flatten_cons, List.length_append] at hj
            omega
          rw [ih (j - w.length) hsub]
          congr 1
          have h1 : j = (j - w.length) + w.length := (Nat.sub_add_cancel hlt).symm
          conv_rhs => rw [h1, Nat.add_mod_right]
    have hN : M * w.length ≤ (List.replicate N w).flatten.length := by
      rw [hlen_rep]
      exact Nat.mul_le_mul_right w.length hMN
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]
      omega
    · intro t ht1 ht2
      simp only [List.getElem_take, List.getElem_drop]
      rw [hget N, hget N]
      congr 1
      have h1 : i + w.length + t = (i + t) + w.length := by omega
      rw [h1, Nat.add_mod_right]

private theorem replicate_take_add_period {w : List α} {N i t : ℕ}
    (hi : i + w.length + t ≤ N * w.length) :
    (List.replicate N w).flatten.take (i + w.length + t) =
      (List.replicate N w).flatten.take (i + w.length) ++
        ((List.replicate N w).flatten.drop i).take t := by
  have h1 : (List.replicate N w).flatten.take (i + w.length + t) =
      (List.replicate N w).flatten.take (i + w.length) ++
        ((List.replicate N w).flatten.drop (i + w.length)).take t :=
    List.take_add
  rw [h1]
  congr 1
  have hM : i + w.length ≤ N * w.length := by omega
  have hper := replicate_drop_periodic (w := w) (M := N) (N := N) le_rfl i hM
  have htake := congrArg (List.take t) hper
  rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at htake
  exact htake

/-- **Lemma 3.2 (path existence, `main.tex:288-296`)**: under `SatisfiesKMM A`, if
`(a_1 ⋯ a_r)^{m+1} a_1 ⋯ a_p ≠ (a_1 ⋯ a_r)^{m+2} a_1 ⋯ a_p` in `TransitionSemigroup A` for
`r ≥ 1` and `p < r`, then `ΓΓ` contains a simple path of length `m * r + p`. -/
theorem lemma_3_2_path_of_satisfiesKMM {A : PartialDFA α Q} (hkmm : SatisfiesKMM A)
    {r m p : ℕ} (hr : 1 ≤ r) (hp : p < r)
    (xs : List (PartialDFA.TransitionSemigroup A)) (hxs : xs ≠ []) (hlen : xs.length = r)
    (hne : mulList (powSucc (listProd xs hxs) m) (xs.take p) ≠
      mulList (powSucc (listProd xs hxs) (m + 1)) (xs.take p)) :
    ∃ Φ : PartialDFA.TwoTuplePath A, Φ.IsSimplePath ∧ Φ.length = m * r + p := by
  classical
  have hkmm' := satisfiesKMM_iff.mp hkmm
  have hex_q : ∃ q : Q,
      (mulList (powSucc (listProd xs hxs) m) (xs.take p)).toFun q ≠
        (mulList (powSucc (listProd xs hxs) (m + 1)) (xs.take p)).toFun q := by
    by_contra hall
    push Not at hall
    exact hne (PartialDFA.TransitionSemigroup.ext (funext hall))
  obtain ⟨q, hq_ne⟩ := hex_q
  let w : List α := (xs.map semigpWord).flatten
  let wp : List α := ((xs.take p).map semigpWord).flatten
  let R := w.length
  let P := wp.length
  let W := listProd xs hxs
  have hW_eval : ∀ x : Q, A.evalFrom x w = W.toFun x := evalFrom_listProd_semigpWord xs hxs
  have hR_ge : r ≤ R := by rw [← hlen]; exact length_flatten_semigpWord xs
  have hR_pos : 0 < R := by omega
  have hP_ge : p ≤ P := by
    have htp : (xs.take p).length = p := List.length_take_of_le (by omega)
    rw [← htp]; exact length_flatten_semigpWord (xs.take p)
  have hwp_pref : wp <+: w := by
    refine ⟨((xs.drop p).map semigpWord).flatten, ?_⟩
    rw [← List.flatten_append, ← List.map_append, List.take_append_drop]
  have hP_le : P ≤ R := hwp_pref.length_le
  have heval_rep_wp : ∀ (n : ℕ) (x : Q),
      A.evalFrom x ((List.replicate (n + 1) w).flatten ++ wp) =
        (mulList (powSucc W n) (xs.take p)).toFun x := by
    intro n x
    rw [A.evalFrom_append, evalFrom_replicate_semigpWord w W hW_eval n x]
    cases htp : xs.take p with
    | nil =>
      have hwp0 : wp = [] := by simp [wp, htp]
      rw [hwp0, mulList_nil]
      cases hval : (powSucc W n).toFun x <;> simp
    | cons a t =>
      have hne_tp : xs.take p ≠ [] := by rw [htp]; exact List.cons_ne_nil _ _
      rw [mulList_eq_mul_listProd (powSucc W n) (a :: t) (List.cons_ne_nil a t),
        PartialDFA.TransitionSemigroup.mul_toFun]
      cases (powSucc W n).toFun x with
      | none => rfl
      | some x' =>
        have h1 := evalFrom_listProd_semigpWord (xs.take p) hne_tp x'
        have h2 := listProd_congr htp hne_tp (List.cons_ne_nil a t)
        rw [h2] at h1
        exact h1
  have hlen_rep : ∀ k : ℕ, (List.replicate k w).flatten.length = k * R := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm, R]
  have hlhs_some : ∃ u : Q, A.evalFrom q ((List.replicate (m + 1) w).flatten ++ wp) = some u := by
    rw [← heval_rep_wp m q, ← heval_rep_wp (m + 1) q] at hq_ne
    cases h1 : A.evalFrom q ((List.replicate (m + 1) w).flatten ++ wp) with
    | some u => exact ⟨u, rfl⟩
    | none =>
      exfalso
      have hpref : (List.replicate (m + 1) w).flatten ++ wp <+:
          (List.replicate (m + 2) w).flatten ++ wp := by
        rcases hwp_pref with ⟨w', hw'⟩
        refine ⟨w' ++ wp, ?_⟩
        calc
          (List.replicate (m + 1) w).flatten ++ wp ++ (w' ++ wp)
              = (List.replicate (m + 1) w).flatten ++ (wp ++ w') ++ wp := by
                simp [List.append_assoc]
          _ = (List.replicate (m + 1) w).flatten ++ w ++ wp := by rw [hw']
          _ = (List.replicate (m + 2) w).flatten ++ wp := by
                simp [List.replicate_succ', List.flatten_append]
      rcases hpref with ⟨z, hz⟩
      have h2 : A.evalFrom q ((List.replicate (m + 2) w).flatten ++ wp) = none := by
        rw [← hz, A.evalFrom_append, h1, Option.bind_none]
      exact hq_ne (h1.trans h2.symm)
  let N₀ := m + 3
  let bigW := (List.replicate N₀ w).flatten
  have hbigW_len : bigW.length = N₀ * R := hlen_rep N₀
  have hN₀_R : N₀ * R = (m + 1) * R + R + R := by
    simp only [N₀, Nat.add_mul, Nat.one_mul]; omega
  have hN₀_w : N₀ * w.length = (m + 1) * R + R + R := hN₀_R
  have hrep_pref_big : ∀ k ≤ m + 2,
      (List.replicate k w).flatten ++ wp = bigW.take (k * R + P) := by
    intro k hk
    rcases hwp_pref with ⟨w', hw'⟩
    have hfull : (List.replicate k w).flatten ++ wp ++
        (w' ++ (List.replicate (N₀ - (k + 1)) w).flatten) = bigW := by
      have hk1 : k + 1 + (N₀ - (k + 1)) = N₀ := by omega
      calc
        (List.replicate k w).flatten ++ wp ++ (w' ++ (List.replicate (N₀ - (k + 1)) w).flatten)
            = (List.replicate k w).flatten ++ (wp ++ w') ++
                (List.replicate (N₀ - (k + 1)) w).flatten := by simp [List.append_assoc]
        _ = (List.replicate k w).flatten ++ w ++
              (List.replicate (N₀ - (k + 1)) w).flatten := by rw [hw']
        _ = (List.replicate (k + 1) w).flatten ++
              (List.replicate (N₀ - (k + 1)) w).flatten := by
                simp [List.replicate_succ', List.flatten_append]
        _ = (List.replicate (k + 1 + (N₀ - (k + 1))) w).flatten := by
              rw [← List.flatten_append, ← List.replicate_add]
        _ = bigW := by rw [hk1]
    have hlen_lp : ((List.replicate k w).flatten ++ wp).length = k * R + P := by
      rw [List.length_append, hlen_rep]
    rw [← hfull, List.take_left' hlen_lp]
  have hne_big : A.evalFrom q (bigW.take ((m + 1) * R + P)) ≠
      A.evalFrom q (bigW.take ((m + 2) * R + P)) := by
    rw [← hrep_pref_big (m + 1) (by omega), ← hrep_pref_big (m + 2) (by omega),
      heval_rep_wp m, heval_rep_wp (m + 1)]
    exact hq_ne
  have hdistinct : ∀ i ≤ (m + 1) * R + P,
      A.evalFrom q (bigW.take i) ≠ A.evalFrom q (bigW.take (i + R)) := by
    intro i hi heq
    let t := (m + 1) * R + P - i
    have hsplit1 : bigW.take ((m + 1) * R + P) = bigW.take i ++ (bigW.drop i).take t := by
      have h1 : (m + 1) * R + P = i + t := by omega
      rw [h1, List.take_add]
    have hsplit2 : bigW.take ((m + 2) * R + P) = bigW.take (i + R) ++ (bigW.drop i).take t := by
      have hm2 : (m + 2) * R = (m + 1) * R + R := by simp only [Nat.add_mul, Nat.one_mul]; omega
      have h1 : (m + 2) * R + P = i + R + t := by omega
      rw [h1]
      exact replicate_take_add_period (w := w) (N := N₀) (i := i) (t := t) (by omega)
    apply hne_big
    rw [hsplit1, hsplit2, A.evalFrom_append, A.evalFrom_append, heq]
  have hsplit_R_all : ∀ i ≤ (m + 1) * R + P, bigW.take (i + R) = bigW.take R ++ bigW.take i := by
    intro i hi
    have h1 : i + R = 0 + R + i := by omega
    have h2 := replicate_take_add_period (w := w) (N := N₀) (i := 0) (t := i) (by omega)
    simpa only [h1, Nat.zero_add, List.drop_zero] using h2
  have mkPath : ∀ L ≤ (m + 1) * R + P, (∃ u : Q, A.evalFrom q (bigW.take (L + R)) = some u) →
      ∃ Φ : PartialDFA.TwoTuplePath A, ∃ hΦ : Φ.length = L,
        ∀ i (hi : i ≤ L),
          A.evalFrom q (bigW.take i) = some (Φ.nodeAt i (by omega)).fst ∧
          A.evalFrom q (bigW.take (i + R)) = some (Φ.nodeAt i (by omega)).snd := by
    intro L hL ⟨uL, huL⟩
    have hex_i : ∀ i ≤ L, ∃ a b : Q,
        A.evalFrom q (bigW.take i) = some a ∧
        A.evalFrom q (bigW.take (i + R)) = some b ∧
        A.StrictlyReaches a b := by
      intro i hi
      have htake_b : (bigW.take (L + R)).take (i + R) = bigW.take (i + R) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      obtain ⟨b, hb, _⟩ := evalFrom_prefix_isSome huL (i + R)
      rw [htake_b] at hb
      have htake_a : (bigW.take (i + R)).take i = bigW.take i := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      obtain ⟨a, ha, hab⟩ := evalFrom_prefix_isSome hb i
      rw [htake_a] at ha
      refine ⟨a, b, ha, hb, (A.strictlyReaches_iff).mpr
        ⟨(A.reaches_iff).mpr ⟨(bigW.take (i + R)).drop i, hab⟩, ?_⟩⟩
      intro heq
      subst heq
      exact hdistinct i (by omega) (ha.trans hb.symm)
    obtain ⟨q₀, qR, hq₀, hqR, hsr0⟩ := hex_i 0 (Nat.zero_le L)
    rw [Nat.zero_add] at hqR
    have hq0_eq : q₀ = q := by
      simp only [List.take_zero, PartialDFA.evalFrom_nil, Option.some.injEq] at hq₀
      exact hq₀.symm
    rcases hq0_eq with rfl
    let word := bigW.take L
    have hword_len : word.length = L := List.length_take_of_le (by rw [hbigW_len]; omega)
    have hvalid : ∀ i ≤ word.length, ∃ a b : Q,
        A.evalFrom q₀ (word.take i) = some a ∧
        A.evalFrom qR (word.take i) = some b ∧
        A.StrictlyReaches a b := by
      intro i hi
      have hiL : i ≤ L := by omega
      obtain ⟨a, b, ha, hb, hsr⟩ := hex_i i hiL
      have hti : word.take i = bigW.take i := by rw [List.take_take, Nat.min_eq_left hiL]
      rw [hsplit_R_all i (by omega), A.evalFrom_append, hqR, Option.bind_some] at hb
      exact ⟨a, b, by rwa [hti], by rwa [hti], hsr⟩
    let Φ : PartialDFA.TwoTuplePath A := ⟨⟨q₀, qR, hsr0⟩, word, hvalid⟩
    have hΦ_len : Φ.length = L := by rw [Φ.length_eq]; exact hword_len
    refine ⟨Φ, hΦ_len, ?_⟩
    intro i hi
    have hiΦ : i ≤ Φ.length := by omega
    have h1 := Φ.nodeAt_fst_eq i hiΦ
    have h2 := Φ.nodeAt_snd_eq i hiΦ
    have hti : word.take i = bigW.take i := by rw [List.take_take, Nat.min_eq_left hi]
    change A.evalFrom q₀ (word.take i) = some (Φ.nodeAt i hiΦ).fst at h1
    change A.evalFrom qR (word.take i) = some (Φ.nodeAt i hiΦ).snd at h2
    rw [hti] at h1 h2
    refine ⟨h1, ?_⟩
    rw [hsplit_R_all i (by omega), A.evalFrom_append, hqR, Option.bind_some]
    exact h2
  have hmRP_le : m * R + P ≤ (m + 1) * R + P := by
    have : (m + 1) * R = m * R + R := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hlhs_big : ∃ u : Q, A.evalFrom q (bigW.take (m * R + P + R)) = some u := by
    have hidx : m * R + P + R = (m + 1) * R + P := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hidx, ← hrep_pref_big (m + 1) (by omega)]
    exact hlhs_some
  obtain ⟨Φ₀, hΦ₀_len, hΦ₀_at⟩ := mkPath (m * R + P) hmRP_le hlhs_big
  by_cases hsimp0 : Φ₀.IsSimplePath
  · have hmrp_le : m * r + p ≤ Φ₀.length := by
      have hmul : m * r ≤ m * R := Nat.mul_le_mul_left m hR_ge
      omega
    exact ⟨Φ₀.take (m * r + p) hmrp_le, hsimp0.take hmrp_le, by simp⟩
  · have hex_scc : ∃ k₀, ∃ hk₀ : k₀ ≤ m * R + P, A.InTwoTupleSCC (Φ₀.nodeAt k₀ (by omega)) := by
      rw [PartialDFA.TwoTuplePath.isSimplePath_iff] at hsimp0
      push Not at hsimp0
      obtain ⟨i, j, hi, hj, heq, hne_ij⟩ := hsimp0
      rcases lt_or_gt_of_ne hne_ij with hij | hji
      · exact ⟨i, by omega, Φ₀.inTwoTupleSCC_of_nodeAt_eq hij hj heq⟩
      · exact ⟨j, by omega, Φ₀.inTwoTupleSCC_of_nodeAt_eq hji hi heq.symm⟩
    have hpref_eq : ∀ (M₁ M₂ L : ℕ), M₁ ≤ M₂ → L ≤ M₁ * R →
        (List.replicate M₁ w).flatten.take L = (List.replicate M₂ w).flatten.take L := by
      intro M₁ M₂ L hM hL
      have hsplit : (List.replicate M₂ w).flatten =
          (List.replicate M₁ w).flatten ++ (List.replicate (M₂ - M₁) w).flatten := by
        rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hM]
      rw [hsplit, List.take_append_of_le_length (by rw [hlen_rep]; exact hL)]
    have hKMM_extend : ∀ (k : ℕ) (a b : Q) (hsr : A.StrictlyReaches a b),
        k ≤ (m + 1) * R + P →
        A.evalFrom q (bigW.take k) = some a →
        A.evalFrom q (bigW.take (k + R)) = some b →
        A.InTwoTupleSCC ⟨a, b, hsr⟩ →
        (∀ n : ℕ, ∃ u : Q, A.evalFrom q ((List.replicate (N₀ + n) w).flatten.take
            (k + (n + 1) * R)) = some u ∧ A.Reaches u b) := by
      intro k a b hsr hk ha hb hscc n
      induction n with
      | zero =>
        refine ⟨b, ?_, A.reaches_refl b⟩
        simpa only [bigW, Nat.add_zero, Nat.zero_add, Nat.one_mul] using hb
      | succ n ih =>
        obtain ⟨u, hu, hub⟩ := ih
        let N' := N₀ + (n + 1)
        let bigW' := (List.replicate N' w).flatten
        let d := (bigW'.drop k).take ((n + 1) * R)
        have hN'_R : N' * R = N₀ * R + (n + 1) * R := by simp only [N']; rw [Nat.add_mul]
        have hN'_w : N' * w.length = N₀ * R + (n + 1) * R := hN'_R
        have hd_len : d.length = (n + 1) * R := by
          refine List.length_take_of_le ?_
          rw [List.length_drop, hlen_rep N']; omega
        have hd_ne : d ≠ [] := by
          intro hnil
          rw [hnil, List.length_nil] at hd_len
          have : 0 < (n + 1) * R := Nat.mul_pos (Nat.succ_pos n) hR_pos
          omega
        have ha' : A.evalFrom q (bigW'.take k) = some a := by
          rw [← hpref_eq N₀ N' k (Nat.le_add_right _ _) (by omega)]
          exact ha
        have hb' : A.evalFrom q (bigW'.take (k + R)) = some b := by
          rw [← hpref_eq N₀ N' (k + R) (Nat.le_add_right _ _) (by omega)]
          exact hb
        have hu' : A.evalFrom q (bigW'.take (k + (n + 1) * R)) = some u := by
          have h1 : (N₀ + n) * R = N₀ * R + n * R := by rw [Nat.add_mul]
          have h2 : (n + 1) * R = n * R + R := by rw [Nat.add_mul, Nat.one_mul]
          rw [← hpref_eq (N₀ + n) N' (k + (n + 1) * R) (by omega) (by omega)]
          exact hu
        let sd := PartialDFA.TransitionSemigroup.ofWord A (freeWordOfList d hd_ne)
        have hsd_a : sd.toFun a = some u := by
          simp only [sd, PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList]
          have htake : bigW'.take (k + (n + 1) * R) = bigW'.take k ++ d := List.take_add
          rw [htake, A.evalFrom_append, ha', Option.bind_some] at hu'
          exact hu'
        have hreach_a : A.OptReaches (sd.toFun a) (some b) := by
          rw [hsd_a, A.optReaches_some_some]; exact hub
        have hreach_b := (hkmm'.2 hscc sd).mp hreach_a
        rw [A.optReaches_iff] at hreach_b
        obtain ⟨u', _, hu'_eq, hbeq, hu'b⟩ := hreach_b
        cases hbeq
        refine ⟨u', ?_, hu'b⟩
        have hidx : k + (n + 1 + 1) * R = k + R + (n + 1) * R := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hidx]
        have hsplit := replicate_take_add_period (w := w) (N := N') (i := k) (t := (n + 1) * R)
          (by omega)
        change A.evalFrom q (bigW'.take (k + R + (n + 1) * R)) = some u'
        rw [hsplit, A.evalFrom_append, hb', Option.bind_some]
        simpa [sd] using hu'_eq
    obtain ⟨k₁, hk₁_le, hscc₁⟩ := hex_scc
    have hext_all := hKMM_extend k₁ (Φ₀.nodeAt k₁ (by omega)).fst (Φ₀.nodeAt k₁ (by omega)).snd
      (Φ₀.nodeAt k₁ (by omega)).reaches (by omega) (hΦ₀_at k₁ hk₁_le).1 (hΦ₀_at k₁ hk₁_le).2 hscc₁
    obtain ⟨u_big, hu_big, _⟩ := hext_all (m + 2)
    have hbig_some : ∃ u : Q, A.evalFrom q (bigW.take ((m + 1) * R + P + R)) = some u := by
      have hle_idx : (m + 1) * R + P + R ≤ k₁ + (m + 2 + 1) * R := by
        have : (m + 2 + 1) * R = (m + 1) * R + R + R := by
          simp only [Nat.add_mul, Nat.one_mul]; omega
        omega
      obtain ⟨u, hu, _⟩ := evalFrom_prefix_isSome hu_big ((m + 1) * R + P + R)
      rw [List.take_take, Nat.min_eq_left hle_idx] at hu
      rw [← hpref_eq N₀ (N₀ + (m + 2)) ((m + 1) * R + P + R) (Nat.le_add_right _ _)
        (by omega)] at hu
      exact ⟨u, hu⟩
    obtain ⟨Φ, hΦ_len, hΦ_at⟩ := mkPath ((m + 1) * R + P) le_rfl hbig_some
    by_cases hΦ_simp : Φ.IsSimplePath
    · have hmrp_le : m * r + p ≤ Φ.length := by
        have hmul : m * r ≤ m * R := Nat.mul_le_mul_left m hR_ge
        have : (m + 1) * R = m * R + R := by rw [Nat.add_mul, Nat.one_mul]
        omega
      exact ⟨Φ.take (m * r + p) hmrp_le, hΦ_simp.take hmrp_le, by simp⟩
    · have hex_rep : ∃ k : ℕ, ∃ hk : k ≤ Φ.length,
          ∃ l : ℕ, ∃ hl : l ≤ Φ.length, k < l ∧ Φ.nodeAt k hk = Φ.nodeAt l hl := by
        rw [PartialDFA.TwoTuplePath.isSimplePath_iff] at hΦ_simp
        push Not at hΦ_simp
        obtain ⟨i, j, hi, hj, heq, hne_ij⟩ := hΦ_simp
        rcases lt_or_gt_of_ne hne_ij with hij | hji
        · exact ⟨i, hi, j, hj, hij, heq⟩
        · exact ⟨j, hj, i, hi, hji, heq.symm⟩
      let k₀ := Nat.find hex_rep
      obtain ⟨hk₀_le, l₀, hl₀_le, hk₀l₀, hnode_eq⟩ := Nat.find_spec hex_rep
      have hk₀_min : ∀ i (hi : i < k₀) (j : ℕ) (hj : j ≤ Φ.length),
          i < j → Φ.nodeAt i (by omega) ≠ Φ.nodeAt j hj := by
        intro i hi j hj hij heq
        exact Nat.find_min hex_rep hi ⟨by omega, j, hj, hij, heq⟩
      by_cases hkR : k₀ + R ≤ Φ.length
      · have hscc₀ : A.InTwoTupleSCC (Φ.nodeAt k₀ hk₀_le) :=
          Φ.inTwoTupleSCC_of_nodeAt_eq hk₀l₀ hl₀_le hnode_eq
        have hnot_scc_ge : ∀ t (ht : t ≤ Φ.length), k₀ + R ≤ t →
            ¬ A.InTwoTupleSCC (Φ.nodeAt t ht) := by
          intro t ht htge
          have hext := hKMM_extend k₀ (Φ.nodeAt k₀ hk₀_le).fst (Φ.nodeAt k₀ hk₀_le).snd
            (Φ.nodeAt k₀ hk₀_le).reaches (by omega) (hΦ_at k₀ (by omega)).1
            (hΦ_at k₀ (by omega)).2 hscc₀
          obtain ⟨u, hu, hub⟩ := hext (m + 3)
          have htR_le : t + R ≤ k₀ + (m + 3 + 1) * R := by
            have : (m + 3 + 1) * R = (m + 1) * R + R + R + R := by
              simp only [Nat.add_mul, Nat.one_mul]; omega
            omega
          have hb_eq : A.evalFrom q (bigW.take (k₀ + R)) = some (Φ.nodeAt k₀ hk₀_le).snd :=
            (hΦ_at k₀ (by omega)).2
          have ht_fst : A.evalFrom q (bigW.take t) = some (Φ.nodeAt t ht).fst :=
            (hΦ_at t (by omega)).1
          have ht_snd : A.evalFrom q (bigW.take (t + R)) = some (Φ.nodeAt t ht).snd :=
            (hΦ_at t (by omega)).2
          obtain ⟨v_tR, hv_tR, hv_to_u⟩ := evalFrom_prefix_isSome hu (t + R)
          rw [List.take_take, Nat.min_eq_left htR_le,
            ← hpref_eq N₀ (N₀ + (m + 3)) (t + R) (Nat.le_add_right _ _) (by omega), ht_snd] at hv_tR
          have hv_eq : v_tR = (Φ.nodeAt t ht).snd := Option.some.inj hv_tR.symm
          subst hv_eq
          have hsnd_to_b : A.Reaches (Φ.nodeAt t ht).snd (Φ.nodeAt k₀ hk₀_le).snd :=
            A.reaches_trans ((A.reaches_iff).mpr ⟨_, hv_to_u⟩) hub
          obtain ⟨v_kR, hv_kR, hv_to_fst⟩ := evalFrom_prefix_isSome ht_fst (k₀ + R)
          rw [List.take_take, Nat.min_eq_left htge, hb_eq] at hv_kR
          have hvk_eq : v_kR = (Φ.nodeAt k₀ hk₀_le).snd := Option.some.inj hv_kR.symm
          subst hvk_eq
          have hb_to_fst : A.Reaches (Φ.nodeAt k₀ hk₀_le).snd (Φ.nodeAt t ht).fst :=
            (A.reaches_iff).mpr ⟨_, hv_to_fst⟩
          have hscc_t : A.SameSCC (Φ.nodeAt t ht).fst (Φ.nodeAt t ht).snd :=
            (A.sameSCC_iff).mpr ⟨((A.strictlyReaches_iff).mp (Φ.nodeAt t ht).reaches).1,
              A.reaches_trans hsnd_to_b hb_to_fst⟩
          exact hkmm'.1 hscc_t (Φ.nodeAt t ht).reaches
        let P₁ := Φ.take k₀ hk₀_le
        let mid := (Φ.take (k₀ + R) hkR).drop k₀ (by simp)
        obtain ⟨P₂, hP₂_start, hP₂_fin, hP₂_simp, _, hP₂_mem⟩ := mid.exists_simple_subpath
        let P₃ := Φ.drop (k₀ + R) hkR
        have hjoin12 : P₁.finish = P₂.start := by
          rw [hP₂_start]
          simp only [P₁, mid, PartialDFA.TwoTuplePath.take_finish,
            PartialDFA.TwoTuplePath.drop_start]
          exact (Φ.take_nodeAt (k₀ + R) hkR k₀ (by simp)).symm
        have hjoin23 : (P₁.append P₂ hjoin12).finish = P₃.start := by
          simp only [P₃, mid, PartialDFA.TwoTuplePath.append_finish, hP₂_fin,
            PartialDFA.TwoTuplePath.drop_finish, PartialDFA.TwoTuplePath.take_finish,
            PartialDFA.TwoTuplePath.drop_start]
        let Ψ := (P₁.append P₂ hjoin12).append P₃ hjoin23
        have hP₂_pos : 1 ≤ P₂.length := by
          by_contra h0
          have hlen0 : P₂.length = 0 := by omega
          have hsf : P₂.start = P₂.finish := by
            rw [← P₂.nodeAt_zero, PartialDFA.TwoTuplePath.finish_eq_nodeAt]
            exact P₂.nodeAt_congr hlen0.symm (Nat.zero_le _) le_rfl
          have h1 : P₂.start = Φ.nodeAt k₀ hk₀_le := by
            rw [← hjoin12]; simp [P₁]
          have h2 : P₂.finish = Φ.nodeAt (k₀ + R) hkR := by
            rw [← P₁.append_finish P₂ hjoin12, hjoin23]; simp [P₃]
          rw [h1, h2] at hsf
          rw [hsf] at hscc₀
          exact hnot_scc_ge (k₀ + R) hkR le_rfl hscc₀
        have hP₂_idx : ∀ j (hj : j ≤ P₂.length),
            ∃ t : ℕ, ∃ ht : t ≤ Φ.length, k₀ ≤ t ∧ t ≤ k₀ + R ∧ P₂.nodeAt j hj = Φ.nodeAt t ht := by
          intro j hj
          obtain ⟨u, hu, hju⟩ := hP₂_mem j hj
          rw [hju]
          have hu' : u ≤ k₀ + R - k₀ := by simpa [mid] using hu
          have hku : k₀ + u ≤ (Φ.take (k₀ + R) hkR).length := by simp; omega
          have h1 := (Φ.take (k₀ + R) hkR).drop_nodeAt k₀ (by simp) u hu
          have h2 := Φ.take_nodeAt (k₀ + R) hkR (k₀ + u) hku
          exact ⟨k₀ + u, by omega, Nat.le_add_right _ _, by omega, h1.trans h2⟩
        have hΨ_simp : Ψ.IsSimplePath := by
          rw [PartialDFA.TwoTuplePath.isSimplePath_iff]
          intro i j hi hj heq
          by_contra hne_ij
          wlog hij : i < j generalizing i j
          · exact this j i hj hi heq.symm (Ne.symm hne_ij) (by omega)
          have hlenΨ : Ψ.length = k₀ + P₂.length + (Φ.length - (k₀ + R)) := by
            simp [Ψ, P₁, P₃]
          have hnode_Ψ : ∀ a (ha : a ≤ Ψ.length),
              (∃ h : a < k₀, Ψ.nodeAt a ha = Φ.nodeAt a (by omega)) ∨
              (∃ h1 : k₀ ≤ a, ∃ h2 : a ≤ k₀ + P₂.length,
                Ψ.nodeAt a ha = P₂.nodeAt (a - k₀) (by omega)) ∨
              (∃ h : k₀ + P₂.length < a,
                Ψ.nodeAt a ha = Φ.nodeAt (k₀ + R + (a - (k₀ + P₂.length))) (by omega)) := by
            intro a ha
            have hP12_len : (P₁.append P₂ hjoin12).length = k₀ + P₂.length := by simp [P₁]
            by_cases ha1 : a < k₀
            · left
              refine ⟨ha1, ?_⟩
              have ha12 : a ≤ (P₁.append P₂ hjoin12).length := by omega
              have h1 := (P₁.append P₂ hjoin12).append_nodeAt_left P₃ hjoin23 a ha12
              have h2 := P₁.append_nodeAt_left P₂ hjoin12 a (by simp [P₁]; omega)
              have h3 := Φ.take_nodeAt k₀ hk₀_le a (by simp; omega)
              exact (Ψ.nodeAt_congr rfl ha _).trans (h1.trans (h2.trans h3))
            · push Not at ha1
              by_cases ha2 : a ≤ k₀ + P₂.length
              · right; left
                refine ⟨ha1, ha2, ?_⟩
                have ha12 : a ≤ (P₁.append P₂ hjoin12).length := by omega
                have h1 := (P₁.append P₂ hjoin12).append_nodeAt_left P₃ hjoin23 a ha12
                have hadd : P₁.length + (a - k₀) = a := by simp [P₁]; omega
                have h2 := P₁.append_nodeAt_right P₂ hjoin12 (a - k₀) (by omega)
                exact (Ψ.nodeAt_congr rfl ha _).trans
                  (h1.trans (((P₁.append P₂ hjoin12).nodeAt_congr hadd.symm _ _).trans h2))
              · push Not at ha2
                right; right
                refine ⟨ha2, ?_⟩
                have hsub : a - (k₀ + P₂.length) ≤ P₃.length := by simp [P₃]; omega
                have hadd : (P₁.append P₂ hjoin12).length + (a - (k₀ + P₂.length)) = a := by omega
                have h1 := (P₁.append P₂ hjoin12).append_nodeAt_right P₃ hjoin23
                  (a - (k₀ + P₂.length)) hsub
                have h2 := Φ.drop_nodeAt (k₀ + R) hkR (a - (k₀ + P₂.length)) hsub
                exact ((Ψ.nodeAt_congr hadd.symm ha _).trans h1).trans h2
          rcases hnode_Ψ i hi with ⟨hi1, hni⟩ | ⟨hi1, hi2, hni⟩ | ⟨hi3, hni⟩
          · rcases hnode_Ψ j hj with ⟨hj1, hnj⟩ | ⟨hj1, hj2, hnj⟩ | ⟨hj3, hnj⟩
            · exact hk₀_min i hi1 j (by omega) hij (hni.symm.trans (heq.trans hnj))
            · obtain ⟨t, ht, htk, _, hP2t⟩ := hP₂_idx (j - k₀) (by omega)
              exact hk₀_min i hi1 t ht (by omega) (hni.symm.trans (heq.trans (hnj.trans hP2t)))
            · exact hk₀_min i hi1 (k₀ + R + (j - (k₀ + P₂.length))) (by omega) (by omega)
                (hni.symm.trans (heq.trans hnj))
          · rcases hnode_Ψ j hj with ⟨hj1, _⟩ | ⟨hj1, hj2, hnj⟩ | ⟨hj3, hnj⟩
            · omega
            · have heq2 : P₂.nodeAt (i - k₀) (by omega) = P₂.nodeAt (j - k₀) (by omega) :=
                hni.symm.trans (heq.trans hnj)
              have := (PartialDFA.TwoTuplePath.isSimplePath_iff).mp hP₂_simp
                (i - k₀) (j - k₀) (by omega) (by omega) heq2
              omega
            · obtain ⟨t, ht, _, htkR, hP2t⟩ := hP₂_idx (i - k₀) (by omega)
              have htj_eq : Φ.nodeAt t ht =
                  Φ.nodeAt (k₀ + R + (j - (k₀ + P₂.length))) (by omega) :=
                hP2t.symm.trans (hni.symm.trans (heq.trans hnj))
              have hlt : t < k₀ + R + (j - (k₀ + P₂.length)) := by omega
              have hscc_j := Φ.inTwoTupleSCC_of_nodeAt_eq hlt (by omega) htj_eq
              rw [htj_eq] at hscc_j
              exact hnot_scc_ge (k₀ + R + (j - (k₀ + P₂.length))) (by omega) (by omega) hscc_j
          · rcases hnode_Ψ j hj with ⟨hj1, _⟩ | ⟨_, hj2, _⟩ | ⟨hj3, hnj⟩
            · omega
            · omega
            · have heq3 : Φ.nodeAt (k₀ + R + (i - (k₀ + P₂.length))) (by omega) =
                  Φ.nodeAt (k₀ + R + (j - (k₀ + P₂.length))) (by omega) :=
                hni.symm.trans (heq.trans hnj)
              have hscc_i := Φ.inTwoTupleSCC_of_nodeAt_eq (by omega) (by omega) heq3
              exact hnot_scc_ge (k₀ + R + (i - (k₀ + P₂.length))) (by omega) (by omega) hscc_i
        have hΨ_len : m * r + p ≤ Ψ.length := by
          have hlenΨ : Ψ.length = k₀ + P₂.length + (Φ.length - (k₀ + R)) := by simp [Ψ, P₁, P₃]
          have hmul : m * r ≤ m * R := Nat.mul_le_mul_left m hR_ge
          have h1 : (m + 1) * R = m * R + R := by rw [Nat.add_mul, Nat.one_mul]
          omega
        exact ⟨Ψ.take (m * r + p) hΨ_len, hΨ_simp.take hΨ_len, by simp⟩
      · push Not at hkR
        have hmrp_lt : m * r + p < k₀ := by
          have hmul : m * r ≤ m * R := Nat.mul_le_mul_left m hR_ge
          have h1 : (m + 1) * R = m * R + R := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hmrp_le : m * r + p ≤ Φ.length := by omega
        refine ⟨Φ.take (m * r + p) hmrp_le, (PartialDFA.TwoTuplePath.isSimplePath_iff).mpr ?_,
          by simp⟩
        intro i j hi hj heq
        rw [Φ.take_nodeAt _ _ i hi, Φ.take_nodeAt _ _ j hj] at heq
        simp only [PartialDFA.TwoTuplePath.take_length] at hi hj
        by_contra hne_ij
        rcases lt_or_gt_of_ne hne_ij with hij | hji
        · exact hk₀_min i (by omega) j (by omega) hij heq
        · exact hk₀_min j (by omega) i (by omega) hji heq.symm

/-- **Lemma 3.2 (identities `α_r`, `main.tex:298-300`)**: under `SatisfiesKMM A`, if `ΓΓ` has no
simple path of length `k - 1` (`k ≥ 1`), then `TransitionSemigroup A` satisfies `α_r` for every
`r ≥ 1`. -/
theorem lemma_3_2_alpha_of_satisfiesKMM {A : PartialDFA α Q} (hkmm : SatisfiesKMM A)
    {k : ℕ} (hno : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSimplePath → Φ.length ≠ k - 1)
    {r : ℕ} (hr : 1 ≤ r) :
    SatisfiesAlpha k r (PartialDFA.TransitionSemigroup A) := by
  rw [satisfiesAlpha_iff]
  intro xs hxs hlen
  by_contra hne
  have hp_lt : (k - 1) % r < r := Nat.mod_lt _ hr
  obtain ⟨Φ, hsimp, hΦlen⟩ := lemma_3_2_path_of_satisfiesKMM hkmm hr hp_lt xs hxs hlen hne
  have hdiv : (k - 1) / r * r + (k - 1) % r = k - 1 := by
    have := Nat.div_add_mod (k - 1) r
    rw [Nat.mul_comm] at this
    exact this
  rw [hdiv] at hΦlen
  exact hno Φ hsimp hΦlen

/-- **Lemma 3.2 (`main.tex:288-301`)** stated directly for a finite locally testable automaton. -/
theorem lemma_3_2_path [Finite Q] {A : PartialDFA α Q}
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    {r m p : ℕ} (hr : 1 ≤ r) (hp : p < r)
    (xs : List (PartialDFA.TransitionSemigroup A)) (hxs : xs ≠ []) (hlen : xs.length = r)
    (hne : mulList (powSucc (listProd xs hxs) m) (xs.take p) ≠
      mulList (powSucc (listProd xs hxs) (m + 1)) (xs.take p)) :
    ∃ Φ : PartialDFA.TwoTuplePath A, Φ.IsSimplePath ∧ Φ.length = m * r + p :=
  lemma_3_2_path_of_satisfiesKMM (satisfiesKMM_of_isLocallyTestable hlt) hr hp xs hxs hlen hne

/-- Second part of **Lemma 3.2 (`main.tex:298-300`)** for a finite locally testable automaton. -/
theorem lemma_3_2_alpha [Finite Q] {A : PartialDFA α Q}
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    {k : ℕ} (hno : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSimplePath → Φ.length ≠ k - 1)
    {r : ℕ} (hr : 1 ≤ r) :
    SatisfiesAlpha k r (PartialDFA.TransitionSemigroup A) :=
  lemma_3_2_alpha_of_satisfiesKMM (satisfiesKMM_of_isLocallyTestable hlt) hno hr

/-! ## Lemma 3.3: Lower Bound from `r`-Periodic Paths -/

/-- **Lemma 3.3 (`main.tex:349-356`)**: if `ΓΓ` contains an `r`-periodic path of length `k + r - 1`
(`k ≥ 1`, `r ≥ 1`), then the identity `α_r` fails on `TransitionSemigroup A`, so the transition
semigroup is not `k`-testable. -/
theorem lemma_3_3 {A : PartialDFA α Q} {k r : ℕ} (hk : 1 ≤ k)
    (Φ : PartialDFA.TwoTuplePath A) (hper : Φ.IsRPeriodicPath r) (hlen : Φ.length = k + r - 1) :
    ¬ SatisfiesAlpha k r (PartialDFA.TransitionSemigroup A) := by
  rcases (PartialDFA.TwoTuplePath.isRPeriodicPath_iff).mp hper with ⟨hr, hnode_per, hword_per⟩
  let m := (k - 1) / r
  let p := (k - 1) % r
  have hmp : m * r + p = k - 1 := by
    have := Nat.div_add_mod (k - 1) r; rw [Nat.mul_comm] at this; exact this
  have hp_lt : p < r := Nat.mod_lt _ hr
  have hΦw_len : Φ.word.length = Φ.length := Φ.length_eq.symm
  let w := Φ.word.take r
  have hwlen : w.length = r := List.length_take_of_le (by omega)
  have hwne : w ≠ [] := by intro h; rw [h] at hwlen; simp at hwlen; omega
  have hlen_rep : ∀ n : ℕ, (List.replicate n w).flatten.length = n * r := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih, hwlen, Nat.succ_mul, Nat.add_comm]
  have hget_word : ∀ i (hi : i < Φ.word.length),
      Φ.word[i]'hi = w[i % r]'(by rw [hwlen]; exact Nat.mod_lt _ hr) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      by_cases hlt : i < r
      · simp [Nat.mod_eq_of_lt hlt, w]
      · push Not at hlt
        have hiΦ : (i - r) + r < Φ.length := by omega
        have hstep := hword_per (i - r) hiΦ
        have hadd : i - r + r = i := Nat.sub_add_cancel hlt
        have hstep' : Φ.word[i]'hi = Φ.word[i - r]'(by omega) := by simpa [hadd] using hstep
        have h2 := ih (i - r) (by omega) (by omega)
        have hmod : (i - r) % r = i % r := by conv_rhs => rw [← hadd, Nat.add_mod_right]
        rw [hstep', h2]
        simp only [hmod]
  have hword_eq : Φ.word = (List.replicate (m + 1) w).flatten ++ w.take p := by
    apply List.ext_getElem
    · rw [List.length_append, hlen_rep, List.length_take, hwlen,
        Nat.min_eq_left (Nat.le_of_lt hp_lt), Nat.add_mul, Nat.one_mul]
      omega
    · intro i hi1 hi2
      rw [hget_word i hi1]
      by_cases hlt : i < (m + 1) * r
      · have hlt' : i < (List.replicate (m + 1) w).flatten.length := by rw [hlen_rep]; exact hlt
        rw [List.getElem_append_left hlt']
        have hget_rep : ∀ (n j : ℕ) (hj : j < (List.replicate n w).flatten.length),
            (List.replicate n w).flatten[j]'hj =
              w[j % r]'(by rw [hwlen]; exact Nat.mod_lt _ hr) := by
          intro n
          induction n with
          | zero => intro j hj; simp at hj
          | succ n ih =>
            intro j hj
            simp only [List.replicate_succ, List.flatten_cons]
            by_cases hltw : j < w.length
            · rw [List.getElem_append_left hltw]
              congr 1; rw [hwlen] at hltw; exact (Nat.mod_eq_of_lt hltw).symm
            · push Not at hltw
              rw [List.getElem_append_right hltw]
              have hsub : j - w.length < (List.replicate n w).flatten.length := by
                simp only [List.replicate_succ, List.flatten_cons, List.length_append] at hj; omega
              rw [ih (j - w.length) hsub]
              congr 1
              rw [hwlen]
              have h1 : j = (j - r) + r := (Nat.sub_add_cancel (by omega)).symm
              conv_rhs => rw [h1, Nat.add_mod_right]
        exact (hget_rep (m + 1) i hlt').symm
      · push Not at hlt
        have hge' : (List.replicate (m + 1) w).flatten.length ≤ i := by rw [hlen_rep]; exact hlt
        conv_rhs => rw [List.getElem_append_right hge', List.getElem_take]
        congr 1
        rw [hlen_rep]
        have hsub_lt : i - (m + 1) * r < r := by
          have : (m + 1) * r = m * r + r := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hadd : i = (i - (m + 1) * r) + (m + 1) * r := (Nat.sub_add_cancel hlt).symm
        conv_lhs => rw [hadd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
  let xs := w.map (PartialDFA.TransitionSemigroup.ofSymbol A)
  have hxs : xs ≠ [] := by simpa [xs] using hwne
  have hxs_len : xs.length = r := by simp [xs, hwlen]
  let W := listProd xs hxs
  have hW_eval : ∀ x : Q, A.evalFrom x w = W.toFun x := fun x =>
    (evalFrom_eq_listProd_ofSymbol w hwne x).symm
  have hstart_W : W.toFun Φ.start.fst = some Φ.start.snd := by
    have h0 := hnode_per 0 (by omega)
    rw [Φ.nodeAt_zero] at h0
    have h0' : (Φ.nodeAt r (by omega)).fst = Φ.start.snd := by
      have hcongr := congrArg PartialDFA.TwoTupleNode.fst
        (Φ.nodeAt_congr (Nat.zero_add r).symm (by omega) (by omega))
      exact hcongr.trans h0
    have h1 := Φ.nodeAt_fst_eq r (by omega)
    rw [h0'] at h1
    rw [← hW_eval Φ.start.fst]
    exact h1
  have heval_rep : ∀ (n : ℕ) (x : Q),
      A.evalFrom x ((List.replicate (n + 1) w).flatten ++ w.take p) =
        (mulList (powSucc W n) (xs.take p)).toFun x := by
    intro n x
    rw [A.evalFrom_append, evalFrom_replicate_semigpWord w W hW_eval n x]
    have hmap : xs.take p = (w.take p).map (PartialDFA.TransitionSemigroup.ofSymbol A) := by
      simp [xs, List.map_take]
    cases htp : w.take p with
    | nil =>
      rw [hmap, htp, List.map_nil, mulList_nil]
      cases hval : (powSucc W n).toFun x <;> simp
    | cons a t =>
      have hne_wp : w.take p ≠ [] := by rw [htp]; exact List.cons_ne_nil _ _
      have hne_tp : xs.take p ≠ [] := by rw [hmap, htp]; exact List.cons_ne_nil _ _
      rw [mulList_eq_mul_listProd _ _ hne_tp, PartialDFA.TransitionSemigroup.mul_toFun]
      cases (powSucc W n).toFun x with
      | none => rfl
      | some x' =>
        simp only [Option.bind_some]
        have hprod := listProd_congr hmap hne_tp (by simpa using hne_wp)
        rw [hprod, evalFrom_eq_listProd_ofSymbol (w.take p) hne_wp x', htp]
  have hfin_fst : (mulList (powSucc W m) (xs.take p)).toFun Φ.start.fst = some Φ.finish.fst := by
    rw [← heval_rep m Φ.start.fst, ← hword_eq]
    exact Φ.finish_fst_eq
  have hfin_snd : (mulList (powSucc W (m + 1)) (xs.take p)).toFun Φ.start.fst =
      some Φ.finish.snd := by
    have h1 : A.evalFrom Φ.start.fst (w ++ Φ.word) = some Φ.finish.snd := by
      rw [A.evalFrom_append, hW_eval, hstart_W, Option.bind_some]
      exact Φ.finish_snd_eq
    have h2 : w ++ Φ.word = (List.replicate (m + 2) w).flatten ++ w.take p := by
      rw [hword_eq, ← List.append_assoc]
      simp [List.replicate_succ, List.flatten_cons]
    rw [h2, heval_rep (m + 1) Φ.start.fst] at h1
    exact h1
  intro hα
  have heq := satisfiesAlpha_iff.mp hα xs hxs hxs_len
  have hcongr := congrArg (fun s => s.toFun Φ.start.fst) heq
  rw [hfin_fst, hfin_snd] at hcongr
  exact ((A.strictlyReaches_iff).mp Φ.finish.reaches).2 (Option.some.inj hcongr)

/-- Automaton corollary of **Lemma 3.3 (`main.tex:349-356`)**: a reduced DFA with an `r`-periodic
path of length `k + r - 1` on `ΓΓ` is not `k`-testable. -/
theorem lemma_3_3_automaton {α : Type u} {Q : Type u} {A : PartialDFA α Q}
    (hred : A.IsReduced) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (Φ : PartialDFA.TwoTuplePath A) (hper : Φ.IsRPeriodicPath r) (hlen : Φ.length = k + r - 1) :
    ¬ PartialDFA.IsKTestableAutomaton k A := by
  intro hkA
  have hS := PartialDFA.isKTestableSemigroup_of_isKTestableAutomaton hred hkA
  exact lemma_3_3 hk Φ hper hlen (satisfiesAlpha_of_isKTestableSemigroup hS hr)

/-! ## Lemma 3.4: Lower Bound from `SCC`-Restricted Paths -/

/-- **Lemma 3.4 (`main.tex:373-383`)** under `SatisfiesKMM A`: an `SCC`-restricted path of length
`k - 1` (`k ≥ 1`) refutes identity `β` of `k`-testability. -/
theorem lemma_3_4_of_satisfiesKMM [Finite Q] {A : PartialDFA α Q} (hkmm : SatisfiesKMM A)
    {k : ℕ} (hk : 1 ≤ k) (Φ : PartialDFA.TwoTuplePath A)
    (hres : Φ.IsSCCRestrictedPath) (hlen : Φ.length = k - 1) :
    ¬ SatisfiesBeta k (PartialDFA.TransitionSemigroup A) := by
  have hkmm' := satisfiesKMM_iff.mp hkmm
  have hres' := (PartialDFA.TwoTuplePath.isSCCRestrictedPath_iff).mp hres
  let s := Φ.start.fst
  let q := Φ.start.snd
  have hs_q_scc : A.SameSCC s q := by
    have h0 := hres' 0 (Nat.zero_le _)
    rw [Φ.nodeAt_zero] at h0
    exact h0.2
  have hs_q_ne : s ≠ q := ((A.strictlyReaches_iff).mp Φ.start.reaches).2
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      obtain ⟨b₀, hb₀⟩ := A.exists_semigroup_sameSCC (A.sameSCC_refl s) hs_q_ne hs_q_scc
      obtain ⟨c, hc⟩ := A.exists_semigroup_sameSCC hs_q_scc hs_q_ne hs_q_scc
      obtain ⟨m, _⟩ := exists_idempotent_pow b₀
      let e := powSucc b₀ m
      have hse : e.toFun s = some s :=
        (A.hasRightUnit_iff).mp (hasRightUnit_powSucc ((A.hasRightUnit_iff).mpr hb₀) m)
      intro hβ
      have hcomm : e * c = c * e := by
        simpa [betaTerm_nil] using satisfiesBeta_iff.mp hβ [] rfl e c
      have h1 : (e * c).toFun s = some q := by simp [hse, hc]
      have h2 : (c * e).toFun s = e.toFun q := by simp [hc]
      rw [hcomm, h2] at h1
      have hscc_sq : A.InTwoTupleSCC Φ.start :=
        (A.inTwoTupleSCC_iff).mpr ⟨e, (A.hasRightUnit_iff).mpr hse, (A.hasRightUnit_iff).mpr h1⟩
      exact hkmm'.1 hs_q_scc Φ.start.reaches hscc_sq
    | succ d =>
      have hne_w : Φ.word ≠ [] := by
        intro hnil
        have : Φ.length = 0 := by rw [PartialDFA.TwoTuplePath.length_eq, hnil]; rfl
        omega
      let xs := Φ.word.map (PartialDFA.TransitionSemigroup.ofSymbol A)
      have hxs_len : xs.length = d + 1 := by
        simp only [xs, List.length_map, ← Φ.length_eq]; omega
      let a := listProd xs (by simpa [xs] using hne_w)
      have ha_eval : ∀ x : Q, a.toFun x = A.evalFrom x Φ.word :=
        evalFrom_eq_listProd_ofSymbol Φ.word hne_w
      have hsa : a.toFun s = some Φ.finish.fst := by rw [ha_eval]; exact Φ.finish_fst_eq
      have hqa : a.toFun q = some Φ.finish.snd := by rw [ha_eval]; exact Φ.finish_snd_eq
      have hfin_scc := hres' Φ.length le_rfl
      rw [← PartialDFA.TwoTuplePath.finish_eq_nodeAt] at hfin_scc
      have hfin_ne : Φ.finish.fst ≠ Φ.finish.snd :=
        ((A.strictlyReaches_iff).mp Φ.finish.reaches).2
      have hsf_scc : A.SameSCC Φ.finish.fst s := A.sameSCC_symm hfin_scc.1
      have hfq_scc : A.SameSCC Φ.finish.fst q := A.sameSCC_trans hsf_scc hs_q_scc
      obtain ⟨b₀, hb₀⟩ := A.exists_semigroup_sameSCC hsf_scc hfin_ne
        (A.sameSCC_trans hsf_scc hfin_scc.2)
      obtain ⟨c, hc⟩ := A.exists_semigroup_sameSCC hfq_scc hfin_ne
        (A.sameSCC_trans hsf_scc hfin_scc.2)
      obtain ⟨m, hm⟩ := exists_idempotent_pow (a * b₀)
      let e := powSucc (a * b₀) m
      have he_idem : e * e = e := hm
      have hs_ab₀ : (a * b₀).toFun s = some s := by simp [hsa, hb₀]
      have hse : e.toFun s = some s :=
        (A.hasRightUnit_iff).mp (hasRightUnit_powSucc ((A.hasRightUnit_iff).mpr hs_ab₀) m)
      let b := b₀ * e
      have hsab : (a * b).toFun s = some s := by simp [b, hsa, hb₀, hse]
      intro hβ
      have hβ' : a * b * a * c * a = a * c * a * b * a := by
        have hxs_ne : xs ≠ [] := by simpa [xs] using hne_w
        cases hxs_eq : xs with
        | nil => exact absurd hxs_eq hxs_ne
        | cons x₀ xt =>
          have hlen' : (x₀ :: xt).length = d + 1 := by rw [← hxs_eq]; exact hxs_len
          have h1 := satisfiesBeta_iff.mp hβ (x₀ :: xt) hlen' b c
          have ha_eq : a = mulList x₀ xt := by
            have := listProd_congr hxs_eq hxs_ne (List.cons_ne_nil x₀ xt)
            rw [listProd_cons_eq_mulList] at this
            exact this
          simpa [betaTerm_cons, ← ha_eq] using h1
      have hLHS : (a * b * a * c * a).toFun s = some Φ.finish.snd := by
        have h1 : a * b * a * c * a = (a * b) * a * c * a := by simp [mul_assoc]
        rw [h1]
        simp [hsab, hsa, hc, hqa]
      have hRHS : (a * c * a * b * a).toFun s = ((a * b).toFun q).bind a.toFun := by
        have h1 : a * c * a * b * a = (a * c) * (a * b) * a := by simp [mul_assoc]
        rw [h1, PartialDFA.TransitionSemigroup.mul_toFun, PartialDFA.TransitionSemigroup.mul_toFun]
        have hac : (a * c).toFun s = some q := by simp [hsa, hc]
        rw [hac, Option.bind_some]
      rw [hβ', hRHS] at hLHS
      cases hqab : (a * b).toFun q with
      | none => rw [hqab, Option.bind_none] at hLHS; cases hLHS
      | some r =>
        rw [hqab, Option.bind_some] at hLHS
        have hr_to_s : A.Reaches r s :=
          A.reaches_trans (A.reaches_of_action hLHS)
            ((A.sameSCC_iff).mp (A.sameSCC_symm hfin_scc.2)).1
        have hs_to_r : A.Reaches s r :=
          A.reaches_trans ((A.sameSCC_iff).mp hs_q_scc).1 (A.reaches_of_action hqab)
        have hsr_scc : A.SameSCC s r := (A.sameSCC_iff).mpr ⟨hs_to_r, hr_to_s⟩
        have hre : e.toFun r = some r := by
          have h1 : (a * b * e).toFun q = (a * b).toFun q := by
            have : a * b * e = a * b := by simp [b, mul_assoc, he_idem]
            rw [this]
          rw [PartialDFA.TransitionSemigroup.mul_toFun, hqab, Option.bind_some] at h1
          exact h1
        have hs_eq_r : s = r := by
          by_contra hne_sr
          have hsr_strict : A.StrictlyReaches s r := (A.strictlyReaches_iff).mpr ⟨hs_to_r, hne_sr⟩
          have hin : A.InTwoTupleSCC ⟨s, r, hsr_strict⟩ :=
            (A.inTwoTupleSCC_iff).mpr
              ⟨e, (A.hasRightUnit_iff).mpr hse, (A.hasRightUnit_iff).mpr hre⟩
          exact hkmm'.1 hsr_scc hsr_strict hin
        subst hs_eq_r
        rw [hsa] at hLHS
        exact hfin_ne (Option.some.inj hLHS)

/-- **Lemma 3.4 (`main.tex:373-383`)** for a finite locally testable automaton. -/
theorem lemma_3_4 [Finite Q] {A : PartialDFA α Q}
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    {k : ℕ} (hk : 1 ≤ k) (Φ : PartialDFA.TwoTuplePath A)
    (hres : Φ.IsSCCRestrictedPath) (hlen : Φ.length = k - 1) :
    ¬ SatisfiesBeta k (PartialDFA.TransitionSemigroup A) :=
  lemma_3_4_of_satisfiesKMM (satisfiesKMM_of_isLocallyTestable hlt) hk Φ hres hlen

/-- Automaton corollary of **Lemma 3.4 (`main.tex:373-383`)**. -/
theorem lemma_3_4_automaton {α : Type u} {Q : Type u} [Finite Q] {A : PartialDFA α Q}
    (hred : A.IsReduced) (hlt : A.IsLocallyTestableAutomaton)
    {k : ℕ} (hk : 1 ≤ k) (Φ : PartialDFA.TwoTuplePath A)
    (hres : Φ.IsSCCRestrictedPath) (hlen : Φ.length = k - 1) :
    ¬ PartialDFA.IsKTestableAutomaton k A := by
  intro hkA
  have hltS := (isLocallyTestableAutomaton_iff_semigroup hred).mp hlt
  have hS := PartialDFA.isKTestableSemigroup_of_isKTestableAutomaton hred hkA
  exact lemma_3_4 hltS hk Φ hres hlen (satisfiesBeta_of_isKTestableSemigroup hS)

/-! ## Lemmas 3.5 and 3.6: Properties and Lower Bounds of `SCC`-Semirestricted Paths -/

/-- **Lemma 3.5 (`main.tex:429-437`)** under `SatisfiesKMM A`: on any `SCC`-semirestricted path
`Φ`, all second components belong to one `SCC` of `Γ`, and `Φ` is strongly simple. -/
theorem lemma_3_5_of_satisfiesKMM {A : PartialDFA α Q} (hkmm : SatisfiesKMM A)
    {Φ : PartialDFA.TwoTuplePath A} (hsemi : Φ.IsSCCSemirestrictedPath) :
    (∀ i (hi : i ≤ Φ.length), A.SameSCC Φ.start.snd (Φ.nodeAt i hi).snd) ∧
    Φ.IsStronglySimplePath := by
  have hkmm' := satisfiesKMM_iff.mp hkmm
  rcases (PartialDFA.TwoTuplePath.isSCCSemirestrictedPath_iff).mp hsemi with ⟨σ, hnot, hback⟩
  rw [A.optReaches_iff] at hback
  obtain ⟨q', _, hq'_step, hq1_eq, hq'_to_q1⟩ := hback
  cases hq1_eq
  have hsame : ∀ i (hi : i ≤ Φ.length), A.SameSCC Φ.start.snd (Φ.nodeAt i hi).snd := by
    intro i hi
    have h1 : A.Reaches Φ.start.snd (Φ.nodeAt i hi).snd :=
      (A.reaches_iff).mpr ⟨Φ.word.take i, Φ.nodeAt_snd_eq i hi⟩
    have h2 : A.Reaches (Φ.nodeAt i hi).snd Φ.finish.snd := by
      have hslice := Φ.evalFrom_nodeAt_slice hi le_rfl
      rw [← PartialDFA.TwoTuplePath.finish_eq_nodeAt] at hslice
      exact (A.reaches_iff).mpr ⟨(Φ.word.take Φ.length).drop i, hslice.2⟩
    have h3 : A.Reaches Φ.finish.snd Φ.start.snd :=
      A.reaches_trans (A.reaches_of_step hq'_step) hq'_to_q1
    exact (A.sameSCC_iff).mpr ⟨h1, A.reaches_trans h2 h3⟩
  refine ⟨hsame, (PartialDFA.TwoTuplePath.isStronglySimplePath_iff).mpr ?_⟩
  intro i hi hscc
  let suffix := (Φ.word.take Φ.length).drop i ++ [σ]
  have hsuf_ne : suffix ≠ [] := by simp [suffix]
  let s := PartialDFA.TransitionSemigroup.ofWord A (freeWordOfList suffix hsuf_ne)
  have hslice := Φ.evalFrom_nodeAt_slice hi le_rfl
  rw [← PartialDFA.TwoTuplePath.finish_eq_nodeAt] at hslice
  have hs_fst : s.toFun (Φ.nodeAt i hi).fst = A.step Φ.finish.fst σ := by
    simp only [s, suffix, PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList,
      A.evalFrom_append, hslice.1, Option.bind_some, A.evalFrom_singleton]
  have hs_snd : s.toFun (Φ.nodeAt i hi).snd = A.step Φ.finish.snd σ := by
    simp only [s, suffix, PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList,
      A.evalFrom_append, hslice.2, Option.bind_some, A.evalFrom_singleton]
  have hreach_snd : A.OptReaches (s.toFun (Φ.nodeAt i hi).snd) (some (Φ.nodeAt i hi).snd) := by
    rw [hs_snd, hq'_step, A.optReaches_some_some]
    exact A.reaches_trans hq'_to_q1 ((A.sameSCC_iff).mp (hsame i hi)).1
  have hreach_fst := (hkmm'.2 hscc s).mpr hreach_snd
  rw [hs_fst, A.optReaches_iff] at hreach_fst
  obtain ⟨p', _, hp'_step, hqi_eq, hp'_to_qi⟩ := hreach_fst
  cases hqi_eq
  apply hnot
  rw [hp'_step, hq'_step, A.optReaches_some_some]
  have hfin_scc := hsame Φ.length le_rfl
  rw [← PartialDFA.TwoTuplePath.finish_eq_nodeAt] at hfin_scc
  have hqi_to_q' : A.Reaches (Φ.nodeAt i hi).snd q' :=
    A.reaches_trans (A.reaches_trans ((A.sameSCC_iff).mp (hsame i hi)).2
      ((A.sameSCC_iff).mp hfin_scc).1) (A.reaches_of_step hq'_step)
  exact A.reaches_trans hp'_to_qi hqi_to_q'

/-- **Lemma 3.5 (`main.tex:429-437`)** for a finite locally testable automaton. -/
theorem lemma_3_5 [Finite Q] {A : PartialDFA α Q}
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    {Φ : PartialDFA.TwoTuplePath A} (hsemi : Φ.IsSCCSemirestrictedPath) :
    (∀ i (hi : i ≤ Φ.length), A.SameSCC Φ.start.snd (Φ.nodeAt i hi).snd) ∧
    Φ.IsStronglySimplePath :=
  lemma_3_5_of_satisfiesKMM (satisfiesKMM_of_isLocallyTestable hlt) hsemi

/-- **Lemma 3.6 (`main.tex:453-463`)**: if `ΓΓ` contains an `SCC`-semirestricted path of length
`k - 1` (`k ≥ 1`), then identity `β` fails on `TransitionSemigroup A`. -/
theorem lemma_3_6 {A : PartialDFA α Q} {k : ℕ} (hk : 1 ≤ k)
    (Φ : PartialDFA.TwoTuplePath A) (hsemi : Φ.IsSCCSemirestrictedPath)
    (hlen : Φ.length = k - 1) :
    ¬ SatisfiesBeta k (PartialDFA.TransitionSemigroup A) := by
  rcases (PartialDFA.TwoTuplePath.isSCCSemirestrictedPath_iff).mp hsemi with ⟨σ, hnot, hback⟩
  rw [A.optReaches_iff] at hback
  obtain ⟨q', _, hq'_step, hq1_eq, hq'_to_q1⟩ := hback
  cases hq1_eq
  rcases (A.reaches_iff).mp hq'_to_q1 with ⟨w_back, hw_back⟩
  let c := PartialDFA.TransitionSemigroup.ofWord A
    (freeWordOfList (σ :: w_back) (List.cons_ne_nil σ w_back))
  have hqk_c : c.toFun Φ.finish.snd = some Φ.start.snd := by
    simp only [c, PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList,
      PartialDFA.evalFrom_cons, hq'_step, Option.bind_some, hw_back]
  obtain ⟨s₁, hs₁⟩ := A.exists_semigroup_of_strictlyReaches Φ.finish.reaches
  let b := s₁ * c
  have hpk_b : b.toFun Φ.finish.fst = some Φ.start.snd := by simp [b, hs₁, hqk_c]
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      have hfin0 : Φ.finish = Φ.start := by
        rw [PartialDFA.TwoTuplePath.finish_eq_nodeAt, ← Φ.nodeAt_zero]
        exact Φ.nodeAt_congr hlen le_rfl (Nat.zero_le _)
      intro hβ
      have hcomm : b * c = c * b := by
        simpa [betaTerm_nil] using satisfiesBeta_iff.mp hβ [] rfl b c
      have hLHS : (b * c).toFun Φ.start.fst = some Φ.start.snd := by
        rw [PartialDFA.TransitionSemigroup.mul_toFun, ← hfin0, hpk_b, Option.bind_some, hfin0,
          ← hfin0, hqk_c, hfin0]
      rw [hcomm, PartialDFA.TransitionSemigroup.mul_toFun] at hLHS
      cases hpc : c.toFun Φ.start.fst with
      | none => rw [hpc, Option.bind_none] at hLHS; cases hLHS
      | some x =>
        rw [hpc, Option.bind_some] at hLHS
        rw [← hfin0] at hpc
        simp only [c, PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList,
          PartialDFA.evalFrom_cons] at hpc
        cases hpσ : A.step Φ.finish.fst σ with
        | none => rw [hpσ, Option.bind_none] at hpc; cases hpc
        | some p' =>
          rw [hpσ, Option.bind_some] at hpc
          apply hnot
          rw [hpσ, hq'_step, A.optReaches_some_some]
          have h1 : A.Reaches p' Φ.start.snd :=
            A.reaches_trans ((A.reaches_iff).mpr ⟨w_back, hpc⟩) (A.reaches_of_action hLHS)
          have h2 : A.Reaches Φ.start.snd q' := by
            rw [← hfin0]; exact A.reaches_of_step hq'_step
          exact A.reaches_trans h1 h2
    | succ d =>
      have hne_w : Φ.word ≠ [] := by
        intro hnil
        have : Φ.length = 0 := by rw [PartialDFA.TwoTuplePath.length_eq, hnil]; rfl
        omega
      let xs := Φ.word.map (PartialDFA.TransitionSemigroup.ofSymbol A)
      have hxs_len : xs.length = d + 1 := by
        simp only [xs, List.length_map, ← Φ.length_eq]; omega
      let a := listProd xs (by simpa [xs] using hne_w)
      have ha_eval : ∀ x : Q, a.toFun x = A.evalFrom x Φ.word :=
        evalFrom_eq_listProd_ofSymbol Φ.word hne_w
      have hp1_a : a.toFun Φ.start.fst = some Φ.finish.fst := by rw [ha_eval]; exact Φ.finish_fst_eq
      have hq1_a : a.toFun Φ.start.snd = some Φ.finish.snd := by rw [ha_eval]; exact Φ.finish_snd_eq
      intro hβ
      have hβ' : a * b * a * c * a = a * c * a * b * a := by
        have hxs_ne : xs ≠ [] := by simpa [xs] using hne_w
        cases hxs_eq : xs with
        | nil => exact absurd hxs_eq hxs_ne
        | cons x₀ xt =>
          have hlen' : (x₀ :: xt).length = d + 1 := by rw [← hxs_eq]; exact hxs_len
          have h1 := satisfiesBeta_iff.mp hβ (x₀ :: xt) hlen' b c
          have ha_eq : a = mulList x₀ xt := by
            have := listProd_congr hxs_eq hxs_ne (List.cons_ne_nil x₀ xt)
            rw [listProd_cons_eq_mulList] at this
            exact this
          simpa [betaTerm_cons, ← ha_eq] using h1
      have hLHS : (a * b * a * c * a).toFun Φ.start.fst = some Φ.finish.snd := by
        simp [hp1_a, hpk_b, hq1_a, hqk_c]
      rw [hβ'] at hLHS
      have hRHS : (a * c * a * b * a).toFun Φ.start.fst =
          (c.toFun Φ.finish.fst).bind (a * b * a).toFun := by
        have h1 : a * c * a * b * a = (a * c) * (a * b * a) := by simp [mul_assoc]
        rw [h1, PartialDFA.TransitionSemigroup.mul_toFun, PartialDFA.TransitionSemigroup.mul_toFun,
          hp1_a, Option.bind_some]
      rw [hRHS] at hLHS
      cases hpc : c.toFun Φ.finish.fst with
      | none => rw [hpc, Option.bind_none] at hLHS; cases hLHS
      | some x =>
        rw [hpc, Option.bind_some] at hLHS
        simp only [c, PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList,
          PartialDFA.evalFrom_cons] at hpc
        cases hpσ : A.step Φ.finish.fst σ with
        | none => rw [hpσ, Option.bind_none] at hpc; cases hpc
        | some p' =>
          rw [hpσ, Option.bind_some] at hpc
          apply hnot
          rw [hpσ, hq'_step, A.optReaches_some_some]
          exact A.reaches_trans
            (A.reaches_trans ((A.reaches_iff).mpr ⟨w_back, hpc⟩) (A.reaches_of_action hLHS))
            (A.reaches_of_step hq'_step)

/-- Automaton corollary of **Lemma 3.6 (`main.tex:453-463`)**. -/
theorem lemma_3_6_automaton {α : Type u} {Q : Type u} {A : PartialDFA α Q}
    (hred : A.IsReduced) {k : ℕ} (hk : 1 ≤ k) (Φ : PartialDFA.TwoTuplePath A)
    (hsemi : Φ.IsSCCSemirestrictedPath) (hlen : Φ.length = k - 1) :
    ¬ PartialDFA.IsKTestableAutomaton k A := by
  intro hkA
  have hS := PartialDFA.isKTestableSemigroup_of_isKTestableAutomaton hred hkA
  exact lemma_3_6 hk Φ hsemi hlen (satisfiesBeta_of_isKTestableSemigroup hS)

end Papers.arxiv_2011_06253
