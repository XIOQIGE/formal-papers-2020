module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noriki Fujisato, Yuto Nakashima, Shunsuke
   Inenaga, Hideo Bannai, Masayuki Takeda, "The Parameterized Suffix Tray", arXiv:2012.10092,
   https://arxiv.org/abs/2012.10092. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10092.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Nodup

/-!
# Smallest Parameterized Encoding, P-Functions, and F-Arrays (`arXiv:2012.10092`, Sections 2 & 5)

This module formalizes Definition 4 (`speEncode`, `main.tex:278-282`), Definition 11 (`pFunc`,
`main.tex:493-501`), Definition 12 (`firstPos` and `fArray`, `main.tex:505-508`), and the
combinatorial encoding lemmas from Section 5 of Fujisato et al., *"The Parameterized Suffix Tray"*
(`arXiv:2012.10092`):

* **Lemma 5** (`\label{lem:spe_equality}`, `main.tex:553-556`): `spe_last_eq_of_prev_last`.
* **Lemma 6** (`\label{lem:f_to_spe}`, `main.tex:568-570`): repaired identity
  `spe_eq_pFuncToSpe_getElem` using index `i + |v| - k`, together with the concrete
  `$-terminated counterexample `lemma6_literal_index_counterexample` to the literal
  `T[i + |v| + k - 2]` typo in `main.tex:569`.
* **Lemma 8** (`\label{newfpos}`, `main.tex:611-618`): recurrence for `firstPos` and `fArray` under
  prepending a character.

## Main definitions

* `Papers.arxiv_2012_10092.speEncode`: smallest parameterized encoding `spe(w)` (Definition 4).
* `Papers.arxiv_2012_10092.pFuncApply` and `pFuncToSpe`: p-function `f_{q, r}` (Definition 11).
* `Papers.arxiv_2012_10092.firstPos` and `fArray`: leftmost occurrence positions and f-array
  `fpos(q)` (Definition 12).
* `Papers.arxiv_2012_10092.paramChars`, `staticChars`, `pi`, `sigma`: alphabet subsets `Π_T`,
  `Σ_T` and sizes `π`, `σ` (`main.tex:354-358`).

## Main results

* `Papers.arxiv_2012_10092.eq_speEncode_iff`, `prevEncode_eq_iff_speEncode_eq` (`main.tex:287`).
* `Papers.arxiv_2012_10092.spe_last_eq_of_prev_last` (Lemma 5, `main.tex:553-556`).
* `Papers.arxiv_2012_10092.spe_eq_pFuncToSpe_getElem` and
  `lemma6_literal_index_counterexample` (Lemma 6, `main.tex:568-570`).
* `Papers.arxiv_2012_10092.firstPos_cons_self`, `firstPos_cons_ne`, `fArray_cons_self`,
  `fArray_cons_ne` (Lemma 8, `main.tex:611-618`).
-/

public section

namespace Papers.arxiv_2012_10092

/-! ## Definition 4: Smallest Parameterized Encoding (`main.tex:278-282`) -/

section SpeEncode

variable {α β : Type*}

/-- The distinct parameterized characters occurring in `w`, listed in order of first occurrence. -/
def distinctParamsInOrder [DecidableEq α] : List (PSym α β) → List α
  | [] => []
  | .static _ :: rest => distinctParamsInOrder rest
  | .param x :: rest => x :: (distinctParamsInOrder rest).filter (· ≠ x)

theorem nodup_distinctParamsInOrder [DecidableEq α] (w : List (PSym α β)) :
    (distinctParamsInOrder w).Nodup := by
  induction w with
  | nil => exact List.nodup_nil
  | cons s rest ih =>
    cases s with
    | static c => exact ih
    | param x =>
      rw [distinctParamsInOrder, List.nodup_cons]
      exact ⟨by simp, ih.filter _⟩

theorem mem_distinctParamsInOrder_iff [DecidableEq α] {w : List (PSym α β)} {x : α} :
    x ∈ distinctParamsInOrder w ↔ PSym.param x ∈ w := by
  induction w with
  | nil => simp [distinctParamsInOrder]
  | cons s rest ih =>
    cases s with
    | static c => simp [distinctParamsInOrder, ih]
    | param y =>
      simp only [distinctParamsInOrder, List.mem_cons, List.mem_filter, ne_eq,
        PSym.param.injEq, ih]
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy]

theorem distinctParamsInOrder_append_static [DecidableEq α] (w : List (PSym α β)) (c : β) :
    distinctParamsInOrder (w ++ [.static c]) = distinctParamsInOrder w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | static c' => exact ih
    | param x => simp [distinctParamsInOrder, ih]

theorem distinctParamsInOrder_append_param [DecidableEq α] (w : List (PSym α β)) (x : α) :
    distinctParamsInOrder (w ++ [.param x]) =
      if x ∈ distinctParamsInOrder w then distinctParamsInOrder w
      else distinctParamsInOrder w ++ [x] := by
  induction w with
  | nil => simp [distinctParamsInOrder]
  | cons s rest ih =>
    cases s with
    | static c => exact ih
    | param y =>
      simp only [List.cons_append, distinctParamsInOrder, ih, List.mem_cons, List.mem_filter,
        ne_eq]
      by_cases hxy : x = y
      · subst hxy
        by_cases hmem : x ∈ distinctParamsInOrder rest
        · simp [hmem]
        · simp [hmem, List.filter_append]
      · by_cases hmem : x ∈ distinctParamsInOrder rest
        · simp [hxy, hmem]
        · simp [hxy, hmem, List.filter_append]

theorem distinctParamsInOrder_take_prefix [DecidableEq α] (w : List (PSym α β)) (k : ℕ) :
    distinctParamsInOrder (w.take k) <+: distinctParamsInOrder w := by
  induction w using List.reverseRecOn generalizing k with
  | nil => simp
  | append_singleton w a ih =>
    by_cases hk : k ≤ w.length
    · rw [List.take_append_of_le_length hk]
      have hsub := ih k
      cases a with
      | static c => rw [distinctParamsInOrder_append_static]; exact hsub
      | param x =>
        rw [distinctParamsInOrder_append_param]
        split_ifs
        · exact hsub
        · exact hsub.trans (List.prefix_append _ _)
    · have hk' : w.length + 1 ≤ k := by omega
      rw [List.take_of_length_le (by simpa using hk')]

theorem distinctParamsInOrder_length_le_card [Fintype α] [DecidableEq α] (w : List (PSym α β)) :
    (distinctParamsInOrder w).length ≤ Fintype.card α := by
  calc (distinctParamsInOrder w).length
      = (distinctParamsInOrder w).toFinset.card :=
          (List.toFinset_card_of_nodup (nodup_distinctParamsInOrder w)).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card α := rfl

/-- The `r`-th smallest element of a finite linearly ordered parameterized alphabet `α`. -/
def nthParam [Fintype α] [LinearOrder α] (r : ℕ) (hr : r < Fintype.card α) : α :=
  (Fintype.orderIsoFinOfCardEq (α := α) rfl) ⟨r, hr⟩

/-- The `0`-based lexicographical rank of a parameterized symbol `p` in `α`. -/
def paramRank [Fintype α] [LinearOrder α] (p : α) : Fin (Fintype.card α) :=
  (Fintype.orderIsoFinOfCardEq (α := α) rfl).symm p

theorem nthParam_strictMono [Fintype α] [LinearOrder α] {r₁ r₂ : ℕ}
    (h₁ : r₁ < Fintype.card α) (h₂ : r₂ < Fintype.card α) :
    nthParam (α := α) r₁ h₁ < nthParam r₂ h₂ ↔ r₁ < r₂ := by
  simp [nthParam]

theorem nthParam_injective [Fintype α] [LinearOrder α] {r₁ r₂ : ℕ}
    (h₁ : r₁ < Fintype.card α) (h₂ : r₂ < Fintype.card α)
    (heq : nthParam (α := α) r₁ h₁ = nthParam r₂ h₂) : r₁ = r₂ := by
  have := (Fintype.orderIsoFinOfCardEq (α := α) rfl).injective heq
  exact congrArg Fin.val this

@[simp] theorem paramRank_nthParam [Fintype α] [LinearOrder α] (r : ℕ)
    (hr : r < Fintype.card α) :
    (paramRank (nthParam (α := α) r hr)).val = r := by
  simp [paramRank, nthParam]

@[simp] theorem nthParam_paramRank [Fintype α] [LinearOrder α] (p : α) :
    nthParam (paramRank p).val (paramRank p).isLt = p := by
  simp [paramRank, nthParam]

theorem paramRank_lt_iff [Fintype α] [LinearOrder α] {p q : α} :
    paramRank p < paramRank q ↔ p < q := by
  simp [paramRank]

private theorem orderIso_fin_val_ge {m n : ℕ} (e : Fin m ≃o Fin n) :
    ∀ (k : ℕ) (hk : k < m), k ≤ (e ⟨k, hk⟩).val := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hlt : e ⟨k, hk'⟩ < e ⟨k + 1, hk⟩ := e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self k))
    have hle := ih hk'
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hle (Fin.lt_def.mp hlt))

/-- On `Fin n`, `nthParam r hr` is simply `⟨r, _⟩`. -/
theorem nthParam_fin {n r : ℕ} (hr : r < Fintype.card (Fin n)) :
    nthParam (α := Fin n) r hr = ⟨r, by simpa using hr⟩ := by
  let e := Fintype.orderIsoFinOfCardEq (α := Fin n) rfl
  apply Fin.ext
  have h1 : r ≤ (e ⟨r, hr⟩).val := orderIso_fin_val_ge e r hr
  have h2 : (e ⟨r, hr⟩).val ≤ (e.symm (e ⟨r, hr⟩)).val :=
    orderIso_fin_val_ge e.symm (e ⟨r, hr⟩).val (e ⟨r, hr⟩).isLt
  rw [e.symm_apply_apply] at h2
  exact Nat.le_antisymm h2 h1

/-- On `Fin n`, `(paramRank p).val = p.val`. -/
theorem paramRank_fin {n : ℕ} (p : Fin n) : (paramRank p).val = p.val := by
  have h : nthParam (α := Fin n) p.val (by simp) = p := by
    rw [nthParam_fin]
  have := congrArg (fun x => (paramRank x).val) h
  rw [paramRank_nthParam] at this
  exact this.symm

/-- The smallest parameterized encoding `spe(w)` of a p-string `w` (Definition 4,
`main.tex:278-282`): replaces the `r`-th distinct parameterized symbol in order of
first appearance by the `r`-th smallest element of `Π`, fixing `Σ`. -/
def speEncode [Fintype α] [LinearOrder α] (w : List (PSym α β)) : List (PSym α β) :=
  let ord := distinctParamsInOrder w
  w.map fun s => match s with
    | .static c => .static c
    | .param x =>
      if h : ord.idxOf x < Fintype.card α then
        .param (nthParam (ord.idxOf x) h)
      else
        .param x

@[simp] theorem length_speEncode [Fintype α] [LinearOrder α] (w : List (PSym α β)) :
    (speEncode w).length = w.length := by
  simp [speEncode]

@[simp] theorem speEncode_nil [Fintype α] [LinearOrder α] :
    speEncode (α := α) (β := β) [] = [] := by
  simp [speEncode]

private theorem idxOf_eq_of_prefix_mem {γ : Type*} [DecidableEq γ] {l₁ l₂ : List γ} {x : γ}
    (hp : l₁ <+: l₂) (hx : x ∈ l₁) : l₁.idxOf x = l₂.idxOf x := by
  rcases hp with ⟨t, rfl⟩
  induction l₁ with
  | nil => cases hx
  | cons a l₁ ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hax : a == x
    · simp [hax]
    · have hx' : x ∈ l₁ := by
        rcases List.mem_cons.mp hx with rfl | h
        · simp at hax
        · exact h
      simp [hax, ih hx']

theorem speEncode_take [Fintype α] [LinearOrder α] (w : List (PSym α β)) (k : ℕ) :
    speEncode (w.take k) = (speEncode w).take k := by
  rw [speEncode, speEncode, ← List.map_take]
  apply List.map_congr_left
  intro s hs
  cases s with
  | static c => rfl
  | param x =>
    have hx : x ∈ distinctParamsInOrder (w.take k) :=
      mem_distinctParamsInOrder_iff.mpr hs
    have hidx : (distinctParamsInOrder (w.take k)).idxOf x = (distinctParamsInOrder w).idxOf x :=
      idxOf_eq_of_prefix_mem (distinctParamsInOrder_take_prefix w k) hx
    simp only [hidx]

theorem getElem_speEncode_param [Fintype α] [LinearOrder α] (w : List (PSym α β)) {i : ℕ}
    (hi : i < w.length) {x : α} (hx : w[i] = .param x) :
    ∃ h : (distinctParamsInOrder w).idxOf x < Fintype.card α,
      (speEncode w)[i]'(by simpa [length_speEncode] using hi) =
        .param (nthParam ((distinctParamsInOrder w).idxOf x) h) := by
  have hmem : x ∈ distinctParamsInOrder w :=
    mem_distinctParamsInOrder_iff.mpr (hx ▸ List.getElem_mem hi)
  have hlt : (distinctParamsInOrder w).idxOf x < Fintype.card α :=
    lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem) (distinctParamsInOrder_length_le_card w)
  refine ⟨hlt, ?_⟩
  simp [speEncode, hx, hlt]

theorem getElem_speEncode_static [Fintype α] [LinearOrder α] (w : List (PSym α β)) {i : ℕ}
    (hi : i < w.length) {c : β} (hc : w[i] = .static c) :
    (speEncode w)[i]'(by simpa [length_speEncode] using hi) = .static c := by
  simp [speEncode, hc]

theorem pmatch_speEncode [Fintype α] [LinearOrder α] (w : List (PSym α β)) :
    PMatch w (speEncode w) := by
  apply PMatch.symm
  rw [pmatch_iff_perm_param]
  let ord := distinctParamsInOrder w
  let S : Finset α := ord.toFinset
  let T : Finset α :=
    (List.finRange ord.length).map (fun r =>
      nthParam r.val (lt_of_lt_of_le r.isLt (distinctParamsInOrder_length_le_card w))) |>.toFinset
  have htoMem : ∀ p : S,
      nthParam (ord.idxOf p.1)
        (lt_of_lt_of_le (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp p.2))
          (distinctParamsInOrder_length_le_card w)) ∈ T := by
    rintro ⟨p, hp⟩
    have hmem : p ∈ ord := List.mem_toFinset.mp hp
    have hidx : ord.idxOf p < ord.length := List.idxOf_lt_length_of_mem hmem
    simp only [T, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
    exact ⟨⟨ord.idxOf p, hidx⟩, rfl⟩
  have hinvMem : ∀ q : T, ∃ r : Fin ord.length,
      nthParam r.val (lt_of_lt_of_le r.isLt (distinctParamsInOrder_length_le_card w)) = q.1 := by
    rintro ⟨q, hq⟩
    simp only [T, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and] at hq
    exact hq
  choose invIdx hinvIdx using hinvMem
  let e : S ≃ T :=
    { toFun := fun p => ⟨nthParam (ord.idxOf p.1)
          (lt_of_lt_of_le (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp p.2))
            (distinctParamsInOrder_length_le_card w)), htoMem p⟩
      invFun := fun q => ⟨ord[(invIdx q).val]'(invIdx q).isLt,
          List.mem_toFinset.mpr (List.getElem_mem _)⟩
      left_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        have hmem : p ∈ ord := List.mem_toFinset.mp hp
        have hidx : ord.idxOf p < ord.length := List.idxOf_lt_length_of_mem hmem
        have hcard : ord.idxOf p < Fintype.card α :=
          lt_of_lt_of_le hidx (distinctParamsInOrder_length_le_card w)
        have h1 := hinvIdx ⟨nthParam (ord.idxOf p) hcard, htoMem ⟨p, hp⟩⟩
        have h2 : (invIdx ⟨nthParam (ord.idxOf p) hcard, htoMem ⟨p, hp⟩⟩).val = ord.idxOf p :=
          nthParam_injective _ hcard h1
        change ord[(invIdx ⟨nthParam (ord.idxOf p) hcard, htoMem ⟨p, hp⟩⟩).val]'(invIdx _).isLt = p
        simp only [h2, List.getElem_idxOf]
      right_inv := fun q => by
        apply Subtype.ext
        have hnodup : ord.Nodup := nodup_distinctParamsInOrder w
        have hidx : ord.idxOf (ord[(invIdx q).val]'(invIdx q).isLt) = (invIdx q).val :=
          List.Nodup.idxOf_getElem hnodup _ _
        simp only [hidx, hinvIdx q] }
  obtain ⟨g, hg⟩ := exists_perm_extending_finset_equiv e
  refine ⟨g, ?_⟩
  rw [speEncode]
  apply List.map_congr_left
  intro s hs
  cases s with
  | static c => rfl
  | param x =>
    have hmem : x ∈ ord := mem_distinctParamsInOrder_iff.mpr hs
    have hlt : ord.idxOf x < Fintype.card α :=
      lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem) (distinctParamsInOrder_length_le_card w)
    have hxS : x ∈ S := List.mem_toFinset.mpr hmem
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hlt), PSym.rename_param, hg x hxS]
    rfl

private theorem getElem_distinctParamsInOrder_lt_mem [DecidableEq α] {w : List (PSym α β)} {i : ℕ}
    (hi : i < w.length) {x : α} (hx : w[i] = .param x)
    (hfirst : ∀ j, (hj : j < i) → w[j]'(Nat.lt_trans hj hi) ≠ .param x) :
    ∀ r, (hr : r < (distinctParamsInOrder w).idxOf x) →
      ∃ (j : ℕ) (hj : j < i), w[j]'(Nat.lt_trans hj hi) =
        .param ((distinctParamsInOrder w)[r]'(Nat.lt_trans hr
          (List.idxOf_lt_length_of_mem (mem_distinctParamsInOrder_iff.mpr
            (hx ▸ List.getElem_mem hi))))) := by
  intro r hr
  have hmem : x ∈ distinctParamsInOrder w :=
    mem_distinctParamsInOrder_iff.mpr (hx ▸ List.getElem_mem hi)
  have hidx_lt : (distinctParamsInOrder w).idxOf x < (distinctParamsInOrder w).length :=
    List.idxOf_lt_length_of_mem hmem
  set y := (distinctParamsInOrder w)[r]'(Nat.lt_trans hr hidx_lt)
  have hpref : distinctParamsInOrder (w.take i) <+: distinctParamsInOrder w :=
    distinctParamsInOrder_take_prefix w i
  have hnotmem : x ∉ distinctParamsInOrder (w.take i) := by
    intro h
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (mem_distinctParamsInOrder_iff.mp h)
    simp only [List.length_take, List.getElem_take] at hj hjeq
    exact hfirst j (lt_of_lt_of_le hj (min_le_left _ _)) hjeq
  have hpref_succ : distinctParamsInOrder (w.take (i + 1)) =
      distinctParamsInOrder (w.take i) ++ [x] := by
    rw [List.take_succ_eq_append_getElem hi, hx, distinctParamsInOrder_append_param,
      ite_eq_right_iff.mpr (fun h => absurd h hnotmem)]
  have hpref_succ_le : distinctParamsInOrder (w.take (i + 1)) <+: distinctParamsInOrder w :=
    distinctParamsInOrder_take_prefix w (i + 1)
  have hidx_eq : (distinctParamsInOrder w).idxOf x = (distinctParamsInOrder (w.take i)).length := by
    have hx_in : x ∈ distinctParamsInOrder (w.take (i + 1)) := by
      rw [hpref_succ]; simp
    rw [← idxOf_eq_of_prefix_mem hpref_succ_le hx_in, hpref_succ]
    have hnd : (distinctParamsInOrder (w.take i) ++ [x]).Nodup := by
      rw [← hpref_succ]; exact nodup_distinctParamsInOrder _
    have hget :
        (distinctParamsInOrder (w.take i) ++ [x])[(distinctParamsInOrder (w.take i)).length]'(
          by simp) = x := by simp
    have := List.Nodup.idxOf_getElem hnd (distinctParamsInOrder (w.take i)).length (by simp)
    simpa [hget] using this
  have hr_lt : r < (distinctParamsInOrder (w.take i)).length := hidx_eq ▸ hr
  have hy_eq : (distinctParamsInOrder (w.take i))[r]'hr_lt = y := hpref.getElem hr_lt
  have hy_in : PSym.param y ∈ w.take i :=
    mem_distinctParamsInOrder_iff.mp (hy_eq ▸ List.getElem_mem hr_lt)
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hy_in
  simp only [List.length_take, List.getElem_take] at hj hjeq
  exact ⟨j, lt_of_lt_of_le hj (min_le_left _ _), hjeq⟩

private theorem list_lt_of_first_diff {γ : Type*} [LinearOrder γ] {u v : List γ}
    (hlen : u.length = v.length) {i : ℕ} (hi : i < u.length)
    (hpre : ∀ j, (hj : j < i) →
      u[j]'(Nat.lt_trans hj hi) = v[j]'(Nat.lt_trans hj (hlen ▸ hi)))
    (hlt : u[i] < v[i]'(hlen ▸ hi)) : u < v := by
  induction u generalizing v i with
  | nil => simp at hi
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      cases i with
      | zero => exact List.Lex.rel hlt
      | succ i =>
        have hab : a = b := hpre 0 (Nat.zero_lt_succ i)
        subst hab
        exact List.Lex.cons (ih (by simpa using hlen) (by simpa using hi)
          (fun j hj => hpre (j + 1) (Nat.succ_lt_succ hj)) (by simpa using hlt))

/-- `spe(w)` is lexicographically smallest among all p-strings p-matching `w`. -/
theorem speEncode_le_of_pmatch [Fintype α] [LinearOrder α] [LinearOrder β]
    {w u : List (PSym α β)} (h : PMatch w u) : speEncode w ≤ u := by
  by_cases heq : speEncode w = u
  · exact heq.le
  · apply le_of_lt
    obtain ⟨g, hwu⟩ := pmatch_iff_perm_param.mp (PMatch.symm h)
    have hlen : (speEncode w).length = u.length := by
      rw [length_speEncode, h.length_eq]
    have hex : ∃ i, ∃ hi : i < (speEncode w).length, (speEncode w)[i] ≠ u[i]'(hlen ▸ hi) := by
      by_contra hall
      push Not at hall
      exact heq (List.ext_getElem hlen fun i hi _ => hall i hi)
    classical
    let i := Nat.find hex
    have hi_spec : ∃ hi : i < (speEncode w).length, (speEncode w)[i] ≠ u[i]'(hlen ▸ hi) :=
      Nat.find_spec hex
    obtain ⟨hi, hne⟩ := hi_spec
    have hiw : i < w.length := by simpa [length_speEncode] using hi
    have hpre : ∀ j, (hj : j < i) →
        (speEncode w)[j]'(Nat.lt_trans hj hi) = u[j]'(Nat.lt_trans hj (hlen ▸ hi)) := fun j hj => by
      by_contra hneq
      exact Nat.find_min hex hj ⟨Nat.lt_trans hj hi, hneq⟩
    refine list_lt_of_first_diff hlen hi hpre ?_
    cases hwi : w[i] with
    | static c =>
      have hs : (speEncode w)[i] = .static c := getElem_speEncode_static w hiw hwi
      have hu : u[i]'(hlen ▸ hi) = .static c := by
        have := congrArg (fun l => l[i]?) hwu
        simp only [List.getElem?_eq_getElem (hlen ▸ hi), List.getElem?_map,
          List.getElem?_eq_getElem hiw, hwi, Option.map_some, PSym.rename_static,
          Option.some.injEq] at this
        exact this
      exact absurd (hs.trans hu.symm) hne
    | param x =>
      obtain ⟨hlt_idx, hspe_i⟩ := getElem_speEncode_param w hiw hwi
      have hu_i : u[i]'(hlen ▸ hi) = .param (g x) := by
        have := congrArg (fun l => l[i]?) hwu
        simp only [List.getElem?_eq_getElem (hlen ▸ hi), List.getElem?_map,
          List.getElem?_eq_getElem hiw, hwi, Option.map_some, PSym.rename_param,
          Option.some.injEq] at this
        exact this
      have hfirst : ∀ j, (hj : j < i) → w[j]'(Nat.lt_trans hj hiw) ≠ .param x := by
        intro j hj hwxj
        obtain ⟨hlt_j, hspe_j⟩ := getElem_speEncode_param w (Nat.lt_trans hj hiw) hwxj
        have hu_j : u[j]'(Nat.lt_trans hj (hlen ▸ hi)) = .param (g x) := by
          have := congrArg (fun l => l[j]?) hwu
          simp only [List.getElem?_eq_getElem (Nat.lt_trans hj (hlen ▸ hi)), List.getElem?_map,
            List.getElem?_eq_getElem (Nat.lt_trans hj hiw), hwxj, Option.map_some,
            PSym.rename_param, Option.some.injEq] at this
          exact this
        have heq_j := hpre j hj
        rw [hspe_j, hu_j] at heq_j
        exact hne (by rw [hspe_i, hu_i]; exact heq_j)
      have hrank_ge : (distinctParamsInOrder w).idxOf x ≤ (paramRank (g x)).val := by
        by_contra hlt_rank
        push Not at hlt_rank
        obtain ⟨j, hji, hwj⟩ := getElem_distinctParamsInOrder_lt_mem hiw hwi hfirst
          (paramRank (g x)).val hlt_rank
        have hidx_x_lt : (distinctParamsInOrder w).idxOf x < (distinctParamsInOrder w).length :=
          List.idxOf_lt_length_of_mem (mem_distinctParamsInOrder_iff.mpr
            (hwi ▸ List.getElem_mem hiw))
        set y := (distinctParamsInOrder w)[(paramRank (g x)).val]'(
          Nat.lt_trans hlt_rank hidx_x_lt)
        obtain ⟨hlt_y, hspe_j⟩ := getElem_speEncode_param w (Nat.lt_trans hji hiw) hwj
        have hidx_y : (distinctParamsInOrder w).idxOf y = (paramRank (g x)).val :=
          List.Nodup.idxOf_getElem (nodup_distinctParamsInOrder w) _ _
        have hu_j : u[j]'(Nat.lt_trans hji (hlen ▸ hi)) = .param (g y) := by
          have := congrArg (fun l => l[j]?) hwu
          simp only [List.getElem?_eq_getElem (Nat.lt_trans hji (hlen ▸ hi)), List.getElem?_map,
            List.getElem?_eq_getElem (Nat.lt_trans hji hiw), hwj, Option.map_some,
            PSym.rename_param, Option.some.injEq] at this
          exact this
        have hprej := hpre j hji
        rw [hspe_j, hu_j] at hprej
        simp only [hidx_y, nthParam_paramRank, PSym.param.injEq] at hprej
        have hxy : x = y := g.injective hprej
        exact hfirst j hji (by rw [hwj, hxy])
      rw [hspe_i, hu_i, PSym.param_lt_param_iff]
      have hne_val : nthParam ((distinctParamsInOrder w).idxOf x) hlt_idx ≠ g x := by
        intro hgx
        exact hne (by rw [hspe_i, hu_i, hgx])
      rw [← paramRank_lt_iff, Fin.lt_def, paramRank_nthParam]
      have hne_rank : (distinctParamsInOrder w).idxOf x ≠ (paramRank (g x)).val := by
        intro hr
        apply hne_val
        have hfin : (⟨(distinctParamsInOrder w).idxOf x, hlt_idx⟩ : Fin (Fintype.card α)) =
            paramRank (g x) := Fin.ext hr
        have := congrArg (fun k : Fin (Fintype.card α) =>
          nthParam (α := α) k.val k.isLt) hfin
        simpa [nthParam_paramRank] using this
      omega

/-- **Exact characterization of `spe(w)` (Definition 4, `main.tex:278-282`)**:
`u = spe(w)` iff `w ≈ u` and `u` is lexicographically smallest among all p-strings
p-matching `w`. -/
theorem eq_speEncode_iff [Fintype α] [LinearOrder α] [LinearOrder β]
    {w u : List (PSym α β)} :
    u = speEncode w ↔ PMatch w u ∧ ∀ v, PMatch w v → u ≤ v := by
  constructor
  · rintro rfl
    exact ⟨pmatch_speEncode w, fun _ hv => speEncode_le_of_pmatch hv⟩
  · rintro ⟨hwu, hmin⟩
    exact le_antisymm (hmin (speEncode w) (pmatch_speEncode w)) (speEncode_le_of_pmatch hwu)

/-- `spe(w₁) = spe(w₂) ↔ w₁ ≈ w₂` (`main.tex:287`). -/
theorem speEncode_eq_iff_pmatch [Fintype α] [LinearOrder α] [LinearOrder β]
    {w₁ w₂ : List (PSym α β)} :
    speEncode w₁ = speEncode w₂ ↔ PMatch w₁ w₂ := by
  constructor
  · intro h
    exact (pmatch_speEncode w₁).trans (h ▸ (pmatch_speEncode w₂).symm)
  · intro h
    exact le_antisymm
      (speEncode_le_of_pmatch (h.trans (pmatch_speEncode w₂)))
      (speEncode_le_of_pmatch (h.symm.trans (pmatch_speEncode w₁)))

/-- **Fundamental equivalence (`main.tex:287`)**:
`prev(w₁) = prev(w₂) ↔ spe(w₁) = spe(w₂) ↔ w₁ ≈ w₂`. -/
theorem prevEncode_eq_iff_speEncode_eq [Fintype α] [LinearOrder α] [LinearOrder β]
    {w₁ w₂ : List (PSym α β)} :
    prevEncode w₁ = prevEncode w₂ ↔ speEncode w₁ = speEncode w₂ :=
  prevEncode_eq_iff_pmatch.trans speEncode_eq_iff_pmatch.symm

theorem speEncode_idem [Fintype α] [LinearOrder α] [LinearOrder β] (w : List (PSym α β)) :
    speEncode (speEncode w) = speEncode w :=
  speEncode_eq_iff_pmatch.mpr (pmatch_speEncode w).symm

/-- Number of distinct parameterized characters appearing in `w`. -/
@[expose] def distinctParamCount [DecidableEq α] (w : List (PSym α β)) : ℕ :=
  (distinctParamsInOrder w).length

theorem length_distinctParamsInOrder [DecidableEq α] (w : List (PSym α β)) :
    (distinctParamsInOrder w).length = distinctParamCount w := rfl

/-- The finite set `Π_w` of parameterized characters occurring in `w` (`main.tex:354`). -/
def paramChars [DecidableEq α] (w : List (PSym α β)) : Finset α :=
  (w.filterMap fun s => match s with | .param x => some x | .static _ => none).toFinset

/-- The finite set `Σ_w` of static characters occurring in `w` (`main.tex:355`). -/
def staticChars [DecidableEq β] (w : List (PSym α β)) : Finset β :=
  (w.filterMap fun s => match s with | .param _ => none | .static c => some c).toFinset

/-- Number `π = |Π_T|` of distinct parameterized characters in `T` (`main.tex:358`). -/
@[expose] def pi [DecidableEq α] (T : List (PSym α β)) : ℕ := (paramChars T).card

/-- Number `σ = |Σ_T|` of distinct static characters in `T` (`main.tex:358`). -/
@[expose] def sigma [DecidableEq β] (T : List (PSym α β)) : ℕ := (staticChars T).card

theorem card_paramChars [DecidableEq α] (T : List (PSym α β)) :
    (paramChars T).card = pi T := rfl

theorem card_staticChars [DecidableEq β] (T : List (PSym α β)) :
    (staticChars T).card = sigma T := rfl

theorem mem_paramChars_iff [DecidableEq α] {w : List (PSym α β)} {x : α} :
    x ∈ paramChars w ↔ PSym.param x ∈ w := by
  simp only [paramChars, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    cases s with
    | param y => simp only [Option.some.injEq] at h; exact h ▸ hs
    | static _ => simp at h
  · intro hx; exact ⟨.param x, hx, rfl⟩

theorem mem_staticChars_iff [DecidableEq β] {w : List (PSym α β)} {c : β} :
    c ∈ staticChars w ↔ PSym.static c ∈ w := by
  simp only [staticChars, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    cases s with
    | param _ => simp at h
    | static c' => simp only [Option.some.injEq] at h; exact h ▸ hs
  · intro hc; exact ⟨.static c, hc, rfl⟩

theorem distinctParamCount_eq_pi [DecidableEq α] (w : List (PSym α β)) :
    distinctParamCount w = pi w := by
  rw [distinctParamCount, pi, ← List.toFinset_card_of_nodup (nodup_distinctParamsInOrder w)]
  congr 1
  ext x
  rw [List.mem_toFinset, mem_distinctParamsInOrder_iff, mem_paramChars_iff]

theorem sigma_pos_of_hasEndMarker [LinearOrder β] {T : List (PSym α β)} {dollar : β}
    (hend : HasEndMarker T dollar) : 0 < sigma T := by
  rw [sigma]
  refine Finset.card_pos.mpr ⟨dollar, mem_staticChars_iff.mpr ?_⟩
  rw [← hend.last_eq]
  exact List.getElem_mem _

theorem distinctParamCount_le_pi_of_sublist [DecidableEq α] {v T : List (PSym α β)}
    (hsub : ∀ x, PSym.param x ∈ v → PSym.param x ∈ T) :
    distinctParamCount v ≤ pi T := by
  rw [distinctParamCount_eq_pi, pi, pi]
  exact Finset.card_le_card fun x hx =>
    mem_paramChars_iff.mpr (hsub x (mem_paramChars_iff.mp hx))

theorem distinctParamCount_eq_of_pmatch [DecidableEq α] {x y : List (PSym α β)}
    (h : PMatch x y) : distinctParamCount x = distinctParamCount y := by
  obtain ⟨g, rfl⟩ := pmatch_iff_perm_param.mp h
  rw [distinctParamCount_eq_pi, distinctParamCount_eq_pi, pi, pi]
  have heq : paramChars (y.map (PSym.rename g)) = (paramChars y).image g := by
    ext q
    simp only [mem_paramChars_iff, Finset.mem_image, List.mem_map]
    constructor
    · rintro ⟨s, hs, hgs⟩
      cases s with
      | param p =>
        simp only [PSym.rename_param, PSym.param.injEq] at hgs
        exact ⟨p, hs, hgs⟩
      | static _ => simp at hgs
    · rintro ⟨p, hp, rfl⟩
      exact ⟨.param p, hp, rfl⟩
  rw [heq, Finset.card_image_of_injective _ g.injective]

theorem paramRank_speEncode_lt [Fintype α] [LinearOrder α] (w : List (PSym α β)) {i : ℕ}
    (hi : i < w.length) {p : α}
    (hp : (speEncode w)[i]'(by simpa [length_speEncode] using hi) = .param p) :
    (paramRank p).val < distinctParamCount w := by
  cases hwi : w[i] with
  | static c =>
    rw [getElem_speEncode_static w hi hwi] at hp; cases hp
  | param x =>
    obtain ⟨hlt, hspe⟩ := getElem_speEncode_param w hi hwi
    rw [hspe, PSym.param.injEq] at hp
    rw [← hp, paramRank_nthParam, distinctParamCount]
    exact List.idxOf_lt_length_of_mem (mem_distinctParamsInOrder_iff.mpr
      (hwi ▸ List.getElem_mem hi))

/-- Appending a parameterized symbol `nthParam r` to `spe(v)` yields `prev`-distance `0` iff
`r ≥ distinctParamCount v`. -/
theorem prevEncode_speEncode_append_param_fresh [Fintype α] [LinearOrder α] [DecidableEq β]
    (v : List (PSym α β)) {r : ℕ} (hr : r < Fintype.card α)
    (hge : distinctParamCount v ≤ r) :
    prevEncode (speEncode v ++ [.param (nthParam r hr)]) = prevEncode v ++ [.dist 0] := by
  apply List.ext_getElem
  · simp [length_prevEncode, length_speEncode]
  · intro i hi₁ hi₂
    simp only [length_prevEncode, List.length_append, length_speEncode,
      List.length_singleton] at hi₁ hi₂
    by_cases hlt : i < v.length
    · rw [List.getElem_append_left (by rw [length_prevEncode]; exact hlt)]
      have htake : (prevEncode (speEncode v ++ [.param (nthParam r hr)])).take v.length =
          prevEncode v := by
        rw [← prevEncode_take, List.take_left' (length_speEncode v),
          prevEncode_eq_iff_pmatch.mpr (pmatch_speEncode v).symm]
      have hget := congrArg (fun l => l[i]?) htake
      rw [List.getElem?_take_of_lt hlt,
        List.getElem?_eq_getElem (by rw [length_prevEncode, List.length_append,
          length_speEncode, List.length_singleton]; omega),
        List.getElem?_eq_getElem (by rw [length_prevEncode]; exact hlt)] at hget
      exact Option.some.inj hget
    · have hi_eq : i = v.length := by omega
      subst hi_eq
      rw [List.getElem_append_right (by simp [length_prevEncode]), getElem_prevEncode]
      have hlast : (speEncode v ++ [.param (nthParam r hr)])[v.length]'(by
          simp [length_speEncode]) = .param (nthParam r hr) := by
        simp [length_speEncode]
      have hnone : lastParamPosBefore (speEncode v ++ [.param (nthParam r hr)])
          (nthParam r hr) v.length = none := by
        rw [lastParamPosBefore_eq_none_iff]
        intro j hj hjl heq
        rw [List.getElem_append_left (by rw [length_speEncode]; exact hj)] at heq
        have hlt_r := paramRank_speEncode_lt v hj heq
        rw [paramRank_nthParam] at hlt_r
        omega
      rw [prevSymAt_param_none _ _ hlast hnone]
      simp [length_prevEncode]

/-- Appending a static character `c` to `spe(v)` appends `.static c` to `prev(v)`. -/
theorem prevEncode_speEncode_append_static [Fintype α] [LinearOrder α] [DecidableEq β]
    (v : List (PSym α β)) (c : β) :
    prevEncode (speEncode v ++ [.static c]) = prevEncode v ++ [.static c] := by
  apply List.ext_getElem
  · simp [length_prevEncode, length_speEncode]
  · intro i hi₁ hi₂
    simp only [length_prevEncode, List.length_append, length_speEncode,
      List.length_singleton] at hi₁ hi₂
    by_cases hlt : i < v.length
    · rw [List.getElem_append_left (by rw [length_prevEncode]; exact hlt)]
      have htake : (prevEncode (speEncode v ++ [.static c])).take v.length = prevEncode v := by
        rw [← prevEncode_take, List.take_left' (length_speEncode v),
          prevEncode_eq_iff_pmatch.mpr (pmatch_speEncode v).symm]
      have hget := congrArg (fun l => l[i]?) htake
      rw [List.getElem?_take_of_lt hlt,
        List.getElem?_eq_getElem (by rw [length_prevEncode, List.length_append,
          length_speEncode, List.length_singleton]; omega),
        List.getElem?_eq_getElem (by rw [length_prevEncode]; exact hlt)] at hget
      exact Option.some.inj hget
    · have hi_eq : i = v.length := by omega
      subst hi_eq
      rw [List.getElem_append_right (by simp [length_prevEncode]), getElem_prevEncode]
      have hlast : (speEncode v ++ [.static c])[v.length]'(by simp [length_speEncode]) =
          .static c := by
        simp [length_speEncode]
      rw [prevSymAt_static _ _ hlast]
      simp [length_prevEncode]

/-- For any pattern prefix `P[:i+1]` with `prev(P[:i]) = prev(v)`,
`prev(spe(v) ++ [spe(P)[i]]) = prev(P[:i+1])`. -/
theorem prevEncode_speEncode_append_spe_next [Fintype α] [LinearOrder α] [LinearOrder β]
    {v P : List (PSym α β)} {i : ℕ} (hi : i < P.length)
    (hprev : prevEncode (P.take i) = prevEncode v) :
    prevEncode (speEncode v ++ [(speEncode P)[i]'(by simpa [length_speEncode] using hi)]) =
      prevEncode (P.take (i + 1)) := by
  have hspe_eq : speEncode v = speEncode (P.take i) :=
    (prevEncode_eq_iff_speEncode_eq.mp hprev).symm
  rw [hspe_eq]
  have hcat : speEncode (P.take i) ++ [(speEncode P)[i]'(by simpa [length_speEncode] using hi)] =
      speEncode (P.take (i + 1)) := by
    rw [speEncode_take, speEncode_take, List.take_succ_eq_append_getElem
      (by simpa [length_speEncode] using hi)]
  rw [hcat]
  exact prevEncode_eq_iff_pmatch.mpr (pmatch_speEncode (P.take (i + 1))).symm

end SpeEncode

/-! ## Definition 11: P-Function (`main.tex:493-501`) -/

section PFunction

variable {α β : Type*}

/-- The p-function `f_{q, r} : Σ ∪ Π → Σ ∪ Π` transforming `q` to `r` when `q ≈ r`
(Definition 11, `main.tex:493-501`): maps each symbol `s` occurring in `q` to `r[q.idxOf s]`
and leaves symbols not occurring in `q` fixed. -/
def pFuncApply [DecidableEq α] [DecidableEq β] (q r : List (PSym α β))
    (s : PSym α β) : PSym α β :=
  let idx := q.idxOf s
  if h : idx < r.length then r[idx] else s

/-- `pFuncApply q r` maps `q[i]` to `r[i]` for every position `i < q.length` whenever `q ≈ r`. -/
theorem pFuncApply_getElem [DecidableEq α] [DecidableEq β] {q r : List (PSym α β)}
    (hpm : PMatch q r) {i : ℕ} (hi : i < q.length) :
    pFuncApply q r q[i] = r[i]'(hpm.length_eq ▸ hi) := by
  obtain ⟨f, _, hqr⟩ := pmatch_iff.mp (PMatch.symm hpm)
  have hmem : q[i] ∈ q := List.getElem_mem hi
  have hidx_lt : q.idxOf q[i] < q.length := List.idxOf_lt_length_of_mem hmem
  have hidx_r : q.idxOf q[i] < r.length := hpm.length_eq ▸ hidx_lt
  rw [pFuncApply, dite_eq_left_of_eq_true (eq_true hidx_r)]
  have hget_idx : q[q.idxOf q[i]]'hidx_lt = q[i] := List.getElem_idxOf hidx_lt
  have hr1 : r[q.idxOf q[i]]'hidx_r = f q[q.idxOf q[i]] := by
    have := congrArg (fun l => l[q.idxOf q[i]]?) hqr
    rw [List.getElem?_eq_getElem hidx_r, List.getElem?_map,
      List.getElem?_eq_getElem hidx_lt, Option.map_some] at this
    exact Option.some.inj this
  have hr2 : r[i]'(hpm.length_eq ▸ hi) = f q[i] := by
    have := congrArg (fun l => l[i]?) hqr
    rw [List.getElem?_eq_getElem (hpm.length_eq ▸ hi), List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some] at this
    exact Option.some.inj this
  rw [hr1, hr2, hget_idx]

/-- The specialized p-function `f_{q, spe(q)}` transforming `q` to `spe(q)`. -/
def pFuncToSpe [Fintype α] [LinearOrder α] [DecidableEq β] (q : List (PSym α β))
    (s : PSym α β) : PSym α β :=
  pFuncApply q (speEncode q) s

theorem pFuncToSpe_getElem [Fintype α] [LinearOrder α] [DecidableEq β] (q : List (PSym α β))
    {i : ℕ} (hi : i < q.length) :
    pFuncToSpe q q[i] = (speEncode q)[i]'(by simpa [length_speEncode] using hi) :=
  pFuncApply_getElem (pmatch_speEncode q) hi

theorem pFuncToSpe_param [Fintype α] [LinearOrder α] [DecidableEq β] {q : List (PSym α β)}
    {x : α} (hx : PSym.param x ∈ q) :
    ∃ h : (distinctParamsInOrder q).idxOf x < Fintype.card α,
      pFuncToSpe q (.param x) = .param (nthParam ((distinctParamsInOrder q).idxOf x) h) := by
  obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨hlt, hspe⟩ := getElem_speEncode_param q hi hqi
  refine ⟨hlt, ?_⟩
  rw [← hqi, pFuncToSpe_getElem q hi, hspe]

theorem pFuncToSpe_static [Fintype α] [LinearOrder α] [DecidableEq β] (q : List (PSym α β))
    (c : β) : pFuncToSpe q (.static c) = .static c := by
  by_cases hc : PSym.static c ∈ q
  · obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hc
    rw [← hqi, pFuncToSpe_getElem q hi, getElem_speEncode_static q hi hqi, hqi]
  · rw [pFuncToSpe, pFuncApply]
    have hnot : ¬ (q.idxOf (.static c) < (speEncode q).length) := by
      rw [length_speEncode]
      intro hlt
      exact hc (List.idxOf_lt_length_iff.mp hlt)
    rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-- Key prefix-invariance of `f_{q, spe(q)}`: on every symbol occurring in `q.take d`,
`f_{q.take d, spe(q.take d)}` agrees with `f_{q, spe(q)}`. -/
theorem pFuncToSpe_take_eq [Fintype α] [LinearOrder α] [DecidableEq β] {q : List (PSym α β)}
    {d : ℕ} {s : PSym α β} (hs : s ∈ q.take d) :
    pFuncToSpe (q.take d) s = pFuncToSpe q s := by
  obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hs
  have hiq : i < q.length := lt_of_lt_of_le hi (by simp)
  have hid : i < d := by
    simp only [List.length_take] at hi; exact lt_of_lt_of_le hi (min_le_left _ _)
  rw [List.getElem_take] at hqi
  rw [← hqi]
  have h1 : pFuncToSpe (q.take d) (q.take d)[i] =
      (speEncode (q.take d))[i]'(by rw [length_speEncode]; exact hi) :=
    pFuncToSpe_getElem (q.take d) hi
  simp only [List.getElem_take] at h1
  rw [h1, pFuncToSpe_getElem q hiq]
  have hget := congrArg (fun l => l[i]?) (speEncode_take q d)
  rw [List.getElem?_eq_getElem (by rw [length_speEncode]; exact hi),
    List.getElem?_take_of_lt hid,
    List.getElem?_eq_getElem (by rw [length_speEncode]; exact hiq)] at hget
  exact Option.some.inj hget

end PFunction

/-! ## Definition 12: F-Array (`main.tex:505-508`) and Lemma 8 -/

section FArray

variable {α β : Type*}

private theorem list_idxOf_getElem_le {γ : Type*} [DecidableEq γ] :
    ∀ (l : List γ) (i : ℕ) (hi : i < l.length), l.idxOf l[i] ≤ i
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: l, 0, _ => by simp
  | a :: l, i + 1, hi => by
    simp only [List.getElem_cons_succ, List.idxOf_cons]
    by_cases h : a == l[i]'(by simpa using hi)
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact Nat.succ_le_succ (list_idxOf_getElem_le l i (by simpa using hi))

/-- Leftmost 1-based occurrence position `i_{q, s}` of symbol `s` in `q`, with sentinel
`q.length + 1` when `s` does not occur in `q` (Definition 12, `main.tex:505-508`). -/
@[expose] def firstPos [DecidableEq α] [DecidableEq β] (q : List (PSym α β))
    (s : PSym α β) : ℕ :=
  q.idxOf s + 1

theorem firstPos_eq_idxOf_add_one [DecidableEq α] [DecidableEq β] (q : List (PSym α β))
    (s : PSym α β) :
    firstPos q s = q.idxOf s + 1 := rfl

/-- **Lemma 8, first equation (`\label{newfpos}`, `main.tex:611-618`)**:
`fpos(x q)[rank(x)] = 1`. -/
theorem firstPos_cons_self [DecidableEq α] [DecidableEq β] (x : PSym α β)
    (q : List (PSym α β)) :
    firstPos (x :: q) x = 1 := by
  simp [firstPos]

/-- **Lemma 8, second equation (`\label{newfpos}`, `main.tex:611-618`)**:
for any `x ≠ y`, `fpos(x q)[rank(y)] = fpos(q)[rank(y)] + 1`.
Holds unconditionally for all `x, y ∈ Π ∪ Σ` with `x ≠ y`
(using sentinel `|q| + 1` when `y ∉ q`). -/
theorem firstPos_cons_ne [DecidableEq α] [DecidableEq β] {x y : PSym α β} (hxy : x ≠ y)
    (q : List (PSym α β)) :
    firstPos (x :: q) y = firstPos q y + 1 := by
  simp [firstPos, List.idxOf_cons_ne q hxy]

theorem firstPos_le_length_iff [DecidableEq α] [DecidableEq β] {q : List (PSym α β)}
    {s : PSym α β} : firstPos q s ≤ q.length ↔ s ∈ q := by
  rw [firstPos, Nat.succ_le_iff]
  exact List.idxOf_lt_length_iff

theorem firstPos_le_take_iff [DecidableEq α] [DecidableEq β] {q : List (PSym α β)}
    {d : ℕ} (hd : d ≤ q.length) {s : PSym α β} :
    firstPos q s ≤ d ↔ s ∈ q.take d := by
  rw [firstPos, Nat.succ_le_iff]
  constructor
  · intro hlt
    have hltq : q.idxOf s < q.length := lt_of_lt_of_le hlt hd
    have hlt_take : q.idxOf s < (q.take d).length := by
      rw [List.length_take]; exact lt_min hlt hltq
    have hget : (q.take d)[q.idxOf s]'hlt_take = s := by
      rw [List.getElem_take]; exact List.getElem_idxOf hltq
    exact hget ▸ List.getElem_mem hlt_take
  · intro hmem
    obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hmem
    simp only [List.length_take, List.getElem_take] at hi hqi
    have hle : q.idxOf s ≤ i := by
      have hiq : i < q.length := lt_of_lt_of_le hi (min_le_right _ _)
      rw [← hqi]
      exact list_idxOf_getElem_le q i hiq
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hi (min_le_left _ _))

/-- Order of first occurrence in `q` is strictly equivalent to increasing `firstPos q`. -/
theorem idxOf_distinctParamsInOrder_lt_iff_firstPos_lt [DecidableEq α] [DecidableEq β]
    {q : List (PSym α β)} {x y : α}
    (hx : PSym.param x ∈ q) (hy : PSym.param y ∈ q) :
    (distinctParamsInOrder q).idxOf x < (distinctParamsInOrder q).idxOf y ↔
      firstPos q (.param x) < firstPos q (.param y) := by
  have hx_lt : q.idxOf (.param x) < q.length := List.idxOf_lt_length_of_mem hx
  have hy_lt : q.idxOf (.param y) < q.length := List.idxOf_lt_length_of_mem hy
  have hfirst_lt : ∀ a b : α, PSym.param a ∈ q → PSym.param b ∈ q →
      q.idxOf (.param a) < q.idxOf (.param b) →
      (distinctParamsInOrder q).idxOf a < (distinctParamsInOrder q).idxOf b := by
    intro a b ha hb hab
    have hbd : q.idxOf (.param b) ≤ q.length := Nat.le_of_lt (List.idxOf_lt_length_of_mem hb)
    have hpref : distinctParamsInOrder (q.take (q.idxOf (.param b))) <+: distinctParamsInOrder q :=
      distinctParamsInOrder_take_prefix q (q.idxOf (.param b))
    have ha_in : a ∈ distinctParamsInOrder (q.take (q.idxOf (.param b))) := by
      rw [mem_distinctParamsInOrder_iff, ← firstPos_le_take_iff hbd, firstPos]
      omega
    have hb_notin : b ∉ distinctParamsInOrder (q.take (q.idxOf (.param b))) := by
      rw [mem_distinctParamsInOrder_iff, ← firstPos_le_take_iff hbd, firstPos]
      omega
    have hidx_a : (distinctParamsInOrder q).idxOf a <
        (distinctParamsInOrder (q.take (q.idxOf (.param b)))).length := by
      rw [← idxOf_eq_of_prefix_mem hpref ha_in]
      exact List.idxOf_lt_length_of_mem ha_in
    have hidx_b : (distinctParamsInOrder (q.take (q.idxOf (.param b)))).length ≤
        (distinctParamsInOrder q).idxOf b := by
      by_contra hlt'
      push Not at hlt'
      set L := distinctParamsInOrder (q.take (q.idxOf (.param b)))
      have hget : L[(distinctParamsInOrder q).idxOf b]'hlt' = b := by
        have h1 := hpref.getElem hlt'
        rw [List.getElem_idxOf
          (List.idxOf_lt_length_of_mem (mem_distinctParamsInOrder_iff.mpr hb))] at h1
        exact h1
      have hmem_b : b ∈ L := by
        rw [← hget]
        exact List.getElem_mem hlt'
      exact hb_notin hmem_b
    omega
  constructor
  · intro hlt
    rw [firstPos, firstPos, Nat.add_lt_add_iff_right]
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with heq | hgt
    · have hxy : x = y := by
        have h1 : q[q.idxOf (.param x)]'hx_lt = .param x := List.getElem_idxOf hx_lt
        have h2 : q[q.idxOf (.param y)]'hy_lt = .param y := List.getElem_idxOf hy_lt
        have h1' : q[q.idxOf (.param y)]'hy_lt = .param x := by
          have := congrArg (fun k => q[k]?) heq
          rw [List.getElem?_eq_getElem hy_lt, List.getElem?_eq_getElem hx_lt] at this
          exact (Option.some.inj this).trans h1
        exact PSym.param.inj (h1'.symm.trans h2)
      subst hxy
      exact Nat.lt_irrefl _ hlt
    · have := hfirst_lt y x hy hx hgt
      omega
  · intro hlt
    rw [firstPos, firstPos, Nat.add_lt_add_iff_right] at hlt
    exact hfirst_lt x y hx hy hlt

/-- Sorted list of distinct parameterized characters `Π_T` occurring in `T`. -/
def sortedParams [LinearOrder α] (T : List (PSym α β)) : List α :=
  (paramChars T).sort (· ≤ ·)

/-- Sorted list of distinct static characters `Σ_T` occurring in `T`. -/
def sortedStatics [LinearOrder β] (T : List (PSym α β)) : List β :=
  (staticChars T).sort (· ≤ ·)

@[simp] theorem length_sortedParams [LinearOrder α] (T : List (PSym α β)) :
    (sortedParams T).length = pi T := by
  simp [sortedParams, pi]

@[simp] theorem length_sortedStatics [LinearOrder β] (T : List (PSym α β)) :
    (sortedStatics T).length = sigma T := by
  simp [sortedStatics, sigma]

theorem mem_sortedParams_iff [LinearOrder α] (T : List (PSym α β)) (x : α) :
    x ∈ sortedParams T ↔ x ∈ paramChars T := by
  rw [sortedParams, Finset.mem_sort]

theorem mem_sortedStatics_iff [LinearOrder β] (T : List (PSym α β)) (c : β) :
    c ∈ sortedStatics T ↔ c ∈ staticChars T := by
  rw [sortedStatics, Finset.mem_sort]

theorem nodup_sortedParams [LinearOrder α] (T : List (PSym α β)) :
    (sortedParams T).Nodup := by
  rw [sortedParams]; exact Finset.sort_nodup _ _

theorem nodup_sortedStatics [LinearOrder β] (T : List (PSym α β)) :
    (sortedStatics T).Nodup := by
  rw [sortedStatics]; exact Finset.sort_nodup _ _

theorem pairwise_lt_sortedParams [LinearOrder α] (T : List (PSym α β)) :
    (sortedParams T).Pairwise (· < ·) := by
  rw [sortedParams]
  exact ((Finset.pairwise_sort (paramChars T) (· ≤ ·)).and
    (Finset.sort_nodup (paramChars T) (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

theorem pairwise_lt_sortedStatics [LinearOrder β] (T : List (PSym α β)) :
    (sortedStatics T).Pairwise (· < ·) := by
  rw [sortedStatics]
  exact ((Finset.pairwise_sort (staticChars T) (· ≤ ·)).and
    (Finset.sort_nodup (staticChars T) (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

/-- The 0-based lexicographical rank of `x ∈ Π_T` in `Π_T`. -/
def rankInPiT [LinearOrder α] (T : List (PSym α β)) (x : α) : ℕ :=
  (sortedParams T).idxOf x

/-- The 0-based lexicographical rank of `c ∈ Σ_T` in `Σ_T`. -/
def rankInSigmaT [LinearOrder β] (T : List (PSym α β)) (c : β) : ℕ :=
  (sortedStatics T).idxOf c

theorem rankInPiT_eq [LinearOrder α] (T : List (PSym α β)) (x : α) :
    rankInPiT T x = (sortedParams T).idxOf x := by
  rw [rankInPiT]

theorem rankInSigmaT_eq [LinearOrder β] (T : List (PSym α β)) (c : β) :
    rankInSigmaT T c = (sortedStatics T).idxOf c := by
  rw [rankInSigmaT]

/-- The f-array `fpos(q)` of length `π = |Π_T|` (Definition 12, `main.tex:505-508`):
entry `r` (`0 ≤ r < π`) stores the leftmost 1-based position of the `r`-th smallest symbol of `Π_T`
in `q` (or `q.length + 1` if absent). -/
def fArray [LinearOrder α] [DecidableEq β] (T q : List (PSym α β)) : List ℕ :=
  (sortedParams T).map fun x => firstPos q (.param x)

@[simp] theorem length_fArray [LinearOrder α] [DecidableEq β] (T q : List (PSym α β)) :
    (fArray T q).length = pi T := by
  simp [fArray]

theorem getElem_fArray [LinearOrder α] [DecidableEq β] (T q : List (PSym α β)) {r : ℕ}
    (hr : r < (fArray T q).length) :
    (fArray T q)[r] =
      firstPos q (.param ((sortedParams T)[r]'(by simpa [length_fArray] using hr))) := by
  simp [fArray]

/-- **Lemma 8 on `fArray` (`\label{newfpos}`, `main.tex:614-617`)**:
for `x ∈ Π_T`, `fpos(x q)[rank(x)] = 1`. -/
theorem fArray_cons_self [LinearOrder α] [DecidableEq β] {T q : List (PSym α β)} {x : α}
    (hx : x ∈ paramChars T) :
    (fArray T (.param x :: q))[rankInPiT T x]'(by
      rw [length_fArray, ← length_sortedParams T]
      exact List.idxOf_lt_length_of_mem ((Finset.mem_sort _).mpr hx)) = 1 := by
  rw [getElem_fArray]
  have hmem : x ∈ sortedParams T := (Finset.mem_sort _).mpr hx
  have hlt : rankInPiT T x < (sortedParams T).length := List.idxOf_lt_length_of_mem hmem
  have hget : (sortedParams T)[rankInPiT T x]'hlt = x := List.getElem_idxOf hlt
  rw [show (sortedParams T)[rankInPiT T x]'hlt = x from hget]
  exact firstPos_cons_self _ _

/-- **Lemma 8 on `fArray` (`\label{newfpos}`, `main.tex:614-617`)**:
for any `x : PSym α β` and `y ∈ Π_T` with `x ≠ .param y`,
`fpos(x q)[rank(y)] = fpos(q)[rank(y)] + 1`. -/
theorem fArray_cons_ne [LinearOrder α] [DecidableEq β] {T q : List (PSym α β)}
    {x : PSym α β} {y : α} (hy : y ∈ paramChars T) (hxy : x ≠ .param y) :
    (fArray T (x :: q))[rankInPiT T y]'(by
      rw [length_fArray, ← length_sortedParams T]
      exact List.idxOf_lt_length_of_mem ((Finset.mem_sort _).mpr hy)) =
    (fArray T q)[rankInPiT T y]'(by
      rw [length_fArray, ← length_sortedParams T]
      exact List.idxOf_lt_length_of_mem ((Finset.mem_sort _).mpr hy)) + 1 := by
  rw [getElem_fArray, getElem_fArray]
  have hmem : y ∈ sortedParams T := (Finset.mem_sort _).mpr hy
  have hlt : rankInPiT T y < (sortedParams T).length := List.idxOf_lt_length_of_mem hmem
  have hget : (sortedParams T)[rankInPiT T y]'hlt = y := List.getElem_idxOf hlt
  rw [show (sortedParams T)[rankInPiT T y]'hlt = y from hget]
  exact firstPos_cons_ne hxy q

end FArray

/-! ## Lemma 5 and Lemma 6 -/

section Lemmas5And6

variable {α β : Type*}

/-- **Lemma 5 (`\label{lem:spe_equality}`, `main.tex:553-556`)**:
Let `s` be a nonempty p-string. If `prev(s)[|s| - 1] = .dist k`, then `k < |s|` and
`spe(s)[|s| - 1] = spe(s)[|s| - 1 - k]` (in 1-indexed notation: `spe(s)[|s|] = spe(s)[|s| - k]`). -/
theorem spe_last_eq_of_prev_last [Fintype α] [LinearOrder α] [DecidableEq β]
    {s : List (PSym α β)} (hs : 0 < s.length) {k : ℕ}
    (hprev : (prevEncode s)[s.length - 1]'(by rw [length_prevEncode]; omega) = .dist k) :
    k < s.length ∧
      (speEncode s)[s.length - 1]'(by rw [length_speEncode]; omega) =
        (speEncode s)[s.length - 1 - k]'(by rw [length_speEncode]; omega) := by
  rw [getElem_prevEncode] at hprev
  obtain ⟨x, hlast, hkle, hcase⟩ := eq_of_prevSymAt_eq_dist (by omega) hprev
  refine ⟨by omega, ?_⟩
  rcases hcase with rfl | ⟨_, hsj⟩
  · simp
  · obtain ⟨_, hspe₁⟩ := getElem_speEncode_param s (by omega) hlast
    obtain ⟨_, hspe₂⟩ := getElem_speEncode_param s (by omega) hsj
    rw [hspe₁, hspe₂]

/-- **Lemma 6 (repaired, `main.tex:568-570`)**:
Let `prev(v) = prev(T[i : i + |v| - 1])` (0-indexed: `S = (T.drop i).take v.length`) and
`1 ≤ k ≤ |v|`. Then
`spe(v)[|v| - k] = f_{S, spe(S)}(T[i + |v| - k])`
(in 1-indexed coordinates:
`spe(v)[|v| - k + 1] = f_{T[i : i + |v| - 1], spe(T[i : i + |v| - 1])}(T[i + |v| - k])`).

See `lemma6_literal_index_counterexample` below for why the literal index `i + |v| + k - 2`
printed in `main.tex:569` fails for `k ≥ 3`. -/
theorem spe_eq_pFuncToSpe_getElem [Fintype α] [LinearOrder α] [LinearOrder β]
    {T v : List (PSym α β)} {i k : ℕ}
    (hiv : i + v.length ≤ T.length)
    (hprev : prevEncode v = prevEncode ((T.drop i).take v.length))
    (hk1 : 1 ≤ k) (hkv : k ≤ v.length) :
    (speEncode v)[v.length - k]'(by rw [length_speEncode]; omega) =
      pFuncToSpe ((T.drop i).take v.length) (T[i + v.length - k]'(by omega)) := by
  have hspe : speEncode v = speEncode ((T.drop i).take v.length) :=
    prevEncode_eq_iff_speEncode_eq.mp hprev
  have hlenS : ((T.drop i).take v.length).length = v.length := by
    rw [List.length_take, List.length_drop]; omega
  have hidx_S : v.length - k < ((T.drop i).take v.length).length := by omega
  have hgetS :
      ((T.drop i).take v.length)[v.length - k]'hidx_S = T[i + v.length - k]'(by omega) := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1; omega
  rw [← hgetS, pFuncToSpe_getElem ((T.drop i).take v.length) hidx_S]
  have hget_spe := congrArg (fun l => l[v.length - k]?) hspe
  rw [List.getElem?_eq_getElem (by rw [length_speEncode]; omega),
    List.getElem?_eq_getElem (by rw [length_speEncode, hlenS]; omega)] at hget_spe
  exact Option.some.inj hget_spe

/-- Direct combination of Lemmas 5 and 6 used when constructing p-arrays in Section 5:
if `prev(v) = prev(T[i : i + |v| - 1])` and `prev(T[i:])[|v|] = .dist k` with `k > 0`,
then `1 ≤ k ≤ |v|` and `spe(T[i : i + |v|])[|v|] = f_{S, spe(S)}(T[i + |v| - k])`. -/
theorem spe_next_eq_pFuncToSpe_of_prev_dist_pos [Fintype α] [LinearOrder α] [LinearOrder β]
    {T v : List (PSym α β)} {i k : ℕ}
    (hiv : i + v.length < T.length)
    (hprev : prevEncode v = prevEncode ((T.drop i).take v.length))
    (hkpos : 0 < k)
    (hnext : (prevEncode (T.drop i))[v.length]'(by
      rw [length_prevEncode, List.length_drop]; omega) = .dist k) :
    k ≤ v.length ∧
      (speEncode ((T.drop i).take (v.length + 1)))[v.length]'(by
        rw [length_speEncode, List.length_take, List.length_drop]; omega) =
        pFuncToSpe ((T.drop i).take v.length) (T[i + v.length - k]'(by omega)) := by
  let s := (T.drop i).take (v.length + 1)
  have hs_len : s.length = v.length + 1 := by
    simp only [s, List.length_take, List.length_drop]; omega
  have hprev_last : (prevEncode s)[s.length - 1]'(by rw [length_prevEncode]; omega) = .dist k := by
    have htake := prevEncode_take (T.drop i) (v.length + 1)
    have hget := congrArg (fun l => l[v.length]?) htake
    rw [List.getElem?_eq_getElem (by
        rw [length_prevEncode, List.length_take, List.length_drop]; omega),
      List.getElem?_take_of_lt (Nat.lt_succ_self _),
      List.getElem?_eq_getElem (by rw [length_prevEncode, List.length_drop]; omega)] at hget
    have heq := Option.some.inj hget
    simpa only [hs_len, Nat.add_sub_cancel, s] using heq.trans hnext
  obtain ⟨hk_lt, hspe_eq⟩ := spe_last_eq_of_prev_last (by omega : 0 < s.length) hprev_last
  have hkv : k ≤ v.length := by omega
  refine ⟨hkv, ?_⟩
  have h1 : (speEncode s)[v.length]'(by rw [length_speEncode, hs_len]; omega) =
      (speEncode s)[v.length - k]'(by rw [length_speEncode, hs_len]; omega) := by
    simpa only [hs_len, Nat.add_sub_cancel] using hspe_eq
  rw [h1]
  have hspe_pref : (speEncode s).take v.length = speEncode v := by
    have htake_s : s.take v.length = (T.drop i).take v.length := by
      simp only [s, List.take_take, Nat.min_eq_left (Nat.le_succ _)]
    rw [← speEncode_take, htake_s, prevEncode_eq_iff_speEncode_eq.mp hprev]
  have h2 : (speEncode s)[v.length - k]'(by rw [length_speEncode, hs_len]; omega) =
      (speEncode v)[v.length - k]'(by rw [length_speEncode]; omega) := by
    have hget := congrArg (fun l => l[v.length - k]?) hspe_pref
    rw [List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by rw [length_speEncode, hs_len]; omega),
      List.getElem?_eq_getElem (by rw [length_speEncode]; omega)] at hget
    exact Option.some.inj hget
  rw [h2]
  exact spe_eq_pFuncToSpe_getElem (by omega) hprev hkpos hkv

/-- **Counterexample to the literal index in Lemma 6 (`main.tex:569`)**:
On the `$`-terminated text `T = x y z x y $` (0-indexed `i = 0`, 1-indexed `i₁ = 1`),
substring `v = x y z` (`|v| = 3`), and `k = prev(T[0:])[3] = 3`:
* The standing hypothesis `HasEndMarker T dollar` holds (`$ = 0 ∈ Fin 1`),
* `spe(v)[|v| - k] = x`,
* The repaired index `i + |v| - k = 0` (1-indexed `i₁ + |v| - k = 1`) gives
  `f_{S, spe(S)}(T[0]) = x = spe(v)[0]`,
* The literal formula `T[i₁ + |v| + k - 2]` from `main.tex:569` evaluates at 1-indexed position
  `1 + 3 + 3 - 2 = 5` (0-indexed `4`), where `T[4] = y` and `f_{S, spe(S)}(T[4]) = y ≠ x`. -/
theorem lemma6_literal_index_counterexample :
    let x : PSym (Fin 3) (Fin 1) := .param 0
    let y : PSym (Fin 3) (Fin 1) := .param 1
    let z : PSym (Fin 3) (Fin 1) := .param 2
    let dollar : Fin 1 := 0
    let T : List (PSym (Fin 3) (Fin 1)) := [x, y, z, x, y, .static dollar]
    let v : List (PSym (Fin 3) (Fin 1)) := [x, y, z]
    let S := (T.drop 0).take v.length
    HasEndMarker T dollar ∧
    prevEncode v = prevEncode S ∧
    (prevEncode (T.drop 0))[v.length]'(by decide) = .dist 3 ∧
    (speEncode v)[v.length - 3]'(by simp [length_speEncode, v]) =
      pFuncToSpe S (T[0 + v.length - 3]'(by decide)) ∧
    (speEncode v)[v.length - 3]'(by simp [length_speEncode, v]) ≠
      pFuncToSpe S (T[0 + v.length + 3 - 2]'(by decide)) := by
  intro x y z dollar T v S
  have hend : HasEndMarker T dollar :=
    { dollar_max := fun c => Fin.le_def.mpr (Nat.le_of_lt_succ c.isLt)
      nonempty := by decide
      last_eq := by decide
      unique_at_end := fun j hj => by
        rcases (by simp only [T, List.length_cons, List.length_nil] at hj; omega :
            j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
          simp [T, x, y, z, dollar] }
  have hspe_v : speEncode v = [x, y, z] := by
    simp [speEncode, distinctParamsInOrder, nthParam_fin, v, x, y, z]
  have hS_eq : S = v := rfl
  have hpfunc_x : pFuncToSpe S x = x := by
    have := pFuncToSpe_getElem v (i := 0) (by decide)
    simpa [hS_eq, hspe_v, v, x] using this
  have hpfunc_y : pFuncToSpe S y = y := by
    have := pFuncToSpe_getElem v (i := 1) (by decide)
    simpa [hS_eq, hspe_v, v, y] using this
  refine ⟨hend, rfl, by decide, ?_, ?_⟩
  · simp [hspe_v, hpfunc_x, T, v, x]
  · simp [hspe_v, hpfunc_y, T, v, x, y]

end Lemmas5And6

/-! ## Worked Examples from Section 2 (`main.tex:253, 259, 288`) -/

section Examples

/-- Paper example (`main.tex:288`): for `X = yxzAyyyBxzz` and `Y = zxyAzzzBxyy`,
`prev(X) = prev(Y) = 000A411B771` and `spe(X) = spe(Y) = xyzAxxxByzz`. -/
theorem section2_encoding_example :
    let x : PSym (Fin 3) (Fin 2) := .param 0
    let y : PSym (Fin 3) (Fin 2) := .param 1
    let z : PSym (Fin 3) (Fin 2) := .param 2
    let A : PSym (Fin 3) (Fin 2) := .static 0
    let B : PSym (Fin 3) (Fin 2) := .static 1
    let X := [y, x, z, A, y, y, y, B, x, z, z]
    let Y := [z, x, y, A, z, z, z, B, x, y, y]
    prevEncode X =
      [.dist 0, .dist 0, .dist 0, .static 0, .dist 4, .dist 1, .dist 1, .static 1,
        .dist 7, .dist 7, .dist 1] ∧
    prevEncode X = prevEncode Y ∧
    speEncode X = [x, y, z, A, x, x, x, B, y, z, z] ∧
    speEncode X = speEncode Y ∧
    PMatch X Y := by
  intro x y z A B X Y
  have hprev : prevEncode X = prevEncode Y := by decide
  have hspeX : speEncode X = [x, y, z, A, x, x, x, B, y, z, z] := by
    simp [speEncode, distinctParamsInOrder, nthParam_fin, X, x, y, z, A, B]
  exact ⟨by decide, hprev, hspeX, prevEncode_eq_iff_speEncode_eq.mp hprev,
    prevEncode_eq_iff_pmatch.mp hprev⟩

/-- Paper example (`main.tex:259`): for `T = xyzAxxxAyyzAzx` and `P = yAzz`,
the 0-indexed p-beginning positions are `{2, 6}` (1-indexed `{3, 7}`). -/
theorem section2_ppm_example :
    let x : PSym (Fin 3) (Fin 1) := .param 0
    let y : PSym (Fin 3) (Fin 1) := .param 1
    let z : PSym (Fin 3) (Fin 1) := .param 2
    let A : PSym (Fin 3) (Fin 1) := .static 0
    let T := [x, y, z, A, x, x, x, A, y, y, z, A, z, x]
    let P := [y, A, z, z]
    ∀ i < T.length, IsPPMOccurrence T P i ↔ i = 2 ∨ i = 6 := by
  intro x y z A T P i hi
  rw [isPPMOccurrence_iff_prevEncode_prefix (by decide : 0 < P.length)]
  have hcheck : ∀ j : Fin 14,
      (prevEncode P <+: prevEncode (T.drop j.val)) ↔ j.val = 2 ∨ j.val = 6 := by decide
  simpa [hi] using hcheck ⟨i, hi⟩

/-- Clarification witness for Definition 9 (`main.tex:383-391`): when `Π_T ⊊ Π`
(e.g., `Π = {0, 1, 2}` and `T = [param 1, param 2, $]`, so `Π_T = {1, 2}`), `spe(T)` contains
`param 0` which is not in `Π_T`, showing why p-array parameter slots `0 .. π - 1` index the
`π` smallest elements of `Π` (agreeing with `rank_T` when `Π_T` is an initial segment of `Π`). -/
theorem spe_uses_param_outside_paramChars_witness :
    let T : List (PSym (Fin 3) (Fin 1)) := [.param 1, .param 2, .static 0]
    HasEndMarker T 0 ∧
    (0 : Fin 3) ∉ paramChars T ∧
    PSym.param (0 : Fin 3) ∈ speEncode T := by
  intro T
  refine ⟨{
    dollar_max := fun c => Fin.le_def.mpr (Nat.le_of_lt_succ c.isLt)
    nonempty := by decide
    last_eq := by decide
    unique_at_end := fun j hj => by
      rcases (by simp only [T, List.length_cons, List.length_nil] at hj; omega :
          j = 0 ∨ j = 1) with rfl | rfl <;> simp [T]
  }, by simp [mem_paramChars_iff, T], ?_⟩
  have hspe : speEncode T = [.param 0, .param 1, .static 0] := by
    simp [speEncode, distinctParamsInOrder, nthParam_fin, T]
  rw [hspe]; simp

end Examples

end Papers.arxiv_2012_10092
