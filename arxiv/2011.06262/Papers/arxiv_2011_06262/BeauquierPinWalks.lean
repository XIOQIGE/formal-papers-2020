module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Reducing the time
   complexity of testing for local threshold testability", arXiv:2011.06262,
   https://arxiv.org/abs/2011.06262. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06262.BeauquierPinForward
public import Papers.arxiv_2011_06262.DeBruijnEuler

/-!
# Walk-Invariance Lemmas for the Beauquier–Pin Theorem

Provides the word-evaluation infrastructure, Ramsey idempotent-factor extraction, de Bruijn walk
swap invariance (Moves 1 and 2), equal edge-count invariance (Lemma A1), and cycle pumping up/down
(Move 3) used in `BeauquierPin.lean` to establish the converse of Theorem 1 (Beauquier–Pin 1989).

## Main results

* `exists_idempotent_factor`: Ramsey bound guaranteeing an idempotent factor in every long word.
* `evalWord_dbWalk_swap`: swapping parallel walk segments in `B_{3m+1}` preserves evaluation.
* `evalWord_eq_of_edgeCount_eq`: coterminal walks with identical edge counts have equal evaluation.
* `evalWord_pump_cycle_up` / `evalWord_pump_cycle_down`: adding/removing a heavy simple cycle
  preserves evaluation in any finite aperiodic semigroup satisfying the Beauquier–Pin identity.
-/

public section

namespace Papers.arxiv_2011_06262

/-! ### Word evaluation into `WithOne S` -/

section WordEval

variable {α S : Type*} [Semigroup S]

/-- Evaluates a `List α` into `WithOne S` along `φ : FreeSemigroup α →ₙ* S`. -/
@[expose] def evalWord (φ : FreeSemigroup α →ₙ* S) (w : List α) : WithOne S :=
  w.foldl (fun acc a => acc * (φ (FreeSemigroup.of a) : WithOne S)) 1

@[simp] theorem evalWord_nil (φ : FreeSemigroup α →ₙ* S) : evalWord φ [] = 1 := rfl

@[simp] theorem evalWord_singleton (φ : FreeSemigroup α →ₙ* S) (a : α) :
    evalWord φ [a] = (φ (FreeSemigroup.of a) : WithOne S) := by
  simp [evalWord]

theorem evalWord_foldl_mul (φ : FreeSemigroup α →ₙ* S) (x : WithOne S) (w : List α) :
    w.foldl (fun acc a => acc * (φ (FreeSemigroup.of a) : WithOne S)) x = x * evalWord φ w := by
  induction w generalizing x with
  | nil => simp [evalWord]
  | cons a t ih =>
    simp only [evalWord, List.foldl_cons, one_mul]
    rw [ih, ih (φ (FreeSemigroup.of a) : WithOne S), mul_assoc]

@[simp] theorem evalWord_append (φ : FreeSemigroup α →ₙ* S) (u v : List α) :
    evalWord φ (u ++ v) = evalWord φ u * evalWord φ v := by
  simp only [evalWord, List.foldl_append]
  exact evalWord_foldl_mul φ _ v

theorem evalWord_freeSemigroup (φ : FreeSemigroup α →ₙ* S) (w : FreeSemigroup α) :
    evalWord φ (freeSemigroupToList w) = (φ w : WithOne S) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp
  | ih2 a w _ ih =>
    rw [freeSemigroupToList_mul, freeSemigroupToList_of, evalWord_append, evalWord_singleton, ih,
      map_mul, WithOne.coe_mul]

theorem evalWord_ne_nil (φ : FreeSemigroup α →ₙ* S) {w : List α} (hw : w ≠ []) :
    evalWord φ w = (φ (listToFreeSemigroup w hw) : WithOne S) := by
  rw [← evalWord_freeSemigroup, freeSemigroupToList_listToFreeSemigroup]

theorem evalWord_replicate_flatten (φ : FreeSemigroup α →ₙ* S) (n : ℕ) (w : List α) :
    evalWord φ (List.replicate n w).flatten = (evalWord φ w) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, evalWord_append, ih, pow_succ']

end WordEval

/-! ### Ramsey monochromatic triangle bound and idempotent factor extraction -/

section RamseyIdempotent

/-- Upper bound `R(n)` guaranteeing a monochromatic triangle in any `n`-coloring of `K_{R(n)}`. -/
@[expose] def ramseyTriangleBound : ℕ → ℕ
  | 0 => 2
  | n + 1 => (n + 1) * (ramseyTriangleBound n - 1) + 2

theorem two_le_ramseyTriangleBound (n : ℕ) : 2 ≤ ramseyTriangleBound n := by
  cases n <;> simp [ramseyTriangleBound]

/-- Any coloring of pairs from a finite set `T` of size `≥ ramseyTriangleBound n` with `n` colors
contains a monochromatic triangle `a < b < c`. -/
theorem exists_monochromatic_triangle :
    ∀ (n : ℕ) (T : Finset ℕ) (c : ℕ → ℕ → Fin n),
      ramseyTriangleBound n ≤ T.card →
      ∃ a ∈ T, ∃ b ∈ T, ∃ d ∈ T, a < b ∧ b < d ∧ c a b = c b d ∧ c a b = c a d := by
  intro n
  induction n with
  | zero =>
    intro T c hcard
    have hpos : 0 < T.card := by have := two_le_ramseyTriangleBound 0; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact Fin.elim0 (c a a)
  | succ n ih =>
    intro T c hcard
    have hpos : 0 < T.card := by have := two_le_ramseyTriangleBound (n + 1); omega
    let v₀ := T.min' (Finset.card_pos.mp hpos)
    have hv₀_mem : v₀ ∈ T := Finset.min'_mem T _
    let T' := T.erase v₀
    have hv₀_lt : ∀ x ∈ T', v₀ < x := fun x hx =>
      lt_of_le_of_ne (Finset.min'_le T x (Finset.mem_of_mem_erase hx))
        (Ne.symm (Finset.ne_of_mem_erase hx))
    have hT'_card : (n + 1) * (ramseyTriangleBound n - 1) + 1 ≤ T'.card := by
      have : T'.card = T.card - 1 := Finset.card_erase_of_mem hv₀_mem
      simp only [ramseyTriangleBound] at hcard
      omega
    have hex_col : ∃ col : Fin (n + 1),
        ramseyTriangleBound n ≤ (T'.filter fun x => c v₀ x = col).card := by
      by_contra hall
      push Not at hall
      have hsum : ∑ col : Fin (n + 1), (T'.filter fun x => c v₀ x = col).card ≤
          (n + 1) * (ramseyTriangleBound n - 1) := by
        calc
          ∑ col : Fin (n + 1), (T'.filter fun x => c v₀ x = col).card
              ≤ ∑ _col : Fin (n + 1), (ramseyTriangleBound n - 1) :=
                Finset.sum_le_sum fun col _ => Nat.le_sub_one_of_lt (hall col)
          _ = (n + 1) * (ramseyTriangleBound n - 1) := by simp
      have hpart : ∑ col : Fin (n + 1), (T'.filter fun x => c v₀ x = col).card = T'.card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp
        · intro c₁ _ c₂ _ hne
          exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)
      omega
    obtain ⟨col, hcol_card⟩ := hex_col
    let S := T'.filter fun x => c v₀ x = col
    by_cases hpair : ∃ x ∈ S, ∃ y ∈ S, x < y ∧ c x y = col
    · obtain ⟨x, hxS, y, hyS, hxy, hcxy⟩ := hpair
      have hxT' : x ∈ T' := (Finset.mem_filter.mp hxS).1
      have hyT' : y ∈ T' := (Finset.mem_filter.mp hyS).1
      have hcx : c v₀ x = col := (Finset.mem_filter.mp hxS).2
      have hcy : c v₀ y = col := (Finset.mem_filter.mp hyS).2
      exact ⟨v₀, hv₀_mem, x, Finset.mem_of_mem_erase hxT', y, Finset.mem_of_mem_erase hyT',
        hv₀_lt x hxT', hxy, hcx.trans hcxy.symm, hcx.trans hcy.symm⟩
    · push Not at hpair
      have hne_col : ∀ x ∈ S, ∀ y ∈ S, x < y → c x y ≠ col := hpair
      have hn_pos : 0 < n := by
        by_contra hn0
        have hn_eq : n = 0 := by omega
        subst hn_eq
        have h2le : 2 ≤ S.card := le_trans (two_le_ramseyTriangleBound 0) hcol_card
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have hcol_eq : ∀ z : Fin (0 + 1), z = col := fun z => Fin.ext (by omega)
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact hne_col x hx y hy hlt (hcol_eq _)
        · exact hne_col y hy x hx hgt (hcol_eq _)
      let shrink : Fin (n + 1) → Fin n := fun k =>
        if h : k.1 < col.1 then ⟨k.1, by omega⟩
        else if h2 : k.1 = 0 then ⟨0, hn_pos⟩
        else ⟨k.1 - 1, by omega⟩
      have hshrink_inj : ∀ k₁ k₂ : Fin (n + 1), k₁ ≠ col → k₂ ≠ col →
          shrink k₁ = shrink k₂ → k₁ = k₂ := by
        intro k₁ k₂ hk₁ hk₂ hsh
        apply Fin.ext
        have h1ne : k₁.1 ≠ col.1 := fun h => hk₁ (Fin.ext h)
        have h2ne : k₂.1 ≠ col.1 := fun h => hk₂ (Fin.ext h)
        have hval := congrArg Fin.val hsh
        simp only [shrink] at hval
        split_ifs at hval <;> dsimp only at hval <;> omega
      obtain ⟨a, haS, b, hbS, d, hdS, hab, hbd, h1, h2⟩ :=
        ih S (fun x y => shrink (c x y)) hcol_card
      have haT := Finset.mem_of_mem_erase (Finset.mem_filter.mp haS).1
      have hbT := Finset.mem_of_mem_erase (Finset.mem_filter.mp hbS).1
      have hdT := Finset.mem_of_mem_erase (Finset.mem_filter.mp hdS).1
      refine ⟨a, haT, b, hbT, d, hdT, hab, hbd, ?_, ?_⟩
      · exact hshrink_inj _ _ (hne_col a haS b hbS hab) (hne_col b hbS d hdS hbd) h1
      · exact hshrink_inj _ _ (hne_col a haS b hbS hab) (hne_col a haS d hdS (lt_trans hab hbd)) h2

/-- Every word of length `ramseyTriangleBound (Fintype.card S) - 1` contains a nonempty contiguous
factor whose image under `φ : FreeSemigroup α →ₙ* S` is idempotent. -/
theorem exists_idempotent_factor {α S : Type*} [Semigroup S] [Fintype S]
    (φ : FreeSemigroup α →ₙ* S) (w : List α)
    (hw : ramseyTriangleBound (Fintype.card S) - 1 ≤ w.length) :
    ∃ r s : ℕ, r < s ∧ s ≤ w.length ∧
      ∃ e : S, IsIdempotentElem e ∧ evalWord φ ((w.drop r).take (s - r)) = (e : WithOne S) := by
  let N := ramseyTriangleBound (Fintype.card S)
  have hN2 : 2 ≤ N := two_le_ramseyTriangleBound (Fintype.card S)
  have hS_pos : 0 < Fintype.card S := by
    by_contra h0
    have hw_pos : 0 < w.length := by omega
    cases w with
    | nil => simp at hw_pos
    | cons a _ =>
      have : Nonempty S := ⟨φ (FreeSemigroup.of a)⟩
      exact h0 Fintype.card_pos
  let eqv := Fintype.equivFin S
  let c : ℕ → ℕ → Fin (Fintype.card S) := fun i j =>
    if h : i < j ∧ j ≤ w.length then
      let sub := (w.drop i).take (j - i)
      have hne : sub ≠ [] := by
        intro hemp
        have hlen : sub.length = j - i := by simp [sub]; omega
        rw [hemp] at hlen; simp at hlen; omega
      eqv (φ (listToFreeSemigroup sub hne))
    else ⟨0, hS_pos⟩
  obtain ⟨a, ha, b, hb, d, hd, hab, hbd, h1, h2⟩ :=
    exists_monochromatic_triangle (Fintype.card S) (Finset.range N) c (by simp [N])
  have haN : a < N := Finset.mem_range.mp ha
  have hbN : b < N := Finset.mem_range.mp hb
  have hdN : d < N := Finset.mem_range.mp hd
  have hble : b ≤ w.length := by omega
  have hdle : d ≤ w.length := by omega
  have hab_ne : (w.drop a).take (b - a) ≠ [] := by
    intro hemp; have : ((w.drop a).take (b - a)).length = b - a := by simp; omega
    rw [hemp] at this; simp at this; omega
  have hbd_ne : (w.drop b).take (d - b) ≠ [] := by
    intro hemp; have : ((w.drop b).take (d - b)).length = d - b := by simp; omega
    rw [hemp] at this; simp at this; omega
  have had_ne : (w.drop a).take (d - a) ≠ [] := by
    intro hemp; have : ((w.drop a).take (d - a)).length = d - a := by simp; omega
    rw [hemp] at this; simp at this; omega
  have hcab : c a b = eqv (φ (listToFreeSemigroup ((w.drop a).take (b - a)) hab_ne)) := by
    simp only [c, hab, hble, and_self, ↓reduceDIte]
  have hcbd : c b d = eqv (φ (listToFreeSemigroup ((w.drop b).take (d - b)) hbd_ne)) := by
    simp only [c, hbd, hdle, and_self, ↓reduceDIte]
  have hcad : c a d = eqv (φ (listToFreeSemigroup ((w.drop a).take (d - a)) had_ne)) := by
    simp only [c, lt_trans hab hbd, hdle, and_self, ↓reduceDIte]
  set e := φ (listToFreeSemigroup ((w.drop a).take (b - a)) hab_ne)
  have he_bd : φ (listToFreeSemigroup ((w.drop b).take (d - b)) hbd_ne) = e :=
    (eqv.injective (by rw [← hcab, ← hcbd, h1])).symm
  have he_ad : φ (listToFreeSemigroup ((w.drop a).take (d - a)) had_ne) = e :=
    (eqv.injective (by rw [← hcab, ← hcad, h2])).symm
  have hcat : (w.drop a).take (b - a) ++ (w.drop b).take (d - b) = (w.drop a).take (d - a) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_append, List.getElem_take, List.getElem_drop, List.length_take,
        List.length_drop]
      split_ifs with hlt
      · rfl
      · congr 1; omega
  have hidem : IsIdempotentElem e := by
    have hmul : ((e * e : S) : WithOne S) = (e : WithOne S) := by
      calc
        ((e * e : S) : WithOne S) = (e : WithOne S) * (e : WithOne S) := WithOne.coe_mul e e
        _ = evalWord φ ((w.drop a).take (b - a)) * evalWord φ ((w.drop b).take (d - b)) := by
          rw [evalWord_ne_nil φ hab_ne, evalWord_ne_nil φ hbd_ne, he_bd]
        _ = evalWord φ ((w.drop a).take (b - a) ++ (w.drop b).take (d - b)) :=
          (evalWord_append φ _ _).symm
        _ = evalWord φ ((w.drop a).take (d - a)) := by rw [hcat]
        _ = (e : WithOne S) := by rw [evalWord_ne_nil φ had_ne, he_ad]
    exact WithOne.coe_injective hmul
  exact ⟨a, b, hab, hble, e, hidem, evalWord_ne_nil φ hab_ne⟩

end RamseyIdempotent

/-! ### De Bruijn walk swap invariance and equal-count invariance (Lemma A1) -/

section SwapAndEqualCounts

variable {α S : Type*} [Semigroup S]

private theorem list_split_step (w : List α) {a b : ℕ} (hab : a ≤ b) :
    w.drop a = (w.drop a).take (b - a) ++ w.drop b := by
  conv_lhs => rw [← List.take_append_drop (b - a) (w.drop a)]
  rw [List.drop_drop, Nat.add_sub_cancel' hab]

private theorem dbWalk_append_getElem_left {M : ℕ} {u v w : DBVertex α M}
    (p : DBWalk α M u v) (q : DBWalk α M v w) (i : ℕ)
    (hi : i < M + p.length) (hi2 : i < (p.append q).word.length) :
    (p.append q).word[i]'hi2 = p.word[i]'(by rw [p.length_word]; exact hi) := by
  have h1 : (p.append q).word = p.word ++ q.suffixChars := p.word_append q
  simp only [h1, List.getElem_append_left (by rw [p.length_word]; exact hi)]

private theorem dbWalk_append_getElem_right {M : ℕ} {u v w : DBVertex α M}
    (p : DBWalk α M u v) (q : DBWalk α M v w) (i : ℕ)
    (hi : p.length ≤ i) (hi2 : i < (p.append q).word.length) :
    (p.append q).word[i]'hi2 = q.word[i - p.length]'(by
      rw [DBWalk.length_word, DBWalk.length_append] at hi2
      rw [DBWalk.length_word]; omega) := by
  have h1 : (p.append q).word = p.word.take p.length ++ q.word := p.word_append_prefix q
  have hlen : (p.word.take p.length).length = p.length := by
    rw [List.length_take, p.length_word]; omega
  simp only [h1]
  rw [List.getElem_append_right (by omega)]
  simp only [hlen]

private theorem dbWalk_getElem_start {M : ℕ} {v w : DBVertex α M} (p : DBWalk α M v w)
    (i : ℕ) (hi : i < M) (hp : i < p.word.length) :
    p.word[i]'hp = v.val[i]'(by rw [v.len]; exact hi) := by
  have h := p.word_take_start
  have hget := congrArg (fun l => l[i]?) h
  rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem hp,
    List.getElem?_eq_getElem (by rw [v.len]; exact hi)] at hget
  exact Option.some.inj hget

private theorem dbWalk_getElem_end {M : ℕ} {v w : DBVertex α M} (p : DBWalk α M v w)
    (i : ℕ) (hi1 : p.length ≤ i) (hi2 : i < p.word.length) :
    p.word[i]'hi2 = w.val[i - p.length]'(by rw [p.length_word] at hi2; rw [w.len]; omega) := by
  have h := p.word_drop_end
  have hsub : i - p.length < w.val.length := by rw [p.length_word] at hi2; rw [w.len]; omega
  have hget := congrArg (fun l => l[i - p.length]?) h
  rw [List.getElem?_drop, Nat.add_sub_cancel' hi1, List.getElem?_eq_getElem hi2,
    List.getElem?_eq_getElem hsub] at hget
  exact Option.some.inj hget

private theorem dbWalk_triple_getElem_left {M : ℕ} {x u : DBVertex α M}
    (w₁ : DBWalk α M x u) (a₂ : DBWalk α M u x) (w₂ : DBWalk α M x u)
    (i : ℕ) (h1 : i < M + w₁.length) (h2 : i < ((w₁.append a₂).append w₂).word.length) :
    ((w₁.append a₂).append w₂).word[i]'h2 = w₁.word[i]'(by rw [w₁.length_word]; exact h1) := by
  have hmid : i < M + (w₁.append a₂).length := by rw [DBWalk.length_append]; omega
  rw [dbWalk_append_getElem_left (w₁.append a₂) w₂ i hmid h2,
    dbWalk_append_getElem_left w₁ a₂ i h1 _]

private theorem dbWalk_triple_getElem_mid {M : ℕ} {x u : DBVertex α M}
    (w₁ : DBWalk α M x u) (a₂ : DBWalk α M u x) (w₂ : DBWalk α M x u)
    (i : ℕ) (h1 : w₁.length ≤ i) (h2 : i < M + w₁.length + a₂.length)
    (h3 : i < ((w₁.append a₂).append w₂).word.length) :
    ((w₁.append a₂).append w₂).word[i]'h3 =
      a₂.word[i - w₁.length]'(by rw [a₂.length_word]; omega) := by
  have hmid : i < M + (w₁.append a₂).length := by rw [DBWalk.length_append]; omega
  rw [dbWalk_append_getElem_left (w₁.append a₂) w₂ i hmid h3,
    dbWalk_append_getElem_right w₁ a₂ i h1 _]

private theorem dbWalk_triple_getElem_right {M : ℕ} {x u : DBVertex α M}
    (w₁ : DBWalk α M x u) (a₂ : DBWalk α M u x) (w₂ : DBWalk α M x u)
    (i : ℕ) (h1 : w₁.length + a₂.length ≤ i)
    (h2 : i < ((w₁.append a₂).append w₂).word.length) :
    ((w₁.append a₂).append w₂).word[i]'h2 =
      w₂.word[i - (w₁.length + a₂.length)]'(by
        rw [DBWalk.length_word, DBWalk.length_append, DBWalk.length_append] at h2
        rw [w₂.length_word]; omega) := by
  have hlen12 : (w₁.append a₂).length = w₁.length + a₂.length := w₁.length_append a₂
  rw [dbWalk_append_getElem_right (w₁.append a₂) w₂ i (by omega) h2]
  simp only [hlen12]

private theorem dbWalk_word_decomp_long {m : ℕ} (hm : 0 < m)
    {x u : DBVertex α (3 * m)} (a₂ : DBWalk α (3 * m) u x) (hL₂ : 2 * m ≤ a₂.length)
    {rx sx ru su : ℕ} (hrx_lt : rx < sx) (hsx_le : sx ≤ m) (hru_lt : ru < su) (hsu_le : su ≤ m)
    (w₁ w₂ : DBWalk α (3 * m) x u) :
    let P := x.val.take rx
    let E := ((x.val.take m).drop rx).take (sx - rx)
    let F := (((u.val.drop m).take m).drop ru).take (su - ru)
    let U := (a₂.word.drop (m + su)).take (a₂.length + rx - (m + su))
    let Q := u.val.drop (m + su)
    let seg : DBWalk α (3 * m) x u → List α := fun w =>
      (w.word.drop sx).take (w.length + m + ru - sx)
    ((w₁.append a₂).append w₂).word =
      P ++ (E ++ (seg w₁ ++ (F ++ (U ++ (E ++ (seg w₂ ++ (F ++ Q))))))) := by
  intro P E F U Q seg
  set W := ((w₁.append a₂).append w₂).word
  set L₁ := w₁.length
  set L₂ := a₂.length
  set L₃ := w₂.length
  have hW_len : ((w₁.append a₂).append w₂).word.length = 3 * m + L₁ + L₂ + L₃ := by
    simp only [DBWalk.length_word, DBWalk.length_append, L₁, L₂, L₃]; omega
  set c₁ := rx
  set c₂ := sx
  set c₃ := L₁ + m + ru
  set c₄ := L₁ + m + su
  set c₅ := L₁ + L₂ + rx
  set c₆ := L₁ + L₂ + sx
  set c₇ := L₁ + L₂ + L₃ + m + ru
  set c₈ := L₁ + L₂ + L₃ + m + su
  have hsplit : W =
      W.take c₁ ++ ((W.drop c₁).take (c₂ - c₁) ++ ((W.drop c₂).take (c₃ - c₂) ++
      ((W.drop c₃).take (c₄ - c₃) ++ ((W.drop c₄).take (c₅ - c₄) ++
      ((W.drop c₅).take (c₆ - c₅) ++ ((W.drop c₆).take (c₇ - c₆) ++
      ((W.drop c₇).take (c₈ - c₇) ++ W.drop c₈))))))) := by
    have h0 : W = W.take c₁ ++ W.drop c₁ := (List.take_append_drop c₁ W).symm
    have h1 := list_split_step W (show c₁ ≤ c₂ by omega)
    have h2 := list_split_step W (show c₂ ≤ c₃ by omega)
    have h3 := list_split_step W (show c₃ ≤ c₄ by omega)
    have h4 := list_split_step W (show c₄ ≤ c₅ by omega)
    have h5 := list_split_step W (show c₅ ≤ c₆ by omega)
    have h6 := list_split_step W (show c₆ ≤ c₇ by omega)
    have h7 := list_split_step W (show c₇ ≤ c₈ by omega)
    rw [← h7, ← h6, ← h5, ← h4, ← h3, ← h2, ← h1, ← h0]
  rw [hsplit]
  have hs1 : W.take c₁ = P := by
    apply List.ext_getElem
    · simp [P, W, hW_len, x.len]; omega
    · intro i hi1 hi2
      simp only [List.length_take, W, hW_len] at hi1
      simp only [P, W, List.getElem_take]
      rw [dbWalk_triple_getElem_left w₁ a₂ w₂ i (by omega) (by omega),
        dbWalk_getElem_start w₁ i (by omega)]
  have hs2 : (W.drop c₁).take (c₂ - c₁) = E := by
    apply List.ext_getElem
    · simp [E, W, hW_len, x.len]; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop, W, hW_len] at hi1
      simp only [E, W, List.getElem_take, List.getElem_drop]
      rw [dbWalk_triple_getElem_left w₁ a₂ w₂ (c₁ + i) (by omega) (by omega),
        dbWalk_getElem_start w₁ (c₁ + i) (by omega)]
  have hs3 : (W.drop c₂).take (c₃ - c₂) = seg w₁ := by
    apply List.ext_getElem
    · simp [seg, W, hW_len, w₁.length_word, L₁]; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop, W, hW_len] at hi1
      simp only [seg, W, List.getElem_take, List.getElem_drop]
      rw [dbWalk_triple_getElem_left w₁ a₂ w₂ (c₂ + i) (by omega) (by omega)]
  have hs4 : (W.drop c₃).take (c₄ - c₃) = F := by
    apply List.ext_getElem
    · simp [F, W, hW_len, u.len]; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop, W, hW_len] at hi1
      simp only [F, W, List.getElem_take, List.getElem_drop]
      rw [dbWalk_triple_getElem_left w₁ a₂ w₂ (c₃ + i) (by omega) (by omega),
        dbWalk_getElem_end w₁ (c₃ + i) (by omega)]
      congr 1; omega
  have hs5 : (W.drop c₄).take (c₅ - c₄) = U := by
    apply List.ext_getElem
    · simp [U, W, hW_len, a₂.length_word, L₂]; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop, W, hW_len] at hi1
      simp only [U, W, List.getElem_take, List.getElem_drop]
      rw [dbWalk_triple_getElem_mid w₁ a₂ w₂ (c₄ + i) (by omega) (by omega) (by omega)]
      congr 1; omega
  have hs6 : (W.drop c₅).take (c₆ - c₅) = E := by
    apply List.ext_getElem
    · simp [E, W, hW_len, x.len]; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop, W, hW_len] at hi1
      simp only [E, W, List.getElem_take, List.getElem_drop]
      rw [dbWalk_triple_getElem_right w₁ a₂ w₂ (c₅ + i) (by omega) (by omega),
        dbWalk_getElem_start w₂ _ (by omega)]
      congr 1; omega
  have hs7 : (W.drop c₆).take (c₇ - c₆) = seg w₂ := by
    apply List.ext_getElem
    · simp [seg, W, hW_len, w₂.length_word, L₃]; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop, W, hW_len] at hi1
      simp only [seg, W, List.getElem_take, List.getElem_drop]
      rw [dbWalk_triple_getElem_right w₁ a₂ w₂ (c₆ + i) (by omega) (by omega)]
      congr 1; omega
  have hs8 : (W.drop c₇).take (c₈ - c₇) = F := by
    apply List.ext_getElem
    · simp [F, W, hW_len, u.len]; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop, W, hW_len] at hi1
      simp only [F, W, List.getElem_take, List.getElem_drop]
      rw [dbWalk_triple_getElem_right w₁ a₂ w₂ (c₇ + i) (by omega) (by omega),
        dbWalk_getElem_end w₂ _ (by omega)]
      congr 1; omega
  have hs9 : W.drop c₈ = Q := by
    apply List.ext_getElem
    · simp [Q, W, hW_len, u.len]; omega
    · intro i hi1 hi2
      simp only [List.length_drop, W, hW_len] at hi1
      simp only [Q, W, List.getElem_drop]
      rw [dbWalk_triple_getElem_right w₁ a₂ w₂ (c₈ + i) (by omega) (by omega),
        dbWalk_getElem_end w₂ _ (by omega)]
      congr 1; omega
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]

private theorem dbWalk_word_decomp_short {m : ℕ}
    {x u : DBVertex α (3 * m)} (a₂ : DBWalk α (3 * m) u x) (hL₂ : a₂.length < 2 * m)
    {rx sx : ℕ} (hrx_lt : rx < sx) (hsx_le : sx ≤ m)
    (w₁ w₂ : DBWalk α (3 * m) x u) :
    let P := x.val.take rx
    let G := ((x.val.take m).drop rx).take (sx - rx)
    let H : DBWalk α (3 * m) x u → List α := fun w => (w.word.drop rx).take (w.length + a₂.length)
    let T : DBWalk α (3 * m) x u → List α := fun w => (w.word.drop sx).take (w.length + a₂.length)
    let Q := u.val.drop (a₂.length + sx)
    ((w₁.append a₂).append w₂).word = P ++ (H w₁ ++ (G ++ (T w₂ ++ Q))) := by
  intro P G H T Q
  set W := ((w₁.append a₂).append w₂).word
  set L₁ := w₁.length
  set L₂ := a₂.length
  set L₃ := w₂.length
  have hW_len : ((w₁.append a₂).append w₂).word.length = 3 * m + L₁ + L₂ + L₃ := by
    simp only [DBWalk.length_word, DBWalk.length_append, L₁, L₂, L₃]; omega
  set c₁ := rx
  set c₂ := L₁ + L₂ + rx
  set c₃ := L₁ + L₂ + sx
  set c₄ := L₁ + L₂ + L₃ + L₂ + sx
  have hsplit : W =
      W.take c₁ ++ ((W.drop c₁).take (c₂ - c₁) ++ ((W.drop c₂).take (c₃ - c₂) ++
      ((W.drop c₃).take (c₄ - c₃) ++ W.drop c₄))) := by
    have h0 : W = W.take c₁ ++ W.drop c₁ := (List.take_append_drop c₁ W).symm
    have h1 := list_split_step W (show c₁ ≤ c₂ by omega)
    have h2 := list_split_step W (show c₂ ≤ c₃ by omega)
    have h3 := list_split_step W (show c₃ ≤ c₄ by omega)
    rw [← h3, ← h2, ← h1, ← h0]
  rw [hsplit]
  have hs1 : W.take c₁ = P := by
    apply List.ext_getElem
    · simp [P, W, hW_len, x.len]; omega
    · intro i hi1 hi2
      simp only [List.length_take, W, hW_len] at hi1
      simp only [P, W, List.getElem_take]
      rw [dbWalk_triple_getElem_left w₁ a₂ w₂ i (by omega) (by omega),
        dbWalk_getElem_start w₁ i (by omega)]
  have hs2 : (W.drop c₁).take (c₂ - c₁) = H w₁ := by
    apply List.ext_getElem
    · simp [H, W, hW_len, w₁.length_word, L₁, L₂]; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop, W, hW_len] at hi1
      simp only [H, W, List.getElem_take, List.getElem_drop]
      rw [dbWalk_triple_getElem_left w₁ a₂ w₂ (c₁ + i) (by omega) (by omega)]
  have hs3 : (W.drop c₂).take (c₃ - c₂) = G := by
    apply List.ext_getElem
    · simp [G, W, hW_len, x.len]; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop, W, hW_len] at hi1
      simp only [G, W, List.getElem_take, List.getElem_drop]
      rw [dbWalk_triple_getElem_right w₁ a₂ w₂ (c₂ + i) (by omega) (by omega),
        dbWalk_getElem_start w₂ _ (by omega)]
      congr 1; omega
  have hs4 : (W.drop c₃).take (c₄ - c₃) = T w₂ := by
    apply List.ext_getElem
    · simp [T, W, hW_len, w₂.length_word, L₂, L₃]; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop, W, hW_len] at hi1
      simp only [T, W, List.getElem_take, List.getElem_drop]
      rw [dbWalk_triple_getElem_right w₁ a₂ w₂ (c₃ + i) (by omega) (by omega)]
      congr 1; omega
  have hs5 : W.drop c₄ = Q := by
    apply List.ext_getElem
    · simp [Q, W, hW_len, u.len]; omega
    · intro i hi1 hi2
      simp only [List.length_drop, W, hW_len] at hi1
      simp only [Q, W, List.getElem_drop]
      rw [dbWalk_triple_getElem_right w₁ a₂ w₂ (c₄ + i) (by omega) (by omega),
        dbWalk_getElem_end w₂ _ (by omega)]
      congr 1; omega
  rw [hs1, hs2, hs3, hs4, hs5]

/-- **Unified Swap Lemma (Move 1 + Move 2)**:
Let `m ≥ 1` be such that every word of length `m` contains a nonempty idempotent factor under `φ`,
and let `M = 3 * m`. For any walks `a₁ : x → u`, `a₂ : u → x`, `b₁ : x → u` in `B_{M+1}`,
swapping `a₁` and `b₁` preserves `evalWord φ`. -/
theorem evalWord_dbWalk_swap {m : ℕ} (hm : 0 < m)
    (φ : FreeSemigroup α →ₙ* S) (hbp : SatisfiesBPIdentity S)
    (hidem : ∀ w : List α, w.length = m →
      ∃ r s : ℕ, r < s ∧ s ≤ m ∧
        ∃ e : S, IsIdempotentElem e ∧ evalWord φ ((w.drop r).take (s - r)) = (e : WithOne S))
    {x u : DBVertex α (3 * m)}
    (a₁ : DBWalk α (3 * m) x u) (a₂ : DBWalk α (3 * m) u x) (b₁ : DBWalk α (3 * m) x u) :
    evalWord φ ((a₁.append a₂).append b₁).word =
    evalWord φ ((b₁.append a₂).append a₁).word := by
  by_cases hL₂ : 2 * m ≤ a₂.length
  · obtain ⟨rx, sx, hrx_lt, hsx_le, e, he, hE_eval⟩ :=
      hidem (x.val.take m) (by simp [x.len]; omega)
    obtain ⟨ru, su, hru_lt, hsu_le, f, hf, hF_eval⟩ :=
      hidem ((u.val.drop m).take m) (by simp [u.len]; omega)
    have hW₁ := dbWalk_word_decomp_long hm a₂ hL₂ hrx_lt hsx_le hru_lt hsu_le a₁ b₁
    have hW₂ := dbWalk_word_decomp_long hm a₂ hL₂ hrx_lt hsx_le hru_lt hsu_le b₁ a₁
    dsimp only at hW₁ hW₂
    rw [hW₁, hW₂]
    simp only [evalWord_append, hE_eval, hF_eval]
    set P := evalWord φ (x.val.take rx)
    set A := evalWord φ ((a₁.word.drop sx).take (a₁.length + m + ru - sx))
    set B := evalWord φ ((b₁.word.drop sx).take (b₁.length + m + ru - sx))
    set U := evalWord φ ((a₂.word.drop (m + su)).take (a₂.length + rx - (m + su)))
    set Q := evalWord φ (u.val.drop (m + su))
    set ee : WithOne S := ↑e
    set ff : WithOne S := ↑f
    have hmid : ee * A * ff * U * ee * B * ff = ee * B * ff * U * ee * A * ff :=
      bp_withOne hbp he hf A U B
    calc
      P * (ee * (A * (ff * (U * (ee * (B * (ff * Q)))))))
          = P * (ee * A * ff * U * ee * B * ff) * Q := by simp only [mul_assoc]
      _ = P * (ee * B * ff * U * ee * A * ff) * Q := by rw [hmid]
      _ = P * (ee * (B * (ff * (U * (ee * (A * (ff * Q))))))) := by simp only [mul_assoc]
  · push Not at hL₂
    obtain ⟨rx, sx, hrx_lt, hsx_le, g, hg, hG_eval⟩ :=
      hidem (x.val.take m) (by simp [x.len]; omega)
    have hoverlap : ∀ j (hj : j < m),
        u.val[a₂.length + j]'(by rw [u.len]; omega) = x.val[j]'(by rw [x.len]; omega) := by
      intro j hj
      have h1 := dbWalk_getElem_start a₂ (a₂.length + j) (by omega) (by rw [a₂.length_word]; omega)
      have h2 := dbWalk_getElem_end a₂ (a₂.length + j) (by omega) (by rw [a₂.length_word]; omega)
      have hsub : a₂.length + j - a₂.length = j := by omega
      rw [← h1, h2]
      congr 1
    let G := ((x.val.take m).drop rx).take (sx - rx)
    let H : DBWalk α (3 * m) x u → List α := fun w => (w.word.drop rx).take (w.length + a₂.length)
    let T : DBWalk α (3 * m) x u → List α := fun w => (w.word.drop sx).take (w.length + a₂.length)
    let Mseg : DBWalk α (3 * m) x u → List α := fun w =>
      (w.word.drop rx).take (w.length + a₂.length + (sx - rx))
    have hM_right : ∀ w : DBWalk α (3 * m) x u, Mseg w = H w ++ G := by
      intro w
      apply List.ext_getElem
      · simp [Mseg, H, G, w.length_word, x.len]; omega
      · intro i hi1 hi2
        rw [List.getElem_append]
        split_ifs with hlt
        · simp [Mseg, H]
        · simp only [G, Mseg, List.getElem_take, List.getElem_drop]
          rw [dbWalk_getElem_end w (rx + i) (by simp [H, w.length_word] at hlt; omega)
            (by rw [w.length_word]; simp [Mseg, w.length_word] at hi1; omega)]
          have hHlen : (H w).length = w.length + a₂.length := by
            simp [H, w.length_word]; omega
          have hidx : rx + i - w.length = a₂.length + (rx + (i - (H w).length)) := by omega
          simp only [hidx]
          exact hoverlap (rx + (i - (H w).length)) (by simp [Mseg, w.length_word] at hi1; omega)
    have hM_left : ∀ w : DBWalk α (3 * m) x u, Mseg w = G ++ T w := by
      intro w
      apply List.ext_getElem
      · simp [Mseg, G, T, w.length_word, x.len]; omega
      · intro i hi1 hi2
        rw [List.getElem_append]
        split_ifs with hlt
        · simp only [G, Mseg, List.getElem_take, List.getElem_drop]
          have hGlen : G.length = sx - rx := by simp [G, x.len]; omega
          exact dbWalk_getElem_start w (rx + i) (by omega)
            (by rw [w.length_word]; omega)
        · simp only [Mseg, T, List.getElem_take, List.getElem_drop]
          have hGlen : G.length = sx - rx := by simp [G, x.len]; omega
          congr 1; omega
    have hM_mem : ∀ w : DBWalk α (3 * m) x u,
        ∃ s : S, evalWord φ (Mseg w) = (s : WithOne S) ∧ g * s * g = s := by
      intro w
      have hlen : (Mseg w).length = w.length + a₂.length + (sx - rx) := by
        simp [Mseg, w.length_word]; omega
      have hne : Mseg w ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      set s := φ (listToFreeSemigroup (Mseg w) hne)
      have hev : evalWord φ (Mseg w) = (s : WithOne S) := evalWord_ne_nil φ hne
      refine ⟨s, hev, WithOne.coe_injective ?_⟩
      have hL : (g : WithOne S) * (s : WithOne S) = (s : WithOne S) := by
        rw [← hev, hM_left w, evalWord_append, hG_eval, ← mul_assoc, ← WithOne.coe_mul, hg.eq]
      have hR : (s : WithOne S) * (g : WithOne S) = (s : WithOne S) := by
        rw [← hev, hM_right w, evalWord_append, hG_eval, mul_assoc, ← WithOne.coe_mul, hg.eq]
      rw [WithOne.coe_mul, WithOne.coe_mul, hL, hR]
    obtain ⟨s₁, hs₁_ev, hs₁_g⟩ := hM_mem a₁
    obtain ⟨s₂, hs₂_ev, hs₂_g⟩ := hM_mem b₁
    have hcomm : (s₁ : WithOne S) * (s₂ : WithOne S) = (s₂ : WithOne S) * (s₁ : WithOne S) := by
      rw [← WithOne.coe_mul, ← WithOne.coe_mul, ← hs₁_g, ← hs₂_g, bp_local_comm hbp hg s₁ s₂]
    have hmid : ∀ w₁ w₂ : DBWalk α (3 * m) x u,
        evalWord φ (H w₁) * ((g : WithOne S) * evalWord φ (T w₂)) =
          evalWord φ (Mseg w₁) * evalWord φ (Mseg w₂) := by
      intro w₁ w₂
      calc
        evalWord φ (H w₁) * ((g : WithOne S) * evalWord φ (T w₂))
            = evalWord φ (H w₁) * ((g : WithOne S) * (g : WithOne S)) * evalWord φ (T w₂) := by
              rw [← WithOne.coe_mul, hg.eq, mul_assoc]
        _ = (evalWord φ (H w₁) * evalWord φ G) * (evalWord φ G * evalWord φ (T w₂)) := by
              rw [hG_eval]; simp only [mul_assoc]
        _ = evalWord φ (Mseg w₁) * evalWord φ (Mseg w₂) := by
              rw [← evalWord_append, ← hM_right w₁, ← evalWord_append, ← hM_left w₂]
    have hW₁ := dbWalk_word_decomp_short a₂ hL₂ hrx_lt hsx_le a₁ b₁
    have hW₂ := dbWalk_word_decomp_short a₂ hL₂ hrx_lt hsx_le b₁ a₁
    dsimp only at hW₁ hW₂
    rw [hW₁, hW₂]
    simp only [evalWord_append, hG_eval]
    set P := evalWord φ (x.val.take rx)
    set Q := evalWord φ (u.val.drop (a₂.length + sx))
    calc
      P * (evalWord φ (H a₁) * ((g : WithOne S) * (evalWord φ (T b₁) * Q)))
          = P * (evalWord φ (H a₁) * ((g : WithOne S) * evalWord φ (T b₁))) * Q := by
            simp only [mul_assoc]
      _ = P * ((s₁ : WithOne S) * (s₂ : WithOne S)) * Q := by
            rw [hmid a₁ b₁, hs₁_ev, hs₂_ev]
      _ = P * ((s₂ : WithOne S) * (s₁ : WithOne S)) * Q := by rw [hcomm]
      _ = P * (evalWord φ (H b₁) * ((g : WithOne S) * evalWord φ (T a₁))) * Q := by
            rw [hmid b₁ a₁, hs₁_ev, hs₂_ev]
      _ = P * (evalWord φ (H b₁) * ((g : WithOne S) * (evalWord φ (T a₁) * Q))) := by
            simp only [mul_assoc]

/-- **Lemma A1 (Equal edge-count invariance)**:
If two coterminal walks `p, q : x → y` in `B_{3m+1}` have the exact same edge multiplicities,
then `evalWord φ p.word = evalWord φ q.word`. -/
theorem evalWord_eq_of_edgeCount_eq [DecidableEq α] {m : ℕ} (hm : 0 < m)
    (φ : FreeSemigroup α →ₙ* S) (hbp : SatisfiesBPIdentity S)
    (hidem : ∀ w : List α, w.length = m →
      ∃ r s : ℕ, r < s ∧ s ≤ m ∧
        ∃ e : S, IsIdempotentElem e ∧ evalWord φ ((w.drop r).take (s - r)) = (e : WithOne S))
    {x y : DBVertex α (3 * m)} (p q : DBWalk α (3 * m) x y)
    (hcnt : ∀ e, p.edgeCount e = q.edgeCount e) :
    evalWord φ p.word = evalWord φ q.word := by
  generalize hn : p.length = n
  induction n generalizing x y p q with
  | zero =>
    cases p with
    | nil _ =>
      cases q with
      | nil _ => rfl
      | cons e₀ _ _ rest =>
        have h0 := hcnt e₀
        simp only [DBWalk.edgeCount_nil, DBWalk.edgeCount_cons, ↓reduceIte] at h0
        omega
    | cons _ _ _ _ => simp at hn
  | succ n ih =>
    cases p with
    | nil _ => simp at hn
    | cons e₁ hs₁ ht₁ p' =>
      simp only [DBWalk.length_cons] at hn
      have hq_e₁ : 0 < q.edgeCount e₁ := by
        rw [← hcnt e₁]
        simp only [DBWalk.edgeCount_cons, ↓reduceIte]
        omega
      cases q with
      | nil _ => simp only [DBWalk.edgeCount_nil] at hq_e₁; omega
      | cons e₂ hs₂ ht₂ q' =>
        by_cases heq : e₁ = e₂
        · subst heq
          cases ht₁; cases ht₂
          have hcnt' : ∀ e, p'.edgeCount e = q'.edgeCount e := fun e => by
            have := hcnt e
            simp only [DBWalk.edgeCount_cons] at this
            omega
          have hih := ih p' q' hcnt' (by omega)
          rw [DBWalk.word_cons, DBWalk.word_cons]
          change evalWord φ ([dbFirstChar e₁] ++ p'.word) =
            evalWord φ ([dbFirstChar e₁] ++ q'.word)
          rw [evalWord_append, evalWord_append, hih]
        · obtain ⟨q₁, q₂, hq_split⟩ := (DBWalk.cons e₂ hs₂ ht₂ q').split_at_edge hq_e₁
          have hsrc₁ : dbSrc e₁ = x := hs₁
          cases hsrc₁
          cases ht₁
          have hex_u : ∃ u : DBVertex α (3 * m), u ∈ q₁.vertices ∧ u ∈ q₂.vertices := by
            by_cases hx_in : dbSrc e₁ ∈ q₂.vertices
            · exact ⟨dbSrc e₁, q₁.start_mem_vertices, hx_in⟩
            · have hp'_e₂ : 0 < p'.edgeCount e₂ := by
                have h2 := hcnt e₂
                simp only [DBWalk.edgeCount_cons, ↓reduceIte] at h2
                have hne' : e₁ ≠ e₂ := heq
                simp only [hne', ↓reduceIte, Nat.zero_add] at h2
                omega
              obtain ⟨s₁, s₂, hp'_eq⟩ := p'.split_at_edge hp'_e₂
              have hsrc₂ : dbSrc e₂ = dbSrc e₁ := hs₂
              obtain ⟨e_exit, he_s₁, hsrc_in, htgt_out⟩ :=
                s₁.exists_exit_edge { v | v ∈ q₂.vertices } q₂.start_mem_vertices (hsrc₂ ▸ hx_in)
              have he_p : 0 < (DBWalk.cons e₁ rfl rfl p').edgeCount e_exit := by
                have : p'.edgeCount e_exit = s₁.edgeCount e_exit +
                    (DBWalk.cons e₂ rfl rfl s₂).edgeCount e_exit := by
                  rw [hp'_eq, DBWalk.edgeCount_append]
                rw [DBWalk.edgeCount_cons]; omega
              have he_q : 0 < (q₁.append (DBWalk.cons e₁ rfl rfl q₂)).edgeCount e_exit := by
                rw [← hq_split, ← hcnt e_exit]; exact he_p
              have he_not_q₂ : q₂.edgeCount e_exit = 0 := by
                by_contra hpos
                obtain ⟨r₁, r₂, hr_eq⟩ := q₂.split_at_edge (Nat.pos_of_ne_zero hpos)
                have : dbTgt e_exit ∈ q₂.vertices := by
                  rw [hr_eq, DBWalk.mem_vertices_append]; right; simp
                exact htgt_out this
              have he_not_e₁ : e₁ ≠ e_exit := fun hEq =>
                hx_in (hEq ▸ hsrc_in)
              have he_q₁ : 0 < q₁.edgeCount e_exit := by
                rw [DBWalk.edgeCount_append, DBWalk.edgeCount_cons, he_not_q₂] at he_q
                simp only [he_not_e₁, ↓reduceIte, Nat.add_zero] at he_q
                exact he_q
              exact ⟨dbSrc e_exit, q₁.src_mem_vertices_of_edgeCount_pos he_q₁, hsrc_in⟩
          obtain ⟨u, hu₁, hu₂⟩ := hex_u
          obtain ⟨a₁, a₂, hq₁_eq⟩ := q₁.split_at_vertex hu₁
          obtain ⟨b₁, b₂, hq₂_eq⟩ := q₂.split_at_vertex hu₂
          let c₁ : DBWalk α (3 * m) (dbSrc e₁) u := DBWalk.cons e₁ rfl rfl b₁
          let q_swap : DBWalk α (3 * m) (dbSrc e₁) y :=
            ((c₁.append a₂).append a₁).append b₂
          have hq_eq_word : (DBWalk.cons e₂ hs₂ ht₂ q').word =
              (((a₁.append a₂).append c₁).append b₂).word := by
            have h1 : q₁.append (DBWalk.cons e₁ rfl rfl q₂) =
                ((a₁.append a₂).append c₁).append b₂ := by
              rw [hq₁_eq, hq₂_eq]
              have hassoc : ∀ {v₁ v₂ v₃ v₄ : DBVertex α (3 * m)}
                  (w₁ : DBWalk α (3 * m) v₁ v₂) (w₂ : DBWalk α (3 * m) v₂ v₃)
                  (w₃ : DBWalk α (3 * m) v₃ v₄),
                  w₁.append (w₂.append w₃) = (w₁.append w₂).append w₃ := by
                intro _ _ _ _ w₁ w₂ w₃
                induction w₁ with
                | nil _ => rfl
                | cons _ _ _ _ ih1 => simp only [DBWalk.append_cons, ih1]
              have hcons : DBWalk.cons e₁ rfl rfl (b₁.append b₂) = c₁.append b₂ := rfl
              rw [hcons, hassoc]
            rw [hq_split, h1]
          have heval_swap : evalWord φ (DBWalk.cons e₂ hs₂ ht₂ q').word =
              evalWord φ q_swap.word := by
            rw [hq_eq_word]
            dsimp only [q_swap]
            rw [DBWalk.word_append ((a₁.append a₂).append c₁) b₂,
              DBWalk.word_append ((c₁.append a₂).append a₁) b₂,
              evalWord_append, evalWord_append,
              evalWord_dbWalk_swap hm φ hbp hidem a₁ a₂ c₁]
          let q_tail : DBWalk α (3 * m) (dbTgt e₁) y := ((b₁.append a₂).append a₁).append b₂
          have hq_swap_cons : q_swap = DBWalk.cons e₁ rfl rfl q_tail := rfl
          have hcnt_tail : ∀ e, p'.edgeCount e = q_tail.edgeCount e := fun e => by
            have hq_c : (DBWalk.cons e₂ hs₂ ht₂ q').edgeCount e = q_swap.edgeCount e := by
              rw [hq_split, hq₁_eq, hq₂_eq]
              simp only [q_swap, c₁, DBWalk.edgeCount_append, DBWalk.edgeCount_cons]
              omega
            have h1 := hcnt e
            rw [hq_c, hq_swap_cons] at h1
            simp only [DBWalk.edgeCount_cons] at h1
            omega
          have hih := ih p' q_tail hcnt_tail (by omega)
          rw [heval_swap, hq_swap_cons, DBWalk.word_cons, DBWalk.word_cons]
          change evalWord φ ([dbFirstChar e₁] ++ p'.word) =
            evalWord φ ([dbFirstChar e₁] ++ q_tail.word)
          rw [evalWord_append, evalWord_append, hih]

end SwapAndEqualCounts

/-! ### Cycle pumping up and down (Move 3) -/

section CyclePumping

private theorem powWalk_append_word {α : Type*} [DecidableEq α] {M : ℕ} {v : DBVertex α M}
    (D : DBWalk α M v v) (k : ℕ) :
    ∀ {x : DBVertex α M} (p₁ : DBWalk α M x v),
      ∃ pD : DBWalk α M v v,
        (∀ e, pD.edgeCount e = k * D.edgeCount e) ∧
        (p₁.append pD).word = p₁.word ++ (List.replicate k D.suffixChars).flatten := by
  induction k with
  | zero =>
    intro x p₁
    exact ⟨DBWalk.nil v, fun _ => by simp, by rw [DBWalk.word_append]; simp⟩
  | succ k ih =>
    intro x p₁
    obtain ⟨pD, hcnt, hword⟩ := ih p₁
    refine ⟨pD.append D, fun e => ?_, ?_⟩
    · rw [DBWalk.edgeCount_append, hcnt]; ring
    · rw [DBWalk.word_append, DBWalk.suffixChars_append, ← List.append_assoc,
        ← DBWalk.word_append, hword, List.append_assoc, ← List.flatten_concat,
        ← List.replicate_succ']

/-- **Pumping a directed cycle up by 1 copy** (Move 3 upward):
If `D : v → v` is a nonempty simple cycle and every edge of `D` occurs at least `|S| + 1` times
in `p : x → y`, then there exists `p' : x → y` with `evalWord φ p'.word = evalWord φ p.word`
and `p'.edgeCount = p.edgeCount + D.edgeCount`. -/
theorem evalWord_pump_cycle_up {α S : Type*} [Finite α] [DecidableEq α] [Semigroup S] [Fintype S]
    {m : ℕ} (hm : 0 < m)
    (φ : FreeSemigroup α →ₙ* S) (hap : IsAperiodicSemigroup S) (hbp : SatisfiesBPIdentity S)
    (hidem : ∀ w : List α, w.length = m →
      ∃ r s : ℕ, r < s ∧ s ≤ m ∧
        ∃ e : S, IsIdempotentElem e ∧ evalWord φ ((w.drop r).take (s - r)) = (e : WithOne S))
    {x y v : DBVertex α (3 * m)} (p : DBWalk α (3 * m) x y) (D : DBWalk α (3 * m) v v)
    (hDpos : 0 < D.length) (hD1 : ∀ e, D.edgeCount e ≤ 1)
    (hge : ∀ e, 0 < D.edgeCount e → Fintype.card S + 1 ≤ p.edgeCount e) :
    ∃ p' : DBWalk α (3 * m) x y,
      evalWord φ p'.word = evalWord φ p.word ∧
      ∀ e, p'.edgeCount e = p.edgeCount e + D.edgeCount e := by
  let _ : Fintype α := Fintype.ofFinite α
  set n := Fintype.card S
  have hn_pos : 0 < n := by
    cases D with
    | nil _ => simp at hDpos
    | cons e₀ _ _ _ =>
      have : Nonempty S := ⟨φ (FreeSemigroup.of (dbLastChar e₀))⟩
      exact Fintype.card_pos
  let c₀ : DBEdge α (3 * m) → ℕ := fun e => p.edgeCount e - n * D.edgeCount e
  have hle_n : ∀ e, n * D.edgeCount e ≤ p.edgeCount e := fun e => by
    by_cases h0 : D.edgeCount e = 0
    · simp [h0]
    · have h1 := hD1 e
      have h2 := hge e (Nat.pos_of_ne_zero h0)
      have heq : D.edgeCount e = 1 := by omega
      rw [heq, mul_one]; omega
  have hsupp_eq : ∀ e, 0 < c₀ e ↔ 0 < p.edgeCount e := fun e => by
    simp only [c₀]
    by_cases h0 : D.edgeCount e = 0
    · simp [h0]
    · have h1 := hD1 e
      have h2 := hge e (Nat.pos_of_ne_zero h0)
      have heq : D.edgeCount e = 1 := by omega
      rw [heq, mul_one]; omega
  have hbal₀ : IsBalanced c₀ x y := by
    intro w
    have h1 := isBalanced_edgeCount p w
    have hD_circ := isNatCirculation_of_closed_walk D w
    have hmul : n * outDeg (fun e => D.edgeCount e) w = n * inDeg (fun e => D.edgeCount e) w :=
      congrArg (n * ·) hD_circ
    have ho : outDeg c₀ w + n * outDeg (fun e => D.edgeCount e) w =
        outDeg (fun e => p.edgeCount e) w := by
      simp only [outDeg_eq_sum, c₀, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hle_n e)
    have hi : inDeg c₀ w + n * inDeg (fun e => D.edgeCount e) w =
        inDeg (fun e => p.edgeCount e) w := by
      simp only [inDeg_eq_sum, c₀, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hle_n e)
    omega
  have hconn₀ : ∀ e, 0 < c₀ e →
      ∃ r : DBWalk α (3 * m) x (dbSrc e), ∀ e', 0 < r.edgeCount e' → 0 < c₀ e' := by
    intro e he
    have hp_e : 0 < p.edgeCount e := (hsupp_eq e).mp he
    obtain ⟨r₁, r₂, hp_eq⟩ := p.split_at_edge hp_e
    refine ⟨r₁, fun e' he' => (hsupp_eq e').mpr ?_⟩
    rw [hp_eq, DBWalk.edgeCount_append]; omega
  obtain ⟨p₀, hp₀_cnt⟩ := exists_dbWalk_of_balanced c₀ x y hbal₀ hconn₀
  have hv_mem : v ∈ p₀.vertices := by
    cases D with
    | nil _ => simp at hDpos
    | cons e₀ hs₀ ht₀ rest₀ =>
      have he₀_D : 0 < (DBWalk.cons e₀ hs₀ ht₀ rest₀).edgeCount e₀ := by
        rw [DBWalk.edgeCount_cons]; simp
      have he₀_p₀ : 0 < p₀.edgeCount e₀ := by
        rw [hp₀_cnt e₀, hsupp_eq e₀]
        have := hge e₀ he₀_D; omega
      exact hs₀ ▸ p₀.src_mem_vertices_of_edgeCount_pos he₀_p₀
  obtain ⟨p₁, p₂, hp₀_split⟩ := p₀.split_at_vertex hv_mem
  obtain ⟨Dn, hDn_cnt, hDn_word⟩ := powWalk_append_word D n p₁
  let p_star : DBWalk α (3 * m) x y := (p₁.append Dn).append p₂
  let p_next : DBWalk α (3 * m) x y := ((p₁.append Dn).append D).append p₂
  have hp_star_cnt : ∀ e, p.edgeCount e = p_star.edgeCount e := fun e => by
    have h0 : p₀.edgeCount e = p₁.edgeCount e + p₂.edgeCount e := by
      rw [hp₀_split, DBWalk.edgeCount_append]
    simp only [p_star, DBWalk.edgeCount_append, hDn_cnt]
    have hc := hp₀_cnt e
    simp only [c₀] at hc
    have := hle_n e
    omega
  have hp_next_cnt : ∀ e, p_next.edgeCount e = p.edgeCount e + D.edgeCount e := fun e => by
    rw [hp_star_cnt e]
    simp only [p_star, p_next, DBWalk.edgeCount_append]
    omega
  have hD_suff_ne : D.suffixChars ≠ [] := by
    intro h
    have : D.suffixChars.length = D.length := D.length_suffixChars
    rw [h] at this; simp at this; omega
  set s := φ (listToFreeSemigroup D.suffixChars hD_suff_ne)
  have hD_eval : evalWord φ D.suffixChars = (s : WithOne S) := evalWord_ne_nil φ hD_suff_ne
  have hap_s : powSucc s ((n - 1) + 1) = powSucc s (n - 1) :=
    powSucc_eq_of_isAperiodic_fintype hap s (by omega)
  rw [Nat.sub_add_cancel hn_pos] at hap_s
  have hpow_eq : (s : WithOne S) ^ n = (s : WithOne S) ^ (n + 1) := by
    have h1 := powSucc_coe_withOne s (n - 1)
    have h2 := powSucc_coe_withOne s n
    rw [Nat.sub_add_cancel hn_pos] at h1
    rw [← h1, ← h2, hap_s]
  have heval_star_next : evalWord φ p_next.word = evalWord φ p_star.word := by
    have hw_star :
        p_star.word = p₁.word ++ (List.replicate n D.suffixChars).flatten ++ p₂.suffixChars := by
      simp only [p_star, DBWalk.word_append, hDn_word]
    have hw_next : p_next.word =
        p₁.word ++ (List.replicate n D.suffixChars).flatten ++ D.suffixChars ++ p₂.suffixChars := by
      simp only [p_next, DBWalk.word_append, hDn_word]
    rw [hw_star, hw_next]
    simp only [evalWord_append, evalWord_replicate_flatten, hD_eval]
    calc
      evalWord φ p₁.word * (s : WithOne S) ^ n * (s : WithOne S) * evalWord φ p₂.suffixChars
          = evalWord φ p₁.word * ((s : WithOne S) ^ n * (s : WithOne S)) *
              evalWord φ p₂.suffixChars := by simp only [mul_assoc]
      _ = evalWord φ p₁.word * (s : WithOne S) ^ (n + 1) * evalWord φ p₂.suffixChars := by
            rw [← pow_succ]
      _ = evalWord φ p₁.word * (s : WithOne S) ^ n * evalWord φ p₂.suffixChars := by
            rw [← hpow_eq]
  have heval_p_star : evalWord φ p.word = evalWord φ p_star.word :=
    evalWord_eq_of_edgeCount_eq hm φ hbp hidem p p_star hp_star_cnt
  exact ⟨p_next, heval_star_next.trans heval_p_star.symm, hp_next_cnt⟩

/-- **Pumping a directed cycle down by 1 copy** (Move 3 downward):
If `D : v → v` is a nonempty simple cycle and every edge of `D` occurs at least `|S| + 2` times
in `p : x → y`, then there exists `p' : x → y` with `evalWord φ p'.word = evalWord φ p.word`
and `p'.edgeCount + D.edgeCount = p.edgeCount`. -/
theorem evalWord_pump_cycle_down {α S : Type*} [Finite α] [DecidableEq α] [Semigroup S] [Fintype S]
    {m : ℕ} (hm : 0 < m)
    (φ : FreeSemigroup α →ₙ* S) (hap : IsAperiodicSemigroup S) (hbp : SatisfiesBPIdentity S)
    (hidem : ∀ w : List α, w.length = m →
      ∃ r s : ℕ, r < s ∧ s ≤ m ∧
        ∃ e : S, IsIdempotentElem e ∧ evalWord φ ((w.drop r).take (s - r)) = (e : WithOne S))
    {x y v : DBVertex α (3 * m)} (p : DBWalk α (3 * m) x y) (D : DBWalk α (3 * m) v v)
    (hDpos : 0 < D.length) (hD1 : ∀ e, D.edgeCount e ≤ 1)
    (hge : ∀ e, 0 < D.edgeCount e → Fintype.card S + 2 ≤ p.edgeCount e) :
    ∃ p' : DBWalk α (3 * m) x y,
      evalWord φ p'.word = evalWord φ p.word ∧
      ∀ e, p'.edgeCount e + D.edgeCount e = p.edgeCount e := by
  let _ : Fintype α := Fintype.ofFinite α
  let c' : DBEdge α (3 * m) → ℕ := fun e => p.edgeCount e - D.edgeCount e
  have hle : ∀ e, D.edgeCount e ≤ p.edgeCount e := fun e => by
    by_cases h0 : D.edgeCount e = 0
    · simp [h0]
    · have := hD1 e; have := hge e (Nat.pos_of_ne_zero h0); omega
  have hsupp_eq : ∀ e, 0 < c' e ↔ 0 < p.edgeCount e := fun e => by
    simp only [c']
    by_cases h0 : D.edgeCount e = 0
    · simp [h0]
    · have := hD1 e; have := hge e (Nat.pos_of_ne_zero h0); omega
  have hbal' : IsBalanced c' x y := by
    intro w
    have h1 := isBalanced_edgeCount p w
    have hD_circ := isNatCirculation_of_closed_walk D w
    have ho : outDeg c' w + outDeg (fun e => D.edgeCount e) w =
        outDeg (fun e => p.edgeCount e) w := by
      simp only [outDeg_eq_sum, c', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hle e)
    have hi : inDeg c' w + inDeg (fun e => D.edgeCount e) w =
        inDeg (fun e => p.edgeCount e) w := by
      simp only [inDeg_eq_sum, c', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hle e)
    omega
  have hconn' : ∀ e, 0 < c' e →
      ∃ r : DBWalk α (3 * m) x (dbSrc e), ∀ e', 0 < r.edgeCount e' → 0 < c' e' := by
    intro e he
    obtain ⟨r₁, _, hp_eq⟩ := p.split_at_edge ((hsupp_eq e).mp he)
    refine ⟨r₁, fun e' he' => (hsupp_eq e').mpr ?_⟩
    rw [hp_eq, DBWalk.edgeCount_append]; omega
  obtain ⟨p', hp'_cnt⟩ := exists_dbWalk_of_balanced c' x y hbal' hconn'
  have hp'_ge : ∀ e, 0 < D.edgeCount e → Fintype.card S + 1 ≤ p'.edgeCount e := fun e he => by
    rw [hp'_cnt e]; simp only [c']; have := hD1 e; have := hge e he; omega
  obtain ⟨p_up, hp_up_eval, hp_up_cnt⟩ :=
    evalWord_pump_cycle_up hm φ hap hbp hidem p' D hDpos hD1 hp'_ge
  have hsame : ∀ e, p_up.edgeCount e = p.edgeCount e := fun e => by
    rw [hp_up_cnt e, hp'_cnt e]; simp only [c']; exact Nat.sub_add_cancel (hle e)
  have heval_same : evalWord φ p_up.word = evalWord φ p.word :=
    evalWord_eq_of_edgeCount_eq hm φ hbp hidem p_up p hsame
  refine ⟨p', hp_up_eval.symm.trans heval_same, fun e => ?_⟩
  rw [hp'_cnt e]; simp only [c']; exact Nat.sub_add_cancel (hle e)

end CyclePumping

end Papers.arxiv_2011_06262
