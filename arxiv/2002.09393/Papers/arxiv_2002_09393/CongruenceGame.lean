module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Edon Kelmendi, Rafał
   Stefański, Georg Zetzsche, "Extensions of $\omega$-Regular Languages", arXiv:2002.09393,
   https://arxiv.org/abs/2002.09393. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09393.Congruences

import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith

/-!
# The Congruence Game

Intervals in `(ω, <)`, the Congruence Game (Definition 4.1), the equivalence between Duplicator
winning the congruence game and membership in `langU` (Lemma 4.2, `lem:congruence-game`), and
the neutral-letter semantic game `CongGameSem` used to formalize the congruence game in `MSO+L`
(`arXiv:2002.09393`, Section 4).

## Main definitions

* `Interval`, `Interval.len`, `Interval.lt`, `Interval.Disjoint`, `Interval.toSet`: nonempty
  finite connected subsets `[lo, hi]` of `ℕ`.
* `DuplicatorWins`: Definition 4.1 (the 6-round Congruence Game for `L` and `u ∈ Bool^ω`).
* `CongGameSem`: semantic predicate for the neutral-letter `MSO+L` congruence game.

## Main results

* `duplicatorWins_iff_mem_langU`: Lemma 4.2 (`lem:congruence-game`).
* `congGameSem_iff_mem_langU`: `CongGameSem L e {i | u i = true} ↔ u ∈ langU` for any
  non-`ω`-regular `L` with a neutral letter `e`.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib

/-! ### Nonempty finite intervals in `ω` -/

/-- A nonempty finite interval `[lo, hi]` in `ω` (`main.tex` Section 4). -/
@[ext]
structure Interval where
  /-- Leftmost position of the interval. -/
  lo : ℕ
  /-- Rightmost position of the interval. -/
  hi : ℕ
  /-- Nonemptiness invariant `lo ≤ hi`. -/
  le : lo ≤ hi
  deriving DecidableEq

/-- Number of positions in an interval `I = [lo, hi]`. -/
@[expose] def Interval.len (I : Interval) : ℕ := I.hi - I.lo + 1

/-- Every interval has positive length. -/
theorem Interval.len_pos (I : Interval) : 0 < I.len := by
  simp [Interval.len]

/-- Strict ordering `I < J` between intervals: `I.hi < J.lo` (`main.tex` Section 4). -/
@[expose] def Interval.lt (I J : Interval) : Prop := I.hi < J.lo

/-- Disjointness of intervals: one lies strictly before the other. -/
@[expose] def Interval.Disjoint (I J : Interval) : Prop := I.lt J ∨ J.lt I

/-- The underlying set of positions `{p | I.lo ≤ p ∧ p ≤ I.hi}` of an interval. -/
@[expose] def Interval.toSet (I : Interval) : Set ℕ := Set.Icc I.lo I.hi

/-- `Interval.lt` is transitive. -/
theorem Interval.lt_trans {I J K : Interval} (h₁ : I.lt J) (h₂ : J.lt K) : I.lt K := by
  unfold Interval.lt at h₁ h₂ ⊢
  have := J.le
  omega

/-- An infinite family of pairwise disjoint intervals contains an interval with `lo > N` for every
`N : ℕ`. -/
theorem exists_lo_gt_of_infinite_disjoint {𝒲 : Set Interval} (hinf : 𝒲.Infinite)
    (hdisj : 𝒲.Pairwise Interval.Disjoint) (N : ℕ) :
    ∃ I ∈ 𝒲, N < I.lo := by
  by_contra hall
  push Not at hall
  have hinj : Set.InjOn Interval.lo 𝒲 := by
    intro I hI J hJ hlo
    by_contra hne
    rcases hdisj hI hJ hne with hlt | hlt
    · unfold Interval.lt at hlt; have := I.le; omega
    · unfold Interval.lt at hlt; have := J.le; omega
  have hsub : Interval.lo '' 𝒲 ⊆ Set.Iic N := by
    rintro _ ⟨I, hI, rfl⟩
    exact hall I hI
  have hfin_img : (Interval.lo '' 𝒲).Finite := (Set.finite_Iic N).subset hsub
  exact hinf (hfin_img.of_finite_image hinj)

/-! ### Definition 4.1 (Congruence Game) and Lemma 4.2 (`lem:congruence-game`) -/

/-- **Definition 4.1 (Congruence Game)**: Duplicator has a winning strategy in the congruence game
for `L : ωLanguage α` and `u : ωSequence Bool` (`main.tex` lines 365–394). -/
def DuplicatorWins {α : Type} (L : ωLanguage α) (u : ωSequence Bool) : Prop :=
  ∀ 𝒲 : Set Interval, 𝒲.Infinite → 𝒲.Pairwise Interval.Disjoint →
    ∃ W V : ℕ → Interval,
      (∀ i, W i ∈ 𝒲 ∧ (W i).lt (V i) ∧ (V i).lt (W (i + 1)) ∧
        ∀ p ∈ (V i).toSet, u p = true) ∧
      ∀ w : ℕ → List α, (∀ i, (w i).length < (W i).len) →
        ∃ v : ℕ → List α, (∀ i, (v i).length < (V i).len) ∧
          ∀ idx : ℕ → ℕ, StrictMono idx →
            (concatInL L (fun k ↦ w (idx k)) ↔ concatInL L (fun k ↦ v (idx k)))

private theorem finite_list_lt_length {α : Type} [Finite α] (B : ℕ) :
    Finite {v : List α // v.length < B} := by
  let f : {v : List α // v.length < B} → Fin B → Option α :=
    fun v j ↦ v.1[j.1]?
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < B
    · exact congrFun huv ⟨i, hi⟩
    · have hu : u.1.length ≤ i := by have := u.2; omega
      have hv : v.1.length ≤ i := by have := v.2; omega
      rw [List.getElem?_eq_none hu, List.getElem?_eq_none hv]
  exact Finite.of_injective f hinj

private theorem duplicatorWins_of_mem_langU {α : Type} (L : ωLanguage α) {u : ωSequence Bool}
    (hu : u ∈ langU) : DuplicatorWins L u := by
  intro 𝒲 hinf hdisj
  have hstep : ∀ N : ℕ, ∃ I ∈ 𝒲, N < I.lo := exists_lo_gt_of_infinite_disjoint hinf hdisj
  have hU : ∀ M N : ℕ, ∃ l ≥ M, ∀ j < N, u (l + j) = true := (mem_langU_iff_forall_ge).1 hu
  -- Construct `(W i, V i)` inductively so `W i ∈ 𝒲`, `W i < V i < W (i+1)`, and `|V i| = |W i|`.
  let mkV (W : Interval) : Interval :=
    let l := Classical.choose (hU (W.hi + 1) W.len)
    ⟨l, l + W.len - 1, by have := W.len_pos; omega⟩
  have hmkV_lt (W : Interval) : W.lt (mkV W) := by
    have hspec := Classical.choose_spec (hU (W.hi + 1) W.len)
    unfold Interval.lt
    change W.hi < Classical.choose (hU (W.hi + 1) W.len)
    omega
  have hmkV_len (W : Interval) : (mkV W).len = W.len := by
    have hpos := W.len_pos
    have hle := W.le
    dsimp only [mkV, Interval.len]
    omega
  have hmkV_true (W : Interval) : ∀ p ∈ (mkV W).toSet, u p = true := by
    intro p hp
    have hspec := Classical.choose_spec (hU (W.hi + 1) W.len)
    set l := Classical.choose (hU (W.hi + 1) W.len)
    have hp1 : l ≤ p := hp.1
    have hp2 : p ≤ l + W.len - 1 := hp.2
    have hj : p - l < W.len := by have := W.len_pos; omega
    have h1 := hspec.2 (p - l) hj
    rwa [Nat.add_sub_of_le hp1] at h1
  let W0 : Interval := Classical.choose hinf.nonempty
  have hW0 : W0 ∈ 𝒲 := Classical.choose_spec hinf.nonempty
  let W : ℕ → Interval := Nat.rec W0 (fun _ prev ↦ Classical.choose (hstep (mkV prev).hi))
  let V : ℕ → Interval := fun i ↦ mkV (W i)
  have hW_mem : ∀ i, W i ∈ 𝒲 := by
    intro i
    cases i with
    | zero => exact hW0
    | succ k => exact (Classical.choose_spec (hstep (mkV (W k)).hi)).1
  have hVW_lt : ∀ i, (V i).lt (W (i + 1)) := by
    intro i
    exact (Classical.choose_spec (hstep (mkV (W i)).hi)).2
  refine ⟨W, V, fun i ↦ ⟨hW_mem i, hmkV_lt (W i), hVW_lt i, hmkV_true (W i)⟩, ?_⟩
  intro w hw
  refine ⟨w, fun i ↦ ?_, fun _ _ ↦ Iff.rfl⟩
  rw [hmkV_len (W i)]
  exact hw i

private theorem mem_langU_of_duplicatorWins {α : Type} [Finite α] {L : ωLanguage α}
    (hnotreg : ¬ L.IsRegular) {u : ωSequence Bool} (hwin : DuplicatorWins L u) :
    u ∈ langU := by
  by_contra hnotU
  have hB : ∃ B : ℕ, ∀ l : ℕ, ∃ j < B, u (l + j) = false := by
    rw [mem_langU_iff_forall_ge] at hnotU
    push Not at hnotU
    obtain ⟨M, N, hMN⟩ := hnotU
    refine ⟨M + N, fun l ↦ ?_⟩
    obtain ⟨j, hjN, hjf⟩ := hMN (l + M) (by omega)
    have hjf' : u (l + (M + j)) = false := by
      cases hval : u (l + M + j)
      · rwa [Nat.add_assoc] at hval
      · exact False.elim (hjf hval)
    exact ⟨M + j, by omega, hjf'⟩
  obtain ⟨B, hB⟩ := hB
  -- Round 1: Spoiler chooses disjoint intervals `I k = [k*(k+1), k*(k+1) + k]` of length `k + 1`.
  let mkI (k : ℕ) : Interval := ⟨k * (k + 1), k * (k + 1) + k, by omega⟩
  have hmkI_len (k : ℕ) : (mkI k).len = k + 1 := by
    simp [Interval.len, mkI]
  have hmkI_lt {a b : ℕ} (hab : a < b) : (mkI a).lt (mkI b) := by
    unfold Interval.lt
    dsimp only [mkI]
    have h1 : a + 1 ≤ b := hab
    have h2 : (a + 1) * (a + 1) ≤ b * (b + 1) := by nlinarith
    nlinarith
  have hmkI_inj : Function.Injective mkI := by
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · have hlt := hmkI_lt h; rw [hab] at hlt; unfold Interval.lt at hlt; have := (mkI b).le; omega
    · rfl
    · have hlt := hmkI_lt h; rw [← hab] at hlt; unfold Interval.lt at hlt; have := (mkI a).le; omega
  let 𝒲 : Set Interval := Set.range mkI
  have h𝒲_inf : 𝒲.Infinite := Set.infinite_range_of_injective hmkI_inj
  have h𝒲_disj : 𝒲.Pairwise Interval.Disjoint := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl (hmkI_lt h)
    · exact False.elim (hne rfl)
    · exact Or.inr (hmkI_lt h)
  -- Round 2: Duplicator chooses `W, V`.
  obtain ⟨W, V, hWV, hround3⟩ := hwin 𝒲 h𝒲_inf h𝒲_disj
  have hW_idx : ∀ i, ∃ k, W i = mkI k := fun i ↦ by
    obtain ⟨k, hk⟩ := (hWV i).1; exact ⟨k, hk.symm⟩
  choose kIdx hkIdx using hW_idx
  have hk_mono : StrictMono kIdx := by
    refine strictMono_nat_of_lt_succ fun i ↦ ?_
    have hlt : (W i).lt (W (i + 1)) := Interval.lt_trans (hWV i).2.1 (hWV i).2.2.1
    rw [hkIdx i, hkIdx (i + 1)] at hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hlt; unfold Interval.lt at hlt; have := (mkI (kIdx i)).le; omega
    · have := hmkI_lt hgt
      unfold Interval.lt at hlt this
      have := (mkI (kIdx i)).le; have := (mkI (kIdx (i + 1))).le; omega
  have hW_len_ge : ∀ i, i + 1 ≤ (W i).len := by
    intro i
    rw [hkIdx i, hmkI_len]
    have hle : i ≤ kIdx i := hk_mono.id_le i
    omega
  have hV_len_lt : ∀ i, (V i).len < B + 1 := by
    intro i
    by_contra hge
    push Not at hge
    obtain ⟨j, hjB, hjf⟩ := hB (V i).lo
    have hmem : (V i).lo + j ∈ (V i).toSet := by
      refine ⟨by omega, ?_⟩
      unfold Interval.len at hge
      have := (V i).le
      omega
    have htrue := (hWV i).2.2.2 _ hmem
    rw [htrue] at hjf
    exact Bool.noConfusion hjf
  -- Round 3: Enumerate `List α` so every finite word appears infinitely often in `w`.
  have hcnt : Countable (List α) := inferInstance
  obtain ⟨enum, henum⟩ := exists_surjective_nat (List α)
  let w : ℕ → List α := fun i ↦
    if (enum i.unpair.1).length < (W i).len then enum i.unpair.1 else []
  have hw_len : ∀ i, (w i).length < (W i).len := by
    intro i
    dsimp only [w]
    split_ifs with h
    · exact h
    · simpa using (W i).len_pos
  -- Round 4: Duplicator responds with `v : ℕ → List α` of bounded length `< B + 1`.
  obtain ⟨v, hv_len, hround5⟩ := hround3 w hw_len
  let F := {y : List α // y.length < B + 1}
  have : Finite F := finite_list_lt_length (B + 1)
  have hv_lt : ∀ i, (v i).length < B + 1 := fun i ↦ lt_trans (hv_len i) (hV_len_lt i)
  have hfreq_word : ∀ x : List α, ∃ y : F, {i : ℕ | w i = x ∧ v i = y.1}.Infinite := by
    intro x
    obtain ⟨c, rfl⟩ := henum x
    have hS_inf : {i : ℕ | w i = enum c}.Infinite := by
      refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
      let m := max (N + 1) (enum c).length
      let i := Nat.pair c m
      have hi_ge : m ≤ i := Nat.right_le_pair c m
      have hi_gt : N < i := by omega
      have hlen_lt : (enum c).length < (W (Nat.pair c m)).len := by
        have := hW_len_ge (Nat.pair c m); omega
      have hwi : w i = enum c := by
        dsimp only [w, i]
        rw [Nat.unpair_pair]
        simp only [hlen_lt, ↓reduceIte]
      exact ⟨i, hwi, hi_gt⟩
    obtain ⟨y, t, ht_inf, ht_sub, ht_eq⟩ :=
      infinite_pigeonhole_principle (fun i ↦ (⟨v i, hv_lt i⟩ : F)) hS_inf
    refine ⟨y, ht_inf.mono fun i hi ↦ ⟨ht_sub hi, congrArg Subtype.val (ht_eq i hi)⟩⟩
  choose f hf_inf using hfreq_word
  -- Define kernel equivalence relation `r` of `f` (refined by `x = [] ↔ y = []` for safety).
  let r : Setoid (List α) :=
    { r := fun x y ↦ (f x).1 = (f y).1
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
  have hr_fin : Finite (Quotient r) := by
    let g : Quotient r → F := Quotient.lift f (fun _ _ h ↦ Subtype.ext h)
    have hginj : Function.Injective g := by
      intro q₁ q₂ hq
      exact Quotient.inductionOn₂ q₁ q₂
        (fun x y h ↦ Quotient.sound (congrArg Subtype.val h)) hq
    exact Finite.of_injective g hginj
  have hnotrec : ¬ RecognizesOmegaLang r L := by
    intro hrec
    exact hnotreg ((isRegular_iff_exists_finiteIndex_recognizes L).2 ⟨r, hr_fin, hrec⟩)
  rw [recognizesOmegaLang_iff] at hnotrec
  push Not at hnotrec
  obtain ⟨a, b, hab, hdiff⟩ := hnotrec
  have hseq_exists : ∃ s : ℕ → List α, ¬ (concatInL L s ↔ concatInL L (fun n ↦ (f (s n)).1)) := by
    by_contra hall
    push Not at hall
    have ha := hall a
    have hb := hall b
    have hfa_eq : (fun n ↦ (f (a n)).1) = (fun n ↦ (f (b n)).1) := funext hab
    rw [hfa_eq] at ha
    have heq : concatInL L a ↔ concatInL L b := ha.trans hb.symm
    tauto
  obtain ⟨s, hs_diff⟩ := hseq_exists
  -- Round 5: Spoiler picks strictly increasing `idx` with `w (idx n) = s n` and `v (idx n) = (f (s
  -- n)).1`.
  have hnext : ∀ (n bound : ℕ), ∃ i > bound, w i = s n ∧ v i = (f (s n)).1 := by
    intro n bound
    obtain ⟨i, hi_mem, hi_gt⟩ := (hf_inf (s n)).exists_gt bound
    exact ⟨i, hi_gt, hi_mem⟩
  let idx : ℕ → ℕ := Nat.rec
    (Classical.choose (hf_inf (s 0)).nonempty)
    (fun n prev ↦ Classical.choose (hnext (n + 1) prev))
  have hidx_mono : StrictMono idx := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    exact (Classical.choose_spec (hnext (n + 1) (idx n))).1
  have hidx_eq : ∀ n, w (idx n) = s n ∧ v (idx n) = (f (s n)).1 := by
    intro n
    cases n with
    | zero => exact Classical.choose_spec (hf_inf (s 0)).nonempty
    | succ k => exact (Classical.choose_spec (hnext (k + 1) (idx k))).2
  have hwin5 := hround5 idx hidx_mono
  have hw_eq : (fun n ↦ w (idx n)) = s := funext fun n ↦ (hidx_eq n).1
  have hv_eq : (fun n ↦ v (idx n)) = fun n ↦ (f (s n)).1 := funext fun n ↦ (hidx_eq n).2
  rw [hw_eq, hv_eq] at hwin5
  exact hs_diff hwin5

/-- **Lemma 4.2 (`lem:congruence-game`)**: if `L ⊆ α^ω` (over a finite alphabet `α`) is not
`ω`-regular, then Duplicator wins the congruence game for `u` if and only if `u ∈ langU`. -/
theorem duplicatorWins_iff_mem_langU {α : Type} [Finite α] {L : ωLanguage α}
    (hnotreg : ¬ L.IsRegular) (u : ωSequence Bool) :
    DuplicatorWins L u ↔ u ∈ langU :=
  ⟨mem_langU_of_duplicatorWins hnotreg, duplicatorWins_of_mem_langU L⟩

/-! ### Semantic formulation of the `MSO+L` Congruence Game with a neutral letter -/

/-- Endpoint matching predicate for disjoint intervals encoded by `(X, Y)`. -/
def MatchInterval (X Y : Set ℕ) (x y : ℕ) : Prop :=
  x ∈ X ∧ y ∈ Y ∧ x ≤ y ∧
    (∀ z : ℕ, x < z → z ≤ y → z ∉ X) ∧
    (∀ z : ℕ, x ≤ z → z < y → z ∉ Y)

/-- `(X, Y)` encodes a family of pairwise disjoint nonempty intervals. -/
def IsIntervalFamily (X Y : Set ℕ) : Prop :=
  (∀ x ∈ X, ∃ y : ℕ, MatchInterval X Y x y) ∧
  (∀ y ∈ Y, ∃ x : ℕ, MatchInterval X Y x y)

/-- Infiniteness of `X ⊆ ℕ` expressed in first-order order logic. -/
def IsUnboundedSet (X : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ x ∈ X, n < x

/-- `(XW, YW)` and `(XV, YV)` represent strictly alternating infinite families
`W₀ < V₀ < W₁ < V₁ < ⋯` with `Wᵢ` from `(X, Y)` and `Vᵢ ⊆ A`. -/
def ValidRound2 (X Y A XW YW XV YV : Set ℕ) : Prop :=
  IsIntervalFamily XW YW ∧ IsUnboundedSet XW ∧
  IsIntervalFamily XV YV ∧ IsUnboundedSet XV ∧
  (∀ x y : ℕ, MatchInterval XW YW x y → MatchInterval X Y x y) ∧
  (∀ x y : ℕ, MatchInterval XV YV x y → ∀ p : ℕ, x ≤ p → p ≤ y → p ∈ A) ∧
  (∀ x' ∈ XV, ∃ x ∈ XW, x < x') ∧
  (∀ x y : ℕ, MatchInterval XW YW x y →
    ∃ x' y' : ℕ, MatchInterval XV YV x' y' ∧ y < x' ∧ ∀ z ∈ XW, x < z → y' < z) ∧
  (∀ x' y' : ℕ, MatchInterval XV YV x' y' →
    ∃ x y : ℕ, MatchInterval XW YW x y ∧ y' < x ∧ ∀ z ∈ XV, x' < z → y < z)

/-- A family `C : α → Set ℕ` partitions `ℕ`. -/
def IsPartition {α : Type} (C : α → Set ℕ) : Prop :=
  ∀ p : ℕ, (∃ a : α, p ∈ C a) ∧ ∀ a b : α, p ∈ C a → p ∈ C b → a = b

/-- Set of positions lying in a `W`-interval whose left endpoint is selected in `S`. -/
def InSelectedW (XW YW S : Set ℕ) : Set ℕ :=
  {p : ℕ | ∃ x ∈ S, ∃ y : ℕ, MatchInterval XW YW x y ∧ x ≤ p ∧ p ≤ y}

/-- Set of positions lying in the `V`-interval immediately following a selected `W`-interval. -/
def InSelectedV (XW YW XV YV S : Set ℕ) : Set ℕ :=
  {p : ℕ | ∃ x ∈ S, ∃ y : ℕ, MatchInterval XW YW x y ∧
    ∃ x' y' : ℕ, MatchInterval XV YV x' y' ∧ y < x' ∧
      (∀ z ∈ XW, x < z → y' < z) ∧ x' ≤ p ∧ p ≤ y'}

/-- Masking an `α`-partition `C` onto `P : Set ℕ`, filling outside `P` with neutral letter `e`. -/
def IsMaskedBy {α : Type} (e : α) (C M : α → Set ℕ) (P : Set ℕ) : Prop :=
  ∀ p : ℕ, (∀ a : α, a ≠ e → (p ∈ M a ↔ p ∈ P ∧ p ∈ C a)) ∧
    (p ∈ M e ↔ (p ∈ P ∧ p ∈ C e) ∨ p ∉ P)

/-- An `α`-partition `M` represents an `ω`-word belonging to `L`. -/
def PartitionInLang {α : Type} (L : ωLanguage α) (M : α → Set ℕ) : Prop :=
  ∃ w : ωSequence α, (∀ (i : ℕ) (a : α), i ∈ M a ↔ w i = a) ∧ w ∈ L

/-- Semantic predicate directly mirrored by `congruenceGameFormula`. -/
def CongGameSem {α : Type} (L : ωLanguage α) (e : α) (A : Set ℕ) : Prop :=
  ∀ X Y : Set ℕ, IsIntervalFamily X Y → IsUnboundedSet X →
    ∃ XW YW XV YV : Set ℕ, ValidRound2 X Y A XW YW XV YV ∧
      ∀ CW : α → Set ℕ, IsPartition CW →
        ∃ CV : α → Set ℕ, IsPartition CV ∧
          ∀ S : Set ℕ, S ⊆ XW → IsUnboundedSet S →
            ∀ MW MV : α → Set ℕ,
              IsMaskedBy e CW MW (InSelectedW XW YW S) →
              IsMaskedBy e CV MV (InSelectedV XW YW XV YV S) →
              (PartitionInLang L MW ↔ PartitionInLang L MV)

private theorem matchInterval_unique_right {X Y : Set ℕ} {x y₁ y₂ : ℕ}
    (h₁ : MatchInterval X Y x y₁) (h₂ : MatchInterval X Y x y₂) : y₁ = y₂ := by
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hlt
  · exact False.elim (h₂.2.2.2.2 y₁ h₁.2.2.1 hlt h₁.2.1)
  · rfl
  · exact False.elim (h₁.2.2.2.2 y₂ h₂.2.2.1 hlt h₂.2.1)

private theorem matchInterval_lt_of_lo_lt {X Y : Set ℕ} {x₁ y₁ x₂ y₂ : ℕ}
    (h₁ : MatchInterval X Y x₁ y₁) (h₂ : MatchInterval X Y x₂ y₂) (hlt : x₁ < x₂) :
    y₁ < x₂ := by
  by_contra hge
  push Not at hge
  exact h₁.2.2.2.1 x₂ hlt hge h₂.1

private theorem isUnboundedSet_iff_infinite (X : Set ℕ) :
    IsUnboundedSet X ↔ X.Infinite := by
  constructor
  · intro h
    exact Set.infinite_of_forall_exists_gt h
  · intro h n
    exact h.exists_gt n

private theorem intervals_of_validRound2 {X Y A XW YW XV YV : Set ℕ}
    (h : ValidRound2 X Y A XW YW XV YV) :
    ∃ W V : ℕ → Interval,
      (∀ i, MatchInterval XW YW (W i).lo (W i).hi ∧
        MatchInterval XV YV (V i).lo (V i).hi ∧
        (W i).lt (V i) ∧ (V i).lt (W (i + 1)) ∧
        ∀ p ∈ (V i).toSet, p ∈ A) ∧
      (∀ x ∈ XW, ∃ i, (W i).lo = x) ∧
      (∀ x' ∈ XV, ∃ i, (V i).lo = x') := by
  classical
  obtain ⟨hFW, hUW, hFV, hUV, _, hVA, hfirst, hWV, hVW⟩ := h
  have hXW_inf : XW.Infinite := (isUnboundedSet_iff_infinite XW).1 hUW
  have hXV_inf : XV.Infinite := (isUnboundedSet_iff_infinite XV).1 hUV
  let xW : ℕ → ℕ := Nat.nth (· ∈ XW)
  let xV : ℕ → ℕ := Nat.nth (· ∈ XV)
  have hxW_mono : StrictMono xW := Nat.nth_strictMono hXW_inf
  have hxV_mono : StrictMono xV := Nat.nth_strictMono hXV_inf
  have hxW_mem : ∀ i, xW i ∈ XW := fun i ↦ Nat.nth_mem_of_infinite hXW_inf i
  have hxV_mem : ∀ i, xV i ∈ XV := fun i ↦ Nat.nth_mem_of_infinite hXV_inf i
  choose yW hyW using fun i ↦ hFW.1 (xW i) (hxW_mem i)
  choose yV hyV using fun i ↦ hFV.1 (xV i) (hxV_mem i)
  let W : ℕ → Interval := fun i ↦ ⟨xW i, yW i, (hyW i).2.2.1⟩
  let V : ℕ → Interval := fun i ↦ ⟨xV i, yV i, (hyV i).2.2.1⟩
  -- Prove by induction on `i` that `yW i < xV i` and `yV i < xW (i + 1)`.
  have halt : ∀ i, yW i < xV i ∧ yV i < xW (i + 1) := by
    intro i
    induction i with
    | zero =>
      -- `xW 0 < xV 0` because `hfirst` says every element of `XV` exceeds some element of `XW`.
      obtain ⟨x0, hx0, hx0_lt⟩ := hfirst (xV 0) (hxV_mem 0)
      have hxW0_le : xW 0 ≤ x0 := by
        have hcount : Nat.nth (· ∈ XW) 0 ≤ x0 := by
          have hx0_idx := Nat.nth_count hx0
          rw [← hx0_idx]
          exact hxW_mono.monotone (Nat.zero_le _)
        exact hcount
      obtain ⟨x', y', hxy', hyW0_lt, hnoW⟩ := hWV (xW 0) (yW 0) (hyW 0)
      have hxV0_le : xV 0 ≤ x' := by
        rw [← Nat.nth_count hxy'.1]
        exact hxV_mono.monotone (Nat.zero_le _)
      have hyW0_lt_xV0 : yW 0 < xV 0 := by
        by_contra hge
        push Not at hge
        -- Since `xW 0 < xV 0 ≤ yW 0`, consider `hVW` on `[xV 0, yV 0]` or check `xV 0 < x'`.
        have hxV0_lt_x' : xV 0 < x' := by omega
        have hyV0_lt_x' : yV 0 < x' := matchInterval_lt_of_lo_lt (hyV 0) hxy' hxV0_lt_x'
        obtain ⟨x1, y1, hxy1, hyV0_lt_x1, hnoV⟩ := hVW (xV 0) (yV 0) (hyV 0)
        have hxW0_lt_x1 : xW 0 < x1 := by have := (hyV 0).2.2.1; omega
        have hy'_lt_x1 : y' < x1 := hnoW x1 hxy1.1 hxW0_lt_x1
        have hx'_lt_y1 : x' ≤ y1 := by have := hxy'.2.2.1; have := hxy1.2.2.1; omega
        exact not_lt_of_ge hx'_lt_y1 (hnoV x' hxy'.1 hxV0_lt_x')
      have hxV0_eq : xV 0 = x' := by
        by_contra hne
        have hxV0_lt_x' : xV 0 < x' := lt_of_le_of_ne hxV0_le hne
        obtain ⟨x1, y1, hxy1, hyV0_lt_x1, hnoV⟩ := hVW (xV 0) (yV 0) (hyV 0)
        have hxW0_lt_x1 : xW 0 < x1 := by
          have := (hyW 0).2.2.1; have := (hyV 0).2.2.1; omega
        have hy'_lt_x1 : y' < x1 := hnoW x1 hxy1.1 hxW0_lt_x1
        have hx'_le_y1 : x' ≤ y1 := by have := hxy'.2.2.1; have := hxy1.2.2.1; omega
        exact not_lt_of_ge hx'_le_y1 (hnoV x' hxy'.1 hxV0_lt_x')
      have hyV0_eq : yV 0 = y' := matchInterval_unique_right (hyV 0) (hxV0_eq ▸ hxy')
      refine ⟨hyW0_lt_xV0, ?_⟩
      rw [hyV0_eq]
      exact hnoW (xW 1) (hxW_mem 1) (hxW_mono (Nat.zero_lt_one))
    | succ k ih =>
      have hyVk_lt : yV k < xW (k + 1) := ih.2
      obtain ⟨x', y', hxy', hyWk1_lt, hnoW⟩ := hWV (xW (k + 1)) (yW (k + 1)) (hyW (k + 1))
      -- `xV (k + 1) ≤ x'` because `xV k < xW (k + 1) ≤ yW (k + 1) < x'`.
      have hxVk_lt_x' : xV k < x' := by
        have := (hyV k).2.2.1; have := (hyW (k + 1)).2.2.1; omega
      have hxVk1_le_x' : xV (k + 1) ≤ x' := by
        have hc : Nat.count (· ∈ XV) x' > k := by
          have h1 : xV k < xV (Nat.count (· ∈ XV) x') := by
            dsimp only [xV]; rwa [Nat.nth_count hxy'.1]
          by_contra hle; push Not at hle
          exact not_lt_of_ge (hxV_mono.monotone hle) h1
        dsimp only [xV]
        rw [← Nat.nth_count hxy'.1]
        exact hxV_mono.monotone hc
      have hyWk1_lt_xVk1 : yW (k + 1) < xV (k + 1) := by
        obtain ⟨x1, y1, hxy1, hyVk_lt_x1, hnoV⟩ := hVW (xV k) (yV k) (hyV k)
        have hxWk_lt_x1 : xW k < x1 := by
          have := (hyW k).2.2.1; have := (hyV k).2.2.1; omega
        have hxWk1_le_x1 : xW (k + 1) ≤ x1 := by
          have hc : k < Nat.count (· ∈ XW) x1 := by
            have h1 : xW k < xW (Nat.count (· ∈ XW) x1) := by
              dsimp only [xW]; rwa [Nat.nth_count hxy1.1]
            by_contra hle; push Not at hle
            exact not_lt_of_ge (hxW_mono.monotone hle) h1
          dsimp only [xW]
          rw [← Nat.nth_count hxy1.1]
          exact hxW_mono.monotone hc
        have hx1_eq : x1 = xW (k + 1) := by
          by_contra hne
          have hlt : xW (k + 1) < x1 := lt_of_le_of_ne hxWk1_le_x1 (Ne.symm hne)
          have hyWk1_lt_x1 : yW (k + 1) < x1 := matchInterval_lt_of_lo_lt (hyW (k + 1)) hxy1 hlt
          have hx'_lt_y1 : x' ≤ y1 := by
            have hy'_lt_x1 : y' < x1 := hnoW x1 hxy1.1 hlt
            have := hxy'.2.2.1; have := hxy1.2.2.1; omega
          exact not_lt_of_ge hx'_lt_y1 (hnoV x' hxy'.1 hxVk_lt_x')
        have hy1_eq : y1 = yW (k + 1) := matchInterval_unique_right hxy1 (hx1_eq ▸ hyW (k + 1))
        rw [← hy1_eq]
        exact hnoV (xV (k + 1)) (hxV_mem (k + 1)) (hxV_mono (Nat.lt_succ_self k))
      have hxVk1_eq : xV (k + 1) = x' := by
        by_contra hne
        have hlt : xV (k + 1) < x' := lt_of_le_of_ne hxVk1_le_x' hne
        obtain ⟨x2, y2, hxy2, hyVk1_lt_x2, hnoV⟩ := hVW (xV (k + 1)) (yV (k + 1)) (hyV (k + 1))
        have hxWk1_lt_x2 : xW (k + 1) < x2 := by
          have := (hyW (k + 1)).2.2.1; have := (hyV (k + 1)).2.2.1; omega
        have hy'_lt_x2 : y' < x2 := hnoW x2 hxy2.1 hxWk1_lt_x2
        have hx'_le_y2 : x' ≤ y2 := by have := hxy'.2.2.1; have := hxy2.2.2.1; omega
        exact not_lt_of_ge hx'_le_y2 (hnoV x' hxy'.1 hlt)
      have hyVk1_eq : yV (k + 1) = y' := matchInterval_unique_right (hyV (k + 1)) (hxVk1_eq ▸ hxy')
      refine ⟨hyWk1_lt_xVk1, ?_⟩
      rw [hyVk1_eq]
      exact hnoW (xW (k + 2)) (hxW_mem (k + 2)) (hxW_mono (Nat.lt_succ_self (k + 1)))
  refine ⟨W, V, fun i ↦ ⟨hyW i, hyV i, (halt i).1, (halt i).2,
    fun p hp ↦ hVA _ _ (hyV i) p hp.1 hp.2⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨Nat.count (· ∈ XW) x, Nat.nth_count hx⟩
  · intro x' hx'
    exact ⟨Nat.count (· ∈ XV) x', Nat.nth_count hx'⟩

private theorem word_of_isPartition {α : Type} {C : α → Set ℕ} (hC : IsPartition C) :
    ∃ w : ωSequence α, ∀ (i : ℕ) (a : α), i ∈ C a ↔ w i = a := by
  choose w hw using fun i ↦ (hC i).1
  refine ⟨ωSequence.mk w, fun i a ↦ ⟨fun ha ↦ (hC i).2 (w i) a (hw i) ha, ?_⟩⟩
  rintro rfl
  exact hw i

private theorem masked_word_concatSeq {α : Type} {e : α} {I : ℕ → Interval}
    (hI : ∀ k, (I k).lt (I (k + 1))) (w : ωSequence α)
    (hmask : ∀ p : ℕ, (∀ k, p ∉ (I k).toSet) → w p = e) :
    let seg : ℕ → List α := fun k ↦ w.extract (I k).lo ((I k).hi + 1)
    let gap : ℕ → ℕ := fun k ↦ (I (k + 1)).lo - ((I k).hi + 1)
    concatSeq (prependWord (List.replicate (I 0).lo e)
      (fun k ↦ seg k ++ List.replicate (gap k) e)) =
      .inf w := by
  intro seg gap
  let s := prependWord (List.replicate (I 0).lo e) (fun k ↦ seg k ++ List.replicate (gap k) e)
  have hI_mono : StrictMono (fun k ↦ (I k).lo) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      have h1 : (I k).hi < (I (k + 1)).lo := hI k
      have h2 := (I k).le
      omega
  have hseg_ne (k : ℕ) : seg k ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [seg, ωSequence.extract_eq_drop_take, ωSequence.length_take, List.length_nil] at hlen
    have := (I k).le
    omega
  have hinf_s : HasInfNonempty s := by
    rw [hasInfNonempty_iff_frequently, Filter.frequently_atTop]
    intro N
    refine ⟨N + 1, by omega, ?_⟩
    simp only [s, prependWord_succ]
    exact List.append_ne_nil_of_left_ne_nil (hseg_ne N) _
  have hpref : ∀ k : ℕ, prefixConcat s (k + 1) = w.take (I k).lo := by
    intro k
    induction k with
    | zero =>
      rw [prefixConcat_succ, prefixConcat_zero, List.nil_append]
      simp only [s, prependWord_zero]
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.getElem_replicate]
        have htake : (w.take (I 0).lo)[i]'hi₂ = w i := by simp
        rw [htake]
        symm
        apply hmask i
        intro m hm
        have hle : (I 0).lo ≤ (I m).lo := hI_mono.monotone (Nat.zero_le m)
        have hi' : i < (I 0).lo := by simpa using hi₁
        have hlo : (I m).lo ≤ i := hm.1
        omega
    | succ k ih =>
      rw [prefixConcat_succ, ih]
      simp only [s, prependWord_succ]
      apply List.ext_getElem
      · simp only [List.length_append, List.length_replicate, ωSequence.length_take, seg,
          ωSequence.extract_eq_drop_take, gap]
        have hle := (I k).le
        have hlt : (I k).hi < (I (k + 1)).lo := hI k
        omega
      · intro i hi₁ hi₂
        have hi_lt : i < (I (k + 1)).lo := by simpa using hi₂
        have htake_rhs : (w.take (I (k + 1)).lo)[i]'hi₂ = w i := by simp
        rw [htake_rhs]
        have hlen_take : (w.take (I k).lo).length = (I k).lo := ωSequence.length_take _ _
        have hlen_seg : (seg k).length = (I k).hi + 1 - (I k).lo := by
          simp [seg, ωSequence.extract_eq_drop_take]
        by_cases h1 : i < (I k).lo
        · rw [List.getElem_append_left (by rw [hlen_take]; exact h1)]
          simp
        · push Not at h1
          rw [List.getElem_append_right (by rw [hlen_take]; exact h1)]
          by_cases h2 : i ≤ (I k).hi
          · have hsub : i - (I k).lo < (seg k).length := by rw [hlen_seg]; omega
            simp only [hlen_take, List.getElem_append_left hsub]
            simp only [seg, ωSequence.extract_eq_drop_take]
            simp [Nat.add_sub_of_le h1]
          · push Not at h2
            have hge : (seg k).length ≤ i - (I k).lo := by rw [hlen_seg]; omega
            simp only [hlen_take, List.getElem_append_right hge, List.getElem_replicate]
            symm
            apply hmask i
            intro m hm
            rcases lt_or_ge m (k + 1) with hltm | hgem
            · have hmle : m ≤ k := Nat.lt_succ_iff.1 hltm
              have hhi : (I m).hi ≤ (I k).hi := by
                rcases eq_or_lt_of_le hmle with rfl | hmk
                · exact le_rfl
                · have h1' : (I m).hi < (I k).lo := by
                    have hstep := hI m
                    unfold Interval.lt at hstep
                    have hle' : (I (m + 1)).lo ≤ (I k).lo := hI_mono.monotone hmk
                    omega
                  have := (I k).le; omega
              have hi_le : i ≤ (I m).hi := hm.2
              omega
            · have hlo : (I (k + 1)).lo ≤ (I m).lo := hI_mono.monotone hgem
              have hi_ge : (I m).lo ≤ i := hm.1
              omega
  rw [concatSeq_eq_inf_iff]
  refine ⟨hinf_s, fun N i hi ↦ ?_⟩
  have hle : N ≤ N + 1 := Nat.le_succ N
  have h1 := getElem_prefixConcat_of_le s hle hi
  have hi' : i < (prefixConcat s (N + 1)).length :=
    lt_of_lt_of_le hi (length_prefixConcat_mono s hle)
  have hi_w : i < (w.take (I N).lo).length := by rwa [← hpref N]
  have hget : (prefixConcat s (N + 1))[i]'hi' = (w.take (I N).lo)[i]'hi_w := by
    congr 1; exact hpref N
  change w i = (prefixConcat s N)[i]'hi
  rw [← h1, hget]
  simp

private theorem isMaskedBy_unique_word {α : Type} (e : α) {C M : α → Set ℕ} {P : Set ℕ}
    {wC : ωSequence α} (hC : ∀ i a, i ∈ C a ↔ wC i = a) (hM : IsMaskedBy e C M P) :
    let wM : ωSequence α := ωSequence.mk fun i ↦ @ite _ (i ∈ P) (Classical.propDecidable _) (wC i) e
    ∀ i a, i ∈ M a ↔ wM i = a := by
  classical
  intro wM i a
  by_cases hae : a = e
  · subst hae
    rw [(hM i).2, hC i a]
    change (i ∈ P ∧ wC i = a ∨ i ∉ P) ↔ @ite _ (i ∈ P) (Classical.propDecidable _) (wC i) a = a
    by_cases hP : i ∈ P <;> simp [hP]
  · rw [(hM i).1 a hae, hC i a]
    change (i ∈ P ∧ wC i = a) ↔ @ite _ (i ∈ P) (Classical.propDecidable _) (wC i) e = a
    by_cases hP : i ∈ P
    · simp [hP]
    · simp [hP, Ne.symm hae]

private theorem partitionInLang_of_isMaskedBy {α : Type} {L : ωLanguage α} (e : α)
    {C M : α → Set ℕ} {P : Set ℕ} {wC : ωSequence α}
    (hC : ∀ i a, i ∈ C a ↔ wC i = a) (hM : IsMaskedBy e C M P) :
    PartitionInLang L M ↔
      (ωSequence.mk fun i ↦ @ite _ (i ∈ P) (Classical.propDecidable _) (wC i) e) ∈ L := by
  classical
  let wM : ωSequence α := ωSequence.mk fun i ↦ @ite _ (i ∈ P) (Classical.propDecidable _) (wC i) e
  have hM_word : ∀ i a, i ∈ M a ↔ wM i = a := isMaskedBy_unique_word e hC hM
  constructor
  · rintro ⟨w', hw', hw'L⟩
    have heq : w' = wM := by
      ext i
      exact (hM_word i (w' i)).1 ((hw' i (w' i)).2 rfl) |>.symm
    convert hw'L using 1
    exact heq.symm
  · intro hwML
    exact ⟨wM, hM_word, hwML⟩

private theorem congGameSem_of_mem_langU {α : Type} {L : ωLanguage α} {e : α}
    (he : HasNeutralLetter L e) {u : ωSequence Bool} (hu : u ∈ langU) :
    CongGameSem L e {i : ℕ | u i = true} := by
  classical
  intro X Y hFXY hUX
  have hX_inf : X.Infinite := (isUnboundedSet_iff_infinite X).1 hUX
  -- Extract the intervals of `(X, Y)`.
  have hU : ∀ M N : ℕ, ∃ l ≥ M, ∀ j < N, u (l + j) = true := (mem_langU_iff_forall_ge).1 hu
  have hnextX : ∀ N : ℕ, ∃ x ∈ X, N < x := hUX
  let mkV (W : Interval) : Interval :=
    let l := Classical.choose (hU (W.hi + 1) W.len)
    ⟨l, l + W.len - 1, by have := W.len_pos; omega⟩
  have hmkV_lt (W : Interval) : W.lt (mkV W) := by
    have hspec := Classical.choose_spec (hU (W.hi + 1) W.len)
    unfold Interval.lt
    change W.hi < Classical.choose (hU (W.hi + 1) W.len)
    omega
  have hmkV_len (W : Interval) : (mkV W).len = W.len := by
    have hpos := W.len_pos; have hle := W.le; dsimp only [mkV, Interval.len]; omega
  have hmkV_true (W : Interval) : ∀ p ∈ (mkV W).toSet, u p = true := by
    intro p hp
    have hspec := Classical.choose_spec (hU (W.hi + 1) W.len)
    set l := Classical.choose (hU (W.hi + 1) W.len)
    have hp1 : l ≤ p := hp.1
    have hp2 : p ≤ l + W.len - 1 := hp.2
    have h1 := hspec.2 (p - l) (by have := W.len_pos; omega)
    rwa [Nat.add_sub_of_le hp1] at h1
  let mkWOfX (x : ℕ) (hx : x ∈ X) : Interval :=
    let y := Classical.choose (hFXY.1 x hx)
    ⟨x, y, (Classical.choose_spec (hFXY.1 x hx)).2.2.1⟩
  let x0 := Classical.choose hX_inf.nonempty
  have hx0 : x0 ∈ X := Classical.choose_spec hX_inf.nonempty
  let W0 : Interval := mkWOfX x0 hx0
  have hW0_m : MatchInterval X Y W0.lo W0.hi := Classical.choose_spec (hFXY.1 x0 hx0)
  -- Build `W : ℕ → Interval` with `MatchInterval X Y (W i).lo (W i).hi` and `(mkV (W i)).lt (W
  -- (i+1))`.
  let Wpair : ℕ → {I : Interval // MatchInterval X Y I.lo I.hi} :=
    Nat.rec ⟨W0, hW0_m⟩ fun _ prev ↦
      let hx := hnextX (mkV prev.1).hi
      let x := Classical.choose hx
      have hxX : x ∈ X := (Classical.choose_spec hx).1
      ⟨mkWOfX x hxX, Classical.choose_spec (hFXY.1 x hxX)⟩
  let W : ℕ → Interval := fun i ↦ (Wpair i).1
  let V : ℕ → Interval := fun i ↦ mkV (W i)
  have hWm : ∀ i, MatchInterval X Y (W i).lo (W i).hi := fun i ↦ (Wpair i).2
  have hWV_lt : ∀ i, (W i).lt (V i) := fun i ↦ hmkV_lt (W i)
  have hVW_lt : ∀ i, (V i).lt (W (i + 1)) := fun i ↦
    (Classical.choose_spec (hnextX (mkV (W i)).hi)).2
  have hW_lt : ∀ i, (W i).lt (W (i + 1)) := fun i ↦ Interval.lt_trans (hWV_lt i) (hVW_lt i)
  have hV_lt : ∀ i, (V i).lt (V (i + 1)) := fun i ↦ Interval.lt_trans (hVW_lt i) (hWV_lt (i + 1))
  have hW_lo_mono : StrictMono (fun i ↦ (W i).lo) :=
    strictMono_nat_of_lt_succ fun i ↦ by
      have := hW_lt i; unfold Interval.lt at this; have := (W i).le; omega
  have hV_lo_mono : StrictMono (fun i ↦ (V i).lo) :=
    strictMono_nat_of_lt_succ fun i ↦ by
      have := hV_lt i; unfold Interval.lt at this; have := (V i).le; omega
  let XW : Set ℕ := Set.range fun i ↦ (W i).lo
  let YW : Set ℕ := Set.range fun i ↦ (W i).hi
  let XV : Set ℕ := Set.range fun i ↦ (V i).lo
  let YV : Set ℕ := Set.range fun i ↦ (V i).hi
  -- Matching characterization for any strictly increasing sequence of intervals.
  have hmatch_seq : ∀ (I : ℕ → Interval), (∀ i, (I i).lt (I (i + 1))) →
      ∀ i, MatchInterval (Set.range fun j ↦ (I j).lo) (Set.range fun j ↦ (I j).hi)
        (I i).lo (I i).hi := by
    intro I hI i
    have hlo_m : StrictMono (fun j ↦ (I j).lo) :=
      strictMono_nat_of_lt_succ fun j ↦ by
        have := hI j; unfold Interval.lt at this; have := (I j).le; omega
    have hhi_m : StrictMono (fun j ↦ (I j).hi) :=
      strictMono_nat_of_lt_succ fun j ↦ by
        have := hI j; unfold Interval.lt at this; have := (I (j + 1)).le; omega
    refine ⟨⟨i, rfl⟩, ⟨i, rfl⟩, (I i).le, ?_, ?_⟩
    · rintro z hlo hhi ⟨j, rfl⟩
      dsimp only at hlo hhi
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · exact not_lt_of_ge (le_of_lt (hlo_m hlt)) hlo
      · omega
      · have hstep : (I i).hi < (I (i + 1)).lo := hI i
        have hge : (I (i + 1)).lo ≤ (I j).lo := hlo_m.monotone hgt
        omega
    · rintro z hlo hhi ⟨j, rfl⟩
      dsimp only at hlo hhi
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have hstep : (I j).hi < (I (j + 1)).lo := hI j
        have hle : (I (j + 1)).lo ≤ (I i).lo := hlo_m.monotone hlt
        omega
      · omega
      · exact not_lt_of_ge (le_of_lt (hhi_m hgt)) hhi
  have hmatchW : ∀ i, MatchInterval XW YW (W i).lo (W i).hi := hmatch_seq W hW_lt
  have hmatchV : ∀ i, MatchInterval XV YV (V i).lo (V i).hi := hmatch_seq V hV_lt
  have hmatchW_iff : ∀ x y, MatchInterval XW YW x y ↔ ∃ i, x = (W i).lo ∧ y = (W i).hi := by
    intro x y
    constructor
    · intro hm
      obtain ⟨i, rfl⟩ := hm.1
      exact ⟨i, rfl, matchInterval_unique_right hm (hmatchW i)⟩
    · rintro ⟨i, rfl, rfl⟩
      exact hmatchW i
  have hmatchV_iff : ∀ x y, MatchInterval XV YV x y ↔ ∃ i, x = (V i).lo ∧ y = (V i).hi := by
    intro x y
    constructor
    · intro hm
      obtain ⟨i, rfl⟩ := hm.1
      exact ⟨i, rfl, matchInterval_unique_right hm (hmatchV i)⟩
    · rintro ⟨i, rfl, rfl⟩
      exact hmatchV i
  refine ⟨XW, YW, XV, YV, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨(W i).hi, hmatchW i⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨(W i).lo, hmatchW i⟩
    · intro n; exact ⟨(W (n + 1)).lo, ⟨n + 1, rfl⟩, lt_of_lt_of_le (Nat.lt_succ_self n)
        (hW_lo_mono.id_le (n + 1))⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨(V i).hi, hmatchV i⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨(V i).lo, hmatchV i⟩
    · intro n; exact ⟨(V (n + 1)).lo, ⟨n + 1, rfl⟩, lt_of_lt_of_le (Nat.lt_succ_self n)
        (hV_lo_mono.id_le (n + 1))⟩
    · intro x y hm
      obtain ⟨i, rfl, rfl⟩ := (hmatchW_iff x y).1 hm
      exact hWm i
    · intro x y hm p hp1 hp2
      obtain ⟨i, rfl, rfl⟩ := (hmatchV_iff x y).1 hm
      exact hmkV_true (W i) p ⟨hp1, hp2⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨(W i).lo, ⟨i, rfl⟩, ?_⟩
      dsimp only
      have := hWV_lt i; unfold Interval.lt at this; have := (W i).le; omega
    · intro x y hm
      obtain ⟨i, rfl, rfl⟩ := (hmatchW_iff x y).1 hm
      refine ⟨(V i).lo, (V i).hi, hmatchV i, hWV_lt i, ?_⟩
      rintro _ ⟨j, rfl⟩ hlt
      dsimp only at hlt ⊢
      have hij : i < j := hW_lo_mono.lt_iff_lt.1 hlt
      have h1 : (V i).hi < (W (i + 1)).lo := hVW_lt i
      have h2 : (W (i + 1)).lo ≤ (W j).lo := hW_lo_mono.monotone hij
      omega
    · intro x' y' hm
      obtain ⟨i, rfl, rfl⟩ := (hmatchV_iff x' y').1 hm
      refine ⟨(W (i + 1)).lo, (W (i + 1)).hi, hmatchW (i + 1), hVW_lt i, ?_⟩
      rintro _ ⟨j, rfl⟩ hlt
      dsimp only at hlt ⊢
      have hij : i < j := hV_lo_mono.lt_iff_lt.1 hlt
      have h1 : (W (i + 1)).hi < (V (i + 1)).lo := hWV_lt (i + 1)
      have h2 : (V (i + 1)).lo ≤ (V j).lo := hV_lo_mono.monotone hij
      omega
  · -- Round 3 -> Round 4: Copy each `CW|_{W i}` into `V i`, fill elsewhere with `e`.
    intro CW hCW
    obtain ⟨wCW, hwCW⟩ := word_of_isPartition hCW
    let wCV : ωSequence α := ωSequence.mk fun p ↦
      if h : ∃ i, p ∈ (V i).toSet then
        let i := Classical.choose h
        wCW ((W i).lo + (p - (V i).lo))
      else e
    let CV : α → Set ℕ := fun a ↦ {p : ℕ | wCV p = a}
    have hCV_word : ∀ i a, i ∈ CV a ↔ wCV i = a := fun _ _ ↦ Iff.rfl
    have hCV_part : IsPartition CV := fun p ↦
      ⟨⟨wCV p, rfl⟩, fun a b ha hb ↦ ha.symm.trans hb⟩
    refine ⟨CV, hCV_part, fun S hS_sub hS_unb MW MV hMW hMV ↦ ?_⟩
    -- Note: `V i` intervals are pairwise disjoint, so `wCV ((V i).lo + j) = wCW ((W i).lo + j)`.
    have hCV_copy : ∀ i j, j < (W i).len → wCV ((V i).lo + j) = wCW ((W i).lo + j) := by
      intro i j hj
      have hjV : j < (V i).len := by rwa [hmkV_len (W i)]
      have hmem : (V i).lo + j ∈ (V i).toSet := by
        refine ⟨by omega, ?_⟩
        unfold Interval.len at hjV; have := (V i).le; omega
      have hex : ∃ k, (V i).lo + j ∈ (V k).toSet := ⟨i, hmem⟩
      change (if h : ∃ k, (V i).lo + j ∈ (V k).toSet then
        wCW ((W (Classical.choose h)).lo + ((V i).lo + j - (V (Classical.choose h)).lo)) else e) =
        wCW ((W i).lo + j)
      simp only [hex, ↓reduceDIte]
      have hki : Classical.choose hex = i := by
        have hk : (V i).lo + j ∈ (V (Classical.choose hex)).toSet := Classical.choose_spec hex
        rcases lt_trichotomy (Classical.choose hex) i with hlt | heq | hgt
        · have h1 : (V (Classical.choose hex)).hi < (V (Classical.choose hex + 1)).lo :=
            hV_lt (Classical.choose hex)
          have h2 : (V (Classical.choose hex + 1)).lo ≤ (V i).lo := hV_lo_mono.monotone hlt
          have := hk.2; omega
        · exact heq
        · have h1 : (V i).hi < (V (i + 1)).lo := hV_lt i
          have h2 : (V (i + 1)).lo ≤ (V (Classical.choose hex)).lo := hV_lo_mono.monotone hgt
          have := hmem.2; have := hk.1; omega
      rw [hki, Nat.add_sub_cancel_left]
    -- Enumerate indices `{i | (W i).lo ∈ S}` by `idx : ℕ → ℕ`.
    let Iset : Set ℕ := {i : ℕ | (W i).lo ∈ S}
    have hIset_inf : Iset.Infinite := by
      have himg : (fun i ↦ (W i).lo) '' Iset = S := by
        ext x
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          obtain ⟨i, rfl⟩ := hS_sub hx
          exact ⟨i, hx, rfl⟩
      have hS_inf : S.Infinite := (isUnboundedSet_iff_infinite S).1 hS_unb
      intro hfin
      exact hS_inf (himg ▸ hfin.image _)
    let idx : ℕ → ℕ := Nat.nth (· ∈ Iset)
    have hidx_mono : StrictMono idx := Nat.nth_strictMono hIset_inf
    have hidx_mem : ∀ k, (W (idx k)).lo ∈ S := fun k ↦ Nat.nth_mem_of_infinite hIset_inf k
    have hselW_iff : ∀ p, p ∈ InSelectedW XW YW S ↔ ∃ k, p ∈ (W (idx k)).toSet := by
      intro p
      constructor
      · rintro ⟨x, hxS, y, hm, hxp, hpy⟩
        obtain ⟨i, rfl, rfl⟩ := (hmatchW_iff x y).1 hm
        refine ⟨Nat.count (· ∈ Iset) i, ?_⟩
        rw [show idx (Nat.count (· ∈ Iset) i) = i from Nat.nth_count hxS]
        exact ⟨hxp, hpy⟩
      · rintro ⟨k, hp1, hp2⟩
        exact ⟨(W (idx k)).lo, hidx_mem k, (W (idx k)).hi, hmatchW (idx k), hp1, hp2⟩
    have hselV_iff : ∀ p, p ∈ InSelectedV XW YW XV YV S ↔ ∃ k, p ∈ (V (idx k)).toSet := by
      intro p
      constructor
      · rintro ⟨x, hxS, y, hmW, x', y', hmV, hyx', hnoW, hx'p, hpy'⟩
        obtain ⟨i, rfl, rfl⟩ := (hmatchW_iff x y).1 hmW
        obtain ⟨j, rfl, rfl⟩ := (hmatchV_iff x' y').1 hmV
        have hji : j = i := by
          rcases lt_trichotomy j i with hlt | rfl | hgt
          · have h1 : (V j).hi < (W (j + 1)).lo := hVW_lt j
            have h2 : (W (j + 1)).lo ≤ (W i).lo := hW_lo_mono.monotone hlt
            have := (V j).le; have := (W i).le; omega
          · rfl
          · have h1 : (W (i + 1)).lo ≤ (W j).lo := hW_lo_mono.monotone hgt
            have h2 : (W j).lo < (V j).lo := by
              have := hWV_lt j; unfold Interval.lt at this; have := (W j).le; omega
            have h3 : (V j).hi < (W (i + 1)).lo :=
              hnoW (W (i + 1)).lo ⟨i + 1, rfl⟩ (hW_lo_mono (Nat.lt_succ_self i))
            have := (V j).le; omega
        refine ⟨Nat.count (· ∈ Iset) i, ?_⟩
        rw [show idx (Nat.count (· ∈ Iset) i) = i from Nat.nth_count hxS, ← hji]
        exact ⟨hx'p, hpy'⟩
      · rintro ⟨k, hp1, hp2⟩
        refine ⟨(W (idx k)).lo, hidx_mem k, (W (idx k)).hi, hmatchW (idx k),
          (V (idx k)).lo, (V (idx k)).hi, hmatchV (idx k), hWV_lt (idx k), ?_, hp1, hp2⟩
        rintro _ ⟨j, rfl⟩ hlt
        dsimp only at hlt ⊢
        have hij : idx k < j := hW_lo_mono.lt_iff_lt.1 hlt
        have h1 : (V (idx k)).hi < (W (idx k + 1)).lo := hVW_lt (idx k)
        have h2 : (W (idx k + 1)).lo ≤ (W j).lo := hW_lo_mono.monotone hij
        omega
    -- Both `wMW` and `wMV` reduce via `HasNeutralLetter.insert_leading_and_blocks_iff` to the SAME
    -- `seg`!
    rw [partitionInLang_of_isMaskedBy e hwCW hMW, partitionInLang_of_isMaskedBy e hCV_word hMV]
    set wMW : ωSequence α := ωSequence.mk fun p ↦ if p ∈ InSelectedW XW YW S then wCW p else e
    set wMV : ωSequence α := ωSequence.mk fun p ↦ if p ∈ InSelectedV XW YW XV YV S then wCV p else e
    have hWsub_lt : ∀ k, (W (idx k)).lt (W (idx (k + 1))) := by
      intro k
      have h1 : (W (idx k)).hi < (W (idx k + 1)).lo := hW_lt (idx k)
      have h2 : (W (idx k + 1)).lo ≤ (W (idx (k + 1))).lo :=
        hW_lo_mono.monotone (hidx_mono (Nat.lt_succ_self k))
      unfold Interval.lt; omega
    have hVsub_lt : ∀ k, (V (idx k)).lt (V (idx (k + 1))) := by
      intro k
      have h1 : (V (idx k)).hi < (V (idx k + 1)).lo := hV_lt (idx k)
      have h2 : (V (idx k + 1)).lo ≤ (V (idx (k + 1))).lo :=
        hV_lo_mono.monotone (hidx_mono (Nat.lt_succ_self k))
      unfold Interval.lt; omega
    have hMW_mask : ∀ p, (∀ k, p ∉ (W (idx k)).toSet) → wMW p = e := by
      intro p hp
      have hnot : p ∉ InSelectedW XW YW S := by
        rw [hselW_iff]; push Not; exact hp
      simp [wMW, hnot]
    have hMV_mask : ∀ p, (∀ k, p ∉ (V (idx k)).toSet) → wMV p = e := by
      intro p hp
      have hnot : p ∉ InSelectedV XW YW XV YV S := by
        rw [hselV_iff]; push Not; exact hp
      simp [wMV, hnot]
    have hseg_eq : ∀ k,
        wMW.extract (W (idx k)).lo ((W (idx k)).hi + 1) =
        wMV.extract (V (idx k)).lo ((V (idx k)).hi + 1) := by
      intro k
      apply List.ext_getElem
      · simp only [ωSequence.extract_eq_drop_take, ωSequence.length_take]
        have hlen : (V (idx k)).len = (W (idx k)).len := hmkV_len (W (idx k))
        unfold Interval.len at hlen
        have := (W (idx k)).le; have := (V (idx k)).le; omega
      · intro j hj₁ hj₂
        have hjW : j < (W (idx k)).len := by
          simp only [ωSequence.extract_eq_drop_take, ωSequence.length_take] at hj₁
          unfold Interval.len; have := (W (idx k)).le; omega
        have hmemW : (W (idx k)).lo + j ∈ InSelectedW XW YW S := by
          rw [hselW_iff]
          refine ⟨k, by omega, ?_⟩
          unfold Interval.len at hjW; have := (W (idx k)).le; omega
        have hmemV : (V (idx k)).lo + j ∈ InSelectedV XW YW XV YV S := by
          rw [hselV_iff]
          refine ⟨k, by omega, ?_⟩
          have hjV : j < (V (idx k)).len := by rwa [hmkV_len (W (idx k))]
          unfold Interval.len at hjV; have := (V (idx k)).le; omega
        have hlhs : (wMW.extract (W (idx k)).lo ((W (idx k)).hi + 1))[j]'hj₁ =
            wMW ((W (idx k)).lo + j) := by simp [ωSequence.extract_eq_drop_take]
        have hrhs : (wMV.extract (V (idx k)).lo ((V (idx k)).hi + 1))[j]'hj₂ =
            wMV ((V (idx k)).lo + j) := by simp [ωSequence.extract_eq_drop_take]
        rw [hlhs, hrhs]
        change (if (W (idx k)).lo + j ∈ InSelectedW XW YW S then wCW ((W (idx k)).lo + j) else e) =
          (if (V (idx k)).lo + j ∈ InSelectedV XW YW XV YV S then wCV ((V (idx k)).lo + j) else e)
        simp only [hmemW, hmemV, ↓reduceIte]
        exact (hCV_copy (idx k) j hjW).symm
    let seg : ℕ → List α := fun k ↦ wMW.extract (W (idx k)).lo ((W (idx k)).hi + 1)
    have hseg_inf : HasInfNonempty seg := by
      rw [hasInfNonempty_iff_frequently, Filter.frequently_atTop]
      intro N
      refine ⟨N, le_rfl, ?_⟩
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [seg, ωSequence.extract_eq_drop_take, ωSequence.length_take,
        List.length_nil] at hlen
      have := (W (idx N)).le; omega
    have hcW := masked_word_concatSeq hWsub_lt wMW hMW_mask
    have hcV := masked_word_concatSeq hVsub_lt wMV hMV_mask
    have hMW_iff : wMW ∈ L ↔ concatInL L seg := by
      rw [← concatInL_iff_of_eq_inf hcW]
      exact he.insert_leading_and_blocks_iff _ hseg_inf _
    have hMV_iff : wMV ∈ L ↔ concatInL L seg := by
      rw [← concatInL_iff_of_eq_inf hcV]
      have hsegV : (fun k ↦ wMV.extract (V (idx k)).lo ((V (idx k)).hi + 1)) = seg :=
        funext fun k ↦ (hseg_eq k).symm
      rw [hsegV]
      exact he.insert_leading_and_blocks_iff _ hseg_inf _
    exact hMW_iff.trans hMV_iff.symm

private theorem mem_langU_of_congGameSem {α : Type} [Finite α] {L : ωLanguage α} {e : α}
    (hnotreg : ¬ L.IsRegular) (he : HasNeutralLetter L e) {u : ωSequence Bool}
    (hsem : CongGameSem L e {i : ℕ | u i = true}) :
    u ∈ langU := by
  classical
  by_contra hnotU
  have hB : ∃ B : ℕ, ∀ l : ℕ, ∃ j < B, u (l + j) = false := by
    rw [mem_langU_iff_forall_ge] at hnotU
    push Not at hnotU
    obtain ⟨M, N, hMN⟩ := hnotU
    refine ⟨M + N, fun l ↦ ?_⟩
    obtain ⟨j, hjN, hjf⟩ := hMN (l + M) (by omega)
    have hjf' : u (l + (M + j)) = false := by
      cases hval : u (l + M + j)
      · rwa [Nat.add_assoc] at hval
      · exact False.elim (hjf hval)
    exact ⟨M + j, by omega, hjf'⟩
  obtain ⟨B, hB⟩ := hB
  -- Round 1: Disjoint intervals `I k = [k*(k+1), k*(k+1) + k]` of length `k + 1`.
  let mkI (k : ℕ) : Interval := ⟨k * (k + 1), k * (k + 1) + k, by omega⟩
  have hmkI_len (k : ℕ) : (mkI k).len = k + 1 := by simp [Interval.len, mkI]
  have hmkI_lt {a b : ℕ} (hab : a < b) : (mkI a).lt (mkI b) := by
    unfold Interval.lt; dsimp only [mkI]
    have h1 : a + 1 ≤ b := hab
    have h2 : (a + 1) * (a + 1) ≤ b * (b + 1) := by nlinarith
    nlinarith
  let X : Set ℕ := Set.range fun k ↦ (mkI k).lo
  let Y : Set ℕ := Set.range fun k ↦ (mkI k).hi
  have hmatchI : ∀ k, MatchInterval X Y (mkI k).lo (mkI k).hi := by
    intro k
    refine ⟨⟨k, rfl⟩, ⟨k, rfl⟩, (mkI k).le, ?_, ?_⟩
    · rintro z h1 h2 ⟨j, rfl⟩
      dsimp only at h1 h2
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · have := hmkI_lt hlt; unfold Interval.lt at this; have := (mkI j).le; omega
      · omega
      · have := hmkI_lt hgt; unfold Interval.lt at this; omega
    · rintro z h1 h2 ⟨j, rfl⟩
      dsimp only at h1 h2
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · have := hmkI_lt hlt; unfold Interval.lt at this; omega
      · omega
      · have := hmkI_lt hgt; unfold Interval.lt at this; have := (mkI j).le; omega
  have hFXY : IsIntervalFamily X Y :=
    ⟨by rintro _ ⟨k, rfl⟩; exact ⟨(mkI k).hi, hmatchI k⟩,
     by rintro _ ⟨k, rfl⟩; exact ⟨(mkI k).lo, hmatchI k⟩⟩
  have hUX : IsUnboundedSet X := by
    intro n
    refine ⟨(mkI (n + 1)).lo, ⟨n + 1, rfl⟩, ?_⟩
    dsimp only [mkI]; nlinarith
  -- Round 2: Duplicator chooses `(XW, YW, XV, YV)`.
  obtain ⟨XW, YW, XV, YV, hR2, hR3⟩ := hsem X Y hFXY hUX
  obtain ⟨W, V, hWV, hXW_cov, hXV_cov⟩ := intervals_of_validRound2 hR2
  have hW_lt : ∀ i, (W i).lt (W (i + 1)) := fun i ↦ Interval.lt_trans (hWV i).2.2.1 (hWV i).2.2.2.1
  have hV_lt : ∀ i, (V i).lt (V (i + 1)) :=
    fun i ↦ Interval.lt_trans (hWV i).2.2.2.1 (hWV (i + 1)).2.2.1
  have hW_lo_mono : StrictMono (fun i ↦ (W i).lo) :=
    strictMono_nat_of_lt_succ fun i ↦ by
      have := hW_lt i; unfold Interval.lt at this; have := (W i).le; omega
  have hV_lo_mono : StrictMono (fun i ↦ (V i).lo) :=
    strictMono_nat_of_lt_succ fun i ↦ by
      have := hV_lt i; unfold Interval.lt at this; have := (V i).le; omega
  -- Each `W i` matches some `mkI (kIdx i)` with strictly increasing `kIdx`.
  have hW_mkI : ∀ i, ∃ k, W i = mkI k := by
    intro i
    have hmXY : MatchInterval X Y (W i).lo (W i).hi := hR2.2.2.2.2.1 _ _ (hWV i).1
    obtain ⟨k, hk⟩ := hmXY.1
    refine ⟨k, Interval.ext hk.symm ?_⟩
    exact matchInterval_unique_right hmXY (hk ▸ hmatchI k)
  choose kIdx hkIdx using hW_mkI
  have hk_mono : StrictMono kIdx := by
    refine strictMono_nat_of_lt_succ fun i ↦ ?_
    have hlt : (W i).lt (W (i + 1)) := hW_lt i
    rw [hkIdx i, hkIdx (i + 1)] at hlt
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hlt; unfold Interval.lt at hlt; have := (mkI (kIdx i)).le; omega
    · have := hmkI_lt hgt; unfold Interval.lt at hlt this
      have := (mkI (kIdx i)).le; have := (mkI (kIdx (i + 1))).le; omega
  have hW_len_ge : ∀ i, i + 1 ≤ (W i).len := fun i ↦ by
    rw [hkIdx i, hmkI_len]; have hle : i ≤ kIdx i := hk_mono.id_le i; omega
  have hV_len_lt : ∀ i, (V i).len < B + 1 := by
    intro i
    by_contra hge; push Not at hge
    obtain ⟨j, hjB, hjf⟩ := hB (V i).lo
    have hmem : (V i).lo + j ∈ (V i).toSet := by
      refine ⟨by omega, ?_⟩
      unfold Interval.len at hge; have := (V i).le; omega
    have htrue : u ((V i).lo + j) = true := (hWV i).2.2.2.2 _ hmem
    rw [htrue] at hjf; exact Bool.noConfusion hjf
  -- Round 3: Spoiler chooses `CW` coding `enum i.unpair.1` (padded with `e`) inside `W i`.
  have hcnt : Countable (List α) := inferInstance
  obtain ⟨enum, henum⟩ := exists_surjective_nat (List α)
  let wordAt (i : ℕ) : List α :=
    if (enum i.unpair.1).length ≤ (W i).len then enum i.unpair.1 else []
  let wCW : ωSequence α := ωSequence.mk fun p ↦
    if h : ∃ i, p ∈ (W i).toSet then
      let i := Classical.choose h
      (wordAt i).getD (p - (W i).lo) e
    else e
  let CW : α → Set ℕ := fun a ↦ {p : ℕ | wCW p = a}
  have hCW_word : ∀ i a, i ∈ CW a ↔ wCW i = a := fun _ _ ↦ Iff.rfl
  have hCW_part : IsPartition CW := fun p ↦ ⟨⟨wCW p, rfl⟩, fun a b ha hb ↦ ha.symm.trans hb⟩
  have hCW_extract : ∀ i,
      wCW.extract (W i).lo ((W i).hi + 1) =
        wordAt i ++ List.replicate ((W i).len - (wordAt i).length) e := by
    intro i
    have hlen_wa : (wordAt i).length ≤ (W i).len := by
      dsimp only [wordAt]; split_ifs with h <;> [exact h; simp]
    apply List.ext_getElem
    · simp only [ωSequence.extract_eq_drop_take, ωSequence.length_take, List.length_append,
        List.length_replicate]
      unfold Interval.len at hlen_wa ⊢; have := (W i).le; omega
    · intro j hj₁ hj₂
      have hjW : j < (W i).len := by
        simp only [ωSequence.extract_eq_drop_take, ωSequence.length_take] at hj₁
        unfold Interval.len; have := (W i).le; omega
      have hmem : (W i).lo + j ∈ (W i).toSet := by
        refine ⟨by omega, ?_⟩
        unfold Interval.len at hjW; have := (W i).le; omega
      have hex : ∃ k, (W i).lo + j ∈ (W k).toSet := ⟨i, hmem⟩
      have hlhs : (wCW.extract (W i).lo ((W i).hi + 1))[j]'hj₁ = wCW ((W i).lo + j) := by
        simp [ωSequence.extract_eq_drop_take]
      rw [hlhs]
      change (if h : ∃ k, (W i).lo + j ∈ (W k).toSet then
        (wordAt (Classical.choose h)).getD ((W i).lo + j - (W (Classical.choose h)).lo) e else e) =
          _
      simp only [hex, ↓reduceDIte]
      have hki : Classical.choose hex = i := by
        have hk := Classical.choose_spec hex
        rcases lt_trichotomy (Classical.choose hex) i with hlt | heq | hgt
        · have h1 := hW_lt (Classical.choose hex); unfold Interval.lt at h1
          have h2 : (W (Classical.choose hex + 1)).lo ≤ (W i).lo := hW_lo_mono.monotone hlt
          have := hk.2; omega
        · exact heq
        · have h1 := hW_lt i; unfold Interval.lt at h1
          have h2 : (W (i + 1)).lo ≤ (W (Classical.choose hex)).lo := hW_lo_mono.monotone hgt
          have := hmem.2; have := hk.1; omega
      rw [hki, Nat.add_sub_cancel_left]
      by_cases hj' : j < (wordAt i).length
      · rw [List.getElem_append_left hj', List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj', Option.getD_some]
      · push Not at hj'
        rw [List.getElem_append_right hj', List.getElem_replicate, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none hj', Option.getD_none]
  -- Round 4: Duplicator chooses partition `CV`.
  obtain ⟨CV, hCV_part, hR5⟩ := hR3 CW hCW_part
  obtain ⟨wCV, hwCV⟩ := word_of_isPartition hCV_part
  let vWord (i : ℕ) : List α := wCV.extract (V i).lo ((V i).hi + 1)
  have hvWord_len : ∀ i, (vWord i).length = (V i).len := fun i ↦ by
    simp only [vWord, Interval.len, ωSequence.extract_eq_drop_take, ωSequence.length_take]
    have := (V i).le; omega
  have hvWord_lt : ∀ i, (vWord i).length < B + 1 := fun i ↦ by
    rw [hvWord_len i]; exact hV_len_lt i
  let F := {y : List α // y.length < B + 1}
  have : Finite F := finite_list_lt_length (B + 1)
  have hfreq : ∀ x : List α, ∃ y : F, {i : ℕ | wordAt i = x ∧ vWord i = y.1}.Infinite := by
    intro x
    obtain ⟨c, rfl⟩ := henum x
    have hS_inf : {i : ℕ | wordAt i = enum c}.Infinite := by
      refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
      let m := max (N + 1) (enum c).length
      let i := Nat.pair c m
      have hi_ge : m ≤ i := Nat.right_le_pair c m
      have hi_gt : N < i := by omega
      have hlen_le : (enum c).length ≤ (W (Nat.pair c m)).len := by
        have := hW_len_ge (Nat.pair c m); omega
      have hwi : wordAt i = enum c := by
        dsimp only [wordAt, i]
        rw [Nat.unpair_pair]
        simp only [hlen_le, ↓reduceIte]
      exact ⟨i, hwi, hi_gt⟩
    obtain ⟨y, t, ht_inf, ht_sub, ht_eq⟩ :=
      infinite_pigeonhole_principle (fun i ↦ (⟨vWord i, hvWord_lt i⟩ : F)) hS_inf
    refine ⟨y, ht_inf.mono fun i hi ↦ ⟨ht_sub hi, congrArg Subtype.val (ht_eq i hi)⟩⟩
  choose f hf_inf using hfreq
  -- Refine kernel of `f` by `x = [] ↔ y = []` so both witness sequences have `HasInfNonempty`.
  let r : Setoid (List α) :=
    { r := fun x y ↦ (f x).1 = (f y).1 ∧ (x = [] ↔ y = [])
      iseqv := ⟨fun _ ↦ ⟨rfl, Iff.rfl⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩,
        fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩ }
  have hr_fin : Finite (Quotient r) := by
    let g : Quotient r → F × Bool :=
      Quotient.lift (fun x ↦ (f x, decide (x = [])))
        (fun x y h ↦ by simp only [Prod.mk.injEq, decide_eq_decide]; exact ⟨Subtype.ext h.1, h.2⟩)
    have hginj : Function.Injective g := by
      intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦ ?_) hq
      simp only [g, Quotient.lift_mk, Prod.mk.injEq, decide_eq_decide] at h
      exact Quotient.sound ⟨congrArg Subtype.val h.1, h.2⟩
    exact Finite.of_injective g hginj
  have hnotrec : ¬ RecognizesOmegaLang r L := fun hrec ↦
    hnotreg ((isRegular_iff_exists_finiteIndex_recognizes L).2 ⟨r, hr_fin, hrec⟩)
  rw [recognizesOmegaLang_iff] at hnotrec
  push Not at hnotrec
  obtain ⟨a, b, hab, hdiff⟩ := hnotrec
  -- Helper: for any `s : ℕ → List α` with `HasInfNonempty s`, Round 5 gives
  -- `concatInL L s ↔ concatInL L (fun k ↦ (f (s k)).1)`.
  have hround5_eq : ∀ s : ℕ → List α, HasInfNonempty s →
      (concatInL L s ↔ concatInL L (fun k ↦ (f (s k)).1)) := by
    intro s hs_inf
    have hnext : ∀ (n bound : ℕ), ∃ i > bound, wordAt i = s n ∧ vWord i = (f (s n)).1 := by
      intro n bound
      obtain ⟨i, hi_mem, hi_gt⟩ := (hf_inf (s n)).exists_gt bound
      exact ⟨i, hi_gt, hi_mem⟩
    let idx : ℕ → ℕ := Nat.rec
      (Classical.choose (hf_inf (s 0)).nonempty)
      (fun n prev ↦ Classical.choose (hnext (n + 1) prev))
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦
      (Classical.choose_spec (hnext (n + 1) (idx n))).1
    have hidx_eq : ∀ n, wordAt (idx n) = s n ∧ vWord (idx n) = (f (s n)).1 := fun n ↦ by
      cases n with
      | zero => exact Classical.choose_spec (hf_inf (s 0)).nonempty
      | succ k => exact (Classical.choose_spec (hnext (k + 1) (idx k))).2
    let S : Set ℕ := Set.range fun k ↦ (W (idx k)).lo
    have hS_sub : S ⊆ XW := by rintro _ ⟨k, rfl⟩; exact (hWV (idx k)).1.1
    have hS_unb : IsUnboundedSet S := by
      intro N
      refine ⟨(W (idx (N + 1))).lo, ⟨N + 1, rfl⟩, ?_⟩
      have h1 : N + 1 ≤ idx (N + 1) := hidx_mono.id_le (N + 1)
      have h2 : idx (N + 1) ≤ (W (idx (N + 1))).lo := hW_lo_mono.id_le (idx (N + 1))
      omega
    let wMW : ωSequence α := ωSequence.mk fun p ↦ if p ∈ InSelectedW XW YW S then wCW p else e
    let wMV : ωSequence α := ωSequence.mk fun p ↦ if p ∈ InSelectedV XW YW XV YV S then wCV p else e
    let MW : α → Set ℕ := fun c ↦ {p : ℕ | wMW p = c}
    let MV : α → Set ℕ := fun c ↦ {p : ℕ | wMV p = c}
    have hMW_mask : IsMaskedBy e CW MW (InSelectedW XW YW S) := by
      intro p
      constructor
      · intro c hce
        change wMW p = c ↔ p ∈ InSelectedW XW YW S ∧ wCW p = c
        by_cases hp : p ∈ InSelectedW XW YW S <;> simp [wMW, hp, Ne.symm hce]
      · change wMW p = e ↔ (p ∈ InSelectedW XW YW S ∧ wCW p = e) ∨ p ∉ InSelectedW XW YW S
        by_cases hp : p ∈ InSelectedW XW YW S <;> simp [wMW, hp]
    have hMV_mask : IsMaskedBy e CV MV (InSelectedV XW YW XV YV S) := by
      intro p
      constructor
      · intro c hce
        rw [hwCV p c]
        change wMV p = c ↔ p ∈ InSelectedV XW YW XV YV S ∧ wCV p = c
        by_cases hp : p ∈ InSelectedV XW YW XV YV S <;> simp [wMV, hp, Ne.symm hce]
      · rw [hwCV p e]
        change wMV p = e ↔
          (p ∈ InSelectedV XW YW XV YV S ∧ wCV p = e) ∨ p ∉ InSelectedV XW YW XV YV S
        by_cases hp : p ∈ InSelectedV XW YW XV YV S <;> simp [wMV, hp]
    have hgame := hR5 S hS_sub hS_unb MW MV hMW_mask hMV_mask
    rw [partitionInLang_of_isMaskedBy e hCW_word hMW_mask,
      partitionInLang_of_isMaskedBy e hwCV hMV_mask] at hgame
    have hselW_iff : ∀ p, p ∈ InSelectedW XW YW S ↔ ∃ k, p ∈ (W (idx k)).toSet := by
      intro p
      constructor
      · rintro ⟨x, ⟨k, rfl⟩, y, hm, hp1, hp2⟩
        have hy : y = (W (idx k)).hi := matchInterval_unique_right hm (hWV (idx k)).1
        exact ⟨k, hp1, hy ▸ hp2⟩
      · rintro ⟨k, hp1, hp2⟩
        exact ⟨(W (idx k)).lo, ⟨k, rfl⟩, (W (idx k)).hi, (hWV (idx k)).1, hp1, hp2⟩
    have hselV_iff : ∀ p, p ∈ InSelectedV XW YW XV YV S ↔ ∃ k, p ∈ (V (idx k)).toSet := by
      intro p
      constructor
      · rintro ⟨x, ⟨k, rfl⟩, y, hmW, x', y', hmV, hyx', hnoW, hx'p, hpy'⟩
        have hy : y = (W (idx k)).hi := matchInterval_unique_right hmW (hWV (idx k)).1
        subst hy
        obtain ⟨j, hj⟩ := hXV_cov x' hmV.1
        have hy' : y' = (V j).hi := matchInterval_unique_right hmV (hj ▸ (hWV j).2.1)
        have hji : j = idx k := by
          rcases lt_trichotomy j (idx k) with hlt | rfl | hgt
          · have h1 : (V j).hi < (W (j + 1)).lo := (hWV j).2.2.2.1
            have h2 : (W (j + 1)).lo ≤ (W (idx k)).lo := hW_lo_mono.monotone hlt
            have := (V j).le; have := (W (idx k)).le; omega
          · rfl
          · have h1 : (W (idx k + 1)).lo ≤ (W j).lo := hW_lo_mono.monotone hgt
            have h2 : (W j).hi < (V j).lo := (hWV j).2.2.1
            have h3 : (V j).hi < (W (idx k + 1)).lo := by
              rw [← hy']
              exact hnoW (W (idx k + 1)).lo (hWV (idx k + 1)).1.1
                (hW_lo_mono (Nat.lt_succ_self (idx k)))
            have := (W j).le; have := (V j).le; omega
        subst hji
        exact ⟨k, hj ▸ hx'p, hy' ▸ hpy'⟩
      · rintro ⟨k, hp1, hp2⟩
        refine ⟨(W (idx k)).lo, ⟨k, rfl⟩, (W (idx k)).hi, (hWV (idx k)).1,
          (V (idx k)).lo, (V (idx k)).hi, (hWV (idx k)).2.1, (hWV (idx k)).2.2.1, ?_, hp1, hp2⟩
        intro z hzXW hlt
        obtain ⟨j, rfl⟩ := hXW_cov z hzXW
        have hij : idx k < j := hW_lo_mono.lt_iff_lt.1 hlt
        have h1 : (V (idx k)).hi < (W (idx k + 1)).lo := (hWV (idx k)).2.2.2.1
        have h2 : (W (idx k + 1)).lo ≤ (W j).lo := hW_lo_mono.monotone hij
        omega
    have hWsub_lt : ∀ k, (W (idx k)).lt (W (idx (k + 1))) := fun k ↦ by
      have h1 : (W (idx k)).hi < (W (idx k + 1)).lo := hW_lt (idx k)
      have h2 : (W (idx k + 1)).lo ≤ (W (idx (k + 1))).lo :=
        hW_lo_mono.monotone (hidx_mono (Nat.lt_succ_self k))
      unfold Interval.lt; omega
    have hVsub_lt : ∀ k, (V (idx k)).lt (V (idx (k + 1))) := fun k ↦ by
      have h1 : (V (idx k)).hi < (V (idx k + 1)).lo := hV_lt (idx k)
      have h2 : (V (idx k + 1)).lo ≤ (V (idx (k + 1))).lo :=
        hV_lo_mono.monotone (hidx_mono (Nat.lt_succ_self k))
      unfold Interval.lt; omega
    have hMW_ext : ∀ k, wMW.extract (W (idx k)).lo ((W (idx k)).hi + 1) =
        s k ++ List.replicate ((W (idx k)).len - (s k).length) e := by
      intro k
      rw [← (hidx_eq k).1, ← hCW_extract (idx k)]
      apply List.ext_getElem
      · simp [ωSequence.extract_eq_drop_take]
      · intro j hj₁ hj₂
        have hmem : (W (idx k)).lo + j ∈ InSelectedW XW YW S := by
          rw [hselW_iff]
          simp only [ωSequence.extract_eq_drop_take, ωSequence.length_take] at hj₁
          exact ⟨k, by omega, by omega⟩
        simp [ωSequence.extract_eq_drop_take, wMW, hmem]
    have hMV_ext : ∀ k, wMV.extract (V (idx k)).lo ((V (idx k)).hi + 1) = (f (s k)).1 := by
      intro k
      rw [← (hidx_eq k).2]
      apply List.ext_getElem
      · simp [vWord, ωSequence.extract_eq_drop_take]
      · intro j hj₁ hj₂
        have hmem : (V (idx k)).lo + j ∈ InSelectedV XW YW XV YV S := by
          rw [hselV_iff]
          simp only [ωSequence.extract_eq_drop_take, ωSequence.length_take] at hj₁
          exact ⟨k, by omega, by omega⟩
        simp [vWord, ωSequence.extract_eq_drop_take, wMV, hmem]
    have hcW := masked_word_concatSeq (e := e) hWsub_lt wMW (fun p hp ↦ by
      have hnot : p ∉ InSelectedW XW YW S := by rw [hselW_iff]; push Not; exact hp
      simp [wMW, hnot])
    have hcV := masked_word_concatSeq (e := e) hVsub_lt wMV (fun p hp ↦ by
      have hnot : p ∉ InSelectedV XW YW XV YV S := by rw [hselV_iff]; push Not; exact hp
      simp [wMV, hnot])
    -- Simplify `wMW ∈ L ↔ concatInL L s` (combining inner padding and outer gaps of `e`!).
    have hMW_iff : wMW ∈ L ↔ concatInL L s := by
      rw [← concatInL_iff_of_eq_inf hcW]
      have heq_seq : (fun k ↦ wMW.extract (W (idx k)).lo ((W (idx k)).hi + 1) ++
            List.replicate ((W (idx (k + 1))).lo - ((W (idx k)).hi + 1)) e) =
          fun k ↦ s k ++ List.replicate
            (((W (idx k)).len - (s k).length) + ((W (idx (k + 1))).lo - ((W (idx k)).hi +
              1))) e := by
        funext k
        rw [hMW_ext k, List.append_assoc, List.replicate_add]
      rw [heq_seq]
      exact he.insert_leading_and_blocks_iff _ hs_inf _
    have hf_inf_nonempty : HasInfNonempty (fun k ↦ (f (s k)).1) := by
      rw [hasInfNonempty_iff_frequently, Filter.frequently_atTop]
      intro N
      refine ⟨N, le_rfl, ?_⟩
      rw [← (hidx_eq N).2]
      intro hnil
      have hlen := congrArg List.length hnil
      rw [hvWord_len, List.length_nil] at hlen
      have := (V (idx N)).len_pos; omega
    have hMV_iff : wMV ∈ L ↔ concatInL L (fun k ↦ (f (s k)).1) := by
      rw [← concatInL_iff_of_eq_inf hcV]
      have heq_seq : (fun k ↦ wMV.extract (V (idx k)).lo ((V (idx k)).hi + 1) ++
            List.replicate ((V (idx (k + 1))).lo - ((V (idx k)).hi + 1)) e) =
          fun k ↦ (f (s k)).1 ++
            List.replicate ((V (idx (k + 1))).lo - ((V (idx k)).hi + 1)) e := by
        funext k; rw [hMV_ext k]
      rw [heq_seq]
      exact he.insert_leading_and_blocks_iff _ hf_inf_nonempty _
    exact hMW_iff.symm.trans (hgame.trans hMV_iff)
  -- Since `¬ (concatInL L a ↔ concatInL L b)`, one of `a, b` is in `concatInL L`, hence has
  -- `HasInfNonempty`!
  -- Because `∀ i, a i = [] ↔ b i = []`, BOTH `a` and `b` have `HasInfNonempty`!
  have hab_inf : HasInfNonempty a ∧ HasInfNonempty b := by
    have hiff_inf : HasInfNonempty a ↔ HasInfNonempty b := by
      simp only [hasInfNonempty_iff_frequently, Filter.frequently_atTop]
      constructor
      · intro ha k; obtain ⟨m, hm, hne⟩ := ha k
        exact ⟨m, hm, fun hb0 ↦ hne ((hab m).2.2 hb0)⟩
      · intro hb k; obtain ⟨m, hm, hne⟩ := hb k
        exact ⟨m, hm, fun ha0 ↦ hne ((hab m).2.1 ha0)⟩
    by_cases ha : concatInL L a
    · obtain ⟨w, hw, _⟩ := (concatInL_iff).1 ha
      have hia := (concatSeq_eq_inf_iff.1 hw).1
      exact ⟨hia, hiff_inf.1 hia⟩
    · have hb : concatInL L b := by
        by_contra hnb; tauto
      obtain ⟨w, hw, _⟩ := (concatInL_iff).1 hb
      have hib := (concatSeq_eq_inf_iff.1 hw).1
      exact ⟨hiff_inf.2 hib, hib⟩
  have ha_eq := hround5_eq a hab_inf.1
  have hb_eq := hround5_eq b hab_inf.2
  have hfeq : (fun k ↦ (f (a k)).1) = fun k ↦ (f (b k)).1 := funext fun k ↦ (hab k).1
  rw [hfeq] at ha_eq
  have heq : concatInL L a ↔ concatInL L b := ha_eq.trans hb_eq.symm
  tauto

/-- Semantic correctness of the neutral-letter `MSO+L` congruence game
(`main.tex` Corollary 4.3). -/
theorem congGameSem_iff_mem_langU {α : Type} [Finite α] {L : ωLanguage α} {e : α}
    (hnotreg : ¬ L.IsRegular) (he : HasNeutralLetter L e) (u : ωSequence Bool) :
    CongGameSem L e {i : ℕ | u i = true} ↔ u ∈ langU :=
  ⟨mem_langU_of_congGameSem hnotreg he, congGameSem_of_mem_langU he⟩

/-- Semantic characterization of `DuplicatorWins`. -/
theorem duplicatorWins_iff {α : Type} (L : ωLanguage α) (u : ωSequence Bool) :
    DuplicatorWins L u ↔
      ∀ 𝒲 : Set Interval, 𝒲.Infinite → 𝒲.Pairwise Interval.Disjoint →
        ∃ W V : ℕ → Interval,
          (∀ i, W i ∈ 𝒲 ∧ (W i).lt (V i) ∧ (V i).lt (W (i + 1)) ∧
            ∀ p ∈ (V i).toSet, u p = true) ∧
          ∀ w : ℕ → List α, (∀ i, (w i).length < (W i).len) →
            ∃ v : ℕ → List α, (∀ i, (v i).length < (V i).len) ∧
              ∀ idx : ℕ → ℕ, StrictMono idx →
                (concatInL L (fun k ↦ w (idx k)) ↔ concatInL L (fun k ↦ v (idx k))) := Iff.rfl

/-- Semantic characterization of `MatchInterval`. -/
theorem matchInterval_iff (X Y : Set ℕ) (x y : ℕ) :
    MatchInterval X Y x y ↔
      x ∈ X ∧ y ∈ Y ∧ x ≤ y ∧
        (∀ z : ℕ, x < z → z ≤ y → z ∉ X) ∧
        (∀ z : ℕ, x ≤ z → z < y → z ∉ Y) := Iff.rfl

/-- Semantic characterization of `IsIntervalFamily`. -/
theorem isIntervalFamily_iff (X Y : Set ℕ) :
    IsIntervalFamily X Y ↔
      (∀ x ∈ X, ∃ y : ℕ, MatchInterval X Y x y) ∧
      (∀ y ∈ Y, ∃ x : ℕ, MatchInterval X Y x y) := Iff.rfl

/-- Semantic characterization of `IsUnboundedSet`. -/
theorem isUnboundedSet_iff (X : Set ℕ) :
    IsUnboundedSet X ↔ ∀ n : ℕ, ∃ x ∈ X, n < x := Iff.rfl

/-- Semantic characterization of `ValidRound2`. -/
theorem validRound2_iff (X Y A XW YW XV YV : Set ℕ) :
    ValidRound2 X Y A XW YW XV YV ↔
      IsIntervalFamily XW YW ∧ IsUnboundedSet XW ∧
      IsIntervalFamily XV YV ∧ IsUnboundedSet XV ∧
      (∀ x y : ℕ, MatchInterval XW YW x y → MatchInterval X Y x y) ∧
      (∀ x y : ℕ, MatchInterval XV YV x y → ∀ p : ℕ, x ≤ p → p ≤ y → p ∈ A) ∧
      (∀ x' ∈ XV, ∃ x ∈ XW, x < x') ∧
      (∀ x y : ℕ, MatchInterval XW YW x y →
        ∃ x' y' : ℕ, MatchInterval XV YV x' y' ∧ y < x' ∧ ∀ z ∈ XW, x < z → y' < z) ∧
      (∀ x' y' : ℕ, MatchInterval XV YV x' y' →
        ∃ x y : ℕ, MatchInterval XW YW x y ∧ y' < x ∧ ∀ z ∈ XV, x' < z → y < z) := Iff.rfl

/-- Semantic characterization of `IsPartition`. -/
theorem isPartition_iff {α : Type} (C : α → Set ℕ) :
    IsPartition C ↔ ∀ p : ℕ, (∃ a : α, p ∈ C a) ∧ ∀ a b : α, p ∈ C a → p ∈ C b → a = b := Iff.rfl

/-- Semantic characterization of `InSelectedW`. -/
theorem mem_inSelectedW_iff (XW YW S : Set ℕ) (p : ℕ) :
    p ∈ InSelectedW XW YW S ↔
      ∃ x ∈ S, ∃ y : ℕ, MatchInterval XW YW x y ∧ x ≤ p ∧ p ≤ y := Iff.rfl

/-- Semantic characterization of `InSelectedV`. -/
theorem mem_inSelectedV_iff (XW YW XV YV S : Set ℕ) (p : ℕ) :
    p ∈ InSelectedV XW YW XV YV S ↔
      ∃ x ∈ S, ∃ y : ℕ, MatchInterval XW YW x y ∧
        ∃ x' y' : ℕ, MatchInterval XV YV x' y' ∧ y < x' ∧
          (∀ z ∈ XW, x < z → y' < z) ∧ x' ≤ p ∧ p ≤ y' := Iff.rfl

/-- Semantic characterization of `IsMaskedBy`. -/
theorem isMaskedBy_iff {α : Type} (e : α) (C M : α → Set ℕ) (P : Set ℕ) :
    IsMaskedBy e C M P ↔
      ∀ p : ℕ, (∀ a : α, a ≠ e → (p ∈ M a ↔ p ∈ P ∧ p ∈ C a)) ∧
        (p ∈ M e ↔ (p ∈ P ∧ p ∈ C e) ∨ p ∉ P) := Iff.rfl

/-- Semantic characterization of `PartitionInLang`. -/
theorem partitionInLang_iff {α : Type} (L : ωLanguage α) (M : α → Set ℕ) :
    PartitionInLang L M ↔
      ∃ w : ωSequence α, (∀ (i : ℕ) (a : α), i ∈ M a ↔ w i = a) ∧ w ∈ L := Iff.rfl

/-- Semantic characterization of `CongGameSem`. -/
theorem congGameSem_iff {α : Type} (L : ωLanguage α) (e : α) (A : Set ℕ) :
    CongGameSem L e A ↔
      ∀ X Y : Set ℕ, IsIntervalFamily X Y → IsUnboundedSet X →
        ∃ XW YW XV YV : Set ℕ, ValidRound2 X Y A XW YW XV YV ∧
          ∀ CW : α → Set ℕ, IsPartition CW →
            ∃ CV : α → Set ℕ, IsPartition CV ∧
              ∀ S : Set ℕ, S ⊆ XW → IsUnboundedSet S →
                ∀ MW MV : α → Set ℕ,
                  IsMaskedBy e CW MW (InSelectedW XW YW S) →
                  IsMaskedBy e CV MV (InSelectedV XW YW XV YV S) →
                  (PartitionInLang L MW ↔ PartitionInLang L MV) := Iff.rfl

end Papers.arxiv_2002_09393
