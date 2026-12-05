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

public import Papers.arxiv_2002_09393.Defs
public import Cslib.Computability.Languages.OmegaRegularLanguage

import Cslib.Computability.Languages.Congruences.BuchiCongruence
import Cslib.Computability.Languages.RegularLanguage
import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Cslib.Foundations.Data.Set.Saturation
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Congruences for `ω`-Words

Right congruence, Arnold congruence, `ω`-congruences, the characterization of `ω`-regular
languages by finite-index `ω`-congruences (Theorem 3.1, `thm:omega-congruence`), elimination of the
concatenation-congruence condition (Lemma 3.2, `lem:congruence`), and the Section 3 counterexamples
(`primePeriodicLang` and `langU`) from `arXiv:2002.09393`, Section 3.

## Main definitions

* `omegaRightCongruence`: right congruence of an `ω`-language (`main.tex` Section 3).
* `arnoldCongruence`: Arnold congruence of an `ω`-language (`main.tex` Section 3).
* `IsConcatCongruence`, `RecognizesOmegaLang`, `IsOmegaCongruence`: conditions (1) and (2) of
  Theorem 3.1.
* `primePeriodicLang`: `{w (a^n b)^ω | w ∈ {a, b}*, n prime}` (`main.tex` Section 3).

## Main results

* `isRegular_iff_exists_finiteIndex_omegaCongruence`: Theorem 3.1 (`thm:omega-congruence`),
  proved unconditionally via Büchi congruences and Ramsey's theorem.
* `exists_omegaCongruence_of_recognizes`: Lemma 3.2 (`lem:congruence`).
* `isRegular_iff_exists_finiteIndex_recognizes`: direct corollary combining Theorem 3.1 and
  Lemma 3.2.
* `not_isRegular_primePeriodicLang`, `not_isRegular_langU`, `not_isRegular_langUStrict`:
  non-regularity of the Section 3 counterexamples.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib

/-! ### Right congruence and Arnold congruence -/

/-- Right congruence of an `ω`-language `L`: `u ~ v` iff `u w ∈ L ↔ v w ∈ L` for all `w ∈ α^ω`
(`main.tex` Section 3). -/
def omegaRightCongruence {α : Type} (L : ωLanguage α) : Setoid (List α) where
  r u v := ∀ w : ωSequence α, u ++ω w ∈ L ↔ v ++ω w ∈ L
  iseqv :=
    { refl := fun _ _ ↦ Iff.rfl
      symm := fun h w ↦ (h w).symm
      trans := fun h₁ h₂ w ↦ (h₁ w).trans (h₂ w) }

/-- Semantic characterization of the relation of `omegaRightCongruence`. -/
theorem omegaRightCongruence_r_iff {α : Type} (L : ωLanguage α) (u v : List α) :
    (omegaRightCongruence L).r u v ↔ ∀ w : ωSequence α, u ++ω w ∈ L ↔ v ++ω w ∈ L :=
  Iff.rfl

/-- Arnold congruence of an `ω`-language `L` (`main.tex` Section 3). -/
def arnoldCongruence {α : Type} (L : ωLanguage α) : Setoid (List α) where
  r u u' :=
    (∀ (w : List α) (v : ωSequence α), (w ++ u) ++ω v ∈ L ↔ (w ++ u') ++ω v ∈ L) ∧
    (∀ w v : List α,
      concatInL L (fun k ↦ if k = 0 then w else u ++ v) ↔
      concatInL L (fun k ↦ if k = 0 then w else u' ++ v))
  iseqv :=
    { refl := fun _ ↦ ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
      symm := fun h ↦ ⟨fun w v ↦ (h.1 w v).symm, fun w v ↦ (h.2 w v).symm⟩
      trans := fun h₁ h₂ ↦
        ⟨fun w v ↦ (h₁.1 w v).trans (h₂.1 w v), fun w v ↦ (h₁.2 w v).trans (h₂.2 w v)⟩ }

/-- Semantic characterization of the relation of `arnoldCongruence`. -/
theorem arnoldCongruence_r_iff {α : Type} (L : ωLanguage α) (u u' : List α) :
    (arnoldCongruence L).r u u' ↔
      (∀ (w : List α) (v : ωSequence α), (w ++ u) ++ω v ∈ L ↔ (w ++ u') ++ω v ∈ L) ∧
      (∀ w v : List α,
        concatInL L (fun k ↦ if k = 0 then w else u ++ v) ↔
        concatInL L (fun k ↦ if k = 0 then w else u' ++ v)) :=
  Iff.rfl

/-! ### `ω`-congruences (Theorem 3.1 conditions) -/

/-- Condition (1) of Theorem 3.1 (`eq:concatenation-congruence`): two-sided concatenation
congruence on finite words. -/
def IsConcatCongruence {α : Type} (r : Setoid (List α)) : Prop :=
  ∀ u₁ u₁' u₂ u₂' : List α, r.r u₁ u₁' → r.r u₂ u₂' → r.r (u₁ ++ u₂) (u₁' ++ u₂')

/-- Semantic characterization of `IsConcatCongruence`. -/
theorem isConcatCongruence_iff {α : Type} (r : Setoid (List α)) :
    IsConcatCongruence r ↔
      ∀ u₁ u₁' u₂ u₂' : List α, r.r u₁ u₁' → r.r u₂ u₂' → r.r (u₁ ++ u₂) (u₁' ++ u₂') :=
  Iff.rfl

/-- Equivalent left/right formulation of `IsConcatCongruence` (`main.tex` proof of Lemma 3.2). -/
theorem isConcatCongruence_iff_left_right {α : Type} (r : Setoid (List α)) :
    IsConcatCongruence r ↔
      ∀ u u' w : List α, r.r u u' → r.r (u ++ w) (u' ++ w) ∧ r.r (w ++ u) (w ++ u') := by
  constructor
  · intro h u u' w hu
    exact ⟨h u u' w w hu (r.refl w), h w w u u' (r.refl w) hu⟩
  · intro h u₁ u₁' u₂ u₂' h₁ h₂
    exact r.trans (h u₁ u₁' u₂ h₁).1 (h u₂ u₂' u₁' h₂).2

/-- Condition (2) of Theorem 3.1 (`eq:recognising-congruence`): pointwise `r`-equivalence of
sequences of finite words preserves membership of the infinite concatenation in `L`. -/
def RecognizesOmegaLang {α : Type} (r : Setoid (List α)) (L : ωLanguage α) : Prop :=
  ∀ u v : ℕ → List α, (∀ i : ℕ, r.r (u i) (v i)) → (concatInL L u ↔ concatInL L v)

/-- Semantic characterization of `RecognizesOmegaLang`. -/
theorem recognizesOmegaLang_iff {α : Type} (r : Setoid (List α)) (L : ωLanguage α) :
    RecognizesOmegaLang r L ↔
      ∀ u v : ℕ → List α, (∀ i : ℕ, r.r (u i) (v i)) → (concatInL L u ↔ concatInL L v) := by
  rw [RecognizesOmegaLang]

/-- An `ω`-congruence recognizing `L` satisfies both conditions (1) and (2) of Theorem 3.1. -/
def IsOmegaCongruence {α : Type} (r : Setoid (List α)) (L : ωLanguage α) : Prop :=
  IsConcatCongruence r ∧ RecognizesOmegaLang r L

/-- Semantic characterization of `IsOmegaCongruence`. -/
theorem isOmegaCongruence_iff {α : Type} (r : Setoid (List α)) (L : ωLanguage α) :
    IsOmegaCongruence r L ↔ IsConcatCongruence r ∧ RecognizesOmegaLang r L :=
  Iff.rfl

/-! ### Theorem 3.1 (`thm:omega-congruence`) -/

private theorem buchiCongruence_left_right {State α : Type} (na : Automata.NA.Buchi State α)
    {u u' w : List α} (h : na.BuchiCongruence.eq u u') :
    na.BuchiCongruence.eq (u ++ w) (u' ++ w) ∧ na.BuchiCongruence.eq (w ++ u) (w ++ u') := by
  refine ⟨na.BuchiCongruence.right_cov.elim w h, ?_⟩
  intro s t
  constructor
  · constructor
    · intro hmem
      obtain ⟨r, hr₁, hr₂⟩ := LTS.pairLang_split hmem
      exact LTS.pairLang_append hr₁ ((h r t).1.mp hr₂)
    · intro hmem
      obtain ⟨r, hr₁, hr₂⟩ := LTS.pairLang_split hmem
      exact LTS.pairLang_append hr₁ ((h r t).1.mpr hr₂)
  · constructor
    · intro hmem
      obtain ⟨r, ⟨hr₁, hr₂⟩ | ⟨hr₁, hr₂⟩⟩ := LTS.pairViaLang_split hmem
      · exact LTS.pairViaLang_append_pairLang hr₁ ((h r t).1.mp hr₂)
      · exact LTS.pairLang_append_pairViaLang hr₁ ((h r t).2.mp hr₂)
    · intro hmem
      obtain ⟨r, ⟨hr₁, hr₂⟩ | ⟨hr₁, hr₂⟩⟩ := LTS.pairViaLang_split hmem
      · exact LTS.pairViaLang_append_pairLang hr₁ ((h r t).1.mpr hr₂)
      · exact LTS.pairLang_append_pairViaLang hr₁ ((h r t).2.mpr hr₂)

private def refinedBuchiSetoid {State α : Type} (na : Automata.NA.Buchi State α) :
    Setoid (List α) where
  r u v := na.BuchiCongruence.eq u v ∧ (u = [] ↔ v = [])
  iseqv :=
    { refl := fun u ↦ ⟨na.BuchiCongruence.eq.refl u, Iff.rfl⟩
      symm := fun h ↦ ⟨na.BuchiCongruence.eq.symm h.1, h.2.symm⟩
      trans := fun h₁ h₂ ↦ ⟨na.BuchiCongruence.eq.trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩ }

private theorem refinedBuchiSetoid_finite {State α : Type} [Finite State]
    (na : Automata.NA.Buchi State α) :
    Finite (Quotient (refinedBuchiSetoid na)) := by
  have : Finite (Quotient na.BuchiCongruence.eq) :=
    Automata.NA.Buchi.buchiCongruence_fin_index (na := na)
  let f : Quotient (refinedBuchiSetoid na) → Quotient na.BuchiCongruence.eq × Bool :=
    Quotient.lift (fun u ↦ (Quotient.mk na.BuchiCongruence.eq u, decide (u = [])))
      (fun u v h ↦ by
        simp only [Prod.mk.injEq, decide_eq_decide]
        exact ⟨Quotient.sound h.1, h.2⟩)
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun u v h ↦ ?_) hq
    simp only [f, Quotient.lift_mk, Prod.mk.injEq, decide_eq_decide] at h
    exact Quotient.sound ⟨Quotient.exact h.1, h.2⟩
  exact Finite.of_injective f hf

private theorem refinedBuchiSetoid_isConcatCongruence {State α : Type}
    (na : Automata.NA.Buchi State α) :
    IsConcatCongruence (refinedBuchiSetoid na) := by
  rw [isConcatCongruence_iff_left_right]
  intro u u' w hu
  have hbc := buchiCongruence_left_right na (w := w) hu.1
  refine ⟨⟨hbc.1, ?_⟩, ⟨hbc.2, ?_⟩⟩
  · simp [List.append_eq_nil_iff, hu.2]
  · simp [List.append_eq_nil_iff, hu.2]

private theorem refinedBuchiSetoid_flatMap {State α : Type} (na : Automata.NA.Buchi State α)
    {u v : ℕ → List α} (huv : ∀ i, (refinedBuchiSetoid na).r (u i) (v i)) :
    ∀ l : List ℕ, (refinedBuchiSetoid na).r (l.flatMap u) (l.flatMap v) := by
  intro l
  induction l with
  | nil => exact (refinedBuchiSetoid na).refl []
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    exact refinedBuchiSetoid_isConcatCongruence na _ _ _ _ (huv a) ih

private theorem buchi_transfer_flatten {State α : Type} [Inhabited α]
    (na : Automata.NA.Buchi State α) {xls yls : ωSequence (List α)}
    (h_eq : ∀ k, na.BuchiCongruence.eq (xls k) (yls k))
    (h_xls_p : ∀ k, 0 < (xls k).length) (h_yls_p : ∀ k, 0 < (yls k).length)
    (h_acc : xls.flatten ∈ Automata.ωAcceptor.language na) :
    yls.flatten ∈ Automata.ωAcceptor.language na := by
  obtain ⟨ss, ⟨h_init, h_exec⟩, h_inf⟩ := h_acc
  let ts : ωSequence State := ωSequence.mk (fun k ↦ ss (xls.cumLen k))
  have h_xls_e (k : ℕ) : xls k ∈ na.pairLang (ts k) (ts (k + 1)) := by
    rw [LTS.mem_pairLang]
    have hlt : xls.cumLen k ≤ xls.cumLen (k + 1) :=
      (ωSequence.cumLen_strictMono h_xls_p k.lt_succ_self).le
    have hex := LTS.OmegaExecution.extract_mTr h_exec hlt
    rwa [ωSequence.extract_flatten h_xls_p k] at hex
  have h_cls (k : ℕ) :
      xls k ∈ na.BuchiCongruence.eqvCls (Quotient.mk na.BuchiCongruence.eq (xls k)) ∧
      yls k ∈ na.BuchiCongruence.eqvCls (Quotient.mk na.BuchiCongruence.eq (xls k)) := by
    constructor
    · exact Set.mem_singleton _
    · change Quotient.mk na.BuchiCongruence.eq (yls k) = Quotient.mk na.BuchiCongruence.eq (xls k)
      exact Quotient.sound (na.BuchiCongruence.eq.symm (h_eq k))
  choose sls h_yls_e h_yls_a using fun k ↦
    Automata.NA.Buchi.buchiCongruence_transfer (h_cls k).1 (h_cls k).2 (h_xls_e k)
  let sls' : ωSequence (List State) := ωSequence.mk sls
  have h_sls_drop_l (k : ℕ) : (ωSequence.map List.dropLast sls' k).length = (yls k).length := by
    simp [sls', List.length_dropLast, (h_yls_e k).length]
  have h_sls_drop_p (k : ℕ) : 0 < (ωSequence.map List.dropLast sls' k).length :=
    h_sls_drop_l k ▸ h_yls_p k
  have h_sls_cl : (ωSequence.map List.dropLast sls').cumLen = yls.cumLen := by
    ext k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [ωSequence.cumLen_succ, ih, h_sls_drop_l]
  have : Inhabited State := ⟨ss 0⟩
  have h_fst : (ωSequence.map List.dropLast sls').flatten 0 = ss 0 := by
    have h0 := ωSequence.flatten_get_add (ωSequence.map List.dropLast sls')
      (h_sls_drop_p 0) h_sls_drop_p
    simp only [ωSequence.cumLen_zero, zero_add, ωSequence.get_map,
      List.getElem_dropLast] at h0
    rw [h0]
    exact (h_yls_e 0).start
  have h_flat_exec : na.OmegaExecution (ωSequence.map List.dropLast sls').flatten yls.flatten :=
    LTS.OmegaExecution.flatten_execution' h_yls_e h_yls_p
  refine ⟨(ωSequence.map List.dropLast sls').flatten, ⟨h_fst ▸ h_init, h_flat_exec⟩, ?_⟩
  have h_freq_via :
      ∃ᶠ k in Filter.atTop, xls k ∈ na.pairViaLang na.accept (ts k) (ts (k + 1)) := by
    have hm : StrictMono xls.cumLen := ωSequence.cumLen_strictMono h_xls_p
    rw [Filter.frequently_atTop] at h_inf ⊢
    intro N
    obtain ⟨m, hmN, hss_m⟩ := h_inf (xls.cumLen N)
    classical
    have hex : ∃ j : ℕ, m < xls.cumLen (j + 1) :=
      ⟨m, lt_of_le_of_lt (hm.id_le m) (hm (Nat.lt_succ_self m))⟩
    set n := Nat.find hex
    have hlt_n : m < xls.cumLen (n + 1) := Nat.find_spec hex
    have hle_n : xls.cumLen n ≤ m := by
      cases hn : n with
      | zero => simp
      | succ n' =>
        by_contra hlt'
        push Not at hlt'
        exact Nat.find_min hex (show n' < Nat.find hex by omega) hlt'
    have hNn : N ≤ n := by
      by_contra hnN
      push Not at hnN
      have : xls.cumLen (n + 1) ≤ xls.cumLen N := hm.monotone hnN
      omega
    refine ⟨n, hNn, ?_⟩
    set k := m - xls.cumLen n
    have hmk : xls.cumLen n + k = m := Nat.add_sub_of_le hle_n
    have hlt_k : k < (xls n).length := by
      have hsucc := ωSequence.cumLen_succ xls n
      omega
    apply LTS.mem_pairViaLang.mpr
    refine ⟨ss (xls.cumLen n + k), hmk.symm ▸ hss_m, (xls n).take k, (xls n).drop k, ?_, ?_,
      List.take_append_drop k (xls n)⟩
    · have hle : xls.cumLen n ≤ xls.cumLen n + k := Nat.le_add_right _ _
      have hex' := LTS.OmegaExecution.extract_mTr h_exec hle
      have hextr : xls.flatten.extract (xls.cumLen n) (xls.cumLen n + k) = (xls n).take k := by
        have hfl := ωSequence.extract_flatten h_xls_p n
        have htake : (xls.flatten.extract (xls.cumLen n) (xls.cumLen (n + 1))).take k =
            xls.flatten.extract (xls.cumLen n) (xls.cumLen n + k) := by
          apply List.ext_getElem
          · simp only [List.length_take, ωSequence.extract_eq_drop_take,
              ωSequence.length_take, ωSequence.cumLen_succ]
            omega
          · intro j hj₁ hj₂
            simp [ωSequence.extract_eq_drop_take]
        rw [← hfl, htake]
      rwa [hextr] at hex'
    · have hle : xls.cumLen n + k ≤ xls.cumLen (n + 1) := by
        rw [ωSequence.cumLen_succ]; omega
      have hex' := LTS.OmegaExecution.extract_mTr h_exec hle
      have hextr : xls.flatten.extract (xls.cumLen n + k) (xls.cumLen (n + 1)) =
          (xls n).drop k := by
        have hfl := ωSequence.extract_flatten h_xls_p n
        have hdrop : (xls.flatten.extract (xls.cumLen n) (xls.cumLen (n + 1))).drop k =
            xls.flatten.extract (xls.cumLen n + k) (xls.cumLen (n + 1)) := by
          apply List.ext_getElem
          · simp only [List.length_drop, ωSequence.extract_eq_drop_take,
              ωSequence.length_take, ωSequence.cumLen_succ]
            omega
          · intro j hj₁ hj₂
            simp [ωSequence.extract_eq_drop_take, Nat.add_assoc]
        rw [← hfl, hdrop]
      rwa [hextr] at hex'
  rw [Filter.frequently_atTop]
  intro n
  obtain ⟨m, hm, s, hs_acc, hs_mem⟩ :=
    Filter.frequently_atTop.mp (h_freq_via.mono h_yls_a) n
  obtain ⟨k, hklen, rfl⟩ := List.mem_iff_getElem.mp hs_mem
  refine ⟨yls.cumLen m + k, ?_, ?_⟩
  · have hmono : m ≤ yls.cumLen m := by
      have := (ωSequence.cumLen_strictMono h_yls_p).id_le m
      exact this
    omega
  · have hk' : k < (yls m).length ∨ k = (yls m).length := by
      have hlen := (h_yls_e m).length
      omega
    rcases hk' with hk | rfl
    · have hget := ωSequence.flatten_get_add (ωSequence.map List.dropLast sls')
        (h_sls_drop_l m ▸ hk) h_sls_drop_p
      rw [h_sls_cl] at hget
      rw [hget]
      simp only [ωSequence.get_map, List.getElem_dropLast]
      exact hs_acc
    · have hlast : (sls m)[(yls m).length] = ts (m + 1) := by
        have := (h_yls_e m).last'
        exact this
      have hstart : (sls (m + 1))[0]'(by have := (h_yls_e (m + 1)).length; omega) = ts (m + 1) :=
        (h_yls_e (m + 1)).start
      have hget := ωSequence.flatten_get_add (ωSequence.map List.dropLast sls')
        (h_sls_drop_p (m + 1)) h_sls_drop_p
      rw [h_sls_cl, add_zero, ωSequence.cumLen_succ] at hget
      rw [hget]
      simp only [ωSequence.get_map, List.getElem_dropLast]
      change (sls (m + 1))[0]'(by have := (h_yls_e (m + 1)).length; omega) ∈ na.accept
      rw [hstart, ← hlast]
      exact hs_acc

private theorem refinedBuchiSetoid_recognizes {State α : Type}
    (na : Automata.NA.Buchi State α) :
    RecognizesOmegaLang (refinedBuchiSetoid na) (Automata.ωAcceptor.language na) := by
  suffices hdir : ∀ u v : ℕ → List α, (∀ i, (refinedBuchiSetoid na).r (u i) (v i)) →
      concatInL (Automata.ωAcceptor.language na) u →
      concatInL (Automata.ωAcceptor.language na) v by
    intro u v huv
    exact ⟨hdir u v huv, hdir v u (fun i ↦ (refinedBuchiSetoid na).symm (huv i))⟩
  intro u v huv hu
  rw [concatInL_iff] at hu ⊢
  by_cases hα : Nonempty α
  · have : Inhabited α := ⟨Classical.choice hα⟩
    obtain ⟨w, hwu, hwL⟩ := hu
    have hinf_u : ∀ k : ℕ, ∃ m ≥ k, u m ≠ [] :=
      Filter.frequently_atTop.1
        ((hasInfNonempty_iff_frequently u).1 ((concatSeq_eq_inf_iff.1 hwu).1))
    let f : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ (Classical.choose (hinf_u prev)) + 1)
    have hf0 : f 0 = 0 := rfl
    have hf_mono : StrictMono f := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      change f k < Classical.choose (hinf_u (f k)) + 1
      have hge := (Classical.choose_spec (hinf_u (f k))).1
      omega
    let u' := groupSeq u f
    let v' := groupSeq v f
    have hu'_ne : ∀ k, u' k ≠ [] := by
      intro k
      have hm := Classical.choose_spec (hinf_u (f k))
      have hmem : Classical.choose (hinf_u (f k)) ∈ List.range' (f k) (f (k + 1) - f k) := by
        rw [List.mem_range']
        refine ⟨Classical.choose (hinf_u (f k)) - f k, ?_, ?_⟩
        · change Classical.choose (hinf_u (f k)) - f k <
            (Classical.choose (hinf_u (f k)) + 1) - f k
          have := hm.1; omega
        · have := hm.1; omega
      intro hnil
      dsimp only [u'] at hnil
      rw [groupSeq_apply] at hnil
      have := (List.flatMap_eq_nil_iff.1 hnil) _ hmem
      exact hm.2 this
    have huv' : ∀ k, (refinedBuchiSetoid na).r (u' k) (v' k) := by
      intro k
      dsimp only [u', v']
      rw [groupSeq_apply, groupSeq_apply]
      exact refinedBuchiSetoid_flatMap na huv _
    have hv'_ne : ∀ k, v' k ≠ [] := fun k hv0 ↦ hu'_ne k ((huv' k).2.2 hv0)
    have hwu' : concatSeq u' = .inf w := by
      rw [concatSeq_groupSeq u hf_mono hf0, hwu]
    have hw_eq : w = (ωSequence.mk u').flatten := by
      have hfl : concatSeq u' = .inf (ωSequence.mk u').flatten :=
        concatSeq_eq_inf_flatten (ωSequence.mk u') hu'_ne
      rw [hwu'] at hfl
      exact WordLeOmega.inf.inj hfl
    have hfv' : concatSeq v' = .inf (ωSequence.mk v').flatten :=
      concatSeq_eq_inf_flatten (ωSequence.mk v') hv'_ne
    have hfv : concatSeq v = .inf (ωSequence.mk v').flatten := by
      rw [← concatSeq_groupSeq v hf_mono hf0, hfv']
    refine ⟨(ωSequence.mk v').flatten, hfv, ?_⟩
    rw [hw_eq] at hwL
    exact buchi_transfer_flatten na (fun k ↦ (huv' k).1)
      (fun k ↦ List.length_pos_iff.2 (hu'_ne k))
      (fun k ↦ List.length_pos_iff.2 (hv'_ne k)) hwL
  · obtain ⟨w, _, _⟩ := hu
    exact False.elim (hα ⟨w 0⟩)

private theorem isRegular_of_finiteIndex_omegaCongruence {α : Type} {L : ωLanguage α}
    {r : Setoid (List α)} (hfin : Finite (Quotient r)) (hcong : IsOmegaCongruence r L) :
    L.IsRegular := by
  by_cases hα : Nonempty α
  · have : Inhabited α := ⟨Classical.choice hα⟩
    let rc : _root_.Language.RightCongruence α :=
      { eq := r
        right_cov :=
          ⟨fun w u u' h ↦ (isConcatCongruence_iff_left_right r).1 hcong.1 u u' w h |>.1⟩ }
    let P : Quotient rc.eq × Quotient rc.eq → ωLanguage α :=
      fun p ↦ rc.eqvCls p.1 * (rc.eqvCls p.2)^ω
    have hreg : ∀ i, (P i).IsRegular := by
      rintro ⟨a, b⟩
      have ha : (rc.eqvCls a).IsRegular :=
        @Cslib.Language.IsRegular.congr_fin_index α rc hfin a
      have hb : (rc.eqvCls b).IsRegular :=
        @Cslib.Language.IsRegular.congr_fin_index α rc hfin b
      exact ωLanguage.IsRegular.hmul ha (ωLanguage.IsRegular.omegaPow hb)
    have hcov : ⨆ i, P i = ⊤ := by
      apply ωLanguage.mem_ext
      intro xs
      simp only [ωLanguage.mem_iSup, Prod.exists, ωLanguage.mem_top, iff_true]
      let color (t : Finset ℕ) : Quotient rc.eq :=
        if h : t.Nonempty then Quotient.mk rc.eq (xs.extract (t.min' h) (t.max' h))
        else Quotient.mk rc.eq []
      obtain ⟨b, ns, h_ns, h_color⟩ := infinite_graph_ramsey color
      let f : ℕ → ℕ := Nat.nth (· ∈ ns)
      have h_mono : StrictMono f := Nat.nth_strictMono h_ns
      have hf_mem : ∀ k, f k ∈ ns := fun k ↦ Nat.nth_mem_of_infinite h_ns k
      refine ⟨Quotient.mk rc.eq (xs.take (f 0)), b, ?_⟩
      change xs ∈ rc.eqvCls (Quotient.mk rc.eq (xs.take (f 0))) * (rc.eqvCls b)^ω
      rw [ωLanguage.mem_hmul]
      refine ⟨xs.take (f 0), Set.mem_singleton _, xs.drop (f 0), ?_, ?_⟩
      · rw [ωLanguage.mem_omegaPow]
        refine ⟨(xs.drop (f 0)).toSegs (fun k ↦ f k - f 0), ?_, ?_⟩
        · have hseg_mono : StrictMono (fun k ↦ f k - f 0) := by
            intro a b hab
            have h0a : f 0 ≤ f a := h_mono.monotone (Nat.zero_le a)
            have hfab : f a < f b := h_mono hab
            dsimp only; omega
          exact ωSequence.strictMono_flatten hseg_mono (by simp) (xs.drop (f 0))
        · intro k
          rw [_root_.Language.mem_sub_one]
          have h0k : f 0 ≤ f k := h_mono.monotone (Nat.zero_le k)
          have hkk : f k < f (k + 1) := h_mono (Nat.lt_succ_self k)
          have hpair : color {f k, f (k + 1)} = b := by
            apply h_color
            · rw [Finset.card_pair (ne_of_lt hkk)]
            · intro x hx
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl
              · exact hf_mem k
              · exact hf_mem (k + 1)
          have hne : ({f k, f (k + 1)} : Finset ℕ).Nonempty := Finset.insert_nonempty _ _
          have hmin : ({f k, f (k + 1)} : Finset ℕ).min' hne = f k := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (by simp)
            · apply Finset.le_min'
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> omega
          have hmax : ({f k, f (k + 1)} : Finset ℕ).max' hne = f (k + 1) := by
            apply le_antisymm
            · apply Finset.max'_le
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> omega
            · exact Finset.le_max' _ _ (by simp)
          have hseg : (xs.drop (f 0)).toSegs (fun j ↦ f j - f 0) k =
              xs.extract (f k) (f (k + 1)) := by
            simp only [ωSequence.toSegs_def, ωSequence.extract_drop]
            congr 1 <;> omega
          constructor
          · change Quotient.mk rc.eq ((xs.drop (f 0)).toSegs (fun j ↦ f j - f 0) k) = b
            rw [hseg, ← hpair]
            simp only [color, hne, ↓reduceDIte, hmin, hmax]
          · rw [hseg]
            intro hnil
            have hlen := congrArg List.length hnil
            simp only [ωSequence.extract_eq_drop_take, ωSequence.length_take,
              List.length_nil] at hlen
            omega
      · exact ωSequence.append_take_drop (f 0) xs
    have hsat : Set.Saturates (fun i ↦ (P i).toSet) L.toSet := by
      rintro ⟨a, b⟩ ⟨x, hxP, hxL⟩ y hyP
      change x ∈ rc.eqvCls a * (rc.eqvCls b)^ω at hxP
      change y ∈ rc.eqvCls a * (rc.eqvCls b)^ω at hyP
      rw [ωLanguage.mem_hmul] at hxP hyP
      obtain ⟨xl, hxl, xtail, hxtail, rfl⟩ := hxP
      obtain ⟨yl, hyl, ytail, hytail, rfl⟩ := hyP
      rw [ωLanguage.mem_omegaPow] at hxtail hytail
      obtain ⟨xls, rfl, hxls⟩ := hxtail
      obtain ⟨yls, rfl, hyls⟩ := hytail
      let u : ℕ → List α := fun k ↦ match k with | 0 => xl | k + 1 => xls k
      let v : ℕ → List α := fun k ↦ match k with | 0 => yl | k + 1 => yls k
      have huv : ∀ i, r.r (u i) (v i) := by
        intro i
        cases i with
        | zero =>
          exact Quotient.exact (show Quotient.mk rc.eq xl = Quotient.mk rc.eq yl from
            (Set.mem_singleton_iff.1 hxl).trans (Set.mem_singleton_iff.1 hyl).symm)
        | succ k =>
          have h1 := ((_root_.Language.mem_sub_one (xls k)).1 (hxls k)).1
          have h2 := ((_root_.Language.mem_sub_one (yls k)).1 (hyls k)).1
          exact Quotient.exact (show Quotient.mk rc.eq (xls k) = Quotient.mk rc.eq (yls k) from
            (Set.mem_singleton_iff.1 h1).trans (Set.mem_singleton_iff.1 h2).symm)
      have hcu : concatSeq u = .inf (xl ++ω xls.flatten) := by
        have hpre : u = prependWord xl (fun k ↦ xls k) := by
          funext k; cases k <;> simp [u]
        rw [hpre]
        have hfl : concatSeq (fun k ↦ xls k) = .inf xls.flatten :=
          concatSeq_eq_inf_flatten xls
            (fun k ↦ ((_root_.Language.mem_sub_one (xls k)).1 (hxls k)).2)
        exact concatSeq_prependWord_inf xl hfl
      have hcv : concatSeq v = .inf (yl ++ω yls.flatten) := by
        have hpre : v = prependWord yl (fun k ↦ yls k) := by
          funext k; cases k <;> simp [v]
        rw [hpre]
        have hfl : concatSeq (fun k ↦ yls k) = .inf yls.flatten :=
          concatSeq_eq_inf_flatten yls
            (fun k ↦ ((_root_.Language.mem_sub_one (yls k)).1 (hyls k)).2)
        exact concatSeq_prependWord_inf yl hfl
      have hcuL : concatInL L u := (concatInL_iff).2 ⟨xl ++ω xls.flatten, hcu, hxL⟩
      obtain ⟨w', hw', hw'L⟩ := (concatInL_iff).1 ((hcong.2 u v huv).1 hcuL)
      rw [hcv] at hw'
      cases WordLeOmega.inf.inj hw'
      exact hw'L
    exact ωLanguage.IsRegular.fin_cover_saturates hsat hcov hreg
  · have hbot : L = ⊥ := by
      apply ωLanguage.mem_ext
      intro w
      exact False.elim (hα ⟨w 0⟩)
    rw [hbot]
    exact ωLanguage.IsRegular.bot

/-- **Theorem 3.1 (`thm:omega-congruence`, Perrin–Pin Theorem 7.5)**: an `ω`-language `L ⊆ α^ω` is
`ω`-regular if and only if there exists a finite-index `ω`-congruence recognizing `L`. -/
theorem isRegular_iff_exists_finiteIndex_omegaCongruence {α : Type} (L : ωLanguage α) :
    L.IsRegular ↔ ∃ r : Setoid (List α), Finite (Quotient r) ∧ IsOmegaCongruence r L := by
  constructor
  · rintro ⟨State, hfin, na, rfl⟩
    exact ⟨refinedBuchiSetoid na, refinedBuchiSetoid_finite na,
      refinedBuchiSetoid_isConcatCongruence na, refinedBuchiSetoid_recognizes na⟩
  · rintro ⟨r, hfin, hcong⟩
    exact isRegular_of_finiteIndex_omegaCongruence hfin hcong

/-! ### Lemma 3.2 (`lem:congruence`) -/

private def mergeClasses {α : Type} (r : Setoid (List α)) (a b : List α) : Setoid (List α) where
  r x y := r.r x y ∨ ((r.r x a ∨ r.r x b) ∧ (r.r y a ∨ r.r y b))
  iseqv :=
    { refl := fun x ↦ Or.inl (r.refl x)
      symm := by
        rintro x y (h | ⟨hx, hy⟩)
        · exact Or.inl (r.symm h)
        · exact Or.inr ⟨hy, hx⟩
      trans := by
        rintro x y z (hxy | ⟨hx, hy⟩) (hyz | ⟨hy', hz⟩)
        · exact Or.inl (r.trans hxy hyz)
        · refine Or.inr ⟨?_, hz⟩
          rcases hy' with hya | hyb
          · exact Or.inl (r.trans hxy hya)
          · exact Or.inr (r.trans hxy hyb)
        · refine Or.inr ⟨hx, ?_⟩
          rcases hy with hya | hyb
          · exact Or.inl (r.trans (r.symm hyz) hya)
          · exact Or.inr (r.trans (r.symm hyz) hyb)
        · exact Or.inr ⟨hx, hz⟩ }

private theorem card_quotient_mergeClasses_lt {α : Type} {r : Setoid (List α)}
    (hfin : Finite (Quotient r)) {a b : List α} (hne : ¬ r.r a b) :
    Nat.card (Quotient (mergeClasses r a b)) < Nat.card (Quotient r) := by
  have : Fintype (Quotient r) := Fintype.ofFinite (Quotient r)
  let q : Quotient r → Quotient (mergeClasses r a b) :=
    Quotient.lift (fun x ↦ Quotient.mk (mergeClasses r a b) x)
      (fun x y h ↦ Quotient.sound (Or.inl h))
  have hsurj : Function.Surjective q := by
    intro z
    refine Quotient.inductionOn z fun x ↦ ⟨Quotient.mk r x, rfl⟩
  have hfin' : Finite (Quotient (mergeClasses r a b)) := Finite.of_surjective q hsurj
  have : Fintype (Quotient (mergeClasses r a b)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hnotinj : ¬ Function.Injective q := by
    intro hinj
    have hqab : q (Quotient.mk r a) = q (Quotient.mk r b) := by
      change Quotient.mk (mergeClasses r a b) a = Quotient.mk (mergeClasses r a b) b
      exact Quotient.sound (Or.inr ⟨Or.inl (r.refl a), Or.inr (r.refl b)⟩)
    exact hne (Quotient.exact (hinj hqab))
  have hle : Fintype.card (Quotient (mergeClasses r a b)) ≤ Fintype.card (Quotient r) :=
    Fintype.card_le_of_surjective q hsurj
  have hneq : Fintype.card (Quotient (mergeClasses r a b)) ≠ Fintype.card (Quotient r) := by
    intro heq
    exact hnotinj ((Fintype.bijective_iff_surjective_and_card q).2 ⟨hsurj, heq.symm⟩).1
  omega

private theorem recognizes_merge_right {α : Type} {L : ωLanguage α} {r : Setoid (List α)}
    (hrec : RecognizesOmegaLang r L) {u u' w : List α} (hu : r.r u u') :
    RecognizesOmegaLang (mergeClasses r (u ++ w) (u' ++ w)) L := by
  classical
  intro x y hxy
  let norm (s : ℕ → List α) : ℕ → List α := fun i ↦
    if r.r (s i) (u ++ w) then u ++ w
    else if r.r (s i) (u' ++ w) then u' ++ w
    else s i
  have hnorm_r (s : ℕ → List α) (i : ℕ) : r.r (s i) (norm s i) := by
    dsimp only [norm]
    split_ifs with h1 h2
    · exact h1
    · exact h2
    · exact r.refl (s i)
  have hx1 : concatInL L x ↔ concatInL L (norm x) := hrec x (norm x) (hnorm_r x)
  have hy1 : concatInL L y ↔ concatInL L (norm y) := hrec y (norm y) (hnorm_r y)
  let splitSeq (s : ℕ → List α) : ℕ → List α := fun j ↦
    let i := j / 2
    if j % 2 = 0 then
      if r.r (s i) (u ++ w) then u
      else if r.r (s i) (u' ++ w) then u'
      else s i
    else
      if r.r (s i) (u ++ w) ∨ r.r (s i) (u' ++ w) then w else []
  have hgroup (s : ℕ → List α) : groupSeq (splitSeq s) (fun i ↦ 2 * i) = norm s := by
    funext i
    have hlen : 2 * (i + 1) - 2 * i = 2 := by omega
    simp only [groupSeq_apply, hlen, List.range'_succ, List.range'_zero, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    have hd0 : 2 * i / 2 = i := by omega
    have hm0 : 2 * i % 2 = 0 := by omega
    have hd1 : (2 * i + 1) / 2 = i := by omega
    have hm1 : (2 * i + 1) % 2 = 1 := by omega
    dsimp only [splitSeq, norm]
    simp only [hd0, hm0, hd1, hm1, ↓reduceIte, one_ne_zero]
    by_cases h1 : r.r (s i) (u ++ w)
    · simp [h1]
    · by_cases h2 : r.r (s i) (u' ++ w)
      · simp [h1, h2]
      · simp [h1, h2]
  have hmono : StrictMono (fun i : ℕ ↦ 2 * i) := fun a b hab ↦ by dsimp only; omega
  have hsplit_x : concatInL L (splitSeq x) ↔ concatInL L (norm x) := by
    rw [← hgroup x]
    exact (concatInL_groupSeq L (splitSeq x) hmono rfl).symm
  have hsplit_y : concatInL L (splitSeq y) ↔ concatInL L (norm y) := by
    rw [← hgroup y]
    exact (concatInL_groupSeq L (splitSeq y) hmono rfl).symm
  have hsplit_eq : ∀ j, r.r (splitSeq x j) (splitSeq y j) := by
    intro j
    set i := j / 2
    have hi := hxy i
    dsimp only [splitSeq]
    by_cases hmod : j % 2 = 0
    · simp only [hmod, ↓reduceIte]
      have hfst : ∀ a b : List α, (mergeClasses r (u ++ w) (u' ++ w)).r a b →
          r.r (if r.r a (u ++ w) then u else if r.r a (u' ++ w) then u' else a)
              (if r.r b (u ++ w) then u else if r.r b (u' ++ w) then u' else b) := by
        intro a b hab
        by_cases ha1 : r.r a (u ++ w)
        · simp only [ha1, ↓reduceIte]
          by_cases hb1 : r.r b (u ++ w)
          · simp only [hb1, ↓reduceIte]; exact r.refl u
          · by_cases hb2 : r.r b (u' ++ w)
            · simp only [hb1, hb2, ↓reduceIte]; exact hu
            · rcases hab with hreq | ⟨_, hbm⟩
              · exact False.elim (hb1 (r.trans (r.symm hreq) ha1))
              · exact False.elim (hbm.elim hb1 hb2)
        · by_cases ha2 : r.r a (u' ++ w)
          · simp only [ha1, ha2, ↓reduceIte]
            by_cases hb1 : r.r b (u ++ w)
            · simp only [hb1, ↓reduceIte]; exact r.symm hu
            · by_cases hb2 : r.r b (u' ++ w)
              · simp only [hb1, hb2, ↓reduceIte]; exact r.refl u'
              · rcases hab with hreq | ⟨_, hbm⟩
                · exact False.elim (hb2 (r.trans (r.symm hreq) ha2))
                · exact False.elim (hbm.elim hb1 hb2)
          · simp only [ha1, ha2, ↓reduceIte]
            rcases hab with hreq | ⟨ham, _⟩
            · have hb1 : ¬ r.r b (u ++ w) := fun hb ↦ ha1 (r.trans hreq hb)
              have hb2 : ¬ r.r b (u' ++ w) := fun hb ↦ ha2 (r.trans hreq hb)
              simp only [hb1, hb2, ↓reduceIte]; exact hreq
            · exact False.elim (ham.elim ha1 ha2)
      exact hfst (x i) (y i) hi
    · simp only [hmod, ↓reduceIte]
      have hiff : (r.r (x i) (u ++ w) ∨ r.r (x i) (u' ++ w)) ↔
          (r.r (y i) (u ++ w) ∨ r.r (y i) (u' ++ w)) := by
        rcases hi with hreq | ⟨hxm, hym⟩
        · constructor
          · rintro (h | h)
            · exact Or.inl (r.trans (r.symm hreq) h)
            · exact Or.inr (r.trans (r.symm hreq) h)
          · rintro (h | h)
            · exact Or.inl (r.trans hreq h)
            · exact Or.inr (r.trans hreq h)
        · exact ⟨fun _ ↦ hym, fun _ ↦ hxm⟩
      by_cases hxmem : r.r (x i) (u ++ w) ∨ r.r (x i) (u' ++ w)
      · have hymem := hiff.1 hxmem
        change r.r (if r.r (x i) (u ++ w) ∨ r.r (x i) (u' ++ w) then w else [])
          (if r.r (y i) (u ++ w) ∨ r.r (y i) (u' ++ w) then w else [])
        simp only [hxmem, hymem, ↓reduceIte]
        exact r.refl w
      · have hymem : ¬ (r.r (y i) (u ++ w) ∨ r.r (y i) (u' ++ w)) := fun h ↦ hxmem (hiff.2 h)
        change r.r (if r.r (x i) (u ++ w) ∨ r.r (x i) (u' ++ w) then w else [])
          (if r.r (y i) (u ++ w) ∨ r.r (y i) (u' ++ w) then w else [])
        simp only [hxmem, hymem, ↓reduceIte]
        exact r.refl []
  exact hx1.trans (hsplit_x.symm.trans ((hrec _ _ hsplit_eq).trans (hsplit_y.trans hy1.symm)))

private theorem recognizes_merge_left {α : Type} {L : ωLanguage α} {r : Setoid (List α)}
    (hrec : RecognizesOmegaLang r L) {u u' w : List α} (hu : r.r u u') :
    RecognizesOmegaLang (mergeClasses r (w ++ u) (w ++ u')) L := by
  classical
  intro x y hxy
  let norm (s : ℕ → List α) : ℕ → List α := fun i ↦
    if r.r (s i) (w ++ u) then w ++ u
    else if r.r (s i) (w ++ u') then w ++ u'
    else s i
  have hnorm_r (s : ℕ → List α) (i : ℕ) : r.r (s i) (norm s i) := by
    dsimp only [norm]
    split_ifs with h1 h2
    · exact h1
    · exact h2
    · exact r.refl (s i)
  have hx1 : concatInL L x ↔ concatInL L (norm x) := hrec x (norm x) (hnorm_r x)
  have hy1 : concatInL L y ↔ concatInL L (norm y) := hrec y (norm y) (hnorm_r y)
  let splitSeq (s : ℕ → List α) : ℕ → List α := fun j ↦
    let i := j / 2
    if j % 2 = 0 then
      if r.r (s i) (w ++ u) ∨ r.r (s i) (w ++ u') then w else []
    else
      if r.r (s i) (w ++ u) then u
      else if r.r (s i) (w ++ u') then u'
      else s i
  have hgroup (s : ℕ → List α) : groupSeq (splitSeq s) (fun i ↦ 2 * i) = norm s := by
    funext i
    have hlen : 2 * (i + 1) - 2 * i = 2 := by omega
    simp only [groupSeq_apply, hlen, List.range'_succ, List.range'_zero, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    have hd0 : 2 * i / 2 = i := by omega
    have hm0 : 2 * i % 2 = 0 := by omega
    have hd1 : (2 * i + 1) / 2 = i := by omega
    have hm1 : (2 * i + 1) % 2 = 1 := by omega
    dsimp only [splitSeq, norm]
    simp only [hd0, hm0, hd1, hm1, ↓reduceIte, one_ne_zero]
    by_cases h1 : r.r (s i) (w ++ u)
    · simp [h1]
    · by_cases h2 : r.r (s i) (w ++ u')
      · simp [h1, h2]
      · simp [h1, h2]
  have hmono : StrictMono (fun i : ℕ ↦ 2 * i) := fun a b hab ↦ by dsimp only; omega
  have hsplit_x : concatInL L (splitSeq x) ↔ concatInL L (norm x) := by
    rw [← hgroup x]
    exact (concatInL_groupSeq L (splitSeq x) hmono rfl).symm
  have hsplit_y : concatInL L (splitSeq y) ↔ concatInL L (norm y) := by
    rw [← hgroup y]
    exact (concatInL_groupSeq L (splitSeq y) hmono rfl).symm
  have hsplit_eq : ∀ j, r.r (splitSeq x j) (splitSeq y j) := by
    intro j
    set i := j / 2
    have hi := hxy i
    dsimp only [splitSeq]
    by_cases hmod : j % 2 = 0
    · simp only [hmod, ↓reduceIte]
      have hiff : (r.r (x i) (w ++ u) ∨ r.r (x i) (w ++ u')) ↔
          (r.r (y i) (w ++ u) ∨ r.r (y i) (w ++ u')) := by
        rcases hi with hreq | ⟨hxm, hym⟩
        · constructor
          · rintro (h | h)
            · exact Or.inl (r.trans (r.symm hreq) h)
            · exact Or.inr (r.trans (r.symm hreq) h)
          · rintro (h | h)
            · exact Or.inl (r.trans hreq h)
            · exact Or.inr (r.trans hreq h)
        · exact ⟨fun _ ↦ hym, fun _ ↦ hxm⟩
      by_cases hxmem : r.r (x i) (w ++ u) ∨ r.r (x i) (w ++ u')
      · have hymem := hiff.1 hxmem
        change r.r (if r.r (x i) (w ++ u) ∨ r.r (x i) (w ++ u') then w else [])
          (if r.r (y i) (w ++ u) ∨ r.r (y i) (w ++ u') then w else [])
        simp only [hxmem, hymem, ↓reduceIte]
        exact r.refl w
      · have hymem : ¬ (r.r (y i) (w ++ u) ∨ r.r (y i) (w ++ u')) := fun h ↦ hxmem (hiff.2 h)
        change r.r (if r.r (x i) (w ++ u) ∨ r.r (x i) (w ++ u') then w else [])
          (if r.r (y i) (w ++ u) ∨ r.r (y i) (w ++ u') then w else [])
        simp only [hxmem, hymem, ↓reduceIte]
        exact r.refl []
    · simp only [hmod, ↓reduceIte]
      have hsnd : ∀ a b : List α, (mergeClasses r (w ++ u) (w ++ u')).r a b →
          r.r (if r.r a (w ++ u) then u else if r.r a (w ++ u') then u' else a)
              (if r.r b (w ++ u) then u else if r.r b (w ++ u') then u' else b) := by
        intro a b hab
        by_cases ha1 : r.r a (w ++ u)
        · simp only [ha1, ↓reduceIte]
          by_cases hb1 : r.r b (w ++ u)
          · simp only [hb1, ↓reduceIte]; exact r.refl u
          · by_cases hb2 : r.r b (w ++ u')
            · simp only [hb1, hb2, ↓reduceIte]; exact hu
            · rcases hab with hreq | ⟨_, hbm⟩
              · exact False.elim (hb1 (r.trans (r.symm hreq) ha1))
              · exact False.elim (hbm.elim hb1 hb2)
        · by_cases ha2 : r.r a (w ++ u')
          · simp only [ha1, ha2, ↓reduceIte]
            by_cases hb1 : r.r b (w ++ u)
            · simp only [hb1, ↓reduceIte]; exact r.symm hu
            · by_cases hb2 : r.r b (w ++ u')
              · simp only [hb1, hb2, ↓reduceIte]; exact r.refl u'
              · rcases hab with hreq | ⟨_, hbm⟩
                · exact False.elim (hb2 (r.trans (r.symm hreq) ha2))
                · exact False.elim (hbm.elim hb1 hb2)
          · simp only [ha1, ha2, ↓reduceIte]
            rcases hab with hreq | ⟨ham, _⟩
            · have hb1 : ¬ r.r b (w ++ u) := fun hb ↦ ha1 (r.trans hreq hb)
              have hb2 : ¬ r.r b (w ++ u') := fun hb ↦ ha2 (r.trans hreq hb)
              simp only [hb1, hb2, ↓reduceIte]; exact hreq
            · exact False.elim (ham.elim ha1 ha2)
      exact hsnd (x i) (y i) hi
  exact hx1.trans (hsplit_x.symm.trans ((hrec _ _ hsplit_eq).trans (hsplit_y.trans hy1.symm)))

/-- **Lemma 3.2 (`lem:congruence`)**: any finite-index equivalence relation satisfying the
infinite-concatenation recognition condition (2) can be coarsened to a finite-index `ω`-congruence
satisfying both (1) and (2). -/
theorem exists_omegaCongruence_of_recognizes {α : Type} {L : ωLanguage α}
    {r : Setoid (List α)} (hfin : Finite (Quotient r)) (hrec : RecognizesOmegaLang r L) :
    ∃ r' : Setoid (List α), Finite (Quotient r') ∧ IsOmegaCongruence r' L := by
  suffices hstrong : ∀ n : ℕ, ∀ r : Setoid (List α),
      Finite (Quotient r) → Nat.card (Quotient r) = n → RecognizesOmegaLang r L →
      ∃ r' : Setoid (List α), Finite (Quotient r') ∧ IsOmegaCongruence r' L by
    exact hstrong (Nat.card (Quotient r)) r hfin rfl hrec
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r hfin hcard hrec
    by_cases hcong : IsConcatCongruence r
    · exact ⟨r, hfin, hcong, hrec⟩
    · rw [isConcatCongruence_iff_left_right] at hcong
      push Not at hcong
      obtain ⟨u, u', w, hu, hviol⟩ := hcong
      by_cases hright : r.r (u ++ w) (u' ++ w)
      · have hleft : ¬ r.r (w ++ u) (w ++ u') := hviol hright
        let r₁ := mergeClasses r (w ++ u) (w ++ u')
        have hlt : Nat.card (Quotient r₁) < n := by
          rw [← hcard]
          exact card_quotient_mergeClasses_lt hfin hleft
        have hfin₁ : Finite (Quotient r₁) := by
          refine Finite.of_surjective
            (Quotient.lift (Quotient.mk r₁) (fun _ _ h ↦ Quotient.sound (Or.inl h))) ?_
          intro z
          exact Quotient.inductionOn z fun x ↦ ⟨Quotient.mk r x, rfl⟩
        exact ih _ hlt r₁ hfin₁ rfl (recognizes_merge_left hrec hu)
      · let r₁ := mergeClasses r (u ++ w) (u' ++ w)
        have hlt : Nat.card (Quotient r₁) < n := by
          rw [← hcard]
          exact card_quotient_mergeClasses_lt hfin hright
        have hfin₁ : Finite (Quotient r₁) := by
          refine Finite.of_surjective
            (Quotient.lift (Quotient.mk r₁) (fun _ _ h ↦ Quotient.sound (Or.inl h))) ?_
          intro z
          exact Quotient.inductionOn z fun x ↦ ⟨Quotient.mk r x, rfl⟩
        exact ih _ hlt r₁ hfin₁ rfl (recognizes_merge_right hrec hu)

/-- Corollary combining Theorem 3.1 and Lemma 3.2: an `ω`-language `L` is `ω`-regular iff it is
recognized by some finite-index equivalence relation (without assuming concatenation congruence). -/
theorem isRegular_iff_exists_finiteIndex_recognizes {α : Type} (L : ωLanguage α) :
    L.IsRegular ↔ ∃ r : Setoid (List α), Finite (Quotient r) ∧ RecognizesOmegaLang r L := by
  constructor
  · intro h
    obtain ⟨r, hfin, _, hrec⟩ := (isRegular_iff_exists_finiteIndex_omegaCongruence L).1 h
    exact ⟨r, hfin, hrec⟩
  · rintro ⟨r, hfin, hrec⟩
    exact (isRegular_iff_exists_finiteIndex_omegaCongruence L).2
      (exists_omegaCongruence_of_recognizes hfin hrec)

/-! ### Section 3 counterexamples: right congruence and Arnold congruence -/

/-- The prefix-independent prime-period `ω`-language
`{w (a^n b)^ω | w ∈ {a, b}*, n prime}` (`main.tex` Section 3). -/
def primePeriodicLang : ωLanguage Bool :=
  {u : ωSequence Bool | ∃ (w : List Bool) (n : ℕ), Nat.Prime n ∧
    u = w ++ω (ωSequence.const (List.replicate n true ++ [false])).flatten}

private theorem flatten_const_get {α : Type} [Inhabited α] (blk : List α) (hpos : 0 < blk.length)
    (i : ℕ) :
    (ωSequence.const blk).flatten i = blk[i % blk.length]'(Nat.mod_lt _ hpos) := by
  have hdiv : blk.length * (i / blk.length) + i % blk.length = i := Nat.div_add_mod i blk.length
  have hcl : (ωSequence.const blk).cumLen (i / blk.length) = (i / blk.length) * blk.length := by
    induction (i / blk.length) with
    | zero => simp
    | succ k ih => rw [ωSequence.cumLen_succ, ih]; simp [Nat.add_mul]
  have hget := ωSequence.flatten_get_add (ωSequence.const blk)
    (n := i / blk.length) (k := i % blk.length) (Nat.mod_lt _ hpos) (fun _ ↦ hpos)
  rw [hcl, show i / blk.length * blk.length + i % blk.length = i by
    rw [Nat.mul_comm]; exact hdiv] at hget
  exact hget

/-- `primePeriodicLang` is prefix-independent. -/
theorem prepend_mem_primePeriodicLang_iff (p : List Bool) (u : ωSequence Bool) :
    p ++ω u ∈ primePeriodicLang ↔ u ∈ primePeriodicLang := by
  constructor
  · rintro ⟨w, n, hprime, hwu⟩
    let blk := List.replicate n true ++ [false]
    have hblk_ne : blk ≠ [] := by simp [blk]
    have hblk_pos : 0 < blk.length := List.length_pos_iff.2 hblk_ne
    have hflat_get := flatten_const_get blk hblk_pos
    by_cases hp : p.length ≤ w.length
    · refine ⟨w.drop p.length, n, hprime, ?_⟩
      ext i
      have h1 := congrArg (fun s : ωSequence Bool ↦ s (p.length + i)) hwu
      simp only [ωSequence.get_append_right] at h1
      rw [h1]
      by_cases hi : p.length + i < w.length
      · have hi' : i < (w.drop p.length).length := by simp; omega
        rw [ωSequence.get_append_left (p.length + i) w _ hi,
          ωSequence.get_append_left i (w.drop p.length) _ hi']
        simp
      · have hi' : (w.drop p.length).length ≤ i := by simp; omega
        rw [ωSequence.get_append_right' (le_of_not_gt hi),
          ωSequence.get_append_right' hi']
        congr 1
        simp; omega
    · let r := (p.length - w.length) % blk.length
      let pref := blk.drop r
      refine ⟨pref, n, hprime, ?_⟩
      ext i
      have h1 := congrArg (fun s : ωSequence Bool ↦ s (p.length + i)) hwu
      simp only [ωSequence.get_append_right] at h1
      have hge : w.length ≤ p.length + i := by omega
      rw [ωSequence.get_append_right' hge, hflat_get] at h1
      rw [h1]
      by_cases hi : i < pref.length
      · rw [ωSequence.get_append_left i pref _ hi]
        have hrlt : r < blk.length := Nat.mod_lt _ hblk_pos
        have hmod : (p.length + i - w.length) % blk.length = r + i := by
          have hsum : p.length + i - w.length = (p.length - w.length) + i := by omega
          rw [hsum, Nat.add_mod]
          have hri : r + i < blk.length := by
            have : pref.length = blk.length - r := List.length_drop
            omega
          have hri' : r + i % blk.length = r + i := by
            rw [Nat.mod_eq_of_lt (by omega)]
          rw [hri', Nat.mod_eq_of_lt hri]
        simp only [pref, List.getElem_drop]
        congr 1
      · rw [ωSequence.get_append_right' (le_of_not_gt hi), hflat_get]
        have hrlt : r < blk.length := Nat.mod_lt _ hblk_pos
        have hplen : pref.length = blk.length - r := List.length_drop
        have hmod : (p.length + i - w.length) % blk.length = (i - pref.length) % blk.length := by
          have hsub : p.length + i - w.length =
              (p.length - w.length) + pref.length + (i - pref.length) := by omega
          have hdiv : ((p.length - w.length) + pref.length) % blk.length = 0 := by
            rw [Nat.add_mod, hplen]
            by_cases hr0 : r = 0
            · have hr0' : (p.length - w.length) % blk.length = 0 := hr0
              rw [hr0', hr0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.zero_mod]
            · have h1' : (blk.length - r) % blk.length = blk.length - r :=
                Nat.mod_eq_of_lt (by omega)
              rw [h1', show (p.length - w.length) % blk.length = r from rfl,
                show r + (blk.length - r) = blk.length by omega, Nat.mod_self]
          rw [hsub, Nat.add_mod, hdiv, zero_add, Nat.mod_mod]
        congr 1
  · rintro ⟨w, n, hprime, rfl⟩
    refine ⟨p ++ w, n, hprime, ?_⟩
    exact (ωSequence.append_append_ωSequence p w _).symm

/-- `primePeriodicLang` has a right congruence of index 1 (`Subsingleton`). -/
theorem subsingleton_quotient_omegaRightCongruence_primePeriodicLang :
    Subsingleton (Quotient (omegaRightCongruence primePeriodicLang)) := by
  refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun u v ↦ Quotient.sound fun w ↦ ?_⟩
  rw [prepend_mem_primePeriodicLang_iff, prepend_mem_primePeriodicLang_iff]

/-- `primePeriodicLang` is not `ω`-regular (`main.tex` Section 3). -/
theorem not_isRegular_primePeriodicLang : ¬ primePeriodicLang.IsRegular := by
  intro hreg
  obtain ⟨r, hfin, hcong⟩ := (isRegular_iff_exists_finiteIndex_omegaCongruence _).1 hreg
  have hpi : ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧
      r.r (List.replicate p₁ true ++ [false]) (List.replicate p₂ true ++ [false]) := by
    have hinf : {p : ℕ | Nat.Prime p}.Infinite :=
      Set.infinite_of_forall_exists_gt fun n ↦ by
        obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (n + 1)
        exact ⟨p, hpr, by omega⟩
    obtain ⟨c, t, ht_inf, ht_sub, ht_eq⟩ := infinite_pigeonhole_principle
      (fun p : ℕ ↦ Quotient.mk r (List.replicate p true ++ [false])) hinf
    obtain ⟨p₁, hp₁⟩ := ht_inf.nonempty
    obtain ⟨p₂, hp₂, hne⟩ := (ht_inf.sdiff (Set.finite_singleton p₁)).nonempty
    have hne' : p₂ ≠ p₁ := by simpa using hne
    have hq : r.r (List.replicate p₁ true ++ [false]) (List.replicate p₂ true ++ [false]) :=
      Quotient.exact ((ht_eq p₁ hp₁).trans (ht_eq p₂ hp₂).symm)
    rcases lt_or_gt_of_ne hne'.symm with hlt | hgt
    · exact ⟨p₁, p₂, ht_sub hp₁, ht_sub hp₂, hlt, hq⟩
    · exact ⟨p₂, p₁, ht_sub hp₂, ht_sub hp₁, hgt, r.symm hq⟩
  obtain ⟨p₁, p₂, hp₁, hp₂, hlt, hr⟩ := hpi
  let b₁ := List.replicate p₁ true ++ [false]
  let b₂ := List.replicate p₂ true ++ [false]
  let u : ℕ → List Bool := fun _ ↦ b₁
  let v : ℕ → List Bool := fun k ↦ if k % 2 = 0 then b₁ else b₂
  have huv : ∀ k, r.r (u k) (v k) := by
    intro k
    dsimp only [u, v]
    split_ifs
    · exact r.refl b₁
    · exact hr
  have huL : concatInL primePeriodicLang u :=
    (concatInL_iff).2 ⟨(ωSequence.const b₁).flatten,
      concatSeq_eq_inf_flatten (ωSequence.const b₁) (by simp [b₁]),
      ⟨[], p₁, hp₁, by simp [b₁]⟩⟩
  obtain ⟨w, hvw, ⟨pref, q, hq, hweq⟩⟩ := (concatInL_iff).1 ((hcong.2 u v huv).1 huL)
  have hfl_v : w = (ωSequence.mk v).flatten := by
    have hv_ne : ∀ k, v k ≠ [] := by
      intro k; dsimp only [v]; split_ifs <;> simp [b₁, b₂]
    have hcv : concatSeq v = .inf (ωSequence.mk v).flatten :=
      concatSeq_eq_inf_flatten (ωSequence.mk v) hv_ne
    rw [hvw] at hcv
    exact WordLeOmega.inf.inj hcv
  have hv_pos : ∀ k, 0 < (v k).length := by
    intro k; dsimp only [v]; split_ifs <;> simp [b₁, b₂]
  have hv_cumLen_ge : ∀ k, k ≤ (ωSequence.mk v).cumLen k :=
    (ωSequence.cumLen_strictMono hv_pos).id_le
  let bq := List.replicate q true ++ [false]
  have hbq_pos : 0 < bq.length := by simp [bq]
  have hflat_bq : ∀ i : ℕ, (ωSequence.const bq).flatten i = false ↔ i % (q + 1) = q := by
    intro i
    rw [flatten_const_get bq hbq_pos i]
    simp only [bq]
    by_cases hltq : i % (q + 1) < q
    · have hget' :
          (List.replicate q true ++ [false])[i % (List.replicate q true ++ [false]).length]'
            (Nat.mod_lt _ hbq_pos) = true := by
        rw [List.getElem_append_left (by simp [hltq])]
        simp
      rw [hget']; simp; omega
    · have hmodlt : i % (q + 1) < q + 1 := Nat.mod_lt _ (by omega)
      have heqq : i % (q + 1) = q := by omega
      have hget' :
          (List.replicate q true ++ [false])[i % (List.replicate q true ++ [false]).length]'
            (Nat.mod_lt _ hbq_pos) = false := by
        rw [List.getElem_append_right (by simp [heqq])]
        simp [heqq]
      rw [hget']; simp [heqq]
  -- Pick `k` sufficiently large so `cumLen (2*k) ≥ pref.length`.
  let k := pref.length + 1
  have h2k_ge : pref.length ≤ (ωSequence.mk v).cumLen (2 * k) := by
    have := hv_cumLen_ge (2 * k); omega
  -- In block `2*k` (`v (2*k) = b₁`), the false is at `pos₁ = cumLen (2*k) + p₁`.
  -- In block `2*k+1` (`v (2*k+1) = b₂`), the false is at `pos₂ = cumLen (2*k+1) + p₂`.
  -- In block `2*k+2` (`v (2*k+2) = b₁`), the false is at `pos₃ = cumLen (2*k+2) + p₁`.
  have hv_block_get : ∀ m (j : ℕ) (hj : j < (v m).length),
      w ((ωSequence.mk v).cumLen m + j) = (v m)[j]'hj := by
    intro m j hj
    rw [hfl_v]
    exact ωSequence.flatten_get_add (ωSequence.mk v) hj hv_pos
  have hv_even (m : ℕ) : v (2 * m) = b₁ := by simp [v]
  have hv_odd (m : ℕ) : v (2 * m + 1) = b₂ := by simp [v]
  have hlen1 : b₁.length = p₁ + 1 := by simp [b₁]
  have hlen2 : b₂.length = p₂ + 1 := by simp [b₂]
  have hpos1_f : w ((ωSequence.mk v).cumLen (2 * k) + p₁) = false := by
    have hj : p₁ < (v (2 * k)).length := by rw [hv_even, hlen1]; omega
    rw [hv_block_get (2 * k) p₁ hj]
    simp [hv_even, b₁]
  have hpos2_f : w ((ωSequence.mk v).cumLen (2 * k + 1) + p₂) = false := by
    have hj : p₂ < (v (2 * k + 1)).length := by rw [hv_odd, hlen2]; omega
    rw [hv_block_get (2 * k + 1) p₂ hj]
    simp [hv_odd, b₂]
  have hpos3_f : w ((ωSequence.mk v).cumLen (2 * k + 2) + p₁) = false := by
    have hj : p₁ < (v (2 * k + 2)).length := by
      have : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [this, hv_even, hlen1]; omega
    rw [hv_block_get (2 * k + 2) p₁ hj]
    have : 2 * k + 2 = 2 * (k + 1) := by omega
    simp [this, hv_even, b₁]
  -- Every position strictly between `pos₁` and `pos₂` is `true`, and between `pos₂` and `pos₃` is
  -- `true`.
  have hgap2 : ∀ j < p₂, w ((ωSequence.mk v).cumLen (2 * k + 1) + j) = true := by
    intro j hj
    have hj' : j < (v (2 * k + 1)).length := by rw [hv_odd, hlen2]; omega
    rw [hv_block_get (2 * k + 1) j hj']
    simp [hv_odd, b₂, List.getElem_append_left, hj]
  have hgap3 : ∀ j < p₁, w ((ωSequence.mk v).cumLen (2 * k + 2) + j) = true := by
    intro j hj
    have h22 : 2 * k + 2 = 2 * (k + 1) := by omega
    have hj' : j < (v (2 * k + 2)).length := by rw [h22, hv_even, hlen1]; omega
    rw [hv_block_get (2 * k + 2) j hj']
    simp [h22, hv_even, b₁, List.getElem_append_left, hj]
  -- Translate into modulo `q + 1`: `pos₁ - pref.length ≡ q`, `pos₂ - pref.length ≡ q`, `pos₃ -
  -- pref.length ≡ q`.
  have hmod_of_false : ∀ pos, pref.length ≤ pos → w pos = false →
      (pos - pref.length) % (q + 1) = q := by
    intro pos hge hf
    rw [hweq, ωSequence.get_append_right' hge] at hf
    exact (hflat_bq (pos - pref.length)).1 hf
  have hcl1 : (ωSequence.mk v).cumLen (2 * k + 1) = (ωSequence.mk v).cumLen (2 * k) + (p₁ + 1) := by
    rw [ωSequence.cumLen_succ]; simp [hv_even, hlen1]
  have hcl2 : (ωSequence.mk v).cumLen (2 * k + 2) =
      (ωSequence.mk v).cumLen (2 * k + 1) + (p₂ + 1) := by
    rw [ωSequence.cumLen_succ]; simp [hv_odd, hlen2]
  have hm1 := hmod_of_false ((ωSequence.mk v).cumLen (2 * k) + p₁) (by omega) hpos1_f
  have hm2 := hmod_of_false ((ωSequence.mk v).cumLen (2 * k + 1) + p₂) (by omega) hpos2_f
  have hm3 := hmod_of_false ((ωSequence.mk v).cumLen (2 * k + 2) + p₁) (by omega) hpos3_f
  -- `pos₂ - pos₁ = p₂ + 1` and `pos₃ - pos₂ = p₁ + 1`.
  -- If `q < p₂`, then `pos₁ + (q + 1)` lies strictly inside `gap2` and must be `false`,
  -- contradiction!
  have hq_ge_p2 : p₂ ≤ q := by
    by_contra hltq
    push Not at hltq
    have hidx : (ωSequence.mk v).cumLen (2 * k + 1) + q =
        (ωSequence.mk v).cumLen (2 * k) + p₁ + (q + 1) := by omega
    have hf : w ((ωSequence.mk v).cumLen (2 * k + 1) + q) = false := by
      rw [hweq, ωSequence.get_append_right' (by omega), hflat_bq]
      have hsub : (ωSequence.mk v).cumLen (2 * k + 1) + q - pref.length =
          ((ωSequence.mk v).cumLen (2 * k) + p₁ - pref.length) + (q + 1) := by omega
      rw [hsub, Nat.add_mod_right, hm1]
    have ht := hgap2 q hltq
    rw [ht] at hf
    exact Bool.noConfusion hf
  have hdiff3 : ((ωSequence.mk v).cumLen (2 * k + 2) + p₁ - pref.length) =
      ((ωSequence.mk v).cumLen (2 * k + 1) + p₂ - pref.length) + (p₁ + 1) := by omega
  rw [hdiff3, Nat.add_mod, hm2] at hm3
  have hlt1 : p₁ + 1 < q + 1 := by omega
  rw [Nat.mod_eq_of_lt hlt1] at hm3
  have hqp : q + (p₁ + 1) = (q + 1) + p₁ := by omega
  rw [hqp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hm3
  omega

/-- `langU` is prefix-independent. -/
theorem prepend_mem_langU_iff (p : List Bool) (u : ωSequence Bool) :
    p ++ω u ∈ langU ↔ u ∈ langU := by
  rw [mem_langU_iff_forall_ge, mem_langU_iff_forall_ge]
  constructor
  · intro h M N
    obtain ⟨l, hlM, hl⟩ := h (p.length + M) N
    refine ⟨l - p.length, by omega, fun j hj ↦ ?_⟩
    have h1 := hl j hj
    have hge : p.length ≤ l + j := by omega
    rw [ωSequence.get_append_right' hge] at h1
    have hsub : l + j - p.length = (l - p.length) + j := by omega
    rwa [hsub] at h1
  · intro h M N
    obtain ⟨l, hlM, hl⟩ := h M N
    refine ⟨p.length + l, by omega, fun j hj ↦ ?_⟩
    rw [add_assoc, ωSequence.get_append_right]
    exact hl j hj

/-- The Arnold congruence of `langU` has finite index (`≤ 3` classes on `List Bool`, and `2`
classes on nonempty words: words containing `false` and words not containing `false`;
`main.tex` Section 3). -/
theorem finite_quotient_arnoldCongruence_langU :
    Finite (Quotient (arnoldCongruence langU)) := by
  let cls (u : List Bool) : Fin 3 :=
    if u = [] then 0 else if false ∈ u then 1 else 2
  have hsound : ∀ u u' : List Bool, cls u = cls u' → (arnoldCongruence langU).r u u' := by
    intro u u' hcls
    constructor
    · intro w v
      rw [prepend_mem_langU_iff, prepend_mem_langU_iff]
    · intro w v
      have hchar : ∀ y : List Bool,
          concatInL langU (fun k ↦ if k = 0 then w else y) ↔ y ≠ [] ∧ false ∉ y := by
        intro y
        rw [concatInL_iff]
        constructor
        · rintro ⟨x, hcx, hxU⟩
          have hinf : ∀ k : ℕ, ∃ m ≥ k, (if m = 0 then w else y) ≠ [] :=
            Filter.frequently_atTop.1
              ((hasInfNonempty_iff_frequently _).1 (concatSeq_eq_inf_iff.1 hcx).1)
          have hyne : y ≠ [] := by
            intro hy0
            obtain ⟨m, hm, hne⟩ := hinf 1
            have : m ≠ 0 := by omega
            simp [this, hy0] at hne
          refine ⟨hyne, fun hfalse ↦ ?_⟩
          have hx_eq : x = w ++ω (ωSequence.const y).flatten := by
            have hpre : (fun k ↦ if k = 0 then w else y) = prependWord w (fun _ ↦ y) := by
              funext k; cases k <;> simp
            rw [hpre] at hcx
            have hfl : concatSeq (prependWord w (fun _ ↦ y)) =
                .inf (w ++ω (ωSequence.const y).flatten) :=
              concatSeq_prependWord_inf w
                (concatSeq_eq_inf_flatten (ωSequence.const y) (fun _ ↦ hyne))
            rw [hfl] at hcx
            exact WordLeOmega.inf.inj hcx.symm
          rw [hx_eq, prepend_mem_langU_iff, mem_langU_iff_forall_ge] at hxU
          obtain ⟨k, _, hk⟩ := hxU 0 y.length
          obtain ⟨j, hjlt, hjf⟩ := List.mem_iff_getElem.1 hfalse
          have hypos : 0 < y.length := List.length_pos_iff.2 hyne
          let d := (j + y.length - k % y.length) % y.length
          have hdlt : d < y.length := Nat.mod_lt _ hypos
          have hmod : (k + d) % y.length = j := by
            have hlt : k % y.length < y.length := Nat.mod_lt _ hypos
            calc (k + d) % y.length
                = (k % y.length + d % y.length) % y.length := Nat.add_mod _ _ _
              _ = (k % y.length + (j + y.length - k % y.length) % y.length) % y.length := by
                  simp [d]
              _ = (k % y.length + (j + y.length - k % y.length)) % y.length :=
                  Nat.add_mod_mod _ _ _
              _ = (j + y.length) % y.length := by congr 1; omega
              _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
          have htrue := hk d hdlt
          rw [flatten_const_get y hypos (k + d)] at htrue
          have hget' : y[(k + d) % y.length]'(Nat.mod_lt _ hypos) = false := by
            simpa [hmod] using hjf
          rw [hget'] at htrue
          exact Bool.noConfusion htrue
        · rintro ⟨hyne, hnof⟩
          have hpre : (fun k ↦ if k = 0 then w else y) = prependWord w (fun _ ↦ y) := by
            funext k; cases k <;> simp
          refine ⟨w ++ω (ωSequence.const y).flatten, ?_, ?_⟩
          · rw [hpre]
            exact concatSeq_prependWord_inf w
              (concatSeq_eq_inf_flatten (ωSequence.const y) (fun _ ↦ hyne))
          · rw [prepend_mem_langU_iff, mem_langU_iff_forall_ge]
            intro M n
            refine ⟨M, le_rfl, fun j _ ↦ ?_⟩
            have hypos : 0 < y.length := List.length_pos_iff.2 hyne
            rw [flatten_const_get y hypos (M + j)]
            have hmem : y[(M + j) % y.length]'(Nat.mod_lt _ hypos) ∈ y := List.getElem_mem _
            cases hb : y[(M + j) % y.length]'(Nat.mod_lt _ hypos)
            · exact False.elim (hnof (hb ▸ hmem))
            · rfl
      rw [hchar (u ++ v), hchar (u' ++ v)]
      by_cases hu : u = []
      · by_cases hu' : u' = []
        · simp [hu, hu']
        · by_cases hfu' : false ∈ u'
          · simp [cls, hu, hu', hfu'] at hcls
          · simp [cls, hu, hu', hfu'] at hcls
      · by_cases hfu : false ∈ u
        · by_cases hu' : u' = []
          · simp [cls, hu, hfu, hu'] at hcls
          · by_cases hfu' : false ∈ u'
            · simp [hfu, hfu']
            · simp [cls, hu, hfu, hu', hfu'] at hcls
        · by_cases hu' : u' = []
          · simp [cls, hu, hfu, hu'] at hcls
          · by_cases hfu' : false ∈ u'
            · simp [cls, hu, hfu, hu', hfu'] at hcls
            · simp [hu, hfu, hu', hfu']
  let f : Fin 3 → Quotient (arnoldCongruence langU) := fun i ↦
    match i with
    | 0 => Quotient.mk _ []
    | 1 => Quotient.mk _ [false]
    | 2 => Quotient.mk _ [true]
  refine Finite.of_surjective f fun q ↦ Quotient.inductionOn q fun u ↦ ?_
  by_cases h0 : u = []
  · refine ⟨0, Quotient.sound (hsound [] u ?_)⟩
    simp [cls, h0]
  · by_cases hf : false ∈ u
    · refine ⟨1, Quotient.sound (hsound [false] u ?_)⟩
      simp [cls, h0, hf]
    · refine ⟨2, Quotient.sound (hsound [true] u ?_)⟩
      simp [cls, h0, hf]

private theorem not_isRegular_of_langUStrict_le_langU {L : ωLanguage Bool}
    (hlo : langUStrict ≤ L) (hhi : L ≤ langU) : ¬ L.IsRegular := by
  intro hreg
  obtain ⟨r, hfin, hcong⟩ := (isRegular_iff_exists_finiteIndex_omegaCongruence L).1 hreg
  obtain ⟨c, t, ht_inf, _, ht_eq⟩ := infinite_pigeonhole_principle
    (fun k : ℕ ↦ Quotient.mk r (List.replicate k true ++ [false])) Set.infinite_univ
  let f : ℕ → ℕ := Nat.nth (· ∈ t)
  have hf_mono : StrictMono f := Nat.nth_strictMono ht_inf
  have hf_mem : ∀ i, f i ∈ t := fun i ↦ Nat.nth_mem_of_infinite ht_inf i
  let k₀ := f 0
  let u : ℕ → List Bool := fun i ↦ List.replicate (f i) true ++ [false]
  let v : ℕ → List Bool := fun _ ↦ List.replicate k₀ true ++ [false]
  have huv : ∀ i, r.r (u i) (v i) := fun i ↦
    Quotient.exact ((ht_eq (f i) (hf_mem i)).trans (ht_eq k₀ (hf_mem 0)).symm)
  have hu_ne : ∀ i, u i ≠ [] := fun i ↦ by simp [u]
  have hv_ne : ∀ i, v i ≠ [] := fun i ↦ by simp [v]
  have hu_pos : ∀ i, 0 < (u i).length := fun i ↦ List.length_pos_iff.2 (hu_ne i)
  have hu_strict : (ωSequence.mk u).flatten ∈ langUStrict := by
    rw [mem_langUStrict_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_langU_iff_forall_ge]
      intro M N
      let idx := M + N
      refine ⟨(ωSequence.mk u).cumLen idx, ?_, fun j hj ↦ ?_⟩
      · have hge : idx ≤ (ωSequence.mk u).cumLen idx :=
          (ωSequence.cumLen_strictMono (ls := ωSequence.mk u) hu_pos).id_le idx
        omega
      · have hle : idx ≤ f idx := hf_mono.id_le idx
        have hj' : j < (u idx).length := by simp [u]; omega
        rw [ωSequence.flatten_get_add (ωSequence.mk u) hj' hu_pos]
        simp [u, List.getElem_append_left, show j < f idx by omega]
    · intro M
      refine ⟨(ωSequence.mk u).cumLen M + f M, ?_, ?_⟩
      · have hge : M ≤ (ωSequence.mk u).cumLen M :=
          (ωSequence.cumLen_strictMono (ls := ωSequence.mk u) hu_pos).id_le M
        omega
      · have hj : f M < (u M).length := by simp [u]
        rw [ωSequence.flatten_get_add (ωSequence.mk u) hj hu_pos]
        simp [u]
  have huL : concatInL L u :=
    (concatInL_iff).2 ⟨(ωSequence.mk u).flatten,
      concatSeq_eq_inf_flatten (ωSequence.mk u) hu_ne, hlo hu_strict⟩
  obtain ⟨w, hvw, hwL⟩ := (concatInL_iff).1 ((hcong.2 u v huv).1 huL)
  have hweq : w = (ωSequence.const (List.replicate k₀ true ++ [false])).flatten := by
    have hcv : concatSeq v = .inf (ωSequence.const (List.replicate k₀ true ++ [false])).flatten :=
      concatSeq_eq_inf_flatten (ωSequence.const (List.replicate k₀ true ++ [false]))
        (fun _ ↦ by simp)
    rw [hvw] at hcv
    exact WordLeOmega.inf.inj hcv
  have hwU : (ωSequence.const (List.replicate k₀ true ++ [false])).flatten ∈ langU :=
    hweq ▸ hhi hwL
  rw [mem_langU_iff_forall_ge] at hwU
  obtain ⟨k, _, hk⟩ := hwU 0 (k₀ + 1)
  let blk := List.replicate k₀ true ++ [false]
  have hblk_pos : 0 < blk.length := by simp [blk]
  have hblk_len : blk.length = k₀ + 1 := by simp [blk]
  let d := (k₀ + (k₀ + 1) - k % (k₀ + 1)) % (k₀ + 1)
  have hdlt : d < k₀ + 1 := Nat.mod_lt _ (by omega)
  have hmod : (k + d) % blk.length = k₀ := by
    rw [hblk_len]
    have hlt : k % (k₀ + 1) < k₀ + 1 := Nat.mod_lt _ (by omega)
    calc (k + d) % (k₀ + 1)
        = (k % (k₀ + 1) + d % (k₀ + 1)) % (k₀ + 1) := Nat.add_mod _ _ _
      _ = (k % (k₀ + 1) + (k₀ + (k₀ + 1) - k % (k₀ + 1)) % (k₀ + 1)) % (k₀ + 1) := by
          simp [d]
      _ = (k % (k₀ + 1) + (k₀ + (k₀ + 1) - k % (k₀ + 1))) % (k₀ + 1) :=
          Nat.add_mod_mod _ _ _
      _ = (k₀ + (k₀ + 1)) % (k₀ + 1) := by
          congr 1; omega
      _ = k₀ := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have htrue := hk d hdlt
  rw [flatten_const_get blk hblk_pos (k + d)] at htrue
  have hget' : blk[(k + d) % blk.length]'(Nat.mod_lt _ hblk_pos) = false := by
    simp only [hmod, blk, List.getElem_append_right (by simp : (List.replicate k₀ true).length ≤
      k₀),
      List.length_replicate, Nat.sub_self, List.getElem_cons_zero]
  rw [hget'] at htrue
  exact Bool.noConfusion htrue

/-- `langU` is not `ω`-regular (`main.tex` Section 3). -/
theorem not_isRegular_langU : ¬ langU.IsRegular :=
  not_isRegular_of_langUStrict_le_langU (fun _ h ↦ (mem_langUStrict_iff.1 h).1) le_rfl

/-- `langUStrict` is not `ω`-regular (`main.tex` Section 3). -/
theorem not_isRegular_langUStrict : ¬ langUStrict.IsRegular :=
  not_isRegular_of_langUStrict_le_langU le_rfl (fun _ h ↦ (mem_langUStrict_iff.1 h).1)

end Papers.arxiv_2002_09393
