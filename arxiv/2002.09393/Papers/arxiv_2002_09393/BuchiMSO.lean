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

public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Papers.arxiv_2002_09393.CongruenceGameFormula

import Cslib.Computability.Automata.DA.Basic
import Cslib.Computability.Automata.NA.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Büchi's Theorem and Closure Properties of `ω`-Regular Languages

Proves letter-to-letter homomorphism closure and complementation for `Cslib.ωLanguage.IsRegular`,
proves Büchi's theorem (`MSODefinable K ↔ K.IsRegular`), defines the language-closure hierarchy
`MSOPlusLClosure`, and proves `MSOPlusLDefinable L K → MSOPlusLClosure L K` (`arXiv:2002.09393`,
Section 1).

## Main definitions

* `omegaPreimage`: inverse image of an `ω`-language under a letter-to-letter homomorphism.
* `MSOPlusLClosure`: smallest class of `ω`-languages containing `L` and all `ω`-regular languages
  and closed under Boolean operations and letter-to-letter homomorphism images and preimages.

## Main results

* `isRegular_map`, `isRegular_omegaPreimage`, `isRegular_compl`: closure properties of
  `ω`-regular languages.
* `isRegular_of_msoDefinable`, `msoDefinable_of_isRegular`, `msoDefinable_iff_isRegular`: Büchi's
  theorem (`MSODefinable K ↔ K.IsRegular`).
* `msoPlusLClosure_of_msoPlusLDefinable`: every `MSO+L`-definable language belongs to
  `MSOPlusLClosure L`.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib Cslib.Automata Filter

/-! ### Letter-to-letter closure properties of `ω`-regular languages -/

/-- Inverse image of an `ω`-language under a letter-to-letter map `f : α → β`. -/
def omegaPreimage {α β : Type} (f : α → β) (p : ωLanguage β) : ωLanguage α :=
  ωLanguage.ofSet (ωSequence.map f ⁻¹' p.toSet)

/-- Membership characterization for `omegaPreimage`. -/
@[simp]
theorem mem_omegaPreimage {α β : Type} (f : α → β) (p : ωLanguage β) (w : ωSequence α) :
    w ∈ omegaPreimage f p ↔ w.map f ∈ p := by rfl

/-- Membership characterization for `ωLanguage.map`. -/
theorem mem_omegaMap_iff {α β : Type} (f : α → β) (p : ωLanguage α) (w : ωSequence β) :
    w ∈ p.map f ↔ ∃ u ∈ p, u.map f = w := by
  rw [ωLanguage.mem_def, ωLanguage.map_def]
  simp [ωLanguage.mem_def]

/-- `ω`-regular languages are closed under letter-to-letter homomorphism images. -/
theorem isRegular_map {α β : Type} (f : α → β) {p : ωLanguage α} (hp : p.IsRegular) :
    (p.map f).IsRegular := by
  rw [ωLanguage.isRegular_iff.{0, 0}] at hp ⊢
  obtain ⟨σ, hfin, na, hlang⟩ := hp
  let na' : NA.Buchi σ β :=
    { Tr := fun s b s' ↦ ∃ a, f a = b ∧ na.Tr s a s'
      start := na.start
      accept := na.accept }
  refine ⟨σ, hfin, na', ωLanguage.mem_ext fun w ↦ ?_⟩
  rw [ωAcceptor.mem_language, mem_omegaMap_iff]
  change (∃ ss, na'.Run w ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept) ↔ ∃ u ∈ p, u.map f = w
  constructor
  · rintro ⟨ss, hrun, hacc⟩
    have hstep : ∀ k, ∃ a, f a = w k ∧ na.Tr (ss k) a (ss (k + 1)) := hrun.trans
    let u : ωSequence α := ωSequence.mk fun k ↦ Classical.choose (hstep k)
    refine ⟨u, ?_, ?_⟩
    · rw [← hlang, ωAcceptor.mem_language]
      refine ⟨ss, ⟨hrun.start, fun k ↦ (Classical.choose_spec (hstep k)).2⟩, hacc⟩
    · ext k
      rw [ωSequence.get_map]
      exact (Classical.choose_spec (hstep k)).1
  · rintro ⟨u, hu, rfl⟩
    rw [← hlang, ωAcceptor.mem_language] at hu
    obtain ⟨ss, hrun, hacc⟩ := hu
    exact ⟨ss, ⟨hrun.start, fun k ↦ ⟨u k, by rw [ωSequence.get_map], hrun.trans k⟩⟩, hacc⟩

/-- `ω`-regular languages are closed under letter-to-letter homomorphism inverse images. -/
theorem isRegular_omegaPreimage {α β : Type} (f : α → β) {p : ωLanguage β} (hp : p.IsRegular) :
    (omegaPreimage f p).IsRegular := by
  rw [ωLanguage.isRegular_iff.{0, 0}] at hp ⊢
  obtain ⟨σ, hfin, na, hlang⟩ := hp
  let na' : NA.Buchi σ α :=
    { Tr := fun s a s' ↦ na.Tr s (f a) s'
      start := na.start
      accept := na.accept }
  refine ⟨σ, hfin, na', ωLanguage.mem_ext fun w ↦ ?_⟩
  rw [ωAcceptor.mem_language, mem_omegaPreimage, ← hlang, ωAcceptor.mem_language]
  change (∃ ss, na'.Run w ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept) ↔
    ∃ ss, na.Run (w.map f) ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept
  refine exists_congr fun ss ↦ and_congr_left fun _ ↦ ⟨fun h ↦ ⟨h.start, fun k ↦ ?_⟩,
    fun h ↦ ⟨h.start, fun k ↦ ?_⟩⟩
  · simpa [ωSequence.get_map] using h.trans k
  · simpa [ωSequence.get_map] using h.trans k

/-- `ω`-regular languages are closed under complementation (without an `Inhabited` hypothesis). -/
theorem isRegular_compl {α : Type} {p : ωLanguage α} (hp : p.IsRegular) : (pᶜ).IsRegular := by
  by_cases hne : Nonempty α
  · have : Inhabited α := ⟨Classical.choice hne⟩
    exact hp.compl
  · have : IsEmpty α := not_nonempty_iff.1 hne
    rw [ωLanguage.eq_bot_ofIsEmpty (pᶜ)]
    exact ωLanguage.IsRegular.bot

private theorem isRegular_forall_pred {α : Type} (P : α → Prop) :
    (ωLanguage.ofSet {w : ωSequence α | ∀ k, P (w k)}).IsRegular := by
  classical
  let da : DA.Buchi Bool α :=
    { tr := fun s a ↦ s && decide (P a)
      start := true
      accept := {true} }
  have hrun : ∀ (w : ωSequence α) (n : ℕ), da.run w n = true ↔ ∀ k < n, P (w k) := by
    intro w n
    induction n with
    | zero => simp [DA.run_zero, da]
    | succ n ih =>
      rw [DA.run_succ]
      change (da.run w n && decide (P (w n))) = true ↔ ∀ k < n + 1, P (w k)
      rw [Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
        · exact h1 k hlt
        · exact h2
      · intro h
        exact ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩
  have hlang : ωAcceptor.language da = ωLanguage.ofSet {w : ωSequence α | ∀ k, P (w k)} := by
    refine ωLanguage.mem_ext fun w ↦ ?_
    rw [ωAcceptor.mem_language]
    change (∃ᶠ n in atTop, da.run w n ∈ ({true} : Set Bool)) ↔ ∀ k, P (w k)
    simp only [Set.mem_singleton_iff, Filter.frequently_atTop, hrun]
    constructor
    · intro h k
      obtain ⟨n, hn, hall⟩ := h (k + 1)
      exact hall k (by omega)
    · intro h N
      exact ⟨N, le_rfl, fun k _ ↦ h k⟩
  rw [← hlang]
  exact ωLanguage.IsRegular.of_da_buchi da

private theorem isRegular_exists_pred {α : Type} (P : α → Prop) :
    (ωLanguage.ofSet {w : ωSequence α | ∃ k, P (w k)}).IsRegular := by
  have heq : ωLanguage.ofSet {w : ωSequence α | ∃ k, P (w k)} =
      (ωLanguage.ofSet {w : ωSequence α | ∀ k, ¬ P (w k)})ᶜ := by
    refine ωLanguage.mem_ext fun w ↦ ?_
    rw [ωLanguage.mem_compl]
    change (∃ k, P (w k)) ↔ ¬ ∀ k, ¬ P (w k)
    push Not; rfl
  rw [heq]
  exact isRegular_compl (isRegular_forall_pred (fun a ↦ ¬ P a))

private theorem isRegular_singleton_track {α : Type} (P : α → Prop) :
    (ωLanguage.ofSet {w : ωSequence α | ∃! k, P (w k)}).IsRegular := by
  classical
  -- States: `0` = not yet seen, `1` = seen once (accepting), `2` = seen at least twice (sink).
  let da : DA.Buchi (Fin 3) α :=
    { tr := fun s a ↦
        if P a then
          if s = 0 then 1 else 2
        else s
      start := 0
      accept := {1} }
  have hrun0 : ∀ (w : ωSequence α) (n : ℕ), da.run w n = 0 ↔ ∀ k < n, ¬ P (w k) := by
    intro w n
    induction n with
    | zero => simp [DA.run_zero, da]
    | succ n ih =>
      rw [DA.run_succ]
      change (if P (w n) then if da.run w n = 0 then (1 : Fin 3) else 2 else da.run w n) = 0 ↔
        ∀ k < n + 1, ¬ P (w k)
      by_cases hP : P (w n)
      · simp only [hP, ↓reduceIte]
        constructor
        · intro h; split_ifs at h <;> exact absurd h (by decide)
        · intro h; exact absurd hP (h n (Nat.lt_succ_self n))
      · simp only [hP, ↓reduceIte, ih]
        constructor
        · intro h k hk
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
          · exact h k hlt
          · exact hP
        · intro h k hk; exact h k (Nat.lt_succ_of_lt hk)
  have hrun1 : ∀ (w : ωSequence α) (n : ℕ),
      da.run w n = 1 ↔ ∃ k < n, P (w k) ∧ ∀ j < n, P (w j) → j = k := by
    intro w n
    induction n with
    | zero => simp [DA.run_zero, da]
    | succ n ih =>
      rw [DA.run_succ]
      change (if P (w n) then if da.run w n = 0 then (1 : Fin 3) else 2 else da.run w n) = 1 ↔
        ∃ k < n + 1, P (w k) ∧ ∀ j < n + 1, P (w j) → j = k
      by_cases hP : P (w n)
      · simp only [hP, ↓reduceIte]
        by_cases h0 : da.run w n = 0
        · simp only [h0, ↓reduceIte, true_iff]
          have hnone := (hrun0 w n).1 h0
          refine ⟨n, Nat.lt_succ_self n, hP, fun j hj hPj ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | rfl
          · exact absurd hPj (hnone j hlt)
          · rfl
        · simp only [h0, ↓reduceIte, show (2 : Fin 3) ≠ 1 by decide, false_iff]
          rintro ⟨k, hk, hPk, huniq⟩
          have hkn : k = n := (huniq n (Nat.lt_succ_self n) hP).symm
          subst hkn
          apply h0
          rw [hrun0]
          intro j hj hPj
          have := huniq j (Nat.lt_succ_of_lt hj) hPj
          omega
      · simp only [hP, ↓reduceIte, ih]
        constructor
        · rintro ⟨k, hk, hPk, huniq⟩
          refine ⟨k, Nat.lt_succ_of_lt hk, hPk, fun j hj hPj ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | rfl
          · exact huniq j hlt hPj
          · exact absurd hPj hP
        · rintro ⟨k, hk, hPk, huniq⟩
          have hkn : k < n := by
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
            · exact hlt
            · exact absurd hPk hP
          exact ⟨k, hkn, hPk, fun j hj hPj ↦ huniq j (Nat.lt_succ_of_lt hj) hPj⟩
  have hlang : ωAcceptor.language da = ωLanguage.ofSet {w : ωSequence α | ∃! k, P (w k)} := by
    refine ωLanguage.mem_ext fun w ↦ ?_
    rw [ωAcceptor.mem_language]
    change (∃ᶠ n in atTop, da.run w n ∈ ({1} : Set (Fin 3))) ↔ ∃! k, P (w k)
    simp only [Set.mem_singleton_iff, Filter.frequently_atTop, hrun1]
    constructor
    · intro h
      obtain ⟨n₀, _, k, hk, hPk, huniq₀⟩ := h 0
      refine ⟨k, hPk, fun j hPj ↦ ?_⟩
      obtain ⟨n, hn, k', _, hPk', huniq⟩ := h (max (j + 1) (k + 1))
      have hkj : k = k' := huniq k (by omega) hPk
      have hjj : j = k' := huniq j (by omega) hPj
      omega
    · rintro ⟨k, hPk, huniq⟩ N
      refine ⟨max N (k + 1), le_max_left _ _, k, by omega, hPk, fun j _ hPj ↦ huniq j hPj⟩
  rw [← hlang]
  exact ωLanguage.IsRegular.of_da_buchi da

private theorem isRegular_lt_tracks {α : Type} (P Q : α → Prop) :
    (ωLanguage.ofSet {w : ωSequence α | ∃ k₁ k₂, k₁ < k₂ ∧ P (w k₁) ∧ Q (w k₂)}).IsRegular := by
  classical
  -- States: `0` = not yet seen `P`, `1` = seen `P` (not yet `Q` after), `2` = seen `P` then `Q`.
  let da : DA.Buchi (Fin 3) α :=
    { tr := fun s a ↦
        if s = 2 then 2
        else if s = 1 then if Q a then 2 else 1
        else if P a then 1 else 0
      start := 0
      accept := {2} }
  have hrun0 : ∀ (w : ωSequence α) (n : ℕ), da.run w n = 0 ↔ ∀ k < n, ¬ P (w k) := by
    intro w n
    induction n with
    | zero => simp [DA.run_zero, da]
    | succ n ih =>
      rw [DA.run_succ]
      change (if da.run w n = 2 then (2 : Fin 3)
        else if da.run w n = 1 then if Q (w n) then 2 else 1
        else if P (w n) then 1 else 0) = 0 ↔ ∀ k < n + 1, ¬ P (w k)
      by_cases h2 : da.run w n = 2
      · simp only [h2, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, false_iff]
        intro hall
        have h0 : da.run w n = 0 := (ih).2 (fun k hk ↦ hall k (Nat.lt_succ_of_lt hk))
        rw [h0] at h2; exact absurd h2 (by decide)
      · simp only [h2, ↓reduceIte]
        by_cases h1 : da.run w n = 1
        · simp only [h1, ↓reduceIte]
          constructor
          · intro h; split_ifs at h <;> exact absurd h (by decide)
          · intro hall
            have h0 : da.run w n = 0 := (ih).2 (fun k hk ↦ hall k (Nat.lt_succ_of_lt hk))
            rw [h0] at h1; exact absurd h1 (by decide)
        · simp only [h1, ↓reduceIte]
          have h0 : da.run w n = 0 := by
            generalize da.run w n = q at h1 h2 ⊢; fin_cases q <;> simp_all
          have hnone := ih.1 h0
          by_cases hP : P (w n)
          · simp only [hP, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, false_iff]
            intro hall; exact hall n (Nat.lt_succ_self n) hP
          · simp only [hP, ↓reduceIte, true_iff]
            intro k hk
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
            · exact hnone k hlt
            · exact hP
  have hrun2 : ∀ (w : ωSequence α) (n : ℕ),
      da.run w n = 2 ↔ ∃ k₁ k₂, k₁ < k₂ ∧ k₂ < n ∧ P (w k₁) ∧ Q (w k₂) := by
    intro w n
    induction n with
    | zero => simp [DA.run_zero, da]
    | succ n ih =>
      rw [DA.run_succ]
      change (if da.run w n = 2 then (2 : Fin 3)
        else if da.run w n = 1 then if Q (w n) then 2 else 1
        else if P (w n) then 1 else 0) = 2 ↔
        ∃ k₁ k₂, k₁ < k₂ ∧ k₂ < n + 1 ∧ P (w k₁) ∧ Q (w k₂)
      by_cases h2 : da.run w n = 2
      · simp only [h2, ↓reduceIte, true_iff]
        obtain ⟨k₁, k₂, h12, hk₂, hP, hQ⟩ := ih.1 h2
        exact ⟨k₁, k₂, h12, Nat.lt_succ_of_lt hk₂, hP, hQ⟩
      · simp only [h2, ↓reduceIte]
        by_cases h1 : da.run w n = 1
        · simp only [h1, ↓reduceIte]
          have hexP : ∃ k₁ < n, P (w k₁) := by
            by_contra hno; push Not at hno
            have h0 := (hrun0 w n).2 hno
            rw [h0] at h1; exact absurd h1 (by decide)
          by_cases hQ : Q (w n)
          · simp only [hQ, ↓reduceIte, true_iff]
            obtain ⟨k₁, hk₁, hP₁⟩ := hexP
            exact ⟨k₁, n, hk₁, Nat.lt_succ_self n, hP₁, hQ⟩
          · simp only [hQ, ↓reduceIte, show (1 : Fin 3) ≠ 2 by decide, false_iff]
            rintro ⟨k₁, k₂, h12, hk₂, hP₁, hQ₂⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk₂) with hlt | rfl
            · exact h2 (ih.2 ⟨k₁, k₂, h12, hlt, hP₁, hQ₂⟩)
            · exact hQ hQ₂
        · simp only [h1, ↓reduceIte]
          have h0 : da.run w n = 0 := by
            generalize da.run w n = q at h1 h2 ⊢; fin_cases q <;> simp_all
          have hnone := (hrun0 w n).1 h0
          constructor
          · intro h; split_ifs at h <;> exact absurd h (by decide)
          · rintro ⟨k₁, k₂, h12, hk₂, hP₁, _⟩
            exact absurd hP₁ (hnone k₁ (by omega))
  have hlang : ωAcceptor.language da =
      ωLanguage.ofSet {w : ωSequence α | ∃ k₁ k₂, k₁ < k₂ ∧ P (w k₁) ∧ Q (w k₂)} := by
    refine ωLanguage.mem_ext fun w ↦ ?_
    rw [ωAcceptor.mem_language]
    change (∃ᶠ n in atTop, da.run w n ∈ ({2} : Set (Fin 3))) ↔
      ∃ k₁ k₂, k₁ < k₂ ∧ P (w k₁) ∧ Q (w k₂)
    simp only [Set.mem_singleton_iff, Filter.frequently_atTop, hrun2]
    constructor
    · intro h
      obtain ⟨_, _, k₁, k₂, h12, _, hP, hQ⟩ := h 0
      exact ⟨k₁, k₂, h12, hP, hQ⟩
    · rintro ⟨k₁, k₂, h12, hP, hQ⟩ N
      exact ⟨max N (k₂ + 1), le_max_left _ _, k₁, k₂, h12, by omega, hP, hQ⟩
  rw [← hlang]
  exact ωLanguage.IsRegular.of_da_buchi da

/-! ### Encoding valuations as `ω`-words for Büchi's theorem and `MSOPlusLClosure` -/

private abbrev EnvAlpha (M N : ℕ) := (Fin M → Bool) × (Fin N → Bool)

private def validFO (M N : ℕ) : ωLanguage (EnvAlpha M N) :=
  ⨅ i : Fin M, ωLanguage.ofSet {w : ωSequence (EnvAlpha M N) | ∃! k, (w k).1 i = true}

private theorem mem_validFO_iff (M N : ℕ) (w : ωSequence (EnvAlpha M N)) :
    w ∈ validFO M N ↔ ∀ i : Fin M, ∃! k, (w k).1 i = true := by
  rw [validFO, ωLanguage.mem_iInf]
  simp [ωLanguage.mem_def]

private theorem isRegular_validFO (M N : ℕ) : (validFO M N).IsRegular := by
  have h : validFO M N = ⨅ i ∈ (Set.univ : Set (Fin M)),
      ωLanguage.ofSet {w : ωSequence (EnvAlpha M N) | ∃! k, (w k).1 i = true} := by
    simp [validFO]
  rw [h]
  exact ωLanguage.IsRegular.iInf fun i _ ↦
    isRegular_singleton_track (fun c : EnvAlpha M N ↦ c.1 i = true)

private noncomputable def encodeEnv (M N : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    ωSequence (EnvAlpha M N) :=
  ωSequence.mk fun k ↦
    (fun i : Fin M ↦ decide (v i.1 = k),
     fun j : Fin N ↦ @ite _ (k ∈ V j.1) (Classical.propDecidable _) true false)

private theorem encodeEnv_mem_validFO (M N : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    encodeEnv M N v V ∈ validFO M N := by
  rw [mem_validFO_iff]
  intro i
  refine ⟨v i.1, by simp [encodeEnv], fun k hk ↦ ?_⟩
  change decide (v i.1 = k) = true at hk
  exact (of_decide_eq_true hk).symm

private noncomputable def decodeFO (M N : ℕ) (w : ωSequence (EnvAlpha M N)) : ℕ → ℕ :=
  fun x ↦
    if hx : x < M then
      @dite _ (∃ k, (w k).1 ⟨x, hx⟩ = true) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0)
    else 0

private def decodeSO (M N : ℕ) (w : ωSequence (EnvAlpha M N)) : ℕ → Set ℕ :=
  fun X ↦ {k : ℕ | ∃ hX : X < N, (w k).2 ⟨X, hX⟩ = true}

private theorem decodeFO_spec {M N : ℕ} {w : ωSequence (EnvAlpha M N)} (hw : w ∈ validFO M N)
    (i : Fin M) (k : ℕ) :
    (w k).1 i = true ↔ decodeFO M N w i.1 = k := by
  rw [mem_validFO_iff] at hw
  obtain ⟨k₀, hk₀, huniq⟩ := hw i
  have hex : ∃ k, (w k).1 i = true := ⟨k₀, hk₀⟩
  have hdec : decodeFO M N w i.1 = k₀ := by
    unfold decodeFO
    simp only [i.2, ↓reduceDIte, hex]
    exact huniq _ (Classical.choose_spec hex)
  rw [hdec]
  exact ⟨fun hk ↦ (huniq k hk).symm, fun h ↦ h ▸ hk₀⟩

private theorem decodeSO_spec {M N : ℕ} (w : ωSequence (EnvAlpha M N)) (j : Fin N) (k : ℕ) :
    (w k).2 j = true ↔ k ∈ decodeSO M N w j.1 := by
  simp only [decodeSO, Set.mem_ofPred_eq, j.2, exists_true_left]

private theorem decodeFO_encodeEnv (M N : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) (i : Fin M) :
    decodeFO M N (encodeEnv M N v V) i.1 = v i.1 := by
  have h := decodeFO_spec (encodeEnv_mem_validFO M N v V) i (v i.1)
  have ht : (encodeEnv M N v V (v i.1)).1 i = true := by simp [encodeEnv]
  exact h.1 ht

private theorem decodeSO_encodeEnv (M N : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) (j : Fin N) :
    decodeSO M N (encodeEnv M N v V) j.1 = V j.1 := by
  classical
  ext k
  rw [← decodeSO_spec]
  change (@ite _ (k ∈ V j.1) (Classical.propDecidable _) true false = true) ↔ k ∈ V j.1
  by_cases h : k ∈ V j.1 <;> simp [h]

/-! ### `MSOPlusLClosure`: language-closure characterization (`main.tex:149-150`) -/

/-- Smallest class of `ω`-languages over finite alphabets containing `L` and all `ω`-regular
languages and closed under Boolean combinations and letter-to-letter homomorphism images and
preimages (`main.tex` Section 1). -/
inductive MSOPlusLClosure {α : Type} [Fintype α] (L : ωLanguage α) :
    ∀ {β : Type} [Fintype β], ωLanguage β → Prop where
  | base : MSOPlusLClosure L L
  | regular {β : Type} [Fintype β] {K : ωLanguage β} :
      K.IsRegular → MSOPlusLClosure L K
  | compl {β : Type} [Fintype β] {K : ωLanguage β} :
      MSOPlusLClosure L K → MSOPlusLClosure L Kᶜ
  | sup {β : Type} [Fintype β] {K₁ K₂ : ωLanguage β} :
      MSOPlusLClosure L K₁ → MSOPlusLClosure L K₂ → MSOPlusLClosure L (K₁ ⊔ K₂)
  | map {β γ : Type} [Fintype β] [Fintype γ] (f : β → γ) {K : ωLanguage β} :
      MSOPlusLClosure L K → MSOPlusLClosure L (K.map f)
  | preimage {β γ : Type} [Fintype β] [Fintype γ] (f : β → γ) {K : ωLanguage γ} :
      MSOPlusLClosure L K → MSOPlusLClosure L (omegaPreimage f K)

private theorem MSOPlusLClosure.inf {α β : Type} [Fintype α] [Fintype β] {L : ωLanguage α}
    {K₁ K₂ : ωLanguage β} (h₁ : MSOPlusLClosure L K₁) (h₂ : MSOPlusLClosure L K₂) :
    MSOPlusLClosure L (K₁ ⊓ K₂) := by
  have heq : K₁ ⊓ K₂ = (K₁ᶜ ⊔ K₂ᶜ)ᶜ := by simp [compl_sup]
  rw [heq]
  exact .compl (.sup (.compl h₁) (.compl h₂))

/-- Semantic `ω`-language of an `MSOPlusLFormula α` over `EnvAlpha M N`. -/
private def semLangL {α : Type} (L : ωLanguage α) (M N : ℕ) (φ : MSOPlusLFormula α) :
    ωLanguage (EnvAlpha M N) :=
  ωLanguage.ofSet {w | w ∈ validFO M N ∧ φ.Realize L (decodeFO M N w) (decodeSO M N w)}

private theorem mem_semLangL_iff {α : Type} (L : ωLanguage α) (M N : ℕ) (φ : MSOPlusLFormula α)
    (w : ωSequence (EnvAlpha M N)) :
    w ∈ semLangL L M N φ ↔ w ∈ validFO M N ∧ φ.Realize L (decodeFO M N w) (decodeSO M N w) := by
  rfl

/-- Unified structural recursion proving both Büchi's theorem (`MSODefinable → IsRegular`) and the
`(→)` direction of `MSOPlusLClosure`. -/
private theorem semLangL_in_closure {α : Type} [Fintype α] (L : ωLanguage α)
    (C : ∀ {β : Type} [Fintype β], ωLanguage β → Prop)
    (hreg : ∀ {β : Type} [Fintype β] {K : ωLanguage β}, K.IsRegular → C K)
    (hcompl : ∀ {β : Type} [Fintype β] {K : ωLanguage β}, C K → C Kᶜ)
    (hsup : ∀ {β : Type} [Fintype β] {K₁ K₂ : ωLanguage β}, C K₁ → C K₂ → C (K₁ ⊔ K₂))
    (hmap : ∀ {β γ : Type} [Fintype β] [Fintype γ] (f : β → γ) {K : ωLanguage β},
      C K → C (K.map f))
    (hpre : ∀ {β γ : Type} [Fintype β] [Fintype γ] (f : β → γ) {K : ωLanguage γ},
      C K → C (omegaPreimage f K))
    (hinf : ∀ {β : Type} [Fintype β] {K₁ K₂ : ωLanguage β}, C K₁ → C K₂ → C (K₁ ⊓ K₂))
    (φ : MSOPlusLFormula α) (hL : (∀ {M N : ℕ} (Xs : α → ℕ),
      Finset.univ.image Xs ⊆ Finset.range N → C (semLangL L M N (.langPred Xs)))) :
    ∀ (M N : ℕ), φ.freeFOVars ⊆ Finset.range M → φ.freeSOVars ⊆ Finset.range N →
      C (semLangL L M N φ) := by
  induction φ with
  | lt x y =>
    intro M N hfo _
    have hx : x < M := Finset.mem_range.1 (hfo (by simp))
    have hy : y < M := Finset.mem_range.1 (hfo (by simp))
    have heq : semLangL L M N (.lt x y) = validFO M N ⊓
        ωLanguage.ofSet {w : ωSequence (EnvAlpha M N) |
          ∃ k₁ k₂, k₁ < k₂ ∧ (w k₁).1 ⟨x, hx⟩ = true ∧ (w k₂).1 ⟨y, hy⟩ = true} := by
      refine ωLanguage.mem_ext fun w ↦ ?_
      rw [mem_semLangL_iff, ωLanguage.mem_inf]
      refine and_congr_right fun hw ↦ ?_
      simp only [MSOPlusLFormula.realize_lt, ωLanguage.mem_def, Set.mem_ofPred_eq]
      constructor
      · intro hlt
        exact ⟨decodeFO M N w x, decodeFO M N w y, hlt,
          (decodeFO_spec hw ⟨x, hx⟩ _).2 rfl, (decodeFO_spec hw ⟨y, hy⟩ _).2 rfl⟩
      · rintro ⟨k₁, k₂, h12, h1, h2⟩
        rw [(decodeFO_spec hw ⟨x, hx⟩ k₁).1 h1, (decodeFO_spec hw ⟨y, hy⟩ k₂).1 h2]
        exact h12
    rw [heq]
    exact hinf (hreg (isRegular_validFO M N))
      (hreg (isRegular_lt_tracks (fun c : EnvAlpha M N ↦ c.1 ⟨x, hx⟩ = true)
        (fun c : EnvAlpha M N ↦ c.1 ⟨y, hy⟩ = true)))
  | mem x X =>
    intro M N hfo hso
    have hx : x < M := Finset.mem_range.1 (hfo (by simp))
    have hX : X < N := Finset.mem_range.1 (hso (by simp))
    have heq : semLangL L M N (.mem x X) = validFO M N ⊓
        ωLanguage.ofSet {w : ωSequence (EnvAlpha M N) |
          ∃ k, (w k).1 ⟨x, hx⟩ = true ∧ (w k).2 ⟨X, hX⟩ = true} := by
      refine ωLanguage.mem_ext fun w ↦ ?_
      rw [mem_semLangL_iff, ωLanguage.mem_inf]
      refine and_congr_right fun hw ↦ ?_
      simp only [MSOPlusLFormula.realize_mem, ωLanguage.mem_def, Set.mem_ofPred_eq]
      constructor
      · intro hmem
        exact ⟨decodeFO M N w x, (decodeFO_spec hw ⟨x, hx⟩ _).2 rfl,
          (decodeSO_spec w ⟨X, hX⟩ _).2 hmem⟩
      · rintro ⟨k, hk1, hk2⟩
        rw [(decodeFO_spec hw ⟨x, hx⟩ k).1 hk1]
        exact (decodeSO_spec w ⟨X, hX⟩ k).1 hk2
    rw [heq]
    exact hinf (hreg (isRegular_validFO M N))
      (hreg (isRegular_exists_pred (fun c : EnvAlpha M N ↦
        c.1 ⟨x, hx⟩ = true ∧ c.2 ⟨X, hX⟩ = true)))
  | falsum =>
    intro M N _ _
    have heq : semLangL L M N .falsum = ⊥ := by
      refine ωLanguage.mem_ext fun w ↦ ?_
      simp [mem_semLangL_iff, ωLanguage.notMem_bot]
    rw [heq]
    exact hreg ωLanguage.IsRegular.bot
  | imp φ ψ ihφ ihψ =>
    intro M N hfo hso
    have hfo₁ : φ.freeFOVars ⊆ Finset.range M :=
      Finset.Subset.trans (by simp) hfo
    have hfo₂ : ψ.freeFOVars ⊆ Finset.range M :=
      Finset.Subset.trans (by simp) hfo
    have hso₁ : φ.freeSOVars ⊆ Finset.range N :=
      Finset.Subset.trans (by simp) hso
    have hso₂ : ψ.freeSOVars ⊆ Finset.range N :=
      Finset.Subset.trans (by simp) hso
    have heq : semLangL L M N (.imp φ ψ) =
        validFO M N ⊓ ((semLangL L M N φ)ᶜ ⊔ semLangL L M N ψ) := by
      refine ωLanguage.mem_ext fun w ↦ ?_
      rw [mem_semLangL_iff, ωLanguage.mem_inf, ωLanguage.mem_sup, ωLanguage.mem_compl,
        mem_semLangL_iff, mem_semLangL_iff, MSOPlusLFormula.realize_imp]
      tauto
    rw [heq]
    exact hinf (hreg (isRegular_validFO M N))
      (hsup (hcompl (ihφ M N hfo₁ hso₁)) (ihψ M N hfo₂ hso₂))
  | ex x φ ih =>
    intro M N hfo hso
    rw [MSOPlusLFormula.freeSOVars_ex] at hso
    let M' := max M (x + 1)
    have hMle : M ≤ M' := le_max_left _ _
    have hxM' : x < M' := lt_of_lt_of_le (Nat.lt_succ_self x) (le_max_right _ _)
    have hfo' : φ.freeFOVars ⊆ Finset.range M' := by
      intro y hy
      rw [Finset.mem_range]
      by_cases hyx : y = x
      · subst hyx; exact hxM'
      · have hyM : y < M := Finset.mem_range.1 (hfo (by simp [hyx, hy]))
        omega
    let sync : EnvAlpha M N × EnvAlpha M' N → Prop := fun c ↦
      c.1.2 = c.2.2 ∧ ∀ i : Fin M, i.1 ≠ x → c.1.1 i = c.2.1 ⟨i.1, lt_of_lt_of_le i.2 hMle⟩
    let P : ωLanguage (EnvAlpha M N × EnvAlpha M' N) :=
      omegaPreimage Prod.fst (validFO M N) ⊓
        omegaPreimage Prod.snd (semLangL L M' N φ) ⊓
        ωLanguage.ofSet {w | ∀ k, sync (w k)}
    have hP : C P :=
      hinf (hinf (hpre Prod.fst (hreg (isRegular_validFO M N)))
        (hpre Prod.snd (ih M' N hfo' hso)))
        (hreg (isRegular_forall_pred sync))
    have heq : semLangL L M N (.ex x φ) = P.map Prod.fst := by
      refine ωLanguage.mem_ext fun w₁ ↦ ?_
      rw [mem_semLangL_iff, mem_omegaMap_iff, MSOPlusLFormula.realize_ex]
      constructor
      · rintro ⟨hw₁, a, hreal⟩
        let w₂ := encodeEnv M' N (Function.update (decodeFO M N w₁) x a) (decodeSO M N w₁)
        let w : ωSequence (EnvAlpha M N × EnvAlpha M' N) := ωSequence.mk fun k ↦ (w₁ k, w₂ k)
        have hfst : w.map Prod.fst = w₁ := by ext k <;> simp [w, ωSequence.get_map]
        have hsnd : w.map Prod.snd = w₂ := by ext k <;> simp [w, ωSequence.get_map]
        refine ⟨w, ?_, hfst⟩
        rw [ωLanguage.mem_inf, ωLanguage.mem_inf, mem_omegaPreimage, mem_omegaPreimage, hfst, hsnd]
        refine ⟨⟨hw₁, ?_⟩, ?_⟩
        · rw [mem_semLangL_iff]
          refine ⟨encodeEnv_mem_validFO M' N _ _, ?_⟩
          refine (φ.realize_congr (fun y hy ↦ ?_) (fun Y hY ↦ ?_)).2 hreal
          · exact decodeFO_encodeEnv M' N _ _ ⟨y, Finset.mem_range.1 (hfo' hy)⟩
          · exact decodeSO_encodeEnv M' N _ _ ⟨Y, Finset.mem_range.1 (hso hY)⟩
        · change ∀ k, sync (w₁ k, w₂ k)
          intro k
          constructor
          · funext j
            classical
            change (w₁ k).2 j = @ite _ (k ∈ decodeSO M N w₁ j.1) (Classical.propDecidable _)
              true false
            rw [← decodeSO_spec w₁ j k]
            cases (w₁ k).2 j <;> simp
          · intro i hix
            change (w₁ k).1 i = decide (Function.update (decodeFO M N w₁) x a i.1 = k)
            rw [Function.update_of_ne hix]
            by_cases hti : (w₁ k).1 i = true
            · rw [hti, (decodeFO_spec hw₁ i k).1 hti]; simp
            · have hfi : (w₁ k).1 i = false := Bool.eq_false_iff.2 hti
              rw [hfi]
              have hne : decodeFO M N w₁ i.1 ≠ k := fun heq ↦ hti ((decodeFO_spec hw₁ i k).2 heq)
              simp [hne]
      · rintro ⟨w, hwP, rfl⟩
        rw [ωLanguage.mem_inf, ωLanguage.mem_inf, mem_omegaPreimage, mem_omegaPreimage] at hwP
        obtain ⟨⟨hw₁, hw₂⟩, hsync⟩ := hwP
        rw [mem_semLangL_iff] at hw₂
        refine ⟨hw₁, decodeFO M' N (w.map Prod.snd) x, ?_⟩
        refine (φ.realize_congr (fun y hy ↦ ?_) (fun Y hY ↦ ?_)).1 hw₂.2
        · by_cases hyx : y = x
          · subst hyx; simp
          · rw [Function.update_of_ne hyx]
            have hyM : y < M := Finset.mem_range.1 (hfo (by simp [hyx, hy]))
            have hyM' : y < M' := lt_of_lt_of_le hyM hMle
            let k := decodeFO M' N (w.map Prod.snd) y
            have hk₂ : ((w.map Prod.snd) k).1 ⟨y, hyM'⟩ = true :=
              (decodeFO_spec hw₂.1 ⟨y, hyM'⟩ k).2 rfl
            have hk₁ : ((w.map Prod.fst) k).1 ⟨y, hyM⟩ = true := by
              rw [ωSequence.get_map] at hk₂ ⊢
              rw [(hsync k).2 ⟨y, hyM⟩ hyx]
              exact hk₂
            exact ((decodeFO_spec hw₁ ⟨y, hyM⟩ k).1 hk₁).symm
        · have hYN : Y < N := Finset.mem_range.1 (hso hY)
          ext k
          rw [← decodeSO_spec _ ⟨Y, hYN⟩ k, ← decodeSO_spec _ ⟨Y, hYN⟩ k,
            ωSequence.get_map, ωSequence.get_map]
          have h2eq : (w k).1.2 = (w k).2.2 := (hsync k).1
          rw [h2eq]
    rw [heq]
    exact hmap Prod.fst hP
  | exSet X φ ih =>
    intro M N hfo hso
    rw [MSOPlusLFormula.freeFOVars_exSet] at hfo
    let N' := max N (X + 1)
    have hNle : N ≤ N' := le_max_left _ _
    have hXN' : X < N' := lt_of_lt_of_le (Nat.lt_succ_self X) (le_max_right _ _)
    have hso' : φ.freeSOVars ⊆ Finset.range N' := by
      intro Y hY
      rw [Finset.mem_range]
      by_cases hYX : Y = X
      · subst hYX; exact hXN'
      · have hYN : Y < N := Finset.mem_range.1 (hso (by simp [hYX, hY]))
        omega
    let sync : EnvAlpha M N × EnvAlpha M N' → Prop := fun c ↦
      c.1.1 = c.2.1 ∧ ∀ j : Fin N, j.1 ≠ X → c.1.2 j = c.2.2 ⟨j.1, lt_of_lt_of_le j.2 hNle⟩
    let P : ωLanguage (EnvAlpha M N × EnvAlpha M N') :=
      omegaPreimage Prod.fst (validFO M N) ⊓
        omegaPreimage Prod.snd (semLangL L M N' φ) ⊓
        ωLanguage.ofSet {w | ∀ k, sync (w k)}
    have hP : C P :=
      hinf (hinf (hpre Prod.fst (hreg (isRegular_validFO M N)))
        (hpre Prod.snd (ih M N' hfo hso')))
        (hreg (isRegular_forall_pred sync))
    have heq : semLangL L M N (.exSet X φ) = P.map Prod.fst := by
      refine ωLanguage.mem_ext fun w₁ ↦ ?_
      rw [mem_semLangL_iff, mem_omegaMap_iff, MSOPlusLFormula.realize_exSet]
      constructor
      · rintro ⟨hw₁, S, hreal⟩
        let w₂ := encodeEnv M N' (decodeFO M N w₁) (Function.update (decodeSO M N w₁) X S)
        let w : ωSequence (EnvAlpha M N × EnvAlpha M N') := ωSequence.mk fun k ↦ (w₁ k, w₂ k)
        have hfst : w.map Prod.fst = w₁ := by ext k <;> simp [w, ωSequence.get_map]
        have hsnd : w.map Prod.snd = w₂ := by ext k <;> simp [w, ωSequence.get_map]
        refine ⟨w, ?_, hfst⟩
        rw [ωLanguage.mem_inf, ωLanguage.mem_inf, mem_omegaPreimage, mem_omegaPreimage, hfst, hsnd]
        refine ⟨⟨hw₁, ?_⟩, ?_⟩
        · rw [mem_semLangL_iff]
          refine ⟨encodeEnv_mem_validFO M N' _ _, ?_⟩
          refine (φ.realize_congr (fun y hy ↦ ?_) (fun Y hY ↦ ?_)).2 hreal
          · exact decodeFO_encodeEnv M N' _ _ ⟨y, Finset.mem_range.1 (hfo hy)⟩
          · exact decodeSO_encodeEnv M N' _ _ ⟨Y, Finset.mem_range.1 (hso' hY)⟩
        · change ∀ k, sync (w₁ k, w₂ k)
          intro k
          constructor
          · funext i
            change (w₁ k).1 i = decide (decodeFO M N w₁ i.1 = k)
            by_cases hti : (w₁ k).1 i = true
            · rw [hti, (decodeFO_spec hw₁ i k).1 hti]; simp
            · have hfi : (w₁ k).1 i = false := Bool.eq_false_iff.2 hti
              rw [hfi]
              have hne : decodeFO M N w₁ i.1 ≠ k := fun heq ↦ hti ((decodeFO_spec hw₁ i k).2 heq)
              simp [hne]
          · intro j hjX
            classical
            change (w₁ k).2 j = @ite _ (k ∈ Function.update (decodeSO M N w₁) X S j.1)
              (Classical.propDecidable _) true false
            rw [Function.update_of_ne hjX, ← decodeSO_spec w₁ j k]
            cases (w₁ k).2 j <;> simp
      · rintro ⟨w, hwP, rfl⟩
        rw [ωLanguage.mem_inf, ωLanguage.mem_inf, mem_omegaPreimage, mem_omegaPreimage] at hwP
        obtain ⟨⟨hw₁, hw₂⟩, hsync⟩ := hwP
        rw [mem_semLangL_iff] at hw₂
        refine ⟨hw₁, decodeSO M N' (w.map Prod.snd) X, ?_⟩
        refine (φ.realize_congr (fun y hy ↦ ?_) (fun Y hY ↦ ?_)).1 hw₂.2
        · have hyM : y < M := Finset.mem_range.1 (hfo hy)
          let k := decodeFO M N' (w.map Prod.snd) y
          have hk₂ : ((w.map Prod.snd) k).1 ⟨y, hyM⟩ = true :=
            (decodeFO_spec hw₂.1 ⟨y, hyM⟩ k).2 rfl
          have hk₁ : ((w.map Prod.fst) k).1 ⟨y, hyM⟩ = true := by
            rw [ωSequence.get_map] at hk₂ ⊢
            have h1eq : (w k).1.1 = (w k).2.1 := (hsync k).1
            rw [h1eq]; exact hk₂
          exact ((decodeFO_spec hw₁ ⟨y, hyM⟩ k).1 hk₁).symm
        · by_cases hYX : Y = X
          · subst hYX; simp
          · rw [Function.update_of_ne hYX]
            have hYN : Y < N := Finset.mem_range.1 (hso (by simp [hYX, hY]))
            have hYN' : Y < N' := lt_of_lt_of_le hYN hNle
            ext k
            rw [← decodeSO_spec _ ⟨Y, hYN'⟩ k, ← decodeSO_spec _ ⟨Y, hYN⟩ k,
              ωSequence.get_map, ωSequence.get_map]
            rw [(hsync k).2 ⟨Y, hYN⟩ hYX]
    rw [heq]
    exact hmap Prod.fst hP
  | langPred Xs =>
    intro M N _ hso
    rw [MSOPlusLFormula.freeSOVars_langPred] at hso
    exact hL Xs hso

private theorem semLangL_langPred_closure {α : Type} [Fintype α] (L : ωLanguage α)
    (M N : ℕ) (Xs : α → ℕ) (hso : Finset.univ.image Xs ⊆ Finset.range N) :
    MSOPlusLClosure L (semLangL L M N (.langPred Xs)) := by
  have hXs : ∀ a : α, Xs a < N := fun a ↦
    Finset.mem_range.1 (hso (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩))
  let sync : EnvAlpha M N × α → Prop := fun c ↦
    ∀ a : α, c.1.2 ⟨Xs a, hXs a⟩ = true ↔ c.2 = a
  let P : ωLanguage (EnvAlpha M N × α) :=
    omegaPreimage Prod.fst (validFO M N) ⊓
      omegaPreimage Prod.snd L ⊓
      ωLanguage.ofSet {w | ∀ k, sync (w k)}
  have hP : MSOPlusLClosure L P :=
    .inf (.inf (.preimage Prod.fst (.regular (isRegular_validFO M N)))
      (.preimage Prod.snd .base))
      (.regular (isRegular_forall_pred sync))
  have heq : semLangL L M N (.langPred Xs) = P.map Prod.fst := by
    refine ωLanguage.mem_ext fun w₁ ↦ ?_
    rw [mem_semLangL_iff, mem_omegaMap_iff, MSOPlusLFormula.realize_langPred]
    constructor
    · rintro ⟨hw₁, u, hu, huL⟩
      let w : ωSequence (EnvAlpha M N × α) := ωSequence.mk fun k ↦ (w₁ k, u k)
      have hfst : w.map Prod.fst = w₁ := by ext k <;> simp [w, ωSequence.get_map]
      have hsnd : w.map Prod.snd = u := by ext k; simp [w, ωSequence.get_map]
      refine ⟨w, ?_, hfst⟩
      rw [ωLanguage.mem_inf, ωLanguage.mem_inf, mem_omegaPreimage, mem_omegaPreimage, hfst, hsnd]
      refine ⟨⟨hw₁, huL⟩, fun k a ↦ ?_⟩
      change (w₁ k).2 ⟨Xs a, hXs a⟩ = true ↔ u k = a
      rw [decodeSO_spec w₁ ⟨Xs a, hXs a⟩ k]
      exact hu k a
    · rintro ⟨w, hwP, rfl⟩
      rw [ωLanguage.mem_inf, ωLanguage.mem_inf, mem_omegaPreimage, mem_omegaPreimage] at hwP
      obtain ⟨⟨hw₁, hwL⟩, hsync⟩ := hwP
      refine ⟨hw₁, w.map Prod.snd, fun k a ↦ ?_, hwL⟩
      rw [← decodeSO_spec _ ⟨Xs a, hXs a⟩ k, ωSequence.get_map, ωSequence.get_map]
      exact hsync k a
  rw [heq]
  exact .map Prod.fst hP

private theorem of_semLangL_enc {α β : Type} [Fintype α] [Fintype β] {L : ωLanguage α}
    {K : ωLanguage β} {φ : MSOPlusLFormula α} {Ys : β → ℕ} (hYs : Function.Injective Ys)
    (hfo : φ.freeFOVars = ∅) (hso : φ.freeSOVars ⊆ Finset.univ.image Ys)
    (hdef : ∀ u : ωSequence β, u ∈ K ↔ φ.Realize L (fun _ ↦ 0) (wordEnv Ys u)) :
    let N := 1 + (Finset.univ.image Ys).sup id
    let enc : β → EnvAlpha 0 N := fun b ↦ (Fin.elim0, fun j ↦ decide (Ys b = j.1))
    φ.freeFOVars ⊆ Finset.range 0 ∧ φ.freeSOVars ⊆ Finset.range N ∧
      K = omegaPreimage enc (semLangL L 0 N φ) := by
  intro N enc
  have hYN : ∀ b : β, Ys b < N := fun b ↦ by
    have hle : Ys b ≤ (Finset.univ.image Ys).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)
    omega
  have hsoN : φ.freeSOVars ⊆ Finset.range N := fun Z hZ ↦ by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 (hso hZ)
    exact Finset.mem_range.2 (hYN b)
  refine ⟨by rw [hfo]; exact Finset.empty_subset _, hsoN, ωLanguage.mem_ext fun u ↦ ?_⟩
  rw [mem_omegaPreimage, mem_semLangL_iff, hdef u]
  have hval : u.map enc ∈ validFO 0 N := by rw [mem_validFO_iff]; intro i; exact Fin.elim0 i
  simp only [hval, true_and]
  refine φ.realize_congr (fun x hx ↦ by rw [hfo] at hx; simp at hx) (fun Z hZ ↦ ?_)
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 (hso hZ)
  ext k
  rw [mem_wordEnv_iff hYs u b k, ← decodeSO_spec _ ⟨Ys b, hYN b⟩ k, ωSequence.get_map]
  simp only [enc, decide_eq_true_eq]
  exact ⟨fun h ↦ by rw [h], fun h ↦ hYs h⟩

/-! ### Büchi's Theorem (`MSODefinable K ↔ K.IsRegular`) -/

/-- Every `MSO`-definable `ω`-language is `ω`-regular (Büchi's theorem, `→`). -/
theorem isRegular_of_msoDefinable {β : Type} [Fintype β] {K : ωLanguage β}
    (hK : MSODefinable K) : K.IsRegular := by
  rw [msoDefinable_iff] at hK
  obtain ⟨φ, Ys, hYs, hfo, hso, hdef⟩ := hK
  have hL : ∀ {M N : ℕ} (Xs : Empty → ℕ),
      Finset.univ.image Xs ⊆ Finset.range N →
        (semLangL (⊥ : ωLanguage Empty) M N (.langPred Xs)).IsRegular := by
    intro M N Xs _
    have heq : semLangL (⊥ : ωLanguage Empty) M N (.langPred Xs) = ⊥ := by
      refine ωLanguage.mem_ext fun w ↦ ?_
      simp [mem_semLangL_iff, ωLanguage.notMem_bot]
    rw [heq]
    exact ωLanguage.IsRegular.bot
  have hφ_def : ∀ u : ωSequence β, u ∈ K ↔ φ.toMSOPlusL.Realize (⊥ : ωLanguage Empty)
      (fun _ ↦ 0) (wordEnv Ys u) := fun u ↦ by
    rw [hdef u, MSOFormula.realize_toMSOPlusL]
  have hfo' : (φ.toMSOPlusL (α := Empty)).freeFOVars = ∅ := by
    rw [MSOFormula.freeFOVars_toMSOPlusL, hfo]
  have hso' : (φ.toMSOPlusL (α := Empty)).freeSOVars ⊆ Finset.univ.image Ys := by
    rw [MSOFormula.freeSOVars_toMSOPlusL]; exact hso
  obtain ⟨hfo0, hsoN, hKeq⟩ := of_semLangL_enc hYs hfo' hso' hφ_def
  rw [hKeq]
  refine isRegular_omegaPreimage _ (semLangL_in_closure (⊥ : ωLanguage Empty)
    (fun {γ} _ K ↦ K.IsRegular) (fun h ↦ h) (fun h ↦ isRegular_compl h)
    (fun h₁ h₂ ↦ h₁.sup h₂) (fun {_ _} _ _ f {_} h ↦ isRegular_map f h)
    (fun {_ _} _ _ f {_} h ↦ isRegular_omegaPreimage f h) (fun h₁ h₂ ↦ h₁.inf h₂)
    φ.toMSOPlusL hL 0 _ hfo0 hsoN)

private def msoNot (φ : MSOFormula) : MSOFormula := .imp φ .falsum
private def msoTop : MSOFormula := msoNot .falsum
private def msoOr (φ ψ : MSOFormula) : MSOFormula := .imp (msoNot φ) ψ
private def msoAnd (φ ψ : MSOFormula) : MSOFormula := msoNot (.imp φ (msoNot ψ))
private def msoAll (x : ℕ) (φ : MSOFormula) : MSOFormula := msoNot (.ex x (msoNot φ))

private def msoBigAnd : List MSOFormula → MSOFormula
  | [] => msoTop
  | φ :: rest => msoAnd φ (msoBigAnd rest)

private def msoBigOr : List MSOFormula → MSOFormula
  | [] => .falsum
  | φ :: rest => msoOr φ (msoBigOr rest)

private def msoExSetList : List ℕ → MSOFormula → MSOFormula
  | [], φ => φ
  | X :: Xs, φ => .exSet X (msoExSetList Xs φ)

private theorem msoToPlus_realize_not (φ : MSOFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (msoNot φ).Realize v V ↔ ¬ φ.Realize v V := by simp [msoNot]

private theorem msoToPlus_realize_and (φ ψ : MSOFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (msoAnd φ ψ).Realize v V ↔ φ.Realize v V ∧ ψ.Realize v V := by
  simp only [msoAnd, msoNot, MSOFormula.realize_imp, MSOFormula.realize_falsum]; tauto

private theorem msoToPlus_realize_or (φ ψ : MSOFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (msoOr φ ψ).Realize v V ↔ φ.Realize v V ∨ ψ.Realize v V := by
  simp only [msoOr, msoNot, MSOFormula.realize_imp, MSOFormula.realize_falsum]; tauto

private theorem msoToPlus_realize_all (x : ℕ) (φ : MSOFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (msoAll x φ).Realize v V ↔ ∀ a : ℕ, φ.Realize (Function.update v x a) V := by
  simp only [msoAll, msoNot, MSOFormula.realize_imp, MSOFormula.realize_falsum,
    MSOFormula.realize_ex]
  constructor
  · intro h a; by_contra ha; exact h ⟨a, ha⟩
  · rintro h ⟨a, ha⟩; exact ha (h a)

private theorem msoToPlus_realize_bigAnd (fs : List MSOFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (msoBigAnd fs).Realize v V ↔ ∀ φ ∈ fs, φ.Realize v V := by
  induction fs with
  | nil => simp [msoBigAnd, msoTop, msoNot]
  | cons φ rest ih => simp [msoBigAnd, msoToPlus_realize_and, ih]

private theorem msoToPlus_realize_bigOr (fs : List MSOFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (msoBigOr fs).Realize v V ↔ ∃ φ ∈ fs, φ.Realize v V := by
  induction fs with
  | nil => simp [msoBigOr]
  | cons φ rest ih => simp [msoBigOr, msoToPlus_realize_or, ih]

private theorem msoExSetList_realize {n : ℕ} {vars : Fin n → ℕ}
    (hvars : Function.Injective vars) (φ : MSOFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (msoExSetList (List.ofFn vars) φ).Realize v V ↔
      ∃ F : Fin n → Set ℕ, φ.Realize v (updateFin V vars F) := by
  induction n generalizing V with
  | zero =>
    simp only [List.ofFn_zero, msoExSetList]
    have hupd : ∀ F : Fin 0 → Set ℕ, updateFin V vars F = V := fun F ↦ by
      funext X; exact updateFin_apply_of_notMem V F (fun i ↦ Fin.elim0 i)
    simp [hupd]
  | succ n ih =>
    rw [List.ofFn_succ, msoExSetList, MSOFormula.realize_exSet]
    have hvars' : Function.Injective (fun j : Fin n ↦ vars j.succ) :=
      fun a b h ↦ Fin.succ_injective n (hvars h)
    have hcons : ∀ (S₀ : Set ℕ) (F' : Fin n → Set ℕ),
        updateFin (Function.update V (vars 0) S₀) (fun j : Fin n ↦ vars j.succ) F' =
          updateFin V vars (Fin.cases S₀ F') := fun S₀ F' ↦ by
      funext X
      by_cases h0 : X = vars 0
      · subst h0
        rw [updateFin_apply_of_notMem _ _ (fun j h ↦ Fin.succ_ne_zero j (hvars h)),
          Function.update_self, updateFin_apply_of_injective _ hvars]
        rfl
      · by_cases hs : ∃ j : Fin n, vars j.succ = X
        · obtain ⟨j, rfl⟩ := hs
          rw [updateFin_apply_of_injective _ hvars', updateFin_apply_of_injective _ hvars]
          rfl
        · push Not at hs
          rw [updateFin_apply_of_notMem _ _ hs, Function.update_of_ne h0,
            updateFin_apply_of_notMem _ _ (fun i ↦ Fin.cases (Ne.symm h0) hs i)]
    constructor
    · rintro ⟨S₀, hrest⟩
      obtain ⟨F', hF'⟩ := (ih hvars' (Function.update V (vars 0) S₀)).1 hrest
      exact ⟨Fin.cases S₀ F', by rwa [← hcons S₀ F']⟩
    · rintro ⟨F, hF⟩
      have hcases : Fin.cases (F 0) (fun j ↦ F j.succ) = F := by
        funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      refine ⟨F 0, (ih hvars' (Function.update V (vars 0) (F 0))).2 ⟨fun j ↦ F j.succ, ?_⟩⟩
      rwa [hcons (F 0) (fun j ↦ F j.succ), hcases]

private theorem freeFOVars_msoBigAnd (fs : List MSOFormula) :
    ∀ x ∈ (msoBigAnd fs).freeFOVars, ∃ φ ∈ fs, x ∈ φ.freeFOVars := by
  induction fs with
  | nil => simp [msoBigAnd, msoTop, msoNot]
  | cons φ rest ih =>
    intro x hx
    simp only [msoBigAnd, msoAnd, msoNot, MSOFormula.freeFOVars_imp, MSOFormula.freeFOVars_falsum,
      Finset.union_empty, Finset.mem_union] at hx
    rcases hx with hφ | hrest
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · obtain ⟨ψ, hψ, hxψ⟩ := ih x hrest
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, hxψ⟩

private theorem freeSOVars_msoBigAnd (fs : List MSOFormula) :
    ∀ X ∈ (msoBigAnd fs).freeSOVars, ∃ φ ∈ fs, X ∈ φ.freeSOVars := by
  induction fs with
  | nil => simp [msoBigAnd, msoTop, msoNot]
  | cons φ rest ih =>
    intro X hX
    simp only [msoBigAnd, msoAnd, msoNot, MSOFormula.freeSOVars_imp, MSOFormula.freeSOVars_falsum,
      Finset.union_empty, Finset.mem_union] at hX
    rcases hX with hφ | hrest
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · obtain ⟨ψ, hψ, hXψ⟩ := ih X hrest
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, hXψ⟩

private theorem freeFOVars_msoBigOr (fs : List MSOFormula) :
    ∀ x ∈ (msoBigOr fs).freeFOVars, ∃ φ ∈ fs, x ∈ φ.freeFOVars := by
  induction fs with
  | nil => simp [msoBigOr]
  | cons φ rest ih =>
    intro x hx
    simp only [msoBigOr, msoOr, msoNot, MSOFormula.freeFOVars_imp, MSOFormula.freeFOVars_falsum,
      Finset.union_empty, Finset.mem_union] at hx
    rcases hx with hφ | hrest
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · obtain ⟨ψ, hψ, hxψ⟩ := ih x hrest
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, hxψ⟩

private theorem freeSOVars_msoBigOr (fs : List MSOFormula) :
    ∀ X ∈ (msoBigOr fs).freeSOVars, ∃ φ ∈ fs, X ∈ φ.freeSOVars := by
  induction fs with
  | nil => simp [msoBigOr]
  | cons φ rest ih =>
    intro X hX
    simp only [msoBigOr, msoOr, msoNot, MSOFormula.freeSOVars_imp, MSOFormula.freeSOVars_falsum,
      Finset.union_empty, Finset.mem_union] at hX
    rcases hX with hφ | hrest
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · obtain ⟨ψ, hψ, hXψ⟩ := ih X hrest
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, hXψ⟩

private theorem freeFOVars_msoExSetList (Xs : List ℕ) (φ : MSOFormula) :
    (msoExSetList Xs φ).freeFOVars = φ.freeFOVars := by
  induction Xs with
  | nil => rfl
  | cons X rest ih => simpa [msoExSetList] using ih

private theorem freeSOVars_msoExSetList (Xs : List ℕ) (φ : MSOFormula) (Z : ℕ) :
    Z ∈ (msoExSetList Xs φ).freeSOVars ↔ Z ∈ φ.freeSOVars ∧ Z ∉ Xs := by
  induction Xs with
  | nil => simp [msoExSetList]
  | cons X rest ih =>
    simp only [msoExSetList, MSOFormula.freeSOVars_exSet, Finset.mem_erase, List.mem_cons,
      not_or, ih]
    tauto

/-- Every `ω`-regular language is `MSO`-definable (Büchi's theorem, `←`). -/
theorem msoDefinable_of_isRegular {β : Type} [Fintype β] {K : ωLanguage β}
    (hK : K.IsRegular) : MSODefinable K := by
  classical
  rw [msoDefinable_iff]
  rw [ωLanguage.isRegular_iff.{0, 0}] at hK
  obtain ⟨σ, hfin, na, hlang⟩ := hK
  let _ : Fintype σ := Fintype.ofFinite σ
  let q := Fintype.card σ
  let eqvσ := Fintype.equivFin σ
  let eqvβ := Fintype.equivFin β
  let Ys : β → ℕ := fun b ↦ 2 * (eqvβ b).1
  have hYs_inj : Function.Injective Ys := fun a b h ↦
    eqvβ.injective (Fin.ext (by dsimp [Ys] at h; omega))
  let stVars : Fin q → ℕ := fun i ↦ 1 + 2 * i.1
  have hst_inj : Function.Injective stVars := fun a b h ↦ Fin.ext (by dsimp [stVars] at h; omega)
  let partF : MSOFormula :=
    msoAll 0 (msoAnd
      (msoBigOr (List.ofFn fun i : Fin q ↦ .mem 0 (stVars i)))
      (msoBigAnd (List.ofFn fun i : Fin q ↦
        msoBigAnd (List.ofFn fun j : Fin q ↦
          if i = j then msoTop
          else .imp (.mem 0 (stVars i)) (msoNot (.mem 0 (stVars j)))))))
  let startF : MSOFormula :=
    .ex 0 (msoAnd (msoAll 1 (msoNot (.lt 1 0)))
      (msoBigOr (List.ofFn fun i : Fin q ↦
        if eqvσ.symm i ∈ na.start then .mem 0 (stVars i) else .falsum)))
  let succF : MSOFormula :=
    msoAnd (.lt 0 1) (msoAll 2 (msoNot (msoAnd (.lt 0 2) (.lt 2 1))))
  let transF : MSOFormula :=
    msoAll 0 (msoAll 1 (.imp succF
      (msoBigOr (List.ofFn fun i : Fin q ↦
        msoBigOr (List.ofFn fun a : Fin (Fintype.card β) ↦
          msoBigOr (List.ofFn fun j : Fin q ↦
            if na.Tr (eqvσ.symm i) (eqvβ.symm a) (eqvσ.symm j) then
              msoAnd (.mem 0 (Ys (eqvβ.symm a)))
                (msoAnd (.mem 0 (stVars i)) (.mem 1 (stVars j)))
            else .falsum))))))
  let accF : MSOFormula :=
    msoAll 0 (.ex 1 (msoAnd (.lt 0 1)
      (msoBigOr (List.ofFn fun i : Fin q ↦
        if eqvσ.symm i ∈ na.accept then .mem 1 (stVars i) else .falsum))))
  let bodyF : MSOFormula := msoBigAnd [partF, startF, transF, accF]
  let φ : MSOFormula := msoExSetList (List.ofFn stVars) bodyF
  refine ⟨φ, Ys, hYs_inj, ?_, ?_, ?_⟩
  · -- `φ.freeFOVars = ∅`
    rw [freeFOVars_msoExSetList]
    ext w
    simp only [Finset.notMem_empty, iff_false]
    intro hw
    obtain ⟨ψ, hψ, hwψ⟩ := freeFOVars_msoBigAnd _ w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl
    · simp only [partF, msoAll, msoAnd, msoNot, MSOFormula.freeFOVars_imp,
        MSOFormula.freeFOVars_ex, MSOFormula.freeFOVars_falsum, Finset.union_empty,
        Finset.mem_erase, Finset.mem_union] at hwψ
      rcases hwψ with ⟨h0, hor | hand⟩
      · obtain ⟨f, hf, hwf⟩ := freeFOVars_msoBigOr _ w hor
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
        simp only [MSOFormula.freeFOVars_mem, Finset.mem_singleton] at hwf
        exact h0 hwf
      · obtain ⟨f, hf, hwf⟩ := freeFOVars_msoBigAnd _ w hand
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
        obtain ⟨g, hg, hwg⟩ := freeFOVars_msoBigAnd _ w hwf
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
        split_ifs at hwg
        · simp [msoTop, msoNot] at hwg
        · simp only [MSOFormula.freeFOVars_imp, MSOFormula.freeFOVars_mem,
            MSOFormula.freeFOVars_falsum, Finset.union_empty, Finset.union_idempotent,
            Finset.mem_singleton] at hwg
          exact h0 hwg
    · simp only [startF, msoAnd, msoAll, msoNot, MSOFormula.freeFOVars_ex,
        MSOFormula.freeFOVars_imp, MSOFormula.freeFOVars_lt, MSOFormula.freeFOVars_falsum,
        Finset.union_empty, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hwψ
      rcases hwψ with ⟨h0, ⟨h1, rfl | rfl⟩ | hor⟩
      · exact h1 rfl
      · exact h0 rfl
      · obtain ⟨f, hf, hwf⟩ := freeFOVars_msoBigOr _ w hor
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
        split_ifs at hwf
        · simp only [MSOFormula.freeFOVars_mem, Finset.mem_singleton] at hwf; exact h0 hwf
        · simp at hwf
    · simp only [transF, succF, msoAll, msoAnd, msoNot, MSOFormula.freeFOVars_imp,
        MSOFormula.freeFOVars_ex, MSOFormula.freeFOVars_lt, MSOFormula.freeFOVars_falsum,
        Finset.union_empty, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hwψ
      rcases hwψ with ⟨h0, h1, ((rfl | rfl) | ⟨h2, (rfl | rfl) | (rfl | rfl)⟩) | hor⟩
      · exact h0 rfl
      · exact h1 rfl
      · exact h0 rfl
      · exact h2 rfl
      · exact h2 rfl
      · exact h1 rfl
      · obtain ⟨f₁, hf₁, hw₁⟩ := freeFOVars_msoBigOr _ w hor
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf₁
        obtain ⟨f₂, hf₂, hw₂⟩ := freeFOVars_msoBigOr _ w hw₁
        obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf₂
        obtain ⟨f₃, hf₃, hw₃⟩ := freeFOVars_msoBigOr _ w hw₂
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf₃
        split_ifs at hw₃
        · simp only [MSOFormula.freeFOVars_imp, MSOFormula.freeFOVars_mem,
            MSOFormula.freeFOVars_falsum, Finset.union_empty, Finset.mem_union,
            Finset.mem_singleton] at hw₃
          rcases hw₃ with rfl | rfl | rfl <;> contradiction
        · simp at hw₃
    · simp only [accF, msoAll, msoAnd, msoNot, MSOFormula.freeFOVars_ex,
        MSOFormula.freeFOVars_imp, MSOFormula.freeFOVars_lt, MSOFormula.freeFOVars_falsum,
        Finset.union_empty, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hwψ
      rcases hwψ with ⟨h0, h1, (rfl | rfl) | hor⟩
      · exact h0 rfl
      · exact h1 rfl
      · obtain ⟨f, hf, hwf⟩ := freeFOVars_msoBigOr _ w hor
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
        split_ifs at hwf
        · simp only [MSOFormula.freeFOVars_mem, Finset.mem_singleton] at hwf; exact h1 hwf
        · simp at hwf
  · -- `φ.freeSOVars ⊆ Finset.univ.image Ys`
    intro Z hZ
    rw [freeSOVars_msoExSetList] at hZ
    obtain ⟨hZbody, hZnotst⟩ := hZ
    obtain ⟨ψ, hψ, hZψ⟩ := freeSOVars_msoBigAnd _ Z hZbody
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl
    · simp only [partF, msoAll, msoAnd, msoNot, MSOFormula.freeSOVars_imp,
        MSOFormula.freeSOVars_ex, MSOFormula.freeSOVars_falsum, Finset.union_empty,
        Finset.mem_union] at hZψ
      rcases hZψ with hor | hand
      · obtain ⟨f, hf, hZf⟩ := freeSOVars_msoBigOr _ Z hor
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
        simp only [MSOFormula.freeSOVars_mem, Finset.mem_singleton] at hZf; subst hZf
        exact False.elim (hZnotst (List.mem_ofFn.2 ⟨i, rfl⟩))
      · obtain ⟨f, hf, hZf⟩ := freeSOVars_msoBigAnd _ Z hand
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
        obtain ⟨g, hg, hZg⟩ := freeSOVars_msoBigAnd _ Z hZf
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
        split_ifs at hZg
        · simp [msoTop, msoNot] at hZg
        · simp only [MSOFormula.freeSOVars_imp, MSOFormula.freeSOVars_mem,
            MSOFormula.freeSOVars_falsum, Finset.union_empty, Finset.mem_union,
            Finset.mem_singleton] at hZg
          rcases hZg with rfl | rfl
          · exact False.elim (hZnotst (List.mem_ofFn.2 ⟨i, rfl⟩))
          · exact False.elim (hZnotst (List.mem_ofFn.2 ⟨j, rfl⟩))
    · simp only [startF, msoAnd, msoAll, msoNot, MSOFormula.freeSOVars_ex,
        MSOFormula.freeSOVars_imp, MSOFormula.freeSOVars_lt, MSOFormula.freeSOVars_falsum,
        Finset.union_empty, Finset.empty_union] at hZψ
      obtain ⟨f, hf, hZf⟩ := freeSOVars_msoBigOr _ Z hZψ
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
      split_ifs at hZf
      · simp only [MSOFormula.freeSOVars_mem, Finset.mem_singleton] at hZf; subst hZf
        exact False.elim (hZnotst (List.mem_ofFn.2 ⟨i, rfl⟩))
      · simp at hZf
    · simp only [transF, succF, msoAll, msoAnd, msoNot, MSOFormula.freeSOVars_imp,
        MSOFormula.freeSOVars_ex, MSOFormula.freeSOVars_lt, MSOFormula.freeSOVars_falsum,
        Finset.union_empty, Finset.empty_union] at hZψ
      obtain ⟨f₁, hf₁, hZ₁⟩ := freeSOVars_msoBigOr _ Z hZψ
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf₁
      obtain ⟨f₂, hf₂, hZ₂⟩ := freeSOVars_msoBigOr _ Z hZ₁
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf₂
      obtain ⟨f₃, hf₃, hZ₃⟩ := freeSOVars_msoBigOr _ Z hZ₂
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf₃
      split_ifs at hZ₃
      · simp only [MSOFormula.freeSOVars_imp, MSOFormula.freeSOVars_mem,
          MSOFormula.freeSOVars_falsum, Finset.union_empty, Finset.mem_union,
          Finset.mem_singleton] at hZ₃
        rcases hZ₃ with rfl | rfl | rfl
        · exact Finset.mem_image.2 ⟨eqvβ.symm a, Finset.mem_univ _, rfl⟩
        · exact False.elim (hZnotst (List.mem_ofFn.2 ⟨i, rfl⟩))
        · exact False.elim (hZnotst (List.mem_ofFn.2 ⟨j, rfl⟩))
      · simp at hZ₃
    · simp only [accF, msoAll, msoAnd, msoNot, MSOFormula.freeSOVars_ex,
        MSOFormula.freeSOVars_imp, MSOFormula.freeSOVars_lt, MSOFormula.freeSOVars_falsum,
        Finset.union_empty, Finset.empty_union] at hZψ
      obtain ⟨f, hf, hZf⟩ := freeSOVars_msoBigOr _ Z hZψ
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
      split_ifs at hZf
      · simp only [MSOFormula.freeSOVars_mem, Finset.mem_singleton] at hZf; subst hZf
        exact False.elim (hZnotst (List.mem_ofFn.2 ⟨i, rfl⟩))
      · simp at hZf
  · -- Semantics: `u ∈ K ↔ φ.Realize (fun _ ↦ 0) (wordEnv Ys u)`
    intro u
    rw [← hlang, ωAcceptor.mem_language]
    change (∃ ss, na.Run u ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept) ↔
      (msoExSetList (List.ofFn stVars) bodyF).Realize (fun _ ↦ 0) (wordEnv Ys u)
    rw [msoExSetList_realize hst_inj]
    have hV_st : ∀ (F : Fin q → Set ℕ) (i : Fin q),
        updateFin (wordEnv Ys u) stVars F (stVars i) = F i := fun F i ↦
      updateFin_apply_of_injective _ hst_inj F i
    have hV_Y : ∀ (F : Fin q → Set ℕ) (b : β),
        updateFin (wordEnv Ys u) stVars F (Ys b) = wordEnv Ys u (Ys b) := fun F b ↦
      updateFin_apply_of_notMem _ F (fun i ↦ by dsimp [stVars, Ys]; omega)
    have hsucc_iff : ∀ (x y : ℕ), (x < y ∧ ∀ z : ℕ, ¬ (x < z ∧ z < y)) ↔ y = x + 1 := by
      intro x y
      constructor
      · rintro ⟨hlt, hno⟩
        by_contra hne
        exact hno (x + 1) ⟨by omega, by omega⟩
      · rintro rfl
        exact ⟨by omega, fun z ⟨h1, h2⟩ ↦ by omega⟩
    constructor
    · rintro ⟨ss, hrun, hacc⟩
      let F : Fin q → Set ℕ := fun i ↦ {k : ℕ | ss k = eqvσ.symm i}
      refine ⟨F, ?_⟩
      simp only [bodyF, msoToPlus_realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- `partF`
        simp only [partF, msoToPlus_realize_all, msoToPlus_realize_and, msoToPlus_realize_bigOr,
          msoToPlus_realize_bigAnd, List.mem_ofFn, exists_exists_eq_and, forall_exists_index,
          forall_apply_eq_imp_iff, MSOFormula.realize_mem, Function.update_self, hV_st]
        intro p
        refine ⟨⟨eqvσ (ss p), by simp [F]⟩, fun i j ↦ ?_⟩
        split_ifs with hij
        · simp [msoTop, msoNot]
        · simp only [MSOFormula.realize_imp, MSOFormula.realize_mem, msoToPlus_realize_not,
            Function.update_self, hV_st, F, Set.mem_ofPred_eq]
          intro hi hj
          exact hij (eqvσ.symm.injective (hi.symm.trans hj))
      · -- `startF`
        simp only [startF, MSOFormula.realize_ex, msoToPlus_realize_and, msoToPlus_realize_all,
          msoToPlus_realize_not, MSOFormula.realize_lt, msoToPlus_realize_bigOr, List.mem_ofFn,
          exists_exists_eq_and, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
        refine ⟨0, fun a ↦ Nat.not_lt_zero a, eqvσ (ss 0), ?_⟩
        simp only [Equiv.symm_apply_apply, hrun.start, ↓reduceIte, MSOFormula.realize_mem,
          Function.update_self, hV_st]
        simp [F]
      · -- `transF`
        simp only [transF, succF, msoToPlus_realize_all, MSOFormula.realize_imp,
          msoToPlus_realize_and, msoToPlus_realize_not, MSOFormula.realize_lt,
          msoToPlus_realize_bigOr, List.mem_ofFn, exists_exists_eq_and,
          Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
          Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
        intro x y hxy
        have hyx : y = x + 1 := (hsucc_iff x y).1 hxy
        subst hyx
        refine ⟨eqvσ (ss x), eqvβ (u x), eqvσ (ss (x + 1)), ?_⟩
        have htr : na.Tr (eqvσ.symm (eqvσ (ss x))) (eqvβ.symm (eqvβ (u x)))
            (eqvσ.symm (eqvσ (ss (x + 1)))) := by simpa using hrun.trans x
        simp only [htr, ↓reduceIte, msoToPlus_realize_and, MSOFormula.realize_mem,
          Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), hV_st, hV_Y]
        refine ⟨?_, by simp [F], by simp [F]⟩
        rw [mem_wordEnv_iff hYs_inj]
        simp
      · -- `accF`
        simp only [accF, msoToPlus_realize_all, MSOFormula.realize_ex, msoToPlus_realize_and,
          MSOFormula.realize_lt, msoToPlus_realize_bigOr, List.mem_ofFn, exists_exists_eq_and,
          Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
        rw [Filter.frequently_atTop] at hacc
        intro x
        obtain ⟨y, hy, hya⟩ := hacc (x + 1)
        refine ⟨y, by omega, eqvσ (ss y), ?_⟩
        simp only [Equiv.symm_apply_apply, hya, ↓reduceIte, MSOFormula.realize_mem,
          Function.update_self, hV_st]
        simp [F]
    · rintro ⟨F, hbody⟩
      simp only [bodyF, msoToPlus_realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hbody
      obtain ⟨hpart, hstart, htrans, hacc⟩ := hbody
      simp only [partF, msoToPlus_realize_all, msoToPlus_realize_and, msoToPlus_realize_bigOr,
        msoToPlus_realize_bigAnd, List.mem_ofFn, exists_exists_eq_and, forall_exists_index,
        forall_apply_eq_imp_iff, MSOFormula.realize_mem, Function.update_self, hV_st] at hpart
      have hss_ex : ∀ p : ℕ, ∃ i : Fin q, p ∈ F i := fun p ↦ (hpart p).1
      have hss_uniq : ∀ p (i j : Fin q), p ∈ F i → p ∈ F j → i = j := by
        intro p i j hi hj
        by_contra hne
        have h1 := (hpart p).2 i j
        simp only [hne, ↓reduceIte, MSOFormula.realize_imp, MSOFormula.realize_mem,
          msoToPlus_realize_not, Function.update_self, hV_st] at h1
        exact h1 hi hj
      let ss : ωSequence σ := ωSequence.mk fun p ↦ eqvσ.symm (Classical.choose (hss_ex p))
      have hss_mem : ∀ p i, p ∈ F i ↔ ss p = eqvσ.symm i := fun p i ↦ by
        have hch := Classical.choose_spec (hss_ex p)
        constructor
        · intro hi
          have heq := hss_uniq p (Classical.choose (hss_ex p)) i hch hi
          simp [ss, heq]
        · intro heq
          have heq' : Classical.choose (hss_ex p) = i := eqvσ.symm.injective heq
          rwa [← heq']
      refine ⟨ss, ⟨?_, ?_⟩, ?_⟩
      · -- `ss 0 ∈ na.start`
        simp only [startF, MSOFormula.realize_ex, msoToPlus_realize_and, msoToPlus_realize_all,
          msoToPlus_realize_not, MSOFormula.realize_lt, msoToPlus_realize_bigOr, List.mem_ofFn,
          exists_exists_eq_and, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at hstart
        obtain ⟨x, hx0, i, hi⟩ := hstart
        have hx : x = 0 := by
          by_contra hne
          exact hx0 0 (by omega)
        subst hx
        split_ifs at hi with hst
        · simp only [MSOFormula.realize_mem, Function.update_self, hV_st] at hi
          rwa [(hss_mem 0 i).1 hi]
        · simp at hi
      · -- `na.OmegaExecution ss u`
        intro x
        simp only [transF, succF, msoToPlus_realize_all, MSOFormula.realize_imp,
          msoToPlus_realize_and, msoToPlus_realize_not, MSOFormula.realize_lt,
          msoToPlus_realize_bigOr, List.mem_ofFn, exists_exists_eq_and,
          Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
          Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at htrans
        obtain ⟨i, a, j, hstep⟩ := htrans x (x + 1) ((hsucc_iff x (x + 1)).2 rfl)
        split_ifs at hstep with htr
        · simp only [msoToPlus_realize_and, MSOFormula.realize_mem, Function.update_self,
            Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), hV_st, hV_Y] at hstep
          have hu : u x = eqvβ.symm a := (mem_wordEnv_iff hYs_inj u (eqvβ.symm a) x).1 hstep.1
          have hi := (hss_mem x i).1 hstep.2.1
          have hj := (hss_mem (x + 1) j).1 hstep.2.2
          rwa [hi, hu, hj]
        · simp at hstep
      · -- `∃ᶠ k in atTop, ss k ∈ na.accept`
        rw [Filter.frequently_atTop]
        simp only [accF, msoToPlus_realize_all, MSOFormula.realize_ex, msoToPlus_realize_and,
          MSOFormula.realize_lt, msoToPlus_realize_bigOr, List.mem_ofFn, exists_exists_eq_and,
          Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at hacc
        intro N
        obtain ⟨y, hy, i, hi⟩ := hacc N
        split_ifs at hi with hia
        · simp only [MSOFormula.realize_mem, Function.update_self, hV_st] at hi
          exact ⟨y, by omega, by rwa [(hss_mem y i).1 hi]⟩
        · simp at hi

/-- Büchi's theorem (`Buchi62`, `main.tex` Section 1): an `ω`-language over a finite alphabet is
definable in `MSO` if and only if it is `ω`-regular. -/
theorem msoDefinable_iff_isRegular {β : Type} [Fintype β] {K : ωLanguage β} :
    MSODefinable K ↔ K.IsRegular :=
  ⟨isRegular_of_msoDefinable, msoDefinable_of_isRegular⟩

/-- Every `MSO+L`-definable `ω`-language belongs to `MSOPlusLClosure L`. -/
theorem msoPlusLClosure_of_msoPlusLDefinable {α β : Type} [Fintype α] [Fintype β]
    {L : ωLanguage α} {K : ωLanguage β} (hK : MSOPlusLDefinable L K) :
    MSOPlusLClosure L K := by
  rw [msoPlusLDefinable_iff] at hK
  obtain ⟨φ, Ys, hYs, hfo, hso, hdef⟩ := hK
  obtain ⟨hfo0, hsoN, hKeq⟩ := of_semLangL_enc hYs hfo hso hdef
  rw [hKeq]
  exact .preimage _ (semLangL_in_closure L (fun {γ} _ K ↦ MSOPlusLClosure L K)
    (fun h ↦ .regular h) (fun h ↦ .compl h) (fun h₁ h₂ ↦ .sup h₁ h₂)
    (fun {_ _} _ _ f {_} h ↦ .map f h) (fun {_ _} _ _ f {_} h ↦ .preimage f h)
    (fun h₁ h₂ ↦ .inf h₁ h₂)
    φ (fun Xs hso' ↦ semLangL_langPred_closure L _ _ Xs hso') 0 _ hfo0 hsoN)

end Papers.arxiv_2002_09393
