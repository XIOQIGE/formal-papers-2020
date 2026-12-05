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

public import Papers.arxiv_2002_09393.CongruenceGameFormula
public import Papers.arxiv_2002_09393.IntroExamples
public import Papers.arxiv_2002_09393.UnbCountBetweenFormula

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Equivalence of `MSO+U`, `MSO+langU`, and `MSO+langU'`, and Corollary 4.3

Proves that `MSO+U`, `MSO+langU`, and `MSO+langU'` define the exact same `ω`-languages over
`(ω, <)` (`arXiv:2002.09393`, Examples 1.2 & 1.5; Bojańczyk–Toruńczyk 2018, Theorem 1.3), and
deduces Corollary 4.3 (`MSO+U ⊆ MSO+L` whenever `L` is not `ω`-regular and has a neutral letter).

## Main definitions

* `elimUnb`: capture-free semantic translation `MSOPlusUFormula → MSOPlusLFormula Bool`.
* `langUToMSOPlusU`: structural translation `MSOPlusLFormula Bool → MSOPlusUFormula`.

## Main results

* `unb_iff_exists_limit`: Bolzano–Weierstrass elimination of the unbounding quantifier `U X, P X`.
* `realize_elimUnb`, `realize_langUToMSOPlusU`: formula-level equivalence of `MSO+U` and
  `MSO+langU`.
* `langU'_definable_in_msoPlusLangU`, `langU_definable_in_msoPlusLangU'`,
  `langU'_definable_in_msoPlusU`: mutual definability of `langU` and `langU'`.
* `msoPlusUDefinable_iff_msoPlusLangUDefinable`, `msoPlusUDefinable_iff_msoPlusLangU'Definable`,
  `msoPlusLangUDefinable_iff_msoPlusLangU'Definable`: Examples 1.2 & 1.5.
* `msoPlusU_subset_msoPlusL`: Corollary 4.3 (`cor:u`).
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib

/-! ### Bolzano–Weierstrass elimination of `MSOPlusUFormula.unb` -/

/-- Semantic equivalence eliminating the unbounding quantifier `U X, P X` into `HasUnbCountBetween`
and set infinity (via sequential compactness of `2^ℕ`). -/
theorem unb_iff_exists_limit (P : Set ℕ → Prop) :
    (∀ n : ℕ, ∃ S : Finset ℕ, n ≤ S.card ∧ P (S : Set ℕ)) ↔
    ∃ (Xstar A B : Set ℕ), B.Infinite ∧
      (Xstar.Infinite ∨ HasUnbCountBetween A B) ∧
      ∀ x y, ConsecIn B x y →
        P {z | (z < x ∧ z ∈ Xstar) ∨ (x ≤ z ∧ z < y ∧ z ∈ A)} := by
  classical
  constructor
  · intro hU
    choose S hScard hSP using hU
    let step : ℕ → Set ℕ → Set ℕ := fun k I ↦
      @ite _ {i ∈ I | k ∈ S i}.Infinite (Classical.propDecidable _)
        {i ∈ I | k ∈ S i} {i ∈ I | k ∉ S i}
    let I : ℕ → Set ℕ := Nat.rec Set.univ (fun k prev ↦ step k prev)
    have hI_inf : ∀ k, (I k).Infinite := by
      intro k
      induction k with
      | zero => exact Set.infinite_univ
      | succ k ih =>
        change (step k (I k)).Infinite
        dsimp only [step]
        by_cases hpos : {i ∈ I k | k ∈ S i}.Infinite
        · simp only [hpos, ↓reduceIte]
        · simp only [hpos, ↓reduceIte]
          have hunion : {i ∈ I k | k ∈ S i} ∪ {i ∈ I k | k ∉ S i} = I k := by
            ext i; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
          by_contra hneg
          exact ih (hunion ▸ (Set.not_infinite.1 hpos).union (Set.not_infinite.1 hneg))
    have hI_anti : ∀ k, I (k + 1) ⊆ I k := by
      intro k i hi
      change i ∈ step k (I k) at hi
      unfold step at hi
      split_ifs at hi <;> exact hi.1
    have hI_mono : ∀ {a b}, a ≤ b → I b ⊆ I a := by
      intro a b hab
      induction hab with
      | refl => exact Set.Subset.rfl
      | step _ ih => exact Set.Subset.trans (hI_anti _) ih
    let Xstar : Set ℕ := {k | {i ∈ I k | k ∈ S i}.Infinite}
    have hagree : ∀ M i k, i ∈ I M → k < M → (k ∈ S i ↔ k ∈ Xstar) := by
      intro M i k hiM hkM
      have hi_succ : i ∈ I (k + 1) := hI_mono (Nat.succ_le_of_lt hkM) hiM
      change i ∈ step k (I k) at hi_succ
      unfold step at hi_succ
      by_cases hpos : {j ∈ I k | k ∈ S j}.Infinite
      · simp only [hpos, ↓reduceIte, Set.mem_ofPred_eq] at hi_succ
        exact ⟨fun _ ↦ hpos, fun _ ↦ hi_succ.2⟩
      · simp only [hpos, ↓reduceIte, Set.mem_ofPred_eq] at hi_succ
        exact ⟨fun h ↦ absurd h hi_succ.2, fun h ↦ absurd h hpos⟩
    have hpick : ∀ m r : ℕ, ∃ idx ∈ I m, m + r ≤ idx := fun m r ↦ by
      obtain ⟨idx, hidxI, hidxgt⟩ := (hI_inf m).exists_gt (m + r)
      exact ⟨idx, hidxI, le_of_lt hidxgt⟩
    choose pick hpickI hpickGe using hpick
    let recPair : ℕ → ℕ × ℕ :=
      Nat.rec (0, pick 0 0) (fun r prev ↦
        let mNext := max (prev.1 + 1) ((S prev.2).sup id + 1)
        (mNext, pick mNext (r + 1)))
    let m : ℕ → ℕ := fun r ↦ (recPair r).1
    let idx : ℕ → ℕ := fun r ↦ (recPair r).2
    have hidxI : ∀ r, idx r ∈ I (m r) := fun r ↦ by
      cases r with
      | zero => exact hpickI 0 0
      | succ r => exact hpickI _ (r + 1)
    have hidxGe : ∀ r, m r + r ≤ idx r := fun r ↦ by
      cases r with
      | zero => exact hpickGe 0 0
      | succ r => exact hpickGe _ (r + 1)
    have hm_succ : ∀ r, m (r + 1) = max (m r + 1) ((S (idx r)).sup id + 1) := fun _ ↦ rfl
    have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun r ↦ by
      rw [hm_succ r]; omega
    have hS_lt : ∀ r z, z ∈ S (idx r) → z < m (r + 1) := fun r z hz ↦ by
      have hle : z ≤ (S (idx r)).sup id := Finset.le_sup (f := id) hz
      rw [hm_succ r]; omega
    let B : Set ℕ := Set.range m
    let A : Set ℕ := {z | ∃ r, m r ≤ z ∧ z < m (r + 1) ∧ z ∈ S (idx r)}
    have hB_inf : B.Infinite := Set.infinite_range_of_injective hm_strict.injective
    have hconsec_eq : ∀ x y, ConsecIn B x y → ∃ r, x = m r ∧ y = m (r + 1) := by
      intro x y hxy
      rw [consecIn_iff] at hxy
      rcases hxy with ⟨⟨r, rfl⟩, ⟨s, rfl⟩, hlt, hno⟩
      have hrs : r < s := hm_strict.lt_iff_lt.1 hlt
      have hs : s = r + 1 := by
        by_contra hne
        exact hno (m (r + 1)) (hm_strict (Nat.lt_succ_self r))
          (hm_strict (show r + 1 < s by omega)) ⟨r + 1, rfl⟩
      exact ⟨r, rfl, by rw [hs]⟩
    have hconsec_mk : ∀ r, ConsecIn B (m r) (m (r + 1)) := by
      intro r
      rw [consecIn_iff]
      refine ⟨⟨r, rfl⟩, ⟨r + 1, rfl⟩, hm_strict (Nat.lt_succ_self r), ?_⟩
      rintro z h1 h2 ⟨k, rfl⟩
      have h1' : r < k := hm_strict.lt_iff_lt.1 h1
      have h2' : k < r + 1 := hm_strict.lt_iff_lt.1 h2
      omega
    have hA_slice : ∀ r z, m r ≤ z → z < m (r + 1) → (z ∈ A ↔ z ∈ S (idx r)) := by
      intro r z h1 h2
      constructor
      · rintro ⟨r', h1', h2', hz'⟩
        have hrr' : r' = r := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : m (r' + 1) ≤ m r := hm_strict.monotone (show r' + 1 ≤ r by omega)
            omega
          · have : m (r + 1) ≤ m r' := hm_strict.monotone (show r + 1 ≤ r' by omega)
            omega
        rwa [hrr'] at hz'
      · intro hz; exact ⟨r, h1, h2, hz⟩
    have hset_eq : ∀ r,
        {z | (z < m r ∧ z ∈ Xstar) ∨ (m r ≤ z ∧ z < m (r + 1) ∧ z ∈ A)} = (S (idx r) : Set ℕ) := by
      intro r
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_coe]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
        · exact (hagree (m r) (idx r) z (hidxI r) h1).2 h2
        · exact (hA_slice r z h1 h2).1 h3
      · intro hz
        by_cases h1 : z < m r
        · exact Or.inl ⟨h1, (hagree (m r) (idx r) z (hidxI r) h1).1 hz⟩
        · exact Or.inr ⟨by omega, hS_lt r z hz, (hA_slice r z (by omega) (hS_lt r z hz)).2 hz⟩
    refine ⟨Xstar, A, B, hB_inf, ?_, fun x y hxy ↦ ?_⟩
    · by_cases hXinf : Xstar.Infinite
      · exact Or.inl hXinf
      · right
        rw [hasUnbCountBetween_iff_Ico]
        refine ⟨hB_inf, fun n ↦ ?_⟩
        have hXfin : Xstar.Finite := Set.not_infinite.1 hXinf
        let Fstar := hXfin.toFinset
        let r := n + Fstar.card
        refine ⟨m r, m (r + 1), hconsec_mk r, ?_⟩
        have hcardS : r ≤ (S (idx r)).card := le_trans (Nat.le_add_left r (m r))
          (le_trans (hidxGe r) (hScard (idx r)))
        have hsub : S (idx r) ⊆ Fstar ∪
            (Finset.Ico (m r) (m (r + 1))).filter
              (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _)) := by
          intro z hz
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, decide_eq_true_eq,
            Fstar, Set.Finite.mem_toFinset]
          by_cases h1 : z < m r
          · exact Or.inl ((hagree (m r) (idx r) z (hidxI r) h1).1 hz)
          · exact Or.inr ⟨⟨by omega, hS_lt r z hz⟩, (hA_slice r z (by omega) (hS_lt r z hz)).2 hz⟩
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        omega
    · obtain ⟨r, rfl, rfl⟩ := hconsec_eq x y hxy
      rw [hset_eq r]
      exact hSP (idx r)
  · rintro ⟨Xstar, A, B, hBinf, hdisj, hP⟩ n
    rcases hdisj with hXinf | hUnb
    · obtain ⟨F, hFX, hFcard⟩ := hXinf.exists_subset_card_eq n
      let M := F.sup id + 1
      obtain ⟨x, hxB, hMx⟩ := hBinf.exists_gt M
      have habove : ∃ y : ℕ, y ∈ B ∧ x < y := by
        obtain ⟨y, hyB, hxy⟩ := hBinf.exists_gt x
        exact ⟨y, hyB, hxy⟩
      let y := Nat.find habove
      have hySpec := Nat.find_spec habove
      have hxy : ConsecIn B x y := by
        rw [consecIn_iff]
        exact ⟨hxB, hySpec.1, hySpec.2, fun z hxz hzy hzB ↦ Nat.find_min habove hzy ⟨hzB, hxz⟩⟩
      let Z := (Finset.range y).filter (fun z ↦
        @decide ((z < x ∧ z ∈ Xstar) ∨ (x ≤ z ∧ z < y ∧ z ∈ A)) (Classical.propDecidable _))
      have hZcoe : (Z : Set ℕ) = {z | (z < x ∧ z ∈ Xstar) ∨ (x ≤ z ∧ z < y ∧ z ∈ A)} := by
        ext z
        simp only [Z, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq,
          decide_eq_true_eq, and_iff_right_iff_imp]
        rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
        · exact lt_trans h1 hySpec.2
        · exact h2
      have hFZ : F ⊆ Z := by
        intro z hz
        simp only [Z, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
        have hzM : z < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) hz)
        exact ⟨lt_trans (lt_trans hzM hMx) hySpec.2, Or.inl ⟨lt_trans hzM hMx, hFX hz⟩⟩
      exact ⟨Z, by rw [← hFcard]; exact Finset.card_le_card hFZ, hZcoe ▸ hP x y hxy⟩
    · obtain ⟨x, y, hxy, hcard⟩ := ((hasUnbCountBetween_iff A B).1 hUnb).2 n
      have hxy' := (consecIn_iff B x y).1 hxy
      let Z := (Finset.range y).filter (fun z ↦
        @decide ((z < x ∧ z ∈ Xstar) ∨ (x ≤ z ∧ z < y ∧ z ∈ A)) (Classical.propDecidable _))
      have hZcoe : (Z : Set ℕ) = {z | (z < x ∧ z ∈ Xstar) ∨ (x ≤ z ∧ z < y ∧ z ∈ A)} := by
        ext z
        simp only [Z, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq,
          decide_eq_true_eq, and_iff_right_iff_imp]
        rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
        · exact lt_trans h1 hxy'.2.2.1
        · exact h2
      have hsub : (Finset.Ioo x y).filter
          (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _)) ⊆ Z := by
        intro z hz
        simp only [Z, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range,
          decide_eq_true_eq] at hz ⊢
        exact ⟨hz.1.2, Or.inr ⟨le_of_lt hz.1.1, hz.1.2, hz.2⟩⟩
      exact ⟨Z, le_trans hcard (Finset.card_le_card hsub), hZcoe ▸ hP x y hxy⟩

/-- Capture-free translation from `MSOPlusUFormula` to `MSOPlusLFormula Bool` (evaluated at
`langU`). -/
def elimUnb : MSOPlusUFormula → MSOPlusLFormula Bool
  | .lt x y => .lt x y
  | .mem x X => .mem x X
  | .falsum => .falsum
  | .imp φ ψ => .imp (elimUnb φ) (elimUnb ψ)
  | .ex x φ => .ex x (elimUnb φ)
  | .exSet X φ => .exSet X (elimUnb φ)
  | .unb X φ =>
    let φ' := elimUnb φ
    let baseSO := max X (φ'.freeSOVars.sup id) + 1
    let vXstar := baseSO
    let vA := baseSO + 1
    let vB := baseSO + 2
    let baseFO := φ'.freeFOVars.sup id + 1
    let fx := baseFO
    let fy := baseFO + 1
    let fz := baseFO + 2
    let consecF : MSOPlusLFormula Bool := .bigAnd [
      .mem fx vB, .mem fy vB, .lt fx fy,
      .all fz (.imp (.and (.lt fx fz) (.lt fz fy)) (.not (.mem fz vB)))
    ]
    let defX : MSOPlusLFormula Bool :=
      .all fz (.iff (.mem fz X)
        (.or (.and (.lt fz fx) (.mem fz vXstar))
          (.and (.le fx fz) (.and (.lt fz fy) (.mem fz vA)))))
    .exSet vXstar (.exSet vA (.exSet vB (.bigAnd [
      isInfiniteFormula vB,
      .or (isInfiniteFormula vXstar) (unbCountBetweenFormula vA vB),
      .all fx (.all fy (.imp consecF (.exSet X (.and defX φ'))))
    ])))

/-- Free FO variables of `elimUnb φ` are contained in `φ.freeFOVars`. -/
theorem freeFOVars_elimUnb (φ : MSOPlusUFormula) :
    (elimUnb φ).freeFOVars ⊆ φ.freeFOVars := by
  induction φ with
  | lt _ _ => simp [elimUnb]
  | mem _ _ => simp [elimUnb]
  | falsum => simp [elimUnb]
  | imp φ ψ ih₁ ih₂ =>
    intro a ha
    simp only [elimUnb, MSOPlusLFormula.freeFOVars_imp, MSOPlusUFormula.freeFOVars_imp,
      Finset.mem_union] at ha ⊢
    exact ha.elim (fun h ↦ Or.inl (ih₁ h)) (fun h ↦ Or.inr (ih₂ h))
  | ex x φ ih =>
    intro a ha
    simp only [elimUnb, MSOPlusLFormula.freeFOVars_ex, MSOPlusUFormula.freeFOVars_ex,
      Finset.mem_erase] at ha ⊢
    exact ⟨ha.1, ih ha.2⟩
  | exSet X φ ih => simpa [elimUnb] using ih
  | unb X φ ih =>
    intro a ha
    simp only [elimUnb, MSOPlusLFormula.freeFOVars_exSet] at ha
    set φ' := elimUnb φ
    set baseFO := φ'.freeFOVars.sup id + 1
    have hbig := freeFOVars_bigAnd_subset (s := φ'.freeFOVars) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · simp [freeFOVars_isInfiniteFormula]
      · simp [freeFOVars_isInfiniteFormula, freeFOVars_unbCountBetweenFormula]
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          MSOPlusLFormula.freeFOVars_exSet, MSOPlusLFormula.freeFOVars_and,
          MSOPlusLFormula.freeFOVars_iff, MSOPlusLFormula.freeFOVars_mem,
          MSOPlusLFormula.freeFOVars_or, MSOPlusLFormula.freeFOVars_lt,
          MSOPlusLFormula.freeFOVars_le, Finset.mem_erase, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with ⟨hbx, hby, hcon | (⟨hbz, hdef⟩ | hφ')⟩
        · have := freeFOVars_bigAnd_subset (s := {baseFO, baseFO + 1}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl | rfl
            · intro c hc; simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc
              simp [hc]
            · intro c hc; simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc
              simp [hc]
            · intro c hc; simp only [MSOPlusLFormula.freeFOVars_lt] at hc; exact hc
            · intro c hc
              simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
                MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_lt,
                MSOPlusLFormula.freeFOVars_not, MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase,
                Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
              rcases hc with ⟨hc2, ((rfl | rfl) | (rfl | rfl)) | rfl⟩ <;> omega) hcon
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
        · rcases hdef with rfl | ((rfl | rfl) | rfl) | ((rfl | rfl) | ((rfl | rfl) | rfl)) <;>
            omega
        · exact hφ') ha
    rw [MSOPlusUFormula.freeFOVars_unb]
    exact ih hbig

/-- Free SO variables of `elimUnb φ` are contained in `φ.freeSOVars`. -/
theorem freeSOVars_elimUnb (φ : MSOPlusUFormula) :
    (elimUnb φ).freeSOVars ⊆ φ.freeSOVars := by
  induction φ with
  | lt _ _ => simp [elimUnb]
  | mem _ _ => simp [elimUnb]
  | falsum => simp [elimUnb]
  | imp φ ψ ih₁ ih₂ =>
    intro Z hZ
    simp only [elimUnb, MSOPlusLFormula.freeSOVars_imp, MSOPlusUFormula.freeSOVars_imp,
      Finset.mem_union] at hZ ⊢
    exact hZ.elim (fun h ↦ Or.inl (ih₁ h)) (fun h ↦ Or.inr (ih₂ h))
  | ex x φ ih => simpa [elimUnb] using ih
  | exSet X φ ih =>
    intro Z hZ
    simp only [elimUnb, MSOPlusLFormula.freeSOVars_exSet, MSOPlusUFormula.freeSOVars_exSet,
      Finset.mem_erase] at hZ ⊢
    exact ⟨hZ.1, ih hZ.2⟩
  | unb X φ ih =>
    intro Z hZ
    simp only [elimUnb, MSOPlusLFormula.freeSOVars_exSet, Finset.mem_erase] at hZ
    obtain ⟨hne1, hne2, hne3, hbig⟩ := hZ
    set φ' := elimUnb φ
    set baseSO := max X (φ'.freeSOVars.sup id) + 1
    have hsub := freeSOVars_bigAnd_subset
      (s := {baseSO, baseSO + 1, baseSO + 2} ∪ φ'.freeSOVars.erase X) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro W hW; simp [Finset.mem_singleton.1 (freeSOVars_isInfiniteFormula _ hW)]
      · intro W hW
        simp only [MSOPlusLFormula.freeSOVars_or, Finset.mem_union] at hW
        rcases hW with h1 | h2
        · simp [Finset.mem_singleton.1 (freeSOVars_isInfiniteFormula _ h1)]
        · have := freeSOVars_unbCountBetweenFormula _ _ h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> simp
      · intro W hW
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_exSet, MSOPlusLFormula.freeSOVars_and,
          MSOPlusLFormula.freeSOVars_iff, MSOPlusLFormula.freeSOVars_mem,
          MSOPlusLFormula.freeSOVars_or, MSOPlusLFormula.freeSOVars_lt,
          MSOPlusLFormula.freeSOVars_le, Finset.mem_union, Finset.mem_erase,
          Finset.mem_singleton, Finset.notMem_empty, false_or] at hW
        rcases hW with hcon | ⟨hneX, (rfl | rfl | rfl) | hφ'⟩
        · have := freeSOVars_bigAnd_subset (s := {baseSO + 2}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl | rfl
            · intro U hU; simp only [MSOPlusLFormula.freeSOVars_mem] at hU; exact hU
            · intro U hU; simp only [MSOPlusLFormula.freeSOVars_mem] at hU; exact hU
            · intro U hU; simp at hU
            · intro U hU
              simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
                MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_lt,
                MSOPlusLFormula.freeSOVars_not, MSOPlusLFormula.freeSOVars_mem,
                Finset.empty_union] at hU
              exact hU) hcon
          simp [Finset.mem_singleton.1 this]
        · exact absurd rfl hneX
        · simp
        · simp
        · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hneX, hφ'⟩)) hbig
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
      MSOPlusUFormula.freeSOVars_unb] at hsub ⊢
    rcases hsub with (rfl | rfl | rfl) | ⟨hneX, hφ'⟩
    · exact absurd rfl hne1
    · exact absurd rfl hne2
    · exact absurd rfl hne3
    · exact ⟨hneX, ih hφ'⟩

/-- Semantics of `elimUnb`: `MSO+U` translates faithfully into `MSO+langU`. -/
theorem realize_elimUnb (φ : MSOPlusUFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (elimUnb φ).Realize langU v V ↔ φ.Realize v V := by
  induction φ generalizing v V with
  | lt _ _ => simp [elimUnb]
  | mem _ _ => simp [elimUnb]
  | falsum => simp [elimUnb]
  | imp φ ψ ih₁ ih₂ =>
    simp only [elimUnb, MSOPlusLFormula.realize_imp, MSOPlusUFormula.realize_imp]
    exact imp_congr (ih₁ v V) (ih₂ v V)
  | ex x φ ih =>
    simp only [elimUnb, MSOPlusLFormula.realize_ex, MSOPlusUFormula.realize_ex]
    exact exists_congr fun a ↦ ih _ V
  | exSet X φ ih =>
    simp only [elimUnb, MSOPlusLFormula.realize_exSet, MSOPlusUFormula.realize_exSet]
    exact exists_congr fun S ↦ ih v _
  | unb X φ ih =>
    dsimp only [elimUnb]
    set φ' := elimUnb φ
    set baseSO := max X (φ'.freeSOVars.sup id) + 1
    set vXstar := baseSO
    set vA := baseSO + 1
    set vB := baseSO + 2
    set baseFO := φ'.freeFOVars.sup id + 1
    set fx := baseFO
    set fy := baseFO + 1
    set fz := baseFO + 2
    have hSO_fresh : ∀ W ∈ φ'.freeSOVars, W < baseSO := fun W hW ↦ by
      have : W ≤ φ'.freeSOVars.sup id := Finset.le_sup (f := id) hW
      omega
    have hFO_fresh : ∀ a ∈ φ'.freeFOVars, a < baseFO := fun a ha ↦ by
      have : a ≤ φ'.freeFOVars.sup id := Finset.le_sup (f := id) ha
      omega
    simp only [MSOPlusLFormula.realize_exSet, MSOPlusLFormula.realize_bigAnd,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      MSOPlusLFormula.realize_or, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp,
      MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_iff, MSOPlusLFormula.realize_mem,
      MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_not,
      realize_isInfiniteFormula, realize_unbCountBetweenFormula,
      Function.update_self,
      Function.update_of_ne (by omega : vXstar ≠ vB),
      Function.update_of_ne (by omega : vXstar ≠ vA),
      Function.update_of_ne (by omega : vA ≠ vB),
      Function.update_of_ne (by omega : vXstar ≠ X),
      Function.update_of_ne (by omega : vA ≠ X),
      Function.update_of_ne (by omega : fx ≠ fy),
      Function.update_of_ne (by omega : fx ≠ fz),
      Function.update_of_ne (by omega : fy ≠ fz)]
    rw [MSOPlusUFormula.realize_unb,
      unb_iff_exists_limit (P := fun T ↦ φ.Realize v (Function.update V X T))]
    refine exists_congr fun Xstar ↦ exists_congr fun A ↦ exists_congr fun B ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun x y ↦ imp_congr (by simp [consecIn_iff]) ?_
    constructor
    · rintro ⟨Z, hZdef, hφ'⟩
      have hZeq : Z = {z | (z < x ∧ z ∈ Xstar) ∨ (x ≤ z ∧ z < y ∧ z ∈ A)} := by
        ext z; exact hZdef z
      rw [hZeq] at hφ'
      rw [← ih]
      refine (MSOPlusLFormula.realize_congr ?_ ?_).1 hφ'
      · intro a ha
        have hlt := hFO_fresh a ha
        simp [Function.update_of_ne (by omega : a ≠ fy), Function.update_of_ne (by omega : a ≠ fx)]
      · intro W hW
        by_cases hWX : W = X
        · subst hWX; simp
        · have hlt := hSO_fresh W hW
          simp [Function.update_of_ne hWX, Function.update_of_ne (by omega : W ≠ vB),
            Function.update_of_ne (by omega : W ≠ vA),
            Function.update_of_ne (by omega : W ≠ vXstar)]
    · intro hφ
      refine ⟨{z | (z < x ∧ z ∈ Xstar) ∨ (x ≤ z ∧ z < y ∧ z ∈ A)}, fun _ ↦ Iff.rfl, ?_⟩
      rw [← ih] at hφ
      refine (MSOPlusLFormula.realize_congr ?_ ?_).1 hφ
      · intro a ha
        have hlt := hFO_fresh a ha
        simp [Function.update_of_ne (by omega : a ≠ fy), Function.update_of_ne (by omega : a ≠ fx)]
      · intro W hW
        by_cases hWX : W = X
        · subst hWX; simp
        · have hlt := hSO_fresh W hW
          simp [Function.update_of_ne hWX, Function.update_of_ne (by omega : W ≠ vB),
            Function.update_of_ne (by omega : W ≠ vA),
            Function.update_of_ne (by omega : W ≠ vXstar)]

/-- `elimUnb` preserves sentences. -/
theorem isSentence_elimUnb {φ : MSOPlusUFormula} (hφ : φ.IsSentence) :
    (elimUnb φ).IsSentence := by
  rw [MSOPlusUFormula.isSentence_iff] at hφ
  rw [MSOPlusLFormula.isSentence_iff]
  exact ⟨Finset.subset_empty.1 (hφ.1 ▸ freeFOVars_elimUnb φ),
    Finset.subset_empty.1 (hφ.2 ▸ freeSOVars_elimUnb φ)⟩

/-! ### Reverse direction `MSO+langU ⊆ MSO+U`, `langU'` equivalences, and Corollary 4.3 -/

namespace MSOPlusUFormula

/-- Negation `¬φ` in `MSO+U`. -/
def not (φ : MSOPlusUFormula) : MSOPlusUFormula := .imp φ .falsum
/-- Disjunction `φ ∨ ψ` in `MSO+U`. -/
def or (φ ψ : MSOPlusUFormula) : MSOPlusUFormula := .imp (.not φ) ψ
/-- Conjunction `φ ∧ ψ` in `MSO+U`. -/
def and (φ ψ : MSOPlusUFormula) : MSOPlusUFormula := .not (.imp φ (.not ψ))
/-- Biconditional `φ ↔ ψ` in `MSO+U`. -/
def iff (φ ψ : MSOPlusUFormula) : MSOPlusUFormula := .and (.imp φ ψ) (.imp ψ φ)
/-- Universal first-order quantifier `∀ x, φ` in `MSO+U`. -/
def all (x : ℕ) (φ : MSOPlusUFormula) : MSOPlusUFormula := .not (.ex x (.not φ))
/-- First-order inequality `x ≤ y` in `MSO+U`. -/
def le (x y : ℕ) : MSOPlusUFormula := .not (.lt y x)

/-- Semantics of `MSOPlusUFormula.not`. -/
@[simp] theorem realize_not (φ : MSOPlusUFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    φ.not.Realize v V ↔ ¬ φ.Realize v V := by simp [not]
/-- Semantics of `MSOPlusUFormula.or`. -/
@[simp] theorem realize_or (φ ψ : MSOPlusUFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (φ.or ψ).Realize v V ↔ φ.Realize v V ∨ ψ.Realize v V := by
  simp only [or, realize_imp, realize_not]; tauto
/-- Semantics of `MSOPlusUFormula.and`. -/
@[simp] theorem realize_and (φ ψ : MSOPlusUFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (φ.and ψ).Realize v V ↔ φ.Realize v V ∧ ψ.Realize v V := by
  simp only [and, realize_not, realize_imp]; tauto
/-- Semantics of `MSOPlusUFormula.iff`. -/
@[simp] theorem realize_iff (φ ψ : MSOPlusUFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (φ.iff ψ).Realize v V ↔ (φ.Realize v V ↔ ψ.Realize v V) := by
  simp only [iff, realize_and, realize_imp]; tauto
/-- Semantics of `MSOPlusUFormula.all`. -/
@[simp] theorem realize_all (x : ℕ) (φ : MSOPlusUFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (all x φ).Realize v V ↔ ∀ a : ℕ, φ.Realize (Function.update v x a) V := by
  simp only [all, realize_not, realize_ex]
  constructor
  · intro h a; by_contra hna; exact h ⟨a, hna⟩
  · rintro h ⟨a, hna⟩; exact hna (h a)
/-- Semantics of `MSOPlusUFormula.le`. -/
@[simp] theorem realize_le (x y : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (le x y).Realize v V ↔ v x ≤ v y := by simp [le]

/-- Free FO variables of `not`. -/
@[simp] theorem freeFOVars_not (φ : MSOPlusUFormula) : φ.not.freeFOVars = φ.freeFOVars := by
  simp [not]
/-- Free FO variables of `or`. -/
@[simp] theorem freeFOVars_or (φ ψ : MSOPlusUFormula) :
    (φ.or ψ).freeFOVars = φ.freeFOVars ∪ ψ.freeFOVars := by simp [or]
/-- Free FO variables of `and`. -/
@[simp] theorem freeFOVars_and (φ ψ : MSOPlusUFormula) :
    (φ.and ψ).freeFOVars = φ.freeFOVars ∪ ψ.freeFOVars := by simp [and]
/-- Free FO variables of `iff`. -/
@[simp] theorem freeFOVars_iff (φ ψ : MSOPlusUFormula) :
    (φ.iff ψ).freeFOVars = φ.freeFOVars ∪ ψ.freeFOVars := by
  simp [iff, Finset.union_comm]
/-- Free FO variables of `all`. -/
@[simp] theorem freeFOVars_all (x : ℕ) (φ : MSOPlusUFormula) :
    (all x φ).freeFOVars = φ.freeFOVars.erase x := by simp [all]
/-- Free FO variables of `le`. -/
@[simp] theorem freeFOVars_le (x y : ℕ) : (le x y).freeFOVars = {x, y} := by
  simp [le, Finset.pair_comm]

/-- Free SO variables of `not`. -/
@[simp] theorem freeSOVars_not (φ : MSOPlusUFormula) : φ.not.freeSOVars = φ.freeSOVars := by
  simp [not]
/-- Free SO variables of `or`. -/
@[simp] theorem freeSOVars_or (φ ψ : MSOPlusUFormula) :
    (φ.or ψ).freeSOVars = φ.freeSOVars ∪ ψ.freeSOVars := by simp [or]
/-- Free SO variables of `and`. -/
@[simp] theorem freeSOVars_and (φ ψ : MSOPlusUFormula) :
    (φ.and ψ).freeSOVars = φ.freeSOVars ∪ ψ.freeSOVars := by simp [and]
/-- Free SO variables of `iff`. -/
@[simp] theorem freeSOVars_iff (φ ψ : MSOPlusUFormula) :
    (φ.iff ψ).freeSOVars = φ.freeSOVars ∪ ψ.freeSOVars := by
  simp [iff, Finset.union_comm]
/-- Free SO variables of `all`. -/
@[simp] theorem freeSOVars_all (x : ℕ) (φ : MSOPlusUFormula) :
    (all x φ).freeSOVars = φ.freeSOVars := by simp [all]
/-- Free SO variables of `le`. -/
@[simp] theorem freeSOVars_le (x y : ℕ) : (le x y).freeSOVars = ∅ := by simp [le]

end MSOPlusUFormula

/-- Structural translation from `MSO+langU` into `MSO+U`. -/
def langUToMSOPlusU : MSOPlusLFormula Bool → MSOPlusUFormula
  | .lt x y => .lt x y
  | .mem x X => .mem x X
  | .falsum => .falsum
  | .imp φ ψ => .imp (langUToMSOPlusU φ) (langUToMSOPlusU ψ)
  | .ex x φ => .ex x (langUToMSOPlusU φ)
  | .exSet X φ => .exSet X (langUToMSOPlusU φ)
  | .langPred Xs =>
    let T := Xs true
    let F := Xs false
    let Y := max T F + 1
    .and
      (.all 0 (.iff (.mem 0 T) (.not (.mem 0 F))))
      (.unb Y (.and
        (.all 0 (.imp (.mem 0 Y) (.mem 0 T)))
        (.all 0 (.all 1 (.all 2 (.imp
          (.and (.mem 0 Y) (.and (.mem 2 Y) (.and (.le 0 1) (.le 1 2))))
          (.mem 1 Y)))))))

/-- Semantics of `langUToMSOPlusU`. -/
theorem realize_langUToMSOPlusU (φ : MSOPlusLFormula Bool) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (langUToMSOPlusU φ).Realize v V ↔ φ.Realize langU v V := by
  induction φ generalizing v V with
  | lt _ _ => simp [langUToMSOPlusU]
  | mem _ _ => simp [langUToMSOPlusU]
  | falsum => simp [langUToMSOPlusU]
  | imp φ ψ ih₁ ih₂ =>
    simp only [langUToMSOPlusU, MSOPlusUFormula.realize_imp, MSOPlusLFormula.realize_imp]
    exact imp_congr (ih₁ v V) (ih₂ v V)
  | ex x φ ih =>
    simp only [langUToMSOPlusU, MSOPlusUFormula.realize_ex, MSOPlusLFormula.realize_ex]
    exact exists_congr fun a ↦ ih _ V
  | exSet X φ ih =>
    simp only [langUToMSOPlusU, MSOPlusUFormula.realize_exSet, MSOPlusLFormula.realize_exSet]
    exact exists_congr fun S ↦ ih v _
  | langPred Xs =>
    classical
    dsimp only [langUToMSOPlusU]
    set T := Xs true
    set F := Xs false
    set Y := max T F + 1
    have hTY : T ≠ Y := by omega
    simp only [MSOPlusUFormula.realize_and, MSOPlusUFormula.realize_all,
      MSOPlusUFormula.realize_iff, MSOPlusUFormula.realize_mem, MSOPlusUFormula.realize_not,
      MSOPlusUFormula.realize_unb, MSOPlusUFormula.realize_imp, MSOPlusUFormula.realize_le,
      MSOPlusLFormula.realize_langPred, Function.update_self, Function.update_of_ne hTY,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 2)]
    constructor
    · rintro ⟨hpart, hUnb⟩
      refine ⟨⟨fun i ↦ decide (i ∈ V T)⟩, ?_, ?_⟩
      · intro i b
        cases b
        · change i ∈ V F ↔ decide (i ∈ V T) = false
          rw [decide_eq_false_iff_not]
          have h := hpart i
          tauto
        · change i ∈ V T ↔ decide (i ∈ V T) = true
          simp
      · rw [mem_langU_iff]
        intro n
        cases n with
        | zero => exact ⟨0, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
        | succ n =>
          obtain ⟨S, hScard, hST, hconv⟩ := hUnb (n + 1)
          have hne : S.Nonempty := Finset.card_pos.1 (by omega)
          let lo := S.min' hne
          let hi := S.max' hne
          have hsub : S ⊆ Finset.Icc lo hi := fun z hz ↦
            Finset.mem_Icc.2 ⟨Finset.min'_le S z hz, Finset.le_max' S z hz⟩
          have hlen : n + 1 ≤ hi + 1 - lo := by
            have := Finset.card_le_card hsub
            simp only [Nat.card_Icc] at this
            omega
          refine ⟨lo, fun j hj ↦ ?_⟩
          have hmem : lo + j ∈ (S : Set ℕ) :=
            hconv lo (lo + j) hi ⟨Finset.mem_coe.2 (Finset.min'_mem S hne),
              Finset.mem_coe.2 (Finset.max'_mem S hne), by omega, by omega⟩
          have : lo + j ∈ V T := hST (lo + j) hmem
          simp [this]
    · rintro ⟨w, hw, hwU⟩
      rw [mem_langU_iff] at hwU
      refine ⟨fun i ↦ ?_, fun n ↦ ?_⟩
      · change i ∈ V (Xs true) ↔ i ∉ V (Xs false)
        rw [hw i true, hw i false]; cases w i <;> simp
      · obtain ⟨k, hk⟩ := hwU n
        refine ⟨Finset.Ico k (k + n), by simp, ?_, ?_⟩
        · intro a ha
          simp only [Finset.mem_coe, Finset.mem_Ico] at ha
          have heq : k + (a - k) = a := by omega
          change a ∈ V (Xs true)
          rw [hw a true, ← heq]
          exact hk (a - k) (by omega)
        · intro a b c ⟨ha, hc, hab, hbc⟩
          simp only [Finset.mem_coe, Finset.mem_Ico] at ha hc ⊢
          omega

/-- Free FO variables of `langUToMSOPlusU φ` are contained in `φ.freeFOVars`. -/
theorem freeFOVars_langUToMSOPlusU (φ : MSOPlusLFormula Bool) :
    (langUToMSOPlusU φ).freeFOVars ⊆ φ.freeFOVars := by
  induction φ with
  | lt _ _ => simp [langUToMSOPlusU]
  | mem _ _ => simp [langUToMSOPlusU]
  | falsum => simp [langUToMSOPlusU]
  | imp φ ψ ih₁ ih₂ =>
    intro a ha
    simp only [langUToMSOPlusU, MSOPlusUFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_imp,
      Finset.mem_union] at ha ⊢
    exact ha.elim (fun h ↦ Or.inl (ih₁ h)) (fun h ↦ Or.inr (ih₂ h))
  | ex x φ ih =>
    intro a ha
    simp only [langUToMSOPlusU, MSOPlusUFormula.freeFOVars_ex, MSOPlusLFormula.freeFOVars_ex,
      Finset.mem_erase] at ha ⊢
    exact ⟨ha.1, ih ha.2⟩
  | exSet X φ ih => simpa [langUToMSOPlusU] using ih
  | langPred Xs =>
    intro a ha
    simp only [langUToMSOPlusU, MSOPlusUFormula.freeFOVars_and, MSOPlusUFormula.freeFOVars_all,
      MSOPlusUFormula.freeFOVars_iff, MSOPlusUFormula.freeFOVars_mem,
      MSOPlusUFormula.freeFOVars_not, MSOPlusUFormula.freeFOVars_unb,
      MSOPlusUFormula.freeFOVars_imp, MSOPlusUFormula.freeFOVars_le,
      Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ha
    omega

/-- Free SO variables of `langUToMSOPlusU φ` are contained in `φ.freeSOVars`. -/
theorem freeSOVars_langUToMSOPlusU (φ : MSOPlusLFormula Bool) :
    (langUToMSOPlusU φ).freeSOVars ⊆ φ.freeSOVars := by
  induction φ with
  | lt _ _ => simp [langUToMSOPlusU]
  | mem _ _ => simp [langUToMSOPlusU]
  | falsum => simp [langUToMSOPlusU]
  | imp φ ψ ih₁ ih₂ =>
    intro Z hZ
    simp only [langUToMSOPlusU, MSOPlusUFormula.freeSOVars_imp, MSOPlusLFormula.freeSOVars_imp,
      Finset.mem_union] at hZ ⊢
    exact hZ.elim (fun h ↦ Or.inl (ih₁ h)) (fun h ↦ Or.inr (ih₂ h))
  | ex x φ ih => simpa [langUToMSOPlusU] using ih
  | exSet X φ ih =>
    intro Z hZ
    simp only [langUToMSOPlusU, MSOPlusUFormula.freeSOVars_exSet, MSOPlusLFormula.freeSOVars_exSet,
      Finset.mem_erase] at hZ ⊢
    exact ⟨hZ.1, ih hZ.2⟩
  | langPred Xs =>
    intro Z hZ
    simp only [langUToMSOPlusU, MSOPlusUFormula.freeSOVars_and, MSOPlusUFormula.freeSOVars_all,
      MSOPlusUFormula.freeSOVars_iff, MSOPlusUFormula.freeSOVars_mem,
      MSOPlusUFormula.freeSOVars_not, MSOPlusUFormula.freeSOVars_unb,
      MSOPlusUFormula.freeSOVars_imp, MSOPlusUFormula.freeSOVars_le,
      Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.notMem_empty,
      or_false] at hZ
    rw [MSOPlusLFormula.freeSOVars_langPred, Finset.mem_image]
    rcases hZ with (rfl | rfl) | ⟨hneY, (rfl | rfl) | ((rfl | rfl) | rfl)⟩
    · exact ⟨true, Finset.mem_univ _, rfl⟩
    · exact ⟨false, Finset.mem_univ _, rfl⟩
    · exact absurd rfl hneY
    · exact ⟨true, Finset.mem_univ _, rfl⟩
    · exact absurd rfl hneY
    · exact absurd rfl hneY
    · exact absurd rfl hneY

/-- `langUToMSOPlusU` preserves sentences. -/
theorem isSentence_langUToMSOPlusU {φ : MSOPlusLFormula Bool} (hφ : φ.IsSentence) :
    (langUToMSOPlusU φ).IsSentence := by
  rw [MSOPlusLFormula.isSentence_iff] at hφ
  rw [MSOPlusUFormula.isSentence_iff]
  exact ⟨Finset.subset_empty.1 (hφ.1 ▸ freeFOVars_langUToMSOPlusU φ),
    Finset.subset_empty.1 (hφ.2 ▸ freeSOVars_langUToMSOPlusU φ)⟩

/-- **Example 1.2 (`ex:u-language`) / Bojańczyk–Toruńczyk 2018 Theorem 1.3**: An `ω`-language is
definable in `MSO+U` if and only if it is definable in `MSO+langU`. -/
theorem msoPlusUDefinable_iff_msoPlusLangUDefinable {β : Type} [Fintype β] (K : ωLanguage β) :
    MSOPlusUDefinable K ↔ MSOPlusLDefinable langU K := by
  rw [msoPlusUDefinable_iff, msoPlusLDefinable_iff]
  constructor
  · rintro ⟨φ, Ys, hYs, hfo, hso, hdef⟩
    refine ⟨elimUnb φ, Ys, hYs,
      Finset.subset_empty.1 (hfo ▸ freeFOVars_elimUnb φ),
      Finset.Subset.trans (freeSOVars_elimUnb φ) hso,
      fun u ↦ (hdef u).trans (realize_elimUnb φ _ _).symm⟩
  · rintro ⟨φ, Ys, hYs, hfo, hso, hdef⟩
    refine ⟨langUToMSOPlusU φ, Ys, hYs,
      Finset.subset_empty.1 (hfo ▸ freeFOVars_langUToMSOPlusU φ),
      Finset.Subset.trans (freeSOVars_langUToMSOPlusU φ) hso,
      fun u ↦ (hdef u).trans (realize_langUToMSOPlusU φ _ _).symm⟩

/-- Characterizes membership in `langU'` in terms of the sets of `some true` and `some false`
positions. -/
theorem mem_langU'_iff_sets (u : ωSequence (Option Bool)) :
    u ∈ langU' ↔
      ({i | u i = some true}.Infinite ∧ {i | u i = some false}.Finite) ∨
      HasUnbCountBetween {i | u i = some true} {i | u i = some false} := by
  classical
  let f : ℕ → List Bool := fun n ↦ match u n with | some b => [b] | none => []
  rw [mem_langU'_iff, concatInL_iff]
  have hstep_len :
      ∀ p, (prefixConcat f (p + 1)).length = (prefixConcat f p).length + (f p).length :=
    fun p ↦ by rw [prefixConcat_succ, List.length_append]
  have hinf_iff : HasInfNonempty f ↔ {i | u i ≠ none}.Infinite := by
    rw [hasInfNonempty_iff_frequently, Filter.frequently_atTop]
    constructor
    · intro h
      rw [Set.infinite_iff_exists_gt]
      intro a
      obtain ⟨n, hna, hne⟩ := h (a + 1)
      refine ⟨n, ?_, by omega⟩
      intro hnone; simp [f, hnone] at hne
    · intro h k
      obtain ⟨n, hne, hgt⟩ := h.exists_gt k
      refine ⟨n, le_of_lt hgt, ?_⟩
      cases hu : u n with
      | none => exact absurd hu hne
      | some b => simp [f, hu]
  have hlocate : ∀ {v : ωSequence Bool} (hv : concatSeq f = .inf v) (pos : ℕ),
      ∃ p : ℕ, (prefixConcat f p).length = pos ∧ u p = some (v pos) := by
    intro v hv pos
    rw [concatSeq_eq_inf_iff] at hv
    obtain ⟨N, hN⟩ := exists_lt_length_prefixConcat hv.1 pos
    have hfind : ∃ p, pos < (prefixConcat f (p + 1)).length :=
      ⟨N, lt_of_lt_of_le hN (length_prefixConcat_mono f (Nat.le_succ N))⟩
    let p := Nat.find hfind
    have hp_gt : pos < (prefixConcat f (p + 1)).length := Nat.find_spec hfind
    have hp_le : (prefixConcat f p).length ≤ pos := by
      by_cases hp0 : p = 0
      · rw [hp0, prefixConcat_zero]; simp
      · have hmin := Nat.find_min hfind (show p - 1 < p by omega)
        have hp1 : p - 1 + 1 = p := by omega
        rw [hp1] at hmin
        omega
    have hfp_len : (f p).length ≤ 1 := by
      simp only [f]
      cases u p <;> simp
    have hplen : (prefixConcat f p).length = pos := by rw [hstep_len] at hp_gt; omega
    have hfp_ne : f p ≠ [] := by intro hnil; rw [hstep_len, hnil] at hp_gt; simp at hp_gt; omega
    cases hup : u p with
    | none => simp [f, hup] at hfp_ne
    | some b =>
      have hget : (prefixConcat f (p + 1))[pos]'hp_gt = b := by
        have hlen' : pos < (prefixConcat f p ++ f p).length := by rwa [← prefixConcat_succ]
        have hstep :
            (prefixConcat f (p + 1))[pos]'hp_gt = (prefixConcat f p ++ f p)[pos]'hlen' := by
          congr 1; exact prefixConcat_succ f p
        rw [hstep, List.getElem_append_right (by omega)]
        simp [f, hup, hplen]
      have hv_eq := hv.2 (p + 1) pos hp_gt
      rw [hget] at hv_eq
      exact ⟨p, hplen, by rw [hup, hv_eq]⟩
  constructor
  · rintro ⟨v, hv, hvU⟩
    rw [mem_langU_iff] at hvU
    by_cases hF : {i | u i = some false}.Infinite
    · right
      rw [hasUnbCountBetween_iff]
      refine ⟨hF, fun n ↦ ?_⟩
      cases n with
      | zero =>
        obtain ⟨x, hxF⟩ := hF.nonempty
        obtain ⟨y₀, hy₀F, hxy₀⟩ := hF.exists_gt x
        have hab : ∃ y, y ∈ {i | u i = some false} ∧ x < y := ⟨y₀, hy₀F, hxy₀⟩
        refine ⟨x, Nat.find hab, ?_, Nat.zero_le _⟩
        rw [consecIn_iff]
        exact ⟨hxF, (Nat.find_spec hab).1, (Nat.find_spec hab).2,
          fun z hxz hzy hzF ↦ Nat.find_min hab hzy ⟨hzF, hxz⟩⟩
      | succ n =>
        obtain ⟨b₀, hb₀F⟩ := hF.nonempty
        set L₀ := (prefixConcat f (b₀ + 1)).length
        obtain ⟨k, hk⟩ := hvU (n + 1 + L₀)
        have hex_pos : ∀ j < n + 1, ∃ p : ℕ, b₀ < p ∧ u p = some true ∧
            (prefixConcat f p).length = k + L₀ + j := by
          intro j hj
          obtain ⟨p, hplen, hup⟩ := hlocate hv (k + L₀ + j)
          have htrue : v (k + L₀ + j) = true := by
            have := hk (L₀ + j) (by omega); simpa [Nat.add_assoc] using this
          rw [htrue] at hup
          have hpb₀ : b₀ < p := by
            by_contra hle; push Not at hle
            have h1 := length_prefixConcat_mono f hle
            have h2 := hstep_len b₀
            have hfb₀ : (f b₀).length = 1 := by
              have hb' : u b₀ = some false := hb₀F; simp [f, hb']
            omega
          exact ⟨p, hpb₀, hup, hplen⟩
        choose ps hps_gt hps_true hps_len using hex_pos
        let p₀ := ps 0 (by omega)
        have hp₀_notF : p₀ ∉ {i | u i = some false} := by
          intro h; have := hps_true 0 (by omega)
          simp only [Set.mem_ofPred_eq] at h; rw [h] at this; cases this
        obtain ⟨x, y, hxy, hxp₀, hp₀y⟩ :=
          exists_consecIn_of_notMem hF hp₀_notF ⟨b₀, hb₀F, hps_gt 0 (by omega)⟩
        have hxy' := (consecIn_iff _ x y).1 hxy
        refine ⟨x, y, hxy, ?_⟩
        have hps_in : ∀ j (hj : j < n + 1), x < ps j hj ∧ ps j hj < y := by
          intro j hj
          have hpx : x < ps j hj := by
            by_contra hle; push Not at hle
            have h1 := length_prefixConcat_mono f hle
            have h2 := length_prefixConcat_mono f (show x + 1 ≤ p₀ by omega)
            have h3 := hstep_len x
            have hfx : (f x).length = 1 := by
              have hx' : u x = some false := hxy'.1; simp [f, hx']
            have h0 : (prefixConcat f p₀).length = k + L₀ := by
              simpa [p₀] using hps_len 0 (by omega)
            have hj' := hps_len j hj
            omega
          have hpy : ps j hj < y := by
            by_contra hge; push Not at hge
            have h1 := length_prefixConcat_mono f (show p₀ + 1 ≤ y by omega)
            have h2 := length_prefixConcat_mono f hge
            have h3 := hstep_len p₀
            have hfp0 : (f p₀).length = 1 := by
              have ht : u p₀ = some true := hps_true 0 (by omega); simp [f, ht]
            have h0 : (prefixConcat f p₀).length = k + L₀ := by
              simpa [p₀] using hps_len 0 (by omega)
            have hj' := hps_len j hj
            have htrue : v (prefixConcat f y).length = true := by
              have := hk ((prefixConcat f y).length - k) (by omega)
              have heq : k + ((prefixConcat f y).length - k) = (prefixConcat f y).length := by omega
              rwa [heq] at this
            have hyF : u y = some false := hxy'.2.1
            have hylt : (prefixConcat f y).length < (prefixConcat f (y + 1)).length := by
              rw [hstep_len]; simp [f, hyF]
            have hget : (prefixConcat f (y + 1))[(prefixConcat f y).length]'hylt = false := by
              have hlen' : (prefixConcat f y).length < (prefixConcat f y ++ f y).length := by
                rwa [← prefixConcat_succ]
              have hstep : (prefixConcat f (y + 1))[(prefixConcat f y).length]'hylt =
                  (prefixConcat f y ++ f y)[(prefixConcat f y).length]'hlen' := by
                congr 1; exact prefixConcat_succ f y
              rw [hstep, List.getElem_append_right le_rfl]
              simp [f, hyF]
            have hv_eq :
                v (prefixConcat f y).length =
                  (prefixConcat f (y + 1))[(prefixConcat f y).length]'hylt :=
              (concatSeq_eq_inf_iff.1 hv).2 (y + 1) (prefixConcat f y).length hylt
            rw [hget, htrue] at hv_eq; cases hv_eq
          exact ⟨hpx, hpy⟩
        let img := Finset.univ.image (fun j : Fin (n + 1) ↦ ps j.1 j.2)
        have hinj : Function.Injective (fun j : Fin (n + 1) ↦ ps j.1 j.2) := by
          intro a b hab
          dsimp only at hab
          have ha := hps_len a.1 a.2
          have hb := hps_len b.1 b.2
          rw [hab] at ha
          exact Fin.ext (by omega)
        have hcard_img : img.card = n + 1 := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        rw [← hcard_img]
        refine Finset.card_le_card fun z hz ↦ ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hz
        simp only [Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq]
        exact ⟨hps_in j.1 j.2, hps_true j.1 j.2⟩
    · left
      have hFfin : {i | u i = some false}.Finite := Set.not_infinite.1 hF
      refine ⟨?_, hFfin⟩
      have hinf := hinf_iff.1 (concatSeq_eq_inf_iff.1 hv).1
      have hunion : {i | u i ≠ none} = {i | u i = some true} ∪ {i | u i = some false} := by
        ext i; cases h : u i <;> simp [h]
      rw [hunion] at hinf
      by_contra hTfin
      exact hinf ((Set.not_infinite.1 hTfin).union hFfin)
  · intro h
    have hinf : HasInfNonempty f := by
      rw [hinf_iff]
      rcases h with ⟨hT, _⟩ | hU
      · exact hT.mono fun i hi ↦ by
          simp only [Set.mem_ofPred_eq] at hi ⊢; rw [hi]; exact Option.some_ne_none _
      · exact ((hasUnbCountBetween_iff _ _).1 hU).1.mono fun i hi ↦ by
          simp only [Set.mem_ofPred_eq] at hi ⊢; rw [hi]; exact Option.some_ne_none _
    obtain ⟨v, hv⟩ := exists_concatSeq_eq_inf hinf
    refine ⟨v, hv, ?_⟩
    rw [mem_langU_iff]
    intro n
    rcases h with ⟨hTinf, hFfin⟩ | hU
    · let M := hFfin.toFinset.sup id + 1
      have hnoF : ∀ p ≥ M, u p ≠ some false := by
        intro p hp hF
        have hle : p ≤ hFfin.toFinset.sup id := Finset.le_sup (f := id) (hFfin.mem_toFinset.2 hF)
        omega
      refine ⟨(prefixConcat f M).length, fun j hj ↦ ?_⟩
      obtain ⟨p, hplen, hup⟩ := hlocate hv ((prefixConcat f M).length + j)
      have hpM : M ≤ p := by
        by_contra hlt; push Not at hlt
        have h1 := length_prefixConcat_mono f (show p + 1 ≤ M by omega)
        have h2 := hstep_len p
        have hfp : (f p).length = 1 := by simp [f, hup]
        omega
      cases hvb : v ((prefixConcat f M).length + j) with
      | true => rfl
      | false =>
        rw [hvb] at hup
        exact absurd hup (hnoF p hpM)
    · obtain ⟨x, y, hxy, hcard⟩ := ((hasUnbCountBetween_iff _ _).1 hU).2 n
      have hxy' := (consecIn_iff _ x y).1 hxy
      have hgap_len : n ≤ (prefixConcat f y).length - (prefixConcat f (x + 1)).length := by
        have hcount : ∀ m : ℕ, x + 1 ≤ m → m ≤ y →
            ((Finset.Ico (x + 1) m).filter
              (fun z ↦ @decide (u z = some true) (Classical.propDecidable _))).card ≤
            (prefixConcat f m).length - (prefixConcat f (x + 1)).length := by
          intro m hxm hmy
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hm : m < x + 1
            · have : m + 1 = x + 1 := by omega
              simp [this]
            · push Not at hm
              have hih := ih hm (by omega)
              have hmono1 := length_prefixConcat_mono f hm
              have hIco : Finset.Ico (x + 1) (m + 1) = insert m (Finset.Ico (x + 1) m) := by
                ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hIco, Finset.filter_insert, hstep_len]
              cases hum : u m with
              | none =>
                have hfm : (f m).length = 0 := by simp [f, hum]
                rw [hfm, ite_eq_right_iff.2 (fun h ↦ by simp at h)]
                omega
              | some b =>
                cases b with
                | false =>
                  have hfm : (f m).length = 1 := by simp [f, hum]
                  rw [hfm, ite_eq_right_iff.2 (fun h ↦ by simp at h)]
                  omega
                | true =>
                  have hfm : (f m).length = 1 := by simp [f, hum]
                  rw [hfm, ite_eq_left_iff.2 (fun h ↦ by simp at h)]
                  have hnot : m ∉ (Finset.Ico (x + 1) m).filter
                      (fun z ↦ @decide (u z = some true) (Classical.propDecidable _)) := by simp
                  rw [Finset.card_insert_of_notMem hnot]
                  omega
        have hIoo_eq : Finset.Ioo x y = Finset.Ico (x + 1) y := by
          ext z; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
        rw [hIoo_eq] at hcard
        exact le_trans hcard (hcount y (show x + 1 ≤ y by omega) le_rfl)
      refine ⟨(prefixConcat f (x + 1)).length, fun j hj ↦ ?_⟩
      obtain ⟨p, hplen, hup⟩ := hlocate hv ((prefixConcat f (x + 1)).length + j)
      have hxp : x < p := by
        by_contra hle; push Not at hle
        have h1 := length_prefixConcat_mono f (show p + 1 ≤ x + 1 by omega)
        have h2 := hstep_len p
        have hfp : (f p).length = 1 := by simp [f, hup]
        omega
      have hpy : p < y := by
        by_contra hge; push Not at hge
        have h1 := length_prefixConcat_mono f hge
        omega
      cases hvb : v ((prefixConcat f (x + 1)).length + j) with
      | true => rfl
      | false =>
        rw [hvb] at hup
        exact absurd hup (hxy'.2.2.2 p hxp hpy)

/-- `langU'` is definable in `MSO+langU`. -/
theorem langU'_definable_in_msoPlusLangU : MSOPlusLDefinable langU langU' := by
  rw [msoPlusLDefinable_iff]
  let Ys : Option Bool → ℕ
    | some true => 0
    | some false => 1
    | none => 2
  have hYs : Function.Injective Ys := by
    rintro (_ | _ | _) (_ | _ | _) h <;> simp [Ys] at h ⊢
  let φ : MSOPlusLFormula Bool :=
    .or (.and (isInfiniteFormula 0) (.not (isInfiniteFormula 1)))
      (unbCountBetweenFormula 0 1)
  refine ⟨φ, Ys, hYs, ?_, ?_, fun u ↦ ?_⟩
  · simp [φ, freeFOVars_isInfiniteFormula, freeFOVars_unbCountBetweenFormula]
  · intro X hX
    simp only [φ, MSOPlusLFormula.freeSOVars_or, MSOPlusLFormula.freeSOVars_and,
      MSOPlusLFormula.freeSOVars_not, Finset.mem_union] at hX
    have h01 : X = 0 ∨ X = 1 := by
      rcases hX with (h0 | h1) | h2
      · exact Or.inl (Finset.mem_singleton.1 (freeSOVars_isInfiniteFormula 0 h0))
      · exact Or.inr (Finset.mem_singleton.1 (freeSOVars_isInfiniteFormula 1 h1))
      · simpa using freeSOVars_unbCountBetweenFormula 0 1 h2
    rw [Finset.mem_image]
    rcases h01 with rfl | rfl
    · exact ⟨some true, Finset.mem_univ _, rfl⟩
    · exact ⟨some false, Finset.mem_univ _, rfl⟩
  · rw [mem_langU'_iff_sets]
    simp only [φ, MSOPlusLFormula.realize_or, MSOPlusLFormula.realize_and,
      MSOPlusLFormula.realize_not, realize_isInfiniteFormula, realize_unbCountBetweenFormula]
    have h0 : wordEnv Ys u 0 = {i | u i = some true} := by
      ext i; exact mem_wordEnv_iff hYs u (some true) i
    have h1 : wordEnv Ys u 1 = {i | u i = some false} := by
      ext i; exact mem_wordEnv_iff hYs u (some false) i
    rw [h0, h1, Set.not_infinite]

/-- `langU` is definable in `MSO+langU'` (`main.tex` Example 1.5, inclusion (b) ⊆ (c)). -/
theorem langU_definable_in_msoPlusLangU' : MSOPlusLDefinable langU' langU := by
  rw [msoPlusLDefinable_iff]
  let Ys : Bool → ℕ := fun b ↦ if b then 0 else 1
  have hYs : Function.Injective Ys := by rintro (_ | _) (_ | _) h <;> simp [Ys] at h ⊢
  let φ : MSOPlusLFormula (Option Bool) :=
    .exSet 2 (.and (.all 0 (.not (.mem 0 2)))
      (.langPred (fun o ↦ match o with | some true => 0 | some false => 1 | none => 2)))
  refine ⟨φ, Ys, hYs, ?_, ?_, fun u ↦ ?_⟩
  · ext a; simp [φ]
  · intro X hX
    simp only [φ, MSOPlusLFormula.freeSOVars_exSet, MSOPlusLFormula.freeSOVars_and,
      MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_not,
      MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_langPred,
      Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hX
    rw [Finset.mem_image]
    rcases hX with ⟨hne2, rfl | ⟨o, rfl⟩⟩
    · exact absurd rfl hne2
    · cases o with
      | none => exact absurd rfl hne2
      | some b =>
        cases b with
        | false => exact ⟨false, Finset.mem_univ _, rfl⟩
        | true => exact ⟨true, Finset.mem_univ _, rfl⟩
  · simp only [φ, MSOPlusLFormula.realize_exSet, MSOPlusLFormula.realize_and,
      MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_not, MSOPlusLFormula.realize_mem,
      MSOPlusLFormula.realize_langPred, Function.update_self]
    have h0 : wordEnv Ys u 0 = {i | u i = true} := by
      ext i; exact mem_wordEnv_iff hYs u true i
    have h1 : wordEnv Ys u 1 = {i | u i = false} := by
      ext i; exact mem_wordEnv_iff hYs u false i
    let g : ℕ → List Bool := fun n ↦ match (u.map some) n with | some b => [b] | none => []
    have hmap : concatSeq g = .inf u := by
      rw [concatSeq_eq_inf_iff]
      refine ⟨(hasInfNonempty_iff_frequently _).2 (Filter.frequently_atTop.2 fun k ↦
        ⟨k, le_rfl, by simp [g, ωSequence.map]⟩), fun N i hi ↦ ?_⟩
      have hpref : ∀ M, (prefixConcat g M).length = M ∧
          ∀ j (hj : j < (prefixConcat g M).length), (prefixConcat g M)[j]'hj = u j := by
        intro M
        induction M with
        | zero =>
          refine ⟨by simp [prefixConcat_zero], fun j hj ↦ ?_⟩
          simp [prefixConcat_zero] at hj
        | succ M ih =>
          have hstep : prefixConcat g (M + 1) = prefixConcat g M ++ [u M] := by
            rw [prefixConcat_succ]; simp [g, ωSequence.map]
          have hlen : (prefixConcat g (M + 1)).length = M + 1 := by
            rw [hstep, List.length_append, ih.1]; simp
          refine ⟨hlen, fun j hj ↦ ?_⟩
          have hj' : j < (prefixConcat g M ++ [u M]).length := by rwa [← hstep]
          have hget : (prefixConcat g (M + 1))[j]'hj = (prefixConcat g M ++ [u M])[j]'hj' := by
            congr 1
          rw [hget]
          by_cases hlt : j < (prefixConcat g M).length
          · rw [List.getElem_append_left hlt]; exact ih.2 j hlt
          · have hjM : j = M := by omega
            subst hjM
            rw [List.getElem_append_right (by omega)]
            simp [ih.1]
      exact ((hpref N).2 i hi).symm
    constructor
    · intro huU
      refine ⟨∅, fun _ h ↦ h, u.map some, ?_, ?_⟩
      · intro i o
        cases o with
        | none => simp [ωSequence.map]
        | some b =>
          cases b
          · simp [h1, ωSequence.map]
          · simp [h0, ωSequence.map]
      · rw [mem_langU'_iff, concatInL_iff]
        exact ⟨u, hmap, huU⟩
    · rintro ⟨E, hE, w, hw, hwU'⟩
      have hweq : w = u.map some := by
        ext i : 1
        cases hwi : w i with
        | none =>
          have hiE : i ∈ E := by
            have := (hw i none).2 hwi
            simpa using this
          exact absurd hiE (hE i)
        | some b =>
          cases b with
          | false =>
            have h1i : i ∈ wordEnv Ys u 1 := by
              have := (hw i (some false)).2 hwi
              simpa [Function.update_of_ne (by omega : (1 : ℕ) ≠ 2)] using this
            rw [h1] at h1i
            change u i = false at h1i
            simp [ωSequence.map, h1i]
          | true =>
            have h0i : i ∈ wordEnv Ys u 0 := by
              have := (hw i (some true)).2 hwi
              simpa [Function.update_of_ne (by omega : (0 : ℕ) ≠ 2)] using this
            rw [h0] at h0i
            change u i = true at h0i
            simp [ωSequence.map, h0i]
      rw [hweq, mem_langU'_iff, concatInL_iff] at hwU'
      rcases hwU' with ⟨v, hv, hvU⟩
      change concatSeq g = WordLeOmega.inf v at hv
      rw [hmap] at hv
      cases hv
      exact hvU

/-- `langU'` is definable in `MSO+U` (`main.tex` Example 1.5, inclusion (c) ⊆ (a)). -/
theorem langU'_definable_in_msoPlusU : MSOPlusUDefinable langU' :=
  (msoPlusUDefinable_iff_msoPlusLangUDefinable langU').2 langU'_definable_in_msoPlusLangU

/-- **Example 1.5 (`ex:u-neutral`)**: `MSO+langU` and `MSO+langU'` define the exact same
`ω`-languages. -/
theorem msoPlusLangUDefinable_iff_msoPlusLangU'Definable {β : Type} [Fintype β] (K : ωLanguage β) :
    MSOPlusLDefinable langU K ↔ MSOPlusLDefinable langU' K :=
  ⟨fun hK ↦ msoPlusLDefinable_trans langU_definable_in_msoPlusLangU' hK,
   fun hK ↦ msoPlusLDefinable_trans langU'_definable_in_msoPlusLangU hK⟩

/-- **Example 1.5 (`ex:u-neutral`)**: `MSO+U` and `MSO+langU'` define the exact same
`ω`-languages. -/
theorem msoPlusUDefinable_iff_msoPlusLangU'Definable {β : Type} [Fintype β] (K : ωLanguage β) :
    MSOPlusUDefinable K ↔ MSOPlusLDefinable langU' K :=
  (msoPlusUDefinable_iff_msoPlusLangUDefinable K).trans
    (msoPlusLangUDefinable_iff_msoPlusLangU'Definable K)

/-- **Corollary 4.3 (`cor:u`)**: If `L : ωLanguage α` is not `ω`-regular and contains a neutral
letter `e`, then `MSO+U ⊆ MSO+L`. -/
theorem msoPlusU_subset_msoPlusL {α β : Type} [Fintype α] [Fintype β]
    {L : ωLanguage α} {e : α} (hnotreg : ¬ L.IsRegular) (he : HasNeutralLetter L e)
    {K : ωLanguage β} (hK : MSOPlusUDefinable K) :
    MSOPlusLDefinable L K :=
  msoPlusLDefinable_of_msoPlusLangU hnotreg he
    ((msoPlusUDefinable_iff_msoPlusLangUDefinable K).1 hK)

end Papers.arxiv_2002_09393
