module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Thomas
   Watson, "Nondeterministic and Randomized Boolean Hierarchies in Communication Complexity",
   lipics-icalp-2020-92, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.92. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_92.Hierarchy
public import CslibFrontier.Computability.Communication.Lifting.Density
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Communication.Lifting.Partition
import CslibFrontier.Computability.Communication.Lifting.Volume
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Query-to-Communication Lifting for `NP(q)` (Lemmas 20–22 & Theorem 4.(i))

Formalizes Section 5.2 of `lipics-icalp-2020-92` with index-gadget size `m = n ^ 20`:

* **Lemma 20 (`lemma20_fullRange_on`, `lemma20_fullRange`)**: Full-range property for `0.8`-dense
  (`n ^ 16`-dense) pointer sets `A` and Bob sets `B` of deficiency at most `n ^ 4`, proved directly
  from `Cslib.Communication.Lifting.exists_forall_eq_of_isDense`.
* **Lemma 21 (`lemma21_density_restoration_on`, `lemma21_density_restoration`)**: Density
  restoration from a `0.85`-dense (`n ^ 17`-dense) set `X` and `A' ⊆ X` with
  `|A'| ≥ |X| / 2 ^ (k + 1)` to a subset `A ⊆ A'` fixed on `I` with
  `|I| · log₂ n ≤ k + 1` (equivalently `|I| < 20 (k + 1) / log₂ m`) and `0.8`-dense outside `I`.
* **Algorithm 1 & Lemma 22 (`lemma22_simulation_on`, `lemma22_simulation`)**: Primal
  order-preserving simulation converting any `q`-alternating rectangle decision list `L_R` of cost
  `k` computing `f ∘ g^n` on a `0.85`-dense × `n ^ 3`-deficiency rectangle `X × Y` (fixed outside
  free coordinates `F`) into a `q`-alternating conjunction decision list `L_C` of width
  `O(k / log n)` computing `f` on inputs consistent with `X × Y` outside `F`.
* **Theorem 4.(i) (`theorem4_i`)**: `NP(q)^cc(f ∘ g^n) = NP(q)^dt(f) · Θ(log n)` for every partial
  query function `f : {0,1}^n → {0,1}` (`n ≥ 2`) and every constant `q : ℕ`.
-/

public section

namespace Papers.lipics_icalp_2020_92

open Cslib Cslib.Communication Cslib.Communication.Lifting Cslib.Logic.PL Finset

/-! ### Lemma 20: Full-range lemma at `m = n ^ 20`, density `0.8`, deficiency `n ^ 4` -/

private theorem sixteen_mul_le_pow16 {n : ℕ} (hn : 2 ≤ n) (c : ℕ) (hc : c ≤ n) :
    (16 : ℝ) * (c : ℝ) * ((n ^ 4 : ℕ) + 1) ≤ ((n ^ 16 : ℕ) : ℝ) := by
  have h1 : 16 * c * (n ^ 4 + 1) ≤ n ^ 16 := by
    have h2 : n ^ 4 + 1 ≤ 2 * n ^ 4 := by
      have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
      omega
    have h3 : 32 ≤ n ^ 5 := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ n ^ 5 := Nat.pow_le_pow_left hn 5
    have h4 : n ^ 10 ≤ n ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc 16 * c * (n ^ 4 + 1)
        ≤ 16 * n * (2 * n ^ 4) := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hc) h2
      _ = 32 * n ^ 5 := by ring
      _ ≤ n ^ 5 * n ^ 5 := Nat.mul_le_mul_right _ h3
      _ = n ^ 10 := by rw [← pow_add]
      _ ≤ n ^ 16 := h4
  exact_mod_cast h1

/-- **Lemma 20 (free-coordinate form)**: With gadget size `m = n ^ 20` (`n ≥ 2`), if `A` is
nonempty, fixed outside `F`, and `0.8`-dense (`n ^ 16`-dense) on `F`, and `B` is fixed outside `F`
with deficiency at most `n ^ 4` on `F`, then every target Boolean vector on `F` is realized by
`ind x y` for some `(x, y) ∈ A × B`. -/
theorem lemma20_fullRange_on {n : ℕ} (hn : 2 ≤ n) (F : Finset (Fin n))
    {A : Finset (Fin n → Fin (n ^ 20))} {B : Finset (Fin n → Fin (n ^ 20) → Bool)}
    (hAne : A.Nonempty)
    (hAfix : ∀ x ∈ A, ∀ x' ∈ A, ∀ i ∉ F, x i = x' i)
    (hAdense : IsDense ((n ^ 16 : ℕ) : ℝ) F A)
    (hBfix : ∀ y ∈ B, ∀ y' ∈ B, ∀ i ∉ F, y i = y' i)
    (hBdef : (2 : ℝ) ^ (#F * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 4) * #B)
    (z : Fin n → Bool) :
    ∃ x ∈ A, ∃ y ∈ B, ∀ i ∈ F, y i (x i) = z i := by
  have hrpos : (0 : ℝ) < ((n ^ 16 : ℕ) : ℝ) := by positivity
  have hF_le : #F ≤ n := by simpa using Finset.card_le_univ F
  have hrD : 16 * (#F : ℝ) * ((n ^ 4 : ℕ) + 1) ≤ ((n ^ 16 : ℕ) : ℝ) :=
    sixteen_mul_le_pow16 hn #F hF_le
  exact exists_forall_eq_of_isDense hrpos hAne hAfix hAdense hBfix hBdef hrD (fun _ => z)

/-- **Lemma 20 (full-domain form)**: If `A ⊆ [n ^ 20]^n` is nonempty and `0.8`-dense
(`n ^ 16`-dense), and `B ⊆ ({0,1}^{n ^ 20})^n` has deficiency at most `n ^ 4`, then
`G(A × B) = {0,1}^n`. -/
theorem lemma20_fullRange {n : ℕ} (hn : 2 ≤ n)
    {A : Finset (Fin n → Fin (n ^ 20))} {B : Finset (Fin n → Fin (n ^ 20) → Bool)}
    (hAne : A.Nonempty)
    (hAdense : IsDense ((n ^ 16 : ℕ) : ℝ) Finset.univ A)
    (hBdef : (2 : ℝ) ^ (n * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 4) * #B)
    (z : Fin n → Bool) :
    ∃ x ∈ A, ∃ y ∈ B, Lifting.ind x y = z := by
  have hB' : (2 : ℝ) ^ (#(Finset.univ : Finset (Fin n)) * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 4) * #B := by
    simpa using hBdef
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    lemma20_fullRange_on hn Finset.univ hAne (fun _ _ _ _ _ hi => absurd (Finset.mem_univ _) hi)
      hAdense (fun _ _ _ _ _ hi => absurd (Finset.mem_univ _) hi) hB' z
  exact ⟨x, hx, y, hy, funext fun i => hxy i (Finset.mem_univ i)⟩

/-! ### Lemma 21: Density restoration from `0.85`-dense to `0.8`-dense -/

/-- **Lemma 21 (free-coordinate form)**: Let `X ⊆ [n ^ 20]^n` be nonempty and `0.85`-dense
(`n ^ 17`-dense) on `F`. If `A' ⊆ X` satisfies `|A'| ≥ |X| / 2 ^ (k + 1)`, then there exist
`I ⊆ F`, `α`, and nonempty `A ⊆ A'` fixed to `α` on `I` and `0.8`-dense (`n ^ 16`-dense) on
`F \ I` such that `n ^ #I ≤ 2 ^ (k + 1)` (strictly `<` when `I.Nonempty`),
`#I * Nat.log 2 n ≤ k + 1`, and `(#I : ℝ) < 20 * (k + 1) / Real.logb 2 (n ^ 20)`. -/
theorem lemma21_density_restoration_on {n k : ℕ} (hn : 2 ≤ n) (F : Finset (Fin n))
    {X A' : Finset (Fin n → Fin (n ^ 20))}
    (hXne : X.Nonempty)
    (hXdense : IsDense ((n ^ 17 : ℕ) : ℝ) F X)
    (hsub : A' ⊆ X)
    (hcard : (#X : ℝ) ≤ (2 : ℝ) ^ (k + 1) * #A') :
    ∃ (I : Finset (Fin n)) (α : Fin n → Fin (n ^ 20)) (A : Finset (Fin n → Fin (n ^ 20))),
      I ⊆ F ∧ A ⊆ A' ∧ A.Nonempty ∧
      (∀ x ∈ A, ∀ i ∈ I, x i = α i) ∧
      IsDense ((n ^ 16 : ℕ) : ℝ) (F \ I) A ∧
      n ^ #I ≤ 2 ^ (k + 1) ∧
      #I * Nat.log 2 n ≤ k + 1 ∧
      (#I : ℝ) < 20 * ((k : ℝ) + 1) / Real.logb 2 ((n ^ 20 : ℕ) : ℝ) := by
  have hA'ne : A'.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have hA'0 : #A' = 0 := by omega
    rw [hA'0, Nat.cast_zero, mul_zero] at hcard
    have hXpos : (0 : ℝ) < #X := by exact_mod_cast Finset.card_pos.mpr hXne
    linarith
  have ⟨x₀, _⟩ := hA'ne
  have hτ : (0 : ℝ) < ((n ^ 16 : ℕ) : ℝ) := by positivity
  obtain ⟨I, α, hIF, hA'le, hmax, hstrict⟩ :=
    exists_max_violates_or_empty (W := A') x₀ F ((n ^ 16 : ℕ) : ℝ)
  set A := agreeOn A' I α
  have hAne : A.Nonempty := agreeOn_nonempty_of_card_le hA'ne hA'le
  have hAdense : IsDense ((n ^ 16 : ℕ) : ℝ) (F \ I) A :=
    isDense_agreeOn hτ hA'le hmax hIF hstrict
  have hpow_strict : I.Nonempty → n ^ #I < 2 ^ (k + 1) := by
    intro hIne
    have hviol : (#A' : ℝ) < (#A : ℝ) * ((n ^ 16 : ℕ) : ℝ) ^ #I := hstrict hIne
    have hXag : (#A : ℝ) ≤ #(agreeOn X I α) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    have hXd := hXdense I hIF hIne α
    have hApos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
    have h16pos : (0 : ℝ) < ((n ^ 16 : ℕ) : ℝ) ^ #I := by positivity
    have hlt_r : (#A : ℝ) * ((n ^ 16 : ℕ) : ℝ) ^ #I * (n : ℝ) ^ #I <
        (#A : ℝ) * ((n ^ 16 : ℕ) : ℝ) ^ #I * (2 : ℝ) ^ (k + 1) := by
      have h17 : ((n ^ 17 : ℕ) : ℝ) ^ #I = ((n ^ 16 : ℕ) : ℝ) ^ #I * (n : ℝ) ^ #I := by
        rw [← mul_pow]
        congr 1
        push_cast
        ring
      calc (#A : ℝ) * ((n ^ 16 : ℕ) : ℝ) ^ #I * (n : ℝ) ^ #I
          = (#A : ℝ) * ((n ^ 17 : ℕ) : ℝ) ^ #I := by rw [h17, mul_assoc]
        _ ≤ #(agreeOn X I α) * ((n ^ 17 : ℕ) : ℝ) ^ #I := by gcongr
        _ ≤ #X := hXd
        _ ≤ (2 : ℝ) ^ (k + 1) * #A' := hcard
        _ < (2 : ℝ) ^ (k + 1) * ((#A : ℝ) * ((n ^ 16 : ℕ) : ℝ) ^ #I) :=
            mul_lt_mul_of_pos_left hviol (by positivity)
        _ = (#A : ℝ) * ((n ^ 16 : ℕ) : ℝ) ^ #I * (2 : ℝ) ^ (k + 1) := by ring
    have hn_lt : (n : ℝ) ^ #I < (2 : ℝ) ^ (k + 1) :=
      lt_of_mul_lt_mul_left hlt_r (mul_pos hApos h16pos).le
    exact_mod_cast hn_lt
  have hpow_le : n ^ #I ≤ 2 ^ (k + 1) := by
    by_cases hIne : I.Nonempty
    · exact (hpow_strict hIne).le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hIne]
      simp [Nat.one_le_two_pow]
  have hlog_le : #I * Nat.log 2 n ≤ k + 1 := by
    have h2 : 2 ^ (Nat.log 2 n * #I) ≤ 2 ^ (k + 1) := by
      calc 2 ^ (Nat.log 2 n * #I)
          = (2 ^ Nat.log 2 n) ^ #I := by rw [pow_mul]
        _ ≤ n ^ #I := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
        _ ≤ 2 ^ (k + 1) := hpow_le
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2
    linarith
  have hreal_lt : (#I : ℝ) < 20 * ((k : ℝ) + 1) / Real.logb 2 ((n ^ 20 : ℕ) : ℝ) := by
    have hlogm_pos : (0 : ℝ) < Real.logb 2 ((n ^ 20 : ℕ) : ℝ) := by
      refine Real.logb_pos (by norm_num) ?_
      have h1 : 1 < n ^ 20 := Nat.one_lt_pow (by norm_num) (by omega)
      exact_mod_cast h1
    rw [lt_div_iff₀ hlogm_pos]
    have hlogm_eq : Real.logb 2 ((n ^ 20 : ℕ) : ℝ) = 20 * Real.logb 2 (n : ℝ) := by
      rw [Nat.cast_pow, Real.logb_pow]
      norm_num
    rw [hlogm_eq]
    by_cases hIne : I.Nonempty
    · have hlt : ((n ^ #I : ℕ) : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hpow_strict hIne
      have hlog_lt : Real.logb 2 ((n ^ #I : ℕ) : ℝ) < Real.logb 2 ((2 ^ (k + 1) : ℕ) : ℝ) :=
        Real.logb_lt_logb (by norm_num) (by positivity) hlt
      rw [Nat.cast_pow, Real.logb_pow, Nat.cast_pow, Real.logb_pow] at hlog_lt
      push_cast at hlog_lt
      rw [Real.logb_self_eq_one (by norm_num)] at hlog_lt
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hIne]
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
  exact ⟨I, α, A, hIF, Finset.filter_subset _ _, hAne, fun x hx => (Finset.mem_filter.mp hx).2,
    hAdense, hpow_le, hlog_le, hreal_lt⟩

/-- **Lemma 21 (full-domain form)**. -/
theorem lemma21_density_restoration {n k : ℕ} (hn : 2 ≤ n)
    {X A' : Finset (Fin n → Fin (n ^ 20))}
    (hXne : X.Nonempty)
    (hXdense : IsDense ((n ^ 17 : ℕ) : ℝ) Finset.univ X)
    (hsub : A' ⊆ X)
    (hcard : (#X : ℝ) ≤ (2 : ℝ) ^ (k + 1) * #A') :
    ∃ (I : Finset (Fin n)) (α : Fin n → Fin (n ^ 20)) (A : Finset (Fin n → Fin (n ^ 20))),
      A ⊆ A' ∧ A.Nonempty ∧
      (∀ x ∈ A, ∀ i ∈ I, x i = α i) ∧
      IsDense ((n ^ 16 : ℕ) : ℝ) Iᶜ A ∧
      (#I : ℝ) < 20 * ((k : ℝ) + 1) / Real.logb 2 ((n ^ 20 : ℕ) : ℝ) := by
  obtain ⟨I, α, A, _, hsubA, hAne, hfix, hdense, _, _, hlt⟩ :=
    lemma21_density_restoration_on hn Finset.univ hXne hXdense hsub hcard
  exact ⟨I, α, A, hsubA, hAne, hfix, by simpa [Finset.compl_eq_univ_sdiff] using hdense, hlt⟩

/-! ### Helper lemmas for conjunction construction and Bob block fixing -/

/-- Build a propositional conjunction (term) checking `z i = target i` for all `i ∈ I`. -/
private noncomputable def termOfAssign {n : ℕ} (I : Finset (Fin n)) (target : Fin n → Bool) :
    Term (Fin n) :=
  I.toList.map fun i => (i, target i)

private theorem length_termOfAssign {n : ℕ} (I : Finset (Fin n)) (target : Fin n → Bool) :
    (termOfAssign I target).length = #I := by
  simp [termOfAssign]

private theorem eval_termOfAssign_eq_true_iff {n : ℕ} (I : Finset (Fin n)) (target : Fin n → Bool)
    (z : Fin n → Bool) :
    (termOfAssign I target).eval z = true ↔ ∀ i ∈ I, z i = target i := by
  rw [Term.eval_eq_true_iff]
  simp [termOfAssign]

/-- Pigeonhole on Bob's blocks over `I`: some fixing `β` on `I` retains at least a
`2 ^ (-(m * #I))` fraction of `W`. -/
private theorem exists_bob_block_fixing {n m : ℕ} (W : Finset (Fin n → Fin m → Bool))
    (I : Finset (Fin n)) :
    ∃ β : Fin n → Fin m → Bool,
      (#W : ℝ) ≤ #(W.filter fun y => ∀ i ∈ I, y i = β i) * (2 : ℝ) ^ (m * #I) := by
  classical
  let proj (y : Fin n → Fin m → Bool) : I → Fin m → Bool := fun i => y i.1
  let img : Finset (I → Fin m → Bool) := Finset.univ
  have hsum : #W = ∑ φ ∈ img, #(W.filter fun y => proj y = φ) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext y; simp [img]
    · intro φ₁ _ φ₂ _ hne
      exact Finset.disjoint_left.mpr fun y hy1 hy2 =>
        hne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
  have hcard_img : #img = 2 ^ (m * #I) := by
    simp [img, Fintype.card_pi, ← pow_mul]
  have himg_ne : img.Nonempty := Finset.univ_nonempty
  obtain ⟨φ, _, hmax⟩ := Finset.exists_max_image img (fun φ => #(W.filter fun y => proj y = φ))
    himg_ne
  let β : Fin n → Fin m → Bool := fun i a => if h : i ∈ I then φ ⟨i, h⟩ a else false
  have hfilt_eq : W.filter (fun y => proj y = φ) = W.filter (fun y => ∀ i ∈ I, y i = β i) := by
    ext y
    simp only [Finset.mem_filter, proj, β]
    refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h => ?_⟩
    · funext a
      have := congrFun (congrFun h ⟨i, hi⟩) a
      simp [hi, this]
    · funext ⟨i, hi⟩ a
      have := congrFun (h i hi) a
      simp only [hi, ↓reduceDIte] at this
      exact this
  refine ⟨β, ?_⟩
  have hnat : #W ≤ #(W.filter fun y => ∀ i ∈ I, y i = β i) * 2 ^ (m * #I) := by
    rw [← hfilt_eq, hsum, ← hcard_img, mul_comm]
    calc ∑ φ' ∈ img, #(W.filter fun y => proj y = φ')
        ≤ ∑ _φ' ∈ img, #(W.filter fun y => proj y = φ) :=
          Finset.sum_le_sum fun φ' hφ' => hmax φ' hφ'
      _ = #img * #(W.filter fun y => proj y = φ) := by simp
  exact_mod_cast hnat

/-! ### Algorithm 1 and Lemma 22: Primal order-preserving `DL(q)` simulation -/

/-- State carried across the outer loop of Algorithm 1. -/
private structure Alg1State (n : ℕ) (q : ℕ) where
  X : Finset (Fin n → Fin (n ^ 20))
  Y : Finset (Fin n → Fin (n ^ 20) → Bool)
  Z : Finset (Fin n → Bool)
  entries : List (Term (Fin n) × Fin (q + 1))

/-- Inner `while` loop of Algorithm 1 for a single rectangle entry `(R, ℓ)`.
Terminates because each extracted conjunction strictly shrinks `#Z`. -/
private noncomputable def alg1Inner {n q : ℕ} (hn : 2 ≤ n) (k : ℕ) (F : Finset (Fin n))
    (X0 : Finset (Fin n → Fin (n ^ 20))) (hX0ne : X0.Nonempty)
    (hX0dense : IsDense ((n ^ 17 : ℕ) : ℝ) F X0)
    (R : Set (Fin n → Fin (n ^ 20)) × Set (Fin n → Fin (n ^ 20) → Bool))
    (ℓ : Fin (q + 1))
    (X : Finset (Fin n → Fin (n ^ 20))) (hXsub : X ⊆ X0)
    (Y : Finset (Fin n → Fin (n ^ 20) → Bool))
    (Z : Finset (Fin n → Bool)) :
    Finset (Fin n → Fin (n ^ 20)) × Finset (Fin n → Fin (n ^ 20) → Bool) ×
      Finset (Fin n → Bool) × List (Term (Fin n) × Fin (q + 1)) := by
  classical
  let Yx (x : Fin n → Fin (n ^ 20)) : Finset (Fin n → Fin (n ^ 20) → Bool) :=
    Y.filter fun y => (x ∈ R.1 ∧ y ∈ R.2) ∧ Lifting.ind x y ∈ Z
  let A' : Finset (Fin n → Fin (n ^ 20)) :=
    X.filter fun x => (2 : ℝ) ^ (#F * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 4) * #(Yx x)
  exact if hsmall : (#A' : ℝ) * (2 : ℝ) ^ (k + 1) < (#X0 : ℝ) then
    (X \ A', Y \ (X \ A').biUnion Yx, Z, [])
  else
    have hcard : (#X0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * #A' := by
      push Not at hsmall; linarith
    have hA'sub : A' ⊆ X0 := (Finset.filter_subset _ _).trans hXsub
    have hlem21 := lemma21_density_restoration_on hn F hX0ne hX0dense hA'sub hcard
    let I := hlem21.choose
    let α := hlem21.choose_spec.choose
    let A := hlem21.choose_spec.choose_spec.choose
    have hAspec := hlem21.choose_spec.choose_spec.choose_spec
    let x' := hAspec.2.2.1.choose
    have hx'A : x' ∈ A := hAspec.2.2.1.choose_spec
    have hx'A' : x' ∈ A' := hAspec.2.1 hx'A
    have hYx'pos : (Yx x').Nonempty := by
      rw [← Finset.card_pos]
      by_contra h0
      have hcard0 : #(Yx x') = 0 := by omega
      have hle := (Finset.mem_filter.mp hx'A').2
      rw [hcard0, Nat.cast_zero, mul_zero] at hle
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (#F * n ^ 20) := by positivity
      linarith
    have hbob := exists_bob_block_fixing (Yx x') I
    let β := hbob.choose
    let B := (Yx x').filter fun y => ∀ i ∈ I, y i = β i
    have hBne : B.Nonempty := by
      rw [← Finset.card_pos]
      by_contra h0
      have hB0 : #B = 0 := by omega
      have hle := hbob.choose_spec
      change (#(Yx x') : ℝ) ≤ (#B : ℝ) * (2 : ℝ) ^ (n ^ 20 * #I) at hle
      rw [hB0, Nat.cast_zero, zero_mul] at hle
      have hpos : (0 : ℝ) < #(Yx x') := by exact_mod_cast Finset.card_pos.mpr hYx'pos
      linarith
    let C := termOfAssign I (fun i => β i (α i))
    let Z' := Z.filter fun z => C.eval z = false
    have hZlt : #Z' < #Z := by
      obtain ⟨y', hy'⟩ := hBne
      have hy'Yx : y' ∈ Yx x' := (Finset.mem_filter.mp hy').1
      have hy'I : ∀ i ∈ I, y' i = β i := (Finset.mem_filter.mp hy').2
      have hz'Z : Lifting.ind x' y' ∈ Z := (Finset.mem_filter.mp hy'Yx).2.2
      have hfixI : ∀ x ∈ A, ∀ i ∈ I, x i = α i := hAspec.2.2.2.1
      have hCz' : C.eval (Lifting.ind x' y') = true := by
        rw [eval_termOfAssign_eq_true_iff]
        intro i hi
        simp [Lifting.ind_apply, hfixI x' hx'A i hi, hy'I i hi]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have hmem : Lifting.ind x' y' ∈ Z' := heq.symm ▸ hz'Z
      have hfalse := (Finset.mem_filter.mp hmem).2
      exact Bool.false_ne_true (hfalse.symm.trans hCz')
    let res := alg1Inner hn k F X0 hX0ne hX0dense R ℓ X hXsub Y Z'
    (res.1, res.2.1, res.2.2.1, (C, ℓ) :: res.2.2.2)
termination_by #Z
decreasing_by exact hZlt

/-- Specification of the inner loop of Algorithm 1 for a single rectangle entry `(R, ℓ)`. -/
private theorem alg1Inner_spec {n q : ℕ} (hn : 2 ≤ n) (k : ℕ) (F : Finset (Fin n))
    (X0 : Finset (Fin n → Fin (n ^ 20))) (hX0ne : X0.Nonempty)
    (hX0fix : ∀ x ∈ X0, ∀ x' ∈ X0, ∀ i ∉ F, x i = x' i)
    (hX0dense : IsDense ((n ^ 17 : ℕ) : ℝ) F X0)
    (Y0 : Finset (Fin n → Fin (n ^ 20) → Bool))
    (hY0fix : ∀ y ∈ Y0, ∀ y' ∈ Y0, ∀ i ∉ F, y i = y' i)
    (ρ : Fin n → Bool)
    (hind_fixed : ∀ x ∈ X0, ∀ y ∈ Y0, ∀ i ∉ F, y i (x i) = ρ i)
    (R : Set (Fin n → Fin (n ^ 20)) × Set (Fin n → Fin (n ^ 20) → Bool))
    (ℓ : Fin (q + 1))
    (X : Finset (Fin n → Fin (n ^ 20))) (hXsub : X ⊆ X0)
    (Y : Finset (Fin n → Fin (n ^ 20) → Bool)) (hYsub : Y ⊆ Y0)
    (Z : Finset (Fin n → Bool))
    (hZρ : ∀ z ∈ Z, ∀ i ∉ F, z i = ρ i) :
    let res := alg1Inner hn k F X0 hX0ne hX0dense R ℓ X hXsub Y Z
    res.1 ⊆ X ∧
    res.2.1 ⊆ Y ∧
    res.2.2.1 ⊆ Z ∧
    ((#(X \ res.1) : ℝ) * (2 : ℝ) ^ (k + 1) ≤ (#X0 : ℝ)) ∧
    ((#(Y \ res.2.1) : ℝ) * (2 : ℝ) ^ (n ^ 4) ≤ (#X0 : ℝ) * (2 : ℝ) ^ (#F * n ^ 20)) ∧
    (∀ e ∈ res.2.2.2, e.2 = ℓ ∧ e.1.length * Nat.log 2 n ≤ k + 1) ∧
    (∀ z ∈ Z, z ∈ res.2.2.1 ↔ ∀ e ∈ res.2.2.2, e.1.eval z = false) ∧
    (∀ z ∈ Z, (∃ e ∈ res.2.2.2, e.1.eval z = true) →
      ∃ x ∈ X, ∃ y ∈ Y, (x ∈ R.1 ∧ y ∈ R.2) ∧ Lifting.ind x y = z) ∧
    (∀ x ∈ res.1, ∀ y ∈ res.2.1, Lifting.ind x y ∈ res.2.2.1 → ¬(x ∈ R.1 ∧ y ∈ R.2)) := by
  classical
  induction hcardZ : #Z using Nat.strong_induction_on generalizing Z with
  | _ mZ ih =>
    rw [alg1Inner]
    set Yx : (Fin n → Fin (n ^ 20)) → Finset (Fin n → Fin (n ^ 20) → Bool) :=
      fun x => Y.filter fun y => (x ∈ R.1 ∧ y ∈ R.2) ∧ Lifting.ind x y ∈ Z
    set A' : Finset (Fin n → Fin (n ^ 20)) :=
      X.filter fun x => (2 : ℝ) ^ (#F * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 4) * #(Yx x)
    split_ifs with hsmall
    · -- Base (break) case: `|A'| * 2^(k+1) < |X0|`
      refine ⟨Finset.sdiff_subset, Finset.sdiff_subset, subset_rfl, ?_, ?_,
        (fun _ h => by cases h), (fun z hz => by simp [hz]),
        (fun _ _ ⟨_, h, _⟩ => by cases h), ?_⟩
      · have hsub_sdiff : X \ (X \ A') ⊆ A' := fun x hx => by
          simp only [Finset.mem_sdiff, not_and, not_not] at hx
          exact hx.2 hx.1
        have hle : (#(X \ (X \ A')) : ℝ) ≤ #A' := by exact_mod_cast Finset.card_le_card hsub_sdiff
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) by positivity]
      · have hsub_Y : Y \ (Y \ (X \ A').biUnion Yx) ⊆ (X \ A').biUnion Yx := fun y hy => by
          simp only [Finset.mem_sdiff, not_and, not_not] at hy
          exact hy.2 hy.1
        have hcardY : (#(Y \ (Y \ (X \ A').biUnion Yx)) : ℝ) * (2 : ℝ) ^ (n ^ 4) ≤
            (#X0 : ℝ) * (2 : ℝ) ^ (#F * n ^ 20) := by
          have h1 : #(Y \ (Y \ (X \ A').biUnion Yx)) ≤ ∑ x ∈ X \ A', #(Yx x) :=
            (Finset.card_le_card hsub_Y).trans Finset.card_biUnion_le
          have h1r : (#(Y \ (Y \ (X \ A').biUnion Yx)) : ℝ) ≤ ∑ x ∈ X \ A', (#(Yx x) : ℝ) := by
            exact_mod_cast h1
          have h2 : ∑ x ∈ X \ A', ((#(Yx x) : ℝ) * (2 : ℝ) ^ (n ^ 4)) ≤
              ∑ _x ∈ X \ A', (2 : ℝ) ^ (#F * n ^ 20) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
            have hxNot : x ∉ A' := (Finset.mem_sdiff.mp hx).2
            simp only [A', Finset.mem_filter, hxX, true_and, not_le] at hxNot
            linarith
          have hXle : (#(X \ A') : ℝ) ≤ #X0 := by
            exact_mod_cast Finset.card_le_card (Finset.sdiff_subset.trans hXsub)
          calc (#(Y \ (Y \ (X \ A').biUnion Yx)) : ℝ) * (2 : ℝ) ^ (n ^ 4)
              ≤ (∑ x ∈ X \ A', (#(Yx x) : ℝ)) * (2 : ℝ) ^ (n ^ 4) := by gcongr
            _ = ∑ x ∈ X \ A', ((#(Yx x) : ℝ) * (2 : ℝ) ^ (n ^ 4)) := Finset.sum_mul _ _ _
            _ ≤ ∑ _x ∈ X \ A', (2 : ℝ) ^ (#F * n ^ 20) := h2
            _ = (#(X \ A') : ℝ) * (2 : ℝ) ^ (#F * n ^ 20) := by simp
            _ ≤ (#X0 : ℝ) * (2 : ℝ) ^ (#F * n ^ 20) := by gcongr
        exact hcardY
      · intro x hx y hy hz hR
        have hxX : x ∈ X \ A' := hx
        have hyY : y ∈ Y := (Finset.mem_sdiff.mp hy).1
        have hyNot : y ∉ (X \ A').biUnion Yx := (Finset.mem_sdiff.mp hy).2
        apply hyNot
        exact Finset.mem_biUnion.mpr ⟨x, hxX, Finset.mem_filter.mpr ⟨hyY, hR, hz⟩⟩
    · -- Recursive (extraction) case: `|X0| ≤ 2^(k+1) * |A'|`
      have hcard : (#X0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * #A' := by
        push Not at hsmall; linarith
      have hA'sub : A' ⊆ X0 := (Finset.filter_subset _ _).trans hXsub
      have hlem21 := lemma21_density_restoration_on hn F hX0ne hX0dense hA'sub hcard
      set I := hlem21.choose
      set α := hlem21.choose_spec.choose
      set A := hlem21.choose_spec.choose_spec.choose
      have hAspec := hlem21.choose_spec.choose_spec.choose_spec
      have hIF : I ⊆ F := hAspec.1
      have hAA' : A ⊆ A' := hAspec.2.1
      have hAne : A.Nonempty := hAspec.2.2.1
      have hAfixI : ∀ x ∈ A, ∀ i ∈ I, x i = α i := hAspec.2.2.2.1
      have hAdense : IsDense ((n ^ 16 : ℕ) : ℝ) (F \ I) A := hAspec.2.2.2.2.1
      have hIlog : #I * Nat.log 2 n ≤ k + 1 := hAspec.2.2.2.2.2.2.1
      set x' := hAne.choose
      have hx'A : x' ∈ A := hAne.choose_spec
      have hx'A' : x' ∈ A' := hAA' hx'A
      have hYx'def : (2 : ℝ) ^ (#F * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 4) * #(Yx x') :=
        (Finset.mem_filter.mp hx'A').2
      have hbob := exists_bob_block_fixing (Yx x') I
      set β := hbob.choose
      set B := (Yx x').filter fun y => ∀ i ∈ I, y i = β i
      have hBcard : (#(Yx x') : ℝ) ≤ (#B : ℝ) * (2 : ℝ) ^ (n ^ 20 * #I) := hbob.choose_spec
      set C := termOfAssign I (fun i => β i (α i))
      set Z' := Z.filter fun z => C.eval z = false
      have hZ'lt : #Z' < mZ := by
        rw [← hcardZ]
        have hYx'pos : (Yx x').Nonempty := by
          rw [← Finset.card_pos]
          by_contra h0
          have hcard0 : #(Yx x') = 0 := by omega
          rw [hcard0, Nat.cast_zero, mul_zero] at hYx'def
          linarith [show (0 : ℝ) < (2 : ℝ) ^ (#F * n ^ 20) by positivity]
        have hBne : B.Nonempty := by
          rw [← Finset.card_pos]
          by_contra h0
          have hB0 : #B = 0 := by omega
          rw [hB0, Nat.cast_zero, zero_mul] at hBcard
          have hpos : (0 : ℝ) < #(Yx x') := by exact_mod_cast Finset.card_pos.mpr hYx'pos
          linarith
        obtain ⟨y', hy'⟩ := hBne
        have hy'Yx : y' ∈ Yx x' := (Finset.mem_filter.mp hy').1
        have hy'I : ∀ i ∈ I, y' i = β i := (Finset.mem_filter.mp hy').2
        have hz'Z : Lifting.ind x' y' ∈ Z := (Finset.mem_filter.mp hy'Yx).2.2
        have hCz' : C.eval (Lifting.ind x' y') = true := by
          rw [eval_termOfAssign_eq_true_iff]
          intro i hi
          simp [Lifting.ind_apply, hAfixI x' hx'A i hi, hy'I i hi]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
        intro heq
        have hmem : Lifting.ind x' y' ∈ Z' := heq.symm ▸ hz'Z
        exact Bool.false_ne_true ((Finset.mem_filter.mp hmem).2.symm.trans hCz')
      have hIH := ih #Z' hZ'lt Z' (fun z hz => hZρ z (Finset.mem_filter.mp hz).1) rfl
      obtain ⟨hX', hY', hZ'sub, hXdel, hYdel, hent, hZiff, hwit, hdisj⟩ := hIH
      refine ⟨hX', hY', hZ'sub.trans (Finset.filter_subset _ _), hXdel, hYdel, ?_, ?_, ?_, hdisj⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨rfl, by rwa [length_termOfAssign]⟩
        · exact hent e he
      · intro z hz
        simp only [List.mem_cons, forall_eq_or_imp]
        constructor
        · intro hz_end
          have hzZ' : z ∈ Z' := hZ'sub hz_end
          exact ⟨(Finset.mem_filter.mp hzZ').2, (hZiff z hzZ').mp hz_end⟩
        · rintro ⟨hCf, hrest⟩
          have hzZ' : z ∈ Z' := Finset.mem_filter.mpr ⟨hz, hCf⟩
          exact (hZiff z hzZ').mpr hrest
      · intro z hz ⟨e, he, hez⟩
        have hC_wit : C.eval z = true →
            ∃ x ∈ X, ∃ y ∈ Y, (x ∈ R.1 ∧ y ∈ R.2) ∧ Lifting.ind x y = z := by
          intro hCz
          have hAsubX : A ⊆ X := hAA'.trans (Finset.filter_subset _ _)
          have hAsubX0 : A ⊆ X0 := hAsubX.trans hXsub
          have hBsubY : B ⊆ Y := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          have hBsubY0 : B ⊆ Y0 := hBsubY.trans hYsub
          have hAfix' : ∀ x ∈ A, ∀ x'' ∈ A, ∀ i ∉ F \ I, x i = x'' i := by
            intro x hx x'' hx'' i hi
            by_cases hiI : i ∈ I
            · rw [hAfixI x hx i hiI, hAfixI x'' hx'' i hiI]
            · have hiF : i ∉ F := fun hF => hi (Finset.mem_sdiff.mpr ⟨hF, hiI⟩)
              exact hX0fix x (hAsubX0 hx) x'' (hAsubX0 hx'') i hiF
          have hBfix' : ∀ y ∈ B, ∀ y'' ∈ B, ∀ i ∉ F \ I, y i = y'' i := by
            intro y hy y'' hy'' i hi
            by_cases hiI : i ∈ I
            · rw [(Finset.mem_filter.mp hy).2 i hiI, (Finset.mem_filter.mp hy'').2 i hiI]
            · have hiF : i ∉ F := fun hF => hi (Finset.mem_sdiff.mpr ⟨hF, hiI⟩)
              exact hY0fix y (hBsubY0 hy) y'' (hBsubY0 hy'') i hiF
          have hBdef' : (2 : ℝ) ^ (#(F \ I) * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 4) * #B := by
            have hcardF : #(F \ I) + #I = #F := Finset.card_sdiff_add_card_eq_card hIF
            have hmul : (2 : ℝ) ^ (#(F \ I) * n ^ 20) * (2 : ℝ) ^ (n ^ 20 * #I) ≤
                (2 : ℝ) ^ (n ^ 4) * #B * (2 : ℝ) ^ (n ^ 20 * #I) := by
              calc (2 : ℝ) ^ (#(F \ I) * n ^ 20) * (2 : ℝ) ^ (n ^ 20 * #I)
                  = (2 : ℝ) ^ (#F * n ^ 20) := by
                    rw [← pow_add, ← hcardF, add_mul, mul_comm (n ^ 20) #I]
                _ ≤ (2 : ℝ) ^ (n ^ 4) * #(Yx x') := hYx'def
                _ ≤ (2 : ℝ) ^ (n ^ 4) * ((#B : ℝ) * (2 : ℝ) ^ (n ^ 20 * #I)) := by gcongr
                _ = (2 : ℝ) ^ (n ^ 4) * #B * (2 : ℝ) ^ (n ^ 20 * #I) := by ring
            exact le_of_mul_le_mul_right hmul (by positivity)
          obtain ⟨x, hxA, y, hyB, hxyFI⟩ :=
            lemma20_fullRange_on hn (F \ I) hAne hAfix' hAdense hBfix' hBdef' z
          have hxR1 : x ∈ R.1 := by
            have hxA' : x ∈ A' := hAA' hxA
            have hYxdef : (2 : ℝ) ^ (#F * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 4) * #(Yx x) :=
              (Finset.mem_filter.mp hxA').2
            have hYxne : (Yx x).Nonempty := by
              rw [← Finset.card_pos]
              by_contra h0
              have h0' : #(Yx x) = 0 := by omega
              rw [h0', Nat.cast_zero, mul_zero] at hYxdef
              linarith [show (0 : ℝ) < (2 : ℝ) ^ (#F * n ^ 20) by positivity]
            obtain ⟨y₀, hy₀⟩ := hYxne
            exact (Finset.mem_filter.mp hy₀).2.1.1
          have hyR2 : y ∈ R.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hyB).1).2.1.2
          have hind : Lifting.ind x y = z := by
            funext i
            by_cases hiI : i ∈ I
            · have hzI := (eval_termOfAssign_eq_true_iff I _ z).mp hCz i hiI
              rw [Lifting.ind_apply, hAfixI x hxA i hiI, (Finset.mem_filter.mp hyB).2 i hiI, hzI]
            · by_cases hiF : i ∈ F
              · exact hxyFI i (Finset.mem_sdiff.mpr ⟨hiF, hiI⟩)
              · rw [Lifting.ind_apply, hind_fixed x (hAsubX0 hxA) y (hBsubY0 hyB) i hiF,
                  hZρ z hz i hiF]
          exact ⟨x, hAsubX hxA, y, hBsubY hyB, ⟨hxR1, hyR2⟩, hind⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hC_wit hez
        · by_cases hCz : C.eval z = true
          · exact hC_wit hCz
          · exact hwit z (Finset.mem_filter.mpr ⟨hz, Bool.eq_false_iff.mpr hCz⟩) ⟨e, he, hez⟩

private theorem col_deletion_budget {n k : ℕ} (hn : 22 ≤ n) (hk : k ≤ n * Nat.log 2 n)
    (F : Finset (Fin n)) :
    ((n ^ 20 : ℕ) : ℝ) ^ #F * (2 : ℝ) ^ (n ^ 3 + k + 1) ≤ (2 : ℝ) ^ (n ^ 4) := by
  have hF : #F ≤ n := by simpa using Finset.card_le_univ F
  have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hclog_le : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hexp : 20 * #F * Nat.clog 2 n + (n ^ 3 + k + 1) ≤ n ^ 4 := by
    have h1 : 20 * #F * Nat.clog 2 n ≤ 20 * (n * n) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 20 (Nat.mul_le_mul hF hclog_le)
    have h2 : k ≤ n * n := hk.trans (Nat.mul_le_mul_left n hlog_le)
    have hsq : 21 * (n * n) ≤ n ^ 3 := by
      calc 21 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ (by omega)
        _ = n ^ 3 := by ring
    have h4 : 22 * n ^ 3 ≤ n ^ 4 := by
      calc 22 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hn
        _ = n ^ 4 := by ring
    have h3 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
    omega
  have hm_le : (n ^ 20 : ℕ) ≤ 2 ^ (20 * Nat.clog 2 n) := by
    calc n ^ 20 ≤ (2 ^ Nat.clog 2 n) ^ 20 :=
          Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) n) 20
      _ = 2 ^ (20 * Nat.clog 2 n) := by rw [← pow_mul, mul_comm]
  have hnat : (n ^ 20) ^ #F * 2 ^ (n ^ 3 + k + 1) ≤ 2 ^ (n ^ 4) := by
    calc (n ^ 20) ^ #F * 2 ^ (n ^ 3 + k + 1)
        ≤ (2 ^ (20 * Nat.clog 2 n)) ^ #F * 2 ^ (n ^ 3 + k + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm_le #F)
      _ = 2 ^ (20 * #F * Nat.clog 2 n + (n ^ 3 + k + 1)) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (n ^ 4) := Nat.pow_le_pow_right (by norm_num) hexp
  exact_mod_cast hnat

private theorem conj_evalLevelAux_eq_zero {q : ℕ} {ι : Type*}
    (E : List (Term ι × Fin (q + 1))) (z : ι → Bool) (h : ∀ e ∈ E, e.1.eval z = false) :
    AltConjDL.evalLevelAux E z = 0 := by
  induction E with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨c, l⟩
    simp only [AltConjDL.evalLevelAux_cons, h (c, l) List.mem_cons_self, Bool.false_eq_true,
      ↓reduceIte]
    exact ih fun d hd => h d (List.mem_cons_of_mem _ hd)

private theorem conj_evalLevelAux_append_of_false {q : ℕ} {ι : Type*}
    (E₁ E₂ : List (Term ι × Fin (q + 1))) (z : ι → Bool) (h : ∀ e ∈ E₁, e.1.eval z = false) :
    AltConjDL.evalLevelAux (E₁ ++ E₂) z = AltConjDL.evalLevelAux E₂ z := by
  induction E₁ with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨c, l⟩
    simp only [List.cons_append, AltConjDL.evalLevelAux_cons, h (c, l) List.mem_cons_self,
      Bool.false_eq_true, ↓reduceIte]
    exact ih fun d hd => h d (List.mem_cons_of_mem _ hd)

private theorem conj_evalLevelAux_append_of_true {q : ℕ} {ι : Type*}
    (E₁ E₂ : List (Term ι × Fin (q + 1))) (z : ι → Bool) (h : ∃ e ∈ E₁, e.1.eval z = true) :
    AltConjDL.evalLevelAux (E₁ ++ E₂) z = AltConjDL.evalLevelAux E₁ z := by
  induction E₁ with
  | nil => obtain ⟨_, h, _⟩ := h; cases h
  | cons e rest ih =>
    rcases e with ⟨c, l⟩
    simp only [List.cons_append, AltConjDL.evalLevelAux_cons]
    cases he : c.eval z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨e₀, he₀, he₀z⟩ := h
      rcases List.mem_cons.mp he₀ with rfl | he₀
      · exact absurd (he.symm.trans he₀z) Bool.false_ne_true
      · exact ih ⟨e₀, he₀, he₀z⟩
    · simp only [↓reduceIte]

private theorem conj_evalLevelAux_eq_of_const_level {q : ℕ} {ι : Type*}
    (E : List (Term ι × Fin (q + 1))) (ℓ : Fin (q + 1)) (z : ι → Bool)
    (hlev : ∀ e ∈ E, e.2 = ℓ) (htrue : ∃ e ∈ E, e.1.eval z = true) :
    AltConjDL.evalLevelAux E z = ℓ := by
  induction E with
  | nil => obtain ⟨_, h, _⟩ := htrue; cases h
  | cons e rest ih =>
    rcases e with ⟨c, l⟩
    simp only [AltConjDL.evalLevelAux_cons]
    cases he : c.eval z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨e₀, he₀, he₀z⟩ := htrue
      rcases List.mem_cons.mp he₀ with rfl | he₀
      · exact absurd (he.symm.trans he₀z) Bool.false_ne_true
      · exact ih (fun d hd => hlev d (List.mem_cons_of_mem _ hd)) ⟨e₀, he₀, he₀z⟩
    · simp only [↓reduceIte]
      exact hlev (c, l) List.mem_cons_self

private theorem rect_evalLevelAux_eq_zero {q : ℕ} {X Y : Type*}
    (E : List ((Set X × Set Y) × Fin (q + 1))) (x : X) (y : Y)
    (h : ∀ d ∈ E, ¬(x ∈ d.1.1 ∧ y ∈ d.1.2)) :
    AltRectDL.evalLevelAux E x y = 0 := by
  induction E with
  | nil => rfl
  | cons d rest ih =>
    rcases d with ⟨r, l⟩
    simp only [AltRectDL.evalLevelAux_cons, h (r, l) List.mem_cons_self, ↓reduceIte]
    exact ih fun d' hd' => h d' (List.mem_cons_of_mem _ hd')

private theorem rect_evalLevelAux_append_cons {q : ℕ} {X Y : Type*}
    (pref suff : List ((Set X × Set Y) × Fin (q + 1)))
    (entry : (Set X × Set Y) × Fin (q + 1)) (x : X) (y : Y)
    (hpref : ∀ d ∈ pref, ¬(x ∈ d.1.1 ∧ y ∈ d.1.2)) (hentry : x ∈ entry.1.1 ∧ y ∈ entry.1.2) :
    AltRectDL.evalLevelAux (pref ++ entry :: suff) x y = entry.2 := by
  induction pref with
  | nil =>
    rcases entry with ⟨r, l⟩
    simp only [List.nil_append, AltRectDL.evalLevelAux_cons]
    split_ifs with h
    · rfl
    · exact absurd hentry h
  | cons d rest ih =>
    rcases d with ⟨r, l⟩
    simp only [List.cons_append, AltRectDL.evalLevelAux_cons, hpref (r, l) List.mem_cons_self,
      ↓reduceIte]
    exact ih fun d' hd' => hpref d' (List.mem_cons_of_mem _ hd')

/-- **Lemma 22 (free-coordinate form, Algorithm 1)**: Suppose `n ≥ 22`, `m = n ^ 20`, `X0` is
nonempty, fixed outside `F`, and `0.85`-dense (`n ^ 17`-dense) on `F`, `Y0` is fixed outside `F`
with deficiency at most `n ^ 3` on `F`, and every `(x, y) ∈ X0 × Y0` gives `ind x y = ρ` outside
`F`. If `L : AltRectDL q` computes `f ∘ g^n` on `X0 × Y0` with `L.length ≤ 2 ^ k` and
`k ≤ n * Nat.log 2 n`, then there exists `L_C : AltConjDL q (Fin n)` computing `f` on all inputs
agreeing with `ρ` outside `F`, with `L_C.cost * Nat.log 2 n ≤ k + 1`. -/
theorem lemma22_simulation_on {n q k : ℕ} (hn : 22 ≤ n) (hk : k ≤ n * Nat.log 2 n)
    (F : Finset (Fin n)) (ρ : Fin n → Bool)
    (f : PartialQueryFun (Fin n))
    {X0 : Finset (Fin n → Fin (n ^ 20))} {Y0 : Finset (Fin n → Fin (n ^ 20) → Bool)}
    (hX0ne : X0.Nonempty)
    (hX0fix : ∀ x ∈ X0, ∀ x' ∈ X0, ∀ i ∉ F, x i = x' i)
    (hX0dense : IsDense ((n ^ 17 : ℕ) : ℝ) F X0)
    (hY0fix : ∀ y ∈ Y0, ∀ y' ∈ Y0, ∀ i ∉ F, y i = y' i)
    (hY0def : (2 : ℝ) ^ (#F * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 3) * #Y0)
    (hind_fixed : ∀ x ∈ X0, ∀ y ∈ Y0, ∀ i ∉ F, y i (x i) = ρ i)
    (L : AltRectDL q (Fin n → Fin (n ^ 20)) (Fin n → Fin (n ^ 20) → Bool))
    (hLcomp : L.ComputesOn (liftPartial f (n ^ 20)) (X0 : Set _) (Y0 : Set _))
    (hLlen : L.length ≤ 2 ^ k) :
    ∃ LC : AltConjDL q (Fin n),
      (∀ z, (∀ i ∉ F, z i = ρ i) → ∀ b, f z = some b → LC.eval z = b) ∧
      LC.cost * Nat.log 2 n ≤ k + 1 := by
  classical
  have hn2 : 2 ≤ n := by omega
  let Z0 : Finset (Fin n → Bool) :=
    Finset.univ.filter fun z => (f z).isSome ∧ ∀ i ∉ F, z i = ρ i
  -- Inductive execution of the outer loop over any prefix/suffix of `L.entries`.
  have houter : ∀ (pref suff : List ((Set (Fin n → Fin (n ^ 20)) ×
        Set (Fin n → Fin (n ^ 20) → Bool)) × Fin (q + 1))),
      L.entries = pref ++ suff →
      ∃ (X : Finset (Fin n → Fin (n ^ 20))) (Y : Finset (Fin n → Fin (n ^ 20) → Bool))
        (Z : Finset (Fin n → Bool)) (E : List (Term (Fin n) × Fin (q + 1))),
        X ⊆ X0 ∧ Y ⊆ Y0 ∧ Z ⊆ Z0 ∧
        ((#(X0 \ X) : ℝ) * (2 : ℝ) ^ (k + 1) ≤ (pref.length : ℝ) * (#X0 : ℝ)) ∧
        ((#(Y0 \ Y) : ℝ) * (2 : ℝ) ^ (n ^ 4) ≤
          (pref.length : ℝ) * (#X0 : ℝ) * (2 : ℝ) ^ (#F * n ^ 20)) ∧
        (∀ e ∈ E, 0 < (e.2 : ℕ) ∧ e.1.length * Nat.log 2 n ≤ k + 1) ∧
        E.Pairwise (fun e₁ e₂ => (e₂.2 : ℕ) ≤ (e₁.2 : ℕ)) ∧
        (∀ e ∈ E, ∀ d ∈ suff, (d.2 : ℕ) ≤ (e.2 : ℕ)) ∧
        (∀ z ∈ Z0, z ∈ Z ↔ ∀ e ∈ E, e.1.eval z = false) ∧
        (∀ z ∈ Z0, z ∉ Z →
          decide (Odd (AltConjDL.evalLevelAux E z : ℕ)) = (f z).getD false) ∧
        (∀ x ∈ X, ∀ y ∈ Y, Lifting.ind x y ∈ Z →
          ∀ d ∈ pref, ¬(x ∈ d.1.1 ∧ y ∈ d.1.2)) := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
      intro suff hsuff
      refine ⟨X0, Y0, Z0, [], subset_rfl, subset_rfl, subset_rfl, by simp, by simp,
        (fun _ h => by cases h), List.Pairwise.nil, (fun _ h => by cases h),
        (fun z hz => by simp [hz]), (fun z hz hnot => absurd hz hnot),
        (fun _ _ _ _ _ _ h => by cases h)⟩
    | append_singleton pref entry ih =>
      intro suff hsplit
      have hsplit' : L.entries = pref ++ (entry :: suff) := by
        simpa [List.append_assoc] using hsplit
      obtain ⟨X, Y, Z, E, hXsub, hYsub, hZsub, hXdel, hYdel, hEprop, hEanti, hEsuff,
        hZiff, hEval, hDisj⟩ := ih (entry :: suff) hsplit'
      have hZρ : ∀ z ∈ Z, ∀ i ∉ F, z i = ρ i :=
        fun z hz => (Finset.mem_filter.mp (hZsub hz)).2.2
      set res := alg1Inner hn2 k F X0 hX0ne hX0dense entry.1 entry.2 X hXsub Y Z
      obtain ⟨hX'sub, hY'sub, hZ'sub, hX'del, hY'del, hE'prop, hZ'iff, hE'wit, hDisj'⟩ :=
        alg1Inner_spec hn2 k F X0 hX0ne hX0fix hX0dense Y0 hY0fix ρ hind_fixed
          entry.1 entry.2 X hXsub Y hYsub Z hZρ
      have hentry_in : entry ∈ L.entries := by
        rw [hsplit]; simp
      have hentry_pos : 0 < (entry.2 : ℕ) := L.pos_level entry hentry_in
      refine ⟨res.1, res.2.1, res.2.2.1, E ++ res.2.2.2,
        hX'sub.trans hXsub, hY'sub.trans hYsub, hZ'sub.trans hZsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hpart : X0 \ res.1 ⊆ (X0 \ X) ∪ (X \ res.1) := fun x hx => by
          simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          by_cases hxX : x ∈ X
          · exact Or.inr ⟨hxX, hx.2⟩
          · exact Or.inl ⟨hx.1, hxX⟩
        have hcard_le : (#(X0 \ res.1) : ℝ) ≤ #(X0 \ X) + #(X \ res.1) := by
          exact_mod_cast (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) by positivity]
      · have hpart : Y0 \ res.2.1 ⊆ (Y0 \ Y) ∪ (Y \ res.2.1) := fun y hy => by
          simp only [Finset.mem_sdiff, Finset.mem_union] at hy ⊢
          by_cases hyY : y ∈ Y
          · exact Or.inr ⟨hyY, hy.2⟩
          · exact Or.inl ⟨hy.1, hyY⟩
        have hcard_le : (#(Y0 \ res.2.1) : ℝ) ≤ #(Y0 \ Y) + #(Y \ res.2.1) := by
          exact_mod_cast (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (n ^ 4) by positivity]
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hEprop e he
        · obtain ⟨hlev, hlen⟩ := hE'prop e he
          exact ⟨hlev ▸ hentry_pos, hlen⟩
      · rw [List.pairwise_append]
        refine ⟨hEanti, ?_, ?_⟩
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj _
          have h1 := (hE'prop _ (List.getElem_mem hi)).1
          have h2 := (hE'prop _ (List.getElem_mem hj)).1
          rw [h1, h2]
        · intro e he e' he'
          rw [(hE'prop e' he').1]
          exact hEsuff e he entry List.mem_cons_self
      · intro e he d hd
        rcases List.mem_append.mp he with he | he
        · exact hEsuff e he d (List.mem_cons_of_mem _ hd)
        · rw [(hE'prop e he).1]
          have hanti := L.antitone_level
          rw [hsplit'] at hanti
          have hsuff_anti := (List.pairwise_append.mp hanti).2.1
          exact (List.pairwise_cons.mp hsuff_anti).1 d hd
      · intro z hz0
        simp only [List.mem_append, or_imp, forall_and]
        constructor
        · intro hz_end
          have hzZ : z ∈ Z := hZ'sub hz_end
          exact ⟨(hZiff z hz0).mp hzZ, (hZ'iff z hzZ).mp hz_end⟩
        · rintro ⟨hEfalse, hE'false⟩
          have hzZ : z ∈ Z := (hZiff z hz0).mpr hEfalse
          exact (hZ'iff z hzZ).mpr hE'false
      · intro z hz0 hzNot
        by_cases hzZ : z ∈ Z
        · -- `z` was not accepted by `E`, so it is accepted by `res.2.2.2`!
          have hEfalse : ∀ e ∈ E, e.1.eval z = false := (hZiff z hz0).mp hzZ
          have hex_e' : ∃ e ∈ res.2.2.2, e.1.eval z = true := by
            by_contra hall
            push Not at hall
            have hallf : ∀ e ∈ res.2.2.2, e.1.eval z = false :=
              fun e he => Bool.eq_false_iff.mpr (hall e he)
            exact hzNot ((hZ'iff z hzZ).mpr hallf)
          have haux_append : AltConjDL.evalLevelAux (E ++ res.2.2.2) z =
              AltConjDL.evalLevelAux res.2.2.2 z :=
            conj_evalLevelAux_append_of_false E res.2.2.2 z hEfalse
          have haux_res : AltConjDL.evalLevelAux res.2.2.2 z = entry.2 :=
            conj_evalLevelAux_eq_of_const_level res.2.2.2 entry.2 z
              (fun e he => (hE'prop e he).1) hex_e'
          rw [haux_append, haux_res]
          obtain ⟨x, hxX, y, hyY, hxyR, hxyind⟩ := hE'wit z hzZ hex_e'
          -- Show `entry` is the first rectangle in `L.entries` containing `(x, y)`.
          have hno_pref : ∀ d ∈ pref, ¬(x ∈ d.1.1 ∧ y ∈ d.1.2) :=
            hDisj x hxX y hyY (hxyind.symm ▸ hzZ)
          have hLval : L.eval x y = decide (Odd (entry.2 : ℕ)) := by
            simp only [AltRectDL.eval_eq_decide_odd]
            congr 2
            rw [hsplit']
            exact congrArg Fin.val (rect_evalLevelAux_append_cons pref suff entry x y hno_pref hxyR)
          have hfz_some : (f z).isSome = true := (Finset.mem_filter.mp hz0).2.1
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hfz_some
          have hcomp_xy := hLcomp x (Finset.mem_coe.mpr (hXsub hxX))
            y (Finset.mem_coe.mpr (hYsub hyY)) b (by simpa [liftPartial_eq_ind, hxyind] using hb)
          rw [hLval] at hcomp_xy
          simpa [hb] using hcomp_xy
        · -- `z` was already accepted by `E`.
          have hex_e : ∃ e ∈ E, e.1.eval z = true := by
            by_contra hall
            push Not at hall
            exact hzZ ((hZiff z hz0).mpr fun e he => Bool.eq_false_iff.mpr (hall e he))
          rw [conj_evalLevelAux_append_of_true E res.2.2.2 z hex_e]
          exact hEval z hz0 hzZ
      · intro x hx' y hy' hz' d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact hDisj x (hX'sub hx') y (hY'sub hy') (hZ'sub hz') d hd
        · simp only [List.mem_singleton] at hd
          subst hd
          exact hDisj' x hx' y hy' hz'
  -- Run the outer loop to completion (`pref = L.entries`, `suff = []`).
  obtain ⟨X_end, Y_end, Z_end, E_end, hXsub, hYsub, hZsub, hXdel, hYdel, hEprop, hEanti, _,
    hZiff, hEval, hDisj⟩ := houter L.entries [] (by simp)
  -- Construct the resulting `q`-alternating conjunction decision list `LC`.
  let LC : AltConjDL q (Fin n) :=
    ⟨E_end, fun e he => (hEprop e he).1, hEanti⟩
  -- Prove `|X_end| ≥ |X0| / 2` and `|Y_end| ≥ |Y0| / 2`.
  have hLentries_le : L.entries.length ≤ 2 ^ k := by
    have : L.entries.length + 1 = L.length := rfl
    omega
  have hXend_ge : (#X0 : ℝ) ≤ 2 * (#X_end : ℝ) := by
    have hsplit_X : #(X0 \ X_end) + #X_end = #X0 := Finset.card_sdiff_add_card_eq_card hXsub
    have hsplit_r : (#(X0 \ X_end) : ℝ) + (#X_end : ℝ) = (#X0 : ℝ) := by exact_mod_cast hsplit_X
    have hle : (#(X0 \ X_end) : ℝ) * (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ k * (#X0 : ℝ) := by
      have hlen_r : (L.entries.length : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hLentries_le
      calc (#(X0 \ X_end) : ℝ) * (2 : ℝ) ^ (k + 1)
          ≤ (L.entries.length : ℝ) * (#X0 : ℝ) := hXdel
        _ ≤ (2 : ℝ) ^ k * (#X0 : ℝ) := by gcongr
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    rw [hpow] at hle
    have hdel_half : 2 * (#(X0 \ X_end) : ℝ) ≤ (#X0 : ℝ) :=
      le_of_mul_le_mul_right (by linarith : 2 * (#(X0 \ X_end) : ℝ) * (2 : ℝ) ^ k ≤
        (#X0 : ℝ) * (2 : ℝ) ^ k) (by positivity)
    linarith
  have hYend_ge : (#Y0 : ℝ) ≤ 2 * (#Y_end : ℝ) := by
    have hsplit_Y : #(Y0 \ Y_end) + #Y_end = #Y0 := Finset.card_sdiff_add_card_eq_card hYsub
    have hsplit_r : (#(Y0 \ Y_end) : ℝ) + (#Y_end : ℝ) = (#Y0 : ℝ) := by exact_mod_cast hsplit_Y
    have hX0_le_pow : (#X0 : ℝ) ≤ ((n ^ 20 : ℕ) : ℝ) ^ #F := by
      have hfix' : ∀ x ∈ X0, ∀ x' ∈ X0, ∀ i ∈ Fᶜ, x i = x' i :=
        fun x hx x' hx' i hi => hX0fix x hx x' hx' i (Finset.mem_compl.mp hi)
      have hnat := card_le_pow_of_fixed hfix'
      simpa [compl_compl] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hbudget := col_deletion_budget hn hk F
    have hdel_le : (#(Y0 \ Y_end) : ℝ) * (2 : ℝ) ^ (n ^ 4) ≤
        ((2 : ℝ) ^ (n ^ 4) / 2) * (#Y0 : ℝ) := by
      have hlen_r : (L.entries.length : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hLentries_le
      have hpow_split : (2 : ℝ) ^ (n ^ 3 + k + 1) =
          (2 : ℝ) ^ (n ^ 3) * (2 : ℝ) ^ k * 2 := by
        rw [pow_add, pow_add, pow_one]
      have hmul2 : 2 * ((#(Y0 \ Y_end) : ℝ) * (2 : ℝ) ^ (n ^ 4)) ≤
          (2 : ℝ) ^ (n ^ 4) * (#Y0 : ℝ) := by
        calc 2 * ((#(Y0 \ Y_end) : ℝ) * (2 : ℝ) ^ (n ^ 4))
            ≤ 2 * ((L.entries.length : ℝ) * (#X0 : ℝ) * (2 : ℝ) ^ (#F * n ^ 20)) := by gcongr
          _ ≤ 2 * ((2 : ℝ) ^ k * ((n ^ 20 : ℕ) : ℝ) ^ #F * ((2 : ℝ) ^ (n ^ 3) * #Y0)) := by
              gcongr
          _ = (((n ^ 20 : ℕ) : ℝ) ^ #F * (2 : ℝ) ^ (n ^ 3 + k + 1)) * #Y0 := by
              rw [hpow_split]; ring
          _ ≤ (2 : ℝ) ^ (n ^ 4) * #Y0 := by gcongr
      linarith
    have hdel_half : 2 * (#(Y0 \ Y_end) : ℝ) ≤ (#Y0 : ℝ) :=
      le_of_mul_le_mul_right (by linarith :
        2 * (#(Y0 \ Y_end) : ℝ) * (2 : ℝ) ^ (n ^ 4) ≤ (#Y0 : ℝ) * (2 : ℝ) ^ (n ^ 4))
        (by positivity)
    linarith
  -- Show `(X_end, Y_end)` satisfies Lemma 20 (full-range on `F`).
  have hXend_ne : X_end.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have h0' : #X_end = 0 := by omega
    rw [h0', Nat.cast_zero, mul_zero] at hXend_ge
    have hpos : (0 : ℝ) < #X0 := by exact_mod_cast Finset.card_pos.mpr hX0ne
    linarith
  have hXend_dense : IsDense ((n ^ 16 : ℕ) : ℝ) F X_end := by
    have hd := hX0dense.of_subset (by positivity) (by norm_num : (1 : ℝ) ≤ 2) hXsub hXend_ge
    intro I hIF hIne α
    have h1 := hd I hIF hIne α
    have hge : ((n ^ 16 : ℕ) : ℝ) ≤ ((n ^ 17 : ℕ) : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have hnat : n ^ 16 * 2 ≤ n ^ 17 := by
        calc n ^ 16 * 2 ≤ n ^ 16 * n := Nat.mul_le_mul_left _ hn2
          _ = n ^ 17 := by ring
      exact_mod_cast hnat
    have hpow : ((n ^ 16 : ℕ) : ℝ) ^ #I ≤ (((n ^ 17 : ℕ) : ℝ) / 2) ^ #I :=
      pow_le_pow_left₀ (by positivity) hge _
    exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans h1
  have hYend_def : (2 : ℝ) ^ (#F * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 4) * #Y_end := by
    have h1 : (2 : ℝ) ^ (n ^ 3 + 1) ≤ (2 : ℝ) ^ (n ^ 4) := by
      have hexp : n ^ 3 + 1 ≤ n ^ 4 := by
        calc n ^ 3 + 1 ≤ n ^ 3 + n ^ 3 := Nat.add_le_add_left (Nat.one_le_pow 3 n (by omega)) _
          _ = 2 * n ^ 3 := by ring
          _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = n ^ 4 := by ring
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
    calc (2 : ℝ) ^ (#F * n ^ 20)
        ≤ (2 : ℝ) ^ (n ^ 3) * #Y0 := hY0def
      _ ≤ (2 : ℝ) ^ (n ^ 3) * (2 * #Y_end) := by gcongr
      _ = (2 : ℝ) ^ (n ^ 3 + 1) * #Y_end := by rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ (n ^ 4) * #Y_end := by gcongr
  refine ⟨LC, ?_, ?_⟩
  · -- Correctness of `LC` on every `z` with `z = ρ` outside `F`.
    intro z hzρ b hfz
    have hz0 : z ∈ Z0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfz], hzρ⟩
    by_cases hz_end : z ∈ Z_end
    · -- `z` was not accepted by `E_end`: `LC.eval z = false`, and Lemma 20 shows `b = false`.
      have hEfalse : ∀ e ∈ E_end, e.1.eval z = false := (hZiff z hz0).mp hz_end
      have hLCfalse : LC.eval z = false := by
        simp [AltConjDL.eval_eq_decide_odd, LC, conj_evalLevelAux_eq_zero E_end z hEfalse]
      obtain ⟨x, hxE, y, hyE, hxyF⟩ :=
        lemma20_fullRange_on hn2 F hXend_ne
          (fun x hx x' hx' i hi => hX0fix x (hXsub hx) x' (hXsub hx') i hi)
          hXend_dense
          (fun y hy y' hy' i hi => hY0fix y (hYsub hy) y' (hYsub hy') i hi)
          hYend_def z
      have hind : Lifting.ind x y = z := by
        funext i
        by_cases hiF : i ∈ F
        · exact hxyF i hiF
        · rw [Lifting.ind_apply, hind_fixed x (hXsub hxE) y (hYsub hyE) i hiF, hzρ i hiF]
      have hLfalse : L.eval x y = false := by
        have hnone := hDisj x hxE y hyE (hind.symm ▸ hz_end)
        simp [AltRectDL.eval_eq_decide_odd, rect_evalLevelAux_eq_zero L.entries x y hnone]
      have hcomp := hLcomp x (Finset.mem_coe.mpr (hXsub hxE))
        y (Finset.mem_coe.mpr (hYsub hyE)) b (by simpa [liftPartial_eq_ind, hind] using hfz)
      rw [hLCfalse, ← hLfalse, hcomp]
    · -- `z` was accepted by `E_end`: `hEval` gives correctness directly!
      have hev := hEval z hz0 hz_end
      simpa [AltConjDL.eval_eq_decide_odd, LC, hfz] using hev
  · -- Width bound: every entry of `LC` satisfies `e.1.length * Nat.log 2 n ≤ k + 1`.
    have hcost_le : LC.cost ≤ (k + 1) / Nat.log 2 n := by
      rw [AltConjDL.cost_le_iff]
      intro e he
      have hlog_pos : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) (by omega)
      exact (Nat.le_div_iff_mul_le hlog_pos).mpr (hEprop e he).2
    exact (Nat.mul_le_mul_right _ hcost_le).trans (Nat.div_mul_le_self (k + 1) (Nat.log 2 n))

/-- **Lemma 22 (full-domain form)**. -/
theorem lemma22_simulation {n q k : ℕ} (hn : 22 ≤ n) (hk : k ≤ n * Nat.log 2 n)
    (f : PartialQueryFun (Fin n))
    {X0 : Finset (Fin n → Fin (n ^ 20))} {Y0 : Finset (Fin n → Fin (n ^ 20) → Bool)}
    (hX0ne : X0.Nonempty)
    (hX0dense : IsDense ((n ^ 17 : ℕ) : ℝ) Finset.univ X0)
    (hY0def : (2 : ℝ) ^ (n * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 3) * #Y0)
    (L : AltRectDL q (Fin n → Fin (n ^ 20)) (Fin n → Fin (n ^ 20) → Bool))
    (hLcomp : L.ComputesOn (liftPartial f (n ^ 20)) (X0 : Set _) (Y0 : Set _))
    (hLlen : L.length ≤ 2 ^ k) :
    ∃ LC : AltConjDL q (Fin n),
      LC.Computes f ∧ LC.cost * Nat.log 2 n ≤ k + 1 := by
  have hY0' : (2 : ℝ) ^ (#(Finset.univ : Finset (Fin n)) * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 3) * #Y0 := by
    simpa using hY0def
  obtain ⟨LC, hcomp, hcost⟩ :=
    lemma22_simulation_on hn hk Finset.univ (fun _ => false) f hX0ne
      (fun _ _ _ _ _ hi => absurd (Finset.mem_univ _) hi) hX0dense
      (fun _ _ _ _ _ hi => absurd (Finset.mem_univ _) hi) hY0'
      (fun _ _ _ _ _ hi => absurd (Finset.mem_univ _) hi) L hLcomp hLlen
  exact ⟨LC, fun z b hfz => hcomp z (fun _ hi => absurd (Finset.mem_univ _) hi) b hfz, hcost⟩

/-! ### Trivial width-`n` `AltConjDL` fallback and `DL(q)` big-`Ω` lifting -/

/-- Any partial query function on `n` bits that is computable by some `AltConjDL q` (in particular,
for `q ≥ 1` any partial query function, and for `q = 0` any function never outputting `some true`)
has a `q`-alternating conjunction decision list of cost at most `n`. -/
theorem exists_altConjDL_cost_le_n {n q : ℕ} (f : PartialQueryFun (Fin n))
    (hfeas : q = 0 → ∀ z, f z ≠ some true) :
    ∃ LC : AltConjDL q (Fin n), LC.Computes f ∧ LC.cost ≤ n := by
  classical
  by_cases hq : q = 0
  · subst hq
    refine ⟨⟨[], (fun _ h => by cases h), List.Pairwise.nil⟩, ?_,
      by simp [AltConjDL.cost_eq_dnfWidth]⟩
    intro z b hfz
    cases b
    · rfl
    · exact absurd hfz (hfeas rfl z)
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
    let ones : Finset (Fin n → Bool) := Finset.univ.filter fun z => f z = some true
    let entries : List (Term (Fin n) × Fin (q + 1)) :=
      ones.toList.map fun z => (termOfAssign Finset.univ z, ⟨1, by omega⟩)
    let LC : AltConjDL q (Fin n) :=
      ⟨entries,
        by
          intro e he
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp he
          norm_num,
        by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj _
          obtain ⟨_, _, h1⟩ := List.mem_map.mp (List.getElem_mem hi)
          obtain ⟨_, _, h2⟩ := List.mem_map.mp (List.getElem_mem hj)
          rw [← h1, ← h2]⟩
    refine ⟨LC, ?_, ?_⟩
    · intro z b hfz
      have heval_iff : ∀ z₀, (termOfAssign Finset.univ z₀).eval z = true ↔ z = z₀ := fun z₀ => by
        rw [eval_termOfAssign_eq_true_iff]
        exact ⟨fun h => funext fun i => h i (Finset.mem_univ i), fun h i _ => congrFun h i⟩
      cases b
      · have hnone : ∀ e ∈ entries, e.1.eval z = false := by
          intro e he
          obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp he
          dsimp only
          rw [Bool.eq_false_iff, ne_eq, heval_iff]
          rintro rfl
          have h1 : f z = some true := (Finset.mem_filter.mp (Finset.mem_toList.mp hz₀)).2
          rw [hfz] at h1
          cases h1
        simp [AltConjDL.eval_eq_decide_odd, LC, conj_evalLevelAux_eq_zero entries z hnone]
      · have hz_in : (termOfAssign Finset.univ z, (⟨1, by omega⟩ : Fin (q + 1))) ∈ entries := by
          refine List.mem_map.mpr ⟨z, ?_, rfl⟩
          exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩)
        have hall : ∀ e ∈ entries, e.2 = ⟨1, by omega⟩ := fun e he => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl
        have haux : AltConjDL.evalLevelAux entries z = ⟨1, by omega⟩ :=
          conj_evalLevelAux_eq_of_const_level entries ⟨1, by omega⟩ z hall
            ⟨_, hz_in, (heval_iff z).mpr rfl⟩
        simp [AltConjDL.eval_eq_decide_odd, LC, haux]
    · rw [AltConjDL.cost_le_iff]
      intro e he
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp he
      simp [length_termOfAssign]

/-- The full universe `Fin n → Fin (n ^ 20)` is `n ^ e`-dense on `Finset.univ` for any `e ≤ 20`. -/
private theorem isDense_univ_pow {n e : ℕ} (hn : 2 ≤ n) (he : e ≤ 20) :
    IsDense ((n ^ e : ℕ) : ℝ) Finset.univ (Finset.univ : Finset (Fin n → Fin (n ^ 20))) := by
  intro I _ _ α
  have hcard1 : #(Finset.univ.filter fun x : Fin n → Fin (n ^ 20) => ∀ i ∈ I, x i = α i) ≤
      (n ^ 20) ^ #Iᶜ :=
    card_le_pow_of_fixed fun x hx x' hx' i hi => by
      rw [(Finset.mem_filter.mp hx).2 i hi, (Finset.mem_filter.mp hx').2 i hi]
  have hcardU : #(Finset.univ : Finset (Fin n → Fin (n ^ 20))) = (n ^ 20) ^ n := by
    simp [Fintype.card_pi]
  have hpow : #(Finset.univ.filter fun x : Fin n → Fin (n ^ 20) => ∀ i ∈ I, x i = α i) *
      (n ^ e) ^ #I ≤ (n ^ 20) ^ n := by
    calc _ ≤ (n ^ 20) ^ #Iᶜ * (n ^ 20) ^ #I :=
          Nat.mul_le_mul hcard1 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) he) _)
      _ = (n ^ 20) ^ (#Iᶜ + #I) := by rw [← pow_add]
      _ = (n ^ 20) ^ n := by rw [Finset.card_compl_add_card, Fintype.card_fin]
  rw [hcardU]
  exact_mod_cast hpow

/-- **Big-`Ω` lifting for `DL(q)`** (all `n ≥ 2`, zero additive error):
`DL(q)^dt(f) · log₂ n ≤ 84 · DL(q)^cc(f ∘ g^n)` for `m = n ^ 20`. -/
theorem dlqDtComplexity_mul_log_le_dlqCcComplexity {n q : ℕ} (hn : 2 ≤ n)
    (f : PartialQueryFun (Fin n)) :
    dlqDtComplexity q f * (Nat.log 2 n : ℕ∞) ≤
      (84 : ℕ) * dlqCcComplexity q (liftPartial f (n ^ 20)) := by
  refine le_natCast_mul_dlqCcComplexity (by norm_num) fun L hL => ?_
  set k := L.cost
  have hLlen : L.length ≤ 2 ^ k := L.length_le_two_pow_cost
  have hfeas : q = 0 → ∀ z, f z ≠ some true := by
    intro hq z hfz
    subst hq
    have : NeZero (n ^ 20) := ⟨by positivity⟩
    obtain ⟨x, _, y, _, hxy⟩ := lemma20_fullRange hn Finset.univ_nonempty
      (isDense_univ_pow hn (by norm_num))
      (by
        have hU : #(Finset.univ : Finset (Fin n → Fin (n ^ 20) → Bool)) = 2 ^ (n * n ^ 20) := by
          simp [Fintype.card_pi, ← pow_mul, mul_comm]
        rw [hU]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n ^ 4) := by exact_mod_cast Nat.one_le_two_pow
        calc (2 : ℝ) ^ (n * n ^ 20) = 1 * (2 : ℝ) ^ (n * n ^ 20) := (one_mul _).symm
          _ ≤ (2 : ℝ) ^ (n ^ 4) * ((2 ^ (n * n ^ 20) : ℕ) : ℝ) := by
              push_cast; exact mul_le_mul_of_nonneg_right h1 (by positivity)) z
    have hcomp := hL x trivial y trivial true (by simpa [liftPartial_eq_ind, hxy] using hfz)
    have hemp : L.entries = [] := by
      cases h : L.entries with
      | nil => rfl
      | cons e _ =>
        have hpos := L.pos_level e (h ▸ List.mem_cons_self)
        omega
    simp [AltRectDL.eval_eq_decide_odd, hemp] at hcomp
  by_cases hk0 : k = 0
  · -- `k = 0`: `L.entries = []`, so `L.eval = false` everywhere and `f ≠ some true`.
    have hemp : L.entries = [] := by
      have hlen1 : L.length ≤ 1 := by simpa [hk0] using hLlen
      have : L.entries.length + 1 = L.length := rfl
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hno_true : ∀ z, f z ≠ some true := by
      intro z hfz
      have : NeZero (n ^ 20) := ⟨by positivity⟩
      let x : Fin n → Fin (n ^ 20) := fun _ => ⟨0, by positivity⟩
      let y : Fin n → Fin (n ^ 20) → Bool := fun i _ => z i
      have hind : Lifting.ind x y = z := by funext i; rfl
      have hcomp := hL x trivial y trivial true (by simpa [liftPartial_eq_ind, hind] using hfz)
      simp [AltRectDL.eval_eq_decide_odd, hemp] at hcomp
    let LC : AltConjDL q (Fin n) := ⟨[], (fun _ h => by cases h), List.Pairwise.nil⟩
    have hLCcomp : LC.Computes f := fun z b hfz => by
      cases b
      · rfl
      · exact absurd hfz (hno_true z)
    have hle0 : dlqDtComplexity q f ≤ 0 :=
      (dlqDtComplexity_le_of_computes hLCcomp).trans (by simp [LC, AltConjDL.cost_eq_dnfWidth])
    calc dlqDtComplexity q f * (Nat.log 2 n : ℕ∞)
        ≤ 0 * (Nat.log 2 n : ℕ∞) := mul_le_mul_left hle0 _
      _ = 0 := zero_mul _
      _ ≤ _ := bot_le
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hn22 : 22 ≤ n
    · by_cases hkle : k ≤ n * Nat.log 2 n
      · -- Main regime (`n ≥ 22`, `1 ≤ k ≤ n * log₂ n`): apply Lemma 22!
        have : NeZero (n ^ 20) := ⟨by positivity⟩
        have hY0def : (2 : ℝ) ^ (n * n ^ 20) ≤
            (2 : ℝ) ^ (n ^ 3) * #(Finset.univ : Finset (Fin n → Fin (n ^ 20) → Bool)) := by
          have hU : #(Finset.univ : Finset (Fin n → Fin (n ^ 20) → Bool)) =
              2 ^ (n * n ^ 20) := by simp [Fintype.card_pi, ← pow_mul, mul_comm]
          rw [hU]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n ^ 3) := by exact_mod_cast Nat.one_le_two_pow
          calc (2 : ℝ) ^ (n * n ^ 20) = 1 * (2 : ℝ) ^ (n * n ^ 20) := (one_mul _).symm
            _ ≤ (2 : ℝ) ^ (n ^ 3) * ((2 ^ (n * n ^ 20) : ℕ) : ℝ) := by
                push_cast; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        obtain ⟨LC, hLCcomp, hLCcost⟩ :=
          lemma22_simulation hn22 hkle f Finset.univ_nonempty
            (isDense_univ_pow hn (by norm_num)) hY0def L
            (fun x _ y _ b hf => hL x trivial y trivial b hf) hLlen
        have hle : dlqDtComplexity q f ≤ (LC.cost : ℕ∞) := dlqDtComplexity_le_of_computes hLCcomp
        calc dlqDtComplexity q f * (Nat.log 2 n : ℕ∞)
            ≤ (LC.cost : ℕ∞) * (Nat.log 2 n : ℕ∞) := mul_le_mul_left hle _
          _ = ((LC.cost * Nat.log 2 n : ℕ) : ℕ∞) := by push_cast; rfl
          _ ≤ ((84 * k : ℕ) : ℕ∞) := by exact_mod_cast (by omega : LC.cost * Nat.log 2 n ≤ 84 * k)
          _ = (84 : ℕ) * (k : ℕ∞) := by push_cast; rfl
      · -- Large `k > n * log₂ n`: use trivial width-`n` `AltConjDL`!
        obtain ⟨LC, hLCcomp, hLCcost⟩ := exists_altConjDL_cost_le_n f hfeas
        have hle : dlqDtComplexity q f ≤ (LC.cost : ℕ∞) := dlqDtComplexity_le_of_computes hLCcomp
        have hmul : LC.cost * Nat.log 2 n ≤ 84 * k := by
          have := Nat.mul_le_mul_right (Nat.log 2 n) hLCcost
          omega
        calc dlqDtComplexity q f * (Nat.log 2 n : ℕ∞)
            ≤ (LC.cost : ℕ∞) * (Nat.log 2 n : ℕ∞) := mul_le_mul_left hle _
          _ = ((LC.cost * Nat.log 2 n : ℕ) : ℕ∞) := by push_cast; rfl
          _ ≤ ((84 * k : ℕ) : ℕ∞) := by exact_mod_cast hmul
          _ = (84 : ℕ) * (k : ℕ∞) := by push_cast; rfl
    · -- Small `2 ≤ n < 22` and `1 ≤ k`: `Nat.log 2 n ≤ 4`, so `n * Nat.log 2 n ≤ 84 ≤ 84 * k`!
      obtain ⟨LC, hLCcomp, hLCcost⟩ := exists_altConjDL_cost_le_n f hfeas
      have hle : dlqDtComplexity q f ≤ (LC.cost : ℕ∞) := dlqDtComplexity_le_of_computes hLCcomp
      have hlog4 : Nat.log 2 n ≤ 4 := by
        have : n < 2 ^ 5 := by omega
        exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) this)
      have hmul : LC.cost * Nat.log 2 n ≤ 84 * k := by
        have h1 : LC.cost * Nat.log 2 n ≤ 21 * 4 := Nat.mul_le_mul (by omega) hlog4
        omega
      calc dlqDtComplexity q f * (Nat.log 2 n : ℕ∞)
          ≤ (LC.cost : ℕ∞) * (Nat.log 2 n : ℕ∞) := mul_le_mul_left hle _
        _ = ((LC.cost * Nat.log 2 n : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ ((84 * k : ℕ) : ℕ∞) := by exact_mod_cast hmul
        _ = (84 : ℕ) * (k : ℕ∞) := by push_cast; rfl

/-! ### Big-`O` lifting for `NP` and `NP(q)` via deduplicated partial assignments -/

/-- Support of a partial Boolean assignment `σ : Fin n → Option Bool`. -/
private def assignSupport {n : ℕ} (σ : Fin n → Option Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => (σ i).isSome

/-- Canonical partial assignment of a term `t : Term (Fin n)` (exact when `t` is consistent). -/
private def termAssign {n : ℕ} (t : Term (Fin n)) : Fin n → Option Bool :=
  fun i => if (i, true) ∈ t then some true else if (i, false) ∈ t then some false else none

private theorem assignSupport_termAssign_le {n : ℕ} (t : Term (Fin n)) :
    #(assignSupport (termAssign t)) ≤ t.length := by
  have hsub : assignSupport (termAssign t) ⊆ (t.map Prod.fst).toFinset := by
    intro i hi
    have hsome : (termAssign t i).isSome = true := (Finset.mem_filter.mp hi).2
    rw [List.mem_toFinset, List.mem_map]
    simp only [termAssign] at hsome
    split_ifs at hsome with hp hn
    · exact ⟨(i, true), hp, rfl⟩
    · exact ⟨(i, false), hn, rfl⟩
    · simp at hsome
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))

/-- Number of partial assignments `σ : Fin n → Option Bool` of support at most `w` is at most
`(2 * n + 1) ^ w`. -/
private theorem card_bounded_assigns_le (n w : ℕ) :
    #(Finset.univ.filter fun σ : Fin n → Option Bool => #(assignSupport σ) ≤ w) ≤
      (2 * n + 1) ^ w := by
  classical
  set S := Finset.univ.filter fun σ : Fin n → Option Bool => #(assignSupport σ) ≤ w
  let encode (σ : Fin n → Option Bool) : Fin w → Option (Fin n × Bool) :=
    let L := (assignSupport σ).toList
    fun j =>
      if h : j.val < L.length then
        let i := L[j.val]
        some (i, (σ i).getD false)
      else none
  have hinj : Set.InjOn encode (S : Set (Fin n → Option Bool)) := by
    intro σ₁ hσ₁ σ₂ hσ₂ heq
    have hw₁ : #(assignSupport σ₁) ≤ w := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ₁)).2
    have hw₂ : #(assignSupport σ₂) ≤ w := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ₂)).2
    have hmem : ∀ i b, σ₁ i = some b ↔ σ₂ i = some b := by
      intro i b
      constructor
      · intro h1
        have hi : i ∈ (assignSupport σ₁).toList := by
          simp [assignSupport, h1]
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi
        have hkw : k < w := lt_of_lt_of_le hk (by simpa using hw₁)
        have hval := congrFun heq ⟨k, hkw⟩
        simp only [encode, hk, ↓reduceDIte, hget, h1, Option.getD_some] at hval
        split_ifs at hval with hk2
        have hpair := Option.some.inj hval
        have hi2 := (Prod.mk.inj hpair).1
        have hb2 := (Prod.mk.inj hpair).2
        have hi2_supp : (assignSupport σ₂).toList[k] ∈ assignSupport σ₂ :=
          Finset.mem_toList.mp (List.getElem_mem hk2)
        rw [← hi2] at hi2_supp hb2
        have hsome : (σ₂ i).isSome = true := (Finset.mem_filter.mp hi2_supp).2
        obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hsome
        rw [hb', Option.getD_some] at hb2
        rw [hb', hb2]
      · intro h2
        have hi : i ∈ (assignSupport σ₂).toList := by
          simp [assignSupport, h2]
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi
        have hkw : k < w := lt_of_lt_of_le hk (by simpa using hw₂)
        have hval := (congrFun heq ⟨k, hkw⟩).symm
        simp only [encode, hk, ↓reduceDIte, hget, h2, Option.getD_some] at hval
        split_ifs at hval with hk1
        have hpair := Option.some.inj hval
        have hi1 := (Prod.mk.inj hpair).1
        have hb1 := (Prod.mk.inj hpair).2
        have hi1_supp : (assignSupport σ₁).toList[k] ∈ assignSupport σ₁ :=
          Finset.mem_toList.mp (List.getElem_mem hk1)
        rw [← hi1] at hi1_supp hb1
        have hsome : (σ₁ i).isSome = true := (Finset.mem_filter.mp hi1_supp).2
        obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hsome
        rw [hb', Option.getD_some] at hb1
        rw [hb', hb1]
    funext i
    cases h1 : σ₁ i with
    | none =>
      cases h2 : σ₂ i with
      | none => rfl
      | some b =>
        have := (hmem i b).mpr h2
        rw [h1] at this; cases this
    | some b => exact ((hmem i b).mp h1).symm
  have hcard_le : #S ≤ Fintype.card (Fin w → Option (Fin n × Bool)) := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  have hcard_rhs : Fintype.card (Fin w → Option (Fin n × Bool)) = (2 * n + 1) ^ w := by
    simp [Fintype.card_pi, Fintype.card_option, Fintype.card_prod, mul_comm]
  exact hcard_le.trans_eq hcard_rhs

/-- Lift a single DNF `Φ` of width `w` to an `NP^cc` rectangle list on `(Fin n → Fin m) ×
(Fin n → Fin m → Bool)` computing `Φ ∘ g^n` with cost at most `47 * w * Nat.log 2 n + 1`
(for `m = n ^ 20`, `n ≥ 2`). -/
theorem exists_npCc_lift_dnf {n : ℕ} (hn : 2 ≤ n) (Φ : DNF (Fin n)) :
    ∃ R : NPcc (Fin n → Fin (n ^ 20)) (Fin n → Fin (n ^ 20) → Bool),
      (∀ x y, NPcc.eval R x y = Φ.eval (Lifting.ind x y)) ∧
      NPcc.cost R ≤ 46 * dnfWidth Φ * Nat.log 2 n + 1 := by
  classical
  set m := n ^ 20
  set w := dnfWidth Φ
  let goodAssigns : Finset (Fin n → Option Bool) :=
    (Finset.univ.filter fun σ : Fin n → Option Bool => #(assignSupport σ) ≤ w).filter
      fun σ => ∃ t ∈ Φ, ∀ z : Fin n → Bool, t.eval z = true ↔ ∀ i b, σ i = some b → z i = b
  let rectsOf (σ : Fin n → Option Bool) :
      NPcc (Fin n → Fin m) (Fin n → Fin m → Bool) :=
    (Finset.univ : Finset (assignSupport σ → Fin m)).toList.map fun α =>
      ({x | ∀ i : assignSupport σ, x i.1 = α i},
       {y | ∀ i : assignSupport σ, ∀ b, σ i.1 = some b → y i.1 (α i) = b})
  let R : NPcc (Fin n → Fin m) (Fin n → Fin m → Bool) :=
    goodAssigns.toList.flatMap rectsOf
  refine ⟨R, ?_, ?_⟩
  · intro x y
    rw [Bool.eq_iff_iff, NPcc.eval_eq_true_iff, DNF.eval_eq_true_iff]
    simp only [NPcc.accepts_iff, R, List.mem_flatMap, Finset.mem_toList, rectsOf, List.mem_map]
    constructor
    · rintro ⟨_, ⟨σ, hσ, α, _, rfl⟩, hxα, hyα⟩
      obtain ⟨_, t, htΦ, hteq⟩ := Finset.mem_filter.mp hσ
      refine ⟨t, htΦ, (hteq (Lifting.ind x y)).mpr fun i b hσi => ?_⟩
      have hi : i ∈ assignSupport σ := by simp [assignSupport, hσi]
      have hx_eq : x i = α ⟨i, hi⟩ := hxα ⟨i, hi⟩
      rw [Lifting.ind_apply, hx_eq]
      exact hyα ⟨i, hi⟩ b hσi
    · rintro ⟨t, htΦ, htval⟩
      set σ := termAssign t
      have hσ_eq : ∀ z : Fin n → Bool, t.eval z = true ↔ ∀ i b, σ i = some b → z i = b := by
        intro z
        rw [Term.eval_eq_true_iff]
        constructor
        · intro h i b hσi
          simp only [σ, termAssign] at hσi
          by_cases hp : (i, true) ∈ t
          · simp only [hp, ↓reduceIte, Option.some.injEq] at hσi
            subst hσi
            exact h (i, true) hp
          · simp only [hp, ↓reduceIte] at hσi
            by_cases hneg : (i, false) ∈ t
            · simp only [hneg, ↓reduceIte, Option.some.injEq] at hσi
              subst hσi
              exact h (i, false) hneg
            · simp only [hneg, ↓reduceIte, reduceCtorEq] at hσi
        · intro h l hl
          rcases l with ⟨i, b⟩
          cases b
          · have hnotp : (i, true) ∉ t := by
              intro hp
              have h1 := (Term.eval_eq_true_iff _ _).mp htval (i, true) hp
              have h2 := (Term.eval_eq_true_iff _ _).mp htval (i, false) hl
              dsimp only at h1 h2
              rw [h1] at h2; cases h2
            have hσi : σ i = some false := by simp [σ, termAssign, hnotp, hl]
            exact h i false hσi
          · have hσi : σ i = some true := by simp [σ, termAssign, hl]
            exact h i true hσi
      have hσ_supp : #(assignSupport σ) ≤ w :=
        (assignSupport_termAssign_le t).trans (dnfWidth_le_iff.mp le_rfl t htΦ)
      have hσ_mem : σ ∈ goodAssigns :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_supp⟩, t, htΦ, hσ_eq⟩
      let α : assignSupport σ → Fin m := fun i => x i.1
      refine ⟨({x' | ∀ i : assignSupport σ, x' i.1 = α i},
          {y' | ∀ i : assignSupport σ, ∀ b, σ i.1 = some b → y' i.1 (α i) = b}),
        ⟨σ, hσ_mem, α, Finset.mem_univ _, rfl⟩, fun _ => rfl, fun i b hσi => ?_⟩
      exact (hσ_eq (Lifting.ind x y)).mp htval i.1 b hσi
  · -- Bound `R.length` by `((2 * n + 1) * m) ^ w ≤ 2 ^ (46 * w * log₂ n)`.
    have hrect_len : ∀ σ ∈ goodAssigns, (rectsOf σ).length ≤ m ^ w := by
      intro σ hσ
      have hsupp : #(assignSupport σ) ≤ w :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      have hlen : (rectsOf σ).length = m ^ #(assignSupport σ) := by
        simp [rectsOf, Fintype.card_pi]
      rw [hlen]
      exact Nat.pow_le_pow_right (by positivity) hsupp
    have hRlen : R.length ≤ ((2 * n + 1) * m) ^ w := by
      have hcard_good : #goodAssigns ≤ (2 * n + 1) ^ w :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_bounded_assigns_le n w)
      simp only [R, List.length_flatMap]
      calc (goodAssigns.toList.map fun σ => (rectsOf σ).length).sum
          ≤ (goodAssigns.toList.map fun _ => m ^ w).sum :=
            List.sum_le_sum fun σ hσ => hrect_len σ (Finset.mem_toList.mp hσ)
        _ = #goodAssigns * m ^ w := by simp
        _ ≤ (2 * n + 1) ^ w * m ^ w := Nat.mul_le_mul_right _ hcard_good
        _ = ((2 * n + 1) * m) ^ w := by rw [mul_pow]
    have hbase : (2 * n + 1) * m ≤ 2 ^ (46 * Nat.log 2 n) := by
      have hlog1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) (by omega)
      have hn_lt : n ≤ 2 ^ (2 * Nat.log 2 n) := by
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
        exact hlt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2n1 : 2 * n + 1 ≤ n ^ 3 := by
        have : n ^ 2 ≥ 2 * n := by nlinarith
        nlinarith
      calc (2 * n + 1) * m ≤ n ^ 3 * n ^ 20 := Nat.mul_le_mul_right _ h2n1
        _ = n ^ 23 := by rw [← pow_add]
        _ ≤ (2 ^ (2 * Nat.log 2 n)) ^ 23 := Nat.pow_le_pow_left hn_lt 23
        _ = 2 ^ (46 * Nat.log 2 n) := by rw [← pow_mul]; congr 1; ring
    have hRlen2 : R.length + 1 ≤ 2 ^ (46 * w * Nat.log 2 n + 1) := by
      have hpow1 : R.length ≤ 2 ^ (46 * w * Nat.log 2 n) := by
        calc R.length ≤ ((2 * n + 1) * m) ^ w := hRlen
          _ ≤ (2 ^ (46 * Nat.log 2 n)) ^ w := Nat.pow_le_pow_left hbase w
          _ = 2 ^ (46 * w * Nat.log 2 n) := by rw [← pow_mul]; congr 1; ring
      have hge1 : 1 ≤ 2 ^ (46 * w * Nat.log 2 n) := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    exact NPcc.cost_le_iff.mpr hRlen2

/-- Big-`O` lifting for `NP(q)^cc` (`n ≥ 2`, all `q : ℕ`):
`NP(q)^cc(f ∘ g^n) ≤ 46 · NP(q)^dt(f) · log₂ n + q`. -/
theorem npqCcComplexity_lift_le {n q : ℕ} (hn : 2 ≤ n) (f : PartialQueryFun (Fin n)) :
    npqCcComplexity q (liftPartial f (n ^ 20)) ≤
      (46 : ℕ) * npqDtComplexity q f * (Nat.log 2 n : ℕ∞) + (q : ℕ) := by
  have hrhs : (46 : ℕ) * npqDtComplexity q f * (Nat.log 2 n : ℕ∞) + (q : ℕ) =
      ((46 * Nat.log 2 n : ℕ) : ℕ∞) * npqDtComplexity q f + (q : ℕ) := by
    push_cast; ring
  rw [hrhs]
  have hlog_pos : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) (by omega)
  refine le_natCast_mul_add_npqDtComplexity (by omega) fun T hT => ?_
  choose R hReval hRcost using fun i : Fin q => exists_npCc_lift_dnf hn (T i)
  have hcomp : NPqCc.Computes R (liftPartial f (n ^ 20)) := by
    intro x y b hf
    have hev : NPqCc.eval R x y = NPqDt.eval T (Lifting.ind x y) := by
      simp only [NPqCc.eval_eq_delta, NPqDt.eval_eq_delta]
      congr 1
      funext i
      exact hReval i x y
    rw [hev]
    exact hT (Lifting.ind x y) b hf
  refine (npqCcComplexity_le_of_computes hcomp).trans ?_
  have hcost : NPqCc.cost R ≤ 46 * Nat.log 2 n * NPqDt.cost T + q := by
    rw [NPqCc.cost_eq_sum, NPqDt.cost_eq_sum]
    calc ∑ i : Fin q, NPcc.cost (R i)
        ≤ ∑ i : Fin q, (46 * dnfWidth (T i) * Nat.log 2 n + 1) :=
          Finset.sum_le_sum fun i _ => hRcost i
      _ = (∑ i : Fin q, 46 * dnfWidth (T i) * Nat.log 2 n) + q := by
          simp [Finset.sum_add_distrib]
      _ = 46 * (∑ i : Fin q, dnfWidth (T i)) * Nat.log 2 n + q := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = 46 * Nat.log 2 n * (∑ i : Fin q, dnfWidth (T i)) + q := by ring
  exact_mod_cast hcost

/-! ### Theorem 4.(i): `NP(q)^cc(f ∘ g^n) = NP(q)^dt(f) · Θ(log n)` -/

/-- **Theorem 4.(i)**: For every partial query function `f : {0,1}^n → {0,1}` (`n ≥ 2`) and every
constant `q : ℕ`, with index gadget `m = n ^ 20`:
* **Lower bound (`Ω`)**: `NP(q)^dt(f) · log₂ n ≤ 84 · max 1 q · NP(q)^cc(f ∘ g^n)`.
* **Upper bound (`O`)**: `NP(q)^cc(f ∘ g^n) ≤ 46 · NP(q)^dt(f) · log₂ n + q`. -/
theorem theorem4_i {n : ℕ} (hn : 2 ≤ n) (q : ℕ) (f : PartialQueryFun (Fin n)) :
    npqDtComplexity q f * (Nat.log 2 n : ℕ∞) ≤
        (84 * max 1 q : ℕ) * npqCcComplexity q (liftPartial f (n ^ 20)) ∧
      npqCcComplexity q (liftPartial f (n ^ 20)) ≤
        (46 : ℕ) * npqDtComplexity q f * (Nat.log 2 n : ℕ∞) + (q : ℕ) := by
  refine ⟨?_, npqCcComplexity_lift_le hn f⟩
  have h19dt := (lemma19_dt q f).2
  have h19cc := (lemma19_cc q (liftPartial f (n ^ 20))).1
  have hdl := dlqDtComplexity_mul_log_le_dlqCcComplexity (q := q) hn f
  calc npqDtComplexity q f * (Nat.log 2 n : ℕ∞)
      ≤ ((max 1 q : ℕ) : ℕ∞) * dlqDtComplexity q f * (Nat.log 2 n : ℕ∞) :=
        mul_le_mul_left h19dt _
    _ = ((max 1 q : ℕ) : ℕ∞) * (dlqDtComplexity q f * (Nat.log 2 n : ℕ∞)) := by rw [mul_assoc]
    _ ≤ ((max 1 q : ℕ) : ℕ∞) * ((84 : ℕ) * dlqCcComplexity q (liftPartial f (n ^ 20))) :=
        mul_le_mul_right hdl _
    _ ≤ ((max 1 q : ℕ) : ℕ∞) * ((84 : ℕ) * npqCcComplexity q (liftPartial f (n ^ 20))) :=
        mul_le_mul_right (mul_le_mul_right h19cc _) _
    _ = ((84 * max 1 q : ℕ) : ℕ∞) * npqCcComplexity q (liftPartial f (n ^ 20)) := by
        push_cast; ring

end Papers.lipics_icalp_2020_92
