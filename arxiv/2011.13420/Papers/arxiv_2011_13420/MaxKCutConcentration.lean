module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Alexander Kliesch, Robert
   Koenig, Eugene Tang, "Hybrid quantum-classical algorithms for approximate graph coloring",
   arXiv:2011.13420, https://arxiv.org/abs/2011.13420, DOI:
   https://doi.org/10.22331/q-2022-03-30-678. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13420.SwitchingBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Random $d$-Regular MAX-$k$-CUT Concentration (Theorem 3.3 and Eq. (27))

Self-contained proofs of Theorem 3.3 (`thm:sdp`, Coja-Oghlan Theorem 19, `main.tex:605-611`) and
Eq. (27) (`eq:kcut_bound`, `main.tex:614`) under standard Lean axioms:

- Exact Doob-potential inductive exponential-moment lower-tail bound
  `expect_exp_neg_monoPairsR_le` on uniform pairings `Pairing H`.
- Exact cut/monochromatic decomposition `kCutCost_add_monoPairsR` and Cauchy–Schwarz potential
  bound `monoPotential_lift_ge`.
- **Theorem 3.3 (`thm_sdp_maxKCut`, `thm_sdp_asymptotic`)**: for universal constants
  `λ = 800, ζ = 3`, all `k ≥ 2`, `d ≥ 3`, `48 * d ≤ n`, `d + d^2 ≤ 7 * n`, `2 ∣ n * d`,
  `Pr_{G ∈ G_{n,d}}[MC_k(G) ≤ (1 - 1/k)(nd/2) + λ n √d] ≥ 1 - exp (-2 n)`.
- **Eq. (27) (`expect_maxKCut_le`)**:
  `𝔼_{G ∈ G_{n,d}}[MC_k(G)] ≤ (1 - 1/k)(nd/2) + 800 n √d + 1`.
-/

public section

namespace Papers.arxiv_2011_13420

open SimpleGraph Filter Topology
open scoped BigOperators

/-! ### Exponential Moment Lower-Tail Bound on Monochromatic Pairs -/

/-- Elementary quadratic exponential bound: `exp u ≤ 1 + u + u ^ 2` for all `u ≤ 1`. -/
private theorem exp_le_one_add_add_sq {u : ℝ} (hu : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  by_cases h0 : 0 ≤ u
  · have hb := Real.exp_bound' h0 hu (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hb
    nlinarith [sq_nonneg u]
  · have hneg : 0 ≤ -u := by linarith
    have hb := Real.exp_neg_le_one_sub_add_sq_div_two hneg
    rw [neg_neg] at hb
    nlinarith [sq_nonneg u]

/-- Real-valued count of monochromatic pairs of a pairing `P : Pairing H` under `col : H → ZMod k`.
Since every monochromatic pair `{h, P h}` is counted twice in the sum, we multiply by `1 / 2`. -/
noncomputable def monoPairsR {H : Type*} [Fintype H] {k : ℕ} (col : H → ZMod k)
    (P : Pairing H) : ℝ :=
  (1 / 2 : ℝ) * ∑ h : H, if col h = col (P.1 h) then (1 : ℝ) else 0

/-- Exact one-step recursion of `monoPairsR` under `extendPairing`. -/
private theorem monoPairsR_extendPairing {H : Type*} [Fintype H] [DecidableEq H] {k : ℕ}
    (col : H → ZMod k) (x₀ : H) (y : { y : H // y ≠ x₀ })
    (τ : Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 }) :
    monoPairsR col (extendPairing x₀ y τ) =
      (if col x₀ = col y.1 then (1 : ℝ) else 0) +
        monoPairsR (fun z : { z : H // z ≠ x₀ ∧ z ≠ y.1 } ↦ col z.1) τ := by
  unfold monoPairsR
  let H' := { z : H // z ≠ x₀ ∧ z ≠ y.1 }
  let S2 : Finset H := {x₀, y.1}
  have hpart :
      (∑ h : H, if col h = col ((extendPairing x₀ y τ).1 h) then (1 : ℝ) else 0) =
      (∑ h ∈ S2, if col h = col ((extendPairing x₀ y τ).1 h) then (1 : ℝ) else 0) +
      (∑ h ∈ Finset.univ \ S2,
        if col h = col ((extendPairing x₀ y τ).1 h) then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S2), add_comm]
  have hS2 :
      (∑ h ∈ S2, if col h = col ((extendPairing x₀ y τ).1 h) then (1 : ℝ) else 0) =
        2 * (if col x₀ = col y.1 then (1 : ℝ) else 0) := by
    rw [Finset.sum_pair y.2.symm, extendPairing_apply_left, extendPairing_apply_right]
    by_cases hc : col x₀ = col y.1
    · simp [hc]; ring
    · have hc' : col y.1 ≠ col x₀ := Ne.symm hc
      simp [hc, hc']
  have hrest :
      (∑ h ∈ Finset.univ \ S2,
        if col h = col ((extendPairing x₀ y τ).1 h) then (1 : ℝ) else 0) =
      ∑ z : H', if col z.1 = col (τ.1 z).1 then (1 : ℝ) else 0 := by
    refine Finset.sum_bij (fun h hh ↦ (⟨h, by
        have hnot := (Finset.mem_sdiff.mp hh).2
        simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hnot⟩ : H'))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun h₁ _ h₂ _ hEq ↦ congrArg Subtype.val hEq)
      (fun z _ ↦ ⟨z.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp [S2, z.2.1, z.2.2]⟩, Subtype.ext rfl⟩)
      (fun h hh ↦ ?_)
    have hnot := (Finset.mem_sdiff.mp hh).2
    simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [extendPairing_apply_other x₀ y τ hnot]
  rw [hpart, hS2, hrest]
  ring

/-- Exact Doob potential `Φ(H, col) = (∑_a c_a^2 - |H|) / (2 (|H| - 1))` (zero if `|H| ≤ 1`),
which equals `𝔼_{P ∈ Pairing H}[monoPairsR col P]`. -/
noncomputable def monoPotential {H : Type*} [Fintype H] {k : ℕ} [NeZero k]
    (col : H → ZMod k) : ℝ :=
  if Fintype.card H ≤ 1 then 0
  else
    ((∑ a : ZMod k, ((Finset.univ.filter fun h : H ↦ col h = a).card : ℝ) ^ 2) -
      (Fintype.card H : ℝ)) / (2 * ((Fintype.card H : ℝ) - 1))

/-- Exact sum of color class sizes equals `Fintype.card H`. -/
private theorem sum_color_card {H : Type*} [Fintype H] {k : ℕ} [NeZero k] (col : H → ZMod k) :
    (∑ a : ZMod k, ((Finset.univ.filter fun h : H ↦ col h = a).card : ℝ)) =
      (Fintype.card H : ℝ) := by
  classical
  have hnat : (∑ a : ZMod k, (Finset.univ.filter fun h : H ↦ col h = a).card) =
      Fintype.card H := by
    rw [← Finset.card_biUnion]
    · have hun : (Finset.univ.biUnion fun a : ZMod k ↦
          Finset.univ.filter fun h : H ↦ col h = a) = Finset.univ := by
        ext h; simp
      rw [hun, Finset.card_univ]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro h ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  exact_mod_cast hnat

/-- Core inductive exponential-moment lower-tail bound: for any finite set `H` of size `2 * M`,
any `col : H → ZMod k`, and any `θ ∈ [0, 1 / 160]`,
`𝔼_{P ∈ Pairing H}[exp (-θ * monoPairsR col P)] ≤ exp (-(θ - 40 θ^2) * monoPotential col)`. -/
theorem expect_exp_neg_monoPairsR_le {k : ℕ} [NeZero k] {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 160) :
    ∀ (M : ℕ) {H : Type*} [Fintype H] [DecidableEq H]
      (_hcard : Fintype.card H = 2 * M) (col : H → ZMod k),
      uniformExpect (fun P : Pairing H ↦ Real.exp (-θ * monoPairsR col P)) ≤
        Real.exp (-(θ - 40 * θ ^ 2) * monoPotential col)
  | 0, H, _, _, hcard, col => by
    have hEmp : IsEmpty H := Fintype.card_eq_zero_iff.mp (by omega)
    have hzero : ∀ P : Pairing H, monoPairsR col P = 0 := fun P ↦ by
      unfold monoPairsR; simp [Finset.univ_eq_empty]
    have hpot : monoPotential col = 0 := by
      unfold monoPotential; rw [hcard]; simp
    have hPcard : Fintype.card (Pairing H) = 1 := by
      rw [card_pairing hcard, oddDoubleFact_zero]
    simp only [hzero, mul_zero, Real.exp_zero, hpot, uniformExpect_eq, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, hPcard, Nat.cast_one, div_one, le_rfl]
  | 1, H, _, _, hcard, col => by
    have hPcard : Fintype.card (Pairing H) = 1 := by
      rw [card_pairing hcard, oddDoubleFact_succ, oddDoubleFact_zero]
    have hne : Nonempty H := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x₀⟩ := hne
    have hcard_ne : Fintype.card { y : H // y ≠ x₀ } = 1 := by
      rw [card_subtype_ne, hcard]
    obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card { y : H // y ≠ x₀ } by omega)
    have hall_H : ∀ h : H, h = x₀ ∨ h = y₀.1 := by
      intro h
      by_cases hx : h = x₀
      · exact Or.inl hx
      · right
        have hsub : Subsingleton { y : H // y ≠ x₀ } := Fintype.card_le_one_iff_subsingleton.mp
          (by omega)
        exact congrArg Subtype.val (Subsingleton.elim ⟨h, hx⟩ y₀)
    have hpair_val : ∀ P : Pairing H, P.1 x₀ = y₀.1 ∧ P.1 y₀.1 = x₀ := by
      intro P
      have h1 : P.1 x₀ = y₀.1 := (hall_H (P.1 x₀)).resolve_left (P.2.2 x₀)
      have h2 : P.1 y₀.1 = x₀ := by rw [← h1, P.2.1]
      exact ⟨h1, h2⟩
    have hmono : ∀ P : Pairing H, monoPairsR col P = if col x₀ = col y₀.1 then 1 else 0 := by
      intro P
      unfold monoPairsR
      have hun : (Finset.univ : Finset H) = {x₀, y₀.1} := by
        ext h; simp [hall_H h]
      rw [hun, Finset.sum_pair y₀.2.symm, (hpair_val P).1, (hpair_val P).2]
      by_cases hc : col x₀ = col y₀.1
      · simp [hc]; ring
      · have hc' : col y₀.1 ≠ col x₀ := Ne.symm hc
        simp [hc, hc']
    have hpot : monoPotential col = if col x₀ = col y₀.1 then 1 else 0 := by
      unfold monoPotential
      rw [hcard]
      have hnot : ¬ 2 * 1 ≤ 1 := by omega
      simp only [hnot, ↓reduceIte, mul_one, Nat.cast_ofNat]
      have hun : (Finset.univ : Finset H) = {x₀, y₀.1} := by ext h; simp [hall_H h]
      by_cases hc : col x₀ = col y₀.1
      · simp only [hc, ↓reduceIte]
        have hsum : (∑ a : ZMod k, ((Finset.univ.filter fun h : H ↦ col h = a).card : ℝ) ^ 2) =
            4 := by
          rw [Finset.sum_eq_single (col y₀.1)]
          · have hf : (Finset.univ.filter fun h : H ↦ col h = col y₀.1) = {x₀, y₀.1} := by
              rw [hun]; ext h; simp only [Finset.mem_filter, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · exact fun h1 ↦ h1.1
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hc⟩
                · exact ⟨Or.inr rfl, rfl⟩
            rw [hf, Finset.card_pair y₀.2.symm]; norm_num
          · intro a _ ha
            have hf : (Finset.univ.filter fun h : H ↦ col h = a) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro h _
              rcases hall_H h with rfl | rfl
              · rw [hc]; exact ha.symm
              · exact ha.symm
            simp [hf]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]; norm_num
      · simp only [hc, ↓reduceIte]
        have hsum : (∑ a : ZMod k, ((Finset.univ.filter fun h : H ↦ col h = a).card : ℝ) ^ 2) =
            2 := by
          have hpair_sum :
              (∑ a : ZMod k, ((Finset.univ.filter fun h : H ↦ col h = a).card : ℝ) ^ 2) =
              ∑ a ∈ ({col x₀, col y₀.1} : Finset (ZMod k)),
                ((Finset.univ.filter fun h : H ↦ col h = a).card : ℝ) ^ 2 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
            have hf : (Finset.univ.filter fun h : H ↦ col h = a) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro h _
              rcases hall_H h with rfl | rfl
              · exact Ne.symm ha.1
              · exact Ne.symm ha.2
            simp [hf]
          rw [hpair_sum, Finset.sum_pair hc]
          have hf1 : (Finset.univ.filter fun h : H ↦ col h = col x₀) = {x₀} := by
            rw [hun]; ext h; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, he⟩
              · rfl
              · exact absurd he.symm hc
            · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
          have hf2 : (Finset.univ.filter fun h : H ↦ col h = col y₀.1) = {y₀.1} := by
            rw [hun]; ext h; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, he⟩
              · exact absurd he hc
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
          rw [hf1, hf2, Finset.card_singleton, Finset.card_singleton]; norm_num
        rw [hsum]; norm_num
    simp only [uniformExpect_eq, hmono, hpot, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hPcard, Nat.cast_one, one_mul, div_one]
    by_cases hc : col x₀ = col y₀.1
    · simp only [hc, ↓reduceIte, mul_one]
      exact Real.exp_le_exp.mpr (by nlinarith)
    · simp only [hc, ↓reduceIte, mul_zero, Real.exp_zero, le_rfl]
  | M + 2, H, _, _, hcard, col => by
    set α : ℝ := θ - 40 * θ ^ 2
    have hα0 : 0 ≤ α := by dsimp [α]; nlinarith
    have hα_le : α ≤ θ := by dsimp [α]; nlinarith
    set N : ℕ := 2 * (M + 2)
    have hN4 : 4 ≤ N := by omega
    have hN_eq : Fintype.card H = N := hcard
    let cnt (a : ZMod k) : ℕ := (Finset.univ.filter fun h : H ↦ col h = a).card
    have hsum_cnt : (∑ a : ZMod k, (cnt a : ℝ)) = (N : ℝ) := by
      rw [← hN_eq]; exact sum_color_card col
    set S : ℝ := ∑ a : ZMod k, (cnt a : ℝ) ^ 2
    -- Pick a color `a₀` maximizing `cnt a` and a vertex `x₀` of color `a₀`.
    obtain ⟨a₀, _, ha₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod k)) cnt
      Finset.univ_nonempty
    have ha₀_pos : 0 < cnt a₀ := by
      by_contra h0
      have hall0 : ∀ a : ZMod k, cnt a = 0 := fun a ↦ by
        have := ha₀_max a (Finset.mem_univ a); omega
      have h0sum : (∑ a : ZMod k, (cnt a : ℝ)) = 0 := by simp [hall0]
      rw [hsum_cnt] at h0sum
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    obtain ⟨x₀, hx₀_mem⟩ := Finset.card_pos.mp ha₀_pos
    have hx₀ : col x₀ = a₀ := (Finset.mem_filter.mp hx₀_mem).2
    -- Case 1: `cnt a₀ = 1` (all colors distinct: `monoPairsR = 0` and `monoPotential = 0`).
    by_cases hc1 : cnt a₀ = 1
    · have hcol_inj : Function.Injective col := by
        intro u v huv
        have hle1 : (Finset.univ.filter fun h : H ↦ col h = col u).card ≤ 1 := by
          have := ha₀_max (col u) (Finset.mem_univ _); dsimp [cnt] at this hc1; omega
        exact Finset.card_le_one.mp hle1
          u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)
          v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.symm⟩)
      have hmono0 : ∀ P : Pairing H, monoPairsR col P = 0 := fun P ↦ by
        unfold monoPairsR
        have h0 : ∀ h : H, (if col h = col (P.1 h) then (1 : ℝ) else 0) = 0 := fun h ↦ by
          have hne : col h ≠ col (P.1 h) := fun heq ↦ P.2.2 h (hcol_inj heq).symm
          simp [hne]
        simp [h0]
      have hS_eq : S = (N : ℝ) := by
        have hsq : ∀ a : ZMod k, (cnt a : ℝ) ^ 2 = (cnt a : ℝ) := fun a ↦ by
          have hle1 : cnt a ≤ 1 := by have := ha₀_max a (Finset.mem_univ a); omega
          rcases (show cnt a = 0 ∨ cnt a = 1 by omega) with h | h <;> simp [h]
        calc S = ∑ a : ZMod k, (cnt a : ℝ) ^ 2 := rfl
          _ = ∑ a : ZMod k, (cnt a : ℝ) := Finset.sum_congr rfl fun a _ ↦ hsq a
          _ = (N : ℝ) := hsum_cnt
      have hpot0 : monoPotential col = 0 := by
        unfold monoPotential; rw [hN_eq]
        have hnot : ¬ N ≤ 1 := by omega
        simp only [hnot, ↓reduceIte]
        change (S - (N : ℝ)) / (2 * ((N : ℝ) - 1)) = 0
        rw [hS_eq, sub_self, zero_div]
      have hPpos : (Fintype.card (Pairing H) : ℝ) ≠ 0 := by
        rw [card_pairing hcard]; exact Nat.cast_ne_zero.mpr (oddDoubleFact_pos _).ne'
      simp only [hmono0, mul_zero, Real.exp_zero, hpot0, uniformExpect_eq, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, div_self hPpos, le_rfl]
    have hc_ge2 : 2 ≤ cnt a₀ := by omega
    -- Apply `uniformExpect_pairing_step` at `x₀` and IH on `H \ {x₀, y}`.
    have hcard_ne : Fintype.card { y : H // y ≠ x₀ } = N - 1 := by
      rw [card_subtype_ne, hN_eq]
    have hstep := uniformExpect_pairing_step hcard x₀
      (fun P : Pairing H ↦ Real.exp (-θ * monoPairsR col P))
    have hcard_eq_step : (Fintype.card { y : H // y ≠ x₀ } : ℝ) = ((2 * (M + 1) + 1 : ℕ) : ℝ) := by
      rw [hcard_ne]; exact_mod_cast (show N - 1 = 2 * (M + 1) + 1 by omega)
    rw [hstep, ← hcard_eq_step, ← uniformExpect_eq]
    have hih_y : ∀ y : { y : H // y ≠ x₀ },
        uniformExpect (fun τ : Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 } ↦
            Real.exp (-θ * monoPairsR col (extendPairing x₀ y τ))) ≤
          Real.exp (-θ * (if col x₀ = col y.1 then (1 : ℝ) else 0) -
            α * monoPotential (fun z : { z : H // z ≠ x₀ ∧ z ≠ y.1 } ↦ col z.1)) := by
      intro y
      have hcard' : Fintype.card { z : H // z ≠ x₀ ∧ z ≠ y.1 } = 2 * (M + 1) := by
        rw [card_subtype_ne_two y.2, hcard]; omega
      have hfactor :
          (fun τ : Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 } ↦
            Real.exp (-θ * monoPairsR col (extendPairing x₀ y τ))) =
          (fun τ ↦ Real.exp (-θ * (if col x₀ = col y.1 then (1 : ℝ) else 0)) *
            Real.exp (-θ * monoPairsR (fun z : { z : H // z ≠ x₀ ∧ z ≠ y.1 } ↦ col z.1) τ)) := by
        funext τ
        rw [monoPairsR_extendPairing, mul_add, Real.exp_add]
      rw [hfactor, uniformExpect_eq, ← Finset.mul_sum, mul_div_assoc, ← uniformExpect_eq,
        sub_eq_add_neg, Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← neg_mul]
      exact expect_exp_neg_monoPairsR_le hθ0 hθ1 (M + 1) hcard' (fun z ↦ col z.1)
    -- Compute `monoPotential` on `H' = {z // z ≠ x₀ ∧ z ≠ y}` explicitly in terms of `S, N, cnt`.
    have hpot_H : monoPotential col = (S - (N : ℝ)) / (2 * ((N : ℝ) - 1)) := by
      unfold monoPotential; rw [hN_eq]
      have hnot : ¬ N ≤ 1 := by omega
      simp only [hnot, ↓reduceIte]; rfl
    have hpot_H' : ∀ y : { y : H // y ≠ x₀ },
        monoPotential (fun z : { z : H // z ≠ x₀ ∧ z ≠ y.1 } ↦ col z.1) =
          if col y.1 = a₀ then
            (S - (N : ℝ) - 4 * (cnt a₀ : ℝ) + 6) / (2 * ((N : ℝ) - 3))
          else
            (S - (N : ℝ) - 2 * (cnt a₀ : ℝ) - 2 * (cnt (col y.1) : ℝ) + 4) /
              (2 * ((N : ℝ) - 3)) := by
      intro y
      let H' := { z : H // z ≠ x₀ ∧ z ≠ y.1 }
      have hcard' : Fintype.card H' = N - 2 := by
        rw [card_subtype_ne_two y.2, hN_eq]
      have hnot' : ¬ N - 2 ≤ 1 := by omega
      unfold monoPotential
      change (if Fintype.card H' ≤ 1 then 0
        else ((∑ a : ZMod k, ((Finset.univ.filter fun z : H' ↦ col z.1 = a).card : ℝ) ^ 2) -
          (Fintype.card H' : ℝ)) / (2 * ((Fintype.card H' : ℝ) - 1))) = _
      rw [hcard']
      simp only [hnot', ↓reduceIte]
      have hNcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have hcnt' : ∀ a : ZMod k,
          ((Finset.univ.filter fun z : H' ↦ col z.1 = a).card : ℝ) =
            (cnt a : ℝ) - (if a₀ = a then 1 else 0) - (if col y.1 = a then 1 else 0) := by
        intro a
        have hsub : ((Finset.univ.filter fun z : H' ↦ col z.1 = a).card) =
            ((Finset.univ.filter fun h : H ↦ col h = a) \ ({x₀, y.1} : Finset H)).card := by
          refine Finset.card_bij (fun z _ ↦ z.1) ?_ ?_ ?_
          · intro z hz
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, by simp [z.2.1, z.2.2]⟩
          · intro z₁ _ z₂ _ hEq; exact Subtype.ext hEq
          · intro h hh
            rcases Finset.mem_sdiff.mp hh with ⟨hf, hns⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hns
            exact ⟨⟨h, hns⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hf).2⟩, rfl⟩
        rw [hsub]
        let Fa := Finset.univ.filter fun h : H ↦ col h = a
        have h1 : (Fa \ ({x₀, y.1} : Finset H)) = (Fa.erase x₀).erase y.1 := by
          ext h; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm, and_left_comm, and_assoc]
        rw [h1]
        have hx_mem : x₀ ∈ Fa ↔ a₀ = a := by simp [Fa, hx₀]
        have hy_mem : y.1 ∈ Fa.erase x₀ ↔ col y.1 = a := by simp [Fa, y.2]
        by_cases hxa : a₀ = a <;> by_cases hya : col y.1 = a
        · have hx1 : x₀ ∈ Fa := hx_mem.mpr hxa
          have hy1 : y.1 ∈ Fa.erase x₀ := hy_mem.mpr hya
          have h2 : 2 ≤ Fa.card := by
            have hsub2 : ({x₀, y.1} : Finset H) ⊆ Fa := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hx1
              · rw [Finset.mem_singleton.mp hz']; exact (Finset.mem_erase.mp hy1).2
            calc 2 = ({x₀, y.1} : Finset H).card := (Finset.card_pair y.2.symm).symm
              _ ≤ Fa.card := Finset.card_le_card hsub2
          rw [Finset.card_erase_of_mem hy1, Finset.card_erase_of_mem hx1]
          simp only [hxa, hya, ↓reduceIte]
          have : (cnt a : ℕ) = Fa.card := rfl
          rw [this]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
        · have hx1 : x₀ ∈ Fa := hx_mem.mpr hxa
          have hy1 : y.1 ∉ Fa.erase x₀ := mt hy_mem.mp hya
          have h1c : 1 ≤ Fa.card := Finset.card_pos.mpr ⟨x₀, hx1⟩
          rw [Finset.erase_eq_of_notMem hy1, Finset.card_erase_of_mem hx1]
          simp only [hxa, hya, ↓reduceIte, sub_zero]
          have : (cnt a : ℕ) = Fa.card := rfl
          rw [this, Nat.cast_sub h1c]; norm_num
        · have hx1 : x₀ ∉ Fa := mt hx_mem.mp hxa
          have hy1 : y.1 ∈ Fa.erase x₀ := hy_mem.mpr hya
          have h1c : 1 ≤ (Fa.erase x₀).card := Finset.card_pos.mpr ⟨y.1, hy1⟩
          rw [Finset.card_erase_of_mem hy1, Finset.erase_eq_of_notMem hx1]
          simp only [hxa, hya, ↓reduceIte, sub_zero]
          have : (cnt a : ℕ) = Fa.card := rfl
          rw [this, Nat.cast_sub (by rwa [Finset.erase_eq_of_notMem hx1] at h1c)]; norm_num
        · have hx1 : x₀ ∉ Fa := mt hx_mem.mp hxa
          have hy1 : y.1 ∉ Fa.erase x₀ := mt hy_mem.mp hya
          rw [Finset.erase_eq_of_notMem hy1, Finset.erase_eq_of_notMem hx1]
          simp only [hxa, hya, ↓reduceIte, sub_zero]; rfl
      simp_rw [hcnt']
      by_cases hy0 : col y.1 = a₀
      · simp only [hy0, ↓reduceIte]
        have hS' : (∑ a : ZMod k,
            ((cnt a : ℝ) - (if a₀ = a then 1 else 0) - (if a₀ = a then 1 else 0)) ^ 2) =
            S - 4 * (cnt a₀ : ℝ) + 4 := by
          have hterm : ∀ a : ZMod k,
              ((cnt a : ℝ) - (if a₀ = a then 1 else 0) - (if a₀ = a then 1 else 0)) ^ 2 =
                (cnt a : ℝ) ^ 2 + (if a₀ = a then -4 * (cnt a₀ : ℝ) + 4 else 0) := by
            intro a; by_cases ha : a₀ = a
            · subst ha; simp; ring
            · simp [ha]
          simp_rw [hterm, Finset.sum_add_distrib]
          rw [Finset.sum_ite_eq Finset.univ a₀]
          simp only [Finset.mem_univ, ↓reduceIte]
          change S + (-4 * (cnt a₀ : ℝ) + 4) = S - 4 * (cnt a₀ : ℝ) + 4; ring
        rw [hS', hNcast]; ring
      · simp only [hy0, ↓reduceIte]
        have hS' : (∑ a : ZMod k,
            ((cnt a : ℝ) - (if a₀ = a then 1 else 0) - (if col y.1 = a then 1 else 0)) ^ 2) =
            S - 2 * (cnt a₀ : ℝ) - 2 * (cnt (col y.1) : ℝ) + 2 := by
          have hterm : ∀ a : ZMod k,
              ((cnt a : ℝ) - (if a₀ = a then 1 else 0) - (if col y.1 = a then 1 else 0)) ^ 2 =
                (cnt a : ℝ) ^ 2 +
                (if a₀ = a then -2 * (cnt a₀ : ℝ) + 1 else 0) +
                (if col y.1 = a then -2 * (cnt (col y.1) : ℝ) + 1 else 0) := by
            intro a
            by_cases ha : a₀ = a
            · subst ha
              have hne : col y.1 ≠ a₀ := hy0
              simp [hne]; ring
            · by_cases hb : col y.1 = a
              · subst hb; simp [ha]; ring
              · simp [ha, hb]
          simp_rw [hterm, Finset.sum_add_distrib]
          rw [Finset.sum_ite_eq Finset.univ a₀, Finset.sum_ite_eq Finset.univ (col y.1)]
          simp only [Finset.mem_univ, ↓reduceIte]
          change S + (-2 * (cnt a₀ : ℝ) + 1) + (-2 * (cnt (col y.1) : ℝ) + 1) = _; ring
        rw [hS', hNcast]; ring
    -- Reduce the inductive goal to `𝔼_y[exp (-θ * 1_{y=a₀} - α * (Φ' - Φ))] ≤ 1`.
    let X : { y : H // y ≠ x₀ } → ℝ := fun y ↦
      (if col y.1 = a₀ then (1 : ℝ) else 0) +
        monoPotential (fun z : { z : H // z ≠ x₀ ∧ z ≠ y.1 } ↦ col z.1) - monoPotential col
    have hstep_le :
        uniformExpect (fun y : { y : H // y ≠ x₀ } ↦
            uniformExpect (fun τ : Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 } ↦
              Real.exp (-θ * monoPairsR col (extendPairing x₀ y τ)))) ≤
        Real.exp (-α * monoPotential col) *
          uniformExpect (fun y : { y : H // y ≠ x₀ } ↦
            Real.exp (-α * X y - 40 * θ ^ 2 * (if col y.1 = a₀ then (1 : ℝ) else 0))) := by
      rw [uniformExpect_eq, uniformExpect_eq, ← mul_div_assoc, Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
      refine (hih_y y).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have heq_cond : (if col x₀ = col y.1 then (1 : ℝ) else 0) =
          (if col y.1 = a₀ then (1 : ℝ) else 0) := by
        rw [hx₀]
        by_cases h : col y.1 = a₀
        · simp [h]
        · have h' : a₀ ≠ col y.1 := Ne.symm h
          simp [h, h']
      rw [heq_cond]
      dsimp only [X, α]
      ring_nf; rfl
    refine hstep_le.trans ?_
    suffices havg_le1 :
        uniformExpect (fun y : { y : H // y ≠ x₀ } ↦
          Real.exp (-α * X y - 40 * θ ^ 2 * (if col y.1 = a₀ then (1 : ℝ) else 0))) ≤ 1 by
      calc Real.exp (-α * monoPotential col) * _
          ≤ Real.exp (-α * monoPotential col) * 1 :=
            mul_le_mul_of_nonneg_left havg_le1 (Real.exp_pos _).le
        _ = Real.exp (-α * monoPotential col) := mul_one _
    -- Case 2: `cnt a₀ = N` (all half-edges have the same color `a₀`, so `X y = 0` for all `y`).
    by_cases hcN : cnt a₀ = N
    · have hall_a0 : ∀ h : H, col h = a₀ := by
        have hsub : Finset.univ.filter (fun h : H ↦ col h = a₀) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hN_eq]; exact hcN)
        intro h
        have hmem : h ∈ Finset.univ.filter (fun h : H ↦ col h = a₀) := by
          rw [hsub]; exact Finset.mem_univ h
        exact (Finset.mem_filter.mp hmem).2
      have hS_N2 : S = (N : ℝ) ^ 2 := by
        have h0 : ∀ a : ZMod k, a ≠ a₀ → cnt a = 0 := fun a ha ↦ by
          dsimp [cnt]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro h _; rw [hall_a0 h]; exact ha.symm
        calc S = ∑ a : ZMod k, (cnt a : ℝ) ^ 2 := rfl
          _ = (cnt a₀ : ℝ) ^ 2 := Finset.sum_eq_single a₀
              (fun a _ ha ↦ by simp [h0 a ha]) (fun h ↦ absurd (Finset.mem_univ _) h)
          _ = (N : ℝ) ^ 2 := by rw [hcN]
      have hN1 : (N : ℝ) - 1 ≠ 0 := by
        have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
        linarith
      have hN3 : (N : ℝ) - 3 ≠ 0 := by
        have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
        linarith
      have hterm1 : ∀ y : { y : H // y ≠ x₀ },
          Real.exp (-α * X y - 40 * θ ^ 2 * (if col y.1 = a₀ then (1 : ℝ) else 0)) ≤ 1 := by
        intro y
        have hXy0 : X y = 0 := by
          dsimp only [X]
          rw [hpot_H' y, hpot_H, hall_a0 y.1]
          simp only [↓reduceIte, hS_N2, hcN]
          field_simp [hN1, hN3]; ring
        rw [hXy0, hall_a0 y.1]
        simp only [↓reduceIte, mul_zero, zero_sub, mul_one]
        have h40 : 0 ≤ 40 * θ ^ 2 := by positivity
        exact Real.exp_le_one_iff.mpr (by linarith)
      rw [uniformExpect_eq]
      have hpos : (0 : ℝ) < (Fintype.card { y : H // y ≠ x₀ } : ℝ) := by
        rw [hcard_ne]; exact Nat.cast_pos.mpr (by omega)
      rw [div_le_one hpos]
      calc ∑ y : { y : H // y ≠ x₀ },
              Real.exp (-α * X y - 40 * θ ^ 2 * (if col y.1 = a₀ then (1 : ℝ) else 0))
          ≤ ∑ _y : { y : H // y ≠ x₀ }, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦ hterm1 y
        _ = (Fintype.card { y : H // y ≠ x₀ } : ℝ) := by simp
    -- Case 3: `2 ≤ cnt a₀ ≤ N - 1`, `N ≥ 4`.
    have hc_le_N1 : cnt a₀ ≤ N - 1 := by
      have hle : cnt a₀ ≤ N := by
        rw [← hN_eq]; exact Finset.card_filter_le _ _
      omega
    have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hN3_pos : (0 : ℝ) < (N : ℝ) - 3 := by linarith
    have hc_ge2R : (2 : ℝ) ≤ (cnt a₀ : ℝ) := by exact_mod_cast hc_ge2
    have hc_le_N1R : (cnt a₀ : ℝ) ≤ (N : ℝ) - 1 := by
      have h : (cnt a₀ : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le_N1
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
    -- Bounds on `S`: `N ≤ S`, `cnt a₀ ^ 2 + (N - cnt a₀) ≤ S`,
    -- `S ≤ cnt a₀ ^ 2 + (N - cnt a₀) ^ 2`, and `S - N ≤ (cnt a₀ - 1) * N`.
    have hS_ge_N : (N : ℝ) ≤ S := by
      rw [← hsum_cnt]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hnat : cnt a ≤ cnt a * cnt a := Nat.le_mul_self (cnt a)
      have hR : (cnt a : ℝ) ≤ (cnt a : ℝ) * (cnt a : ℝ) := by exact_mod_cast hnat
      linarith [sq (cnt a : ℝ)]
    have hS_ge_lin : (cnt a₀ : ℝ) ^ 2 + ((N : ℝ) - (cnt a₀ : ℝ)) ≤ S := by
      have hsplit_S : S = (cnt a₀ : ℝ) ^ 2 +
          ∑ a ∈ Finset.univ.erase a₀, (cnt a : ℝ) ^ 2 := by
        dsimp [S]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      have hsplit_N : (N : ℝ) = (cnt a₀ : ℝ) +
          ∑ a ∈ Finset.univ.erase a₀, (cnt a : ℝ) := by
        rw [← hsum_cnt, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      rw [hsplit_S]
      have hrest_ge : ∑ a ∈ Finset.univ.erase a₀, (cnt a : ℝ) ≤
          ∑ a ∈ Finset.univ.erase a₀, (cnt a : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hnat : cnt a ≤ cnt a * cnt a := Nat.le_mul_self (cnt a)
        have hR : (cnt a : ℝ) ≤ (cnt a : ℝ) * (cnt a : ℝ) := by exact_mod_cast hnat
        linarith [sq (cnt a : ℝ)]
      linarith
    have hS_le_quad : S ≤ (cnt a₀ : ℝ) ^ 2 + ((N : ℝ) - (cnt a₀ : ℝ)) ^ 2 := by
      have hsplit_S : S = (cnt a₀ : ℝ) ^ 2 +
          ∑ a ∈ Finset.univ.erase a₀, (cnt a : ℝ) ^ 2 := by
        dsimp [S]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      have hsplit_N : (N : ℝ) = (cnt a₀ : ℝ) +
          ∑ a ∈ Finset.univ.erase a₀, (cnt a : ℝ) := by
        rw [← hsum_cnt, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      rw [hsplit_S]
      have hrest_le : (∑ a ∈ Finset.univ.erase a₀, (cnt a : ℝ) ^ 2) ≤
          (∑ a ∈ Finset.univ.erase a₀, (cnt a : ℝ)) ^ 2 := by
        have hnonneg : ∀ a ∈ Finset.univ.erase a₀, (0 : ℝ) ≤ (cnt a : ℝ) :=
          fun _ _ ↦ Nat.cast_nonneg _
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum hnonneg ha) (Nat.cast_nonneg _)
      have hsub_N :
          ∑ a ∈ Finset.univ.erase a₀, (cnt a : ℝ) = (N : ℝ) - (cnt a₀ : ℝ) := by linarith
      rw [hsub_N] at hrest_le
      linarith
    have hSN_le : S - (N : ℝ) ≤ ((cnt a₀ : ℝ) - 1) * (N : ℝ) := by
      have h1 : S - (N : ℝ) = ∑ a : ZMod k, (cnt a : ℝ) * ((cnt a : ℝ) - 1) := by
        calc S - (N : ℝ)
            = (∑ a : ZMod k, (cnt a : ℝ) ^ 2) - ∑ a : ZMod k, (cnt a : ℝ) := by rw [hsum_cnt]
          _ = ∑ a : ZMod k, ((cnt a : ℝ) ^ 2 - (cnt a : ℝ)) := (Finset.sum_sub_distrib _ _).symm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, ← hsum_cnt, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hle : (cnt a : ℝ) ≤ (cnt a₀ : ℝ) := by exact_mod_cast ha₀_max a (Finset.mem_univ a)
      nlinarith [Nat.cast_nonneg (α := ℝ) (cnt a)]
    -- Exact martingale identity: `∑_{y ≠ x₀} X y = 0`.
    have hsum_X : (∑ y : { y : H // y ≠ x₀ }, X y) = 0 := by
      have hcnt_sub : ∀ b : ZMod k,
          ((Finset.univ.filter fun y : { y : H // y ≠ x₀ } ↦ col y.1 = b).card : ℝ) =
            (cnt b : ℝ) - (if b = a₀ then 1 else 0) := by
        intro b
        have hnat : (Finset.univ.filter fun y : { y : H // y ≠ x₀ } ↦ col y.1 = b).card =
            ((Finset.univ.filter fun h : H ↦ col h = b).erase x₀).card := by
          refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
          · intro y hy
            exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩⟩
          · intro y₁ _ y₂ _ hEq; exact Subtype.ext hEq
          · intro h hh
            rcases Finset.mem_erase.mp hh with ⟨hne, hf⟩
            exact ⟨⟨h, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hf).2⟩, rfl⟩
        rw [hnat]
        by_cases hba : b = a₀
        · rw [hba]
          have hmem : x₀ ∈ Finset.univ.filter fun h : H ↦ col h = a₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩
          rw [Finset.card_erase_of_mem hmem]
          simp only [↓reduceIte]
          change ((cnt a₀ - 1 : ℕ) : ℝ) = (cnt a₀ : ℝ) - 1
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        · have hnot : x₀ ∉ Finset.univ.filter fun h : H ↦ col h = b := by
            simp [hx₀, Ne.symm hba]
          rw [Finset.erase_eq_of_notMem hnot]
          simp [hba, cnt]
      -- Group `∑ y, X y` by `b = col y.1`.
      let f_col (b : ZMod k) : ℝ :=
        if b = a₀ then
          1 + (S - (N : ℝ) - 4 * (cnt a₀ : ℝ) + 6) / (2 * ((N : ℝ) - 3)) -
            (S - (N : ℝ)) / (2 * ((N : ℝ) - 1))
        else
          (S - (N : ℝ) - 2 * (cnt a₀ : ℝ) - 2 * (cnt b : ℝ) + 4) / (2 * ((N : ℝ) - 3)) -
            (S - (N : ℝ)) / (2 * ((N : ℝ) - 1))
      have hX_eq : ∀ y : { y : H // y ≠ x₀ }, X y = f_col (col y.1) := by
        intro y
        dsimp only [X, f_col]
        rw [hpot_H' y, hpot_H]
        by_cases hy : col y.1 = a₀ <;> simp [hy]
      simp_rw [hX_eq]
      have hgroup : (∑ y : { y : H // y ≠ x₀ }, f_col (col y.1)) =
          ∑ b : ZMod k, ((cnt b : ℝ) - (if b = a₀ then 1 else 0)) * f_col b := by
        have hfib : (∑ y : { y : H // y ≠ x₀ }, f_col (col y.1)) =
            ∑ b : ZMod k, ∑ y ∈ Finset.univ.filter (fun y : { y : H // y ≠ x₀ } ↦ col y.1 = b),
              f_col b := by
          calc (∑ y : { y : H // y ≠ x₀ }, f_col (col y.1))
              = ∑ b : ZMod k,
                  ∑ y ∈ Finset.univ.filter (fun y : { y : H // y ≠ x₀ } ↦ col y.1 = b),
                    f_col (col y.1) :=
                (Finset.sum_fiberwise_of_maps_to (g := fun y : { y : H // y ≠ x₀ } ↦ col y.1)
                  (fun _ _ ↦ Finset.mem_univ _) (fun y ↦ f_col (col y.1))).symm
            _ = ∑ b : ZMod k,
                  ∑ y ∈ Finset.univ.filter (fun y : { y : H // y ≠ x₀ } ↦ col y.1 = b),
                    f_col b :=
                Finset.sum_congr rfl fun b _ ↦
                  Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
        rw [hfib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, hcnt_sub b]
      rw [hgroup, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      have hsum_er_1 : ∑ b ∈ Finset.univ.erase a₀, (cnt b : ℝ) = (N : ℝ) - (cnt a₀ : ℝ) := by
        have := (Finset.add_sum_erase Finset.univ (fun b ↦ (cnt b : ℝ))
          (Finset.mem_univ a₀)).trans hsum_cnt
        linarith
      have hsum_er_2 : ∑ b ∈ Finset.univ.erase a₀, (cnt b : ℝ) ^ 2 = S - (cnt a₀ : ℝ) ^ 2 := by
        have := Finset.add_sum_erase Finset.univ (fun b ↦ (cnt b : ℝ) ^ 2) (Finset.mem_univ a₀)
        change (cnt a₀ : ℝ) ^ 2 + ∑ b ∈ Finset.univ.erase a₀, (cnt b : ℝ) ^ 2 = S at this
        linarith
      have her :
          ∑ b ∈ Finset.univ.erase a₀, ((cnt b : ℝ) - (if b = a₀ then 1 else 0)) * f_col b =
            (((N : ℝ) - (cnt a₀ : ℝ)) * (S - (N : ℝ) - 2 * (cnt a₀ : ℝ) + 4) -
              2 * (S - (cnt a₀ : ℝ) ^ 2)) / (2 * ((N : ℝ) - 3)) -
            ((N : ℝ) - (cnt a₀ : ℝ)) * ((S - (N : ℝ)) / (2 * ((N : ℝ) - 1))) := by
        have hstep1 : ∀ b ∈ Finset.univ.erase a₀,
            ((cnt b : ℝ) - (if b = a₀ then 1 else 0)) * f_col b =
              ((cnt b : ℝ) * (S - (N : ℝ) - 2 * (cnt a₀ : ℝ) + 4) - 2 * (cnt b : ℝ) ^ 2) /
                (2 * ((N : ℝ) - 3)) -
              (cnt b : ℝ) * ((S - (N : ℝ)) / (2 * ((N : ℝ) - 1))) := by
          intro b hb
          have hne : b ≠ a₀ := Finset.ne_of_mem_erase hb
          simp only [hne, ↓reduceIte, sub_zero, f_col]
          ring
        rw [Finset.sum_congr rfl hstep1, Finset.sum_sub_distrib, ← Finset.sum_div,
          Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
          hsum_er_1, hsum_er_2]
      rw [her]
      simp only [↓reduceIte, f_col]
      field_simp [hN1_pos.ne', hN3_pos.ne']
      ring
    -- Pointwise quadratic exponential bound for every `y ≠ x₀`.
    have hpt : ∀ y : { y : H // y ≠ x₀ },
        Real.exp (-α * X y - 40 * θ ^ 2 * (if col y.1 = a₀ then (1 : ℝ) else 0)) ≤
          1 - α * X y +
            (if col y.1 = a₀ then -(31 * θ ^ 2)
             else 24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1))) := by
      intro y
      by_cases hy0 : col y.1 = a₀
      · simp only [hy0, ↓reduceIte, mul_one]
        -- Show `0 ≤ X y ≤ 2`.
        have hX_eq : X y =
            ((N : ℝ) * ((N : ℝ) - 1) - 2 * (cnt a₀ : ℝ) * ((N : ℝ) - 1) + S - (N : ℝ)) /
              (((N : ℝ) - 3) * ((N : ℝ) - 1)) := by
          dsimp only [X]; rw [hpot_H' y, hpot_H]
          simp only [hy0, ↓reduceIte]
          field_simp [hN1_pos.ne', hN3_pos.ne']; ring
        have hX_nn : 0 ≤ X y := by
          rw [hX_eq]
          refine div_nonneg ?_ (mul_pos hN3_pos hN1_pos).le
          have hsq : 0 ≤ ((N : ℝ) - 1 - (cnt a₀ : ℝ)) ^ 2 := sq_nonneg _
          linarith [hS_ge_lin, hsq]
        have hX_le2 : X y ≤ 2 := by
          rw [hX_eq, div_le_iff₀ (mul_pos hN3_pos hN1_pos)]
          have h1 : 0 ≤ ((cnt a₀ : ℝ) - 2) * ((N : ℝ) - (cnt a₀ : ℝ)) :=
            mul_nonneg (by linarith) (by linarith)
          have h2 : 0 ≤ ((cnt a₀ : ℝ) - 1) * ((N : ℝ) - 3) :=
            mul_nonneg (by linarith) (by linarith)
          linarith [hS_le_quad, h1, h2]
        have hu_le1 : -α * X y - 40 * θ ^ 2 ≤ 1 := by
          have h1 : 0 ≤ α * X y := mul_nonneg hα0 hX_nn
          have h2 : 0 ≤ 40 * θ ^ 2 := by positivity
          linarith
        have hq := exp_le_one_add_add_sq hu_le1
        have hsq_le : (-α * X y - 40 * θ ^ 2) ^ 2 ≤ 9 * θ ^ 2 := by
          have habs : 0 ≤ α * X y + 40 * θ ^ 2 :=
            add_nonneg (mul_nonneg hα0 hX_nn) (by positivity)
          have hup : α * X y + 40 * θ ^ 2 ≤ 3 * θ := by
            have h1 : α * X y ≤ θ * 2 := mul_le_mul hα_le hX_le2 hX_nn hθ0
            have h2 : 40 * θ ^ 2 ≤ θ := by
              calc 40 * θ ^ 2 = (40 * θ) * θ := by ring
                _ ≤ 1 * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0
                _ = θ := one_mul θ
            linarith
          calc (-α * X y - 40 * θ ^ 2) ^ 2 = (α * X y + 40 * θ ^ 2) ^ 2 := by ring
            _ ≤ (3 * θ) ^ 2 := pow_le_pow_left₀ habs hup 2
            _ = 9 * θ ^ 2 := by ring
        linarith
      · simp only [hy0, ↓reduceIte, mul_zero, sub_zero]
        have hcb_le : (cnt (col y.1) : ℝ) ≤ (cnt a₀ : ℝ) := by
          exact_mod_cast ha₀_max (col y.1) (Finset.mem_univ _)
        have hcb_ge1 : (1 : ℝ) ≤ (cnt (col y.1) : ℝ) := by
          have hpos : 1 ≤ cnt (col y.1) :=
            Finset.card_pos.mpr ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          exact_mod_cast hpos
        have hX_eq : X y =
            (S - (N : ℝ) - ((cnt a₀ : ℝ) + (cnt (col y.1) : ℝ) - 2) * ((N : ℝ) - 1)) /
              (((N : ℝ) - 3) * ((N : ℝ) - 1)) := by
          dsimp only [X]; rw [hpot_H' y, hpot_H]
          simp only [hy0, ↓reduceIte]
          field_simp [hN1_pos.ne', hN3_pos.ne']; ring
        have hX_abs : |X y| ≤ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 3)) := by
          rw [abs_le, hX_eq]
          constructor
          · rw [le_div_iff₀ (mul_pos hN3_pos hN1_pos)]
            have h1 :
                -(2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 3))) * (((N : ℝ) - 3) * ((N : ℝ) - 1)) =
                -2 * ((cnt a₀ : ℝ) - 1) * ((N : ℝ) - 1) := by
              field_simp [hN3_pos.ne']
            rw [h1]
            have hd : 0 ≤ ((cnt a₀ : ℝ) - (cnt (col y.1) : ℝ)) * ((N : ℝ) - 1) :=
              mul_nonneg (by linarith) hN1_pos.le
            linarith [hS_ge_N, hd]
          · rw [div_le_iff₀ (mul_pos hN3_pos hN1_pos)]
            have h1 :
                2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 3)) * (((N : ℝ) - 3) * ((N : ℝ) - 1)) =
                2 * ((cnt a₀ : ℝ) - 1) * ((N : ℝ) - 1) := by
              field_simp [hN3_pos.ne']
            rw [h1]
            have h1' : 0 ≤ ((cnt (col y.1) : ℝ) - 1) * ((N : ℝ) - 1) :=
              mul_nonneg (by linarith) hN1_pos.le
            have h2' : 0 ≤ ((cnt a₀ : ℝ) - 1) * (2 * (N : ℝ) - 3) :=
              mul_nonneg (by linarith) (by linarith)
            linarith [hSN_le, h1', h2']
        have hX_le4 : |X y| ≤ 4 := by
          have hfrac : ((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 3) ≤ 2 := by
            rw [div_le_iff₀ hN3_pos]; linarith
          linarith
        have hu_le1 : -α * X y ≤ 1 := by
          have h1 := (abs_le.mp hX_le4).1
          have h2 : 0 ≤ α * (4 + X y) := mul_nonneg hα0 (by linarith)
          linarith
        have hq := exp_le_one_add_add_sq hu_le1
        have hX2_le : (X y) ^ 2 ≤ 24 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)) := by
          have hsq1 : (X y) ^ 2 ≤ (2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 3))) ^ 2 := by
            rw [← sq_abs (X y)]
            exact pow_le_pow_left₀ (abs_nonneg _) hX_abs 2
          have hratio : 4 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 3)) ^ 2 ≤
              24 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)) := by
            have hmul : (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 3)) * (((N : ℝ) - 1) / ((N : ℝ) - 3)) ≤
                6 := by
              have h1 : ((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 3) ≤ 2 := by
                rw [div_le_iff₀ hN3_pos]; linarith
              have h2 : ((N : ℝ) - 1) / ((N : ℝ) - 3) ≤ 3 := by
                rw [div_le_iff₀ hN3_pos]; linarith
              calc _ ≤ 2 * 3 := mul_le_mul h1 h2 (by positivity) (by norm_num)
                _ = 6 := by norm_num
            have hident : 4 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 3)) ^ 2 =
                4 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)) *
                  ((((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 3)) * (((N : ℝ) - 1) / ((N : ℝ) - 3))) := by
              field_simp [hN1_pos.ne', hN3_pos.ne']
            rw [hident]
            have hnn : 0 ≤ 4 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)) :=
              mul_nonneg (by norm_num) (div_nonneg (by linarith) hN1_pos.le)
            calc 4 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)) * _
                ≤ 4 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)) * 6 :=
                  mul_le_mul_of_nonneg_left hmul hnn
              _ = 24 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)) := by ring
          linarith
        have hα2 : (-α * X y) ^ 2 ≤ θ ^ 2 * (X y) ^ 2 := by
          have : (-α * X y) ^ 2 = α ^ 2 * (X y) ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα0 hα_le 2) (sq_nonneg _)
        have hθX : θ ^ 2 * (X y) ^ 2 ≤
            θ ^ 2 * (24 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left hX2_le (sq_nonneg θ)
        linarith
    -- Sum `hpt` over all `y ≠ x₀` and divide by `N - 1`.
    rw [uniformExpect_eq, hcard_ne]
    have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hN1_cast, div_le_one hN1_pos]
    have hcnt_eq : (Finset.univ.filter fun y : { y : H // y ≠ x₀ } ↦ col y.1 = a₀).card =
        cnt a₀ - 1 := by
      have hnat : (Finset.univ.filter fun y : { y : H // y ≠ x₀ } ↦ col y.1 = a₀).card =
          ((Finset.univ.filter fun h : H ↦ col h = a₀).erase x₀).card := by
        refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
        · intro y hy
          exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩⟩
        · intro y₁ _ y₂ _ hEq; exact Subtype.ext hEq
        · intro h hh
          rcases Finset.mem_erase.mp hh with ⟨hne, hf⟩
          exact ⟨⟨h, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hf).2⟩, rfl⟩
      rw [hnat, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩)]
    have hsum_ind :
        (∑ y : { y : H // y ≠ x₀ },
          (if col y.1 = a₀ then -(31 * θ ^ 2)
           else 24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)))) ≤ 0 := by
      have hsplit :
          (∑ y : { y : H // y ≠ x₀ },
            (if col y.1 = a₀ then -(31 * θ ^ 2)
             else 24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)))) =
          ((cnt a₀ : ℝ) - 1) * (-(31 * θ ^ 2)) +
            (((N : ℝ) - 1) - ((cnt a₀ : ℝ) - 1)) *
              (24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1))) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun y : { y : H // y ≠ x₀ } ↦ col y.1 = a₀)]
        have h1 : (∑ y ∈ Finset.univ.filter (fun y : { y : H // y ≠ x₀ } ↦ col y.1 = a₀),
            (if col y.1 = a₀ then -(31 * θ ^ 2)
             else 24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)))) =
            ((cnt a₀ : ℝ) - 1) * (-(31 * θ ^ 2)) := by
          calc ∑ y ∈ Finset.univ.filter (fun y : { y : H // y ≠ x₀ } ↦ col y.1 = a₀),
                (if col y.1 = a₀ then -(31 * θ ^ 2)
                 else 24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)))
              = ∑ _y ∈ Finset.univ.filter (fun y : { y : H // y ≠ x₀ } ↦ col y.1 = a₀),
                  -(31 * θ ^ 2) :=
                Finset.sum_congr rfl fun y hy ↦ by
                  simp only [(Finset.mem_filter.mp hy).2, ↓reduceIte]
            _ = ((cnt a₀ : ℝ) - 1) * (-(31 * θ ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcnt_eq, Nat.cast_sub (by omega), Nat.cast_one]
        have h2 : (∑ y ∈ Finset.univ.filter (fun y : { y : H // y ≠ x₀ } ↦ ¬ col y.1 = a₀),
            (if col y.1 = a₀ then -(31 * θ ^ 2)
             else 24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)))) =
            (((N : ℝ) - 1) - ((cnt a₀ : ℝ) - 1)) *
              (24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1))) := by
          have hcard_not :
              (Finset.univ.filter fun y : { y : H // y ≠ x₀ } ↦ ¬ col y.1 = a₀).card =
                (N - 1) - (cnt a₀ - 1) := by
            have hadd : (Finset.univ.filter fun y : { y : H // y ≠ x₀ } ↦ col y.1 = a₀).card +
                (Finset.univ.filter fun y : { y : H // y ≠ x₀ } ↦ ¬ col y.1 = a₀).card =
                (Finset.univ : Finset { y : H // y ≠ x₀ }).card := by
              simpa [Finset.sum_const, smul_eq_mul, mul_one] using
                Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset { y : H // y ≠ x₀ })
                  (fun y ↦ col y.1 = a₀) (fun _ ↦ (1 : ℕ))
            rw [Finset.card_univ, hcard_ne, hcnt_eq] at hadd; omega
          calc ∑ y ∈ Finset.univ.filter (fun y : { y : H // y ≠ x₀ } ↦ ¬ col y.1 = a₀),
                (if col y.1 = a₀ then -(31 * θ ^ 2)
                 else 24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)))
              = ∑ _y ∈ Finset.univ.filter (fun y : { y : H // y ≠ x₀ } ↦ ¬ col y.1 = a₀),
                  24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)) :=
                Finset.sum_congr rfl fun y hy ↦ by
                  simp only [(Finset.mem_filter.mp hy).2, ↓reduceIte]
            _ = (((N : ℝ) - 1) - ((cnt a₀ : ℝ) - 1)) *
                  (24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1))) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard_not, Nat.cast_sub (by omega),
                  Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        rw [h1, h2]
      rw [hsplit]
      have hle_N : ((N : ℝ) - 1) - ((cnt a₀ : ℝ) - 1) ≤ (N : ℝ) - 1 := by linarith
      have hterm_nn : 0 ≤ 24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)) := by
        have : 0 ≤ (cnt a₀ : ℝ) - 1 := by linarith
        positivity
      have h2_le : (((N : ℝ) - 1) - ((cnt a₀ : ℝ) - 1)) *
          (24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1))) ≤
          24 * θ ^ 2 * ((cnt a₀ : ℝ) - 1) := by
        calc _ ≤ ((N : ℝ) - 1) * (24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_right hle_N hterm_nn
          _ = 24 * θ ^ 2 * ((cnt a₀ : ℝ) - 1) := by field_simp [hN1_pos.ne']
      have h7 : 0 ≤ 7 * θ ^ 2 * ((cnt a₀ : ℝ) - 1) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    calc ∑ y : { y : H // y ≠ x₀ },
            Real.exp (-α * X y - 40 * θ ^ 2 * (if col y.1 = a₀ then (1 : ℝ) else 0))
        ≤ ∑ y : { y : H // y ≠ x₀ },
            (1 - α * X y +
              (if col y.1 = a₀ then -(31 * θ ^ 2)
               else 24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1)))) :=
          Finset.sum_le_sum fun y _ ↦ hpt y
      _ = (∑ _y : { y : H // y ≠ x₀ }, (1 : ℝ)) - α * (∑ y : { y : H // y ≠ x₀ }, X y) +
            ∑ y : { y : H // y ≠ x₀ },
              (if col y.1 = a₀ then -(31 * θ ^ 2)
               else 24 * θ ^ 2 * (((cnt a₀ : ℝ) - 1) / ((N : ℝ) - 1))) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ (N : ℝ) - 1 := by
          rw [hsum_X, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one, hcard_ne, hN1_cast]
          linarith

/-! ### Theorem 3.3 (`thm:sdp`) and Eq. (27) (`eq:kcut_bound`) -/

/-- Exact edge decomposition on a simple pairing:
`kCutCost (pairingGraph P hP) k x + monoPairsR (fun p ↦ x p.1) P = (n * d) / 2`. -/
theorem kCutCost_add_monoPairsR {n d k : ℕ} (P : RegularPairing n d) (hP : IsSimplePairing P)
    (x : Fin n → ZMod k) :
    (kCutCost (pairingGraph P hP) k x : ℝ) + monoPairsR (fun p ↦ x p.1) P =
      ((n * d : ℕ) : ℝ) / 2 := by
  classical
  have h2cut : (2 : ℝ) * (kCutCost (pairingGraph P hP) k x : ℝ) =
      ∑ u : Fin n, ∑ v : Fin n,
        if (pairingGraph P hP).Adj u v ∧ x u ≠ x v then (1 : ℝ) else 0 := by
    have hnat := two_mul_kCutCost (pairingGraph P hP) k x
    have hR : (2 : ℝ) * (kCutCost (pairingGraph P hP) k x : ℝ) =
        ∑ u : Fin n, ∑ v : Fin n,
          ((if (pairingGraph P hP).Adj u v ∧ x u ≠ x v then 1 else 0 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hR]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      split_ifs <;> simp
  have hrow : ∀ u : Fin n,
      (∑ v : Fin n, if (pairingGraph P hP).Adj u v ∧ x u ≠ x v then (1 : ℝ) else 0) =
      ∑ a : Fin d, if x u ≠ x (P.1 (u, a)).1 then (1 : ℝ) else 0 := by
    intro u
    let Nu := (pairingGraph P hP).neighborFinset u
    have h1 : (∑ v : Fin n, if (pairingGraph P hP).Adj u v ∧ x u ≠ x v then (1 : ℝ) else 0) =
        ∑ v ∈ Nu, if x u ≠ x v then (1 : ℝ) else 0 := by
      have hsub :
          (∑ v ∈ Nu, if (pairingGraph P hP).Adj u v ∧ x u ≠ x v then (1 : ℝ) else 0) =
          ∑ v : Fin n, if (pairingGraph P hP).Adj u v ∧ x u ≠ x v then (1 : ℝ) else 0 := by
        refine Finset.sum_subset (Finset.subset_univ Nu) fun v _ hnot ↦ ?_
        have hnadj : ¬ (pairingGraph P hP).Adj u v :=
          mt (SimpleGraph.mem_neighborFinset _ _ _).mpr hnot
        simp [hnadj]
      rw [← hsub]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hadj : (pairingGraph P hP).Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
      simp [hadj]
    rw [h1]
    symm
    refine Finset.sum_bij (fun a _ ↦ (P.1 (u, a)).1)
      (fun a _ ↦
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ((pairingGraph_adj P hP _ _).mpr ⟨a, rfl⟩))
      (fun a₁ _ a₂ _ hEq ↦ by
        by_contra hne; exact ((isSimplePairing_iff P).mp hP).2 u a₁ a₂ hne hEq)
      (fun v hv ↦ by
        obtain ⟨a, ha⟩ := (pairingGraph_adj P hP _ _).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)
        exact ⟨a, Finset.mem_univ a, ha⟩)
      (fun _ _ ↦ rfl)
  have h2sum : (2 : ℝ) * (kCutCost (pairingGraph P hP) k x : ℝ) +
      2 * monoPairsR (fun p ↦ x p.1) P = ((n * d : ℕ) : ℝ) := by
    rw [h2cut]
    simp_rw [hrow]
    unfold monoPairsR
    rw [show 2 * ((1 / 2 : ℝ) * ∑ h : Fin n × Fin d,
          if x h.1 = x (P.1 h).1 then (1 : ℝ) else 0) =
        ∑ u : Fin n, ∑ a : Fin d, if x u = x (P.1 (u, a)).1 then (1 : ℝ) else 0 by
      rw [Fintype.sum_prod_type]; ring]
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ u : Fin n,
        (∑ a : Fin d, if x u ≠ x (P.1 (u, a)).1 then (1 : ℝ) else 0) +
        (∑ a : Fin d, if x u = x (P.1 (u, a)).1 then (1 : ℝ) else 0) = (d : ℝ) := by
      intro u
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ a : Fin d,
          (if x u ≠ x (P.1 (u, a)).1 then (1 : ℝ) else 0) +
          (if x u = x (P.1 (u, a)).1 then (1 : ℝ) else 0) = 1 := fun a ↦ by
        by_cases h : x u = x (P.1 (u, a)).1 <;> simp [h]
      simp_rw [h1]; simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
  linarith

/-- Cauchy–Schwarz lower bound on `monoPotential` for any vertex coloring `x : Fin n → ZMod k`
lifted to half-edges `Fin n × Fin d` (`2 ≤ n * d`):
`monoPotential (fun p ↦ x p.1) ≥ (n * d) / (2 * k) - 1`. -/
theorem monoPotential_lift_ge {n d k : ℕ} [NeZero k] (hnd : 2 ≤ n * d) (x : Fin n → ZMod k) :
    ((n * d : ℕ) : ℝ) / (2 * (k : ℝ)) - 1 ≤
      monoPotential (fun p : Fin n × Fin d ↦ x p.1) := by
  unfold monoPotential
  have hcard : Fintype.card (Fin n × Fin d) = n * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hnot : ¬ n * d ≤ 1 := by omega
  rw [hcard]
  simp only [hnot, ↓reduceIte]
  have hsum : (∑ a : ZMod k,
      ((Finset.univ.filter fun p : Fin n × Fin d ↦ x p.1 = a).card : ℝ)) = ((n * d : ℕ) : ℝ) := by
    rw [← hcard]; exact sum_color_card (fun p : Fin n × Fin d ↦ x p.1)
  have hcs : ((n * d : ℕ) : ℝ) ^ 2 ≤
      (k : ℝ) * ∑ a : ZMod k,
        ((Finset.univ.filter fun p : Fin n × Fin d ↦ x p.1 = a).card : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod k)))
      (f := fun a : ZMod k ↦ ((Finset.univ.filter fun p : Fin n × Fin d ↦ x p.1 = a).card : ℝ))
    rw [Finset.card_univ, ZMod.card, hsum] at h
    exact h
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hnd_ge2 : (2 : ℝ) ≤ ((n * d : ℕ) : ℝ) := by exact_mod_cast hnd
  have hden_pos : (0 : ℝ) < 2 * (((n * d : ℕ) : ℝ) - 1) := by linarith
  rw [le_div_iff₀ hden_pos]
  have hS_ge : ((n * d : ℕ) : ℝ) ^ 2 / (k : ℝ) ≤
      ∑ a : ZMod k, ((Finset.univ.filter fun p : Fin n × Fin d ↦ x p.1 = a).card : ℝ) ^ 2 :=
    (div_le_iff₀ hk_pos).mpr (by linarith)
  have hnd_div : (0 : ℝ) ≤ ((n * d : ℕ) : ℝ) / (k : ℝ) := by positivity
  have h1 : (((n * d : ℕ) : ℝ) / (2 * (k : ℝ)) - 1) * (2 * (((n * d : ℕ) : ℝ) - 1)) =
      ((n * d : ℕ) : ℝ) ^ 2 / (k : ℝ) - ((n * d : ℕ) : ℝ) / (k : ℝ) -
        2 * ((n * d : ℕ) : ℝ) + 2 := by
    field_simp [hk_pos.ne']; ring
  rw [h1]
  linarith

/-- **Theorem 3.3 (`thm:sdp`, Coja-Oghlan Theorem 19, `main.tex:605-611`)**:
with universal constants `λ = 800, ζ = 3`, for all `k ≥ 2`, `d ≥ 3`, `48 * d ≤ n`,
`d + d^2 ≤ 7 * n`, and `2 ∣ n * d`,
`Pr_{G ∈ G_{n,d}}[MC_k(G) ≤ (1 - 1/k)(nd/2) + 800 n √d] ≥ 1 - exp (-2 n)`. -/
theorem thm_sdp_maxKCut {n d k : ℕ} (hk : 2 ≤ k) (hd : 3 ≤ d) (hn : 48 * d ≤ n)
    (hdn : d + d ^ 2 ≤ 7 * n) (heven : 2 ∣ n * d) :
    1 - Real.exp (-2 * (n : ℝ)) ≤
      uniformProb (fun G : RegularGraph n d ↦
        (maxKCut G.1 k : ℝ) ≤
          (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ)) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (RegularGraph n d) := nonempty_regularGraph hd1 hn heven
  rw [show uniformProb (fun G : RegularGraph n d ↦
        (maxKCut G.1 k : ℝ) ≤
          (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ)) =
      1 - uniformProb (fun G : RegularGraph n d ↦
        (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ) <
          (maxKCut G.1 k : ℝ)) by
    have hnot := uniformProb_not (fun G : RegularGraph n d ↦
      (maxKCut G.1 k : ℝ) ≤
        (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ))
    have hfun : (fun G : RegularGraph n d ↦
        ¬ ((maxKCut G.1 k : ℝ) ≤
          (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ))) =
      (fun G : RegularGraph n d ↦
        (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ) <
          (maxKCut G.1 k : ℝ)) := funext fun _ ↦ propext not_le
    rw [hfun] at hnot; linarith]
  suffices hbad :
      uniformProb (fun G : RegularGraph n d ↦
        (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ) <
          (maxKCut G.1 k : ℝ)) ≤ Real.exp (-2 * (n : ℝ)) by linarith
  -- Case 2 (deterministic): if `√d ≤ 1600 * k`, then `nd/2 ≤ (1 - 1/k)(nd/2) + 800 n √d`.
  by_cases hcase : Real.sqrt (d : ℝ) ≤ 1600 * (k : ℝ)
  · have hzero : uniformProb (fun G : RegularGraph n d ↦
        (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ) <
          (maxKCut G.1 k : ℝ)) = 0 := by
      rw [uniformProb_eq]
      have hemp : (Finset.univ.filter fun G : RegularGraph n d ↦
          (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ) <
            (maxKCut G.1 k : ℝ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro G _
        push Not
        have hmc_le : (maxKCut G.1 k : ℝ) ≤ ((n * d : ℝ) / 2) := by
          have h1 : (maxKCut G.1 k : ℝ) ≤ (G.1.edgeFinset.card : ℝ) := by
            exact_mod_cast maxKCut_le_card_edgeFinset G.1 k
          have h2 : (2 : ℝ) * (G.1.edgeFinset.card : ℝ) = (n : ℝ) * (d : ℝ) := by
            exact_mod_cast two_mul_card_edgeFinset_of_isRegularOfDegree G.1
              ((isDRegular_iff G.1 d).mp G.2)
          linarith
        have hd_sq : (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
          (Real.mul_self_sqrt (Nat.cast_nonneg d)).symm
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hgap : (n * d : ℝ) / (2 * (k : ℝ)) ≤ 800 * (n : ℝ) * Real.sqrt (d : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have hsd_nn : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          calc (n : ℝ) * (d : ℝ)
              = (n : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by rw [← hd_sq]
            _ ≤ (n : ℝ) * (Real.sqrt (d : ℝ) * (1600 * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcase hsd_nn) hn_nn
            _ = 800 * (n : ℝ) * Real.sqrt (d : ℝ) * (2 * (k : ℝ)) := by ring
        have hident : (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) =
            (n * d : ℝ) / 2 - (n * d : ℝ) / (2 * (k : ℝ)) := by ring
        linarith
      rw [hemp]; simp
    rw [hzero]; exact (Real.exp_pos _).le
  -- Case 1: `1600 * k < √d`. Use exponential moment bound + union bound over `k^n` colorings.
  push Not at hcase
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set θ : ℝ := (k : ℝ) / (80 * Real.sqrt (d : ℝ))
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 / 160 := by
    dsimp [θ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set thresh : ℝ := ((n * d : ℕ) : ℝ) / (2 * (k : ℝ)) - 800 * (n : ℝ) * Real.sqrt (d : ℝ)
  -- Transfer bad event to `RegularPairing n d`.
  have hbad_transf :
      uniformProb (fun G : RegularGraph n d ↦
          (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ) <
            (maxKCut G.1 k : ℝ)) ≤
      uniformProb (fun P : RegularPairing n d ↦
          ∃ x : Fin n → ZMod k, monoPairsR (fun p ↦ x p.1) P < thresh) /
        uniformProb (IsSimplePairing (n := n) (d := d)) := by
    refine uniformProb_regularGraph_le (simple_pairing_prob_pos hd1 hn heven) _ _ fun P hP hG ↦ ?_
    obtain ⟨x, hx⟩ := exists_kCutCost_eq_maxKCut (pairingGraph P hP) (k := k)
    refine ⟨x, ?_⟩
    have hadd := kCutCost_add_monoPairsR P hP x
    rw [hx] at hadd
    have hnd_cast : ((n * d : ℕ) : ℝ) = (n : ℝ) * (d : ℝ) := Nat.cast_mul n d
    dsimp only [thresh]
    rw [hnd_cast] at hadd ⊢
    have hident : (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) =
        (n * d : ℝ) / 2 - (n * d : ℝ) / (2 * (k : ℝ)) := by ring
    linarith
  -- Per-coloring Markov bound on `RegularPairing n d`.
  obtain ⟨M, hM⟩ := id heven
  have hcardH : Fintype.card (Fin n × Fin d) = 2 * M := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hM]
  have hper_x : ∀ x : Fin n → ZMod k,
      uniformProb (fun P : RegularPairing n d ↦ monoPairsR (fun p ↦ x p.1) P < thresh) ≤
        Real.exp (-9 * (k : ℝ) * (n : ℝ) + 1) := by
    intro x
    have hexp_mom := expect_exp_neg_monoPairsR_le hθ0 hθ1 M hcardH (fun p : Fin n × Fin d ↦ x p.1)
    have hmark := uniformProb_ge_le_expect_div
      (f := fun P : RegularPairing n d ↦ Real.exp (-θ * monoPairsR (fun p ↦ x p.1) P))
      (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos (-θ * thresh))
    have hmono_ev :
        uniformProb (fun P : RegularPairing n d ↦ monoPairsR (fun p ↦ x p.1) P < thresh) ≤
        uniformProb (fun P : RegularPairing n d ↦
          Real.exp (-θ * thresh) ≤ Real.exp (-θ * monoPairsR (fun p ↦ x p.1) P)) := by
      refine uniformProb_mono fun P hlt ↦ Real.exp_le_exp.mpr (by nlinarith)
    have hpot_ge := monoPotential_lift_ge (n := n) (d := d) (by nlinarith) x
    have hα_nn : 0 ≤ θ - 40 * θ ^ 2 := by nlinarith
    have hsd_sq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hnd_cast : ((n * d : ℕ) : ℝ) = (n : ℝ) * (d : ℝ) := Nat.cast_mul n d
    have hterm1 : 40 * θ ^ 2 * (((n * d : ℕ) : ℝ) / (2 * (k : ℝ))) =
        (1 / 320 : ℝ) * (k : ℝ) * (n : ℝ) := by
      dsimp only [θ]; rw [hnd_cast, div_pow, mul_pow, hsd_sq]
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      field_simp [hk_pos.ne', hd_ne]; ring
    have hterm2 : θ * (800 * (n : ℝ) * Real.sqrt (d : ℝ)) = 10 * (k : ℝ) * (n : ℝ) := by
      dsimp only [θ]
      field_simp [hsd_pos.ne']; ring
    have hexp_arith : -(θ - 40 * θ ^ 2) * monoPotential (fun p : Fin n × Fin d ↦ x p.1) -
        (-θ * thresh) ≤ -9 * (k : ℝ) * (n : ℝ) + 1 := by
      have h1 : -(θ - 40 * θ ^ 2) * monoPotential (fun p : Fin n × Fin d ↦ x p.1) ≤
          -(θ - 40 * θ ^ 2) * (((n * d : ℕ) : ℝ) / (2 * (k : ℝ)) - 1) := by
        nlinarith
      have h2 : -(θ - 40 * θ ^ 2) * (((n * d : ℕ) : ℝ) / (2 * (k : ℝ)) - 1) - (-θ * thresh) =
          40 * θ ^ 2 * (((n * d : ℕ) : ℝ) / (2 * (k : ℝ))) + (θ - 40 * θ ^ 2) -
            θ * (800 * (n : ℝ) * Real.sqrt (d : ℝ)) := by
        dsimp only [thresh]; ring
      rw [hterm1, hterm2] at h2
      have hkn_nn : 0 ≤ (k : ℝ) * (n : ℝ) := by positivity
      nlinarith
    calc uniformProb (fun P : RegularPairing n d ↦ monoPairsR (fun p ↦ x p.1) P < thresh)
        ≤ uniformProb (fun P : RegularPairing n d ↦
            Real.exp (-θ * thresh) ≤ Real.exp (-θ * monoPairsR (fun p ↦ x p.1) P)) := hmono_ev
      _ ≤ uniformExpect (fun P : RegularPairing n d ↦
            Real.exp (-θ * monoPairsR (fun p ↦ x p.1) P)) / Real.exp (-θ * thresh) := hmark
      _ ≤ Real.exp (-(θ - 40 * θ ^ 2) * monoPotential (fun p : Fin n × Fin d ↦ x p.1)) /
            Real.exp (-θ * thresh) :=
          div_le_div_of_nonneg_right hexp_mom (Real.exp_pos _).le
      _ = Real.exp (-(θ - 40 * θ ^ 2) * monoPotential (fun p : Fin n × Fin d ↦ x p.1) -
            (-θ * thresh)) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp (-9 * (k : ℝ) * (n : ℝ) + 1) := Real.exp_le_exp.mpr hexp_arith
  -- Union bound over all `k^n` colorings `x : Fin n → ZMod k`.
  have hunion :
      uniformProb (fun P : RegularPairing n d ↦
          ∃ x : Fin n → ZMod k, monoPairsR (fun p ↦ x p.1) P < thresh) ≤
        ((k : ℝ) ^ n) * Real.exp (-9 * (k : ℝ) * (n : ℝ) + 1) := by
    rw [uniformProb_eq]
    have hPpos : (0 : ℝ) < (Fintype.card (RegularPairing n d) : ℝ) := by
      rw [card_pairing hcardH]; exact Nat.cast_pos.mpr (oddDoubleFact_pos _)
    have hsub : (Finset.univ.filter fun P : RegularPairing n d ↦
          ∃ x : Fin n → ZMod k, monoPairsR (fun p ↦ x p.1) P < thresh) ⊆
        Finset.univ.biUnion fun x : Fin n → ZMod k ↦
          Finset.univ.filter fun P : RegularPairing n d ↦
            monoPairsR (fun p ↦ x p.1) P < thresh := by
      intro P hP
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hP).2
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ P, hx⟩⟩
    have hcard_le : ((Finset.univ.filter fun P : RegularPairing n d ↦
          ∃ x : Fin n → ZMod k, monoPairsR (fun p ↦ x p.1) P < thresh).card : ℝ) ≤
        ∑ x : Fin n → ZMod k,
          ((Finset.univ.filter fun P : RegularPairing n d ↦
            monoPairsR (fun p ↦ x p.1) P < thresh).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc ((Finset.univ.filter fun P : RegularPairing n d ↦
            ∃ x : Fin n → ZMod k, monoPairsR (fun p ↦ x p.1) P < thresh).card : ℝ) /
            (Fintype.card (RegularPairing n d) : ℝ)
        ≤ (∑ x : Fin n → ZMod k,
            ((Finset.univ.filter fun P : RegularPairing n d ↦
              monoPairsR (fun p ↦ x p.1) P < thresh).card : ℝ)) /
            (Fintype.card (RegularPairing n d) : ℝ) :=
          div_le_div_of_nonneg_right hcard_le hPpos.le
      _ = ∑ x : Fin n → ZMod k,
            uniformProb (fun P : RegularPairing n d ↦ monoPairsR (fun p ↦ x p.1) P < thresh) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ (uniformProb_eq _).symm
      _ ≤ ∑ _x : Fin n → ZMod k, Real.exp (-9 * (k : ℝ) * (n : ℝ) + 1) :=
          Finset.sum_le_sum fun x _ ↦ hper_x x
      _ = ((k : ℝ) ^ n) * Real.exp (-9 * (k : ℝ) * (n : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  -- Divide by `simple_pairing_prob_ge` and collect exponents.
  have hsimp := simple_pairing_prob_ge hd1 hn heven
  have hpos_rhs : (0 : ℝ) < (1 / 2 : ℝ) * Real.exp (-(d : ℝ) - (d : ℝ) ^ 2) := by positivity
  have hkn_exp : ((k : ℝ) ^ n) ≤ Real.exp ((n : ℝ) * (k : ℝ)) := by
    have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hk_pos]
    calc (k : ℝ) ^ n = (Real.exp (Real.log (k : ℝ))) ^ n := by rw [Real.exp_log hk_pos]
      _ = Real.exp ((n : ℝ) * Real.log (k : ℝ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((n : ℝ) * (k : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlogk (Nat.cast_nonneg n))
  have h2_exp : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
  have hdn_R : (d : ℝ) + (d : ℝ) ^ 2 ≤ 7 * (n : ℝ) := by exact_mod_cast hdn
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc uniformProb (fun G : RegularGraph n d ↦
          (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ) <
            (maxKCut G.1 k : ℝ))
      ≤ uniformProb (fun P : RegularPairing n d ↦
            ∃ x : Fin n → ZMod k, monoPairsR (fun p ↦ x p.1) P < thresh) /
          uniformProb (IsSimplePairing (n := n) (d := d)) := hbad_transf
    _ ≤ (((k : ℝ) ^ n) * Real.exp (-9 * (k : ℝ) * (n : ℝ) + 1)) /
          ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) - (d : ℝ) ^ 2)) :=
        div_le_div₀ (by positivity) hunion hpos_rhs hsimp
    _ = 2 * Real.exp ((d : ℝ) + (d : ℝ) ^ 2) * ((k : ℝ) ^ n) *
          Real.exp (-9 * (k : ℝ) * (n : ℝ) + 1) := by
        have hexp : (Real.exp (-(d : ℝ) - (d : ℝ) ^ 2))⁻¹ = Real.exp ((d : ℝ) + (d : ℝ) ^ 2) := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [div_eq_mul_inv, mul_inv, hexp]; ring
    _ ≤ Real.exp 1 * Real.exp ((d : ℝ) + (d : ℝ) ^ 2) * Real.exp ((n : ℝ) * (k : ℝ)) *
          Real.exp (-9 * (k : ℝ) * (n : ℝ) + 1) := by
        have h1 : 2 * Real.exp ((d : ℝ) + (d : ℝ) ^ 2) ≤
            Real.exp 1 * Real.exp ((d : ℝ) + (d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h2_exp (Real.exp_pos _).le
        have h2 : 2 * Real.exp ((d : ℝ) + (d : ℝ) ^ 2) * ((k : ℝ) ^ n) ≤
            Real.exp 1 * Real.exp ((d : ℝ) + (d : ℝ) ^ 2) * Real.exp ((n : ℝ) * (k : ℝ)) :=
          mul_le_mul h1 hkn_exp (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (1 + ((d : ℝ) + (d : ℝ) ^ 2) + (n : ℝ) * (k : ℝ) +
          (-9 * (k : ℝ) * (n : ℝ) + 1)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-2 * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith

/-- **Theorem 3.3 (`thm:sdp`, asymptotic `d = o(√n)` form, `main.tex:605-611`)**:
there exist universal constants `λ, ζ > 0` (`λ = 800, ζ = 3`) such that for any degree sequence
`d : ℕ → ℕ` with `d n ≥ ζ` eventually and `d n / √n → 0`, and any `k ≥ 2`, for all sufficiently
large `n` with `2 ∣ n * d n`,
`Pr_{G ∈ G_{n, d n}}[MC_k(G) ≤ (1 - 1/k)(n d_n / 2) + λ n √(d_n)] ≥ 1 - exp (-2 n)`. -/
theorem thm_sdp_asymptotic :
    ∃ (lam : ℝ) (ζ : ℕ), 0 < lam ∧ 0 < ζ ∧
      ∀ (d : ℕ → ℕ), (∀ᶠ n in atTop, ζ ≤ d n) →
        Tendsto (fun n : ℕ ↦ (d n : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) →
        ∀ (k : ℕ), 2 ≤ k →
          ∀ᶠ n in atTop, 2 ∣ n * d n →
            1 - Real.exp (-2 * (n : ℝ)) ≤
              uniformProb (fun G : RegularGraph n (d n) ↦
                (maxKCut G.1 k : ℝ) ≤
                  (1 - 1 / (k : ℝ)) * ((n * d n : ℝ) / 2) +
                    lam * (n : ℝ) * Real.sqrt (d n : ℝ)) := by
  refine ⟨800, 3, by norm_num, by omega, fun d hge hlittle k hk ↦ ?_⟩
  have hsmall : ∀ᶠ n in atTop, (d n : ℝ) / Real.sqrt (n : ℝ) < 1 :=
    hlittle.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hbig : ∀ᶠ n in atTop, 48 ^ 2 ≤ n := Filter.eventually_ge_atTop (48 ^ 2)
  filter_upwards [hge, hsmall, hbig] with n hd hdiv hn48 heven
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hd_lt_sn : (d n : ℝ) < Real.sqrt (n : ℝ) := (div_lt_one hsn_pos).mp hdiv
  have h48_le_sn : (48 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 48)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn48)
  have hsn_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn_48d : 48 * d n ≤ n := by
    have hR : (48 : ℝ) * (d n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast hR
  have hdn : d n + (d n) ^ 2 ≤ 7 * n := by
    have hsq : (d n : ℝ) ^ 2 ≤ (n : ℝ) := by nlinarith
    have hR : (d n : ℝ) + (d n : ℝ) ^ 2 ≤ 7 * (n : ℝ) := by nlinarith
    exact_mod_cast hR
  exact thm_sdp_maxKCut hk hd hn_48d hdn heven

/-- **Eq. (27) (`eq:kcut_bound`, `main.tex:614`)**: expectation upper bound implied by
Theorem 3.3 (`thm:sdp`): for all `k ≥ 2`, `d ≥ 3`, `48 * d ≤ n`, `d + d^2 ≤ 7 * n`, `2 ∣ n * d`,
`𝔼_{G ∈ G_{n,d}}[MC_k(G)] ≤ (1 - 1/k)(nd/2) + 800 n √d + 1`. -/
theorem expect_maxKCut_le {n d k : ℕ} (hk : 2 ≤ k) (hd : 3 ≤ d) (hn : 48 * d ≤ n)
    (hdn : d + d ^ 2 ≤ 7 * n) (heven : 2 ∣ n * d) :
    uniformExpect (fun G : RegularGraph n d ↦ (maxKCut G.1 k : ℝ)) ≤
      (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ) + 1 := by
  classical
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (RegularGraph n d) := nonempty_regularGraph hd1 hn heven
  set B : ℝ := (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) + 800 * (n : ℝ) * Real.sqrt (d : ℝ)
  have hmc_le : ∀ G : RegularGraph n d, (maxKCut G.1 k : ℝ) ≤ (n * d : ℝ) / 2 := by
    intro G
    have h1 : (maxKCut G.1 k : ℝ) ≤ (G.1.edgeFinset.card : ℝ) := by
      exact_mod_cast maxKCut_le_card_edgeFinset G.1 k
    have h2 : (2 : ℝ) * (G.1.edgeFinset.card : ℝ) = (n : ℝ) * (d : ℝ) := by
      exact_mod_cast two_mul_card_edgeFinset_of_isRegularOfDegree G.1
        ((isDRegular_iff G.1 d).mp G.2)
    linarith
  have hpt : ∀ G : RegularGraph n d,
      (maxKCut G.1 k : ℝ) ≤ B + (if B < (maxKCut G.1 k : ℝ) then (n * d : ℝ) / 2 else 0) := by
    intro G
    by_cases h : B < (maxKCut G.1 k : ℝ)
    · simp only [h, ↓reduceIte]
      have hB_nn : 0 ≤ B := by
        dsimp [B]
        have hk1 : 1 / (k : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ k by omega)
        have h1 : 0 ≤ (1 - 1 / (k : ℝ)) * ((n * d : ℝ) / 2) :=
          mul_nonneg (by linarith) (by positivity)
        have h2 : 0 ≤ 800 * (n : ℝ) * Real.sqrt (d : ℝ) := by positivity
        linarith
      linarith [hmc_le G]
    · simp only [h, ↓reduceIte, add_zero]; exact le_of_not_gt h
  have hcard_pos : (0 : ℝ) < (Fintype.card (RegularGraph n d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hexp_le : uniformExpect (fun G : RegularGraph n d ↦ (maxKCut G.1 k : ℝ)) ≤
      B + ((n * d : ℝ) / 2) *
        uniformProb (fun G : RegularGraph n d ↦ B < (maxKCut G.1 k : ℝ)) := by
    rw [uniformExpect_eq, uniformProb_eq]
    calc (∑ G : RegularGraph n d, (maxKCut G.1 k : ℝ)) / (Fintype.card (RegularGraph n d) : ℝ)
        ≤ (∑ G : RegularGraph n d,
            (B + if B < (maxKCut G.1 k : ℝ) then (n * d : ℝ) / 2 else 0)) /
            (Fintype.card (RegularGraph n d) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ ↦ hpt G) hcard_pos.le
      _ = B + ((n * d : ℝ) / 2) *
            (((Finset.univ.filter fun G : RegularGraph n d ↦ B < (maxKCut G.1 k : ℝ)).card : ℝ) /
              (Fintype.card (RegularGraph n d) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
            mul_div_cancel_left₀ _ hcard_pos.ne']
          congr 1
          have hsum_ite :
              (∑ G : RegularGraph n d, if B < (maxKCut G.1 k : ℝ) then (n * d : ℝ) / 2 else 0) =
              ((n * d : ℝ) / 2) *
                ((Finset.univ.filter fun G : RegularGraph n d ↦
                  B < (maxKCut G.1 k : ℝ)).card : ℝ) := by
            rw [← Finset.sum_boole (R := ℝ), Finset.mul_sum]
            refine Finset.sum_congr rfl fun G _ ↦ by split_ifs <;> ring
          rw [hsum_ite, mul_div_assoc]
  have hbad_le : uniformProb (fun G : RegularGraph n d ↦ B < (maxKCut G.1 k : ℝ)) ≤
      Real.exp (-2 * (n : ℝ)) := by
    have hnot := uniformProb_not (fun G : RegularGraph n d ↦ (maxKCut G.1 k : ℝ) ≤ B)
    have hfun : (fun G : RegularGraph n d ↦ ¬ ((maxKCut G.1 k : ℝ) ≤ B)) =
        (fun G : RegularGraph n d ↦ B < (maxKCut G.1 k : ℝ)) := funext fun _ ↦ propext not_le
    rw [hfun] at hnot
    linarith [thm_sdp_maxKCut hk hd hn hdn heven]
  have htail : ((n * d : ℝ) / 2) * Real.exp (-2 * (n : ℝ)) ≤ 1 := by
    have hnd_le : (n * d : ℝ) / 2 ≤ 2 * (n : ℝ) ^ 2 := by
      have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show d ≤ n by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hexp_ge : 2 * (n : ℝ) ^ 2 ≤ Real.exp (2 * (n : ℝ)) := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * (n : ℝ) by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_ofNat] at h
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hinv : Real.exp (-2 * (n : ℝ)) = (Real.exp (2 * (n : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  calc uniformExpect (fun G : RegularGraph n d ↦ (maxKCut G.1 k : ℝ))
      ≤ B + ((n * d : ℝ) / 2) *
          uniformProb (fun G : RegularGraph n d ↦ B < (maxKCut G.1 k : ℝ)) := hexp_le
    _ ≤ B + ((n * d : ℝ) / 2) * Real.exp (-2 * (n : ℝ)) := by
        gcongr
    _ ≤ B + 1 := by linarith

end Papers.arxiv_2011_13420

end
