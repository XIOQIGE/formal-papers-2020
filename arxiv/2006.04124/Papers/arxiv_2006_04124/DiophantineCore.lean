module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", arXiv:2006.04124 (v1), https://arxiv.org/abs/2006.04124.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_04124.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Diophantine and Hyperplane Approximation

This module formalizes Section 2.3 and Section 3 (before Section 3.1) of Dadush and Tiwari,
*"On the Complexity of Branching Proofs"* (`arXiv:2006.04124v1`):

- Symmetric nearest-integer rounding (`symRound`), Dirichlet simultaneous Diophantine approximation
  (`exists_diophantineApprox`), and the canonical minimal-norm Diophantine approximation
  `diophantineApprox` with exact negation symmetry (`diophantineApprox_neg`).
- Hyperplane approximation (`dotProduct_le_of_le`, `le_dotProduct_of_le`), the $R$-dominating and
  $R$-non-dominating predicates (`RDom`, `RNonDom`), canonical right-hand side selection
  (`approxRHS`, `approxRHS_spec`, `rDom_implications`), and flip symmetry (`rDom_neg`,
  `rNonDom_neg`, `approxRHS_neg`).

## Main declarations

- `symRound`, `exists_diophantineApprox`, `IsDiophantineApprox`, `diophantineApprox`,
  `diophantineApprox_neg`.
- `approxSlope`, `dotProduct_le_of_le`, `le_dotProduct_of_le`, `RDom`, `RNonDom`, `approxRHS`,
  `approxRHS_spec`, `rDom_implications`, `approxRHS_neg`.

## Source correspondence

- `branching-arxiv.tex` (`arXiv:2006.04124v1`):
  - Section 2.3: Lemma 2.7, Remark 2.8, and Definition 2.9 (Diophantine approximation of
    precision $N$);
  - Section 3: Lemma 3.1 and Remark 3.2.
-/

@[expose] public section

namespace Papers.arxiv_2006_04124

/-! ### Symmetric rounding and Dirichlet simultaneous Diophantine approximation -/

section SimultaneousDiophantine

/-- Symmetric nearest-integer rounding of $x \in \mathbb{R}$, rounding half-integers away from
zero so that $\mathrm{symRound}(-x) = -\mathrm{symRound}(x)$. -/
noncomputable def symRound (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊x + 1 / 2⌋ else -⌊-x + 1 / 2⌋

/-- Definitional unfolding of `symRound`. -/
lemma symRound_def (x : ℝ) :
    symRound x = if 0 ≤ x then ⌊x + 1 / 2⌋ else -⌊-x + 1 / 2⌋ :=
  rfl

/-- Symmetric rounding of `0` is `0`. -/
@[simp]
lemma symRound_zero : symRound 0 = 0 := by
  simp [symRound_def]
  norm_num

/-- Symmetric rounding commutes with negation: `symRound (-x) = -symRound x`. -/
@[simp]
lemma symRound_neg (x : ℝ) : symRound (-x) = -symRound x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 ≤ -x := by linarith
    have hnot : ¬ (0 ≤ x) := not_le.mpr hx
    simp [symRound_def, hnx, hnot]
  · simp
  · have hnx : ¬ (0 ≤ -x) := not_le.mpr (by linarith)
    have hx0 : 0 ≤ x := le_of_lt hx
    simp [symRound_def, hnx, hx0]

/-- Symmetric rounding of an integer cast returns the integer itself. -/
@[simp]
lemma symRound_intCast (k : ℤ) : symRound (k : ℝ) = k := by
  rw [symRound_def]
  split_ifs with hk
  · rw [Int.floor_intCast_add]
    have hhalf : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num
    omega
  · have h1 : -(k : ℝ) + 1 / 2 = ((-k : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
    rw [h1, Int.floor_intCast_add]
    have hhalf : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num
    omega

/-- Monotonicity of `symRound`. -/
lemma symRound_mono : Monotone symRound := by
  intro x y hxy
  rw [symRound_def, symRound_def]
  split_ifs with hx hy hy
  · exact Int.floor_mono (by linarith)
  · linarith
  · have h1 : (0 : ℤ) ≤ ⌊-x + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith)
    have h2 : (0 : ℤ) ≤ ⌊y + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith)
    omega
  · have h1 : ⌊-y + 1 / 2⌋ ≤ ⌊-x + 1 / 2⌋ := Int.floor_mono (by linarith)
    omega

/-- Symmetric rounding error is at most `1 / 2`. -/
lemma abs_sub_symRound_le_half (x : ℝ) : |x - (symRound x : ℝ)| ≤ 1 / 2 := by
  rw [symRound_def]
  split_ifs with hx
  · have hlo : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le _
    have hhi : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  · have hlo : (⌊-x + 1 / 2⌋ : ℝ) ≤ -x + 1 / 2 := Int.floor_le _
    have hhi : -x + 1 / 2 < (⌊-x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    push_cast
    rw [abs_le]
    constructor <;> linarith

/-- Symmetric rounding minimizes distance to `x` among all integers. -/
theorem abs_sub_symRound_le (x : ℝ) (k : ℤ) :
    |x - (symRound x : ℝ)| ≤ |x - (k : ℝ)| := by
  by_cases hk : k = symRound x
  · subst hk
    exact le_rfl
  · have hhalf := abs_sub_symRound_le_half x
    have hdiff : (1 : ℝ) ≤ |(symRound x : ℝ) - (k : ℝ)| := by
      have hne : symRound x - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      have habs : (1 : ℤ) ≤ |symRound x - k| := Int.one_le_abs hne
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast habs
    have htri : |(symRound x : ℝ) - (k : ℝ)| ≤
        |x - (symRound x : ℝ)| + |x - (k : ℝ)| := by
      have h1 : |(symRound x : ℝ) - (k : ℝ)| =
          |((symRound x : ℝ) - x) + (x - (k : ℝ))| := by ring_nf
      have h2 : |(symRound x : ℝ) - x| = |x - (symRound x : ℝ)| := abs_sub_comm _ _
      rw [h1, ← h2]
      exact abs_add_le _ _
    linarith

private lemma nat_floor_fract_mul_lt {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    Nat.floor (Int.fract y * (N : ℝ)) < N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg y) (le_of_lt hNpos))]
  calc Int.fract y * (N : ℝ)
      < 1 * (N : ℝ) := mul_lt_mul_of_pos_right (Int.fract_lt_one y) hNpos
    _ = (N : ℝ) := one_mul _

private lemma intLinfNorm_symRound_mul_eq {n : ℕ} {u : Fin n → ℝ} (hu : ‖u‖ = 1) (l : ℕ) :
    intLinfNorm (fun i ↦ symRound ((l : ℝ) * u i)) = l := by
  set a' : Fin n → ℤ := fun i ↦ symRound ((l : ℝ) * u i)
  apply le_antisymm
  · rw [intLinfNorm_le_iff]
    intro i
    have hui : |u i| ≤ 1 := by
      have hni := norm_le_pi_norm u i
      rw [hu, Real.norm_eq_abs] at hni
      exact hni
    have hle1 : ((-(l : ℤ) : ℤ) : ℝ) ≤ (l : ℝ) * u i := by
      push_cast
      nlinarith [abs_le.mp hui, Nat.cast_nonneg (α := ℝ) l]
    have hle2 : (l : ℝ) * u i ≤ ((l : ℤ) : ℝ) := by
      push_cast
      nlinarith [abs_le.mp hui, Nat.cast_nonneg (α := ℝ) l]
    have hs1 : symRound ((-(l : ℤ) : ℤ) : ℝ) ≤ a' i := symRound_mono hle1
    have hs2 : a' i ≤ symRound ((l : ℤ) : ℝ) := symRound_mono hle2
    rw [symRound_intCast] at hs1 hs2
    omega
  · have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hn0 : n = 0 := by
        have := congrArg Finset.card hemp
        simpa using this
      subst hn0
      have hu0 : ‖u‖ = 0 := by simp [Pi.norm_def]
      linarith
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ hne_univ (fun i : Fin n ↦ ‖u i‖₊)
    have hnorm_eq : ‖u i₀‖ = 1 := by
      have h1 : (‖u‖₊ : ℝ) = 1 := hu
      rw [Pi.nnNorm_def, hi₀] at h1
      exact h1
    rw [Real.norm_eq_abs, abs_eq zero_le_one] at hnorm_eq
    have hcoord_i₀ : (a' i₀).natAbs = l := by
      rcases hnorm_eq with hi1 | hi1
      · have hmul : (l : ℝ) * u i₀ = ((l : ℤ) : ℝ) := by rw [hi1]; norm_cast; ring
        have ha' : a' i₀ = (l : ℤ) := by dsimp [a']; rw [hmul, symRound_intCast]
        rw [ha', Int.natAbs_natCast]
      · have hmul : (l : ℝ) * u i₀ = ((-(l : ℤ) : ℤ) : ℝ) := by rw [hi1]; push_cast; ring
        have ha' : a' i₀ = -(l : ℤ) := by dsimp [a']; rw [hmul, symRound_intCast]
        rw [ha', Int.natAbs_neg, Int.natAbs_natCast]
    rw [← hcoord_i₀]
    exact natAbs_le_intLinfNorm a' i₀

/-- Dirichlet's simultaneous Diophantine approximation lemma: for $a \in \mathbb{R}^n$ with
$\|a\|_\infty = 1$ and $N \ge 1$, there exists $1 \le l \le N^n$ such that
$a' = \mathrm{symRound}(l a)$ satisfies $\|l a - a'\|_\infty < 1/N$ and $\|a'\|_\infty = l$. -/
theorem exists_diophantineApprox {n : ℕ} (a : Fin n → ℝ) (ha : ‖a‖ = 1)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ N ^ n ∧
      let a' : Fin n → ℤ := fun i ↦ symRound ((l : ℝ) * a i)
      ‖(l : ℝ) • a - intToReal a'‖ < 1 / (N : ℝ) ∧
        intLinfNorm a' = l ∧ ∀ i, a i = 0 → a' i = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let f : Fin (N ^ n + 1) → (Fin n → Fin N) := fun t i ↦
    ⟨Nat.floor (Int.fract ((t : ℝ) * a i) * (N : ℝ)),
      nat_floor_fract_mul_lt hN ((t : ℝ) * a i)⟩
  have hcard : Fintype.card (Fin n → Fin N) < Fintype.card (Fin (N ^ n + 1)) := by
    simp
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : t₁.1 < t₂.1 generalizing t₁ t₂
  · have hgt : t₂.1 < t₁.1 := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_iff.mpr hne).symm
    exact this t₂ t₁ hne.symm heq.symm hgt
  refine ⟨t₂.1 - t₁.1, Nat.sub_pos_of_lt hlt, ?_, ?_⟩
  · have ht₂ : t₂.1 ≤ N ^ n := Nat.lt_succ_iff.mp t₂.2
    omega
  · set l : ℕ := t₂.1 - t₁.1
    set a' : Fin n → ℤ := fun i ↦ symRound ((l : ℝ) * a i)
    have hl_real : (l : ℝ) = (t₂.1 : ℝ) - (t₁.1 : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
    have hcoord : ∀ i : Fin n, |(l : ℝ) * a i - (a' i : ℝ)| < 1 / (N : ℝ) := by
      intro i
      have hi : (f t₁ i).1 = (f t₂ i).1 := congrArg (fun g ↦ (g i).1) heq
      set q : ℕ := (f t₁ i).1
      have h1_lo : (q : ℝ) ≤ Int.fract ((t₁.1 : ℝ) * a i) * (N : ℝ) :=
        Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hNpos))
      have h1_hi : Int.fract ((t₁.1 : ℝ) * a i) * (N : ℝ) < (q : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2_lo : (q : ℝ) ≤ Int.fract ((t₂.1 : ℝ) * a i) * (N : ℝ) := by
        rw [hi]
        exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hNpos))
      have h2_hi : Int.fract ((t₂.1 : ℝ) * a i) * (N : ℝ) < (q : ℝ) + 1 := by
        rw [hi]
        exact Nat.lt_floor_add_one _
      have hdiff_mul : |Int.fract ((t₂.1 : ℝ) * a i) - Int.fract ((t₁.1 : ℝ) * a i)| * (N : ℝ) <
          1 := by
        rw [← abs_of_pos hNpos, ← abs_mul, sub_mul, abs_lt]
        constructor <;> linarith
      have hfract_lt : |Int.fract ((t₂.1 : ℝ) * a i) - Int.fract ((t₁.1 : ℝ) * a i)| <
          1 / (N : ℝ) := by
        rw [lt_div_iff₀ hNpos]
        exact hdiff_mul
      let k : ℤ := ⌊(t₂.1 : ℝ) * a i⌋ - ⌊(t₁.1 : ℝ) * a i⌋
      have hsub_eq : (l : ℝ) * a i - (k : ℝ) =
          Int.fract ((t₂.1 : ℝ) * a i) - Int.fract ((t₁.1 : ℝ) * a i) := by
        simp only [k, Int.fract, hl_real, Int.cast_sub]
        ring
      exact lt_of_le_of_lt (abs_sub_symRound_le ((l : ℝ) * a i) k) (hsub_eq ▸ hfract_lt)
    refine ⟨?_, intLinfNorm_symRound_mul_eq ha l, fun i hai ↦ by simp [a', hai]⟩
    · have hpos_nn : (0 : NNReal) < ⟨1 / (N : ℝ), le_of_lt (one_div_pos.mpr hNpos)⟩ :=
        Subtype.mk_lt_mk.mpr (one_div_pos.mpr hNpos)
      rw [← coe_nnNorm, Pi.nnNorm_def]
      exact_mod_cast (Finset.sup_lt_iff hpos_nn).mpr fun i _ ↦
        Subtype.mk_lt_mk.mpr (by simpa [Real.norm_eq_abs, a'] using hcoord i)

/-- Predicate expressing that `a' : Fin n → ℤ` is a precision-`N` Diophantine approximation of
`a : Fin n → ℝ`. -/
def IsDiophantineApprox {n : ℕ} (N : ℕ) (a : Fin n → ℝ) (a' : Fin n → ℤ) : Prop :=
  let l := intLinfNorm a'
  1 ≤ l ∧ l ≤ N ^ n ∧ (∀ i, a i = 0 → a' i = 0) ∧
    ‖((l : ℝ) / ‖a‖) • a - intToReal a'‖ < 1 / (N : ℝ)

/-- Definitional unfolding of `IsDiophantineApprox`. -/
lemma isDiophantineApprox_def {n : ℕ} (N : ℕ) (a : Fin n → ℝ) (a' : Fin n → ℤ) :
    IsDiophantineApprox N a a' ↔
      1 ≤ intLinfNorm a' ∧ intLinfNorm a' ≤ N ^ n ∧ (∀ i, a i = 0 → a' i = 0) ∧
        ‖((intLinfNorm a' : ℝ) / ‖a‖) • a - intToReal a'‖ < 1 / (N : ℝ) :=
  Iff.rfl

/-- Negation preserves `IsDiophantineApprox`. -/
lemma isDiophantineApprox_neg {n : ℕ} {N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (h : IsDiophantineApprox N a a') :
    IsDiophantineApprox N (-a) (-a') := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨by simpa using h1, by simpa using h2, ?_, ?_⟩
  · intro i hi
    have hai : a i = 0 := neg_eq_zero.mp hi
    simp [h3 i hai]
  · have heq : ((intLinfNorm (-a') : ℝ) / ‖-a‖) • (-a) - intToReal (-a') =
        -(((intLinfNorm a' : ℝ) / ‖a‖) • a - intToReal a') := by
      simp only [intLinfNorm_neg, norm_neg, intToReal_neg]
      module
    rw [heq, norm_neg]
    exact h4

/-- Any `IsDiophantineApprox N a a'` implies `1 ≤ N`. -/
lemma IsDiophantineApprox.one_le_N {n N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (h : IsDiophantineApprox N a a') : 1 ≤ N := by
  by_contra hN
  have hN0 : N = 0 := by omega
  have hlt := h.2.2.2
  rw [hN0] at hlt
  simp only [Nat.cast_zero, div_zero] at hlt
  exact not_lt_of_ge (norm_nonneg _) hlt

/-- Any `IsDiophantineApprox N a a'` implies `a ≠ 0`. -/
lemma IsDiophantineApprox.ne_zero {n N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (h : IsDiophantineApprox N a a') : a ≠ 0 := by
  intro ha
  have hN : 1 ≤ N := h.one_le_N
  have h1 : (1 : ℝ) ≤ (intLinfNorm a' : ℝ) := by exact_mod_cast h.1
  have hlt := h.2.2.2
  rw [ha, norm_zero, div_zero, zero_smul, zero_sub, norm_neg, norm_intToReal_eq] at hlt
  have hinv : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg N)
  linarith

/-- Helper predicate for canonical minimal-norm Diophantine approximation. -/
def diophApproxPred {n : ℕ} (N : ℕ) (a : Fin n → ℝ) (l : ℕ) : Prop :=
  1 ≤ l ∧ ‖(l : ℝ) • (‖a‖⁻¹ • a) -
    intToReal (fun i ↦ symRound ((l : ℝ) * (‖a‖⁻¹ * a i)))‖ < 1 / (N : ℝ)

private lemma diophApproxPred_neg {n : ℕ} (N : ℕ) (a : Fin n → ℝ) (l : ℕ) :
    diophApproxPred N (-a) l ↔ diophApproxPred N a l := by
  simp only [diophApproxPred, norm_neg, Pi.neg_apply, mul_neg, symRound_neg]
  have heq : (l : ℝ) • (‖a‖⁻¹ • -a) - intToReal (fun i ↦ -symRound ((l : ℝ) * (‖a‖⁻¹ * a i))) =
      -((l : ℝ) • (‖a‖⁻¹ • a) - intToReal (fun i ↦ symRound ((l : ℝ) * (‖a‖⁻¹ * a i)))) := by
    ext i
    simp [smul_eq_mul]
    ring
  rw [heq, norm_neg]

/-- Existence of a positive integer witness for `diophApproxPred` when `a ≠ 0` and `1 ≤ N`. -/
lemma exists_diophApproxPred {n : ℕ} {N : ℕ} {a : Fin n → ℝ}
    (ha : a ≠ 0) (hN : 1 ≤ N) :
    ∃ l, diophApproxPred N a l := by
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hu : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnorm_pos)),
      inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
  obtain ⟨l, hl1, _, hlt, _, _⟩ := exists_diophantineApprox (‖a‖⁻¹ • a) hu N hN
  refine ⟨l, hl1, ?_⟩
  simpa [diophApproxPred] using hlt

/-- Canonical precision-`N` Diophantine approximation of `a : Fin n → ℝ`, choosing the minimal
positive integer `l` such that `a' i = symRound (l * (‖a‖⁻¹ * a i))` satisfies
`‖l • (‖a‖⁻¹ • a) - intToReal a'‖ < 1 / N` (and `0` when `a = 0` or `N = 0`). -/
noncomputable def diophantineApprox {n : ℕ} (N : ℕ) (a : Fin n → ℝ) : Fin n → ℤ :=
  if h : a = 0 ∨ N = 0 then 0
  else
    have ha : a ≠ 0 := fun h0 ↦ h (Or.inl h0)
    have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ h (Or.inr h0))
    let _ : DecidablePred (diophApproxPred N a) := Classical.decPred _
    let l := Nat.find (exists_diophApproxPred ha hN)
    fun i ↦ symRound ((l : ℝ) * (‖a‖⁻¹ * a i))

/-- Exact negation symmetry of `diophantineApprox`:
`diophantineApprox N (-a) = -diophantineApprox N a`. -/
@[simp]
theorem diophantineApprox_neg {n : ℕ} (N : ℕ) (a : Fin n → ℝ) :
    diophantineApprox N (-a) = -diophantineApprox N a := by
  by_cases h : a = 0 ∨ N = 0
  · have hneg : -a = 0 ∨ N = 0 := by simpa using h
    simp only [diophantineApprox, h, hneg, ↓reduceDIte, neg_zero]
  · have hneg : ¬ (-a = 0 ∨ N = 0) := by simpa using h
    have ha : a ≠ 0 := fun h0 ↦ h (Or.inl h0)
    have hna : -a ≠ 0 := neg_ne_zero.mpr ha
    have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ h (Or.inr h0))
    simp only [diophantineApprox, h, hneg, ↓reduceDIte]
    let _ : DecidablePred (diophApproxPred N a) := Classical.decPred _
    let _ : DecidablePred (diophApproxPred N (-a)) := Classical.decPred _
    have hl_eq : Nat.find (exists_diophApproxPred hna hN) =
        Nat.find (exists_diophApproxPred ha hN) := by
      rw [Nat.find_eq_iff]
      refine ⟨(diophApproxPred_neg N a _).mpr (Nat.find_spec (exists_diophApproxPred ha hN)),
        fun k hk ↦ ?_⟩
      rw [diophApproxPred_neg]
      exact Nat.find_min (exists_diophApproxPred ha hN) hk
    ext i
    rw [hl_eq]
    simp [mul_neg]

/-- When `a ≠ 0` and `1 ≤ N`, `diophantineApprox N a` is a valid precision-`N` Diophantine
approximation of `a`. -/
theorem isDiophantineApprox_diophantineApprox {n : ℕ} {N : ℕ} {a : Fin n → ℝ}
    (ha : a ≠ 0) (hN : 1 ≤ N) :
    IsDiophantineApprox N a (diophantineApprox N a) := by
  have hnot : ¬ (a = 0 ∨ N = 0) := by
    push Not
    exact ⟨ha, by omega⟩
  simp only [diophantineApprox, hnot, ↓reduceDIte]
  let _ : DecidablePred (diophApproxPred N a) := Classical.decPred _
  set hex := exists_diophApproxPred ha hN
  set l := Nat.find hex
  set a' : Fin n → ℤ := fun i ↦ symRound ((l : ℝ) * (‖a‖⁻¹ * a i))
  obtain ⟨hl1, hlt⟩ := Nat.find_spec hex
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hu : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnorm_pos)),
      inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
  obtain ⟨l₀, hl₀1, hl₀le, hlt₀, _, _⟩ := exists_diophantineApprox (‖a‖⁻¹ • a) hu N hN
  have hl_le : l ≤ l₀ := Nat.find_min' hex ⟨hl₀1, by simpa [diophApproxPred] using hlt₀⟩
  have hlinf : intLinfNorm a' = l := by
    simpa [a'] using intLinfNorm_symRound_mul_eq hu l
  rw [isDiophantineApprox_def, hlinf]
  refine ⟨hl1, le_trans hl_le hl₀le, ?_, ?_⟩
  · intro i hai
    simp [a', hai]
  · have hsmul : ((l : ℝ) / ‖a‖) • a = (l : ℝ) • (‖a‖⁻¹ • a) := by
      ext i
      simp [div_eq_mul_inv, mul_assoc]
    rw [hsmul]
    exact hlt

/-- Positivity of `intLinfNorm (diophantineApprox N a)` when `a ≠ 0` and `1 ≤ N`. -/
lemma intLinfNorm_diophantineApprox_pos {n : ℕ} {N : ℕ} {a : Fin n → ℝ}
    (ha : a ≠ 0) (hN : 1 ≤ N) :
    0 < intLinfNorm (diophantineApprox N a) :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (isDiophantineApprox_diophantineApprox ha hN).1

/-- Upper bound `intLinfNorm (diophantineApprox N a) ≤ N ^ n` for all `N` and `a`. -/
lemma intLinfNorm_diophantineApprox_le {n : ℕ} (N : ℕ) (a : Fin n → ℝ) :
    intLinfNorm (diophantineApprox N a) ≤ N ^ n := by
  by_cases h : a = 0 ∨ N = 0
  · simp only [diophantineApprox, h, ↓reduceDIte]
    have h0 : intLinfNorm (0 : Fin n → ℤ) = 0 := by simp [intLinfNorm_def]
    rw [h0]
    exact Nat.zero_le _
  · have ha : a ≠ 0 := fun h0 ↦ h (Or.inl h0)
    have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ h (Or.inr h0))
    exact (isDiophantineApprox_diophantineApprox ha hN).2.1

end SimultaneousDiophantine

/-! ### Diophantine hyperplane approximation and R-domination -/

section HyperplaneApprox

/-- Scaling slope $\alpha = \|a\|_\infty / \|a'\|_\infty$ between `a : Fin n → ℝ` and its
Diophantine approximation `a' : Fin n → ℤ`. -/
noncomputable def approxSlope {n : ℕ} (a : Fin n → ℝ) (a' : Fin n → ℤ) : ℝ :=
  ‖a‖ / (intLinfNorm a' : ℝ)

/-- Definitional unfolding of `approxSlope`. -/
lemma approxSlope_def {n : ℕ} (a : Fin n → ℝ) (a' : Fin n → ℤ) :
    approxSlope a a' = ‖a‖ / (intLinfNorm a' : ℝ) :=
  rfl

/-- Negation invariance of `approxSlope`. -/
@[simp]
lemma approxSlope_neg {n : ℕ} (a : Fin n → ℝ) (a' : Fin n → ℤ) :
    approxSlope (-a) (-a') = approxSlope a a' := by
  simp [approxSlope_def]

/-- Positivity of `approxSlope a a'` when `IsDiophantineApprox N a a'`. -/
lemma approxSlope_pos {n N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (h : IsDiophantineApprox N a a') : 0 < approxSlope a a' :=
  div_pos (norm_pos_iff.mpr h.ne_zero) (Nat.cast_pos.mpr h.1)

/-- Identity `‖a‖ = approxSlope a a' * intLinfNorm a'` for a Diophantine approximation. -/
lemma norm_eq_approxSlope_mul {n N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (h : IsDiophantineApprox N a a') :
    ‖a‖ = approxSlope a a' * (intLinfNorm a' : ℝ) := by
  have hlpos : (intLinfNorm a' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.1)
  rw [approxSlope_def, div_mul_cancel₀ _ hlpos]

/-- Hyperplane approximation upper bound (Lemma 3.1, part (i)):
if `a'` is a precision-`N` Diophantine approximation of `a`, then for every `x ∈ l1Ball n R`,
`a' · x ≤ b'` implies `a · x ≤ α (b' + R / N)`. -/
theorem dotProduct_le_of_le {n : ℕ} {N R : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (happrox : IsDiophantineApprox N a a') (b' : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ l1Ball n (R : ℝ)) (hle : intToReal a' ⬝ᵥ x ≤ b') :
    a ⬝ᵥ x ≤ approxSlope a a' * (b' + (R : ℝ) / N) := by
  have hN : 1 ≤ N := happrox.one_le_N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hα : 0 < approxSlope a a' := approxSlope_pos happrox
  have hα_inv : ((intLinfNorm a' : ℝ) / ‖a‖) = (approxSlope a a')⁻¹ := by
    rw [approxSlope_def, inv_div]
  have herr_norm : ‖(approxSlope a a')⁻¹ • a - intToReal a'‖ < 1 / (N : ℝ) := by
    rw [← hα_inv]
    exact happrox.2.2.2
  have hx1 : realL1Norm x ≤ (R : ℝ) := mem_l1Ball_iff.mp hx
  have herr_dot : ((approxSlope a a')⁻¹ • a - intToReal a') ⬝ᵥ x ≤ (R : ℝ) / N := by
    calc ((approxSlope a a')⁻¹ • a - intToReal a') ⬝ᵥ x
        ≤ |((approxSlope a a')⁻¹ • a - intToReal a') ⬝ᵥ x| := le_abs_self _
      _ ≤ ‖(approxSlope a a')⁻¹ • a - intToReal a'‖ * realL1Norm x :=
          abs_dotProduct_le_norm_mul_realL1Norm _ x
      _ ≤ (1 / (N : ℝ)) * (R : ℝ) :=
          mul_le_mul (le_of_lt herr_norm) hx1 (realL1Norm_nonneg x) (by positivity)
      _ = (R : ℝ) / N := by ring
  have hexp : ((approxSlope a a')⁻¹ • a - intToReal a') ⬝ᵥ x =
      (approxSlope a a')⁻¹ * (a ⬝ᵥ x) - intToReal a' ⬝ᵥ x := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have hinv_le : (approxSlope a a')⁻¹ * (a ⬝ᵥ x) ≤ b' + (R : ℝ) / N := by
    linarith [hexp, herr_dot, hle]
  calc a ⬝ᵥ x
      = approxSlope a a' * ((approxSlope a a')⁻¹ * (a ⬝ᵥ x)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hα), one_mul]
    _ ≤ approxSlope a a' * (b' + (R : ℝ) / N) :=
        mul_le_mul_of_nonneg_left hinv_le (le_of_lt hα)

/-- Hyperplane approximation lower bound (Lemma 3.1, part (i)):
if `a'` is a precision-`N` Diophantine approximation of `a`, then for every `x ∈ l1Ball n R`,
`b' ≤ a' · x` implies `α (b' - R / N) ≤ a · x`. -/
theorem le_dotProduct_of_le {n : ℕ} {N R : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (happrox : IsDiophantineApprox N a a') (b' : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ l1Ball n (R : ℝ)) (hle : b' ≤ intToReal a' ⬝ᵥ x) :
    approxSlope a a' * (b' - (R : ℝ) / N) ≤ a ⬝ᵥ x := by
  have hnx : -x ∈ l1Ball n (R : ℝ) := by
    rw [mem_l1Ball_iff, realL1Norm_def] at hx ⊢
    simpa [abs_neg] using hx
  have hnle : intToReal a' ⬝ᵥ (-x) ≤ -b' := by
    rw [dotProduct_neg]
    linarith
  have hup := dotProduct_le_of_le happrox (-b') hnx hnle
  rw [dotProduct_neg] at hup
  linarith

/-- Non-$R$-dominating condition between `(a', b')` and `(a, b)`. -/
noncomputable def RNonDom {n : ℕ} (R N : ℕ) (a' : Fin n → ℤ) (b' : ℤ)
    (a : Fin n → ℝ) (b : ℝ) : Prop :=
  let α := approxSlope a a';
  let normA := ‖a‖;
  let normA' := intLinfNorm a';
  -(R : ℝ) * normA - 1 < b ∧ b < (R : ℝ) * normA ∧ b'.natAbs ≤ R * normA' ∧
    (Set.Ioo b (b + 1) ∩
      Set.Icc (α * ((b' : ℝ) - (R : ℝ) / N)) (α * ((b' : ℝ) + (R : ℝ) / N))).Nonempty

/-- $R$-dominating condition between `(a', b')` and `(a, b)`. -/
noncomputable def RDom {n : ℕ} (R N : ℕ) (a' : Fin n → ℤ) (b' : ℤ)
    (a : Fin n → ℝ) (b : ℝ) : Prop :=
  let α := approxSlope a a';
  let normA := ‖a‖;
  let normA' := intLinfNorm a';
  ((-(R : ℝ) * normA - 1 < b ∧ b < (R : ℝ) * normA) ∧
    (-(R * normA' : ℤ) ≤ b' ∧ b' ≤ (R * normA' : ℤ) - 1) ∧
    Set.Ioo b (b + 1) ⊆
      Set.Ioo (α * ((b' : ℝ) + (R : ℝ) / N)) (α * ((b' : ℝ) + 1 - (R : ℝ) / N))) ∨
  ((R : ℝ) * normA ≤ b ∧ b' = (R * normA' : ℤ)) ∨
  (b + 1 ≤ -(R : ℝ) * normA ∧ b' = -(R * normA' : ℤ) - 1)

/-- Endpoint characterization of `RDom`. -/
lemma rDom_iff {n : ℕ} (R N : ℕ) (a' : Fin n → ℤ) (b' : ℤ) (a : Fin n → ℝ) (b : ℝ) :
    RDom R N a' b' a b ↔
      ((-(R : ℝ) * ‖a‖ - 1 < b ∧ b < (R : ℝ) * ‖a‖) ∧
        (-(R * intLinfNorm a' : ℤ) ≤ b' ∧ b' ≤ (R * intLinfNorm a' : ℤ) - 1) ∧
        approxSlope a a' * ((b' : ℝ) + (R : ℝ) / N) ≤ b ∧
        b + 1 ≤ approxSlope a a' * ((b' : ℝ) + 1 - (R : ℝ) / N)) ∨
      ((R : ℝ) * ‖a‖ ≤ b ∧ b' = (R * intLinfNorm a' : ℤ)) ∨
      (b + 1 ≤ -(R : ℝ) * ‖a‖ ∧ b' = -(R * intLinfNorm a' : ℤ) - 1) := by
  simp only [RDom, Set.Ioo_subset_Ioo_iff (by linarith : b < b + 1)]

/-- Magnitude bound for the integer right-hand side `b'` in `RDom`. -/
lemma rDom_natAbs_le {n : ℕ} {R N : ℕ} {a' : Fin n → ℤ} {b' : ℤ}
    {a : Fin n → ℝ} {b : ℝ} (hdom : RDom R N a' b' a b) :
    b'.natAbs ≤ R * intLinfNorm a' + 1 := by
  rw [rDom_iff] at hdom
  rcases hdom with ⟨_, ⟨h1, h2⟩, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-- Canonical choice of integer right-hand side `b'` for hyperplane approximation. -/
noncomputable def approxRHS {n : ℕ} (R N : ℕ) (a' : Fin n → ℤ) (a : Fin n → ℝ) (b : ℝ) : ℤ :=
  let _ := Classical.propDecidable
  if h : ∃ b' : ℤ, RDom R N a' b' a b ∨ RNonDom R N a' b' a b then Classical.choose h else 0

private lemma Ioo_disjoint_Icc_cases {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ < b₁) (h2 : a₂ ≤ b₂)
    (hdisj : ¬ (Set.Ioo a₁ b₁ ∩ Set.Icc a₂ b₂).Nonempty) :
    b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le h2 with rfl | h2lt
  · exact hdisj ⟨a₂, ⟨h.2, h.1⟩, le_rfl, le_rfl⟩
  · have hlt : max a₁ a₂ < min b₁ b₂ := lt_min (max_lt h1 h.1) (max_lt h.2 h2lt)
    refine hdisj ⟨(max a₁ a₂ + min b₁ b₂) / 2, ?_, ?_⟩
    · constructor <;> linarith [le_max_left a₁ a₂, min_le_left b₁ b₂]
    · constructor <;> linarith [le_max_right a₁ a₂, min_le_right b₁ b₂]

/-- Mutual exclusivity of `RDom` and `RNonDom`. -/
theorem rDom_disjoint_rNonDom {n : ℕ} {R N : ℕ} {a' : Fin n → ℤ} {a : Fin n → ℝ}
    (hRN : 4 * R < N) (hα : 2 ≤ approxSlope a a') (b : ℝ) (b₁ b₂ : ℤ) :
    ¬ (RDom R N a' b₁ a b ∧ RNonDom R N a' b₂ a b) := by
  rintro ⟨hdom, hnondom⟩
  rw [rDom_iff] at hdom
  rcases hnondom with ⟨hblo, hbhi, _, y, ⟨hy1, hy2⟩, ⟨hy3, hy4⟩⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h4R : (4 : ℝ) * R < N := by exact_mod_cast hRN
  have hε : (R : ℝ) / N < 1 / 4 := by
    rw [div_lt_iff₀ hNpos]
    linarith
  have hαpos : 0 < approxSlope a a' := by linarith
  rcases hdom with ⟨_, _, hL, hU⟩ | ⟨hge, _⟩ | ⟨hle, _⟩
  · have hlt1 : approxSlope a a' * ((b₁ : ℝ) + (R : ℝ) / N) <
        approxSlope a a' * ((b₂ : ℝ) + (R : ℝ) / N) := by linarith
    have hlt2 : (b₁ : ℝ) + (R : ℝ) / N < (b₂ : ℝ) + (R : ℝ) / N :=
      lt_of_mul_lt_mul_left hlt1 (le_of_lt hαpos)
    have hb12 : b₁ + 1 ≤ b₂ := by exact_mod_cast (by linarith : (b₁ : ℝ) < (b₂ : ℝ))
    have h12_real : (b₁ : ℝ) + 1 - (R : ℝ) / N ≤ (b₂ : ℝ) - (R : ℝ) / N := by
      have : (b₁ : ℝ) + 1 ≤ (b₂ : ℝ) := by exact_mod_cast hb12
      linarith
    have hmul : approxSlope a a' * ((b₁ : ℝ) + 1 - (R : ℝ) / N) ≤
        approxSlope a a' * ((b₂ : ℝ) - (R : ℝ) / N) :=
      mul_le_mul_of_nonneg_left h12_real (le_of_lt hαpos)
    linarith
  · linarith
  · linarith

/-- Uniqueness of `b'` in `RDom`. -/
theorem rDom_unique {n : ℕ} {R N : ℕ} {a' : Fin n → ℤ} {a : Fin n → ℝ}
    (hN : 1 ≤ N) (hα : 2 ≤ approxSlope a a') (b : ℝ) {b₁ b₂ : ℤ}
    (h1 : RDom R N a' b₁ a b) (h2 : RDom R N a' b₂ a b) :
    b₁ = b₂ := by
  rw [rDom_iff] at h1 h2
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε0 : 0 ≤ (R : ℝ) / N := div_nonneg (Nat.cast_nonneg R) (le_of_lt hNpos)
  have hαpos : 0 < approxSlope a a' := by linarith
  rcases h1 with ⟨⟨h1lo, h1hi⟩, _, h1L, h1U⟩ | ⟨h1ge, rfl⟩ | ⟨h1le, rfl⟩ <;>
    rcases h2 with ⟨⟨h2lo, h2hi⟩, _, h2L, h2U⟩ | ⟨h2ge, rfl⟩ | ⟨h2le, rfl⟩
  · rcases lt_trichotomy b₁ b₂ with hlt | rfl | hlt
    · have hb12 : (b₁ : ℝ) + 1 ≤ (b₂ : ℝ) := by exact_mod_cast (by omega : b₁ + 1 ≤ b₂)
      have hmid : (b₁ : ℝ) + 1 - (R : ℝ) / N ≤ (b₂ : ℝ) + (R : ℝ) / N := by linarith
      have hmul : approxSlope a a' * ((b₁ : ℝ) + 1 - (R : ℝ) / N) ≤
          approxSlope a a' * ((b₂ : ℝ) + (R : ℝ) / N) :=
        mul_le_mul_of_nonneg_left hmid (le_of_lt hαpos)
      linarith
    · rfl
    · have hb21 : (b₂ : ℝ) + 1 ≤ (b₁ : ℝ) := by exact_mod_cast (by omega : b₂ + 1 ≤ b₁)
      have hmid : (b₂ : ℝ) + 1 - (R : ℝ) / N ≤ (b₁ : ℝ) + (R : ℝ) / N := by linarith
      have hmul : approxSlope a a' * ((b₂ : ℝ) + 1 - (R : ℝ) / N) ≤
          approxSlope a a' * ((b₁ : ℝ) + (R : ℝ) / N) :=
        mul_le_mul_of_nonneg_left hmid (le_of_lt hαpos)
      linarith
  · linarith
  · linarith
  · linarith
  · rfl
  · have hnn : 0 ≤ (R : ℝ) * ‖a‖ := mul_nonneg (Nat.cast_nonneg R) (norm_nonneg a)
    linarith
  · linarith
  · have hnn : 0 ≤ (R : ℝ) * ‖a‖ := mul_nonneg (Nat.cast_nonneg R) (norm_nonneg a)
    linarith
  · rfl

/-- Uniqueness of `b'` in `RNonDom`. -/
theorem rNonDom_unique {n : ℕ} {R N : ℕ} {a' : Fin n → ℤ} {a : Fin n → ℝ}
    (hRN : 4 * R < N) (hα : 2 ≤ approxSlope a a') (b : ℝ) {b₁ b₂ : ℤ}
    (h1 : RNonDom R N a' b₁ a b) (h2 : RNonDom R N a' b₂ a b) :
    b₁ = b₂ := by
  rcases h1 with ⟨_, _, _, y₁, ⟨hy₁lo, hy₁hi⟩, ⟨hy₁L, hy₁R⟩⟩
  rcases h2 with ⟨_, _, _, y₂, ⟨hy₂lo, hy₂hi⟩, ⟨hy₂L, hy₂R⟩⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h4R : (4 : ℝ) * R < N := by exact_mod_cast hRN
  have hε : (R : ℝ) / N < 1 / 4 := by
    rw [div_lt_iff₀ hNpos]
    linarith
  have hgap : 1 < approxSlope a a' * (1 - 2 * ((R : ℝ) / N)) := by
    nlinarith
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hlt
  · have hb12 : (b₁ : ℝ) + 1 ≤ (b₂ : ℝ) := by exact_mod_cast (by omega : b₁ + 1 ≤ b₂)
    have hdiff : approxSlope a a' * ((b₂ : ℝ) - (R : ℝ) / N) -
        approxSlope a a' * ((b₁ : ℝ) + (R : ℝ) / N) =
        approxSlope a a' * ((b₂ : ℝ) - (b₁ : ℝ) - 2 * ((R : ℝ) / N)) := by ring
    have hge : approxSlope a a' * (1 - 2 * ((R : ℝ) / N)) ≤
        approxSlope a a' * ((b₂ : ℝ) - (b₁ : ℝ) - 2 * ((R : ℝ) / N)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · rfl
  · have hb21 : (b₂ : ℝ) + 1 ≤ (b₁ : ℝ) := by exact_mod_cast (by omega : b₂ + 1 ≤ b₁)
    have hdiff : approxSlope a a' * ((b₁ : ℝ) - (R : ℝ) / N) -
        approxSlope a a' * ((b₂ : ℝ) + (R : ℝ) / N) =
        approxSlope a a' * ((b₁ : ℝ) - (b₂ : ℝ) - 2 * ((R : ℝ) / N)) := by ring
    have hge : approxSlope a a' * (1 - 2 * ((R : ℝ) / N)) ≤
        approxSlope a a' * ((b₁ : ℝ) - (b₂ : ℝ) - 2 * ((R : ℝ) / N)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-- Existence, case classification, and uniqueness for `approxRHS` (Lemma 3.1, part (ii)). -/
theorem approxRHS_spec {n : ℕ} {R N : ℕ} {a' : Fin n → ℤ} {a : Fin n → ℝ}
    (hN : 1 ≤ N) (hRN : 4 * R < N) (hα : 2 ≤ approxSlope a a')
    (happrox : IsDiophantineApprox N a a') (b : ℝ) :
    let b' := approxRHS R N a' a b
    (RDom R N a' b' a b ∨ RNonDom R N a' b' a b) ∧
      (∀ b₁, RDom R N a' b₁ a b → b₁ = b') ∧
      (∀ b₂, RNonDom R N a' b₂ a b → b₂ = b') := by
  have hex : ∃ b' : ℤ, RDom R N a' b' a b ∨ RNonDom R N a' b' a b := by
    set α := approxSlope a a'
    set normA := ‖a‖
    set normA' := intLinfNorm a'
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hε0 : 0 ≤ (R : ℝ) / N := div_nonneg (Nat.cast_nonneg R) (le_of_lt hNpos)
    have h4R : (4 : ℝ) * R < N := by exact_mod_cast hRN
    have hε : (R : ℝ) / N < 1 / 4 := by
      rw [div_lt_iff₀ hNpos]
      linarith
    have hαpos : 0 < α := by linarith
    have hnorm_eq : normA = α * (normA' : ℝ) := norm_eq_approxSlope_mul happrox
    rcases le_or_gt ((R : ℝ) * normA) b with hge | hlt_hi
    · exact ⟨(R * normA' : ℤ), Or.inl (Or.inr (Or.inl ⟨hge, rfl⟩))⟩
    · rcases le_or_gt (b + 1) (-(R : ℝ) * normA) with hle | hlt_lo
      · exact ⟨-(R * normA' : ℤ) - 1, Or.inl (Or.inr (Or.inr ⟨hle, rfl⟩))⟩
      · have hband : -(R : ℝ) * normA - 1 < b ∧ b < (R : ℝ) * normA :=
          ⟨by linarith, hlt_hi⟩
        by_cases hhit : ∃ k : ℤ,
            (Set.Ioo b (b + 1) ∩
              Set.Icc (α * ((k : ℝ) - (R : ℝ) / N)) (α * ((k : ℝ) + (R : ℝ) / N))).Nonempty
        · obtain ⟨k, y, ⟨hylo, hyhi⟩, ⟨hyL, hyR⟩⟩ := hhit
          have h1mε : 1 < α * (1 - (R : ℝ) / N) := by nlinarith
          have hk_le : k ≤ (R * normA' : ℤ) := by
            by_contra hkgt
            have hk1 : ((R * normA' : ℤ) : ℝ) + 1 ≤ (k : ℝ) := by
              exact_mod_cast (by omega : (R * normA' : ℤ) + 1 ≤ k)
            have hleft : (R : ℝ) * normA + α * (1 - (R : ℝ) / N) ≤
                α * ((k : ℝ) - (R : ℝ) / N) := by
              rw [hnorm_eq]
              have hmul : α * (((R * normA' : ℤ) : ℝ) + 1 - (R : ℝ) / N) ≤
                  α * ((k : ℝ) - (R : ℝ) / N) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hαpos)
              have hrw : α * (((R * normA' : ℤ) : ℝ) + 1 - (R : ℝ) / N) =
                  (R : ℝ) * (α * (normA' : ℝ)) + α * (1 - (R : ℝ) / N) := by
                push_cast; ring
              linarith
            linarith
          have hk_ge : -(R * normA' : ℤ) ≤ k := by
            by_contra hklt
            have hk1 : (k : ℝ) ≤ -((R * normA' : ℤ) : ℝ) - 1 := by
              exact_mod_cast (by omega : k ≤ -(R * normA' : ℤ) - 1)
            have hright : α * ((k : ℝ) + (R : ℝ) / N) ≤
                -(R : ℝ) * normA - α * (1 - (R : ℝ) / N) := by
              rw [hnorm_eq]
              have hmul : α * ((k : ℝ) + (R : ℝ) / N) ≤
                  α * (-((R * normA' : ℤ) : ℝ) - 1 + (R : ℝ) / N) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hαpos)
              have hrw : α * (-((R * normA' : ℤ) : ℝ) - 1 + (R : ℝ) / N) =
                  -(R : ℝ) * (α * (normA' : ℝ)) - α * (1 - (R : ℝ) / N) := by
                push_cast; ring
              linarith
            linarith
          have hnatAbs : k.natAbs ≤ R * normA' := by omega
          exact ⟨k, Or.inr ⟨hband.1, hband.2, hnatAbs, y, ⟨hylo, hyhi⟩, ⟨hyL, hyR⟩⟩⟩
        · simp only [not_exists] at hhit
          set M' : ℤ := (R * normA' : ℤ)
          have hIcc_le : ∀ k : ℤ,
              α * ((k : ℝ) - (R : ℝ) / N) ≤ α * ((k : ℝ) + (R : ℝ) / N) := fun k ↦
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hαpos)
          have hleft_M' : α * ((-M' : ℝ) + (R : ℝ) / N) ≤ b := by
            have hcases := Ioo_disjoint_Icc_cases (by linarith : b < b + 1) (hIcc_le (-M'))
              (hhit (-M'))
            rcases hcases with hbad | hok
            · have h1 : α * (((-M' : ℤ) : ℝ) - (R : ℝ) / N) =
                  -(R : ℝ) * normA - α * ((R : ℝ) / N) := by
                rw [hnorm_eq]; push_cast [M']; ring
              have h2 : 0 ≤ α * ((R : ℝ) / N) := mul_nonneg (le_of_lt hαpos) hε0
              linarith
            · push_cast at hok
              exact hok
          have hright_M' : b + 1 ≤ α * ((M' : ℝ) - (R : ℝ) / N) := by
            have hcases := Ioo_disjoint_Icc_cases (by linarith : b < b + 1) (hIcc_le M')
              (hhit M')
            rcases hcases with hok | hbad
            · exact hok
            · have h1 : α * ((M' : ℝ) + (R : ℝ) / N) = (R : ℝ) * normA + α * ((R : ℝ) / N) := by
                rw [hnorm_eq]; push_cast [M']; ring
              have h2 : 0 ≤ α * ((R : ℝ) / N) := mul_nonneg (le_of_lt hαpos) hε0
              linarith
          have hM'_pos : -M' < M' := by
            have hlt_real : α * ((-M' : ℝ) + (R : ℝ) / N) < α * ((M' : ℝ) - (R : ℝ) / N) := by
              linarith
            have hlt_in : (-M' : ℝ) + (R : ℝ) / N < (M' : ℝ) - (R : ℝ) / N :=
              lt_of_mul_lt_mul_left hlt_real (le_of_lt hαpos)
            exact_mod_cast (by linarith : (-M' : ℝ) < (M' : ℝ))
          let _ := Classical.propDecidable
          let T : Finset ℤ := (Finset.Icc (-M') M').filter
            (fun k ↦ α * ((k : ℝ) + (R : ℝ) / N) ≤ b)
          have hT_ne : T.Nonempty := ⟨-M', Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hM'_pos⟩, by simpa using hleft_M'⟩⟩
          obtain ⟨k, hk_mem, hk_max⟩ : ∃ k ∈ T, ∀ m ∈ T, m ≤ k :=
            ⟨T.max' hT_ne, T.max'_mem hT_ne, fun m hm ↦ T.le_max' m hm⟩
          rw [Finset.mem_filter] at hk_mem
          have hk_Icc := Finset.mem_Icc.mp hk_mem.1
          have hk_ge : -M' ≤ k := hk_Icc.1
          have hk_le_M' : k ≤ M' := hk_Icc.2
          have hk_ne_M' : k ≠ M' := by
            rintro rfl
            have h1 : α * ((M' : ℝ) + (R : ℝ) / N) = (R : ℝ) * normA + α * ((R : ℝ) / N) := by
              rw [hnorm_eq]; push_cast [M']; ring
            have h2 : 0 ≤ α * ((R : ℝ) / N) := mul_nonneg (le_of_lt hαpos) hε0
            linarith [hk_mem.2]
          have hk_le : k ≤ M' - 1 := Int.le_sub_one_of_lt (lt_of_le_of_ne hk_le_M' hk_ne_M')
          have hk1_gt : b < α * (((k + 1 : ℤ) : ℝ) + (R : ℝ) / N) := by
            by_contra hle
            push Not at hle
            have hk1_mem : k + 1 ∈ T := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Int.le_add_one hk_ge, Int.add_one_le_of_lt
                (lt_of_le_of_ne hk_le_M' hk_ne_M')⟩, hle⟩
            exact not_lt_of_ge (hk_max (k + 1) hk1_mem) (Int.lt_succ k)
          have hk1_right : b + 1 ≤ α * ((k : ℝ) + 1 - (R : ℝ) / N) := by
            have hcases := Ioo_disjoint_Icc_cases (by linarith : b < b + 1) (hIcc_le (k + 1))
              (hhit (k + 1))
            rcases hcases with hok | hbad
            · push_cast at hok
              exact hok
            · linarith
          refine ⟨k, Or.inl (Or.inl ⟨hband, ⟨hk_ge, hk_le⟩, ?_⟩)⟩
          rw [Set.Ioo_subset_Ioo_iff (by linarith : b < b + 1)]
          exact ⟨hk_mem.2, hk1_right⟩
  let _ := Classical.propDecidable
  set b' := approxRHS R N a' a b
  have hb' : RDom R N a' b' a b ∨ RNonDom R N a' b' a b := by
    simpa [b', approxRHS, hex] using Classical.choose_spec hex
  refine ⟨hb', ?_, ?_⟩
  · intro b₁ hb₁
    rcases hb' with hb'dom | hb'nondom
    · exact rDom_unique hN hα b hb₁ hb'dom
    · exact False.elim (rDom_disjoint_rNonDom hRN hα b b₁ b' ⟨hb₁, hb'nondom⟩)
  · intro b₂ hb₂
    rcases hb' with hb'dom | hb'nondom
    · exact False.elim (rDom_disjoint_rNonDom hRN hα b b' b₂ ⟨hb'dom, hb₂⟩)
    · exact rNonDom_unique hRN hα b hb₂ hb'nondom

/-- Soundness implications of the $R$-dominating case (Lemma 3.1, part (ii)). -/
theorem rDom_implications {n : ℕ} {R N : ℕ} {a' : Fin n → ℤ} {b' : ℤ}
    {a : Fin n → ℝ} {b : ℝ} (happrox : IsDiophantineApprox N a a')
    (hdom : RDom R N a' b' a b) {x : Fin n → ℝ} (hx : x ∈ l1Ball n (R : ℝ)) :
    (intToReal a' ⬝ᵥ x ≤ (b' : ℝ) → a ⬝ᵥ x ≤ b) ∧
      (((b' + 1 : ℤ) : ℝ) ≤ intToReal a' ⬝ᵥ x → b + 1 ≤ a ⬝ᵥ x) := by
  rw [rDom_iff] at hdom
  have hx1 : realL1Norm x ≤ (R : ℝ) := mem_l1Ball_iff.mp hx
  rcases hdom with ⟨_, _, hL, hU⟩ | ⟨hge, rfl⟩ | ⟨hle, rfl⟩
  · refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · exact le_trans (dotProduct_le_of_le happrox (b' : ℝ) hx h1) hL
    · push_cast at h2
      exact le_trans hU (le_dotProduct_of_le happrox ((b' : ℝ) + 1) hx h2)
  · refine ⟨fun _ ↦ ?_, fun h2 ↦ ?_⟩
    · calc a ⬝ᵥ x
          ≤ |a ⬝ᵥ x| := le_abs_self _
        _ ≤ ‖a‖ * realL1Norm x := abs_dotProduct_le_norm_mul_realL1Norm a x
        _ ≤ ‖a‖ * (R : ℝ) := mul_le_mul_of_nonneg_left hx1 (norm_nonneg a)
        _ = (R : ℝ) * ‖a‖ := mul_comm _ _
        _ ≤ b := hge
    · have hle_dot : intToReal a' ⬝ᵥ x ≤ ((R * intLinfNorm a' : ℤ) : ℝ) := by
        calc intToReal a' ⬝ᵥ x
            ≤ |intToReal a' ⬝ᵥ x| := le_abs_self _
          _ ≤ (intLinfNorm a' : ℝ) * realL1Norm x := abs_intToReal_dotProduct_le a' x
          _ ≤ (intLinfNorm a' : ℝ) * (R : ℝ) :=
              mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg _)
          _ = ((R * intLinfNorm a' : ℤ) : ℝ) := by push_cast; ring
      push_cast at hle_dot h2
      linarith
  · refine ⟨fun h1 ↦ ?_, fun _ ↦ ?_⟩
    · have hge_dot : -((R * intLinfNorm a' : ℤ) : ℝ) ≤ intToReal a' ⬝ᵥ x := by
        have habs : |intToReal a' ⬝ᵥ x| ≤ ((R * intLinfNorm a' : ℤ) : ℝ) := by
          calc |intToReal a' ⬝ᵥ x|
              ≤ (intLinfNorm a' : ℝ) * realL1Norm x := abs_intToReal_dotProduct_le a' x
            _ ≤ (intLinfNorm a' : ℝ) * (R : ℝ) :=
                mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg _)
            _ = ((R * intLinfNorm a' : ℤ) : ℝ) := by push_cast; ring
        exact (abs_le.mp habs).1
      push_cast at hge_dot h1
      linarith
    · have habs : |a ⬝ᵥ x| ≤ (R : ℝ) * ‖a‖ := by
        calc |a ⬝ᵥ x|
            ≤ ‖a‖ * realL1Norm x := abs_dotProduct_le_norm_mul_realL1Norm a x
          _ ≤ ‖a‖ * (R : ℝ) := mul_le_mul_of_nonneg_left hx1 (norm_nonneg a)
          _ = (R : ℝ) * ‖a‖ := mul_comm _ _
      linarith [(abs_le.mp habs).1]

/-- Flip symmetry for `RNonDom` (Remark 3.2). -/
theorem rNonDom_neg {n : ℕ} {R N : ℕ} {a' : Fin n → ℤ} {b' : ℤ}
    {a : Fin n → ℝ} {b : ℝ} (hnondom : RNonDom R N a' b' a b) :
    RNonDom R N (-a') (-b') (-a) (-b - 1) := by
  rcases hnondom with ⟨h1, h2, h3, y, ⟨hy1, hy2⟩, ⟨hy3, hy4⟩⟩
  refine ⟨by simpa using (by linarith : -(R : ℝ) * ‖a‖ - 1 < -b - 1),
    by simpa using (by linarith : -b - 1 < (R : ℝ) * ‖a‖),
    by simpa using h3, -y, ⟨by linarith, by linarith⟩, ?_⟩
  simp only [approxSlope_neg, Int.cast_neg]
  constructor <;> linarith

/-- Flip symmetry for `RDom` (Remark 3.2). -/
theorem rDom_neg {n : ℕ} {R N : ℕ} {a' : Fin n → ℤ} {b' : ℤ}
    {a : Fin n → ℝ} {b : ℝ} (hdom : RDom R N a' b' a b) :
    RDom R N (-a') (-b' - 1) (-a) (-b - 1) := by
  rw [rDom_iff] at hdom ⊢
  simp only [norm_neg, intLinfNorm_neg, approxSlope_neg]
  rcases hdom with ⟨⟨hlo, hhi⟩, ⟨hb1, hb2⟩, hL, hU⟩ | ⟨hge, rfl⟩ | ⟨hle, rfl⟩
  · refine Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
    · have hrw : approxSlope a a' * (((-b' - 1 : ℤ) : ℝ) + (R : ℝ) / N) =
          -(approxSlope a a' * ((b' : ℝ) + 1 - (R : ℝ) / N)) := by
        push_cast; ring
      linarith
    · have hrw : approxSlope a a' * (((-b' - 1 : ℤ) : ℝ) + 1 - (R : ℝ) / N) =
          -(approxSlope a a' * ((b' : ℝ) + (R : ℝ) / N)) := by
        push_cast; ring
      linarith
  · exact Or.inr (Or.inr ⟨by linarith, by omega⟩)
  · exact Or.inr (Or.inl ⟨by linarith, by omega⟩)

/-- Flip symmetry of `approxRHS` under the hypotheses of Lemma 3.1 part (ii). -/
theorem approxRHS_neg {n : ℕ} {R N : ℕ} {a' : Fin n → ℤ} {a : Fin n → ℝ}
    (hN : 1 ≤ N) (hRN : 4 * R < N) (hα : 2 ≤ approxSlope a a')
    (happrox : IsDiophantineApprox N a a') (b : ℝ) :
    (RNonDom R N a' (approxRHS R N a' a b) a b →
      approxRHS R N (-a') (-a) (-b - 1) = -approxRHS R N a' a b) ∧
    (RDom R N a' (approxRHS R N a' a b) a b →
      approxRHS R N (-a') (-a) (-b - 1) = -approxRHS R N a' a b - 1) := by
  have hα_neg : 2 ≤ approxSlope (-a) (-a') := by simpa using hα
  have happrox_neg : IsDiophantineApprox N (-a) (-a') := isDiophantineApprox_neg happrox
  obtain ⟨_, huniqDom, huniqNonDom⟩ :=
    approxRHS_spec hN hRN hα_neg happrox_neg (-b - 1)
  refine ⟨fun hnondom ↦ ?_, fun hdom ↦ ?_⟩
  · exact (huniqNonDom (-approxRHS R N a' a b) (rNonDom_neg hnondom)).symm
  · exact (huniqDom (-approxRHS R N a' a b - 1) (rDom_neg hdom)).symm

end HyperplaneApprox

end Papers.arxiv_2006_04124
