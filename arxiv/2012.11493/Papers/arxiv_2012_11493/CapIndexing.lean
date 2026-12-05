module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Snowball, Sheehan Olver, "Sparse
   spectral methods for partial differential equations on spherical caps", arXiv:2012.11493,
   https://arxiv.org/abs/2012.11493. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spherical-Cap Basis Indexing and Banded-Block-Banded Matrix Predicates

This module defines the canonical index set `CapIdx` for the spherical-cap orthogonal polynomial
basis $\{Q_{n, k, i}^{(a)}\}$ ($0 \le k \le n$, $i \in \{0, \min(1, k)\}$), the two ordering
equivalences used in the paper — degree-grouped ordering (`degIdxEquiv`, Section 2.2) and
Fourier-mode-grouped ordering (`modeIdxEquiv`, Section 3) — and the banded-block-banded matrix
predicates (repaired from the reversed inequality in Section 2.2).

## Main declarations

* `Papers.«arxiv-2012.11493».CapIdx` and `Papers.«arxiv-2012.11493».CapIdxLE`: valid basis triples
  $(n, k, i)$ with $k \le n$ and $k = 0 \implies i = 0$, together with the cardinality identity
  `card_capIdxLE : Fintype.card (CapIdxLE N) = (N + 1) ^ 2`.
* `Papers.«arxiv-2012.11493».degIdxEquiv`: bijection between degree-$n$ basis indices and
  `Fin (2 * n + 1)` matching $\mathbb{Q}_n^{(a)}$.
* `Papers.«arxiv-2012.11493».modeBlockSize` and `Papers.«arxiv-2012.11493».modeIdxEquiv`:
  Fourier-mode block sizes ($N + 1$ for $k = 0$, $2(N - k + 1)$ for $1 \le k \le N$) and
  bijections matching $\tilde{\mathbb{Q}}_{N, k}^{(a)}$.
* `Papers.«arxiv-2012.11493».HasBandwidth`, `Papers.«arxiv-2012.11493».HasBlockBandwidth`,
  `Papers.«arxiv-2012.11493».HasSubBlockBandwidth`,
  `Papers.«arxiv-2012.11493».IsBandedBlockBanded`, and
  `Papers.«arxiv-2012.11493».IsBlockDiagonal`: bandwidth predicates and composition bounds
  (`hasBandwidth_mul`, `hasBandwidth_add`, `hasBandwidth_smul`).

## Source correspondence

`spherical-caps.tex` (`arXiv:2012.11493`):
* Section 1 & Section 2.2 (lines 54, 276–294): `CapIdx`, `CapIdxLE`, `degIdxEquiv`.
* Section 2.2 (lines 314–316, repaired): `HasBandwidth`, `HasBlockBandwidth`,
  `HasSubBlockBandwidth`, `IsBandedBlockBanded`, `IsBlockDiagonal`.
* Section 3 (lines 540–561, `\label{eqn:OPdefNka}`, `\label{eqn:OPdefN0a}`,
  `\label{eqn:OPdefNa}`): `modeBlockSize`, `modeIdxEquiv`.

## Formalization notes

The definition of block-bandwidths `(L, U)` at `spherical-caps.tex:314-316` writes `$A_{i, j} = 0$
for $-L \le j - i \le U$` instead of vanishing outside `[-L, U]`; here `HasBlockBandwidth` and
`HasBandwidth` formalize the intended mathematical condition `A_{i, j} ≠ 0 → -L ≤ j - i ≤ U` (a
counterexample to the literal reversed condition is proved in `Errata.lean`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2012_11493

/-! ### Valid spherical-cap basis indices -/

/-- A valid index triple `(n, k, i)` for the spherical-cap orthogonal polynomials
$Q_{n, k, i}^{(a)}$: total degree `n`, Fourier mode `k ≤ n`, and parity `i : Fin 2` with
`i = 0` when `k = 0`. -/
@[ext]
structure CapIdx where
  /-- Total polynomial degree $n$. -/
  n : ℕ
  /-- Azimuthal Fourier mode $k \le n$. -/
  k : ℕ
  /-- Trigonometric parity $i \in \{0, 1\}$ ($\cos$ for $0$, $\sin$ for $1$). -/
  i : Fin 2
  /-- Mode bound $k \le n$. -/
  hk : k ≤ n
  /-- For $k = 0$, only the constant mode $i = 0$ is present. -/
  hi : k = 0 → i = 0
  deriving DecidableEq

/-- Basis indices of total degree at most `N`. -/
def CapIdxLE (N : ℕ) : Type :=
  {idx : CapIdx // idx.n ≤ N}

/-- Basis indices of exact total degree `n`. -/
def CapIdxEq (n : ℕ) : Type :=
  {idx : CapIdx // idx.n = n}

/-! ### Degree-grouped ordering (`degIdxEquiv`, Section 2.2) -/

/-- Forward map from degree-$n$ basis indices to `Fin (2 * n + 1)`:
`(n, 0, 0) ↦ 0`, `(n, k, 0) ↦ 2k - 1`, `(n, k, 1) ↦ 2k` for `1 ≤ k ≤ n`. -/
def degIdxToFin (n : ℕ) (idx : CapIdxEq n) : Fin (2 * n + 1) :=
  if hk0 : idx.1.k = 0 then
    ⟨0, by omega⟩
  else
    ⟨2 * idx.1.k - 1 + idx.1.i.1, by
      have hkn : idx.1.k ≤ n := by have := idx.2; have := idx.1.hk; omega
      have hi : idx.1.i.1 ≤ 1 := Nat.le_of_lt_succ idx.1.i.2
      omega⟩

/-- Inverse map from `Fin (2 * n + 1)` to degree-$n$ basis indices. -/
def finToDegIdx (n : ℕ) (p : Fin (2 * n + 1)) : CapIdxEq n :=
  if hp0 : p.1 = 0 then
    ⟨⟨n, 0, 0, Nat.zero_le n, fun _ ↦ rfl⟩, rfl⟩
  else
    ⟨⟨n, (p.1 + 1) / 2, ⟨(p.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩, by omega,
      fun hk0 ↦ by omega⟩, rfl⟩

/-- Degree-grouped ordering equivalence between degree-$n$ basis indices and `Fin (2 * n + 1)`. -/
def degIdxEquiv (n : ℕ) : CapIdxEq n ≃ Fin (2 * n + 1) where
  toFun := degIdxToFin n
  invFun := finToDegIdx n
  left_inv idx := by
    rcases idx with ⟨⟨n', k, ⟨i, hi2⟩, hk, hi0⟩, hn'⟩
    dsimp only at hn'
    subst hn'
    apply Subtype.ext
    ext
    · exact (finToDegIdx n' _).2
    · simp only [degIdxToFin, finToDegIdx]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hpos : 2 * k - 1 + i ≠ 0 := by omega
        simp only [hk0, ↓reduceDIte, hpos]
        omega
    · simp only [degIdxToFin, finToDegIdx]
      by_cases hk0 : k = 0
      · subst hk0
        have hi : (⟨i, hi2⟩ : Fin 2) = 0 := hi0 rfl
        have hi' : i = 0 := congrArg Fin.val hi
        subst hi'
        simp
      · have hpos : 2 * k - 1 + i ≠ 0 := by omega
        simp only [hk0, ↓reduceDIte, hpos]
        omega
  right_inv p := by
    rcases p with ⟨p, hp⟩
    ext
    simp only [degIdxToFin, finToDegIdx]
    by_cases hp0 : p = 0
    · subst hp0; simp
    · have hk0 : (p + 1) / 2 ≠ 0 := by omega
      simp only [hp0, ↓reduceDIte, hk0]
      omega

theorem degIdxEquiv_apply_zero (n : ℕ) :
    degIdxEquiv n ⟨⟨n, 0, 0, Nat.zero_le n, fun _ ↦ rfl⟩, rfl⟩ = ⟨0, by omega⟩ := by
  simp [degIdxEquiv, degIdxToFin]

theorem degIdxEquiv_apply_pos (n k : ℕ) (i : Fin 2) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (degIdxEquiv n ⟨⟨n, k, i, hkn, fun h ↦ by omega⟩, rfl⟩).1 = 2 * k - 1 + i.1 := by
  have hk0 : k ≠ 0 := by omega
  simp [degIdxEquiv, degIdxToFin, hk0]

instance instDecidableEqCapIdxEq (n : ℕ) : DecidableEq (CapIdxEq n) :=
  Subtype.instDecidableEq

instance instDecidableEqCapIdxLE (N : ℕ) : DecidableEq (CapIdxLE N) :=
  Subtype.instDecidableEq

instance instFintypeCapIdxEq (n : ℕ) : Fintype (CapIdxEq n) :=
  Fintype.ofEquiv (Fin (2 * n + 1)) (degIdxEquiv n).symm

/-- Decomposition of `CapIdxLE N` into degree slices `Σ n : Fin (N + 1), CapIdxEq n.1`. -/
def capIdxLEEquivSigma (N : ℕ) : CapIdxLE N ≃ Σ n : Fin (N + 1), CapIdxEq n.1 where
  toFun idx := ⟨⟨idx.1.n, Nat.lt_succ_of_le idx.2⟩, ⟨idx.1, rfl⟩⟩
  invFun s := ⟨s.2.1, by have := s.1.2; have := s.2.2; omega⟩
  left_inv idx := by rcases idx with ⟨idx, h⟩; rfl
  right_inv s := by
    rcases s with ⟨⟨n, hn⟩, ⟨idx, h⟩⟩
    have h' : idx.n = n := h
    subst h'
    rfl

instance instFintypeCapIdxLE (N : ℕ) : Fintype (CapIdxLE N) :=
  Fintype.ofEquiv (Σ n : Fin (N + 1), CapIdxEq n.1) (capIdxLEEquivSigma N).symm

theorem card_capIdxEq (n : ℕ) : Fintype.card (CapIdxEq n) = 2 * n + 1 := by
  rw [Fintype.card_congr (degIdxEquiv n), Fintype.card_fin]

/-- There are exactly $(N + 1)^2$ spherical-cap orthogonal polynomials of total degree at most
$N$. -/
theorem card_capIdxLE (N : ℕ) : Fintype.card (CapIdxLE N) = (N + 1) ^ 2 := by
  rw [Fintype.card_congr (capIdxLEEquivSigma N), Fintype.card_sigma]
  simp_rw [card_capIdxEq]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ 2 * n + 1)]
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-! ### Fourier-mode-grouped ordering (`modeIdxEquiv`, Section 3) -/

/-- Block dimension of Fourier mode $k$ up to total degree $N$:
$N + 1$ for $k = 0$ and $2(N - k + 1)$ for $1 \le k \le N$ (`\label{eqn:OPdefNka}`,
`\label{eqn:OPdefN0a}`). -/
def modeBlockSize (N k : ℕ) : ℕ :=
  if k = 0 then N + 1 else 2 * (N - k + 1)

theorem modeBlockSize_def (N k : ℕ) :
    modeBlockSize N k = if k = 0 then N + 1 else 2 * (N - k + 1) := rfl

theorem modeBlockSize_zero (N : ℕ) : modeBlockSize N 0 = N + 1 := rfl

theorem modeBlockSize_of_pos (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    modeBlockSize N k = 2 * (N - k + 1) := by
  have hk0 : k ≠ 0 := by omega
  simp [modeBlockSize, hk0]

/-- Indices within Fourier mode `k` up to total degree `N`. -/
def CapIdxMode (N k : ℕ) : Type :=
  {idx : CapIdxLE N // idx.1.k = k}

/-- Forward map from Fourier-mode-$k$ indices up to degree $N$ to `Fin (modeBlockSize N k)`:
for $k = 0$, `(n, 0, 0) ↦ n`; for $k \ge 1$, `(n, k, i) ↦ 2(n - k) + i`. -/
def modeIdxToFin (N k : ℕ) (idx : CapIdxMode N k) : Fin (modeBlockSize N k) :=
  if hk0 : k = 0 then
    ⟨idx.1.1.n, by
      have : modeBlockSize N k = N + 1 := by simp [modeBlockSize, hk0]
      rw [this]
      exact Nat.lt_succ_of_le idx.1.2⟩
  else
    ⟨2 * (idx.1.1.n - k) + idx.1.1.i.1, by
      have : modeBlockSize N k = 2 * (N - k + 1) := by simp [modeBlockSize, hk0]
      rw [this]
      have hkn : k ≤ idx.1.1.n := by have := idx.2; have := idx.1.1.hk; omega
      have hnN : idx.1.1.n ≤ N := idx.1.2
      have hi : idx.1.1.i.1 ≤ 1 := Nat.le_of_lt_succ idx.1.1.i.2
      omega⟩

/-- Inverse map from `Fin (modeBlockSize N k)` to Fourier-mode-$k$ indices up to degree $N$. -/
def finToModeIdx (N k : ℕ) (hkN : k ≤ N) (p : Fin (modeBlockSize N k)) : CapIdxMode N k :=
  if hk0 : k = 0 then
    ⟨⟨⟨p.1, 0, 0, Nat.zero_le _, fun _ ↦ rfl⟩, by
      have hp : p.1 < N + 1 := by simpa [modeBlockSize, hk0] using p.2
      exact Nat.le_of_lt_succ hp⟩, hk0.symm⟩
  else
    ⟨⟨⟨k + p.1 / 2, k, ⟨p.1 % 2, Nat.mod_lt _ (by decide)⟩, Nat.le_add_right _ _,
        fun h ↦ (hk0 h).elim⟩, by
      have hp : p.1 < 2 * (N - k + 1) := by simpa [modeBlockSize, hk0] using p.2
      change k + p.1 / 2 ≤ N
      omega⟩, rfl⟩

/-- Fourier-mode-grouped ordering equivalence for block $k \le N$ matching
$\tilde{\mathbb{Q}}_{N, k}^{(a)}$. -/
def modeIdxEquiv (N k : ℕ) (hkN : k ≤ N) : CapIdxMode N k ≃ Fin (modeBlockSize N k) where
  toFun := modeIdxToFin N k
  invFun := finToModeIdx N k hkN
  left_inv idx := by
    rcases idx with ⟨⟨⟨n, k', ⟨i, hi2⟩, hk', hi0⟩, hnN⟩, hkEq⟩
    dsimp only at hkEq
    subst hkEq
    apply Subtype.ext
    apply Subtype.ext
    ext
    · simp only [modeIdxToFin, finToModeIdx]
      by_cases hk0 : k' = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceDIte]
        omega
    · simp only [modeIdxToFin, finToModeIdx]
      by_cases hk0 : k' = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceDIte]
    · simp only [modeIdxToFin, finToModeIdx]
      by_cases hk0 : k' = 0
      · subst hk0
        have hi : (⟨i, hi2⟩ : Fin 2) = 0 := hi0 rfl
        have hi' : i = 0 := congrArg Fin.val hi
        subst hi'
        simp
      · simp only [hk0, ↓reduceDIte]
        omega
  right_inv p := by
    rcases p with ⟨p, hp⟩
    ext
    simp only [modeIdxToFin, finToModeIdx]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceDIte]
      omega

theorem modeIdxEquiv_zero_apply (N n : ℕ) (hn : n ≤ N) :
    (modeIdxEquiv N 0 (Nat.zero_le N)
      ⟨⟨⟨n, 0, 0, Nat.zero_le n, fun _ ↦ rfl⟩, hn⟩, rfl⟩).1 = n := by
  simp [modeIdxEquiv, modeIdxToFin]

theorem modeIdxEquiv_pos_apply (N k n : ℕ) (i : Fin 2)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnN : n ≤ N) :
    (modeIdxEquiv N k (hkn.trans hnN)
      ⟨⟨⟨n, k, i, hkn, fun h ↦ by omega⟩, hnN⟩, rfl⟩).1 = 2 * (n - k) + i.1 := by
  have hk0 : k ≠ 0 := by omega
  simp [modeIdxEquiv, modeIdxToFin, hk0]

theorem sum_modeBlockSize (N : ℕ) :
    ∑ k ∈ range (N + 1), modeBlockSize N k = (N + 1) ^ 2 := by
  induction N with
  | zero => simp [modeBlockSize]
  | succ m ih =>
    have hsplit : ∑ k ∈ range (m + 2), modeBlockSize (m + 1) k =
        modeBlockSize (m + 1) 0 +
          ∑ k ∈ range (m + 1), modeBlockSize (m + 1) (k + 1) := by
      rw [Finset.sum_range_succ']
      ring
    have hprev : ∑ k ∈ range (m + 1), modeBlockSize m k =
        modeBlockSize m 0 + ∑ k ∈ range m, modeBlockSize m (k + 1) := by
      rw [Finset.sum_range_succ']
      ring
    have htail : ∑ k ∈ range (m + 1), modeBlockSize (m + 1) (k + 1) =
        2 * (m + 1) + ∑ k ∈ range m, modeBlockSize m (k + 1) := by
      rw [Finset.sum_range_succ']
      simp only [modeBlockSize_of_pos _ (Nat.succ_pos _), Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have hcongr : ∑ x ∈ range m, 2 * (m - (x + 1) + 1) =
          ∑ x ∈ range m, modeBlockSize m (x + 1) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [modeBlockSize_of_pos _ (Nat.succ_pos _)]
      rw [hcongr]
      ring
    rw [hsplit, htail, modeBlockSize_zero]
    rw [modeBlockSize_zero] at hprev
    linarith

/-! ### Banded and banded-block-banded matrix predicates -/

/-- A matrix `M : Matrix (Fin r) (Fin c) ℝ` has bandwidths `(L, U)` if every nonzero entry `M i j`
satisfies `-L ≤ j - i ≤ U` (i.e., `M i j = 0` whenever `j - i < -L` or `j - i > U`). -/
def HasBandwidth {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (L U : ℕ) : Prop :=
  ∀ i : Fin r, ∀ j : Fin c,
    M i j ≠ 0 → -(L : ℤ) ≤ (j.1 : ℤ) - (i.1 : ℤ) ∧ (j.1 : ℤ) - (i.1 : ℤ) ≤ (U : ℤ)

theorem hasBandwidth_def {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (L U : ℕ) :
    HasBandwidth M L U =
      ∀ i : Fin r, ∀ j : Fin c,
        M i j ≠ 0 → -(L : ℤ) ≤ (j.1 : ℤ) - (i.1 : ℤ) ∧ (j.1 : ℤ) - (i.1 : ℤ) ≤ (U : ℤ) := rfl

@[simp, grind =]
theorem hasBandwidth_iff {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℝ} {L U : ℕ} :
    HasBandwidth M L U ↔
      ∀ i : Fin r, ∀ j : Fin c,
        M i j ≠ 0 → -(L : ℤ) ≤ (j.1 : ℤ) - (i.1 : ℤ) ∧ (j.1 : ℤ) - (i.1 : ℤ) ≤ (U : ℤ) :=
  Iff.rfl

theorem hasBandwidth_zero {r c : ℕ} (L U : ℕ) :
    HasBandwidth (0 : Matrix (Fin r) (Fin c) ℝ) L U := by
  intro i j h
  exact (h rfl).elim

theorem hasBandwidth_mono {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℝ} {L L' U U' : ℕ}
    (hM : HasBandwidth M L U) (hL : L ≤ L') (hU : U ≤ U') :
    HasBandwidth M L' U' := by
  intro i j hij
  have ⟨h1, h2⟩ := hM i j hij
  omega

theorem hasBandwidth_add {r c : ℕ} {A B : Matrix (Fin r) (Fin c) ℝ} {L U : ℕ}
    (hA : HasBandwidth A L U) (hB : HasBandwidth B L U) :
    HasBandwidth (A + B) L U := by
  intro i j hij
  by_cases hAi : A i j = 0
  · have hBi : B i j ≠ 0 := by
      intro h0
      exact hij (by simp [hAi, h0])
    exact hB i j hBi
  · exact hA i j hAi

theorem hasBandwidth_smul {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℝ} {L U : ℕ}
    (a : ℝ) (hM : HasBandwidth M L U) :
    HasBandwidth (a • M) L U := by
  intro i j hij
  exact hM i j (fun h0 ↦ hij (by simp [h0]))

theorem hasBandwidth_mul {r m c : ℕ} {A : Matrix (Fin r) (Fin m) ℝ} {B : Matrix (Fin m) (Fin c) ℝ}
    {LA UA LB UB : ℕ} (hA : HasBandwidth A LA UA) (hB : HasBandwidth B LB UB) :
    HasBandwidth (A * B) (LA + LB) (UA + UB) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  have hAk : A i k ≠ 0 := left_ne_zero_of_mul hk
  have hBk : B k j ≠ 0 := right_ne_zero_of_mul hk
  have ⟨hA1, hA2⟩ := hA i k hAk
  have ⟨hB1, hB2⟩ := hB k j hBk
  omega

/-- A block matrix `M` with blocks `M i j : Matrix (Fin (R i)) (Fin (C j)) ℝ` has block-bandwidths
`(L, U)` if `M i j = 0` whenever `j - i < -L` or `j - i > U`. -/
def HasBlockBandwidth {R C : ℕ → ℕ}
    (M : ∀ i j : ℕ, Matrix (Fin (R i)) (Fin (C j)) ℝ) (L U : ℕ) : Prop :=
  ∀ i j : ℕ, M i j ≠ 0 → -(L : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧ (j : ℤ) - (i : ℤ) ≤ (U : ℤ)

theorem hasBlockBandwidth_def {R C : ℕ → ℕ}
    (M : ∀ i j : ℕ, Matrix (Fin (R i)) (Fin (C j)) ℝ) (L U : ℕ) :
    HasBlockBandwidth M L U =
      ∀ i j : ℕ, M i j ≠ 0 → -(L : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧ (j : ℤ) - (i : ℤ) ≤ (U : ℤ) := rfl

/-- A block matrix `M` is block-diagonal if `M i j = 0` for all `i ≠ j` (equivalently
`HasBlockBandwidth M 0 0`). -/
def IsBlockDiagonal {R C : ℕ → ℕ}
    (M : ∀ i j : ℕ, Matrix (Fin (R i)) (Fin (C j)) ℝ) : Prop :=
  ∀ i j : ℕ, i ≠ j → M i j = 0

theorem isBlockDiagonal_iff_hasBlockBandwidth_zero {R C : ℕ → ℕ}
    (M : ∀ i j : ℕ, Matrix (Fin (R i)) (Fin (C j)) ℝ) :
    IsBlockDiagonal M ↔ HasBlockBandwidth M 0 0 := by
  constructor
  · intro h i j hij
    by_contra hne
    have hne' : i ≠ j := by intro heq; subst heq; exact hne ⟨by omega, by omega⟩
    exact hij (h i j hne')
  · intro h i j hij
    by_contra hne
    have ⟨h1, h2⟩ := h i j hne
    omega

/-- A block matrix `M` has sub-block-bandwidths `(lam, mu)` if every block `M i j` satisfies
`HasBandwidth (M i j) lam mu`. -/
def HasSubBlockBandwidth {R C : ℕ → ℕ}
    (M : ∀ i j : ℕ, Matrix (Fin (R i)) (Fin (C j)) ℝ) (lam mu : ℕ) : Prop :=
  ∀ i j : ℕ, HasBandwidth (M i j) lam mu

theorem hasSubBlockBandwidth_def {R C : ℕ → ℕ}
    (M : ∀ i j : ℕ, Matrix (Fin (R i)) (Fin (C j)) ℝ) (lam mu : ℕ) :
    HasSubBlockBandwidth M lam mu = ∀ i j : ℕ, HasBandwidth (M i j) lam mu := rfl

/-- A block matrix `M` is banded-block-banded with block-bandwidths `(L, U)` and
sub-block-bandwidths `(lam, mu)`. -/
def IsBandedBlockBanded {R C : ℕ → ℕ}
    (M : ∀ i j : ℕ, Matrix (Fin (R i)) (Fin (C j)) ℝ) (L U lam mu : ℕ) : Prop :=
  HasBlockBandwidth M L U ∧ HasSubBlockBandwidth M lam mu

theorem isBandedBlockBanded_iff {R C : ℕ → ℕ}
    {M : ∀ i j : ℕ, Matrix (Fin (R i)) (Fin (C j)) ℝ} {L U lam mu : ℕ} :
    IsBandedBlockBanded M L U lam mu ↔
      HasBlockBandwidth M L U ∧ HasSubBlockBandwidth M lam mu := Iff.rfl

end Papers.arxiv_2012_11493
