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
public import Papers.arxiv_2006_04124.DiophantineCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valid Substitution Sequences and Algorithm 1 (`LongToShort`)

This module re-exports `DiophantineCore` and formalizes the remainder of Section 3.1 of Dadush
and Tiwari, *"On the Complexity of Branching Proofs"* (`arXiv:2006.04124v1`):

- Valid substitution sequences (`SubSeq`, `flipSubSeq`, `IsValidSubSeq`) and prefix-minimum
  error regularization (`monotoneGammaSubSeq`, `antitone_monotoneGammaSubSeq`,
  `isValidSubSeq_monotoneGammaSubSeq`),
- Algorithm 1 (`longToShort`),
- Termination in at most $n + 1$ iterations (`longToShort_k_le`),
- Validity of the produced substitution sequence (`isValidSubSeq_longToShort`), and
- Exact flip symmetry (`longToShort_flip`, `isValidSubSeq_flipSubSeq_longToShort`).

## Main declarations

- `SubSeq`, `flipSubSeq`, `IsValidSubSeq`, `monotoneGammaSubSeq`, `antitone_monotoneGammaSubSeq`,
  `isValidSubSeq_monotoneGammaSubSeq`, `longToShort`, `longToShort_k_le`,
  `isValidSubSeq_longToShort`, `longToShort_flip`, `isValidSubSeq_flipSubSeq_longToShort`.

## Source correspondence

- `branching-arxiv.tex` (`arXiv:2006.04124v1`):
  - Section 3.1: Definition 3.3, Remark 3.4 (monotone $\bar{\gamma}_i$), Algorithm 1
    (`LongToShort`), and Lemma 3.5.
-/

@[expose] public section

namespace Papers.arxiv_2006_04124

/-! ### Valid substitution sequences and Algorithm 1 (`LongToShort`) -/

section SubstitutionSequences

/-- A substitution sequence `(a', b', k, a₁, b₁, γ₁, ..., aₖ, bₖ, γₖ)` approximating an
integer inequality `a · x ≤ b`. -/
structure SubSeq (n : ℕ) where
  /-- Replacement normal vector `a' ∈ ℤ^n`. -/
  a' : Fin n → ℤ
  /-- Replacement right-hand side `b' ∈ ℤ`. -/
  b' : ℤ
  /-- Length `k` of the substitution sequence (`1 ≤ k ≤ n + 1`). -/
  k : ℕ
  /-- Sequence of intermediate integer directions `a₁, ..., aₖ`. -/
  aSeq : Fin k → Fin n → ℤ
  /-- Sequence of intermediate integer right-hand sides `b₁, ..., bₖ`. -/
  bSeq : Fin k → ℤ
  /-- Sequence of nonnegative error levels `γ₁, ..., γₖ` with `γₖ = 0`. -/
  gamma : Fin k → ℝ

/-- Extensionality for `SubSeq n` when lengths `k` agree. -/
lemma SubSeq.ext_of_k {n : ℕ} {S₁ S₂ : SubSeq n} (ha' : S₁.a' = S₂.a') (hb' : S₁.b' = S₂.b')
    (hk : S₁.k = S₂.k)
    (haSeq : ∀ i : Fin S₁.k, S₁.aSeq i = S₂.aSeq (i.cast hk))
    (hbSeq : ∀ i : Fin S₁.k, S₁.bSeq i = S₂.bSeq (i.cast hk))
    (hgamma : ∀ i : Fin S₁.k, S₁.gamma i = S₂.gamma (i.cast hk)) :
    S₁ = S₂ := by
  rcases S₁ with ⟨a'₁, b'₁, k₁, aSeq₁, bSeq₁, gamma₁⟩
  rcases S₂ with ⟨a'₂, b'₂, k₂, aSeq₂, bSeq₂, gamma₂⟩
  dsimp only at ha' hb' hk haSeq hbSeq hgamma
  subst hk ha' hb'
  obtain rfl : aSeq₁ = aSeq₂ := funext haSeq
  obtain rfl : bSeq₁ = bSeq₂ := funext hbSeq
  obtain rfl : gamma₁ = gamma₂ := funext hgamma; rfl

/-- Flipped substitution sequence
`(-a', -b' - 1, k, -a₁, -b₁, γ₁, ..., -a_{k-1}, -b_{k-1}, γ_{k-1}, -aₖ, -bₖ - 1, γₖ)`
used to approximate the right branch `-a · x ≤ -b - 1` of an integer disjunction. -/
def flipSubSeq {n : ℕ} (S : SubSeq n) : SubSeq n where
  a' := -S.a'
  b' := -S.b' - 1
  k := S.k
  aSeq := fun i ↦ -S.aSeq i
  bSeq := fun i ↦ if i.1 + 1 < S.k then -S.bSeq i else -S.bSeq i - 1
  gamma := S.gamma

/-- `flipSubSeq` is an involution. -/
@[simp]
lemma flipSubSeq_flipSubSeq {n : ℕ} (S : SubSeq n) : flipSubSeq (flipSubSeq S) = S := by
  rcases S with ⟨a', b', k, aSeq, bSeq, gamma⟩
  simp only [flipSubSeq]; congr 1
  · exact neg_neg a'
  · omega
  · funext i; exact neg_neg (aSeq i)
  · funext i; split_ifs <;> omega

/-- Validity predicate for a substitution sequence `S` of `a · x ≤ b` with precision parameters
`(R, N, M)`. -/
def IsValidSubSeq {n : ℕ} (R N M : ℕ) (a : Fin n → ℤ) (b : ℤ) (S : SubSeq n) : Prop :=
  1 ≤ S.k ∧
  S.k ≤ n + 1 ∧
  (∀ i : Fin S.k, 0 ≤ S.gamma i) ∧
  (∀ hk : 0 < S.k, S.gamma ⟨S.k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0) ∧
  intLinfNorm S.a' ≤ N ^ n * M ^ (n + 1) ∧
  S.b'.natAbs ≤ R * N ^ n * M ^ (n + 1) ∧
  (∀ i : Fin S.k, intLinfNorm (S.aSeq i) ≤ 11 * n * N ^ n) ∧
  (∀ i : Fin S.k, (S.bSeq i).natAbs ≤ R * intLinfNorm (S.aSeq i) + 1) ∧
  (∀ l : Fin S.k, l.1 + 1 < S.k →
    ∀ x ∈ l1Ball n (R : ℝ),
      intToReal S.a' ⬝ᵥ x ≤ (S.b' : ℝ) →
      (∀ i : Fin S.k, i.1 < l.1 → intToReal (S.aSeq i) ⬝ᵥ x = (S.bSeq i : ℝ)) →
      intToReal (S.aSeq l) ⬝ᵥ x < (S.bSeq l : ℝ) + 1) ∧
  (∀ l : Fin S.k,
    ∀ x ∈ l1Ball n (R : ℝ),
      intToReal S.a' ⬝ᵥ x ≤ (S.b' : ℝ) →
      (∀ i : Fin S.k, i.1 < l.1 → intToReal (S.aSeq i) ⬝ᵥ x = (S.bSeq i : ℝ)) →
      intToReal a ⬝ᵥ x ≤ (b : ℝ) + S.gamma l) ∧
  (∀ l : Fin S.k, l.1 + 1 < S.k →
    ∀ x ∈ l1Ball n (R : ℝ),
      intToReal (S.aSeq l) ⬝ᵥ x ≤ (S.bSeq l : ℝ) - 1 →
      (∀ i : Fin S.k, i.1 < l.1 → intToReal (S.aSeq i) ⬝ᵥ x = (S.bSeq i : ℝ)) →
      intToReal a ⬝ᵥ x ≤ (b : ℝ) - (n : ℝ) * S.gamma l)

/-- Prefix-minimum error regularization replacing each `S.gamma i` with
$\min_{j \le i} \gamma_j$. -/
noncomputable def monotoneGammaSubSeq {n : ℕ} (S : SubSeq n) : SubSeq n where
  a' := S.a'
  b' := S.b'
  k := S.k
  aSeq := S.aSeq
  bSeq := S.bSeq
  gamma := fun i ↦
    (Finset.univ.filter (fun j : Fin S.k ↦ j.1 ≤ i.1)).inf'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ S.gamma

/-- The regularized error levels `(monotoneGammaSubSeq S).gamma` are antitone in the index. -/
theorem antitone_monotoneGammaSubSeq {n : ℕ} (S : SubSeq n) :
    ∀ i j : Fin S.k, i.1 ≤ j.1 →
      (monotoneGammaSubSeq S).gamma j ≤ (monotoneGammaSubSeq S).gamma i := by
  intro i j hij
  dsimp only [monotoneGammaSubSeq]
  refine Finset.inf'_mono S.gamma
    (s₁ := Finset.univ.filter (fun m : Fin S.k ↦ m.1 ≤ i.1))
    (s₂ := Finset.univ.filter (fun m : Fin S.k ↦ m.1 ≤ j.1)) ?_
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
  intro m hm
  rw [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, le_trans hm.2 hij⟩

/-- Prefix-minimum regularization of error levels preserves `IsValidSubSeq`. -/
theorem isValidSubSeq_monotoneGammaSubSeq {n R N M : ℕ} {a : Fin n → ℤ} {b : ℤ} {S : SubSeq n}
    (hS : IsValidSubSeq R N M a b S) :
    IsValidSubSeq R N M a b (monotoneGammaSubSeq S) := by
  rcases hS with ⟨hk1, hk2, hgnn, hglast, ha', hb', haSeq, hbSeq, hp2, hp3, hp4⟩
  refine ⟨hk1, hk2, ?_, ?_, ha', hb', haSeq, hbSeq, hp2, ?_, ?_⟩
  · intro (i : Fin S.k)
    dsimp only [monotoneGammaSubSeq]
    exact Finset.le_inf' _ _ fun j _ ↦ hgnn j
  · intro hk
    dsimp only [monotoneGammaSubSeq]
    let iLast : Fin S.k := ⟨S.k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let sLast : Finset (Fin S.k) := Finset.univ.filter (fun j : Fin S.k ↦ j.1 ≤ iLast.1)
    have hle : sLast.inf' ⟨iLast, Finset.mem_filter.mpr ⟨Finset.mem_univ iLast, le_rfl⟩⟩ S.gamma ≤
        S.gamma iLast :=
      Finset.inf'_le (s := sLast) S.gamma (Finset.mem_filter.mpr ⟨Finset.mem_univ iLast, le_rfl⟩)
    have hge : 0 ≤ sLast.inf'
        ⟨iLast, Finset.mem_filter.mpr ⟨Finset.mem_univ iLast, le_rfl⟩⟩ S.gamma :=
      Finset.le_inf' _ _ fun j _ ↦ hgnn j
    linarith [hglast hk]
  · intro (l : Fin S.k) x hx ha'x hpref
    dsimp only [monotoneGammaSubSeq] at ha'x hpref ⊢
    let s : Finset (Fin S.k) := Finset.univ.filter (fun j : Fin S.k ↦ j.1 ≤ l.1)
    obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf' (s := s)
      ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, le_rfl⟩⟩ S.gamma
    have hjl : j.1 ≤ l.1 := (Finset.mem_filter.mp hj_mem).2
    change intToReal a ⬝ᵥ x ≤ (b : ℝ) + s.inf' _ S.gamma
    rw [hj_eq]
    exact hp3 j x hx ha'x fun i hij ↦ hpref i (lt_of_lt_of_le hij hjl)
  · intro (l : Fin S.k) hl x hx halx hpref
    dsimp only [monotoneGammaSubSeq] at hl halx hpref ⊢
    let s : Finset (Fin S.k) := Finset.univ.filter (fun j : Fin S.k ↦ j.1 ≤ l.1)
    have hle : s.inf' ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, le_rfl⟩⟩ S.gamma ≤ S.gamma l :=
      Finset.inf'_le (s := s) S.gamma (Finset.mem_filter.mpr ⟨Finset.mem_univ l, le_rfl⟩)
    have hstep := hp4 l hl x hx halx hpref
    have hmul : (n : ℝ) * s.inf' ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, le_rfl⟩⟩ S.gamma ≤
        (n : ℝ) * S.gamma l :=
      mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
    change intToReal a ⬝ᵥ x ≤ (b : ℝ) - (n : ℝ) * s.inf' _ S.gamma
    linarith

/-- Final right-hand side clamping for `longToShort` on the scaled $\ell_1$ ball of radius `R`. -/
def clampFinalRHS {n : ℕ} (R : ℕ) (a_k : Fin n → ℤ) (tildeB : ℤ) : ℤ :=
  let bound : ℤ := (R * intLinfNorm a_k : ℤ)
  if bound ≤ tildeB then bound
  else if tildeB ≤ -bound - 1 then -bound - 1
  else tildeB

/-- Flip symmetry of `clampFinalRHS`:
`clampFinalRHS R (-a_k) (-tildeB - 1) = -clampFinalRHS R a_k tildeB - 1`. -/
lemma clampFinalRHS_neg {n : ℕ} (R : ℕ) (a_k : Fin n → ℤ) (tildeB : ℤ) :
    clampFinalRHS R (-a_k) (-tildeB - 1) = -clampFinalRHS R a_k tildeB - 1 := by
  simp only [clampFinalRHS, intLinfNorm_neg]
  set bound : ℤ := (R * intLinfNorm a_k : ℤ)
  have h0 : 0 ≤ bound := Int.natCast_nonneg _
  split_ifs <;> omega

/-- Magnitude bound for `clampFinalRHS`. -/
lemma natAbs_clampFinalRHS_le {n : ℕ} (R : ℕ) (a_k : Fin n → ℤ) (tildeB : ℤ) :
    (clampFinalRHS R a_k tildeB).natAbs ≤ R * intLinfNorm a_k + 1 := by
  simp only [clampFinalRHS]
  split_ifs <;> omega

/-- Assemble a `SubSeq n` from a list of `(a_i, b_i, γ_i)` triples using base `M`. -/
def mkSubSeq {n : ℕ} (M : ℕ) (entries : List ((Fin n → ℤ) × ℤ × ℝ)) : SubSeq n where
  a' := ∑ i : Fin entries.length, (M ^ (entries.length - 1 - i.1) : ℤ) • entries[i].1
  b' := ∑ i : Fin entries.length, (M ^ (entries.length - 1 - i.1) : ℤ) * entries[i].2.1
  k := entries.length
  aSeq := fun i ↦ entries[i].1
  bSeq := fun i ↦ entries[i].2.1
  gamma := fun i ↦ entries[i].2.2

/-- Flipping the entries list of `mkSubSeq` produces `flipSubSeq`. -/
lemma mkSubSeq_flip {n : ℕ} (M : ℕ) (acc : List ((Fin n → ℤ) × ℤ × ℝ))
    (aLast : Fin n → ℤ) (bLast : ℤ) (gLast : ℝ) :
    mkSubSeq M (acc.map (fun t ↦ (-t.1, -t.2.1, t.2.2)) ++ [(-aLast, -bLast - 1, gLast)]) =
      flipSubSeq (mkSubSeq M (acc ++ [(aLast, bLast, gLast)])) := by
  set L₁ := acc.map (fun t ↦ (-t.1, -t.2.1, t.2.2)) ++ [(-aLast, -bLast - 1, gLast)]
  set L₂ := acc ++ [(aLast, bLast, gLast)]
  have hlen : L₁.length = L₂.length := by simp [L₁, L₂]
  have hL2len : L₂.length = acc.length + 1 := by simp [L₂]
  have haSeq : ∀ i : Fin L₁.length,
      (mkSubSeq M L₁).aSeq i = (flipSubSeq (mkSubSeq M L₂)).aSeq (i.cast hlen) := fun i ↦ by
    simp only [mkSubSeq, flipSubSeq, L₁, L₂, Fin.getElem_fin, Fin.val_cast]
    rcases lt_or_ge i.1 acc.length with hi | hi
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_map,
        List.getElem_append_left hi]
    · have hieq : i.1 = acc.length := by have hlt := i.2; simp [L₁] at hlt; omega
      rw [List.getElem_append_right (by simpa using hi), List.getElem_append_right hi]
      simp [hieq]
  have hbSeq : ∀ i : Fin L₁.length,
      (mkSubSeq M L₁).bSeq i = (flipSubSeq (mkSubSeq M L₂)).bSeq (i.cast hlen) := fun i ↦ by
    simp only [mkSubSeq, flipSubSeq]
    rcases lt_or_ge i.1 acc.length with hi | hi
    · split_ifs with hcond
      · simp only [L₁, L₂, Fin.getElem_fin, Fin.val_cast]
        rw [List.getElem_append_left (by simpa using hi), List.getElem_map,
          List.getElem_append_left hi]
      · exfalso; simp at hcond; omega
    · have hieq : i.1 = acc.length := by have hlt := i.2; simp [L₁] at hlt; omega
      split_ifs with hcond
      · exfalso; simp at hcond; omega
      · simp only [L₁, L₂, Fin.getElem_fin, Fin.val_cast]
        rw [List.getElem_append_right (by simpa using hi), List.getElem_append_right hi]
        simp [hieq]
  have hgamma : ∀ i : Fin L₁.length,
      (mkSubSeq M L₁).gamma i = (flipSubSeq (mkSubSeq M L₂)).gamma (i.cast hlen) := fun i ↦ by
    simp only [mkSubSeq, flipSubSeq, L₁, L₂, Fin.getElem_fin, Fin.val_cast]
    rcases lt_or_ge i.1 acc.length with hi | hi
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_map,
        List.getElem_append_left hi]
    · have hieq : i.1 = acc.length := by have hlt := i.2; simp [L₁] at hlt; omega
      rw [List.getElem_append_right (by simpa using hi), List.getElem_append_right hi]
      simp [hieq]
  have ha' : (mkSubSeq M L₁).a' = (flipSubSeq (mkSubSeq M L₂)).a' := by
    simp only [mkSubSeq, flipSubSeq]
    rw [← Fin.sum_congr' _ hlen.symm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha_i := haSeq (i.cast hlen.symm)
    simp only [mkSubSeq, flipSubSeq, show (i.cast hlen.symm).cast hlen = i from Fin.ext rfl] at ha_i
    rw [show L₁.length - 1 - (i.cast hlen.symm).1 = L₂.length - 1 - i.1 by simp [hlen], ha_i,
      smul_neg]
  have hb' : (mkSubSeq M L₁).b' = (flipSubSeq (mkSubSeq M L₂)).b' := by
    simp only [mkSubSeq, flipSubSeq]
    rw [← Fin.sum_congr' _ hlen.symm]
    have hcongr : (∑ i : Fin L₂.length,
        (M ^ (L₁.length - 1 - (i.cast hlen.symm).1) : ℤ) * L₁[i.cast hlen.symm].2.1) =
        ∑ i : Fin L₂.length, (M ^ (L₂.length - 1 - i.1) : ℤ) *
          if i.1 + 1 < L₂.length then -L₂[i].2.1 else -L₂[i].2.1 - 1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb_i := hbSeq (i.cast hlen.symm)
      simp only [mkSubSeq, flipSubSeq,
        show (i.cast hlen.symm).cast hlen = i from Fin.ext rfl] at hb_i
      rw [show L₁.length - 1 - (i.cast hlen.symm).1 = L₂.length - 1 - i.1 by simp [hlen], hb_i]
    have hsplit : (∑ i : Fin L₂.length, (M ^ (L₂.length - 1 - i.1) : ℤ) *
          if i.1 + 1 < L₂.length then -L₂[i].2.1 else -L₂[i].2.1 - 1) =
        (∑ i : Fin L₂.length, -(M ^ (L₂.length - 1 - i.1) : ℤ) * L₂[i].2.1) +
        ∑ i : Fin L₂.length,
          if i.1 + 1 < L₂.length then (0 : ℤ) else -(M ^ (L₂.length - 1 - i.1) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have hlast : (∑ i : Fin L₂.length,
        if i.1 + 1 < L₂.length then (0 : ℤ) else -(M ^ (L₂.length - 1 - i.1) : ℤ)) = -1 := by
      let iLast : Fin L₂.length := ⟨acc.length, by omega⟩
      rw [Finset.sum_eq_single iLast]
      · simp [iLast, hL2len]
      · intro j _ hj
        have hjne : j.1 ≠ acc.length := by simpa [iLast] using Fin.val_ne_of_ne hj
        simp [show j.1 + 1 < L₂.length by have := j.2; omega]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ iLast))
    rw [hcongr, hsplit, hlast]; simp only [neg_mul, Finset.sum_neg_distrib]; ring
  exact SubSeq.ext_of_k ha' hb' hlen haSeq hbSeq hgamma

/-- Number of nonzero coordinates of a real vector `v : Fin n → ℝ`. -/
noncomputable def nnzReal {n : ℕ} (v : Fin n → ℝ) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0)).card

/-- Negation preserves `nnzReal`. -/
@[simp]
lemma nnzReal_neg {n : ℕ} (v : Fin n → ℝ) : nnzReal (-v) = nnzReal v := by simp [nnzReal]

/-- Strict decrease of `nnzReal` in one loop iteration of `longToShortAux`. -/
lemma nnzReal_next_lt {n N : ℕ} {hatA : Fin n → ℝ}
    (hnorm : (10 * n * N ^ n : ℝ) < ‖hatA‖) (hN : 1 ≤ N) :
    let a_j := diophantineApprox N hatA
    let α := approxSlope hatA a_j
    nnzReal (hatA - α • intToReal a_j) < nnzReal hatA := by
  have hnorm_pos : 0 < ‖hatA‖ := lt_of_le_of_lt (by positivity) hnorm
  have hne : hatA ≠ 0 := norm_pos_iff.mp hnorm_pos
  have happrox := isDiophantineApprox_diophantineApprox hne hN
  set a_j := diophantineApprox N hatA
  set l := intLinfNorm a_j
  set α := approxSlope hatA a_j
  set hatA' := hatA - α • intToReal a_j
  have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr happrox.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    have hn0 : n = 0 := by
      simpa using congrArg Finset.card (Finset.not_nonempty_iff_eq_empty.mp hemp)
    subst hn0; have ha0 : ‖hatA‖ = 0 := by simp [Pi.norm_def]
    linarith
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ (fun i : Fin n ↦ ‖hatA i‖₊)
  have hp_norm : ‖hatA p‖ = ‖hatA‖ := by
    have h1 : (‖hatA‖₊ : ℝ) = ‖hatA‖ := rfl
    rw [Pi.nnNorm_def, hp] at h1; exact h1
  rw [Real.norm_eq_abs, abs_eq (le_of_lt hnorm_pos)] at hp_norm
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ((l : ℝ) / ‖hatA‖) * hatA p = (z : ℝ) := by
    rcases hp_norm with hp1 | hp1
    · exact ⟨(l : ℤ), by rw [hp1, div_mul_cancel₀ _ (ne_of_gt hnorm_pos)]; norm_cast⟩
    · refine ⟨-(l : ℤ), ?_⟩
      rw [hp1]; have : ‖hatA‖ ≠ 0 := ne_of_gt hnorm_pos; field_simp; push_cast; ring
  have hdiff_lt : |(z : ℝ) - (a_j p : ℝ)| < 1 := by
    have hcoord_le : |(((l : ℝ) / ‖hatA‖) • hatA - intToReal a_j) p| ≤
        ‖((l : ℝ) / ‖hatA‖) • hatA - intToReal a_j‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (((l : ℝ) / ‖hatA‖) • hatA - intToReal a_j) p
    have h1N : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) (le_of_lt hNpos)
    simpa [hz] using lt_of_lt_of_le (lt_of_le_of_lt hcoord_le happrox.2.2.2) h1N
  have hz_eq : z = a_j p := by
    rw [abs_lt] at hdiff_lt
    have hz1 : z - 1 < a_j p := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [hdiff_lt.1])
    have hz2 : a_j p < z + 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [hdiff_lt.2])
    omega
  have hp_zero : hatA' p = 0 := by
    simp only [hatA', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intToReal_apply, α, approxSlope_def]
    have h1 : ((intLinfNorm a_j : ℝ) / ‖hatA‖) * hatA p = (a_j p : ℝ) := hz_eq ▸ hz
    have : ‖hatA‖ ≠ 0 := ne_of_gt hnorm_pos
    have : (intLinfNorm a_j : ℝ) ≠ 0 := ne_of_gt hlpos
    rw [← h1]; field_simp; ring
  have hp_nz : hatA p ≠ 0 := fun hp0 ↦ by
    rw [hp0] at hp_norm; rcases hp_norm with h | h <;> linarith
  let _ := Classical.propDecidable
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨p, ?_, ?_⟩)
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, fun hi0 ↦ hi.2 (by simp [hi0, happrox.2.2.1 i hi0])⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_nz⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]; exact hp_zero

/-- Recursive worker for `longToShort`, terminating in at most `n + 1` steps by strict decrease
of `nnzReal hatA`. -/
noncomputable def longToShortAux {n : ℕ} (R N M : ℕ)
    (hatA : Fin n → ℝ) (hatB : ℝ) (remA : Fin n → ℤ) (remB : ℤ)
    (acc : List ((Fin n → ℤ) × ℤ × ℝ)) : SubSeq n :=
  let _ := Classical.propDecidable
  if hloop : (10 * n * N ^ n : ℝ) < ‖hatA‖ ∧ 1 ≤ N then
    let a_j := diophantineApprox N hatA
    let b_j := approxRHS R N a_j hatA hatB
    if RDom R N a_j b_j hatA hatB then
      mkSubSeq M (acc ++ [(a_j, b_j, 0)])
    else
      let α := approxSlope hatA a_j
      let γ := 2 * α / (5 * n)
      let hatA' := hatA - α • intToReal a_j
      let hatB' := hatB - α * (b_j : ℝ)
      let remA' := remA - symRound α • a_j
      let remB' := remB - symRound α * b_j
      longToShortAux R N M hatA' hatB' remA' remB' (acc ++ [(a_j, b_j, γ)])
  else
    let b_k := clampFinalRHS R remA remB
    mkSubSeq M (acc ++ [(remA, b_k, 0)])
termination_by nnzReal hatA
decreasing_by exact nnzReal_next_lt hloop.1 hloop.2

/-- Constructs a valid substitution sequence of precision `(R, N, M)` for `a · x ≤ b` via
iterative simultaneous Diophantine approximation. -/
noncomputable def longToShort {n : ℕ} (R N M : ℕ) (a : Fin n → ℤ) (b : ℤ) : SubSeq n :=
  longToShortAux R N M (intToReal a) (b : ℝ) a b []

private lemma two_le_approxSlope {n N : ℕ} {hatA : Fin n → ℝ}
    (hnorm : (10 * n * N ^ n : ℝ) < ‖hatA‖) (hN : 1 ≤ N) :
    2 ≤ approxSlope hatA (diophantineApprox N hatA) := by
  have hnorm_pos : 0 < ‖hatA‖ := lt_of_le_of_lt (by positivity) hnorm
  have hne : hatA ≠ 0 := norm_pos_iff.mp hnorm_pos
  have hn1 : 1 ≤ n := by
    by_contra hn0; obtain rfl : n = 0 := by omega
    have ha0 : ‖hatA‖ = 0 := by simp [Pi.norm_def]
    linarith
  rw [approxSlope_def]
  have hleN : (intLinfNorm (diophantineApprox N hatA) : ℝ) ≤ (N ^ n : ℝ) := by
    exact_mod_cast intLinfNorm_diophantineApprox_le N hatA
  have hlpos : (0 : ℝ) < (intLinfNorm (diophantineApprox N hatA) : ℝ) :=
    Nat.cast_pos.mpr (intLinfNorm_diophantineApprox_pos hne hN)
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hNn_pos : (0 : ℝ) < (N ^ n : ℝ) := by positivity
  calc (2 : ℝ) ≤ 10 * (n : ℝ) := by linarith
    _ = (10 * (n : ℝ) * (N ^ n : ℝ)) / (N ^ n : ℝ) := by field_simp
    _ ≤ ‖hatA‖ / (N ^ n : ℝ) := div_le_div_of_nonneg_right (le_of_lt hnorm) (le_of_lt hNn_pos)
    _ ≤ ‖hatA‖ / (intLinfNorm (diophantineApprox N hatA) : ℝ) :=
        div_le_div_of_nonneg_left (le_of_lt hnorm_pos) hlpos hleN

private lemma longToShortAux_flip {n : ℕ} {R N : ℕ} (M : ℕ) (hN : 1 ≤ N) (hRN : 4 * R < N) :
    ∀ (m : ℕ) (hatA : Fin n → ℝ), nnzReal hatA = m →
      ∀ (hatB : ℝ) (remA : Fin n → ℤ) (remB : ℤ) (acc : List ((Fin n → ℤ) × ℤ × ℝ)),
        longToShortAux R N M (-hatA) (-hatB - 1) (-remA) (-remB - 1)
          (acc.map (fun t ↦ (-t.1, -t.2.1, t.2.2))) =
        flipSubSeq (longToShortAux R N M hatA hatB remA remB acc) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hatA hm hatB remA remB acc
    rw [longToShortAux, longToShortAux]
    have hloop_iff : ((10 * n * N ^ n : ℝ) < ‖-hatA‖ ∧ 1 ≤ N) ↔
        ((10 * n * N ^ n : ℝ) < ‖hatA‖ ∧ 1 ≤ N) := by rw [norm_neg]
    by_cases hloop : (10 * n * N ^ n : ℝ) < ‖hatA‖ ∧ 1 ≤ N
    · have hloop_neg : (10 * n * N ^ n : ℝ) < ‖-hatA‖ ∧ 1 ≤ N := hloop_iff.mpr hloop
      simp only [hloop, hloop_neg]
      have hne : hatA ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (by positivity) hloop.1)
      set a_j := diophantineApprox N hatA
      set b_j := approxRHS R N a_j hatA hatB
      have happrox := isDiophantineApprox_diophantineApprox hne hN
      have hα2 : 2 ≤ approxSlope hatA a_j := two_le_approxSlope hloop.1 hN
      obtain ⟨hspec, _, _⟩ := approxRHS_spec hN hRN hα2 happrox hatB
      obtain ⟨hflipNonDom, hflipDom⟩ := approxRHS_neg hN hRN hα2 happrox hatB
      rw [diophantineApprox_neg N hatA]
      by_cases hdom : RDom R N a_j b_j hatA hatB
      · have hdom_neg : RDom R N (-a_j) (-b_j - 1) (-hatA) (-hatB - 1) := rDom_neg hdom
        rw [hflipDom hdom]; split_ifs <;> try contradiction
        exact mkSubSeq_flip M acc a_j b_j 0
      · have hnondom : RNonDom R N a_j b_j hatA hatB := hspec.resolve_left hdom
        have hdom_neg : ¬ RDom R N (-a_j) (-b_j) (-hatA) (-hatB - 1) := fun hd ↦
          rDom_disjoint_rNonDom hRN (by simpa using hα2) (-hatB - 1) _ _ ⟨hd, rNonDom_neg hnondom⟩
        rw [hflipNonDom hnondom]; split_ifs <;> try contradiction
        set α := approxSlope hatA a_j
        set γ := 2 * α / (5 * n)
        set hatA' := hatA - α • intToReal a_j
        set hatB' := hatB - α * (b_j : ℝ)
        set remA' := remA - symRound α • a_j
        set remB' := remB - symRound α * b_j
        have hhatA' : -hatA - approxSlope (-hatA) (-a_j) • intToReal (-a_j) = -hatA' := by
          simp only [hatA', approxSlope_neg, intToReal_neg, smul_neg]; module
        have hhatB' : -hatB - 1 - approxSlope (-hatA) (-a_j) * ((-b_j : ℤ) : ℝ) = -hatB' - 1 := by
          simp only [hatB', approxSlope_neg, Int.cast_neg]; ring
        have hremA' : -remA - symRound (approxSlope (-hatA) (-a_j)) • (-a_j) = -remA' := by
          simp only [remA', approxSlope_neg, smul_neg]; module
        have hremB' : -remB - 1 - symRound (approxSlope (-hatA) (-a_j)) * (-b_j) = -remB' - 1 := by
          simp only [remB', approxSlope_neg]; ring
        have hacc' : acc.map (fun t ↦ (-t.1, -t.2.1, t.2.2)) ++
            [(-a_j, -b_j, 2 * approxSlope (-hatA) (-a_j) / (5 * n))] =
            (acc ++ [(a_j, b_j, γ)]).map (fun t ↦ (-t.1, -t.2.1, t.2.2)) := by
          simp only [List.map_append, List.map_cons, List.map_nil, approxSlope_neg]; rfl
        rw [hhatA', hhatB', hremA', hremB', hacc']
        exact ih _ (hm ▸ nnzReal_next_lt hloop.1 hN) hatA' rfl hatB' remA' remB' _
    · have hloop_neg : ¬ ((10 * n * N ^ n : ℝ) < ‖-hatA‖ ∧ 1 ≤ N) := by rwa [hloop_iff]
      simp only [hloop, hloop_neg, clampFinalRHS_neg]
      exact mkSubSeq_flip M acc remA (clampFinalRHS R remA remB) 0

/-- Exact flip symmetry of `longToShort`: for `1 ≤ n`, `1 ≤ R`, and `N = 10 * n * R`,
`longToShort R N M (-a) (-b - 1) = flipSubSeq (longToShort R N M a b)`. -/
theorem longToShort_flip {n R N : ℕ} (M : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (a : Fin n → ℤ) (b : ℤ) :
    longToShort R N M (-a) (-b - 1) = flipSubSeq (longToShort R N M a b) := by
  have hN1 : 1 ≤ N := by nlinarith
  have hRN : 4 * R < N := by nlinarith
  have hcastB : ((-b - 1 : ℤ) : ℝ) = -(b : ℝ) - 1 := by push_cast; ring
  simpa [longToShort, intToReal_neg, hcastB] using
    longToShortAux_flip M hN1 hRN (nnzReal (intToReal a)) (intToReal a) rfl (b : ℝ) a b []

private lemma intToReal_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℤ) :
    intToReal (∑ i ∈ s, f i) = ∑ i ∈ s, intToReal (f i) := by ext j; simp

private lemma sum_fin_append_singleton {M : Type*} [AddCommMonoid M] {β : Type*}
    (L : List β) (x : β) (f : ℕ → β → M) :
    (∑ i : Fin (L ++ [x]).length, f i.1 (L ++ [x])[i]) =
      (∑ i : Fin L.length, f i.1 L[i]) + f L.length x := by
  have hlen : (L ++ [x]).length = L.length + 1 := by simp
  rw [← Fintype.sum_equiv (finCongr hlen).symm
      (fun i : Fin (L.length + 1) ↦ f i.1 (L ++ [x])[i.cast hlen.symm])
      (fun i : Fin (L ++ [x]).length ↦ f i.1 (L ++ [x])[i]) (fun _ ↦ rfl),
    Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by simp [List.getElem_append_left i.2])
    (by simp)

/-- Loop invariant maintained by `longToShortAux` across iterations. -/
private structure LongToShortInv {n : ℕ} (R N : ℕ) (a : Fin n → ℤ) (b : ℤ)
    (hatA : Fin n → ℝ) (hatB : ℝ) (remA : Fin n → ℤ) (remB : ℤ)
    (acc : List ((Fin n → ℤ) × ℤ × ℝ)) (alphas : Fin acc.length → ℝ) : Prop where
  len_add_nnz : acc.length + nnzReal hatA ≤ n
  aSeq_norm : ∀ i : Fin acc.length, intLinfNorm acc[i].1 ≤ N ^ n
  bSeq_norm : ∀ i : Fin acc.length, acc[i].2.1.natAbs ≤ R * intLinfNorm acc[i].1 + 1
  alpha_gt : ∀ i : Fin acc.length, 10 * (n : ℝ) < alphas i
  gamma_eq : ∀ i : Fin acc.length, acc[i].2.2 = 2 * alphas i / (5 * n)
  hatA_eq : hatA = intToReal a - ∑ i : Fin acc.length, alphas i • intToReal acc[i].1
  hatB_eq : hatB = (b : ℝ) - ∑ i : Fin acc.length, alphas i * (acc[i].2.1 : ℝ)
  remA_eq : remA = a - ∑ i : Fin acc.length, symRound (alphas i) • acc[i].1
  remB_eq : remB = b - ∑ i : Fin acc.length, symRound (alphas i) * acc[i].2.1
  step_approx : ∀ l : Fin acc.length,
    let hatA_l := intToReal a -
      ∑ i : Fin acc.length, if i.1 < l.1 then alphas i • intToReal acc[i].1 else 0
    IsDiophantineApprox N hatA_l acc[l].1
  step_slope : ∀ l : Fin acc.length,
    let hatA_l := intToReal a -
      ∑ i : Fin acc.length, if i.1 < l.1 then alphas i • intToReal acc[i].1 else 0
    alphas l = approxSlope hatA_l acc[l].1
  step_nonDom : ∀ l : Fin acc.length,
    let hatA_l := intToReal a -
      ∑ i : Fin acc.length, if i.1 < l.1 then alphas i • intToReal acc[i].1 else 0
    let hatB_l := (b : ℝ) -
      ∑ i : Fin acc.length, if i.1 < l.1 then alphas i * (acc[i].2.1 : ℝ) else 0
    RNonDom R N acc[l].1 acc[l].2.1 hatA_l hatB_l

private lemma longToShortInv_base {n : ℕ} (R N : ℕ) (a : Fin n → ℤ) (b : ℤ) :
    LongToShortInv R N a b (intToReal a) (b : ℝ) a b [] Fin.elim0 where
  len_add_nnz := by
    let _ := Classical.propDecidable
    simpa [nnzReal] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  aSeq_norm := fun i ↦ Fin.elim0 i
  bSeq_norm := fun i ↦ Fin.elim0 i
  alpha_gt := fun i ↦ Fin.elim0 i
  gamma_eq := fun i ↦ Fin.elim0 i
  hatA_eq := by simp
  hatB_eq := by simp
  remA_eq := by simp
  remB_eq := by simp
  step_approx := fun l ↦ Fin.elim0 l
  step_slope := fun l ↦ Fin.elim0 l
  step_nonDom := fun l ↦ Fin.elim0 l

private lemma longToShortInv_step {n : ℕ} {R N : ℕ} {a : Fin n → ℤ} {b : ℤ}
    {hatA : Fin n → ℝ} {hatB : ℝ} {remA : Fin n → ℤ} {remB : ℤ}
    {acc : List ((Fin n → ℤ) × ℤ × ℝ)} {alphas : Fin acc.length → ℝ}
    (inv : LongToShortInv R N a b hatA hatB remA remB acc alphas)
    (hN : 1 ≤ N) (hRN : 4 * R < N) (hnorm : (10 * n * N ^ n : ℝ) < ‖hatA‖)
    (hnotDom : ¬ RDom R N (diophantineApprox N hatA)
      (approxRHS R N (diophantineApprox N hatA) hatA hatB) hatA hatB) :
    let a_j := diophantineApprox N hatA
    let b_j := approxRHS R N a_j hatA hatB
    let α := approxSlope hatA a_j
    let γ := 2 * α / (5 * n)
    ∃ alphas' : Fin (acc ++ [(a_j, b_j, γ)]).length → ℝ,
      LongToShortInv R N a b
        (hatA - α • intToReal a_j) (hatB - α * (b_j : ℝ))
        (remA - symRound α • a_j) (remB - symRound α * b_j)
        (acc ++ [(a_j, b_j, γ)]) alphas' := by
  dsimp only
  have hnorm_pos : 0 < ‖hatA‖ := lt_of_le_of_lt (by positivity) hnorm
  have hne : hatA ≠ 0 := norm_pos_iff.mp hnorm_pos
  have hlt := nnzReal_next_lt hnorm hN
  dsimp only at hlt
  have happrox := isDiophantineApprox_diophantineApprox hne hN
  have hα2 : 2 ≤ approxSlope hatA (diophantineApprox N hatA) := two_le_approxSlope hnorm hN
  set a_j := diophantineApprox N hatA
  set b_j := approxRHS R N a_j hatA hatB
  set α := approxSlope hatA a_j
  set γ := 2 * α / (5 * n)
  set acc' := acc ++ [(a_j, b_j, γ)]
  have hα_gt : 10 * (n : ℝ) < α := by
    dsimp only [α]; rw [approxSlope_def]
    have hleN : (intLinfNorm a_j : ℝ) ≤ (N ^ n : ℝ) := by
      exact_mod_cast intLinfNorm_diophantineApprox_le N hatA
    have hlpos : (0 : ℝ) < (intLinfNorm a_j : ℝ) :=
      Nat.cast_pos.mpr (intLinfNorm_diophantineApprox_pos hne hN)
    calc 10 * (n : ℝ) = (10 * (n : ℝ) * (N ^ n : ℝ)) / (N ^ n : ℝ) := by field_simp
      _ < ‖hatA‖ / (N ^ n : ℝ) := div_lt_div_of_pos_right hnorm (by positivity)
      _ ≤ ‖hatA‖ / (intLinfNorm a_j : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hnorm_pos) hlpos hleN
  have hnondom : RNonDom R N a_j b_j hatA hatB :=
    (approxRHS_spec hN hRN hα2 happrox hatB).1.resolve_left hnotDom
  let alphas' : Fin acc'.length → ℝ := fun i ↦
    if hi : i.1 < acc.length then alphas ⟨i.1, hi⟩ else α
  have append_sum : ∀ {V : Type} [AddCommMonoid V] (g : (Fin n → ℤ) × ℤ × ℝ → ℝ → V),
      (∑ i : Fin acc'.length, g acc'[i] (alphas' i)) =
        (∑ i : Fin acc.length, g acc[i] (alphas i)) + g (a_j, b_j, γ) α := fun g ↦ by
    have h1 := sum_fin_append_singleton acc (a_j, b_j, γ)
      (fun k t ↦ g t (if hk : k < acc.length then alphas ⟨k, hk⟩ else α))
    exact h1.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by simp [i.2]) (by simp))
  have append_pref : ∀ {V : Type} [AddCommGroup V] (v₀ vF : V)
      (g : (Fin n → ℤ) × ℤ × ℝ → ℝ → V),
      vF = v₀ - (∑ i : Fin acc.length, g acc[i] (alphas i)) →
      ∀ l : Fin acc'.length,
        (v₀ - ∑ i : Fin acc'.length, if i.1 < l.1 then g acc'[i] (alphas' i) else 0) =
        if l.1 < acc.length then
          v₀ - ∑ i : Fin acc.length, if i.1 < l.1 then g acc[i] (alphas i) else 0
        else vF := fun v₀ vF g hvF l ↦ by
    have h1 := sum_fin_append_singleton acc (a_j, b_j, γ) (fun k t ↦
      if k < l.1 then g t (if hk : k < acc.length then alphas ⟨k, hk⟩ else α) else 0)
    change v₀ - (∑ i : Fin (acc ++ [(a_j, b_j, γ)]).length, _) = _
    rw [h1]
    rcases lt_or_ge l.1 acc.length with hl | hl
    · simp only [hl, show ¬ acc.length < l.1 by omega, ↓reduceIte, add_zero]
      exact congrArg (v₀ - ·) (Finset.sum_congr rfl fun i _ ↦ by simp [i.2])
    · have hl_lt : l.1 < acc.length + 1 := by simpa [acc'] using l.2
      simp only [show ¬ l.1 < acc.length by omega, show ¬ acc.length < l.1 by omega, ↓reduceIte,
        add_zero, hvF]
      exact congrArg (v₀ - ·)
        (Finset.sum_congr rfl fun i _ ↦ by simp [lt_of_lt_of_le i.2 hl, i.2])
  have hacc'_len : acc'.length = acc.length + 1 := by simp [acc']
  have fin_last : ∀ {i : Fin acc'.length}, acc.length ≤ i.1 →
      i = ⟨acc.length, by rw [hacc'_len]; exact Nat.lt_succ_self _⟩ := fun {i} hi ↦ by
    have hlt' : i.1 < acc.length + 1 := by simpa [acc'] using i.2
    exact Fin.ext (by dsimp; omega)
  refine ⟨alphas',
    { len_add_nnz := by have := inv.len_add_nnz; rw [hacc'_len]; omega
      aSeq_norm := fun i ↦ by
        rcases lt_or_ge i.1 acc.length with hi | hi
        · simpa [acc', List.getElem_append_left hi] using inv.aSeq_norm ⟨i.1, hi⟩
        · rcases fin_last hi with rfl; simpa [acc'] using intLinfNorm_diophantineApprox_le N hatA
      bSeq_norm := fun i ↦ by
        rcases lt_or_ge i.1 acc.length with hi | hi
        · simpa [acc', List.getElem_append_left hi] using inv.bSeq_norm ⟨i.1, hi⟩
        · rcases fin_last hi with rfl; simpa [acc'] using Nat.le_succ_of_le hnondom.2.2.1
      alpha_gt := fun i ↦ by
        rcases lt_or_ge i.1 acc.length with hi | hi
        · simpa [alphas', hi] using inv.alpha_gt ⟨i.1, hi⟩
        · simp [alphas', show ¬ i.1 < acc.length by omega, hα_gt]
      gamma_eq := fun i ↦ by
        rcases lt_or_ge i.1 acc.length with hi | hi
        · simpa [acc', alphas', hi, List.getElem_append_left hi] using inv.gamma_eq ⟨i.1, hi⟩
        · rcases fin_last hi with rfl
          simp [acc', alphas', γ, List.getElem_append_right le_rfl]
      hatA_eq := by
        rw [append_sum (fun t r ↦ r • intToReal t.1), sub_add_eq_sub_sub, ← inv.hatA_eq]
      hatB_eq := by
        rw [append_sum (fun t r ↦ r * (t.2.1 : ℝ)), sub_add_eq_sub_sub, ← inv.hatB_eq]
      remA_eq := by
        rw [append_sum (fun t r ↦ symRound r • t.1), sub_add_eq_sub_sub, ← inv.remA_eq]
      remB_eq := by
        rw [append_sum (fun t r ↦ symRound r * t.2.1), sub_add_eq_sub_sub, ← inv.remB_eq]
      step_approx := fun l ↦ by
        dsimp only
        rw [append_pref (intToReal a) hatA (fun t r ↦ r • intToReal t.1) inv.hatA_eq l]
        rcases lt_or_ge l.1 acc.length with hl | hl
        · simpa [acc', hl, List.getElem_append_left hl] using inv.step_approx ⟨l.1, hl⟩
        · rcases fin_last hl with rfl; simpa [acc'] using happrox
      step_slope := fun l ↦ by
        dsimp only
        rw [append_pref (intToReal a) hatA (fun t r ↦ r • intToReal t.1) inv.hatA_eq l]
        rcases lt_or_ge l.1 acc.length with hl | hl
        · simpa [acc', alphas', hl, List.getElem_append_left hl] using inv.step_slope ⟨l.1, hl⟩
        · rcases fin_last hl with rfl
          simp [acc', alphas', α, List.getElem_append_right le_rfl]
      step_nonDom := fun l ↦ by
        dsimp only
        rw [append_pref (intToReal a) hatA (fun t r ↦ r • intToReal t.1) inv.hatA_eq l,
          append_pref (b : ℝ) hatB (fun t r ↦ r * (t.2.1 : ℝ)) inv.hatB_eq l]
        rcases lt_or_ge l.1 acc.length with hl | hl
        · simpa [acc', hl, List.getElem_append_left hl] using inv.step_nonDom ⟨l.1, hl⟩
        · rcases fin_last hl with rfl; simpa [acc'] using hnondom }⟩

/-- Termination condition at the final step of `longToShortAux`. -/
private inductive TermCond {n : ℕ} (R N : ℕ)
    (hatA : Fin n → ℝ) (hatB : ℝ) (remA : Fin n → ℤ) (remB : ℤ)
    (aLast : Fin n → ℤ) (bLast : ℤ) : Prop
  | dom (hdom : RDom R N aLast bLast hatA hatB) (hnormA : intLinfNorm aLast ≤ N ^ n)
      (happrox : IsDiophantineApprox N hatA aLast) :
      TermCond R N hatA hatB remA remB aLast bLast
  | exit (hhatA : ‖hatA‖ ≤ (10 * n * N ^ n : ℝ))
      (ha : aLast = remA) (hb : bLast = clampFinalRHS R remA remB) :
      TermCond R N hatA hatB remA remB aLast bLast

private lemma sum_dotProduct_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i ∈ s, f i) ⬝ᵥ x = ∑ i ∈ s, f i ⬝ᵥ x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Finset.sum_cons, add_dotProduct, ih]

private lemma subSeq_tail_bound {n M : ℕ} (hM : 1 ≤ M) (entries : List ((Fin n → ℤ) × ℤ × ℝ))
    (l : Fin entries.length) {x : Fin n → ℝ}
    (hle : intToReal (mkSubSeq M entries).a' ⬝ᵥ x ≤ ((mkSubSeq M entries).b' : ℝ))
    (hprefix : ∀ i : Fin entries.length, i.1 < l.1 →
      intToReal ((mkSubSeq M entries).aSeq i) ⬝ᵥ x = ((mkSubSeq M entries).bSeq i : ℝ)) :
    intToReal ((mkSubSeq M entries).aSeq l) ⬝ᵥ x ≤ ((mkSubSeq M entries).bSeq l : ℝ) +
      ∑ i : Fin entries.length,
        if l.1 < i.1 then
          ((M ^ (i.1 - l.1) : ℕ) : ℝ)⁻¹ *
            (((mkSubSeq M entries).bSeq i : ℝ) - intToReal ((mkSubSeq M entries).aSeq i) ⬝ᵥ x)
        else 0 := by
  set S := mkSubSeq M entries
  let g : Fin entries.length → ℝ := fun i ↦
    ((M ^ (entries.length - 1 - i.1) : ℕ) : ℝ) * (intToReal (S.aSeq i) ⬝ᵥ x - (S.bSeq i : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpow_pos : (0 : ℝ) < ((M ^ (entries.length - 1 - l.1) : ℕ) : ℝ) := by
    push_cast; exact pow_pos hMpos _
  have hsum_eq : intToReal S.a' ⬝ᵥ x - (S.b' : ℝ) = ∑ i : Fin entries.length, g i := by
    dsimp only [S, g, mkSubSeq]
    rw [intToReal_sum, sum_dotProduct_left, Int.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intToReal_smul, smul_dotProduct, smul_eq_mul]; push_cast; ring
  have hsplit : (∑ i : Fin entries.length, g i) =
      g l + ∑ i : Fin entries.length, if l.1 < i.1 then g i else 0 := by
    have hterm : ∀ i : Fin entries.length, g i = (if i.1 = l.1 then g l else 0) +
        (if l.1 < i.1 then g i else 0) + (if i.1 < l.1 then g i else 0) := fun i ↦ by
      rcases lt_trichotomy i.1 l.1 with hlt | heq | hgt
      · simp [hlt, show ¬ i.1 = l.1 by omega, show ¬ l.1 < i.1 by omega]
      · obtain rfl : i = l := Fin.ext heq; simp
      · simp [hgt, show ¬ i.1 = l.1 by omega, show ¬ i.1 < l.1 by omega]
    have hself : (∑ i : Fin entries.length, if i.1 = l.1 then g l else 0) = g l := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro j _ hj; simp [Fin.val_ne_of_ne hj]
      · exact fun h ↦ False.elim (h (Finset.mem_univ l))
    have hpref0 : (∑ i : Fin entries.length, if i.1 < l.1 then g i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with hil
        · dsimp only [g]; rw [hprefix i hil, sub_self, mul_zero]
        · rfl
    calc (∑ i : Fin entries.length, g i)
        = (∑ i : Fin entries.length, if i.1 = l.1 then g l else 0) +
            (∑ i : Fin entries.length, if l.1 < i.1 then g i else 0) +
            (∑ i : Fin entries.length, if i.1 < l.1 then g i else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = g l + ∑ i : Fin entries.length, if l.1 < i.1 then g i else 0 := by
          rw [hself, hpref0, add_zero]
  have hmul_le : g l ≤ ∑ i : Fin entries.length,
      if l.1 < i.1 then
        ((M ^ (entries.length - 1 - i.1) : ℕ) : ℝ) * ((S.bSeq i : ℝ) - intToReal (S.aSeq i) ⬝ᵥ x)
      else 0 := by
    have hneg : -(∑ i : Fin entries.length, if l.1 < i.1 then g i else 0) =
        ∑ i : Fin entries.length, if l.1 < i.1 then
          ((M ^ (entries.length - 1 - i.1) : ℕ) : ℝ) * ((S.bSeq i : ℝ) - intToReal (S.aSeq i) ⬝ᵥ x)
        else 0 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    linarith [hsum_eq, hsplit, hneg, hle]
  have hdiv : intToReal (S.aSeq l) ⬝ᵥ x - (S.bSeq l : ℝ) ≤
      ∑ i : Fin entries.length, if l.1 < i.1 then
        ((M ^ (i.1 - l.1) : ℕ) : ℝ)⁻¹ * ((S.bSeq i : ℝ) - intToReal (S.aSeq i) ⬝ᵥ x) else 0 := by
    have h1 := div_le_div_of_nonneg_right hmul_le (le_of_lt hpow_pos)
    dsimp only [g] at h1
    rw [mul_div_cancel_left₀ _ (ne_of_gt hpow_pos), Finset.sum_div] at h1
    refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    split_ifs with hli
    · have hik : i.1 ≤ entries.length - 1 := Nat.le_pred_of_lt i.2
      have hpow_eq : ((M ^ (entries.length - 1 - l.1) : ℕ) : ℝ) =
          ((M ^ (entries.length - 1 - i.1) : ℕ) : ℝ) * ((M ^ (i.1 - l.1) : ℕ) : ℝ) := by
        rw [show entries.length - 1 - l.1 = (entries.length - 1 - i.1) + (i.1 - l.1) by omega,
          pow_add, Nat.cast_mul]
      have hp1 : ((M ^ (entries.length - 1 - i.1) : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt (by push_cast; exact pow_pos hMpos _)
      have hp2 : ((M ^ (i.1 - l.1) : ℕ) : ℝ) ≠ 0 := ne_of_gt (by push_cast; exact pow_pos hMpos _)
      rw [hpow_eq]; field_simp
    · simp
  linarith

private lemma inv_prefix_dotProduct_sub {n : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (acc : List ((Fin n → ℤ) × ℤ × ℝ)) (alphas : Fin acc.length → ℝ)
    (l : Fin acc.length) (x : Fin n → ℝ)
    (hpref : ∀ i : Fin acc.length, i.1 < l.1 → intToReal acc[i].1 ⬝ᵥ x = (acc[i].2.1 : ℝ)) :
    (intToReal a - ∑ i : Fin acc.length,
        if i.1 < l.1 then alphas i • intToReal acc[i].1 else 0) ⬝ᵥ x -
      ((b : ℝ) - ∑ i : Fin acc.length,
        if i.1 < l.1 then alphas i * (acc[i].2.1 : ℝ) else 0) =
    intToReal a ⬝ᵥ x - (b : ℝ) := by
  rw [sub_dotProduct, sum_dotProduct_left]
  have hsum : (∑ i : Fin acc.length,
      (if i.1 < l.1 then alphas i • intToReal acc[i].1 else 0) ⬝ᵥ x) =
      ∑ i : Fin acc.length, if i.1 < l.1 then alphas i * (acc[i].2.1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with hil
      · rw [smul_dotProduct, smul_eq_mul, hpref i hil]
      · simp
  rw [hsum]; ring

private lemma inv_full_dotProduct_sub {n R N : ℕ} {a : Fin n → ℤ} {b : ℤ}
    {hatA : Fin n → ℝ} {hatB : ℝ} {remA : Fin n → ℤ} {remB : ℤ}
    {acc : List ((Fin n → ℤ) × ℤ × ℝ)} {alphas : Fin acc.length → ℝ}
    (inv : LongToShortInv R N a b hatA hatB remA remB acc alphas) (x : Fin n → ℝ)
    (hpref : ∀ i : Fin acc.length, intToReal acc[i].1 ⬝ᵥ x = (acc[i].2.1 : ℝ)) :
    hatA ⬝ᵥ x - hatB = intToReal a ⬝ᵥ x - (b : ℝ) ∧
      intToReal remA ⬝ᵥ x - (remB : ℝ) = intToReal a ⬝ᵥ x - (b : ℝ) := by
  constructor
  · rw [inv.hatA_eq, inv.hatB_eq, sub_dotProduct, sum_dotProduct_left]
    have hsum : (∑ i : Fin acc.length, (alphas i • intToReal acc[i].1) ⬝ᵥ x) =
        ∑ i : Fin acc.length, alphas i * (acc[i].2.1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [smul_dotProduct, smul_eq_mul, hpref i]
    rw [hsum]; ring
  · rw [inv.remA_eq, inv.remB_eq, intToReal_sub, intToReal_sum, sub_dotProduct, sum_dotProduct_left,
      Int.cast_sub, Int.cast_sum]
    have hsum : (∑ i : Fin acc.length, intToReal (symRound (alphas i) • acc[i].1) ⬝ᵥ x) =
        ∑ i : Fin acc.length, ((symRound (alphas i) * acc[i].2.1 : ℤ) : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [intToReal_smul, smul_dotProduct, smul_eq_mul, hpref i]; push_cast; ring
    rw [hsum]; ring

private lemma inv_remA_norm_le_gen {n R N : ℕ} (K : ℕ) {a : Fin n → ℤ} {b : ℤ}
    {hatA : Fin n → ℝ} {hatB : ℝ} {remA : Fin n → ℤ} {remB : ℤ}
    {acc : List ((Fin n → ℤ) × ℤ × ℝ)} {alphas : Fin acc.length → ℝ}
    (inv : LongToShortInv R N a b hatA hatB remA remB acc alphas)
    (hhatA : ‖hatA‖ ≤ (K * N ^ n : ℝ)) :
    intLinfNorm remA ≤ (K + n) * N ^ n := by
  have hacc_le : acc.length ≤ n := by have := inv.len_add_nnz; omega
  have hdiff : intToReal remA =
      hatA + ∑ i : Fin acc.length, (alphas i - (symRound (alphas i) : ℝ)) • intToReal acc[i].1 := by
    rw [inv.remA_eq, inv.hatA_eq, intToReal_sub, intToReal_sum]
    have hcast : (∑ i : Fin acc.length, intToReal (symRound (alphas i) • acc[i].1)) =
        ∑ i : Fin acc.length, (symRound (alphas i) : ℝ) • intToReal acc[i].1 :=
      Finset.sum_congr rfl fun i _ ↦ intToReal_smul (symRound (alphas i)) acc[i].1
    rw [hcast]; ext j
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum_j : (∑ i : Fin acc.length, alphas i * intToReal acc[i].1 j) =
        (∑ i : Fin acc.length, (alphas i - (symRound (alphas i) : ℝ)) * intToReal acc[i].1 j) +
        ∑ i : Fin acc.length, (symRound (alphas i) : ℝ) * intToReal acc[i].1 j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hreal : ((intLinfNorm remA : ℕ) : ℝ) ≤ (((K + n) * N ^ n : ℕ) : ℝ) := by
    rw [← norm_intToReal_eq, hdiff]
    calc ‖hatA + ∑ i : Fin acc.length,
            (alphas i - (symRound (alphas i) : ℝ)) • intToReal acc[i].1‖
        ≤ ‖hatA‖ + ∑ i : Fin acc.length,
            ‖(alphas i - (symRound (alphas i) : ℝ)) • intToReal acc[i].1‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ (K * N ^ n : ℝ) + ∑ _i : Fin acc.length, (1 : ℝ) * (N ^ n : ℝ) :=
          add_le_add hhatA (Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, norm_intToReal_eq, Real.norm_eq_abs]
            exact mul_le_mul ((abs_sub_symRound_le_half _).trans (by norm_num))
              (by exact_mod_cast inv.aSeq_norm i) (Nat.cast_nonneg _) zero_le_one)
      _ = (K * N ^ n : ℝ) + (acc.length : ℝ) * (N ^ n : ℝ) := by simp
      _ ≤ (K * N ^ n : ℝ) + (n : ℝ) * (N ^ n : ℝ) := by gcongr
      _ = (((K + n) * N ^ n : ℕ) : ℝ) := by push_cast; ring
  exact_mod_cast hreal

private lemma inv_remA_norm_le {n R N : ℕ} {a : Fin n → ℤ} {b : ℤ}
    {hatA : Fin n → ℝ} {hatB : ℝ} {remA : Fin n → ℤ} {remB : ℤ}
    {acc : List ((Fin n → ℤ) × ℤ × ℝ)} {alphas : Fin acc.length → ℝ}
    (inv : LongToShortInv R N a b hatA hatB remA remB acc alphas)
    (hhatA : ‖hatA‖ ≤ (10 * n * N ^ n : ℝ)) :
    intLinfNorm remA ≤ 11 * n * N ^ n := by
  simpa [show 10 * n + n = 11 * n by ring] using
    inv_remA_norm_le_gen (10 * n) inv (by simpa [mul_assoc] using hhatA)

private lemma longToShortAux_term {n R N : ℕ} (M : ℕ) {a : Fin n → ℤ} {b : ℤ}
    (hN : 1 ≤ N) (hRN : 4 * R < N) :
    ∀ (m : ℕ) (hatA : Fin n → ℝ), nnzReal hatA = m →
      ∀ (hatB : ℝ) (remA : Fin n → ℤ) (remB : ℤ)
        (acc : List ((Fin n → ℤ) × ℤ × ℝ)) (alphas : Fin acc.length → ℝ),
        LongToShortInv R N a b hatA hatB remA remB acc alphas →
        ∃ (hatA_f : Fin n → ℝ) (hatB_f : ℝ) (remA_f : Fin n → ℤ) (remB_f : ℤ)
          (acc_f : List ((Fin n → ℤ) × ℤ × ℝ)) (alphas_f : Fin acc_f.length → ℝ)
          (aLast : Fin n → ℤ) (bLast : ℤ),
          longToShortAux R N M hatA hatB remA remB acc =
            mkSubSeq M (acc_f ++ [(aLast, bLast, 0)]) ∧
          LongToShortInv R N a b hatA_f hatB_f remA_f remB_f acc_f alphas_f ∧
          TermCond R N hatA_f hatB_f remA_f remB_f aLast bLast := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hatA hm hatB remA remB acc alphas inv
    rw [longToShortAux]
    by_cases hloop : (10 * n * N ^ n : ℝ) < ‖hatA‖ ∧ 1 ≤ N
    · simp only [hloop]
      have hne : hatA ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (by positivity) hloop.1)
      let a_j := diophantineApprox N hatA
      let b_j := approxRHS R N a_j hatA hatB
      by_cases hdom : RDom R N a_j b_j hatA hatB
      · simp only [a_j, b_j, hdom]
        exact ⟨hatA, hatB, remA, remB, acc, alphas, a_j, b_j, rfl, inv,
          TermCond.dom hdom (intLinfNorm_diophantineApprox_le N hatA)
            (isDiophantineApprox_diophantineApprox hne hN)⟩
      · simp only [a_j, b_j, hdom]
        obtain ⟨alphas', inv'⟩ := longToShortInv_step inv hN hRN hloop.1 hdom
        exact ih _ (hm ▸ nnzReal_next_lt hloop.1 hN) _ rfl _ _ _ _ alphas' inv'
    · simp only [hloop]
      exact ⟨hatA, hatB, remA, remB, acc, alphas, remA, clampFinalRHS R remA remB, rfl, inv,
        TermCond.exit (le_of_not_gt fun hgt ↦ hloop ⟨hgt, hN⟩) rfl rfl⟩

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s _ ih =>
    simpa [Finset.sum_cons] using le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma clampFinalRHS_le_max_zero {n : ℕ} (R : ℕ) (a_k : Fin n → ℤ) (tildeB : ℤ) :
    clampFinalRHS R a_k tildeB ≤ max 0 tildeB := by
  simp only [clampFinalRHS]
  have : 0 ≤ (R * intLinfNorm a_k : ℤ) := Int.natCast_nonneg _
  split_ifs <;> omega

private lemma clampFinalRHS_sound {n : ℕ} {R : ℕ} {a_k : Fin n → ℤ} {tildeB : ℤ} {x : Fin n → ℝ}
    (hx : x ∈ l1Ball n (R : ℝ)) (hle : intToReal a_k ⬝ᵥ x ≤ (clampFinalRHS R a_k tildeB : ℝ)) :
    intToReal a_k ⬝ᵥ x ≤ (tildeB : ℝ) := by
  have habs : |intToReal a_k ⬝ᵥ x| ≤ (R : ℝ) * (intLinfNorm a_k : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (mem_l1Ball_iff.mp hx) (Nat.cast_nonneg (intLinfNorm a_k))
    linarith [abs_intToReal_dotProduct_le a_k x,
      show (intLinfNorm a_k : ℝ) * (R : ℝ) = (R : ℝ) * (intLinfNorm a_k : ℝ) by ring]
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  simp only [clampFinalRHS] at hle
  split_ifs at hle with h1 h2
  · exact le_trans hhi (by exact_mod_cast h1)
  · push_cast at hle; linarith
  · exact hle

private lemma b_sub_dotProduct_le {n R : ℕ} {c : Fin n → ℤ} {d : ℤ} {K : ℕ}
    (hc : intLinfNorm c ≤ K) (hd : d.natAbs ≤ R * intLinfNorm c + 1)
    {x : Fin n → ℝ} (hx : x ∈ l1Ball n (R : ℝ)) :
    (d : ℝ) - intToReal c ⬝ᵥ x ≤ 2 * ((R : ℝ) * (K : ℝ)) + 1 := by
  have hd1 : (d : ℝ) ≤ (d.natAbs : ℝ) := by
    simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (by omega : d ≤ (d.natAbs : ℤ))
  have hd2 : (d.natAbs : ℝ) ≤ (R : ℝ) * (K : ℝ) + 1 := by
    exact_mod_cast le_trans hd (Nat.add_le_add_right (Nat.mul_le_mul_left R hc) 1)
  have hx1 := (abs_le.mp (abs_intToReal_dotProduct_le c x)).1
  have hx2 : (intLinfNorm c : ℝ) * realL1Norm x ≤ (K : ℝ) * (R : ℝ) :=
    mul_le_mul (by exact_mod_cast hc) (mem_l1Ball_iff.mp hx) (realL1Norm_nonneg x)
      (Nat.cast_nonneg K)
  linarith [show (K : ℝ) * (R : ℝ) = (R : ℝ) * (K : ℝ) by ring]

private lemma sum_fin_eq_prefix_add_last {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : Fin k → M) (l : Fin k) (hl : l.1 + 1 = k) :
    (∑ i : Fin k, f i) = (∑ i : Fin k, if i.1 < l.1 then f i else 0) + f l := by
  rw [show f l = ∑ i : Fin k, if i = l then f i else 0 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = l
  · subst hi; simp
  · simp [hi, show i.1 < l.1 by have := i.2; have := Fin.val_ne_of_ne hi; omega]

private lemma mkSubSeq_norm_bounds {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2)) {a : Fin n → ℤ} {b : ℤ}
    {hatA : Fin n → ℝ} {hatB : ℝ} {remA : Fin n → ℤ} {remB : ℤ}
    {acc : List ((Fin n → ℤ) × ℤ × ℝ)} {alphas : Fin acc.length → ℝ}
    {aLast : Fin n → ℤ} {bLast : ℤ}
    (inv : LongToShortInv R N a b hatA hatB remA remB acc alphas)
    (hterm : TermCond R N hatA hatB remA remB aLast bLast) :
    let S := mkSubSeq M (acc ++ [(aLast, bLast, 0)])
    intLinfNorm aLast ≤ 11 * n * N ^ n ∧
    bLast.natAbs ≤ R * intLinfNorm aLast + 1 ∧
    intLinfNorm S.a' ≤ N ^ n * M ^ (n + 1) ∧
    S.b'.natAbs ≤ R * N ^ n * M ^ (n + 1) ∧
    (∀ i : Fin S.k, intLinfNorm (S.aSeq i) ≤ 11 * n * N ^ n) ∧
    (∀ i : Fin S.k, (S.bSeq i).natAbs ≤ R * intLinfNorm (S.aSeq i) + 1) := by
  dsimp only
  set entries := acc ++ [(aLast, bLast, 0)]
  set S := mkSubSeq M entries
  have hlen : entries.length = acc.length + 1 := by simp [entries]
  have hacc_le : acc.length ≤ n := by have := inv.len_add_nnz; omega
  have hN10 : 10 ≤ N := by rw [hN]; nlinarith
  have hNn10 : 10 ≤ N ^ n := le_trans hN10 (Nat.le_self_pow (by omega) N)
  have hM_ge : 100 * n * R * N ^ n ≤ M := by
    have hNN : 100 * n * R ≤ N * N := by rw [hN]; nlinarith
    rw [hM, ← hN, pow_add, sq]; clear hM hN; nlinarith
  clear hM hN
  have hRNn_pos : 0 < R * N ^ n := Nat.mul_pos hR (by omega)
  have hn_le_M : 100 * n ≤ M := le_trans (by
    simpa [Nat.mul_assoc] using Nat.le_mul_of_pos_right (100 * n) hRNn_pos) hM_ge
  have hM1 : 1 ≤ M := by omega
  have hMn1 : 1 ≤ M ^ n := Nat.one_le_pow n M hM1
  have hsum_pow : (∑ i : Fin acc.length, M ^ (acc.length - i.1)) ≤ n * M ^ n :=
    calc ∑ i : Fin acc.length, M ^ (acc.length - i.1)
        ≤ ∑ _i : Fin acc.length, M ^ n :=
          Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_right hM1 (by omega)
      _ = acc.length * M ^ n := by simp
      _ ≤ n * M ^ n := Nat.mul_le_mul_right _ hacc_le
  have haLast : intLinfNorm aLast ≤ 11 * n * N ^ n := by
    cases hterm with
    | dom _ hnormA _ => exact le_trans hnormA (Nat.le_mul_of_pos_left _ (by omega))
    | exit hhatA haL _ => rw [haL]; exact inv_remA_norm_le inv hhatA
  have hbLast : bLast.natAbs ≤ R * intLinfNorm aLast + 1 := by
    cases hterm with
    | dom hdom _ _ => exact rDom_natAbs_le hdom
    | exit _ haL hbL => rw [haL, hbL]; exact natAbs_clampFinalRHS_le R remA remB
  refine ⟨haLast, hbLast, ?_, ?_, ?_, ?_⟩
  · rw [intLinfNorm_le_iff]; intro j
    have ha'j : S.a' j = (∑ i : Fin acc.length, (M ^ (acc.length - i.1) : ℤ) * acc[i].1 j) +
        aLast j := by
      dsimp only [S, mkSubSeq]; rw [Finset.sum_apply]
      simpa [hlen, smul_eq_mul] using sum_fin_append_singleton acc (aLast, bLast, 0)
        (fun r t ↦ (M ^ (acc.length - r) : ℤ) * t.1 j)
    have h1 : (S.a' j).natAbs ≤ (∑ i : Fin acc.length, M ^ (acc.length - i.1)) * N ^ n +
        11 * n * N ^ n := by
      rw [ha'j, Finset.sum_mul]
      refine le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_
        (le_trans (natAbs_le_intLinfNorm _ j) haLast))
      refine le_trans (natAbs_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (le_trans (natAbs_le_intLinfNorm _ j) (inv.aSeq_norm i))
    calc (S.a' j).natAbs
        ≤ (n * M ^ n) * N ^ n + (11 * n * M ^ n) * N ^ n :=
          le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_right _ hsum_pow)
            (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hMn1)))
      _ = N ^ n * ((12 * n) * M ^ n) := by ring
      _ ≤ N ^ n * (M * M ^ n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = N ^ n * M ^ (n + 1) := by rw [pow_succ']
  · have hb'eq : S.b' = (∑ i : Fin acc.length, (M ^ (acc.length - i.1) : ℤ) * acc[i].2.1) +
        bLast := by
      dsimp only [S, mkSubSeq]
      simpa [hlen] using sum_fin_append_singleton acc (aLast, bLast, 0)
        (fun r t ↦ (M ^ (acc.length - r) : ℤ) * t.2.1)
    have hnRN : 1 ≤ n * (R * N ^ n) := Nat.mul_pos hn hRNn_pos
    have hbLast_bound : bLast.natAbs ≤ (12 * n) * (R * N ^ n) := by
      have hmul := Nat.mul_le_mul_left R haLast
      have : R * (11 * n * N ^ n) = 11 * (n * (R * N ^ n)) := by ring
      have : (12 * n) * (R * N ^ n) = 12 * (n * (R * N ^ n)) := by ring
      omega
    have h1 : S.b'.natAbs ≤
        (∑ i : Fin acc.length, M ^ (acc.length - i.1)) * (2 * (R * N ^ n)) +
          (12 * n) * (R * N ^ n) := by
      rw [hb'eq, Finset.sum_mul]
      refine le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ hbLast_bound)
      refine le_trans (natAbs_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hib := le_trans (inv.bSeq_norm i)
        (Nat.add_le_add_right (Nat.mul_le_mul_left R (inv.aSeq_norm i)) 1)
      exact Nat.mul_le_mul_left _ (le_trans hib (by omega))
    have hrw : (∑ i : Fin acc.length, M ^ (acc.length - i.1)) * (2 * (R * N ^ n)) +
        (12 * n) * (R * N ^ n) =
        (2 * ∑ i : Fin acc.length, M ^ (acc.length - i.1) + 12 * n) * (R * N ^ n) := by ring
    calc S.b'.natAbs
        ≤ (2 * ∑ i : Fin acc.length, M ^ (acc.length - i.1) + 12 * n) * (R * N ^ n) := hrw ▸ h1
      _ ≤ (2 * (n * M ^ n) + 12 * n * M ^ n) * (R * N ^ n) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left 2 hsum_pow)
            (Nat.le_mul_of_pos_right _ hMn1))
      _ = R * N ^ n * ((14 * n) * M ^ n) := by ring
      _ ≤ R * N ^ n * (M * M ^ n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = R * N ^ n * M ^ (n + 1) := by rw [pow_succ']
  · intro i; rcases lt_or_ge i.1 acc.length with hi | hi
    · simpa [S, mkSubSeq, entries, List.getElem_append_left hi] using
        le_trans (inv.aSeq_norm ⟨i.1, hi⟩) (Nat.le_mul_of_pos_left _ (by omega))
    · have hieq : i.1 = acc.length := by have := i.2; dsimp [S, mkSubSeq] at this; omega
      simpa [S, mkSubSeq, entries, hieq] using haLast
  · intro i; rcases lt_or_ge i.1 acc.length with hi | hi
    · simpa [S, mkSubSeq, entries, List.getElem_append_left hi] using inv.bSeq_norm ⟨i.1, hi⟩
    · have hieq : i.1 = acc.length := by have := i.2; dsimp [S, mkSubSeq] at this; omega
      simpa [S, mkSubSeq, entries, hieq] using hbLast

private lemma mkSubSeq_prop3_lt {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN10 : 10 ≤ N) (hM1000 : 1000 ≤ M)
    (hN_real : (N : ℝ) = 10 * (n : ℝ) * (R : ℝ))
    (hRN_eq : (R : ℝ) / (N : ℝ) = 1 / (10 * (n : ℝ))) {a : Fin n → ℤ} {b : ℤ}
    {hatA : Fin n → ℝ} {hatB : ℝ} {remA : Fin n → ℤ} {remB : ℤ}
    {acc : List ((Fin n → ℤ) × ℤ × ℝ)} {alphas : Fin acc.length → ℝ}
    {aLast : Fin n → ℤ} {bLast : ℤ}
    (inv : LongToShortInv R N a b hatA hatB remA remB acc alphas)
    (hterm : TermCond R N hatA hatB remA remB aLast bLast)
    (haLast : intLinfNorm aLast ≤ 11 * n * N ^ n)
    (hbLast : bLast.natAbs ≤ R * intLinfNorm aLast + 1)
    (hdivM : ∀ (C : ℝ) (e : ℕ), 0 ≤ C → 1 ≤ e →
      ((M ^ e : ℕ) : ℝ)⁻¹ * (C * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) ≤ C / (100 * (n : ℝ)))
    (l' : Fin acc.length) {x : Fin n → ℝ} (hx : x ∈ l1Ball n (R : ℝ))
    (hpref_acc : ∀ i : Fin acc.length, i.1 < l'.1 → intToReal acc[i].1 ⬝ᵥ x = (acc[i].2.1 : ℝ))
    (hsub : intToReal acc[l'].1 ⬝ᵥ x ≤ (acc[l'].2.1 : ℝ) + 3 / (100 * (n : ℝ)) +
      ((M ^ (acc.length - l'.1) : ℕ) : ℝ)⁻¹ * ((bLast : ℝ) - intToReal aLast ⬝ᵥ x)) :
    intToReal a ⬝ᵥ x ≤ (b : ℝ) + 2 * alphas l' / (5 * (n : ℝ)) := by
  have hacc_le : acc.length ≤ n := by have := inv.len_add_nnz; omega
  have hNn10 : 10 ≤ N ^ n := le_trans hN10 (Nat.le_self_pow (by omega) N)
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR1_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRNn1 : (1 : ℝ) ≤ (R : ℝ) * (N ^ n : ℝ) :=
    one_le_mul_of_one_le_of_one_le hR1_real (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N)))
  have hRNn_le : (R : ℝ) * (N ^ n : ℝ) ≤ (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) := by
    simpa [mul_assoc] using le_mul_of_one_le_left (by positivity) hn1_real
  have h1NR : (1 : ℝ) ≤ (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) := le_trans hRNn1 hRNn_le
  have hlast23 : (bLast : ℝ) - intToReal aLast ⬝ᵥ x ≤ 23 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) := by
    have h1 := b_sub_dotProduct_le haLast hbLast hx; push_cast at h1
    linarith [h1, h1NR,
      show 2 * ((R : ℝ) * (11 * (n : ℝ) * (N ^ n : ℝ))) =
        22 * ((n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) by ring,
      show 23 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) =
        23 * ((n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) by ring]
  set hatA_l := intToReal a -
    ∑ i : Fin acc.length, if i.1 < l'.1 then alphas i • intToReal acc[i].1 else 0
  set hatB_l := (b : ℝ) -
    ∑ i : Fin acc.length, if i.1 < l'.1 then alphas i * (acc[i].2.1 : ℝ) else 0
  have hdiff_eq := inv_prefix_dotProduct_sub a b acc alphas l' x hpref_acc
  have happrox_l := inv.step_approx l'
  have hslope_l := inv.step_slope l'
  have hα_gt := inv.alpha_gt l'
  have hα_pos : 0 < alphas l' := lt_trans (by positivity) hα_gt
  set tailTerm := ((M ^ (acc.length - l'.1) : ℕ) : ℝ)⁻¹ * ((bLast : ℝ) - intToReal aLast ⬝ᵥ x)
  have hsub' : intToReal acc[l'].1 ⬝ᵥ x ≤
      (acc[l'].2.1 : ℝ) + 3 / (100 * (n : ℝ)) + tailTerm := hsub
  rcases le_or_gt (alphas l' * (acc[l'].2.1 : ℝ)) hatB_l with hB_ge | hB_lt
  · have hs : tailTerm ≤ 23 / (100 * (n : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left hlast23 (by positivity))
        (hdivM 23 (acc.length - l'.1) (by norm_num) (by omega))
    have hadd : (3 : ℝ) / (100 * (n : ℝ)) + 23 / (100 * (n : ℝ)) = 26 / (100 * (n : ℝ)) := by ring
    have hdot := dotProduct_le_of_le happrox_l _ hx
      (by linarith [hsub', hs, hadd] :
        intToReal acc[l'].1 ⬝ᵥ x ≤ (acc[l'].2.1 : ℝ) + 26 / (100 * (n : ℝ)))
    rw [← hslope_l, hRN_eq] at hdot
    have hrw : alphas l' * ((acc[l'].2.1 : ℝ) + 26 / (100 * (n : ℝ)) + 1 / (10 * (n : ℝ))) =
        alphas l' * (acc[l'].2.1 : ℝ) + 36 * (alphas l' / (100 * (n : ℝ))) := by ring
    have hrw2 : 2 * alphas l' / (5 * (n : ℝ)) = 40 * (alphas l' / (100 * (n : ℝ))) := by ring
    have : 0 ≤ alphas l' / (100 * (n : ℝ)) := by positivity
    linarith
  · obtain ⟨_, _, _, y, ⟨_, hy_hi⟩, ⟨hy_L, _⟩⟩ := inv.step_nonDom l'
    rw [← hslope_l, hRN_eq] at hy_L
    have finish_from : ∀ (c₁ c₂ : ℝ), 1 ≤ c₁ * (alphas l' / (100 * (n : ℝ))) →
        tailTerm ≤ c₂ / (100 * (n : ℝ)) → c₁ + c₂ + 23 ≤ 40 →
        intToReal a ⬝ᵥ x ≤ (b : ℝ) + 2 * alphas l' / (5 * (n : ℝ)) := by
      intro c₁ c₂ hc₁ hc₂ hsum
      have hadd : (3 : ℝ) / (100 * (n : ℝ)) + c₂ / (100 * (n : ℝ)) =
          (3 + c₂) / (100 * (n : ℝ)) := by ring
      have hdot := dotProduct_le_of_le happrox_l _ hx
        (by linarith [hsub', hc₂, hadd] :
          intToReal acc[l'].1 ⬝ᵥ x ≤ (acc[l'].2.1 : ℝ) + (3 + c₂) / (100 * (n : ℝ)))
      rw [← hslope_l, hRN_eq] at hdot
      have hid : alphas l' * ((acc[l'].2.1 : ℝ) + (3 + c₂) / (100 * (n : ℝ)) +
          1 / (10 * (n : ℝ))) = alphas l' * ((acc[l'].2.1 : ℝ) - 1 / (10 * (n : ℝ))) +
          (c₂ + 23) * (alphas l' / (100 * (n : ℝ))) := by ring
      have hrw2 : 2 * alphas l' / (5 * (n : ℝ)) = 40 * (alphas l' / (100 * (n : ℝ))) := by ring
      have hmul_sum : (c₁ + c₂ + 23) * (alphas l' / (100 * (n : ℝ))) ≤
          40 * (alphas l' / (100 * (n : ℝ))) := mul_le_mul_of_nonneg_right hsum (by positivity)
      have hlin : c₁ * (alphas l' / (100 * (n : ℝ))) + (c₂ + 23) * (alphas l' / (100 * (n : ℝ))) =
          (c₁ + c₂ + 23) * (alphas l' / (100 * (n : ℝ))) := by ring
      linarith
    have hc10 : 1 ≤ 10 * (alphas l' / (100 * (n : ℝ))) := by
      rw [show 10 * (alphas l' / (100 * (n : ℝ))) = alphas l' / (10 * (n : ℝ)) by ring,
        le_div_iff₀ (by positivity)]; linarith
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt l'.2) with hl2 | hl_last
    · have hM2_nat : 1000 * M ≤ M ^ (acc.length - l'.1) :=
        le_trans (by rw [sq]; exact Nat.mul_le_mul_right M hM1000)
          (Nat.pow_le_pow_right hM1 (by omega))
      have hM2 : 1000 * (M : ℝ) ≤ ((M ^ (acc.length - l'.1) : ℕ) : ℝ) := by exact_mod_cast hM2_nat
      have hs : tailTerm ≤ 7 / (100 * (n : ℝ)) := by
        have h1 : tailTerm ≤ (1000 * (M : ℝ))⁻¹ * (23 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) :=
          le_trans (mul_le_mul_of_nonneg_left hlast23 (by positivity))
            (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hM2) (by positivity))
        have h2 : (1000 * (M : ℝ))⁻¹ * (23 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) ≤
            ((M ^ 1 : ℕ) : ℝ)⁻¹ * (7 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) := by
          rw [mul_inv, pow_one]
          have hnonneg : 0 ≤ (M : ℝ)⁻¹ * ((n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) := by positivity
          linarith [show (1000 : ℝ)⁻¹ * (M : ℝ)⁻¹ * (23 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) =
              (23 / 1000) * ((M : ℝ)⁻¹ * ((n : ℝ) * (R : ℝ) * (N ^ n : ℝ))) by ring,
            show (M : ℝ)⁻¹ * (7 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) =
              7 * ((M : ℝ)⁻¹ * ((n : ℝ) * (R : ℝ) * (N ^ n : ℝ))) by ring]
        exact le_trans (le_trans h1 h2) (hdivM 7 1 (by norm_num) le_rfl)
      exact finish_from 10 7 hc10 hs (by norm_num)
    · rcases hterm with ⟨_, hnormA, _⟩ | ⟨_, haL, hbL⟩
      · have hbd := b_sub_dotProduct_le hnormA hbLast hx; push_cast at hbd
        have hbd3 : (bLast : ℝ) - intToReal aLast ⬝ᵥ x ≤ 3 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) := by
          have hm : 3 * ((R : ℝ) * (N ^ n : ℝ)) ≤ 3 * ((n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) :=
            mul_le_mul_of_nonneg_left hRNn_le (by norm_num)
          linarith [hbd, hRNn1, hm,
            show 3 * ((n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) =
              3 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) by ring]
        have hs : tailTerm ≤ 3 / (100 * (n : ℝ)) :=
          le_trans (mul_le_mul_of_nonneg_left hbd3 (by positivity))
            (hdivM 3 (acc.length - l'.1) (by norm_num) (by omega))
        exact finish_from 10 3 hc10 hs (by norm_num)
      · have htail_eq : tailTerm = ((M ^ (acc.length - l'.1) : ℕ) : ℝ)⁻¹ *
            ((clampFinalRHS R remA remB : ℝ) - intToReal remA ⬝ᵥ x) := by
          dsimp only [tailTerm]; rw [haL, hbL]
        rw [haL] at haLast; rw [haL, hbL] at hbLast
        rcases le_or_gt (25 * (n : ℝ)) (alphas l') with hα25 | hα25
        · have hhatB_neg : hatB < 0 := by
            have hsp := sum_fin_eq_prefix_add_last (fun i ↦ alphas i * (acc[i].2.1 : ℝ)) l' hl_last
            linarith [inv.hatB_eq]
          have hremB_le : (remB : ℝ) ≤ 2 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) := by
            have hdiffB : (remB : ℝ) - hatB = ∑ i : Fin acc.length,
                (alphas i - (symRound (alphas i) : ℝ)) * (acc[i].2.1 : ℝ) := by
              rw [inv.remB_eq, inv.hatB_eq, Int.cast_sub, Int.cast_sum]; simp only [Int.cast_mul]
              have hs_eq : (∑ i : Fin acc.length, alphas i * (acc[i].2.1 : ℝ)) =
                  (∑ i : Fin acc.length,
                    (alphas i - (symRound (alphas i) : ℝ)) * (acc[i].2.1 : ℝ)) +
                  ∑ i : Fin acc.length, (symRound (alphas i) : ℝ) * (acc[i].2.1 : ℝ) := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              linarith
            have hsum_le : (∑ i : Fin acc.length,
                (alphas i - (symRound (alphas i) : ℝ)) * (acc[i].2.1 : ℝ)) ≤
                ∑ _i : Fin acc.length, 2 * ((R : ℝ) * (N ^ n : ℝ)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hb_i : |(acc[i].2.1 : ℝ)| ≤ (R : ℝ) * (N ^ n : ℝ) + 1 := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs]
                exact_mod_cast le_trans (inv.bSeq_norm i)
                  (Nat.add_le_add_right (Nat.mul_le_mul_left R (inv.aSeq_norm i)) 1)
              have h1 : |(alphas i - (symRound (alphas i) : ℝ)) * (acc[i].2.1 : ℝ)| ≤
                  1 * ((R : ℝ) * (N ^ n : ℝ) + 1) := by
                rw [abs_mul]
                exact mul_le_mul (le_trans (abs_sub_symRound_le_half _) (by norm_num)) hb_i
                  (abs_nonneg _) zero_le_one
              linarith [le_abs_self ((alphas i - (symRound (alphas i) : ℝ)) * (acc[i].2.1 : ℝ)),
                hRNn1]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul] at hsum_le
            have hlen_mul : (acc.length : ℝ) * (2 * ((R : ℝ) * (N ^ n : ℝ))) ≤
                (n : ℝ) * (2 * ((R : ℝ) * (N ^ n : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hacc_le) (by positivity)
            linarith [hdiffB, hsum_le, hlen_mul, hhatB_neg,
              show (n : ℝ) * (2 * ((R : ℝ) * (N ^ n : ℝ))) =
                2 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) by ring]
          have hbLast_le : (clampFinalRHS R remA remB : ℝ) ≤
              2 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) := by
            have hcl : (clampFinalRHS R remA remB : ℝ) ≤ ((max 0 remB : ℤ) : ℝ) := by
              exact_mod_cast clampFinalRHS_le_max_zero R remA remB
            rw [Int.cast_max, Int.cast_zero] at hcl
            exact le_trans hcl (max_le (by positivity) hremB_le)
          have hax_le : -(intToReal remA ⬝ᵥ x) ≤ 11 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) := by
            have h1 := (abs_le.mp (abs_intToReal_dotProduct_le remA x)).1
            have h2 := mul_le_mul (by exact_mod_cast haLast : (intLinfNorm remA : ℝ) ≤
              ((11 * n * N ^ n : ℕ) : ℝ)) (mem_l1Ball_iff.mp hx) (realL1Norm_nonneg x)
              (Nat.cast_nonneg _)
            push_cast at h2; linarith [h1, h2, show 11 * (n : ℝ) * (N ^ n : ℝ) * (R : ℝ) =
              11 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) by ring]
          have h13 : (clampFinalRHS R remA remB : ℝ) - intToReal remA ⬝ᵥ x ≤
              13 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) := by
            linarith [hbLast_le, hax_le, show 2 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) +
              11 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) =
              13 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) by ring]
          have hs : tailTerm ≤ 13 / (100 * (n : ℝ)) := by
            rw [htail_eq]; exact le_trans (mul_le_mul_of_nonneg_left h13 (by positivity))
              (hdivM 13 (acc.length - l'.1) (by norm_num) (by omega))
          have hc4 : 1 ≤ 4 * (alphas l' / (100 * (n : ℝ))) := by
            rw [show 4 * (alphas l' / (100 * (n : ℝ))) = alphas l' / (25 * (n : ℝ)) by ring,
              le_div_iff₀ (by positivity)]; linarith
          exact finish_from 4 13 hc4 hs (by norm_num)
        · have hhatA_small : ‖hatA‖ ≤ ((1 : ℕ) : ℝ) * (N ^ n : ℝ) := by
            have hsp :=
              sum_fin_eq_prefix_add_last (fun i ↦ alphas i • intToReal acc[i].1) l' hl_last
            have hhatA_eq : hatA = hatA_l - alphas l' • intToReal acc[l'].1 := by
              rw [inv.hatA_eq, hsp, sub_add_eq_sub_sub]
            have hα_inv : ((intLinfNorm acc[l'].1 : ℝ) / ‖hatA_l‖) = (alphas l')⁻¹ := by
              rw [hslope_l, approxSlope_def, inv_div]
            have herr : ‖(alphas l')⁻¹ • hatA_l - intToReal acc[l'].1‖ < 1 / (N : ℝ) := by
              rw [← hα_inv]; exact happrox_l.2.2.2
            have hsmul : hatA = alphas l' • ((alphas l')⁻¹ • hatA_l - intToReal acc[l'].1) := by
              rw [hhatA_eq, smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hα_pos), one_smul]
            have hlt_norm : ‖hatA‖ ≤ alphas l' * (1 / (N : ℝ)) := by
              rw [hsmul, norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
              exact mul_le_mul_of_nonneg_left (le_of_lt herr) (le_of_lt hα_pos)
            have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_real]; positivity
            have hle3 : alphas l' * (1 / (N : ℝ)) ≤ 3 := by
              rw [mul_one_div, div_le_iff₀ hN_pos, hN_real]
              have hnR : (n : ℝ) ≤ (n : ℝ) * (R : ℝ) := le_mul_of_one_le_right hn_pos.le hR1_real
              linarith [show 3 * (10 * (n : ℝ) * (R : ℝ)) = 30 * ((n : ℝ) * (R : ℝ)) by ring]
            have h10N : (10 : ℝ) ≤ (N ^ n : ℝ) := by exact_mod_cast hNn10
            push_cast; linarith
          have hremA_2n : intLinfNorm remA ≤ 2 * n * N ^ n :=
            le_trans (inv_remA_norm_le_gen 1 inv hhatA_small) (Nat.mul_le_mul_right _ (by omega))
          have hbd := b_sub_dotProduct_le hremA_2n hbLast hx; push_cast at hbd
          have hbd5 : (clampFinalRHS R remA remB : ℝ) - intToReal remA ⬝ᵥ x ≤
              5 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) := by
            linarith [hbd, h1NR,
              show 2 * ((R : ℝ) * (2 * (n : ℝ) * (N ^ n : ℝ))) =
                4 * ((n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) by ring,
              show 5 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) =
                5 * ((n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) by ring]
          have hs : tailTerm ≤ 5 / (100 * (n : ℝ)) := by
            rw [htail_eq]; exact le_trans (mul_le_mul_of_nonneg_left hbd5 (by positivity))
              (hdivM 5 (acc.length - l'.1) (by norm_num) (by omega))
          exact finish_from 10 5 hc10 hs (by norm_num)

/-- For `1 ≤ n`, `1 ≤ R`, `N = 10 * n * R`, and `M = (10 * n * R) ^ (n + 2)`, `longToShort`
outputs a valid substitution sequence for `a · x ≤ b`. -/
theorem isValidSubSeq_longToShort {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2)) (a : Fin n → ℤ) (b : ℤ) :
    IsValidSubSeq R N M a b (longToShort R N M a b) := by
  have hN10 : 10 ≤ N := by rw [hN]; nlinarith
  have hN1 : 1 ≤ N := by omega
  have hRN : 4 * R < N := by rw [hN]; nlinarith
  obtain ⟨hatA, hatB, remA, remB, acc, alphas, aLast, bLast, heq, inv, hterm⟩ :=
    longToShortAux_term M hN1 hRN (nnzReal (intToReal a)) (intToReal a) rfl (b : ℝ) a b []
      Fin.elim0 (longToShortInv_base R N a b)
  rw [longToShort, heq]
  set entries := acc ++ [(aLast, bLast, 0)]
  set S := mkSubSeq M entries
  have hSk : S.k = acc.length + 1 := by simp [S, mkSubSeq, entries]
  obtain ⟨haLast, hbLast, ha'N, hb'N, haSeqN, hbSeqN⟩ :=
    mkSubSeq_norm_bounds hn hR hN hM inv hterm
  have hacc_le : acc.length ≤ n := by have := inv.len_add_nnz; omega
  have hM_ge_n2 : 100 * n * n * R * N ^ n ≤ M := by
    have hNN : 100 * n * n * R ≤ N * N := by rw [hN]; nlinarith
    rw [hM, ← hN, pow_add, sq]; clear hM hN; nlinarith
  have hN_real : (N : ℝ) = 10 * (n : ℝ) * (R : ℝ) := by rw [hN]; push_cast; ring
  have hRN_eq : (R : ℝ) / (N : ℝ) = 1 / (10 * (n : ℝ)) := by rw [hN]; push_cast; field_simp
  clear hM hN
  have h10_prod : 10 ≤ n * n * R * N ^ n := by
    simpa using Nat.mul_le_mul (Nat.mul_pos (Nat.mul_pos hn hn) hR)
      (le_trans hN10 (Nat.le_self_pow (by omega) N))
  have hM1000 : 1000 ≤ M :=
    le_trans (by omega : 1000 ≤ 100 * (n * n * R * N ^ n)) (by simpa [Nat.mul_assoc] using hM_ge_n2)
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hRNn1 : (1 : ℝ) ≤ (R : ℝ) * (N ^ n : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hR) (one_le_pow₀ (by exact_mod_cast hN1))
  have h1NR : (1 : ℝ) ≤ (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) :=
    le_trans hRNn1 (by simpa [mul_assoc] using le_mul_of_one_le_left (by positivity) hn1_real)
  have hdivM : ∀ (C : ℝ) (e : ℕ), 0 ≤ C → 1 ≤ e →
      ((M ^ e : ℕ) : ℝ)⁻¹ * (C * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) ≤ C / (100 * (n : ℝ)) := by
    intro C e hC he
    have hpow : M ≤ M ^ e := by simpa using Nat.pow_le_pow_right hM1 he
    have hinv : ((M ^ e : ℕ) : ℝ)⁻¹ ≤ (M : ℝ)⁻¹ := inv_anti₀ hM_pos (by exact_mod_cast hpow)
    refine le_trans (mul_le_mul_of_nonneg_right hinv (by positivity)) ?_
    rw [inv_mul_eq_div, div_le_div_iff₀ hM_pos (by positivity)]
    have hMr : (100 : ℝ) * n * n * R * (N ^ n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_n2
    have hmul := mul_le_mul_of_nonneg_left hMr hC
    linarith [show C * (100 * (n : ℝ) * n * R * (N ^ n : ℝ)) =
      C * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) * (100 * (n : ℝ)) by ring]
  have htail_bound_acc : ∀ (l : Fin S.k) (hl_acc : l.1 < acc.length) {x : Fin n → ℝ},
      x ∈ l1Ball n (R : ℝ) → intToReal S.a' ⬝ᵥ x ≤ (S.b' : ℝ) →
      (∀ i : Fin S.k, i.1 < l.1 → intToReal (S.aSeq i) ⬝ᵥ x = (S.bSeq i : ℝ)) →
      intToReal acc[l.1].1 ⬝ᵥ x ≤ (acc[l.1].2.1 : ℝ) + 3 / (100 * (n : ℝ)) +
        ((M ^ (acc.length - l.1) : ℕ) : ℝ)⁻¹ * ((bLast : ℝ) - intToReal aLast ⬝ᵥ x) := by
    intro l hl_acc x hx ha'x hpref
    have hsub := subSeq_tail_bound hM1 entries l ha'x hpref
    change intToReal (S.aSeq l) ⬝ᵥ x ≤ (S.bSeq l : ℝ) + _ at hsub
    have hsp : (∑ i : Fin entries.length, if l.1 < i.1 then
        ((M ^ (i.1 - l.1) : ℕ) : ℝ)⁻¹ * ((S.bSeq i : ℝ) - intToReal (S.aSeq i) ⬝ᵥ x) else 0) =
        (∑ i : Fin acc.length, if l.1 < i.1 then
          ((M ^ (i.1 - l.1) : ℕ) : ℝ)⁻¹ * ((acc[i].2.1 : ℝ) - intToReal acc[i].1 ⬝ᵥ x) else 0) +
        ((M ^ (acc.length - l.1) : ℕ) : ℝ)⁻¹ * ((bLast : ℝ) - intToReal aLast ⬝ᵥ x) := by
      simpa [S, mkSubSeq, hl_acc] using sum_fin_append_singleton acc (aLast, bLast, 0)
        (fun r t ↦ if l.1 < r then
          ((M ^ (r - l.1) : ℕ) : ℝ)⁻¹ * ((t.2.1 : ℝ) - intToReal t.1 ⬝ᵥ x) else 0)
    have hf : (∑ i : Fin acc.length, if l.1 < i.1 then
        ((M ^ (i.1 - l.1) : ℕ) : ℝ)⁻¹ * ((acc[i].2.1 : ℝ) - intToReal acc[i].1 ⬝ᵥ x) else 0) ≤
        3 / (100 * (n : ℝ)) := by
      have hterm_le : ∀ i : Fin acc.length, (if l.1 < i.1 then
          ((M ^ (i.1 - l.1) : ℕ) : ℝ)⁻¹ * ((acc[i].2.1 : ℝ) - intToReal acc[i].1 ⬝ᵥ x) else 0) ≤
          (M : ℝ)⁻¹ * (3 * (R : ℝ) * (N ^ n : ℝ)) := fun i ↦ by
        split_ifs with hli
        · have hbd := b_sub_dotProduct_le (inv.aSeq_norm i) (inv.bSeq_norm i) hx; push_cast at hbd
          have hpow : M ≤ M ^ (i.1 - l.1) :=
            by simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ i.1 - l.1 by omega)
          exact le_trans (mul_le_mul_of_nonneg_left
              (by linarith [hbd, hRNn1, show 3 * (R : ℝ) * (N ^ n : ℝ) =
                3 * ((R : ℝ) * (N ^ n : ℝ)) by ring]) (by positivity))
            (mul_le_mul_of_nonneg_right (inv_anti₀ hM_pos (by exact_mod_cast hpow)) (by positivity))
        · positivity
      refine le_trans (Finset.sum_le_sum fun i _ ↦ hterm_le i) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hacc_le : (acc.length : ℝ) ≤ (n : ℝ)) (by positivity)) ?_
      have h3 := hdivM 3 1 (by norm_num) le_rfl; rw [pow_one] at h3
      linarith [h3, show (n : ℝ) * ((M : ℝ)⁻¹ * (3 * (R : ℝ) * (N ^ n : ℝ))) =
        (M : ℝ)⁻¹ * (3 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) by ring]
    have ha_l : S.aSeq l = acc[l.1].1 := by
      simp [S, mkSubSeq, entries, List.getElem_append_left hl_acc]
    have hb_l : S.bSeq l = acc[l.1].2.1 := by
      simp [S, mkSubSeq, entries, List.getElem_append_left hl_acc]
    rw [hsp, ha_l, hb_l] at hsub; linarith
  refine ⟨by omega, by omega, ?_, ?_, ha'N, hb'N, haSeqN, hbSeqN, ?_, ?_, ?_⟩
  · intro i; rcases lt_or_ge i.1 acc.length with hi | hi
    · have hg : S.gamma i = 2 * alphas ⟨i.1, hi⟩ / (5 * n) := by
        simpa [S, mkSubSeq, entries, List.getElem_append_left hi] using inv.gamma_eq ⟨i.1, hi⟩
      rw [hg]; have := lt_of_le_of_lt (by positivity) (inv.alpha_gt ⟨i.1, hi⟩); positivity
    · have hieq : i.1 = acc.length := by have := i.2; omega
      simp [S, mkSubSeq, entries, hieq]
  · intro _; simp [S, mkSubSeq, entries]
  · intro l hl x hx ha'x hpref
    have hl_acc : l.1 < acc.length := by omega
    have htb := htail_bound_acc l hl_acc hx ha'x hpref
    have hbd := b_sub_dotProduct_le haLast hbLast hx; push_cast at hbd
    have hlast23 : (bLast : ℝ) - intToReal aLast ⬝ᵥ x ≤ 23 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) := by
      linarith [hbd, h1NR,
        show 2 * ((R : ℝ) * (11 * (n : ℝ) * (N ^ n : ℝ))) =
          22 * ((n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) by ring,
        show 23 * (n : ℝ) * (R : ℝ) * (N ^ n : ℝ) =
          23 * ((n : ℝ) * (R : ℝ) * (N ^ n : ℝ)) by ring]
    have hs : ((M ^ (acc.length - l.1) : ℕ) : ℝ)⁻¹ * ((bLast : ℝ) - intToReal aLast ⬝ᵥ x) ≤
        23 / (100 * (n : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left hlast23 (by positivity))
        (hdivM 23 (acc.length - l.1) (by norm_num) (by omega))
    have h26 : (3 : ℝ) / (100 * (n : ℝ)) + 23 / (100 * (n : ℝ)) < 1 := by
      rw [show (3 : ℝ) / (100 * (n : ℝ)) + 23 / (100 * (n : ℝ)) = 26 / (100 * (n : ℝ)) by ring,
        div_lt_one (by positivity)]; linarith
    have ha_l : S.aSeq l = acc[l.1].1 := by
      simp [S, mkSubSeq, entries, List.getElem_append_left hl_acc]
    have hb_l : S.bSeq l = acc[l.1].2.1 := by
      simp [S, mkSubSeq, entries, List.getElem_append_left hl_acc]
    rw [ha_l, hb_l]; linarith
  · intro l x hx ha'x hpref
    rcases lt_or_ge l.1 acc.length with hl_acc | hl_acc
    · have hg_l : S.gamma l = 2 * alphas ⟨l.1, hl_acc⟩ / (5 * (n : ℝ)) := by
        simpa [S, mkSubSeq, entries, List.getElem_append_left hl_acc] using
          inv.gamma_eq ⟨l.1, hl_acc⟩
      rw [hg_l]
      refine mkSubSeq_prop3_lt hn hR hN10 hM1000 hN_real hRN_eq inv hterm haLast hbLast hdivM
        ⟨l.1, hl_acc⟩ hx ?_ (htail_bound_acc l hl_acc hx ha'x hpref)
      intro i hi
      simpa [S, mkSubSeq, entries, List.getElem_append_left i.2] using
        hpref ⟨i.1, by have := i.2; omega⟩ hi
    · have hleq : l.1 = acc.length := by have := l.2; omega
      have hsub := subSeq_tail_bound hM1 entries l ha'x hpref
      change intToReal (S.aSeq l) ⬝ᵥ x ≤ (S.bSeq l : ℝ) + _ at hsub
      have htail0 : (∑ i : Fin entries.length, if l.1 < i.1 then
          ((M ^ (i.1 - l.1) : ℕ) : ℝ)⁻¹ * ((S.bSeq i : ℝ) - intToReal (S.aSeq i) ⬝ᵥ x)
          else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h
        · exact absurd h (by have : i.1 < acc.length + 1 := (by simpa [entries] using i.2); omega)
        · rfl
      rw [htail0, add_zero] at hsub
      have ha_last : S.aSeq l = aLast := by simp [S, mkSubSeq, entries, hleq]
      have hb_last : S.bSeq l = bLast := by simp [S, mkSubSeq, entries, hleq]
      have hg_last : S.gamma l = 0 := by simp [S, mkSubSeq, entries, hleq]
      rw [ha_last, hb_last] at hsub; rw [hg_last, add_zero]
      have hpref_all : ∀ i : Fin acc.length,
          intToReal acc[i].1 ⬝ᵥ x = (acc[i].2.1 : ℝ) := fun i ↦ by
        simpa [S, mkSubSeq, entries, List.getElem_append_left i.2] using
          hpref ⟨i.1, by have := i.2; omega⟩ (show i.1 < l.1 by have := i.2; omega)
      obtain ⟨hfull_hat, hfull_rem⟩ := inv_full_dotProduct_sub inv x hpref_all
      cases hterm with
      | dom hdom _ happrox => linarith [(rDom_implications happrox hdom hx).1 hsub]
      | exit _ haL hbL => rw [haL, hbL] at hsub; linarith [clampFinalRHS_sound hx hsub]
  · intro l hl x hx halx hpref
    have hl_acc : l.1 < acc.length := by omega
    let l' : Fin acc.length := ⟨l.1, hl_acc⟩
    have ha_l : S.aSeq l = acc[l'].1 := by
      simp [S, mkSubSeq, entries, l', List.getElem_append_left hl_acc]
    have hb_l : S.bSeq l = acc[l'].2.1 := by
      simp [S, mkSubSeq, entries, l', List.getElem_append_left hl_acc]
    have hg_l : S.gamma l = 2 * alphas l' / (5 * (n : ℝ)) := by
      simpa [S, mkSubSeq, entries, l', List.getElem_append_left hl_acc] using inv.gamma_eq l'
    rw [ha_l, hb_l] at halx
    have hpref_acc : ∀ i : Fin acc.length, i.1 < l'.1 →
        intToReal acc[i].1 ⬝ᵥ x = (acc[i].2.1 : ℝ) := fun i hi ↦ by
      simpa [S, mkSubSeq, entries, List.getElem_append_left i.2] using
        hpref ⟨i.1, by have := i.2; omega⟩ hi
    have hdiff_eq := inv_prefix_dotProduct_sub a b acc alphas l' x hpref_acc
    obtain ⟨_, _, _, y, ⟨_, hy_hi⟩, ⟨hy_L, _⟩⟩ := inv.step_nonDom l'
    have hdot := dotProduct_le_of_le (inv.step_approx l') _ hx halx
    rw [← inv.step_slope l', hRN_eq] at hy_L hdot
    have hid : alphas l' * ((acc[l'].2.1 : ℝ) - 1 + 1 / (10 * (n : ℝ))) =
        alphas l' * ((acc[l'].2.1 : ℝ) - 1 / (10 * (n : ℝ))) -
          (alphas l' - alphas l' / (5 * (n : ℝ))) := by ring
    have hn_gamma : (n : ℝ) * S.gamma l = (2 / 5) * alphas l' := by rw [hg_l]; field_simp
    have hα_gt := inv.alpha_gt l'
    have hdiv5 : alphas l' / (5 * (n : ℝ)) ≤ alphas l' / 5 := div_le_div_of_nonneg_left
      (le_of_lt (lt_trans (by positivity) hα_gt)) (by norm_num) (by linarith)
    linarith

/-- Termination bound for `longToShort`: for `1 ≤ n`, `1 ≤ R`, `N = 10 * n * R`, and
`M = (10 * n * R) ^ (n + 2)`, the output substitution sequence has length `1 ≤ k ≤ n + 1`. -/
theorem longToShort_k_le {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2)) (a : Fin n → ℤ) (b : ℤ) :
    1 ≤ (longToShort R N M a b).k ∧ (longToShort R N M a b).k ≤ n + 1 :=
  let h := isValidSubSeq_longToShort hn hR hN hM a b; ⟨h.1, h.2.1⟩

/-- Flip validity for `longToShort`: flipping `longToShort R N M a b` yields a valid substitution
sequence for the complementary branch `-a · x ≤ -b - 1`. -/
theorem isValidSubSeq_flipSubSeq_longToShort {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2)) (a : Fin n → ℤ) (b : ℤ) :
    IsValidSubSeq R N M (-a) (-b - 1) (flipSubSeq (longToShort R N M a b)) :=
  longToShort_flip M hn hR hN a b ▸ isValidSubSeq_longToShort hn hR hN hM (-a) (-b - 1)

end SubstitutionSequences

end Papers.arxiv_2006_04124
