module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac DeJager, Madeleine Naquin, Frank
   Seidl, Paul Drube, "Colored Motzkin Paths of Higher Order", arXiv:2012.14947,
   https://arxiv.org/abs/2012.14947. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14947.PeakParityDyck

import Mathlib.Tactic.Ring

/-!
# Peak-Restricted $(k, a)$-Generalized Dyck Paths: Top Parity

This module formalizes Corollary 3.10 of Subsection 3.3 of *Colored Motzkin Paths of Higher
Order* (`arXiv:2012.14947`), characterizing $(k, 0)$-generalized Dyck paths returning to
height $0$ whose peaks all occur at height congruent to $k - 1 \pmod{k}$, together with an
explicit counterexample showing that the source paper's extension to positive semiheight $m > 0$
fails.

## Main declarations

- `peakParityTopZeroEquiv`, `peakParityKDyckCount_top_zero`: sharp repair of Corollary 3.10 at
  $m = 0$ via the outer-step strip bijection
  $\mathcal{D}_{n,0}^{k,0}(k - 1) \simeq \mathcal{D}_{n-1,0}^{k,k-1}(0)$ ($n \ge 1$).
- `erratum_cor_3_10_counterexample`: counterexample refuting the source paper's unrestricted
  $m > 0$ claim.

## Source correspondence

Compiled source `main.tex` (`arXiv:2012.14947`), Subsection
:
- Corollary : `peakParityTopZeroEquiv`,
  `peakParityKDyckCount_top_zero`, `erratum_cor_3_10_counterexample`.
-/

public section

namespace Papers.arxiv_2012_14947

open Finset

/-! ### Corollary 3.10 (Repaired $m = 0$ Bijection and $m > 0$ Counterexample) -/

private theorem validPeakParityKDyckFrom_shift (k : ℕ) :
    ∀ (steps : List Bool) (y target : ℤ),
      validPeakParityKDyckFrom k (k - 1) 0 y target steps ↔
        validPeakParityKDyckFrom k 0 (k - 1) (y + ((k - 1 : ℕ) : ℤ))
          (target + ((k - 1 : ℕ) : ℤ)) steps
  | [], y, target => by
    simp only [validPeakParityKDyckFrom_nil, Nat.cast_zero, neg_zero]
    omega
  | true :: false :: rest, y, target => by
    simp only [validPeakParityKDyckFrom_cons_true_false, Nat.cast_zero, neg_zero]
    have hmod : (y + 1) % (k : ℤ) = 0 % (k : ℤ) ↔
        (y + ((k - 1 : ℕ) : ℤ) + 1) % (k : ℤ) = ((k - 1 : ℕ) : ℤ) % (k : ℤ) := by
      have heq : y + ((k - 1 : ℕ) : ℤ) + 1 = (y + 1) + ((k - 1 : ℕ) : ℤ) := by ring
      rw [heq]
      constructor
      · intro h
        rw [Int.add_emod, h]
        simp
      · intro h
        have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
        have hdiff : y + 1 + ((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) = y + 1 := by ring
        rw [hdiff] at hsub
        simpa using hsub
    have ih := validPeakParityKDyckFrom_shift k rest (y + 1 + (1 - (k : ℤ))) target
    have hshift : y + 1 + (1 - (k : ℤ)) + ((k - 1 : ℕ) : ℤ) =
        y + ((k - 1 : ℕ) : ℤ) + 1 + (1 - (k : ℤ)) := by ring
    rw [hshift] at ih
    rw [ih, hmod]
    refine and_congr (by omega) (and_congr (by omega) Iff.rfl)
  | true :: [], y, target => by
    simp only [validPeakParityKDyckFrom_singleton_true, validPeakParityKDyckFrom_nil,
      Nat.cast_zero, neg_zero]
    omega
  | true :: true :: rest, y, target => by
    simp only [validPeakParityKDyckFrom_cons_true_true, Nat.cast_zero, neg_zero]
    have ih := validPeakParityKDyckFrom_shift k (true :: rest) (y + 1) target
    have hshift : y + 1 + ((k - 1 : ℕ) : ℤ) = y + ((k - 1 : ℕ) : ℤ) + 1 := by ring
    rw [hshift] at ih
    rw [ih]
    exact and_congr_left' (by omega)
  | false :: rest, y, target => by
    simp only [validPeakParityKDyckFrom_cons_false, Nat.cast_zero, neg_zero]
    have ih := validPeakParityKDyckFrom_shift k rest (y + (1 - (k : ℤ))) target
    have hshift : y + (1 - (k : ℤ)) + ((k - 1 : ℕ) : ℤ) =
        y + ((k - 1 : ℕ) : ℤ) + (1 - (k : ℤ)) := by ring
    rw [hshift] at ih
    rw [ih]
    exact and_congr_left' (by omega)

private def leadingTrues : List Bool → ℕ × List Bool
  | true :: rest =>
    let r := leadingTrues rest
    (r.1 + 1, r.2)
  | rest => (0, rest)

private theorem leadingTrues_spec : ∀ l : List Bool,
    l = List.replicate (leadingTrues l).1 true ++ (leadingTrues l).2 ∧
      ∀ r, (leadingTrues l).2 ≠ true :: r
  | [] => ⟨rfl, fun _ h ↦ by cases h⟩
  | false :: _ => ⟨rfl, fun _ h ↦ by cases h⟩
  | true :: rest => by
    obtain ⟨h1, h2⟩ := leadingTrues_spec rest
    refine ⟨?_, h2⟩
    simp only [leadingTrues, List.replicate_succ, List.cons_append]
    exact congrArg (true :: ·) h1

private theorem topZero_decomp {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (P : PeakParityKDyckPath k 0 (k - 1) n 0) :
    P.steps =
      List.replicate (k - 1) true ++ ((P.steps.drop (k - 1)).dropLast) ++ [false] := by
  have hlen : P.steps.length = k * n := P.length_steps
  have hpos : 2 ≤ P.steps.length := by
    have : 2 * 1 ≤ k * n := Nat.mul_le_mul hk hn
    omega
  obtain ⟨u, rem, hsplit_u, hrem_not_true⟩ :
      ∃ u rem, P.steps = List.replicate u true ++ rem ∧ ∀ r, rem ≠ true :: r :=
    ⟨(leadingTrues P.steps).1, (leadingTrues P.steps).2, leadingTrues_spec P.steps⟩
  have hu_ge : k - 1 ≤ u := by
    cases rem with
    | nil =>
      rw [List.append_nil] at hsplit_u
      have hvalid := P.valid
      rw [hsplit_u] at hvalid
      have hend := peakParityEndHeight_eq_of_valid k 0 (k - 1) _ hvalid
      rw [peakParityEndHeight_replicate_true] at hend
      simp only [Nat.mul_zero, Nat.cast_zero, zero_add, Nat.cast_eq_zero] at hend
      have hulen : P.steps.length = u := by rw [hsplit_u, List.length_replicate]
      omega
    | cons b rs =>
      have hb_false : b = false := by
        cases b with
        | true => exact absurd rfl (hrem_not_true rs)
        | false => rfl
      subst hb_false
      cases u with
      | zero =>
        rw [List.replicate_zero, List.nil_append] at hsplit_u
        have hvalid := P.valid
        rw [hsplit_u, validPeakParityKDyckFrom_cons_false] at hvalid
        have hneg := validPeakParityKDyckFrom_start_ge hvalid.2
        omega
      | succ u' =>
        have hP' : P.steps = List.replicate u' true ++ (true :: false :: rs) := by
          rw [hsplit_u, List.replicate_succ', List.append_assoc]
          rfl
        have hvalid := P.valid
        rw [hP', validPeakParityKDyckFrom_append_iff,
          peakParityEndHeight_replicate_true] at hvalid
        rcases hvalid with ⟨_, hpeak, _⟩
        rw [validPeakParityKDyckFrom_cons_true_false] at hpeak
        rcases hpeak with ⟨_, _, hmod, _⟩
        have hlt : ((u' + 1 : ℕ) : ℤ) % (k : ℤ) = ((k - 1 : ℕ) : ℤ) := by
          have hlt2 : ((k - 1 : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast (by omega : k - 1 < k)
          rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt2] at hmod
          have hcast : (0 : ℤ) + (u' : ℤ) + 1 = ((u' + 1 : ℕ) : ℤ) := by push_cast; ring
          rwa [hcast] at hmod
        have hmod_nat : (u' + 1) % k = k - 1 := by exact_mod_cast hlt
        have hle_mod : (u' + 1) % k ≤ u' + 1 := Nat.mod_le (u' + 1) k
        omega
  have hne : P.steps ≠ [] := by intro h0; simp [h0] at hpos
  obtain ⟨⟨init, last⟩, hsnoc⟩ := snocView P.steps hne
  have hlast : last = false := by
    by_contra hne_f
    have htrue : last = true := Bool.eq_true_of_not_eq_false hne_f
    subst htrue
    have hvalid := P.valid
    rw [← hsnoc, validPeakParityKDyckFrom_append_iff] at hvalid
    rcases hvalid with ⟨_, hlast_v, _⟩
    rw [validPeakParityKDyckFrom_singleton_true, validPeakParityKDyckFrom_nil] at hlast_v
    omega
  subst hlast
  dsimp only at hsnoc
  have hpref_k : P.steps.take (k - 1) = List.replicate (k - 1) true := by
    rw [hsplit_u, List.take_append_of_le_length (by simp [hu_ge]), List.take_replicate,
      Nat.min_eq_left hu_ge]
  have hinit_len : k - 1 ≤ init.length := by
    have hk_le : k ≤ P.steps.length := by rw [hlen]; exact Nat.le_mul_of_pos_right k hn
    have hlen_snoc : init.length + 1 = P.steps.length := by
      have := congrArg List.length hsnoc
      simpa using this
    omega
  have hinit_pref : init.take (k - 1) = List.replicate (k - 1) true := by
    have htake_snoc : P.steps.take (k - 1) = init.take (k - 1) := by
      rw [← hsnoc, List.take_append_of_le_length hinit_len]
    rw [← htake_snoc, hpref_k]
  have hsteps_eq : P.steps = List.replicate (k - 1) true ++ init.drop (k - 1) ++ [false] := by
    conv_lhs => rw [← hsnoc, ← List.take_append_drop (k - 1) init, hinit_pref]
  have hdrop : (P.steps.drop (k - 1)).dropLast = init.drop (k - 1) := by
    conv_lhs => rw [hsteps_eq, List.append_assoc]
    rw [List.drop_left' (List.length_replicate (n := k - 1) (a := true)), List.dropLast_concat]
  rw [hdrop]
  exact hsteps_eq

private theorem drop_dropLast_wrap (k : ℕ) (Qs : List Bool) :
    ((List.replicate (k - 1) true ++ Qs ++ [false]).drop (k - 1)).dropLast = Qs := by
  rw [List.append_assoc, List.drop_left' (List.length_replicate (n := k - 1) (a := true)),
    List.dropLast_concat]

private theorem wrapTopZero_valid {k : ℕ} (hk : 2 ≤ k) (Qs : List Bool)
    (hQ : validPeakParityKDyckFrom k (k - 1) 0 0 0 Qs) :
    validPeakParityKDyckFrom k 0 (k - 1) 0 0 (List.replicate (k - 1) true ++ Qs ++ [false]) := by
  rw [validPeakParityKDyckFrom_append_iff, validPeakParityKDyckFrom_append_iff,
    peakParityEndHeight_append, peakParityEndHeight_replicate_true]
  have hQ_shift : validPeakParityKDyckFrom k 0 (k - 1) (0 + ((k - 1 : ℕ) : ℤ))
      (0 + ((k - 1 : ℕ) : ℤ)) Qs :=
    (validPeakParityKDyckFrom_shift k Qs 0 0).mp hQ
  have hQ_end : peakParityEndHeight k (0 + ((k - 1 : ℕ) : ℤ)) Qs = 0 + ((k - 1 : ℕ) : ℤ) :=
    peakParityEndHeight_eq_of_valid k 0 (k - 1) Qs hQ_shift
  rw [hQ_end]
  refine ⟨⟨valid_replicate_true k 0 (k - 1) (k - 1) 0 le_rfl, hQ_shift, ?_⟩, ?_, ?_⟩
  · intro _ _
    simp
  · rw [validPeakParityKDyckFrom_cons_false, validPeakParityKDyckFrom_nil]
    refine ⟨by omega, by omega, by omega⟩
  · intro _ _
    simp

/-- Outer-step strip bijection for peak parity $k - 1$ at depth $0$ and semiheight $0$:
for `k ≥ 2` and `n ≥ 1`, stripping the mandatory initial $U^{k-1}$ and trailing $D_{k-1}$ and
shifting height down by $k - 1$ yields
$\mathcal{D}_{n,0}^{k,0}(k - 1) \simeq \mathcal{D}_{n-1,0}^{k,k-1}(0)$. -/
def peakParityTopZeroEquiv (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    PeakParityKDyckPath k 0 (k - 1) n 0 ≃ PeakParityKDyckPath k (k - 1) 0 (n - 1) 0 where
  toFun P :=
    { steps := (P.steps.drop (k - 1)).dropLast
      length_steps := by
        have hspec := topZero_decomp hk hn P
        have hlen := congrArg List.length hspec
        simp only [P.length_steps, List.length_append, List.length_replicate,
          List.length_singleton] at hlen
        have hkn : k * n = k * (n - 1) + k := by
          cases n with
          | zero => omega
          | succ n' => simp [Nat.mul_succ, Nat.add_comm]
        omega
      valid := by
        have hspec := topZero_decomp hk hn P
        have hvalid := P.valid
        rw [hspec, validPeakParityKDyckFrom_append_iff, validPeakParityKDyckFrom_append_iff,
          peakParityEndHeight_append, peakParityEndHeight_replicate_true] at hvalid
        have h1 := hvalid.1.2.1
        have hend := peakParityEndHeight_eq_of_valid k 0 (k - 1) _ h1
        have h2 := hvalid.2.1
        rw [hend, validPeakParityKDyckFrom_cons_false, validPeakParityKDyckFrom_nil] at h2
        have h2eq : peakParityEndHeight k (0 + ((k - 1 : ℕ) : ℤ))
            ((P.steps.drop (k - 1)).dropLast) + (1 - (k : ℤ)) = 0 := h2.2.2
        have heq : peakParityEndHeight k (0 + ((k - 1 : ℕ) : ℤ))
            ((P.steps.drop (k - 1)).dropLast) = 0 + ((k - 1 : ℕ) : ℤ) := by omega
        rw [heq] at h1
        exact (validPeakParityKDyckFrom_shift k ((P.steps.drop (k - 1)).dropLast) 0 0).mpr h1 }
  invFun Q :=
    { steps := List.replicate (k - 1) true ++ Q.steps ++ [false]
      length_steps := by
        simp only [List.length_append, List.length_replicate, Q.length_steps,
          List.length_singleton]
        have hkn : k * (n - 1) + k = k * n := by
          cases n with
          | zero => omega
          | succ n' => simp [Nat.mul_succ, Nat.add_comm]
        omega
      valid := wrapTopZero_valid hk Q.steps Q.valid }
  left_inv P := by
    ext1
    exact (topZero_decomp hk hn P).symm
  right_inv Q := by
    ext1
    exact drop_dropLast_wrap k Q.steps

/-- Enumeration of peak-parity-$(k - 1)$ generalized $k$-Dyck paths at $a = 0, m = 0$:
for `k ≥ 2` and `n ≥ 1`,
$\lvert \mathcal{D}_{n,0}^{k,0}(k - 1) \rvert = M_{n-1,0}^{k-1}(\vec{1}, \vec{1})$. -/
theorem peakParityKDyckCount_top_zero (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    peakParityKDyckCount k 0 (k - 1) n 0 =
      coloredMotzkinCount (k - 1) (fun _ ↦ 1) (fun _ ↦ 1) (n - 1) 0 := by
  rw [peakParityKDyckCount_def, Fintype.card_congr (peakParityTopZeroEquiv k n hk hn),
    ← peakParityKDyckCount_def, peakParityKDyckCount_zero k (k - 1) (n - 1) 0 hk le_rfl]
  have hα : peakParityZeroAlpha k (k - 1) = fun _ ↦ 1 := by
    ext i
    simp [peakParityZeroAlpha_apply]
  have hβ : peakParityZeroBeta k = fun _ ↦ 1 := peakParityZeroBeta_def k
  rw [hα, hβ]

private def topCounterexampleEquivBool : PeakParityKDyckPath 2 0 1 2 1 ≃ Bool where
  toFun P := decide (P.steps = [true, false, true, true])
  invFun b :=
    if b then ⟨[true, false, true, true], rfl, by decide⟩
    else ⟨[true, true, true, false], rfl, by decide⟩
  left_inv P := by
    rcases P with ⟨steps, hlen, hvalid⟩
    rcases steps with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, _ | rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> simp at hvalid ⊢
    · simp at hlen
  right_inv b := by cases b <;> decide

/-- Counterexample at $k = 2, n = 2, m = 1$ showing that the $m = 0$ identity
$\lvert \mathcal{D}_{n,m}^{k,0}(k - 1) \rvert = M_{n-1,m}^{k-1}(\vec{1}, \vec{1})$ fails for
$m > 0$: $\lvert \mathcal{D}_{2,1}^{2,0}(1) \rvert = 2$ (paths $UDUU$ and $UUUD$, with peaks at
heights $1$ and $3 \equiv 1 \pmod 2$), whereas $M_{1,1}^1((1), (1)) = 1$. -/
theorem erratum_cor_3_10_counterexample :
    peakParityKDyckCount 2 0 1 2 1 = 2 ∧
      coloredMotzkinCount 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [peakParityKDyckCount_def, Fintype.card_congr topCounterexampleEquivBool,
      Fintype.card_bool]
  · rw [coloredMotzkinCount_succ_succ, Fin.sum_univ_one]
    simp [coloredMotzkinCount_eq_zero_of_lt]

end Papers.arxiv_2012_14947
