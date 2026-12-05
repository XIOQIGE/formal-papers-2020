module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Vuksanovic, A. J. Hildebrand, "On
   cyclic and nontransitive probabilities", arXiv:2012.05198v3, https://arxiv.org/abs/2012.05198v3,
   DOI: https://doi.org/10.2140/involve.2021.14.327. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05198.Defs

import Mathlib.MeasureTheory.Function.Floor

/-!
# Auxiliary Results for Cyclic and Nontransitive Probabilities

Symmetry properties of cyclic $n$-tuples and cyclic triples, Trybula's characterization of cyclic
triples, and simplified characterizations for ordered triples and triples with two coordinates at
least $1/2$ (`arXiv:2012.05198v3`).

## Main declarations

* `IsCyclicTuple.cyclicShift`, `IsCyclicTuple.reverse`, `IsCyclicTuple.compl`: invariance of
  cyclic $n$-tuples under cyclic shifts, reversal, and complementation $x \mapsto 1 - x$.
* `IsCyclicTriple.rotate`, `IsCyclicTriple.rotate'`, `IsCyclicTriple.reverse`,
  `IsCyclicTriple.swap_yz`, `IsCyclicTriple.swap_xy`, `IsCyclicTriple.compl`,
  `IsCyclicTriple.perm`: invariance of cyclic triples under all permutations in $S_3$ and under
  complementation.
* `IsCyclicTriple.min_add_mul_le_one`, `isCyclicTriple_iff_trybula`: Trybula's necessary and
  sufficient conditions characterizing cyclic triples in $[0, 1]^3$.
* `isCyclicTriple_iff_of_le`, `isCyclicTriple_iff_of_min_ge_half`: simplified characterizations of
  cyclic triples when $x \le y \le z$ and when $x = \min(x, y, z)$ with $y, z \ge 1/2$.

## Source correspondence

* `IsCyclicTuple.cyclicShift`, `IsCyclicTuple.reverse`, `IsCyclicTuple.compl`: Lemma 2.1
  (`lem:symmetry-ntuples`) in `cyclic-triples-final3.tex`.
* `IsCyclicTriple.rotate`, `IsCyclicTriple.rotate'`, `IsCyclicTriple.reverse`,
  `IsCyclicTriple.swap_yz`, `IsCyclicTriple.swap_xy`, `IsCyclicTriple.compl`,
  `IsCyclicTriple.perm`: Lemma 2.2 (`lem:symmetry-triples`).
* `IsCyclicTriple.min_add_mul_le_one`, `isCyclicTriple_iff_trybula`: Lemma 2.3
  (`lem:trybula-characterization`, `eq:cyclic-bound1`, `eq:cyclic-bound2`).
* `isCyclicTriple_iff_of_le`, `isCyclicTriple_iff_of_min_ge_half`: Lemma 2.4
  (`lem:cyclic-characterizations`, `eq:cyclic-bound-simplified1`, `eq:cyclic-bound-simplified2`).
-/

public section

namespace Papers.arxiv_2012_05198

open MeasureTheory ProbabilityTheory Set

/-! ### Index arithmetic helpers -/

private theorem cyclicSucc_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cyclicSucc i ≠ i := by
  have : NeZero n := ⟨by omega⟩
  rw [cyclicSucc_eq_add_one]
  intro h
  have h1 : (1 : Fin n) = 0 := by simpa using congrArg (· - i) h
  have h1v := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h1v
  omega

private theorem cyclicSucc_rev_cyclicSucc {n : ℕ} [NeZero n] (i : Fin n) :
    cyclicSucc (Fin.rev (cyclicSucc i)) = Fin.rev i := by
  rw [cyclicSucc_eq_add_one, cyclicSucc_eq_add_one]
  ext
  simp only [Fin.val_add, Fin.val_rev, Fin.val_one']
  have hi : i.val < n := i.isLt
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · have h1mod : (1 : ℕ) % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod]
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
      have h2 : n - (i.val + 1 + 1) + 1 = n - (i.val + 1) := by omega
      rw [h2, Nat.mod_eq_of_lt (by omega)]
    · have hval : i.val + 1 = n := by omega
      rw [hval, Nat.mod_self]
      have h2 : n - (0 + 1) + 1 = n := by omega
      rw [h2, Nat.mod_self]; omega

private theorem rev_cyclicSucc_sub_one {n : ℕ} [NeZero n] (i : Fin n) :
    Fin.rev (cyclicSucc (i - 1)) = Fin.rev i := by
  rw [cyclicSucc_eq_add_one, sub_add_cancel]

/-! ### Lemma 2.1: Symmetries of cyclic $n$-tuples -/

/-- Any cyclic shift of a cyclic $n$-tuple is cyclic. -/
theorem IsCyclicTuple.cyclicShift {n : ℕ} {x : Fin n → ℝ}
    (hx : IsCyclicTuple x) (k : Fin n) :
    IsCyclicTuple (fun i ↦ x (i + k)) := by
  obtain ⟨hn, hx01, Ω, mΩ, P, hP, U, hIndep, hMeas, hTie, hProb⟩ := hx
  have : NeZero n := ⟨by omega⟩
  refine ⟨hn, fun i ↦ hx01 (i + k), Ω, mΩ, P, hP, fun i ↦ U (i + k), ?_, ?_, ?_, ?_⟩
  · exact hIndep.precomp (fun i j h ↦ add_right_cancel h)
  · exact fun i ↦ hMeas (i + k)
  · exact fun i j hij ↦ hTie (i + k) (j + k) (fun h ↦ hij (add_right_cancel h))
  · intro i
    dsimp only
    have hsucc : cyclicSucc i + k = cyclicSucc (i + k) := by
      simp only [cyclicSucc_eq_add_one]
      abel
    rw [hsucc]
    exact hProb (i + k)

private theorem IsCyclicTuple.reverse_cyclicSucc {n : ℕ} {x : Fin n → ℝ}
    (hx : IsCyclicTuple x) :
    IsCyclicTuple (fun i : Fin n ↦ x (Fin.rev (cyclicSucc i))) := by
  obtain ⟨hn, hx01, Ω, mΩ, P, hP, U, hIndep, hMeas, hTie, hProb⟩ := hx
  have : NeZero n := ⟨by omega⟩
  refine ⟨hn, fun i ↦ hx01 _, Ω, mΩ, P, hP, fun i ω ↦ -U (Fin.rev i) ω, ?_, ?_, ?_, ?_⟩
  · exact (hIndep.precomp (fun _ _ h ↦ Fin.rev_injective h)).comp
      (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  · exact fun i ↦ (hMeas (Fin.rev i)).neg
  · intro i j hij
    have hset : {ω | -U (Fin.rev i) ω = -U (Fin.rev j) ω} =
        {ω | U (Fin.rev i) ω = U (Fin.rev j) ω} := by
      ext ω
      simp
    rw [hset]
    exact hTie (Fin.rev i) (Fin.rev j) (fun h ↦ hij (Fin.rev_injective h))
  · intro i
    have hset : {ω | -U (Fin.rev i) ω < -U (Fin.rev (cyclicSucc i)) ω} =
        {ω | U (Fin.rev (cyclicSucc i)) ω <
          U (cyclicSucc (Fin.rev (cyclicSucc i))) ω} := by
      rw [cyclicSucc_rev_cyclicSucc]
      ext ω
      simp
    rw [hset]
    exact hProb (Fin.rev (cyclicSucc i))

/-- The reversed $n$-tuple $(x_{n-1}, \dots, x_0)$ of a cyclic $n$-tuple is cyclic. -/
theorem IsCyclicTuple.reverse {n : ℕ} {x : Fin n → ℝ} (hx : IsCyclicTuple x) :
    IsCyclicTuple (fun i : Fin n ↦ x (Fin.rev i)) := by
  have : NeZero n := ⟨by have := hx.three_le; omega⟩
  have h := hx.reverse_cyclicSucc.cyclicShift (-1)
  have heq : (fun i : Fin n ↦ x (Fin.rev (cyclicSucc (i + -1)))) =
      (fun i : Fin n ↦ x (Fin.rev i)) := by
    ext i
    rw [← sub_eq_add_neg, rev_cyclicSucc_sub_one]
  rwa [heq] at h

/-- The complementary $n$-tuple $(1 - x_0, \dots, 1 - x_{n-1})$ of a cyclic $n$-tuple is
cyclic. -/
theorem IsCyclicTuple.compl {n : ℕ} {x : Fin n → ℝ} (hx : IsCyclicTuple x) :
    IsCyclicTuple (fun i ↦ 1 - x i) := by
  obtain ⟨hn, hx01, Ω, mΩ, P, hP, U, hIndep, hMeas, hTie, hProb⟩ := hx
  refine ⟨hn, fun i ↦ ⟨by linarith [(hx01 i).2], by linarith [(hx01 i).1]⟩,
    Ω, mΩ, P, hP, fun i ω ↦ -U i ω, ?_, ?_, ?_, ?_⟩
  · exact hIndep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  · exact fun i ↦ (hMeas i).neg
  · intro i j hij
    have hset : {ω | -U i ω = -U j ω} = {ω | U i ω = U j ω} := by
      ext ω
      simp
    rw [hset]
    exact hTie i j hij
  · intro i
    set A : Set Ω := {ω | U i ω < U (cyclicSucc i) ω}
    set B : Set Ω := {ω | -U i ω < -U (cyclicSucc i) ω}
    set E : Set Ω := {ω | U i ω = U (cyclicSucc i) ω}
    have hAm : MeasurableSet A := measurableSet_lt (hMeas i) (hMeas (cyclicSucc i))
    have hBm : MeasurableSet B :=
      measurableSet_lt (hMeas i).neg (hMeas (cyclicSucc i)).neg
    have hEm : MeasurableSet E := measurableSet_eq_fun (hMeas i) (hMeas (cyclicSucc i))
    have hAc : Aᶜ = B ∪ E := by
      ext ω
      simp only [A, B, E, mem_compl_iff, mem_ofPred_eq, not_lt, mem_union, neg_lt_neg_iff]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    have hdisj : Disjoint B E := by
      rw [disjoint_left]
      intro ω hB hE
      simp only [B, E, mem_ofPred_eq, neg_lt_neg_iff] at hB hE
      linarith
    have hE0 : P.real E = 0 := by
      simp only [E, Measure.real, hTie i (cyclicSucc i) (cyclicSucc_ne_self hn i).symm,
        ENNReal.toReal_zero]
    have hcomp : P.real A + P.real Aᶜ = 1 := probReal_add_probReal_compl hAm
    have hunion : P.real (B ∪ E) = P.real B + P.real E := by
      simp only [Measure.real, measure_union hdisj hEm]
      exact ENNReal.toReal_add (measure_ne_top P B) (measure_ne_top P E)
    rw [hAc, hunion, hE0, add_zero] at hcomp
    have hA : P.real A = x i := hProb i
    linarith

/-! ### Lemma 2.2: Symmetries of cyclic triples -/

/-- Cyclic rotation $(x, y, z) \mapsto (y, z, x)$ preserves cyclic triples. -/
theorem IsCyclicTriple.rotate {x y z : ℝ} (h : IsCyclicTriple x y z) :
    IsCyclicTriple y z x := by
  have hshift := h.cyclicShift (1 : Fin 3)
  have heq : (fun i : Fin 3 ↦ ![x, y, z] (i + 1)) = ![y, z, x] := by
    ext i
    fin_cases i <;> rfl
  rwa [heq] at hshift

/-- Inverse cyclic rotation $(x, y, z) \mapsto (z, x, y)$ preserves cyclic triples. -/
theorem IsCyclicTriple.rotate' {x y z : ℝ} (h : IsCyclicTriple x y z) :
    IsCyclicTriple z x y :=
  h.rotate.rotate

/-- Reversal $(x, y, z) \mapsto (z, y, x)$ preserves cyclic triples. -/
theorem IsCyclicTriple.reverse {x y z : ℝ} (h : IsCyclicTriple x y z) :
    IsCyclicTriple z y x := by
  have hrev := IsCyclicTuple.reverse h
  have heq : (fun i : Fin 3 ↦ ![x, y, z] (Fin.rev i)) = ![z, y, x] := by
    ext i
    fin_cases i <;> rfl
  rwa [heq] at hrev

/-- Transposition $(x, y, z) \mapsto (x, z, y)$ preserves cyclic triples. -/
theorem IsCyclicTriple.swap_yz {x y z : ℝ} (h : IsCyclicTriple x y z) :
    IsCyclicTriple x z y :=
  h.reverse.rotate'

/-- Transposition $(x, y, z) \mapsto (y, x, z)$ preserves cyclic triples. -/
theorem IsCyclicTriple.swap_xy {x y z : ℝ} (h : IsCyclicTriple x y z) :
    IsCyclicTriple y x z :=
  h.reverse.rotate

/-- Complementation $(x, y, z) \mapsto (1 - x, 1 - y, 1 - z)$ preserves cyclic triples. -/
theorem IsCyclicTriple.compl {x y z : ℝ} (h : IsCyclicTriple x y z) :
    IsCyclicTriple (1 - x) (1 - y) (1 - z) := by
  have hc := IsCyclicTuple.compl h
  have heq : (fun i : Fin 3 ↦ 1 - ![x, y, z] i) = ![1 - x, 1 - y, 1 - z] := by
    ext i
    fin_cases i <;> rfl
  rwa [heq] at hc

/-- Any permutation of a cyclic triple is a cyclic $3$-tuple. -/
theorem IsCyclicTriple.perm {x y z : ℝ} (h : IsCyclicTriple x y z)
    (σ : Equiv.Perm (Fin 3)) :
    IsCyclicTuple (![x, y, z] ∘ σ) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize h0 : σ 0 = a0, h1 : σ 1 = a1, h2 : σ 2 = a2 at h01 h02 h12 ⊢
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
    simp_all only [ne_eq, not_true_eq_false]
  · have : ![x, y, z] ∘ σ = ![x, y, z] := by ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [this]; exact h
  · have : ![x, y, z] ∘ σ = ![x, z, y] := by ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [this]; exact h.swap_yz
  · have : ![x, y, z] ∘ σ = ![y, x, z] := by ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [this]; exact h.swap_xy
  · have : ![x, y, z] ∘ σ = ![y, z, x] := by ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [this]; exact h.rotate
  · have : ![x, y, z] ∘ σ = ![z, x, y] := by ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [this]; exact h.rotate'
  · have : ![x, y, z] ∘ σ = ![z, y, x] := by ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [this]; exact h.reverse

/-! ### Lemma 2.3: Trybula's characterization of cyclic triples -/

private theorem probReal_nonneg' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Set Ω) :
    0 ≤ P.real S :=
  ENNReal.toReal_nonneg

private theorem probReal_le_one' {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Set Ω) :
    P.real S ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P) (s := S))

private theorem probReal_mono' {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {S T : Set Ω} (h : S ⊆ T) :
    P.real S ≤ P.real T :=
  ENNReal.toReal_mono (measure_ne_top P T) (measure_mono h)

private theorem probReal_union_le' {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S T : Set Ω) :
    P.real (S ∪ T) ≤ P.real S + P.real T := by
  calc P.real (S ∪ T) ≤ (P S + P T).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P S, measure_ne_top P T⟩)
          (measure_union_le S T)
    _ = P.real S + P.real T := ENNReal.toReal_add (measure_ne_top P S) (measure_ne_top P T)

private theorem measureReal_preimage_inter_eq_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ}
    (hIndep : IndepFun X Y P) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    P.real (X ⁻¹' S ∩ Y ⁻¹' T) = P.real (X ⁻¹' S) * P.real (Y ⁻¹' T) := by
  have hm := hIndep.measure_inter_preimage_eq_mul S T hS hT
  simp only [Measure.real, hm, ENNReal.toReal_mul]

private theorem min3_rotate_aux (u v w : ℝ) : min u (min v w) = min v (min w u) := by
  rw [← min_assoc, min_comm u v, min_assoc, min_comm u w]

private theorem min3_rotate'_aux (u v w : ℝ) : min u (min v w) = min w (min u v) := by
  rw [← min_assoc, min_comm _ w]

private def pathX (u : ℕ → ℝ × ℝ × ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (u k).1 * ((u (k + 1)).2.1 - (u k).2.1)

private def pathY (u : ℕ → ℝ × ℝ × ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (u k).2.1 * ((u (k + 1)).2.2 - (u k).2.2)

private def pathZ (u : ℕ → ℝ × ℝ × ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (u k).2.2 * ((u (k + 1)).1 - (u k).1)

private def rotU (u : ℕ → ℝ × ℝ × ℝ) (k : ℕ) : ℝ × ℝ × ℝ :=
  ((u k).2.1, (u k).2.2, (u k).1)

private theorem pathX_rotU (u : ℕ → ℝ × ℝ × ℝ) (N : ℕ) : pathX (rotU u) N = pathY u N := rfl

private theorem pathY_rotU (u : ℕ → ℝ × ℝ × ℝ) (N : ℕ) : pathY (rotU u) N = pathZ u N := rfl

private theorem pathZ_rotU (u : ℕ → ℝ × ℝ × ℝ) (N : ℕ) : pathZ (rotU u) N = pathX u N := rfl

private theorem pathX_nonneg_le_one {u : ℕ → ℝ × ℝ × ℝ} {N : ℕ}
    (hu0 : u 0 = (0, 0, 0)) (huN : u N = (1, 1, 1))
    (hmono : ∀ k < N, (u k).1 ≤ (u (k + 1)).1 ∧
      (u k).2.1 ≤ (u (k + 1)).2.1 ∧ (u k).2.2 ≤ (u (k + 1)).2.2) :
    pathX u N ∈ Icc (0 : ℝ) 1 ∧ pathY u N ∈ Icc (0 : ℝ) 1 ∧ pathZ u N ∈ Icc (0 : ℝ) 1 := by
  have hbnd : ∀ k ≤ N,
      (u k).1 ∈ Icc (0 : ℝ) 1 ∧ (u k).2.1 ∈ Icc (0 : ℝ) 1 ∧ (u k).2.2 ∈ Icc (0 : ℝ) 1 := by
    have hlow : ∀ m ≤ N, 0 ≤ (u m).1 ∧ 0 ≤ (u m).2.1 ∧ 0 ≤ (u m).2.2 := fun m hm ↦ by
      induction m with
      | zero => simp [hu0]
      | succ m ih =>
        obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hm)
        obtain ⟨g1, g2, g3⟩ := hmono m (Nat.lt_of_succ_le hm)
        exact ⟨h1.trans g1, h2.trans g2, h3.trans g3⟩
    have hhigh : ∀ d ≤ N,
        (u (N - d)).1 ≤ 1 ∧ (u (N - d)).2.1 ≤ 1 ∧ (u (N - d)).2.2 ≤ 1 := fun d hd ↦ by
      induction d with
      | zero => simp [huN]
      | succ d ih =>
        obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hd)
        obtain ⟨g1, g2, g3⟩ := hmono (N - (d + 1)) (by omega)
        rw [show N - (d + 1) + 1 = N - d by omega] at g1 g2 g3
        exact ⟨g1.trans h1, g2.trans h2, g3.trans h3⟩
    intro k hk
    obtain ⟨l1, l2, l3⟩ := hlow k hk
    obtain ⟨u1, u2, u3⟩ := hhigh (N - k) (Nat.sub_le N k)
    rw [show N - (N - k) = k by omega] at u1 u2 u3
    exact ⟨⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Finset.sum_nonneg fun k hk ↦
      mul_nonneg (hbnd k (Finset.mem_range.mp hk).le).1.1
        (sub_nonneg.mpr (hmono k (Finset.mem_range.mp hk)).2.1)
  · calc pathX u N ≤ ∑ k ∈ Finset.range N, 1 * ((u (k + 1)).2.1 - (u k).2.1) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
            (hbnd k (Finset.mem_range.mp hk).le).1.2
            (sub_nonneg.mpr (hmono k (Finset.mem_range.mp hk)).2.1)
      _ = (u N).2.1 - (u 0).2.1 := by
          simpa only [one_mul] using Finset.sum_range_sub (fun k ↦ (u k).2.1) N
      _ = 1 := by simp [hu0, huN]
  · exact Finset.sum_nonneg fun k hk ↦
      mul_nonneg (hbnd k (Finset.mem_range.mp hk).le).2.1.1
        (sub_nonneg.mpr (hmono k (Finset.mem_range.mp hk)).2.2)
  · calc pathY u N ≤ ∑ k ∈ Finset.range N, 1 * ((u (k + 1)).2.2 - (u k).2.2) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
            (hbnd k (Finset.mem_range.mp hk).le).2.1.2
            (sub_nonneg.mpr (hmono k (Finset.mem_range.mp hk)).2.2)
      _ = (u N).2.2 - (u 0).2.2 := by
          simpa only [one_mul] using Finset.sum_range_sub (fun k ↦ (u k).2.2) N
      _ = 1 := by simp [hu0, huN]
  · exact Finset.sum_nonneg fun k hk ↦
      mul_nonneg (hbnd k (Finset.mem_range.mp hk).le).2.2.1
        (sub_nonneg.mpr (hmono k (Finset.mem_range.mp hk)).1)
  · calc pathZ u N ≤ ∑ k ∈ Finset.range N, 1 * ((u (k + 1)).1 - (u k).1) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
            (hbnd k (Finset.mem_range.mp hk).le).2.2.2
            (sub_nonneg.mpr (hmono k (Finset.mem_range.mp hk)).1)
      _ = (u N).1 - (u 0).1 := by
          simpa only [one_mul] using Finset.sum_range_sub (fun k ↦ (u k).1) N
      _ = 1 := by simp [hu0, huN]

private theorem usiskin_last_coord0 {x' y' z' a : ℝ}
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) (hz' : z' ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1)
    (hIH : min (x' + y' * z') (min (y' + z' * x') (z' + x' * y')) ≤ 1) :
    min ((a * x') + y' * (a * z' + (1 - a)))
      (min (y' + (a * z' + (1 - a)) * (a * x'))
        ((a * z' + (1 - a)) + (a * x') * y')) ≤ 1 := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [zero_mul, zero_add, sub_zero, mul_one]; exact min_le_of_left_le hy'.2
  by_cases ha1 : a = 1
  · subst ha1; simp only [one_mul, sub_self, add_zero]; exact hIH
  have ha_pos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
  have ha_lt1 : a < 1 := lt_of_le_of_ne ha.2 ha1
  by_contra hnot
  push Not at hnot
  simp only [lt_min_iff] at hnot
  obtain ⟨h1, h2, h3⟩ := hnot
  have h1' : 1 < x' + y' * z' := by nlinarith [hy'.2]
  have h3' : 1 < z' + x' * y' := by nlinarith
  have h2' : y' + z' * x' ≤ 1 := by
    by_contra hgt2; push Not at hgt2
    linarith [lt_min h1' (lt_min hgt2 h3')]
  have hx'_pos : 0 < x' := by nlinarith [hy'.2, hz'.2, hx'.1]
  have hdiff : 0 < (1 - a) * x' * (a - (1 + a) * z') := by nlinarith
  have hz'_half : 2 * z' < 1 := by
    have h1a_x : 0 < (1 - a) * x' := mul_pos (sub_pos.mpr ha_lt1) hx'_pos
    have hza : (1 + a) * z' < a := by nlinarith
    nlinarith [hz'.2]
  have hpoly : 0 ≤ (1 - x') * (1 - z' * (x' + 1)) :=
    mul_nonneg (sub_nonneg.mpr hx'.2) (by nlinarith [hx'.1, hz'.1])
  nlinarith [hx'.1]

private theorem usiskin_discrete (N : ℕ) (u : ℕ → ℝ × ℝ × ℝ)
    (hu0 : u 0 = (0, 0, 0)) (huN : u N = (1, 1, 1))
    (hmono : ∀ k < N, (u k).1 ≤ (u (k + 1)).1 ∧
      (u k).2.1 ≤ (u (k + 1)).2.1 ∧ (u k).2.2 ≤ (u (k + 1)).2.2)
    (hstep : ∀ k < N,
      ((u (k + 1)).1 = (u k).1 ∧ (u (k + 1)).2.1 = (u k).2.1) ∨
      ((u (k + 1)).2.1 = (u k).2.1 ∧ (u (k + 1)).2.2 = (u k).2.2) ∨
      ((u (k + 1)).2.2 = (u k).2.2 ∧ (u (k + 1)).1 = (u k).1)) :
    min (pathX u N + pathY u N * pathZ u N)
      (min (pathY u N + pathZ u N * pathX u N)
        (pathZ u N + pathX u N * pathY u N)) ≤ 1 := by
  have hcoord0_last : ∀ (M : ℕ) (v : ℕ → ℝ × ℝ × ℝ),
      v 0 = (0, 0, 0) → v (M + 1) = (1, 1, 1) →
      (∀ k < M + 1, (v k).1 ≤ (v (k + 1)).1 ∧
        (v k).2.1 ≤ (v (k + 1)).2.1 ∧ (v k).2.2 ≤ (v (k + 1)).2.2) →
      (∀ k < M + 1,
        ((v (k + 1)).1 = (v k).1 ∧ (v (k + 1)).2.1 = (v k).2.1) ∨
        ((v (k + 1)).2.1 = (v k).2.1 ∧ (v (k + 1)).2.2 = (v k).2.2) ∨
        ((v (k + 1)).2.2 = (v k).2.2 ∧ (v (k + 1)).1 = (v k).1)) →
      (v (M + 1)).2.1 = (v M).2.1 ∧ (v (M + 1)).2.2 = (v M).2.2 →
      (∀ v' : ℕ → ℝ × ℝ × ℝ,
          v' 0 = (0, 0, 0) → v' M = (1, 1, 1) →
          (∀ k < M, (v' k).1 ≤ (v' (k + 1)).1 ∧
            (v' k).2.1 ≤ (v' (k + 1)).2.1 ∧ (v' k).2.2 ≤ (v' (k + 1)).2.2) →
          (∀ k < M,
            ((v' (k + 1)).1 = (v' k).1 ∧ (v' (k + 1)).2.1 = (v' k).2.1) ∨
            ((v' (k + 1)).2.1 = (v' k).2.1 ∧ (v' (k + 1)).2.2 = (v' k).2.2) ∨
            ((v' (k + 1)).2.2 = (v' k).2.2 ∧ (v' (k + 1)).1 = (v' k).1)) →
          min (pathX v' M + pathY v' M * pathZ v' M)
            (min (pathY v' M + pathZ v' M * pathX v' M)
              (pathZ v' M + pathX v' M * pathY v' M)) ≤ 1) →
      min (pathX v (M + 1) + pathY v (M + 1) * pathZ v (M + 1))
        (min (pathY v (M + 1) + pathZ v (M + 1) * pathX v (M + 1))
          (pathZ v (M + 1) + pathX v (M + 1) * pathY v (M + 1))) ≤ 1 := by
    intro M v hv0 hvM1 hmv hsv ⟨hy_eq, hz_eq⟩ hIH
    have hyM : (v M).2.1 = 1 := by rw [← hy_eq, hvM1]
    have hzM : (v M).2.2 = 1 := by rw [← hz_eq, hvM1]
    have ha0 : 0 ≤ (v M).1 := by
      have hlow : ∀ m ≤ M + 1, 0 ≤ (v m).1 := fun m hm ↦ by
        induction m with
        | zero => simp [hv0]
        | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (hmv m (Nat.lt_of_succ_le hm)).1
      exact hlow M (Nat.le_succ M)
    have ha1 : (v M).1 ≤ 1 := by
      calc (v M).1 ≤ (v (M + 1)).1 := (hmv M (Nat.lt_succ_self M)).1
        _ = 1 := by simp [hvM1]
    by_cases ha_zero : (v M).1 = 0
    · have hv1_zero : ∀ k ≤ M, (v k).1 = 0 := fun k hk ↦ by
        have hlow : ∀ m ≤ M, 0 ≤ (v m).1 := fun m hm ↦ by
          induction m with
          | zero => simp [hv0]
          | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (hmv m (by omega)).1
        have hhigh : ∀ d, k + d ≤ M → (v k).1 ≤ (v (k + d)).1 := fun d ↦ by
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hkd
            exact le_trans (ih (by omega)) (hmv (k + d) (by omega)).1
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
        have hle := hhigh d (by omega)
        rw [← hd, ha_zero] at hle
        linarith [hlow k hk]
      have hx0 : pathX v (M + 1) = 0 := by
        simp only [pathX, Finset.sum_range_succ, hv1_zero M le_rfl, zero_mul, add_zero]
        exact Finset.sum_eq_zero fun k hk ↦ by
          rw [hv1_zero k (Finset.mem_range.mp hk).le, zero_mul]
      have hz1 : pathZ v (M + 1) = 1 := by
        simp only [pathZ, Finset.sum_range_succ, hzM, hvM1, ha_zero, sub_zero, one_mul]
        rw [Finset.sum_eq_zero fun k hk ↦ by
          have hlt := Finset.mem_range.mp hk
          rw [hv1_zero k hlt.le, hv1_zero (k + 1) hlt, sub_self, mul_zero], zero_add]
      rw [hx0, hz1, zero_add, mul_one]
      exact min_le_of_left_le (pathX_nonneg_le_one hv0 hvM1 hmv).2.1.2
    by_cases ha_one : (v M).1 = 1
    · have hvM : v M = (1, 1, 1) := Prod.ext ha_one (Prod.ext hyM hzM)
      have hx_eq : pathX v (M + 1) = pathX v M := by simp [pathX, Finset.sum_range_succ, hvM, hvM1]
      have hy_eq' : pathY v (M + 1) = pathY v M := by simp [pathY, Finset.sum_range_succ, hvM, hvM1]
      have hz_eq' : pathZ v (M + 1) = pathZ v M := by simp [pathZ, Finset.sum_range_succ, hvM, hvM1]
      rw [hx_eq, hy_eq', hz_eq']
      exact hIH v hv0 hvM (fun k hk ↦ hmv k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hsv k (Nat.lt_succ_of_lt hk))
    have ha_pos : 0 < (v M).1 := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
    set a : ℝ := (v M).1
    let v' : ℕ → ℝ × ℝ × ℝ := fun k ↦ ((v k).1 / a, (v k).2.1, (v k).2.2)
    have hv'0 : v' 0 = (0, 0, 0) := by simp [v', hv0]
    have hv'M : v' M = (1, 1, 1) := by
      simp only [v', Prod.mk.injEq]
      exact ⟨div_self ha_pos.ne', hyM, hzM⟩
    have hmv' : ∀ k < M, (v' k).1 ≤ (v' (k + 1)).1 ∧
        (v' k).2.1 ≤ (v' (k + 1)).2.1 ∧ (v' k).2.2 ≤ (v' (k + 1)).2.2 := fun k hk ↦
      ⟨div_le_div_of_nonneg_right (hmv k (Nat.lt_succ_of_lt hk)).1 ha0,
        (hmv k (Nat.lt_succ_of_lt hk)).2.1, (hmv k (Nat.lt_succ_of_lt hk)).2.2⟩
    have hsv' : ∀ k < M,
        ((v' (k + 1)).1 = (v' k).1 ∧ (v' (k + 1)).2.1 = (v' k).2.1) ∨
        ((v' (k + 1)).2.1 = (v' k).2.1 ∧ (v' (k + 1)).2.2 = (v' k).2.2) ∨
        ((v' (k + 1)).2.2 = (v' k).2.2 ∧ (v' (k + 1)).1 = (v' k).1) := fun k hk ↦ by
      rcases hsv k (Nat.lt_succ_of_lt hk) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by simp [v', h1], h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, by simp [v', h2]⟩)
    have hbnd' := pathX_nonneg_le_one hv'0 hv'M hmv'
    have hx_rel : pathX v (M + 1) = a * pathX v' M := by
      simp only [pathX, Finset.sum_range_succ, hvM1, hyM, sub_self, mul_zero, add_zero, v',
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [ha_pos.ne']
    have hy_rel : pathY v (M + 1) = pathY v' M := by
      simp [pathY, Finset.sum_range_succ, hvM1, hzM, v']
    have hz_rel : pathZ v (M + 1) = a * pathZ v' M + (1 - a) := by
      simp only [pathZ, Finset.sum_range_succ, hvM1, hzM, one_mul, v', Finset.mul_sum]
      have hsum : ∑ k ∈ Finset.range M, (v k).2.2 * ((v (k + 1)).1 - (v k).1) =
          ∑ k ∈ Finset.range M, a * ((v k).2.2 * ((v (k + 1)).1 / a - (v k).1 / a)) :=
        Finset.sum_congr rfl fun k _ ↦ by field_simp [ha_pos.ne']
      rw [hsum]
    rw [hx_rel, hy_rel, hz_rel]
    exact usiskin_last_coord0 hbnd'.1 hbnd'.2.1 hbnd'.2.2 ⟨ha0, ha1⟩ (hIH v' hv'0 hv'M hmv' hsv')
  induction N using Nat.strong_induction_on generalizing u with
  | _ N ih =>
    cases N with
    | zero => exact absurd (congr_arg Prod.fst (hu0.symm.trans huN)) zero_ne_one
    | succ M =>
      have ihM := fun v' ↦ ih M (Nat.lt_succ_self M) v'
      rcases hstep M (Nat.lt_succ_self M) with ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨h3, h1⟩
      · have hrot : min (pathX (rotU (rotU u)) (M + 1) +
            pathY (rotU (rotU u)) (M + 1) * pathZ (rotU (rotU u)) (M + 1))
            (min (pathY (rotU (rotU u)) (M + 1) +
              pathZ (rotU (rotU u)) (M + 1) * pathX (rotU (rotU u)) (M + 1))
              (pathZ (rotU (rotU u)) (M + 1) +
                pathX (rotU (rotU u)) (M + 1) * pathY (rotU (rotU u)) (M + 1))) ≤ 1 := by
          refine hcoord0_last M (rotU (rotU u)) (by simp [rotU, hu0]) (by simp [rotU, huN])
            (fun k hk ↦ ⟨(hmono k hk).2.2, (hmono k hk).1, (hmono k hk).2.1⟩)
            (fun k hk ↦ ?_) ⟨h1, h2⟩ ihM
          rcases hstep k hk with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inr (Or.inl ⟨a, b⟩)
          · exact Or.inr (Or.inr ⟨a, b⟩)
          · exact Or.inl ⟨a, b⟩
        rw [pathX_rotU, pathY_rotU, pathY_rotU, pathZ_rotU, pathZ_rotU, pathX_rotU] at hrot
        rwa [min3_rotate'_aux]
      · exact hcoord0_last M u hu0 huN hmono hstep ⟨h2, h3⟩ ihM
      · have hrot : min (pathX (rotU u) (M + 1) +
            pathY (rotU u) (M + 1) * pathZ (rotU u) (M + 1))
            (min (pathY (rotU u) (M + 1) +
              pathZ (rotU u) (M + 1) * pathX (rotU u) (M + 1))
              (pathZ (rotU u) (M + 1) +
                pathX (rotU u) (M + 1) * pathY (rotU u) (M + 1))) ≤ 1 := by
          refine hcoord0_last M (rotU u) (by simp [rotU, hu0]) (by simp [rotU, huN])
            (fun k hk ↦ ⟨(hmono k hk).2.1, (hmono k hk).2.2, (hmono k hk).1⟩)
            (fun k hk ↦ ?_) ⟨h3, h1⟩ ihM
          rcases hstep k hk with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inr (Or.inr ⟨a, b⟩)
          · exact Or.inl ⟨a, b⟩
          · exact Or.inr (Or.inl ⟨a, b⟩)
        rw [pathX_rotU, pathY_rotU, pathZ_rotU] at hrot
        rwa [min3_rotate_aux]

private def gridPath (w : ℕ → ℝ × ℝ × ℝ) (L : ℕ) (k : ℕ) : ℝ × ℝ × ℝ :=
  if k = 0 then (0, 0, 0)
  else if k = 1 then ((w 0).1, 0, 0)
  else if k = 2 then ((w 0).1, (w 0).2.1, 0)
  else if k ≤ L + 3 then w (k - 3)
  else if k = L + 4 then (1, (w L).2.1, (w L).2.2)
  else if k = L + 5 then (1, 1, (w L).2.2)
  else (1, 1, 1)

private theorem gridPath_zero (w : ℕ → ℝ × ℝ × ℝ) (L : ℕ) :
    gridPath w L 0 = (0, 0, 0) := rfl

private theorem gridPath_one (w : ℕ → ℝ × ℝ × ℝ) (L : ℕ) :
    gridPath w L 1 = ((w 0).1, 0, 0) := rfl

private theorem gridPath_two (w : ℕ → ℝ × ℝ × ℝ) (L : ℕ) :
    gridPath w L 2 = ((w 0).1, (w 0).2.1, 0) := rfl

private theorem gridPath_mid (w : ℕ → ℝ × ℝ × ℝ) (L m : ℕ) (hm : m ≤ L) :
    gridPath w L (m + 3) = w m := by
  dsimp only [gridPath]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel]

private theorem gridPath_tail1 (w : ℕ → ℝ × ℝ × ℝ) (L : ℕ) :
    gridPath w L (L + 4) = (1, (w L).2.1, (w L).2.2) := by
  dsimp only [gridPath]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega)]

private theorem gridPath_tail2 (w : ℕ → ℝ × ℝ × ℝ) (L : ℕ) :
    gridPath w L (L + 5) = (1, 1, (w L).2.2) := by
  dsimp only [gridPath]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]

private theorem gridPath_tail3 (w : ℕ → ℝ × ℝ × ℝ) (L : ℕ) :
    gridPath w L (L + 6) = (1, 1, 1) := by
  dsimp only [gridPath]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

private theorem sum_gridPath_split (f : ℕ → ℝ) (L : ℕ) :
    ∑ k ∈ Finset.range (L + 6), f k =
      (f 0 + f 1 + f 2) +
      (∑ m ∈ Finset.range L, f (m + 3)) +
      (f (L + 3) + f (L + 4) + f (L + 5)) := by
  rw [show L + 6 = 3 + L + 3 by omega, Finset.sum_range_add, Finset.sum_range_add]
  have hhead : ∑ k ∈ Finset.range 3, f k = f 0 + f 1 + f 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
  have hmid : ∑ m ∈ Finset.range L, f (3 + m) = ∑ m ∈ Finset.range L, f (m + 3) :=
    Finset.sum_congr rfl fun m _ ↦ congr_arg f (by omega)
  have htail : ∑ j ∈ Finset.range 3, f (3 + L + j) = f (L + 3) + f (L + 4) + f (L + 5) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [show 3 + L + 0 = L + 3 by omega, show 3 + L + 1 = L + 4 by omega,
      show 3 + L + 2 = L + 5 by omega]; ring
  rw [hhead, hmid, htail]

private theorem min_add_mul_le_one_of_int {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (V : Fin 3 → Ω → ℤ) (hIndep : iIndepFun V P) (hMeas : ∀ i, Measurable (V i))
    (hNoTie : ∀ (i j : Fin 3) (ω : Ω), i ≠ j → V i ω ≠ V j ω) :
    min (P.real {ω | V 0 ω < V 1 ω} +
          P.real {ω | V 1 ω < V 2 ω} * P.real {ω | V 2 ω < V 0 ω})
      (min (P.real {ω | V 1 ω < V 2 ω} +
            P.real {ω | V 2 ω < V 0 ω} * P.real {ω | V 0 ω < V 1 ω})
        (P.real {ω | V 2 ω < V 0 ω} +
          P.real {ω | V 0 ω < V 1 ω} * P.real {ω | V 1 ω < V 2 ω})) ≤ 1 := by
  have htrunc : ∀ M : ℕ,
      let aM := P.real {ω | V 0 ω < V 1 ω ∧ -(M : ℤ) ≤ V 1 ω ∧ V 1 ω ≤ (M : ℤ)}
      let bM := P.real {ω | V 1 ω < V 2 ω ∧ -(M : ℤ) ≤ V 2 ω ∧ V 2 ω ≤ (M : ℤ)}
      let cM := P.real {ω | V 2 ω < V 0 ω ∧ -(M : ℤ) ≤ V 0 ω ∧ V 0 ω ≤ (M : ℤ)}
      min (aM + bM * cM) (min (bM + cM * aM) (cM + aM * bM)) ≤ 1 := by
    intro M aM bM cM
    let L : ℕ := 2 * M + 1
    let w : ℕ → ℝ × ℝ × ℝ := fun m ↦
      (P.real {ω | V 0 ω < (m : ℤ) - (M : ℤ)},
       P.real {ω | V 1 ω < (m : ℤ) - (M : ℤ)},
       P.real {ω | V 2 ω < (m : ℤ) - (M : ℤ)})
    let u := gridPath w L
    have hw_step : ∀ (i : Fin 3) (m : ℕ),
        P.real {ω | V i ω < (m : ℤ) + 1 - (M : ℤ)} -
          P.real {ω | V i ω < (m : ℤ) - (M : ℤ)} =
        P.real {ω | V i ω = (m : ℤ) - (M : ℤ)} := by
      intro i m
      have hunion : {ω | V i ω < (m : ℤ) + 1 - (M : ℤ)} =
          {ω | V i ω < (m : ℤ) - (M : ℤ)} ∪ {ω | V i ω = (m : ℤ) - (M : ℤ)} := by
        ext ω; simp only [mem_ofPred_eq, mem_union]; omega
      have hdisj : Disjoint {ω | V i ω < (m : ℤ) - (M : ℤ)} {ω | V i ω = (m : ℤ) - (M : ℤ)} := by
        rw [disjoint_left]; intro ω h1 h2; simp only [mem_ofPred_eq] at h1 h2; omega
      have hm_eq : MeasurableSet {ω | V i ω = (m : ℤ) - (M : ℤ)} :=
        measurableSet_eq_fun (hMeas i) measurable_const
      rw [hunion, Measure.real, measure_union hdisj hm_eq,
        ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
      simp only [Measure.real]; ring
    have hw0_nonneg : ∀ (i : Fin 3) (z : ℤ), 0 ≤ P.real {ω | V i ω < z} := fun _ _ ↦
      probReal_nonneg' P _
    have hw0_le1 : ∀ (i : Fin 3) (z : ℤ), P.real {ω | V i ω < z} ≤ 1 := fun _ _ ↦
      probReal_le_one' P _
    have hu0 : u 0 = (0, 0, 0) := gridPath_zero w L
    have huN : u (L + 6) = (1, 1, 1) := gridPath_tail3 w L
    have hmono : ∀ k < L + 6, (u k).1 ≤ (u (k + 1)).1 ∧
        (u k).2.1 ≤ (u (k + 1)).2.1 ∧ (u k).2.2 ≤ (u (k + 1)).2.2 := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp [u, gridPath_zero, gridPath_one, w, hw0_nonneg]
      by_cases hk1 : k = 1
      · subst hk1; simp [u, gridPath_one, gridPath_two, w, hw0_nonneg]
      by_cases hk2 : k = 2
      · subst hk2
        have h3 : u 3 = w 0 := gridPath_mid w L 0 (Nat.zero_le L)
        simp [u, gridPath_two, h3, w, hw0_nonneg]
      by_cases hk_mid : k < L + 3
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
        have h1 : u (m + 3) = w m := gridPath_mid w L m (by omega)
        have h2 : u (m + 3 + 1) = w (m + 1) := by
          rw [show m + 3 + 1 = (m + 1) + 3 by omega]
          exact gridPath_mid w L (m + 1) (by omega)
        rw [h1, h2]
        refine ⟨?_, ?_, ?_⟩
        · have h := hw_step 0 m; have hn := probReal_nonneg' P {ω | V 0 ω = (m : ℤ) - (M : ℤ)}
          dsimp [w]; linarith
        · have h := hw_step 1 m; have hn := probReal_nonneg' P {ω | V 1 ω = (m : ℤ) - (M : ℤ)}
          dsimp [w]; linarith
        · have h := hw_step 2 m; have hn := probReal_nonneg' P {ω | V 2 ω = (m : ℤ) - (M : ℤ)}
          dsimp [w]; linarith
      by_cases hk3 : k = L + 3
      · subst hk3
        rw [show u (L + 3) = w L from gridPath_mid w L L le_rfl,
          show u (L + 3 + 1) = (1, (w L).2.1, (w L).2.2) from gridPath_tail1 w L]
        simp [w, hw0_le1]
      by_cases hk4 : k = L + 4
      · subst hk4
        rw [show u (L + 4) = (1, (w L).2.1, (w L).2.2) from gridPath_tail1 w L,
          show u (L + 4 + 1) = (1, 1, (w L).2.2) from gridPath_tail2 w L]
        simp [w, hw0_le1]
      · have hk5 : k = L + 5 := by omega
        subst hk5
        rw [show u (L + 5) = (1, 1, (w L).2.2) from gridPath_tail2 w L,
          show u (L + 5 + 1) = (1, 1, 1) from gridPath_tail3 w L]
        simp [w, hw0_le1]
    have hstep : ∀ k < L + 6,
        ((u (k + 1)).1 = (u k).1 ∧ (u (k + 1)).2.1 = (u k).2.1) ∨
        ((u (k + 1)).2.1 = (u k).2.1 ∧ (u (k + 1)).2.2 = (u k).2.2) ∨
        ((u (k + 1)).2.2 = (u k).2.2 ∧ (u (k + 1)).1 = (u k).1) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp [u, gridPath_zero, gridPath_one]
      by_cases hk1 : k = 1
      · subst hk1; simp [u, gridPath_one, gridPath_two]
      by_cases hk2 : k = 2
      · subst hk2
        have h3 : u 3 = w 0 := gridPath_mid w L 0 (Nat.zero_le L)
        simp [u, gridPath_two, h3]
      by_cases hk_mid : k < L + 3
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
        have h1 : u (m + 3) = w m := gridPath_mid w L m (by omega)
        have h2 : u (m + 3 + 1) = w (m + 1) := by
          rw [show m + 3 + 1 = (m + 1) + 3 by omega]
          exact gridPath_mid w L (m + 1) (by omega)
        rw [h1, h2]
        have hat_most_one : ∀ (i j : Fin 3), i ≠ j →
            P.real {ω | V i ω = (m : ℤ) - (M : ℤ)} = 0 ∨
            P.real {ω | V j ω = (m : ℤ) - (M : ℤ)} = 0 := by
          intro i j hij
          have hdisj : (V i ⁻¹' {(m : ℤ) - (M : ℤ)}) ∩
              (V j ⁻¹' {(m : ℤ) - (M : ℤ)}) = ∅ := by
            ext ω; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
              iff_false, not_and]
            exact fun hi hj ↦ hNoTie i j ω hij (hi.trans hj.symm)
          have hmul : P.real {ω | V i ω = (m : ℤ) - (M : ℤ)} *
              P.real {ω | V j ω = (m : ℤ) - (M : ℤ)} = 0 := by
            have hm := (hIndep.indepFun hij).measure_inter_preimage_eq_mul
              {(m : ℤ) - (M : ℤ)} {(m : ℤ) - (M : ℤ)}
              (measurableSet_singleton _) (measurableSet_singleton _)
            rw [hdisj, measure_empty] at hm
            have hm' := congr_arg ENNReal.toReal hm.symm
            rwa [ENNReal.toReal_mul, ENNReal.toReal_zero] at hm'
          exact mul_eq_zero.mp hmul
        have hs0 := hw_step 0 m; have hs1 := hw_step 1 m; have hs2 := hw_step 2 m
        rcases hat_most_one 0 1 (by decide) with h0 | h1'
        · rcases hat_most_one 1 2 (by decide) with h1'' | h2'
          · exact Or.inl ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
          · exact Or.inr (Or.inr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩)
        · rcases hat_most_one 0 2 (by decide) with h0' | h2'
          · exact Or.inl ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
          · exact Or.inr (Or.inl ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩)
      by_cases hk3 : k = L + 3
      · subst hk3
        rw [show u (L + 3) = w L from gridPath_mid w L L le_rfl,
          show u (L + 3 + 1) = (1, (w L).2.1, (w L).2.2) from gridPath_tail1 w L]
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      by_cases hk4 : k = L + 4
      · subst hk4
        rw [show u (L + 4) = (1, (w L).2.1, (w L).2.2) from gridPath_tail1 w L,
          show u (L + 4 + 1) = (1, 1, (w L).2.2) from gridPath_tail2 w L]
        exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · have hk5 : k = L + 5 := by omega
        subst hk5
        rw [show u (L + 5) = (1, 1, (w L).2.2) from gridPath_tail2 w L,
          show u (L + 5 + 1) = (1, 1, 1) from gridPath_tail3 w L]
        exact Or.inl ⟨rfl, rfl⟩
    have hpath_le : ∀ (i j : Fin 3), i ≠ j →
        P.real {ω | V i ω < V j ω ∧ -(M : ℤ) ≤ V j ω ∧ V j ω ≤ (M : ℤ)} ≤
          ∑ m ∈ Finset.range L,
            P.real {ω | V i ω < (m : ℤ) - (M : ℤ)} *
              (P.real {ω | V j ω < (m : ℤ) + 1 - (M : ℤ)} -
                P.real {ω | V j ω < (m : ℤ) - (M : ℤ)}) := by
      intro i j hij
      have hdisj : (Finset.range L : Set ℕ).PairwiseDisjoint
          (fun m ↦ {ω | V i ω < (m : ℤ) - (M : ℤ)} ∩ {ω | V j ω = (m : ℤ) - (M : ℤ)}) := by
        intro m _ n _ hmn; change Disjoint _ _; rw [disjoint_left]
        intro ω ⟨_, hm⟩ ⟨_, hn⟩; simp only [mem_ofPred_eq] at hm hn; omega
      have hunion : {ω | V i ω < V j ω ∧ -(M : ℤ) ≤ V j ω ∧ V j ω ≤ (M : ℤ)} =
          ⋃ m ∈ Finset.range L,
            ({ω | V i ω < (m : ℤ) - (M : ℤ)} ∩ {ω | V j ω = (m : ℤ) - (M : ℤ)}) := by
        ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_inter_iff, exists_prop]
        exact ⟨fun ⟨hlt, hlow, hhigh⟩ ↦ ⟨(V j ω + (M : ℤ)).toNat, by omega, by omega, by omega⟩,
          fun ⟨m, hm, h1, h2⟩ ↦ by omega⟩
      rw [hunion, Measure.real, measure_biUnion_finset hdisj (fun m _ ↦
        (measurableSet_lt (hMeas i) measurable_const).inter
          (measurableSet_eq_fun (hMeas j) measurable_const)),
        ENNReal.toReal_sum (fun m _ ↦ measure_ne_top P _)]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [hw_step j m]
      have hm := (hIndep.indepFun hij).measure_inter_preimage_eq_mul
        (Iio ((m : ℤ) - (M : ℤ))) {(m : ℤ) - (M : ℤ)}
        measurableSet_Iio (measurableSet_singleton _)
      have hset : (V i ⁻¹' Iio ((m : ℤ) - (M : ℤ))) ∩ (V j ⁻¹' {(m : ℤ) - (M : ℤ)}) =
          {ω | V i ω < (m : ℤ) - (M : ℤ)} ∩ {ω | V j ω = (m : ℤ) - (M : ℤ)} := rfl
      rw [← hset]
      simp only [Measure.real, hm, ENNReal.toReal_mul]; rfl
    have hmid_step : ∀ m ∈ Finset.range L, u (m + 3) = w m ∧ u (m + 4) = w (m + 1) := by
      intro m hm
      have hlt := Finset.mem_range.mp hm
      refine ⟨gridPath_mid w L m (by omega), ?_⟩
      rw [show m + 4 = (m + 1) + 3 by omega]
      exact gridPath_mid w L (m + 1) (by omega)
    have hcoord_le : ∀ (i j : Fin 3) (f g : ℝ × ℝ × ℝ → ℝ),
        i ≠ j →
        0 ≤ f (u 0) * (g (u 1) - g (u 0)) + f (u 1) * (g (u 2) - g (u 1)) +
          f (u 2) * (g (u 3) - g (u 2)) →
        0 ≤ f (u (L + 3)) * (g (u (L + 4)) - g (u (L + 3))) +
          f (u (L + 4)) * (g (u (L + 5)) - g (u (L + 4))) +
          f (u (L + 5)) * (g (u (L + 6)) - g (u (L + 5))) →
        (∀ m : ℕ, f (w m) = P.real {ω | V i ω < (m : ℤ) - (M : ℤ)} ∧
          g (w m) = P.real {ω | V j ω < (m : ℤ) - (M : ℤ)}) →
        P.real {ω | V i ω < V j ω ∧ -(M : ℤ) ≤ V j ω ∧ V j ω ≤ (M : ℤ)} ≤
          ∑ k ∈ Finset.range (L + 6), f (u k) * (g (u (k + 1)) - g (u k)) := by
      intro i j f g hij hhead htail hfw
      rw [sum_gridPath_split]
      have hmid : ∑ m ∈ Finset.range L, f (u (m + 3)) * (g (u (m + 4)) - g (u (m + 3))) =
          ∑ m ∈ Finset.range L, P.real {ω | V i ω < (m : ℤ) - (M : ℤ)} *
            (P.real {ω | V j ω < (m : ℤ) + 1 - (M : ℤ)} -
              P.real {ω | V j ω < (m : ℤ) - (M : ℤ)}) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        obtain ⟨ha, hb⟩ := hmid_step m hm
        rw [ha, hb, (hfw m).1, (hfw m).2, (hfw (m + 1)).2]; push_cast; rfl
      have hple := hpath_le i j hij; linarith
    have ha_le : aM ≤ pathX u (L + 6) := by
      refine hcoord_le 0 1 Prod.fst (fun p ↦ p.2.1) (by decide) ?_ ?_ (fun _ ↦ ⟨rfl, rfl⟩)
      · dsimp only [u]; rw [gridPath_zero, gridPath_one, gridPath_two,
          gridPath_mid w L 0 (Nat.zero_le L)]
        dsimp only [w]
        nlinarith [hw0_nonneg 0 ((0 : ℕ) - (M : ℤ)), hw0_nonneg 1 ((0 : ℕ) - (M : ℤ))]
      · dsimp only [u]
        rw [gridPath_mid w L L le_rfl, gridPath_tail1, gridPath_tail2, gridPath_tail3]
        dsimp only [w]; nlinarith [hw0_le1 1 ((L : ℤ) - (M : ℤ))]
    have hb_le : bM ≤ pathY u (L + 6) := by
      refine hcoord_le 1 2 (fun p ↦ p.2.1) (fun p ↦ p.2.2) (by decide) ?_ ?_ (fun _ ↦ ⟨rfl, rfl⟩)
      · dsimp only [u]; rw [gridPath_zero, gridPath_one, gridPath_two,
          gridPath_mid w L 0 (Nat.zero_le L)]
        dsimp only [w]
        nlinarith [hw0_nonneg 1 ((0 : ℕ) - (M : ℤ)), hw0_nonneg 2 ((0 : ℕ) - (M : ℤ))]
      · dsimp only [u]
        rw [gridPath_mid w L L le_rfl, gridPath_tail1, gridPath_tail2, gridPath_tail3]
        dsimp only [w]; nlinarith [hw0_le1 2 ((L : ℤ) - (M : ℤ))]
    have hc_le : cM ≤ pathZ u (L + 6) := by
      refine hcoord_le 2 0 (fun p ↦ p.2.2) Prod.fst (by decide) ?_ ?_ (fun _ ↦ ⟨rfl, rfl⟩)
      · dsimp only [u]; rw [gridPath_zero, gridPath_one, gridPath_two,
          gridPath_mid w L 0 (Nat.zero_le L)]
        dsimp only [w]
        nlinarith [hw0_nonneg 0 ((0 : ℕ) - (M : ℤ)), hw0_nonneg 2 ((0 : ℕ) - (M : ℤ))]
      · dsimp only [u]
        rw [gridPath_mid w L L le_rfl, gridPath_tail1, gridPath_tail2, gridPath_tail3]
        dsimp only [w]
        nlinarith [hw0_le1 0 ((L : ℤ) - (M : ℤ)), hw0_nonneg 2 ((L : ℤ) - (M : ℤ))]
    have hus := usiskin_discrete (L + 6) u hu0 huN hmono hstep
    have ha0 : 0 ≤ aM := probReal_nonneg' P _
    have hb0 : 0 ≤ bM := probReal_nonneg' P _
    have hc0 : 0 ≤ cM := probReal_nonneg' P _
    have hp := pathX_nonneg_le_one hu0 huN hmono
    have h1 : aM + bM * cM ≤ pathX u (L + 6) + pathY u (L + 6) * pathZ u (L + 6) := by
      nlinarith [hp.1.1, hp.2.1.1, hp.2.2.1]
    have h2 : bM + cM * aM ≤ pathY u (L + 6) + pathZ u (L + 6) * pathX u (L + 6) := by
      nlinarith [hp.1.1, hp.2.1.1, hp.2.2.1]
    have h3 : cM + aM * bM ≤ pathZ u (L + 6) + pathX u (L + 6) * pathY u (L + 6) := by
      nlinarith [hp.1.1, hp.2.1.1, hp.2.2.1]
    exact (min_le_min h1 (min_le_min h2 h3)).trans hus
  have htend : ∀ i j : Fin 3, Filter.Tendsto
      (fun M : ℕ ↦ P.real {ω | V i ω < V j ω ∧ -(M : ℤ) ≤ V j ω ∧ V j ω ≤ (M : ℤ)})
      Filter.atTop (nhds (P.real {ω | V i ω < V j ω})) := by
    intro i j
    have hmono : Monotone
        (fun M : ℕ ↦ {ω | V i ω < V j ω ∧ -(M : ℤ) ≤ V j ω ∧ V j ω ≤ (M : ℤ)}) :=
      fun _ _ _ _ ⟨h1, _, _⟩ ↦ ⟨h1, by omega, by omega⟩
    have hunion : (⋃ M : ℕ, {ω | V i ω < V j ω ∧ -(M : ℤ) ≤ V j ω ∧ V j ω ≤ (M : ℤ)}) =
        {ω | V i ω < V j ω} := by
      ext ω; simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨_, h, _, _⟩ ↦ h, fun h ↦ ⟨(V j ω).natAbs, h, by omega, by omega⟩⟩
    have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
    rw [hunion] at ht
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht
  have hlim := ((htend 0 1).add ((htend 1 2).mul (htend 2 0))).min
    (((htend 1 2).add ((htend 2 0).mul (htend 0 1))).min
      ((htend 2 0).add ((htend 0 1).mul (htend 1 2))))
  exact le_of_tendsto' hlim htrunc

/-- Any cyclic triple $(x, y, z)$ satisfies $\min(x + yz, y + zx, z + xy) \le 1$. -/
theorem IsCyclicTriple.min_add_mul_le_one {x y z : ℝ} (h : IsCyclicTriple x y z) :
    min (x + y * z) (min (y + z * x) (z + x * y)) ≤ 1 := by
  obtain ⟨_, _, Ω, mΩ, P, hP, U, hIndep, hMeas, hTie, hProb⟩ := h
  have hx_eq : P.real {ω | U 0 ω < U 1 ω} = x := by
    simpa [cyclicSucc_eq_add_one] using hProb 0
  have hy_eq : P.real {ω | U 1 ω < U 2 ω} = y := by
    simpa [cyclicSucc_eq_add_one] using hProb 1
  have hz_eq : P.real {ω | U 2 ω < U 0 ω} = z := by
    simpa [cyclicSucc_eq_add_one] using hProb 2
  let V : ℕ → Fin 3 → Ω → ℤ := fun k i ω ↦ 3 * ⌊(2 : ℝ) ^ k * U i ω⌋ + (i.val : ℤ)
  have hV_step : ∀ k : ℕ,
      min (P.real {ω | V k 0 ω < V k 1 ω} +
            P.real {ω | V k 1 ω < V k 2 ω} * P.real {ω | V k 2 ω < V k 0 ω})
        (min (P.real {ω | V k 1 ω < V k 2 ω} +
              P.real {ω | V k 2 ω < V k 0 ω} * P.real {ω | V k 0 ω < V k 1 ω})
          (P.real {ω | V k 2 ω < V k 0 ω} +
            P.real {ω | V k 0 ω < V k 1 ω} * P.real {ω | V k 1 ω < V k 2 ω})) ≤ 1 := by
    intro k
    have hV_meas : ∀ i : Fin 3,
        Measurable (fun r : ℝ ↦ 3 * ⌊(2 : ℝ) ^ k * r⌋ + (i.val : ℤ)) := fun i ↦
      ((Int.measurable_floor.comp (measurable_const.mul measurable_id)).const_mul 3).add
        measurable_const
    refine min_add_mul_le_one_of_int (V k) (hIndep.comp _ hV_meas)
      (fun i ↦ (hV_meas i).comp (hMeas i)) ?_
    intro i j ω hij
    have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hi : i.val < 3 := i.isLt
    have hj : j.val < 3 := j.isLt
    dsimp only [V]
    omega
  have htend_pair : ∀ {i j : Fin 3}, i ≠ j →
      Filter.Tendsto (fun k : ℕ ↦ P.real {ω | V k i ω < V k j ω})
        Filter.atTop (nhds (P.real {ω | U i ω < U j ω})) := by
    intro i j hij
    have hlow_sub : ∀ k : ℕ, {ω | U i ω + 1 / (2 : ℝ) ^ k < U j ω} ⊆ {ω | V k i ω < V k j ω} := by
      intro k ω hlt
      simp only [mem_ofPred_eq, V] at hlt ⊢
      have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hmul : (2 : ℝ) ^ k * U i ω + 1 < (2 : ℝ) ^ k * U j ω := by
        calc (2 : ℝ) ^ k * U i ω + 1 = (2 : ℝ) ^ k * (U i ω + 1 / (2 : ℝ) ^ k) := by
              field_simp [hpow.ne']
          _ < (2 : ℝ) ^ k * U j ω := mul_lt_mul_of_pos_left hlt hpow
      have hfl : ⌊(2 : ℝ) ^ k * U i ω⌋ + 1 ≤ ⌊(2 : ℝ) ^ k * U j ω⌋ := by
        rw [← Int.floor_add_one]; exact Int.floor_mono hmul.le
      have hi : i.val < 3 := i.isLt; have hj : j.val < 3 := j.isLt; omega
    have hhigh_sub : ∀ k : ℕ,
        {ω | V k i ω < V k j ω} ⊆ {ω | U j ω + 1 / (2 : ℝ) ^ k < U i ω}ᶜ := by
      intro k ω hV hlt
      simp only [mem_ofPred_eq, V] at hV hlt
      have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hmul : (2 : ℝ) ^ k * U j ω + 1 < (2 : ℝ) ^ k * U i ω := by
        calc (2 : ℝ) ^ k * U j ω + 1 = (2 : ℝ) ^ k * (U j ω + 1 / (2 : ℝ) ^ k) := by
              field_simp [hpow.ne']
          _ < (2 : ℝ) ^ k * U i ω := mul_lt_mul_of_pos_left hlt hpow
      have hfl : ⌊(2 : ℝ) ^ k * U j ω⌋ + 1 ≤ ⌊(2 : ℝ) ^ k * U i ω⌋ := by
        rw [← Int.floor_add_one]; exact Int.floor_mono hmul.le
      have hi : i.val < 3 := i.isLt; have hj : j.val < 3 := j.isLt; omega
    have hlim_lt : ∀ (a b : Fin 3),
        Filter.Tendsto (fun k : ℕ ↦ P.real {ω | U a ω + 1 / (2 : ℝ) ^ k < U b ω})
          Filter.atTop (nhds (P.real {ω | U a ω < U b ω})) := by
      intro a b
      have hmono : Monotone (fun k : ℕ ↦ {ω | U a ω + 1 / (2 : ℝ) ^ k < U b ω}) := by
        intro m n hmn ω hω
        simp only [mem_ofPred_eq] at hω ⊢
        have hd : 1 / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ m :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hmn)
        linarith
      have hunion : (⋃ k : ℕ, {ω | U a ω + 1 / (2 : ℝ) ^ k < U b ω}) = {ω | U a ω < U b ω} := by
        ext ω; simp only [mem_iUnion, mem_ofPred_eq]
        refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hlt ↦ ?_⟩
        · have : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
          linarith
        · have hdiff : 0 < U b ω - U a ω := by linarith
          obtain ⟨k, hk⟩ :=
            pow_unbounded_of_one_lt (1 / (U b ω - U a ω)) (by norm_num : (1 : ℝ) < 2)
          refine ⟨k, ?_⟩
          have h1 : 1 < (2 : ℝ) ^ k * (U b ω - U a ω) := (div_lt_iff₀ hdiff).mp hk
          have h2 : 1 / (2 : ℝ) ^ k < U b ω - U a ω :=
            (div_lt_iff₀ (by positivity)).mpr (by linarith)
          linarith
      have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
      rw [hunion] at ht
      exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht
    have hcomp_eq : 1 - P.real {ω | U j ω < U i ω} = P.real {ω | U i ω < U j ω} := by
      let A := {ω | U i ω < U j ω}
      let B := {ω | U j ω < U i ω}
      let E := {ω | U i ω = U j ω}
      have hAc : Aᶜ = B ∪ E := by
        ext ω
        simp only [A, B, E, mem_compl_iff, mem_ofPred_eq, not_lt, mem_union]
        exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
      have hdisj : Disjoint B E := by
        rw [disjoint_left]
        intro ω hB hE
        simp only [B, E, mem_ofPred_eq] at hB hE
        linarith
      have hE0 : P.real E = 0 := by
        simp only [E, Measure.real, hTie i j hij, ENNReal.toReal_zero]
      have hunion : P.real (B ∪ E) = P.real B + P.real E := by
        simp only [Measure.real,
          measure_union hdisj (measurableSet_eq_fun (hMeas i) (hMeas j))]
        exact ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)
      have hcomp := probReal_add_probReal_compl (μ := P) (measurableSet_lt (hMeas i) (hMeas j))
      rw [hAc, hunion, hE0, add_zero] at hcomp
      linarith
    have hupper_tend : Filter.Tendsto
        (fun k : ℕ ↦ P.real {ω | U j ω + 1 / (2 : ℝ) ^ k < U i ω}ᶜ)
        Filter.atTop (nhds (P.real {ω | U i ω < U j ω})) := by
      have hsub_eq : ∀ k : ℕ, P.real {ω | U j ω + 1 / (2 : ℝ) ^ k < U i ω}ᶜ =
          1 - P.real {ω | U j ω + 1 / (2 : ℝ) ^ k < U i ω} := by
        intro k
        have hm : MeasurableSet {ω | U j ω + 1 / (2 : ℝ) ^ k < U i ω} :=
          measurableSet_lt ((hMeas j).add measurable_const) (hMeas i)
        linarith [probReal_add_probReal_compl (μ := P) hm]
      simp_rw [hsub_eq]
      rw [← hcomp_eq]
      exact tendsto_const_nhds.sub (hlim_lt j i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim_lt i j) hupper_tend
      (fun k ↦ probReal_mono' P (hlow_sub k))
      (fun k ↦ probReal_mono' P (hhigh_sub k))
  have ht01 := htend_pair (by decide : (0 : Fin 3) ≠ 1)
  have ht12 := htend_pair (by decide : (1 : Fin 3) ≠ 2)
  have ht20 := htend_pair (by decide : (2 : Fin 3) ≠ 0)
  rw [hx_eq] at ht01
  rw [hy_eq] at ht12
  rw [hz_eq] at ht20
  have hlim := (ht01.add (ht12.mul ht20)).min
    ((ht12.add (ht20.mul ht01)).min (ht20.add (ht01.mul ht12)))
  exact le_of_tendsto' hlim hV_step

/-! ### Discrete product-space realization for Trybula sufficiency -/

private noncomputable def discreteCoordMeasure (w : ℤ → ℝ) : Measure ℤ :=
  (Finset.Icc (0 : ℤ) 6).sum (fun k ↦ ENNReal.ofReal (w k) • Measure.dirac k)

private theorem discreteCoordMeasure_apply (w : ℤ → ℝ) (S : Set ℤ) :
    discreteCoordMeasure w S =
      (Finset.Icc (0 : ℤ) 6).sum (fun k ↦ ENNReal.ofReal (w k) * S.indicator 1 k) := by
  simp [discreteCoordMeasure]

private theorem discreteCoordMeasure_singleton (w : ℤ → ℝ) {k : ℤ}
    (hk : k ∈ Finset.Icc (0 : ℤ) 6) :
    discreteCoordMeasure w {k} = ENNReal.ofReal (w k) := by
  rw [discreteCoordMeasure_apply, Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hlk)]
  · intro hk'
    exact False.elim (hk' hk)

private theorem discreteCoordMeasure_univ {w : ℤ → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : (Finset.Icc (0 : ℤ) 6).sum w = 1) :
    discreteCoordMeasure w univ = 1 := by
  rw [discreteCoordMeasure_apply]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw0 k), hw1, ENNReal.ofReal_one]

private theorem discreteCoordMeasure_compl_Icc {w : ℤ → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : (Finset.Icc (0 : ℤ) 6).sum w = 1) :
    discreteCoordMeasure w (Set.Icc (0 : ℤ) 6)ᶜ = 0 := by
  have huniv : discreteCoordMeasure w univ = 1 := discreteCoordMeasure_univ hw0 hw1
  have hIcc : discreteCoordMeasure w (Set.Icc (0 : ℤ) 6) = 1 := by
    rw [discreteCoordMeasure_apply]
    have hsum : (Finset.Icc (0 : ℤ) 6).sum
        (fun k ↦ ENNReal.ofReal (w k) * (Set.Icc (0 : ℤ) 6).indicator 1 k) =
        (Finset.Icc (0 : ℤ) 6).sum (fun k ↦ ENNReal.ofReal (w k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [Finset.mem_Icc.mp hk]
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw0 k), hw1, ENNReal.ofReal_one]
  have hadd := measure_add_measure_compl
    (μ := discreteCoordMeasure w) (s := Set.Icc (0 : ℤ) 6) trivial
  have hadd' : (1 : ENNReal) + discreteCoordMeasure w (Set.Icc (0 : ℤ) 6)ᶜ = 1 + 0 := by
    simpa [hIcc, huniv] using hadd
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hadd'

private theorem isCyclicTriple_of_weights {x y z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (w : Fin 3 → ℤ → ℝ)
    (hw0 : ∀ i k, 0 ≤ w i k)
    (hw1 : ∀ i, (Finset.Icc (0 : ℤ) 6).sum (w i) = 1)
    (hdisj : ∀ i j k, i ≠ j → w i k = 0 ∨ w j k = 0)
    (hx_eq : (Finset.Icc (0 : ℤ) 6).sum (fun k ↦
      (Finset.Icc (0 : ℤ) 6).sum (fun l ↦ if k < l then w 0 k * w 1 l else 0)) = x)
    (hy_eq : (Finset.Icc (0 : ℤ) 6).sum (fun k ↦
      (Finset.Icc (0 : ℤ) 6).sum (fun l ↦ if k < l then w 1 k * w 2 l else 0)) = y)
    (hz_eq : (Finset.Icc (0 : ℤ) 6).sum (fun k ↦
      (Finset.Icc (0 : ℤ) 6).sum (fun l ↦ if k < l then w 2 k * w 0 l else 0)) = z) :
    IsCyclicTriple x y z := by
  let μ : Fin 3 → Measure ℤ := fun i ↦ discreteCoordMeasure (w i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    ⟨discreteCoordMeasure_univ (hw0 i) (hw1 i)⟩
  let P : Measure (Fin 3 → ℤ) := Measure.pi μ
  have hP : IsProbabilityMeasure P := inferInstance
  let U : Fin 3 → (Fin 3 → ℤ) → ℝ := fun i ω ↦ (ω i : ℝ)
  have hpair : ∀ {i j : Fin 3}, i ≠ j → ∀ {k l : ℤ},
      k ∈ Finset.Icc (0 : ℤ) 6 → l ∈ Finset.Icc (0 : ℤ) 6 →
      P {ω | ω i = k ∧ ω j = l} = ENNReal.ofReal (w i k * w j l) := by
    intro i j hij k l hk hl
    let s : Fin 3 → Set ℤ := fun m ↦ if m = i then {k} else if m = j then {l} else univ
    have hset : {ω : Fin 3 → ℤ | ω i = k ∧ ω j = l} = Set.univ.pi s := by
      ext ω
      simp only [mem_ofPred_eq, mem_pi, mem_univ, forall_true_left, s]
      constructor
      · rintro ⟨rfl, rfl⟩ m
        split_ifs with hmi hmj
        · subst hmi; simp
        · subst hmj; simp
        · simp
      · intro hm
        refine ⟨?_, ?_⟩
        · have hi := hm i
          simp only [↓reduceIte, mem_singleton_iff] at hi
          exact hi
        · have hj := hm j
          simp only [hij.symm, ↓reduceIte, mem_singleton_iff] at hj
          exact hj
    rw [hset, Measure.pi_pi]
    have hprod : (∏ m : Fin 3, μ m (s m)) = μ i {k} * μ j {l} := by
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals
        simp only [Fin.prod_univ_three, s, μ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq,
          measure_univ, mul_one, one_mul]
      all_goals exact mul_comm _ _
    rw [hprod]
    simp only [μ, discreteCoordMeasure_singleton _ hk, discreteCoordMeasure_singleton _ hl,
      ENNReal.ofReal_mul (hw0 i k)]
  have hlt_formula : ∀ {i j : Fin 3}, i ≠ j →
      P.real {ω | U i ω < U j ω} =
        (Finset.Icc (0 : ℤ) 6).sum (fun k ↦
          (Finset.Icc (0 : ℤ) 6).sum (fun l ↦ if k < l then w i k * w j l else 0)) := by
    intro i j hij
    let I := Finset.Icc (0 : ℤ) 6
    let P_pairs := (I ×ˢ I).filter (fun p : ℤ × ℤ ↦ p.1 < p.2)
    let E_good : Set (Fin 3 → ℤ) := ⋃ p ∈ P_pairs, {ω | ω i = p.1 ∧ ω j = p.2}
    let N_i : Set (Fin 3 → ℤ) := {ω | ω i ∉ (I : Set ℤ)}
    let N_j : Set (Fin 3 → ℤ) := {ω | ω j ∉ (I : Set ℤ)}
    have hNi : P N_i = 0 := by
      let s : Fin 3 → Set ℤ := fun m ↦ if m = i then ((I : Set ℤ))ᶜ else univ
      have hs : N_i = Set.univ.pi s := by
        ext ω
        simp only [N_i, mem_ofPred_eq, mem_pi, mem_univ, forall_true_left, s]
        constructor
        · intro hi m
          split_ifs with hm
          · exact hm ▸ hi
          · exact mem_univ _
        · intro hm; simpa [s] using hm i
      rw [hs, Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ i)]
      simp only [s, μ, I, ↓reduceIte, Finset.coe_Icc]
      exact discreteCoordMeasure_compl_Icc (hw0 i) (hw1 i)
    have hNj : P N_j = 0 := by
      let s : Fin 3 → Set ℤ := fun m ↦ if m = j then ((I : Set ℤ))ᶜ else univ
      have hs : N_j = Set.univ.pi s := by
        ext ω
        simp only [N_j, mem_ofPred_eq, mem_pi, mem_univ, forall_true_left, s]
        constructor
        · intro hj m
          split_ifs with hm
          · exact hm ▸ hj
          · exact mem_univ _
        · intro hm; simpa [s] using hm j
      rw [hs, Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ j)]
      simp only [s, μ, I, ↓reduceIte, Finset.coe_Icc]
      exact discreteCoordMeasure_compl_Icc (hw0 j) (hw1 j)
    have hsub1 : {ω | U i ω < U j ω} ⊆ E_good ∪ (N_i ∪ N_j) := by
      intro ω hlt
      by_cases hi : ω i ∈ I
      · by_cases hj : ω j ∈ I
        · apply Or.inl
          simp only [E_good, mem_iUnion, exists_prop]
          refine ⟨(ω i, ω j), ?_, rfl, rfl⟩
          simp only [P_pairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hi, hj⟩, Int.cast_lt.mp (mem_ofPred_eq.mp hlt)⟩
        · exact Or.inr (Or.inr hj)
      · exact Or.inr (Or.inl hi)
    have hsub2 : E_good ⊆ {ω | U i ω < U j ω} := by
      intro ω hω
      simp only [E_good, mem_iUnion, exists_prop] at hω
      obtain ⟨p, hp, hpi, hpj⟩ := hω
      simp only [P_pairs, Finset.mem_filter] at hp
      simp only [U, mem_ofPred_eq, hpi, hpj, Int.cast_lt]
      exact hp.2
    have hPe : P {ω | U i ω < U j ω} = P E_good := by
      refine le_antisymm ?_ (measure_mono hsub2)
      calc P {ω | U i ω < U j ω} ≤ P (E_good ∪ (N_i ∪ N_j)) := measure_mono hsub1
        _ ≤ P E_good + (P N_i + P N_j) :=
          (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
        _ = P E_good := by simp [hNi, hNj]
    have hdisj_pairs : (P_pairs : Set (ℤ × ℤ)).PairwiseDisjoint
        (fun p : ℤ × ℤ ↦ {ω : Fin 3 → ℤ | ω i = p.1 ∧ ω j = p.2}) := by
      intro p _ q _ hpq
      change Disjoint _ _
      rw [disjoint_left]
      intro ω ⟨hpi, hpj⟩ ⟨hqi, hqj⟩
      exact hpq (Prod.ext (hpi.symm.trans hqi) (hpj.symm.trans hqj))
    rw [Measure.real, hPe, measure_biUnion_finset hdisj_pairs
      (fun p _ ↦ (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply j) measurable_const))]
    rw [ENNReal.toReal_sum (fun p _ ↦ measure_ne_top P _)]
    rw [← Finset.sum_product']
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_product] at hp
    split_ifs with hlt
    · rw [hpair hij hp.1 hp.2, ENNReal.toReal_ofReal (mul_nonneg (hw0 i p.1) (hw0 j p.2))]
    · rfl
  refine ⟨by decide, fun i ↦ by fin_cases i <;> assumption,
    Fin 3 → ℤ, inferInstance, P, hP, U, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_pi (fun _ ↦ measurable_from_top.aemeasurable)
  · exact fun i ↦ measurable_from_top.comp (measurable_pi_apply i)
  · intro i j hij
    let I := Finset.Icc (0 : ℤ) 6
    let N_i : Set (Fin 3 → ℤ) := {ω | ω i ∉ (I : Set ℤ)}
    have hNi : P N_i = 0 := by
      let s : Fin 3 → Set ℤ := fun m ↦ if m = i then ((I : Set ℤ))ᶜ else univ
      have hs : N_i = Set.univ.pi s := by
        ext ω
        simp only [N_i, mem_ofPred_eq, mem_pi, mem_univ, forall_true_left, s]
        constructor
        · intro hi m
          split_ifs with hm
          · exact hm ▸ hi
          · exact mem_univ _
        · intro hm; simpa [s] using hm i
      rw [hs, Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ i)]
      simp only [s, μ, I, ↓reduceIte, Finset.coe_Icc]
      exact discreteCoordMeasure_compl_Icc (hw0 i) (hw1 i)
    have hsub : {ω | U i ω = U j ω} ⊆ N_i ∪ ⋃ k ∈ (I : Set ℤ), {ω | ω i = k ∧ ω j = k} := by
      intro ω heq
      by_cases hi : ω i ∈ I
      · apply Or.inr
        simp only [mem_iUnion, Finset.mem_coe, exists_prop]
        exact ⟨ω i, hi, rfl, Int.cast_inj.mp heq.symm⟩
      · exact Or.inl hi
    refine measure_mono_null hsub (measure_union_null hNi ?_)
    rw [measure_biUnion_null_iff I.countable_toSet]
    intro k hk
    rw [hpair hij hk hk]
    rcases hdisj i j k hij with h | h <;> simp [h]
  · intro i
    fin_cases i
    · simpa [cyclicSucc_eq_add_one] using (hlt_formula (by decide : (0 : Fin 3) ≠ 1)).trans hx_eq
    · simpa [cyclicSucc_eq_add_one] using (hlt_formula (by decide : (1 : Fin 3) ≠ 2)).trans hy_eq
    · simpa [cyclicSucc_eq_add_one] using (hlt_formula (by decide : (2 : Fin 3) ≠ 0)).trans hz_eq

private theorem sum_Icc_zero_six (f : ℤ → ℝ) :
    (Finset.Icc (0 : ℤ) 6).sum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have h : Finset.Icc (0 : ℤ) 6 = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [h]
  simp only [Finset.mem_insert, zero_ne_one, OfNat.zero_ne_ofNat, Finset.mem_singleton,
    or_self, not_false_eq_true, Finset.sum_insert, Int.reduceEq, Finset.sum_singleton]
  ring

private theorem sum_Icc_zero_six_mul (f g : ℤ → ℝ) :
    (Finset.Icc (0 : ℤ) 6).sum (fun k ↦
      (Finset.Icc (0 : ℤ) 6).sum (fun l ↦ if k < l then f k * g l else 0)) =
      f 0 * (g 1 + g 2 + g 3 + g 4 + g 5 + g 6) +
        f 1 * (g 2 + g 3 + g 4 + g 5 + g 6) +
        f 2 * (g 3 + g 4 + g 5 + g 6) +
        f 3 * (g 4 + g 5 + g 6) +
        f 4 * (g 5 + g 6) +
        f 5 * g 6 := by
  simp only [sum_Icc_zero_six]
  norm_num
  ring

private theorem isCyclicTriple_case1 {x y z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (hxy : x ≤ y) (hz_le : z ≤ 1 - x) (h2 : (1 - z) + (1 - x) * (1 - y) ≤ 1) :
    IsCyclicTriple x y z := by
  let r : ℝ := if y = 0 then 0 else (z - (1 - x) * (1 - y)) / y
  have hr0 : 0 ≤ r := by
    dsimp [r]
    split_ifs with hy0
    · exact le_rfl
    · exact div_nonneg (by linarith) hy.1
  have hr1 : 0 ≤ 1 - x - r := by
    dsimp [r]
    split_ifs with hy0
    · linarith [hx.2]
    · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      rw [sub_nonneg, div_le_iff₀ hy_pos]
      nlinarith
  let w0 : ℤ → ℝ := fun k ↦
    if k = 1 then x else if k = 4 then 1 - x - r else if k = 6 then r else 0
  let w1 : ℤ → ℝ := fun k ↦ if k = 3 then 1 else 0
  let w2 : ℤ → ℝ := fun k ↦ if k = 2 then 1 - y else if k = 5 then y else 0
  refine isCyclicTriple_of_weights hx hy hz ![w0, w1, w2] ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k
    fin_cases i
    · change 0 ≤ w0 k; dsimp only [w0]; split_ifs <;> linarith [hx.1, hr0, hr1]
    · change 0 ≤ w1 k; dsimp only [w1]; split_ifs <;> norm_num
    · change 0 ≤ w2 k; dsimp only [w2]; split_ifs <;> linarith [hy.1, hy.2]
  · intro i
    fin_cases i
    · change (Finset.Icc (0 : ℤ) 6).sum w0 = 1
      simp only [sum_Icc_zero_six]; dsimp only [w0]; norm_num; ring
    · change (Finset.Icc (0 : ℤ) 6).sum w1 = 1
      simp only [sum_Icc_zero_six]; dsimp only [w1]; norm_num
    · change (Finset.Icc (0 : ℤ) 6).sum w2 = 1
      simp only [sum_Icc_zero_six]; dsimp only [w2]; norm_num
  · intro i j k hij
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
    · change w0 k = 0 ∨ w1 k = 0; dsimp only [w0, w1]
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
    · change w0 k = 0 ∨ w2 k = 0; dsimp only [w0, w2]
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
    · change w1 k = 0 ∨ w0 k = 0; dsimp only [w1, w0]
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
    · change w1 k = 0 ∨ w2 k = 0; dsimp only [w1, w2]
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
    · change w2 k = 0 ∨ w0 k = 0; dsimp only [w2, w0]
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
    · change w2 k = 0 ∨ w1 k = 0; dsimp only [w2, w1]
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
  · simp only [sum_Icc_zero_six_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [w0, w1]; norm_num
  · simp only [sum_Icc_zero_six_mul, Matrix.cons_val_one, Matrix.cons_val_two]
    dsimp only [w1, w2]; norm_num
  · simp only [sum_Icc_zero_six_mul, Matrix.cons_val_two, Matrix.cons_val_zero]
    dsimp only [w2, w0]; norm_num
    dsimp [r]
    split_ifs with hy0
    · have hx0 : x = 0 := by linarith [hx.1]
      subst hy0 hx0
      linarith [hz.2]
    · field_simp [hy0]
      ring

private theorem isCyclicTriple_of_le_of_trybula {x y z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (hxy : x ≤ y) (hyz : y ≤ z)
    (h1 : x + y * z ≤ 1) (h2 : (1 - z) + (1 - x) * (1 - y) ≤ 1) :
    IsCyclicTriple x y z := by
  by_cases hz_le : z ≤ 1 - x
  · exact isCyclicTriple_case1 hx hy hz hxy hz_le h2
  · push Not at hz_le
    have hx' : 1 - z ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hz.2, sub_le_self 1 hz.1⟩
    have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
    have hz' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
    have hdual : IsCyclicTriple (1 - z) (1 - y) (1 - x) :=
      isCyclicTriple_case1 hx' hy' hz' (sub_le_sub_left hyz 1)
        (by simp only [sub_sub_cancel]; linarith)
        (by simp only [sub_sub_cancel]; linarith [h1, mul_comm y z])
    have hcomp := hdual.compl.reverse
    simp only [sub_sub_cancel] at hcomp
    exact hcomp

private theorem min_add_mul_eq_of_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 1) :
    min (a + b * c) (min (b + c * a) (c + a * b)) = a + b * c := by
  have hb1 : b ≤ 1 := hbc.trans hc1
  have h1 : a + b * c ≤ b + c * a := by nlinarith
  have h2 : a + b * c ≤ c + a * b := by nlinarith
  exact min_eq_left (le_min h1 h2)

private theorem min3_rotate (u v w : ℝ) : min u (min v w) = min v (min w u) := by
  rw [← min_assoc, min_comm u v, min_assoc, min_comm u w]

private theorem min3_rotate' (u v w : ℝ) : min u (min v w) = min w (min u v) := by
  rw [← min_assoc, min_comm _ w]

private theorem min3_swap23 (u v w : ℝ) : min u (min v w) = min u (min w v) := by
  rw [min_comm v w]

private theorem min3_swap12 (u v w : ℝ) : min u (min v w) = min v (min u w) := by
  rw [min_left_comm]

private theorem min3_rev (u v w : ℝ) : min u (min v w) = min w (min v u) := by
  rw [min_comm v w, ← min_assoc, min_comm u w, min_assoc, min_comm u v]

/-- Trybula's characterization of cyclic triples: $(x, y, z) \in [0, 1]^3$ is cyclic if and only
if $\min(x + yz, y + zx, z + xy) \le 1$ and
$\min(\bar{x} + \bar{y}\bar{z}, \bar{y} + \bar{z}\bar{x}, \bar{z} + \bar{x}\bar{y}) \le 1$, where
$\bar{t} = 1 - t$. -/
theorem isCyclicTriple_iff_trybula {x y z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    IsCyclicTriple x y z ↔
      min (x + y * z) (min (y + z * x) (z + x * y)) ≤ 1 ∧
        min ((1 - x) + (1 - y) * (1 - z))
          (min ((1 - y) + (1 - z) * (1 - x)) ((1 - z) + (1 - x) * (1 - y))) ≤ 1 := by
  constructor
  · intro h
    exact ⟨h.min_add_mul_le_one, h.compl.min_add_mul_le_one⟩
  · rintro ⟨h1, h2⟩
    have hc_le : ∀ {a b c : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → c ∈ Icc (0 : ℝ) 1 →
        a ≤ b → b ≤ c →
        min (a + b * c) (min (b + c * a) (c + a * b)) ≤ 1 →
        min ((1 - a) + (1 - b) * (1 - c))
          (min ((1 - b) + (1 - c) * (1 - a)) ((1 - c) + (1 - a) * (1 - b))) ≤ 1 →
        IsCyclicTriple a b c := by
      intro a b c ha hb hc hab hbc hm1 hm2
      rw [min_add_mul_eq_of_le hab hbc hc.2] at hm1
      rw [min3_rotate', min3_swap23, mul_comm (1 - a) (1 - b), mul_comm (1 - b) (1 - c),
        mul_comm (1 - c) (1 - a)] at hm2
      rw [min_add_mul_eq_of_le (sub_le_sub_left hbc 1) (sub_le_sub_left hab 1)
        (sub_le_self 1 ha.1), mul_comm (1 - b) (1 - a)] at hm2
      exact isCyclicTriple_of_le_of_trybula ha hb hc hab hbc hm1 hm2
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · exact hc_le hx hy hz hxy hyz h1 h2
      · rcases le_total x z with hxz | hzx
        · refine (hc_le hx hz hy hxz hzy ?_ ?_).swap_yz
          · rw [min3_swap23, mul_comm y z, mul_comm x y, mul_comm z x] at h1; exact h1
          · rw [min3_swap23, mul_comm (1 - y) (1 - z), mul_comm (1 - x) (1 - y),
              mul_comm (1 - z) (1 - x)] at h2; exact h2
        · refine (hc_le hz hx hy hzx hxy ?_ ?_).rotate
          · rw [min3_rotate'] at h1; exact h1
          · rw [min3_rotate'] at h2; exact h2
    · rcases le_total x z with hxz | hzx
      · refine (hc_le hy hx hz hyx hxz ?_ ?_).swap_xy
        · rw [min3_swap12, mul_comm z x, mul_comm y z, mul_comm x y] at h1; exact h1
        · rw [min3_swap12, mul_comm (1 - z) (1 - x), mul_comm (1 - y) (1 - z),
            mul_comm (1 - x) (1 - y)] at h2; exact h2
      · rcases le_total y z with hyz | hzy
        · refine (hc_le hy hz hx hyz hzx ?_ ?_).rotate'
          · rw [min3_rotate] at h1; exact h1
          · rw [min3_rotate] at h2; exact h2
        · refine (hc_le hz hy hx hzy hyx ?_ ?_).reverse
          · rw [min3_rev, mul_comm x y, mul_comm z x, mul_comm y z] at h1; exact h1
          · rw [min3_rev, mul_comm (1 - x) (1 - y), mul_comm (1 - z) (1 - x),
              mul_comm (1 - y) (1 - z)] at h2; exact h2

/-! ### Lemma 2.4: Simplified characterizations of cyclic triples -/

/-- For an ordered triple $0 \le x \le y \le z \le 1$, $(x, y, z)$ is cyclic if and only if
$x + yz \le 1$ and $(1 - z) + (1 - x)(1 - y) \le 1$. -/
theorem isCyclicTriple_iff_of_le {x y z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    IsCyclicTriple x y z ↔ x + y * z ≤ 1 ∧ (1 - z) + (1 - x) * (1 - y) ≤ 1 := by
  rw [isCyclicTriple_iff_trybula hx hy hz, min_add_mul_eq_of_le hxy hyz hz.2, min3_rotate',
    min3_swap23, mul_comm (1 - x) (1 - y), mul_comm (1 - y) (1 - z), mul_comm (1 - z) (1 - x),
    min_add_mul_eq_of_le (sub_le_sub_left hyz 1) (sub_le_sub_left hxy 1) (sub_le_self 1 hx.1),
    mul_comm (1 - y) (1 - x)]

/-- If $x = \min(x, y, z)$ and $y, z \ge 1/2$ in $[0, 1]^3$, then $(x, y, z)$ is cyclic if and
only if $x + yz \le 1$. -/
theorem isCyclicTriple_iff_of_min_ge_half {x y z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (hxy : x ≤ y) (hxz : x ≤ z) (hy2 : 1 / 2 ≤ y) (hz2 : 1 / 2 ≤ z) :
    IsCyclicTriple x y z ↔ x + y * z ≤ 1 := by
  have htriv : (1 - z) + (1 - x) * (1 - y) ≤ 1 := by
    nlinarith [hx.1, hx.2]
  rcases le_total y z with hyz | hzy
  · rw [isCyclicTriple_iff_of_le hx hy hz hxy hyz]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htriv⟩⟩
  · have hswap : IsCyclicTriple x y z ↔ IsCyclicTriple x z y :=
      ⟨IsCyclicTriple.swap_yz, IsCyclicTriple.swap_yz⟩
    have htriv' : (1 - y) + (1 - x) * (1 - z) ≤ 1 := by
      nlinarith [hx.1, hx.2]
    rw [hswap, isCyclicTriple_iff_of_le hx hz hy hxz hzy]
    exact ⟨fun h ↦ by linarith [h.1, mul_comm y z], fun h ↦ ⟨by linarith [mul_comm y z], htriv'⟩⟩

end Papers.arxiv_2012_05198
