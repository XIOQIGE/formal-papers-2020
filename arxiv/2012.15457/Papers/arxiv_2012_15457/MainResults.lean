module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Zheng, Qian Xiao, "Topological
   $R$-pressure and topological pressure of free semigroup actions", arXiv:2012.15457,
   https://arxiv.org/abs/2012.15457. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15457.RPressureSeparated
public import Papers.arxiv_2012_15457.InversePressure

/-!
# Small-$r$ Convergence of Topological $R$-Pressure and $R$-Entropy to Free Semigroup Pressure

Formalizes Section 4 and Section 1 (`arXiv:2012.15457v1`) under standard Lean axioms:

- `Papers.«arxiv-2012.15457».singleRSpanPartitionSum_skewProduct_le_of_lt`,
  `Papers.«arxiv-2012.15457».singleRPressure_skewProduct_le_of_lt` (`Lemma 4.1`,
  `\label{lem:skewright}`): skew-product $(n, \varepsilon, r', F)$-spanning upper bound for
  $0 < r < r' < 1$.
- `Papers.«arxiv-2012.15457».tendsto_semigroupRPressure_freeSemigroupPressure` (`Theorem 1.4`,
  `\label{11111,them:topology1}`): $\lim_{r \to 0^+} P_r(f, \varphi) = P(f, \varphi)$.
- `Papers.«arxiv-2012.15457».tendsto_semigroupREntropy_freeSemigroupEntropy` (`Theorem 1.2`,
  citing Zhu Theorem 1.1): $\lim_{r \to 0^+} h_r(f) = h(f)$.
- `Papers.«arxiv-2012.15457».tendsto_semigroupRSepPressure_freeSemigroupPressure` (`Corollary 4.2`,
  `\label{2}`): $\lim_{r \to 0^+} P_r^s(f, \varphi) = P(f, \varphi)$.
- `Papers.«arxiv-2012.15457».witnessGen`, `Papers.«arxiv-2012.15457».witnessPot`,
  `Papers.«arxiv-2012.15457».nondegenerate_witness_shiftSpace`: non-degenerate witness on
  `ShiftSpace 2` with non-commuting generators, non-constant potential, and finite pressures.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.15457v1`), Section 1
lines 108–115 and 145–153, and Section 4 lines 683–806.

## Formalization notes

In Section 4 (`arXiv:2012.15457v1`, lines 689–716), Lemma 4.1 writes the same $r$ on both sides,
whereas the $n$ suffixes of $w = \overline{\omega|_{[0, n-1]}}$ correspond to iterates
$t = 1, \ldots, n$ of $F$ while $B((\omega, y), n, \varepsilon, r', F)$ indexes
$t = 0, \ldots, n - 1$; shifting $r < r'$ absorbs the $1 / n$ boundary mismatch for large $n$ and
yields $P_{r'}(F, g) \le \log m + P_r(f_0, \ldots, f_{m-1}, \varphi)$
(`singleRPressure_skewProduct_le_of_lt`).
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology UniformSpace
open scoped Uniformity SetRel NNReal

namespace Papers.arxiv_2012_15457

section AuxLemmas

private lemma pow_mul_inv_pow_mul {m : ℕ} [NeZero m] (n : ℕ) (S : ℝ≥0∞) :
    (m : ℝ≥0∞) ^ n * (((m : ℝ≥0∞) ^ n)⁻¹ * S) = S := by
  rw [← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne m)))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)), one_mul]

private lemma finset_sum_image_le_ennreal {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → β) (w : β → ℝ≥0∞) : ∑ y ∈ s.image g, w y ≤ ∑ x ∈ s, w (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]; exact ih.trans (self_le_add_left _ _)
    · rw [Finset.sum_insert hmem]; exact add_le_add_right ih _

private lemma expGrowthSup_nat_pow_mul {m : ℕ} [NeZero m] (v : ℕ → ℝ≥0∞) :
    expGrowthSup (fun n ↦ (m : ℝ≥0∞) ^ n * v n) = (Real.log m : EReal) + expGrowthSup v := by
  have hlog : ENNReal.log (m : ℝ≥0∞) = (Real.log m : EReal) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr (NeZero.pos m))]
  let u : ℕ → ℝ≥0∞ := fun n ↦ (m : ℝ≥0∞) ^ n
  have hu_sup : expGrowthSup u = (Real.log m : EReal) := expGrowthSup_pow.trans hlog
  have hu_inf : expGrowthInf u = (Real.log m : EReal) := expGrowthInf_pow.trans hlog
  change expGrowthSup (u * v) = (Real.log m : EReal) + expGrowthSup v
  exact le_antisymm ((expGrowthSup_mul_le (.inl (hu_sup ▸ EReal.coe_ne_bot _))
    (.inl (hu_sup ▸ EReal.coe_ne_top _))).trans_eq (by rw [hu_sup]))
    (hu_inf ▸ le_expGrowthSup_mul')

private lemma ereal_coe_add_lt_add_left {c : ℝ} {x y : EReal} (h : x < y) :
    (c : EReal) + x < (c : EReal) + y := by
  induction x <;> induction y <;> simp_all [EReal.add_bot, EReal.bot_lt_coe, EReal.coe_lt_top,
    ← EReal.coe_add, EReal.add_top_of_ne_bot, EReal.coe_ne_bot]

private lemma ereal_coe_add_lt_cancel_left {c : ℝ} {x y : EReal}
    (h : (c : EReal) + x < (c : EReal) + y) : x < y := by
  by_contra hnot
  rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hlt
  · exact lt_irrefl _ h
  · exact (lt_asymm h (ereal_coe_add_lt_add_left hlt)).elim

private lemma wordsOfLength_zero_eq_empty (n : ℕ) : wordsOfLength 0 n = ∅ := by
  ext w; simp only [mem_wordsOfLength, Finset.notMem_empty, iff_false]
  intro _; cases h : w.toList with
  | nil => exact w.ne_nil h
  | cons a _ => exact Fin.elim0 a

private lemma semigroupRPressure_zero_eq_bot {X : Type*} [PseudoMetricSpace X]
    (f : Fin 0 → X → X) (φ : X → ℝ) (r : ℝ) : semigroupRPressure f φ r = ⊥ := by
  simp [semigroupRPressure_def, semigroupRPressureEps_def, semigroupRSpanPartitionSum_def,
    wordsOfLength_zero_eq_empty, ← Pi.zero_def, expGrowthSup_zero]

private lemma semigroupRSepPressure_zero_eq_bot {X : Type*} [PseudoMetricSpace X]
    (f : Fin 0 → X → X) (φ : X → ℝ) (r : ℝ) : semigroupRSepPressure f φ r = ⊥ := by
  simp [semigroupRSepPressure_def, semigroupRSepPressureEps_def, semigroupRSepPartitionSum_def,
    wordsOfLength_zero_eq_empty, ← Pi.zero_def, expGrowthSup_zero]

private lemma freeSemigroupPressure_zero_eq_bot {X : Type*} [PseudoMetricSpace X]
    (f : Fin 0 → X → X) (φ : X → ℝ) : freeSemigroupPressure f φ = ⊥ := by
  have heps : ∀ ε : ℝ, semigroupSpanPressureEps f φ ε = ⊥ := fun ε ↦ by
    change expGrowthSup (fun n ↦
      (((0 : ℕ) : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength 0 n, wordSpanPartitionSum f φ w ε) = ⊥
    simp [wordsOfLength_zero_eq_empty, ← Pi.zero_def, expGrowthSup_zero]
  rw [freeSemigroupPressure_def]; simp [heps]

end AuxLemmas

/-! ### Part 1: Skew-product $r$-spanning upper bound (`Lemma 4.1`) -/

section SkewRightLemma

private def liftShiftFwd {m : ℕ} [NeZero m] (C n : ℕ) (w : Word m)
    (u : Fin (2 * C + 1) → Fin m) : ShiftSpace m :=
  ⟨fun i : ℤ ↦
    if hmid : 0 ≤ i ∧ i.toNat < w.reverse.toList.length then w.reverse.toList[i.toNat]'hmid.2
    else if hL : -(C : ℤ) ≤ i ∧ i < 0 then u ⟨(i + (C : ℤ)).toNat, by omega⟩
    else if hR : (n : ℤ) ≤ i ∧ i ≤ (n : ℤ) + (C : ℤ) then u ⟨C + (i - (n : ℤ)).toNat, by omega⟩
    else 0⟩

private lemma shiftWindow_liftShiftFwd_reverse {m : ℕ} [NeZero m] (C : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {w : Word m} (hw : w.length = n) (u : Fin (2 * C + 1) → Fin m) :
    (shiftWindow (liftShiftFwd C n w u) 0 ((n : ℤ) - 1) (by omega)).reverse = w := by
  suffices shiftWindow (liftShiftFwd C n w u) 0 ((n : ℤ) - 1) (by omega) = w.reverse by
    rw [this, Word.reverse_reverse]
  apply Word.ext
  have hlen_rev : w.reverse.toList.length = n := by
    rw [Word.toList_reverse, List.length_reverse]; exact hw
  refine List.ext_getElem (by simp only [toList_shiftWindow, List.length_ofFn, hlen_rev]; omega)
    fun i _ h2 ↦ ?_
  simp only [toList_shiftWindow, List.getElem_ofFn, zero_add, liftShiftFwd]
  split_ifs with hcond
  all_goals first
    | simp only [Int.toNat_natCast]
    | exact absurd ⟨Nat.cast_nonneg i, by simpa using h2⟩ hcond

private def extractWingsFwd {m : ℕ} (C n : ℕ) (ω : ShiftSpace m) : Fin (2 * C + 1) → Fin m :=
  fun r ↦ if r.val < C then ω (-(C : ℤ) + (r.val : ℤ)) else ω ((n : ℤ) + ((r.val - C : ℕ) : ℤ))

private lemma liftShiftFwd_extractWingsFwd_eq {m : ℕ} [NeZero m] (C : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (ω : ShiftSpace m) {i : ℤ} (hlo : -(C : ℤ) ≤ i) (hhi : i ≤ (n : ℤ) + (C : ℤ)) :
    liftShiftFwd C n (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse
      (extractWingsFwd C n ω) i = ω i := by
  let w := (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse
  have hw : w.length = n := by simp [w]; omega
  have hlen_rev : w.reverse.toList.length = n := by
    rw [Word.toList_reverse, List.length_reverse]; exact hw
  simp only [liftShiftFwd, ShiftSpace.mk_apply]
  split_ifs with hmid hL hR
  · have h2 : (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).toList.length = n := by
      simp only [toList_shiftWindow, List.length_ofFn]; omega
    have hget := congrArg (fun v : Word m ↦ v.toList[i.toNat]?) (Word.reverse_reverse
      (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)))
    rw [List.getElem?_eq_getElem hmid.2,
      List.getElem?_eq_getElem (by rw [h2, ← hlen_rev]; exact hmid.2), Option.some.injEq] at hget
    simp only [toList_shiftWindow, List.getElem_ofFn, zero_add] at hget
    rwa [show ((i.toNat : ℕ) : ℤ) = i by omega] at hget
  · let r : ℕ := (i + (C : ℤ)).toNat; have hrC : r < C := by omega
    change (if r < C then ω (-(C : ℤ) + (r : ℤ)) else ω ((n : ℤ) + ((r - C : ℕ) : ℤ))) = ω i
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hrC).elim]; congr 1; omega
  · let s : ℕ := (i - (n : ℤ)).toNat; have hnotC : ¬ (C + s < C) := by omega
    change (if C + s < C then ω (-(C : ℤ) + ((C + s : ℕ) : ℤ))
      else ω ((n : ℤ) + ((C + s - C : ℕ) : ℤ))) = ω i
    rw [ite_eq_right_iff.mpr fun hlt ↦ (hnotC hlt).elim]; congr 1; omega
  · rw [hlen_rev] at hmid; omega

private lemma suffixAt_reverse_shiftWindow {m : ℕ} (ω : ShiftSpace m) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hw : (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse.length = n) :
    ((shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse).suffixAt ⟨k - 1, by omega⟩ =
      (shiftWindow ω 0 ((k : ℤ) - 1) (by omega)).reverse := by
  apply Word.ext
  rw [Word.toList_suffixAt]; simp only [hw, Word.toList_reverse, toList_shiftWindow,
    List.drop_reverse]
  congr 1
  refine List.ext_getElem ?_ fun _ _ _ ↦ by simp only [List.getElem_take, List.getElem_ofFn]
  simp only [List.length_take, List.length_ofFn]; omega

private lemma skewProduct_iterate_fst {m : ℕ} {X : Type*} (f : Fin m → X → X) (k : ℕ)
    (p : ShiftSpace m × X) : ((skewProduct f)^[k] p).1 = (bernoulliShift m)^[k] p.1 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rfl
  · exact congrArg Prod.fst (skewProduct_iterate f (Nat.one_le_iff_ne_zero.mpr hk0) p.1 p.2)

private lemma birkhoffSum_skewProduct_le_wordBirkhoffSum {m : ℕ} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (f : Fin m → X → X) (φ : C(X, ℝ)) {n : ℕ} (hn : 1 ≤ n)
    (ω : ShiftSpace m) (y : X) :
    birkhoffSum (skewProduct f) (skewPotential φ) n (ω, y) ≤
      wordBirkhoffSum f φ (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse y + 2 * ‖φ‖ := by
  let w := (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse
  have hw : w.length = n := by simp [w]; omega
  have hsucc : birkhoffSum (skewProduct f) (skewPotential φ) (n + 1) (ω, y) =
      φ y + wordBirkhoffSum f φ w y := by
    rw [birkhoffSum, Finset.sum_range_succ', skewPotential_apply, Function.iterate_zero_apply,
      add_comm]
    congr 1
    rw [wordBirkhoffSum_eq_sum_suffixAt, ← Fin.sum_univ_eq_sum_range _ n]
    refine Fintype.sum_equiv (Fin.castOrderIso hw.symm).toEquiv _ _ fun j ↦ ?_
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, skewPotential_apply]
    rw [skewProduct_iterate f (Nat.succ_le_succ (Nat.zero_le j.val)) ω y]
    exact congrArg (fun u ↦ φ (semigroupAct f u y))
      (suffixAt_reverse_shiftWindow ω (k := j.val + 1) (by omega)
        (by have := j.isLt; omega) hw).symm
  have hsplit : birkhoffSum (skewProduct f) (skewPotential φ) (n + 1) (ω, y) =
      birkhoffSum (skewProduct f) (skewPotential φ) n (ω, y) +
        φ ((skewProduct f)^[n] (ω, y)).2 := by
    rw [birkhoffSum, Finset.sum_range_succ]; rfl
  have h1 := (abs_le.mp (Real.norm_eq_abs (φ y) ▸ ContinuousMap.norm_coe_le_norm φ y)).2
  have h2 := (abs_le.mp (Real.norm_eq_abs (φ ((skewProduct f)^[n] (ω, y)).2) ▸
    ContinuousMap.norm_coe_le_norm φ _)).1
  linarith

private lemma card_suffixes_filter_eq_univ {m : ℕ} (w : Word m) (P : Word m → Prop)
    [DecidablePred P] (Q : Fin w.length → Prop) [DecidablePred Q]
    (hPQ : ∀ i : Fin w.length, P (w.suffixAt i) ↔ Q i) :
    (w.suffixes.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun w' hw' ↦ w.suffixEquiv.symm ⟨w',
      Word.mem_suffixes_iff.mp (Finset.mem_filter.mp hw').1⟩) (fun w' hw' ↦ ?_)
    (fun _ _ _ _ h ↦ by
      simpa only [Equiv.apply_symm_apply] using congrArg (fun k ↦ (w.suffixEquiv k).1) h)
    (fun i hi ↦ ⟨w.suffixAt i, Finset.mem_filter.mpr ⟨Word.mem_suffixes_iff.mpr (w.suffixAt_le i),
      (hPQ i).mpr (Finset.mem_filter.mp hi).2⟩, w.suffixEquiv.left_inv i⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ _).mp ?_⟩
  have heq : w.suffixAt (w.suffixEquiv.symm ⟨w',
      Word.mem_suffixes_iff.mp (Finset.mem_filter.mp hw').1⟩) = w' :=
    congrArg Subtype.val (w.suffixEquiv.apply_symm_apply _)
  rw [heq]; exact (Finset.mem_filter.mp hw').2

private lemma mem_singleRBall_skewProduct_of_mem_wordRBall {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    (f : Fin m → X → X) {C n : ℕ} (hn : 1 ≤ n) {ε r r' : ℝ}
    (hC : ((2 : ℝ) ^ C)⁻¹ < ε) (hgap : 1 < (n : ℝ) * (r' - r))
    {ω ω' : ShiftSpace m} (hag : ∀ i : ℤ, -(C : ℤ) ≤ i → i ≤ (n : ℤ) + (C : ℤ) → ω' i = ω i)
    {x y : X} (hx : x ∈ wordRBall f y (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse ε r) :
    (ω, x) ∈ singleRBall (skewProduct f) (ω', y) n ε r' := by
  classical
  let w := (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse
  have hw_len : w.length = n := by simp [w]; omega
  rw [mem_singleRBall_iff_mul hn]
  have hcard_w := mem_wordRBall_iff_mul.mp hx
  rw [hw_len] at hcard_w
  let S₀ : Finset (Fin w.length) := Finset.univ.filter (fun k ↦
    dist (semigroupAct f (w.suffixAt k) y) (semigroupAct f (w.suffixAt k) x) < ε)
  have hS₀_card : (S₀.card : ℝ) = ((w.suffixes.filter (fun w' ↦
      dist (semigroupAct f w' y) (semigroupAct f w' x) < ε)).card : ℝ) := by
    rw [card_suffixes_filter_eq_univ w _ (fun k ↦
      dist (semigroupAct f (w.suffixAt k) y) (semigroupAct f (w.suffixAt k) x) < ε)
      (fun _ ↦ Iff.rfl)]
  let S₁ : Finset (Fin w.length) := S₀.filter (fun k ↦ k.val + 1 < n)
  have hS₁_card : (S₀.card : ℝ) - 1 ≤ (S₁.card : ℝ) := by
    have hsplit : S₀.card = S₁.card + (S₀.filter (fun k ↦ ¬ k.val + 1 < n)).card :=
      (S₀.card_filter_add_card_filter_not (fun k : Fin w.length ↦ k.val + 1 < n)).symm
    have hle1 : (S₀.filter (fun k : Fin w.length ↦ ¬ k.val + 1 < n)).card ≤ 1 := by
      have hsub : S₀.filter (fun k : Fin w.length ↦ ¬ k.val + 1 < n) ⊆
          {⟨n - 1, by omega⟩} := fun k hk ↦ by
        have hk_lt := k.isLt; have hk_ge := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_singleton]; apply Fin.ext; change k.val = n - 1
        have : k.val < n := hw_len ▸ hk_lt; omega
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    have : (S₀.card : ℤ) - 1 ≤ (S₁.card : ℤ) := by omega
    exact_mod_cast this
  let S₂ : Finset ℕ := (Finset.range n).filter (fun t ↦
    dist ((skewProduct f)^[t] (ω', y)) ((skewProduct f)^[t] (ω, x)) < ε)
  have hS₁_le : S₁.card ≤ S₂.card := by
    refine Finset.card_le_card_of_injOn (fun k ↦ k.val + 1) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    have hk_mem := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
    have hk0 := Finset.mem_filter.mp hk_mem.1
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_mem.2, ?_⟩)
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [skewProduct_iterate_fst, skewProduct_iterate_fst, dist_shiftSpace_eq]
      refine (shiftDist_le_two_pow_inv_iff.mpr fun j hj ↦ ?_).trans_lt hC
      rw [bernoulliShift_iterate_apply, bernoulliShift_iterate_apply]
      have habs : |j| < (C : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hj
      rw [abs_lt] at habs; have hkt : k.val + 1 < n := hk_mem.2
      exact hag (j + ((k.val + 1 : ℕ) : ℤ)) (by omega) (by omega)
    · rw [skewProduct_iterate f (Nat.succ_le_succ (Nat.zero_le k.val)) ω' y,
        skewProduct_iterate f (Nat.succ_le_succ (Nat.zero_le k.val)) ω x]
      simp only
      have hwin_eq : (shiftWindow ω' 0 (((k.val + 1 : ℕ) : ℤ) - 1) (by omega)).reverse =
          (shiftWindow ω 0 (((k.val + 1 : ℕ) : ℤ) - 1) (by omega)).reverse := by
        refine congrArg Word.reverse (shiftWindow_congr (fun i hi0 hihi ↦ ?_) rfl rfl)
        have hkt : k.val + 1 < n := hk_mem.2; exact hag i (by omega) (by omega)
      have hsuf := suffixAt_reverse_shiftWindow ω (k := k.val + 1) (by omega)
        (by have := hk_mem.2; omega) hw_len
      have hcast : ∀ (v₁ v₂ : Word m) (_ : v₁ = v₂) (hv₁ : k.val + 1 - 1 < v₁.length)
          (hv₂ : k.val < v₂.length), v₁.suffixAt ⟨k.val + 1 - 1, hv₁⟩ = v₂.suffixAt ⟨k.val, hv₂⟩ :=
        by rintro v₁ _ rfl _ _; rfl
      have hw'_eq : (shiftWindow ω' 0 (((k.val + 1 : ℕ) : ℤ) - 1) (by omega)).reverse =
          w.suffixAt k := by rw [hwin_eq, ← hsuf, hcast _ _ rfl (by omega) k.isLt]
      have hw_eq : (shiftWindow ω 0 (((k.val + 1 : ℕ) : ℤ) - 1) (by omega)).reverse =
          w.suffixAt k := by rw [← hsuf, hcast _ _ rfl (by omega) k.isLt]
      rw [hw'_eq, hw_eq]; exact hk0.2
  have hS₁_cast : (S₁.card : ℝ) ≤ (S₂.card : ℝ) := by exact_mod_cast hS₁_le
  linarith

/-- **Skew-product $r$-spanning partition-sum upper bound (`Lemma 4.1`, `\label{lem:skewright}`)**:
for any compact metric space `X`, continuous generators `f : Fin m → X → X`, continuous potential
`φ : C(X, ℝ)`, `0 < ε`, and `0 < r < r' < 1`, there exists a constant `K > 0` independent of `n`
such that for all `1 ≤ n`,
`singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r' ≤`
`  ENNReal.ofReal K * m ^ n * semigroupRSpanPartitionSum f φ n ε r`. -/
theorem singleRSpanPartitionSum_skewProduct_le_of_lt {m : ℕ} [NeZero m] {X : Type*}
    [MetricSpace X] [CompactSpace X] {f : Fin m → X → X} (hf : ∀ i, Continuous (f i))
    (φ : C(X, ℝ)) {ε r r' : ℝ} (hε : 0 < ε) (hr : 0 < r) (hrr' : r < r') (_hr' : r' < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r' ≤
        ENNReal.ofReal K * (m : ℝ≥0∞) ^ n * semigroupRSpanPartitionSum f φ n ε r := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | _
  · refine ⟨1, zero_lt_one, fun n _ ↦ ?_⟩
    rw [singleRSpanPartitionSum_of_isEmpty]; exact bot_le
  obtain ⟨C, hC_lt⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hC : ((2 : ℝ) ^ C)⁻¹ < ε := by simpa [one_div, inv_pow] using hC_lt
  let K₀ : ℝ := (m : ℝ) ^ (2 * C + 1) * Real.exp (2 * ‖φ‖)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hK₀_pos : 0 < K₀ := mul_pos (pow_pos hm_pos (2 * C + 1)) (Real.exp_pos _)
  let N₀ : ℕ := Nat.floor (1 / (r' - r)) + 1
  have hlarge : ∀ n : ℕ, N₀ < n →
      singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r' ≤
        ENNReal.ofReal K₀ * (m : ℝ≥0∞) ^ n * semigroupRSpanPartitionSum f φ n ε r := by
    intro n hnN
    have hn1 : 1 ≤ n := by omega
    have hgap : 1 < (n : ℝ) * (r' - r) := by
      have hfl : 1 / (r' - r) < (N₀ : ℝ) := by
        simpa [N₀] using Nat.lt_floor_add_one (1 / (r' - r))
      exact (div_lt_iff₀ (sub_pos.mpr hrr')).mp (hfl.trans (Nat.cast_lt.mpr hnN))
    change _ ≤ ENNReal.ofReal K₀ * (m : ℝ≥0∞) ^ n *
      (((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, wordRSpanPartitionSum f φ w ε r)
    rw [mul_assoc, pow_mul_inv_pow_mul]
    let cK : ℝ≥0∞ := ENNReal.ofReal K₀; let dK : ℝ≥0∞ := ENNReal.ofReal K₀⁻¹
    have hcd : cK * dK = 1 := by
      rw [← ENNReal.ofReal_mul hK₀_pos.le, mul_inv_cancel₀ hK₀_pos.ne', ENNReal.ofReal_one]
    suffices hd : dK * singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r' ≤
        ∑ w ∈ wordsOfLength m n, wordRSpanPartitionSum f φ w ε r by
      calc singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r'
          = cK * (dK * singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r') := by
            rw [← mul_assoc, hcd, one_mul]
        _ ≤ cK * ∑ w ∈ wordsOfLength m n, wordRSpanPartitionSum f φ w ε r := by gcongr
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hcard_pos : 0 < ((wordsOfLength m n).card : ℝ≥0) := by
      rw [card_wordsOfLength m hn1]; exact_mod_cast pow_pos (NeZero.pos m) n
    let δ' : ℝ≥0 := δ / ((wordsOfLength m n).card : ℝ≥0)
    have hδ'_pos : 0 < δ' := div_pos hδ hcard_pos
    have hw_lt : ∀ w : Word m, wordRSpanPartitionSum f φ w ε r < ⊤ := fun w ↦ by
      obtain ⟨F, hF⟩ := exists_finset_isWordRSpanning hf w hε hr
      exact (wordRSpanPartitionSum_le φ hF).trans_lt
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)
    have hex_F : ∀ w : Word m, ∃ F : Finset X, IsWordRSpanning f w ε r (F : Set X) ∧
        (∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y))) ≤
          wordRSpanPartitionSum f φ w ε r + (δ' : ℝ≥0∞) := fun w ↦ by
      obtain ⟨F, hF_lt⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right (hw_lt w).ne
        (ENNReal.coe_pos.mpr hδ'_pos).ne')
      obtain ⟨hF, hF_sum⟩ := iInf_lt_iff.mp hF_lt
      exact ⟨F, hF, hF_sum.le⟩
    choose Fw hFw_span hFw_sum using hex_F
    let U_wings : Finset (Fin (2 * C + 1) → Fin m) := Finset.univ
    let idxSet : Finset (Σ _w : Word m, (Fin (2 * C + 1) → Fin m) × X) :=
      (wordsOfLength m n).sigma fun w ↦ U_wings ×ˢ Fw w
    let pt : (Σ _w : Word m, (Fin (2 * C + 1) → Fin m) × X) → ShiftSpace m × X :=
      fun q ↦ (liftShiftFwd C n q.1 q.2.1, q.2.2)
    have hF_span : IsSingleRSpanning (skewProduct f) n ε r'
        ((idxSet.image pt : Finset (ShiftSpace m × X)) : Set (ShiftSpace m × X)) := by
      rintro ⟨ω, x⟩
      let w := (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse
      have hw_mem : w ∈ wordsOfLength m n := mem_wordsOfLength.mpr (by simp [w]; omega)
      obtain ⟨y, hy_mem, hy_ball⟩ := hFw_span w x
      refine ⟨pt ⟨w, (extractWingsFwd C n ω, y)⟩,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem pt (Finset.mem_sigma.mpr
          ⟨hw_mem, Finset.mem_product.mpr ⟨Finset.mem_univ _, hy_mem⟩⟩)), ?_⟩
      exact mem_singleRBall_skewProduct_of_mem_wordRBall f hn1 hC hgap
        (fun i hlo hhi ↦ liftShiftFwd_extractWingsFwd_eq C hn1 ω hlo hhi) hy_ball
    have hK₀_eq : cK = (U_wings.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * ‖φ‖)) := by
      have hc : U_wings.card = m ^ (2 * C + 1) := by simp [U_wings]
      dsimp [cK, K₀]
      rw [ENNReal.ofReal_mul (pow_nonneg hm_pos.le _), ENNReal.ofReal_pow hm_pos.le,
        ENNReal.ofReal_natCast, hc, Nat.cast_pow]
    have hnum_le : singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r' ≤
        cK * ∑ w ∈ wordsOfLength m n, (wordRSpanPartitionSum f φ w ε r + (δ' : ℝ≥0∞)) := by
      calc singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r'
          ≤ ∑ p ∈ idxSet.image pt, ENNReal.ofReal (Real.exp
              (birkhoffSum (skewProduct f) (skewPotential φ) n p)) :=
            singleRSpanPartitionSum_le_of_isSingleRSpanning (skewPotential φ) hF_span
        _ ≤ ∑ q ∈ idxSet, ENNReal.ofReal (Real.exp
              (birkhoffSum (skewProduct f) (skewPotential φ) n (pt q))) :=
            finset_sum_image_le_ennreal idxSet pt _
        _ ≤ ∑ w ∈ wordsOfLength m n, ∑ _u ∈ U_wings,
              ∑ y ∈ Fw w, ENNReal.ofReal (Real.exp (2 * ‖φ‖)) *
                ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) := by
            rw [Finset.sum_sigma]; gcongr with w hw; rw [Finset.sum_product]; gcongr with u y
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hb := birkhoffSum_skewProduct_le_wordBirkhoffSum f φ hn1
              (liftShiftFwd C n w u) y
            rw [shiftWindow_liftShiftFwd_reverse C hn1 (mem_wordsOfLength.mp hw) u] at hb
            linarith
        _ = cK * ∑ w ∈ wordsOfLength m n,
              ∑ y ∈ Fw w, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) := by
            simp only [Finset.sum_const, _root_.nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc, hK₀_eq]
        _ ≤ cK * ∑ w ∈ wordsOfLength m n, (wordRSpanPartitionSum f φ w ε r + (δ' : ℝ≥0∞)) := by
            gcongr with w _; exact hFw_sum w
    calc dK * singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r'
        ≤ dK * (cK * ∑ w ∈ wordsOfLength m n, (wordRSpanPartitionSum f φ w ε r + (δ' : ℝ≥0∞))) :=
          by gcongr
      _ = ∑ w ∈ wordsOfLength m n, (wordRSpanPartitionSum f φ w ε r + (δ' : ℝ≥0∞)) := by
          rw [← mul_assoc, mul_comm dK cK, hcd, one_mul]
      _ = (∑ w ∈ wordsOfLength m n, wordRSpanPartitionSum f φ w ε r) +
            (((wordsOfLength m n).card : ℝ≥0) * δ' : ℝ≥0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, _root_.nsmul_eq_mul,
            ENNReal.coe_mul, ENNReal.coe_natCast]
      _ = (∑ w ∈ wordsOfLength m n, wordRSpanPartitionSum f φ w ε r) + (δ : ℝ≥0∞) := by
          rw [mul_div_cancel₀ _ hcard_pos.ne']
  let den : ℕ → ℝ≥0∞ := fun n ↦ (m : ℝ≥0∞) ^ n * semigroupRSpanPartitionSum f φ n ε r
  let ratio : ℕ → ℝ := fun n ↦
    (singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r' / den n).toReal
  let K : ℝ := K₀ + ∑ n ∈ Finset.Icc 1 N₀, ratio n
  have hK_pos : 0 < K := add_pos_of_pos_of_nonneg hK₀_pos
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  have hK₀_le : K₀ ≤ K := by
    dsimp [K]
    linarith [Finset.sum_nonneg (s := Finset.Icc 1 N₀) (f := ratio) fun _ _ ↦ ENNReal.toReal_nonneg]
  refine ⟨K, hK_pos, fun n hn ↦ ?_⟩
  rcases le_or_gt n N₀ with hn_small | hn_large
  · have hratio_le : ratio n ≤ K := by
      have := Finset.single_le_sum (f := ratio) (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_Icc.mpr ⟨hn, hn_small⟩)
      dsimp [K]; linarith
    have hden_pos : 0 < den n :=
      ENNReal.mul_pos (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne m)))
        (semigroupRSpanPartitionSum_pos f φ hn ε r).ne'
    rw [mul_assoc]
    rcases eq_top_or_lt_top (den n) with hden_top | hden_lt
    · change singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r' ≤
        ENNReal.ofReal K * den n
      rw [hden_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne']; exact le_top
    · obtain ⟨F_init, hF_init⟩ := exists_finset_isSingleRSpanning (continuous_skewProduct hf)
        hn hε (hr.trans hrr')
      have hnum_ne : singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r' ≠ ⊤ :=
        ((singleRSpanPartitionSum_le_of_isSingleRSpanning (skewPotential φ) hF_init).trans_lt
          (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)).ne
      calc singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r'
          = (singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r' / den n) *
              den n := (ENNReal.div_mul_cancel hden_pos.ne' hden_lt.ne).symm
        _ = ENNReal.ofReal (ratio n) * den n := by
            rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top hnum_ne hden_pos.ne')]
        _ ≤ ENNReal.ofReal K * den n := by gcongr
  · refine (hlarge n hn_large).trans ?_; gcongr

/-- **Skew-product $r$-pressure upper bound**: on a compact metric space `X` with `1 ≤ m`
(`NeZero m`), continuous generators `f`, continuous `φ : C(X, ℝ)`, and `0 < r < r' < 1`,
`singleRPressure (skewProduct f) (skewPotential φ) r' ≤ Real.log m + semigroupRPressure f φ r`. -/
theorem singleRPressure_skewProduct_le_of_lt {m : ℕ} [NeZero m] {X : Type*}
    [MetricSpace X] [CompactSpace X] {f : Fin m → X → X} (hf : ∀ i, Continuous (f i))
    (φ : C(X, ℝ)) {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') (hr' : r' < 1) :
    singleRPressure (skewProduct f) (skewPotential φ) r' ≤
      (Real.log m : EReal) + semigroupRPressure f φ r := by
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨K, _, hbound⟩ := singleRSpanPartitionSum_skewProduct_le_of_lt hf φ hε hr hrr' hr'
  have hev : (fun n ↦ singleRSpanPartitionSum (skewProduct f) (skewPotential φ) n ε r') ≤ᶠ[atTop]
      fun n ↦ ENNReal.ofReal K * ((m : ℝ≥0∞) ^ n * semigroupRSpanPartitionSum f φ n ε r) :=
    eventually_ge_atTop 1 |>.mono fun n hn ↦ by simpa [mul_assoc] using hbound n hn
  calc singleRPressureEps (skewProduct f) (skewPotential φ) ε r'
      ≤ ExpGrowth.expGrowthSup
          (fun n ↦ (m : ℝ≥0∞) ^ n * semigroupRSpanPartitionSum f φ n ε r) :=
        expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top hev
    _ = (Real.log m : EReal) + semigroupRPressureEps f φ ε r :=
        expGrowthSup_nat_pow_mul (fun n ↦ semigroupRSpanPartitionSum f φ n ε r)
    _ ≤ (Real.log m : EReal) + semigroupRPressure f φ r :=
        add_le_add_right
          (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRPressureEps f φ ε' r) ε hε) _

end SkewRightLemma

/-! ### Part 2: Main Theorem 1.4, Theorem 1.2, and Corollary 4.2 -/

section ConvergenceTheorems

/-- **Main Theorem 1.4 (`\label{11111,them:topology1}`)**: on a compact metric space `X` with
continuous generators `f : Fin m → X → X` and continuous potential `φ : C(X, ℝ)`, the free
semigroup topological $r$-pressure converges to the free semigroup topological pressure as
$r \to 0^+$:
$\lim_{r \to 0^+} P_r(f_0, \ldots, f_{m-1}, \varphi) = P(f_0, \ldots, f_{m-1}, \varphi)$. -/
theorem tendsto_semigroupRPressure_freeSemigroupPressure {m : ℕ} {X : Type*}
    [MetricSpace X] [CompactSpace X] {f : Fin m → X → X} (hf : ∀ i, Continuous (f i))
    (φ : C(X, ℝ)) :
    Filter.Tendsto (fun r ↦ semigroupRPressure f φ r) (𝓝[>] 0)
      (𝓝 (freeSemigroupPressure f φ)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp_rw [semigroupRPressure_zero_eq_bot, freeSemigroupPressure_zero_eq_bot]
    exact tendsto_const_nhds
  have : NeZero m := ⟨hm⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlt_skew : (Real.log m : EReal) + a <
        Dynamics.topologicalPressure (skewProduct f) (skewPotential φ) Set.univ := by
      rw [topologicalPressure_skewProduct f φ]; exact ereal_coe_add_lt_add_left ha
    have h_single := (tendsto_order.mp
      (tendsto_singleRPressure_topologicalPressure (continuous_skewProduct hf)
        (skewPotential φ))).1 _ hlt_skew
    have hmul2 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
        (((continuous_id (X := ℝ)).const_mul (2 : ℝ)).continuousAt (x := (0 : ℝ))).tendsto),
        eventually_mem_nhdsWithin.mono fun _ hr ↦ mul_pos two_pos hr⟩
    filter_upwards [hmul2.eventually h_single, Ioo_mem_nhdsGT (half_pos one_pos)] with r hr_s hr
    obtain ⟨hr_pos, hr_lt⟩ := Set.mem_Ioo.mp hr
    exact ereal_coe_add_lt_cancel_left (hr_s.trans_le
      (singleRPressure_skewProduct_le_of_lt hf φ (r' := 2 * r) hr_pos (by linarith) (by linarith)))
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    exact (semigroupRPressure_le_freeSemigroupPressure f φ (Set.mem_Ioo.mp hr).1).trans_lt hb

/-- **Theorem 1.2 (`\cite{Zhu}`, Theorem 1.1)**: on a compact metric space `X` with continuous
generators `f : Fin m → X → X`, the free semigroup topological $r$-entropy converges to the free
semigroup topological entropy as $r \to 0^+$:
$\lim_{r \to 0^+} h_r(f_0, \ldots, f_{m-1}) = h(f_0, \ldots, f_{m-1})$. -/
theorem tendsto_semigroupREntropy_freeSemigroupEntropy {m : ℕ} {X : Type*}
    [MetricSpace X] [CompactSpace X] {f : Fin m → X → X} (hf : ∀ i, Continuous (f i)) :
    Filter.Tendsto (fun r ↦ semigroupREntropy f r) (𝓝[>] 0)
      (𝓝 (freeSemigroupEntropy f)) := by
  rw [freeSemigroupEntropy_def]; simp_rw [← semigroupRPressure_zero hf]
  exact tendsto_semigroupRPressure_freeSemigroupPressure hf (0 : C(X, ℝ))

/-- **Corollary 4.2 (`\label{2}`)**: on a compact metric space `X` with continuous generators
`f : Fin m → X → X` and continuous potential `φ : C(X, ℝ)`, the free semigroup $r$-separated
topological pressure converges to the free semigroup topological pressure as $r \to 0^+$:
$\lim_{r \to 0^+} P_r^s(f_0, \ldots, f_{m-1}, \varphi) = P(f_0, \ldots, f_{m-1}, \varphi)$. -/
theorem tendsto_semigroupRSepPressure_freeSemigroupPressure {m : ℕ} {X : Type*}
    [MetricSpace X] [CompactSpace X] {f : Fin m → X → X} (hf : ∀ i, Continuous (f i))
    (φ : C(X, ℝ)) :
    Filter.Tendsto (fun r ↦ semigroupRSepPressure f φ r) (𝓝[>] 0)
      (𝓝 (freeSemigroupPressure f φ)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp_rw [semigroupRSepPressure_zero_eq_bot, freeSemigroupPressure_zero_eq_bot]
    exact tendsto_const_nhds
  have : NeZero m := ⟨hm⟩
  have h_tend := tendsto_semigroupRPressure_freeSemigroupPressure hf φ
  rw [tendsto_order] at h_tend ⊢
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [h_tend.1 a ha, Ioo_mem_nhdsGT one_pos] with r hlt hr
    exact hlt.trans_le (semigroupRPressure_le_semigroupRSepPressure f φ hr.1 hr.2)
  · have hdiv : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa [_root_.zero_div] using
          (((continuous_id (X := ℝ)).div_const (2 : ℝ)).continuousAt (x := (0 : ℝ))).tendsto),
        eventually_mem_nhdsWithin.mono fun _ hr ↦ half_pos hr⟩
    have h_tend_half := (tendsto_semigroupRPressure_freeSemigroupPressure hf φ).comp hdiv
    obtain ⟨y, hy_gt, hy_lt⟩ : ∃ y : ℝ,
        freeSemigroupPressure f φ < (y : EReal) ∧ (y : EReal) < b := by
      cases hp : freeSemigroupPressure f φ <;> cases b <;>
        simp_all only [EReal.bot_lt_coe, EReal.coe_lt_top, EReal.coe_lt_coe_iff, not_lt_bot,
          not_top_lt, true_and, and_true]
      · exact ⟨_, sub_one_lt _⟩
      · exact ⟨0, trivial⟩
      · exact ⟨_, left_lt_add_div_two.mpr hb, add_div_two_lt_right.mpr hb⟩
      · exact ⟨_, lt_add_one _⟩
    have hev_p := (tendsto_order.mp h_tend_half).2 (y : EReal) hy_gt
    have hev_n : ∀ᶠ r in 𝓝[>] (0 : ℝ), (y : EReal) + ((‖φ‖ * r : ℝ) : EReal) < b := by
      cases b with
      | bot => exact absurd hy_lt not_lt_bot
      | top =>
        exact Filter.Eventually.of_forall fun _ ↦ by rw [← EReal.coe_add]; exact EReal.coe_lt_top _
      | coe x =>
        have ht : Tendsto (fun r : ℝ ↦ ‖φ‖ * r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
            (((continuous_id (X := ℝ)).const_mul ‖φ‖).continuousAt (x := (0 : ℝ))).tendsto)
        filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hy_lt)))]
          with r hr
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    filter_upwards [hev_p, hev_n, Ioo_mem_nhdsGT one_pos] with r hr_p hr_n hr
    have hle := semigroupRSepPressure_two_mul_le_add f φ (r := r / 2) (half_pos hr.1)
      (by linarith [hr.2])
    rw [show 2 * (r / 2) = r by ring, show 2 * ‖φ‖ * (r / 2) = ‖φ‖ * r by ring] at hle
    exact hle.trans_lt ((EReal.add_lt_add_of_lt_of_le hr_p le_rfl (EReal.coe_ne_bot _)
      (EReal.coe_ne_top _)).trans hr_n)

end ConvergenceTheorems

/-! ### Part 3: Non-degenerate intended-domain verification on `ShiftSpace 2` -/

section NonDegenerateWitness

/-- Two non-commuting continuous maps on `ShiftSpace 2`: swapping coordinates `0` and `1`, and
flipping coordinate `0`. -/
def witnessGen : Fin 2 → ShiftSpace 2 → ShiftSpace 2
  | 0 => fun ω ↦ ⟨fun i ↦ if i = 0 then ω 1 else if i = 1 then ω 0 else ω i⟩
  | 1 => fun ω ↦ ⟨fun i ↦ if i = 0 then ω 0 + 1 else ω i⟩

private lemma witnessGen_continuous (i : Fin 2) : Continuous (witnessGen i) := by
  have hmk : ∀ {g : ShiftSpace 2 → ℤ → Fin 2}, (∀ j, Continuous (fun ω ↦ g ω j)) →
      Continuous fun ω ↦ (⟨g ω⟩ : ShiftSpace 2) := fun hg ↦
    (shiftSpaceHomeomorphPi 2).symm.continuous.comp (continuous_pi hg)
  have hcoord : ∀ k : ℤ, Continuous (fun ω : ShiftSpace 2 ↦ ω k) := fun k ↦
    (continuous_apply k).comp (shiftSpaceHomeomorphPi 2).continuous
  fin_cases i
  · refine hmk fun j ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0; exact hcoord 1
    · by_cases hj1 : j = 1
      · subst hj1; exact hcoord 0
      · convert hcoord j using 1 with ω; simp [hj0, hj1]
  · refine hmk fun j ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0; exact (continuous_of_discreteTopology (f := (· + (1 : Fin 2)))).comp (hcoord 0)
    · convert hcoord j using 1 with ω; simp [hj0]

/-- Non-constant continuous potential `φ(ω) = (ω 0 : ℝ)` on `ShiftSpace 2`. -/
def witnessPot : C(ShiftSpace 2, ℝ) where
  toFun ω := ((ω 0).val : ℝ)
  continuous_toFun :=
    (continuous_of_discreteTopology (f := fun a : Fin 2 ↦ (a.val : ℝ))).comp
      ((continuous_apply 0).comp (shiftSpaceHomeomorphPi 2).continuous)

private lemma witnessGen_foldr_coord_eq (l : List (Fin 2)) {M : ℕ} (hM : 2 ≤ M)
    {ω₁ ω₂ : ShiftSpace 2} (hag : ∀ i : ℤ, i.natAbs < M → ω₁ i = ω₂ i) :
    ∀ i : ℤ, i.natAbs < M → l.foldr witnessGen ω₁ i = l.foldr witnessGen ω₂ i := by
  induction l with
  | nil => exact hag
  | cons c t ih =>
    intro i hi; fin_cases c <;> simp only [List.foldr_cons, witnessGen, ShiftSpace.mk_apply]
    · split_ifs <;> exact ih _ (by omega)
    · split_ifs <;> [exact congrArg (· + 1) (ih 0 (by omega)); exact ih i hi]

private def witnessLift (M : ℕ) (u : Fin (2 * M + 1) → Fin 2) : ShiftSpace 2 :=
  ⟨fun i : ℤ ↦ if h : i.natAbs < M then u ⟨(i + (M : ℤ)).toNat, by omega⟩ else 0⟩

/-- **Non-degenerate intended-domain witness**: on the compact metric shift space `ShiftSpace 2`
with two non-commuting continuous maps and the non-constant continuous potential
`φ(ω) = (ω 0 : ℝ)`, both `freeSemigroupPressure` and `semigroupRPressure` (for all `0 < r < 1`)
are finite (`≠ ⊥ ∧ ≠ ⊤`). -/
theorem nondegenerate_witness_shiftSpace :
    (∀ i : Fin 2, Continuous (witnessGen i)) ∧
    witnessGen 0 ∘ witnessGen 1 ≠ witnessGen 1 ∘ witnessGen 0 ∧
    (∃ ω₀ ω₁ : ShiftSpace 2, witnessPot ω₀ ≠ witnessPot ω₁) ∧
    freeSemigroupPressure witnessGen witnessPot ≠ ⊥ ∧
    freeSemigroupPressure witnessGen witnessPot ≠ ⊤ ∧
    ∀ r : ℝ, 0 < r → r < 1 →
      semigroupRPressure witnessGen witnessPot r ≠ ⊥ ∧
      semigroupRPressure witnessGen witnessPot r ≠ ⊤ := by
  classical
  have hnoncomm : witnessGen 0 ∘ witnessGen 1 ≠ witnessGen 1 ∘ witnessGen 0 := fun hcomm ↦ by
    have h0 := congrArg (fun g : ShiftSpace 2 → ShiftSpace 2 ↦ g ⟨fun _ ↦ 0⟩ 0) hcomm
    simp [witnessGen] at h0
  have hpot_le_one : ∀ ω : ShiftSpace 2, witnessPot ω ≤ 1 := fun ω ↦ by
    change ((ω 0).val : ℝ) ≤ 1; exact_mod_cast Nat.le_of_lt_succ (ω 0).isLt
  have hlb_r : ∀ r : ℝ, 0 < r → (0 : EReal) ≤ semigroupRPressure witnessGen witnessPot r := by
    intro r _
    have hle1 : ∀ n : ℕ, 1 ≤ n →
        (1 : ℝ≥0∞) ≤ semigroupRSpanPartitionSum witnessGen witnessPot n 1 r := fun n hn ↦ by
      rw [semigroupRSpanPartitionSum_def]
      have hwn : ∀ w ∈ wordsOfLength 2 n,
          (1 : ℝ≥0∞) ≤ wordRSpanPartitionSum witnessGen witnessPot w 1 r := fun w _ ↦
        le_iInf₂ fun F hF ↦ by
          obtain ⟨y, hyF, _⟩ := hF ⟨fun _ ↦ 0⟩
          have h1 : (1 : ℝ≥0∞) ≤
              ENNReal.ofReal (Real.exp (wordBirkhoffSum witnessGen witnessPot w y)) :=
            ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
              (Real.one_le_exp (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
          exact h1.trans (Finset.single_le_sum
            (f := fun x ↦ ENNReal.ofReal (Real.exp (wordBirkhoffSum witnessGen witnessPot w x)))
            (fun _ _ ↦ bot_le) hyF)
      have hsum : (2 : ℝ≥0∞) ^ n ≤ ∑ w ∈ wordsOfLength 2 n,
          wordRSpanPartitionSum witnessGen witnessPot w 1 r :=
        (by simp [card_wordsOfLength 2 hn] :
          (2 : ℝ≥0∞) ^ n = ∑ _w ∈ wordsOfLength 2 n, (1 : ℝ≥0∞)).trans_le (Finset.sum_le_sum hwn)
      exact (mul_le_mul_right hsum (((2 : ℝ≥0∞) ^ n)⁻¹)).trans_eq' (by
        rw [ENNReal.inv_mul_cancel (pow_ne_zero n (by norm_num))
          (ENNReal.pow_ne_top (by norm_num))])
    have h0_le : (0 : EReal) ≤ semigroupRPressureEps witnessGen witnessPot 1 r := by
      rw [semigroupRPressureEps_def, ← expGrowthSup_const one_ne_zero ENNReal.one_ne_top]
      exact expGrowthSup_eventually_monotone (eventually_ge_atTop 1 |>.mono hle1)
    exact h0_le.trans
      (le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦ semigroupRPressureEps witnessGen witnessPot ε r)
        1 zero_lt_one)
  have hub_free : freeSemigroupPressure witnessGen witnessPot ≤ (1 : EReal) := by
    refine iSup₂_le fun ε hε ↦ ?_
    obtain ⟨K, hK_lt⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hK : ((2 : ℝ) ^ K)⁻¹ ≤ ε := le_of_lt (by simpa [one_div, inv_pow] using hK_lt)
    let M : ℕ := max K 2
    let F : Finset (ShiftSpace 2) := Finset.univ.image (witnessLift M)
    have hseq : ∀ n : ℕ, 1 ≤ n →
        semigroupSpanPartitionSum witnessGen witnessPot n ε ≤
          (F.card : ℝ≥0∞) * (ENNReal.ofReal (Real.exp 1)) ^ n := fun n hn ↦ by
      change ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength 2 n,
          wordSpanPartitionSum witnessGen witnessPot w ε ≤ _
      have hw_le : ∀ w ∈ wordsOfLength 2 n,
          wordSpanPartitionSum witnessGen witnessPot w ε ≤
            (F.card : ℝ≥0∞) * (ENNReal.ofReal (Real.exp 1)) ^ n := fun w hw ↦ by
        have hw_len : w.length = n := mem_wordsOfLength.mp hw
        have hF_span : IsWordSpanning witnessGen w ε (F : Set (ShiftSpace 2)) := fun ω ↦ by
          refine ⟨witnessLift M (fun r ↦ ω (-(M : ℤ) + (r.val : ℤ))),
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
          rw [wordDist_le_iff]; intro w' _; rw [dist_shiftSpace_eq]
          refine (shiftDist_le_two_pow_inv_iff.mpr fun j hj ↦ ?_).trans hK
          exact witnessGen_foldr_coord_eq w'.toList (le_max_right K 2)
            (fun i hi ↦ by
              simp only [witnessLift, ShiftSpace.mk_apply]
              rw [dite_eq_left_iff.mpr fun hnot ↦ (hnot hi).elim]; congr 1; omega)
            j (hj.trans_le (le_max_left K 2))
        calc wordSpanPartitionSum witnessGen witnessPot w ε
            ≤ ∑ x ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum witnessGen witnessPot w x)) :=
              wordSpanPartitionSum_le hF_span
          _ ≤ ∑ _x ∈ F, ENNReal.ofReal (Real.exp n) := Finset.sum_le_sum fun x _ ↦
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
                rw [wordBirkhoffSum_eq_sum_suffixAt]
                exact (Finset.sum_le_sum fun i _ ↦ hpot_le_one _).trans_eq (by
                  simp [_root_.nsmul_eq_mul, hw_len])))
          _ = (F.card : ℝ≥0∞) * (ENNReal.ofReal (Real.exp 1)) ^ n := by
              rw [Finset.sum_const, _root_.nsmul_eq_mul,
                ← ENNReal.ofReal_pow (Real.exp_nonneg 1), ← Real.exp_nat_mul, mul_one]
      have hsum_le : ∑ w ∈ wordsOfLength 2 n, wordSpanPartitionSum witnessGen witnessPot w ε ≤
          (2 : ℝ≥0∞) ^ n * ((F.card : ℝ≥0∞) * (ENNReal.ofReal (Real.exp 1)) ^ n) :=
        (Finset.sum_le_sum hw_le).trans_eq (by simp [card_wordsOfLength 2 hn])
      exact (mul_le_mul_right hsum_le (((2 : ℝ≥0∞) ^ n)⁻¹)).trans_eq (by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero n (by norm_num))
          (ENNReal.pow_ne_top (by norm_num)), one_mul])
    calc semigroupSpanPressureEps witnessGen witnessPot ε
        ≤ ExpGrowth.expGrowthSup (fun n ↦ (ENNReal.ofReal (Real.exp 1)) ^ n) := by
          change expGrowthSup (fun n ↦ semigroupSpanPartitionSum witnessGen witnessPot n ε) ≤ _
          exact expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top _)
            (eventually_ge_atTop 1 |>.mono hseq)
      _ = (1 : EReal) := by
          rw [expGrowthSup_pow, ENNReal.log_ofReal_of_pos (Real.exp_pos 1), Real.log_exp]; rfl
  have hfree_ge0 : (0 : EReal) ≤ freeSemigroupPressure witnessGen witnessPot :=
    (hlb_r (1 / 2) (by norm_num)).trans
      (semigroupRPressure_le_freeSemigroupPressure witnessGen witnessPot (by norm_num))
  refine ⟨witnessGen_continuous, hnoncomm,
    ⟨⟨fun _ ↦ 0⟩, ⟨fun _ ↦ 1⟩, by simp [witnessPot]⟩, ?_, ?_, fun r hr0 _ ↦ ⟨?_, ?_⟩⟩
  · intro h; exact not_le_of_gt (EReal.bot_lt_coe 0) (h ▸ hfree_ge0)
  · intro h; exact not_le_of_gt (EReal.coe_lt_top 1) (h ▸ hub_free)
  · intro h; exact not_le_of_gt (EReal.bot_lt_coe 0) (h ▸ hlb_r r hr0)
  · intro h; exact not_le_of_gt (EReal.coe_lt_top 1)
      ((h ▸ semigroupRPressure_le_freeSemigroupPressure witnessGen witnessPot hr0).trans hub_free)

end NonDegenerateWitness

end Papers.arxiv_2012_15457
