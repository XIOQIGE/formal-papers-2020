module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliaksei Semchankau, Dmitry Shabanov, Ilya
   Shkredov, "Number of $A+B\ne C$ solutions in abelian groups and application to counting
   independent sets in hypergraphs", arXiv:2012.13433, https://arxiv.org/abs/2012.13433.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2012_13433.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Chernoff Concentration Inequality and Shifted-Union Exponential Bound

Formalization of two key ingredients used in the small-set regime of Section 5 of
`arXiv:2012.13433`:

1. **Chernoff's inequality** (`chernoff_abs_sum_sub_mean_ge_le`, Theorem 10 / `\label{t:chernoff}`):
   for jointly independent real random variables $X_1, \ldots, X_n$ on a probability space
   satisfying $|X_i - \mathbb{E} X_i| \le 1$ almost surely, setting $S = \sum_{i=1}^n X_i$ and
   $\sigma = \sqrt{\mathrm{Var}(S)}$, every $\lambda > 0$ obeys
   $$\mathbb{P}(|S - \mathbb{E} S| \ge \lambda \sigma) \le
     2 \max\bigl(e^{-\lambda^2 / 4},\, e^{-\lambda \sigma / 2}\bigr).$$
   Derived from Bennett's two-sided concentration inequality
   (`ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate`) together with
   the Bernstein comparison (`ProbabilityTheory.bernstein_rate_le_bennettRate`).

2. **Pair-translation counting identity and cycle-matching exponential bound**
   (`isSumAvoidingTriple_pair_iff_disjoint`, `card_filter_isSumAvoidingTriple_pair`,
   `sum_zmod_two_pow_sub_card_union_vadd_le`, `sum_two_pow_sub_card_union_vadd_le`, eq.
   `\eqref{eq:ac}`): for any finite additive abelian group $G$ and nonzero $b \in G$, the number
   of subsets $A \subseteq G$ with $(A, \{0, -b\}, C)$ sum-avoiding is $2^{|G| - |C \cup (b + C)|}$,
   and decomposing $G$ along the cyclic subgroup $\langle b \rangle \cong \mathbb{Z}/m\mathbb{Z}$
   ($m = \mathrm{ord}(b) \ge 2$) into adjacent pairs yields
   $$\sum_{C \subseteq G} 2^{|G| - |C \cup (b + C)|} \le
     \bigl(8^{\lfloor m/2 \rfloor} 3^{m \bmod 2}\bigr)^{|G|/m} \le (29/10)^{|G|}.$$

## Main declarations

- `Papers.arxiv_2012_13433.chernoff_abs_sum_sub_mean_ge_le`
- `Papers.arxiv_2012_13433.isSumAvoidingTriple_pair_iff_disjoint`
- `Papers.arxiv_2012_13433.card_filter_isSumAvoidingTriple_pair`
- `Papers.arxiv_2012_13433.sum_zmod_two_pow_sub_card_union_vadd_le`
- `Papers.arxiv_2012_13433.sum_two_pow_sub_card_union_vadd_le`
- `Papers.arxiv_2012_13433.sum_nonempty_two_pow_sub_card_union_vadd_le`
- `Papers.arxiv_2012_13433.exists_const_sum_two_pow_sub_card_union_vadd_le`

## Source correspondence

- `main.tex` (`arXiv:2012.13433`):
  - Theorem 10 (`\label{t:chernoff}`, lines 780–797): `chernoff_abs_sum_sub_mean_ge_le`.
  - Section 5, eq. (`\eqref{eq:ac}`, lines 820–841): `isSumAvoidingTriple_pair_iff_disjoint`,
    `card_filter_isSumAvoidingTriple_pair`, `sum_zmod_two_pow_sub_card_union_vadd_le`,
    `sum_two_pow_sub_card_union_vadd_le`, `sum_nonempty_two_pow_sub_card_union_vadd_le`,
    `exists_const_sum_two_pow_sub_card_union_vadd_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Pointwise

namespace Papers.arxiv_2012_13433

/-! ### Theorem 10: Chernoff's Inequality -/

section Chernoff

private lemma chernoff_rate_bound {v lam σ : ℝ} (hv : 0 < v) (hlam : 0 < lam) (hσ : 0 < σ)
    (hσ_sq : σ ^ 2 = v) :
    min (lam ^ 2 / 4) (lam * σ / 2) ≤ v * bennettRate (lam * σ / v) := by
  set u : ℝ := lam * σ / v
  have hu : 0 < u := by positivity
  have hbern := mul_le_mul_of_nonneg_left (bernstein_rate_le_bennettRate hu.le) hv.le
  by_cases hu3 : u ≤ 3
  · have hden : 0 < 2 * (1 + u / 3) := by positivity
    have hquad : u ^ 2 / 4 ≤ u ^ 2 / (2 * (1 + u / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg u) hden (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hquad hv.le
    have hid : v * (u ^ 2 / 4) = lam ^ 2 / 4 := by
      have hu_eq : u = lam * σ / v := rfl
      rw [hu_eq, div_pow, ← hσ_sq]
      field_simp [hv.ne']
    exact (min_le_left _ _).trans (hid ▸ hmul.trans hbern)
  · have hden : 0 < 2 * (1 + u / 3) := by positivity
    have hlin : u / 2 ≤ u ^ 2 / (2 * (1 + u / 3)) := by
      rw [div_le_div_iff₀ (by norm_num) hden]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hlin hv.le
    have hid : v * (u / 2) = lam * σ / 2 := by
      have hu_eq : u = lam * σ / v := rfl
      rw [hu_eq]
      field_simp [hv.ne']
    exact (min_le_right _ _).trans (hid ▸ hmul.trans hbern)

/-- **Theorem 10 (`\label{t:chernoff}`, Chernoff's inequality)**: for jointly independent real
random variables `X 0, ..., X (n - 1)` on a probability space `(Ω, P)` satisfying
`|X i ω - ∫ ω', X i ω' ∂P| ≤ 1` almost everywhere for every `i`, setting
`S ω = ∑ i, X i ω` and `σ = Real.sqrt (variance S P)`, every `lam > 0` satisfies
`P.real {ω | lam * σ ≤ |S ω - ∫ ω', S ω' ∂P|} ≤ 2 * max (exp (-lam^2 / 4)) (exp (-lam * σ / 2))`. -/
theorem chernoff_abs_sum_sub_mean_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P)
    (h_indep : iIndepFun X P)
    (hb : ∀ i, ∀ᵐ ω ∂P, |X i ω - ∫ ω', X i ω' ∂P| ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) :
    P.real {ω | lam * Real.sqrt (variance (fun ω ↦ ∑ i, X i ω) P) ≤
      |(∑ i, X i ω) - ∫ ω', ∑ i, X i ω' ∂P|} ≤
        2 * max (Real.exp (-lam ^ 2 / 4))
          (Real.exp (-lam * Real.sqrt (variance (fun ω ↦ ∑ i, X i ω) P) / 2)) := by
  set S : Ω → ℝ := fun ω ↦ ∑ i, X i ω
  set v : ℝ := variance S P
  set σ : ℝ := Real.sqrt v
  have hv_nonneg : 0 ≤ v := variance_nonneg S P
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have hσ0 : σ = 0 := by simp [σ, ← hv0]
    have hmax : (1 : ℝ) ≤ max (Real.exp (-lam ^ 2 / 4)) (Real.exp (-lam * σ / 2)) := by
      refine le_max_of_le_right ?_
      simp [hσ0]
    have hprob : P.real {ω | lam * σ ≤ |S ω - ∫ ω', S ω' ∂P|} ≤ 1 := by
      rw [MeasureTheory.measureReal_def]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    linarith
  · set Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂P
    have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hX i).sub_const _
    have hY_L2 : ∀ i, MemLp (Y i) 2 P := fun i ↦
      MemLp.of_bound (hY_meas i).aestronglyMeasurable 1 (by simpa [Y] using hb i)
    have hX_eq_Y : ∀ i, X i = fun ω ↦ Y i ω + ∫ ω', X i ω' ∂P := fun i ↦ by
      ext ω; simp [Y]
    have hX_int : ∀ i, Integrable (X i) P := fun i ↦ by
      rw [hX_eq_Y i]
      exact ((hY_L2 i).integrable one_le_two).add (integrable_const _)
    have hY_mean : ∀ i, P[Y i] = 0 := fun i ↦ by
      simp [Y, integral_sub (hX_int i) (integrable_const _)]
    have hY_indep : iIndepFun Y P :=
      h_indep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂P) (fun _ ↦ measurable_id.sub_const _)
    have hint_sum : ∫ ω', ∑ i : Fin n, X i ω' ∂P = ∑ i : Fin n, ∫ ω', X i ω' ∂P := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hs_int : Integrable (fun ω' ↦ ∑ i ∈ s, X i ω') P := by
          clear ha ih
          induction s using Finset.induction_on with
          | empty => simp
          | @insert b t hb iht =>
            simp_rw [Finset.sum_insert hb]
            exact (hX_int b).add iht
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (hX_int a) hs_int, ih]
    have hsum_eq : ∀ ω, S ω - ∫ ω', S ω' ∂P = ∑ i, Y i ω := fun ω ↦ by
      simp only [S, Y, hint_sum, Finset.sum_sub_distrib]
    have hv_eq : ∑ i : Fin n, ∫ ω, Y i ω ^ 2 ∂P = v := by
      have hS_fun : S = ∑ i : Fin n, X i := by
        ext ω
        simp [S]
      have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin n))) fun i j ↦ X i ⟂ᵢ[P] X j :=
        fun i _ j _ hij ↦ h_indep.indepFun hij
      have hX_L2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (X i) 2 P := fun i _ ↦ by
        rw [hX_eq_Y i]
        exact (hY_L2 i).add (memLp_const _)
      rw [show v = variance (∑ i : Fin n, X i) P by simp [v, hS_fun],
        IndepFun.variance_sum hX_L2 hpair]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [variance_eq_integral (hX i)]
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
    have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv_pos.le
    have hben := hY_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate (s := Finset.univ)
      (b := 1) (ε := lam * σ) (fun i _ ↦ hY_meas i) (fun i _ ↦ hY_mean i)
      (fun i _ ↦ by simpa [Y] using hb i) zero_lt_one (by simpa [hv_eq] using hv_pos)
      (mul_nonneg hlam.le hσ_pos.le)
    simp only [one_pow, div_one, one_mul, hv_eq] at hben
    have hset : {ω | lam * σ ≤ |S ω - ∫ ω', S ω' ∂P|} = {ω | lam * σ ≤ |∑ i, Y i ω|} := by
      ext ω
      simp [hsum_eq ω]
    have hrate := chernoff_rate_bound hv_pos hlam hσ_pos hσ_sq
    have hexp_le : Real.exp (-v * bennettRate (lam * σ / v)) ≤
        max (Real.exp (-lam ^ 2 / 4)) (Real.exp (-lam * σ / 2)) := by
      rcases min_le_iff.mp hrate with h1 | h2
      · refine le_max_of_le_left (Real.exp_le_exp.mpr ?_)
        linarith
      · refine le_max_of_le_right (Real.exp_le_exp.mpr ?_)
        have hneg : -lam * σ / 2 = -(lam * σ / 2) := by ring
        linarith
    rw [hset]
    exact hben.trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two)

end Chernoff

/-! ### Pair-Translation Counting Identity and Cycle-Matching Exponential Bound -/

section ShiftBound

/-- For any subsets `A, C` of an additive abelian group `G` and element `b : G`, the triple
`(A, {0, -b}, C)` is sum-avoiding if and only if `A` is disjoint from `C ∪ (b +ᵥ C)`. -/
theorem isSumAvoidingTriple_pair_iff_disjoint {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A C : Finset G) (b : G) :
    IsSumAvoidingTriple A ({0, -b} : Finset G) C ↔ Disjoint A (C ∪ (b +ᵥ C)) := by
  rw [isSumAvoidingTriple_def, Finset.disjoint_left]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_vadd_finset]
  constructor
  · intro h a ha hx
    rcases hx with hc | ⟨c, hc, hcb⟩
    · exact h a ha 0 (Or.inl rfl) a hc (add_zero a)
    · have habc : a + -b = c := by
        rw [← hcb, vadd_eq_add]
        abel
      exact h a ha (-b) (Or.inr rfl) c hc habc
  · intro h a ha y hy c hc habc
    rcases hy with rfl | rfl
    · have hac : a = c := by simpa using habc
      exact h ha (Or.inl (hac ▸ hc))
    · refine h ha (Or.inr ⟨c, hc, ?_⟩)
      rw [vadd_eq_add]
      calc
        b + c = b + (a + -b) := by rw [habc]
        _ = a := by abel

/-- In a finite additive abelian group `G`, for fixed `b : G` and `C : Finset G`, the number of
subsets `A : Finset G` such that `(A, {0, -b}, C)` is sum-avoiding equals
`2 ^ (Fintype.card G - #(C ∪ (b +ᵥ C)))` (cf. `\eqref{eq:ac}`). -/
theorem card_filter_isSumAvoidingTriple_pair {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (b : G) (C : Finset G) :
    #{A : Finset G | IsSumAvoidingTriple A ({0, -b} : Finset G) C} =
      2 ^ (Fintype.card G - #(C ∪ (b +ᵥ C))) := by
  set U : Finset G := C ∪ (b +ᵥ C)
  have hfilt : (Finset.univ.filter fun A : Finset G ↦
      IsSumAvoidingTriple A ({0, -b} : Finset G) C) = (Finset.univ \ U).powerset := by
    ext A
    rw [Finset.mem_filter, Finset.mem_powerset, isSumAvoidingTriple_pair_iff_disjoint]
    simp [U, Finset.subset_sdiff]
  rw [hfilt, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ U),
    Finset.card_univ]

private def cyclePairA (m j : ℕ) : ZMod m := ((2 * j : ℕ) : ZMod m)

private def cyclePairB (m j : ℕ) : ZMod m := ((2 * j + 1 : ℕ) : ZMod m)

private def cycleSingC (m k i : ℕ) : ZMod m := ((2 * k + i : ℕ) : ZMod m)

private lemma cyclePairB_eq_one_vadd (m j : ℕ) :
    cyclePairB m j = (1 : ZMod m) +ᵥ cyclePairA m j := by
  simp only [cyclePairA, cyclePairB, vadd_eq_add]
  push_cast
  ring

private lemma cyclePairA_ne_cyclePairB {m j : ℕ} (hj : 2 * j + 1 < m) :
    cyclePairA m j ≠ cyclePairB m j := by
  intro h
  have hval := congrArg ZMod.val h
  rw [cyclePairA, cyclePairB, ZMod.val_natCast_of_lt (by omega),
    ZMod.val_natCast_of_lt hj] at hval
  omega

private def zmodCycleEquiv {m : ℕ} [NeZero m] (_hm : 2 ≤ m) :
    (Fin (m / 2) × Bool) ⊕ Fin (m % 2) ≃ ZMod m where
  toFun
    | Sum.inl (j, false) => cyclePairA m j.1
    | Sum.inl (j, true) => cyclePairB m j.1
    | Sum.inr i => cycleSingC m (m / 2) i.1
  invFun x :=
    have hx : x.val < m := ZMod.val_lt x
    if h : x.val < 2 * (m / 2) then
      Sum.inl (⟨x.val / 2, by omega⟩, decide (x.val % 2 = 1))
    else
      Sum.inr ⟨x.val - 2 * (m / 2), by omega⟩
  left_inv z := by
    rcases z with ⟨j, b⟩ | i
    · cases b
      · have hval : (cyclePairA m j.1).val = 2 * j.1 :=
          ZMod.val_natCast_of_lt (by omega)
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true (by omega : (cyclePairA m j.1).val < 2 * (m / 2)))]
        refine congrArg Sum.inl (Prod.ext (Fin.ext ?_) ?_)
        · simp [hval, Nat.mul_div_right _ (by omega : 0 < 2)]
        · simp [hval]
      · have hval : (cyclePairB m j.1).val = 2 * j.1 + 1 :=
          ZMod.val_natCast_of_lt (by omega)
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true (by omega : (cyclePairB m j.1).val < 2 * (m / 2)))]
        refine congrArg Sum.inl (Prod.ext (Fin.ext ?_) ?_)
        · simp [hval]; omega
        · simp [hval]
    · have hval : (cycleSingC m (m / 2) i.1).val = 2 * (m / 2) + i.1 :=
        ZMod.val_natCast_of_lt (by omega)
      dsimp only
      rw [dite_eq_right_of_eq_false
        (eq_false (by omega : ¬ (cycleSingC m (m / 2) i.1).val < 2 * (m / 2)))]
      exact congrArg Sum.inr (Fin.ext (by simp [hval]))
  right_inv x := by
    dsimp only
    have hx : x.val < m := ZMod.val_lt x
    split_ifs with h
    · by_cases hmod : x.val % 2 = 1
      · simp only [hmod, decide_true, cyclePairB]
        have heq : 2 * (x.val / 2) + 1 = x.val := by omega
        rw [heq, ZMod.natCast_zmod_val]
      · simp only [hmod, decide_false, cyclePairA]
        have heq : 2 * (x.val / 2) = x.val := by omega
        rw [heq, ZMod.natCast_zmod_val]
    · simp only [cycleSingC]
      have heq : 2 * (m / 2) + (x.val - 2 * (m / 2)) = x.val := by omega
      rw [heq, ZMod.natCast_zmod_val]

private noncomputable def zmodSubsetCycleEquiv {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    Finset (ZMod m) ≃ (Fin (m / 2) → Bool × Bool) × (Fin (m % 2) → Bool) where
  toFun S :=
    (fun j ↦ (decide (cyclePairA m j.1 ∈ S), decide (cyclePairB m j.1 ∈ S)),
     fun i ↦ decide (cycleSingC m (m / 2) i.1 ∈ S))
  invFun pq :=
    Finset.univ.filter fun x ↦
      (match (zmodCycleEquiv hm).symm x with
      | Sum.inl (j, false) => (pq.1 j).1
      | Sum.inl (j, true) => (pq.1 j).2
      | Sum.inr i => pq.2 i) = true
  left_inv S := by
    ext x
    dsimp only
    rw [Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨Finset.mem_univ x, ?_⟩⟩
    · have hx' := hx.2
      generalize hz : (zmodCycleEquiv hm).symm x = z at hx'
      have hxz : zmodCycleEquiv hm z = x := by
        rw [← hz]; exact (zmodCycleEquiv hm).apply_symm_apply x
      rw [← hxz]
      rcases z with ⟨j, b⟩ | i
      · cases b <;> dsimp [zmodCycleEquiv] at hx' ⊢ <;> exact of_decide_eq_true hx'
      · dsimp [zmodCycleEquiv] at hx' ⊢
        exact of_decide_eq_true hx'
    · generalize hz : (zmodCycleEquiv hm).symm x = z
      have hxz : zmodCycleEquiv hm z = x := by
        rw [← hz]; exact (zmodCycleEquiv hm).apply_symm_apply x
      rw [← hxz] at hx
      rcases z with ⟨j, b⟩ | i
      · cases b <;> dsimp [zmodCycleEquiv] at hx ⊢ <;> exact decide_eq_true hx
      · dsimp [zmodCycleEquiv] at hx ⊢
        exact decide_eq_true hx
  right_inv pq := by
    ext j
    · dsimp only
      have h1 : (zmodCycleEquiv hm).symm (cyclePairA m j.1) = Sum.inl (j, false) :=
        (zmodCycleEquiv hm).symm_apply_apply (Sum.inl (j, false))
      simp [Finset.mem_filter, h1]
    · dsimp only
      have h2 : (zmodCycleEquiv hm).symm (cyclePairB m j.1) = Sum.inl (j, true) :=
        (zmodCycleEquiv hm).symm_apply_apply (Sum.inl (j, true))
      simp [Finset.mem_filter, h2]
    · dsimp only
      have h3 : (zmodCycleEquiv hm).symm (cycleSingC m (m / 2) j.1) = Sum.inr j :=
        (zmodCycleEquiv hm).symm_apply_apply (Sum.inr j)
      simp [Finset.mem_filter, h3]

private def pairNatWeight : Bool × Bool → ℕ
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 2

private def singNatWeight : Bool → ℕ
  | false => 0
  | true => 1

private def pairRealWeight (b : Bool × Bool) : ℝ :=
  (2 : ℝ) ^ (2 - pairNatWeight b)

private def singRealWeight (b : Bool) : ℝ :=
  (2 : ℝ) ^ (1 - singNatWeight b)

private lemma sum_pairRealWeight : ∑ b : Bool × Bool, pairRealWeight b = 8 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pairRealWeight, pairNatWeight]
  norm_num

private lemma sum_singRealWeight : ∑ b : Bool, singRealWeight b = 3 := by
  simp only [Fintype.sum_bool, singRealWeight, singNatWeight]
  norm_num

private lemma card_zmod_union_vadd_ge {m : ℕ} [NeZero m] (hm : 2 ≤ m) (S : Finset (ZMod m)) :
    let pq := zmodSubsetCycleEquiv hm S
    (∑ j : Fin (m / 2), pairNatWeight (pq.1 j)) +
      (∑ i : Fin (m % 2), singNatWeight (pq.2 i)) ≤
        #(S ∪ ((1 : ZMod m) +ᵥ S)) := by
  set U : Finset (ZMod m) := S ∪ ((1 : ZMod m) +ᵥ S)
  set pq := zmodSubsetCycleEquiv hm S
  have hcardU : #U =
      (∑ j : Fin (m / 2), (#{b : Bool |
        zmodCycleEquiv hm (Sum.inl (j, b)) ∈ U})) +
      (∑ i : Fin (m % 2), if zmodCycleEquiv hm (Sum.inr i) ∈ U then 1 else 0) := by
    have hbij : #U = #{z : (Fin (m / 2) × Bool) ⊕ Fin (m % 2) | zmodCycleEquiv hm z ∈ U} := by
      refine Finset.card_bij (fun x _ ↦ (zmodCycleEquiv hm).symm x) ?_ ?_ ?_
      · intro x hx
        simp [hx]
      · intro x₁ _ x₂ _ h
        exact (zmodCycleEquiv hm).symm.injective h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact ⟨zmodCycleEquiv hm z, hz, (zmodCycleEquiv hm).symm_apply_apply z⟩
    rw [hbij, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_filter]
  rw [hcardU]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
  · have ha_iff : (pq.1 j).1 = true ↔ cyclePairA m j.1 ∈ S := by
      simp [pq, zmodSubsetCycleEquiv]
    have hb_iff : (pq.1 j).2 = true ↔ cyclePairB m j.1 ∈ S := by
      simp [pq, zmodSubsetCycleEquiv]
    rw [Finset.card_filter, Fintype.sum_bool]
    dsimp only [zmodCycleEquiv]
    rcases hpair : pq.1 j with ⟨b1, b2⟩
    rw [hpair] at ha_iff hb_iff
    cases b1 <;> cases b2
    · simp [pairNatWeight]
    · have hbS : cyclePairB m j.1 ∈ S := hb_iff.mp rfl
      have hbU : cyclePairB m j.1 ∈ U := Finset.mem_union_left _ hbS
      simp [pairNatWeight, hbU]
    · have haS : cyclePairA m j.1 ∈ S := ha_iff.mp rfl
      have haU : cyclePairA m j.1 ∈ U := Finset.mem_union_left _ haS
      have hbU : cyclePairB m j.1 ∈ U := by
        rw [cyclePairB_eq_one_vadd]
        exact Finset.mem_union_right _ (Finset.vadd_mem_vadd_finset haS)
      simp [pairNatWeight, haU, hbU]
    · have haS : cyclePairA m j.1 ∈ S := ha_iff.mp rfl
      have hbS : cyclePairB m j.1 ∈ S := hb_iff.mp rfl
      have haU : cyclePairA m j.1 ∈ U := Finset.mem_union_left _ haS
      have hbU : cyclePairB m j.1 ∈ U := Finset.mem_union_left _ hbS
      simp [pairNatWeight, haU, hbU]
  · dsimp only [zmodCycleEquiv]
    have hc_iff : pq.2 i = true ↔ cycleSingC m (m / 2) i.1 ∈ S := by
      simp [pq, zmodSubsetCycleEquiv]
    cases h1 : pq.2 i
    · simp [singNatWeight]
    · have hcS : cycleSingC m (m / 2) i.1 ∈ S := hc_iff.mp h1
      have hcU : cycleSingC m (m / 2) i.1 ∈ U := Finset.mem_union_left _ hcS
      simp [singNatWeight, hcU]

private lemma eight_pow_mul_three_pow_le {m : ℕ} (hm : 2 ≤ m) :
    (8 : ℝ) ^ (m / 2) * (3 : ℝ) ^ (m % 2) ≤ (29 / 10 : ℝ) ^ m := by
  have h8 : (8 : ℝ) ≤ (29 / 10 : ℝ) ^ 2 := by norm_num
  have h24 : (24 : ℝ) ≤ (29 / 10 : ℝ) ^ 3 := by norm_num
  have hdiv : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  rcases hmod with hr0 | hr1
  · have hm_eq : m = 2 * (m / 2) := by omega
    rw [hr0, pow_zero, mul_one]
    calc
      (8 : ℝ) ^ (m / 2) ≤ ((29 / 10 : ℝ) ^ 2) ^ (m / 2) :=
        pow_le_pow_left₀ (by norm_num) h8 _
      _ = (29 / 10 : ℝ) ^ (2 * (m / 2)) := by rw [← pow_mul]
      _ = (29 / 10 : ℝ) ^ m := by rw [← hm_eq]
  · have hk1 : 1 ≤ m / 2 := by omega
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m / 2 ≠ 0)
    have hm_eq : m = 2 * k' + 3 := by omega
    rw [hr1, pow_one, hk', pow_succ]
    calc
      (8 : ℝ) ^ k' * 8 * 3 = (8 : ℝ) ^ k' * 24 := by ring
      _ ≤ ((29 / 10 : ℝ) ^ 2) ^ k' * (29 / 10 : ℝ) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) h8 _) h24 (by norm_num) (by positivity)
      _ = (29 / 10 : ℝ) ^ (2 * k' + 3) := by rw [← pow_mul, ← pow_add]
      _ = (29 / 10 : ℝ) ^ m := by rw [← hm_eq]

/-- **Cyclic cycle-matching exponential bound**: for every integer `m ≥ 2`,
`∑ S : Finset (ZMod m), (2 : ℝ) ^ (m - #(S ∪ ((1 : ZMod m) +ᵥ S))) ≤ (29 / 10 : ℝ) ^ m`. -/
theorem sum_zmod_two_pow_sub_card_union_vadd_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ∑ S : Finset (ZMod m), (2 : ℝ) ^ (m - #(S ∪ ((1 : ZMod m) +ᵥ S))) ≤ (29 / 10 : ℝ) ^ m := by
  have hpt : ∀ S : Finset (ZMod m),
      (2 : ℝ) ^ (m - #(S ∪ ((1 : ZMod m) +ᵥ S))) ≤
        (∏ j : Fin (m / 2), pairRealWeight ((zmodSubsetCycleEquiv hm S).1 j)) *
          (∏ i : Fin (m % 2), singRealWeight ((zmodSubsetCycleEquiv hm S).2 i)) := by
    intro S
    set pq := zmodSubsetCycleEquiv hm S
    have hlow := card_zmod_union_vadd_ge hm S
    dsimp only at hlow
    have hsub : m - #(S ∪ ((1 : ZMod m) +ᵥ S)) ≤
        (∑ j : Fin (m / 2), (2 - pairNatWeight (pq.1 j))) +
          (∑ i : Fin (m % 2), (1 - singNatWeight (pq.2 i))) := by
      have hp_le : ∀ j : Fin (m / 2), pairNatWeight (pq.1 j) ≤ 2 := by
        intro j
        rcases pq.1 j with ⟨_ | _, _ | _⟩ <;> simp [pairNatWeight]
      have hq_le : ∀ i : Fin (m % 2), singNatWeight (pq.2 i) ≤ 1 := by
        intro i
        cases pq.2 i <;> simp [singNatWeight]
      have hsum1 : ∑ j : Fin (m / 2), (2 - pairNatWeight (pq.1 j)) =
          2 * (m / 2) - ∑ j : Fin (m / 2), pairNatWeight (pq.1 j) := by
        rw [Finset.sum_tsub_distrib _ (fun j _ ↦ hp_le j)]
        simp [mul_comm]
      have hsum2 : ∑ i : Fin (m % 2), (1 - singNatWeight (pq.2 i)) =
          m % 2 - ∑ i : Fin (m % 2), singNatWeight (pq.2 i) := by
        rw [Finset.sum_tsub_distrib _ (fun i _ ↦ hq_le i)]
        simp
      have hsum_le1 : ∑ j : Fin (m / 2), pairNatWeight (pq.1 j) ≤ 2 * (m / 2) := by
        calc
          ∑ j : Fin (m / 2), pairNatWeight (pq.1 j) ≤ ∑ _j : Fin (m / 2), 2 :=
            Finset.sum_le_sum fun j _ ↦ hp_le j
          _ = 2 * (m / 2) := by simp [mul_comm]
      have hsum_le2 : ∑ i : Fin (m % 2), singNatWeight (pq.2 i) ≤ m % 2 := by
        calc
          ∑ i : Fin (m % 2), singNatWeight (pq.2 i) ≤ ∑ _i : Fin (m % 2), 1 :=
            Finset.sum_le_sum fun i _ ↦ hq_le i
          _ = m % 2 := by simp
      have hdiv : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
      set a := ∑ j : Fin (m / 2), pairNatWeight (pq.1 j)
      set b := ∑ i : Fin (m % 2), singNatWeight (pq.2 i)
      set c := #(S ∪ ((1 : ZMod m) +ᵥ S))
      set q2 := m / 2
      set r2 := m % 2
      omega
    calc
      (2 : ℝ) ^ (m - #(S ∪ ((1 : ZMod m) +ᵥ S)))
        ≤ (2 : ℝ) ^ ((∑ j : Fin (m / 2), (2 - pairNatWeight (pq.1 j))) +
            (∑ i : Fin (m % 2), (1 - singNatWeight (pq.2 i)))) :=
          pow_le_pow_right₀ one_le_two hsub
      _ = (∏ j : Fin (m / 2), pairRealWeight (pq.1 j)) *
            (∏ i : Fin (m % 2), singRealWeight (pq.2 i)) := by
          rw [pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
          rfl
  calc
    ∑ S : Finset (ZMod m), (2 : ℝ) ^ (m - #(S ∪ ((1 : ZMod m) +ᵥ S)))
      ≤ ∑ S : Finset (ZMod m),
          (∏ j : Fin (m / 2), pairRealWeight ((zmodSubsetCycleEquiv hm S).1 j)) *
            (∏ i : Fin (m % 2), singRealWeight ((zmodSubsetCycleEquiv hm S).2 i)) :=
        Finset.sum_le_sum fun S _ ↦ hpt S
    _ = ∑ pq : (Fin (m / 2) → Bool × Bool) × (Fin (m % 2) → Bool),
          (∏ j : Fin (m / 2), pairRealWeight (pq.1 j)) *
            (∏ i : Fin (m % 2), singRealWeight (pq.2 i)) :=
        Equiv.sum_comp (zmodSubsetCycleEquiv hm)
          (fun pq ↦ (∏ j : Fin (m / 2), pairRealWeight (pq.1 j)) *
            (∏ i : Fin (m % 2), singRealWeight (pq.2 i)))
    _ = (∑ p : Fin (m / 2) → Bool × Bool, ∏ j : Fin (m / 2), pairRealWeight (p j)) *
          (∑ q : Fin (m % 2) → Bool, ∏ i : Fin (m % 2), singRealWeight (q i)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
    _ = (∏ _j : Fin (m / 2), ∑ b : Bool × Bool, pairRealWeight b) *
          (∏ _i : Fin (m % 2), ∑ b : Bool, singRealWeight b) := by
        rw [← Fintype.prod_sum, ← Fintype.prod_sum]
    _ = (8 : ℝ) ^ (m / 2) * (3 : ℝ) ^ (m % 2) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          sum_pairRealWeight, sum_singRealWeight]
    _ ≤ (29 / 10 : ℝ) ^ m := eight_pow_mul_three_pow_le hm

private def zmodToG {G : Type*} [AddCommGroup G] (b : G) {m : ℕ} (x : ZMod m) : G :=
  x.val • b

private lemma zmodToG_mem {G : Type*} [AddCommGroup G] (b : G) {m : ℕ} (x : ZMod m) :
    zmodToG b x ∈ AddSubgroup.zmultiples b :=
  AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples b) _

private lemma zmodToG_injective {G : Type*} [AddCommGroup G] (b : G)
    [NeZero (addOrderOf b)] :
    Function.Injective (zmodToG b (m := addOrderOf b)) := by
  set m : ℕ := addOrderOf b
  intro x y hxy
  have hx : x.val < m := ZMod.val_lt x
  have hy : y.val < m := ZMod.val_lt y
  have hval : x.val = y.val := by
    rcases le_total x.val y.val with hle | hle
    · have hadd : (y.val - x.val) • b + x.val • b = y.val • b := by
        rw [← add_nsmul, Nat.sub_add_cancel hle]
      have hsub : (y.val - x.val) • b = 0 := by
        have hxy' : x.val • b = y.val • b := hxy
        rw [hxy'] at hadd
        simpa using hadd
      have hdvd : m ∣ y.val - x.val := addOrderOf_dvd_of_nsmul_eq_zero hsub
      have hzero : y.val - x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hadd : (x.val - y.val) • b + y.val • b = x.val • b := by
        rw [← add_nsmul, Nat.sub_add_cancel hle]
      have hsub : (x.val - y.val) • b = 0 := by
        have hxy' : x.val • b = y.val • b := hxy
        rw [← hxy'] at hadd
        simpa using hadd
      have hdvd : m ∣ x.val - y.val := addOrderOf_dvd_of_nsmul_eq_zero hsub
      have hzero : x.val - y.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  exact ZMod.val_injective m hval

private lemma zmodToG_surjective {G : Type*} [AddCommGroup G] (b : G)
    [NeZero (addOrderOf b)] :
    ∀ h ∈ AddSubgroup.zmultiples b, ∃ x : ZMod (addOrderOf b), zmodToG b x = h := by
  set m : ℕ := addOrderOf b
  intro h hh
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
  refine ⟨(k : ZMod m), ?_⟩
  have hmod : (((k : ZMod m).val : ℕ) : ℤ) ≡ k [ZMOD (m : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  obtain ⟨q, hq⟩ := hmod.symm.dvd
  have hmb : (m : ℤ) • b = 0 := by
    rw [natCast_zsmul]
    exact addOrderOf_nsmul_eq_zero b
  rw [zmodToG, ← natCast_zsmul]
  have hdiff : ((k : ZMod m).val : ℤ) • b - k • b = 0 := by
    rw [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← sub_eq_add_neg, hq, mul_comm (m : ℤ) q,
      mul_smul, hmb, smul_zero]
  exact sub_eq_zero.mp hdiff

private lemma nsmul_mod_addOrderOf {G : Type*} [AddCommGroup G] (b : G) (n : ℕ) :
    (n % addOrderOf b) • b = n • b := by
  set m : ℕ := addOrderOf b
  have hdiv : m * (n / m) + n % m = n := Nat.div_add_mod n m
  calc
    (n % m) • b = 0 + (n % m) • b := by rw [zero_add]
    _ = (n / m) • (m • b) + (n % m) • b := by rw [addOrderOf_nsmul_eq_zero b, smul_zero]
    _ = (m * (n / m) + n % m) • b := by rw [add_nsmul, Nat.mul_comm m (n / m), mul_smul]
    _ = n • b := by rw [hdiv]

private lemma zmodToG_one_vadd {G : Type*} [AddCommGroup G] (b : G)
    [NeZero (addOrderOf b)] (x : ZMod (addOrderOf b)) :
    zmodToG b ((1 : ZMod (addOrderOf b)) +ᵥ x) = b + zmodToG b x := by
  simp only [zmodToG, vadd_eq_add, ZMod.val_add]
  rw [nsmul_mod_addOrderOf, add_nsmul, ← Nat.cast_one, ZMod.val_natCast,
    nsmul_mod_addOrderOf, one_nsmul]

private noncomputable def cosetCycleEquiv {G : Type*} [AddCommGroup G] (b : G)
    [NeZero (addOrderOf b)] :
    (G ⧸ AddSubgroup.zmultiples b) × ZMod (addOrderOf b) ≃ G where
  toFun qx := Quotient.out qx.1 + zmodToG b qx.2
  invFun g :=
    let H := AddSubgroup.zmultiples b
    let q : G ⧸ H := (g : G ⧸ H)
    have hmem : g - Quotient.out q ∈ H := by
      rw [← QuotientAddGroup.eq_zero_iff]
      simp [q]
    (q, Classical.choose (zmodToG_surjective b (g - Quotient.out q) hmem))
  left_inv qx := by
    rcases qx with ⟨q, x⟩
    have hq : ((Quotient.out q + zmodToG b x : G) : G ⧸ AddSubgroup.zmultiples b) = q := by
      rw [QuotientAddGroup.mk_add]
      have h0 : ((zmodToG b x : G) : G ⧸ AddSubgroup.zmultiples b) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr (zmodToG_mem b x)
      rw [h0, add_zero]
      exact Quotient.out_eq' q
    ext
    · exact hq
    · apply zmodToG_injective b
      have hspec := Classical.choose_spec
        (zmodToG_surjective b ((Quotient.out q + zmodToG b x) -
          Quotient.out ((Quotient.out q + zmodToG b x : G) : G ⧸ AddSubgroup.zmultiples b))
          (by rw [← QuotientAddGroup.eq_zero_iff]; simp))
      rw [hspec, hq, add_sub_cancel_left]
  right_inv g := by
    dsimp only
    have hspec := Classical.choose_spec
      (zmodToG_surjective b (g - Quotient.out (g : G ⧸ AddSubgroup.zmultiples b))
        (by rw [← QuotientAddGroup.eq_zero_iff]; simp))
    rw [hspec, add_sub_cancel]

private lemma cosetCycleEquiv_vadd {G : Type*} [AddCommGroup G] (b : G)
    [NeZero (addOrderOf b)] (q : G ⧸ AddSubgroup.zmultiples b) (x : ZMod (addOrderOf b)) :
    b +ᵥ cosetCycleEquiv b (q, x) = cosetCycleEquiv b (q, (1 : ZMod (addOrderOf b)) +ᵥ x) := by
  change b +ᵥ (Quotient.out q + zmodToG b x) =
    Quotient.out q + zmodToG b ((1 : ZMod (addOrderOf b)) +ᵥ x)
  rw [zmodToG_one_vadd]
  simp only [vadd_eq_add]
  abel

private noncomputable def finsetCosetSliceEquiv {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (b : G) [NeZero (addOrderOf b)] :
    Finset G ≃ ((G ⧸ AddSubgroup.zmultiples b) → Finset (ZMod (addOrderOf b))) where
  toFun C q := Finset.univ.filter fun x ↦ cosetCycleEquiv b (q, x) ∈ C
  invFun f := Finset.univ.filter fun g ↦
    (cosetCycleEquiv b |>.symm g).2 ∈ f (cosetCycleEquiv b |>.symm g).1
  left_inv C := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Prod.mk.eta, (cosetCycleEquiv b).apply_symm_apply]
  right_inv f := by
    ext q x
    simp

private lemma card_union_vadd_eq_sum_slices {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (b : G) [NeZero (addOrderOf b)] (C : Finset G) :
    #(C ∪ (b +ᵥ C)) =
      ∑ q : G ⧸ AddSubgroup.zmultiples b,
        #(finsetCosetSliceEquiv b C q ∪
          ((1 : ZMod (addOrderOf b)) +ᵥ finsetCosetSliceEquiv b C q)) := by
  set H := AddSubgroup.zmultiples b
  set m := addOrderOf b
  set f := finsetCosetSliceEquiv b C
  have hmem : ∀ (q : G ⧸ H) (x : ZMod m),
      cosetCycleEquiv b (q, x) ∈ C ∪ (b +ᵥ C) ↔
        x ∈ f q ∪ ((1 : ZMod m) +ᵥ f q) := by
    intro q x
    simp only [Finset.mem_union, Finset.mem_vadd_finset, f, finsetCosetSliceEquiv,
      Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hC | ⟨c, hc, hcb⟩)
      · exact Or.inl hC
      · refine Or.inr ⟨x - 1, ?_, by simp⟩
        have heq : cosetCycleEquiv b (q, x - 1) = c := by
          apply add_left_cancel (a := b)
          calc
            b + cosetCycleEquiv b (q, x - 1) = b +ᵥ cosetCycleEquiv b (q, x - 1) := rfl
            _ = cosetCycleEquiv b (q, (1 : ZMod m) +ᵥ (x - 1)) := cosetCycleEquiv_vadd b q (x - 1)
            _ = cosetCycleEquiv b (q, x) := by simp [vadd_eq_add]
            _ = b +ᵥ c := hcb.symm
            _ = b + c := rfl
        rwa [heq]
    · rintro (hC | ⟨y, hy, rfl⟩)
      · exact Or.inl hC
      · refine Or.inr ⟨cosetCycleEquiv b (q, y), hy, ?_⟩
        exact cosetCycleEquiv_vadd b q y
  have hbij : #(C ∪ (b +ᵥ C)) =
      #{qx : (G ⧸ H) × ZMod m | qx.2 ∈ f qx.1 ∪ ((1 : ZMod m) +ᵥ f qx.1)} := by
    refine Finset.card_bij (fun g _ ↦ (cosetCycleEquiv b).symm g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hmem, Prod.mk.eta, (cosetCycleEquiv b).apply_symm_apply]
      exact hg
    · intro g₁ _ g₂ _ h
      exact (cosetCycleEquiv b).symm.injective h
    · intro qx hqx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqx
      refine ⟨cosetCycleEquiv b qx, ?_, (cosetCycleEquiv b).symm_apply_apply qx⟩
      rw [hmem]
      exact hqx
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only
  rw [← Finset.card_filter]
  exact congrArg Finset.card (Finset.ext fun x ↦ by simp)

private lemma card_union_vadd_zmod_le_order {G : Type*} [AddCommGroup G]
    (b : G) [NeZero (addOrderOf b)] (S : Finset (ZMod (addOrderOf b))) :
    #(S ∪ ((1 : ZMod (addOrderOf b)) +ᵥ S)) ≤ addOrderOf b := by
  classical
  calc
    #(S ∪ ((1 : ZMod (addOrderOf b)) +ᵥ S)) ≤ Fintype.card (ZMod (addOrderOf b)) :=
      Finset.card_le_univ _
    _ = addOrderOf b := ZMod.card (addOrderOf b)

private lemma two_pow_card_sub_union_vadd_eq_prod {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (b : G) [NeZero (addOrderOf b)] (C : Finset G) :
    (2 : ℝ) ^ (Fintype.card G - #(C ∪ (b +ᵥ C))) =
      ∏ q : G ⧸ AddSubgroup.zmultiples b,
        (2 : ℝ) ^ (addOrderOf b -
          #(finsetCosetSliceEquiv b C q ∪
            ((1 : ZMod (addOrderOf b)) +ᵥ finsetCosetSliceEquiv b C q))) := by
  have hcardG : Fintype.card G =
      Fintype.card (G ⧸ AddSubgroup.zmultiples b) * addOrderOf b := by
    have hc := Fintype.card_congr (cosetCycleEquiv b)
    simpa [Fintype.card_prod, ZMod.card] using hc.symm
  have hsub : Fintype.card G - #(C ∪ (b +ᵥ C)) =
      ∑ q : G ⧸ AddSubgroup.zmultiples b,
        (addOrderOf b -
          #(finsetCosetSliceEquiv b C q ∪
            ((1 : ZMod (addOrderOf b)) +ᵥ finsetCosetSliceEquiv b C q))) := by
    rw [card_union_vadd_eq_sum_slices b C,
      Finset.sum_tsub_distrib _ (fun q _ ↦ card_union_vadd_zmod_le_order b _)]
    simp [hcardG, mul_comm]
  rw [hsub, ← Finset.prod_pow_eq_pow_sum]

private lemma sum_fun_prod_eq_prod_sum_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) [NeZero m] (g : Finset (ZMod m) → ℝ) :
    ∑ f : ι → Finset (ZMod m), ∏ q : ι, g (f q) =
      ∏ _q : ι, ∑ S : Finset (ZMod m), g S := by
  classical
  exact (Fintype.prod_sum fun (_ : ι) (S : Finset (ZMod m)) ↦ g S).symm

/-- **Shifted-union exponential bound (eq. `\eqref{eq:ac}`)**: for every finite additive abelian
group `G` and every nonzero element `b : G`,
`∑ C : Finset G, (2 : ℝ) ^ (Fintype.card G - #(C ∪ (b +ᵥ C))) ≤ (29 / 10 : ℝ) ^ Fintype.card G`. -/
theorem sum_two_pow_sub_card_union_vadd_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {b : G} (hb : b ≠ 0) :
    ∑ C : Finset G, (2 : ℝ) ^ (Fintype.card G - #(C ∪ (b +ᵥ C))) ≤
      (29 / 10 : ℝ) ^ Fintype.card G := by
  classical
  have hm_pos : 0 < addOrderOf b := addOrderOf_pos b
  have hm2 : 2 ≤ addOrderOf b := by
    have hm1 : addOrderOf b ≠ 1 := by
      intro h1
      apply hb
      calc
        b = 1 • b := (one_nsmul b).symm
        _ = (addOrderOf b) • b := by rw [h1]
        _ = 0 := addOrderOf_nsmul_eq_zero b
    omega
  have : NeZero (addOrderOf b) := ⟨hm_pos.ne'⟩
  have hcardG : Fintype.card G =
      Fintype.card (G ⧸ AddSubgroup.zmultiples b) * addOrderOf b := by
    have hc := Fintype.card_congr (cosetCycleEquiv b)
    simpa [Fintype.card_prod, ZMod.card] using hc.symm
  calc
    ∑ C : Finset G, (2 : ℝ) ^ (Fintype.card G - #(C ∪ (b +ᵥ C)))
      = ∑ C : Finset G, ∏ q : G ⧸ AddSubgroup.zmultiples b,
          (2 : ℝ) ^ (addOrderOf b -
            #(finsetCosetSliceEquiv b C q ∪
              ((1 : ZMod (addOrderOf b)) +ᵥ finsetCosetSliceEquiv b C q))) :=
        Finset.sum_congr rfl fun C _ ↦ two_pow_card_sub_union_vadd_eq_prod b C
    _ = ∑ f : (G ⧸ AddSubgroup.zmultiples b) → Finset (ZMod (addOrderOf b)),
          ∏ q : G ⧸ AddSubgroup.zmultiples b,
            (2 : ℝ) ^ (addOrderOf b - #(f q ∪ ((1 : ZMod (addOrderOf b)) +ᵥ f q))) :=
        Equiv.sum_comp (finsetCosetSliceEquiv b)
          (fun f : (G ⧸ AddSubgroup.zmultiples b) → Finset (ZMod (addOrderOf b)) ↦
            ∏ q : G ⧸ AddSubgroup.zmultiples b,
              (2 : ℝ) ^ (addOrderOf b - #(f q ∪ ((1 : ZMod (addOrderOf b)) +ᵥ f q))))
    _ = ∏ _q : G ⧸ AddSubgroup.zmultiples b,
          ∑ S : Finset (ZMod (addOrderOf b)),
            (2 : ℝ) ^ (addOrderOf b - #(S ∪ ((1 : ZMod (addOrderOf b)) +ᵥ S))) :=
        sum_fun_prod_eq_prod_sum_finset (addOrderOf b)
          (fun S ↦ (2 : ℝ) ^ (addOrderOf b - #(S ∪ ((1 : ZMod (addOrderOf b)) +ᵥ S))))
    _ ≤ ∏ _q : G ⧸ AddSubgroup.zmultiples b, (29 / 10 : ℝ) ^ addOrderOf b := by
        have hterm : ∀ _q : G ⧸ AddSubgroup.zmultiples b,
            0 ≤ ∑ S : Finset (ZMod (addOrderOf b)),
              (2 : ℝ) ^ (addOrderOf b - #(S ∪ ((1 : ZMod (addOrderOf b)) +ᵥ S))) ∧
            ∑ S : Finset (ZMod (addOrderOf b)),
              (2 : ℝ) ^ (addOrderOf b - #(S ∪ ((1 : ZMod (addOrderOf b)) +ᵥ S))) ≤
                (29 / 10 : ℝ) ^ addOrderOf b :=
          fun _q ↦ ⟨Finset.sum_nonneg fun _ _ ↦ by positivity,
            sum_zmod_two_pow_sub_card_union_vadd_le hm2⟩
        induction (Finset.univ : Finset (G ⧸ AddSubgroup.zmultiples b))
          using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hterm a).2 ih (Finset.prod_nonneg fun i _ ↦ (hterm i).1)
            (by positivity)
    _ = ((29 / 10 : ℝ) ^ addOrderOf b) ^ Fintype.card (G ⧸ AddSubgroup.zmultiples b) := by simp
    _ = (29 / 10 : ℝ) ^ Fintype.card G := by
        rw [← pow_mul, hcardG, mul_comm]

/-- Variant of `sum_two_pow_sub_card_union_vadd_le` restricted to nonempty subsets `C : Finset G`,
matching the range `1 ≤ |C|` in equation `\eqref{eq:ac}`. -/
theorem sum_nonempty_two_pow_sub_card_union_vadd_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {b : G} (hb : b ≠ 0) :
    ∑ C ∈ Finset.univ.filter Finset.Nonempty,
      (2 : ℝ) ^ (Fintype.card G - #(C ∪ (b +ᵥ C) : Finset G)) ≤
        (29 / 10 : ℝ) ^ Fintype.card G := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans
    (sum_two_pow_sub_card_union_vadd_le hb)
  intro C _ _
  positivity

/-- Existential form of the `(3 - c_*) ^ |G|` exponential bound in Section 5 (`c_* = 1 / 10`). -/
theorem exists_const_sum_two_pow_sub_card_union_vadd_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {b : G} (hb : b ≠ 0) :
    ∃ c_star : ℝ, 0 < c_star ∧ c_star < 3 ∧
      ∑ C : Finset G, (2 : ℝ) ^ (Fintype.card G - #(C ∪ (b +ᵥ C))) ≤
        (3 - c_star) ^ Fintype.card G := by
  refine ⟨1 / 10, by norm_num, by norm_num, ?_⟩
  have hbase : (3 - (1 / 10 : ℝ)) = 29 / 10 := by norm_num
  rw [hbase]
  exact sum_two_pow_sub_card_union_vadd_le hb

end ShiftBound

end Papers.arxiv_2012_13433
