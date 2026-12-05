module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, Peter Trifonov, "Window
   Processing of Binary Polarization Kernels", arXiv:2010.07884 (v2),
   https://arxiv.org/abs/2010.07884. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PolarKernel.MaxLogLLR
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common Subexpressions Identification and Reuse in Window Processing

Formalization of Section IV (*Common Subexpressions Identification*) of Grigorii Trofimiuk and
Peter Trifonov, *"Window Processing of Binary Polarization Kernels"* (`arXiv:2010.07884v2`).

## Main declarations

1. **CSE partial sums and intermediate LLRs**:
   - `Papers.arxiv_2010_07884.csePartialSum`: block-wise Arıkan partial-sum vectors
     $C_\ell^{(j)}[\beta]$.
   - `Papers.arxiv_2010_07884.cseLLR`: intermediate Arıkan LLRs $S_\ell^{(j)}[\beta]$ at
     layer $\ell$ and stride offset $\beta$.
   - `Papers.arxiv_2010_07884.cseLLR_top`: top-layer identification
     $S_t^{(j)}[0] = S_t^{(j)}(v, y)$.
   - `Papers.arxiv_2010_07884.cseLLR_succ_even` and
     `Papers.arxiv_2010_07884.cseLLR_succ_odd`: repaired stride-$M$ ($M = 2^{t - (\ell + 1)}$)
     min-sum and check-node recurrences.
   - `Papers.arxiv_2010_07884.cseLLR_stride_N_counterexample`: refutation of the literal
     $\beta + N$ ($N = 2^\ell$) stride at `t = 3`, `lay = 1`, `j = 0`, `β = 0`.
2. **CSE identification and bottom-up LLR evaluation**:
   - `Papers.arxiv_2010_07884.CSEPair`: symbolic CSE index pairs $(\bar v_0^{I-1}, \bar y_\beta)$.
   - `Papers.arxiv_2010_07884.getCSEPairs` and `Papers.arxiv_2010_07884.mem_getCSEPairs_iff`:
     enumeration of $X_\ell$ and exact membership characterization.
   - `Papers.arxiv_2010_07884.computeCSEArray`,
     `Papers.arxiv_2010_07884.computeCSEArray_eq_cseLLR`, and
     `Papers.arxiv_2010_07884.computeCSEArray_top_eq_arikanLLR`: bottom-up LLR evaluation over
     $X_\ell$ and proof of exact agreement with `cseLLR` and `arikanLLR`.
   - `Papers.arxiv_2010_07884.computeCSEArray_index_I_counterexample`: refutation of the literal
     out-of-range check-node bit index `I` (versus `I - 1`) on odd `I`
     (`t = 4`, `h = 9`, `lay = 4`).
3. **Cross-phase reuse and complexity upper bounds**:
   - `Papers.arxiv_2010_07884.twoAdicVal`,
     `Papers.arxiv_2010_07884.arikanLLR_eq_of_lt_sub_twoAdicVal`,
     `Papers.arxiv_2010_07884.getCSEPairs_subset_of_window_nonincreasing`,
     `Papers.arxiv_2010_07884.computeCSEArray_eq_of_window_nonincreasing`,
     `Papers.arxiv_2010_07884.getCSEPairs_eq_of_window_nonincreasing` (the
     projection-equality specialization),
     `Papers.arxiv_2010_07884.getCSEPairs_subset_of_window_increasing`,
     `Papers.arxiv_2010_07884.computeCSEArray_eq_of_window_increasing`, and
     `Papers.arxiv_2010_07884.twoAdicVal_reuse_layer_counterexample`: reuse of CSE pairs and
     LLRs below layer $\ell' = t - \psi(h + 1)$.
   - `Papers.arxiv_2010_07884.card_getCSEPairs_le`,
     `Papers.arxiv_2010_07884.card_getCSEPairs_le_min`, and
     `Papers.arxiv_2010_07884.sum_card_getCSEPairs_le`: repaired layer-wise and cumulative
     complexity upper bounds with $2^{|\mathcal{D}_\phi|}$, together with concrete counterexamples
     `Papers.arxiv_2010_07884.cse_complexity_bound_empty_counterexample` (`d = 0`) and
     `Papers.arxiv_2010_07884.cse_complexity_bound_one_counterexample`
     (`t = 4`, `h = 4`, `d = 1`).

## Source correspondence

In Section IV of `arXiv:2010.07884v2`:
- Section IV-A (Eqs. (18)--(19)), Section IV-B (Algorithm 1), Section IV-C (Algorithm 2,
  Figure 2, Example 2), and Section IV-D (CSE reuse, Example 3, complexity bound).

## Formalization notes

Four discrepancies in Section IV of `arXiv:2010.07884v2` are formalized with concrete
counterexamples and repaired theorems:
1. The recursive formula for $S_\ell^{(j)}[\beta]$ in Section IV-A writes right-child offset
   $\beta + N$ ($N = 2^\ell$), whereas the subvector stride at layer $\ell$ is $M = 2^{t - \ell}$.
2. Algorithm 2 (line 12) indexes $\bar v_I$ when $I$ is odd, which is out of bounds on
   $\bar v_0^{I-1} \in \mathbb{F}_2^I$; the last partial-sum coordinate is $(\bar v_0^{I-1})_{I-1}$.
3. Section IV-D specifies the reuse starting layer as $s' = \psi(h + 1)$ instead of
   $\ell' = t - \psi(h + 1)$.
4. Section IV-D states the total complexity bound with linear factor $|\mathcal{D}_\phi|$ instead
   of $2^{|\mathcal{D}_\phi|}$.
-/

public section

open Finset InformationTheory Matrix
open scoped BigOperators

namespace Papers.arxiv_2010_07884

/-! ### 1. CSE Partial Sums and Intermediate LLRs -/

private lemma cseBlockIdx_lt {t lay j : ℕ} (hlay : lay ≤ t) (hj : j ≤ 2 ^ lay)
    (i : Fin j) (k : Fin (2 ^ (t - lay))) :
    2 ^ (t - lay) * i.1 + k.1 < 2 ^ t := by
  have hi := i.isLt
  have hk := k.isLt
  have hpow : 2 ^ (t - lay) * 2 ^ lay = 2 ^ t := by
    rw [← pow_add, Nat.sub_add_cancel hlay]
  calc
    2 ^ (t - lay) * i.1 + k.1 < 2 ^ (t - lay) * i.1 + 2 ^ (t - lay) :=
      Nat.add_lt_add_left hk _
    _ = 2 ^ (t - lay) * (i.1 + 1) := by ring
    _ ≤ 2 ^ (t - lay) * j := Nat.mul_le_mul_left _ hi
    _ ≤ 2 ^ (t - lay) * 2 ^ lay := Nat.mul_le_mul_left _ hj
    _ = 2 ^ t := hpow

private lemma cseLLRIdx_lt {t lay : ℕ} (hlay : lay ≤ t)
    (β : Fin (2 ^ (t - lay))) (k : Fin (2 ^ lay)) :
    β.1 + 2 ^ (t - lay) * k.1 < 2 ^ t := by
  have hβ := β.isLt
  have hk := k.isLt
  have hpow : 2 ^ (t - lay) * 2 ^ lay = 2 ^ t := by
    rw [← pow_add, Nat.sub_add_cancel hlay]
  calc
    β.1 + 2 ^ (t - lay) * k.1 < 2 ^ (t - lay) + 2 ^ (t - lay) * k.1 :=
      Nat.add_lt_add_right hβ _
    _ = 2 ^ (t - lay) * (k.1 + 1) := by ring
    _ ≤ 2 ^ (t - lay) * 2 ^ lay := Nat.mul_le_mul_left _ hk
    _ = 2 ^ t := hpow

private lemma cseOffset_lt {t lay : ℕ} (hlay : lay + 1 ≤ t) (β : Fin (2 ^ (t - (lay + 1)))) :
    β.1 < 2 ^ (t - lay) := by
  have hβ := β.isLt
  have hexp : t - lay = (t - (lay + 1)) + 1 := by omega
  rw [hexp, pow_succ]
  omega

private lemma cseOffsetAdd_lt {t lay : ℕ} (hlay : lay + 1 ≤ t) (β : Fin (2 ^ (t - (lay + 1)))) :
    β.1 + 2 ^ (t - (lay + 1)) < 2 ^ (t - lay) := by
  have hβ := β.isLt
  have hexp : t - lay = (t - (lay + 1)) + 1 := by omega
  rw [hexp, pow_succ]
  omega

private lemma cseDivTwo_lt {t h lay : ℕ} (hlay : lay + 1 ≤ t) (k : Fin (h / 2 ^ (t - lay))) :
    k.1 < (h / 2 ^ (t - (lay + 1))) / 2 := by
  set n := k.1
  have hn : n < h / 2 ^ (t - lay) := k.isLt
  have hexp : t - lay = (t - (lay + 1)) + 1 := by omega
  rw [hexp, pow_succ, ← Nat.div_div_eq_div_mul] at hn
  exact hn

private lemma cseChildIdxEven_lt {t h lay : ℕ} (hlay : lay + 1 ≤ t)
    (k : Fin (h / 2 ^ (t - lay))) :
    2 * k.1 < h / 2 ^ (t - (lay + 1)) := by
  have hk := cseDivTwo_lt hlay k
  omega

private lemma cseChildIdxOdd_lt {t h lay : ℕ} (hlay : lay + 1 ≤ t)
    (k : Fin (h / 2 ^ (t - lay))) :
    2 * k.1 + 1 < h / 2 ^ (t - (lay + 1)) := by
  have hk := cseDivTwo_lt hlay k
  omega

private lemma cseTopIdx_lt {t h : ℕ} (i : Fin (h / 2 ^ (t - t))) : i.1 < h := by
  set n := i.1
  have hi : n < h / 2 ^ (t - t) := i.isLt
  rw [Nat.sub_self, pow_zero, Nat.div_one] at hi
  exact hi

private lemma cseZeroIdx_lt {t : ℕ} (β : Fin (2 ^ (t - 0))) : β.1 < 2 ^ t := by
  set n := β.1
  have hβ : n < 2 ^ (t - 0) := β.isLt
  rw [Nat.sub_zero] at hβ
  exact hβ

private def firstHalf (m : ℕ) (w : Fin (2 ^ (m + 1)) → ZMod 2) : Fin (2 ^ m) → ZMod 2 :=
  fun r ↦ w ⟨r.1, by have hr := r.isLt; rw [pow_succ']; omega⟩

private def secondHalf (m : ℕ) (w : Fin (2 ^ (m + 1)) → ZMod 2) : Fin (2 ^ m) → ZMod 2 :=
  fun r ↦ w ⟨2 ^ m + r.1, by have hr := r.isLt; rw [pow_succ']; omega⟩

private lemma twoProdFinEquiv_zero (m : ℕ) (i : Fin (2 ^ m)) :
    twoProdFinEquiv m (0, i) = ⟨i.1, by have := i.isLt; rw [pow_succ']; omega⟩ :=
  Fin.ext (by simp [twoProdFinEquiv_apply])

private lemma twoProdFinEquiv_one (m : ℕ) (i : Fin (2 ^ m)) :
    twoProdFinEquiv m (1, i) = ⟨2 ^ m + i.1, by have := i.isLt; rw [pow_succ']; omega⟩ :=
  Fin.ext (by simp [twoProdFinEquiv_apply])

private lemma vecMul_polarTransformMatrix_succ_firstHalf (m : ℕ)
    (w : Fin (2 ^ (m + 1)) → ZMod 2) (β : Fin (2 ^ m)) :
    (w ᵥ* polarTransformMatrix (m + 1)) ⟨β.1, by have hβ := β.isLt; rw [pow_succ']; omega⟩ =
      ((firstHalf m w + secondHalf m w) ᵥ* polarTransformMatrix m) β := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← Equiv.sum_comp (twoProdFinEquiv m), Fintype.sum_prod_type, Fin.sum_univ_two,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h00 :=
    congrFun (congrFun (polarTransformMatrix_succ_submatrix_twoProdFinEquiv m) (0, i)) (0, β)
  have h10 :=
    congrFun (congrFun (polarTransformMatrix_succ_submatrix_twoProdFinEquiv m) (1, i)) (0, β)
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, arikanKernel_apply,
    twoProdFinEquiv_zero, twoProdFinEquiv_one, Fin.val_zero, Fin.val_one] at h00 h10 ⊢
  rw [h00, h10]
  simp [firstHalf, secondHalf, add_mul]

private lemma vecMul_polarTransformMatrix_succ_secondHalf (m : ℕ)
    (w : Fin (2 ^ (m + 1)) → ZMod 2) (β : Fin (2 ^ m)) :
    (w ᵥ* polarTransformMatrix (m + 1))
        ⟨2 ^ m + β.1, by have hβ := β.isLt; rw [pow_succ']; omega⟩ =
      (secondHalf m w ᵥ* polarTransformMatrix m) β := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← Equiv.sum_comp (twoProdFinEquiv m), Fintype.sum_prod_type, Fin.sum_univ_two]
  have hfs : ∀ i : Fin (2 ^ m), polarTransformMatrix (m + 1)
      (twoProdFinEquiv m (0, i)) (twoProdFinEquiv m (1, β)) = 0 := fun i ↦ by
    have h :=
      congrFun (congrFun (polarTransformMatrix_succ_submatrix_twoProdFinEquiv m) (0, i)) (1, β)
    simpa [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, arikanKernel_apply] using h
  have hss : ∀ i : Fin (2 ^ m), polarTransformMatrix (m + 1)
      (twoProdFinEquiv m (1, i)) (twoProdFinEquiv m (1, β)) = polarTransformMatrix m i β :=
    fun i ↦ by
    have h :=
      congrFun (congrFun (polarTransformMatrix_succ_submatrix_twoProdFinEquiv m) (1, i)) (1, β)
    simpa [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, arikanKernel_apply] using h
  simp_rw [← twoProdFinEquiv_one m β, hfs, mul_zero, Finset.sum_const_zero, zero_add, hss,
    twoProdFinEquiv_one]
  rfl

/-- CSE partial-sum vector $C_\ell^{(j)}[\beta]$ at layer `lay` and offset `β`: for each block
`i : Fin j` of size $M = 2^{t - \ell}$, entry `i` is
`(vBlock ᵥ* polarTransformMatrix (t - lay)) β`. -/
@[expose]
def csePartialSum (t lay j : ℕ) (v : Fin (2 ^ t) → ZMod 2)
    (β : Fin (2 ^ (t - lay))) : Fin j → ZMod 2 :=
  fun i ↦
    ((fun k : Fin (2 ^ (t - lay)) ↦
      if hk : 2 ^ (t - lay) * i.1 + k.1 < 2 ^ t then v ⟨2 ^ (t - lay) * i.1 + k.1, hk⟩ else 0) ᵥ*
      polarTransformMatrix (t - lay)) β

/-- Definitional unfolding of `csePartialSum`. -/
theorem csePartialSum_def (t lay j : ℕ) (v : Fin (2 ^ t) → ZMod 2)
    (β : Fin (2 ^ (t - lay))) :
    csePartialSum t lay j v β = fun i ↦
      ((fun k : Fin (2 ^ (t - lay)) ↦
        if hk : 2 ^ (t - lay) * i.1 + k.1 < 2 ^ t then
          v ⟨2 ^ (t - lay) * i.1 + k.1, hk⟩ else 0) ᵥ*
        polarTransformMatrix (t - lay)) β := rfl

/-- Pointwise evaluation of `csePartialSum t lay j v β` when `lay ≤ t` and `j ≤ 2 ^ lay`. -/
@[simp, grind =]
theorem csePartialSum_apply {t lay j : ℕ} (hlay : lay ≤ t) (hj : j ≤ 2 ^ lay)
    (v : Fin (2 ^ t) → ZMod 2) (β : Fin (2 ^ (t - lay))) (i : Fin j) :
    csePartialSum t lay j v β i =
      ((fun k : Fin (2 ^ (t - lay)) ↦
        v ⟨2 ^ (t - lay) * i.1 + k.1, by exact cseBlockIdx_lt hlay hj i k⟩) ᵥ*
        polarTransformMatrix (t - lay)) β := by
  rw [csePartialSum_def]
  dsimp only
  congr 1
  funext k
  split_ifs with hk
  · rfl
  · exact False.elim (hk (cseBlockIdx_lt hlay hj i k))

private lemma csePartialSum_eq_vecMul {t lay j m : ℕ} (hm : t - lay = m)
    (v : Fin (2 ^ t) → ZMod 2) (β : Fin (2 ^ (t - lay))) (k : Fin j) :
    csePartialSum t lay j v β k =
      ((fun s : Fin (2 ^ m) ↦
        if hs : 2 ^ m * k.1 + s.1 < 2 ^ t then v ⟨2 ^ m * k.1 + s.1, hs⟩ else 0) ᵥ*
        polarTransformMatrix m) ⟨β.1, Nat.lt_of_lt_of_eq β.isLt (congrArg (2 ^ ·) hm)⟩ := by
  subst hm
  rfl

private lemma csePartialSum_congr_j {t lay j₁ j₂ : ℕ} (hj : j₁ = j₂)
    (v : Fin (2 ^ t) → ZMod 2) (β : Fin (2 ^ (t - lay))) (i : Fin j₁) :
    csePartialSum t lay j₁ v β i =
      csePartialSum t lay j₂ v β ⟨i.1, Nat.lt_of_lt_of_eq i.isLt hj⟩ := by
  subst hj
  rfl

private lemma csePartialSum_congr_prefix {t lay j h : ℕ} (hlay : lay ≤ t) (hh : h ≤ 2 ^ t)
    (hj : j ≤ h / 2 ^ (t - lay)) (v₁ v₂ : Fin (2 ^ t) → ZMod 2)
    (hv : ∀ k : Fin (2 ^ t), k.1 < h → v₁ k = v₂ k) (β : Fin (2 ^ (t - lay))) :
    csePartialSum t lay j v₁ β = csePartialSum t lay j v₂ β := by
  have hjpow : j ≤ 2 ^ lay := by
    have h1 : h / 2 ^ (t - lay) ≤ 2 ^ t / 2 ^ (t - lay) := Nat.div_le_div_right hh
    have h2 : 2 ^ t / 2 ^ (t - lay) = 2 ^ lay := by
      have hexp : 2 ^ t = 2 ^ lay * 2 ^ (t - lay) := by
        rw [← pow_add, Nat.add_sub_cancel' hlay]
      rw [hexp, Nat.mul_div_left _ Nat.one_le_two_pow]
    omega
  refine funext fun i ↦ ?_
  rw [csePartialSum_apply hlay hjpow v₁ β i, csePartialSum_apply hlay hjpow v₂ β i]
  congr 1
  funext k
  refine hv _ ?_
  have hi := i.isLt
  have hk := k.isLt
  calc
    2 ^ (t - lay) * i.1 + k.1 < 2 ^ (t - lay) * i.1 + 2 ^ (t - lay) :=
      Nat.add_lt_add_left hk _
    _ = 2 ^ (t - lay) * (i.1 + 1) := by ring
    _ ≤ 2 ^ (t - lay) * j := Nat.mul_le_mul_left _ hi
    _ ≤ 2 ^ (t - lay) * (h / 2 ^ (t - lay)) := Nat.mul_le_mul_left _ hj
    _ ≤ h := Nat.mul_div_le h (2 ^ (t - lay))

/-- Top-layer evaluation of `csePartialSum` at `lay = t`: `csePartialSum t t j v β i` recovers
`v i` for any `j ≤ 2 ^ t`. -/
theorem csePartialSum_top {t j : ℕ} (hj : j ≤ 2 ^ t) (v : Fin (2 ^ t) → ZMod 2)
    (β : Fin (2 ^ (t - t))) (i : Fin j) :
    csePartialSum t t j v β i = v ⟨i.1, Nat.lt_of_lt_of_le i.isLt hj⟩ := by
  rw [csePartialSum_eq_vecMul (Nat.sub_self t) v β i]
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single (0 : Fin (2 ^ 0)) (fun k _ hk ↦ absurd (Fin.eq_zero k) hk)
      (fun h ↦ absurd (Finset.mem_univ 0) h),
    polarTransformMatrix_zero, Fin.eq_zero ⟨β.1, _⟩, Matrix.one_apply_eq, mul_one]
  have hlt : 2 ^ 0 * i.1 + (0 : Fin (2 ^ 0)).1 < 2 ^ t := by
    simpa using Nat.lt_of_lt_of_le i.isLt hj
  split_ifs
  congr 1; ext; simp

private lemma csePartialSum_even_add_odd {t lay : ℕ} (hlay : lay + 1 ≤ t) (j : ℕ)
    (v : Fin (2 ^ t) → ZMod 2) (β : Fin (2 ^ (t - (lay + 1)))) (k : Fin (j / 2)) :
    csePartialSum t (lay + 1) j v β ⟨2 * k.1, by omega⟩ +
        csePartialSum t (lay + 1) j v β ⟨2 * k.1 + 1, by omega⟩ =
      csePartialSum t lay (j / 2) v ⟨β.1, cseOffset_lt hlay β⟩ k := by
  let m := t - (lay + 1)
  have hm_succ : t - lay = m + 1 := by omega
  have hβm : β.1 < 2 ^ m := β.isLt
  let w : Fin (2 ^ (m + 1)) → ZMod 2 := fun s ↦
    if hs : 2 ^ (m + 1) * k.1 + s.1 < 2 ^ t then v ⟨2 ^ (m + 1) * k.1 + s.1, hs⟩ else 0
  have hL : csePartialSum t lay (j / 2) v ⟨β.1, cseOffset_lt hlay β⟩ k =
      (w ᵥ* polarTransformMatrix (m + 1)) ⟨β.1, by rw [pow_succ']; omega⟩ :=
    csePartialSum_eq_vecMul hm_succ v ⟨β.1, cseOffset_lt hlay β⟩ k
  have h1 : csePartialSum t (lay + 1) j v β ⟨2 * k.1, by omega⟩ =
      (firstHalf m w ᵥ* polarTransformMatrix m) ⟨β.1, hβm⟩ := by
    rw [csePartialSum_eq_vecMul rfl]
    congr 1
    funext r
    dsimp only [firstHalf, w]
    have hidx : 2 ^ (t - (lay + 1)) * (2 * k.1) + r.1 = 2 ^ (m + 1) * k.1 + r.1 := by
      dsimp only [m]
      rw [pow_succ']
      ring
    by_cases ha : 2 ^ (t - (lay + 1)) * (2 * k.1) + r.1 < 2 ^ t
    · have hb : 2 ^ (m + 1) * k.1 + r.1 < 2 ^ t := hidx ▸ ha
      simp only [ha, ↓reduceDIte, hb]
      exact congrArg v (Fin.ext hidx)
    · have hb : ¬ 2 ^ (m + 1) * k.1 + r.1 < 2 ^ t := fun h ↦ ha (hidx.symm ▸ h)
      simp only [ha, ↓reduceDIte, hb]
  have h2 : csePartialSum t (lay + 1) j v β ⟨2 * k.1 + 1, by omega⟩ =
      (secondHalf m w ᵥ* polarTransformMatrix m) ⟨β.1, hβm⟩ := by
    rw [csePartialSum_eq_vecMul rfl]
    congr 1
    funext r
    dsimp only [secondHalf, w]
    have hidx : 2 ^ (t - (lay + 1)) * (2 * k.1 + 1) + r.1 =
        2 ^ (m + 1) * k.1 + (2 ^ m + r.1) := by
      dsimp only [m]
      rw [pow_succ']
      ring
    by_cases ha : 2 ^ (t - (lay + 1)) * (2 * k.1 + 1) + r.1 < 2 ^ t
    · have hb : 2 ^ (m + 1) * k.1 + (2 ^ m + r.1) < 2 ^ t := hidx ▸ ha
      simp only [ha, ↓reduceDIte, hb]
      exact congrArg v (Fin.ext hidx)
    · have hb : ¬ 2 ^ (m + 1) * k.1 + (2 ^ m + r.1) < 2 ^ t := fun h ↦ ha (hidx.symm ▸ h)
      simp only [ha, ↓reduceDIte, hb]
  rw [hL, vecMul_polarTransformMatrix_succ_firstHalf, Matrix.add_vecMul, Pi.add_apply, h1, h2]

private lemma csePartialSum_odd {t lay : ℕ} (hlay : lay + 1 ≤ t) (j : ℕ)
    (v : Fin (2 ^ t) → ZMod 2) (β : Fin (2 ^ (t - (lay + 1)))) (k : Fin (j / 2)) :
    csePartialSum t (lay + 1) j v β ⟨2 * k.1 + 1, by omega⟩ =
      csePartialSum t lay (j / 2) v ⟨β.1 + 2 ^ (t - (lay + 1)), cseOffsetAdd_lt hlay β⟩ k := by
  let m := t - (lay + 1)
  have hm_succ : t - lay = m + 1 := by omega
  have hβm : β.1 < 2 ^ m := β.isLt
  let w : Fin (2 ^ (m + 1)) → ZMod 2 := fun s ↦
    if hs : 2 ^ (m + 1) * k.1 + s.1 < 2 ^ t then v ⟨2 ^ (m + 1) * k.1 + s.1, hs⟩ else 0
  have hR : csePartialSum t lay (j / 2) v ⟨β.1 + 2 ^ (t - (lay + 1)), cseOffsetAdd_lt hlay β⟩ k =
      (w ᵥ* polarTransformMatrix (m + 1)) ⟨2 ^ m + β.1, by rw [pow_succ']; omega⟩ := by
    rw [csePartialSum_eq_vecMul hm_succ v ⟨β.1 + 2 ^ (t - (lay + 1)), cseOffsetAdd_lt hlay β⟩ k]
    congr 1
    ext
    dsimp only [m]
    omega
  rw [hR, vecMul_polarTransformMatrix_succ_secondHalf, csePartialSum_eq_vecMul rfl]
  congr 1
  funext r
  dsimp only [secondHalf, w]
  have hidx : 2 ^ (t - (lay + 1)) * (2 * k.1 + 1) + r.1 =
      2 ^ (m + 1) * k.1 + (2 ^ m + r.1) := by
    dsimp only [m]
    rw [pow_succ']
    ring
  by_cases ha : 2 ^ (t - (lay + 1)) * (2 * k.1 + 1) + r.1 < 2 ^ t
  · have hb : 2 ^ (m + 1) * k.1 + (2 ^ m + r.1) < 2 ^ t := hidx ▸ ha
    simp only [ha, ↓reduceDIte, hb]
    exact congrArg v (Fin.ext hidx)
  · have hb : ¬ 2 ^ (m + 1) * k.1 + (2 ^ m + r.1) < 2 ^ t := fun h ↦ ha (hidx.symm ▸ h)
    simp only [ha, ↓reduceDIte, hb]

/-- CSE intermediate log-likelihood ratio $S_\ell^{(j)}[\beta]$ at layer `lay` and stride
offset `β`, evaluating `arikanLLR lay j` on partial sums `csePartialSum t lay j v β` and strided
channel LLRs `k ↦ y (β + 2 ^ (t - lay) * k)`. -/
@[expose]
noncomputable def cseLLR (t lay j : ℕ) (v : Fin (2 ^ t) → ZMod 2) (y : Fin (2 ^ t) → ℝ)
    (β : Fin (2 ^ (t - lay))) : ℝ :=
  arikanLLR lay j (csePartialSum t lay j v β)
    (fun k ↦ if hk : β.1 + 2 ^ (t - lay) * k.1 < 2 ^ t then
      y ⟨β.1 + 2 ^ (t - lay) * k.1, hk⟩ else 0)

/-- Definitional unfolding of `cseLLR`. -/
theorem cseLLR_def (t lay j : ℕ) (v : Fin (2 ^ t) → ZMod 2) (y : Fin (2 ^ t) → ℝ)
    (β : Fin (2 ^ (t - lay))) :
    cseLLR t lay j v y β = arikanLLR lay j (csePartialSum t lay j v β)
      (fun k ↦ if hk : β.1 + 2 ^ (t - lay) * k.1 < 2 ^ t then
        y ⟨β.1 + 2 ^ (t - lay) * k.1, hk⟩ else 0) := rfl

/-- Evaluation of `cseLLR t lay j v y β` when `lay ≤ t`. -/
@[simp, grind =]
theorem cseLLR_apply {t lay j : ℕ} (hlay : lay ≤ t) (v : Fin (2 ^ t) → ZMod 2)
    (y : Fin (2 ^ t) → ℝ) (β : Fin (2 ^ (t - lay))) :
    cseLLR t lay j v y β = arikanLLR lay j (csePartialSum t lay j v β)
      (fun k ↦ y ⟨β.1 + 2 ^ (t - lay) * k.1, by exact cseLLRIdx_lt hlay β k⟩) := by
  rw [cseLLR_def]
  congr 1
  ext k
  split_ifs with hk
  · rfl
  · exact False.elim (hk (cseLLRIdx_lt hlay β k))

private lemma cseLLR_congr_j {t lay j₁ j₂ : ℕ} (hj : j₁ = j₂)
    (v : Fin (2 ^ t) → ZMod 2) (y : Fin (2 ^ t) → ℝ) (β : Fin (2 ^ (t - lay))) :
    cseLLR t lay j₁ v y β = cseLLR t lay j₂ v y β := by
  subst hj
  rfl

private lemma cseLLR_congr_prefix {t lay j h : ℕ} (hlay : lay ≤ t) (hh : h ≤ 2 ^ t)
    (hj : j ≤ h / 2 ^ (t - lay)) (v₁ v₂ : Fin (2 ^ t) → ZMod 2)
    (hv : ∀ k : Fin (2 ^ t), k.1 < h → v₁ k = v₂ k)
    (y : Fin (2 ^ t) → ℝ) (β : Fin (2 ^ (t - lay))) :
    cseLLR t lay j v₁ y β = cseLLR t lay j v₂ y β := by
  rw [cseLLR_apply hlay v₁ y β, cseLLR_apply hlay v₂ y β,
    csePartialSum_congr_prefix hlay hh hj v₁ v₂ hv β]

/-- Base-layer evaluation of `cseLLR` at `lay = 0`. -/
theorem cseLLR_zero (t j : ℕ) (v : Fin (2 ^ t) → ZMod 2) (y : Fin (2 ^ t) → ℝ)
    (β : Fin (2 ^ (t - 0))) :
    cseLLR t 0 j v y β = y ⟨β.1, by exact cseZeroIdx_lt β⟩ := by
  rw [cseLLR_apply (Nat.zero_le t), arikanLLR_zero]
  rfl

/-- Top-layer identification of `cseLLR`: at `lay = t` (`β = 0`) and `j ≤ 2 ^ t`,
`cseLLR t t j v y 0` equals `arikanLLR t j` on the length-`j` prefix of `v`. -/
theorem cseLLR_top (t j : ℕ) (hj : j ≤ 2 ^ t) (v : Fin (2 ^ t) → ZMod 2)
    (y : Fin (2 ^ t) → ℝ) :
    cseLLR t t j v y 0 =
      arikanLLR t j (fun i ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.isLt hj⟩) y := by
  rw [cseLLR_apply le_rfl]
  have hps : csePartialSum t t j v 0 = fun i ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.isLt hj⟩ := by
    refine funext fun i ↦ ?_
    exact csePartialSum_top hj v 0 i
  have hy : (fun k : Fin (2 ^ t) ↦
      y ⟨(0 : Fin (2 ^ (t - t))).1 + 2 ^ (t - t) * k.1, by
        exact cseLLRIdx_lt le_rfl 0 k⟩) = y := by
    ext k
    congr 1
    simp
  rw [hps, hy]

private lemma cseLLR_succ_left {t lay m j : ℕ} (hlay : lay + 1 ≤ t) (hjm : j / 2 = m)
    (v : Fin (2 ^ t) → ZMod 2) (y : Fin (2 ^ t) → ℝ) (β : Fin (2 ^ (t - (lay + 1)))) :
    arikanLLR lay m
        (fun k ↦ csePartialSum t (lay + 1) j v β ⟨2 * k.1, by omega⟩ +
          csePartialSum t (lay + 1) j v β ⟨2 * k.1 + 1, by omega⟩)
        (evenHalf fun k ↦ y ⟨β.1 + 2 ^ (t - (lay + 1)) * k.1, by exact cseLLRIdx_lt hlay β k⟩) =
      cseLLR t lay m v y ⟨β.1, cseOffset_lt hlay β⟩ := by
  subst hjm
  rw [cseLLR_apply (Nat.le_of_succ_le hlay)]
  congr 1
  · exact funext fun k ↦ csePartialSum_even_add_odd hlay j v β k
  · ext k
    rw [evenHalf_apply]
    congr 1
    ext
    dsimp only
    have hexp : t - lay = (t - (lay + 1)) + 1 := by omega
    rw [hexp, pow_succ']
    ring

private lemma cseLLR_succ_right {t lay m j : ℕ} (hlay : lay + 1 ≤ t) (hjm : j / 2 = m)
    (v : Fin (2 ^ t) → ZMod 2) (y : Fin (2 ^ t) → ℝ) (β : Fin (2 ^ (t - (lay + 1)))) :
    arikanLLR lay m
        (fun k ↦ csePartialSum t (lay + 1) j v β ⟨2 * k.1 + 1, by omega⟩)
        (oddHalf fun k ↦ y ⟨β.1 + 2 ^ (t - (lay + 1)) * k.1, by exact cseLLRIdx_lt hlay β k⟩) =
      cseLLR t lay m v y ⟨β.1 + 2 ^ (t - (lay + 1)), cseOffsetAdd_lt hlay β⟩ := by
  subst hjm
  rw [cseLLR_apply (Nat.le_of_succ_le hlay)]
  congr 1
  · exact funext fun k ↦ csePartialSum_odd hlay j v β k
  · ext k
    rw [oddHalf_apply]
    congr 1
    ext
    dsimp only
    have hexp : t - lay = (t - (lay + 1)) + 1 := by omega
    rw [hexp, pow_succ']
    ring

/-- Repaired even-index recurrence for `cseLLR` at layer `lay + 1 ≤ t`: the right child uses
stride offset `β + M` with $M = 2^{t - (\ell + 1)}$ rather than $\beta + N$ ($N = 2^{\ell + 1}$).
-/
theorem cseLLR_succ_even {t lay : ℕ} (hlay : lay + 1 ≤ t) (m : ℕ)
    (v : Fin (2 ^ t) → ZMod 2) (y : Fin (2 ^ t) → ℝ) (β : Fin (2 ^ (t - (lay + 1)))) :
    cseLLR t (lay + 1) (2 * m) v y β =
      arikanMinSumQ
        (cseLLR t lay m v y ⟨β.1, by exact cseOffset_lt hlay β⟩)
        (cseLLR t lay m v y ⟨β.1 + 2 ^ (t - (lay + 1)), by exact cseOffsetAdd_lt hlay β⟩) := by
  rw [cseLLR_apply hlay, arikanLLR_succ_even, cseLLR_succ_left hlay (by omega),
    cseLLR_succ_right hlay (by omega)]

/-- Repaired odd-index recurrence for `cseLLR` at layer `lay + 1 ≤ t`: the right child uses
stride offset `β + M` with $M = 2^{t - (\ell + 1)}$ and check-node bit
`(csePartialSum t (lay + 1) (2 * m + 1) v β) ⟨2 * m, _⟩`. -/
theorem cseLLR_succ_odd {t lay : ℕ} (hlay : lay + 1 ≤ t) (m : ℕ)
    (v : Fin (2 ^ t) → ZMod 2) (y : Fin (2 ^ t) → ℝ) (β : Fin (2 ^ (t - (lay + 1)))) :
    cseLLR t (lay + 1) (2 * m + 1) v y β =
      arikanCheckNodeP
        (cseLLR t lay m v y ⟨β.1, by exact cseOffset_lt hlay β⟩)
        (cseLLR t lay m v y ⟨β.1 + 2 ^ (t - (lay + 1)), by exact cseOffsetAdd_lt hlay β⟩)
        (csePartialSum t (lay + 1) (2 * m + 1) v β ⟨2 * m, Nat.lt_succ_self _⟩) := by
  rw [cseLLR_apply hlay, arikanLLR_succ_odd, cseLLR_succ_left hlay (by omega),
    cseLLR_succ_right hlay (by omega)]

/-- Concrete counterexample at `t = 3`, `lay = 1`, `j = 0`, `β = 0` (`M = 4 ≠ 2 = N`) showing why
the literal right-child offset `β + N` ($N = 2^\ell$) in the source paper disagrees with
`cseLLR 3 1 0`. -/
theorem cseLLR_stride_N_counterexample :
    let t := 3
    let lay := 1
    let v : Fin (2 ^ t) → ZMod 2 := 0
    let y : Fin (2 ^ t) → ℝ := fun k ↦ 10 - (k.1 : ℝ)
    2 ^ (t - lay) ≠ 2 ^ lay ∧
      cseLLR t lay 0 v y 0 ≠
        arikanMinSumQ (cseLLR t (lay - 1) 0 v y 0)
          (cseLLR t (lay - 1) 0 v y ⟨0 + 2 ^ lay, by decide⟩) := by
  intro t lay v y
  dsimp only [t, lay]
  refine ⟨by decide, ?_⟩
  change cseLLR 3 1 0 v y 0 ≠
    arikanMinSumQ (cseLLR 3 0 0 v y 0) (cseLLR 3 0 0 v y ⟨2, by decide⟩)
  rw [cseLLR_succ_even (show 0 + 1 ≤ 3 by decide) 0 v y 0,
    cseLLR_zero, cseLLR_zero, cseLLR_zero]
  simp only [y, arikanMinSumQ_def]
  rw [Real.sign_of_pos (by norm_num), Real.sign_of_pos (by norm_num),
    Real.sign_of_pos (by norm_num), Real.sign_of_pos (by norm_num)]
  norm_num

/-! ### 2. CSE Identification and Bottom-Up LLR Evaluation -/

/-- A common-subexpression (CSE) index pair `(\bar v_0^{I-1}, \bar y_\beta)` at layer `lay`
for kernel size `2 ^ t` and internal phase `h`, storing the partial-sum vector `partialVec` of
length `h / 2 ^ (t - lay)` and the initial stride offset `strideOffset : Fin (2 ^ (t - lay))`. -/
@[ext]
structure CSEPair (t h lay : ℕ) where
  /-- Partial-sum vector $\bar v_0^{I-1} = C_{\text{lay}}^{(I)}[\beta]$ at layer `lay`. -/
  partialVec : Fin (h / 2 ^ (t - lay)) → ZMod 2
  /-- Channel-LLR subvector stride offset $\beta \in [2^{t - \text{lay}}]$. -/
  strideOffset : Fin (2 ^ (t - lay))
  deriving DecidableEq, Fintype

/-- Zero-padded embedding of a length-`h` binary prefix `v` into `Fin (2 ^ t)`. -/
@[expose]
def padWord (t h : ℕ) (v : Fin h → ZMod 2) : Fin (2 ^ t) → ZMod 2 :=
  fun k ↦ if hk : k.1 < h then v ⟨k.1, hk⟩ else 0

private lemma padWord_of_lt {t h : ℕ} (v : Fin h → ZMod 2) (k : Fin (2 ^ t)) (hk : k.1 < h) :
    padWord t h v k = v ⟨k.1, hk⟩ := by
  simp [padWord, hk]

private lemma csePartialSum_padWord_top {t h : ℕ} (hh : h ≤ 2 ^ t)
    (v : Fin h → ZMod 2) (β : Fin (2 ^ (t - t))) (i : Fin (h / 2 ^ (t - t))) :
    csePartialSum t t (h / 2 ^ (t - t)) (padWord t h v) β i = v ⟨i.1, cseTopIdx_lt i⟩ := by
  have hj : h / 2 ^ (t - t) ≤ 2 ^ t := by
    rw [Nat.sub_self, pow_zero, Nat.div_one]
    exact hh
  rw [csePartialSum_top hj (padWord t h v) β i, padWord_of_lt v _ (cseTopIdx_lt i)]

/-- Left (even-branch) child map from layer `lay + 1` to layer `lay`, replacing `\bar v_0^{I-1}`
by `\bar v_{0,e}^{I'-1} \oplus \bar v_{0,o}^{I'-1}` and preserving stride offset `\beta`. -/
def csePairStepLeft (t h lay : ℕ) (hlay : lay + 1 ≤ t) (q : CSEPair t h (lay + 1)) :
    CSEPair t h lay where
  partialVec := fun k ↦
    q.partialVec ⟨2 * k.1, cseChildIdxEven_lt hlay k⟩ +
      q.partialVec ⟨2 * k.1 + 1, cseChildIdxOdd_lt hlay k⟩
  strideOffset := ⟨q.strideOffset.1, cseOffset_lt hlay q.strideOffset⟩

/-- Right (odd-branch) child map from layer `lay + 1` to layer `lay`, replacing `\bar v_0^{I-1}`
by `\bar v_{0,o}^{I'-1}` and advancing stride offset to `\beta + 2^{t - (lay + 1)}`. -/
def csePairStepRight (t h lay : ℕ) (hlay : lay + 1 ≤ t) (q : CSEPair t h (lay + 1)) :
    CSEPair t h lay where
  partialVec := fun k ↦ q.partialVec ⟨2 * k.1 + 1, cseChildIdxOdd_lt hlay k⟩
  strideOffset := ⟨q.strideOffset.1 + 2 ^ (t - (lay + 1)), cseOffsetAdd_lt hlay q.strideOffset⟩

private def getCSEPairsAux (t h : ℕ) (Zhat : Finset (Fin h → ZMod 2)) :
    (k : ℕ) → (lay : ℕ) → lay + k = t → Finset (CSEPair t h lay)
  | 0, lay, _ =>
    if hlt : lay = t then
      hlt ▸ Zhat.image fun v ↦ ⟨fun i ↦ v ⟨i.1, cseTopIdx_lt i⟩, ⟨0, Nat.one_le_two_pow⟩⟩
    else ∅
  | k + 1, lay, _ =>
    let prev := getCSEPairsAux t h Zhat k (lay + 1) (by omega)
    (prev.image (csePairStepLeft t h lay (by omega))) ∪
      (prev.image (csePairStepRight t h lay (by omega)))

private lemma getCSEPairsAux_congr_k (t h : ℕ) (Zhat : Finset (Fin h → ZMod 2))
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (lay : ℕ) (h₁ : lay + k₁ = t) (h₂ : lay + k₂ = t) :
    getCSEPairsAux t h Zhat k₁ lay h₁ = getCSEPairsAux t h Zhat k₂ lay h₂ := by
  subst hk
  rfl

/-- Enumeration of the unique CSE pairs $X_\ell$ at each layer `lay : Fin (t + 1)` generated by
candidate prefix set `Zhat`. -/
def getCSEPairs (t h : ℕ) (Zhat : Finset (Fin h → ZMod 2))
    (lay : Fin (t + 1)) : Finset (CSEPair t h lay.1) :=
  getCSEPairsAux t h Zhat (t - lay.1) lay.1 (Nat.add_sub_of_le (Nat.lt_succ_iff.mp lay.isLt))

/-- Top-layer characterization of `getCSEPairs`: at `lay = t`, `getCSEPairs` is the image of `Zhat`
with stride offset `0`. -/
theorem getCSEPairs_top (t h : ℕ) (Zhat : Finset (Fin h → ZMod 2)) :
    getCSEPairs t h Zhat ⟨t, Nat.lt_succ_self t⟩ =
      Zhat.image fun v ↦ ⟨fun i ↦ v ⟨i.1, by exact cseTopIdx_lt i⟩, ⟨0, Nat.one_le_two_pow⟩⟩ := by
  simp [getCSEPairs, getCSEPairsAux]

/-- Layer-step recurrence for `getCSEPairs`: for `lay + 1 ≤ t`, `X_lay` is the union of the images
of `X_{lay + 1}` under `csePairStepLeft` and `csePairStepRight`. -/
theorem getCSEPairs_succ (t h : ℕ) (Zhat : Finset (Fin h → ZMod 2))
    {lay : ℕ} (hlay : lay + 1 ≤ t) :
    getCSEPairs t h Zhat ⟨lay, Nat.lt_succ_of_le (Nat.le_of_succ_le hlay)⟩ =
      ((getCSEPairs t h Zhat ⟨lay + 1, Nat.lt_succ_of_le hlay⟩).image
        (csePairStepLeft t h lay hlay)) ∪
      ((getCSEPairs t h Zhat ⟨lay + 1, Nat.lt_succ_of_le hlay⟩).image
        (csePairStepRight t h lay hlay)) := by
  rw [getCSEPairs, getCSEPairsAux_congr_k t h Zhat (show t - lay = (t - (lay + 1)) + 1 by omega)
    lay _ (by omega)]
  rfl

private lemma mem_getCSEPairsAux_iff {t h : ℕ} (hh : h ≤ 2 ^ t)
    (Zhat : Finset (Fin h → ZMod 2)) (k lay : ℕ) (hk : lay + k = t) (p : CSEPair t h lay) :
    p ∈ getCSEPairsAux t h Zhat k lay hk ↔
      ∃ v ∈ Zhat,
        p.partialVec =
          csePartialSum t lay (h / 2 ^ (t - lay)) (padWord t h v) p.strideOffset := by
  induction k generalizing lay with
  | zero =>
    obtain rfl : t = lay := hk.symm
    simp only [getCSEPairsAux, ↓reduceDIte, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v, hv, funext fun i ↦ ?_⟩
      exact (csePartialSum_padWord_top hh v ⟨0, Nat.one_le_two_pow⟩ i).symm
    · rintro ⟨v, hv, hpv⟩
      refine ⟨v, hv, ?_⟩
      refine CSEPair.ext (funext fun i ↦ ?_) (Fin.ext ?_)
      · rw [hpv]
        exact (csePartialSum_padWord_top hh v p.strideOffset i).symm
      · set s := p.strideOffset.1
        have hβ : s < 2 ^ (t - t) := p.strideOffset.isLt
        rw [Nat.sub_self, pow_zero] at hβ
        exact show 0 = s by omega
  | succ k ih =>
    have hlay : lay + 1 ≤ t := by omega
    let prev := getCSEPairsAux t h Zhat k (lay + 1) (by omega)
    change p ∈ (prev.image (csePairStepLeft t h lay hlay)) ∪
        (prev.image (csePairStepRight t h lay hlay)) ↔ _
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · obtain ⟨v, hv, hqv⟩ := (ih (lay + 1) (by omega) q).mp hq
        refine ⟨v, hv, funext fun m ↦ ?_⟩
        change q.partialVec ⟨2 * m.1, _⟩ + q.partialVec ⟨2 * m.1 + 1, _⟩ = _
        rw [hqv]
        exact csePartialSum_even_add_odd hlay (h / 2 ^ (t - (lay + 1))) (padWord t h v)
          q.strideOffset ⟨m.1, cseDivTwo_lt hlay m⟩
      · obtain ⟨v, hv, hqv⟩ := (ih (lay + 1) (by omega) q).mp hq
        refine ⟨v, hv, funext fun m ↦ ?_⟩
        change q.partialVec ⟨2 * m.1 + 1, _⟩ = _
        rw [hqv]
        exact csePartialSum_odd hlay (h / 2 ^ (t - (lay + 1))) (padWord t h v)
          q.strideOffset ⟨m.1, cseDivTwo_lt hlay m⟩
    · rintro ⟨v, hv, hpv⟩
      set M := 2 ^ (t - (lay + 1))
      by_cases hβ : p.strideOffset.1 < M
      · left
        let β' : Fin M := ⟨p.strideOffset.1, hβ⟩
        let q : CSEPair t h (lay + 1) :=
          ⟨csePartialSum t (lay + 1) (h / M) (padWord t h v) β', β'⟩
        refine ⟨q, (ih (lay + 1) (by omega) q).mpr ⟨v, hv, rfl⟩, ?_⟩
        refine CSEPair.ext (funext fun m ↦ ?_) (Fin.ext rfl)
        change q.partialVec ⟨2 * m.1, _⟩ + q.partialVec ⟨2 * m.1 + 1, _⟩ = p.partialVec m
        rw [hpv]
        exact csePartialSum_even_add_odd hlay (h / M) (padWord t h v) β'
          ⟨m.1, cseDivTwo_lt hlay m⟩
      · right
        have hβ_lt : p.strideOffset.1 - M < M := by
          set s := p.strideOffset.1
          have hst : s < 2 ^ (t - lay) := p.strideOffset.isLt
          have hexp : t - lay = (t - (lay + 1)) + 1 := by omega
          rw [hexp, pow_succ] at hst
          omega
        let β' : Fin M := ⟨p.strideOffset.1 - M, hβ_lt⟩
        let q : CSEPair t h (lay + 1) :=
          ⟨csePartialSum t (lay + 1) (h / M) (padWord t h v) β', β'⟩
        refine ⟨q, (ih (lay + 1) (by omega) q).mpr ⟨v, hv, rfl⟩, ?_⟩
        refine CSEPair.ext (funext fun m ↦ ?_) (Fin.ext ?_)
        · change q.partialVec ⟨2 * m.1 + 1, _⟩ = p.partialVec m
          rw [hpv]
          have hadd : β'.1 + M = p.strideOffset.1 := by
            change (p.strideOffset.1 - M) + M = p.strideOffset.1
            omega
          have hcongr : (⟨β'.1 + M, cseOffsetAdd_lt hlay β'⟩ : Fin (2 ^ (t - lay))) =
              p.strideOffset := Fin.ext hadd
          rw [← hcongr]
          exact csePartialSum_odd hlay (h / M) (padWord t h v) β' ⟨m.1, cseDivTwo_lt hlay m⟩
        · change (p.strideOffset.1 - M) + M = p.strideOffset.1
          omega

/-- Exact characterization of the CSE pair set `getCSEPairs t h Zhat lay` for `h ≤ 2 ^ t`:
a pair `p` belongs to `getCSEPairs t h Zhat lay` if and only if there exists `v ∈ Zhat` whose
`csePartialSum` at layer `lay` and offset `p.strideOffset` equals `p.partialVec`. -/
theorem mem_getCSEPairs_iff {t h : ℕ} (hh : h ≤ 2 ^ t)
    (Zhat : Finset (Fin h → ZMod 2)) (lay : Fin (t + 1)) (p : CSEPair t h lay.1) :
    p ∈ getCSEPairs t h Zhat lay ↔
      ∃ v ∈ Zhat,
        p.partialVec =
          csePartialSum t lay.1 (h / 2 ^ (t - lay.1)) (padWord t h v) p.strideOffset := by
  rw [getCSEPairs]
  exact mem_getCSEPairsAux_iff hh Zhat (t - lay.1) lay.1
    (Nat.add_sub_of_le (Nat.lt_succ_iff.mp lay.isLt)) p

private lemma cseOddLastIdx_lt {I : ℕ} (hI : ¬ I % 2 = 0) : I - 1 < I := by omega

private noncomputable def computeCSEArrayAux (t h : ℕ) (Zhat : Finset (Fin h → ZMod 2))
    (y : Fin (2 ^ t) → ℝ) : (lay : ℕ) → lay ≤ t → CSEPair t h lay → ℝ
  | 0, _, p =>
    if p ∈ getCSEPairs t h Zhat ⟨0, Nat.zero_lt_succ t⟩ then
      y ⟨p.strideOffset.1, cseZeroIdx_lt p.strideOffset⟩
    else 0
  | lay + 1, hlay, p =>
    if p ∈ getCSEPairs t h Zhat ⟨lay + 1, Nat.lt_succ_of_le hlay⟩ then
      let I := h / 2 ^ (t - (lay + 1))
      let a := computeCSEArrayAux t h Zhat y lay (Nat.le_of_succ_le hlay)
        (csePairStepLeft t h lay hlay p)
      let b := computeCSEArrayAux t h Zhat y lay (Nat.le_of_succ_le hlay)
        (csePairStepRight t h lay hlay p)
      if hI : I % 2 = 0 then arikanMinSumQ a b
      else arikanCheckNodeP a b (p.partialVec ⟨I - 1, cseOddLastIdx_lt hI⟩)
    else 0

/-- Bottom-up evaluation of intermediate LLRs across layers `lay = 0, ..., t` indexed by the
CSE pairs in `getCSEPairs t h Zhat lay`. -/
noncomputable def computeCSEArray (t h : ℕ) (Zhat : Finset (Fin h → ZMod 2))
    (y : Fin (2 ^ t) → ℝ) (lay : Fin (t + 1)) (p : CSEPair t h lay.1) : ℝ :=
  computeCSEArrayAux t h Zhat y lay.1 (Nat.lt_succ_iff.mp lay.isLt) p

private lemma computeCSEArrayAux_eq_cseLLR {t h : ℕ} (hh : h ≤ 2 ^ t)
    (Zhat : Finset (Fin h → ZMod 2)) (y : Fin (2 ^ t) → ℝ)
    (lay : ℕ) (hlay : lay ≤ t) {v : Fin h → ZMod 2} (hv : v ∈ Zhat)
    (β : Fin (2 ^ (t - lay))) :
    computeCSEArrayAux t h Zhat y lay hlay
        ⟨csePartialSum t lay (h / 2 ^ (t - lay)) (padWord t h v) β, β⟩ =
      cseLLR t lay (h / 2 ^ (t - lay)) (padWord t h v) y β := by
  induction lay with
  | zero =>
    let p₀ : CSEPair t h 0 := ⟨csePartialSum t 0 (h / 2 ^ (t - 0)) (padWord t h v) β, β⟩
    have hp₀ : p₀ ∈ getCSEPairs t h Zhat ⟨0, Nat.zero_lt_succ t⟩ :=
      (mem_getCSEPairs_iff hh Zhat ⟨0, Nat.zero_lt_succ t⟩ p₀).mpr ⟨v, hv, rfl⟩
    change (if p₀ ∈ getCSEPairs t h Zhat ⟨0, Nat.zero_lt_succ t⟩ then
      y ⟨p₀.strideOffset.1, cseZeroIdx_lt p₀.strideOffset⟩ else 0) = _
    split_ifs
    exact (cseLLR_zero t (h / 2 ^ (t - 0)) (padWord t h v) y β).symm
  | succ lay ih =>
    let I := h / 2 ^ (t - (lay + 1))
    let p : CSEPair t h (lay + 1) := ⟨csePartialSum t (lay + 1) I (padWord t h v) β, β⟩
    have hp : p ∈ getCSEPairs t h Zhat ⟨lay + 1, Nat.lt_succ_of_le hlay⟩ :=
      (mem_getCSEPairs_iff hh Zhat ⟨lay + 1, Nat.lt_succ_of_le hlay⟩ p).mpr ⟨v, hv, rfl⟩
    have hdiv : h / 2 ^ (t - lay) = I / 2 := by
      have hexp : t - lay = (t - (lay + 1)) + 1 := by omega
      rw [hexp, pow_succ, ← Nat.div_div_eq_div_mul]
    have hstepL : csePairStepLeft t h lay hlay p =
        ⟨csePartialSum t lay (h / 2 ^ (t - lay)) (padWord t h v) ⟨β.1, cseOffset_lt hlay β⟩,
          ⟨β.1, cseOffset_lt hlay β⟩⟩ := by
      refine CSEPair.ext (funext fun k ↦ ?_) (Fin.ext rfl)
      change p.partialVec ⟨2 * k.1, _⟩ + p.partialVec ⟨2 * k.1 + 1, _⟩ = _
      exact csePartialSum_even_add_odd hlay I (padWord t h v) β ⟨k.1, cseDivTwo_lt hlay k⟩
    have hstepR : csePairStepRight t h lay hlay p =
        ⟨csePartialSum t lay (h / 2 ^ (t - lay)) (padWord t h v)
            ⟨β.1 + 2 ^ (t - (lay + 1)), cseOffsetAdd_lt hlay β⟩,
          ⟨β.1 + 2 ^ (t - (lay + 1)), cseOffsetAdd_lt hlay β⟩⟩ := by
      refine CSEPair.ext (funext fun k ↦ ?_) (Fin.ext rfl)
      change p.partialVec ⟨2 * k.1 + 1, _⟩ = _
      exact csePartialSum_odd hlay I (padWord t h v) β ⟨k.1, cseDivTwo_lt hlay k⟩
    have ha : computeCSEArrayAux t h Zhat y lay (Nat.le_of_succ_le hlay)
        (csePairStepLeft t h lay hlay p) =
        cseLLR t lay (I / 2) (padWord t h v) y ⟨β.1, cseOffset_lt hlay β⟩ := by
      rw [hstepL, ih (Nat.le_of_succ_le hlay) ⟨β.1, cseOffset_lt hlay β⟩]
      exact cseLLR_congr_j hdiv (padWord t h v) y ⟨β.1, cseOffset_lt hlay β⟩
    have hb : computeCSEArrayAux t h Zhat y lay (Nat.le_of_succ_le hlay)
        (csePairStepRight t h lay hlay p) =
        cseLLR t lay (I / 2) (padWord t h v) y
          ⟨β.1 + 2 ^ (t - (lay + 1)), cseOffsetAdd_lt hlay β⟩ := by
      rw [hstepR, ih (Nat.le_of_succ_le hlay)
        ⟨β.1 + 2 ^ (t - (lay + 1)), cseOffsetAdd_lt hlay β⟩]
      exact cseLLR_congr_j hdiv (padWord t h v) y
        ⟨β.1 + 2 ^ (t - (lay + 1)), cseOffsetAdd_lt hlay β⟩
    change (if p ∈ getCSEPairs t h Zhat ⟨lay + 1, Nat.lt_succ_of_le hlay⟩ then
      if hI : I % 2 = 0 then
        arikanMinSumQ
          (computeCSEArrayAux t h Zhat y lay (Nat.le_of_succ_le hlay)
            (csePairStepLeft t h lay hlay p))
          (computeCSEArrayAux t h Zhat y lay (Nat.le_of_succ_le hlay)
            (csePairStepRight t h lay hlay p))
      else
        arikanCheckNodeP
          (computeCSEArrayAux t h Zhat y lay (Nat.le_of_succ_le hlay)
            (csePairStepLeft t h lay hlay p))
          (computeCSEArrayAux t h Zhat y lay (Nat.le_of_succ_le hlay)
            (csePairStepRight t h lay hlay p))
          (p.partialVec ⟨I - 1, cseOddLastIdx_lt hI⟩)
      else 0) = _
    by_cases hI : I % 2 = 0
    · simp only [hp, ↓reduceIte, hI, ↓reduceDIte, ha, hb]
      have hI2 : I = 2 * (I / 2) := by omega
      rw [cseLLR_congr_j hI2 (padWord t h v) y β, cseLLR_succ_even hlay (I / 2) (padWord t h v) y β]
    · simp only [hp, ↓reduceIte, hI, ↓reduceDIte, ha, hb]
      have hI2 : I = 2 * (I / 2) + 1 := by omega
      rw [cseLLR_congr_j hI2 (padWord t h v) y β, cseLLR_succ_odd hlay (I / 2) (padWord t h v) y β]
      congr 1
      have hlast : (⟨(⟨I - 1, cseOddLastIdx_lt hI⟩ : Fin I).1,
          Nat.lt_of_lt_of_eq (cseOddLastIdx_lt hI) hI2⟩ : Fin (2 * (I / 2) + 1)) =
          ⟨2 * (I / 2), Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
      change csePartialSum t (lay + 1) I (padWord t h v) β ⟨I - 1, cseOddLastIdx_lt hI⟩ =
        csePartialSum t (lay + 1) (2 * (I / 2) + 1) (padWord t h v) β
          ⟨2 * (I / 2), Nat.lt_succ_self _⟩
      rw [csePartialSum_congr_j hI2 (padWord t h v) β ⟨I - 1, cseOddLastIdx_lt hI⟩, hlast]

/-- Main CSE correctness theorem: for any `h ≤ 2 ^ t`, `v ∈ Zhat`, layer `lay : Fin (t + 1)`, and
stride offset `β : Fin (2 ^ (t - lay.1))`, `computeCSEArray` evaluates the CSE pair
`(C_lay^{(I)}[β], β)` to the exact intermediate LLR `cseLLR t lay.1 (h / 2 ^ (t - lay.1))`
of the zero-padded word `padWord t h v`. -/
theorem computeCSEArray_eq_cseLLR {t h : ℕ} (hh : h ≤ 2 ^ t)
    (Zhat : Finset (Fin h → ZMod 2)) (y : Fin (2 ^ t) → ℝ)
    (lay : Fin (t + 1)) {v : Fin h → ZMod 2} (hv : v ∈ Zhat)
    (β : Fin (2 ^ (t - lay.1))) :
    computeCSEArray t h Zhat y lay
        ⟨csePartialSum t lay.1 (h / 2 ^ (t - lay.1)) (padWord t h v) β, β⟩ =
      cseLLR t lay.1 (h / 2 ^ (t - lay.1)) (padWord t h v) y β := by
  rw [computeCSEArray]
  exact computeCSEArrayAux_eq_cseLLR hh Zhat y lay.1 (Nat.lt_succ_iff.mp lay.isLt) hv β

private lemma arikanLLR_congr_j {t j₁ j₂ : ℕ} (hj : j₁ = j₂)
    (v₁ : Fin j₁ → ZMod 2) (v₂ : Fin j₂ → ZMod 2)
    (hv : ∀ i : Fin j₁, v₁ i = v₂ ⟨i.1, Nat.lt_of_lt_of_eq i.isLt hj⟩)
    (y : Fin (2 ^ t) → ℝ) :
    arikanLLR t j₁ v₁ y = arikanLLR t j₂ v₂ y := by
  subst hj
  congr 1
  exact funext hv

/-- Top-layer CSE evaluation theorem: at `lay = t` (`β = 0`), `computeCSEArray` evaluated on
`(v, 0)` for any `v ∈ Zhat` (`h ≤ 2 ^ t`) equals `arikanLLR t h v y`. -/
theorem computeCSEArray_top_eq_arikanLLR {t h : ℕ} (hh : h ≤ 2 ^ t)
    (Zhat : Finset (Fin h → ZMod 2)) (y : Fin (2 ^ t) → ℝ)
    {v : Fin h → ZMod 2} (hv : v ∈ Zhat) :
    computeCSEArray t h Zhat y ⟨t, Nat.lt_succ_self t⟩
        ⟨fun i ↦ v ⟨i.1, by exact cseTopIdx_lt i⟩, ⟨0, Nat.one_le_two_pow⟩⟩ =
      arikanLLR t h v y := by
  have hpair : (⟨fun i ↦ v ⟨i.1, cseTopIdx_lt i⟩, ⟨0, Nat.one_le_two_pow⟩⟩ : CSEPair t h t) =
      ⟨csePartialSum t t (h / 2 ^ (t - t)) (padWord t h v) 0, 0⟩ := by
    refine CSEPair.ext (funext fun i ↦ ?_) rfl
    exact (csePartialSum_padWord_top hh v 0 i).symm
  rw [hpair, computeCSEArray_eq_cseLLR hh Zhat y ⟨t, Nat.lt_succ_self t⟩ hv 0]
  have hj : h / 2 ^ (t - t) ≤ 2 ^ t := by
    rw [Nat.sub_self, pow_zero, Nat.div_one]
    exact hh
  rw [cseLLR_top t (h / 2 ^ (t - t)) hj (padWord t h v) y]
  have hdiv : h / 2 ^ (t - t) = h := by rw [Nat.sub_self, pow_zero, Nat.div_one]
  exact arikanLLR_congr_j hdiv _ v (fun i ↦ padWord_of_lt v _ _) y

private lemma arikanMinSumQ_two_two : arikanMinSumQ 2 2 = 2 := by
  rw [arikanMinSumQ_def, Real.sign_of_pos (by norm_num)]
  norm_num

/-- Concrete counterexample at `t = 4`, `h = 9`, `lay = 4`, `I = 9` showing why Algorithm 2's
literal odd-phase index `\bar v_I` is out of bounds on `Fin I → ZMod 2` (`¬ I < I`), whereas
`I - 1 = 8 < 9` is in bounds and yields the true check-node LLR (`0 ≠ 4` when `v_8 = 1`, `v_9 = 0`,
and `y = 1`). -/
theorem computeCSEArray_index_I_counterexample :
    let t := 4
    let h := 9
    let lay := 4
    let I := h / 2 ^ (t - lay)
    let v : Fin (2 ^ t) → ZMod 2 := fun k ↦ if k.1 = 8 then 1 else 0
    let y : Fin (2 ^ t) → ℝ := fun _ ↦ 1
    I = 9 ∧ ¬ I < I ∧ I - 1 < I ∧
      cseLLR t lay I v y 0 = 0 ∧
      arikanCheckNodeP
        (cseLLR t (lay - 1) (I / 2) v y ⟨0, by decide⟩)
        (cseLLR t (lay - 1) (I / 2) v y ⟨0 + 2 ^ (t - lay), by decide⟩)
        (v ⟨I, by decide⟩) = 4 := by
  intro t h lay I v y
  dsimp only [I, lay, h, t]
  have h3 : ∀ β : Fin (2 ^ (4 - 3)), cseLLR 4 3 4 v y β = 2 := by
    intro β
    have h3e : cseLLR 4 3 4 v y β =
        arikanMinSumQ (cseLLR 4 2 2 v y ⟨β.1, by omega⟩)
          (cseLLR 4 2 2 v y ⟨β.1 + 2, by omega⟩) :=
      cseLLR_succ_even (show 2 + 1 ≤ 4 by decide) 2 v y β
    have h2 : ∀ γ : Fin (2 ^ (4 - 2)), cseLLR 4 2 2 v y γ = 2 := by
      intro γ
      have h2e : cseLLR 4 2 2 v y γ =
          arikanMinSumQ (cseLLR 4 1 1 v y ⟨γ.1, by omega⟩)
            (cseLLR 4 1 1 v y ⟨γ.1 + 4, by omega⟩) :=
        cseLLR_succ_even (show 1 + 1 ≤ 4 by decide) 1 v y γ
      have h1 : ∀ δ : Fin (2 ^ (4 - 1)), cseLLR 4 1 1 v y δ = 2 := by
        intro δ
        have h1o : cseLLR 4 1 1 v y δ =
            arikanCheckNodeP (cseLLR 4 0 0 v y ⟨δ.1, by omega⟩)
              (cseLLR 4 0 0 v y ⟨δ.1 + 8, by omega⟩)
              (csePartialSum 4 1 1 v δ ⟨0, by decide⟩) :=
          cseLLR_succ_odd (show 0 + 1 ≤ 4 by decide) 0 v y δ
        have hps1 : csePartialSum 4 1 1 v δ ⟨0, by decide⟩ = 0 := by
          rw [csePartialSum_apply (by decide) (by decide)]
          have hv0 : (fun k : Fin (2 ^ (4 - 1)) ↦
              v ⟨2 ^ (4 - 1) * 0 + k.1, by
                have hk : k.1 < 2 ^ (4 - 1) := k.isLt
                have hpow3 : 2 ^ (4 - 1) = 8 := rfl
                have hpow4 : 2 ^ t = 16 := rfl
                omega⟩) = 0 := by
            ext k
            have hlt8 : k.1 < 8 := Nat.lt_of_lt_of_eq k.isLt (by decide : 2 ^ (4 - 1) = 8)
            have hk8' : k.1 ≠ 8 := by omega
            simp [v, hk8']
          rw [hv0, Matrix.zero_vecMul, Pi.zero_apply]
        rw [h1o, cseLLR_zero, cseLLR_zero, hps1]
        simp [y]
        norm_num
      rw [h2e, h1, h1, arikanMinSumQ_two_two]
    rw [h3e, h2, h2, arikanMinSumQ_two_two]
  refine ⟨rfl, by decide, by decide, ?_, ?_⟩
  · have h4 : cseLLR 4 4 9 v y 0 =
        arikanCheckNodeP (cseLLR 4 3 4 v y ⟨0, by decide⟩) (cseLLR 4 3 4 v y ⟨1, by decide⟩)
          (csePartialSum 4 4 9 v 0 ⟨8, by decide⟩) :=
      cseLLR_succ_odd (show 3 + 1 ≤ 4 by decide) 4 v y 0
    have hps4 : csePartialSum 4 4 9 v 0 ⟨8, by decide⟩ = 1 := by
      rw [csePartialSum_top (by decide)]
      simp [v]
    have hI9 : 9 / 2 ^ (4 - 4) = 9 := rfl
    rw [cseLLR_congr_j hI9 v y 0, h4, h3, h3, hps4]
    simp
  · have hv9 : v ⟨9 / 2 ^ (4 - 4), by decide⟩ = 0 := by simp [v]
    have h30 : cseLLR 4 (4 - 1) (9 / 2 ^ (4 - 4) / 2) v y ⟨0, by decide⟩ =
        cseLLR 4 3 4 v y ⟨0, by decide⟩ := rfl
    have h31 : cseLLR 4 (4 - 1) (9 / 2 ^ (4 - 4) / 2) v y ⟨0 + 2 ^ (4 - 4), by decide⟩ =
        cseLLR 4 3 4 v y ⟨1, by decide⟩ := rfl
    rw [h30, h31, hv9, h3, h3]
    simp
    norm_num

/-! ### 3. Cross-Phase Reuse and Complexity Upper Bounds -/

/-- The $2$-adic valuation $\psi(n)$: the largest exponent $s$ such that $2^s \mid n$ (with
$\psi(0) = 0$). -/
@[expose]
def twoAdicVal : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then twoAdicVal ((n + 1) / 2) + 1 else 0
termination_by n => n

private lemma twoAdicVal_aux (n : ℕ) :
    2 ^ twoAdicVal n ∣ n ∧ (n ≠ 0 → ¬ 2 ^ (twoAdicVal n + 1) ∣ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp [twoAdicVal]
    · rw [twoAdicVal]
      by_cases heven : (n + 1) % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
        have hne : (n + 1) / 2 ≠ 0 := by omega
        obtain ⟨hdvd, hndvd⟩ := ih ((n + 1) / 2) hlt
        have hmul : 2 * ((n + 1) / 2) = n + 1 := by omega
        refine ⟨?_, fun _ hcontra ↦ hndvd hne ?_⟩
        · rw [pow_succ']
          conv_rhs => rw [← hmul]
          exact Nat.mul_dvd_mul_left 2 hdvd
        · rw [pow_succ'] at hcontra
          conv_rhs at hcontra => rw [← hmul]
          exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hcontra
      · simp only [heven, ↓reduceIte, pow_zero, one_dvd, zero_add, pow_one, true_and]
        intro _ hdvd
        exact heven (Nat.mod_eq_zero_of_dvd hdvd)

/-- `2 ^ twoAdicVal n` divides `n` for all `n : ℕ`. -/
theorem two_pow_twoAdicVal_dvd (n : ℕ) : 2 ^ twoAdicVal n ∣ n :=
  (twoAdicVal_aux n).1

/-- For `n ≠ 0`, `2 ^ (twoAdicVal n + 1)` does not divide `n`. -/
theorem not_two_pow_succ_twoAdicVal_dvd {n : ℕ} (hn : n ≠ 0) :
    ¬ 2 ^ (twoAdicVal n + 1) ∣ n :=
  (twoAdicVal_aux n).2 hn

/-- Block-count invariance across adjacent internal phases `h` and `h + 1` below layer
`t - twoAdicVal (h + 1)`: `(h + 1) / 2 ^ (t - lay) = h / 2 ^ (t - lay)`. -/
theorem div_two_pow_eq_of_lt_twoAdicVal {t h lay : ℕ} (hlay : lay < t - twoAdicVal (h + 1)) :
    (h + 1) / 2 ^ (t - lay) = h / 2 ^ (t - lay) := by
  set m := t - lay
  have hm : twoAdicVal (h + 1) < m := by omega
  have hdvd : 2 ^ (twoAdicVal (h + 1) + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
  have hnot : ¬ 2 ^ m ∣ h + 1 := fun hdiv ↦
    not_two_pow_succ_twoAdicVal_dvd (Nat.succ_ne_zero h) (dvd_trans hdvd hdiv)
  have hmod_ne : (h + 1) % 2 ^ m ≠ 0 := fun h0 ↦ hnot (Nat.dvd_of_mod_eq_zero h0)
  have hpos : 0 < 2 ^ m := Nat.one_le_two_pow
  have hmod_lt : (h + 1) % 2 ^ m < 2 ^ m := Nat.mod_lt (h + 1) hpos
  have hdivmod : 2 ^ m * ((h + 1) / 2 ^ m) + (h + 1) % 2 ^ m = h + 1 :=
    Nat.div_add_mod (h + 1) (2 ^ m)
  set r := (h + 1) % 2 ^ m
  set q := (h + 1) / 2 ^ m
  set d := 2 ^ m
  have heq : h = (r - 1) + d * q := by omega
  have hr_lt : r - 1 < d := by omega
  rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr_lt, zero_add]

private lemma padWord_succ_eq_of_lt {t h : ℕ} (v : Fin h → ZMod 2)
    (v' : Fin (h + 1) → ZMod 2) (hv : ∀ i : Fin h, v' i.castSucc = v i)
    (k : Fin (2 ^ t)) (hk : k.1 < h) :
    padWord t h v k = padWord t (h + 1) v' k := by
  rw [padWord_of_lt v k hk, padWord_of_lt v' k (Nat.lt_succ_of_lt hk)]
  exact (hv ⟨k.1, hk⟩).symm

/-- Successive-cancellation intermediate LLR reuse across adjacent internal phases `h` and `h + 1`:
for any layer `lay < t - twoAdicVal (h + 1)` and any prefix `v' : Fin (h + 1) → ZMod 2` extending
`v : Fin h → ZMod 2`, the block index `(h + 1) / 2 ^ (t - lay) = h / 2 ^ (t - lay)` is unchanged
and `cseLLR` coincides for every stride offset `β`. -/
theorem arikanLLR_eq_of_lt_sub_twoAdicVal {t h lay : ℕ} (hh : h + 1 ≤ 2 ^ t)
    (hlay : lay < t - twoAdicVal (h + 1)) (v : Fin h → ZMod 2)
    (v' : Fin (h + 1) → ZMod 2) (hv : ∀ i : Fin h, v' i.castSucc = v i)
    (y : Fin (2 ^ t) → ℝ) (β : Fin (2 ^ (t - lay))) :
    cseLLR t lay (h / 2 ^ (t - lay)) (padWord t h v) y β =
      cseLLR t lay ((h + 1) / 2 ^ (t - lay)) (padWord t (h + 1) v') y β := by
  have hdiv : (h + 1) / 2 ^ (t - lay) = h / 2 ^ (t - lay) :=
    div_two_pow_eq_of_lt_twoAdicVal hlay
  rw [cseLLR_congr_j hdiv (padWord t (h + 1) v') y β]
  exact cseLLR_congr_prefix (by omega) (by omega) le_rfl (padWord t h v) (padWord t (h + 1) v')
    (padWord_succ_eq_of_lt v v' hv) y β

/-- Equivalence between `CSEPair t h₁ lay` and `CSEPair t h₂ lay` whenever
`h₁ / 2 ^ (t - lay) = h₂ / 2 ^ (t - lay)`. -/
def csePairCongr {t h₁ h₂ lay : ℕ} (hh : h₁ / 2 ^ (t - lay) = h₂ / 2 ^ (t - lay)) :
    CSEPair t h₁ lay ≃ CSEPair t h₂ lay where
  toFun p := ⟨fun k ↦ p.partialVec ⟨k.1, Nat.lt_of_lt_of_eq k.isLt hh.symm⟩, p.strideOffset⟩
  invFun q := ⟨fun k ↦ q.partialVec ⟨k.1, Nat.lt_of_lt_of_eq k.isLt hh⟩, q.strideOffset⟩
  left_inv p := by ext <;> rfl
  right_inv q := by ext <;> rfl

private lemma csePairCongr_csePartialSum_padWord {t h : ℕ} (hh : h + 1 ≤ 2 ^ t)
    (lay : Fin (t + 1)) (hlay : lay.1 < t - twoAdicVal (h + 1))
    (v' : Fin (h + 1) → ZMod 2) (β : Fin (2 ^ (t - lay.1))) :
    csePairCongr (div_two_pow_eq_of_lt_twoAdicVal hlay)
      ⟨csePartialSum t lay.1 ((h + 1) / 2 ^ (t - lay.1)) (padWord t (h + 1) v') β, β⟩ =
    ⟨csePartialSum t lay.1 (h / 2 ^ (t - lay.1))
      (padWord t h (fun i ↦ v' i.castSucc)) β, β⟩ := by
  have hdiv : (h + 1) / 2 ^ (t - lay.1) = h / 2 ^ (t - lay.1) :=
    div_two_pow_eq_of_lt_twoAdicVal hlay
  refine CSEPair.ext (funext fun k ↦ ?_) rfl
  have hcongr := csePartialSum_congr_prefix (by omega : lay.1 ≤ t) (by omega : h ≤ 2 ^ t)
    le_rfl (padWord t (h + 1) v') (padWord t h (fun i ↦ v' i.castSucc))
    (fun m hm ↦ (padWord_succ_eq_of_lt (fun i ↦ v' i.castSucc) v' (fun _ ↦ rfl) m hm).symm) β
  have hk' : k.1 < (h + 1) / 2 ^ (t - lay.1) := Nat.lt_of_lt_of_eq k.isLt hdiv.symm
  change csePartialSum t lay.1 ((h + 1) / 2 ^ (t - lay.1)) (padWord t (h + 1) v') β
      ⟨k.1, hk'⟩ = _
  rw [csePartialSum_congr_j hdiv (padWord t (h + 1) v') β ⟨k.1, hk'⟩]
  exact congrFun hcongr ⟨k.1, k.isLt⟩

private lemma csePairCongr_symm_csePartialSum_padWord {t h : ℕ} (hh : h + 1 ≤ 2 ^ t)
    (lay : Fin (t + 1)) (hlay : lay.1 < t - twoAdicVal (h + 1))
    (v' : Fin (h + 1) → ZMod 2) (β : Fin (2 ^ (t - lay.1))) :
    (csePairCongr (div_two_pow_eq_of_lt_twoAdicVal hlay)).symm
      ⟨csePartialSum t lay.1 (h / 2 ^ (t - lay.1))
        (padWord t h (fun i ↦ v' i.castSucc)) β, β⟩ =
    ⟨csePartialSum t lay.1 ((h + 1) / 2 ^ (t - lay.1)) (padWord t (h + 1) v') β, β⟩ :=
  (csePairCongr _).symm_apply_eq.mpr (csePairCongr_csePartialSum_padWord hh lay hlay v' β).symm

/-- General non-increasing window inclusion (`CSE.tex:170`): whenever `Zhat'` at phase `h + 1`
projects into `Zhat` at phase `h` (`Zhat'|_{[h]} ⊆ Zhat`), every CSE pair at layer
`lay < t - twoAdicVal (h + 1)` in `getCSEPairs t (h + 1) Zhat' lay` maps into
`getCSEPairs t h Zhat lay` under `csePairCongr`. -/
theorem getCSEPairs_subset_of_window_nonincreasing {t h : ℕ} (hh : h + 1 ≤ 2 ^ t)
    (Zhat : Finset (Fin h → ZMod 2)) (Zhat' : Finset (Fin (h + 1) → ZMod 2))
    (hsub : Zhat'.image (fun v' i ↦ v' i.castSucc) ⊆ Zhat)
    (lay : Fin (t + 1)) (hlay : lay.1 < t - twoAdicVal (h + 1)) :
    (getCSEPairs t (h + 1) Zhat' lay).map
        (csePairCongr (div_two_pow_eq_of_lt_twoAdicVal hlay)).toEmbedding ⊆
      getCSEPairs t h Zhat lay := by
  intro q hq
  obtain ⟨⟨pv, β⟩, hp, rfl⟩ := Finset.mem_map.mp hq
  obtain ⟨v', hv', hpv⟩ := (mem_getCSEPairs_iff hh Zhat' lay ⟨pv, β⟩).mp hp
  dsimp only at hpv
  subst hpv
  rw [Equiv.toEmbedding_apply, csePairCongr_csePartialSum_padWord hh lay hlay v' β]
  exact (mem_getCSEPairs_iff (by omega : h ≤ 2 ^ t) Zhat lay _).mpr
    ⟨fun i ↦ v' i.castSucc, hsub (Finset.mem_image_of_mem _ hv'), rfl⟩

/-- Reuse of intermediate CSE LLR values across phases `h` and `h + 1` at all layers
`lay < t - twoAdicVal (h + 1)` whenever `Zhat'|_{[h]} ⊆ Zhat`. -/
theorem computeCSEArray_eq_of_window_nonincreasing {t h : ℕ} (hh : h + 1 ≤ 2 ^ t)
    (Zhat : Finset (Fin h → ZMod 2)) (Zhat' : Finset (Fin (h + 1) → ZMod 2))
    (hsub : Zhat'.image (fun v' i ↦ v' i.castSucc) ⊆ Zhat)
    (y : Fin (2 ^ t) → ℝ) (lay : Fin (t + 1)) (hlay : lay.1 < t - twoAdicVal (h + 1))
    {p : CSEPair t (h + 1) lay.1} (hp : p ∈ getCSEPairs t (h + 1) Zhat' lay) :
    computeCSEArray t (h + 1) Zhat' y lay p =
      computeCSEArray t h Zhat y lay
        (csePairCongr (div_two_pow_eq_of_lt_twoAdicVal hlay) p) := by
  obtain ⟨pv, β⟩ := p
  obtain ⟨v', hv', hpv⟩ := (mem_getCSEPairs_iff hh Zhat' lay ⟨pv, β⟩).mp hp
  dsimp only at hpv
  subst hpv
  have hv : (fun i ↦ v' i.castSucc) ∈ Zhat := hsub (Finset.mem_image_of_mem _ hv')
  rw [csePairCongr_csePartialSum_padWord hh lay hlay v' β,
    computeCSEArray_eq_cseLLR hh Zhat' y lay hv' β,
    computeCSEArray_eq_cseLLR (by omega : h ≤ 2 ^ t) Zhat y lay hv β]
  exact (arikanLLR_eq_of_lt_sub_twoAdicVal hh hlay _ v' (fun _ ↦ rfl) y β).symm

/-- When the candidate prefix set `Zhat` at phase `h` embeds into the restriction of `Zhat'` at
phase `h + 1` (increasing decoding window `|\mathcal{D}_\phi| < |\mathcal{D}_{\phi+1}|`), every
CSE pair at layer `lay < t - twoAdicVal (h + 1)` is preserved in `getCSEPairs t (h + 1) Zhat' lay`
(and its LLR value is reused). -/
theorem getCSEPairs_subset_of_window_increasing {t h : ℕ} (hh : h + 1 ≤ 2 ^ t)
    (Zhat : Finset (Fin h → ZMod 2)) (Zhat' : Finset (Fin (h + 1) → ZMod 2))
    (hsub : Zhat ⊆ Zhat'.image (fun v' i ↦ v' i.castSucc))
    (lay : Fin (t + 1)) (hlay : lay.1 < t - twoAdicVal (h + 1)) :
    (getCSEPairs t h Zhat lay).map
        (csePairCongr (div_two_pow_eq_of_lt_twoAdicVal hlay)).symm.toEmbedding ⊆
      getCSEPairs t (h + 1) Zhat' lay := by
  intro p hp
  obtain ⟨⟨qv, β⟩, hq, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨v, hv, hqv⟩ := (mem_getCSEPairs_iff (by omega : h ≤ 2 ^ t) Zhat lay ⟨qv, β⟩).mp hq
  dsimp only at hqv
  obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp (hsub hv)
  subst hqv
  rw [Equiv.toEmbedding_apply, csePairCongr_symm_csePartialSum_padWord hh lay hlay v' β]
  exact (mem_getCSEPairs_iff hh Zhat' lay _).mpr ⟨v', hv', rfl⟩

/-- Reuse of intermediate CSE LLR values across phases `h` and `h + 1` at all layers
`lay < t - twoAdicVal (h + 1)` whenever `Zhat ⊆ Zhat'|_{[h]}`. -/
theorem computeCSEArray_eq_of_window_increasing {t h : ℕ} (hh : h + 1 ≤ 2 ^ t)
    (Zhat : Finset (Fin h → ZMod 2)) (Zhat' : Finset (Fin (h + 1) → ZMod 2))
    (hsub : Zhat ⊆ Zhat'.image (fun v' i ↦ v' i.castSucc))
    (y : Fin (2 ^ t) → ℝ) (lay : Fin (t + 1)) (hlay : lay.1 < t - twoAdicVal (h + 1))
    {q : CSEPair t h lay.1} (hq : q ∈ getCSEPairs t h Zhat lay) :
    computeCSEArray t (h + 1) Zhat' y lay
        ((csePairCongr (div_two_pow_eq_of_lt_twoAdicVal hlay)).symm q) =
      computeCSEArray t h Zhat y lay q := by
  obtain ⟨qv, β⟩ := q
  obtain ⟨v, hv, hqv⟩ := (mem_getCSEPairs_iff (by omega : h ≤ 2 ^ t) Zhat lay ⟨qv, β⟩).mp hq
  dsimp only at hqv
  obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp (hsub hv)
  subst hqv
  rw [csePairCongr_symm_csePartialSum_padWord hh lay hlay v' β,
    computeCSEArray_eq_cseLLR hh Zhat' y lay hv' β,
    computeCSEArray_eq_cseLLR (by omega : h ≤ 2 ^ t) Zhat y lay hv β]
  exact (arikanLLR_eq_of_lt_sub_twoAdicVal hh hlay _ v' (fun _ ↦ rfl) y β).symm

/-- Projection-equality specialization of `getCSEPairs_subset_of_window_nonincreasing`: when the
candidate prefix set `Zhat'` at phase `h + 1` projects onto `Zhat` at phase `h`
(`Zhat'|_{[h]} = Zhat`, non-increasing decoding window
`|\mathcal{D}_{\phi+1}| ≤ |\mathcal{D}_\phi|` with exact equality of projected prefixes), the
CSE pair sets coincide at all layers `lay < t - twoAdicVal (h + 1)` up to `csePairCongr`. -/
theorem getCSEPairs_eq_of_window_nonincreasing {t h : ℕ} (hh : h + 1 ≤ 2 ^ t)
    (Zhat : Finset (Fin h → ZMod 2)) (Zhat' : Finset (Fin (h + 1) → ZMod 2))
    (hproj : Zhat'.image (fun v' i ↦ v' i.castSucc) = Zhat)
    (lay : Fin (t + 1)) (hlay : lay.1 < t - twoAdicVal (h + 1)) :
    (getCSEPairs t (h + 1) Zhat' lay).map
        (csePairCongr (div_two_pow_eq_of_lt_twoAdicVal hlay)).toEmbedding =
      getCSEPairs t h Zhat lay := by
  refine Finset.Subset.antisymm
    (getCSEPairs_subset_of_window_nonincreasing hh Zhat Zhat' hproj.subset lay hlay) ?_
  intro q hq
  refine Finset.mem_map.mpr ⟨_, getCSEPairs_subset_of_window_increasing hh Zhat Zhat'
    hproj.symm.subset lay hlay (Finset.mem_map_of_mem _ hq), ?_⟩
  exact (csePairCongr (div_two_pow_eq_of_lt_twoAdicVal hlay)).apply_symm_apply q

/-- Concrete counterexample refuting the source paper's literal reuse starting layer
`s' = ψ(h + 1)`: at `t = 4`, `h = 7` (`h + 1 = 8`), `ψ(8) = 3`, so layer `lay = 2 < ψ(8)` lies
strictly below `ψ(8)`, yet `(7 + 1) / 2 ^ (4 - 2) = 2 ≠ 1 = 7 / 2 ^ (4 - 2)` and the CSE pair
sets do not match (whereas the repaired bound `lay < t - ψ(8) = 1` holds at `lay = 0`). -/
theorem twoAdicVal_reuse_layer_counterexample :
    let t := 4
    let h := 7
    let lay := 2
    twoAdicVal (h + 1) = 3 ∧ lay < twoAdicVal (h + 1) ∧ ¬ (lay < t - twoAdicVal (h + 1)) ∧
      (h + 1) / 2 ^ (t - lay) ≠ h / 2 ^ (t - lay) ∧
      (h + 1) / 2 ^ (t - 0) = h / 2 ^ (t - 0) := by
  intro t h lay
  have hv8 : twoAdicVal 8 = 3 := by
    rw [twoAdicVal]; simp only [↓reduceIte]
    rw [twoAdicVal]; simp only [↓reduceIte]
    rw [twoAdicVal]; simp only [↓reduceIte]
    rw [twoAdicVal]; decide
  rw [show h + 1 = 8 from rfl, hv8]
  decide

private lemma card_getCSEPairsAux_le (t h : ℕ) (Zhat : Finset (Fin h → ZMod 2))
    (k lay : ℕ) (hk : lay + k = t) :
    (getCSEPairsAux t h Zhat k lay hk).card ≤ Zhat.card * 2 ^ k := by
  induction k generalizing lay with
  | zero =>
    obtain rfl : t = lay := hk.symm
    simp only [getCSEPairsAux, ↓reduceDIte, pow_zero, mul_one]
    exact Finset.card_image_le
  | succ k ih =>
    have hlay : lay + 1 ≤ t := by omega
    let prev := getCSEPairsAux t h Zhat k (lay + 1) (by omega)
    change ((prev.image (csePairStepLeft t h lay hlay)) ∪
        (prev.image (csePairStepRight t h lay hlay))).card ≤ Zhat.card * 2 ^ (k + 1)
    calc
      ((prev.image (csePairStepLeft t h lay hlay)) ∪
          (prev.image (csePairStepRight t h lay hlay))).card
          ≤ (prev.image (csePairStepLeft t h lay hlay)).card +
            (prev.image (csePairStepRight t h lay hlay)).card := Finset.card_union_le _ _
      _ ≤ prev.card + prev.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ Zhat.card * 2 ^ k + Zhat.card * 2 ^ k :=
          Nat.add_le_add (ih (lay + 1) (by omega)) (ih (lay + 1) (by omega))
      _ = Zhat.card * 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- Layer-wise cardinality upper bound `|X_lay| ≤ |Zhat| · 2^{t - lay}` for `getCSEPairs`. -/
theorem card_getCSEPairs_le (t h : ℕ) (Zhat : Finset (Fin h → ZMod 2)) (lay : Fin (t + 1)) :
    (getCSEPairs t h Zhat lay).card ≤ Zhat.card * 2 ^ (t - lay.1) := by
  rw [getCSEPairs]
  exact card_getCSEPairsAux_le t h Zhat (t - lay.1) lay.1
    (Nat.add_sub_of_le (Nat.lt_succ_iff.mp lay.isLt))

private def csePairEquivProd (t h lay : ℕ) :
    CSEPair t h lay ≃ (Fin (h / 2 ^ (t - lay)) → ZMod 2) × Fin (2 ^ (t - lay)) where
  toFun p := (p.partialVec, p.strideOffset)
  invFun x := ⟨x.1, x.2⟩
  left_inv p := by cases p; rfl
  right_inv x := by cases x; rfl

/-- Tightened layer-wise cardinality upper bound
`|X_lay| ≤ min(|Zhat|, 2^{⌊h / 2^{t - lay}⌋}) · 2^{t - lay}`. -/
theorem card_getCSEPairs_le_min (t h : ℕ) (Zhat : Finset (Fin h → ZMod 2))
    (lay : Fin (t + 1)) :
    (getCSEPairs t h Zhat lay).card ≤
      min Zhat.card (2 ^ (h / 2 ^ (t - lay.1))) * 2 ^ (t - lay.1) := by
  have h1 : (getCSEPairs t h Zhat lay).card ≤ Zhat.card * 2 ^ (t - lay.1) :=
    card_getCSEPairs_le t h Zhat lay
  have h2 : (getCSEPairs t h Zhat lay).card ≤
      2 ^ (h / 2 ^ (t - lay.1)) * 2 ^ (t - lay.1) := by
    calc
      (getCSEPairs t h Zhat lay).card ≤ Fintype.card (CSEPair t h lay.1) :=
        Finset.card_le_univ _
      _ = Fintype.card ((Fin (h / 2 ^ (t - lay.1)) → ZMod 2) × Fin (2 ^ (t - lay.1))) :=
          Fintype.card_congr (csePairEquivProd t h lay.1)
      _ = 2 ^ (h / 2 ^ (t - lay.1)) * 2 ^ (t - lay.1) := by
          simp [Fintype.card_pi, ZMod.card]
  rcases le_total Zhat.card (2 ^ (h / 2 ^ (t - lay.1))) with hle | hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

/-- Repaired cumulative CSE complexity upper bound: when `|Zhat| ≤ 2 ^ d` (where
`d = |\mathcal{D}_\phi|`), the total number of CSE pairs across layers `lay' ≤ lay ≤ t` is at most
`2 ^ d · ∑_{lay = lay'}^t 2^{t - lay}` (repairing the linear factor `d` in the source paper). -/
theorem sum_card_getCSEPairs_le {t h d : ℕ} (Zhat : Finset (Fin h → ZMod 2))
    (hcard : Zhat.card ≤ 2 ^ d) (lay' : ℕ) :
    (∑ lay ∈ (Finset.Icc lay' t).attach,
      (getCSEPairs t h Zhat
        ⟨lay.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp lay.2).2⟩).card) ≤
      2 ^ d * ∑ lay ∈ Finset.Icc lay' t, 2 ^ (t - lay) := by
  have hsum : (∑ lay ∈ Finset.Icc lay' t, 2 ^ (t - lay)) =
      ∑ lay ∈ (Finset.Icc lay' t).attach, 2 ^ (t - lay.1) :=
    (Finset.sum_attach (Finset.Icc lay' t) (fun lay ↦ 2 ^ (t - lay))).symm
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun lay _ ↦ ?_
  exact le_trans (card_getCSEPairs_le t h Zhat _) (Nat.mul_le_mul_right _ hcard)

private lemma card_getCSEPairs_singleton {t h : ℕ} (hh : h ≤ 2 ^ t)
    (v : Fin h → ZMod 2) (lay : Fin (t + 1)) :
    (getCSEPairs t h {v} lay).card = 2 ^ (t - lay.1) := by
  have heq : getCSEPairs t h {v} lay =
      (Finset.univ : Finset (Fin (2 ^ (t - lay.1)))).image
        (fun β ↦ ⟨csePartialSum t lay.1 (h / 2 ^ (t - lay.1)) (padWord t h v) β, β⟩) := by
    ext p
    rw [mem_getCSEPairs_iff hh {v} lay p, Finset.mem_image]
    simp only [Finset.mem_singleton, exists_eq_left, Finset.mem_univ, true_and]
    constructor
    · intro hp
      exact ⟨p.strideOffset, CSEPair.ext hp.symm rfl⟩
    · rintro ⟨β, rfl⟩
      rfl
  rw [heq, Finset.card_image_of_injective _ (fun β₁ β₂ hβ ↦ congrArg CSEPair.strideOffset hβ)]
  simp

/-- Concrete counterexample for `d = 0` (`|\mathcal{D}_\phi| = 0`, `|Zhat| = 1 = 2^0`) refuting the
source paper's literal bound `|\mathcal{D}_\phi| · ∑_{lay = lay'}^t 2^{t - lay}`: at `t = 2`,
`h = 1`, `lay' = 1`, the LHS equals `3` (and at `t = 2, h = 4`, `|X_0| = 4`), while the RHS is
`0 * 3 = 0`. -/
theorem cse_complexity_bound_empty_counterexample :
    let t := 2
    let h := 1
    let lay' := 1
    let Zhat : Finset (Fin h → ZMod 2) := {0}
    Zhat.card = 2 ^ 0 ∧
      (getCSEPairs 2 4 ({0} : Finset (Fin 4 → ZMod 2)) ⟨0, by decide⟩).card = 4 ∧
      (∑ lay ∈ (Finset.Icc lay' t).attach,
        (getCSEPairs t h Zhat
          ⟨lay.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp lay.2).2⟩).card) = 3 ∧
      0 * (∑ lay ∈ Finset.Icc lay' t, 2 ^ (t - lay)) = 0 ∧
      ¬ ((∑ lay ∈ (Finset.Icc lay' t).attach,
        (getCSEPairs t h Zhat
          ⟨lay.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp lay.2).2⟩).card) ≤
        0 * ∑ lay ∈ Finset.Icc lay' t, 2 ^ (t - lay)) := by
  intro t h lay' Zhat
  have hx0 : (getCSEPairs 2 4 ({0} : Finset (Fin 4 → ZMod 2)) ⟨0, by decide⟩).card = 4 := by
    rw [card_getCSEPairs_singleton (by decide)]
    decide
  have hsum : (∑ lay ∈ (Finset.Icc lay' t).attach,
      (getCSEPairs t h Zhat
        ⟨lay.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp lay.2).2⟩).card) = 3 := by
    have hcard : ∀ lay : {x // x ∈ Finset.Icc lay' t},
        (getCSEPairs t h Zhat ⟨lay.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp lay.2).2⟩).card =
          2 ^ (t - lay.1) :=
      fun lay ↦ card_getCSEPairs_singleton (by decide) 0 _
    simp_rw [hcard, Finset.sum_attach (Finset.Icc lay' t) (fun lay ↦ 2 ^ (t - lay))]
    decide
  have hrhs : 0 * (∑ lay ∈ Finset.Icc lay' t, 2 ^ (t - lay)) = 0 := by decide
  refine ⟨by decide, hx0, hsum, hrhs, ?_⟩
  rw [hsum, hrhs]
  decide

/-- Concrete counterexample for `t = 4`, `h = 4`, `d = 1` (`|\mathcal{D}_\phi| = 1`,
`|Zhat| = 2 = 2^1`) refuting the source paper's literal bound
`|\mathcal{D}_\phi| · ∑_{lay = lay'}^t 2^{t - lay}`: at `lay' = 1`, the LHS equals `22` while
the RHS equals `1 * 15 = 15`. -/
theorem cse_complexity_bound_one_counterexample :
    let t := 4
    let h := 4
    let lay' := 1
    let v₀ : Fin 4 → ZMod 2 := 0
    let v₁ : Fin 4 → ZMod 2 := fun k ↦ if k.1 = 3 then 1 else 0
    let Zhat : Finset (Fin h → ZMod 2) := {v₀, v₁}
    Zhat.card = 2 ^ 1 ∧
      (∑ lay ∈ (Finset.Icc lay' t).attach,
        (getCSEPairs t h Zhat
          ⟨lay.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp lay.2).2⟩).card) = 22 ∧
      1 * (∑ lay ∈ Finset.Icc lay' t, 2 ^ (t - lay)) = 15 ∧
      ¬ ((∑ lay ∈ (Finset.Icc lay' t).attach,
        (getCSEPairs t h Zhat
          ⟨lay.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp lay.2).2⟩).card) ≤
        1 * ∑ lay ∈ Finset.Icc lay' t, 2 ^ (t - lay)) := by
  intro t h lay' v₀ v₁ Zhat
  have hne : v₀ ≠ v₁ := by
    intro heq
    have h3 := congrFun heq ⟨3, by decide⟩
    simp [v₀, v₁] at h3
  have hZcard : Zhat.card = 2 ^ 1 := Finset.card_pair hne
  have hpair_eq : ∀ (lay : Fin 5) (β : Fin (2 ^ (4 - lay.1))),
      (csePartialSum 4 lay.1 (4 / 2 ^ (4 - lay.1)) (padWord 4 4 v₀) β =
        csePartialSum 4 lay.1 (4 / 2 ^ (4 - lay.1)) (padWord 4 4 v₁) β) ↔
      lay.1 ≤ 1 := by
    intro lay β
    have hnonzero : ∀ (lay' : ℕ) (hl : lay' ≤ 4) (hj : 4 / 2 ^ (4 - lay') ≤ 2 ^ lay')
        (β' : Fin (2 ^ (4 - lay'))) (b : Fin (4 / 2 ^ (4 - lay')))
        (kL : Fin (2 ^ (4 - lay'))) (hkL : kL.1 = 2 ^ (4 - lay') - 1)
        (h3 : 2 ^ (4 - lay') * b.1 + kL.1 = 3),
        csePartialSum 4 lay' (4 / 2 ^ (4 - lay')) (padWord 4 4 v₀) β' ≠
          csePartialSum 4 lay' (4 / 2 ^ (4 - lay')) (padWord 4 4 v₁) β' := by
      intro lay' hl hj β' b kL hkL h3 h
      have hb := congrFun h b
      rw [csePartialSum_apply hl hj, csePartialSum_apply hl hj] at hb
      have hz : (fun k : Fin (2 ^ (4 - lay')) ↦
          padWord 4 4 v₀ ⟨2 ^ (4 - lay') * b.1 + k.1, cseBlockIdx_lt hl hj b k⟩) = 0 := by
        ext k; simp [padWord, v₀]
      rw [hz, Matrix.zero_vecMul, Pi.zero_apply, Matrix.vecMul, dotProduct] at hb
      rw [Finset.sum_eq_single kL] at hb
      · have hlt : 2 ^ (4 - lay') * b.1 + kL.1 < 4 := by omega
        have hv1 : padWord 4 4 v₁ ⟨2 ^ (4 - lay') * b.1 + kL.1, cseBlockIdx_lt hl hj b kL⟩ =
            1 := by
          rw [padWord_of_lt v₁ _ hlt]; simp [v₁, h3]
        have hlast := congrFun (polarTransformRow_last (4 - lay')) β'
        rw [polarTransformRow_apply] at hlast
        have hkL' : kL = ⟨2 ^ (4 - lay') - 1, Nat.sub_lt Nat.one_le_two_pow Nat.one_pos⟩ :=
          Fin.ext hkL
        change 0 = _ * polarTransformMatrix (4 - lay') kL β' at hb
        rw [hv1, one_mul, hkL', hlast] at hb
        exact absurd hb (by decide)
      · intro k _ hk
        have hk_le : k.1 ≤ kL.1 := by rw [hkL]; exact Nat.le_pred_of_lt k.2
        have hlt : 2 ^ (4 - lay') * b.1 + k.1 < 4 := by omega
        have hne3 : 2 ^ (4 - lay') * b.1 + k.1 ≠ 3 := fun heq ↦ hk (Fin.ext (by omega))
        rw [padWord_of_lt v₁ _ hlt]
        simp [v₁, hne3]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    fin_cases lay
    · exact iff_of_true (funext fun i ↦ by have hi := i.2; dsimp at hi; omega) (by decide)
    · exact iff_of_true (funext fun i ↦ by have hi := i.2; dsimp at hi; omega) (by decide)
    · exact iff_of_false
        (hnonzero 2 (by decide) (by decide) β ⟨0, by decide⟩ ⟨3, by decide⟩ rfl rfl) (by decide)
    · exact iff_of_false
        (hnonzero 3 (by decide) (by decide) β ⟨1, by decide⟩ ⟨1, by decide⟩ rfl rfl) (by decide)
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      have h3 := congrFun h ⟨3, by decide⟩
      rw [csePartialSum_top (by decide), csePartialSum_top (by decide),
        padWord_of_lt v₀ _ (by decide), padWord_of_lt v₁ _ (by decide)] at h3
      exact absurd h3 (by decide)
  have hlayer : ∀ lay : Fin 5,
      (getCSEPairs 4 4 Zhat lay).card =
        if lay.1 ≤ 1 then 2 ^ (4 - lay.1) else 2 * 2 ^ (4 - lay.1) := by
    intro lay
    let img (w : Fin 4 → ZMod 2) : Finset (CSEPair 4 4 lay.1) :=
      (Finset.univ : Finset (Fin (2 ^ (4 - lay.1)))).image
        fun β ↦ ⟨csePartialSum 4 lay.1 (4 / 2 ^ (4 - lay.1)) (padWord 4 4 w) β, β⟩
    have himg : getCSEPairs 4 4 Zhat lay = img v₀ ∪ img v₁ := by
      ext p
      rw [mem_getCSEPairs_iff (by decide) Zhat lay p, Finset.mem_union,
        Finset.mem_image, Finset.mem_image]
      simp only [Zhat, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, rfl | rfl, hp⟩
        · left; exact ⟨p.strideOffset, CSEPair.ext hp.symm rfl⟩
        · right; exact ⟨p.strideOffset, CSEPair.ext hp.symm rfl⟩
      · rintro (⟨β, rfl⟩ | ⟨β, rfl⟩)
        · exact ⟨v₀, Or.inl rfl, rfl⟩
        · exact ⟨v₁, Or.inr rfl, rfl⟩
    rw [himg]
    have hcard : ∀ w, (img w).card = 2 ^ (4 - lay.1) := fun w ↦ by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ congrArg CSEPair.strideOffset hab)]
      simp
    split_ifs with hle
    · have hsub : img v₁ ⊆ img v₀ := by
        intro p hp
        rw [Finset.mem_image] at hp ⊢
        obtain ⟨β, _, rfl⟩ := hp
        exact ⟨β, Finset.mem_univ β, by rw [(hpair_eq lay β).mpr hle]⟩
      rw [Finset.union_eq_left.mpr hsub, hcard v₀]
    · have hdisj : Disjoint (img v₀) (img v₁) := by
        rw [Finset.disjoint_left]
        intro p hp0 hp1
        rw [Finset.mem_image] at hp0 hp1
        obtain ⟨β₀, _, rfl⟩ := hp0
        obtain ⟨β₁, _, hβeq⟩ := hp1
        have hst : β₁ = β₀ := congrArg CSEPair.strideOffset hβeq
        subst hst
        have hvec : csePartialSum 4 lay.1 (4 / 2 ^ (4 - lay.1)) (padWord 4 4 v₀) β₁ =
            csePartialSum 4 lay.1 (4 / 2 ^ (4 - lay.1)) (padWord 4 4 v₁) β₁ := by
          simpa using (congrArg CSEPair.partialVec hβeq).symm
        exact hle ((hpair_eq lay β₁).mp hvec)
      rw [Finset.card_union_of_disjoint hdisj, hcard v₀, hcard v₁]
      ring
  have hsum : (∑ lay ∈ (Finset.Icc lay' t).attach,
      (getCSEPairs t h Zhat
        ⟨lay.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp lay.2).2⟩).card) = 22 := by
    have hterm : ∀ lay : {x // x ∈ Finset.Icc lay' t},
        (getCSEPairs t h Zhat ⟨lay.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp lay.2).2⟩).card =
          if lay.1 ≤ 1 then 2 ^ (4 - lay.1) else 2 * 2 ^ (4 - lay.1) :=
      fun lay ↦ hlayer ⟨lay.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp lay.2).2⟩
    simp_rw [hterm, Finset.sum_attach (Finset.Icc lay' t)
      (fun lay ↦ if lay ≤ 1 then 2 ^ (4 - lay) else 2 * 2 ^ (4 - lay))]
    decide
  have hrhs : 1 * (∑ lay ∈ Finset.Icc lay' t, 2 ^ (t - lay)) = 15 := by decide
  refine ⟨hZcard, hsum, hrhs, ?_⟩
  rw [hsum, hrhs]
  decide

end Papers.arxiv_2010_07884

end
