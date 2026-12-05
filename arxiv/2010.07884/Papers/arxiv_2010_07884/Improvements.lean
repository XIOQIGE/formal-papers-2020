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
public import Papers.arxiv_2010_07884.WindowTheorem
public import Papers.arxiv_2010_07884.CommonSubexpressions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Further Improvements of Window Processing (Section V)

Formalization of Section V (*Further improvements of window processing*) of Grigorii Trofimiuk and
Peter Trifonov, *"Window Processing of Binary Polarization Kernels"* (`arXiv:2010.07884v2`), under
standard Lean axioms.

## Main declarations

1. **Path score computation via ellipsoidal weight and CSE outer blocks (Section V-A)**:
   - `Papers.arxiv_2010_07884.arikanPathScore_telescoping`: path-score telescoping across
     extended horizons.
   - `Papers.arxiv_2010_07884.scPathScore_eq_ellipsoidalWeight`: Theorem 2 identifying the full
     successive-cancellation path score with the ellipsoidal weight of $v F_t$.
   - `Papers.arxiv_2010_07884.div_two_pow_add_pred_eq`,
     `Papers.arxiv_2010_07884.scScoreOuter_block`, and
     `Papers.arxiv_2010_07884.scScoreOuter_twoAdicVal`: Corollary 1 rewriting dyadic outer
     penalty blocks via layer-$(t - q)$ CSE intermediate LLRs and $v_i^{i + 2^q - 1} F_q$.
   - `Papers.arxiv_2010_07884.scScoreOuter_block_eq_half_sub` and
     `Papers.arxiv_2010_07884.scScoreOuter_block_sub_eq`: correlation-discrepancy / Fast
     Hadamard Transform expansion and cancellation of $\sum_\beta |S[\beta]|$.
2. **Recursive maximum computation on constant-horizon runs (Section V-B)**:
   - `Papers.arxiv_2010_07884.card_minSpanDecodingWindow_add_eq` and
     `Papers.arxiv_2010_07884.card_decodingWindow_add_eq`: window shrinkage
     $|\mathcal{D}_{\phi + i}| = |\mathcal{D}_\phi| - i$ when $h_{\phi + i} = h_\phi$.
   - `Papers.arxiv_2010_07884.wpPathFinset_subset_of_eq_horizon`: path-set nesting
     $\mathcal{Z}_{\phi'} \subseteq \mathcal{Z}_\phi$ under constant horizon.
   - `Papers.arxiv_2010_07884.recMaxBranchFinset`, `Papers.arxiv_2010_07884.recMaxSpec`,
     `Papers.arxiv_2010_07884.recMaxCompute`, `Papers.arxiv_2010_07884.recMaxSpec_eq_max_succ`,
     `Papers.arxiv_2010_07884.recMaxCompute_eq_recMaxSpec`, and
     `Papers.arxiv_2010_07884.windowApproxBitLLR_eq_recMaxCompute_sub`: recursive maximum array
     $M_i[\bar u_\phi^{\phi+i-1}.b]$ and one-subtraction LLR extraction.
3. **Reusing maximums from the previous phase (Section V-C)**:
   - `Papers.arxiv_2010_07884.minSpanDecodingWindow_succ_eq`,
     `Papers.arxiv_2010_07884.card_minSpanDecodingWindow_succ_eq`, and
     `Papers.arxiv_2010_07884.decodingWindow_succ_eq`: window invariance
     $\mathcal{D}_{\phi+1} = \mathcal{D}_\phi$ when $h_{\phi+1} = h_\phi + 1$.
   - `Papers.arxiv_2010_07884.max_reuse_swapped_ab_counterexample`: concrete polarization-kernel
     counterexample refuting the literal $b$-first / $a$-second variable order in Section V-C.
   - `Papers.arxiv_2010_07884.max_reuse_branch_sup_eq`: repaired $a$-first / $b$-second
     maximum-reuse theorem for any invertible kernel $K$ when $h_{\phi+1} = h_\phi + 1$.

## Source correspondence

In Section V of `arXiv:2010.07884v2`: Section V-A (Eq. (20), Theorem 2, Corollary 1, Eq. (23)),
Section V-B (Eqs. (24)--(25)), and Section V-C.

## Formalization notes

In Section V-C, the source chooses $b \in \mathbb{F}_2$ with
$\tau(S_t^{(h_\phi + 1)}(\bar v_0^{h_\phi}, y), b) = 0$ and then solves the phase-$(\phi + 1)$
minimum-span equation (Eq. (13)) with $u_{\phi + 1} = b$ to obtain $v_{h_\phi + 1} = a$,
concluding both $R_y(\bar v_0^{h_\phi}.a) = R_y(\bar v_0^{h_\phi})$ and optimality on
$\mathcal{Z}_{\phi+1}^{(b)}$. Because the path-score increment evaluates $\tau$ at
$v_{h_\phi + 1} = a$ rather than at $u_{\phi + 1} = b$, nonzero linear terms from earlier
coordinates can force $a = b + 1$, making both conclusions fail
(`max_reuse_swapped_ab_counterexample`). Choosing $a$ first with $\tau(S, a) = 0$ and setting $b$
to the resulting transition bit of $\bar v_0^{h_\phi}.a$ (Eq. (12)) restores both equalities
unconditionally (`max_reuse_branch_sup_eq`).
-/

public section

open scoped BigOperators Matrix
open Finset Matrix InformationTheory

namespace Papers.arxiv_2010_07884

/-! ### 1. Path Score Computation (Section V-A) -/

private def splitHorizonEquiv {h₀ h₁ : ℕ} (hle : h₀ ≤ h₁) :
    Fin (h₀ + 1) ⊕ Fin (h₁ - h₀) ≃ Fin (h₁ + 1) where
  toFun
    | Sum.inl k => ⟨k.1, by omega⟩
    | Sum.inr r => ⟨h₀ + 1 + r.1, by omega⟩
  invFun s :=
    if hs : s.1 < h₀ + 1 then Sum.inl ⟨s.1, hs⟩
    else Sum.inr ⟨s.1 - (h₀ + 1), by omega⟩
  left_inv x := by
    rcases x with k | r
    · simp [k.2]
    · have hnot : ¬ (h₀ + 1 + r.1 < h₀ + 1) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv s := by
    by_cases hs : s.1 < h₀ + 1
    · simp [hs]
    · simp only [hs, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)

/-- Path-score telescoping across extended horizons: for `h₀ ≤ h₁`, `arikanPathScore t h₁ v llr`
equals `arikanPathScore t h₀` on the length-`(h₀ + 1)` prefix plus the sum of `scPathPenalty`
terms over the `h₁ - h₀` intermediate phases `h₀ + 1, ..., h₁`. -/
theorem arikanPathScore_telescoping {t h₀ h₁ : ℕ} (hle : h₀ ≤ h₁)
    (v : Fin (h₁ + 1) → ZMod 2) (llr : Fin (2 ^ t) → ℝ) :
    arikanPathScore t h₁ v llr =
      arikanPathScore t h₀
        (fun k ↦ v ⟨k.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp k.2) hle)⟩) llr +
      ∑ r : Fin (h₁ - h₀),
        scPathPenalty
          (arikanLLR t (h₀ + 1 + r.1) (fun j ↦ v ⟨j.1, by omega⟩) llr)
          (v ⟨h₀ + 1 + r.1, by omega⟩) := by
  rw [arikanPathScore_def, arikanPathScore_def, ← Equiv.sum_comp (splitHorizonEquiv hle),
    Fintype.sum_sum_type]
  rfl

/-- Full successive-cancellation path score equals the ellipsoidal weight of the polar codeword
`v ᵥ* polarTransformMatrix t` with respect to channel LLRs `s`. -/
theorem scPathScore_eq_ellipsoidalWeight (t : ℕ) (v : Fin (2 ^ t) → ZMod 2)
    (s : Fin (2 ^ t) → ℝ) :
    arikanPathScore t (2 ^ t - 1) (v ∘ Fin.cast (Nat.sub_add_cancel Nat.one_le_two_pow)) s =
      ellipsoidalWeight (v ᵥ* polarTransformMatrix t) s :=
  (ellipsoidalWeight_vecMul_polarTransformMatrix t v s).symm

/-- Quotient identity `⌊(i + 2^q - 1) / 2^q⌋ = i / 2^q` whenever `2^q ∣ i`. -/
theorem div_two_pow_add_pred_eq {i q : ℕ} (hdvd : 2 ^ q ∣ i) :
    (i + 2 ^ q - 1) / 2 ^ q = i / 2 ^ q := by
  obtain ⟨m, rfl⟩ := hdvd
  have hpos : 0 < 2 ^ q := Nat.one_le_two_pow
  have heq : 2 ^ q * m + 2 ^ q - 1 = (2 ^ q - 1) + 2 ^ q * m := by omega
  rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.mul_div_right m hpos,
    Nat.div_eq_of_lt (Nat.sub_lt hpos Nat.one_pos), zero_add]

private def pairFinEquiv (q : ℕ) : Fin (2 ^ q) × Fin 2 ≃ Fin (2 ^ (q + 1)) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by have := p.1.isLt; have := p.2.isLt; rw [pow_succ]; omega⟩
  invFun r := (⟨r.1 / 2, by
      set rval := r.1
      have hr : rval < 2 ^ (q + 1) := r.isLt
      rw [pow_succ] at hr; omega⟩,
    ⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    ext
    · dsimp; omega
    · dsimp; omega
  right_inv r := by
    ext; dsimp; omega

private lemma arikanLLR_congr_idx {t m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (v₁ : Fin m₁ → ZMod 2) (v₂ : Fin m₂ → ZMod 2)
    (hv : ∀ j : Fin m₁, v₁ j = v₂ ⟨j.1, hm ▸ j.2⟩) (y : Fin (2 ^ t) → ℝ) :
    arikanLLR t m₁ v₁ y = arikanLLR t m₂ v₂ y := by
  subst hm
  congr 1
  ext j
  exact hv j

private lemma cseLLR_congr_lay_j {t lay₁ lay₂ j₁ j₂ : ℕ} (hlay : lay₁ = lay₂) (hj : j₁ = j₂)
    (v : Fin (2 ^ t) → ZMod 2) (y : Fin (2 ^ t) → ℝ)
    (β₁ : Fin (2 ^ (t - lay₁))) (β₂ : Fin (2 ^ (t - lay₂))) (hβ : β₁.1 = β₂.1) :
    cseLLR t lay₁ j₁ v y β₁ = cseLLR t lay₂ j₂ v y β₂ := by
  subst hlay hj
  exact congrArg (cseLLR t lay₁ j₁ v y) (Fin.ext hβ)

private lemma padWord_mk_of_lt {t h k : ℕ} (hh : h ≤ 2 ^ t) (v : Fin h → ZMod 2)
    (hk1 : k < 2 ^ t) (hk2 : k < h) :
    padWord t h v ⟨k, hk1⟩ = v ⟨k, hk2⟩ := by
  let p : CSEPair t h t :=
    ⟨fun i ↦ v ⟨i.1, by
        set n := i.1; have hn : n < h / 2 ^ (t - t) := i.2
        rw [Nat.sub_self, pow_zero, Nat.div_one] at hn; exact hn⟩,
      ⟨0, Nat.one_le_two_pow⟩⟩
  have hp : p ∈ getCSEPairs t h {v} ⟨t, Nat.lt_succ_self t⟩ := by
    rw [getCSEPairs_top]; exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self v)
  obtain ⟨w, hw, hpv⟩ := (mem_getCSEPairs_iff hh {v} ⟨t, Nat.lt_succ_self t⟩ p).mp hp
  rw [Finset.mem_singleton.mp hw] at hpv
  have hi : k < h / 2 ^ (t - t) := by rw [Nat.sub_self, pow_zero, Nat.div_one]; exact hk2
  have hj : h / 2 ^ (t - t) ≤ 2 ^ t := by rw [Nat.sub_self, pow_zero, Nat.div_one]; exact hh
  have heval := congrFun hpv ⟨k, hi⟩
  dsimp only [p] at heval
  rw [heval, csePartialSum_apply le_rfl hj]
  have hsub : t - t = 0 := Nat.sub_self t
  have hmat : ∀ (m : ℕ) (hm : m = 0) (f : Fin (2 ^ m) → ZMod 2) (β : Fin (2 ^ m)),
      (f ᵥ* polarTransformMatrix m) β = f ⟨0, Nat.one_le_two_pow⟩ := by
    rintro _ rfl f β
    rw [polarTransformMatrix_zero, Matrix.vecMul_one]
    exact congrArg f (Fin.ext (by have := β.2; omega))
  rw [hmat (t - t) hsub]
  refine congrArg (padWord t h v) (Fin.ext ?_)
  dsimp; rw [hsub, pow_zero]; omega

private lemma csePartialSum_padWord_eq {t lay j q h : ℕ} (hlay : lay ≤ t) (hq : t - lay = q)
    (hh : h ≤ 2 ^ t) (hj : 2 ^ q * j ≤ h) (u : Fin h → ZMod 2) (γ : Fin (2 ^ q)) (b : Fin j) :
    csePartialSum t lay j (padWord t h u) ⟨γ.1, hq ▸ γ.isLt⟩ b =
      ((fun k : Fin (2 ^ q) ↦ u ⟨2 ^ q * b.1 + k.1, by
        have hk := k.isLt
        have hb : 2 ^ q * (b.1 + 1) ≤ 2 ^ q * j := Nat.mul_le_mul_left _ b.isLt
        have heq : 2 ^ q * b.1 + 2 ^ q = 2 ^ q * (b.1 + 1) := by ring
        omega⟩) ᵥ* polarTransformMatrix q) γ := by
  subst hq
  have hj_pow : j ≤ 2 ^ lay := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.one_le_two_pow (n := t - lay))
    calc 2 ^ (t - lay) * j ≤ h := hj
      _ ≤ 2 ^ t := hh
      _ = 2 ^ (t - lay) * 2 ^ lay := by rw [← pow_add, Nat.sub_add_cancel hlay]
  rw [csePartialSum_apply hlay hj_pow]
  congr 1; funext k
  have hk := k.isLt
  have hb : 2 ^ (t - lay) * (b.1 + 1) ≤ 2 ^ (t - lay) * j := Nat.mul_le_mul_left _ b.isLt
  have hlt : 2 ^ (t - lay) * b.1 + k.1 < h := by
    have heq : 2 ^ (t - lay) * b.1 + 2 ^ (t - lay) = 2 ^ (t - lay) * (b.1 + 1) := by ring
    omega
  exact padWord_mk_of_lt hh u _ hlt

private lemma csePartialSum_succ_even_padWord {t' q i' : ℕ} (hq : q ≤ t')
    (hi' : i' + 2 ^ q ≤ 2 ^ t') (v : Fin (2 * i' + 2 ^ (q + 1)) → ZMod 2) (γ : Fin (2 ^ q)) :
    csePartialSum (t' + 1) (t' - q) (i' / 2 ^ q) (padWord (t' + 1) (2 * i' + 2 ^ (q + 1)) v)
      ⟨2 * γ.1, by have := γ.isLt; rw [show t' + 1 - (t' - q) = q + 1 by omega, pow_succ]; omega⟩ =
    csePartialSum t' (t' - q) (i' / 2 ^ q)
      (padWord t' (i' + 2 ^ q)
        (fun k ↦ v ⟨2 * k.1, by have := k.isLt; rw [pow_succ]; omega⟩ +
          v ⟨2 * k.1 + 1, by have := k.isLt; rw [pow_succ]; omega⟩))
      ⟨γ.1, by rw [Nat.sub_sub_self hq]; exact γ.isLt⟩ := by
  have hi2 : 2 * i' + 2 ^ (q + 1) ≤ 2 ^ (t' + 1) := by rw [pow_succ', pow_succ']; omega
  have hj1 : 2 ^ q * (i' / 2 ^ q) ≤ i' + 2 ^ q :=
    (Nat.mul_div_le i' (2 ^ q)).trans (Nat.le_add_right _ _)
  have hj2 : 2 ^ (q + 1) * (i' / 2 ^ q) ≤ 2 * i' + 2 ^ (q + 1) := by
    have := Nat.mul_div_le i' (2 ^ q); rw [pow_succ']; linarith
  ext b
  rw [csePartialSum_padWord_eq (by omega) (show t' + 1 - (t' - q) = q + 1 by omega) hi2 hj2 v
      ⟨2 * γ.1, by have := γ.isLt; rw [pow_succ]; omega⟩ b,
    csePartialSum_padWord_eq (Nat.sub_le t' q) (Nat.sub_sub_self hq) hi' hj1 _ γ b,
    vecMul_polarTransformMatrix_succ_even]
  congr 1; ext k; simp only [Pi.add_apply, evenHalf_apply, oddHalf_apply]
  congr 1 <;> refine congrArg v (Fin.ext ?_) <;> (dsimp; rw [pow_succ']; ring)

private lemma csePartialSum_succ_odd_padWord {t' q i' : ℕ} (hq : q ≤ t')
    (hi' : i' + 2 ^ q ≤ 2 ^ t') (v : Fin (2 * i' + 2 ^ (q + 1)) → ZMod 2) (γ : Fin (2 ^ q)) :
    csePartialSum (t' + 1) (t' - q) (i' / 2 ^ q) (padWord (t' + 1) (2 * i' + 2 ^ (q + 1)) v)
      ⟨2 * γ.1 + 1,
        by have := γ.isLt; rw [show t' + 1 - (t' - q) = q + 1 by omega, pow_succ]; omega⟩ =
    csePartialSum t' (t' - q) (i' / 2 ^ q)
      (padWord t' (i' + 2 ^ q) (fun k ↦ v ⟨2 * k.1 + 1, by have := k.isLt; rw [pow_succ]; omega⟩))
      ⟨γ.1, by rw [Nat.sub_sub_self hq]; exact γ.isLt⟩ := by
  have hi2 : 2 * i' + 2 ^ (q + 1) ≤ 2 ^ (t' + 1) := by rw [pow_succ', pow_succ']; omega
  have hj1 : 2 ^ q * (i' / 2 ^ q) ≤ i' + 2 ^ q :=
    (Nat.mul_div_le i' (2 ^ q)).trans (Nat.le_add_right _ _)
  have hj2 : 2 ^ (q + 1) * (i' / 2 ^ q) ≤ 2 * i' + 2 ^ (q + 1) := by
    have := Nat.mul_div_le i' (2 ^ q); rw [pow_succ']; linarith
  ext b
  rw [csePartialSum_padWord_eq (by omega) (show t' + 1 - (t' - q) = q + 1 by omega) hi2 hj2 v
      ⟨2 * γ.1 + 1, by have := γ.isLt; rw [pow_succ]; omega⟩ b,
    csePartialSum_padWord_eq (Nat.sub_le t' q) (Nat.sub_sub_self hq) hi' hj1 _ γ b,
    vecMul_polarTransformMatrix_succ_odd]
  congr 1; ext k; simp only [oddHalf_apply]
  refine congrArg v (Fin.ext ?_); dsimp; rw [pow_succ']; ring

/-- **Outer-block path-penalty identity**: for any `q ≤ t` with `2 ^ q ∣ i` and
`i + 2 ^ q ≤ 2 ^ t`, the sum of `scPathPenalty` over phases `i, ..., i + 2 ^ q - 1` equals the
ellipsoidal weight of `(v_i^{i + 2^q - 1}) ᵥ* polarTransformMatrix q` against the
layer-`(t - q)` CSE intermediate LLRs at block `i / 2 ^ q`. -/
theorem scScoreOuter_block {t q i : ℕ} (hqt : q ≤ t) (hdvd : 2 ^ q ∣ i)
    (hi : i + 2 ^ q ≤ 2 ^ t) (v : Fin (i + 2 ^ q) → ZMod 2) (y : Fin (2 ^ t) → ℝ) :
    (∑ r : Fin (2 ^ q),
      scPathPenalty (arikanLLR t (i + r.1) (fun j ↦ v ⟨j.1, by omega⟩) y)
        (v ⟨i + r.1, by omega⟩)) =
    ∑ β : Fin (2 ^ q),
      scPathPenalty
        (cseLLR t (t - q) (i / 2 ^ q) (padWord t (i + 2 ^ q) v) y
          ⟨β.1, by rw [Nat.sub_sub_self hqt]; exact β.2⟩)
        (((fun r : Fin (2 ^ q) ↦ v ⟨i + r.1, by omega⟩) ᵥ* polarTransformMatrix q) β) := by
  induction q generalizing t i with
  | zero =>
    have hfin : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, Nat.one_pos⟩} := by
      ext j; simp [Fin.ext_iff]
    rw [hfin, Finset.sum_singleton, Finset.sum_singleton]
    have hllr : cseLLR t (t - 0) (i / 2 ^ 0) (padWord t (i + 2 ^ 0) v) y ⟨0, by simp⟩ =
        arikanLLR t (i + 0) (fun j ↦ v ⟨j.1, by omega⟩) y := by
      rw [cseLLR_congr_lay_j (Nat.sub_zero t) (show i / 2 ^ 0 = i from Nat.div_one i) _ _
        ⟨0, by rw [Nat.sub_sub_self hqt]; exact Nat.one_pos⟩ 0 rfl,
        cseLLR_top t i (by omega) (padWord t (i + 2 ^ 0) v) y]
      exact arikanLLR_congr_idx (Nat.add_zero i).symm _ _
        (fun j ↦ padWord_mk_of_lt hi v _ (by have := j.2; omega)) y
    have hmat : (((fun r : Fin (2 ^ 0) ↦ v ⟨i + r.1, by omega⟩) ᵥ* polarTransformMatrix 0)
        ⟨0, Nat.one_pos⟩) = v ⟨i + 0, by omega⟩ := by
      rw [polarTransformMatrix_zero, Matrix.vecMul_one]
    rw [hllr, hmat]
  | succ q ih =>
    rcases t with _ | t'; · omega
    have hqt' : q ≤ t' := Nat.le_of_succ_le_succ hqt
    obtain ⟨i', rfl⟩ : 2 ∣ i := dvd_trans ⟨2 ^ q, by rw [pow_succ']⟩ hdvd
    have hdvd' : 2 ^ q ∣ i' := by
      rw [pow_succ'] at hdvd; exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd
    have hi' : i' + 2 ^ q ≤ 2 ^ t' := by rw [pow_succ', pow_succ'] at hi; omega
    let vEvenXorOdd : Fin (i' + 2 ^ q) → ZMod 2 := fun k ↦
      v ⟨2 * k.1, by have := k.isLt; rw [pow_succ']; omega⟩ +
        v ⟨2 * k.1 + 1, by have := k.isLt; rw [pow_succ']; omega⟩
    let vOdd : Fin (i' + 2 ^ q) → ZMod 2 := fun k ↦
      v ⟨2 * k.1 + 1, by have := k.isLt; rw [pow_succ']; omega⟩
    rw [← Equiv.sum_comp (pairFinEquiv q), Fintype.sum_prod_type]
    have hpair : ∀ s : Fin (2 ^ q),
        (∑ a : Fin 2,
          scPathPenalty
            (arikanLLR (t' + 1) (2 * i' + (pairFinEquiv q (s, a)).1)
              (fun j ↦ v ⟨j.1, by have := j.isLt; have := (pairFinEquiv q (s, a)).isLt; omega⟩) y)
            (v ⟨2 * i' + (pairFinEquiv q (s, a)).1,
              by have := (pairFinEquiv q (s, a)).isLt; omega⟩)) =
        scPathPenalty (arikanLLR t' (i' + s.1) (fun j ↦ vEvenXorOdd ⟨j.1, by omega⟩) (evenHalf y))
          (vEvenXorOdd ⟨i' + s.1, by omega⟩) +
        scPathPenalty (arikanLLR t' (i' + s.1) (fun j ↦ vOdd ⟨j.1, by omega⟩) (oddHalf y))
          (vOdd ⟨i' + s.1, by omega⟩) := fun s ↦ by
      rw [Fin.sum_univ_two]
      have hE : arikanLLR (t' + 1) (2 * i' + (pairFinEquiv q (s, 0)).1)
          (fun j ↦ v ⟨j.1, by have := j.isLt; have := (pairFinEquiv q (s, 0)).isLt; omega⟩) y =
          arikanMinSumQ
            (arikanLLR t' (i' + s.1) (fun j ↦ vEvenXorOdd ⟨j.1, by omega⟩) (evenHalf y))
            (arikanLLR t' (i' + s.1) (fun j ↦ vOdd ⟨j.1, by omega⟩) (oddHalf y)) := by
        rw [arikanLLR_congr_idx (show 2 * i' + (pairFinEquiv q (s, 0)).1 = 2 * (i' + s.1) by
            dsimp [pairFinEquiv]; ring) _
          (fun j : Fin (2 * (i' + s.1)) ↦
            v ⟨j.1, by have := j.isLt; have := s.isLt; rw [pow_succ']; omega⟩)
          (fun _ ↦ rfl) y, arikanLLR_succ_even]
      have hO : arikanLLR (t' + 1) (2 * i' + (pairFinEquiv q (s, 1)).1)
          (fun j ↦ v ⟨j.1, by have := j.isLt; have := (pairFinEquiv q (s, 1)).isLt; omega⟩) y =
          arikanCheckNodeP
            (arikanLLR t' (i' + s.1) (fun j ↦ vEvenXorOdd ⟨j.1, by omega⟩) (evenHalf y))
            (arikanLLR t' (i' + s.1) (fun j ↦ vOdd ⟨j.1, by omega⟩) (oddHalf y))
            (v ⟨2 * (i' + s.1), by have := s.isLt; rw [pow_succ']; omega⟩) := by
        rw [arikanLLR_congr_idx (show 2 * i' + (pairFinEquiv q (s, 1)).1 = 2 * (i' + s.1) + 1 by
            dsimp [pairFinEquiv]; ring) _
          (fun j : Fin (2 * (i' + s.1) + 1) ↦
            v ⟨j.1, by have := j.isLt; have := s.isLt; rw [pow_succ']; omega⟩)
          (fun _ ↦ rfl) y, arikanLLR_succ_odd]
      rw [hE, hO,
        show v ⟨2 * i' + (pairFinEquiv q (s, 0)).1, _⟩ = v ⟨2 * (i' + s.1), _⟩ from
          congrArg v (Fin.ext (by dsimp [pairFinEquiv]; ring)),
        show v ⟨2 * i' + (pairFinEquiv q (s, 1)).1, _⟩ = v ⟨2 * (i' + s.1) + 1, _⟩ from
          congrArg v (Fin.ext (by dsimp [pairFinEquiv]; ring))]
      exact scPathPenalty_arikanMinSumQ_add_arikanCheckNodeP _ _ _ _
    simp_rw [hpair, Finset.sum_add_distrib]
    rw [ih hqt' hdvd' hi' vEvenXorOdd (evenHalf y), ih hqt' hdvd' hi' vOdd (oddHalf y),
      ← Finset.sum_add_distrib]
    symm
    rw [← Equiv.sum_comp (pairFinEquiv q), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Fin.sum_univ_two]
    have hsub_eq : t' + 1 - (q + 1) = t' - q := Nat.succ_sub_succ t' q
    have hdiv_eq : 2 * i' / 2 ^ (q + 1) = i' / 2 ^ q := by
      rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
    let w : Fin (2 ^ (q + 1)) → ZMod 2 := fun r ↦ v ⟨2 * i' + r.1, by omega⟩
    have hwE : (w ᵥ* polarTransformMatrix (q + 1))
        ⟨(pairFinEquiv q (γ, 0)).1, (pairFinEquiv q (γ, 0)).isLt⟩ =
        (((fun r : Fin (2 ^ q) ↦ vEvenXorOdd ⟨i' + r.1, by omega⟩) ᵥ*
          polarTransformMatrix q) γ) := by
      rw [show (⟨(pairFinEquiv q (γ, 0)).1, (pairFinEquiv q (γ, 0)).isLt⟩ : Fin (2 ^ (q + 1))) =
          ⟨2 * γ.1, by have := γ.isLt; omega⟩ from Fin.ext (by dsimp [pairFinEquiv]),
        vecMul_polarTransformMatrix_succ_even]
      congr 1; ext r; simp only [Pi.add_apply, evenHalf_apply, oddHalf_apply, w, vEvenXorOdd]
      congr 1 <;> refine congrArg v (Fin.ext ?_) <;> (dsimp; ring)
    have hwO : (w ᵥ* polarTransformMatrix (q + 1))
        ⟨(pairFinEquiv q (γ, 1)).1, (pairFinEquiv q (γ, 1)).isLt⟩ =
        (((fun r : Fin (2 ^ q) ↦ vOdd ⟨i' + r.1, by omega⟩) ᵥ* polarTransformMatrix q) γ) := by
      rw [show (⟨(pairFinEquiv q (γ, 1)).1, (pairFinEquiv q (γ, 1)).isLt⟩ : Fin (2 ^ (q + 1))) =
          ⟨2 * γ.1 + 1, by have := γ.isLt; omega⟩ from Fin.ext (by dsimp [pairFinEquiv]),
        vecMul_polarTransformMatrix_succ_odd]
      congr 1; ext r; simp only [oddHalf_apply, w, vOdd]
      exact congrArg v (Fin.ext (by dsimp; ring))
    have hLLR_E : cseLLR (t' + 1) (t' + 1 - (q + 1)) (2 * i' / 2 ^ (q + 1))
        (padWord (t' + 1) (2 * i' + 2 ^ (q + 1)) v) y
        ⟨(pairFinEquiv q (γ, 0)).1,
          by rw [Nat.sub_sub_self hqt]; exact (pairFinEquiv q (γ, 0)).2⟩ =
        cseLLR t' (t' - q) (i' / 2 ^ q) (padWord t' (i' + 2 ^ q) vEvenXorOdd) (evenHalf y)
          ⟨γ.1, by rw [Nat.sub_sub_self hqt']; exact γ.isLt⟩ := by
      rw [cseLLR_congr_lay_j hsub_eq hdiv_eq _ _ _
        ⟨2 * γ.1, by have := γ.isLt; rw [show t' + 1 - (t' - q) = q + 1 by omega, pow_succ]; omega⟩
        (by dsimp [pairFinEquiv]),
        cseLLR_apply (by omega), cseLLR_apply (by omega),
        csePartialSum_succ_even_padWord hqt' hi' v γ]
      congr 1; ext k; rw [evenHalf_apply]
      refine congrArg y (Fin.ext ?_)
      change 2 * γ.1 + 2 ^ (t' + 1 - (t' - q)) * k.1 = 2 * (γ.1 + 2 ^ (t' - (t' - q)) * k.1)
      rw [show t' + 1 - (t' - q) = q + 1 by omega, Nat.sub_sub_self hqt', pow_succ']; ring
    have hLLR_O : cseLLR (t' + 1) (t' + 1 - (q + 1)) (2 * i' / 2 ^ (q + 1))
        (padWord (t' + 1) (2 * i' + 2 ^ (q + 1)) v) y
        ⟨(pairFinEquiv q (γ, 1)).1,
          by rw [Nat.sub_sub_self hqt]; exact (pairFinEquiv q (γ, 1)).2⟩ =
        cseLLR t' (t' - q) (i' / 2 ^ q) (padWord t' (i' + 2 ^ q) vOdd) (oddHalf y)
          ⟨γ.1, by rw [Nat.sub_sub_self hqt']; exact γ.isLt⟩ := by
      rw [cseLLR_congr_lay_j hsub_eq hdiv_eq _ _ _
        ⟨2 * γ.1 + 1,
          by have := γ.isLt; rw [show t' + 1 - (t' - q) = q + 1 by omega, pow_succ]; omega⟩
        (by dsimp [pairFinEquiv]),
        cseLLR_apply (by omega), cseLLR_apply (by omega),
        csePartialSum_succ_odd_padWord hqt' hi' v γ]
      congr 1; ext k; rw [oddHalf_apply]
      refine congrArg y (Fin.ext ?_)
      change (2 * γ.1 + 1) + 2 ^ (t' + 1 - (t' - q)) * k.1 =
        2 * (γ.1 + 2 ^ (t' - (t' - q)) * k.1) + 1
      rw [show t' + 1 - (t' - q) = q + 1 by omega, Nat.sub_sub_self hqt', pow_succ']; ring
    rw [hwE, hwO, hLLR_E, hLLR_O]

/-- Specialization of `scScoreOuter_block` to `q = twoAdicVal i` and phase `φ = i + 2 ^ q - 1`,
matching the quotient index `⌊φ / 2^q⌋` in the outer-layer score identity. -/
theorem scScoreOuter_twoAdicVal {t i : ℕ} (hqt : twoAdicVal i ≤ t)
    (hi : i + 2 ^ twoAdicVal i ≤ 2 ^ t) (v : Fin (i + 2 ^ twoAdicVal i) → ZMod 2)
    (y : Fin (2 ^ t) → ℝ) :
    (∑ r : Fin (2 ^ twoAdicVal i),
      scPathPenalty
        (arikanLLR t (i + r.1) (fun j ↦ v ⟨j.1, by omega⟩) y)
        (v ⟨i + r.1, by omega⟩)) =
    ∑ β : Fin (2 ^ twoAdicVal i),
      scPathPenalty
        (cseLLR t (t - twoAdicVal i) ((i + 2 ^ twoAdicVal i - 1) / 2 ^ twoAdicVal i)
          (padWord t (i + 2 ^ twoAdicVal i) v) y
          ⟨β.1, by rw [Nat.sub_sub_self hqt]; exact β.2⟩)
        (((fun r : Fin (2 ^ twoAdicVal i) ↦ v ⟨i + r.1, by omega⟩) ᵥ*
          polarTransformMatrix (twoAdicVal i)) β) := by
  rw [div_two_pow_add_pred_eq (two_pow_twoAdicVal_dvd i)]
  exact scScoreOuter_block hqt (two_pow_twoAdicVal_dvd i) hi v y

/-- Fast Hadamard Transform / correlation-discrepancy expansion of the outer block sum:
rewrites the outer path-penalty block as
`((∑ β, (-1)^{c_β} S[β]) - ∑ β, |S[β]|) / 2` where
`c = v_i^{i + 2^q - 1} ᵥ* polarTransformMatrix q`. -/
theorem scScoreOuter_block_eq_half_sub {t q i : ℕ} (hqt : q ≤ t) (hdvd : 2 ^ q ∣ i)
    (hi : i + 2 ^ q ≤ 2 ^ t) (v : Fin (i + 2 ^ q) → ZMod 2) (y : Fin (2 ^ t) → ℝ) :
    (∑ r : Fin (2 ^ q),
      scPathPenalty
        (arikanLLR t (i + r.1) (fun j ↦ v ⟨j.1, by omega⟩) y)
        (v ⟨i + r.1, by omega⟩)) =
    ((∑ β : Fin (2 ^ q),
        (if (((fun r : Fin (2 ^ q) ↦ v ⟨i + r.1, by omega⟩) ᵥ* polarTransformMatrix q) β) = 0
          then (1 : ℝ) else -1) *
          cseLLR t (t - q) (i / 2 ^ q) (padWord t (i + 2 ^ q) v) y
            ⟨β.1, by rw [Nat.sub_sub_self hqt]; exact β.2⟩) -
      ∑ β : Fin (2 ^ q),
        |cseLLR t (t - q) (i / 2 ^ q) (padWord t (i + 2 ^ q) v) y
          ⟨β.1, by rw [Nat.sub_sub_self hqt]; exact β.2⟩|) / 2 := by
  rw [scScoreOuter_block hqt hdvd hi v y, ← ellipsoidalWeight_def, ellipsoidalWeight_eq_half_sub]

/-- Cancellation of the constant `∑ β, |S[β]|` term when taking differences between two codewords
`c₀, c₁ : Fin (2 ^ q) → ZMod 2` against the same intermediate LLR array `S`. -/
theorem scScoreOuter_block_sub_eq {q : ℕ} (c₀ c₁ : Fin (2 ^ q) → ZMod 2)
    (S : Fin (2 ^ q) → ℝ) :
    (∑ β : Fin (2 ^ q), scPathPenalty (S β) (c₀ β)) -
      (∑ β : Fin (2 ^ q), scPathPenalty (S β) (c₁ β)) =
    ((∑ β : Fin (2 ^ q), (if c₀ β = 0 then (1 : ℝ) else -1) * S β) -
      (∑ β : Fin (2 ^ q), (if c₁ β = 0 then (1 : ℝ) else -1) * S β)) / 2 := by
  rw [← ellipsoidalWeight_def c₀ S, ← ellipsoidalWeight_def c₁ S,
    ellipsoidalWeight_eq_half_sub, ellipsoidalWeight_eq_half_sub]
  ring

/-! ### 2. Recursive Maximum Computation (Section V-B) -/

private lemma zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Monotonicity-forced constant-horizon equivalence: `h_{φ + q} = h_φ` holds if and only if
`h_{φ + i} = h_φ` for every intermediate step `i ≤ q`. -/
theorem windowHorizon_add_eq_iff {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (φ : Fin l) {q : ℕ} (hq : φ.1 + q < l) :
    windowHorizon T ⟨φ.1 + q, hq⟩ = windowHorizon T φ ↔
      ∀ (i : ℕ) (hi : i ≤ q),
        windowHorizon T ⟨φ.1 + i, by omega⟩ = windowHorizon T φ := by
  constructor
  · intro heq i hi
    refine le_antisymm ?_
      (windowHorizon_mono T (show φ ≤ ⟨φ.1 + i, by omega⟩ from Nat.le_add_right φ.1 i))
    calc windowHorizon T ⟨φ.1 + i, by omega⟩
        ≤ windowHorizon T ⟨φ.1 + q, hq⟩ :=
          windowHorizon_mono T (show (⟨φ.1 + i, by omega⟩ : Fin l) ≤ ⟨φ.1 + q, hq⟩ from
            Nat.add_le_add_left hi φ.1)
      _ = windowHorizon T φ := heq
  · intro h
    exact h q le_rfl

/-- Window shrinkage on constant-horizon phases: when `IsUnit T` and `h_{φ + i} = h_φ`,
`|(minSpanDecodingWindow T (φ + i))| = |(minSpanDecodingWindow T φ)| - i`. -/
theorem card_minSpanDecodingWindow_add_eq {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin l) {i : ℕ} (hi : φ.1 + i < l)
    (hhor : windowHorizon T ⟨φ.1 + i, hi⟩ = windowHorizon T φ) :
    (minSpanDecodingWindow T ⟨φ.1 + i, hi⟩).card =
      (minSpanDecodingWindow T φ).card - i := by
  rw [card_minSpanDecodingWindow hT, card_minSpanDecodingWindow hT, hhor]
  change windowHorizon T φ - (φ.1 + i) = (windowHorizon T φ - φ.1) - i
  omega

/-- Canonical decoding-window shrinkage when `lastNonzeroRow T` is injective and
`h_{φ + i} = h_φ`. -/
theorem card_decodingWindow_add_eq {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (hinj : Function.Injective (lastNonzeroRow T)) (φ : Fin l)
    {i : ℕ} (hi : φ.1 + i < l)
    (hhor : windowHorizon T ⟨φ.1 + i, hi⟩ = windowHorizon T φ) :
    (decodingWindow T ⟨φ.1 + i, hi⟩).card = (decodingWindow T φ).card - i := by
  rw [← minSpanDecodingWindow_eq_decodingWindow hT hinj,
    ← minSpanDecodingWindow_eq_decodingWindow hT hinj]
  exact card_minSpanDecodingWindow_add_eq hT φ hi hhor

/-- Equivalence reindexing binary prefix paths along a horizon equality `h₁ = h₂`. -/
def castHorizonPath {h₁ h₂ : ℕ} (hh : h₁ = h₂) :
    (Fin (h₁ + 1) → ZMod 2) ≃ (Fin (h₂ + 1) → ZMod 2) where
  toFun w s := w ⟨s.1, hh ▸ s.2⟩
  invFun v s := v ⟨s.1, hh.symm ▸ s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pointwise evaluation of `castHorizonPath`. -/
@[simp, grind =]
theorem castHorizonPath_apply {h₁ h₂ : ℕ} (hh : h₁ = h₂)
    (w : Fin (h₁ + 1) → ZMod 2) (s : Fin (h₂ + 1)) :
    castHorizonPath hh w s = w ⟨s.1, hh ▸ s.2⟩ := by
  rfl

/-- Path-set nesting `Z_{φ'} ⊆ Z_φ` when `φ ≤ φ'`, `windowHorizon T φ' = windowHorizon T φ`, and
`uPrev'` extends `uPrev`. -/
theorem wpPathFinset_subset_of_eq_horizon {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    {φ φ' : Fin l} (hφ : φ ≤ φ') (hhor : windowHorizon T φ' = windowHorizon T φ)
    (uPrev : Fin φ.1 → ZMod 2) (uPrev' : Fin φ'.1 → ZMod 2)
    (hext : ∀ k : Fin φ.1, uPrev' ⟨k.1, lt_of_lt_of_le k.2 hφ⟩ = uPrev k) :
    (wpPathFinset T φ' uPrev').map (castHorizonPath hhor).toEmbedding ⊆
      wpPathFinset T φ uPrev := by
  intro v hv
  rw [Finset.mem_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [mem_wpPathFinset_iff] at hw ⊢
  intro ψ hψ
  have hψ' : ψ.1 < φ'.1 := lt_of_lt_of_le hψ hφ
  rw [← hext ⟨ψ.1, hψ⟩, ← hw ψ hψ']
  let e : Fin (windowHorizon T φ' + 1) ≃ Fin (windowHorizon T φ + 1) :=
    finCongr (congrArg (· + 1) hhor)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Equiv.coe_toEmbedding, castHorizonPath_apply]
  rfl

/-- Concatenation of prefix decisions `uPrev : Fin m → ZMod 2` and subsequent estimates
`uMid : Fin i → ZMod 2` onto `Fin (m + i)`. -/
def extendUPrev {m i : ℕ} (uPrev : Fin m → ZMod 2) (uMid : Fin i → ZMod 2) :
    Fin (m + i) → ZMod 2 :=
  fun k ↦ if hk : k.1 < m then uPrev ⟨k.1, hk⟩ else uMid ⟨k.1 - m, by omega⟩

/-- Definitional unfolding of `extendUPrev`. -/
theorem extendUPrev_def {m i : ℕ} (uPrev : Fin m → ZMod 2) (uMid : Fin i → ZMod 2) :
    extendUPrev uPrev uMid =
      fun k ↦ if hk : k.1 < m then uPrev ⟨k.1, hk⟩ else uMid ⟨k.1 - m, by omega⟩ := by
  rfl

/-- Left-segment evaluation of `extendUPrev` on indices `k < m`. -/
@[simp, grind =]
theorem extendUPrev_of_lt {m i : ℕ} (uPrev : Fin m → ZMod 2) (uMid : Fin i → ZMod 2)
    (k : Fin (m + i)) (hk : k.1 < m) :
    extendUPrev uPrev uMid k = uPrev ⟨k.1, hk⟩ := by
  simp [extendUPrev_def, hk]

/-- Right-segment evaluation of `extendUPrev` at `m + r`. -/
@[simp, grind =]
theorem extendUPrev_add {m i : ℕ} (uPrev : Fin m → ZMod 2) (uMid : Fin i → ZMod 2)
    (r : Fin i) :
    extendUPrev uPrev uMid ⟨m + r.1, Nat.add_lt_add_left r.2 m⟩ = uMid r := by
  have hnot : ¬ (m + r.1 < m) := by omega
  rw [extendUPrev_def]
  dsimp only
  simp only [hnot, ↓reduceDIte]
  exact congrArg uMid (Fin.ext (by dsimp; omega))

/-- Candidate subset of `wpPathFinset T φ uPrev` whose transition inner products at phases
`φ, φ + 1, ..., φ + i` match `uBar : Fin (i + 1) → ZMod 2`. -/
def recMaxBranchFinset {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) (i : ℕ) (hi : φ.1 + i < l)
    (uBar : Fin (i + 1) → ZMod 2) : Finset (Fin (windowHorizon T φ + 1) → ZMod 2) :=
  (wpPathFinset T φ uPrev).filter fun v ↦ ∀ r : Fin (i + 1),
    (∑ s : Fin (windowHorizon T φ + 1),
      v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩
        ⟨φ.1 + r.1, by omega⟩) = uBar r

/-- Definitional unfolding of `recMaxBranchFinset`. -/
theorem recMaxBranchFinset_def {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) (i : ℕ) (hi : φ.1 + i < l)
    (uBar : Fin (i + 1) → ZMod 2) :
    recMaxBranchFinset T φ uPrev i hi uBar =
      (wpPathFinset T φ uPrev).filter fun v ↦ ∀ r : Fin (i + 1),
        (∑ s : Fin (windowHorizon T φ + 1),
          v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩
            ⟨φ.1 + r.1, by omega⟩) = uBar r := by
  rfl

/-- Membership characterization for `recMaxBranchFinset`. -/
@[simp, grind =]
theorem mem_recMaxBranchFinset_iff {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) (i : ℕ) (hi : φ.1 + i < l)
    (uBar : Fin (i + 1) → ZMod 2) (v : Fin (windowHorizon T φ + 1) → ZMod 2) :
    v ∈ recMaxBranchFinset T φ uPrev i hi uBar ↔
      v ∈ wpPathFinset T φ uPrev ∧ ∀ r : Fin (i + 1),
        (∑ s : Fin (windowHorizon T φ + 1),
          v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩
            ⟨φ.1 + r.1, by omega⟩) = uBar r := by
  simp [recMaxBranchFinset_def]

/-- Exact identification of `recMaxBranchFinset` with `wpBranchPathFinset` at phase `φ + i` under
constant horizon `windowHorizon T ⟨φ.1 + i, hi⟩ = windowHorizon T φ`. -/
theorem recMaxBranchFinset_eq_map_wpBranchPathFinset {l : ℕ}
    (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) (uPrev : Fin φ.1 → ZMod 2)
    (i : ℕ) (hi : φ.1 + i < l)
    (hhor : windowHorizon T ⟨φ.1 + i, hi⟩ = windowHorizon T φ)
    (uBar : Fin (i + 1) → ZMod 2) :
    recMaxBranchFinset T φ uPrev i hi uBar =
      (wpBranchPathFinset T ⟨φ.1 + i, hi⟩ (extendUPrev uPrev (Fin.init uBar))
        (uBar (Fin.last i))).map (castHorizonPath hhor).toEmbedding := by
  let φ' : Fin l := ⟨φ.1 + i, hi⟩
  let e : Fin (windowHorizon T φ' + 1) ≃ Fin (windowHorizon T φ + 1) :=
    finCongr (congrArg (· + 1) hhor)
  have hsum_eq : ∀ (w : Fin (windowHorizon T φ' + 1) → ZMod 2) (ψ : Fin l),
      (∑ s : Fin (windowHorizon T φ + 1),
        castHorizonPath hhor w s *
          T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ ψ) =
      (∑ s : Fin (windowHorizon T φ' + 1),
        w s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ') T φ')⟩ ψ) := by
    intro w ψ
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [castHorizonPath_apply]
    rfl
  ext v
  rw [Finset.mem_map]
  constructor
  · intro hv
    rw [mem_recMaxBranchFinset_iff, mem_wpPathFinset_iff] at hv
    let w : Fin (windowHorizon T φ' + 1) → ZMod 2 := (castHorizonPath hhor).symm v
    have hw_to_v : castHorizonPath hhor w = v := (castHorizonPath hhor).apply_symm_apply v
    refine ⟨w, ?_, hw_to_v⟩
    rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff]
    have hw_sum : ∀ ψ : Fin l,
        (∑ s : Fin (windowHorizon T φ' + 1),
          w s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ') T φ')⟩ ψ) =
        (∑ s : Fin (windowHorizon T φ + 1),
          v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ ψ) := by
      intro ψ
      rw [← hsum_eq w ψ, hw_to_v]
    refine ⟨fun ψ hψ ↦ ?_, ?_⟩
    · rw [hw_sum ψ]
      by_cases hlt : ψ.1 < φ.1
      · rw [extendUPrev_of_lt _ _ ⟨ψ.1, hψ⟩ hlt]
        exact hv.1 ψ hlt
      · have hr_lt : ψ.1 - φ.1 < i := by change ψ.1 < φ.1 + i at hψ; omega
        let r : Fin i := ⟨ψ.1 - φ.1, hr_lt⟩
        have hψ_eq : ψ = ⟨φ.1 + r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        have hk_eq : (⟨ψ.1, hψ⟩ : Fin (φ.1 + i)) = ⟨φ.1 + r.1, Nat.add_lt_add_left r.2 φ.1⟩ :=
          Fin.ext (by dsimp [r]; omega)
        have h1 : (∑ s : Fin (windowHorizon T φ + 1),
            v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ ψ) =
            uBar r.castSucc := by
          rw [hψ_eq]
          exact hv.2 r.castSucc
        have h2 : extendUPrev uPrev (Fin.init uBar) ⟨ψ.1, hψ⟩ = uBar r.castSucc := by
          rw [hk_eq, extendUPrev_add, Fin.init_def]
        exact h1.trans h2.symm
    · rw [hw_sum φ']
      exact hv.2 (Fin.last i)
  · rintro ⟨w, hw, rfl⟩
    rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff] at hw
    rw [mem_recMaxBranchFinset_iff, mem_wpPathFinset_iff]
    simp only [Equiv.coe_toEmbedding]
    refine ⟨fun ψ hψ ↦ ?_, fun r ↦ ?_⟩
    · rw [hsum_eq w ψ]
      have hψ' : ψ.1 < φ'.1 := by change ψ.1 < φ.1 + i; omega
      exact (hw.1 ψ hψ').trans (extendUPrev_of_lt _ _ ⟨ψ.1, hψ'⟩ hψ)
    · rw [hsum_eq w ⟨φ.1 + r.1, by omega⟩]
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r₀, rfl⟩ | rfl
      · have hψ' : φ.1 + r₀.1 < φ'.1 := Nat.add_lt_add_left r₀.2 φ.1
        exact (hw.1 ⟨φ.1 + r₀.1, by omega⟩ hψ').trans (by simp [Fin.init_def])
      · exact hw.2

/-- Nonemptiness of `recMaxBranchFinset` when `IsUnit T` and `h_{φ + i} = h_φ`. -/
theorem recMaxBranchFinset_nonempty {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin l) (uPrev : Fin φ.1 → ZMod 2) (i : ℕ) (hi : φ.1 + i < l)
    (hhor : windowHorizon T ⟨φ.1 + i, hi⟩ = windowHorizon T φ)
    (uBar : Fin (i + 1) → ZMod 2) :
    (recMaxBranchFinset T φ uPrev i hi uBar).Nonempty := by
  rw [recMaxBranchFinset_eq_map_wpBranchPathFinset T φ uPrev i hi hhor uBar, Finset.map_nonempty]
  exact wpBranchPathFinset_nonempty hT ⟨φ.1 + i, hi⟩ _ _

/-- Partition of `recMaxBranchFinset` at step `i` into its `0` and `1` extensions at step
`i + 1`. -/
theorem recMaxBranchFinset_eq_union_succ {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (φ : Fin l) (uPrev : Fin φ.1 → ZMod 2) {i : ℕ} (hi1 : φ.1 + (i + 1) < l)
    (uBar : Fin (i + 1) → ZMod 2) :
    recMaxBranchFinset T φ uPrev i (by omega) uBar =
      recMaxBranchFinset T φ uPrev (i + 1) hi1 (Fin.snoc uBar 0) ∪
        recMaxBranchFinset T φ uPrev (i + 1) hi1 (Fin.snoc uBar 1) := by
  ext v
  simp only [Finset.mem_union, mem_recMaxBranchFinset_iff]
  constructor
  · rintro ⟨hv, hbar⟩
    set val := ∑ s : Fin (windowHorizon T φ + 1),
      v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩
        ⟨φ.1 + (i + 1), hi1⟩
    rcases zmod2_zero_or_one val with h0 | h1
    · left
      refine ⟨hv, fun r ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r₀, rfl⟩ | rfl
      · simpa [Fin.snoc_castSucc] using hbar r₀
      · simpa [Fin.snoc_last] using h0
    · right
      refine ⟨hv, fun r ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r₀, rfl⟩ | rfl
      · simpa [Fin.snoc_castSucc] using hbar r₀
      · simpa [Fin.snoc_last] using h1
  · rintro (⟨hv, hbar⟩ | ⟨hv, hbar⟩)
    · exact ⟨hv, fun r ↦ by simpa [Fin.snoc_castSucc] using hbar r.castSucc⟩
    · exact ⟨hv, fun r ↦ by simpa [Fin.snoc_castSucc] using hbar r.castSucc⟩

/-- Specification of the recursive-maximum array $M_i[\bar u_\phi^{\phi+i-1}.b]$: maximum of
`arikanPathScore t (windowHorizon T φ) v llr` over `recMaxBranchFinset`. -/
noncomputable def recMaxSpec {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    (i : ℕ) (hi : φ.1 + i < 2 ^ t) (uBar : Fin (i + 1) → ZMod 2) : ℝ :=
  let S := recMaxBranchFinset T φ uPrev i hi uBar
  if hS : S.Nonempty then S.sup' hS (fun v ↦ arikanPathScore t (windowHorizon T φ) v llr) else 0

/-- Definitional unfolding of `recMaxSpec`. -/
theorem recMaxSpec_def {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    (i : ℕ) (hi : φ.1 + i < 2 ^ t) (uBar : Fin (i + 1) → ZMod 2) :
    recMaxSpec T φ uPrev llr i hi uBar =
      let S := recMaxBranchFinset T φ uPrev i hi uBar
      if hS : S.Nonempty then
        S.sup' hS (fun v ↦ arikanPathScore t (windowHorizon T φ) v llr)
      else 0 := by
  rfl

/-- Explicit `Finset.sup'` form of `recMaxSpec` when `IsUnit T` and `h_{φ + i} = h_φ`. -/
theorem recMaxSpec_eq_sup' {t : ℕ} {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    (i : ℕ) (hi : φ.1 + i < 2 ^ t)
    (hhor : windowHorizon T ⟨φ.1 + i, hi⟩ = windowHorizon T φ)
    (uBar : Fin (i + 1) → ZMod 2) :
    recMaxSpec T φ uPrev llr i hi uBar =
      (recMaxBranchFinset T φ uPrev i hi uBar).sup'
        (recMaxBranchFinset_nonempty hT φ uPrev i hi hhor uBar)
        (fun v ↦ arikanPathScore t (windowHorizon T φ) v llr) := by
  rw [recMaxSpec_def]
  dsimp only
  split_ifs with hS
  · rfl
  · exact False.elim (hS (recMaxBranchFinset_nonempty hT φ uPrev i hi hhor uBar))

/-- One-step maximization identity `M_i[uBar] = max(M_{i+1}[uBar.0], M_{i+1}[uBar.1])` under
`IsUnit T` and `h_{φ + i + 1} = h_φ`. -/
theorem recMaxSpec_eq_max_succ {t : ℕ} {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    {i : ℕ} (hi1 : φ.1 + (i + 1) < 2 ^ t)
    (hhor1 : windowHorizon T ⟨φ.1 + (i + 1), hi1⟩ = windowHorizon T φ)
    (uBar : Fin (i + 1) → ZMod 2) :
    recMaxSpec T φ uPrev llr i (by omega) uBar =
      max (recMaxSpec T φ uPrev llr (i + 1) hi1 (Fin.snoc uBar 0))
          (recMaxSpec T φ uPrev llr (i + 1) hi1 (Fin.snoc uBar 1)) := by
  have hhor0 : windowHorizon T ⟨φ.1 + i, by omega⟩ = windowHorizon T φ :=
    (windowHorizon_add_eq_iff T φ hi1).mp hhor1 i (Nat.le_succ i)
  have hne0 := recMaxBranchFinset_nonempty hT φ uPrev (i + 1) hi1 hhor1 (Fin.snoc uBar 0)
  have hne1 := recMaxBranchFinset_nonempty hT φ uPrev (i + 1) hi1 hhor1 (Fin.snoc uBar 1)
  rw [recMaxSpec_eq_sup' hT φ uPrev llr i (by omega) hhor0 uBar,
    recMaxSpec_eq_sup' hT φ uPrev llr (i + 1) hi1 hhor1 (Fin.snoc uBar 0),
    recMaxSpec_eq_sup' hT φ uPrev llr (i + 1) hi1 hhor1 (Fin.snoc uBar 1),
    ← Finset.sup'_union hne0 hne1]
  have hunion := recMaxBranchFinset_eq_union_succ T φ uPrev hi1 uBar
  congr 1

private noncomputable def recMaxComputeAux {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t))
    (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ) (q : ℕ) (hq : φ.1 + q < 2 ^ t) :
    (rem : ℕ) → (i : ℕ) → (i + rem = q) → (Fin (i + 1) → ZMod 2) → ℝ
  | 0, i, _, uBar => recMaxSpec T φ uPrev llr i (by omega) uBar
  | rem + 1, i, _, uBar =>
    max (recMaxComputeAux T φ uPrev llr q hq rem (i + 1) (by omega) (Fin.snoc uBar 0))
        (recMaxComputeAux T φ uPrev llr q hq rem (i + 1) (by omega) (Fin.snoc uBar 1))

private lemma recMaxComputeAux_congr_rem {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t))
    (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ) (q : ℕ) (hq : φ.1 + q < 2 ^ t)
    {r₁ r₂ : ℕ} (hr : r₁ = r₂) (i : ℕ) (h₁ : i + r₁ = q) (h₂ : i + r₂ = q)
    (uBar : Fin (i + 1) → ZMod 2) :
    recMaxComputeAux T φ uPrev llr q hq r₁ i h₁ uBar =
      recMaxComputeAux T φ uPrev llr q hq r₂ i h₂ uBar := by
  subst hr; rfl

/-- Bottom-up recursive evaluation of $M_i[\bar u_\phi^{\phi+i-1}.b]$ starting from the base
array $M_q$ and folding pairwise maxima down to any `i ≤ q`. -/
noncomputable def recMaxCompute {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    (q : ℕ) (hq : φ.1 + q < 2 ^ t) (i : ℕ) (hi : i ≤ q) (uBar : Fin (i + 1) → ZMod 2) : ℝ :=
  recMaxComputeAux T φ uPrev llr q hq (q - i) i (Nat.add_sub_of_le hi) uBar

/-- Base equation `recMaxCompute ... q = recMaxSpec ... q` at the end of the constant-horizon run.
-/
@[simp, grind =]
theorem recMaxCompute_base {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    (q : ℕ) (hq : φ.1 + q < 2 ^ t) (uBar : Fin (q + 1) → ZMod 2) :
    recMaxCompute T φ uPrev llr q hq q le_rfl uBar =
      recMaxSpec T φ uPrev llr q hq uBar := by
  rw [recMaxCompute, recMaxComputeAux_congr_rem T φ uPrev llr q hq (Nat.sub_self q) q _
    (Nat.add_zero q) uBar]
  rfl

/-- Recursive step equation `recMaxCompute ... i uBar = max (recMaxCompute ... (i + 1) (uBar.0))
(recMaxCompute ... (i + 1) (uBar.1))` for `i + 1 ≤ q`. -/
theorem recMaxCompute_step {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    (q : ℕ) (hq : φ.1 + q < 2 ^ t) {i : ℕ} (hi : i + 1 ≤ q)
    (uBar : Fin (i + 1) → ZMod 2) :
    recMaxCompute T φ uPrev llr q hq i (Nat.le_of_succ_le hi) uBar =
      max (recMaxCompute T φ uPrev llr q hq (i + 1) hi (Fin.snoc uBar 0))
          (recMaxCompute T φ uPrev llr q hq (i + 1) hi (Fin.snoc uBar 1)) := by
  rw [recMaxCompute, recMaxComputeAux_congr_rem T φ uPrev llr q hq
    (show q - i = (q - (i + 1)) + 1 by omega) i _ (by omega) uBar]
  rfl

/-- Exact agreement `recMaxCompute = recMaxSpec` at every step `i ≤ q` whenever `IsUnit T` and
`windowHorizon T ⟨φ.1 + q, hq⟩ = windowHorizon T φ`. -/
theorem recMaxCompute_eq_recMaxSpec {t : ℕ} {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    (q : ℕ) (hq : φ.1 + q < 2 ^ t)
    (hhor : windowHorizon T ⟨φ.1 + q, hq⟩ = windowHorizon T φ)
    (i : ℕ) (hi : i ≤ q) (uBar : Fin (i + 1) → ZMod 2) :
    recMaxCompute T φ uPrev llr q hq i hi uBar =
      recMaxSpec T φ uPrev llr i (by omega) uBar := by
  have haux : ∀ (rem j : ℕ) (hrem : j + rem = q) (w : Fin (j + 1) → ZMod 2),
      recMaxComputeAux T φ uPrev llr q hq rem j hrem w =
        recMaxSpec T φ uPrev llr j (by omega) w := by
    intro rem
    induction rem with
    | zero =>
      intro j hrem w
      rfl
    | succ rem ih =>
      intro j hrem w
      change max (recMaxComputeAux T φ uPrev llr q hq rem (j + 1) _ (Fin.snoc w 0))
          (recMaxComputeAux T φ uPrev llr q hq rem (j + 1) _ (Fin.snoc w 1)) = _
      rw [ih (j + 1) (by omega) (Fin.snoc w 0), ih (j + 1) (by omega) (Fin.snoc w 1)]
      have hhor1 : windowHorizon T ⟨φ.1 + (j + 1), by omega⟩ = windowHorizon T φ :=
        (windowHorizon_add_eq_iff T φ hq).mp hhor (j + 1) (by omega)
      exact (recMaxSpec_eq_max_succ hT φ uPrev llr (by omega) hhor1 w).symm
  exact haux (q - i) i (Nat.add_sub_of_le hi) uBar

private lemma arikanPathScore_horizon_cast {t h₁ h₂ : ℕ} (hh : h₁ = h₂)
    (w : Fin (h₁ + 1) → ZMod 2) (llr : Fin (2 ^ t) → ℝ) :
    arikanPathScore t h₂ (castHorizonPath hh w) llr = arikanPathScore t h₁ w llr := by
  subst hh
  rfl

/-- **One-subtraction LLR extraction from recursive maxima**: for any invertible kernel `K` with
constant horizon across phases `φ, ..., φ + q`, the window-processed approximate LLR at phase
`φ + i` (`i ≤ q`) equals `M_i[uHatMid.0] - M_i[uHatMid.1]`. -/
theorem windowApproxBitLLR_eq_recMaxCompute_sub {Y : Type*} {t : ℕ}
    (W : ZMod 2 → Y → ℝ) (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (hK : IsUnit K)
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (yOut : Fin (2 ^ t) → Y)
    (q : ℕ) (hq : φ.1 + q < 2 ^ t)
    (hhor : windowHorizon (transitionMatrix K) ⟨φ.1 + q, hq⟩ =
      windowHorizon (transitionMatrix K) φ)
    (i : ℕ) (hi : i ≤ q) (uHatMid : Fin i → ZMod 2) :
    let llr : Fin (2 ^ t) → ℝ := fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))
    windowApproxBitLLR W K ⟨φ.1 + i, by omega⟩ (extendUPrev uPrev uHatMid) yOut =
      recMaxCompute (transitionMatrix K) φ uPrev llr q hq i hi (Fin.snoc uHatMid 0) -
        recMaxCompute (transitionMatrix K) φ uPrev llr q hq i hi (Fin.snoc uHatMid 1) := by
  intro llr
  let T := transitionMatrix K
  have hT : IsUnit T := isUnit_transitionMatrix hK
  let φ' : Fin (2 ^ t) := ⟨φ.1 + i, by omega⟩
  have hhor_i : windowHorizon T φ' = windowHorizon T φ :=
    (windowHorizon_add_eq_iff T φ hq).mp hhor i hi
  rw [windowApproxBitLLR_eq_sub W K hK φ' (extendUPrev uPrev uHatMid) yOut,
    recMaxCompute_eq_recMaxSpec hT φ uPrev llr q hq hhor i hi (Fin.snoc uHatMid 0),
    recMaxCompute_eq_recMaxSpec hT φ uPrev llr q hq hhor i hi (Fin.snoc uHatMid 1)]
  have hbranch : ∀ b : ZMod 2,
      (wpBranchPathFinset T φ' (extendUPrev uPrev uHatMid) b).sup'
        (wpBranchPathFinset_nonempty hT φ' (extendUPrev uPrev uHatMid) b)
        (fun w ↦ arikanPathScore t (windowHorizon T φ') w llr) =
      recMaxSpec T φ uPrev llr i (by omega) (Fin.snoc uHatMid b) := by
    intro b
    rw [recMaxSpec_eq_sup' hT φ uPrev llr i (by omega) hhor_i (Fin.snoc uHatMid b)]
    have hset := recMaxBranchFinset_eq_map_wpBranchPathFinset T φ uPrev i (by omega) hhor_i
      (Fin.snoc uHatMid b)
    have hinit : Fin.init (Fin.snoc uHatMid b : Fin (i + 1) → ZMod 2) = uHatMid := by
      ext k; simp [Fin.init_def, Fin.snoc_castSucc]
    have hlast : (Fin.snoc uHatMid b : Fin (i + 1) → ZMod 2) (Fin.last i) = b := by
      simp [Fin.snoc_last]
    rw [hinit, hlast] at hset
    rw [Finset.sup'_congr
        (recMaxBranchFinset_nonempty hT φ uPrev i (by omega) hhor_i (Fin.snoc uHatMid b))
        hset fun _ _ ↦ rfl,
      Finset.sup'_map]
    refine Finset.sup'_congr (wpBranchPathFinset_nonempty hT φ' (extendUPrev uPrev uHatMid) b) rfl
      fun w _ ↦ ?_
    simp only [Function.comp_def, Equiv.coe_toEmbedding]
    exact (arikanPathScore_horizon_cast hhor_i w llr).symm
  rw [hbranch 0, hbranch 1]

/-! ### 3. Reusing of Maximums from the Previous Phase (Section V-C) -/

private lemma filter_le_succ_eq_insert {l : ℕ} (φ : Fin l) (hφ1 : φ.1 + 1 < l) :
    (Finset.univ.filter fun ψ : Fin l ↦ ψ.1 ≤ (⟨φ.1 + 1, hφ1⟩ : Fin l).1) =
      insert (⟨φ.1 + 1, hφ1⟩ : Fin l) (Finset.univ.filter fun ψ : Fin l ↦ ψ.1 ≤ φ.1) := by
  ext ψ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- Column-tail identification `τ_{φ + 1} = h_φ + 1` whenever `h_{φ + 1} = h_φ + 1`. -/
theorem tauIndex_succ_eq_of_horizon_succ {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (φ : Fin l) (hφ1 : φ.1 + 1 < l)
    (hhor : windowHorizon T ⟨φ.1 + 1, hφ1⟩ = windowHorizon T φ + 1) :
    tauIndex T ⟨φ.1 + 1, hφ1⟩ = windowHorizon T φ + 1 := by
  have hsup : windowHorizon T ⟨φ.1 + 1, hφ1⟩ =
      tauIndex T ⟨φ.1 + 1, hφ1⟩ ⊔ windowHorizon T φ := by
    rw [windowHorizon_def, filter_le_succ_eq_insert φ hφ1, Finset.sup_insert, ← windowHorizon_def]
  rw [hhor] at hsup
  change _ = max (tauIndex T ⟨φ.1 + 1, hφ1⟩) (windowHorizon T φ) at hsup; omega

/-- Canonical decoding-window invariance `D_{φ + 1} = D_φ` whenever `h_{φ + 1} = h_φ + 1`. -/
theorem decodingWindow_succ_eq {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (φ : Fin l) (hφ1 : φ.1 + 1 < l)
    (hhor : windowHorizon T ⟨φ.1 + 1, hφ1⟩ = windowHorizon T φ + 1) :
    decodingWindow T ⟨φ.1 + 1, hφ1⟩ = decodingWindow T φ := by
  have hτ := tauIndex_succ_eq_of_horizon_succ T φ hφ1 hhor
  ext s; simp only [mem_decodingWindow_iff, hhor]
  refine ⟨fun ⟨hs, hne⟩ ↦ ?_, fun ⟨hs, hne⟩ ↦ ⟨by omega, fun ψ hψ ↦ ?_⟩⟩
  · have hs_ne : s ≠ windowHorizon T φ + 1 := fun heq ↦
      hne ⟨φ.1 + 1, hφ1⟩ le_rfl (hτ.trans heq.symm)
    exact ⟨by omega, fun ψ hψ ↦ hne ψ (Nat.le_succ_of_le hψ)⟩
  · rcases Nat.lt_or_eq_of_le (show ψ.1 ≤ φ.1 + 1 from hψ) with hlt | heq
    · exact hne ψ (Nat.lt_succ_iff.mp hlt)
    · rw [show ψ = ⟨φ.1 + 1, hφ1⟩ from Fin.ext heq, hτ]; omega

/-- Minimum-span variable identification `ω_{φ + 1} = h_φ + 1` whenever `IsUnit T` and
`h_{φ + 1} = h_φ + 1`. -/
theorem minSpanWindowVarIndex_succ_eq_of_horizon_succ {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T) (φ : Fin l) (hφ1 : φ.1 + 1 < l)
    (hhor : windowHorizon T ⟨φ.1 + 1, hφ1⟩ = windowHorizon T φ + 1) :
    (minSpanWindowVarIndex (minSpanMatrix T) ⟨φ.1 + 1, hφ1⟩).1 = windowHorizon T φ + 1 := by
  have hsup : windowHorizon T ⟨φ.1 + 1, hφ1⟩ =
      (minSpanWindowVarIndex (minSpanMatrix T) ⟨φ.1 + 1, hφ1⟩).1 ⊔ windowHorizon T φ := by
    rw [windowHorizon_eq_sup_minSpanWindowVarIndex hT ⟨φ.1 + 1, hφ1⟩,
      filter_le_succ_eq_insert φ hφ1, Finset.sup_insert,
      ← windowHorizon_eq_sup_minSpanWindowVarIndex hT φ]
  rw [hhor] at hsup
  change _ = max (minSpanWindowVarIndex (minSpanMatrix T) ⟨φ.1 + 1, hφ1⟩).1 (windowHorizon T φ)
    at hsup; omega

/-- Minimum-span decoding-window invariance `D_{φ + 1} = D_φ` whenever `IsUnit T` and
`h_{φ + 1} = h_φ + 1`. -/
theorem minSpanDecodingWindow_succ_eq {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin l) (hφ1 : φ.1 + 1 < l)
    (hhor : windowHorizon T ⟨φ.1 + 1, hφ1⟩ = windowHorizon T φ + 1) :
    minSpanDecodingWindow T ⟨φ.1 + 1, hφ1⟩ = minSpanDecodingWindow T φ := by
  have hω := minSpanWindowVarIndex_succ_eq_of_horizon_succ hT φ hφ1 hhor
  ext s; simp only [mem_minSpanDecodingWindow_iff, hhor]
  refine ⟨fun ⟨hs, hne⟩ ↦ ?_, fun ⟨hs, hne⟩ ↦ ⟨by omega, fun ψ hψ ↦ ?_⟩⟩
  · have hs_ne : s ≠ windowHorizon T φ + 1 := fun heq ↦
      hne ⟨φ.1 + 1, hφ1⟩ le_rfl (hω.trans heq.symm)
    exact ⟨by omega, fun ψ hψ ↦ hne ψ (Nat.le_succ_of_le hψ)⟩
  · rcases Nat.lt_or_eq_of_le (show ψ.1 ≤ φ.1 + 1 from hψ) with hlt | heq
    · exact hne ψ (Nat.lt_succ_iff.mp hlt)
    · rw [show ψ = ⟨φ.1 + 1, hφ1⟩ from Fin.ext heq, hω]; omega

/-- Cardinality invariance `|(minSpanDecodingWindow T (φ + 1))| = |(minSpanDecodingWindow T φ)|`
whenever `IsUnit T` and `h_{φ + 1} = h_φ + 1`. -/
theorem card_minSpanDecodingWindow_succ_eq {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin l) (hφ1 : φ.1 + 1 < l)
    (hhor : windowHorizon T ⟨φ.1 + 1, hφ1⟩ = windowHorizon T φ + 1) :
    (minSpanDecodingWindow T ⟨φ.1 + 1, hφ1⟩).card = (minSpanDecodingWindow T φ).card :=
  congrArg Finset.card (minSpanDecodingWindow_succ_eq hT φ hφ1 hhor)

private lemma matrix_apply_succ_windowHorizon_eq_zero {l : ℕ}
    (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ ψ : Fin l) (hψ : ψ.1 ≤ φ.1)
    (hh1 : windowHorizon T φ + 1 < l) :
    T ⟨windowHorizon T φ + 1, hh1⟩ ψ = 0 := by
  by_contra hne
  have h1 : windowHorizon T φ + 1 ≤ tauIndex T ψ := by
    rw [tauIndex_def]
    have hm : (⟨windowHorizon T φ + 1, hh1⟩ : Fin l) ∈ Finset.univ.filter (fun s ↦ T s ψ ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact Finset.le_sup (f := Fin.val) hm
  have h2 := le_trans (tauIndex_le_windowHorizon T ψ) (windowHorizon_mono T hψ)
  omega

private lemma sum_horizon_succ_eq_prefix {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (φ : Fin l) {hφ1 : φ.1 + 1 < l}
    (hhor : windowHorizon T ⟨φ.1 + 1, hφ1⟩ = windowHorizon T φ + 1)
    (w : Fin (windowHorizon T ⟨φ.1 + 1, hφ1⟩ + 1) → ZMod 2)
    {ψ : Fin l} (hψ : ψ.1 ≤ φ.1) :
    (∑ s : Fin (windowHorizon T ⟨φ.1 + 1, hφ1⟩ + 1),
      w s * T ⟨s.1, Nat.lt_of_lt_of_le s.2
        (windowHorizon_lt (Fin.pos ⟨φ.1 + 1, hφ1⟩) T ⟨φ.1 + 1, hφ1⟩)⟩ ψ) =
    ∑ s : Fin (windowHorizon T φ + 1),
      (castHorizonPath hhor w s.castSucc) *
        T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ ψ := by
  let φ' : Fin l := ⟨φ.1 + 1, hφ1⟩
  have hh1 : windowHorizon T φ + 1 < l := hhor ▸ windowHorizon_lt (Fin.pos φ') T φ'
  let e : Fin (windowHorizon T φ' + 1) ≃ Fin ((windowHorizon T φ + 1) + 1) :=
    finCongr (congrArg (· + 1) hhor)
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
  have hlast0 : w (e.symm (Fin.last (windowHorizon T φ + 1))) *
      T ⟨(e.symm (Fin.last (windowHorizon T φ + 1))).1,
        Nat.lt_of_lt_of_le (e.symm (Fin.last (windowHorizon T φ + 1))).2
          (windowHorizon_lt (Fin.pos φ') T φ')⟩ ψ = 0 := by
    rw [show (⟨(e.symm (Fin.last (windowHorizon T φ + 1))).1, _⟩ : Fin l) =
        ⟨windowHorizon T φ + 1, hh1⟩ from Fin.ext rfl,
      matrix_apply_succ_windowHorizon_eq_zero T φ ψ hψ hh1, mul_zero]
  rw [hlast0, add_zero]
  exact Finset.sum_congr rfl fun s _ ↦ by simp only [castHorizonPath_apply]; rfl

/-- **Repaired maximum-reuse theorem**: when `K` is invertible and `h_{φ + 1} = h_φ + 1`, choosing
`a ∈ ZMod 2` first so `scPathPenalty (arikanLLR t (h_φ + 1) vBar llr) a = 0` on a maximizer
`vBar ∈ wpBranchPathFinset T φ uPrev uHat` and setting `b` to the phase-`(φ + 1)` transition value
of `vExt = vBar.a` yields `vExt ∈ wpBranchPathFinset T (φ + 1) (uPrev.uHat) b`, preserves the path
score `R_y(vExt) = R_y(vBar)`, and attains the exact branch maximum on
`wpBranchPathFinset T (φ + 1) (uPrev.uHat) b`. -/
theorem max_reuse_branch_sup_eq {t : ℕ}
    {K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)} (hK : IsUnit K)
    (φ : Fin (2 ^ t)) (hφ1 : φ.1 + 1 < 2 ^ t)
    (hhor : windowHorizon (transitionMatrix K) ⟨φ.1 + 1, hφ1⟩ =
      windowHorizon (transitionMatrix K) φ + 1)
    (uPrev : Fin φ.1 → ZMod 2) (uHat : ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    {vBar : Fin (windowHorizon (transitionMatrix K) φ + 1) → ZMod 2}
    (hvBar : vBar ∈ wpBranchPathFinset (transitionMatrix K) φ uPrev uHat)
    (hmax : arikanPathScore t (windowHorizon (transitionMatrix K) φ) vBar llr =
      (wpBranchPathFinset (transitionMatrix K) φ uPrev uHat).sup'
        (wpBranchPathFinset_nonempty (isUnit_transitionMatrix hK) φ uPrev uHat)
        (fun v ↦ arikanPathScore t (windowHorizon (transitionMatrix K) φ) v llr))
    {a : ZMod 2}
    (ha : scPathPenalty
      (arikanLLR t (windowHorizon (transitionMatrix K) φ + 1) vBar llr) a = 0) :
    let T := transitionMatrix K
    let φ' : Fin (2 ^ t) := ⟨φ.1 + 1, hφ1⟩
    let vExt : Fin (windowHorizon T φ' + 1) → ZMod 2 :=
      castHorizonPath hhor.symm (Fin.snoc vBar a)
    let b : ZMod 2 := ∑ s : Fin (windowHorizon T φ' + 1),
      vExt s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ') T φ')⟩ φ'
    vExt ∈ wpBranchPathFinset T φ' (Fin.snoc uPrev uHat) b ∧
      arikanPathScore t (windowHorizon T φ') vExt llr =
        arikanPathScore t (windowHorizon T φ) vBar llr ∧
      (wpBranchPathFinset T φ' (Fin.snoc uPrev uHat) b).sup'
        (wpBranchPathFinset_nonempty (isUnit_transitionMatrix hK) φ' (Fin.snoc uPrev uHat) b)
        (fun w ↦ arikanPathScore t (windowHorizon T φ') w llr) =
        arikanPathScore t (windowHorizon T φ) vBar llr := by
  intro T φ' vExt b
  have hT : IsUnit T := isUnit_transitionMatrix hK
  have hvBar_mem := (mem_wpBranchPathFinset_iff T φ uPrev uHat vBar).mp hvBar
  have hvBar_path := (mem_wpPathFinset_iff T φ uPrev vBar).mp hvBar_mem.1
  have hcast : castHorizonPath hhor vExt = Fin.snoc vBar a :=
    (castHorizonPath hhor.symm).symm_apply_apply (Fin.snoc vBar a)
  have hvExt_init : ∀ s : Fin (windowHorizon T φ + 1),
      castHorizonPath hhor vExt s.castSucc = vBar s := fun s ↦ by
    rw [hcast, Fin.snoc_castSucc]
  have hvExt_mem : vExt ∈ wpBranchPathFinset T φ' (Fin.snoc uPrev uHat) b := by
    rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff]
    refine ⟨fun ψ hψ ↦ ?_, rfl⟩
    have hψle : ψ.1 ≤ φ.1 := Nat.lt_succ_iff.mp hψ
    rw [sum_horizon_succ_eq_prefix T φ hhor vExt hψle]
    simp_rw [hvExt_init]
    rcases Nat.lt_or_eq_of_le hψle with hlt | heq
    · rw [show (⟨ψ.1, hψ⟩ : Fin (φ.1 + 1)) = (⟨ψ.1, hlt⟩ : Fin φ.1).castSucc from Fin.ext rfl,
        Fin.snoc_castSucc]
      exact hvBar_path ψ hlt
    · have h1 : (∑ s : Fin (windowHorizon T φ + 1),
          vBar s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ ψ) =
          uHat := by rw [show ψ = φ from Fin.ext heq]; exact hvBar_mem.2
      have h2 : (Fin.snoc uPrev uHat : Fin (φ.1 + 1) → ZMod 2) ⟨ψ.1, hψ⟩ = uHat := by
        rw [show (⟨ψ.1, hψ⟩ : Fin (φ.1 + 1)) = Fin.last φ.1 from Fin.ext heq, Fin.snoc_last]
      exact h1.trans h2.symm
  have hscore_step : ∀ w : Fin (windowHorizon T φ' + 1) → ZMod 2,
      arikanPathScore t (windowHorizon T φ') w llr =
        arikanPathScore t (windowHorizon T φ) (fun s ↦ castHorizonPath hhor w s.castSucc) llr +
        scPathPenalty
          (arikanLLR t (windowHorizon T φ + 1) (fun s ↦ castHorizonPath hhor w s.castSucc) llr)
          (castHorizonPath hhor w (Fin.last (windowHorizon T φ + 1))) := fun w ↦ by
    rw [← arikanPathScore_horizon_cast hhor w llr]
    exact arikanPathScore_succ t (windowHorizon T φ) (castHorizonPath hhor w) llr
  have hvExt_score : arikanPathScore t (windowHorizon T φ') vExt llr =
      arikanPathScore t (windowHorizon T φ) vBar llr := by
    rw [hscore_step vExt, show (fun s ↦ castHorizonPath hhor vExt s.castSucc) = vBar from
      funext hvExt_init, hcast, Fin.snoc_last, ha, add_zero]
  refine ⟨hvExt_mem, hvExt_score, le_antisymm ?_ ?_⟩
  · refine (Finset.sup'_le_iff
      (wpBranchPathFinset_nonempty hT φ' (Fin.snoc uPrev uHat) b) _).mpr fun w hw ↦ ?_
    have hw_path := (mem_wpPathFinset_iff T φ' (Fin.snoc uPrev uHat) w).mp
      ((mem_wpBranchPathFinset_iff T φ' (Fin.snoc uPrev uHat) b w).mp hw).1
    let wInit : Fin (windowHorizon T φ + 1) → ZMod 2 := fun s ↦ castHorizonPath hhor w s.castSucc
    have hwInit_mem : wInit ∈ wpBranchPathFinset T φ uPrev uHat := by
      rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff]
      refine ⟨fun ψ hψ ↦ ?_, ?_⟩
      · have hψ' : ψ.1 < φ.1 + 1 := Nat.lt_succ_of_lt hψ
        exact (sum_horizon_succ_eq_prefix T φ hhor w (le_of_lt hψ)).symm.trans
          ((hw_path ψ hψ').trans (by
            rw [show (⟨ψ.1, hψ'⟩ : Fin (φ.1 + 1)) = (⟨ψ.1, hψ⟩ : Fin φ.1).castSucc from Fin.ext rfl,
              Fin.snoc_castSucc]))
      · have hφ_lt : φ.1 < φ.1 + 1 := Nat.lt_succ_self φ.1
        exact (sum_horizon_succ_eq_prefix T φ hhor w le_rfl).symm.trans
          ((hw_path φ hφ_lt).trans (by
            rw [show (⟨φ.1, hφ_lt⟩ : Fin (φ.1 + 1)) = Fin.last φ.1 from Fin.ext rfl,
              Fin.snoc_last]))
    have hle1 : arikanPathScore t (windowHorizon T φ) wInit llr ≤
        arikanPathScore t (windowHorizon T φ) vBar llr := by
      rw [hmax]
      exact Finset.le_sup' (f := fun v ↦ arikanPathScore t (windowHorizon T φ) v llr) hwInit_mem
    have hle2 := scPathPenalty_nonpos (arikanLLR t (windowHorizon T φ + 1) wInit llr)
      (castHorizonPath hhor w (Fin.last (windowHorizon T φ + 1)))
    rw [hscore_step w]; linarith
  · rw [← hvExt_score]
    exact Finset.le_sup' (f := fun w ↦ arikanPathScore t (windowHorizon T φ') w llr) hvExt_mem

private lemma sum_castHorizonPath {l m : ℕ} (hl : 0 < l)
    (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ ψ : Fin l)
    (hh : windowHorizon T φ = m) (hm : m < l)
    (v : Fin (windowHorizon T φ + 1) → ZMod 2) :
    (∑ s : Fin (windowHorizon T φ + 1),
      v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt hl T φ)⟩ ψ) =
    ∑ s : Fin (m + 1),
      castHorizonPath hh v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 hm⟩ ψ := by
  subst hh; rfl

private lemma eq_elim0 (f : Fin 0 → ZMod 2) : f = Fin.elim0 :=
  Subsingleton.elim f Fin.elim0

private def counterexampleKernel4 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1], ![1, 0, 1, 0], ![1, 1, 1, 1], ![0, 0, 1, 1]]

private def counterexampleTrans4 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 0, 1, 0]]

private lemma isUnit_counterexampleTrans4 : IsUnit counterexampleTrans4 := by
  let τ : Fin (2 ^ 2) → Fin (2 ^ 2) := ![0, 2, 3, 1]
  have hτ : ∀ φ : Fin (2 ^ 2), counterexampleTrans4 (τ φ) φ = 1 ∧
      ∀ s : Fin (2 ^ 2), τ φ < s → counterexampleTrans4 s φ = 0 := fun φ ↦ by
    fin_cases φ <;> refine ⟨by decide, fun s hs ↦ ?_⟩ <;> fin_cases s <;>
      first | exact absurd hs (by decide) | decide
  have hinj : Function.Injective τ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  exact isUnit_of_injective_lastNonzeroRow counterexampleTrans4 τ hτ hinj

private lemma counterexampleTrans4_mul_kernel4 :
    counterexampleTrans4 * counterexampleKernel4 = polarTransformMatrix 2 := by
  ext i j
  have hi : i = ⟨2 * (⟨i.1 / 2, by omega⟩ : Fin (2 ^ 1)).1 + (⟨i.1 % 2, by omega⟩ : Fin 2).1,
      by omega⟩ := Fin.ext (by simp; omega)
  have hj : j = ⟨2 * (⟨j.1 / 2, by omega⟩ : Fin (2 ^ 1)).1 + (⟨j.1 % 2, by omega⟩ : Fin 2).1,
      by omega⟩ := Fin.ext (by simp; omega)
  conv_rhs =>
    rw [hi, hj, polarTransformMatrix_succ_two_mul 1, polarTransformMatrix_one_eq_arikanKernel]
  fin_cases i <;> fin_cases j <;> simp only [arikanKernel_apply] <;> decide

private lemma isPolarizationKernel_counterexampleKernel4 :
    IsPolarizationKernel counterexampleKernel4 := by
  rw [isPolarizationKernel_iff]
  have hunitK : IsUnit counterexampleKernel4 := by
    have hdet : IsUnit (polarTransformMatrix 2).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_polarTransformMatrix 2)
    rw [← congrArg Matrix.det counterexampleTrans4_mul_kernel4, Matrix.det_mul] at hdet
    rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_of_mul_isUnit_right hdet
  refine ⟨hunitK, fun σ htri ↦ ?_⟩
  have hrow3 : ∀ c : Fin 3, σ ⟨c.1, by omega⟩ = 0 ∨ σ ⟨c.1, by omega⟩ = 1 := fun c ↦ by
    have h0 : counterexampleKernel4 3 (σ ⟨c.1, by omega⟩) = 0 :=
      @htri 3 ⟨c.1, by omega⟩ (by change c.1 < 3; exact c.2)
    obtain ⟨j, hj⟩ : ∃ j, σ ⟨c.1, by omega⟩ = j := ⟨_, rfl⟩
    rw [hj] at h0 ⊢
    fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h0 (by decide)
  have h01 : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
  rcases hrow3 0 with ha | ha <;> rcases hrow3 1 with hb | hb <;> rcases hrow3 2 with hc | hc
  all_goals first
    | exact h01 (ha.trans hb.symm) | exact h02 (ha.trans hc.symm) | exact h12 (hb.trans hc.symm)

private lemma transitionMatrix_counterexampleKernel4 :
    transitionMatrix counterexampleKernel4 = counterexampleTrans4 := by
  have hK : IsUnit counterexampleKernel4.det :=
    (Matrix.isUnit_iff_isUnit_det counterexampleKernel4).mp
      isPolarizationKernel_counterexampleKernel4.isUnit
  rw [transitionMatrix_def, ← counterexampleTrans4_mul_kernel4, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hK, Matrix.mul_one]

private lemma lastNonzeroRow_counterexampleTrans4 :
    lastNonzeroRow counterexampleTrans4 = ![0, 2, 3, 1] := by
  ext φ
  have hspec := lastNonzeroRow_spec isUnit_counterexampleTrans4 φ
  obtain ⟨r, hr⟩ : ∃ r, lastNonzeroRow counterexampleTrans4 φ = r := ⟨_, rfl⟩
  rw [hr] at hspec ⊢
  fin_cases φ <;> fin_cases r <;> first
    | rfl
    | exact absurd hspec.1 (by decide)
    | exact absurd (hspec.2 3 (by decide)) (by decide)
    | exact absurd (hspec.2 1 (by decide)) (by decide)

private lemma windowHorizon_counterexampleTrans4 :
    windowHorizon counterexampleTrans4 1 = 2 ∧ windowHorizon counterexampleTrans4 2 = 3 := by
  have h0 : tauIndex counterexampleTrans4 0 = 0 :=
    tauIndex_eq_of_lt counterexampleTrans4 0 0 (by decide)
      (fun s hs ↦ by fin_cases s <;> first | exact absurd hs (by decide) | decide)
  have h1 : tauIndex counterexampleTrans4 1 = 2 :=
    tauIndex_eq_of_lt counterexampleTrans4 1 2 (by decide)
      (fun s hs ↦ by fin_cases s <;> first | exact absurd hs (by decide) | decide)
  have h2 : tauIndex counterexampleTrans4 2 = 3 :=
    tauIndex_eq_of_lt counterexampleTrans4 2 3 (by decide)
      (fun s hs ↦ by fin_cases s <;> exact absurd hs (by decide))
  refine ⟨le_antisymm ?_
      (le_of_eq_of_le h1.symm (tauIndex_le_windowHorizon counterexampleTrans4 1)),
    le_antisymm ?_ (le_of_eq_of_le h2.symm (tauIndex_le_windowHorizon counterexampleTrans4 2))⟩
  · rw [windowHorizon_def]; refine Finset.sup_le fun ψ hψ ↦ ?_
    have hle := (Finset.mem_filter.mp hψ).2
    fin_cases ψ <;> [simp [h0]; simp [h1]; exact absurd hle (by decide);
      exact absurd hle (by decide)]
  · rw [windowHorizon_def]; refine Finset.sup_le fun ψ hψ ↦ ?_
    have hle := (Finset.mem_filter.mp hψ).2
    fin_cases ψ <;> [simp [h0]; simp [h1]; simp [h2]; exact absurd hle (by decide)]

private lemma counterexample_scores :
    let y : Fin (2 ^ 2) → ℝ := ![-2, 1, 8, 9]
    arikanPathScore 2 2 ![0, 0, 0] y = -2 ∧ arikanPathScore 2 2 ![0, 1, 0] y = -1 ∧
      arikanLLR 2 3 ![0, 0, 0] y = 16 ∧ arikanLLR 2 3 ![0, 1, 0] y = 18 := by
  intro y
  have hA0 : arikanLLR 1 0 Fin.elim0 (evenHalf y) = -2 := by
    rw [arikanLLR_succ_even (t := 0) (m := 0), arikanLLR_zero, arikanLLR_zero]
    simp [evenHalf_apply, y, arikanMinSumQ_def, Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0),
      Real.sign_of_pos (by norm_num : (8 : ℝ) > 0)]; norm_num
  have hB0 : arikanLLR 1 0 Fin.elim0 (oddHalf y) = 1 := by
    rw [arikanLLR_succ_even (t := 0) (m := 0), arikanLLR_zero, arikanLLR_zero]
    simp [oddHalf_apply, y, arikanMinSumQ_def, Real.sign_of_pos (by norm_num : (1 : ℝ) > 0),
      Real.sign_of_pos (by norm_num : (9 : ℝ) > 0)]
  have hL0 : arikanLLR 2 0 Fin.elim0 y = -1 := by
    rw [arikanLLR_succ_even (t := 1) (m := 0)]; simp only [eq_elim0]
    rw [hA0, hB0, arikanMinSumQ_def, Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0),
      Real.sign_of_pos (by norm_num : (1 : ℝ) > 0)]; norm_num
  have hA1_0 : arikanLLR 1 1 ![0] (evenHalf y) = 6 := by
    rw [arikanLLR_succ_odd (t := 0) (m := 0), arikanLLR_zero, arikanLLR_zero]
    simp only [evenHalf_apply, oddHalf_apply, show (![0] : Fin 1 → ZMod 2) ⟨2 * 0, by omega⟩ = 0
      from rfl, arikanCheckNodeP_zero, y]; norm_num
  have hB1_0 : arikanLLR 1 1 ![0] (oddHalf y) = 10 := by
    rw [arikanLLR_succ_odd (t := 0) (m := 0), arikanLLR_zero, arikanLLR_zero]
    simp only [evenHalf_apply, oddHalf_apply, show (![0] : Fin 1 → ZMod 2) ⟨2 * 0, by omega⟩ = 0
      from rfl, arikanCheckNodeP_zero, y]; norm_num
  have hA1_1 : arikanLLR 1 1 ![1] (evenHalf y) = 10 := by
    rw [arikanLLR_succ_odd (t := 0) (m := 0), arikanLLR_zero, arikanLLR_zero]
    simp only [evenHalf_apply, oddHalf_apply, show (![1] : Fin 1 → ZMod 2) ⟨2 * 0, by omega⟩ = 1
      from rfl, arikanCheckNodeP_one, y]; norm_num
  have hB1_1 : arikanLLR 1 1 ![1] (oddHalf y) = 8 := by
    rw [arikanLLR_succ_odd (t := 0) (m := 0), arikanLLR_zero, arikanLLR_zero]
    simp only [evenHalf_apply, oddHalf_apply, show (![1] : Fin 1 → ZMod 2) ⟨2 * 0, by omega⟩ = 1
      from rfl, arikanCheckNodeP_one, y]; norm_num
  have hL1_zero : ∀ u : Fin 1 → ZMod 2, u 0 = 0 → arikanLLR 2 1 u y = -1 := fun u hu0 ↦ by
    rw [arikanLLR_succ_odd (t := 1) (m := 0)]; simp only [eq_elim0]; rw [hA0, hB0]
    change arikanCheckNodeP (-2) 1 (u 0) = -1; rw [hu0, arikanCheckNodeP_zero]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [arikanPathScore_succ, arikanPathScore_succ, arikanPathScore_zero]
    have hL2 : arikanLLR 2 2 (fun j : Fin 2 ↦ (![0, 0, 0] : Fin 3 → ZMod 2) j.castSucc) y = 6 := by
      rw [arikanLLR_succ_even (t := 1) (m := 1),
        show (fun k : Fin 1 ↦ _ + _) = (![0] : Fin 1 → ZMod 2) by ext k; fin_cases k; rfl,
        show (fun k : Fin 1 ↦ _) = (![0] : Fin 1 → ZMod 2) by ext k; fin_cases k; rfl,
        hA1_0, hB1_0, arikanMinSumQ_def, Real.sign_of_pos (by norm_num : (6 : ℝ) > 0),
        Real.sign_of_pos (by norm_num : (10 : ℝ) > 0)]; norm_num
    rw [hL2, hL1_zero _ rfl]; simp only [eq_elim0]; rw [hL0]
    change scPathPenalty (-1) 0 + scPathPenalty (-1) 0 + scPathPenalty 6 0 = -2
    simp [scPathPenalty_eq_min]; norm_num
  · rw [arikanPathScore_succ, arikanPathScore_succ, arikanPathScore_zero]
    have hL2 : arikanLLR 2 2 (fun j : Fin 2 ↦ (![0, 1, 0] : Fin 3 → ZMod 2) j.castSucc) y = 8 := by
      rw [arikanLLR_succ_even (t := 1) (m := 1),
        show (fun k : Fin 1 ↦ _ + _) = (![1] : Fin 1 → ZMod 2) by ext k; fin_cases k; decide,
        show (fun k : Fin 1 ↦ _) = (![1] : Fin 1 → ZMod 2) by ext k; fin_cases k; rfl,
        hA1_1, hB1_1, arikanMinSumQ_def, Real.sign_of_pos (by norm_num : (10 : ℝ) > 0),
        Real.sign_of_pos (by norm_num : (8 : ℝ) > 0)]; norm_num
    rw [hL2, hL1_zero _ rfl]; simp only [eq_elim0]; rw [hL0]
    change scPathPenalty (-1) 0 + scPathPenalty (-1) 1 + scPathPenalty 8 0 = -1
    simp [scPathPenalty_eq_min]
  · rw [arikanLLR_succ_odd (t := 1) (m := 1),
      show (fun k : Fin 1 ↦ _ + _) = (![0] : Fin 1 → ZMod 2) by ext k; fin_cases k; rfl,
      show (fun k : Fin 1 ↦ _) = (![0] : Fin 1 → ZMod 2) by ext k; fin_cases k; rfl,
      hA1_0, hB1_0]
    change arikanCheckNodeP 6 10 0 = 16; rw [arikanCheckNodeP_zero]; norm_num
  · rw [arikanLLR_succ_odd (t := 1) (m := 1),
      show (fun k : Fin 1 ↦ _ + _) = (![1] : Fin 1 → ZMod 2) by ext k; fin_cases k; decide,
      show (fun k : Fin 1 ↦ _) = (![1] : Fin 1 → ZMod 2) by ext k; fin_cases k; rfl,
      hA1_1, hB1_1]
    change arikanCheckNodeP 10 8 0 = 18; rw [arikanCheckNodeP_zero]; norm_num

private lemma counterexample_core
    (T : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (ZMod 2)) (hT_eq : T = counterexampleTrans4)
    (hT : IsUnit T) (llr : Fin (2 ^ 2) → ℝ) (hllr : llr = ![-2, 1, 8, 9]) :
    let φ : Fin (2 ^ 2) := 1
    let φ' : Fin (2 ^ 2) := 2
    let uPrev : Fin φ.1 → ZMod 2 := ![0]
    let uHat : ZMod 2 := 0
    Function.Injective (lastNonzeroRow T) ∧
    windowHorizon T φ = 2 ∧
    windowHorizon T φ' = windowHorizon T φ + 1 ∧
    ∃ (vBar : Fin (windowHorizon T φ + 1) → ZMod 2) (b a : ZMod 2),
      vBar ∈ wpBranchPathFinset T φ uPrev uHat ∧
      (∀ v ∈ wpBranchPathFinset T φ uPrev uHat,
        v ≠ vBar → arikanPathScore 2 (windowHorizon T φ) v llr <
          arikanPathScore 2 (windowHorizon T φ) vBar llr) ∧
      scPathPenalty (arikanLLR 2 (windowHorizon T φ + 1) vBar llr) b = 0 ∧
      (∀ b' : ZMod 2,
        scPathPenalty (arikanLLR 2 (windowHorizon T φ + 1) vBar llr) b' = 0 → b' = b) ∧
      let vExt : Fin (windowHorizon T φ' + 1) → ZMod 2 :=
        fun s ↦ if hs : s.1 < windowHorizon T φ + 1 then vBar ⟨s.1, hs⟩ else a
      vExt ∈ wpBranchPathFinset T φ' (Fin.snoc uPrev uHat) b ∧
      arikanPathScore 2 (windowHorizon T φ') vExt llr ≠
        arikanPathScore 2 (windowHorizon T φ) vBar llr ∧
      arikanPathScore 2 (windowHorizon T φ') vExt llr <
        (wpBranchPathFinset T φ' (Fin.snoc uPrev uHat) b).sup'
          (wpBranchPathFinset_nonempty hT φ' (Fin.snoc uPrev uHat) b)
          (fun w ↦ arikanPathScore 2 (windowHorizon T φ') w llr) := by
  subst hT_eq hllr
  dsimp only
  obtain ⟨hhor1, hhor2⟩ := windowHorizon_counterexampleTrans4
  obtain ⟨hs0, hs1, hL3_0, hL3_1⟩ := counterexample_scores
  let y : Fin (2 ^ 2) → ℝ := ![-2, 1, 8, 9]
  have hinj : Function.Injective (lastNonzeroRow counterexampleTrans4) := by
    rw [lastNonzeroRow_counterexampleTrans4]
    intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  refine ⟨hinj, hhor1, by rw [hhor1, hhor2], ?_⟩
  let vBar0 : Fin 3 → ZMod 2 := ![0, 1, 0]
  let w0 : Fin 3 → ZMod 2 := ![0, 0, 0]
  let vBar : Fin (windowHorizon counterexampleTrans4 1 + 1) → ZMod 2 :=
    castHorizonPath hhor1.symm vBar0
  have hvBar_cast : castHorizonPath hhor1 vBar = vBar0 :=
    (castHorizonPath hhor1.symm).symm_apply_apply vBar0
  have hvBar_score : arikanPathScore 2 (windowHorizon counterexampleTrans4 1) vBar y = -1 := by
    rw [← arikanPathScore_horizon_cast hhor1 vBar y, hvBar_cast, hs1]
  have hvBar_L3 : arikanLLR 2 (windowHorizon counterexampleTrans4 1 + 1) vBar y = 18 := by
    rw [arikanLLR_congr_idx (congrArg (· + 1) hhor1) vBar vBar0
      (fun j ↦ congrFun hvBar_cast ⟨j.1, by have := j.2; omega⟩) y, hL3_1]
  refine ⟨vBar, 0, 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff]
    refine ⟨fun ψ hψ ↦ ?_, ?_⟩
    · rw [sum_castHorizonPath (by decide) counterexampleTrans4 1 ψ hhor1 (by decide) vBar,
        hvBar_cast, Fin.sum_univ_three]
      fin_cases ψ
      · rw [show (⟨_, hψ⟩ : Fin 1) = 0 from rfl]; decide
      · exact absurd hψ (by decide)
      · exact absurd hψ (by decide)
      · exact absurd hψ (by decide)
    · rw [sum_castHorizonPath (by decide) counterexampleTrans4 1 1 hhor1 (by decide) vBar,
        hvBar_cast, Fin.sum_univ_three]; decide
  · intro v hv hne
    rw [hvBar_score]; rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff] at hv
    let v3 : Fin 3 → ZMod 2 := castHorizonPath hhor1 v
    have hv3_0 : v3 0 = 0 := by
      have h0 := (sum_castHorizonPath (by decide) counterexampleTrans4 1 0 hhor1
        (by decide) v).symm.trans (hv.1 0 (by decide))
      rw [Fin.sum_univ_three] at h0; simpa [v3, counterexampleTrans4] using h0
    have hv3_2 : v3 2 = 0 := by
      have h2 := (sum_castHorizonPath (by decide) counterexampleTrans4 1 1 hhor1
        (by decide) v).symm.trans hv.2
      rw [Fin.sum_univ_three] at h2; simpa [v3, counterexampleTrans4] using h2
    have hv3_eq : v3 = w0 := by
      rcases zmod2_zero_or_one (v3 1) with hv1 | hv1
      · ext k; fin_cases k <;> assumption
      · exfalso; apply hne; apply (castHorizonPath hhor1).injective
        rw [hvBar_cast]; ext k; fin_cases k <;> assumption
    rw [← arikanPathScore_horizon_cast hhor1 v y, show castHorizonPath hhor1 v = w0 from hv3_eq,
      hs0]; norm_num
  · rw [hvBar_L3, scPathPenalty_eq_min]; norm_num
  · intro b' hb'
    rw [hvBar_L3, scPathPenalty_eq_min] at hb'
    rcases zmod2_zero_or_one b' with rfl | rfl
    · rfl
    · exfalso; have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
      simp only [h10, ↓reduceIte] at hb'; norm_num at hb'
  · let vExt : Fin (windowHorizon counterexampleTrans4 2 + 1) → ZMod 2 :=
      fun s ↦ if hs : s.1 < windowHorizon counterexampleTrans4 1 + 1 then vBar ⟨s.1, hs⟩ else 1
    let vExt0 : Fin 4 → ZMod 2 := ![0, 1, 0, 1]
    have hvExt_cast : castHorizonPath hhor2 vExt = vExt0 := by
      ext s; simp only [castHorizonPath_apply, vExt]
      split_ifs with hs
      · have hs3 : s.1 < 3 := by omega
        have hv_s : vBar ⟨s.1, hs⟩ = vBar0 ⟨s.1, hs3⟩ := congrFun hvBar_cast ⟨s.1, hs3⟩
        rw [hv_s]
        fin_cases s <;> first | rfl | exact absurd hs3 (by decide)
      · have hs3 : s = ⟨3, by decide⟩ := Fin.ext (by have := s.2; dsimp; omega)
        rw [hs3]; rfl
    have hvExt_score : arikanPathScore 2 (windowHorizon counterexampleTrans4 2) vExt y = -19 := by
      rw [← arikanPathScore_horizon_cast hhor2 vExt y, hvExt_cast, arikanPathScore_succ]
      have hinit : (fun k : Fin 3 ↦ vExt0 k.castSucc) = vBar0 := by ext k; fin_cases k <;> rfl
      rw [hinit, show vExt0 (Fin.last 3) = 1 from rfl, hs1, hL3_1, scPathPenalty_eq_min]; norm_num
    have hvExt_mem : vExt ∈ wpBranchPathFinset counterexampleTrans4 2
        (Fin.snoc (![0] : Fin 1 → ZMod 2) 0) 0 := by
      rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff]
      refine ⟨fun ψ hψ ↦ ?_, ?_⟩
      · rw [sum_castHorizonPath (by decide) counterexampleTrans4 2 ψ hhor2 (by decide) vExt,
          hvExt_cast, Fin.sum_univ_four]
        change ψ.1 < 2 at hψ; fin_cases ψ
        · rw [show (⟨_, hψ⟩ : Fin 2) = 0 from rfl]; decide
        · rw [show (⟨_, hψ⟩ : Fin 2) = 1 from rfl]; decide
        · exact absurd hψ (by decide)
        · exact absurd hψ (by decide)
      · rw [sum_castHorizonPath (by decide) counterexampleTrans4 2 2 hhor2 (by decide) vExt,
          hvExt_cast, Fin.sum_univ_four]; decide
    refine ⟨hvExt_mem, by rw [hvExt_score, hvBar_score]; norm_num, ?_⟩
    rw [hvExt_score]
    let wComp : Fin (windowHorizon counterexampleTrans4 2 + 1) → ZMod 2 := 0
    have hwComp_mem : wComp ∈ wpBranchPathFinset counterexampleTrans4 2
        (Fin.snoc (![0] : Fin 1 → ZMod 2) 0) 0 := by
      rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff]
      have hsum0 : ∀ ψ : Fin (2 ^ 2),
          (∑ s : Fin (windowHorizon counterexampleTrans4 2 + 1),
            wComp s * counterexampleTrans4
              ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (by decide) _ 2)⟩ ψ) = 0 :=
        fun ψ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [wComp]
      refine ⟨fun ψ hψ ↦ ?_, hsum0 2⟩
      rw [hsum0 ψ]; change ψ.1 < 2 at hψ; fin_cases ψ
      · rw [show (⟨_, hψ⟩ : Fin 2) = 0 from rfl]; decide
      · rw [show (⟨_, hψ⟩ : Fin 2) = 1 from rfl]; decide
      · exact absurd hψ (by decide)
      · exact absurd hψ (by decide)
    have hwComp_score : arikanPathScore 2 (windowHorizon counterexampleTrans4 2) wComp y = -2 := by
      rw [← arikanPathScore_horizon_cast hhor2 wComp y, arikanPathScore_succ]
      have hinit : (fun k : Fin 3 ↦ castHorizonPath hhor2 wComp k.castSucc) = w0 := by
        ext k; fin_cases k <;> rfl
      rw [hinit, show castHorizonPath hhor2 wComp (Fin.last 3) = 0 from rfl, hs0, hL3_0,
        scPathPenalty_eq_min]; norm_num
    refine lt_of_lt_of_le (show (-19 : ℝ) < -2 by norm_num) ?_
    exact le_of_eq_of_le hwComp_score.symm (Finset.le_sup'
      (f := fun w ↦ arikanPathScore 2 (windowHorizon counterexampleTrans4 2) w y) hwComp_mem)

/-- **Concrete counterexample refuting the literal $b$-first / $a$-second variable order for
phase-maximum reuse**: on an explicit $4 \times 4$ polarization kernel `K` with distinct column
tails, positive channel weights `W`, and $h_2 = h_1 + 1 = 3$, the unique branch maximizer
`vBar = ![0, 1, 0]` on $\mathcal{Z}_1^{(0)}(![0])$ has $S_2^{(3)}(vBar, y) = 18 > 0$, so the
unique bit with $\tau(S_2^{(3)}(vBar, y), b) = 0$ is `b = 0`. Solving $u_2 = b = 0$ via
$u_2 = v_1 + v_3$ forces `a = 1`, giving `vExt = ![0, 1, 0, 1] ∈ Z_2^{(0)}(![0, 0])` with
`R_y(vExt) = -19 ≠ -1 = R_y(vBar)` AND `R_y(vExt) = -19 < -2 = max_{w ∈ Z_2^{(0)}} R_y(w)`,
violating both conclusions of the swapped-variable prescription. -/
theorem max_reuse_swapped_ab_counterexample :
    ∃ (K : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (ZMod 2))
      (hK : IsPolarizationKernel K)
      (W : ZMod 2 → ℝ → ℝ) (yOut : Fin (2 ^ 2) → ℝ),
      let T := transitionMatrix K
      let llr : Fin (2 ^ 2) → ℝ := fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))
      let φ : Fin (2 ^ 2) := 1
      let φ' : Fin (2 ^ 2) := 2
      let uPrev : Fin φ.1 → ZMod 2 := ![0]
      let uHat : ZMod 2 := 0
      Function.Injective (lastNonzeroRow T) ∧
      (∀ k, 0 < W 0 (yOut k) ∧ 0 < W 1 (yOut k)) ∧
      windowHorizon T φ = 2 ∧
      windowHorizon T φ' = windowHorizon T φ + 1 ∧
      ∃ (vBar : Fin (windowHorizon T φ + 1) → ZMod 2) (b a : ZMod 2),
        vBar ∈ wpBranchPathFinset T φ uPrev uHat ∧
        (∀ v ∈ wpBranchPathFinset T φ uPrev uHat,
          v ≠ vBar → arikanPathScore 2 (windowHorizon T φ) v llr <
            arikanPathScore 2 (windowHorizon T φ) vBar llr) ∧
        scPathPenalty (arikanLLR 2 (windowHorizon T φ + 1) vBar llr) b = 0 ∧
        (∀ b' : ZMod 2,
          scPathPenalty (arikanLLR 2 (windowHorizon T φ + 1) vBar llr) b' = 0 → b' = b) ∧
        let vExt : Fin (windowHorizon T φ' + 1) → ZMod 2 :=
          fun s ↦ if hs : s.1 < windowHorizon T φ + 1 then vBar ⟨s.1, hs⟩ else a
        vExt ∈ wpBranchPathFinset T φ' (Fin.snoc uPrev uHat) b ∧
        arikanPathScore 2 (windowHorizon T φ') vExt llr ≠
          arikanPathScore 2 (windowHorizon T φ) vBar llr ∧
        arikanPathScore 2 (windowHorizon T φ') vExt llr <
          (wpBranchPathFinset T φ' (Fin.snoc uPrev uHat) b).sup'
            (wpBranchPathFinset_nonempty (isUnit_transitionMatrix hK.isUnit) φ'
              (Fin.snoc uPrev uHat) b)
            (fun w ↦ arikanPathScore 2 (windowHorizon T φ') w llr) := by
  let W : ZMod 2 → ℝ → ℝ := fun c r ↦ if c = 0 then Real.exp r else 1
  let y : Fin (2 ^ 2) → ℝ := ![-2, 1, 8, 9]
  have hK : IsPolarizationKernel counterexampleKernel4 := isPolarizationKernel_counterexampleKernel4
  have hpos : ∀ k : Fin (2 ^ 2), 0 < W 0 (y k) ∧ 0 < W 1 (y k) := fun k ↦ by
    have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
    exact ⟨by simp [W, Real.exp_pos], by simp [W, h10]⟩
  have hllr_eq : (fun k : Fin (2 ^ 2) ↦ Real.log (W 0 (y k) / W 1 (y k))) = y := by
    ext k
    have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
    simp [W, h10]
  obtain ⟨hinj, h1, h2, hex⟩ := counterexample_core (transitionMatrix counterexampleKernel4)
    transitionMatrix_counterexampleKernel4 (isUnit_transitionMatrix hK.isUnit) _ hllr_eq
  exact ⟨counterexampleKernel4, hK, W, y, hinj, hpos, h1, h2, hex⟩

end Papers.arxiv_2010_07884

end
