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
public import Papers.arxiv_2010_07884.Kernels
public import Papers.arxiv_2010_07884.CommonSubexpressions
public import Papers.arxiv_2010_07884.Improvements
public import Papers.arxiv_2010_07884.Processing
public import Papers.arxiv_2010_07884.ProcessingComplexity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Window Processing Complexity of $K_{16}$ and $K_{32}$ (Sections VI-B and VI-C)

Formalization of Sections VI-B and VI-C of Grigorii Trofimiuk and Peter Trifonov, *"Window
Processing of Binary Polarization Kernels"* (`arXiv:2010.07884v2`), under standard Lean axioms.

## Main declarations

1. **Processing of $K_{16}$ (Section VI-B, Tables I & II, FHT argmax, Section IV-D)**:
   `transitionMatrix_kernel16_eq_transMat16`, `transitionMatrix_kernel16Prime_eq_transMat16Prime`,
   `transitionMatrix_kernel32_eq_transMat32`, `minSpanDecodingWindow_transMat16_eq`,
   `minSpanDecodingWindow_transMat32_eq`, `decodingWindow_transMat16_eq_empty_iff`,
   `kernel16_emptyWindow_arikanSC`, `kernel16_recMax_phases`, `kernel16_cse_card_phase5`,
   `kernel16_cse_card_phase6`, `kernel16_cse_card_phase7`,
   `kernel16_phase10_to_11_cse_strict_subset`, `kernel16_phase5_fht_argmax_penalty`,
   `kernel16_phase5_pathScore_sup`, `kernel16TableIIOpCount`, `kernel16_tableII_spec`,
   `kernel16PhaseOpCount`, `kernel16_total_complexity`.
2. **Processing of $K_{32}$ (Section VI-C, Tables III & IV, repaired phase 12)**:
   `kernel32_isomorphism_5_to_10`, `kernel32_isomorphism_21_to_26`,
   `decodingWindow_transMat32_eq_empty_iff`, `kernel32_emptyWindow_arikanSC`,
   `kernel32_cse_card_phase12`, `kernel32_cse_card_phase13`, `kernel32_cse_card_phase16`,
   `kernel32_cse_card_phase17`, `kernel32_phase12_pathScore_eq`,
   `kernel32_phase12_literal_counterexample`, `kernel32TableIVOpCount`, `kernel32_tableIV_spec`,
   `kernel32PhaseOpCount`, `kernel32_total_complexity`.

## Source correspondence

In `arXiv:2010.07884v2`: Section III-A (Table I), Section IV-D (CSE reuse), Section VI-B
(Table II), and Section VI-C (Fig. 3, Tables III--IV, Eq. (26)).

## Formalization notes

Section VI-C (Eq. (26)): phase $12$ of $K_{32}$ writes $R_y(v_0^{12})$ (and $S_4^{(3)}$,
$\mathcal{Z}_{15}$) instead of $R_y(v_0^{11})$, double-counting $\tau(S_5^{(12)}, v_{12})$ and
falsely claiming constancy of $R_y(v_0^{12})$ on $\mathcal{Z}_{12}$
(`kernel32_phase12_pathScore_eq`, `kernel32_phase12_literal_counterexample`).
-/

public section

open scoped BigOperators Matrix
open Finset Matrix InformationTheory

namespace Papers.arxiv_2010_07884

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma padWord_apply {t h : ℕ} (v : Fin h → ZMod 2) (k : Fin (2 ^ t)) :
    padWord t h v k = if hk : k.1 < h then v ⟨k.1, hk⟩ else 0 := rfl

/-! ### 1. Processing of $K_{16}$ (Section VI-B, Tables I and II) -/

/-- Exact identification `transitionMatrix (t := 4) kernel16 = transMat16`. -/
theorem transitionMatrix_kernel16_eq_transMat16 :
    transitionMatrix (t := 4) kernel16 = transMat16 := by
  rw [transitionMatrix_def]; exact polarTransformMatrix_four_mul_kernel16_inv

/-- Exact identification `transitionMatrix (t := 4) kernel16Prime = transMat16Prime`. -/
theorem transitionMatrix_kernel16Prime_eq_transMat16Prime :
    transitionMatrix (t := 4) kernel16Prime = transMat16Prime := by
  rw [transitionMatrix_def]; exact polarTransformMatrix_four_mul_kernel16Prime_inv

/-- Exact identification `transitionMatrix (t := 5) kernel32 = transMat32`. -/
theorem transitionMatrix_kernel32_eq_transMat32 :
    transitionMatrix (t := 5) kernel32 = transMat32 := by
  rw [transitionMatrix_def]; exact polarTransformMatrix_five_mul_kernel32_inv

private lemma transMat16_horizon (φ : Fin 16) : windowHorizon transMat16 φ = (table16Spec φ).2.1 :=
  congrArg (·.2.1) (kernel16_table_spec φ)

private lemma transMat16_window (φ : Fin 16) : decodingWindow transMat16 φ = (table16Spec φ).2.2 :=
  congrArg (·.2.2) (kernel16_table_spec φ)

private lemma transMat32_horizon (φ : Fin 32) : windowHorizon transMat32 φ = (table32Spec φ).2.1 :=
  congrArg (·.2.1) (kernel32_table_spec φ)

private lemma transMat32_window (φ : Fin 32) : decodingWindow transMat32 φ = (table32Spec φ).2.2 :=
  congrArg (·.2.2) (kernel32_table_spec φ)

private lemma minSpan_eq_of_tau {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    (tau : Fin l → ℕ) (htau : ∀ a, tauIndex T a = tau a) (hinj : Function.Injective tau)
    (φ : Fin l) : minSpanDecodingWindow T φ = decodingWindow T φ := by
  refine minSpanDecodingWindow_eq_decodingWindow hT (fun a b hab ↦ hinj ?_) φ
  have ha := lastNonzeroRow_spec hT a; have hb := lastNonzeroRow_spec hT b
  rw [← htau a, ← htau b, tauIndex_eq_of_lt T a _ (by rw [ha.1]; decide) ha.2,
    tauIndex_eq_of_lt T b _ (by rw [hb.1]; decide) hb.2, hab]

/-- Minimum-span decoding window equals canonical `decodingWindow` for `transMat16`. -/
theorem minSpanDecodingWindow_transMat16_eq (φ : Fin 16) :
    minSpanDecodingWindow transMat16 φ = decodingWindow transMat16 φ :=
  minSpan_eq_of_tau isUnit_transMat16 tau16Val tauIndex_transMat16 (by decide) φ

/-- Minimum-span decoding window equals canonical `decodingWindow` for `transMat32`. -/
theorem minSpanDecodingWindow_transMat32_eq (φ : Fin 32) :
    minSpanDecodingWindow transMat32 φ = decodingWindow transMat32 φ :=
  minSpan_eq_of_tau isUnit_transMat32 tau32Val tauIndex_transMat32 (by decide) φ

/-- Empty-window phases of `K_{16}`: $\mathcal{D}_\phi = \emptyset \iff \phi \le 4 \lor
10 \le \phi$. -/
theorem decodingWindow_transMat16_eq_empty_iff (φ : Fin 16) :
    decodingWindow transMat16 φ = ∅ ↔ φ.1 ≤ 4 ∨ 10 ≤ φ.1 := by
  rw [transMat16_window]; fin_cases φ <;> decide

private def v2_32 (n : ℕ) : ℕ := if n = 0 then 0 else if 16 ∣ n then 4 else if 8 ∣ n then 3 else
  if 4 ∣ n then 2 else if 2 ∣ n then 1 else 0

private lemma twoAdicVal_eq_v2_32 {n : ℕ} (hn : n < 32) (hn0 : 0 < n := by decide) :
    twoAdicVal n = v2_32 n := by
  have hdiv : ∀ k < 32, 0 < k → 2 ^ v2_32 k ∣ k ∧ ¬ 2 ^ (v2_32 k + 1) ∣ k := by decide
  by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact not_two_pow_succ_twoAdicVal_dvd hn0.ne' (dvd_trans (Nat.pow_dvd_pow 2 hlt)
      (hdiv n hn hn0).1)
  · exact (hdiv n hn hn0).2 (dvd_trans (Nat.pow_dvd_pow 2 hgt) (two_pow_twoAdicVal_dvd n))

private lemma arikanSCOpCount_eq_v2 {t : ℕ} (ht : 2 ^ t ≤ 32) (φ : Fin (2 ^ t)) :
    arikanSCOpCount t φ.1 =
      if φ.1 = 0 then ⟨0, 2 ^ t - 1⟩ else ⟨2 ^ v2_32 φ.1, 2 ^ v2_32 φ.1 - 1⟩ := by
  rw [arikanSCOpCount_eq_table32 ht φ]; split_ifs with h0; · rfl
  rw [← twoAdicVal_eq_table32 φ.1 (Nat.pos_of_ne_zero h0) (lt_of_lt_of_le φ.isLt ht),
    twoAdicVal_eq_v2_32 (lt_of_lt_of_le φ.isLt ht) (Nat.pos_of_ne_zero h0)]

private lemma card_getCSEPairs_image_cast {t h₀ h : ℕ} (hh : h₀ = h)
    (Z₀ : Finset (Fin h₀ → ZMod 2)) (lay : Fin (t + 1)) : (getCSEPairs t h₀ Z₀ lay).card =
      (getCSEPairs t h (Z₀.image fun v k ↦ v ⟨k.1, hh.symm ▸ k.2⟩) lay).card := by
  subst hh; congr 2; ext v; simp only [Finset.mem_image]
  exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨_, hw, h⟩ ↦ h ▸ hw⟩

private lemma cse_top_card {t : ℕ} {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin (2 ^ t)) (h : ℕ) (hh : windowHorizon T φ = h)
    (hlt : ∀ ψ : Fin (2 ^ t), ψ.1 < φ.1 → windowHorizon T ψ < h) :
    (getCSEPairs t (windowHorizon T φ) (wpCandidatePrefixes T φ 0)
      ⟨t, Nat.lt_succ_self t⟩).card = 2 ^ (h - φ.1) := by
  rw [card_getCSEPairs_top_of_lt_horizon hT φ (fun ψ hψ ↦ hh ▸ hlt ψ hψ) 0, hh]

private lemma card_getCSEPairs_image_pair {t h : ℕ} {lay : Fin (t + 1)} (hh : h ≤ 2 ^ t)
    (hl : t - lay.1 = 1) (Z : Finset (Fin h → ZMod 2)) {α : Type*} [Fintype α]
    (mk : α → Fin h → ZMod 2) (hZ : ∀ v ∈ Z, ∀ β : Fin (2 ^ (t - lay.1)), ∃ a : α,
      csePartialSum t lay.1 (h / 2 ^ (t - lay.1)) (padWord t h v) β =
        csePartialSum t lay.1 (h / 2 ^ (t - lay.1)) (padWord t h (mk a)) β)
    (hmk : ∀ a : α, mk a ∈ Z) (hinj : Function.Injective fun p : α × Fin (2 ^ (t - lay.1)) ↦
      CSEPair.mk (csePartialSum t lay.1 (h / 2 ^ (t - lay.1)) (padWord t h (mk p.1)) p.2) p.2) :
    (getCSEPairs t h Z lay).card = 2 * Fintype.card α := by
  let φP : α × Fin (2 ^ (t - lay.1)) → CSEPair t h lay.1 := fun p ↦
    ⟨csePartialSum t lay.1 (h / 2 ^ (t - lay.1)) (padWord t h (mk p.1)) p.2, p.2⟩
  have himg : getCSEPairs t h Z lay = Finset.univ.image φP := by
    ext q; simp only [mem_getCSEPairs_iff hh, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv, hq⟩ ↦ Exists.elim (hZ v hv q.strideOffset) fun a ha ↦
      ⟨(a, q.strideOffset), CSEPair.ext (hq ▸ ha.symm) rfl⟩,
      fun ⟨⟨a, _⟩, hq⟩ ↦ ⟨mk a, hmk a, by cases hq; rfl⟩⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, hl, pow_one, mul_comm]

private lemma single_vecMul_apply {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (s φ : Fin l) :
    T s φ = (Pi.single s (1 : ZMod 2) ᵥ* T) φ := by
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single s]
  exacts [by simp, fun _ _ hb ↦ by simp [hb], fun hm ↦ False.elim (hm (Finset.mem_univ _))]

private lemma transMat16_unit_col (φ : Fin 16) (hφ : φ.1 ≤ 4 ∨ 11 ≤ φ.1) (s : Fin 16) :
    transMat16 s φ = if s = φ then 1 else 0 := by
  rw [single_vecMul_apply transMat16, vecMul_transMat16_apply]
  fin_cases φ <;> dsimp only at hφ ⊢ <;> first | omega | (fin_cases s <;> decide)

private lemma emptyWindow_arikanSC_gen {t : ℕ} (K T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (hKT : transitionMatrix K = T) (hK : IsUnit K) (hT : IsUnit T) {Y : Type*}
    (W : ZMod 2 → Y → ℝ) (φ : Fin (2 ^ t)) (hprev : ∀ ψ : Fin (2 ^ t), ψ.1 < φ.1 →
      windowHorizon T ψ < φ.1) (hcol : ∀ s : Fin (2 ^ t), T s φ = if s = φ then 1 else 0)
    (uPrev : Fin φ.1 → ZMod 2) (yOut : Fin (2 ^ t) → Y) : windowHorizon T φ = φ.1 ∧
    ∃ v0 : Fin (windowHorizon T φ + 1) → ZMod 2, wpBranchPathFinset T φ uPrev 0 = {v0} ∧
      windowApproxBitLLR W K φ uPrev yOut = arikanLLR t φ.1
        (fun k ↦ v0 ⟨k.1, by have := le_windowHorizon hT φ; omega⟩)
        (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) := by
  cases hKT; exact windowApproxBitLLR_eq_arikanLLR_of_unit_col W K hK φ hprev hcol uPrev yOut

/-- Empty-window Arıkan SC reduction on `K_{16}`: at phases $\phi \in \{0,\dots,4,11,\dots,15\}$,
$h_\phi = \phi$ and $\mathbf{S}_{1,\phi}$ literally equals $S_4^{(\phi)}(v_0^{\phi - 1}, y)$ with
sign $+1$. -/
theorem kernel16_emptyWindow_arikanSC {Y : Type*} (W : ZMod 2 → Y → ℝ)
    (φ : Fin 16) (hφ : φ.1 ≤ 4 ∨ 11 ≤ φ.1) (uPrev : Fin φ.1 → ZMod 2)
    (yOut : Fin (2 ^ 4) → Y) :
    windowHorizon transMat16 φ = φ.1 ∧
    ∃ v0 : Fin (windowHorizon transMat16 φ + 1) → ZMod 2,
      wpBranchPathFinset transMat16 φ uPrev 0 = {v0} ∧
      windowApproxBitLLR W kernel16 φ uPrev yOut =
        arikanLLR 4 φ.1
          (fun k ↦ v0 ⟨k.1, by have := le_windowHorizon isUnit_transMat16 φ; omega⟩)
          (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) :=
  emptyWindow_arikanSC_gen kernel16 transMat16 transitionMatrix_kernel16_eq_transMat16
    isUnit_kernel16 isUnit_transMat16 W φ (fun ψ hψ ↦ by
      rw [transMat16_horizon]; exact (by decide : ∀ a b : Fin 16, (a.1 ≤ 4 ∨ 11 ≤ a.1) →
        b.1 < a.1 → (table16Spec b).2.1 < a.1) φ ψ hφ hψ) (transMat16_unit_col φ hφ) uPrev yOut

/-- Recursive-maximum reduction on phases $8, 9, 10$ of `K_{16}` from root phase $7$ ($h_7 = h_8 =
h_9 = h_{10} = 10$). -/
theorem kernel16_recMax_phases {Y : Type*} (W : ZMod 2 → Y → ℝ) (uPrev : Fin 7 → ZMod 2)
    (yOut : Fin (2 ^ 4) → Y) (i : Fin 3) (uHatMid : Fin (i.1 + 1) → ZMod 2) :
    let llr : Fin (2 ^ 4) → ℝ := fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))
    windowHorizon transMat16 ⟨7 + (i.1 + 1), by omega⟩ = 10 ∧
    windowApproxBitLLR W kernel16 ⟨7 + (i.1 + 1), by omega⟩ (extendUPrev uPrev uHatMid) yOut =
      recMaxCompute transMat16 7 uPrev llr 3 (by decide) (i.1 + 1) (by omega)
        (Fin.snoc uHatMid 0) -
      recMaxCompute transMat16 7 uPrev llr 3 (by decide) (i.1 + 1) (by omega)
        (Fin.snoc uHatMid 1) := by
  have h10 : windowHorizon transMat16 ⟨7 + 3, by decide⟩ = windowHorizon transMat16 7 := by
    rw [show (⟨7 + 3, by decide⟩ : Fin 16) = 10 from rfl, transMat16_horizon, transMat16_horizon]
    rfl
  refine ⟨by rw [transMat16_horizon]; fin_cases i <;> rfl, ?_⟩
  rw [← transitionMatrix_kernel16_eq_transMat16] at h10 ⊢
  exact windowApproxBitLLR_eq_recMaxCompute_sub W kernel16 isUnit_kernel16 7 uPrev yOut 3
    (by decide) h10 (i.1 + 1) (by omega) uHatMid

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : b = a := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp at h ⊢

private lemma wpPath_sum_eq_vecMul {l h : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (hh : h + 1 ≤ l) (w : Fin (h + 1) → ZMod 2) (ψ : Fin l) :
    (∑ s : Fin (h + 1), w s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 hh⟩ ψ) =
      ((fun s : Fin l ↦ if hs : s.1 < h + 1 then w ⟨s.1, hs⟩ else 0) ᵥ* T) ψ := by
  let wExt : Fin l → ZMod 2 := fun s ↦ if hs : s.1 < h + 1 then w ⟨s.1, hs⟩ else 0
  have hsub : ∀ s ∈ (Finset.univ : Finset (Fin l)),
      s ∉ Finset.univ.image (fun t : Fin (h + 1) ↦ ⟨t.1, Nat.lt_of_lt_of_le t.2 hh⟩) →
      wExt s * T s ψ = 0 := fun s _ hs ↦ by
    by_cases hs' : s.1 < h + 1
    · exact False.elim (hs (Finset.mem_image.mpr ⟨⟨s.1, hs'⟩, Finset.mem_univ _, Fin.ext rfl⟩))
    · simp only [wExt, hs', ↓reduceDIte, zero_mul]
  rw [Matrix.vecMul, dotProduct, ← Finset.sum_subset (Finset.subset_univ _) hsub,
    Finset.sum_image (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))]
  exact Finset.sum_congr rfl fun s _ ↦ by simp only [wExt, s.2, ↓reduceDIte]

private lemma wpPrefixes_elim_expr (t : ℕ) (ht : 0 < 2 ^ t)
    {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)}
    {expr : (Fin (2 ^ t) → ZMod 2) → Fin (2 ^ t) → ZMod 2} (hT : ∀ w ψ, (w ᵥ* T) ψ = expr w ψ)
    {φ : Fin (2 ^ t)} {v : Fin (windowHorizon T φ) → ZMod 2} (hv : v ∈ wpCandidatePrefixes T φ 0) :
    ∃ wExt : Fin (2 ^ t) → ZMod 2, (∀ k : Fin (windowHorizon T φ),
        v k = wExt ⟨k.1, lt_trans k.2 (windowHorizon_lt ht T φ)⟩) ∧
      (∀ ψ : Fin (2 ^ t), ψ.1 < φ.1 → expr wExt ψ = 0) := by
  obtain ⟨w, hw, rfl⟩ := (mem_wpCandidatePrefixes_iff _ _ _ _).mp hv
  refine ⟨fun s ↦ if hs : s.1 < windowHorizon T φ + 1 then w ⟨s.1, hs⟩ else 0,
    fun k ↦ by simp only [Nat.lt_succ_of_lt k.2, ↓reduceDIte]; rfl, fun ψ hψ ↦ ?_⟩
  rw [← hT, ← wpPath_sum_eq_vecMul T (windowHorizon_lt ht T φ) w ψ]
  exact (mem_wpPathFinset_iff _ _ _ _).mp hw ψ hψ

private lemma mem_wpPrefixes_of (t : ℕ) (ht : 0 < 2 ^ t)
    {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)}
    {expr : (Fin (2 ^ t) → ZMod 2) → Fin (2 ^ t) → ZMod 2} (hT : ∀ w ψ, (w ᵥ* T) ψ = expr w ψ)
    {φ : Fin (2 ^ t)} {v : Fin (windowHorizon T φ) → ZMod 2} (wFull : Fin (2 ^ t) → ZMod 2)
    (hv : ∀ k : Fin (windowHorizon T φ), wFull ⟨k.1, lt_trans k.2 (windowHorizon_lt ht T φ)⟩ = v k)
    (hsupp : ∀ s : Fin (2 ^ t), windowHorizon T φ + 1 ≤ s.1 → wFull s = 0)
    (hexpr : ∀ ψ : Fin (2 ^ t), ψ.1 < φ.1 → expr wFull ψ = 0) :
    v ∈ wpCandidatePrefixes T φ 0 := by
  refine (mem_wpCandidatePrefixes_iff _ _ _ _).mpr
    ⟨fun s ↦ wFull ⟨s.1, lt_of_lt_of_le s.2 (windowHorizon_lt ht T φ)⟩,
     (mem_wpPathFinset_iff _ _ _ _).mpr fun ψ hψ ↦ ?_, funext fun k ↦ hv k⟩
  rw [wpPath_sum_eq_vecMul T (windowHorizon_lt ht T φ), hT,
    show (fun i : Fin (2 ^ t) ↦ if hs : i.1 < windowHorizon T φ + 1 then
      wFull ⟨i.1, lt_of_lt_of_le hs (windowHorizon_lt ht T φ)⟩ else 0) = wFull from
      funext fun i ↦ by split_ifs with h <;> [rfl; exact (hsupp i (not_lt.mp h)).symm]]
  exact hexpr ψ hψ

private lemma kernel16Expr_lt5 {u : Fin 16 → ZMod 2}
    (hc : ∀ ψ : Fin 16, ψ.1 < 5 → kernel16Expr u ψ = 0) {m : Fin 16} (hm : m.1 < 5) :
    u m = 0 := by
  have h := hc m hm; fin_cases m <;> dsimp only at hm ⊢ <;> first | omega | exact h

private lemma wpCandidatePrefixes_transMat16_5 :
    wpCandidatePrefixes transMat16 5 0 =
      Finset.univ.filter fun v : Fin (windowHorizon transMat16 5) → ZMod 2 ↦
        ∀ k : Fin (windowHorizon transMat16 5), k.1 < 5 → v k = 0 := by
  have h5 : windowHorizon transMat16 5 = 8 := transMat16_horizon 5
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hv k hk ↦ ?_, fun hv ↦ mem_wpPrefixes_of 4 (by decide) vecMul_transMat16_apply
    (fun s ↦ if s.1 < 5 then 0 else if hs : s.1 < 8 then v ⟨s.1, h5 ▸ hs⟩ else 0)
    (fun k ↦ by have : k.1 < 8 := h5 ▸ k.2; split_ifs with hk5 <;> first | exact (hv k hk5).symm |
      rfl) (fun s hs ↦ by rw [h5] at hs; split_ifs <;> first | omega | rfl) fun ψ hψ ↦ by
    change ψ.1 < 5 at hψ; fin_cases ψ <;> dsimp only at hψ ⊢ <;> first | omega | rfl⟩
  obtain ⟨wExt, hw, hc⟩ := wpPrefixes_elim_expr 4 (by decide) vecMul_transMat16_apply hv
  exact (hw k).trans (kernel16Expr_lt5 (fun q hq ↦ hc q (by change q.1 < 5; exact hq)) hk)

/-- Exact CSE cardinalities for `K_{16}` at phase `5` (`h_5 = 8`, reuse start layer
`4 - twoAdicVal 8 = 1`): `|X_1| = 16`, `|X_2| = 8`, `|X_3| = 8`, `|X_4| = 8`. -/
theorem kernel16_cse_card_phase5 :
    windowHorizon transMat16 5 = 8 ∧
    4 - twoAdicVal (windowHorizon transMat16 5) = 1 ∧
    (getCSEPairs 4 (windowHorizon transMat16 5) (wpCandidatePrefixes transMat16 5 0) 1).card =
      16 ∧
    (getCSEPairs 4 (windowHorizon transMat16 5) (wpCandidatePrefixes transMat16 5 0) 2).card =
      8 ∧
    (getCSEPairs 4 (windowHorizon transMat16 5) (wpCandidatePrefixes transMat16 5 0) 3).card =
      8 ∧
    (getCSEPairs 4 (windowHorizon transMat16 5) (wpCandidatePrefixes transMat16 5 0) 4).card =
      8 := by
  have h5 : windowHorizon transMat16 5 = 8 := transMat16_horizon 5
  have hc := card_getCSEPairs_freeSuffix 4 (windowHorizon transMat16 5) 5 (by omega)
    (le_of_lt (windowHorizon_lt (by decide) _ 5))
  refine ⟨h5, by rw [h5, twoAdicVal_eq_v2_32 (by decide)]; decide, ?_, ?_, ?_, ?_⟩ <;>
    · rw [wpCandidatePrefixes_transMat16_5, hc _, h5]; decide

/-- Exact CSE cardinality for `K_{16}` at phase `6` (`h_6 = 9`, reuse start layer
`4 - twoAdicVal 9 = 4`): `|X_4^{(9)}| = 8`. -/
theorem kernel16_cse_card_phase6 :
    windowHorizon transMat16 6 = 9 ∧
    4 - twoAdicVal (windowHorizon transMat16 6) = 4 ∧
    (getCSEPairs 4 (windowHorizon transMat16 6) (wpCandidatePrefixes transMat16 6 0) 4).card =
      8 := by
  have h6 : windowHorizon transMat16 6 = 9 := transMat16_horizon 6
  exact ⟨h6, by rw [h6, twoAdicVal_eq_v2_32 (by decide)]; decide, (cse_top_card isUnit_transMat16
    6 9 h6 fun ψ hψ ↦ by rw [transMat16_horizon]; revert ψ hψ; decide).trans (by decide)⟩

private def mkPref16_7 (x : Fin 3 → ZMod 2) (k : Fin 10) : ZMod 2 :=
  if k.1 = 5 then x 0 else if k.1 = 6 ∨ k.1 = 9 then x 1 else if k.1 = 7 then x 2 else 0

private lemma getCSEPairs_phase7_card (h : ℕ) (hh : h = 10) (Z : Finset (Fin h → ZMod 2))
    (hZ : ∀ v, v ∈ Z ↔ ∃ x : Fin 3 → ZMod 2, (fun k ↦ mkPref16_7 x ⟨k.1, hh ▸ k.2⟩) = v) :
    (getCSEPairs 4 h Z ⟨3, by decide⟩).card = 16 := by
  subst hh
  have hc (a : Fin 3 → ZMod 2) (b : Fin 2) :
      csePartialSum 4 3 5 (padWord 4 10 (mkPref16_7 a)) b ⟨2, by decide⟩ = a 0 ∧
      csePartialSum 4 3 5 (padWord 4 10 (mkPref16_7 a)) b ⟨3, by decide⟩ =
        (if b = 0 then a 1 + a 2 else a 2) ∧
      csePartialSum 4 3 5 (padWord 4 10 (mkPref16_7 a)) b ⟨4, by decide⟩ = a 1 := by
    have hsum (i : Fin 5) : csePartialSum 4 3 5 (padWord 4 10 (mkPref16_7 a)) b i =
        padWord 4 10 (mkPref16_7 a) ⟨2 * i.1, by omega⟩ * polarTransformMatrix 1 0 b +
        padWord 4 10 (mkPref16_7 a) ⟨2 * i.1 + 1, by omega⟩ * polarTransformMatrix 1 1 b := by
      rw [csePartialSum_apply (by decide) (by decide), Matrix.vecMul, dotProduct]
      change ∑ k : Fin 2, _ = _; rw [Fin.sum_univ_two]; rfl
    simp only [hsum, padWord_apply, mkPref16_7, polarTransformMatrix_one_eq_arikanKernel,
      arikanKernel_apply]; fin_cases b <;> simp
  refine (card_getCSEPairs_image_pair (by decide) rfl Z mkPref16_7
    (fun v hv _ ↦ by obtain ⟨x, rfl⟩ := (hZ v).mp hv; exact ⟨x, rfl⟩)
    (fun x ↦ (hZ _).mpr ⟨x, rfl⟩) ?_).trans (by simp [Fintype.card_pi, ZMod.card])
  rintro ⟨x, β⟩ ⟨y, γ⟩ heq; obtain rfl : β = γ := congrArg CSEPair.strideOffset heq
  have hv := congrArg CSEPair.partialVec heq
  have h1 := (hc x β).2.1.symm.trans ((congrFun hv ⟨3, by decide⟩).trans (hc y β).2.1)
  have h2 := (hc x β).2.2.symm.trans ((congrFun hv ⟨4, by decide⟩).trans (hc y β).2.2)
  refine Prod.ext (funext fun k ↦ ?_) rfl; fin_cases k
  exacts [(hc x β).1.symm.trans ((congrFun hv ⟨2, by decide⟩).trans (hc y β).1), h2,
    by by_cases hβ : β = 0 <;> simp only [hβ, ↓reduceIte] at h1 <;>
      [exact add_left_cancel (h2 ▸ h1); exact h1]]

/-- Exact CSE cardinalities for `K_{16}` at phase `7` (`h_7 = 10`, reuse start layer
`4 - twoAdicVal 10 = 3`): `|X_3^{(10)}| = 16` and `|X_4^{(10)}| = 8`. -/
theorem kernel16_cse_card_phase7 :
    windowHorizon transMat16 7 = 10 ∧
    4 - twoAdicVal (windowHorizon transMat16 7) = 3 ∧
    (getCSEPairs 4 (windowHorizon transMat16 7) (wpCandidatePrefixes transMat16 7 0) 3).card =
      16 ∧
    (getCSEPairs 4 (windowHorizon transMat16 7) (wpCandidatePrefixes transMat16 7 0) 4).card =
      8 := by
  have h7 : windowHorizon transMat16 7 = 10 := transMat16_horizon 7
  have hc4 : (getCSEPairs 4 (windowHorizon transMat16 7) (wpCandidatePrefixes transMat16 7 0)
      4).card = 8 := (cse_top_card isUnit_transMat16 7 10 h7 fun ψ hψ ↦ by
    rw [transMat16_horizon]; revert ψ hψ; decide).trans (by decide)
  have hZ : ∀ v, v ∈ wpCandidatePrefixes transMat16 7 0 ↔
      ∃ x : Fin 3 → ZMod 2, (fun k ↦ mkPref16_7 x ⟨k.1, h7 ▸ k.2⟩) = v := fun v ↦ ⟨fun hv ↦ by
    obtain ⟨wExt, hw, hc⟩ := wpPrefixes_elim_expr 4 (by decide) vecMul_transMat16_apply hv
    have hc5 : ∀ ψ : Fin 16, ψ.1 < 5 → kernel16Expr wExt ψ = 0 :=
      fun ψ hψ ↦ hc ψ (by change ψ.1 < 7; omega)
    have c8 : wExt 8 = 0 := hc 5 (by decide)
    have c9 : wExt 9 = wExt 6 := zmod2_eq_of_add_eq_zero (hc 6 (by decide))
    refine ⟨![wExt 5, wExt 6, wExt 7], funext fun k ↦ ?_⟩
    have hj (j : Fin 10) : mkPref16_7 ![wExt 5, wExt 6, wExt 7] j = wExt ⟨j.1, by omega⟩ := by
      fin_cases j <;> simp only [mkPref16_7] <;>
        first | exact (kernel16Expr_lt5 hc5 (by decide)).symm | exact c8.symm | exact c9.symm | rfl
    exact (hj ⟨k.1, h7 ▸ k.2⟩).trans (hw k).symm, by
      rintro ⟨x, rfl⟩
      refine mem_wpPrefixes_of 4 (by decide) vecMul_transMat16_apply
        (fun i ↦ if i.1 = 5 then x 0 else if i.1 = 6 ∨ i.1 = 9 then x 1 else if i.1 = 7 then x 2
          else if i.1 = 10 then x 0 + x 1 else 0)
        (fun k ↦ by
          have hk10 : k.1 < 10 := h7 ▸ k.2; dsimp [mkPref16_7]; split_ifs <;> first | rfl | omega)
        (fun s hs ↦ by rw [h7] at hs; split_ifs <;> first | omega | rfl)
        (fun ψ hψ ↦ by change ψ.1 < 7 at hψ; fin_cases ψ <;> dsimp only at hψ ⊢ <;>
          first | omega | rfl | exact CharTwo.add_self_eq_zero _)⟩
  exact ⟨h7, by rw [h7, twoAdicVal_eq_v2_32 (by decide)]; decide,
    getCSEPairs_phase7_card (windowHorizon transMat16 7) h7 _ hZ, hc4⟩

private def mkPref16_10 (a : ZMod 2) (k : Fin 10) : ZMod 2 := if k.1 = 7 then a else 0

private lemma getCSEPairs_phase10_card (Z : Finset (Fin 10 → ZMod 2))
    (hZ : ∀ v, v ∈ Z ↔ ∃ a : ZMod 2, mkPref16_10 a = v) :
    (getCSEPairs 4 10 Z ⟨3, by decide⟩).card = 4 := by
  have hc3 (a : ZMod 2) (b : Fin 2) :
      csePartialSum 4 3 5 (padWord 4 10 (mkPref16_10 a)) b ⟨3, by decide⟩ = a := by
    rw [csePartialSum_apply (by decide) (by decide), Matrix.vecMul, dotProduct]
    change ∑ k : Fin 2, _ = _; rw [Fin.sum_univ_two, polarTransformMatrix_one_eq_arikanKernel]
    simp [padWord_apply, mkPref16_10, arikanKernel_apply]
  refine (card_getCSEPairs_image_pair (by decide) rfl Z mkPref16_10
    (fun v hv _ ↦ by obtain ⟨a, rfl⟩ := (hZ v).mp hv; exact ⟨a, rfl⟩)
    (fun a ↦ (hZ _).mpr ⟨a, rfl⟩) ?_).trans (by simp [ZMod.card])
  rintro ⟨a, β⟩ ⟨b, γ⟩ heq; obtain rfl : β = γ := congrArg CSEPair.strideOffset heq
  exact Prod.ext ((hc3 a β).symm.trans
    ((congrFun (congrArg CSEPair.partialVec heq) ⟨3, by decide⟩).trans (hc3 b β))) rfl

/-- Concrete $K_{16}$ strict CSE-inclusion witness at $\phi = 10 \to 11$ ($h_{10} = 10$,
$h_{11} = 11$, $\mathcal{D}_{10} = \mathcal{D}_{11} = \emptyset$, $3 < 4 - \psi(11) = 4$):
$X_3^{(11)}$ embeds into $X_3^{(10)}$ via `getCSEPairs_subset_of_window_nonincreasing` and
`wpCandidatePrefixes_image_subset_of_horizon_succ`, yet strictly (`2 < 4`), witnessing strict CSE
subset inclusion in Section IV-D. -/
theorem kernel16_phase10_to_11_cse_strict_subset :
    windowHorizon transMat16 10 = 10 ∧
    windowHorizon transMat16 11 = 11 ∧
    decodingWindow transMat16 10 = ∅ ∧
    decodingWindow transMat16 11 = ∅ ∧
    3 < 4 - twoAdicVal 11 ∧
    (let Z10 : Finset (Fin 10 → ZMod 2) :=
      (wpCandidatePrefixes transMat16 10 0).image fun v k ↦
        v ⟨k.1, Nat.lt_of_lt_of_eq k.2 (congrArg (·.2.1) (kernel16_table_spec 10)).symm⟩
    let Z11 : Finset (Fin 11 → ZMod 2) :=
      (wpCandidatePrefixes transMat16 11 0).image fun v k ↦
        v ⟨k.1, Nat.lt_of_lt_of_eq k.2 (congrArg (·.2.1) (kernel16_table_spec 11)).symm⟩
    ∃ hh : 3 < 4 - twoAdicVal (10 + 1),
      (getCSEPairs 4 11 Z11 3).map
          (csePairCongr (div_two_pow_eq_of_lt_twoAdicVal hh)).toEmbedding ⊆
        getCSEPairs 4 10 Z10 3 ∧
      (getCSEPairs 4 11 Z11 3).map
          (csePairCongr (div_two_pow_eq_of_lt_twoAdicVal hh)).toEmbedding ≠
        getCSEPairs 4 10 Z10 3) ∧
    (getCSEPairs 4 (windowHorizon transMat16 11) (wpCandidatePrefixes transMat16 11 0) 3).card =
      2 ∧
    (getCSEPairs 4 (windowHorizon transMat16 10) (wpCandidatePrefixes transMat16 10 0) 3).card =
      4 ∧
    (getCSEPairs 4 (windowHorizon transMat16 11) (wpCandidatePrefixes transMat16 11 0) 3).card <
      (getCSEPairs 4 (windowHorizon transMat16 10)
        (wpCandidatePrefixes transMat16 10 0) 3).card := by
  have h10 : windowHorizon transMat16 10 = 10 := transMat16_horizon 10
  have h11 : windowHorizon transMat16 11 = 11 := transMat16_horizon 11
  have hlt11 : 3 < 4 - twoAdicVal 11 := by rw [twoAdicVal_eq_v2_32 (by decide)]; decide
  have hhor_succ : windowHorizon transMat16 ⟨10 + 1, by decide⟩ =
      windowHorizon transMat16 10 + 1 := by
    rw [show (⟨10 + 1, by decide⟩ : Fin 16) = 11 from rfl, h11, h10]
  have hsnoc0 : Fin.snoc (α := fun _ ↦ ZMod 2) (0 : Fin 10 → ZMod 2) (0 : ZMod 2) = 0 := by decide
  let Z10 : Finset (Fin 10 → ZMod 2) := (wpCandidatePrefixes transMat16 10 0).image fun v k ↦
    v ⟨k.1, Nat.lt_of_lt_of_eq k.2 (congrArg (·.2.1) (kernel16_table_spec 10)).symm⟩
  let Z11 : Finset (Fin 11 → ZMod 2) := (wpCandidatePrefixes transMat16 11 0).image fun v k ↦
    v ⟨k.1, Nat.lt_of_lt_of_eq k.2 (congrArg (·.2.1) (kernel16_table_spec 11)).symm⟩
  have hsub_pref : Z11.image (fun v' i ↦ v' i.castSucc) ⊆ Z10 := by
    rintro v hv; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨_, wpCandidatePrefixes_image_subset_of_horizon_succ transMat16 10
      (by decide) hhor_succ 0 0 (Finset.mem_image.mpr ⟨v', by simpa [hsnoc0] using hv', rfl⟩), rfl⟩
  have hsub_cse := getCSEPairs_subset_of_window_nonincreasing (t := 4) (h := 10) (by decide)
    Z10 Z11 hsub_pref ⟨3, by decide⟩ hlt11
  have hZ11 : Z11 = {0} := by
    have hc1 := (card_wpCandidatePrefixes_of_lt_horizon isUnit_transMat16 11 (fun ψ hψ ↦ by
      rw [transMat16_horizon ψ, h11]; revert ψ hψ; decide) 0).trans (by rw [h11])
    obtain ⟨_, hu⟩ := Finset.card_eq_one.mp hc1
    have h0m : (0 : Fin (windowHorizon transMat16 11) → ZMod 2) ∈
        wpCandidatePrefixes transMat16 11 0 := (mem_wpCandidatePrefixes_iff _ _ _ _).mpr
      ⟨0, (mem_wpPathFinset_iff _ _ _ _).mpr fun _ _ ↦ by simp, rfl⟩
    rw [hu, Finset.mem_singleton] at h0m; dsimp only [Z11]; rw [hu, ← h0m, Finset.image_singleton]
    rfl
  have hc11_Z : (getCSEPairs 4 11 Z11 3).card = 2 := by
    rw [hZ11, show ({0} : Finset (Fin 11 → ZMod 2)) = Finset.univ.filter
      (fun v ↦ ∀ k : Fin 11, k.1 < 11 → v k = 0) from by ext v; simp [funext_iff],
      card_getCSEPairs_freeSuffix 4 11 11 le_rfl (by decide) 3]; decide
  have hZ10 : ∀ v, v ∈ Z10 ↔ ∃ a : ZMod 2, mkPref16_10 a = v := fun v ↦ by
    have hp10 : ∀ u, u ∈ wpCandidatePrefixes transMat16 10 0 ↔
        ∃ a : ZMod 2, (fun k ↦ mkPref16_10 a ⟨k.1, h10 ▸ k.2⟩) = u := fun u ↦ ⟨fun hu ↦ by
      obtain ⟨wExt, hw, hc⟩ := wpPrefixes_elim_expr 4 (by decide) vecMul_transMat16_apply hu
      have hc5 : ∀ ψ : Fin 16, ψ.1 < 5 → kernel16Expr wExt ψ = 0 :=
        fun ψ hψ ↦ hc ψ (by change ψ.1 < 10; omega)
      have c5 : wExt 5 = 0 := hc 8 (by decide); have c6 : wExt 6 = 0 := hc 9 (by decide)
      have c8 : wExt 8 = 0 := hc 5 (by decide)
      have c9 : wExt 9 = 0 := by have h := zmod2_eq_of_add_eq_zero (hc 6 (by decide)); rwa [c6] at h
      refine ⟨wExt 7, funext fun k ↦ ?_⟩
      have hj (j : Fin 10) : mkPref16_10 (wExt 7) j = wExt ⟨j.1, by omega⟩ := by
        fin_cases j <;> simp only [mkPref16_10] <;> first
          | exact (kernel16Expr_lt5 hc5 (by decide)).symm | exact c5.symm | exact c6.symm
          | exact c8.symm | exact c9.symm | rfl
      exact (hj ⟨k.1, h10 ▸ k.2⟩).trans (hw k).symm,
      fun ⟨a, ha⟩ ↦ ha ▸ mem_wpPrefixes_of 4 (by decide) vecMul_transMat16_apply
        (fun s : Fin (2 ^ 4) ↦ if s.1 = 7 then a else 0) (fun _ ↦ by dsimp [mkPref16_10])
        (fun s hs ↦ by rw [h10] at hs; split_ifs <;> first | omega | rfl) (fun ψ hψ ↦ by
          change ψ.1 < 10 at hψ; fin_cases ψ <;> dsimp only at hψ ⊢ <;> first | omega | rfl)⟩
    simp only [Z10, Finset.mem_image, hp10]
    exact ⟨fun ⟨_, ⟨a, ha⟩, h⟩ ↦ ⟨a, by subst ha; ext k; exact congrFun h k⟩,
      fun ⟨a, ha⟩ ↦ ⟨_, ⟨a, rfl⟩, by subst ha; ext k; rfl⟩⟩
  have hc10_Z : (getCSEPairs 4 10 Z10 3).card = 4 := getCSEPairs_phase10_card Z10 hZ10
  have hc11 := (card_getCSEPairs_image_cast h11 _ 3).trans hc11_Z
  have hc10 := (card_getCSEPairs_image_cast h10 _ 3).trans hc10_Z
  have hne : (getCSEPairs 4 11 Z11 3).map (csePairCongr
      (div_two_pow_eq_of_lt_twoAdicVal hlt11)).toEmbedding ≠ getCSEPairs 4 10 Z10 3 := fun heq ↦ by
    have := congrArg Finset.card heq; rw [Finset.card_map, hc11_Z, hc10_Z] at this; omega
  exact ⟨h10, h11, by rw [transMat16_window]; rfl, by rw [transMat16_window]; rfl, hlt11,
    ⟨hlt11, hsub_cse, hne⟩, hc11, hc10, by rw [hc11, hc10]; decide⟩

private lemma scPathPenalty_eq_zero_iff_hard (S : ℝ) (c : ZMod 2) :
    (c = (if S < 0 then 1 else 0) → scPathPenalty S c = 0) ∧
    (c ≠ (if S < 0 then 1 else 0) → scPathPenalty S c = -|S|) := by
  rw [scPathPenalty_eq_min]; have h10 : (1 : ZMod 2) ≠ 0 := by decide
  by_cases hlt : S < 0 <;> rcases zmod2_cases c with rfl | rfl <;>
    simp only [hlt, ↓reduceIte, one_mul, ite_eq_right_iff.mpr fun h ↦ absurd h h10, neg_one_mul]
  exacts [⟨fun h ↦ absurd h h10.symm, fun _ ↦ by rw [abs_of_neg hlt, neg_neg, min_eq_left hlt.le]⟩,
    ⟨fun _ ↦ min_eq_right (neg_nonneg.mpr hlt.le), fun h ↦ absurd rfl h⟩,
    ⟨fun _ ↦ min_eq_right (not_lt.mp hlt), fun h ↦ absurd rfl h⟩, ⟨fun h ↦ absurd h h10,
      fun _ ↦ by rw [abs_of_nonneg (not_lt.mp hlt), min_eq_left (neg_nonpos.mpr (not_lt.mp hlt))]⟩]

/-- Phase-5 FHT / Reed–Muller coset $\arg\max$ identity (Section VI-B): maximizing the outer-block
penalty $\sum_{\beta=0}^3 \tau(S[\beta], (v_4^7 F_2)_\beta)$ over $v_5^7 \in \mathbb{F}_2^3$ at
fixed $v_4$ yields $0$ when the hard-decision parity $\sum_{\beta=0}^3 \mathbf{1}[S[\beta] < 0]$
matches $v_4$, and $-\min(\min(|S[0]|, |S[1]|), \min(|S[2]|, |S[3]|))$ (computed in three
comparisons) otherwise. -/
theorem kernel16_phase5_fht_argmax_penalty (S : Fin 4 → ℝ) (v4 : ZMod 2) :
    let hard : Fin 4 → ZMod 2 := fun β ↦ if S β < 0 then 1 else 0
    let coset : Finset (Fin 4 → ZMod 2) :=
      Finset.univ.image fun w : Fin 3 → ZMod 2 ↦
        (fun j : Fin 4 ↦ match j.1 with | 0 => v4 | 1 => w 0 | 2 => w 1 | _ => w 2) ᵥ*
          polarTransformMatrix 2
    coset.sup' (Finset.univ_nonempty.image _) (fun c ↦ ∑ β : Fin 4, scPathPenalty (S β) (c β)) =
      if (∑ β : Fin 4, hard β) = v4 then 0
      else -min (min |S 0| |S 1|) (min |S 2| |S 3|) := by
  intro hard coset
  have hF2 (i j : Fin 4) : polarTransformMatrix 2 i j = arikanKernel ⟨i.1 / 2, by omega⟩
      ⟨j.1 / 2, by omega⟩ * arikanKernel ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩ := by
    have h2 (x : Fin 4) : x = ⟨2 * (⟨x.1 / 2, by omega⟩ : Fin 2).1 +
        (⟨x.1 % 2, by omega⟩ : Fin 2).1, by omega⟩ := Fin.ext (by simp; omega)
    conv_lhs => rw [h2 i, h2 j, polarTransformMatrix_succ_two_mul 1,
      polarTransformMatrix_one_eq_arikanKernel]
  have hmul (a b d e : ZMod 2) : (fun j : Fin 4 ↦ match j.1 with
      | 0 => a | 1 => b | 2 => d | _ => e) ᵥ* polarTransformMatrix 2 =
      ![a + b + d + e, b + e, d + e, e] := by
    ext β; rw [Matrix.vecMul_eq_sum, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hF2, arikanKernel_apply]; fin_cases β <;> simp
  have hcoset_iff (c : Fin 4 → ZMod 2) : c ∈ coset ↔ ∑ β : Fin 4, c β = v4 := by
    simp only [coset, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hsum ↦ ⟨![c 1 + c 3, c 2 + c 3, c 3], ?_⟩⟩
    · rw [← hw, hmul, Fin.sum_univ_four]
      exact (by decide : ∀ x y z t : ZMod 2, (x + y + z + t) + (y + t) + (z + t) + t = x) _ _ _ _
    · rw [hmul]; rw [Fin.sum_univ_four] at hsum
      have hz := (by decide : ∀ a b d e v : ZMod 2, a + b + d + e = v → v + (b + e) + (d + e) +
        e = a ∧ (b + e) + e = b ∧ (d + e) + e = d) (c 0) (c 1) (c 2) (c 3) v4 hsum
      ext β; fin_cases β <;> simp [hz.1, hz.2.1, hz.2.2]
  by_cases hpar : (∑ β : Fin 4, hard β) = v4
  · simp only [hpar, ↓reduceIte]; exact le_antisymm ((Finset.sup'_le_iff _ _).mpr fun c _ ↦
      Finset.sum_nonpos fun _ _ ↦ scPathPenalty_nonpos _ _) ((Finset.sum_eq_zero fun β _ ↦
      (scPathPenalty_eq_zero_iff_hard _ _).1 rfl) ▸ Finset.le_sup'
      (fun c ↦ ∑ β : Fin 4, scPathPenalty (S β) (c β)) ((hcoset_iff hard).mpr hpar))
  · simp only [hpar, ↓reduceIte]
    have hm_le : ∀ β : Fin 4, min (min |S 0| |S 1|) (min |S 2| |S 3|) ≤ |S β| :=
      fun β ↦ by fin_cases β <;> simp [min_le_iff]
    obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : Fin 4, |S β₀| = min (min |S 0| |S 1|) (min |S 2| |S 3|) := by
      simp only [min_def]; split_ifs <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun c hc ↦ ?_) ?_
    · obtain ⟨β₁, hβ₁⟩ : ∃ β : Fin 4, c β ≠ hard β := by
        by_contra hall; push Not at hall
        exact hpar ((Finset.sum_congr rfl fun β _ ↦ (hall β).symm).trans ((hcoset_iff c).mp hc))
      linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
        (fun β ↦ scPathPenalty (S β) (c β)) (Finset.mem_univ β₁), (scPathPenalty_eq_zero_iff_hard
        (S β₁) (c β₁)).2 hβ₁, Finset.sum_nonpos fun β (_ : β ∈ Finset.univ.erase β₁) ↦
        scPathPenalty_nonpos (S β) (c β), hm_le β₁]
    · let cStar : Fin 4 → ZMod 2 := fun β ↦ if β = β₀ then hard β + 1 else hard β
      have hcStar_sum : ∑ β : Fin 4, cStar β = v4 := by
        simp_rw [show ∀ β : Fin 4, cStar β = hard β + if β = β₀ then 1 else 0 from
          fun β ↦ by dsimp [cStar]; split_ifs <;> simp [*], Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact (by decide : ∀ x y : ZMod 2, x ≠ y → x + 1 = y) _ _ hpar
      have hcStar_val : (∑ β : Fin 4, scPathPenalty (S β) (cStar β)) =
          -min (min |S 0| |S 1|) (min |S 2| |S 3|) := by
        rw [Finset.sum_eq_single β₀]; · rw [(scPathPenalty_eq_zero_iff_hard (S β₀) (cStar β₀)).2 (by
          simp only [cStar, ↓reduceIte]; exact (by decide : ∀ x : ZMod 2, x + 1 ≠ x) _), hβ₀]
        exacts [fun β _ hne ↦ (scPathPenalty_eq_zero_iff_hard _ _).1 (by simp [cStar, hne, hard]),
          fun hm ↦ False.elim (hm (Finset.mem_univ _))]
      exact hcStar_val ▸ Finset.le_sup' (fun c ↦ ∑ β : Fin 4, scPathPenalty (S β) (c β))
        ((hcoset_iff cStar).mpr hcStar_sum)

/-- Phase-5 path-score maximization identity on `K_{16}` (`processing.tex`, Section VI-B):
at fixed `uPrev : Fin 5 → ZMod 2`, maximizing `arikanPathScore 4 7` over $v_5^7 \in \mathbb{F}_2^3$
equals `arikanPathScore 4 3 (u_0^3) llr` plus the three-comparison FHT/Reed–Muller coset optimum
from `kernel16_phase5_fht_argmax_penalty` evaluated at `S = cseLLR 4 2 1`. -/
theorem kernel16_phase5_pathScore_sup (uPrev : Fin 5 → ZMod 2) (llr : Fin (2 ^ 4) → ℝ) :
    let mkV (w : Fin 3 → ZMod 2) : Fin 8 → ZMod 2 :=
      fun k ↦ if hk : k.1 < 5 then uPrev ⟨k.1, hk⟩ else w ⟨k.1 - 5, by omega⟩
    let S : Fin 4 → ℝ := fun β ↦
      cseLLR 4 2 1 (padWord 4 8 (mkV 0)) llr ⟨β.1, Nat.lt_of_lt_of_eq β.2 (by decide)⟩
    let hard : Fin 4 → ZMod 2 := fun β ↦ if S β < 0 then 1 else 0
    (Finset.univ : Finset (Fin 3 → ZMod 2)).sup' Finset.univ_nonempty
        (fun w ↦ arikanPathScore 4 7 (mkV w) llr) =
      arikanPathScore 4 3 (fun k : Fin 4 ↦ uPrev ⟨k.1, by omega⟩) llr +
        if (∑ β : Fin 4, hard β) = uPrev 4 then 0
        else -min (min |S 0| |S 1|) (min |S 2| |S 3|) := by
  intro mkV S hard
  let base : ℝ := arikanPathScore 4 3 (fun k : Fin 4 ↦ uPrev ⟨k.1, by omega⟩) llr
  let g : (Fin 3 → ZMod 2) → Fin 4 → ZMod 2 := fun w ↦ (fun j : Fin 4 ↦ match j.1 with
    | 0 => uPrev 4 | 1 => w 0 | 2 => w 1 | _ => w 2) ᵥ* polarTransformMatrix 2
  have hf (w : Fin 3 → ZMod 2) :
      arikanPathScore 4 7 (mkV w) llr = base + ∑ β : Fin 4, scPathPenalty (S β) (g w β) := by
    have hS (β : Fin 4) : cseLLR 4 2 1 (padWord 4 8 (mkV w)) llr
        ⟨β.1, Nat.lt_of_lt_of_eq β.2 (by decide)⟩ = S β := by
      dsimp only [S]; rw [cseLLR_apply (by decide), cseLLR_apply (by decide)]; congr 1; ext i
      rw [csePartialSum_apply (by decide) (by decide), csePartialSum_apply (by decide) (by decide)]
      congr 1; funext k; have hi := Nat.lt_one_iff.mp i.isLt; have hk := k.isLt
      simp only [padWord_apply, show 2 ^ (4 - 2) * i.1 + k.1 < 8 by rw [hi]; omega, ↓reduceDIte,
        mkV, show 2 ^ (4 - 2) * i.1 + k.1 < 5 by rw [hi]; omega]
    have htail : (fun r : Fin (2 ^ 2) ↦ mkV w ⟨4 + r.1, by omega⟩) = fun j : Fin 4 ↦
        match j.1 with | 0 => uPrev 4 | 1 => w 0 | 2 => w 1 | _ => w 2 :=
      funext fun j ↦ by fin_cases j <;> simp [mkV]
    rw [arikanPathScore_telescoping (by decide : 3 ≤ 7) (mkV w) llr,
      show arikanPathScore 4 3 (fun k : Fin 4 ↦ mkV w ⟨k.1, by omega⟩) llr = base from
        congrArg (arikanPathScore 4 3 · llr) (funext fun k ↦ by simp [mkV, show k.1 < 5 by omega])]
    exact congrArg (base + ·) ((Finset.sum_congr rfl fun _ _ ↦ rfl).trans
      ((scScoreOuter_block (t := 4) (q := 2) (i := 4) (by decide) (by decide) (by decide)
        (mkV w) llr).trans (Finset.sum_congr rfl fun β _ ↦ congrArg₂ scPathPenalty (hS β)
          (congrFun (congrArg (· ᵥ* polarTransformMatrix 2) htail) β))))
  have hsup : (Finset.univ : Finset (Fin 3 → ZMod 2)).sup' Finset.univ_nonempty
        (fun w ↦ arikanPathScore 4 7 (mkV w) llr) = base + (Finset.univ.image g).sup'
        (Finset.univ_nonempty.image _) (fun c ↦ ∑ β : Fin 4, scPathPenalty (S β) (c β)) := by
    refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun w _ ↦ ?_)
      (le_sub_iff_add_le'.mp ((Finset.sup'_le_iff _ _).mpr fun c hc ↦ ?_))
    · rw [hf w]; gcongr; exact Finset.le_sup' (fun c : Fin 4 → ZMod 2 ↦
        ∑ β : Fin 4, scPathPenalty (S β) (c β)) (Finset.mem_image_of_mem g (Finset.mem_univ w))
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hc
      linarith [Finset.le_sup' (fun w ↦ arikanPathScore 4 7 (mkV w) llr) (Finset.mem_univ w), hf w]
  rw [hsup, kernel16_phase5_fht_argmax_penalty S (uPrev 4)]

private def step1SpecOp (h hPrev : ℕ) (D : Finset ℕ) (q1 q2 : ℕ) : OpCount :=
  let B1 := h - hPrev; let B2 := h - (hPrev + 1)
  if hPrev + 1 < h then
    if B1 = 2 ^ q1 ∧ 0 < q1 ∧ B1 ∣ hPrev ∧ hPrev ∉ D ∧ ∀ k ∈ Finset.Ico (hPrev + 1) h, k ∈ D
    then ⟨q1 * B1, 0⟩ else if B2 = 2 ^ q2 ∧ 0 < q2 ∧ B2 ∣ (hPrev + 1) ∧
      ∀ k ∈ Finset.Ico (hPrev + 1) h, k ∈ D then ⟨2 ^ B2 - 1, 0⟩
    else ⟨B2 * 2 ^ (D.card + 1), 0⟩ else 0

private def step4SpecOp (h hPrev : ℕ) (D : Finset ℕ) (q1 q2 : ℕ) : OpCount :=
  let d := D.card; let B1 := h - hPrev; let B2 := h - (hPrev + 1)
  if h = hPrev + 1 then ⟨0, 2 ^ d - 1⟩ else if hPrev + 1 < h then
    if B1 = 2 ^ q1 ∧ 0 < q1 ∧ B1 ∣ hPrev ∧ hPrev ∉ D ∧ ∀ k ∈ Finset.Ico (hPrev + 1) h, k ∈ D
    then ⟨0, (B1 - 1) + (2 ^ d - 1)⟩ else if B2 = 2 ^ q2 ∧ 0 < q2 ∧ B2 ∣ (hPrev + 1) ∧
      ∀ k ∈ Finset.Ico (hPrev + 1) h, k ∈ D then ⟨0, 2 ^ d - 1⟩ else ⟨0, 2 ^ (d + 1) - 2⟩
  else ⟨0, 2 ^ (d + 1) - 2⟩

private lemma transMat_step14 {t : ℕ} (ht : 2 ^ t ≤ 32) (ht0 : 0 < 2 ^ t)
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (spec : Fin (2 ^ t) → ℕ × ℕ × Finset ℕ)
    (hs : ∀ ψ, windowHorizon T ψ = (spec ψ).2.1) (hw : ∀ ψ, decodingWindow T ψ = (spec ψ).2.2)
    (φ : Fin (2 ^ t)) (h0 : 0 < φ.1) :
    wpStep1OpCount T φ = step1SpecOp (spec φ).2.1 (spec ⟨φ.1 - 1, by omega⟩).2.1 (spec φ).2.2
        (v2_32 ((spec φ).2.1 - (spec ⟨φ.1 - 1, by omega⟩).2.1))
        (v2_32 ((spec φ).2.1 - ((spec ⟨φ.1 - 1, by omega⟩).2.1 + 1))) ∧
    wpStep4OpCount T φ =
      (if ∃ h1 : φ.1 + 1 < 2 ^ t, (spec ⟨φ.1 + 1, h1⟩).2.1 = (spec φ).2.1 then
        ⟨0, 2 ^ ((spec φ).2.2.card + 1) - 2⟩
      else step4SpecOp (spec φ).2.1 (spec ⟨φ.1 - 1, by omega⟩).2.1 (spec φ).2.2
        (v2_32 ((spec φ).2.1 - (spec ⟨φ.1 - 1, by omega⟩).2.1))
        (v2_32 ((spec φ).2.1 - ((spec ⟨φ.1 - 1, by omega⟩).2.1 + 1)))) := by
  have h1 : (spec φ).2.1 - (spec ⟨φ.1 - 1, by omega⟩).2.1 < 32 := by
    have := windowHorizon_lt ht0 T φ; rw [← hs]; omega
  have h2 : (spec φ).2.1 - ((spec ⟨φ.1 - 1, by omega⟩).2.1 + 1) < 32 := by omega
  have hs1 : wpStep1OpCount T φ = if 0 < φ.1 then step1SpecOp (windowHorizon T φ)
      (windowHorizon T ⟨φ.1 - 1, by omega⟩) (decodingWindow T φ) (twoAdicVal (windowHorizon T φ -
      windowHorizon T ⟨φ.1 - 1, by omega⟩)) (twoAdicVal (windowHorizon T φ -
      (windowHorizon T ⟨φ.1 - 1, by omega⟩ + 1))) else if 0 < windowHorizon T φ then
      ⟨windowHorizon T φ * 2 ^ ((decodingWindow T φ).card + 1), 0⟩ else 0 := rfl
  have hs4 : wpStep4OpCount T φ = if ∃ h1 : φ.1 + 1 < 2 ^ t, windowHorizon T ⟨φ.1 + 1, h1⟩ =
      windowHorizon T φ then ⟨0, 2 ^ ((decodingWindow T φ).card + 1) - 2⟩ else if 0 < φ.1 then
      step4SpecOp (windowHorizon T φ) (windowHorizon T ⟨φ.1 - 1, by omega⟩) (decodingWindow T φ)
      (twoAdicVal (windowHorizon T φ - windowHorizon T ⟨φ.1 - 1, by omega⟩))
      (twoAdicVal (windowHorizon T φ - (windowHorizon T ⟨φ.1 - 1, by omega⟩ + 1))) else
      ⟨0, 2 ^ ((decodingWindow T φ).card + 1) - 2⟩ := rfl
  by_cases hlt : (spec ⟨φ.1 - 1, by omega⟩).2.1 + 1 < (spec φ).2.1
  · constructor <;> [rw [hs1]; rw [hs4]] <;> simp only [h0, ↓reduceIte, hs, hw,
      twoAdicVal_eq_v2_32 h1 (by omega), twoAdicVal_eq_v2_32 h2 (by omega)]
  · constructor <;> [rw [hs1]; rw [hs4]] <;>
      simp only [h0, ↓reduceIte, hs, hw, step1SpecOp, step4SpecOp, hlt]

private lemma wpStep2CSEOpCount_eq_res {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t)) (h a : ℕ)
    (hh : windowHorizon T φ = h) (ha : t - twoAdicVal (windowHorizon T φ) = a) (c : ℕ → ℕ)
    (hc : ∀ l (hl : l ≤ t), a ≤ l → (getCSEPairs t (windowHorizon T φ)
      (wpCandidatePrefixes T φ 0) ⟨l, Nat.lt_succ_of_le hl⟩).card = c l) (A C : ℕ)
    (hA : (∑ l ∈ Finset.Icc a t, if (h / 2 ^ (t - l)) % 2 = 0 then 0 else c l) = A)
    (hC : (∑ l ∈ Finset.Icc a t, if (h / 2 ^ (t - l)) % 2 = 0 then c l else 0) = C) :
    wpStep2CSEOpCount T φ = ⟨A, C⟩ := by
  have hraw : wpStep2CSEOpCount T φ = ∑ lay ∈ (Finset.Icc (t - twoAdicVal (windowHorizon T φ))
      t).attach, if (windowHorizon T φ / 2 ^ (t - lay.1)) % 2 = 0 then ⟨0, (getCSEPairs t
      (windowHorizon T φ) (wpCandidatePrefixes T φ 0) ⟨lay.1, Nat.lt_succ_of_le
      (Finset.mem_Icc.mp lay.2).2⟩).card⟩ else ⟨(getCSEPairs t (windowHorizon T φ)
      (wpCandidatePrefixes T φ 0) ⟨lay.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp lay.2).2⟩).card,
      0⟩ := rfl
  have hsum : wpStep2CSEOpCount T φ = ∑ l ∈ Finset.Icc a t,
      if (h / 2 ^ (t - l)) % 2 = 0 then ⟨0, c l⟩ else ⟨c l, 0⟩ := by
    rw [hraw, Finset.sum_congr rfl (fun lay _ ↦ ?_), Finset.sum_attach _ (fun l ↦
      if (h / 2 ^ (t - l)) % 2 = 0 then ⟨0, c l⟩ else ⟨c l, 0⟩), ha]
    have hm := Finset.mem_Icc.mp lay.2; rw [hc lay.1 hm.2 (ha ▸ hm.1)]
    exact if_congr (eq_iff_iff.mp (congrArg (fun x ↦ x / 2 ^ (t - lay.1) % 2 = 0) hh)) rfl rfl
  rw [hsum]; ext
  · rw [opCount_sum_adds]; exact (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl).trans hA
  · rw [opCount_sum_comps]; exact (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl).trans hC

private lemma wpStep3OpCount_eq {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) : wpStep3OpCount T φ = ⟨2 ^ (decodingWindow T φ).card, 0⟩ := rfl

private lemma wpActivePhaseOpCount_pos {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (hact : (decodingWindow T φ).Nonempty ∧
      (0 < φ.1 → windowHorizon T φ ≠ windowHorizon T ⟨φ.1 - 1, by omega⟩)) :
    wpActivePhaseOpCount T φ = wpStep1OpCount T φ + wpStep2CSEOpCount T φ +
      wpStep3OpCount T φ + wpStep4OpCount T φ + ⟨1, 0⟩ :=
  (rfl : wpActivePhaseOpCount T φ = _).trans (ite_eq_left_iff.mpr fun h ↦ absurd hact h)

private lemma wpActivePhaseOpCount_neg {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (hnot : ¬ ((decodingWindow T φ).Nonempty ∧
      (0 < φ.1 → windowHorizon T φ ≠ windowHorizon T ⟨φ.1 - 1, by omega⟩))) :
    wpActivePhaseOpCount T φ = 0 :=
  (rfl : wpActivePhaseOpCount T φ = _).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)

private abbrev stepQuad {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (a b c d : OpCount) : Prop :=
  wpStep1OpCount T φ = a ∧ wpStep2CSEOpCount T φ = b ∧
    wpStep3OpCount T φ = c ∧ wpStep4OpCount T φ = d

private lemma wp_table_val {t : ℕ} {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)}
    {φ : Fin (2 ^ t)} (f : Fin (2 ^ t) → OpCount)
    (hf : f φ = wpStep1OpCount T φ + wpStep2CSEOpCount T φ + wpStep3OpCount T φ +
      wpStep4OpCount T φ + ⟨1, 0⟩) {s1 s2 s3 s4 : OpCount} (a c : ℕ)
    (hq : stepQuad T φ s1 s2 s3 s4) (ha : s1.adds + s2.adds + s3.adds + s4.adds + 1 = a)
    (hc : s1.comps + s2.comps + s3.comps + s4.comps = c) :
    f φ = ⟨a, c⟩ ∧ (f φ).total = a + c := by
  have heq : f φ = ⟨a, c⟩ := by
    rw [hf, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
    ext <;> simp only [OpCount.add_adds, OpCount.add_comps] <;> assumption
  exact ⟨heq, by rw [heq, OpCount.total_def]⟩

private lemma kernel16_partition (φ : Fin 16) :
    ((decodingWindow (transitionMatrix (t := 4) kernel16) φ = ∅ ∧
      (0 < φ.1 → windowHorizon (transitionMatrix (t := 4) kernel16) φ ≠
        windowHorizon (transitionMatrix (t := 4) kernel16) ⟨φ.1 - 1, by omega⟩)) ↔
      (φ.1 ≤ 4 ∨ 11 ≤ φ.1)) ∧
    ((0 < φ.1 ∧ windowHorizon (transitionMatrix (t := 4) kernel16) φ =
      windowHorizon (transitionMatrix (t := 4) kernel16) ⟨φ.1 - 1, by omega⟩) ↔
      (8 ≤ φ.1 ∧ φ.1 ≤ 10)) ∧
    (((decodingWindow (transitionMatrix (t := 4) kernel16) φ).Nonempty ∧
      (0 < φ.1 → windowHorizon (transitionMatrix (t := 4) kernel16) φ ≠
        windowHorizon (transitionMatrix (t := 4) kernel16) ⟨φ.1 - 1, by omega⟩)) ↔
      (5 ≤ φ.1 ∧ φ.1 ≤ 7)) := by
  rw [transitionMatrix_kernel16_eq_transMat16, transMat16_window]; simp_rw [transMat16_horizon]
  fin_cases φ <;> decide

private lemma kernel16_steps_5_to_7 :
    stepQuad (t := 4) transMat16 5 ⟨8, 0⟩ ⟨16, 24⟩ ⟨8, 0⟩ ⟨0, 10⟩ ∧
    stepQuad (t := 4) transMat16 6 0 ⟨8, 0⟩ ⟨8, 0⟩ ⟨0, 7⟩ ∧
    stepQuad (t := 4) transMat16 7 0 ⟨16, 8⟩ ⟨8, 0⟩ ⟨0, 14⟩ := by
  have h5 := kernel16_cse_card_phase5; have h6 := kernel16_cse_card_phase6
  have h7 := kernel16_cse_card_phase7
  have hs14 := fun φ h0 ↦ transMat_step14 (t := 4) (by decide) (by decide) transMat16 table16Spec
    transMat16_horizon transMat16_window φ h0
  have hs2_5 := wpStep2CSEOpCount_eq_res (t := 4) transMat16 5 8 1 h5.1 h5.2.1
    (fun l ↦ if l = 1 then 16 else 8) (fun l hl ha ↦ by
      rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl | rfl
      exacts [h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2]) 16 24 (by decide) (by decide)
  have hs2_6 := wpStep2CSEOpCount_eq_res (t := 4) transMat16 6 9 4 h6.1 h6.2.1 (fun _ ↦ 8)
    (fun l hl ha ↦ by cases Nat.le_antisymm hl ha; exact h6.2.2) 8 0 (by decide) (by decide)
  have hs2_7 := wpStep2CSEOpCount_eq_res (t := 4) transMat16 7 10 3 h7.1 h7.2.1
    (fun l ↦ if l = 3 then 16 else 8) (fun l hl ha ↦ by
      rcases (by omega : l = 3 ∨ l = 4) with rfl | rfl; exacts [h7.2.2.1, h7.2.2.2])
    16 8 (by decide) (by decide)
  refine ⟨⟨?_, hs2_5, ?_, ?_⟩, ⟨?_, hs2_6, ?_, ?_⟩, ⟨?_, hs2_7, ?_, ?_⟩⟩
  all_goals first | (rw [(hs14 _ (by decide)).1]; ext <;> simp only [opCount_zero_adds,
    opCount_zero_comps] <;> decide) | (rw [wpStep3OpCount_eq, transMat16_window]; ext <;> decide) |
    (rw [(hs14 _ (by decide)).2]; ext <;> decide)

/-- Table II `(additions, comparisons)` operation counts for phases $5, 6, 7$ of `K_{16}`,
computed directly from `wpActivePhaseOpCount (transitionMatrix (t := 4) kernel16)`. -/
noncomputable def kernel16TableIIOpCount (φ : Fin 16) : OpCount :=
  wpActivePhaseOpCount (transitionMatrix (t := 4) kernel16) φ

/-- Exact agreement of `kernel16TableIIOpCount` with Table II (`(33, 34)` / `67`, `(17, 7)` /
`24`, and `(25, 22)` / `47`), vanishing outside phases $5..7$, and exact per-step Algorithm 3
breakdowns at phases $5, 6, 7$. -/
theorem kernel16_tableII_spec :
    kernel16TableIIOpCount 5 = ⟨33, 34⟩ ∧ (kernel16TableIIOpCount 5).total = 67 ∧
    kernel16TableIIOpCount 6 = ⟨17, 7⟩ ∧ (kernel16TableIIOpCount 6).total = 24 ∧
    kernel16TableIIOpCount 7 = ⟨25, 22⟩ ∧ (kernel16TableIIOpCount 7).total = 47 ∧
    (∀ φ : Fin 16, ¬ (5 ≤ φ.1 ∧ φ.1 ≤ 7) → kernel16TableIIOpCount φ = 0) ∧
    (wpStep1OpCount (transitionMatrix (t := 4) kernel16) 5 = ⟨8, 0⟩ ∧
      wpStep2CSEOpCount (transitionMatrix (t := 4) kernel16) 5 = ⟨16, 24⟩ ∧
      wpStep3OpCount (transitionMatrix (t := 4) kernel16) 5 = ⟨8, 0⟩ ∧
      wpStep4OpCount (transitionMatrix (t := 4) kernel16) 5 = ⟨0, 10⟩) ∧
    (wpStep1OpCount (transitionMatrix (t := 4) kernel16) 6 = 0 ∧
      wpStep2CSEOpCount (transitionMatrix (t := 4) kernel16) 6 = ⟨8, 0⟩ ∧
      wpStep3OpCount (transitionMatrix (t := 4) kernel16) 6 = ⟨8, 0⟩ ∧
      wpStep4OpCount (transitionMatrix (t := 4) kernel16) 6 = ⟨0, 7⟩) ∧
    (wpStep1OpCount (transitionMatrix (t := 4) kernel16) 7 = 0 ∧
      wpStep2CSEOpCount (transitionMatrix (t := 4) kernel16) 7 = ⟨16, 8⟩ ∧
      wpStep3OpCount (transitionMatrix (t := 4) kernel16) 7 = ⟨8, 0⟩ ∧
      wpStep4OpCount (transitionMatrix (t := 4) kernel16) 7 = ⟨0, 14⟩) := by
  have ⟨s5, s6, s7⟩ := kernel16_steps_5_to_7
  have hz : (0 : OpCount) = ⟨0, 0⟩ := by ext <;> simp only [opCount_zero_adds, opCount_zero_comps]
  have hval (φ : Fin 16) (hφ : 5 ≤ φ.1 ∧ φ.1 ≤ 7) {s1 s2 s3 s4} (a c : ℕ)
      (hq : stepQuad (t := 4) transMat16 φ s1 s2 s3 s4) :=
    wp_table_val (t := 4) (T := transMat16) (φ := φ) kernel16TableIIOpCount (by
      rw [kernel16TableIIOpCount, wpActivePhaseOpCount_pos (t := 4) _ φ
        ((kernel16_partition φ).2.2.mpr hφ), transitionMatrix_kernel16_eq_transMat16]) a c hq
  have v5 := hval 5 (by decide) 33 34 s5 (by decide) (by decide)
  have v6 := hval 6 (by decide) 17 7 ⟨s6.1.trans hz, s6.2⟩ (by decide) (by decide)
  have v7 := hval 7 (by decide) 25 22 ⟨s7.1.trans hz, s7.2⟩ (by decide) (by decide)
  rw [transitionMatrix_kernel16_eq_transMat16]
  exact ⟨v5.1, v5.2, v6.1, v6.2, v7.1, v7.2, fun φ hφ ↦ wpActivePhaseOpCount_neg (t := 4) _ φ
    fun h ↦ hφ ((kernel16_partition φ).2.2.mp h), s5, s6, s7⟩

/-- Complete 16-phase `(additions, comparisons)` operation count schedule for `K_{16}` matching
Tables I and II, defined directly via `wpPhaseOpCount (transitionMatrix (t := 4) kernel16)`. -/
noncomputable def kernel16PhaseOpCount (φ : Fin 16) : OpCount :=
  wpPhaseOpCount (transitionMatrix (t := 4) kernel16) φ

/-- Agreement of `kernel16PhaseOpCount` with `arikanSCOpCount` on empty-window SC phases, with
`(1, 0)` on recursive-max phases $8..10$, with Table II on $5..7$, with Table I per-phase total
costs `[15, 1, 3, 1, 7, 67, 24, 47, 1, 1, 1, 1, 7, 1, 3, 1]`, with total `181 = 95 + 86`, and
with the three-way phase partition of `decodingWindow` and `windowHorizon`. -/
theorem kernel16_total_complexity :
    (∀ φ : Fin 16, φ.1 ≤ 4 ∨ 11 ≤ φ.1 → kernel16PhaseOpCount φ = arikanSCOpCount 4 φ.1) ∧
    (∀ φ : Fin 16, 8 ≤ φ.1 ∧ φ.1 ≤ 10 → kernel16PhaseOpCount φ = ⟨1, 0⟩) ∧
    (∀ φ : Fin 16, 5 ≤ φ.1 ∧ φ.1 ≤ 7 → kernel16PhaseOpCount φ = kernel16TableIIOpCount φ) ∧
    (fun φ : Fin 16 ↦ (kernel16PhaseOpCount φ).total) =
      vec16 15 1 3 1 7 67 24 47 1 1 1 1 7 1 3 1 ∧
    (∑ φ : Fin 16, kernel16PhaseOpCount φ) = ⟨95, 86⟩ ∧
    (∑ φ : Fin 16, kernel16PhaseOpCount φ).total = 181 ∧
    (∀ φ : Fin 16,
      (decodingWindow (transitionMatrix (t := 4) kernel16) φ = ∅ ∧
        (0 < φ.1 → windowHorizon (transitionMatrix (t := 4) kernel16) φ ≠
          windowHorizon (transitionMatrix (t := 4) kernel16) ⟨φ.1 - 1, by omega⟩)) ↔
        (φ.1 ≤ 4 ∨ 11 ≤ φ.1)) ∧
    (∀ φ : Fin 16,
      (0 < φ.1 ∧ windowHorizon (transitionMatrix (t := 4) kernel16) φ =
        windowHorizon (transitionMatrix (t := 4) kernel16) ⟨φ.1 - 1, by omega⟩) ↔
        (8 ≤ φ.1 ∧ φ.1 ≤ 10)) ∧
    (∀ φ : Fin 16,
      ((decodingWindow (transitionMatrix (t := 4) kernel16) φ).Nonempty ∧
        (0 < φ.1 → windowHorizon (transitionMatrix (t := 4) kernel16) φ ≠
          windowHorizon (transitionMatrix (t := 4) kernel16) ⟨φ.1 - 1, by omega⟩)) ↔
        (5 ≤ φ.1 ∧ φ.1 ≤ 7)) := by
  have hsc : ∀ φ : Fin 16, φ.1 ≤ 4 ∨ 11 ≤ φ.1 → kernel16PhaseOpCount φ = arikanSCOpCount 4 φ.1 :=
    fun φ hφ ↦ wpPhaseOpCount_of_empty_window (transitionMatrix (t := 4) kernel16) φ
      ((kernel16_partition φ).1.mpr hφ).2 ((kernel16_partition φ).1.mpr hφ).1
  have hrm : ∀ φ : Fin 16, 8 ≤ φ.1 ∧ φ.1 ≤ 10 → kernel16PhaseOpCount φ = ⟨1, 0⟩ := fun φ hφ ↦
    wpPhaseOpCount_of_horizon_eq_prev (transitionMatrix (t := 4) kernel16) φ
      ((kernel16_partition φ).2.1.mpr hφ).1 ((kernel16_partition φ).2.1.mpr hφ).2
  have hact : ∀ φ : Fin 16, 5 ≤ φ.1 ∧ φ.1 ≤ 7 →
      kernel16PhaseOpCount φ = kernel16TableIIOpCount φ := fun φ hφ ↦ by
    have h := (kernel16_partition φ).2.2.mpr hφ
    rw [kernel16PhaseOpCount, wpPhaseOpCount_of_active (t := 4) _ φ h.2 h.1,
      kernel16TableIIOpCount, wpActivePhaseOpCount_pos (t := 4) _ φ h]
  have ⟨r5, _, r6, _, r7, _⟩ := kernel16_tableII_spec
  have hsched : ∀ φ : Fin 16, kernel16PhaseOpCount φ = if φ.1 = 5 then ⟨33, 34⟩
      else if φ.1 = 6 then ⟨17, 7⟩ else if φ.1 = 7 then ⟨25, 22⟩ else if 8 ≤ φ.1 ∧ φ.1 ≤ 10
      then ⟨1, 0⟩ else if φ.1 = 0 then ⟨0, 15⟩ else ⟨2 ^ v2_32 φ.1, 2 ^ v2_32 φ.1 - 1⟩ := fun φ ↦ by
    split_ifs with h5 h6 h7 hrm' h0
    · obtain rfl : φ = 5 := Fin.ext h5; exact (hact 5 (by decide)).trans r5
    · obtain rfl : φ = 6 := Fin.ext h6; exact (hact 6 (by decide)).trans r6
    · obtain rfl : φ = 7 := Fin.ext h7; exact (hact 7 (by decide)).trans r7
    · exact hrm φ hrm'
    · rw [hsc φ (by omega), arikanSCOpCount_eq_v2 (t := 4) (by decide) φ,
        ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; exact OpCount.ext rfl (by decide)
    · rw [hsc φ (by have := φ.isLt; omega), arikanSCOpCount_eq_v2 (t := 4) (by decide) φ,
        ite_eq_right_iff.mpr fun h ↦ absurd h h0]
  have hsum : (∑ φ : Fin 16, kernel16PhaseOpCount φ) = ⟨95, 86⟩ := by
    ext <;> [rw [opCount_sum_adds]; rw [opCount_sum_comps]] <;>
      simp only [hsched, apply_ite OpCount.adds, apply_ite OpCount.comps] <;> decide
  refine ⟨hsc, hrm, hact, funext fun φ ↦ by rw [OpCount.total_def, hsched]; fin_cases φ <;> decide,
    hsum, by rw [hsum, OpCount.total_def]; decide, fun φ ↦ (kernel16_partition φ).1,
    fun φ ↦ (kernel16_partition φ).2.1, fun φ ↦ (kernel16_partition φ).2.2⟩

/-! ### 2. Processing of $K_{32}$ (Section VI-C, Tables III and IV, Repaired Phase 12) -/

private lemma kernel32_partition (φ : Fin 32) :
    ((decodingWindow (transitionMatrix (t := 5) kernel32) φ = ∅ ∧
      (0 < φ.1 → windowHorizon (transitionMatrix (t := 5) kernel32) φ ≠
        windowHorizon (transitionMatrix (t := 5) kernel32) ⟨φ.1 - 1, by omega⟩)) ↔
      (φ.1 ≤ 4 ∨ φ.1 = 11 ∨ φ.1 = 20 ∨ 27 ≤ φ.1)) ∧
    ((0 < φ.1 ∧ windowHorizon (transitionMatrix (t := 5) kernel32) φ =
      windowHorizon (transitionMatrix (t := 5) kernel32) ⟨φ.1 - 1, by omega⟩) ↔
      ((8 ≤ φ.1 ∧ φ.1 ≤ 10) ∨ φ.1 = 14 ∨ φ.1 = 15 ∨ φ.1 = 18 ∨ φ.1 = 19 ∨
        (24 ≤ φ.1 ∧ φ.1 ≤ 26))) ∧
    (((decodingWindow (transitionMatrix (t := 5) kernel32) φ).Nonempty ∧
      (0 < φ.1 → windowHorizon (transitionMatrix (t := 5) kernel32) φ ≠
        windowHorizon (transitionMatrix (t := 5) kernel32) ⟨φ.1 - 1, by omega⟩)) ↔
      ((5 ≤ φ.1 ∧ φ.1 ≤ 7) ∨ φ.1 = 12 ∨ φ.1 = 13 ∨ φ.1 = 16 ∨ φ.1 = 17 ∨
        (21 ≤ φ.1 ∧ φ.1 ≤ 23))) := by
  rw [transitionMatrix_kernel32_eq_transMat32, transMat32_window]; simp_rw [transMat32_horizon]
  fin_cases φ <;> decide

private lemma kernel32_wpPhaseOpCount_5_to_7 (i : Fin 3) :
    wpPhaseOpCount (t := 5) transMat32 ⟨5 + i.1, by omega⟩ =
      wpPhaseOpCount (t := 4) transMat16 ⟨5 + i.1, by omega⟩ ∧
    wpPhaseOpCount (t := 5) transMat32 ⟨21 + i.1, by omega⟩ =
      wpPhaseOpCount (t := 4) transMat16 ⟨5 + i.1, by omega⟩ := by
  have hsteps (k : Fin 32) (hk : k = ⟨5 + i.1, by omega⟩ ∨ k = ⟨21 + i.1, by omega⟩) :
      wpStep1OpCount (t := 5) transMat32 k =
        wpStep1OpCount (t := 4) transMat16 ⟨5 + i.1, by omega⟩ ∧
      wpStep3OpCount (t := 5) transMat32 k =
        wpStep3OpCount (t := 4) transMat16 ⟨5 + i.1, by omega⟩ ∧
      wpStep4OpCount (t := 5) transMat32 k =
        wpStep4OpCount (t := 4) transMat16 ⟨5 + i.1, by omega⟩ := by
    have h16 := transMat_step14 (t := 4) (by decide) (by decide) transMat16 table16Spec
      transMat16_horizon transMat16_window ⟨5 + i.1, by omega⟩ (Nat.add_pos_left (by decide) _)
    rcases hk with rfl | rfl
    · have h32 := transMat_step14 (t := 5) (by decide) (by decide) transMat32 table32Spec
        transMat32_horizon transMat32_window ⟨5 + i.1, by omega⟩ (Nat.add_pos_left (by decide) _)
      rw [h32.1, h16.1, wpStep3OpCount_eq, wpStep3OpCount_eq, transMat32_window, transMat16_window,
        h32.2, h16.2]
      fin_cases i <;> exact ⟨by ext <;> decide, by ext <;> decide, by ext <;> decide⟩
    · have h32 := transMat_step14 (t := 5) (by decide) (by decide) transMat32 table32Spec
        transMat32_horizon transMat32_window ⟨21 + i.1, by omega⟩ (Nat.add_pos_left (by decide) _)
      rw [h32.1, h16.1, wpStep3OpCount_eq, wpStep3OpCount_eq, transMat32_window, transMat16_window,
        h32.2, h16.2]
      fin_cases i <;> exact ⟨by ext <;> decide, by ext <;> decide, by ext <;> decide⟩
  obtain ⟨h51, h53, h54⟩ := hsteps ⟨5 + i.1, by omega⟩ (Or.inl rfl)
  obtain ⟨h211, h213, h214⟩ := hsteps ⟨21 + i.1, by omega⟩ (Or.inr rfl)
  have a5 := (kernel32_partition ⟨5 + i.1, by omega⟩).2.2.mpr (by dsimp; omega)
  have a21 := (kernel32_partition ⟨21 + i.1, by omega⟩).2.2.mpr (by dsimp; omega)
  have a16 := (kernel16_partition ⟨5 + i.1, by omega⟩).2.2.mpr (by dsimp; omega)
  rw [transitionMatrix_kernel32_eq_transMat32] at a5 a21
  rw [transitionMatrix_kernel16_eq_transMat16] at a16
  rw [wpPhaseOpCount_of_active (t := 5) transMat32 _ a5.2 a5.1, wpPhaseOpCount_of_active (t := 5)
    transMat32 _ a21.2 a21.1, wpPhaseOpCount_of_active (t := 4) transMat16 _ a16.2 a16.1, h51,
    h211, wpStep2CSEOpCount_transMat32_eq_5_to_10 ⟨i.1, by omega⟩,
    wpStep2CSEOpCount_transMat32_eq_21_to_26 ⟨i.1, by omega⟩, h53, h213, h54, h214]
  exact ⟨rfl, rfl⟩

private lemma iso_horizon_eq_prev (i : Fin 6) (hi : 3 ≤ i.1) :
    windowHorizon transMat32 ⟨5 + i.1, by omega⟩ =
      windowHorizon transMat32 ⟨(⟨5 + i.1, by omega⟩ : Fin 32).1 - 1, by omega⟩ ∧
    windowHorizon transMat16 ⟨5 + i.1, by omega⟩ =
      windowHorizon transMat16 ⟨(⟨5 + i.1, by omega⟩ : Fin 16).1 - 1, by omega⟩ ∧
    windowHorizon transMat32 ⟨21 + i.1, by omega⟩ =
      windowHorizon transMat32 ⟨(⟨21 + i.1, by omega⟩ : Fin 32).1 - 1, by omega⟩ := by
  simp_rw [transMat32_horizon, transMat16_horizon]; revert i hi; decide

/-- Exact structural isomorphism between phases $5..10$ of `K_{32}` and phases $5..10$ of
`K_{16}`: equal horizons $h_\phi$, equal decoding windows $\mathcal{D}_\phi$, equal window
sizes, equal CSE pair counts for all `uPrev`, and equal `wpPhaseOpCount`. -/
theorem kernel32_isomorphism_5_to_10 (i : Fin 6) :
    windowHorizon transMat32 ⟨5 + i.1, by omega⟩ = windowHorizon transMat16 ⟨5 + i.1, by omega⟩ ∧
    decodingWindow transMat32 ⟨5 + i.1, by omega⟩ =
      decodingWindow transMat16 ⟨5 + i.1, by omega⟩ ∧
    (decodingWindow transMat32 ⟨5 + i.1, by omega⟩).card =
      (decodingWindow transMat16 ⟨5 + i.1, by omega⟩).card ∧
    (∀ (uPrev₃₂ : Fin (5 + i.1) → ZMod 2) (uPrev₁₆ : Fin (5 + i.1) → ZMod 2) (lay : Fin 5),
      (getCSEPairs 5 (windowHorizon transMat32 ⟨5 + i.1, by omega⟩)
        (wpCandidatePrefixes transMat32 ⟨5 + i.1, by omega⟩ uPrev₃₂)
        ⟨lay.1 + 1, by omega⟩).card =
      (getCSEPairs 4 (windowHorizon transMat16 ⟨5 + i.1, by omega⟩)
        (wpCandidatePrefixes transMat16 ⟨5 + i.1, by omega⟩ uPrev₁₆) lay).card) ∧
    wpPhaseOpCount (t := 5) transMat32 ⟨5 + i.1, by omega⟩ =
      wpPhaseOpCount (t := 4) transMat16 ⟨5 + i.1, by omega⟩ := by
  have hd : decodingWindow transMat32 ⟨5 + i.1, by omega⟩ =
      decodingWindow transMat16 ⟨5 + i.1, by omega⟩ := by
    rw [transMat32_window, transMat16_window]; fin_cases i <;> rfl
  refine ⟨by rw [transMat32_horizon, transMat16_horizon]; fin_cases i <;> rfl,
    hd, congrArg Finset.card hd, fun uPrev₃₂ uPrev₁₆ lay ↦ ?_, ?_⟩
  · rw [card_getCSEPairs_wpCandidatePrefixes_eq (t := 5) isUnit_transMat32 ⟨5 + i.1, by omega⟩
        uPrev₃₂, card_getCSEPairs_wpCandidatePrefixes_eq (t := 4) isUnit_transMat16
        ⟨5 + i.1, by omega⟩ uPrev₁₆]
    exact kernel32_cse_card_5_to_10 i lay
  · rcases Nat.lt_or_ge i.1 3 with hi3 | hi3
    · exact (kernel32_wpPhaseOpCount_5_to_7 ⟨i.1, hi3⟩).1
    · rw [wpPhaseOpCount_of_horizon_eq_prev (t := 5) transMat32 _ (by dsimp; omega)
          (iso_horizon_eq_prev i hi3).1, wpPhaseOpCount_of_horizon_eq_prev (t := 4) transMat16 _
          (by dsimp; omega) (iso_horizon_eq_prev i hi3).2.1]

/-- Exact shifted structural isomorphism between phases $21..26$ of `K_{32}` and phases $5..10$ of
`K_{16}`: $h_{21 + i} = 16 + h_{5 + i}$, $\mathcal{D}_{21 + i} = 16 + \mathcal{D}_{5 + i}$,
equal CSE pair counts for all `uPrev`, and equal `wpPhaseOpCount`. -/
theorem kernel32_isomorphism_21_to_26 (i : Fin 6) :
    windowHorizon transMat32 ⟨21 + i.1, by omega⟩ =
      16 + windowHorizon transMat16 ⟨5 + i.1, by omega⟩ ∧
    decodingWindow transMat32 ⟨21 + i.1, by omega⟩ =
      (decodingWindow transMat16 ⟨5 + i.1, by omega⟩).map ⟨(16 + ·), add_right_injective 16⟩ ∧
    (decodingWindow transMat32 ⟨21 + i.1, by omega⟩).card =
      (decodingWindow transMat16 ⟨5 + i.1, by omega⟩).card ∧
    (∀ (uPrev₃₂ : Fin (21 + i.1) → ZMod 2) (uPrev₁₆ : Fin (5 + i.1) → ZMod 2) (lay : Fin 5),
      (getCSEPairs 5 (windowHorizon transMat32 ⟨21 + i.1, by omega⟩)
        (wpCandidatePrefixes transMat32 ⟨21 + i.1, by omega⟩ uPrev₃₂)
        ⟨lay.1 + 1, by omega⟩).card =
      (getCSEPairs 4 (windowHorizon transMat16 ⟨5 + i.1, by omega⟩)
        (wpCandidatePrefixes transMat16 ⟨5 + i.1, by omega⟩ uPrev₁₆) lay).card) ∧
    wpPhaseOpCount (t := 5) transMat32 ⟨21 + i.1, by omega⟩ =
      wpPhaseOpCount (t := 4) transMat16 ⟨5 + i.1, by omega⟩ := by
  have hd : decodingWindow transMat32 ⟨21 + i.1, by omega⟩ =
      (decodingWindow transMat16 ⟨5 + i.1, by omega⟩).map ⟨(16 + ·), add_right_injective 16⟩ := by
    rw [transMat32_window, transMat16_window]; fin_cases i <;> decide
  refine ⟨by rw [transMat32_horizon, transMat16_horizon]; fin_cases i <;> rfl,
    hd, by rw [hd, Finset.card_map], fun uPrev₃₂ uPrev₁₆ lay ↦ ?_, ?_⟩
  · rw [card_getCSEPairs_wpCandidatePrefixes_eq (t := 5) isUnit_transMat32 ⟨21 + i.1, by omega⟩
        uPrev₃₂, card_getCSEPairs_wpCandidatePrefixes_eq (t := 4) isUnit_transMat16
        ⟨5 + i.1, by omega⟩ uPrev₁₆]
    exact kernel32_cse_card_21_to_26 i lay
  · rcases Nat.lt_or_ge i.1 3 with hi3 | hi3
    · exact (kernel32_wpPhaseOpCount_5_to_7 ⟨i.1, hi3⟩).2
    · rw [wpPhaseOpCount_of_horizon_eq_prev (t := 5) transMat32 _ (by dsimp; omega)
          (iso_horizon_eq_prev i hi3).2.2, wpPhaseOpCount_of_horizon_eq_prev (t := 4) transMat16 _
          (by dsimp; omega) (iso_horizon_eq_prev i hi3).2.1]

/-- Empty-window phases of `K_{32}`: $\mathcal{D}_\phi = \emptyset \iff \phi \le 4 \lor
\phi \in \{10, 11, 19, 20\} \lor 26 \le \phi$. -/
theorem decodingWindow_transMat32_eq_empty_iff (φ : Fin 32) :
    decodingWindow transMat32 φ = ∅ ↔
      φ.1 ≤ 4 ∨ φ.1 = 10 ∨ φ.1 = 11 ∨ φ.1 = 19 ∨ φ.1 = 20 ∨ 26 ≤ φ.1 := by
  rw [transMat32_window]; fin_cases φ <;> decide

private lemma transMat32_unit_col (φ : Fin 32)
    (hφ : φ.1 ≤ 4 ∨ φ.1 = 11 ∨ φ.1 = 20 ∨ 27 ≤ φ.1) (s : Fin 32) :
    transMat32 s φ = if s = φ then 1 else 0 := by
  rw [single_vecMul_apply transMat32, vecMul_transMat32_apply]
  fin_cases φ <;> dsimp only at hφ ⊢ <;> first | omega | (fin_cases s <;> decide)

/-- Empty-window Arıkan SC reduction on `K_{32}` at phases $\phi \in \{0,\dots,4,11,20,27,\dots,
31\}$: $h_\phi = \phi$ and $\mathbf{S}_{1,\phi} = S_5^{(\phi)}(v_0^{\phi - 1}, y)$ with sign $+1$.
-/
theorem kernel32_emptyWindow_arikanSC {Y : Type*} (W : ZMod 2 → Y → ℝ)
    (φ : Fin 32) (hφ : φ.1 ≤ 4 ∨ φ.1 = 11 ∨ φ.1 = 20 ∨ 27 ≤ φ.1) (uPrev : Fin φ.1 → ZMod 2)
    (yOut : Fin (2 ^ 5) → Y) :
    windowHorizon transMat32 φ = φ.1 ∧
    ∃ v0 : Fin (windowHorizon transMat32 φ + 1) → ZMod 2,
      wpBranchPathFinset transMat32 φ uPrev 0 = {v0} ∧
      windowApproxBitLLR W kernel32 φ uPrev yOut =
        arikanLLR 5 φ.1
          (fun k ↦ v0 ⟨k.1, by have := le_windowHorizon isUnit_transMat32 φ; omega⟩)
          (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) :=
  emptyWindow_arikanSC_gen kernel32 transMat32 transitionMatrix_kernel32_eq_transMat32
    isUnit_kernel32 isUnit_transMat32 W φ (fun ψ hψ ↦ by
      rw [transMat32_horizon]; exact (by decide : ∀ a b : Fin 32, (a.1 ≤ 4 ∨ a.1 = 11 ∨ a.1 = 20 ∨
        27 ≤ a.1) → b.1 < a.1 → (table32Spec b).2.1 < a.1) φ ψ hφ hψ)
    (transMat32_unit_col φ hφ) uPrev yOut

private lemma kernel32Expr_eval_lt16 (u : Fin 32 → ZMod 2) :
    kernel32Expr u 0 = u 0 ∧ kernel32Expr u 1 = u 1 ∧ kernel32Expr u 2 = u 2 ∧
    kernel32Expr u 3 = u 3 ∧ kernel32Expr u 4 = u 4 ∧ kernel32Expr u 5 = u 8 ∧
    kernel32Expr u 6 = u 5 + u 6 + u 9 ∧ kernel32Expr u 7 = u 5 + u 10 ∧ kernel32Expr u 8 = u 5 ∧
    kernel32Expr u 9 = u 6 ∧ kernel32Expr u 10 = u 7 ∧ kernel32Expr u 11 = u 11 ∧
    kernel32Expr u 12 = u 16 ∧ kernel32Expr u 13 = u 12 + u 17 ∧ kernel32Expr u 14 = u 12 ∧
    kernel32Expr u 15 = u 13 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma kernel32_prefix12_zero {u : Fin 32 → ZMod 2}
    (hc : ∀ ψ : Fin 32, ψ.1 < 12 → kernel32Expr u ψ = 0) :
    ∀ m : Fin 12, u ⟨m.1, by omega⟩ = 0 := by
  have ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, _, _, _, _⟩ := kernel32Expr_eval_lt16 u
  have c5 := k8 ▸ hc 8 (by decide); have c6 := k9 ▸ hc 9 (by decide)
  have c9 : u 9 = 0 := by have h6 := k6 ▸ hc 6 (by decide); rwa [c5, c6, zero_add, zero_add] at h6
  have c10 : u 10 = 0 := by have h7 := k7 ▸ hc 7 (by decide); rwa [c5, zero_add] at h7
  intro m; fin_cases m; exacts [k0 ▸ hc 0 (by decide), k1 ▸ hc 1 (by decide),
    k2 ▸ hc 2 (by decide), k3 ▸ hc 3 (by decide), k4 ▸ hc 4 (by decide), c5, c6,
    k10 ▸ hc 10 (by decide), k5 ▸ hc 5 (by decide), c9, c10, k11 ▸ hc 11 (by decide)]

private lemma wpCandidatePrefixes_transMat32_12 :
    wpCandidatePrefixes transMat32 12 0 =
      Finset.univ.filter fun v : Fin (windowHorizon transMat32 12) → ZMod 2 ↦
        ∀ k : Fin (windowHorizon transMat32 12), k.1 < 12 → v k = 0 := by
  have h12 : windowHorizon transMat32 12 = 16 := transMat32_horizon 12
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hv k hk ↦ ?_, fun hv ↦ mem_wpPrefixes_of 5 (by decide) vecMul_transMat32_apply
    (fun s ↦ if s.1 < 12 then 0 else if hs : s.1 < 16 then v ⟨s.1, h12 ▸ hs⟩ else 0)
    (fun k ↦ by have : k.1 < 16 := h12 ▸ k.2; split_ifs with hk12 <;>
      first | exact (hv k hk12).symm | rfl)
    (fun s hs ↦ by rw [h12] at hs; split_ifs <;> first | omega | rfl)
    (fun ψ hψ ↦ by change ψ.1 < 12 at hψ; fin_cases ψ <;> dsimp only at hψ ⊢ <;>
      first | omega | rfl)⟩
  obtain ⟨wExt, hw, hc⟩ := wpPrefixes_elim_expr 5 (by decide) vecMul_transMat32_apply hv
  exact (hw k).trans (kernel32_prefix12_zero (fun q hq ↦ hc q (by change q.1 < 12; exact hq))
    ⟨k.1, hk⟩)

/-- Exact CSE cardinalities for `K_{32}` at phase `12` (`h_{12} = 16`, reuse start layer
`5 - twoAdicVal 16 = 1`): `|X_1..X_5| = 32, 16, 8, 8, 16`. -/
theorem kernel32_cse_card_phase12 :
    windowHorizon transMat32 12 = 16 ∧
    5 - twoAdicVal (windowHorizon transMat32 12) = 1 ∧
    (getCSEPairs 5 (windowHorizon transMat32 12) (wpCandidatePrefixes transMat32 12 0) 1).card =
      32 ∧
    (getCSEPairs 5 (windowHorizon transMat32 12) (wpCandidatePrefixes transMat32 12 0) 2).card =
      16 ∧
    (getCSEPairs 5 (windowHorizon transMat32 12) (wpCandidatePrefixes transMat32 12 0) 3).card =
      8 ∧
    (getCSEPairs 5 (windowHorizon transMat32 12) (wpCandidatePrefixes transMat32 12 0) 4).card =
      8 ∧
    (getCSEPairs 5 (windowHorizon transMat32 12) (wpCandidatePrefixes transMat32 12 0) 5).card =
      16 := by
  have h12 : windowHorizon transMat32 12 = 16 := transMat32_horizon 12
  have hc := card_getCSEPairs_freeSuffix 5 (windowHorizon transMat32 12) 12 (by rw [h12]; decide)
    (le_of_lt (windowHorizon_lt (by decide) _ 12))
  refine ⟨h12, by rw [h12, twoAdicVal_eq_v2_32 (by decide)]; decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [wpCandidatePrefixes_transMat32_12, hc _, h12]; decide

/-- Exact CSE cardinality for `K_{32}` at phase `13` (`h_{13} = 17`, reuse start layer
`5 - twoAdicVal 17 = 5`): `|X_5^{(17)}| = 16`. -/
theorem kernel32_cse_card_phase13 :
    windowHorizon transMat32 13 = 17 ∧
    5 - twoAdicVal (windowHorizon transMat32 13) = 5 ∧
    (getCSEPairs 5 (windowHorizon transMat32 13) (wpCandidatePrefixes transMat32 13 0) 5).card =
      16 := by
  have h13 : windowHorizon transMat32 13 = 17 := transMat32_horizon 13
  exact ⟨h13, by rw [h13, twoAdicVal_eq_v2_32 (by decide)]; decide, (cse_top_card isUnit_transMat32
    13 17 h13 fun ψ hψ ↦ by rw [transMat32_horizon]; revert ψ hψ; decide).trans (by decide)⟩

private def mkPref32_16 (x : Fin 2 → ZMod 2) (k : Fin 18) : ZMod 2 :=
  if k.1 = 14 then x 0 else if k.1 = 15 then x 1 else 0

private lemma cse_phase16_concr (a b : ZMod 2) (β : Fin (2 ^ (5 - 4))) (i : Fin 9) :
    csePartialSum 5 4 (18 / 2 ^ (5 - 4)) (padWord 5 18 (mkPref32_16 ![a, b])) β i =
      if i.1 = 7 then (if β = 0 then a + b else b) else 0 := by
  have hsum : csePartialSum 5 4 (18 / 2 ^ (5 - 4)) (padWord 5 18 (mkPref32_16 ![a, b])) β i =
      padWord 5 18 (mkPref32_16 ![a, b]) ⟨2 * i.1, by omega⟩ * polarTransformMatrix 1 0 β +
      padWord 5 18 (mkPref32_16 ![a, b]) ⟨2 * i.1 + 1, by omega⟩ * polarTransformMatrix 1 1 β := by
    rw [csePartialSum_apply (by decide) (by decide), Matrix.vecMul, dotProduct]
    change ∑ k : Fin 2, _ = _; rw [Fin.sum_univ_two]; rfl
  rw [hsum, polarTransformMatrix_one_eq_arikanKernel]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    fin_cases i <;> fin_cases β <;> simp only [arikanKernel_apply] <;> decide

private lemma getCSEPairs_phase16_card (h : ℕ) (hh : h = 18) (Z : Finset (Fin h → ZMod 2))
    (hZ : ∀ v, v ∈ Z ↔ ∃ x : Fin 2 → ZMod 2, (fun k ↦ mkPref32_16 x ⟨k.1, hh ▸ k.2⟩) = v) :
    (getCSEPairs 5 h Z ⟨4, by decide⟩).card = 4 := by
  subst hh
  refine (card_getCSEPairs_image_pair (by decide) rfl Z (fun b : ZMod 2 ↦ mkPref32_16 ![0, b])
    (fun v hv β ↦ ?_) (fun b ↦ (hZ _).mpr ⟨![0, b], rfl⟩) ?_).trans (by simp [ZMod.card])
  · obtain ⟨x, rfl⟩ := (hZ v).mp hv
    refine ⟨if β = 0 then x 0 + x 1 else x 1, funext fun i ↦ ?_⟩
    rw [show mkPref32_16 x = mkPref32_16 ![x 0, x 1] from by ext j; fin_cases j <;> rfl,
      cse_phase16_concr, cse_phase16_concr]; by_cases hβ : β = 0 <;> simp [hβ]
  · rintro ⟨a, β⟩ ⟨b, γ⟩ heq; obtain rfl : β = γ := congrArg CSEPair.strideOffset heq
    have h7 := congrFun (congrArg CSEPair.partialVec heq) ⟨7, by decide⟩; dsimp only at h7
    rw [cse_phase16_concr, cse_phase16_concr] at h7
    by_cases hβ : β = 0 <;> simp only [hβ, ↓reduceIte, zero_add] at h7 <;> exact Prod.ext h7 rfl

/-- Exact CSE cardinalities for `K_{32}` at phase `16` (`h_{16} = 18`, reuse start layer
`5 - twoAdicVal 18 = 4`): `|X_4^{(18)}| = 4` and `|X_5^{(18)}| = 4`. -/
theorem kernel32_cse_card_phase16 :
    windowHorizon transMat32 16 = 18 ∧
    5 - twoAdicVal (windowHorizon transMat32 16) = 4 ∧
    (getCSEPairs 5 (windowHorizon transMat32 16) (wpCandidatePrefixes transMat32 16 0) 4).card =
      4 ∧
    (getCSEPairs 5 (windowHorizon transMat32 16) (wpCandidatePrefixes transMat32 16 0) 5).card =
      4 := by
  have h16 : windowHorizon transMat32 16 = 18 := transMat32_horizon 16
  have hc5 : (getCSEPairs 5 (windowHorizon transMat32 16) (wpCandidatePrefixes transMat32 16 0)
      5).card = 4 := (cse_top_card isUnit_transMat32 16 18 h16 fun ψ hψ ↦ by
    rw [transMat32_horizon]; revert ψ hψ; decide).trans (by decide)
  have hZ : ∀ v, v ∈ wpCandidatePrefixes transMat32 16 0 ↔
      ∃ x : Fin 2 → ZMod 2, (fun k ↦ mkPref32_16 x ⟨k.1, h16 ▸ k.2⟩) = v := fun v ↦ ⟨fun hv ↦ by
    obtain ⟨wExt, hw, hc⟩ := wpPrefixes_elim_expr 5 (by decide) vecMul_transMat32_apply hv
    have hp12 := kernel32_prefix12_zero fun ψ hψ ↦ hc ψ (by change ψ.1 < 16; omega)
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, k12, k13, k14, k15⟩ := kernel32Expr_eval_lt16 wExt
    have c12 := k14 ▸ hc 14 (by decide); have c13 := k15 ▸ hc 15 (by decide)
    have c16 := k12 ▸ hc 12 (by decide)
    have c17 : wExt 17 = 0 := by have h13 := k13 ▸ hc 13 (by decide); rwa [c12, zero_add] at h13
    refine ⟨![wExt 14, wExt 15], funext fun k ↦ ?_⟩
    have hj (j : Fin 18) : mkPref32_16 ![wExt 14, wExt 15] j = wExt ⟨j.1, by omega⟩ := by
      fin_cases j <;> simp only [mkPref32_16] <;> first
        | exact (hp12 ⟨_, by decide⟩).symm | exact c12.symm | exact c13.symm
        | exact c16.symm | exact c17.symm | rfl
    exact (hj ⟨k.1, h16 ▸ k.2⟩).trans (hw k).symm, by
      rintro ⟨x, rfl⟩
      refine mem_wpPrefixes_of 5 (by decide) vecMul_transMat32_apply
        (fun i ↦ if i.1 = 14 then x 0 else if i.1 = 15 then x 1 else 0) (fun _ ↦ rfl)
        (fun s hs ↦ by rw [h16] at hs; split_ifs <;> first | omega | rfl) fun ψ hψ ↦ by
        change ψ.1 < 16 at hψ; fin_cases ψ <;> dsimp only at hψ ⊢ <;> first | omega | rfl⟩
  exact ⟨h16, by rw [h16, twoAdicVal_eq_v2_32 (by decide)]; decide,
    getCSEPairs_phase16_card (windowHorizon transMat32 16) h16 _ hZ, hc5⟩

/-- Exact CSE cardinality for `K_{32}` at phase `17` (`h_{17} = 19`, reuse start layer
`5 - twoAdicVal 19 = 5`): `|X_5^{(19)}| = 4`. -/
theorem kernel32_cse_card_phase17 :
    windowHorizon transMat32 17 = 19 ∧
    5 - twoAdicVal (windowHorizon transMat32 17) = 5 ∧
    (getCSEPairs 5 (windowHorizon transMat32 17) (wpCandidatePrefixes transMat32 17 0) 5).card =
      4 := by
  have h17 : windowHorizon transMat32 17 = 19 := transMat32_horizon 17
  exact ⟨h17, by rw [h17, twoAdicVal_eq_v2_32 (by decide)]; decide, (cse_top_card isUnit_transMat32
    17 19 h17 fun ψ hψ ↦ by rw [transMat32_horizon]; revert ψ hψ; decide).trans (by decide)⟩

/-- **Repaired phase-12 path-score identity (Eq. (26))** for `K_{32}` (`h_{12} = 16`,
`|\mathcal{D}_{12}| = 4`): (1) `arikanPathScore 5 15 v llr` splits into `arikanPathScore 5 11` on
`v_0^{11}` plus the outer 4-bit CSE penalty sum against `cseLLR 5 3 3` and `c = v_{12}^{15} F_2`;
(2) `v_0^{11}` is constant across all `v ∈ wpPathFinset transMat32 12 uPrev` (so
`arikanPathScore 5 11` is constant and cancels in `windowApproxBitLLR`); and (3) there exists
`vBar` solving `cBar = a F_2` with zero penalty across all `β : Fin 4`. -/
theorem kernel32_phase12_pathScore_eq (uPrev : Fin 12 → ZMod 2)
    (v : Fin 16 → ZMod 2) (llr : Fin (2 ^ 5) → ℝ) :
    arikanPathScore 5 15 v llr =
      arikanPathScore 5 11 (fun k : Fin 12 ↦ v ⟨k.1, by omega⟩) llr +
      ∑ β : Fin 4,
        scPathPenalty
          (cseLLR 5 3 3 (padWord 5 16 v) llr ⟨β.1, Nat.lt_of_lt_of_eq β.2 (by decide)⟩)
          (((fun r : Fin 4 ↦ v ⟨12 + r.1, by omega⟩) ᵥ* polarTransformMatrix 2) β) ∧
    (∀ w₁ ∈ wpPathFinset transMat32 12 uPrev,
      ∀ w₂ ∈ wpPathFinset transMat32 12 uPrev,
        ∀ k : Fin 12,
          w₁ ⟨k.1, by have := le_windowHorizon isUnit_transMat32 12; omega⟩ =
          w₂ ⟨k.1, by have := le_windowHorizon isUnit_transMat32 12; omega⟩) ∧
    ∃ vBar : Fin 4 → ZMod 2,
      ∀ β : Fin 4,
        scPathPenalty
          (cseLLR 5 3 3 (padWord 5 16 v) llr ⟨β.1, Nat.lt_of_lt_of_eq β.2 (by decide)⟩)
          ((vBar ᵥ* polarTransformMatrix 2) β) = 0 := by
  refine ⟨?_, fun w₁ hw₁ w₂ hw₂ k ↦ ?_, ?_⟩
  · rw [arikanPathScore_telescoping (show 11 ≤ 15 by decide) v llr]
    exact congrArg (_ + ·) (scScoreOuter_block (t := 5) (q := 2) (i := 12) (by decide) (by decide)
      (by decide) v llr)
  · let diff : Fin (windowHorizon transMat32 12 + 1) → ZMod 2 := w₁ + w₂
    have hdiff : diff ∈ wpPathFinset transMat32 12 0 := (mem_wpPathFinset_iff _ _ _ _).mpr
      fun ψ hψ ↦ by simp_rw [diff, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        (mem_wpPathFinset_iff _ _ _ _).mp hw₁ ψ hψ, (mem_wpPathFinset_iff _ _ _ _).mp hw₂ ψ hψ,
        CharTwo.add_self_eq_zero, Pi.zero_apply]
    have h0 := (mem_wpCandidatePrefixes_iff transMat32 12 0 (fun j ↦ diff j.castSucc)).mpr
      ⟨diff, hdiff, rfl⟩
    rw [wpCandidatePrefixes_transMat32_12, Finset.mem_filter] at h0
    exact (zmod2_eq_of_add_eq_zero
      (h0.2 ⟨k.1, lt_trans k.2 (by rw [transMat32_horizon 12]; decide)⟩ k.2)).symm
  · choose a ha using fun β : Fin 4 ↦ exists_scPathPenalty_eq_zero
      (cseLLR 5 3 3 (padWord 5 16 v) llr ⟨β.1, Nat.lt_of_lt_of_eq β.2 (by decide)⟩)
    exact ⟨a ᵥ* polarTransformMatrix 2, fun β ↦ by
      rw [Matrix.vecMul_vecMul, polarTransformMatrix_mul_self, Matrix.vecMul_one]; exact ha β⟩

/-- **Concrete counterexample refuting the literal Eq. (26)**: on `llr = fun _ ↦ 1`,
`v₀ = 0` and `v₁ = (fun k ↦ if k.1 = 12 then 1 else 0)` both belong to
`wpPathFinset transMat32 12 0`, yet `arikanPathScore 5 15 v₁ llr ≠ arikanPathScore 5 12
(prefix 13 v₁) llr + ∑ β, ...` (which double-counts `τ(S_5^{(12)}, 1)`), and
`arikanPathScore 5 12` takes two distinct values on `wpPathFinset transMat32 12 0`. -/
theorem kernel32_phase12_literal_counterexample :
    let llr : Fin (2 ^ 5) → ℝ := fun _ ↦ 1
    let v₀ : Fin (windowHorizon transMat32 12 + 1) → ZMod 2 := 0
    let v₁ : Fin (windowHorizon transMat32 12 + 1) → ZMod 2 := fun k ↦ if k.1 = 12 then 1 else 0
    let v₁_16 : Fin 16 → ZMod 2 :=
      fun k ↦ v₁ ⟨k.1, lt_trans k.2 (by rw [transMat32_horizon 12]; decide)⟩
    let v₀_13 : Fin 13 → ZMod 2 :=
      fun k ↦ v₀ ⟨k.1, lt_trans k.2 (by rw [transMat32_horizon 12]; decide)⟩
    let v₁_13 : Fin 13 → ZMod 2 :=
      fun k ↦ v₁ ⟨k.1, lt_trans k.2 (by rw [transMat32_horizon 12]; decide)⟩
    v₀ ∈ wpPathFinset transMat32 12 0 ∧
    v₁ ∈ wpPathFinset transMat32 12 0 ∧
    arikanPathScore 5 12 v₀_13 llr ≠ arikanPathScore 5 12 v₁_13 llr ∧
    arikanPathScore 5 15 v₁_16 llr ≠
      arikanPathScore 5 12 v₁_13 llr +
        ∑ β : Fin 4,
          scPathPenalty
            (cseLLR 5 3 3 (padWord 5 16 v₁_16) llr ⟨β.1, Nat.lt_of_lt_of_eq β.2 (by decide)⟩)
            (((fun r : Fin 4 ↦ v₁_16 ⟨12 + r.1, by omega⟩) ᵥ* polarTransformMatrix 2) β) := by
  intro llr v₀ v₁ v₁_16 v₀_13 v₁_13
  have hv0 : v₀ ∈ wpPathFinset transMat32 12 0 := by rw [mem_wpPathFinset_iff]; intro _ _; simp [v₀]
  have hv1 : v₁ ∈ wpPathFinset transMat32 12 0 := (mem_wpPathFinset_iff _ _ _ _).mpr fun ψ hψ ↦ by
    rw [wpPath_sum_eq_vecMul transMat32 (windowHorizon_lt (by decide) _ 12),
      vecMul_transMat32_apply]; have h12 : windowHorizon transMat32 12 = 16 := transMat32_horizon 12
    have hw : (fun s : Fin 32 ↦ if hs : s.1 < windowHorizon transMat32 12 + 1 then v₁ ⟨s.1, hs⟩
        else 0) = fun s ↦ if s.1 = 12 then 1 else 0 := funext fun s ↦ by
      dsimp [v₁]; split_ifs <;> first | rfl | (rw [h12] at *; omega)
    change ψ.1 < 12 at hψ; rw [hw]; fin_cases ψ <;> dsimp only at hψ ⊢ <;> first | omega | rfl
  have hL_zero : ∀ t m, m < 2 ^ t → 0 ≤ arikanLLR t m 0 (fun _ : Fin (2 ^ t) ↦ (1 : ℝ)) := by
    intro t; induction t with
    | zero => intro _ _; simp [arikanLLR_zero, zero_le_one]
    | succ t ih =>
      intro m hm; rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · rw [arikanLLR_succ_even, evenHalf_def, oddHalf_def]; simp only [Pi.zero_apply, add_zero]
        change 0 ≤ arikanMinSumQ (arikanLLR t k 0 fun _ ↦ 1) (arikanLLR t k 0 fun _ ↦ 1)
        rw [arikanMinSumQ_def, min_self]; exact mul_nonneg (mul_self_nonneg _) (abs_nonneg _)
      · rw [arikanLLR_succ_odd, evenHalf_def, oddHalf_def]; simp only [Pi.zero_apply, add_zero]
        change 0 ≤ arikanCheckNodeP (arikanLLR t k 0 fun _ ↦ 1) (arikanLLR t k 0 fun _ ↦ 1) 0
        rw [arikanCheckNodeP_zero]; linarith [ih k (by rw [pow_succ'] at hm; omega)]
  have hEven (t k : ℕ) (v : ℝ) (hv : 0 < v) (h : arikanLLR t k 0 (fun _ ↦ 1) = v) :
      arikanLLR (t + 1) (2 * k) 0 (fun _ ↦ 1) = v := by
    rw [arikanLLR_succ_even, evenHalf_def, oddHalf_def]; simp only [Pi.zero_apply, add_zero]
    change arikanMinSumQ (arikanLLR t k 0 fun _ ↦ 1) (arikanLLR t k 0 fun _ ↦ 1) = v
    rw [h, arikanMinSumQ_def, Real.sign_of_pos hv, abs_of_pos hv, min_self]; ring
  have hOdd (t k : ℕ) (v : ℝ) (h : arikanLLR t k 0 (fun _ ↦ 1) = v) :
      arikanLLR (t + 1) (2 * k + 1) 0 (fun _ ↦ 1) = 2 * v := by
    rw [arikanLLR_succ_odd, evenHalf_def, oddHalf_def]; simp only [Pi.zero_apply, add_zero]
    change arikanCheckNodeP (arikanLLR t k 0 fun _ ↦ 1) (arikanLLR t k 0 fun _ ↦ 1) 0 = 2 * v
    rw [h, arikanCheckNodeP_zero]; ring
  have hL12_val : arikanLLR 5 12 0 llr = 4 := by
    have h1 := hEven 0 0 1 zero_lt_one (by simp [arikanLLR_zero])
    have h2 := hOdd 1 0 1 h1; norm_num at h2; have h3 := hOdd 2 1 2 h2; norm_num at h3
    exact hEven 4 6 4 (by norm_num) (hEven 3 3 4 (by norm_num) h3)
  have hscore_0 : ∀ n, n ≤ 13 → ∀ u : Fin (n + 1) → ZMod 2,
      (∀ k, u k = 0) → arikanPathScore 5 n u llr = 0 := fun n hn u hu ↦ by
    rw [arikanPathScore_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show (fun k : Fin j.1 ↦ u ⟨k.1, Nat.lt_trans k.isLt j.isLt⟩) = 0 from funext fun _ ↦ hu _,
      hu j, scPathPenalty_eq_min, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
      min_eq_right (hL_zero 5 j.1 (by have := j.isLt; omega))]
  have hscore_v1 : arikanPathScore 5 12 v₁_13 llr = -4 := by
    rw [arikanPathScore_succ, show (fun k : Fin 12 ↦ v₁_13 k.castSucc) = 0 from funext fun k ↦ by
      simp [v₁_13, v₁, ne_of_lt k.2], hscore_0 11 (by omega) 0 (fun _ ↦ rfl), zero_add, hL12_val,
      show v₁_13 (Fin.last 12) = 1 from by simp [v₁_13, v₁], scPathPenalty_eq_min,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), neg_one_mul, min_eq_left (by norm_num)]
  refine ⟨hv0, hv1, by rw [hscore_0 12 (by omega) v₀_13 fun _ ↦ rfl, hscore_v1]; norm_num, ?_⟩
  rw [(kernel32_phase12_pathScore_eq 0 v₁_16 llr).1, hscore_0 11 (by omega) _
    (fun k ↦ by simp [v₁_16, v₁, show k.1 ≠ 12 by omega]), hscore_v1]; intro h; linarith

private lemma kernel32_steps_tableIV :
    stepQuad (t := 5) transMat32 12 ⟨15, 0⟩ ⟨32, 48⟩ ⟨16, 0⟩ ⟨0, 15⟩ ∧
    stepQuad (t := 5) transMat32 13 0 ⟨16, 0⟩ ⟨16, 0⟩ ⟨0, 30⟩ ∧
    stepQuad (t := 5) transMat32 16 0 ⟨4, 4⟩ ⟨4, 0⟩ ⟨0, 3⟩ ∧
    stepQuad (t := 5) transMat32 17 0 ⟨4, 0⟩ ⟨4, 0⟩ ⟨0, 6⟩ := by
  have h12 := kernel32_cse_card_phase12; have h13 := kernel32_cse_card_phase13
  have h16 := kernel32_cse_card_phase16; have h17 := kernel32_cse_card_phase17
  have hs14 := fun φ h0 ↦ transMat_step14 (t := 5) (by decide) (by decide) transMat32 table32Spec
    transMat32_horizon transMat32_window φ h0
  have hs2_12 := wpStep2CSEOpCount_eq_res (t := 5) transMat32 12 16 1 h12.1 h12.2.1
    (fun l ↦ if l = 1 then 32 else if l = 2 ∨ l = 5 then 16 else 8) (fun l hl ha ↦ by
      rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl |
        rfl; exacts [h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2.1, h12.2.2.2.2.2.1, h12.2.2.2.2.2.2])
    32 48 (by decide) (by decide)
  have hs2_13 := wpStep2CSEOpCount_eq_res (t := 5) transMat32 13 17 5 h13.1 h13.2.1 (fun _ ↦ 16)
    (fun l hl ha ↦ by cases Nat.le_antisymm hl ha; exact h13.2.2) 16 0 (by decide) (by decide)
  have hs2_16 := wpStep2CSEOpCount_eq_res (t := 5) transMat32 16 18 4 h16.1 h16.2.1 (fun _ ↦ 4)
    (fun l hl ha ↦ by rcases (by omega : l = 4 ∨ l = 5) with rfl | rfl; exacts [h16.2.2.1,
      h16.2.2.2]) 4 4 (by decide) (by decide)
  have hs2_17 := wpStep2CSEOpCount_eq_res (t := 5) transMat32 17 19 5 h17.1 h17.2.1 (fun _ ↦ 4)
    (fun l hl ha ↦ by cases Nat.le_antisymm hl ha; exact h17.2.2) 4 0 (by decide) (by decide)
  refine ⟨⟨?_, hs2_12, ?_, ?_⟩, ⟨?_, hs2_13, ?_, ?_⟩, ⟨?_, hs2_16, ?_, ?_⟩, ⟨?_, hs2_17, ?_, ?_⟩⟩
  all_goals first | (rw [(hs14 _ (by decide)).1]; ext <;> simp only [opCount_zero_adds,
    opCount_zero_comps] <;> decide) | (rw [wpStep3OpCount_eq, transMat32_window]; ext <;> decide) |
    (rw [(hs14 _ (by decide)).2]; ext <;> decide)

/-- Table IV `(additions, comparisons)` operation counts for phases $12, 13, 16, 17$ of `K_{32}`,
computed directly from `wpActivePhaseOpCount (transitionMatrix (t := 5) kernel32)`. -/
noncomputable def kernel32TableIVOpCount (φ : Fin 32) : OpCount :=
  if φ.1 = 12 ∨ φ.1 = 13 ∨ φ.1 = 16 ∨ φ.1 = 17 then
    wpActivePhaseOpCount (transitionMatrix (t := 5) kernel32) φ
  else 0

/-- Exact agreement of `kernel32TableIVOpCount` with Table IV (`(64, 63)` / `127`, `(33, 30)` /
`63`, `(9, 7)` / `16`, and `(9, 6)` / `15`), window-cardinality formulas `2^{d} - 1` and
`2^{d+1} - 2`, vanishing outside `{12, 13, 16, 17}`, and exact per-step Algorithm 3 breakdowns at
phases `12, 13, 16, 17`. -/
theorem kernel32_tableIV_spec :
    kernel32TableIVOpCount 12 = ⟨64, 63⟩ ∧ (kernel32TableIVOpCount 12).total = 127 ∧
    kernel32TableIVOpCount 13 = ⟨33, 30⟩ ∧ (kernel32TableIVOpCount 13).total = 63 ∧
    kernel32TableIVOpCount 16 = ⟨9, 7⟩ ∧ (kernel32TableIVOpCount 16).total = 16 ∧
    kernel32TableIVOpCount 17 = ⟨9, 6⟩ ∧ (kernel32TableIVOpCount 17).total = 15 ∧
    2 ^ (decodingWindow transMat32 12).card - 1 = 15 ∧
    2 ^ ((decodingWindow transMat32 13).card + 1) - 2 = 30 ∧
    2 ^ (decodingWindow transMat32 16).card - 1 = 3 ∧
    2 ^ ((decodingWindow transMat32 17).card + 1) - 2 = 6 ∧
    (∀ φ : Fin 32, ¬ (φ.1 = 12 ∨ φ.1 = 13 ∨ φ.1 = 16 ∨ φ.1 = 17) →
      kernel32TableIVOpCount φ = 0) ∧
    (wpStep1OpCount (transitionMatrix (t := 5) kernel32) 12 = ⟨15, 0⟩ ∧
      wpStep2CSEOpCount (transitionMatrix (t := 5) kernel32) 12 = ⟨32, 48⟩ ∧
      wpStep3OpCount (transitionMatrix (t := 5) kernel32) 12 = ⟨16, 0⟩ ∧
      wpStep4OpCount (transitionMatrix (t := 5) kernel32) 12 = ⟨0, 15⟩) ∧
    (wpStep1OpCount (transitionMatrix (t := 5) kernel32) 13 = 0 ∧
      wpStep2CSEOpCount (transitionMatrix (t := 5) kernel32) 13 = ⟨16, 0⟩ ∧
      wpStep3OpCount (transitionMatrix (t := 5) kernel32) 13 = ⟨16, 0⟩ ∧
      wpStep4OpCount (transitionMatrix (t := 5) kernel32) 13 = ⟨0, 30⟩) ∧
    (wpStep1OpCount (transitionMatrix (t := 5) kernel32) 16 = 0 ∧
      wpStep2CSEOpCount (transitionMatrix (t := 5) kernel32) 16 = ⟨4, 4⟩ ∧
      wpStep3OpCount (transitionMatrix (t := 5) kernel32) 16 = ⟨4, 0⟩ ∧
      wpStep4OpCount (transitionMatrix (t := 5) kernel32) 16 = ⟨0, 3⟩) ∧
    (wpStep1OpCount (transitionMatrix (t := 5) kernel32) 17 = 0 ∧
      wpStep2CSEOpCount (transitionMatrix (t := 5) kernel32) 17 = ⟨4, 0⟩ ∧
      wpStep3OpCount (transitionMatrix (t := 5) kernel32) 17 = ⟨4, 0⟩ ∧
      wpStep4OpCount (transitionMatrix (t := 5) kernel32) 17 = ⟨0, 6⟩) := by
  have ⟨s12, s13, s16, s17⟩ := kernel32_steps_tableIV
  have hz : (0 : OpCount) = ⟨0, 0⟩ := by ext <;> simp only [opCount_zero_adds, opCount_zero_comps]
  have hval (φ : Fin 32) (hmem : φ.1 = 12 ∨ φ.1 = 13 ∨ φ.1 = 16 ∨ φ.1 = 17) {s1 s2 s3 s4}
      (a c : ℕ) (hq : stepQuad (t := 5) transMat32 φ s1 s2 s3 s4) :=
    wp_table_val (t := 5) (T := transMat32) (φ := φ) kernel32TableIVOpCount (by
      rw [kernel32TableIVOpCount, ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
        wpActivePhaseOpCount_pos (t := 5) _ φ ((kernel32_partition φ).2.2.mpr (by omega)),
        transitionMatrix_kernel32_eq_transMat32]) a c hq
  have v12 := hval 12 (by decide) 64 63 s12 (by decide) (by decide)
  have v13 := hval 13 (by decide) 33 30 ⟨s13.1.trans hz, s13.2⟩ (by decide) (by decide)
  have v16 := hval 16 (by decide) 9 7 ⟨s16.1.trans hz, s16.2⟩ (by decide) (by decide)
  have v17 := hval 17 (by decide) 9 6 ⟨s17.1.trans hz, s17.2⟩ (by decide) (by decide)
  rw [transitionMatrix_kernel32_eq_transMat32]
  exact ⟨v12.1, v12.2, v13.1, v13.2, v16.1, v16.2, v17.1, v17.2,
    by rw [transMat32_window 12]; decide, by rw [transMat32_window 13]; decide,
    by rw [transMat32_window 16]; decide, by rw [transMat32_window 17]; decide, fun φ hφ ↦ by
      rw [kernel32TableIVOpCount, ite_eq_right_iff.mpr fun h ↦ absurd h hφ], s12, s13, s16, s17⟩

/-- Complete 32-phase `(additions, comparisons)` operation count schedule for `K_{32}` matching
Tables III and IV, defined directly via `wpPhaseOpCount (transitionMatrix (t := 5) kernel32)`. -/
noncomputable def kernel32PhaseOpCount (φ : Fin 32) : OpCount :=
  wpPhaseOpCount (transitionMatrix (t := 5) kernel32) φ

/-- Verification of Table III for `K_{32}`: agreement with `arikanSCOpCount` on empty-window SC
phases, `(1, 0)` on recursive-max phases, `kernel16` Table II on `{5,6,7}` and `{21,22,23}`, Table
IV on `{12,13,16,17}`, per-phase Table III total costs, exact total complexity `571 = 297 + 274`,
and the three-way phase partition of `decodingWindow` and `windowHorizon`. -/
theorem kernel32_total_complexity :
    (∀ φ : Fin 32, φ.1 ≤ 4 ∨ φ.1 = 11 ∨ φ.1 = 20 ∨ 27 ≤ φ.1 →
      kernel32PhaseOpCount φ = arikanSCOpCount 5 φ.1) ∧
    (∀ i : Fin 3,
      kernel32PhaseOpCount ⟨5 + i.1, by omega⟩ = kernel16TableIIOpCount ⟨5 + i.1, by omega⟩ ∧
      kernel32PhaseOpCount ⟨21 + i.1, by omega⟩ = kernel16TableIIOpCount ⟨5 + i.1, by omega⟩) ∧
    (∀ φ : Fin 32, φ.1 = 12 ∨ φ.1 = 13 ∨ φ.1 = 16 ∨ φ.1 = 17 →
      kernel32PhaseOpCount φ = kernel32TableIVOpCount φ) ∧
    (fun φ : Fin 32 ↦ (kernel32PhaseOpCount φ).total) =
      vec32 31 1 3 1 7 67 24 47 1 1 1 1 127 63 1 1 16 15 1 1 7 67 24 47 1 1 1 1 7 1 3 1 ∧
    (∑ φ : Fin 32, kernel32PhaseOpCount φ) = ⟨297, 274⟩ ∧
    (∑ φ : Fin 32, kernel32PhaseOpCount φ).total = 571 ∧
    (∀ φ : Fin 32,
      (decodingWindow (transitionMatrix (t := 5) kernel32) φ = ∅ ∧
        (0 < φ.1 → windowHorizon (transitionMatrix (t := 5) kernel32) φ ≠
          windowHorizon (transitionMatrix (t := 5) kernel32) ⟨φ.1 - 1, by omega⟩)) ↔
        (φ.1 ≤ 4 ∨ φ.1 = 11 ∨ φ.1 = 20 ∨ 27 ≤ φ.1)) ∧
    (∀ φ : Fin 32,
      (0 < φ.1 ∧ windowHorizon (transitionMatrix (t := 5) kernel32) φ =
        windowHorizon (transitionMatrix (t := 5) kernel32) ⟨φ.1 - 1, by omega⟩) ↔
        ((8 ≤ φ.1 ∧ φ.1 ≤ 10) ∨ φ.1 = 14 ∨ φ.1 = 15 ∨ φ.1 = 18 ∨ φ.1 = 19 ∨
          (24 ≤ φ.1 ∧ φ.1 ≤ 26))) ∧
    (∀ φ : Fin 32,
      ((decodingWindow (transitionMatrix (t := 5) kernel32) φ).Nonempty ∧
        (0 < φ.1 → windowHorizon (transitionMatrix (t := 5) kernel32) φ ≠
          windowHorizon (transitionMatrix (t := 5) kernel32) ⟨φ.1 - 1, by omega⟩)) ↔
        ((5 ≤ φ.1 ∧ φ.1 ≤ 7) ∨ φ.1 = 12 ∨ φ.1 = 13 ∨ φ.1 = 16 ∨ φ.1 = 17 ∨
          (21 ≤ φ.1 ∧ φ.1 ≤ 23))) := by
  have hsc (φ : Fin 32) (hφ : φ.1 ≤ 4 ∨ φ.1 = 11 ∨ φ.1 = 20 ∨ 27 ≤ φ.1) :=
    wpPhaseOpCount_of_empty_window (transitionMatrix (t := 5) kernel32) φ
      ((kernel32_partition φ).1.mpr hφ).2 ((kernel32_partition φ).1.mpr hφ).1
  have hiso : ∀ i : Fin 3, kernel32PhaseOpCount ⟨5 + i.1, by omega⟩ = kernel16TableIIOpCount
      ⟨5 + i.1, by omega⟩ ∧ kernel32PhaseOpCount ⟨21 + i.1, by omega⟩ = kernel16TableIIOpCount
      ⟨5 + i.1, by omega⟩ := fun i ↦ by
    have h16i := kernel16_total_complexity.2.2.1 ⟨5 + i.1, by omega⟩ (by dsimp; omega)
    simp_rw [kernel16PhaseOpCount, transitionMatrix_kernel16_eq_transMat16] at h16i
    simp_rw [kernel32PhaseOpCount, transitionMatrix_kernel32_eq_transMat32]
    exact ⟨(kernel32_isomorphism_5_to_10 ⟨i.1, by omega⟩).2.2.2.2.trans h16i,
      (kernel32_isomorphism_21_to_26 ⟨i.1, by omega⟩).2.2.2.2.trans h16i⟩
  have hIV : ∀ φ : Fin 32, φ.1 = 12 ∨ φ.1 = 13 ∨ φ.1 = 16 ∨ φ.1 = 17 →
      kernel32PhaseOpCount φ = kernel32TableIVOpCount φ := fun φ hφ ↦ by
    have h := (kernel32_partition φ).2.2.mpr (by omega)
    rw [kernel32PhaseOpCount, wpPhaseOpCount_of_active (t := 5) _ φ h.2 h.1,
      kernel32TableIVOpCount, ite_eq_left_iff.mpr (fun hc ↦ absurd hφ hc),
      wpActivePhaseOpCount_pos (t := 5) _ φ h]
  have hrm : ∀ φ : Fin 32, (8 ≤ φ.1 ∧ φ.1 ≤ 10) ∨ φ.1 = 14 ∨ φ.1 = 15 ∨ φ.1 = 18 ∨ φ.1 = 19 ∨
      (24 ≤ φ.1 ∧ φ.1 ≤ 26) → kernel32PhaseOpCount φ = ⟨1, 0⟩ := fun φ hφ ↦
    wpPhaseOpCount_of_horizon_eq_prev (transitionMatrix (t := 5) kernel32) φ
      ((kernel32_partition φ).2.1.mpr hφ).1 ((kernel32_partition φ).2.1.mpr hφ).2
  have ⟨r5, _, r6, _, r7, _⟩ := kernel16_tableII_spec
  have ⟨t12, _, t13, _, t16, _, t17, _⟩ := kernel32_tableIV_spec
  have hsched : ∀ φ : Fin 32, kernel32PhaseOpCount φ = if φ.1 = 5 ∨ φ.1 = 21 then ⟨33, 34⟩
      else if φ.1 = 6 ∨ φ.1 = 22 then ⟨17, 7⟩ else if φ.1 = 7 ∨ φ.1 = 23 then ⟨25, 22⟩
      else if φ.1 = 12 then ⟨64, 63⟩ else if φ.1 = 13 then ⟨33, 30⟩ else if φ.1 = 16 then ⟨9, 7⟩
      else if φ.1 = 17 then ⟨9, 6⟩ else if (8 ≤ φ.1 ∧ φ.1 ≤ 10) ∨ φ.1 = 14 ∨ φ.1 = 15 ∨
        φ.1 = 18 ∨ φ.1 = 19 ∨ (24 ≤ φ.1 ∧ φ.1 ≤ 26) then ⟨1, 0⟩
      else if φ.1 = 0 then ⟨0, 31⟩ else ⟨2 ^ v2_32 φ.1, 2 ^ v2_32 φ.1 - 1⟩ := fun φ ↦ by
    split_ifs with h5 h6 h7 h12 h13 h16' h17 hrm' h0
    · rcases h5 with h | h <;> [obtain rfl : φ = 5 := Fin.ext h; obtain rfl : φ = 21 := Fin.ext h]
        <;> [exact (hiso 0).1.trans r5; exact (hiso 0).2.trans r5]
    · rcases h6 with h | h <;> [obtain rfl : φ = 6 := Fin.ext h; obtain rfl : φ = 22 := Fin.ext h]
        <;> [exact (hiso 1).1.trans r6; exact (hiso 1).2.trans r6]
    · rcases h7 with h | h <;> [obtain rfl : φ = 7 := Fin.ext h; obtain rfl : φ = 23 := Fin.ext h]
        <;> [exact (hiso 2).1.trans r7; exact (hiso 2).2.trans r7]
    · obtain rfl : φ = 12 := Fin.ext h12; exact (hIV 12 (by decide)).trans t12
    · obtain rfl : φ = 13 := Fin.ext h13; exact (hIV 13 (by decide)).trans t13
    · obtain rfl : φ = 16 := Fin.ext h16'; exact (hIV 16 (by decide)).trans t16
    · obtain rfl : φ = 17 := Fin.ext h17; exact (hIV 17 (by decide)).trans t17
    · exact hrm φ hrm'
    · rw [kernel32PhaseOpCount, hsc φ (by omega), arikanSCOpCount_eq_v2 (t := 5) (by decide) φ,
        ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; exact OpCount.ext rfl (by decide)
    · rw [kernel32PhaseOpCount, hsc φ (by have := φ.isLt; omega),
        arikanSCOpCount_eq_v2 (t := 5) (by decide) φ, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
  have hsum : (∑ φ : Fin 32, kernel32PhaseOpCount φ) = ⟨297, 274⟩ := by
    ext <;> [rw [opCount_sum_adds]; rw [opCount_sum_comps]] <;>
      simp only [hsched, apply_ite OpCount.adds, apply_ite OpCount.comps] <;> decide
  refine ⟨hsc, hiso, hIV, funext fun φ ↦ by rw [OpCount.total_def, hsched]; fin_cases φ <;> decide,
    hsum, by rw [hsum, OpCount.total_def]; decide, fun φ ↦ (kernel32_partition φ).1,
    fun φ ↦ (kernel32_partition φ).2.1, fun φ ↦ (kernel32_partition φ).2.2⟩

end Papers.arxiv_2010_07884

end
