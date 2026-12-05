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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Improved Window-Processing Algorithm, Empty-Window Reduction & CSE Complexity (Section VI-A)

Formalization of Section VI-A (*Overall processing algorithm*) and general CSE / operation-count
infrastructure of Grigorii Trofimiuk and Peter Trifonov, *"Window Processing of Binary Polarization
Kernels"* (`arXiv:2010.07884v2`), under standard Lean axioms. Concrete processing of `K_{16}` and
`K_{32}` (Sections VI-B and VI-C) is formalized in `Papers.arxiv_2010_07884.ProcessingKernels`.

## Main declarations

1. **Algorithm 3 and soundness (Section VI-A)**:
   `wpCandidatePrefixes`, `wpStep1PrefixScore`, `wpStep2TopLLR`, `wpStep3PathScore`,
   `wpStep4BranchMax`, `improvedWindowProcessingLLR`,
   `improvedWindowProcessingLLR_eq_windowApproxBitLLR`,
   `improvedWindowProcessingLLR_eq_polarApproxBitLLR`.
2. **Repaired empty-window reduction & memory bounds (Section VI-A)**:
   `le_windowHorizon`, `minSpanDecodingWindow_eq_empty_iff`,
   `windowApproxBitLLR_of_windowHorizon_eq_phase`, `windowApproxBitLLR_eq_arikanLLR_of_unit_col`,
   `empty_window_tail_not_arikanLLR`, `card_getCSEPairs_wpCandidatePrefixes_eq`, `wpMemoryCSE`,
   `wpMemoryPathScores`, `wpMemoryRecMax`, `wpTotalMemory`,
   `card_wpPathFinset_le_wpMemoryPathScores`, `sum_recMax_entries_le_wpMemoryRecMax`.
3. **CSE cardinality engines and operation counters**:
   `card_wpCandidatePrefixes_of_lt_horizon`, `card_getCSEPairs_top_of_lt_horizon`,
   `card_getCSEPairs_freeSuffix`, `OpCount`, `arikanSCOpCount`, `arikanSCOpCount_total`.

## Source correspondence

In Section VI-A of `arXiv:2010.07884v2`: Algorithm 3, empty-window reduction, and memory bounds
$C_s + C_r + C_m$.

## Formalization notes

1. Section VI-A (empty-window reduction): reducing window processing at
   $\mathcal{D}_\phi = \emptyset$ ($h_\phi = \phi$) to $\mathbf{S}_{1,\phi} = S_t^{(h_\phi)}$
   requires both $h_\psi < \phi$ for all $\psi < \phi$ (excluding tail phases where a prior
   horizon already reached $\phi$, witnessed by the $4 \times 4$ polarization kernel in
   `empty_window_tail_not_arikanLLR`) and the sign factor $(-1)^c$ from the affine transition
   offset $c$ (`windowApproxBitLLR_of_windowHorizon_eq_phase`), which equals $+1$ when column
   $\phi$ of $T$ is $e_\phi$ (`windowApproxBitLLR_eq_arikanLLR_of_unit_col`).
-/

public section

open scoped BigOperators Matrix
open Finset Matrix InformationTheory

namespace Papers.arxiv_2010_07884

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma padWord_apply {t h : ℕ} (v : Fin h → ZMod 2) (k : Fin (2 ^ t)) :
    padWord t h v k = if hk : k.1 < h then v ⟨k.1, hk⟩ else 0 := rfl

private lemma arikanLLR_congr {t n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (f₁ : Fin n₁ → ZMod 2) (f₂ : Fin n₂ → ZMod 2)
    (hf : ∀ j : Fin n₁, f₁ j = f₂ ⟨j.1, hn ▸ j.isLt⟩)
    (llr : Fin (2 ^ t) → ℝ) :
    arikanLLR t n₁ f₁ llr = arikanLLR t n₂ f₂ llr := by
  subst hn; exact congrArg (fun u ↦ arikanLLR t _ u llr) (funext fun j ↦ hf j)

private lemma matrix_apply_eq_zero_of_windowHorizon_lt {l : ℕ}
    (T : Matrix (Fin l) (Fin l) (ZMod 2)) {ψ s : Fin l} (h : windowHorizon T ψ < s.1) :
    T s ψ = 0 := by
  by_contra hne
  have h1 : s.1 ≤ tauIndex T ψ := by
    rw [tauIndex_def]
    exact Finset.le_sup (f := Fin.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩)
  have h2 := tauIndex_le_windowHorizon T ψ; omega

/-! ### 1. Improved Window-Processing Algorithm and Soundness (Section VI-A) -/

/-- Set of candidate length-$h_\phi$ prefixes $v_0^{h_\phi - 1}$ obtained by restricting paths
$v \in \mathcal{Z}_\phi(u_0^{\phi - 1})$ to their first $h_\phi$ coordinates. -/
def wpCandidatePrefixes {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) : Finset (Fin (windowHorizon T φ) → ZMod 2) :=
  (wpPathFinset T φ uPrev).image fun v k ↦ v k.castSucc

/-- Definitional unfolding of `wpCandidatePrefixes`. -/
lemma wpCandidatePrefixes_def {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) :
    wpCandidatePrefixes T φ uPrev =
      (wpPathFinset T φ uPrev).image fun v k ↦ v k.castSucc := by rfl

/-- Membership characterization for `wpCandidatePrefixes`. -/
@[simp, grind =]
theorem mem_wpCandidatePrefixes_iff {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) (vInit : Fin (windowHorizon T φ) → ZMod 2) :
    vInit ∈ wpCandidatePrefixes T φ uPrev ↔
      ∃ v ∈ wpPathFinset T φ uPrev, (fun k ↦ v k.castSucc) = vInit := Finset.mem_image

private def dyadicStepExp (t i h : ℕ) : ℕ :=
  if 0 < i ∧ twoAdicVal i ≤ t ∧ i + 2 ^ twoAdicVal i ≤ h then twoAdicVal i else 0

private lemma dyadicStepExp_spec {t i h : ℕ} (hih : i < h) :
    dyadicStepExp t i h ≤ t ∧ 2 ^ dyadicStepExp t i h ∣ i ∧ i + 2 ^ dyadicStepExp t i h ≤ h := by
  dsimp [dyadicStepExp]; split_ifs with hc
  · exact ⟨hc.2.1, two_pow_twoAdicVal_dvd i, hc.2.2⟩
  · exact ⟨Nat.zero_le t, by simp, by simp; omega⟩

private noncomputable def wpOuterScoreExt (t a h : ℕ) (vInit : Fin h → ZMod 2)
    (llr : Fin (2 ^ t) → ℝ) : ℝ :=
  if ha : a < h ∧ h ≤ 2 ^ t then
    let q := dyadicStepExp t a h
    have hspec := dyadicStepExp_spec (t := t) ha.1
    (∑ β : Fin (2 ^ q),
      scPathPenalty
        (cseLLR t (t - q) (a / 2 ^ q)
          (padWord t (a + 2 ^ q) (fun k ↦ vInit ⟨k.1, Nat.lt_of_lt_of_le k.2 hspec.2.2⟩))
          llr ⟨β.1, by rw [Nat.sub_sub_self hspec.1]; exact β.2⟩)
        (((fun r : Fin (2 ^ q) ↦
          vInit ⟨a + r.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt a) hspec.2.2⟩) ᵥ*
          polarTransformMatrix q) β)) +
    wpOuterScoreExt t (a + 2 ^ q) h vInit llr
  else 0
termination_by h - a
decreasing_by have _hpos : 0 < 2 ^ q := Nat.one_le_two_pow; omega

private lemma wpOuterScoreExt_eq_sum :
    ∀ (d t a h : ℕ), h - a = d → a ≤ h → h ≤ 2 ^ t →
      (vInit : Fin h → ZMod 2) → (llr : Fin (2 ^ t) → ℝ) →
      wpOuterScoreExt t a h vInit llr =
        ∑ r : Fin (h - a),
          scPathPenalty (arikanLLR t (a + r.1) (fun j ↦ vInit ⟨j.1, by omega⟩) llr)
            (vInit ⟨a + r.1, by omega⟩) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro t a h hd hle hh vInit llr; rw [wpOuterScoreExt]
    by_cases ha : a < h
    · simp only [ha, hh, and_self, ↓reduceDIte]
      let q := dyadicStepExp t a h
      obtain ⟨hqt, hdvd, hqpow⟩ := dyadicStepExp_spec (t := t) ha
      let wSub : Fin (a + 2 ^ q) → ZMod 2 := fun k ↦ vInit ⟨k.1, Nat.lt_of_lt_of_le k.2 hqpow⟩
      have hblk := (scScoreOuter_block hqt hdvd (le_trans hqpow hh) wSub llr).symm
      change (∑ β : Fin (2 ^ q), scPathPenalty (cseLLR t (t - q) (a / 2 ^ q)
          (padWord t (a + 2 ^ q) wSub) llr ⟨β.1, by rw [Nat.sub_sub_self hqt]; exact β.2⟩)
          (((fun r : Fin (2 ^ q) ↦ vInit ⟨a + r.1, Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left r.isLt a) hqpow⟩) ᵥ* polarTransformMatrix q) β)) +
        wpOuterScoreExt t (a + 2 ^ q) h vInit llr = _
      rw [hblk, ih (h - (a + 2 ^ q)) (by have : 0 < 2 ^ q := Nat.one_le_two_pow; omega)
        t (a + 2 ^ q) h rfl hqpow hh vInit llr]
      let f : ℕ → ℝ := fun k ↦ if hk : k < h then
        scPathPenalty (arikanLLR t k (fun j ↦ vInit ⟨j.1, Nat.lt_trans j.2 hk⟩) llr)
          (vInit ⟨k, hk⟩) else 0
      have hf0 : (∑ r : Fin (2 ^ q), scPathPenalty
          (arikanLLR t (a + r.1)
            (fun j ↦ wSub ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩) llr)
          (wSub ⟨a + r.1, by omega⟩)) = ∑ r : Fin (2 ^ q), f (a + r.1) :=
        Finset.sum_congr rfl fun r _ ↦ by
          have hr : a + r.1 < h := lt_of_lt_of_le (Nat.add_lt_add_left r.isLt a) hqpow
          simp [f, hr, wSub]
      have hf_eq : (∑ r : Fin (h - (a + 2 ^ q)), scPathPenalty
          (arikanLLR t (a + 2 ^ q + r.1)
            (fun j ↦ vInit ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩) llr)
          (vInit ⟨a + 2 ^ q + r.1, by omega⟩)) =
          ∑ r : Fin (h - (a + 2 ^ q)), f (a + 2 ^ q + r.1) :=
        Finset.sum_congr rfl fun r _ ↦ by
          have hr : a + 2 ^ q + r.1 < h := by have := r.isLt; omega
          simp [f, hr]
      have hf_all : (∑ r : Fin (h - a), scPathPenalty
          (arikanLLR t (a + r.1) (fun j ↦ vInit ⟨j.1, by omega⟩) llr)
          (vInit ⟨a + r.1, by omega⟩)) = ∑ r : Fin (h - a), f (a + r.1) :=
        Finset.sum_congr rfl fun r _ ↦ by
          have hr : a + r.1 < h := by have := r.isLt; omega
          simp [f, hr]
      have hsplit : h - a = 2 ^ q + (h - (a + 2 ^ q)) := by
        have : a + 2 ^ q ≤ h := hqpow; omega
      rw [hf0, hf_eq, hf_all, ← Equiv.sum_comp (finCongr hsplit).symm, Fin.sum_univ_add]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by simp [add_assoc]
    · simp only [ha, false_and, ↓reduceDIte]
      have h0 : h - a = 0 := by omega
      simp [h0]

/-- Step 1 of Algorithm 3: computes the prefix path score $R_y(v_0^{h_\phi - 1})$ (returning $0$
when $h_\phi = 0$, accumulating dyadic outer CSE penalty blocks when $\phi = 0$ or
$h_\phi > h_{\phi - 1} + 1$, and reusing $R_y(v_0^{h_\phi - 1})$ otherwise). -/
noncomputable def wpStep1PrefixScore {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (vInit : Fin (windowHorizon T φ) → ZMod 2) (llr : Fin (2 ^ t) → ℝ) : ℝ :=
  if _ : windowHorizon T φ = 0 then 0
  else if _ : 0 < φ.1 then
    let hPrev := windowHorizon T ⟨φ.1 - 1, by omega⟩
    if _ : hPrev < windowHorizon T φ - 1 then
      arikanPathScore t hPrev (fun k ↦ vInit ⟨k.1, by omega⟩) llr +
        wpOuterScoreExt t (hPrev + 1) (windowHorizon T φ) vInit llr
    else arikanPathScore t (windowHorizon T φ - 1) (fun k ↦ vInit ⟨k.1, by omega⟩) llr
  else wpOuterScoreExt t 0 (windowHorizon T φ) vInit llr

private lemma arikanPathScore_add_last {t h : ℕ} (hh : 0 < h) (v : Fin (h + 1) → ZMod 2)
    (llr : Fin (2 ^ t) → ℝ) :
    arikanPathScore t h v llr =
      arikanPathScore t (h - 1) (fun k ↦ v ⟨k.1, by omega⟩) llr +
        scPathPenalty (arikanLLR t h (fun k ↦ v k.castSucc) llr) (v (Fin.last h)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  rw [arikanPathScore_succ]; rfl

private lemma arikanPathScore_of_zero {t h : ℕ} (hh : h = 0) (v : Fin (h + 1) → ZMod 2)
    (llr : Fin (2 ^ t) → ℝ) :
    arikanPathScore t h v llr =
      scPathPenalty (arikanLLR t h (fun k ↦ v k.castSucc) llr) (v (Fin.last h)) := by
  subst hh; rw [arikanPathScore_zero]; congr 1
  exact congrArg (fun u ↦ arikanLLR t 0 u llr) (Subsingleton.elim _ _)

private lemma arikanPathScore_eq_sum_zero {t h : ℕ} (hh : 0 < h) (hle : h ≤ 2 ^ t)
    (v : Fin (h + 1) → ZMod 2) (llr : Fin (2 ^ t) → ℝ) :
    wpOuterScoreExt t 0 h (fun k ↦ v k.castSucc) llr =
      arikanPathScore t (h - 1) (fun k ↦ v ⟨k.1, by omega⟩) llr := by
  rw [wpOuterScoreExt_eq_sum _ t 0 h rfl (Nat.zero_le h) hle]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  have hsub : m + 1 = m + 1 - 0 := by omega
  rw [arikanPathScore_def]
  change (∑ r : Fin (m + 1 - 0), _) = ∑ j : Fin (m + 1), _
  rw [← Equiv.sum_comp (finCongr hsub)]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : 0 + ((finCongr hsub) k).1 = k.1 := Nat.zero_add k.1
  have hllr : arikanLLR t (0 + ((finCongr hsub) k).1)
      (fun j ↦ (fun i : Fin (m + 1) ↦ v i.castSucc) ⟨j.1, by omega⟩) llr =
      arikanLLR t k.1 (fun j ↦ v ⟨j.1, by omega⟩) llr :=
    arikanLLR_congr hk
      (fun j ↦ (fun i : Fin (m + 1) ↦ v i.castSucc) ⟨j.1, by omega⟩)
      (fun j ↦ v ⟨j.1, by omega⟩) (fun _ ↦ rfl) llr
  rw [hllr]; exact congrArg (scPathPenalty _) (congrArg v (Fin.ext hk))

/-- Exact equivalence of `wpStep1PrefixScore` plus the final-bit penalty with `arikanPathScore`.
-/
theorem wpStep1PrefixScore_eq {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (v : Fin (windowHorizon T φ + 1) → ZMod 2) (llr : Fin (2 ^ t) → ℝ) :
    wpStep1PrefixScore T φ (fun k ↦ v k.castSucc) llr +
        scPathPenalty (arikanLLR t (windowHorizon T φ) (fun k ↦ v k.castSucc) llr)
          (v (Fin.last (windowHorizon T φ))) =
      arikanPathScore t (windowHorizon T φ) v llr := by
  have hh_lt : windowHorizon T φ < 2 ^ t := windowHorizon_lt (Fin.pos φ) T φ
  dsimp only [wpStep1PrefixScore]; split_ifs with hz hφ hlt
  · rw [zero_add]; exact (arikanPathScore_of_zero hz v llr).symm
  · have hh_pos : 0 < windowHorizon T φ := Nat.pos_of_ne_zero hz
    rw [arikanPathScore_add_last hh_pos v llr,
      wpOuterScoreExt_eq_sum _ t (windowHorizon T ⟨φ.1 - 1, _⟩ + 1)
        (windowHorizon T φ) rfl (by omega) (le_of_lt hh_lt),
      arikanPathScore_telescoping (Nat.le_of_lt hlt)
        (fun k : Fin (windowHorizon T φ - 1 + 1) ↦ v ⟨k.1, by omega⟩) llr]
    congr 1; simp only; congr 1
    rw [← Equiv.sum_comp (finCongr (by omega :
      windowHorizon T φ - 1 - windowHorizon T ⟨φ.1 - 1, _⟩ =
        windowHorizon T φ - (windowHorizon T ⟨φ.1 - 1, _⟩ + 1)))]; rfl
  · rw [arikanPathScore_add_last (Nat.pos_of_ne_zero hz) v llr]; rfl
  · have hh_pos : 0 < windowHorizon T φ := Nat.pos_of_ne_zero hz
    rw [arikanPathScore_add_last hh_pos v llr,
      arikanPathScore_eq_sum_zero hh_pos (le_of_lt hh_lt) v llr]

/-- Step 2 of Algorithm 3: top-layer LLR evaluation $S_t^{(h_\phi)}(v_0^{h_\phi - 1}, y)$ via
bottom-up CSE array evaluation `computeCSEArray` over `wpCandidatePrefixes`. -/
noncomputable def wpStep2TopLLR {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    (vInit : Fin (windowHorizon T φ) → ZMod 2) : ℝ :=
  computeCSEArray t (windowHorizon T φ) (wpCandidatePrefixes T φ uPrev) llr ⟨t, Nat.lt_succ_self t⟩
    ⟨fun i ↦ vInit ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.sub_self, pow_zero, Nat.div_one])⟩,
      ⟨0, Nat.one_le_two_pow⟩⟩

/-- Soundness of Step 2: for every candidate path `v ∈ wpPathFinset T φ uPrev`, `wpStep2TopLLR`
equals `arikanLLR t (windowHorizon T φ) (fun k ↦ v k.castSucc) llr`. -/
theorem wpStep2TopLLR_eq_arikanLLR {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    {v : Fin (windowHorizon T φ + 1) → ZMod 2} (hv : v ∈ wpPathFinset T φ uPrev) :
    wpStep2TopLLR T φ uPrev llr (fun k ↦ v k.castSucc) =
      arikanLLR t (windowHorizon T φ) (fun k ↦ v k.castSucc) llr :=
  computeCSEArray_top_eq_arikanLLR (le_of_lt (windowHorizon_lt (Fin.pos φ) T φ))
    (wpCandidatePrefixes T φ uPrev) llr (Finset.mem_image_of_mem _ hv)

/-- Step 3 of Algorithm 3: updates $R_y(v_0^{h_\phi}) = R_y(v_0^{h_\phi - 1}) +
\tau(S_t^{(h_\phi)}, v_{h_\phi})$ for each path $v \in \mathcal{Z}_\phi$. -/
noncomputable def wpStep3PathScore {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    (v : Fin (windowHorizon T φ + 1) → ZMod 2) : ℝ :=
  wpStep1PrefixScore T φ (fun k ↦ v k.castSucc) llr +
    scPathPenalty (wpStep2TopLLR T φ uPrev llr (fun k ↦ v k.castSucc))
      (v (Fin.last (windowHorizon T φ)))

/-- Soundness of Step 3: for every `v ∈ wpPathFinset T φ uPrev`, `wpStep3PathScore` equals
`arikanPathScore t (windowHorizon T φ) v llr`. -/
theorem wpStep3PathScore_eq_arikanPathScore {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t))
    (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    {v : Fin (windowHorizon T φ + 1) → ZMod 2} (hv : v ∈ wpPathFinset T φ uPrev) :
    wpStep3PathScore T φ uPrev llr v = arikanPathScore t (windowHorizon T φ) v llr := by
  rw [wpStep3PathScore, wpStep2TopLLR_eq_arikanLLR T φ uPrev llr hv,
    wpStep1PrefixScore_eq T φ v llr]

/-- Step 4 of Algorithm 3: computes the branch maximum
$\mathcal{R}_b = \max_{v \in \mathcal{Z}_\phi^{(b)}} R_y(v_0^{h_\phi})$ for $b \in \mathbb{F}_2$.
-/
noncomputable def wpStep4BranchMax {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ) (b : ZMod 2) : ℝ :=
  let Zb := wpBranchPathFinset T φ uPrev b
  if hZb : Zb.Nonempty then Zb.sup' hZb (wpStep3PathScore T φ uPrev llr) else 0

/-- Explicit `Finset.sup'` agreement of `wpStep4BranchMax` with `arikanPathScore` when `IsUnit T`.
-/
theorem wpStep4BranchMax_eq_sup' {t : ℕ} {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    (b : ZMod 2) :
    wpStep4BranchMax T φ uPrev llr b =
      (wpBranchPathFinset T φ uPrev b).sup' (wpBranchPathFinset_nonempty hT φ uPrev b)
        (fun v ↦ arikanPathScore t (windowHorizon T φ) v llr) := by
  have hne := wpBranchPathFinset_nonempty hT φ uPrev b
  simp only [wpStep4BranchMax, hne, ↓reduceDIte]
  exact Finset.sup'_congr hne rfl fun v hv ↦
    wpStep3PathScore_eq_arikanPathScore T φ uPrev llr
      ((mem_wpBranchPathFinset_iff _ _ _ _ _).mp hv).1

/-- Equivalence of Step 4 with Step 4a (maximum reuse) when $h_{\phi + 1} = h_\phi + 1$: one
branch maximum $\mathcal{R}_b$ at phase $\phi + 1$ equals the phase-$\phi$ chosen branch maximum
with zero comparisons. -/
theorem wpStep4BranchMax_eq_of_horizon_succ {t : ℕ}
    {K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)} (hK : IsUnit K)
    (φ : Fin (2 ^ t)) (hφ1 : φ.1 + 1 < 2 ^ t)
    (hhor : windowHorizon (transitionMatrix K) ⟨φ.1 + 1, hφ1⟩ =
      windowHorizon (transitionMatrix K) φ + 1)
    (uPrev : Fin φ.1 → ZMod 2) (uHat : ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    {vBar : Fin (windowHorizon (transitionMatrix K) φ + 1) → ZMod 2}
    (hvBar : vBar ∈ wpBranchPathFinset (transitionMatrix K) φ uPrev uHat)
    (hmax : arikanPathScore t (windowHorizon (transitionMatrix K) φ) vBar llr =
      wpStep4BranchMax (transitionMatrix K) φ uPrev llr uHat)
    {a : ZMod 2}
    (ha : scPathPenalty
      (arikanLLR t (windowHorizon (transitionMatrix K) φ + 1) vBar llr) a = 0) :
    let T := transitionMatrix K
    let φ' : Fin (2 ^ t) := ⟨φ.1 + 1, hφ1⟩
    let vExt : Fin (windowHorizon T φ' + 1) → ZMod 2 :=
      castHorizonPath hhor.symm (Fin.snoc vBar a)
    let b : ZMod 2 := ∑ s : Fin (windowHorizon T φ' + 1),
      vExt s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ') T φ')⟩ φ'
    wpStep4BranchMax T φ' (Fin.snoc uPrev uHat) llr b =
      wpStep4BranchMax T φ uPrev llr uHat := by
  intro T φ' vExt b; have hT : IsUnit T := isUnit_transitionMatrix hK
  rw [wpStep4BranchMax_eq_sup' hT φ uPrev llr uHat] at hmax ⊢
  rw [wpStep4BranchMax_eq_sup' hT φ' (Fin.snoc uPrev uHat) llr b, ← hmax]
  exact (max_reuse_branch_sup_eq hK φ hφ1 hhor uPrev uHat llr hvBar hmax ha).2.2

/-- Equivalence of Step 4 with Step 4b (`recMaxCompute`) when $h_\phi = \dots = h_{\phi + q}$:
`wpStep4BranchMax T φ uPrev llr b` equals $M_0[b]$. -/
theorem wpStep4BranchMax_eq_recMaxCompute {t : ℕ}
    {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)} (hT : IsUnit T)
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    (q : ℕ) (hq : φ.1 + q < 2 ^ t)
    (hhor : windowHorizon T ⟨φ.1 + q, hq⟩ = windowHorizon T φ) (b : ZMod 2) :
    wpStep4BranchMax T φ uPrev llr b =
      recMaxCompute T φ uPrev llr q hq 0 (Nat.zero_le q) (fun _ ↦ b) := by
  rw [wpStep4BranchMax_eq_sup' hT φ uPrev llr b,
    recMaxCompute_eq_recMaxSpec hT φ uPrev llr q hq hhor 0 (Nat.zero_le q) (fun _ ↦ b),
    recMaxSpec_eq_sup' hT φ uPrev llr 0 φ.isLt rfl (fun _ ↦ b)]
  have hset : recMaxBranchFinset T φ uPrev 0 φ.isLt (fun _ ↦ b) =
      wpBranchPathFinset T φ uPrev b := by
    ext v; simp only [mem_recMaxBranchFinset_iff, mem_wpBranchPathFinset_iff]
    refine ⟨fun ⟨hv, hr⟩ ↦ ⟨hv, by simpa using hr 0⟩, fun ⟨hv, hb⟩ ↦ ⟨hv, fun r ↦ ?_⟩⟩
    obtain rfl : r = 0 := Fin.ext (by omega); simpa using hb
  exact (Finset.sup'_congr (recMaxBranchFinset_nonempty hT φ uPrev 0 φ.isLt rfl (fun _ ↦ b))
    hset fun _ _ ↦ rfl).symm

/-- **Algorithm 3 (`improvedWindowProcessingLLR`)**: phase-$\phi$ improved window-processing LLR
$\mathbf{S}_{1,\phi} = \mathcal{R}_0 - \mathcal{R}_1$ assembling Steps 1--5. -/
noncomputable def improvedWindowProcessingLLR {Y : Type*} {t : ℕ} (W : ZMod 2 → Y → ℝ)
    (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t))
    (uPrev : Fin φ.1 → ZMod 2) (yOut : Fin (2 ^ t) → Y) : ℝ :=
  wpStep4BranchMax (transitionMatrix K) φ uPrev
    (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) 0 -
  wpStep4BranchMax (transitionMatrix K) φ uPrev
    (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) 1

/-- Definitional unfolding of `improvedWindowProcessingLLR`. -/
lemma improvedWindowProcessingLLR_def {Y : Type*} {t : ℕ} (W : ZMod 2 → Y → ℝ)
    (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t))
    (uPrev : Fin φ.1 → ZMod 2) (yOut : Fin (2 ^ t) → Y) :
    improvedWindowProcessingLLR W K φ uPrev yOut =
      wpStep4BranchMax (transitionMatrix K) φ uPrev
        (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) 0 -
      wpStep4BranchMax (transitionMatrix K) φ uPrev
        (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) 1 := by rfl

/-- **Exact soundness of Algorithm 3 against `windowApproxBitLLR`**: for any invertible kernel `K`,
`improvedWindowProcessingLLR` produces the exact `windowApproxBitLLR`. -/
theorem improvedWindowProcessingLLR_eq_windowApproxBitLLR {Y : Type*} {t : ℕ}
    (W : ZMod 2 → Y → ℝ) (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (hK : IsUnit K)
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (yOut : Fin (2 ^ t) → Y) :
    improvedWindowProcessingLLR W K φ uPrev yOut = windowApproxBitLLR W K φ uPrev yOut := by
  have hT := isUnit_transitionMatrix hK
  rw [improvedWindowProcessingLLR_def, windowApproxBitLLR_eq_sub W K hK φ uPrev yOut,
    wpStep4BranchMax_eq_sup' hT, wpStep4BranchMax_eq_sup' hT]

/-- **Exact soundness of Algorithm 3 against `polarApproxBitLLR`**: for any invertible kernel `K`
and positive channel weights `hy`, `improvedWindowProcessingLLR` equals `polarApproxBitLLR`. -/
theorem improvedWindowProcessingLLR_eq_polarApproxBitLLR {Y : Type*} {t : ℕ}
    (W : ZMod 2 → Y → ℝ) (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (hK : IsUnit K)
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (yOut : Fin (2 ^ t) → Y)
    (hy : ∀ k, 0 < W 0 (yOut k) ∧ 0 < W 1 (yOut k)) :
    improvedWindowProcessingLLR W K φ uPrev yOut = polarApproxBitLLR W K φ.1 uPrev yOut := by
  rw [improvedWindowProcessingLLR_eq_windowApproxBitLLR W K hK φ uPrev yOut,
    windowApproxBitLLR_eq_polarApproxBitLLR W K hK φ uPrev yOut hy]

/-! ### 2. Repaired Empty-Window Reduction and Memory Requirements -/

/-- Lower bound $\phi \le h_\phi$ for any invertible transition matrix `T`. -/
theorem le_windowHorizon {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    (φ : Fin l) : φ.1 ≤ windowHorizon T φ := by
  have hΘ := isMinSpanForm_minSpanMatrix hT
  have hinj : Function.Injective fun ψ : Fin l ↦ (minSpanWindowVarIndex (minSpanMatrix T) ψ).1 :=
    fun _ _ h ↦ injective_minSpanWindowVarIndex hΘ (Fin.ext h)
  have hsub : ((Finset.univ.filter fun ψ : Fin l ↦ ψ.1 ≤ φ.1).image
      fun ψ ↦ (minSpanWindowVarIndex (minSpanMatrix T) ψ).1) ⊆
      Finset.range (windowHorizon T φ + 1) := fun s hs ↦ by
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_range, Nat.lt_succ_iff, windowHorizon_eq_sup_minSpanWindowVarIndex hT φ]
    exact Finset.le_sup (f := fun x ↦ (minSpanWindowVarIndex (minSpanMatrix T) x).1) hψ
  have hcard : (Finset.univ.filter fun ψ : Fin l ↦ ψ.1 ≤ φ.1).card = φ.1 + 1 := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr
      { toFun := fun ψ ↦ ⟨ψ.1.1, Nat.lt_succ_of_le (Finset.mem_filter.mp ψ.2).2⟩
        invFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 φ.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp k.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl }).trans (Fintype.card_fin _)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, hcard, Finset.card_range] at hle; omega

/-- Equivalence between `minSpanDecodingWindow T φ = ∅` and `windowHorizon T φ = φ.1` for
invertible `T`. -/
@[simp]
theorem minSpanDecodingWindow_eq_empty_iff {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin l) : minSpanDecodingWindow T φ = ∅ ↔ windowHorizon T φ = φ.1 := by
  rw [← Finset.card_eq_zero, card_minSpanDecodingWindow hT φ]
  have hle := le_windowHorizon hT φ; omega

private lemma diag_eq_one_of_horizon_eq_phase {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin l) (hhor : windowHorizon T φ = φ.1)
    (hprev : ∀ ψ : Fin l, ψ.1 < φ.1 → windowHorizon T ψ < φ.1) :
    T φ φ = 1 ∧ ∀ ψ : Fin l, ψ.1 < φ.1 → T φ ψ = 0 := by
  refine ⟨?_, fun ψ hψ ↦ matrix_apply_eq_zero_of_windowHorizon_lt T (hprev ψ hψ)⟩
  rcases zmod2_cases (T φ φ) with h0 | h1
  · exfalso; by_cases hφ0 : φ.1 = 0
    · have hcol0 : ∀ s : Fin l, T s φ = 0 := fun s ↦ by
        rcases Nat.eq_zero_or_pos s.1 with hs0 | hspos
        · exact (Fin.ext (hs0.trans hφ0.symm) : s = φ) ▸ h0
        · exact matrix_apply_eq_zero_of_windowHorizon_lt T (by omega)
      have hunit := (Matrix.isUnit_iff_isUnit_det T).mp hT
      rw [Matrix.det_eq_zero_of_column_eq_zero φ hcol0] at hunit; exact not_isUnit_zero hunit
    · have htau_lt : tauIndex T φ < φ.1 := by
        rw [tauIndex_def]; refine (Finset.sup_lt_iff (Nat.pos_of_ne_zero hφ0)).mpr fun s hs ↦ ?_
        have hne := (Finset.mem_filter.mp hs).2
        have hle : s.1 ≤ φ.1 := by
          by_contra hgt; exact hne (matrix_apply_eq_zero_of_windowHorizon_lt T (by omega))
        exact lt_of_le_of_ne hle fun heq ↦ hne (Fin.ext heq ▸ h0)
      have hsup_lt : windowHorizon T φ < φ.1 := by
        rw [windowHorizon_def]
        refine (Finset.sup_lt_iff (Nat.pos_of_ne_zero hφ0)).mpr fun ψ hψ ↦ ?_
        rcases Nat.lt_or_eq_of_le (Finset.mem_filter.mp hψ).2 with hlt | heq
        · exact lt_of_le_of_lt (tauIndex_le_windowHorizon T ψ) (hprev ψ hlt)
        · exact Fin.ext heq ▸ htau_lt
      omega
  · exact h1

private lemma scPathPenalty_sub_flip (S : ℝ) (c : ZMod 2) :
    scPathPenalty S c - scPathPenalty S (c + 1) = (if c = 0 then (1 : ℝ) else -1) * S := by
  rw [scPathPenalty_eq_half, scPathPenalty_eq_half]
  rcases zmod2_cases c with rfl | rfl <;>
    simp [show (1 : ZMod 2) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide] <;> ring

private lemma arikanPathScore_snoc_sub (t m : ℕ) (vInit : Fin m → ZMod 2) (c : ZMod 2)
    (llr : Fin (2 ^ t) → ℝ) :
    arikanPathScore t m (Fin.snoc vInit c) llr -
        arikanPathScore t m (Fin.snoc vInit (c + 1)) llr =
      (if c = 0 then (1 : ℝ) else -1) * arikanLLR t m vInit llr := by
  cases m with
  | zero =>
    have hv : vInit = Fin.elim0 := Subsingleton.elim _ _; subst hv
    have hs : ∀ d : ZMod 2, (@Fin.snoc 0 (fun _ ↦ ZMod 2) Fin.elim0 d) 0 = d := fun d ↦ by
      simpa using @Fin.snoc_last 0 (fun _ ↦ ZMod 2) d Fin.elim0
    rw [arikanPathScore_zero, arikanPathScore_zero, hs c, hs (c + 1)]
    exact scPathPenalty_sub_flip _ c
  | succ m' =>
    have hinit : ∀ d : ZMod 2,
        (fun k : Fin (m' + 1) ↦ (Fin.snoc vInit d : Fin (m' + 2) → ZMod 2) k.castSucc) = vInit :=
      fun d ↦ funext fun k ↦ by simp [Fin.snoc_castSucc]
    rw [arikanPathScore_succ, arikanPathScore_succ, hinit c, hinit (c + 1),
      Fin.snoc_last, Fin.snoc_last]
    linarith [scPathPenalty_sub_flip (arikanLLR t (m' + 1) vInit llr) c]

private lemma arikanPathScore_castHorizon_symm {t h₁ h₂ : ℕ} (hh : h₁ = h₂)
    (w : Fin (h₂ + 1) → ZMod 2) (llr : Fin (2 ^ t) → ℝ) :
    arikanPathScore t h₁ (castHorizonPath hh.symm w) llr = arikanPathScore t h₂ w llr := by
  subst hh; congr 1; ext s; rw [castHorizonPath_apply]

/-- **General repaired empty-window reduction**: when `K` is invertible, $h_\phi = \phi$
($\mathcal{D}_\phi = \emptyset$), and $h_\psi < \phi$ for all $\psi < \phi$ ($\omega_\phi = \phi$),
`wpBranchPathFinset (transitionMatrix K) φ uPrev 0` is a singleton `{v0}`; letting `vInit` be the
first $\phi$ bits of `v0` and $c = (v_0)_\phi$, we have
`wpBranchPathFinset (transitionMatrix K) φ uPrev b = {vInit.(c + b)}` for every $b \in \mathbb{F}_2$
and $\mathbf{S}_{1,\phi} = (-1)^c S_t^{(\phi)}(v_{\mathrm{init}}, y)$. -/
theorem windowApproxBitLLR_of_windowHorizon_eq_phase {Y : Type*} {t : ℕ}
    (W : ZMod 2 → Y → ℝ) (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (hK : IsUnit K)
    (φ : Fin (2 ^ t)) (hhor : windowHorizon (transitionMatrix K) φ = φ.1)
    (hprev : ∀ ψ : Fin (2 ^ t), ψ.1 < φ.1 → windowHorizon (transitionMatrix K) ψ < φ.1)
    (uPrev : Fin φ.1 → ZMod 2) (yOut : Fin (2 ^ t) → Y) :
    ∃ v0 : Fin (windowHorizon (transitionMatrix K) φ + 1) → ZMod 2,
      wpBranchPathFinset (transitionMatrix K) φ uPrev 0 = {v0} ∧
      let vInit : Fin φ.1 → ZMod 2 := fun k ↦ v0 ⟨k.1, by omega⟩
      let c : ZMod 2 := v0 ⟨φ.1, by omega⟩
      (∀ b : ZMod 2,
        wpBranchPathFinset (transitionMatrix K) φ uPrev b =
          {castHorizonPath hhor.symm (Fin.snoc vInit (c + b))}) ∧
      windowApproxBitLLR W K φ uPrev yOut =
        (if c = 0 then (1 : ℝ) else -1) *
          arikanLLR t φ.1 vInit (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) := by
  have hT : IsUnit (transitionMatrix K) := isUnit_transitionMatrix hK
  obtain ⟨hdiag, hzero⟩ := diag_eq_one_of_horizon_eq_phase hT φ hhor hprev
  have hcard0 : (wpBranchPathFinset (transitionMatrix K) φ uPrev 0).card = 1 := by
    rw [card_wpBranchPathFinset hT φ uPrev 0, hhor, Nat.sub_self, pow_zero]
  obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hcard0
  have hv0_mem : v0 ∈ wpBranchPathFinset (transitionMatrix K) φ uPrev 0 :=
    hv0_eq ▸ Finset.mem_singleton_self v0
  let vInit : Fin φ.1 → ZMod 2 := fun k ↦ v0 ⟨k.1, by omega⟩
  let c : ZMod 2 := v0 ⟨φ.1, by omega⟩
  have hbranch_eq : ∀ b : ZMod 2,
      wpBranchPathFinset (transitionMatrix K) φ uPrev b =
        {castHorizonPath hhor.symm (Fin.snoc vInit (c + b))} := fun b ↦ by
    let vb := castHorizonPath hhor.symm (Fin.snoc vInit (c + b))
    have hcardb : (wpBranchPathFinset (transitionMatrix K) φ uPrev b).card = 1 := by
      rw [card_wpBranchPathFinset hT φ uPrev b, hhor, Nat.sub_self, pow_zero]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcardb
    suffices hvb : vb ∈ wpBranchPathFinset (transitionMatrix K) φ uPrev b by
      rw [hw_eq] at hvb ⊢
      exact congrArg (fun x ↦ ({x} : Finset _)) (Finset.mem_singleton.mp hvb).symm
    have hv0_br := (mem_wpBranchPathFinset_iff (transitionMatrix K) φ uPrev 0 v0).mp hv0_mem
    have hv0_path := (mem_wpPathFinset_iff (transitionMatrix K) φ uPrev v0).mp hv0_br.1
    rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff]
    have hvb_lt : ∀ s : Fin (windowHorizon (transitionMatrix K) φ + 1),
        s.1 < φ.1 → vb s = v0 s := fun s hs ↦ by
      dsimp [vb]; rw [castHorizonPath_apply,
        show (⟨s.1, Nat.lt_of_lt_of_eq s.2 (congrArg (· + 1) hhor)⟩ : Fin (φ.1 + 1)) =
          (⟨s.1, hs⟩ : Fin φ.1).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
    have hvb_eq : vb ⟨φ.1, by omega⟩ = c + b := by
      dsimp [vb]; rw [castHorizonPath_apply,
        show (⟨φ.1, Nat.lt_of_lt_of_eq (by omega) (congrArg (· + 1) hhor)⟩ : Fin (φ.1 + 1)) =
          Fin.last φ.1 from Fin.ext rfl, Fin.snoc_last]
    refine ⟨fun ψ hψ ↦ ?_, ?_⟩
    · rw [← hv0_path ψ hψ]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rcases Nat.lt_or_eq_of_le (show s.1 ≤ φ.1 by omega) with hs_lt | hs_eq
      · rw [hvb_lt s hs_lt]
      · rw [show (⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) _ φ)⟩ : Fin (2 ^ t)) =
          φ from Fin.ext hs_eq, hzero ψ hψ, mul_zero, mul_zero]
    · let sLast : Fin (windowHorizon (transitionMatrix K) φ + 1) := ⟨φ.1, by omega⟩
      have hdiff : ∀ s : Fin (windowHorizon (transitionMatrix K) φ + 1),
          vb s * transitionMatrix K
              ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) _ φ)⟩ φ =
            v0 s * transitionMatrix K
              ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) _ φ)⟩ φ +
              if s = sLast then b else 0 := fun s ↦ by
        rcases Nat.lt_or_eq_of_le (show s.1 ≤ φ.1 by omega) with hs_lt | hs_eq
        · have hne : s ≠ sLast := fun h ↦ by
            have := congrArg Fin.val h; dsimp [sLast] at this; omega
          simp only [hne, ↓reduceIte, add_zero, hvb_lt s hs_lt]
        · have hs_eq' : s = sLast := Fin.ext hs_eq
          rw [hs_eq', ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            show (⟨sLast.1, Nat.lt_of_lt_of_le sLast.2 (windowHorizon_lt (Fin.pos φ) _ φ)⟩ :
              Fin (2 ^ t)) = φ from Fin.ext rfl, hdiag, mul_one, mul_one]
          exact hvb_eq
      simp_rw [hdiff, Finset.sum_add_distrib, hv0_br.2, zero_add]; simp [sLast]
  have hllr_eq : windowApproxBitLLR W K φ uPrev yOut =
      (if c = 0 then (1 : ℝ) else -1) *
        arikanLLR t φ.1 vInit (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) := by
    let llr : Fin (2 ^ t) → ℝ := fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))
    rw [windowApproxBitLLR_eq_sub W K hK φ uPrev yOut]
    have hsup : ∀ b : ZMod 2,
        (wpBranchPathFinset (transitionMatrix K) φ uPrev b).sup'
          (wpBranchPathFinset_nonempty hT φ uPrev b)
          (fun v ↦ arikanPathScore t (windowHorizon (transitionMatrix K) φ) v llr) =
        arikanPathScore t φ.1 (Fin.snoc vInit (c + b)) llr := fun b ↦ by
      rw [Finset.sup'_congr (wpBranchPathFinset_nonempty hT φ uPrev b) (hbranch_eq b)
        (fun _ _ ↦ rfl), Finset.sup'_singleton, arikanPathScore_castHorizon_symm hhor]
    rw [hsup 0, hsup 1, add_zero]; exact arikanPathScore_snoc_sub t φ.1 vInit c llr
  exact ⟨v0, hv0_eq, hbranch_eq, hllr_eq⟩

/-- **Unit-column empty-window specialization**: when `K` is invertible, $h_\psi < \phi$ for all
$\psi < \phi$, and column $\phi$ of `transitionMatrix K` is the unit vector $e_\phi$ (i.e.,
$u_\phi = v_\phi$), we have $h_\phi = \phi$, zero affine offset $c = 0$, and literal equality
$\mathbf{S}_{1,\phi} = S_t^{(\phi)}(v_{\mathrm{init}}, y)$ with sign $+1$. -/
theorem windowApproxBitLLR_eq_arikanLLR_of_unit_col {Y : Type*} {t : ℕ}
    (W : ZMod 2 → Y → ℝ) (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (hK : IsUnit K)
    (φ : Fin (2 ^ t))
    (hprev : ∀ ψ : Fin (2 ^ t), ψ.1 < φ.1 → windowHorizon (transitionMatrix K) ψ < φ.1)
    (hcol : ∀ s : Fin (2 ^ t), transitionMatrix K s φ = if s = φ then 1 else 0)
    (uPrev : Fin φ.1 → ZMod 2) (yOut : Fin (2 ^ t) → Y) :
    windowHorizon (transitionMatrix K) φ = φ.1 ∧
    ∃ v0 : Fin (windowHorizon (transitionMatrix K) φ + 1) → ZMod 2,
      wpBranchPathFinset (transitionMatrix K) φ uPrev 0 = {v0} ∧
      windowApproxBitLLR W K φ uPrev yOut =
        arikanLLR t φ.1
          (fun k ↦ v0 ⟨k.1, by
            have := le_windowHorizon (isUnit_transitionMatrix hK) φ; omega⟩)
          (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) := by
  have htauφ : tauIndex (transitionMatrix K) φ = φ.1 :=
    tauIndex_eq_of_lt (transitionMatrix K) φ φ (by rw [hcol φ]; simp)
      (fun s hs ↦ by rw [hcol s]; simp [Fin.ne_of_gt hs])
  have hhor : windowHorizon (transitionMatrix K) φ = φ.1 := by
    refine le_antisymm ?_ (htauφ ▸ tauIndex_le_windowHorizon (transitionMatrix K) φ)
    rw [windowHorizon_def]; refine Finset.sup_le fun ψ hψ ↦ ?_
    rcases Nat.lt_or_eq_of_le (Finset.mem_filter.mp hψ).2 with hlt | heq
    · exact le_of_lt (lt_of_le_of_lt (tauIndex_le_windowHorizon _ ψ) (hprev ψ hlt))
    · rw [Fin.ext heq, htauφ]
  obtain ⟨v0, hv0_sing, _, hllr⟩ :=
    windowApproxBitLLR_of_windowHorizon_eq_phase W K hK φ hhor hprev uPrev yOut
  have hv0_mem : v0 ∈ wpBranchPathFinset (transitionMatrix K) φ uPrev 0 :=
    hv0_sing ▸ Finset.mem_singleton_self v0
  have hc0 : v0 ⟨φ.1, by omega⟩ = 0 := by
    have hsum0 := ((mem_wpBranchPathFinset_iff _ φ uPrev 0 v0).mp hv0_mem).2
    let sφ : Fin (windowHorizon (transitionMatrix K) φ + 1) := ⟨φ.1, by omega⟩
    rw [Finset.sum_eq_single sφ] at hsum0
    · rw [show (⟨sφ.1, Nat.lt_of_lt_of_le sφ.2 (windowHorizon_lt (Fin.pos φ) _ φ)⟩ :
        Fin (2 ^ t)) = φ from Fin.ext rfl, hcol φ] at hsum0; simpa using hsum0
    · intro s _ hs
      have hne : (⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) _ φ)⟩ : Fin (2 ^ t)) ≠
          φ := fun heq ↦ hs (Fin.ext (by simpa [sφ] using congrArg Fin.val heq))
      rw [hcol _, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  refine ⟨hhor, v0, hv0_sing, ?_⟩; simpa [hc0] using hllr

private lemma windowApproxBitLLR_congr_transMat {Y : Type*} {t : ℕ}
    (W : ZMod 2 → Y → ℝ) {K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)} (hK : IsUnit K)
    {T0 : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)} (hT0 : IsUnit T0)
    (hT_eq : transitionMatrix K = T0) (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2)
    (yOut : Fin (2 ^ t) → Y) (llr : Fin (2 ^ t) → ℝ)
    (hllr : (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) = llr) :
    windowApproxBitLLR W K φ uPrev yOut =
      (wpBranchPathFinset T0 φ uPrev 0).sup' (wpBranchPathFinset_nonempty hT0 φ uPrev 0)
        (fun v ↦ arikanPathScore t (windowHorizon T0 φ) v llr) -
      (wpBranchPathFinset T0 φ uPrev 1).sup' (wpBranchPathFinset_nonempty hT0 φ uPrev 1)
        (fun v ↦ arikanPathScore t (windowHorizon T0 φ) v llr) := by
  subst hT_eq hllr; exact windowApproxBitLLR_eq_sub W K hK φ uPrev yOut

/-- Necessity of $h_\psi < \phi$ for all $\psi < \phi$ in the empty-window Arıkan SC reduction:
for the $4 \times 4$ binary polarization kernel $K = T_0 F_2$ swapping rows $0$ and $1$ of $F_2$,
phase $\phi = 1$ has $\mathcal{D}_1 = \emptyset$ ($h_1 = 1$) while $h_0 = 1$, yet
$\mathbf{S}_{1,1} \neq \pm S_2^{(1)}(v_{\mathrm{init}}, y)$ for every $v_{\mathrm{init}}$. -/
theorem empty_window_tail_not_arikanLLR :
    ∃ (K : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (ZMod 2))
      (W : ZMod 2 → ℝ → ℝ) (yOut : Fin (2 ^ 2) → ℝ) (uPrev : Fin 1 → ZMod 2),
      IsPolarizationKernel K ∧ (∀ k, 0 < W 0 (yOut k) ∧ 0 < W 1 (yOut k)) ∧
      minSpanDecodingWindow (transitionMatrix K) 1 = ∅ ∧
      windowHorizon (transitionMatrix K) 1 = 1 ∧ windowHorizon (transitionMatrix K) 0 = 1 ∧
      ∀ vInit : Fin 1 → ZMod 2,
        windowApproxBitLLR W K 1 uPrev yOut ≠
          arikanLLR 2 1 vInit (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) ∧
        windowApproxBitLLR W K 1 uPrev yOut ≠
          -arikanLLR 2 1 vInit (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) := by
  let T0 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (ZMod 2) :=
    Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let K : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (ZMod 2) := T0 * polarTransformMatrix 2
  have hT0_sq : T0 * T0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hT0 : IsUnit T0 := ⟨⟨T0, T0, hT0_sq, hT0_sq⟩, rfl⟩
  have hTK : T0 * K = polarTransformMatrix 2 := by
    dsimp only [K]; rw [← Matrix.mul_assoc, hT0_sq, Matrix.one_mul]
  have hK_unit : IsUnit K := hT0.mul (isUnit_polarTransformMatrix 2)
  have hK_last : ∀ j : Fin (2 ^ 2), K 3 j = 1 := fun j ↦ by
    have hrow : K 3 j = polarTransformMatrix 2 3 j := by
      dsimp only [K]; rw [Matrix.mul_apply, Finset.sum_eq_single (3 : Fin (2 ^ 2))]
      · simp [T0]
      · intro k _ hk; fin_cases k <;> simp_all [T0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hrow]
    have hF2 : ∀ (i c : Fin (2 ^ 1)) (a b : Fin 2),
        polarTransformMatrix 2 ⟨2 * i.1 + a.1, by omega⟩ ⟨2 * c.1 + b.1, by omega⟩ =
          arikanKernel i c * arikanKernel a b := fun i c a b ↦ by
      rw [polarTransformMatrix_succ_two_mul 1 i c a b, polarTransformMatrix_one_eq_arikanKernel]
    fin_cases j
    · simpa [arikanKernel_apply] using hF2 1 0 1 0
    · simpa [arikanKernel_apply] using hF2 1 0 1 1
    · simpa [arikanKernel_apply] using hF2 1 1 1 0
    · exact (hF2 1 1 1 1).trans (by simp [arikanKernel_apply])
  have hK_kern : IsPolarizationKernel K := by
    rw [isPolarizationKernel_iff]
    refine ⟨hK_unit, fun σ htri ↦ ?_⟩
    have h0 : (K.submatrix id σ) 3 0 = 0 := htri (show (0 : Fin (2 ^ 2)) < 3 by decide)
    simp only [Matrix.submatrix_apply, id_eq, hK_last (σ 0)] at h0
    exact (by decide : (1 : ZMod 2) ≠ 0) h0
  have hT_eq : transitionMatrix K = T0 := by
    rw [transitionMatrix_def, mul_inv_eq_of_mul_eq T0 K (polarTransformMatrix 2) hTK hK_unit]
  let W : ZMod 2 → ℝ → ℝ := fun c r ↦ if c = 0 then Real.exp r else 1
  let yOut : Fin (2 ^ 2) → ℝ := ![2, 5, 2, 5]
  have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
  have hy : ∀ k : Fin (2 ^ 2), 0 < W 0 (yOut k) ∧ 0 < W 1 (yOut k) := fun k ↦
    ⟨by simp [W, Real.exp_pos], by simp [W, h10]⟩
  have hllr : (fun k : Fin (2 ^ 2) ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) = yOut := by
    ext k; simp [W, h10]
  have htau0 : tauIndex T0 0 = 1 := tauIndex_eq_of_lt T0 0 1 (by decide) fun s hs ↦ by
    fin_cases s <;> dsimp at hs ⊢ <;> first | omega | decide
  have htau1 : tauIndex T0 1 = 0 := tauIndex_eq_of_lt T0 1 0 (by decide) fun s hs ↦ by
    fin_cases s <;> dsimp at hs ⊢ <;> first | omega | decide
  have hhor0 : windowHorizon T0 0 = 1 := by
    refine le_antisymm ?_ (le_of_eq_of_le htau0.symm (tauIndex_le_windowHorizon T0 0))
    rw [windowHorizon_def]; refine Finset.sup_le fun ψ hψ ↦ ?_
    have := (Finset.mem_filter.mp hψ).2
    fin_cases ψ <;> dsimp at this ⊢ <;> omega
  have hhor1 : windowHorizon T0 1 = 1 := by
    refine le_antisymm ?_ (le_of_eq_of_le hhor0.symm (windowHorizon_mono T0 (by decide)))
    rw [windowHorizon_def]; refine Finset.sup_le fun ψ hψ ↦ ?_
    have := (Finset.mem_filter.mp hψ).2
    fin_cases ψ <;> dsimp at this ⊢ <;> omega
  refine ⟨K, W, yOut, ![0], hK_kern, hy, ?_, by rw [hT_eq, hhor1], by rw [hT_eq, hhor0], ?_⟩
  · rw [minSpanDecodingWindow_eq_empty_iff (isUnit_transitionMatrix hK_unit), hT_eq, hhor1]; rfl
  · intro vInit
    have hbr : ∀ b : ZMod 2,
        wpBranchPathFinset T0 1 ![0] b = {castHorizonPath hhor1.symm ![b, 0]} := fun b ↦ by
      have hcard : (wpBranchPathFinset T0 1 ![0] b).card = 1 := by
        rw [card_wpBranchPathFinset hT0 1 ![0] b, hhor1]; decide
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
      suffices hm : castHorizonPath hhor1.symm ![b, 0] ∈ wpBranchPathFinset T0 1 ![0] b by
        rw [hw] at hm ⊢; exact congrArg (fun x ↦ ({x} : Finset _)) (Finset.mem_singleton.mp hm).symm
      rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff]; refine ⟨fun ψ hψ ↦ ?_, ?_⟩
      · obtain rfl : ψ = 0 := Fin.ext (Nat.lt_one_iff.mp hψ)
        rw [← Equiv.sum_comp (finCongr (congrArg (· + 1) hhor1)).symm, Fin.sum_univ_two]
        simp [castHorizonPath_apply, T0]
      · rw [← Equiv.sum_comp (finCongr (congrArg (· + 1) hhor1)).symm, Fin.sum_univ_two]
        simp [castHorizonPath_apply, T0]
    have hQ25 : arikanMinSumQ 2 5 = 2 := by
      rw [arikanMinSumQ_def, Real.sign_of_pos (by norm_num), Real.sign_of_pos (by norm_num),
        abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
      norm_num
    have hQ22 : arikanMinSumQ 2 2 = 2 := by
      rw [arikanMinSumQ_def, Real.sign_of_pos (by norm_num), abs_of_pos (by norm_num)]
      norm_num
    have hLeven : ∀ u : Fin 0 → ZMod 2, arikanLLR 1 0 u (evenHalf yOut) = 2 := fun u ↦ by
      rw [arikanLLR_succ_even 0 0 u _, arikanLLR_zero, arikanLLR_zero,
        evenHalf_apply, oddHalf_apply, evenHalf_apply, evenHalf_apply]
      change arikanMinSumQ (yOut 0) (yOut 2) = 2
      simpa [yOut] using hQ22
    have hLodd : ∀ u : Fin 0 → ZMod 2, arikanLLR 1 0 u (oddHalf yOut) = 5 := fun u ↦ by
      rw [arikanLLR_succ_even 0 0 u _, arikanLLR_zero, arikanLLR_zero,
        evenHalf_apply, oddHalf_apply, oddHalf_apply, oddHalf_apply]
      change arikanMinSumQ (yOut 1) (yOut 3) = 5
      rw [show yOut 1 = 5 from rfl, show yOut 3 = 5 from rfl, arikanMinSumQ_def,
        Real.sign_of_pos (by norm_num), abs_of_pos (by norm_num)]
      norm_num
    have hL0 : arikanLLR 2 0 Fin.elim0 yOut = 2 := by
      rw [arikanLLR_succ_even 1 0 Fin.elim0 yOut, hLeven, hLodd, hQ25]
    have hL1 : ∀ u : Fin 1 → ZMod 2, arikanLLR 2 1 u yOut = if u 0 = 0 then 7 else 3 := fun u ↦ by
      rw [arikanLLR_succ_odd 1 0 u yOut, hLeven, hLodd, arikanCheckNodeP_def]
      rcases zmod2_cases (u 0) with hu | hu <;> simp [hu, h10] <;> norm_num
    have hwp : windowApproxBitLLR W K 1 ![0] yOut = 2 := by
      rw [windowApproxBitLLR_congr_transMat W hK_unit hT0 hT_eq 1 ![0] yOut yOut hllr,
        Finset.sup'_congr (wpBranchPathFinset_nonempty hT0 1 ![0] 0) (hbr 0) fun _ _ ↦ rfl,
        Finset.sup'_congr (wpBranchPathFinset_nonempty hT0 1 ![0] 1) (hbr 1) fun _ _ ↦ rfl,
        Finset.sup'_singleton, Finset.sup'_singleton, arikanPathScore_castHorizon_symm hhor1,
        arikanPathScore_castHorizon_symm hhor1, arikanPathScore_succ, arikanPathScore_succ,
        arikanPathScore_zero, arikanPathScore_zero, hL0, hL1, hL1]
      simp [scPathPenalty_eq_min, h10, Fin.last]
    rw [hwp, hllr, hL1 vInit]
    rcases zmod2_cases (vInit 0) with hv | hv <;> simp [hv, h10] <;> norm_num

private lemma padWord_add {t h : ℕ} (v₁ v₂ : Fin h → ZMod 2) :
    padWord t h (v₁ + v₂) = padWord t h v₁ + padWord t h v₂ := by
  ext k; simp only [Pi.add_apply, padWord_apply]; split_ifs <;> simp

private lemma csePartialSum_add {t lay j : ℕ} (w₁ w₂ : Fin (2 ^ t) → ZMod 2)
    (β : Fin (2 ^ (t - lay))) :
    csePartialSum t lay j (w₁ + w₂) β =
      csePartialSum t lay j w₁ β + csePartialSum t lay j w₂ β := by
  ext i; rw [csePartialSum_def, csePartialSum_def, csePartialSum_def]
  have hslice : (fun k : Fin (2 ^ (t - lay)) ↦
      if hk : 2 ^ (t - lay) * i.1 + k.1 < 2 ^ t then (w₁ + w₂) ⟨_, hk⟩ else 0) =
    (fun k : Fin (2 ^ (t - lay)) ↦
      if hk : 2 ^ (t - lay) * i.1 + k.1 < 2 ^ t then w₁ ⟨_, hk⟩ else 0) +
    (fun k : Fin (2 ^ (t - lay)) ↦
      if hk : 2 ^ (t - lay) * i.1 + k.1 < 2 ^ t then w₂ ⟨_, hk⟩ else 0) := by
    ext k; simp only [Pi.add_apply]; split_ifs <;> simp
  change ((fun k : Fin (2 ^ (t - lay)) ↦
    if hk : 2 ^ (t - lay) * i.1 + k.1 < 2 ^ t then (w₁ + w₂) ⟨_, hk⟩ else 0) ᵥ*
    polarTransformMatrix (t - lay)) β = _
  rw [hslice, Matrix.add_vecMul]; rfl

private lemma vec_add_self_zmod2 {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 :=
  funext fun _ ↦ CharTwo.add_self_eq_zero _

/-- Coset-invariance of CSE pair set cardinalities: for any invertible transition matrix `T`,
phase `φ`, and layer `lay`,
`|getCSEPairs t (windowHorizon T φ) (wpCandidatePrefixes T φ uPrev) lay|` is independent of the
previous decision vector `uPrev`. -/
theorem card_getCSEPairs_wpCandidatePrefixes_eq {t : ℕ}
    {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)} (hT : IsUnit T)
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (lay : Fin (t + 1)) :
    (getCSEPairs t (windowHorizon T φ) (wpCandidatePrefixes T φ uPrev) lay).card =
      (getCSEPairs t (windowHorizon T φ) (wpCandidatePrefixes T φ 0) lay).card := by
  have hh : windowHorizon T φ ≤ 2 ^ t := le_of_lt (windowHorizon_lt (Fin.pos φ) T φ)
  obtain ⟨v₀, hv₀_br⟩ := wpBranchPathFinset_nonempty hT φ uPrev 0
  have hv₀ : v₀ ∈ wpPathFinset T φ uPrev :=
    ((mem_wpBranchPathFinset_iff T φ uPrev 0 v₀).mp hv₀_br).1
  let v₀Init : Fin (windowHorizon T φ) → ZMod 2 := fun k ↦ v₀ k.castSucc
  have hcoset : ∀ v : Fin (windowHorizon T φ + 1) → ZMod 2,
      v ∈ wpPathFinset T φ uPrev ↔ v₀ + v ∈ wpPathFinset T φ 0 := fun v ↦ by
    rw [mem_wpPathFinset_iff, mem_wpPathFinset_iff]; refine ⟨fun hv ψ hψ ↦ ?_, fun hw ψ hψ ↦ ?_⟩
    · simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [(mem_wpPathFinset_iff T φ uPrev v₀).mp hv₀ ψ hψ, hv ψ hψ,
        CharTwo.add_self_eq_zero, Pi.zero_apply]
    · have hw' := hw ψ hψ; simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib] at hw'
      rw [(mem_wpPathFinset_iff T φ uPrev v₀).mp hv₀ ψ hψ, Pi.zero_apply] at hw'
      simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] using
        congrArg (uPrev ⟨ψ.1, hψ⟩ + ·) hw'
  have hpref : ∀ wInit : Fin (windowHorizon T φ) → ZMod 2,
      wInit ∈ wpCandidatePrefixes T φ uPrev ↔
        v₀Init + wInit ∈ wpCandidatePrefixes T φ 0 := fun wInit ↦ by
    rw [mem_wpCandidatePrefixes_iff, mem_wpCandidatePrefixes_iff]
    refine ⟨fun ⟨v, hv, hv_eq⟩ ↦ ⟨v₀ + v, (hcoset v).mp hv, funext fun k ↦ by
        simp [v₀Init, ← hv_eq]⟩,
      fun ⟨w, hw, hw_eq⟩ ↦ ⟨v₀ + w, (hcoset (v₀ + w)).mpr (by
        rwa [← add_assoc, vec_add_self_zmod2, zero_add]), funext fun k ↦ by
        simpa only [v₀Init, Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] using
          congrArg (v₀ k.castSucc + ·) (congrFun hw_eq k)⟩⟩
  let off := fun β ↦ csePartialSum t lay.1 (windowHorizon T φ / 2 ^ (t - lay.1))
    (padWord t (windowHorizon T φ) v₀Init) β
  let e : CSEPair t (windowHorizon T φ) lay.1 ≃ CSEPair t (windowHorizon T φ) lay.1 :=
    { toFun := fun p ↦ ⟨off p.strideOffset + p.partialVec, p.strideOffset⟩
      invFun := fun p ↦ ⟨off p.strideOffset + p.partialVec, p.strideOffset⟩
      left_inv := fun p ↦ CSEPair.ext (funext fun i ↦ by
        dsimp; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]) rfl
      right_inv := fun p ↦ CSEPair.ext (funext fun i ↦ by
        dsimp; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]) rfl }
  have hmap : getCSEPairs t (windowHorizon T φ) (wpCandidatePrefixes T φ uPrev) lay =
      (getCSEPairs t (windowHorizon T φ) (wpCandidatePrefixes T φ 0) lay).map e.toEmbedding := by
    ext p; rw [Finset.mem_map, mem_getCSEPairs_iff hh]; constructor
    · rintro ⟨wInit, hwInit, hp⟩; refine ⟨e p, ?_, e.apply_symm_apply p⟩
      rw [mem_getCSEPairs_iff hh]; refine ⟨v₀Init + wInit, (hpref wInit).mp hwInit, ?_⟩
      dsimp [e]; rw [hp, padWord_add, csePartialSum_add]
    · rintro ⟨q, hq, rfl⟩; rw [mem_getCSEPairs_iff hh] at hq; obtain ⟨uInit, huInit, hqp⟩ := hq
      have hu2 : v₀Init + (v₀Init + uInit) = uInit := by
        rw [← add_assoc, vec_add_self_zmod2, zero_add]
      refine ⟨v₀Init + uInit, (hpref (v₀Init + uInit)).mpr (hu2.symm ▸ huInit), ?_⟩
      dsimp [e]; rw [hqp, padWord_add, csePartialSum_add]
  rw [hmap, Finset.card_map]

/-- CSE storage requirement $C_s = \sum_{\lambda = 0}^t \max_{\phi \in [2^t]}
|X_\lambda^{(h_\phi)}|$. -/
def wpMemoryCSE {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) : ℕ :=
  ∑ lay : Fin (t + 1), (Finset.univ : Finset (Fin (2 ^ t))).sup
    (fun φ ↦ (getCSEPairs t (windowHorizon T φ) (wpCandidatePrefixes T φ 0) lay).card)

/-- Definitional unfolding of `wpMemoryCSE`. -/
lemma wpMemoryCSE_def {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) :
    wpMemoryCSE T = ∑ lay : Fin (t + 1), (Finset.univ : Finset (Fin (2 ^ t))).sup
      (fun φ ↦ (getCSEPairs t (windowHorizon T φ) (wpCandidatePrefixes T φ 0) lay).card) := by
  rfl

/-- Path-score storage requirement $C_r = \max_{\phi \in [2^t]} 2^{|\mathcal{D}_\phi| + 1}$. -/
def wpMemoryPathScores {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) : ℕ :=
  (Finset.univ : Finset (Fin (2 ^ t))).sup
    (fun φ ↦ 2 ^ ((minSpanDecodingWindow T φ).card + 1))

/-- Definitional unfolding of `wpMemoryPathScores`. -/
lemma wpMemoryPathScores_def {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) :
    wpMemoryPathScores T = (Finset.univ : Finset (Fin (2 ^ t))).sup
      (fun φ ↦ 2 ^ ((minSpanDecodingWindow T φ).card + 1)) := by rfl

/-- Recursive-maximum storage requirement $C_m = \max_{\phi, q : h_\phi = \dots = h_{\phi + q}}
(2^{q + 1} - 2)$. -/
def wpMemoryRecMax {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) : ℕ :=
  (Finset.univ : Finset (Fin (2 ^ t))).sup fun φ ↦
    ((Finset.range (2 ^ t - φ.1)).filter fun q ↦
      ∃ hq : φ.1 + q < 2 ^ t, windowHorizon T ⟨φ.1 + q, hq⟩ = windowHorizon T φ).sup
      (fun q ↦ 2 ^ (q + 1) - 2)

/-- Definitional unfolding of `wpMemoryRecMax`. -/
lemma wpMemoryRecMax_def {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) :
    wpMemoryRecMax T = (Finset.univ : Finset (Fin (2 ^ t))).sup fun φ ↦
      ((Finset.range (2 ^ t - φ.1)).filter fun q ↦
        ∃ hq : φ.1 + q < 2 ^ t, windowHorizon T ⟨φ.1 + q, hq⟩ = windowHorizon T φ).sup
        (fun q ↦ 2 ^ (q + 1) - 2) := by rfl

/-- Overall LLR memory requirement $C_s + C_r + C_m$ of Algorithm 3. -/
def wpTotalMemory {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) : ℕ :=
  wpMemoryCSE T + wpMemoryPathScores T + wpMemoryRecMax T

/-- Definitional unfolding of `wpTotalMemory`. -/
lemma wpTotalMemory_def {t : ℕ} (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) :
    wpTotalMemory T = wpMemoryCSE T + wpMemoryPathScores T + wpMemoryRecMax T := by rfl

/-- Every phase's candidate path count $|\mathcal{Z}_\phi(u_0^{\phi - 1})|$ is bounded by
`wpMemoryPathScores T`. -/
theorem card_wpPathFinset_le_wpMemoryPathScores {t : ℕ}
    {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)} (hT : IsUnit T)
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) :
    (wpPathFinset T φ uPrev).card ≤ wpMemoryPathScores T := by
  rw [card_wpPathFinset hT φ uPrev, ← card_minSpanDecodingWindow hT φ, wpMemoryPathScores_def]
  exact Finset.le_sup (f := fun ψ ↦ 2 ^ ((minSpanDecodingWindow T ψ).card + 1)) (Finset.mem_univ φ)

/-- Every constant-horizon run $h_\phi = \dots = h_{\phi + q}$ requires at most `wpMemoryRecMax T`
intermediate recursive-maximum entries $2^{q + 1} - 2$, which equals $\sum_{i = 0}^{q - 1} 2^{i+1}$.
-/
theorem sum_recMax_entries_le_wpMemoryRecMax {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t))
    {q : ℕ} (hq : φ.1 + q < 2 ^ t)
    (hhor : windowHorizon T ⟨φ.1 + q, hq⟩ = windowHorizon T φ) :
    (∑ i ∈ Finset.range q, 2 ^ (i + 1)) = 2 ^ (q + 1) - 2 ∧
      2 ^ (q + 1) - 2 ≤ wpMemoryRecMax T := by
  have hsum : ∀ n : ℕ, (∑ i ∈ Finset.range n, 2 ^ (i + 1)) = 2 ^ (n + 1) - 2 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hge : 2 ≤ 2 ^ (n + 1) := by
        rw [pow_succ']; exact Nat.mul_le_mul_left 2 Nat.one_le_two_pow
      rw [pow_succ' 2 (n + 1)]; omega
  refine ⟨hsum q, ?_⟩; rw [wpMemoryRecMax_def]
  refine le_trans ?_ (Finset.le_sup (b := φ) (Finset.mem_univ φ))
  exact Finset.le_sup (f := fun r ↦ 2 ^ (r + 1) - 2)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, hhor⟩)

/-! ### 3. Exact CSE Cardinality Engines and Operation Counts -/

private lemma flipLast_mem_wpPathFinset {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (φ : Fin l) (hprev : ∀ ψ : Fin l, ψ.1 < φ.1 → windowHorizon T ψ < windowHorizon T φ)
    (uPrev : Fin φ.1 → ZMod 2) {v : Fin (windowHorizon T φ + 1) → ZMod 2}
    (hv : v ∈ wpPathFinset T φ uPrev) :
    (fun s ↦ v s + if s.1 = windowHorizon T φ then 1 else 0) ∈ wpPathFinset T φ uPrev := by
  rw [mem_wpPathFinset_iff] at hv ⊢
  intro ψ hψ; rw [← hv ψ hψ]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp s.2) with hs_lt | hs_eq
  · simp [ne_of_lt hs_lt]
  · have hT0 : T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ ψ = 0 :=
      matrix_apply_eq_zero_of_windowHorizon_lt T (by dsimp; rw [hs_eq]; exact hprev ψ hψ)
    rw [hT0, mul_zero, mul_zero]

/-- When $h_\psi < h_\phi$ for all $\psi < \phi$ (i.e., column $\tau_\phi$ first reaches $h_\phi$),
flipping $v_{h_\phi}$ preserves $\mathcal{Z}_\phi$, so `|wpCandidatePrefixes T φ uPrev| =
2^{h_\phi - \phi}`. -/
theorem card_wpCandidatePrefixes_of_lt_horizon {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin l)
    (hprev : ∀ ψ : Fin l, ψ.1 < φ.1 → windowHorizon T ψ < windowHorizon T φ)
    (uPrev : Fin φ.1 → ZMod 2) :
    (wpCandidatePrefixes T φ uPrev).card = 2 ^ (windowHorizon T φ - φ.1) := by
  have hfiber : ∀ wInit ∈ wpCandidatePrefixes T φ uPrev,
      {v ∈ wpPathFinset T φ uPrev | (fun k : Fin (windowHorizon T φ) ↦ v k.castSucc) = wInit} =
      ({(fun s ↦ if hs : s.1 < windowHorizon T φ then wInit ⟨s.1, hs⟩ else 0),
        (fun s ↦ if hs : s.1 < windowHorizon T φ then wInit ⟨s.1, hs⟩ else 1)} :
        Finset (Fin (windowHorizon T φ + 1) → ZMod 2)) := by
    intro wInit hwInit
    obtain ⟨v, hv, rfl⟩ := (mem_wpCandidatePrefixes_iff T φ uPrev wInit).mp hwInit
    let mkV (b : ZMod 2) : Fin (windowHorizon T φ + 1) → ZMod 2 :=
      fun s ↦ if hs : s.1 < windowHorizon T φ then v ⟨s.1, Nat.lt_succ_of_lt hs⟩ else b
    have hmem : ∀ b : ZMod 2, mkV b ∈ wpPathFinset T φ uPrev := fun b ↦ by
      have hEq : (if v (Fin.last (windowHorizon T φ)) = b then v else
          fun s ↦ v s + if s.1 = windowHorizon T φ then 1 else 0) = mkV b := by
        ext s; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp s.2) with hs | hs
        · split_ifs <;> simp [mkV, hs, ne_of_lt hs]
        · obtain rfl : s = Fin.last (windowHorizon T φ) := Fin.ext hs
          have hmk : mkV b (Fin.last (windowHorizon T φ)) = b := by simp [mkV]
          rw [hmk]; split_ifs with hvb
          · exact hvb
          · simp only [Fin.val_last, ↓reduceIte]
            rcases zmod2_cases (v (Fin.last (windowHorizon T φ))) with hv0 | hv0 <;>
              rcases zmod2_cases b with rfl | rfl <;>
              (rw [hv0] at hvb ⊢; first | exact absurd rfl hvb | decide)
      rw [← hEq]; split_ifs
      · exact hv
      · exact flipLast_mem_wpPathFinset φ hprev uPrev hv
    ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨_, hweq⟩
      have hsub : ∀ s : Fin (windowHorizon T φ + 1),
          (hs : s.1 < windowHorizon T φ) → w s = v ⟨s.1, Nat.lt_succ_of_lt hs⟩ := fun s hs ↦
        congrFun hweq ⟨s.1, hs⟩
      rcases zmod2_cases (w (Fin.last (windowHorizon T φ))) with hw0 | hw1
      · left; ext s; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp s.2) with hs | hs
        · simp [hs, hsub s hs]
        · obtain rfl : s = Fin.last (windowHorizon T φ) := Fin.ext hs; simpa using hw0
      · right; ext s; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp s.2) with hs | hs
        · simp [hs, hsub s hs]
        · obtain rfl : s = Fin.last (windowHorizon T φ) := Fin.ext hs; simpa using hw1
    · rintro (rfl | rfl)
      · exact ⟨hmem 0, funext fun k ↦ by simp [k.2]⟩
      · exact ⟨hmem 1, funext fun k ↦ by simp [k.2]⟩
  have hsum : (wpPathFinset T φ uPrev).card = ∑ _wInit ∈ wpCandidatePrefixes T φ uPrev, 2 := by
    rw [wpCandidatePrefixes_def, Finset.card_eq_sum_card_fiberwise
      (f := fun (v : Fin (windowHorizon T φ + 1) → ZMod 2) (k : Fin (windowHorizon T φ)) ↦
        v k.castSucc) (fun v hv ↦ Finset.mem_image_of_mem _ hv)]
    refine Finset.sum_congr rfl fun wInit hwInit ↦ ?_
    rw [hfiber wInit ((wpCandidatePrefixes_def T φ uPrev).symm ▸ hwInit), Finset.card_pair]
    intro heq
    have h01 : (0 : ZMod 2) = 1 := by
      have h := congrFun heq (Fin.last (windowHorizon T φ))
      simp at h
    exact absurd h01 (by decide)
  rw [Finset.sum_const, smul_eq_mul, card_wpPathFinset hT φ uPrev, pow_succ] at hsum
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hsum.symm

/-- Top-layer CSE cardinality `|X_t^{(h_\phi)}| = 2^{h_\phi - \phi}` when $h_\psi < h_\phi$ for all
$\psi < \phi$. -/
theorem card_getCSEPairs_top_of_lt_horizon {t : ℕ}
    {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)} (hT : IsUnit T) (φ : Fin (2 ^ t))
    (hprev : ∀ ψ : Fin (2 ^ t), ψ.1 < φ.1 → windowHorizon T ψ < windowHorizon T φ)
    (uPrev : Fin φ.1 → ZMod 2) :
    (getCSEPairs t (windowHorizon T φ) (wpCandidatePrefixes T φ uPrev)
      ⟨t, Nat.lt_succ_self t⟩).card = 2 ^ (windowHorizon T φ - φ.1) := by
  rw [getCSEPairs_top, Finset.card_image_of_injective,
    card_wpCandidatePrefixes_of_lt_horizon hT φ hprev uPrev]
  intro v₁ v₂ hv; ext k
  exact congrFun (congrArg CSEPair.partialVec hv)
    ⟨k.1, by rw [Nat.sub_self, pow_zero, Nat.div_one]; exact k.2⟩

/-- Exact CSE cardinality on free-suffix subspaces: when `a ≤ h ≤ 2 ^ t` and
`Zhat = {v : Fin h → ZMod 2 | ∀ k < a, v k = 0}`, every layer `lay : Fin (t + 1)` with block size
$M = 2^{t - \ell}$ satisfies `|getCSEPairs t h Zhat lay| = 2 ^ (h / M - a / M) * M`. -/
theorem card_getCSEPairs_freeSuffix (t h a : ℕ) (ha : a ≤ h) (hh : h ≤ 2 ^ t)
    (lay : Fin (t + 1)) :
    let Zhat : Finset (Fin h → ZMod 2) :=
      Finset.univ.filter fun v ↦ ∀ k : Fin h, k.1 < a → v k = 0
    let M := 2 ^ (t - lay.1)
    (getCSEPairs t h Zhat lay).card = 2 ^ (h / M - a / M) * M := by
  intro Zhat M
  have hlay : lay.1 ≤ t := Nat.lt_succ_iff.mp lay.isLt
  have hM_pos : 0 < M := Nat.one_le_two_pow
  let J := h / M
  have hJ : J ≤ 2 ^ lay.1 := by
    refine Nat.le_of_mul_le_mul_left ?_ hM_pos
    calc M * J ≤ h := Nat.mul_div_le h M
      _ ≤ 2 ^ t := hh
      _ = M * 2 ^ lay.1 := by dsimp [M]; rw [← pow_add, Nat.sub_add_cancel hlay]
  let S : Finset (CSEPair t h lay.1) :=
    Finset.univ.filter fun p ↦ ∀ i : Fin J, i.1 < a / M → p.partialVec i = 0
  have hsub_hM : M * J ≤ h := Nat.mul_div_le h M
  have heq : getCSEPairs t h Zhat lay = S := by
    ext p; rw [mem_getCSEPairs_iff hh Zhat lay p, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]; constructor
    · rintro ⟨v, hv, hp⟩ i hi
      have hv_zero := (Finset.mem_filter.mp hv).2
      rw [hp]; change csePartialSum t lay.1 J (padWord t h v) p.strideOffset i = 0
      rw [csePartialSum_apply hlay hJ, Matrix.vecMul, dotProduct]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk_lt : M * i.1 + k.1 < a := by
        have hk := k.isLt; have h1 : M * (i.1 + 1) ≤ M * (a / M) := Nat.mul_le_mul_left M hi
        have h2 : M * (a / M) ≤ a := Nat.mul_div_le a M; rw [Nat.mul_add, mul_one] at h1; omega
      have hk_h : M * i.1 + k.1 < h := lt_of_lt_of_le hk_lt ha
      have hpad : padWord t h v ⟨M * i.1 + k.1, lt_of_lt_of_le hk_h hh⟩ = 0 := by
        rw [padWord_apply]; simp only [hk_h, ↓reduceDIte]; exact hv_zero _ hk_lt
      rw [hpad, zero_mul]
    · intro hp
      let v : Fin h → ZMod 2 := fun k ↦
        if hk : k.1 < M * J then
          let i := k.1 / M; let r := k.1 % M
          if a / M < i ∨ (i = a / M ∧ a % M = 0) then
            p.partialVec ⟨i, Nat.div_lt_of_lt_mul hk⟩ *
              polarTransformMatrix (t - lay.1) p.strideOffset ⟨r, Nat.mod_lt _ hM_pos⟩
          else if i = a / M ∧ r = M - 1 then p.partialVec ⟨i, Nat.div_lt_of_lt_mul hk⟩ else 0
        else 0
      have hv : v ∈ Zhat := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ v, fun k hk ↦ ?_⟩
        have hk_div : k.1 = M * (k.1 / M) + k.1 % M := (Nat.div_add_mod k.1 M).symm
        have ha_div : a = M * (a / M) + a % M := (Nat.div_add_mod a M).symm
        have hmod_lt : a % M < M := Nat.mod_lt a hM_pos
        dsimp [v]; split_ifs with hMJ hge hi_last
        · exfalso; rcases hge with hlt | ⟨heq, hmod⟩
          · have h1 : M * (a / M + 1) ≤ M * (k.1 / M) := Nat.mul_le_mul_left M hlt
            rw [Nat.mul_add, mul_one] at h1; omega
          · rw [← heq, hmod] at ha_div; omega
        · exfalso; rw [hi_last.1, hi_last.2] at hk_div; omega
        · rfl
        · rfl
      refine ⟨v, hv, funext fun i ↦ ?_⟩
      change p.partialVec i = csePartialSum t lay.1 J (padWord t h v) p.strideOffset i
      rw [csePartialSum_apply hlay hJ]
      have hi_lt : i.1 < J := i.isLt
      have hdiv_mod : ∀ k : Fin M, (M * i.1 + k.1) / M = i.1 ∧ (M * i.1 + k.1) % M = k.1 :=
        fun k ↦ ⟨by rw [Nat.mul_add_div hM_pos, Nat.div_eq_of_lt k.isLt, add_zero],
          by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]⟩
      have hlt_MJ : ∀ k : Fin M, M * i.1 + k.1 < M * J := fun k ↦ by
        have hk := k.isLt; have h1 : M * (i.1 + 1) ≤ M * J := Nat.mul_le_mul_left M hi_lt
        rw [Nat.mul_add, mul_one] at h1; omega
      have hpad_eq : ∀ k : Fin M,
          padWord t h v ⟨M * i.1 + k.1, lt_of_lt_of_le (hlt_MJ k) (le_trans hsub_hM hh)⟩ =
          v ⟨M * i.1 + k.1, lt_of_lt_of_le (hlt_MJ k) hsub_hM⟩ := fun k ↦ by
        rw [padWord_apply]
        simp only [lt_of_lt_of_le (hlt_MJ k) hsub_hM, ↓reduceDIte]
      change p.partialVec i = ∑ k : Fin M,
        padWord t h v ⟨M * i.1 + k.1, _⟩ * polarTransformMatrix (t - lay.1) k p.strideOffset
      simp_rw [hpad_eq]
      by_cases hi_lt_aM : i.1 < a / M
      · rw [hp i hi_lt_aM]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
        have ⟨hd, hm⟩ := hdiv_mod k
        have h1 : ¬ (a / M < i.1 ∨ (i.1 = a / M ∧ a % M = 0)) := by omega
        have h2 : ¬ (i.1 = a / M ∧ k.1 = M - 1) := by omega
        simp only [v, hlt_MJ k, ↓reduceDIte, hd, hm, h1, ↓reduceIte, h2, zero_mul]
      · by_cases hi_case : a / M < i.1 ∨ (i.1 = a / M ∧ a % M = 0)
        · have hslice : ∀ k : Fin M,
              v ⟨M * i.1 + k.1, lt_of_lt_of_le (hlt_MJ k) hsub_hM⟩ =
                p.partialVec i * polarTransformMatrix (t - lay.1) p.strideOffset k := fun k ↦ by
            have ⟨hd, hm⟩ := hdiv_mod k
            have hc : a / M < (M * i.1 + k.1) / M ∨
                ((M * i.1 + k.1) / M = a / M ∧ a % M = 0) := by rwa [hd]
            simp only [v, hlt_MJ k, ↓reduceDIte, hc, ↓reduceIte]
            congr 2
            · exact Fin.ext hd
            · exact Fin.ext hm
          simp_rw [hslice, mul_assoc, ← Finset.mul_sum]
          have hmul1 : (∑ k : Fin M, polarTransformMatrix (t - lay.1) p.strideOffset k *
              polarTransformMatrix (t - lay.1) k p.strideOffset) = 1 := by
            change (polarTransformMatrix (t - lay.1) * polarTransformMatrix (t - lay.1))
              p.strideOffset p.strideOffset = 1
            rw [polarTransformMatrix_mul_self, Matrix.one_apply_eq]
          rw [hmul1, mul_one]
        · have hi_eq : i.1 = a / M := by omega
          have hnot : ∀ k : Fin M, ¬ (a / M < (M * i.1 + k.1) / M ∨
              ((M * i.1 + k.1) / M = a / M ∧ a % M = 0)) := fun k ↦ by
            rw [(hdiv_mod k).1]; exact hi_case
          let kLast : Fin M := ⟨M - 1, Nat.sub_lt hM_pos Nat.one_pos⟩
          rw [Finset.sum_eq_single kLast]
          · have ⟨hd, hm⟩ := hdiv_mod kLast
            have hcond : (M * i.1 + kLast.1) / M = a / M ∧ (M * i.1 + kLast.1) % M = M - 1 :=
              ⟨hd.trans hi_eq, hm⟩
            have hv_last : v ⟨M * i.1 + kLast.1, lt_of_lt_of_le (hlt_MJ kLast) hsub_hM⟩ =
                p.partialVec i := by
              have hnot' := hnot kLast
              have hi_fin : (⟨(M * i.1 + kLast.1) / M,
                  Nat.div_lt_of_lt_mul (hlt_MJ kLast)⟩ : Fin J) = i := Fin.ext hd
              simp only [v, hlt_MJ kLast, ↓reduceDIte, hnot', ↓reduceIte]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
              exact congrArg p.partialVec hi_fin
            have hlast := congrFun (polarTransformRow_last (t - lay.1)) p.strideOffset
            rw [polarTransformRow_apply] at hlast
            have hkLast : kLast =
                ⟨2 ^ (t - lay.1) - 1, Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos⟩ := rfl
            rw [hv_last, hkLast, hlast, mul_one]
          · intro k _ hk_ne
            have ⟨hd, hm⟩ := hdiv_mod k
            have hk_not : ¬ ((M * i.1 + k.1) / M = a / M ∧ (M * i.1 + k.1) % M = M - 1) := by
              rw [hd, hm]; intro ⟨_, hkm⟩; apply hk_ne; ext; exact hkm
            simp only [v, hlt_MJ k, ↓reduceDIte, hnot k, ↓reduceIte, hk_not, zero_mul]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [heq, ← Fintype.card_coe]
  have haJ : a / M ≤ J := Nat.div_le_div_right ha
  let e : {p : CSEPair t h lay.1 // p ∈ S} ≃ (Fin (J - a / M) → ZMod 2) × Fin M :=
    { toFun := fun p ↦ (fun j ↦ p.1.partialVec ⟨a / M + j.1, by
        change a / M + j.1 < J; have hj := j.isLt; omega⟩, p.1.strideOffset)
      invFun := fun q ↦
        ⟨⟨fun i ↦ if hi : i.1 < a / M then 0 else q.1 ⟨i.1 - a / M, by
            have hi' : i.1 < J := i.isLt; omega⟩,
          q.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [hi]⟩⟩
      left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext <| CSEPair.ext (funext fun i ↦ by
        have hp' := (Finset.mem_filter.mp hp).2
        by_cases hi : i.1 < a / M
        · simp [hi, hp' i hi]
        · simp only [hi, ↓reduceDIte]; congr 1; ext; dsimp; omega) rfl
      right_inv := fun ⟨f, β⟩ ↦ Prod.ext (funext fun j ↦ by
        have hnot : ¬ (a / M + j.1 < a / M) := by omega
        simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega) rfl }
  exact (Fintype.card_congr e).trans (by simp [Fintype.card_pi, ZMod.card, M, J])

/-- Arithmetic operation counts `(additions, comparisons)` for window-processing and Arıkan SC
decoding phases. -/
@[ext]
structure OpCount where
  /-- Number of real additions or subtractions. -/
  adds : ℕ
  /-- Number of real comparisons (`min`, `max`, `abs`, or sign checks). -/
  comps : ℕ
  deriving DecidableEq, Repr

/-- Total arithmetic operations `adds + comps`. -/
def OpCount.total (c : OpCount) : ℕ := c.adds + c.comps

/-- Definitional unfolding of `OpCount.total`. -/
lemma OpCount.total_def (c : OpCount) : c.total = c.adds + c.comps := by rfl

instance instZeroOpCount : Zero OpCount := ⟨⟨0, 0⟩⟩
instance instAddOpCount : Add OpCount := ⟨fun a b ↦ ⟨a.adds + b.adds, a.comps + b.comps⟩⟩
instance instAddCommMonoidOpCount : AddCommMonoid OpCount where
  add := (· + ·)
  zero := 0
  add_assoc a b c := by ext <;> exact Nat.add_assoc _ _ _
  zero_add a := by ext <;> exact Nat.zero_add _
  add_zero a := by ext <;> exact Nat.add_zero _
  add_comm a b := by ext <;> exact Nat.add_comm _ _
  nsmul := nsmulRec

/-- Addition counts of a sum of `OpCount`s. -/
@[simp] lemma OpCount.add_adds (a b : OpCount) : (a + b).adds = a.adds + b.adds := rfl

/-- Comparison counts of a sum of `OpCount`s. -/
@[simp] lemma OpCount.add_comps (a b : OpCount) : (a + b).comps = a.comps + b.comps := rfl

/-- Standard Arıkan successive-cancellation operation count at length $2^t$ and phase $\phi$
(with reuse across phases): at $\phi = 0$, $2^t - 1$ comparisons (`min` nodes); at $\phi > 0$ with
$s = \psi(\phi)$, $2^s$ additions and $2^s - 1$ comparisons. -/
def arikanSCOpCount (t φ : ℕ) : OpCount :=
  if φ = 0 then ⟨0, 2 ^ t - 1⟩
  else let s := twoAdicVal φ; ⟨2 ^ s, 2 ^ s - 1⟩

/-- Definitional unfolding of `arikanSCOpCount`. -/
lemma arikanSCOpCount_def (t φ : ℕ) :
    arikanSCOpCount t φ =
      if φ = 0 then ⟨0, 2 ^ t - 1⟩
      else ⟨2 ^ twoAdicVal φ, 2 ^ twoAdicVal φ - 1⟩ := by rfl

/-- Closed-form total operations `2^{s + 1} - 1` (or `2^t - 1` at $\phi = 0$) of `arikanSCOpCount`.
-/
theorem arikanSCOpCount_total (t φ : ℕ) :
    (arikanSCOpCount t φ).total =
      if φ = 0 then 2 ^ t - 1 else 2 ^ (twoAdicVal φ + 1) - 1 := by
  rw [OpCount.total_def, arikanSCOpCount_def]; split_ifs
  · simp
  · dsimp only; have hpos : 1 ≤ 2 ^ twoAdicVal φ := Nat.one_le_two_pow; rw [pow_succ]; omega

end Papers.arxiv_2010_07884

end
