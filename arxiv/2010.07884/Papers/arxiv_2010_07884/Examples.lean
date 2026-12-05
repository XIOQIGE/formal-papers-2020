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
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2010_07884.Kernels
public import Papers.arxiv_2010_07884.CommonSubexpressions
public import Papers.arxiv_2010_07884.Improvements

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples of Window Processing (Sections III–V & Figure 2)

Formalization of all five worked examples and Figure 2 of Grigorii Trofimiuk and Peter Trifonov,
*"Window Processing of Binary Polarization Kernels"* (`arXiv:2010.07884v2`), under standard Lean
axioms.

## Main declarations

1. **Example 1 — Probability-domain window processing for $K'_{16}$ at phase $\phi = 6$**:
   `kernel16Prime_example_phase6_horizon`, `kernel16Prime_example_phase6_window`,
   `kernel16Prime_example_phase6_path`, `kernel16Prime_example_phase6_branch`,
   `kernel16Prime_example_phase6_card`, `kernel16Prime_example_phase6_v9_typo_counterexample`,
   and `kernel16Prime_example_phase6_theoremWindow`.
2. **Example 2 & Figure 2 — CSE identification for $K_{16}$ at phase $\phi = 5, h_5 = 8$**:
   `kernel16_example_zhat58`, `kernel16_example_zhat58_eq_wpPathFinset_prefix`,
   `kernel16_example_fig2_layers`, and `kernel16_example_phase5_cse_cards`.
3. **Example 3 — Cross-phase CSE reuse for $K'_{16}$ at phase $\phi = 5, h_5 = 9$**:
   `kernel16Prime_example_phase5_reuse_spec`, `kernel16Prime_example_phase5_zhat_eq`,
   `kernel16Prime_example_phase5_cse_eq`, and `kernel16Prime_example_phase5_layer4_eval`.
4. **Example 4 — Outer-block score, Reed–Muller coset & FHT for $K'_{16}$ at phase $\phi = 4$**:
   `kernel16Prime_example_phase4_windows`, `kernel16Prime_example_phase4_score_decomp`,
   `kernel16Prime_example_phase4_cseLLR_eq`, `kernel16Prime_example_rmCoset_eq_span`,
   `example_fht_abs_sum_cancel_fixed_prefix`, `kernel16_example_phase5_fht_abs_sum_const`, and
   `kernel16Prime_example_phase4_abs_sum_counterexample`.
5. **Example 5 — Recursive maximum computation for $K_{16}$ at phases $7$–$10$**:
   `kernel16_example_recMax_windows`, `kernel16_example_recMax_transitions`,
   `kernel16_example_recMax_base_and_step`, and `kernel16_example_recMax_llrs`.

## Source correspondence

In `arXiv:2010.07884v2`:
- Section III-B (Eq. (15)): Example 1.
- Section IV-C: Example 2 and Figure 2.
- Section IV-D: Example 3.
- Section V-A (Eqs. (21)--(23)): Example 4.
- Section V-B (Eqs. (24)--(25)): Example 5.

## Formalization notes

1. In Example 1 (Section III-B, Eq. (15)), the parametrization of $\mathcal{Z}_6^{(u_6)}$ for
   $K'_{16}$ writes $v_9 = u_6 \oplus v_5$ instead of $v_9 = u_5 \oplus v_6$ (from
   $u_5 = v_6 \oplus v_9$ in Table I) and writes $|\mathcal{Z}_6| = 16$ instead of
   $|\mathcal{Z}_6^{(u_6)}| = 16$ and $|\mathcal{Z}_6| = 32$
   (`kernel16Prime_example_phase6_v9_typo_counterexample`).
2. In Example 4 (Section V-A, Eqs. (17) and (23)), the prose states that
   $\sum_{\beta=0}^3 |S_2^{(1)}[\beta]|$ is constant across $\mathcal{Z}_4$ and cancels in
   $\mathbf{S}_{1,4}$. This cancellation holds whenever the 4-bit prefix $v_0^3$ is fixed across
   the candidate set (`example_fht_abs_sum_cancel_fixed_prefix` and
   `kernel16_example_phase5_fht_abs_sum_const`), whereas for $K'_{16}$ at phase $4$
   ($\mathcal{D}_4 = \{3, 5, 6, 7\}$) varying $v_3 \in \{0, 1\}$ changes
   $\sum_{\beta=0}^3 |S_2^{(1)}[\beta]|$ (`5` vs `1`) and omitting
   $-\frac{1}{2}\sum_{\beta=0}^3 |S_2^{(1)}[\beta]|$ alters $\mathbf{S}_{1,4}$ from `-4` to `-5`
   (`kernel16Prime_example_phase4_abs_sum_counterexample`).
-/

public section

open scoped BigOperators Matrix
open Finset Matrix InformationTheory

namespace Papers.arxiv_2010_07884

/-! ### Private Helpers -/

private lemma transitionMatrix_kernel16Prime :
    transitionMatrix (t := 4) kernel16Prime = transMat16Prime := by
  rw [transitionMatrix_def, polarTransformMatrix_four_mul_kernel16Prime_inv]

private lemma transitionMatrix_kernel16 :
    transitionMatrix (t := 4) kernel16 = transMat16 := by
  rw [transitionMatrix_def, polarTransformMatrix_four_mul_kernel16_inv]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma snoc_castSucc_const {n : ℕ} {α : Type*} (p : Fin n → α) (x : α) (i : Fin n) :
    (Fin.snoc p x : Fin (n + 1) → α) i.castSucc = p i :=
  @Fin.snoc_castSucc n (fun _ ↦ α) x p i

private lemma snoc_last_const {n : ℕ} {α : Type*} (p : Fin n → α) (x : α) :
    (Fin.snoc p x : Fin (n + 1) → α) (Fin.last n) = x :=
  @Fin.snoc_last n (fun _ ↦ α) x p

private def vec4 {α : Type*} (x0 x1 x2 x3 : α) (j : Fin 4) : α :=
  match j.1 with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

private lemma polarTransformMatrix_two_rows :
    polarTransformMatrix 2 0 = vec4 1 0 0 0 ∧ polarTransformMatrix 2 1 = vec4 1 1 0 0 ∧
    polarTransformMatrix 2 2 = vec4 1 0 1 0 ∧ polarTransformMatrix 2 3 = vec4 1 1 1 1 := by
  have hF2 : ∀ i j : Fin 4, polarTransformMatrix 2 i j =
      arikanKernel ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ *
        arikanKernel ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩ := fun i j ↦ by
    have hi : i = ⟨2 * (⟨i.1 / 2, by omega⟩ : Fin (2 ^ 1)).1 +
        (⟨i.1 % 2, by omega⟩ : Fin 2).1, by omega⟩ := Fin.ext (by simp; omega)
    have hj : j = ⟨2 * (⟨j.1 / 2, by omega⟩ : Fin (2 ^ 1)).1 +
        (⟨j.1 % 2, by omega⟩ : Fin 2).1, by omega⟩ := Fin.ext (by simp; omega)
    conv_lhs => rw [hi, hj, polarTransformMatrix_succ_two_mul 1,
      polarTransformMatrix_one_eq_arikanKernel]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext c; rw [hF2]; fin_cases c <;>
    simp only [arikanKernel_apply] <;> decide)

private def vec8 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) (j : Fin 8) : α :=
  match j.1 with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7

private def vec9 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) (j : Fin 9) : α :=
  match j.1 with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | _ => x8

private def vec11 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : α) (j : Fin 11) : α :=
  match j.1 with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5
  | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9 | _ => x10

private def padTo16 {m : ℕ} (p : Fin m → ZMod 2) (s : Fin 16) : ZMod 2 :=
  if hs : s.1 < m then p ⟨s.1, hs⟩ else 0

private lemma padTo16_of_lt {m : ℕ} (p : Fin m → ZMod 2) (s : Fin 16) (hs : s.1 < m) :
    padTo16 p s = p ⟨s.1, hs⟩ := by simp [padTo16, hs]

private lemma padWord_of_lt {t h : ℕ} (v : Fin h → ZMod 2) (k : Fin (2 ^ t)) (hk : k.1 < h) :
    padWord t h v k = v ⟨k.1, hk⟩ := by
  change (if h' : k.1 < h then v ⟨k.1, h'⟩ else 0) = v ⟨k.1, hk⟩; split_ifs; rfl

private lemma vec16_intCast (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ) :
    (fun k : Fin 16 ↦
      ((vec16 (α := ℤ) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 k : ℤ) : ℝ)) =
    vec16 (a0 : ℝ) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 := by
  ext k; fin_cases k <;> rfl

private lemma twoAdicVal_nine : twoAdicVal 9 = 0 := by
  by_contra hne
  exact absurd (dvd_trans (Nat.pow_dvd_pow 2 (Nat.pos_of_ne_zero hne))
    (two_pow_twoAdicVal_dvd 9)) (by decide)

private lemma matrix_apply_eq_zero_of_tau_lt (T : Matrix (Fin 16) (Fin 16) (ZMod 2))
    (ψ s : Fin 16) (hs : tauIndex T ψ < s.1) : T s ψ = 0 := by
  by_contra hne
  have hle : s.1 ≤ tauIndex T ψ := by
    rw [tauIndex_def]
    exact Finset.le_sup (f := Fin.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩)
  omega

private lemma sum_windowHorizon_eq_vecMul_padTo16 (T : Matrix (Fin 16) (Fin 16) (ZMod 2))
    (φ : Fin 16) {m : ℕ} (hh : windowHorizon T φ = m)
    (v : Fin (windowHorizon T φ + 1) → ZMod 2) {ψ : Fin 16} (hψ : ψ.1 ≤ φ.1) :
    (∑ s : Fin (windowHorizon T φ + 1),
      v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (by decide) T φ)⟩ ψ) =
    (padTo16 (castHorizonPath hh v) ᵥ* T) ψ := by
  have htau : tauIndex T ψ ≤ m :=
    hh ▸ le_trans (tauIndex_le_windowHorizon T ψ) (windowHorizon_mono T hψ)
  have hm_lt : m < 16 := hh ▸ windowHorizon_lt (by decide) T φ
  let p := castHorizonPath hh v
  have hcast_sum : (∑ s : Fin (windowHorizon T φ + 1),
      v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (by decide) T φ)⟩ ψ) =
      ∑ s : Fin (m + 1), p s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 hm_lt⟩ ψ := by
    let e : Fin (windowHorizon T φ + 1) ≃ Fin (m + 1) := finCongr (congrArg (· + 1) hh)
    rw [← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [p, castHorizonPath_apply]; rfl
  rw [hcast_sum, Matrix.vecMul_eq_sum, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  let f : Fin (m + 1) → Fin 16 := fun s ↦ ⟨s.1, Nat.lt_of_lt_of_le s.2 hm_lt⟩
  rw [← Finset.sum_congr rfl (fun s _ ↦ by rw [padTo16_of_lt p (f s) s.2] :
      ∀ s ∈ Finset.univ, padTo16 p (f s) * T (f s) ψ = p s * T (f s) ψ),
    ← Finset.sum_image (f := fun s : Fin 16 ↦ padTo16 p s * T s ψ) (g := f)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) h))]
  refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
  have hnot : ¬ s.1 < m + 1 := fun hlt ↦
    hs (Finset.mem_image.mpr ⟨⟨s.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [matrix_apply_eq_zero_of_tau_lt T ψ s (by omega), mul_zero]

private lemma card_fin_fun_zmod2 (n : ℕ) :
    (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private def csePairEquiv (t h lay : ℕ) :
    CSEPair t h lay ≃ (Fin (h / 2 ^ (t - lay)) → ZMod 2) × Fin (2 ^ (t - lay)) where
  toFun p := (p.partialVec, p.strideOffset)
  invFun q := ⟨q.1, q.2⟩
  left_inv p := by cases p; rfl
  right_inv q := by cases q; rfl

private lemma card_univ_csePair (t h lay : ℕ) :
    (Finset.univ : Finset (CSEPair t h lay)).card =
      2 ^ (h / 2 ^ (t - lay)) * 2 ^ (t - lay) := by
  rw [Finset.card_univ, Fintype.card_congr (csePairEquiv t h lay),
    Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]

private lemma arikanPathScore_castHorizon {t h₁ h₂ : ℕ} (hh : h₁ = h₂)
    (v : Fin (h₁ + 1) → ZMod 2) (llr : Fin (2 ^ t) → ℝ) :
    arikanPathScore t h₁ v llr = arikanPathScore t h₂ (castHorizonPath hh v) llr := by
  subst hh
  exact congrArg (fun w ↦ arikanPathScore t h₁ w llr)
    (funext fun s ↦ (castHorizonPath_apply rfl v s).symm)

private lemma polarPrefixWeight_castHorizon {Y : Type*} {n h₁ h₂ : ℕ}
    (W : ZMod 2 → Y → ℝ) (G : Matrix (Fin n) (Fin n) (ZMod 2)) (hh : h₁ = h₂)
    (v : Fin (h₁ + 1) → ZMod 2) (yOut : Fin n → Y) :
    polarPrefixWeight W G h₁ v yOut =
      polarPrefixWeight W G h₂ (castHorizonPath hh v) yOut := by
  subst hh
  exact congrArg (fun w ↦ polarPrefixWeight W G h₁ w yOut)
    (funext fun s ↦ (castHorizonPath_apply rfl v s).symm)

/-! ### 1. Example 1: Window Processing of $K'_{16}$ at Phase $\phi = 6$ -/

/-- Decoding horizon $h_6 = 10$ for $K'_{16}$ at external phase $\phi = 6$. -/
theorem kernel16Prime_example_phase6_horizon :
    windowHorizon transMat16Prime 6 = 10 :=
  congrArg (fun p ↦ p.2.1) (kernel16Prime_table_spec 6)

/-- Decoding window $\mathcal{D}_6 = \{3, 5, 6, 7\}$ of cardinality $4$ for $K'_{16}$ at phase
$\phi = 6$. -/
theorem kernel16Prime_example_phase6_window :
    decodingWindow transMat16Prime 6 = {3, 5, 6, 7} ∧
      (decodingWindow transMat16Prime 6).card = 4 := by
  have h : decodingWindow transMat16Prime 6 = {3, 5, 6, 7} :=
    congrArg (fun p ↦ p.2.2) (kernel16Prime_table_spec 6)
  exact ⟨h, by rw [h]; decide⟩

/-- Explicit 11-bit Arıkan prefix path in $\mathcal{Z}_6^{(b)}$ for $K'_{16}$ parameterized by the
four free decoding-window bits $w = (v_3, v_5, v_6, v_7) \in \mathbb{F}_2^4$, with repaired
coordinate $v_9 = u_5 + v_6$ and $v_{10} = v_5 + v_6 + b$. -/
def kernel16Prime_example_phase6_path (uPrev : Fin 6 → ZMod 2) (b : ZMod 2)
    (w : Fin 4 → ZMod 2) : Fin 11 → ZMod 2 :=
  vec11 (uPrev 0) (uPrev 1) (uPrev 2) (w 0) (uPrev 3) (w 1) (w 2) (w 3)
    (uPrev 4) (uPrev 5 + w 2) (w 1 + w 2 + b)

/-- Pointwise evaluation of `kernel16Prime_example_phase6_path` at all 11 coordinates. -/
theorem kernel16Prime_example_phase6_path_spec (uPrev : Fin 6 → ZMod 2) (b : ZMod 2)
    (w : Fin 4 → ZMod 2) :
    let p := kernel16Prime_example_phase6_path uPrev b w
    p 0 = uPrev 0 ∧ p 1 = uPrev 1 ∧ p 2 = uPrev 2 ∧ p 3 = w 0 ∧
      p 4 = uPrev 3 ∧ p 5 = w 1 ∧ p 6 = w 2 ∧ p 7 = w 3 ∧
      p 8 = uPrev 4 ∧ p 9 = uPrev 5 + w 2 ∧ p 10 = w 1 + w 2 + b :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma injective_kernel16Prime_example_phase6_path (uPrev : Fin 6 → ZMod 2) (b : ZMod 2) :
    Function.Injective (kernel16Prime_example_phase6_path uPrev b) := fun _ _ h ↦ by
  ext i; fin_cases i <;>
    first | exact congrFun h 3 | exact congrFun h 5 | exact congrFun h 6 | exact congrFun h 7

/-- Exact parametrization of $\mathcal{Z}_6^{(b)}$ for $K'_{16}$ at phase $\phi = 6$ as the
16-element image of $\mathbb{F}_2^4$ under `kernel16Prime_example_phase6_path uPrev b`. -/
theorem kernel16Prime_example_phase6_branch (uPrev : Fin 6 → ZMod 2) (b : ZMod 2) :
    (wpBranchPathFinset transMat16Prime 6 uPrev b).map
        (castHorizonPath kernel16Prime_example_phase6_horizon).toEmbedding =
      Finset.univ.image (kernel16Prime_example_phase6_path uPrev b) := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_) ?_
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_map]
    let v := (castHorizonPath kernel16Prime_example_phase6_horizon).symm
      (kernel16Prime_example_phase6_path uPrev b w)
    have hv_cast : castHorizonPath kernel16Prime_example_phase6_horizon v =
        kernel16Prime_example_phase6_path uPrev b w :=
      (castHorizonPath kernel16Prime_example_phase6_horizon).apply_symm_apply _
    refine ⟨v, ?_, hv_cast⟩
    rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff]
    refine ⟨fun ψ hψ ↦ ?_, ?_⟩
    · rw [sum_windowHorizon_eq_vecMul_padTo16 transMat16Prime 6
          kernel16Prime_example_phase6_horizon v (le_of_lt hψ),
        hv_cast, vecMul_transMat16Prime_apply]
      change ψ.1 < 6 at hψ
      fin_cases ψ <;> dsimp at hψ <;> try omega
      all_goals try rfl
      change w 2 + (uPrev 5 + w 2) = uPrev 5
      rw [add_comm (uPrev 5) (w 2), ← add_assoc, zmod2_add_self, zero_add]
    · rw [sum_windowHorizon_eq_vecMul_padTo16 transMat16Prime 6
          kernel16Prime_example_phase6_horizon v le_rfl,
        hv_cast, vecMul_transMat16Prime_apply]
      change w 1 + w 2 + (w 1 + w 2 + b) = b
      calc w 1 + w 2 + (w 1 + w 2 + b)
          = (w 1 + w 1) + (w 2 + w 2) + b := by ring
        _ = b := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]
  · rw [Finset.card_map, card_wpBranchPathFinset isUnit_transMat16Prime 6 uPrev b,
      kernel16Prime_example_phase6_horizon,
      Finset.card_image_of_injective _ (injective_kernel16Prime_example_phase6_path uPrev b),
      card_fin_fun_zmod2]
    decide

/-- Exact cardinalities $|\mathcal{Z}_6^{(b)}| = 16$ and $|\mathcal{Z}_6| = 32$ for $K'_{16}$ at
phase $\phi = 6$. -/
theorem kernel16Prime_example_phase6_card (uPrev : Fin 6 → ZMod 2) (b : ZMod 2) :
    (wpBranchPathFinset transMat16Prime 6 uPrev b).card = 16 ∧
      (wpPathFinset transMat16Prime 6 uPrev).card = 32 := by
  rw [card_wpBranchPathFinset isUnit_transMat16Prime 6 uPrev b,
    card_wpPathFinset isUnit_transMat16Prime 6 uPrev,
    kernel16Prime_example_phase6_horizon]
  decide

/-- Counterexample to the literal coordinate formula $v_9 = u_6 \oplus v_5$ for $K'_{16}$ at phase
$\phi = 6$: when $u_5 = 1$, $u_6 = 0$, and $v_3 = v_5 = v_6 = v_7 = 0$, setting $v_9 = u_6 + v_5 =
0$ violates membership in `wpBranchPathFinset transMat16Prime 6 uPrev 0` because
$v_6 + v_9 = 0 \ne 1 = u_5$. -/
theorem kernel16Prime_example_phase6_v9_typo_counterexample :
    let uPrev : Fin 6 → ZMod 2 := ![0, 0, 0, 0, 0, 1]
    let b : ZMod 2 := 0
    let vTypo : Fin 11 → ZMod 2 :=
      ![uPrev 0, uPrev 1, uPrev 2, 0, uPrev 3, 0, 0, 0, uPrev 4, b + 0, 0 + 0 + b]
    (castHorizonPath kernel16Prime_example_phase6_horizon).symm vTypo ∉
      wpBranchPathFinset transMat16Prime 6 uPrev b := by
  intro uPrev b vTypo hmem
  have hpath := ((mem_wpBranchPathFinset_iff transMat16Prime 6 uPrev b _).mp hmem).1
  have h5 := (mem_wpPathFinset_iff transMat16Prime 6 uPrev _).mp hpath 5 (by decide)
  rw [sum_windowHorizon_eq_vecMul_padTo16 transMat16Prime 6 kernel16Prime_example_phase6_horizon _
      (by decide),
    (castHorizonPath kernel16Prime_example_phase6_horizon).apply_symm_apply vTypo,
    vecMul_transMat16Prime_apply] at h5
  exact absurd h5 (by decide)

/-- Probability-domain window processing identity for $K'_{16}$ at phase $\phi = 6$, expressing
$\mathbf{W}_1^{(6)}(u_0^6 \mid y_0^{15})$ both over `wpBranchPathFinset` and as an explicit
16-term sum over free window bits $w \in \mathbb{F}_2^4$ at Arıkan horizon $h_6 = 10$. -/
theorem kernel16Prime_example_phase6_theoremWindow {Y : Type*}
    (W : ZMod 2 → Y → ℝ) (uPrev : Fin 6 → ZMod 2) (b : ZMod 2) (yOut : Fin 16 → Y) :
    polarPrefixWeight W kernel16Prime 6 (Fin.snoc uPrev b) yOut =
      (∑ v ∈ wpBranchPathFinset transMat16Prime 6 uPrev b,
        polarPrefixWeight W (polarTransformMatrix 4) (windowHorizon transMat16Prime 6) v yOut) ∧
    polarPrefixWeight W kernel16Prime 6 (Fin.snoc uPrev b) yOut =
      ∑ w : Fin 4 → ZMod 2,
        polarPrefixWeight W (polarTransformMatrix 4) 10
          (kernel16Prime_example_phase6_path uPrev b w) yOut := by
  have hthm := theoremWindow (t := 4) W kernel16Prime isUnit_kernel16Prime 6 uPrev b yOut
  rw [transitionMatrix_kernel16Prime] at hthm
  refine ⟨hthm, ?_⟩
  change polarPrefixWeight W kernel16Prime 6 (Fin.snoc uPrev b) yOut = _ at hthm
  rw [hthm]
  simp_rw [polarPrefixWeight_castHorizon W (polarTransformMatrix 4)
    kernel16Prime_example_phase6_horizon]
  change (∑ v ∈ wpBranchPathFinset transMat16Prime 6 uPrev b,
      polarPrefixWeight W (polarTransformMatrix 4) 10
        ((castHorizonPath kernel16Prime_example_phase6_horizon).toEmbedding v) yOut) = _
  rw [← Finset.sum_map (wpBranchPathFinset transMat16Prime 6 uPrev b)
      (castHorizonPath kernel16Prime_example_phase6_horizon).toEmbedding
      (fun p ↦ polarPrefixWeight W (polarTransformMatrix 4) 10 p yOut),
    kernel16Prime_example_phase6_branch,
    Finset.sum_image (fun _ _ _ _ h ↦ injective_kernel16Prime_example_phase6_path uPrev b h)]

/-! ### 2. Example 2 & Figure 2: CSE Identification for $K_{16}$ at Phase $\phi = 5, h_5 = 8$ -/

/-- Decoding horizon $h_5 = 8$ and window $\mathcal{D}_5 = \{5, 6, 7\}$ for $K_{16}$ at phase
$\phi = 5$. -/
theorem kernel16_example_phase5_window :
    windowHorizon transMat16 5 = 8 ∧
      decodingWindow transMat16 5 = {5, 6, 7} := by
  have h := kernel16_table_spec 5
  exact ⟨congrArg (fun p ↦ p.2.1) h, congrArg (fun p ↦ p.2.2) h⟩

/-- Candidate 8-bit prefix $\widehat{u}_0^4 . v_5^7 \in \mathbb{F}_2^8$ at phase $\phi = 5$,
internal phase $h_5 = 8$ of $K_{16}$. -/
def kernel16_example_zhat58_path (uHat : Fin 5 → ZMod 2) (w : Fin 3 → ZMod 2) :
    Fin 8 → ZMod 2 :=
  vec8 (uHat 0) (uHat 1) (uHat 2) (uHat 3) (uHat 4) (w 0) (w 1) (w 2)

/-- Candidate 8-bit prefix set $\widehat{\mathcal{Z}}_{5,8}(\widehat{u}_0^4)$ of cardinality $8$
for $K_{16}$ at external phase $\phi = 5$ and internal phase $h_5 = 8$. -/
def kernel16_example_zhat58 (uHat : Fin 5 → ZMod 2) : Finset (Fin 8 → ZMod 2) :=
  Finset.univ.image (kernel16_example_zhat58_path uHat)

private lemma injective_kernel16_example_zhat58_path (uHat : Fin 5 → ZMod 2) :
    Function.Injective (kernel16_example_zhat58_path uHat) := fun _ _ h ↦ by
  ext i; fin_cases i <;> first | exact congrFun h 5 | exact congrFun h 6 | exact congrFun h 7

/-- Exact cardinality $|\widehat{\mathcal{Z}}_{5,8}(\widehat{u}_0^4)| = 8$ for any prefix
$\widehat{u}_0^4 \in \mathbb{F}_2^5$. -/
theorem card_kernel16_example_zhat58 (uHat : Fin 5 → ZMod 2) :
    (kernel16_example_zhat58 uHat).card = 8 := by
  rw [kernel16_example_zhat58,
    Finset.card_image_of_injective _ (injective_kernel16_example_zhat58_path uHat),
    card_fin_fun_zmod2]
  rfl

/-- Identification of $\widehat{\mathcal{Z}}_{5,8}(\widehat{u}_0^4)$ with the length-8 prefix
restriction $v_0^7$ of `wpPathFinset transMat16 5 uHat`. -/
theorem kernel16_example_zhat58_eq_wpPathFinset_prefix (uHat : Fin 5 → ZMod 2) :
    (wpPathFinset transMat16 5 uHat).image
        (fun v (i : Fin 8) ↦
          castHorizonPath kernel16_example_phase5_window.1 v i.castSucc) =
      kernel16_example_zhat58 uHat := by
  ext p
  simp only [Finset.mem_image, kernel16_example_zhat58, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    let q := castHorizonPath kernel16_example_phase5_window.1 v
    have hq_mem := (mem_wpPathFinset_iff transMat16 5 uHat v).mp hv
    have hq_eq : ∀ ψ : Fin 5,
        (padTo16 q ᵥ* transMat16) ⟨ψ.1, by omega⟩ = uHat ψ := fun ψ ↦ by
      have hsum := hq_mem ⟨ψ.1, by omega⟩ ψ.2
      rwa [sum_windowHorizon_eq_vecMul_padTo16 transMat16 5 kernel16_example_phase5_window.1 v
        (le_of_lt ψ.2)] at hsum
    have h0 := hq_eq 0; have h1 := hq_eq 1; have h2 := hq_eq 2
    have h3 := hq_eq 3; have h4 := hq_eq 4
    rw [vecMul_transMat16_apply] at h0 h1 h2 h3 h4
    refine ⟨![q 5, q 6, q 7], ?_⟩
    ext i; fin_cases i <;>
      first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm | rfl
  · rintro ⟨w, rfl⟩
    let q : Fin 9 → ZMod 2 :=
      vec9 (uHat 0) (uHat 1) (uHat 2) (uHat 3) (uHat 4) (w 0) (w 1) (w 2) 0
    let v := (castHorizonPath kernel16_example_phase5_window.1).symm q
    have hv_cast : castHorizonPath kernel16_example_phase5_window.1 v = q :=
      (castHorizonPath kernel16_example_phase5_window.1).apply_symm_apply q
    refine ⟨v, ?_, ?_⟩
    · rw [mem_wpPathFinset_iff]; intro ψ hψ
      rw [sum_windowHorizon_eq_vecMul_padTo16 transMat16 5 kernel16_example_phase5_window.1 v
          (le_of_lt hψ),
        hv_cast, vecMul_transMat16_apply]
      change ψ.1 < 5 at hψ
      fin_cases ψ <;> dsimp at hψ <;> first | omega | rfl
    · rw [hv_cast]; ext i; fin_cases i <;> rfl

/-- Explicit layer-4 CSE pair set $X_4$ for $K_{16}$ at phase $\phi = 5, h_5 = 8$. -/
def kernel16_example_fig2_X4 (uHat : Fin 5 → ZMod 2) : Finset (CSEPair 4 8 4) :=
  Finset.univ.image fun w : Fin 3 → ZMod 2 ↦
    ⟨fun i ↦ kernel16_example_zhat58_path uHat w ⟨i.1, i.2⟩, ⟨0, by decide⟩⟩

/-- Explicit layer-3 CSE pair set $X_3$ for $K_{16}$ at phase $\phi = 5, h_5 = 8$: four
even-branch nodes $(\widehat{c}_0, \widehat{c}_2, \widehat{u}_4 + a, b)$ at offset $0$ and four
odd-branch nodes $(\widehat{u}_1, \widehat{u}_3, a, b)$ at offset $1$. -/
def kernel16_example_fig2_X3 (uHat : Fin 5 → ZMod 2) : Finset (CSEPair 4 8 3) :=
  (Finset.univ.image fun ab : ZMod 2 × ZMod 2 ↦
    (⟨vec4 (uHat 0 + uHat 1) (uHat 2 + uHat 3) (uHat 4 + ab.1) ab.2,
      ⟨0, by decide⟩⟩ : CSEPair 4 8 3)) ∪
  (Finset.univ.image fun ab : ZMod 2 × ZMod 2 ↦
    ⟨vec4 (uHat 1) (uHat 3) ab.1 ab.2, ⟨1, by decide⟩⟩)

/-- Explicit layer-2 CSE pair set $X_2$ for $K_{16}$ at phase $\phi = 5, h_5 = 8$: two nodes at
each of the four offsets $0, 1, 2, 3$ with leading bits $\tilde{c}_0 = (\widehat{u}_0 +
\widehat{u}_1) + (\widehat{u}_2 + \widehat{u}_3)$, $\widehat{c}_1 = \widehat{u}_1 + \widehat{u}_3$,
$\widehat{c}_2 = \widehat{u}_2 + \widehat{u}_3$, and $\widehat{u}_3$. -/
def kernel16_example_fig2_X2 (uHat : Fin 5 → ZMod 2) : Finset (CSEPair 4 8 2) :=
  (Finset.univ.image fun a : ZMod 2 ↦
    (⟨![(uHat 0 + uHat 1) + (uHat 2 + uHat 3), uHat 4 + a], ⟨0, by decide⟩⟩ : CSEPair 4 8 2)) ∪
  (Finset.univ.image fun a : ZMod 2 ↦
    ⟨![uHat 1 + uHat 3, a], ⟨1, by decide⟩⟩) ∪
  (Finset.univ.image fun a : ZMod 2 ↦
    ⟨![uHat 2 + uHat 3, a], ⟨2, by decide⟩⟩) ∪
  (Finset.univ.image fun a : ZMod 2 ↦
    ⟨![uHat 3, a], ⟨3, by decide⟩⟩)

private lemma csePartialSum_zhat58_lay3 (uHat : Fin 5 → ZMod 2) (w : Fin 3 → ZMod 2)
    (β : Fin (2 ^ (4 - 3))) :
    csePartialSum 4 3 (8 / 2 ^ (4 - 3)) (padWord 4 8 (kernel16_example_zhat58_path uHat w)) β =
      if β.1 = 0 then vec4 (uHat 0 + uHat 1) (uHat 2 + uHat 3) (uHat 4 + w 0) (w 1 + w 2)
      else vec4 (uHat 1) (uHat 3) (w 0) (w 2) := by
  ext i
  rw [csePartialSum_apply (by decide) (by decide), Matrix.vecMul_eq_sum, Finset.sum_apply]
  have hi : i.1 < 4 := i.2
  let f (r : Fin 2) : ZMod 2 :=
    padWord 4 8 (kernel16_example_zhat58_path uHat w) ⟨2 * i.1 + r.1, by omega⟩ *
      polarTransformMatrix 1 r ⟨β.1, β.2⟩
  change (∑ r : Fin 2, f r) = _
  rw [Fin.sum_univ_two]
  dsimp only [f]
  rcases i with ⟨_ | _ | _ | _ | _, _⟩
  on_goal 5 => dsimp at hi; omega
  all_goals
    have hβ : β.1 < 2 := β.2
    rcases β with ⟨_ | _ | _, _⟩
    on_goal 3 => dsimp at hβ; omega
    all_goals simp [polarTransformMatrix_one_eq_arikanKernel, arikanKernel_apply, padWord_of_lt,
      kernel16_example_zhat58_path, vec8, vec4]

private lemma csePartialSum_zhat58_lay2 (uHat : Fin 5 → ZMod 2) (w : Fin 3 → ZMod 2)
    (β : Fin (2 ^ (4 - 2))) :
    csePartialSum 4 2 (8 / 2 ^ (4 - 2)) (padWord 4 8 (kernel16_example_zhat58_path uHat w)) β =
      match β.1 with
      | 0 => ![(uHat 0 + uHat 1) + (uHat 2 + uHat 3), uHat 4 + (w 0 + w 1 + w 2)]
      | 1 => ![uHat 1 + uHat 3, w 0 + w 2]
      | 2 => ![uHat 2 + uHat 3, w 1 + w 2]
      | _ => ![uHat 3, w 2] := by
  have hF := polarTransformMatrix_two_rows
  ext i
  rw [csePartialSum_apply (by decide) (by decide), Matrix.vecMul_eq_sum, Finset.sum_apply]
  have hi : i.1 < 2 := i.2
  let f (r : Fin 4) : ZMod 2 :=
    padWord 4 8 (kernel16_example_zhat58_path uHat w) ⟨4 * i.1 + r.1, by omega⟩ *
      polarTransformMatrix 2 r ⟨β.1, β.2⟩
  change (∑ r : Fin 4, f r) = _
  rw [Fin.sum_univ_four]
  dsimp only [f]
  rcases i with ⟨_ | _ | _, _⟩
  on_goal 3 => dsimp at hi; omega
  all_goals
    have hβ : β.1 < 4 := β.2
    rcases β with ⟨_ | _ | _ | _ | _, _⟩
    on_goal 5 => dsimp at hβ; omega
    all_goals simp [hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, padWord_of_lt, kernel16_example_zhat58_path,
      vec8, vec4, add_assoc]

/-- Exact verification of all five CSE pair layers $X_4, X_3, X_2, X_1, X_0$ at phase
$\phi = 5, h_5 = 8$ of $K_{16}$ for every prefix $\widehat{u}_0^4 \in \mathbb{F}_2^5$. -/
theorem kernel16_example_fig2_layers (uHat : Fin 5 → ZMod 2) :
    getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨4, by decide⟩ =
      kernel16_example_fig2_X4 uHat ∧
    getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨3, by decide⟩ =
      kernel16_example_fig2_X3 uHat ∧
    getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨2, by decide⟩ =
      kernel16_example_fig2_X2 uHat ∧
    getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨1, by decide⟩ = Finset.univ ∧
    getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨0, by decide⟩ = Finset.univ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [getCSEPairs_top, kernel16_example_zhat58, Finset.image_image, kernel16_example_fig2_X4]; rfl
  · ext p
    rw [mem_getCSEPairs_iff (by decide : 8 ≤ 2 ^ 4)]
    simp only [kernel16_example_zhat58, kernel16_example_fig2_X3, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨w, hpv⟩
      have hps := csePartialSum_zhat58_lay3 uHat w p.strideOffset
      rcases p with ⟨pv, β⟩; fin_cases β
      · left; exact ⟨(w 0, w 1 + w 2), CSEPair.ext (hpv.trans hps).symm rfl⟩
      · right; exact ⟨(w 0, w 2), CSEPair.ext (hpv.trans hps).symm rfl⟩
    · rintro (⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
      · refine ⟨![a, b, 0], ?_⟩; rw [csePartialSum_zhat58_lay3]; simp
      · refine ⟨![a, 0, b], ?_⟩; rw [csePartialSum_zhat58_lay3]; simp
  · ext p
    rw [mem_getCSEPairs_iff (by decide : 8 ≤ 2 ^ 4)]
    simp only [kernel16_example_zhat58, kernel16_example_fig2_X2, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨w, hpv⟩
      have hps := csePartialSum_zhat58_lay2 uHat w p.strideOffset
      rcases p with ⟨pv, β⟩; fin_cases β
      · left; left; left; exact ⟨w 0 + w 1 + w 2, CSEPair.ext (hpv.trans hps).symm rfl⟩
      · left; left; right; exact ⟨w 0 + w 2, CSEPair.ext (hpv.trans hps).symm rfl⟩
      · left; right; exact ⟨w 1 + w 2, CSEPair.ext (hpv.trans hps).symm rfl⟩
      · right; exact ⟨w 2, CSEPair.ext (hpv.trans hps).symm rfl⟩
    · rintro (((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      · refine ⟨![a, 0, 0], ?_⟩; rw [csePartialSum_zhat58_lay2]; simp
      · refine ⟨![a, 0, 0], ?_⟩; rw [csePartialSum_zhat58_lay2]; simp
      · refine ⟨![0, a, 0], ?_⟩; rw [csePartialSum_zhat58_lay2]; simp
      · refine ⟨![0, 0, a], ?_⟩; rw [csePartialSum_zhat58_lay2]; rfl
  · refine Finset.eq_univ_iff_forall.mpr fun ⟨pv, β⟩ ↦ ?_
    rw [mem_getCSEPairs_iff (by decide : 8 ≤ 2 ^ 4)]
    simp only [kernel16_example_zhat58, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and]
    let wVec (x : ZMod 2) : Fin 3 → ZMod 2 := fun k ↦ match k.1 with | 2 => x | _ => 0
    have hF7 : ∀ γ : Fin 8, polarTransformMatrix 3 7 γ = 1 := fun γ ↦ by
      have h := congrFun (polarTransformRow_last 3) γ
      rw [polarTransformRow_apply] at h; exact h
    have hdiff : ∀ x : ZMod 2,
        csePartialSum 4 1 (8 / 2 ^ (4 - 1))
          (padWord 4 8 (kernel16_example_zhat58_path uHat (wVec x))) β ⟨0, by decide⟩ =
        csePartialSum 4 1 (8 / 2 ^ (4 - 1))
          (padWord 4 8 (kernel16_example_zhat58_path uHat (wVec 0))) β ⟨0, by decide⟩ + x :=
      fun x ↦ by
        change csePartialSum 4 1 1 (padWord 4 8 (kernel16_example_zhat58_path uHat (wVec x)))
            ⟨β.1, β.2⟩ ⟨0, by decide⟩ =
          csePartialSum 4 1 1 (padWord 4 8 (kernel16_example_zhat58_path uHat (wVec 0)))
            ⟨β.1, β.2⟩ ⟨0, by decide⟩ + x
        rw [csePartialSum_apply (by decide) (by decide),
          csePartialSum_apply (by decide) (by decide),
          Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, Finset.sum_apply, Finset.sum_apply]
        let g (z : ZMod 2) (r : Fin 8) : ZMod 2 :=
          padWord 4 8 (kernel16_example_zhat58_path uHat (wVec z)) ⟨r.1, by omega⟩ *
            polarTransformMatrix 3 r ⟨β.1, β.2⟩
        have hg : ∀ z r, g z r =
            kernel16_example_zhat58_path uHat (wVec z) r * polarTransformMatrix 3 r ⟨β.1, β.2⟩ :=
          fun z r ↦ by dsimp only [g]; rw [padWord_of_lt _ _ r.2]
        change (∑ r : Fin 8, g x r) = (∑ r : Fin 8, g 0 r) + x
        rw [← Finset.sum_erase_add Finset.univ (g x) (Finset.mem_univ (7 : Fin 8)),
          ← Finset.sum_erase_add Finset.univ (g 0) (Finset.mem_univ (7 : Fin 8))]
        have herase : ∑ r ∈ Finset.univ.erase (7 : Fin 8), g x r =
            ∑ r ∈ Finset.univ.erase (7 : Fin 8), g 0 r :=
          Finset.sum_congr rfl fun r hr ↦ by
            rw [hg, hg]; refine congrArg (· * polarTransformMatrix 3 r ⟨β.1, β.2⟩) ?_
            fin_cases r <;> first | exact False.elim ((Finset.mem_erase.mp hr).1 rfl) | rfl
        rw [herase, hg x 7, hg 0 7, hF7 ⟨β.1, β.2⟩]
        change (∑ r ∈ Finset.univ.erase (7 : Fin 8), g 0 r + x * 1) =
          (∑ r ∈ Finset.univ.erase (7 : Fin 8), g 0 r + 0 * 1) + x
        ring
    let base := csePartialSum 4 1 (8 / 2 ^ (4 - 1))
      (padWord 4 8 (kernel16_example_zhat58_path uHat (wVec 0))) β ⟨0, by decide⟩
    refine ⟨wVec (pv ⟨0, by decide⟩ + base), funext fun i ↦ ?_⟩
    have hi_lt : i.1 < 1 := by simp
    rw [show i = ⟨0, by decide⟩ from Fin.ext (by dsimp; omega), hdiff]; symm
    change base + (pv ⟨0, by decide⟩ + base) = pv ⟨0, by decide⟩
    rw [← add_assoc, add_comm base, add_assoc, zmod2_add_self, add_zero]
  · refine Finset.eq_univ_iff_forall.mpr fun p ↦ ?_
    rw [mem_getCSEPairs_iff (by decide : 8 ≤ 2 ^ 4)]
    exact ⟨kernel16_example_zhat58_path uHat 0, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      funext fun i ↦ False.elim (Nat.not_lt_zero i.1 i.2)⟩

/-- Exact CSE layer cardinalities $|X_4| = 8$, $|X_3| = 8$, $|X_2| = 8$, $|X_1| = 16$,
$|X_0| = 16$ and active LLR operation count $|X_4| + |X_3| + |X_2| + |X_1| = 40$ (versus
$8 \cdot (1 + 2 + 4 + 8) = 120$ without CSE) for **every** $\widehat{u}_0^4 \in \mathbb{F}_2^5$. -/
theorem kernel16_example_phase5_cse_cards (uHat : Fin 5 → ZMod 2) :
    (getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨4, by decide⟩).card = 8 ∧
    (getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨3, by decide⟩).card = 8 ∧
    (getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨2, by decide⟩).card = 8 ∧
    (getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨1, by decide⟩).card = 16 ∧
    (getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨0, by decide⟩).card = 16 ∧
    (getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨4, by decide⟩).card +
      (getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨3, by decide⟩).card +
      (getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨2, by decide⟩).card +
      (getCSEPairs 4 8 (kernel16_example_zhat58 uHat) ⟨1, by decide⟩).card = 40 ∧
    (kernel16_example_zhat58 uHat).card * (1 + 2 + 4 + 8) = 120 := by
  obtain ⟨h4, h3, h2, h1, h0⟩ := kernel16_example_fig2_layers uHat
  have hc4 : (kernel16_example_fig2_X4 uHat).card = 8 := by
    have hinj4 : Function.Injective fun w : Fin 3 → ZMod 2 ↦
        (⟨fun i ↦ kernel16_example_zhat58_path uHat w ⟨i.1, i.2⟩,
          ⟨0, by decide⟩⟩ : CSEPair 4 8 4) := fun w₁ w₂ h ↦
      injective_kernel16_example_zhat58_path uHat
        (funext fun i ↦ congrFun (congrArg CSEPair.partialVec h) ⟨i.1, i.2⟩)
    rw [kernel16_example_fig2_X4, Finset.card_image_of_injective _ hinj4, card_fin_fun_zmod2]
    rfl
  have hc3 : (kernel16_example_fig2_X3 uHat).card = 8 := by
    rw [kernel16_example_fig2_X3, Finset.card_union_of_disjoint]
    · have hinj0 : Function.Injective fun ab : ZMod 2 × ZMod 2 ↦
          (⟨vec4 (uHat 0 + uHat 1) (uHat 2 + uHat 3) (uHat 4 + ab.1) ab.2,
            ⟨0, by decide⟩⟩ : CSEPair 4 8 3) := fun _ _ h ↦ by
        have hv := congrArg CSEPair.partialVec h
        exact Prod.ext
          (by simpa [vec4] using congrFun hv (⟨2, by decide⟩ : Fin 4))
          (by simpa [vec4] using congrFun hv (⟨3, by decide⟩ : Fin 4))
      have hinj1 : Function.Injective fun ab : ZMod 2 × ZMod 2 ↦
          (⟨vec4 (uHat 1) (uHat 3) ab.1 ab.2, ⟨1, by decide⟩⟩ : CSEPair 4 8 3) := fun _ _ h ↦ by
        have hv := congrArg CSEPair.partialVec h
        exact Prod.ext
          (by simpa [vec4] using congrFun hv (⟨2, by decide⟩ : Fin 4))
          (by simpa [vec4] using congrFun hv (⟨3, by decide⟩ : Fin 4))
      rw [Finset.card_image_of_injective _ hinj0, Finset.card_image_of_injective _ hinj1,
        Finset.card_univ, Fintype.card_prod, ZMod.card]
    · rw [Finset.disjoint_left]; intro p hp0 hp1
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hp0
      obtain ⟨_, -, heq⟩ := Finset.mem_image.mp hp1
      have hval := congrArg (fun q ↦ q.strideOffset.1) heq
      dsimp at hval; omega
  have hc2 : (kernel16_example_fig2_X2 uHat).card = 8 := by
    let mkS (c x : ZMod 2) (o : Fin (2 ^ (4 - 2))) : Finset (CSEPair 4 8 2) :=
      Finset.univ.image fun a : ZMod 2 ↦ ⟨![c, x + a], o⟩
    have hcS : ∀ c x o, (mkS c x o).card = 2 := fun c x o ↦ by
      rw [Finset.card_image_of_injective, Finset.card_univ, ZMod.card]
      intro a b h
      exact add_left_cancel
        (congrFun (congrArg CSEPair.partialVec h) (⟨1, by decide⟩ : Fin (8 / 2 ^ (4 - 2))))
    have h0add : ∀ c o,
        (Finset.univ.image fun a : ZMod 2 ↦ (⟨![c, a], o⟩ : CSEPair 4 8 2)) = mkS c 0 o := by
      intro c o; simp [mkS]
    let S0 := mkS ((uHat 0 + uHat 1) + (uHat 2 + uHat 3)) (uHat 4) ⟨0, by decide⟩
    let S1 := mkS (uHat 1 + uHat 3) 0 ⟨1, by decide⟩
    let S2 := mkS (uHat 2 + uHat 3) 0 ⟨2, by decide⟩
    let S3 := mkS (uHat 3) 0 ⟨3, by decide⟩
    have hoff : ∀ {c x o p}, p ∈ mkS c x o → p.strideOffset = o := by
      rintro c x o p hp; obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hp; rfl
    have hdisj012_3 : Disjoint (S0 ∪ S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun p hpL hpR ↦ by
      have hR := congrArg Fin.val (hoff hpR)
      rcases Finset.mem_union.mp hpL with hp01 | hp2
      · rcases Finset.mem_union.mp hp01 with hp0 | hp1
        · have := congrArg Fin.val (hoff hp0); dsimp at this hR; omega
        · have := congrArg Fin.val (hoff hp1); dsimp at this hR; omega
      · have := congrArg Fin.val (hoff hp2); dsimp at this hR; omega
    have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun p hpL hpR ↦ by
      have hR := congrArg Fin.val (hoff hpR)
      rcases Finset.mem_union.mp hpL with hp0 | hp1
      · have := congrArg Fin.val (hoff hp0); dsimp at this hR; omega
      · have := congrArg Fin.val (hoff hp1); dsimp at this hR; omega
    have hdisj0_1 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun p hp0 hp1 ↦ by
      have h0' := congrArg Fin.val (hoff hp0); have h1' := congrArg Fin.val (hoff hp1)
      dsimp at h0' h1'; omega
    rw [kernel16_example_fig2_X2, h0add (uHat 1 + uHat 3), h0add (uHat 2 + uHat 3),
      h0add (uHat 3)]
    change (S0 ∪ S1 ∪ S2 ∪ S3).card = 8
    rw [Finset.card_union_of_disjoint hdisj012_3, Finset.card_union_of_disjoint hdisj01_2,
      Finset.card_union_of_disjoint hdisj0_1, hcS, hcS, hcS, hcS]
  have hc1 : (Finset.univ : Finset (CSEPair 4 8 1)).card = 16 := by rw [card_univ_csePair]; rfl
  have hc0 : (Finset.univ : Finset (CSEPair 4 8 0)).card = 16 := by rw [card_univ_csePair]; rfl
  rw [h4, h3, h2, h1, h0, hc4, hc3, hc2, hc1, hc0, card_kernel16_example_zhat58]
  decide

/-! ### 3. Example 3: Cross-Phase CSE Reuse on $K'_{16}$ at Phase $\phi = 5, h_5 = 9$ -/

/-- Horizon, window, transition, and 2-adic reuse-layer parameters for $K'_{16}$ across external
phases $\phi = 4$ and $\phi = 5$: $h_4 = 8$, $h_5 = 9$, $\mathcal{D}_5 = \mathcal{D}_4 =
\{3, 5, 6, 7\}$, $u_5 = v_6 + v_9$, $\psi(9) = 0$, and $t - \psi(9) = 4$. -/
theorem kernel16Prime_example_phase5_reuse_spec (v : Fin 16 → ZMod 2) :
    windowHorizon transMat16Prime 4 = 8 ∧ windowHorizon transMat16Prime 5 = 9 ∧
    decodingWindow transMat16Prime 5 = decodingWindow transMat16Prime 4 ∧
    decodingWindow transMat16Prime 5 = {3, 5, 6, 7} ∧ (v ᵥ* transMat16Prime) 5 = v 6 + v 9 ∧
    twoAdicVal 9 = 0 ∧ 4 - twoAdicVal (8 + 1) = 4 := by
  have h4 := kernel16Prime_table_spec 4; have h5 := kernel16Prime_table_spec 5
  have hd4 : decodingWindow transMat16Prime 4 = {3, 5, 6, 7} := congrArg (fun p ↦ p.2.2) h4
  have hd5 : decodingWindow transMat16Prime 5 = {3, 5, 6, 7} := congrArg (fun p ↦ p.2.2) h5
  refine ⟨congrArg (fun p ↦ p.2.1) h4, congrArg (fun p ↦ p.2.1) h5,
    hd5.trans hd4.symm, hd5, ?_, twoAdicVal_nine, by rw [show 8 + 1 = 9 from rfl, twoAdicVal_nine]⟩
  rw [vecMul_transMat16Prime_apply]; rfl

/-- Candidate 8-bit prefix set $\widehat{\mathcal{Z}}_{4,8}$ for $K'_{16}$ at phase $\phi = 4$,
internal phase $h_4 = 8$. -/
def kernel16Prime_example_zhat48 (uHat4 : Fin 4 → ZMod 2) : Finset (Fin 8 → ZMod 2) :=
  Finset.univ.image fun w : Fin 4 → ZMod 2 ↦
    vec8 (uHat4 0) (uHat4 1) (uHat4 2) (w 0) (uHat4 3) (w 1) (w 2) (w 3)

/-- Candidate 9-bit prefix set $\widehat{\mathcal{Z}}_{5,9}$ for $K'_{16}$ at phase $\phi = 5$,
internal phase $h_5 = 9$, fixing $v_8 = \widehat{u}_4$. -/
def kernel16Prime_example_zhat59 (uHat4 : Fin 4 → ZMod 2) (uHat_4 : ZMod 2) :
    Finset (Fin 9 → ZMod 2) :=
  Finset.univ.image fun w : Fin 4 → ZMod 2 ↦
    vec9 (uHat4 0) (uHat4 1) (uHat4 2) (w 0) (uHat4 3) (w 1) (w 2) (w 3) uHat_4

/-- Exact identification of `kernel16Prime_example_zhat48` and `kernel16Prime_example_zhat59` with
the internal-horizon prefix restrictions of `wpPathFinset transMat16Prime` at phases $4$ and $5$,
together with exact projection agreement onto `Fin 8 → ZMod 2`. -/
theorem kernel16Prime_example_phase5_zhat_eq (uHat4 : Fin 4 → ZMod 2) (uHat_4 : ZMod 2) :
    let h4 := (kernel16Prime_example_phase5_reuse_spec 0).1
    let h5 := (kernel16Prime_example_phase5_reuse_spec 0).2.1
    (wpPathFinset transMat16Prime 4 uHat4).image
        (fun v (i : Fin 8) ↦ castHorizonPath h4 v i.castSucc) =
      kernel16Prime_example_zhat48 uHat4 ∧
    (wpPathFinset transMat16Prime 5 (Fin.snoc uHat4 uHat_4)).image
        (fun v (i : Fin 9) ↦ castHorizonPath h5 v i.castSucc) =
      kernel16Prime_example_zhat59 uHat4 uHat_4 ∧
    (kernel16Prime_example_zhat59 uHat4 uHat_4).image (fun v' (i : Fin 8) ↦ v' i.castSucc) =
      kernel16Prime_example_zhat48 uHat4 := by
  intro h4 h5; refine ⟨?_, ?_, ?_⟩
  · ext p; simp only [Finset.mem_image, kernel16Prime_example_zhat48, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      let q := castHorizonPath h4 v
      have hq_mem := (mem_wpPathFinset_iff transMat16Prime 4 uHat4 v).mp hv
      have hq_eq : ∀ ψ : Fin 4, (padTo16 q ᵥ* transMat16Prime) ⟨ψ.1, by omega⟩ = uHat4 ψ :=
        fun ψ ↦ by
          have hsum := hq_mem ⟨ψ.1, by omega⟩ ψ.2
          rwa [sum_windowHorizon_eq_vecMul_padTo16 transMat16Prime 4 h4 v (le_of_lt ψ.2)] at hsum
      have h0 := hq_eq 0; have h1 := hq_eq 1; have h2 := hq_eq 2; have h3 := hq_eq 3
      rw [vecMul_transMat16Prime_apply] at h0 h1 h2 h3
      refine ⟨vec4 (q 3) (q 5) (q 6) (q 7), ?_⟩
      ext i; fin_cases i <;>
        first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | rfl
    · rintro ⟨w, rfl⟩
      let q := vec9 (uHat4 0) (uHat4 1) (uHat4 2) (w 0) (uHat4 3) (w 1) (w 2) (w 3) 0
      let v := (castHorizonPath h4).symm q
      have hv_cast : castHorizonPath h4 v = q := (castHorizonPath h4).apply_symm_apply q
      refine ⟨v, ?_, by rw [hv_cast]; ext i; fin_cases i <;> rfl⟩
      rw [mem_wpPathFinset_iff]; intro ψ hψ
      rw [sum_windowHorizon_eq_vecMul_padTo16 transMat16Prime 4 h4 v (le_of_lt hψ),
        hv_cast, vecMul_transMat16Prime_apply]
      change ψ.1 < 4 at hψ; fin_cases ψ <;> dsimp at hψ <;> first | omega | rfl
  · ext p; simp only [Finset.mem_image, kernel16Prime_example_zhat59, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      let q := castHorizonPath h5 v
      have hq_mem := (mem_wpPathFinset_iff transMat16Prime 5 (Fin.snoc uHat4 uHat_4) v).mp hv
      have hq_eq : ∀ ψ : Fin 5,
          (padTo16 q ᵥ* transMat16Prime) ⟨ψ.1, by omega⟩ =
            (Fin.snoc uHat4 uHat_4 : Fin 5 → ZMod 2) ψ := fun ψ ↦ by
        have hsum := hq_mem ⟨ψ.1, by omega⟩ ψ.2
        rwa [sum_windowHorizon_eq_vecMul_padTo16 transMat16Prime 5 h5 v (le_of_lt ψ.2)] at hsum
      have h0 := (hq_eq 0).trans (snoc_castSucc_const uHat4 uHat_4 0)
      have h1 := (hq_eq 1).trans (snoc_castSucc_const uHat4 uHat_4 1)
      have h2 := (hq_eq 2).trans (snoc_castSucc_const uHat4 uHat_4 2)
      have h3 := (hq_eq 3).trans (snoc_castSucc_const uHat4 uHat_4 3)
      have h4' := (hq_eq 4).trans (snoc_last_const uHat4 uHat_4)
      rw [vecMul_transMat16Prime_apply] at h0 h1 h2 h3 h4'
      refine ⟨vec4 (q 3) (q 5) (q 6) (q 7), ?_⟩
      ext i; fin_cases i <;>
        first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm | exact h4'.symm | rfl
    · rintro ⟨w, rfl⟩
      let q : Fin 10 → ZMod 2 := fun j ↦
        if hj : j.1 < 9 then
          vec9 (uHat4 0) (uHat4 1) (uHat4 2) (w 0) (uHat4 3) (w 1) (w 2) (w 3) uHat_4 ⟨j.1, hj⟩
        else 0
      let v := (castHorizonPath h5).symm q
      have hv_cast : castHorizonPath h5 v = q := (castHorizonPath h5).apply_symm_apply q
      refine ⟨v, ?_, by rw [hv_cast]; ext i; fin_cases i <;> rfl⟩
      rw [mem_wpPathFinset_iff]; intro ψ hψ
      rw [sum_windowHorizon_eq_vecMul_padTo16 transMat16Prime 5 h5 v (le_of_lt hψ),
        hv_cast, vecMul_transMat16Prime_apply]
      change ψ.1 < 5 at hψ
      fin_cases ψ <;> dsimp at hψ <;> (first
        | omega
        | exact (snoc_castSucc_const uHat4 uHat_4 0).symm
        | exact (snoc_castSucc_const uHat4 uHat_4 1).symm
        | exact (snoc_castSucc_const uHat4 uHat_4 2).symm
        | exact (snoc_castSucc_const uHat4 uHat_4 3).symm
        | exact (snoc_last_const uHat4 uHat_4).symm)
  · rw [kernel16Prime_example_zhat59, Finset.image_image, kernel16Prime_example_zhat48]
    refine Finset.image_congr fun w _ ↦ ?_; ext i; fin_cases i <;> rfl

/-- Exact equality $X_\lambda^{(9)} = X_\lambda^{(8)}$ (up to `csePairCongr`) across all layers
$\lambda \in \{0, 1, 2, 3\}$ (`lay.1 < 4 = 4 - twoAdicVal 9`) for $K'_{16}$ at phase $\phi = 5$. -/
theorem kernel16Prime_example_phase5_cse_eq (uHat4 : Fin 4 → ZMod 2) (uHat_4 : ZMod 2)
    (lay : Fin 5) (hlay : lay.1 < 4) :
    (getCSEPairs 4 9 (kernel16Prime_example_zhat59 uHat4 uHat_4) lay).map
        (csePairCongr (div_two_pow_eq_of_lt_twoAdicVal (t := 4) (h := 8)
          (by rwa [show twoAdicVal (8 + 1) = 0 from twoAdicVal_nine]))).toEmbedding =
      getCSEPairs 4 8 (kernel16Prime_example_zhat48 uHat4) lay :=
  getCSEPairs_eq_of_window_nonincreasing (by decide : 8 + 1 ≤ 2 ^ 4)
    (kernel16Prime_example_zhat48 uHat4) (kernel16Prime_example_zhat59 uHat4 uHat_4)
    (kernel16Prime_example_phase5_zhat_eq uHat4 uHat_4).2.2 lay
    (by rwa [show twoAdicVal (8 + 1) = 0 from twoAdicVal_nine])

/-- Top-layer evaluation of $\mathbb{S}_4^{(9)}$ at external phase $\phi = 5$ of $K'_{16}$: every
candidate $v' \in \widehat{\mathcal{Z}}_{5,9}$ satisfies $v'_8 = \widehat{u}_4$, and
`computeCSEArray` at layer $4$ evaluates `arikanCheckNodeP` on the reused layer-$3$ CSE LLRs with
check bit $\widehat{u}_4$. -/
theorem kernel16Prime_example_phase5_layer4_eval (uHat4 : Fin 4 → ZMod 2) (uHat_4 : ZMod 2)
    (y : Fin 16 → ℝ) {v' : Fin 9 → ZMod 2}
    (hv' : v' ∈ kernel16Prime_example_zhat59 uHat4 uHat_4) :
    v' ⟨8, by decide⟩ = uHat_4 ∧
      computeCSEArray 4 9 (kernel16Prime_example_zhat59 uHat4 uHat_4) y ⟨4, by decide⟩
          ⟨fun i ↦ v' ⟨i.1, by have hi := i.2; dsimp at hi; omega⟩, ⟨0, by decide⟩⟩ =
        arikanCheckNodeP (cseLLR 4 3 4 (padWord 4 9 v') y ⟨0, by decide⟩)
          (cseLLR 4 3 4 (padWord 4 9 v') y ⟨1, by decide⟩) uHat_4 := by
  have hv8 : v' ⟨8, by decide⟩ = uHat_4 := by obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv'; rfl
  refine ⟨hv8, ?_⟩
  rw [computeCSEArray_top_eq_arikanLLR (by decide : 9 ≤ 2 ^ 4) _ y hv']
  have htop := cseLLR_top 4 9 (by decide : 9 ≤ 2 ^ 4) (padWord 4 9 v') y
  have hpad_prefix : (fun i : Fin 9 ↦ padWord 4 9 v' ⟨i.1, by omega⟩) = v' := by
    ext i; exact padWord_of_lt v' _ i.2
  rw [hpad_prefix] at htop
  rw [← htop, cseLLR_succ_odd (show 3 + 1 ≤ 4 by decide) 4 (padWord 4 9 v') y 0]; congr 1
  rw [csePartialSum_top (by decide : 9 ≤ 2 ^ 4) (padWord 4 9 v') 0 ⟨8, by decide⟩,
    padWord_of_lt v' _ (by decide)]
  exact hv8

/-! ### 4. Example 4: Outer-Block Path Score, Reed–Muller Coset & FHT on $K'_{16}$ Phase $4$ -/

/-- Horizon and decoding windows at phases $\phi = 3$ and $\phi = 4$ of $K'_{16}$:
$h_4 = 8$, $\mathcal{D}_4 = \{3, 5, 6, 7\}$, and $\mathcal{D}_3 = \{3\}$. -/
theorem kernel16Prime_example_phase4_windows :
    windowHorizon transMat16Prime 4 = 8 ∧ decodingWindow transMat16Prime 4 = {3, 5, 6, 7} ∧
    decodingWindow transMat16Prime 3 = {3} := by
  have h3 := kernel16Prime_table_spec 3; have h4 := kernel16Prime_table_spec 4
  exact ⟨congrArg (fun p ↦ p.2.1) h4, congrArg (fun p ↦ p.2.2) h4, congrArg (fun p ↦ p.2.2) h3⟩

/-- Outer-block path-score identities for $K'_{16}$ at phase $\phi = 4$: step decomposition
$R_y(v_0^8) = R_y(v_0^7) + \tau(S_4^{(8)}, v_8)$, cumulative sum for $R_y(v_0^7)$, outer-block
decomposition via $S_2^{(1)}[\beta]$ and $v_4^7 F_2$, and the correlation-discrepancy / Fast
Hadamard Transform expansion. -/
theorem kernel16Prime_example_phase4_score_decomp (v : Fin 9 → ZMod 2)
    (vInit : Fin 8 → ZMod 2) (llr : Fin 16 → ℝ) :
    arikanPathScore 4 8 v llr =
      arikanPathScore 4 7 (fun k : Fin 8 ↦ v k.castSucc) llr +
        scPathPenalty (arikanLLR 4 8 (fun k : Fin 8 ↦ v k.castSucc) llr) (v 8) ∧
    arikanPathScore 4 7 vInit llr =
      (∑ j : Fin 8,
        scPathPenalty
          (arikanLLR 4 j.1 (fun k ↦ vInit ⟨k.1, Nat.lt_trans k.2 j.2⟩) llr) (vInit j)) ∧
    arikanPathScore 4 7 vInit llr =
      arikanPathScore 4 3 (fun k : Fin 4 ↦ vInit ⟨k.1, by omega⟩) llr +
        (∑ β : Fin 4,
          scPathPenalty (cseLLR 4 2 1 (padWord 4 8 vInit) llr β)
            (((fun r : Fin 4 ↦ vInit ⟨4 + r.1, by omega⟩) ᵥ* polarTransformMatrix 2) β)) ∧
    (∑ β : Fin 4,
        scPathPenalty (cseLLR 4 2 1 (padWord 4 8 vInit) llr β)
          (((fun r : Fin 4 ↦ vInit ⟨4 + r.1, by omega⟩) ᵥ* polarTransformMatrix 2) β)) =
      ((∑ β : Fin 4,
          (if (((fun r : Fin 4 ↦ vInit ⟨4 + r.1, by omega⟩) ᵥ*
              polarTransformMatrix 2) β) = 0
            then (1 : ℝ) else -1) * cseLLR 4 2 1 (padWord 4 8 vInit) llr β) -
        ∑ β : Fin 4, |cseLLR 4 2 1 (padWord 4 8 vInit) llr β|) / 2 := by
  refine ⟨arikanPathScore_succ 4 7 v llr, arikanPathScore_def 4 7 vInit llr, ?_, ?_⟩
  · rw [arikanPathScore_telescoping (t := 4) (h₀ := 3) (h₁ := 7) (by decide) vInit llr]; congr 1
    exact scScoreOuter_block (t := 4) (q := 2) (i := 4) (by decide) ⟨1, rfl⟩ (by decide) vInit llr
  · rw [← ellipsoidalWeight_def, ellipsoidalWeight_eq_half_sub]

/-- Explicit formula for the layer-$2$ intermediate LLR $S_2^{(1)}[\beta]$ in terms of
$(v_0^3 F_2)_\beta$ and the 4-element strided channel subvector
$(y_\beta, y_{\beta+4}, y_{\beta+8}, y_{\beta+12})$. -/
theorem kernel16Prime_example_phase4_cseLLR_eq (vInit : Fin 8 → ZMod 2)
    (llr : Fin 16 → ℝ) (β : Fin 4) :
    cseLLR 4 2 1 (padWord 4 8 vInit) llr β =
      arikanLLR 2 1
        (fun _ : Fin 1 ↦
          ((fun r : Fin 4 ↦ vInit ⟨r.1, by omega⟩) ᵥ* polarTransformMatrix 2) β)
        (fun k : Fin 4 ↦ llr ⟨β.1 + 4 * k.1, by omega⟩) := by
  rw [cseLLR_apply (by decide : 2 ≤ 4)]; congr 1; ext i
  rw [show i = ⟨0, by decide⟩ from Fin.ext (by have := i.2; omega),
    csePartialSum_apply (by decide : 2 ≤ 4) (by decide : 1 ≤ 2 ^ 2)]; congr 1; ext k
  rw [padWord_of_lt vInit _ (by dsimp; have := k.2; omega)]; congr 1; ext; simp

/-- Coset $\bar{\mathcal{Z}}_b = \{v_4^7 F_2 \mid v_4 = b, v_5^7 \in \mathbb{F}_2^3\}$ of length-4
polar codewords with leading input bit $v_4 = b$. -/
def kernel16Prime_example_rmCoset (b : ZMod 2) : Finset (Fin 4 → ZMod 2) :=
  Finset.univ.image fun w : Fin 3 → ZMod 2 ↦ vec4 b (w 0) (w 1) (w 2) ᵥ* polarTransformMatrix 2

/-- Reed–Muller coset characterization of $\bar{\mathcal{Z}}_b$: `kernel16Prime_example_rmCoset b`
has cardinality $8$ and equals the coset $b \cdot F_2[0] + \mathrm{RM}(1, 2)$, where
$\mathrm{RM}(1, 2) = \mathrm{span}_{\mathbb{F}_2}\{F_2[1], F_2[2], F_2[3]\}$ is the 3-dimensional
even-weight subspace $\{u \in \mathbb{F}_2^4 \mid \sum_{\beta=0}^3 u_\beta = 0\}$. -/
theorem kernel16Prime_example_rmCoset_eq_span (b : ZMod 2) :
    let r0 := polarTransformMatrix 2 0; let r1 := polarTransformMatrix 2 1
    let r2 := polarTransformMatrix 2 2; let r3 := polarTransformMatrix 2 3
    let rm12 : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
      Submodule.span (ZMod 2) ({r1, r2, r3} : Set (Fin 4 → ZMod 2))
    (kernel16Prime_example_rmCoset b).card = 8 ∧
    (∀ c : Fin 4 → ZMod 2,
      c ∈ kernel16Prime_example_rmCoset b ↔ ∃ u ∈ rm12, c = b • r0 + u) ∧
    (∀ u : Fin 4 → ZMod 2, u ∈ rm12 ↔ (∑ β : Fin 4, u β) = 0) := by
  intro r0 r1 r2 r3 rm12
  have hvec_decomp : ∀ w0 w1 w2 : ZMod 2,
      vec4 b w0 w1 w2 ᵥ* polarTransformMatrix 2 =
        b • r0 + (w0 • r1 + w1 • r2 + w2 • r3) := fun w0 w1 w2 ↦ by
    ext β; rw [Matrix.vecMul_eq_sum, Fin.sum_univ_four]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, vec4, r0, r1, r2, r3]
    ring
  have hspan_iff : ∀ u : Fin 4 → ZMod 2,
      u ∈ rm12 ↔ ∃ w0 w1 w2 : ZMod 2,
        w0 • r1 + w1 • r2 + w2 • r3 = u := by
    intro u
    simp only [rm12, Submodule.mem_span_insert, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨w0, z, ⟨w1, z1, ⟨w2, hw2⟩, hz⟩, hu⟩
      subst hw2; subst hz; subst hu
      exact ⟨w0, w1, w2, by abel⟩
    · rintro ⟨w0, w1, w2, rfl⟩
      exact ⟨w0, w1 • r2 + w2 • r3, ⟨w1, w2 • r3, ⟨w2, rfl⟩, rfl⟩, by abel⟩
  refine ⟨?_, ?_, ?_⟩
  · have hinj : Function.Injective fun w : Fin 3 → ZMod 2 ↦
        vec4 b (w 0) (w 1) (w 2) ᵥ* polarTransformMatrix 2 := fun w₁ w₂ heq ↦ by
      dsimp only at heq
      have hv := congrArg (· ᵥ* polarTransformMatrix 2) heq
      rw [vecMul_polarTransformMatrix_vecMul 2, vecMul_polarTransformMatrix_vecMul 2] at hv
      ext r; fin_cases r <;>
        first | exact congrFun hv 1 | exact congrFun hv 2 | exact congrFun hv 3
    rw [kernel16Prime_example_rmCoset, Finset.card_image_of_injective _ hinj, card_fin_fun_zmod2]
    rfl
  · intro c
    simp only [kernel16Prime_example_rmCoset, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨w, hc⟩ ↦ ⟨_, (hspan_iff _).mpr ⟨w 0, w 1, w 2, rfl⟩,
        hc ▸ hvec_decomp (w 0) (w 1) (w 2)⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    obtain ⟨w0, w1, w2, rfl⟩ := (hspan_iff u).mp hu
    exact ⟨![w0, w1, w2], hvec_decomp w0 w1 w2⟩
  · intro u
    rw [hspan_iff]
    have hrow := polarTransformMatrix_two_rows.2
    dsimp only [r1, r2, r3]; rw [hrow.1, hrow.2.1, hrow.2.2]
    constructor
    · rintro ⟨w0, w1, w2, rfl⟩
      fin_cases w0 <;> fin_cases w1 <;> fin_cases w2 <;> decide
    · intro hsum; refine ⟨u 1 + u 3, u 2 + u 3, u 3, ?_⟩
      have hu_eq : u = vec4 (u 0) (u 1) (u 2) (u 3) := by ext β; fin_cases β <;> rfl
      rw [Fin.sum_univ_four] at hsum; conv_rhs => rw [hu_eq]
      rcases zmod2_cases (u 0) with h0 | h0 <;> rcases zmod2_cases (u 1) with h1 | h1 <;>
        rcases zmod2_cases (u 2) with h2 | h2 <;> rcases zmod2_cases (u 3) with h3 | h3
      all_goals rw [h0, h1, h2, h3] at hsum ⊢
      all_goals first | exact absurd hsum (by decide) | (ext β; fin_cases β <;> decide)

/-- Fixed-prefix cancellation theorem: whenever two length-8 prefixes $v_0, v_1$ share the same
first four bits $v_0^3$, their intermediate LLR arrays $S_2^{(1)}[\beta]$ coincide and both
$R_y(v_0^3)$ and $-\frac{1}{2}\sum_{\beta=0}^3 |S_2^{(1)}[\beta]|$ cancel identically in
$R_y(v_0) - R_y(v_1)$. -/
theorem example_fht_abs_sum_cancel_fixed_prefix (v₀ v₁ : Fin 8 → ZMod 2)
    (hpref : ∀ k : Fin 4, v₀ ⟨k.1, by omega⟩ = v₁ ⟨k.1, by omega⟩) (llr : Fin 16 → ℝ) :
    cseLLR 4 2 1 (padWord 4 8 v₀) llr = cseLLR 4 2 1 (padWord 4 8 v₁) llr ∧
    arikanPathScore 4 7 v₀ llr - arikanPathScore 4 7 v₁ llr =
      ((∑ β : Fin 4,
          (if (((fun r : Fin 4 ↦ v₀ ⟨4 + r.1, by omega⟩) ᵥ* polarTransformMatrix 2) β) = 0
            then (1 : ℝ) else -1) * cseLLR 4 2 1 (padWord 4 8 v₀) llr β) -
        (∑ β : Fin 4,
          (if (((fun r : Fin 4 ↦ v₁ ⟨4 + r.1, by omega⟩) ᵥ* polarTransformMatrix 2) β) = 0
            then (1 : ℝ) else -1) * cseLLR 4 2 1 (padWord 4 8 v₀) llr β)) / 2 := by
  have hcse : cseLLR 4 2 1 (padWord 4 8 v₀) llr = cseLLR 4 2 1 (padWord 4 8 v₁) llr := by
    ext β
    rw [kernel16Prime_example_phase4_cseLLR_eq, kernel16Prime_example_phase4_cseLLR_eq,
      show (fun r : Fin 4 ↦ v₀ ⟨r.1, by omega⟩) = (fun r : Fin 4 ↦ v₁ ⟨r.1, by omega⟩) from
        funext hpref]
  refine ⟨hcse, ?_⟩
  have hd0 := (kernel16Prime_example_phase4_score_decomp (fun _ ↦ 0) v₀ llr).2.2.1
  have hd1 := (kernel16Prime_example_phase4_score_decomp (fun _ ↦ 0) v₁ llr).2.2.1
  rw [hd0, hd1, show (fun k : Fin 4 ↦ v₀ ⟨k.1, by omega⟩) =
      (fun k : Fin 4 ↦ v₁ ⟨k.1, by omega⟩) from funext hpref,
    ← hcse, add_sub_add_left_eq_sub]
  exact scScoreOuter_block_sub_eq (q := 2) _ _ _

/-- On $K_{16}$ at phase $\phi = 5$ ($\mathcal{D}_5 = \{5, 6, 7\}$, so $3 \notin \mathcal{D}_5$),
every candidate in $\widehat{\mathcal{Z}}_{5,8}(\widehat{u}_0^4)$ has the same prefix $v_0^3 =
\widehat{u}_0^3$, so $\sum_{\beta=0}^3 |S_2^{(1)}[\beta]|$ is unconditionally constant across
$\widehat{\mathcal{Z}}_{5,8}(\widehat{u}_0^4)$. -/
theorem kernel16_example_phase5_fht_abs_sum_const (uHat : Fin 5 → ZMod 2) (llr : Fin 16 → ℝ)
    {v₀ v₁ : Fin 8 → ZMod 2}
    (hv₀ : v₀ ∈ kernel16_example_zhat58 uHat) (hv₁ : v₁ ∈ kernel16_example_zhat58 uHat) :
    (∑ β : Fin 4, |cseLLR 4 2 1 (padWord 4 8 v₀) llr β|) =
      ∑ β : Fin 4, |cseLLR 4 2 1 (padWord 4 8 v₁) llr β| := by
  obtain ⟨w₀, -, rfl⟩ := Finset.mem_image.mp hv₀
  obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp hv₁
  have hpref : ∀ k : Fin 4,
      kernel16_example_zhat58_path uHat w₀ ⟨k.1, by omega⟩ =
        kernel16_example_zhat58_path uHat w₁ ⟨k.1, by omega⟩ := fun k ↦ by fin_cases k <;> rfl
  rw [(example_fht_abs_sum_cancel_fixed_prefix _ _ hpref llr).1]

private def intMax (a b : ℤ) : ℤ := if a ≤ b then b else a
private def intMin (a b : ℤ) : ℤ := if a ≤ b then a else b
private def intAbs (a : ℤ) : ℤ := if 0 ≤ a then a else -a

private lemma cast_intMax (a b : ℤ) : ((intMax a b : ℤ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  rw [intMax]; split_ifs with h
  · exact (max_eq_right (Int.cast_le.mpr h)).symm
  · exact (max_eq_left (le_of_lt (Int.cast_lt.mpr (not_le.mp h)))).symm
private lemma cast_intMin (a b : ℤ) : ((intMin a b : ℤ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  rw [intMin]; split_ifs with h
  · exact (min_eq_left (Int.cast_le.mpr h)).symm
  · exact (min_eq_right (le_of_lt (Int.cast_lt.mpr (not_le.mp h)))).symm
private lemma cast_intAbs (a : ℤ) : ((intAbs a : ℤ) : ℝ) = |(a : ℝ)| := by
  rw [intAbs]; split_ifs with h
  · exact (abs_of_nonneg (by exact_mod_cast h)).symm
  · rw [Int.cast_neg]; exact (abs_of_neg (by exact_mod_cast not_le.mp h)).symm

private def intMinSumQ (a b : ℤ) : ℤ := intMax (a + b) 0 - intMax a b
private lemma cast_intMinSumQ (a b : ℤ) :
    ((intMinSumQ a b : ℤ) : ℝ) = arikanMinSumQ (a : ℝ) (b : ℝ) := by
  rw [arikanMinSumQ_eq_max_sub, intMinSumQ, Int.cast_sub, cast_intMax, cast_intMax,
    Int.cast_add, Int.cast_zero]

private def intCheckNodeP (a b : ℤ) (u : ZMod 2) : ℤ := (if u = 0 then 1 else -1) * a + b
private lemma cast_intCheckNodeP (a b : ℤ) (u : ZMod 2) :
    ((intCheckNodeP a b u : ℤ) : ℝ) = arikanCheckNodeP (a : ℝ) (b : ℝ) u := by
  rw [arikanCheckNodeP_def, intCheckNodeP]; rcases zmod2_cases u with rfl | rfl <;> simp

private def intPenalty (S : ℤ) (v : ZMod 2) : ℤ := intMin ((if v = 0 then 1 else -1) * S) 0
private lemma cast_intPenalty (S : ℤ) (v : ZMod 2) :
    ((intPenalty S v : ℤ) : ℝ) = scPathPenalty (S : ℝ) v := by
  rw [scPathPenalty_eq_min, intPenalty, cast_intMin, Int.cast_zero]
  rcases zmod2_cases v with rfl | rfl <;> simp

private def intEvenHalf {t : ℕ} (y : Fin (2 ^ (t + 1)) → ℤ) (k : Fin (2 ^ t)) : ℤ :=
  y ⟨2 * k.1, by have := k.2; rw [pow_succ']; omega⟩
private def intOddHalf {t : ℕ} (y : Fin (2 ^ (t + 1)) → ℤ) (k : Fin (2 ^ t)) : ℤ :=
  y ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ']; omega⟩

private def intArikanLLR : (t i : ℕ) → (Fin i → ZMod 2) → (Fin (2 ^ t) → ℤ) → ℤ
  | 0, _, _, y => y ⟨0, Nat.one_pos⟩
  | t + 1, i, v, y =>
    let a := intArikanLLR t (i / 2)
      (fun k ↦ v ⟨2 * k.1, by have := k.2; omega⟩ + v ⟨2 * k.1 + 1, by have := k.2; omega⟩)
      (intEvenHalf y)
    let b := intArikanLLR t (i / 2)
      (fun k ↦ v ⟨2 * k.1 + 1, by have := k.2; omega⟩) (intOddHalf y)
    if hmod : i % 2 = 0 then intMinSumQ a b
    else intCheckNodeP a b (v ⟨2 * (i / 2), by omega⟩)

private lemma arikanLLR_reindex {t i₁ i₂ : ℕ} (hi : i₁ = i₂)
    (v₁ : Fin i₁ → ZMod 2) (v₂ : Fin i₂ → ZMod 2)
    (hv : ∀ k : Fin i₁, v₁ k = v₂ ⟨k.1, hi ▸ k.2⟩) (y : Fin (2 ^ t) → ℝ) :
    arikanLLR t i₁ v₁ y = arikanLLR t i₂ v₂ y := by subst hi; congr 1; exact funext hv

private lemma cast_intArikanLLR (t i : ℕ) (v : Fin i → ZMod 2) (y : Fin (2 ^ t) → ℤ) :
    ((intArikanLLR t i v y : ℤ) : ℝ) = arikanLLR t i v (fun k ↦ (y k : ℝ)) := by
  induction t generalizing i with
  | zero => rw [arikanLLR_zero]; rfl
  | succ t ih =>
    dsimp only [intArikanLLR]
    have heven : (fun k : Fin (2 ^ t) ↦ ((intEvenHalf y k : ℤ) : ℝ)) =
        evenHalf (fun k ↦ (y k : ℝ)) := by ext k; simp [evenHalf_apply, intEvenHalf]
    have hodd : (fun k : Fin (2 ^ t) ↦ ((intOddHalf y k : ℤ) : ℝ)) =
        oddHalf (fun k ↦ (y k : ℝ)) := by ext k; simp [oddHalf_apply, intOddHalf]
    by_cases hmod : i % 2 = 0
    · simp only [hmod, ↓reduceDIte]; rw [cast_intMinSumQ, ih, ih, heven, hodd]; symm
      rw [arikanLLR_reindex (by omega : i = 2 * (i / 2)) v (fun k ↦ v ⟨k.1, by omega⟩)
        (fun _ ↦ rfl), arikanLLR_succ_even]
    · simp only [hmod, ↓reduceDIte]; rw [cast_intCheckNodeP, ih, ih, heven, hodd]; symm
      rw [arikanLLR_reindex (by omega : i = 2 * (i / 2) + 1) v (fun k ↦ v ⟨k.1, by omega⟩)
        (fun _ ↦ rfl), arikanLLR_succ_odd]
private def intStepPenalty48 (v : Fin 9 → ZMod 2) (y : Fin 16 → ℤ) (k : Fin 9) : ℤ :=
  intPenalty (intArikanLLR 4 k.1 (fun j ↦ v ⟨j.1, Nat.lt_trans j.2 k.2⟩) y) (v k)
private def intPathScore48 (v : Fin 9 → ZMod 2) (y : Fin 16 → ℤ) : ℤ :=
  intStepPenalty48 v y 0 + intStepPenalty48 v y 1 + intStepPenalty48 v y 2 +
    intStepPenalty48 v y 3 + intStepPenalty48 v y 4 + intStepPenalty48 v y 5 +
    intStepPenalty48 v y 6 + intStepPenalty48 v y 7 + intStepPenalty48 v y 8
private lemma cast_intPathScore48 (v : Fin 9 → ZMod 2) (y : Fin 16 → ℤ) :
    ((intPathScore48 v y : ℤ) : ℝ) = arikanPathScore 4 8 v (fun k ↦ (y k : ℝ)) := by
  have hstep : ∀ k : Fin 9, ((intStepPenalty48 v y k : ℤ) : ℝ) = scPathPenalty
      (arikanLLR 4 k.1 (fun j ↦ v ⟨j.1, Nat.lt_trans j.2 k.2⟩) (fun m ↦ (y m : ℝ))) (v k) :=
    fun k ↦ by rw [intStepPenalty48, cast_intPenalty, cast_intArikanLLR]
  have hsum9 : (∑ k : Fin 9, scPathPenalty
      (arikanLLR 4 k.1 (fun j ↦ v ⟨j.1, Nat.lt_trans j.2 k.2⟩) (fun m ↦ (y m : ℝ))) (v k)) =
      ((intPathScore48 v y : ℤ) : ℝ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
    dsimp only [Fin.succ, intPathScore48]; push_cast; simp only [hstep]; dsimp; ring
  exact (arikanPathScore_def 4 8 v (fun m ↦ (y m : ℝ)) ▸ hsum9).symm
private def intCseLLR421 (vInit : Fin 8 → ZMod 2) (y : Fin 16 → ℤ) (β : Fin 4) : ℤ :=
  let c := vec4 (vInit 0 + vInit 1 + vInit 2 + vInit 3)
    (vInit 1 + vInit 3) (vInit 2 + vInit 3) (vInit 3) β
  intArikanLLR 2 1 (fun _ : Fin 1 ↦ c) (fun k : Fin 4 ↦ y ⟨β.1 + 4 * k.1, by omega⟩)
private lemma cast_intCseLLR421 (vInit : Fin 8 → ZMod 2) (y : Fin 16 → ℤ) (β : Fin 4) :
    ((intCseLLR421 vInit y β : ℤ) : ℝ) =
      cseLLR 4 2 1 (padWord 4 8 vInit) (fun k ↦ (y k : ℝ)) β := by
  rw [kernel16Prime_example_phase4_cseLLR_eq, intCseLLR421, cast_intArikanLLR]; congr 1; ext _
  have hF := polarTransformMatrix_two_rows
  rw [Matrix.vecMul_eq_sum, Fin.sum_univ_four]
  fin_cases β <;> simp [hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, vec4, add_assoc]

private def intAbsSum4 (vInit : Fin 8 → ZMod 2) (y : Fin 16 → ℤ) : ℤ :=
  intAbs (intCseLLR421 vInit y 0) + intAbs (intCseLLR421 vInit y 1) +
    intAbs (intCseLLR421 vInit y 2) + intAbs (intCseLLR421 vInit y 3)

private lemma cast_intAbsSum4 (vInit : Fin 8 → ZMod 2) (y : Fin 16 → ℤ) :
    ((intAbsSum4 vInit y : ℤ) : ℝ) =
      ∑ β : Fin 4, |cseLLR 4 2 1 (padWord 4 8 vInit) (fun k ↦ (y k : ℝ)) β| := by
  rw [Fin.sum_univ_four, intAbsSum4]; push_cast
  simp only [cast_intAbs, cast_intCseLLR421, add_assoc]; rfl

private def phase4Path (uPrev : Fin 4 → ZMod 2) (b v3 v5 v6 v7 : ZMod 2) : Fin 9 → ZMod 2 :=
  vec9 (uPrev 0) (uPrev 1) (uPrev 2) v3 (uPrev 3) v5 v6 v7 b

private def ex4Y2Z : Fin 16 → ℤ :=
  vec16 10 (-7) (-10) (-2) (-3) (-3) 0 (-7) 7 (-8) 8 3 (-9) (-10) (-8) (-4)
private def ex4UPrev : Fin 4 → ZMod 2 := fun k ↦ if k.1 = 2 then 1 else 0
private def ex4True2 (p : Fin 9 → ZMod 2) : ℤ := 2 * intPathScore48 p ex4Y2Z
private def ex4Omit2 (p : Fin 9 → ZMod 2) : ℤ :=
  2 * intPathScore48 p ex4Y2Z + intAbsSum4 (fun k : Fin 8 ↦ p k.castSucc) ex4Y2Z

private lemma ex4_ubs (a1 a2 a3 a4 : ZMod 2) :
    ex4True2 (phase4Path ex4UPrev 0 a1 a2 a3 a4) ≤ -14 ∧
    ex4True2 (phase4Path ex4UPrev 1 a1 a2 a3 a4) ≤ -6 ∧
    ex4Omit2 (phase4Path ex4UPrev 0 a1 a2 a3 a4) ≤ 12 ∧
    ex4Omit2 (phase4Path ex4UPrev 1 a1 a2 a3 a4) ≤ 22 := by
  fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> fin_cases a4 <;> decide

private lemma ex4_abs_vals :
    intAbsSum4 (fun _ ↦ 0) (vec16 2 0 0 0 3 0 0 0 2 0 0 0 3 0 0 0) = 5 ∧
    intAbsSum4 (fun k ↦ if k.1 = 3 then 1 else 0)
      (vec16 2 0 0 0 3 0 0 0 2 0 0 0 3 0 0 0) = 1 ∧
    ex4True2 (phase4Path ex4UPrev 0 0 1 1 1) = -14 ∧
    ex4True2 (phase4Path ex4UPrev 1 1 1 1 0) = -6 ∧
    ex4Omit2 (phase4Path ex4UPrev 0 1 1 1 0) = 12 ∧
    ex4Omit2 (phase4Path ex4UPrev 1 1 1 1 0) = 22 := by decide

private lemma wpBranch_phase4_eq
    (T : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) (ZMod 2)) (hTu : IsUnit T)
    (hT : T = transMat16Prime) (φ : Fin (2 ^ 4)) (hφ : φ.1 = 4)
    (hhor : windowHorizon T φ = 8) (uPrev : Fin φ.1 → ZMod 2)
    (hu : ∀ k : Fin φ.1, uPrev k = ex4UPrev ⟨k.1, Nat.lt_of_lt_of_eq k.2 hφ⟩) (b : ZMod 2) :
    (wpBranchPathFinset T φ uPrev b).map (castHorizonPath hhor).toEmbedding =
      Finset.univ.image (fun t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ↦
        phase4Path ex4UPrev b t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_) ?_
  · obtain ⟨⟨v3, v5, v6, v7⟩, -, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_map]
    let q := phase4Path ex4UPrev b v3 v5 v6 v7
    let v := (castHorizonPath hhor).symm q
    have hv_cast : castHorizonPath hhor v = q := (castHorizonPath hhor).apply_symm_apply q
    refine ⟨v, ?_, hv_cast⟩
    rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff]
    refine ⟨fun ψ hψ ↦ ?_, ?_⟩
    · rw [sum_windowHorizon_eq_vecMul_padTo16 T φ hhor v (le_of_lt hψ),
        hv_cast, hT, vecMul_transMat16Prime_apply, hu ⟨ψ.1, hψ⟩]
      have hψ4 : ψ.1 < 4 := Nat.lt_of_lt_of_eq hψ hφ
      fin_cases ψ <;> dsimp at hψ4 <;> first | omega | rfl
    · rw [sum_windowHorizon_eq_vecMul_padTo16 T φ hhor v le_rfl,
        hv_cast, hT, vecMul_transMat16Prime_apply]
      have hφ_eq : (φ : Fin 16) = 4 := Fin.ext hφ
      rw [hφ_eq]; rfl
  · rw [Finset.card_map, card_wpBranchPathFinset hTu φ uPrev b, hhor, hφ,
      Finset.card_image_of_injective]
    · simp [Fintype.card_prod, ZMod.card]
    · rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ h
      exact Prod.ext (congrFun h 3) (Prod.ext (congrFun h 5)
        (Prod.ext (congrFun h 6) (congrFun h 7)))

private lemma phase4_sup_branch
    (T : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) (ZMod 2)) (hTu : IsUnit T)
    (hT : T = transMat16Prime) (φ : Fin (2 ^ 4)) (hφ : φ.1 = 4)
    (hhor : windowHorizon T φ = 8) (uPrev : Fin φ.1 → ZMod 2)
    (hu : ∀ k : Fin φ.1, uPrev k = ex4UPrev ⟨k.1, Nat.lt_of_lt_of_eq k.2 hφ⟩) (b : ZMod 2)
    (f : (Fin (windowHorizon T φ + 1) → ZMod 2) → ℝ) (g : (Fin 9 → ZMod 2) → ℤ)
    (hg : ∀ v, f v = (g (castHorizonPath hhor v) : ℝ) / 2)
    (zMax : ℤ) (t₀ : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (hub : ∀ a1 a2 a3 a4 : ZMod 2, g (phase4Path ex4UPrev b a1 a2 a3 a4) ≤ zMax)
    (hatt : g (phase4Path ex4UPrev b t₀.1 t₀.2.1 t₀.2.2.1 t₀.2.2.2) = zMax) :
    (wpBranchPathFinset T φ uPrev b).sup' (wpBranchPathFinset_nonempty hTu φ uPrev b) f =
      (zMax : ℝ) / 2 := by
  have hS := wpBranchPathFinset_nonempty hTu φ uPrev b
  have hmap := wpBranch_phase4_eq T hTu hT φ hφ hhor uPrev hu b
  refine le_antisymm ((Finset.sup'_le_iff hS _).mpr fun v hv ↦ ?_) ?_
  · have hmem : castHorizonPath hhor v ∈
        Finset.univ.image (fun t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ↦
          phase4Path ex4UPrev b t.1 t.2.1 t.2.2.1 t.2.2.2) := by
      rw [← hmap]; exact Finset.mem_map_of_mem _ hv
    obtain ⟨⟨a1, a2, a3, a4⟩, -, heq⟩ := Finset.mem_image.mp hmem
    rw [hg v, ← heq]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (hub a1 a2 a3 a4)) (by norm_num)
  · have hmem_img : phase4Path ex4UPrev b t₀.1 t₀.2.1 t₀.2.2.1 t₀.2.2.2 ∈
        (wpBranchPathFinset T φ uPrev b).map (castHorizonPath hhor).toEmbedding := by
      rw [hmap]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t₀)
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := Finset.mem_map.mp hmem_img
    have hv₀_cast : castHorizonPath hhor v₀ =
        phase4Path ex4UPrev b t₀.1 t₀.2.1 t₀.2.2.1 t₀.2.2.2 := hv₀_eq
    calc (zMax : ℝ) / 2
        = f v₀ := by rw [hg v₀, hv₀_cast, hatt]
      _ ≤ _ := Finset.le_sup' f hv₀

/-- Counterexample to unconditional cancellation of $\sum_{\beta=0}^3 |S_2^{(1)}[\beta]|$ on
$K'_{16}$ at phase $\phi = 4$ ($\mathcal{D}_4 = \{3, 5, 6, 7\}$):
1. Varying $v_3 \in \{0, 1\}$ changes $\sum_{\beta=0}^3 |S_2^{(1)}[\beta]|$ from $5$ to $1$ on
   $y_1 = (2, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0)$.
2. On $y_2 = (10, -7, -10, -2, -3, -3, 0, -7, 7, -8, 8, 3, -9, -10, -8, -4)$ and
   $\widehat{u}_0^3 = (0, 0, 1, 0)$, the true window-processed LLR $\mathbf{S}_{1,4}$ equals $-4$,
   whereas omitting $-\frac{1}{2}\sum_{\beta=0}^3 |S_2^{(1)}[\beta]|$ shifts the branch-supremum
   difference to $-5 \ne -4$. -/
theorem kernel16Prime_example_phase4_abs_sum_counterexample :
    let y₁ : Fin 16 → ℝ := vec16 2 0 0 0 3 0 0 0 2 0 0 0 3 0 0 0
    let vInit₀ : Fin 8 → ZMod 2 := fun _ ↦ 0
    let vInit₁ : Fin 8 → ZMod 2 := fun k ↦ if k.1 = 3 then 1 else 0
    let y₂ : Fin 16 → ℝ :=
      vec16 10 (-7) (-10) (-2) (-3) (-3) 0 (-7) 7 (-8) 8 3 (-9) (-10) (-8) (-4)
    let W : ZMod 2 → ℝ → ℝ := fun b y ↦ if b = 0 then Real.exp y else 1
    let uPrev : Fin 4 → ZMod 2 := fun k ↦ if k.1 = 2 then 1 else 0
    let omitScore (p : Fin 9 → ZMod 2) : ℝ :=
      arikanPathScore 4 8 p y₂ +
        (∑ β : Fin 4,
          |cseLLR 4 2 1 (padWord 4 8 (fun k : Fin 8 ↦ p k.castSucc)) y₂ β|) / 2
    (∑ β : Fin 4, |cseLLR 4 2 1 (padWord 4 8 vInit₀) y₁ β|) = 5 ∧
    (∑ β : Fin 4, |cseLLR 4 2 1 (padWord 4 8 vInit₁) y₁ β|) = 1 ∧
    windowApproxBitLLR (t := 4) W kernel16Prime 4 uPrev y₂ = -4 ∧
    ((wpBranchPathFinset transMat16Prime 4 uPrev 0).sup'
        (wpBranchPathFinset_nonempty isUnit_transMat16Prime 4 uPrev 0)
        (fun v ↦ omitScore (castHorizonPath kernel16Prime_example_phase4_windows.1 v)) -
      (wpBranchPathFinset transMat16Prime 4 uPrev 1).sup'
        (wpBranchPathFinset_nonempty isUnit_transMat16Prime 4 uPrev 1)
        (fun v ↦ omitScore (castHorizonPath kernel16Prime_example_phase4_windows.1 v))) = -5 := by
  intro y₁ vInit₀ vInit₁ y₂ W uPrev omitScore
  let y₁Z : Fin 16 → ℤ := vec16 2 0 0 0 3 0 0 0 2 0 0 0 3 0 0 0
  have hy₁ : y₁ = fun k ↦ (y₁Z k : ℝ) := by dsimp only [y₁Z]; rw [vec16_intCast]; norm_num [y₁]
  have hy₂ : y₂ = fun k ↦ (ex4Y2Z k : ℝ) := by
    dsimp only [ex4Y2Z]; rw [vec16_intCast]; norm_num [y₂]
  have hllr_W : (fun k : Fin 16 ↦ Real.log (W 0 (y₂ k) / W 1 (y₂ k))) = y₂ := by
    ext k; simp [W, Real.log_exp]
  obtain ⟨hv1, hv2, ht0_att, ht1_att, ho0_att, ho1_att⟩ := ex4_abs_vals
  have hpart1 : (∑ β : Fin 4, |cseLLR 4 2 1 (padWord 4 8 vInit₀) y₁ β|) = 5 := by
    rw [hy₁]; exact (cast_intAbsSum4 vInit₀ y₁Z).symm.trans (by exact_mod_cast hv1)
  have hpart2 : (∑ β : Fin 4, |cseLLR 4 2 1 (padWord 4 8 vInit₁) y₁ β|) = 1 := by
    rw [hy₁]; exact (cast_intAbsSum4 vInit₁ y₁Z).symm.trans (by exact_mod_cast hv2)
  have hgTrue2 : ∀ p : Fin 9 → ZMod 2, arikanPathScore 4 8 p y₂ = (ex4True2 p : ℝ) / 2 :=
    fun p ↦ by
      dsimp only [ex4True2]; rw [Int.cast_mul, Int.cast_ofNat, hy₂, cast_intPathScore48]
      change arikanPathScore 4 8 p (fun k ↦ (ex4Y2Z k : ℝ)) = _; ring
  have hgOmit2 : ∀ p : Fin 9 → ZMod 2, omitScore p = (ex4Omit2 p : ℝ) / 2 := fun p ↦ by
    dsimp only [omitScore, ex4Omit2]
    rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hy₂, cast_intPathScore48, cast_intAbsSum4]
    change arikanPathScore 4 8 p (fun k ↦ (ex4Y2Z k : ℝ)) + (∑ β : Fin 4,
      |cseLLR 4 2 1 (padWord 4 8 (fun k : Fin 8 ↦ p k.castSucc)) (fun k ↦ (ex4Y2Z k : ℝ)) β|) /
      2 = _; ring
  have hhor_T : windowHorizon (transitionMatrix (t := 4) kernel16Prime) (4 : Fin (2 ^ 4)) = 8 := by
    rw [transitionMatrix_kernel16Prime]; exact kernel16Prime_example_phase4_windows.1
  have hgTrue_T : ∀ v, arikanPathScore 4
        (windowHorizon (transitionMatrix (t := 4) kernel16Prime) (4 : Fin (2 ^ 4))) v
        (fun k ↦ Real.log (W 0 (y₂ k) / W 1 (y₂ k))) =
      (ex4True2 (castHorizonPath hhor_T v) : ℝ) / 2 := fun v ↦ by
    rw [arikanPathScore_castHorizon (t := 4) hhor_T]
    exact (congrArg (arikanPathScore 4 8 (castHorizonPath hhor_T v)) hllr_W).trans (hgTrue2 _)
  have htrue0 := phase4_sup_branch (transitionMatrix (t := 4) kernel16Prime)
    (isUnit_transitionMatrix isUnit_kernel16Prime) transitionMatrix_kernel16Prime
    (4 : Fin (2 ^ 4)) rfl hhor_T uPrev (fun _ ↦ rfl) 0 _ ex4True2 hgTrue_T (-14) (0, 1, 1, 1)
    (fun a b c d ↦ (ex4_ubs a b c d).1) ht0_att
  have htrue1 := phase4_sup_branch (transitionMatrix (t := 4) kernel16Prime)
    (isUnit_transitionMatrix isUnit_kernel16Prime) transitionMatrix_kernel16Prime
    (4 : Fin (2 ^ 4)) rfl hhor_T uPrev (fun _ ↦ rfl) 1 _ ex4True2 hgTrue_T (-6) (1, 1, 1, 0)
    (fun a b c d ↦ (ex4_ubs a b c d).2.1) ht1_att
  have homit0 := phase4_sup_branch transMat16Prime isUnit_transMat16Prime rfl
    (4 : Fin 16) rfl kernel16Prime_example_phase4_windows.1 uPrev (fun _ ↦ rfl) 0
    (fun v ↦ omitScore (castHorizonPath kernel16Prime_example_phase4_windows.1 v))
    ex4Omit2 (fun v ↦ hgOmit2 _) 12 (1, 1, 1, 0) (fun a b c d ↦ (ex4_ubs a b c d).2.2.1) ho0_att
  have homit1 := phase4_sup_branch transMat16Prime isUnit_transMat16Prime rfl
    (4 : Fin 16) rfl kernel16Prime_example_phase4_windows.1 uPrev (fun _ ↦ rfl) 1
    (fun v ↦ omitScore (castHorizonPath kernel16Prime_example_phase4_windows.1 v))
    ex4Omit2 (fun v ↦ hgOmit2 _) 22 (1, 1, 1, 0) (fun a b c d ↦ (ex4_ubs a b c d).2.2.2) ho1_att
  have hwin := windowApproxBitLLR_eq_sub (t := 4) W kernel16Prime isUnit_kernel16Prime 4 uPrev y₂
  refine ⟨hpart1, hpart2, by linarith [hwin, htrue0, htrue1], by linarith [homit0, homit1]⟩

/-! ### 5. Example 5: Recursive Maximum Computation on $K_{16}$ at Phases $7$–$10$ -/

/-- Constant horizon $h_7 = h_8 = h_9 = h_{10} = 10$ and monotonically shrinking decoding windows
$\mathcal{D}_7 = \{5, 6, 7\}$, $\mathcal{D}_8 = \{6, 7\}$, $\mathcal{D}_9 = \{7\}$, and
$\mathcal{D}_{10} = \emptyset$ for $K_{16}$. -/
theorem kernel16_example_recMax_windows :
    windowHorizon transMat16 7 = 10 ∧ windowHorizon transMat16 8 = 10 ∧
    windowHorizon transMat16 9 = 10 ∧ windowHorizon transMat16 10 = 10 ∧
    decodingWindow transMat16 7 = {5, 6, 7} ∧ decodingWindow transMat16 8 = {6, 7} ∧
    decodingWindow transMat16 9 = {7} ∧ decodingWindow transMat16 10 = ∅ := by
  have h7 := kernel16_table_spec 7; have h8 := kernel16_table_spec 8
  have h9 := kernel16_table_spec 9; have h10 := kernel16_table_spec 10
  exact ⟨congrArg (fun p ↦ p.2.1) h7, congrArg (fun p ↦ p.2.1) h8,
    congrArg (fun p ↦ p.2.1) h9, congrArg (fun p ↦ p.2.1) h10,
    congrArg (fun p ↦ p.2.2) h7, congrArg (fun p ↦ p.2.2) h8,
    congrArg (fun p ↦ p.2.2) h9, congrArg (fun p ↦ p.2.2) h10⟩

/-- Input-symbol transition formulas $u_7 = v_5 + v_6 + v_{10}$, $u_8 = v_5$, $u_9 = v_6$, and
$u_{10} = v_7$ for $K_{16}$ across phases $7$–$10$. -/
theorem kernel16_example_recMax_transitions (v : Fin 16 → ZMod 2) :
    (v ᵥ* transMat16) 7 = v 5 + v 6 + v 10 ∧ (v ᵥ* transMat16) 8 = v 5 ∧
    (v ᵥ* transMat16) 9 = v 6 ∧ (v ᵥ* transMat16) 10 = v 7 := by
  simp only [vecMul_transMat16_apply]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit 11-bit candidate path in $\mathcal{Z}_7$ for $K_{16}$ parameterized by
$(v_5, v_6, v_7, v_{10}) \in \mathbb{F}_2^4$. -/
def kernel16_example_phase7_path (uPrev7 : Fin 7 → ZMod 2)
    (v5 v6 v7 v10 : ZMod 2) : Fin 11 → ZMod 2 :=
  vec11 (uPrev7 0) (uPrev7 1) (uPrev7 2) (uPrev7 3) (uPrev7 4)
    v5 v6 v7 (uPrev7 5) (uPrev7 6 + v6) v10

/-- Base initialization $M_3[(v_5 + v_6 + v_{10}).v_5.v_6.v_7] = R_y(v_0^{10})$ and first
pairwise-maximization step $M_2[(v_5 + v_6 + v_{10}).v_5.v_6] = \max_{v_7 \in \mathbb{F}_2}
R_y(v_0^{10})$ for $K_{16}$ at phase $\phi = 7, q = 3$. -/
theorem kernel16_example_recMax_base_and_step (uPrev7 : Fin 7 → ZMod 2)
    (llr : Fin 16 → ℝ) (v5 v6 v7 v10 : ZMod 2) :
    recMaxCompute (t := 4) transMat16 7 uPrev7 llr 3 (by decide) 3 le_rfl
        ![v5 + v6 + v10, v5, v6, v7] =
      arikanPathScore 4 10 (kernel16_example_phase7_path uPrev7 v5 v6 v7 v10) llr ∧
    recMaxCompute (t := 4) transMat16 7 uPrev7 llr 3 (by decide) 2 (by decide)
        ![v5 + v6 + v10, v5, v6] =
      max (arikanPathScore 4 10 (kernel16_example_phase7_path uPrev7 v5 v6 0 v10) llr)
          (arikanPathScore 4 10 (kernel16_example_phase7_path uPrev7 v5 v6 1 v10) llr) := by
  have hbase : ∀ b7 : ZMod 2,
      recMaxCompute (t := 4) transMat16 7 uPrev7 llr 3 (by decide) 3 le_rfl
          ![v5 + v6 + v10, v5, v6, b7] =
        arikanPathScore 4 10 (kernel16_example_phase7_path uPrev7 v5 v6 b7 v10) llr := fun b7 ↦ by
    have hhor10 : windowHorizon transMat16 ⟨(7 : Fin 16).1 + 3, by decide⟩ =
        windowHorizon transMat16 7 :=
      kernel16_example_recMax_windows.2.2.2.1.trans kernel16_example_recMax_windows.1.symm
    let p := kernel16_example_phase7_path uPrev7 v5 v6 b7 v10
    let w := (castHorizonPath kernel16_example_recMax_windows.1).symm p
    have hw_cast : castHorizonPath kernel16_example_recMax_windows.1 w = p :=
      (castHorizonPath kernel16_example_recMax_windows.1).apply_symm_apply p
    have hw_mem : w ∈ recMaxBranchFinset transMat16 7 uPrev7 3 (by decide)
        ![v5 + v6 + v10, v5, v6, b7] := by
      rw [mem_recMaxBranchFinset_iff, mem_wpPathFinset_iff]
      refine ⟨fun ψ hψ ↦ ?_, fun r ↦ ?_⟩
      · rw [sum_windowHorizon_eq_vecMul_padTo16 transMat16 7 kernel16_example_recMax_windows.1 w
            (le_of_lt hψ), hw_cast, vecMul_transMat16_apply]
        change ψ.1 < 7 at hψ
        fin_cases ψ <;> dsimp at hψ <;> try omega
        all_goals try rfl
        change v6 + (uPrev7 6 + v6) = uPrev7 6
        rw [add_comm (uPrev7 6) v6, ← add_assoc, zmod2_add_self, zero_add]
      · have hr_le : (⟨(7 : Fin 16).1 + r.1, by omega⟩ : Fin 16).1 ≤ 10 := by
          have := r.2; dsimp; omega
        have hsum10 := sum_windowHorizon_eq_vecMul_padTo16 transMat16 10
          kernel16_example_recMax_windows.2.2.2.1 ((castHorizonPath hhor10).symm w) hr_le
        have hcast_eq : castHorizonPath kernel16_example_recMax_windows.2.2.2.1
            ((castHorizonPath hhor10).symm w) = p := by
          ext s; rw [castHorizonPath_apply, ← hw_cast]
          have hs_inv := congrFun ((castHorizonPath hhor10).apply_symm_apply w)
            ⟨s.1, by rw [kernel16_example_recMax_windows.1]; exact s.2⟩
          rw [castHorizonPath_apply] at hs_inv
          exact hs_inv.trans (castHorizonPath_apply kernel16_example_recMax_windows.1 w s).symm
        have hsum_eq : (∑ s : Fin (windowHorizon transMat16 7 + 1),
            w s * transMat16
              ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (by decide) transMat16 7)⟩
              ⟨(7 : Fin 16).1 + r.1, by omega⟩) =
            (padTo16 p ᵥ* transMat16) ⟨(7 : Fin 16).1 + r.1, by omega⟩ := by
          rw [← hcast_eq, ← hsum10]
          let e : Fin (windowHorizon transMat16 10 + 1) ≃
              Fin (windowHorizon transMat16 7 + 1) := finCongr (congrArg (· + 1) hhor10)
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hs_inv := congrFun ((castHorizonPath hhor10).apply_symm_apply w) (e s)
          rw [castHorizonPath_apply] at hs_inv
          exact congrArg (· * _) hs_inv.symm
        rw [hsum_eq, vecMul_transMat16_apply]; fin_cases r <;> rfl
    have hcard : (recMaxBranchFinset transMat16 7 uPrev7 3 (by decide)
        ![v5 + v6 + v10, v5, v6, b7]).card = 1 := by
      rw [recMaxBranchFinset_eq_map_wpBranchPathFinset transMat16 7 uPrev7 3 (by decide) hhor10,
        Finset.card_map, card_wpBranchPathFinset isUnit_transMat16 ⟨(7 : Fin 16).1 + 3, by decide⟩]
      change 2 ^ (windowHorizon transMat16 10 - 10) = 1
      rw [kernel16_example_recMax_windows.2.2.2.1]; rfl
    have hsing : recMaxBranchFinset transMat16 7 uPrev7 3 (by decide)
        ![v5 + v6 + v10, v5, v6, b7] = {w} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
      rw [hz] at hw_mem ⊢; rw [Finset.mem_singleton.mp hw_mem]
    rw [recMaxCompute_base,
      recMaxSpec_eq_sup' (t := 4) isUnit_transMat16 7 uPrev7 llr 3 (by decide) hhor10]
    simp only [hsing, Finset.sup'_singleton]
    rw [arikanPathScore_castHorizon (t := 4) kernel16_example_recMax_windows.1 w llr, hw_cast]
  refine ⟨hbase v7, ?_⟩
  rw [recMaxCompute_step (t := 4) transMat16 7 uPrev7 llr 3 (by decide)
    (show 2 + 1 ≤ 3 by decide)]
  have hs : ∀ b : ZMod 2,
      Fin.snoc ![v5 + v6 + v10, v5, v6] b = ![v5 + v6 + v10, v5, v6, b] :=
    fun b ↦ funext fun r ↦ by fin_cases r <;> rfl
  rw [hs 0, hs 1, hbase 0, hbase 1]

private lemma extendUPrev_snoc {m i : ℕ} (uPrev : Fin m → ZMod 2)
    (uMid : Fin i → ZMod 2) (x : ZMod 2) :
    extendUPrev uPrev (Fin.snoc uMid x) = Fin.snoc (extendUPrev uPrev uMid) x := by
  ext ⟨k, hk⟩
  by_cases hkm : k < m
  · have h1 : (⟨k, hk⟩ : Fin (m + (i + 1))) = (⟨k, by omega⟩ : Fin (m + i)).castSucc := rfl
    conv_rhs => rw [h1, snoc_castSucc_const]
    rw [extendUPrev_of_lt _ _ ⟨k, hk⟩ hkm, extendUPrev_of_lt _ _ _ hkm]
  · by_cases hkmi : k < m + i
    · let r : Fin i := ⟨k - m, by omega⟩
      have h1 : (⟨k, hk⟩ : Fin (m + (i + 1))) = ⟨m + r.castSucc.1, by omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      have h2 : (⟨k, hk⟩ : Fin (m + (i + 1))) = (⟨m + r.1, by omega⟩ : Fin (m + i)).castSucc :=
        Fin.ext (by dsimp [r]; omega)
      conv_lhs => rw [h1, extendUPrev_add _ _ r.castSucc, snoc_castSucc_const]
      conv_rhs => rw [h2, snoc_castSucc_const, extendUPrev_add]
    · have h1 : (⟨k, hk⟩ : Fin (m + (i + 1))) = ⟨m + (Fin.last i).1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨k, hk⟩ : Fin (m + (i + 1))) = Fin.last (m + i) := Fin.ext (by dsimp; omega)
      conv_lhs => rw [h1, extendUPrev_add _ _ (Fin.last i), snoc_last_const]
      rw [h2]; exact (@Fin.snoc_last (m + i) (fun _ ↦ ZMod 2) x (extendUPrev uPrev uMid)).symm

/-- One-subtraction LLR extraction for $K_{16}$ across phases $7, 8, 9, 10$ via the
recursive maximum array $M_i = \mathrm{recMaxCompute}$ at $\phi = 7, q = 3$. -/
theorem kernel16_example_recMax_llrs {Y : Type*} (W : ZMod 2 → Y → ℝ)
    (uPrev7 : Fin 7 → ZMod 2) (uHat7 uHat8 uHat9 : ZMod 2) (yOut : Fin 16 → Y) :
    let llr : Fin 16 → ℝ := fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))
    let M (i : ℕ) (hi : i ≤ 3) (uBar : Fin (i + 1) → ZMod 2) : ℝ :=
      recMaxCompute (t := 4) transMat16 7 uPrev7 llr 3 (by decide) i hi uBar
    windowApproxBitLLR (t := 4) W kernel16 7 uPrev7 yOut =
        M 0 (by decide) ![0] - M 0 (by decide) ![1] ∧
      windowApproxBitLLR (t := 4) W kernel16 8 (Fin.snoc uPrev7 uHat7) yOut =
        M 1 (by decide) ![uHat7, 0] - M 1 (by decide) ![uHat7, 1] ∧
      windowApproxBitLLR (t := 4) W kernel16 9
          (Fin.snoc (Fin.snoc uPrev7 uHat7) uHat8) yOut =
        M 2 (by decide) ![uHat7, uHat8, 0] - M 2 (by decide) ![uHat7, uHat8, 1] ∧
      windowApproxBitLLR (t := 4) W kernel16 10
          (Fin.snoc (Fin.snoc (Fin.snoc uPrev7 uHat7) uHat8) uHat9) yOut =
        M 3 (by decide) ![uHat7, uHat8, uHat9, 0] -
          M 3 (by decide) ![uHat7, uHat8, uHat9, 1] := by
  intro llr M
  have hhor : windowHorizon (transitionMatrix (t := 4) kernel16) ⟨7 + 3, by decide⟩ =
      windowHorizon (transitionMatrix (t := 4) kernel16) 7 := by
    rw [transitionMatrix_kernel16]
    exact kernel16_example_recMax_windows.2.2.2.1.trans kernel16_example_recMax_windows.1.symm
  have hgen := fun (i : ℕ) (hi : i ≤ 3) (uMid : Fin i → ZMod 2) ↦
    windowApproxBitLLR_eq_recMaxCompute_sub (t := 4) W kernel16 isUnit_kernel16 7 uPrev7 yOut
      3 (by decide) hhor i hi uMid
  dsimp only at hgen; simp_rw [transitionMatrix_kernel16] at hgen
  have hext0 : extendUPrev uPrev7 (![] : Fin 0 → ZMod 2) = uPrev7 :=
    funext fun k ↦ extendUPrev_of_lt uPrev7 ![] k k.2
  have hs0 : ∀ b : ZMod 2, Fin.snoc (![] : Fin 0 → ZMod 2) b = ![b] :=
    fun b ↦ funext fun r ↦ by fin_cases r; rfl
  have hs1 : ∀ a b : ZMod 2, Fin.snoc ![a] b = ![a, b] :=
    fun a b ↦ funext fun r ↦ by fin_cases r <;> rfl
  have hs2 : ∀ a b c : ZMod 2, Fin.snoc ![a, b] c = ![a, b, c] :=
    fun a b c ↦ funext fun r ↦ by fin_cases r <;> rfl
  have hs3 : ∀ a b c d : ZMod 2, Fin.snoc ![a, b, c] d = ![a, b, c, d] :=
    fun a b c d ↦ funext fun r ↦ by fin_cases r <;> rfl
  refine ⟨by have h0 := hgen 0 (by decide) ![]; rwa [hext0, hs0 0, hs0 1] at h0, ?_, ?_, ?_⟩
  · have h1 := hgen 1 (by decide) ![uHat7]
    change windowApproxBitLLR (t := 4) W kernel16 8 (extendUPrev uPrev7 ![uHat7]) yOut = _ at h1
    rwa [← hs0 uHat7, extendUPrev_snoc, hext0, hs0 uHat7, hs1 uHat7 0, hs1 uHat7 1] at h1
  · have h2 := hgen 2 (by decide) ![uHat7, uHat8]
    change windowApproxBitLLR (t := 4) W kernel16 9
      (extendUPrev uPrev7 ![uHat7, uHat8]) yOut = _ at h2
    rwa [← hs1 uHat7 uHat8, extendUPrev_snoc, ← hs0 uHat7, extendUPrev_snoc, hext0,
      hs0 uHat7, hs1 uHat7 uHat8, hs2 uHat7 uHat8 0, hs2 uHat7 uHat8 1] at h2
  · have h3 := hgen 3 (by decide) ![uHat7, uHat8, uHat9]
    change windowApproxBitLLR (t := 4) W kernel16 10
      (extendUPrev uPrev7 ![uHat7, uHat8, uHat9]) yOut = _ at h3
    rwa [← hs2 uHat7 uHat8 uHat9, extendUPrev_snoc, ← hs1 uHat7 uHat8, extendUPrev_snoc,
      ← hs0 uHat7, extendUPrev_snoc, hext0, hs0 uHat7, hs1 uHat7 uHat8, hs2 uHat7 uHat8 uHat9,
      hs3 uHat7 uHat8 uHat9 0, hs3 uHat7 uHat8 uHat9 1] at h3

end Papers.arxiv_2010_07884
