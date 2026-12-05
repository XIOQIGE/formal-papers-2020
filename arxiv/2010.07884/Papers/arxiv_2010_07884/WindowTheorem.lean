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
public import Papers.arxiv_2010_07884.WindowDecoding

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Window Processing Theorems in the Probability and LLR Domains (Sections III-B & III-C)

Sections III-B and III-C of Grigorii Trofimiuk and Peter Trifonov, *"Window Processing of Binary
Polarization Kernels"* (`arXiv:2010.07884v2`): canonical & minimum-span decoding windows, Theorem 1
(`theoremWindow`, Eq. (14)), max-log & LLR window processing
(`windowApproxBitLLR_eq_polarApproxBitLLR`, Eqs. (16)--(17)), and the repaired final-step nonzero
penalty bound (`card_nonzero_last_scPathPenalty_le`).
-/

public section

open scoped BigOperators Matrix
open Finset Matrix InformationTheory

namespace Papers.arxiv_2010_07884

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma zmod2_ne_eq_add_one {x a : ZMod 2} (h : x ≠ a) : x + 1 = a := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases a with rfl | rfl <;>
    first | exact absurd rfl h | decide
private def revFin {l : ℕ} (i : Fin l) : Fin l := ⟨l - 1 - i.1, by omega⟩
private def revFin2 {l : ℕ} (i : Fin l) : Fin (2 * l) := ⟨l - 1 - i.1, by omega⟩
private def rightFin2 {l : ℕ} (j : Fin l) : Fin (2 * l) := ⟨l + j.1, by omega⟩
private def snocNat {k : ℕ} (uPrev : Fin k → ZMod 2) (b : ZMod 2) (s : ℕ) : ZMod 2 :=
  if hs : s < k + 1 then @Fin.snoc k (fun _ ↦ ZMod 2) uPrev b ⟨s, hs⟩ else 0
private lemma snocNat_of_lt {k : ℕ} (uPrev : Fin k → ZMod 2) (b : ZMod 2) {s : ℕ} (hs : s < k) :
    snocNat uPrev b s = uPrev ⟨s, hs⟩ := by
  simp only [snocNat, Nat.lt_succ_of_lt hs, ↓reduceDIte, Fin.snoc_castSucc,
    show (⟨s, Nat.lt_succ_of_lt hs⟩ : Fin (k + 1)) = Fin.castSucc ⟨s, hs⟩ from Fin.ext rfl]
private lemma snocNat_self {k : ℕ} (uPrev : Fin k → ZMod 2) (b : ZMod 2) :
    snocNat uPrev b k = b := by
  simp only [snocNat, Nat.lt_succ_self, ↓reduceDIte, Fin.snoc_last,
    show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from Fin.ext rfl]
private lemma card_filter_val_le {l : ℕ} (φ : Fin l) :
    (Finset.univ.filter fun ψ : Fin l ↦ ψ.1 ≤ φ.1).card = φ.1 + 1 := by
  rw [← Fintype.card_coe]; exact (Fintype.card_congr
    { toFun := fun ψ ↦ ⟨ψ.1.1, Nat.lt_succ_of_le (Finset.mem_filter.mp ψ.2).2⟩
      invFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 φ.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp k.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl), right_inv := fun _ ↦ Fin.ext rfl }).trans
    (Fintype.card_fin _)
private lemma finset_sup'_biUnion {α β : Type*} [DecidableEq β] (S : Finset α) (hS : S.Nonempty)
    (f : α → Finset β) (hf : ∀ a, (f a).Nonempty) (g : β → ℝ) :
    (S.biUnion f).sup' (hS.biUnion fun a _ ↦ hf a) g =
      S.sup' hS (fun a ↦ (f a).sup' (hf a) g) := by
  refine le_antisymm ((Finset.sup'_le_iff _ g).mpr fun b hb ↦ ?_)
    ((Finset.sup'_le_iff hS _).mpr fun a ha ↦ ?_)
  · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp hb
    exact le_trans (Finset.le_sup' g hba) (Finset.le_sup' (fun x ↦ (f x).sup' (hf x) g) ha)
  · exact (Finset.sup'_le_iff (hf a) g).mpr fun b hba ↦
      Finset.le_sup' g (Finset.mem_biUnion.mpr ⟨a, ha, hba⟩)
private lemma finset_sup'_comp_mono {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ)
    (g : ℝ → ℝ) (hg : ∀ x ∈ S, ∀ y ∈ S, f x ≤ f y → g (f x) ≤ g (f y)) :
    S.sup' hS (fun x ↦ g (f x)) = g (S.sup' hS f) := by
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hS f
  rw [hx₀_eq]; refine le_antisymm ((Finset.sup'_le_iff hS _).mpr fun x hx ↦ hg x hx x₀ hx₀
    (hx₀_eq ▸ Finset.le_sup' f hx)) (Finset.le_sup' (fun x ↦ g (f x)) hx₀)

/-! ### 1. Canonical Window Definitions -/

/-- Position $\tau_\phi$ of the last nonzero entry in column `φ` of transition matrix `T`. -/
def tauIndex {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) : ℕ :=
  (Finset.univ.filter fun s : Fin l ↦ T s φ ≠ 0).sup Fin.val

/-- Definitional unfolding of `tauIndex`. -/
lemma tauIndex_def {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) :
    tauIndex T φ = (Finset.univ.filter fun s : Fin l ↦ T s φ ≠ 0).sup Fin.val := (rfl)

/-- Upper bound `tauIndex T φ < l` for any positive kernel size `l`. -/
theorem tauIndex_lt {l : ℕ} (hl : 0 < l) (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) :
    tauIndex T φ < l := Finset.sup_lt_iff hl |>.mpr fun s _ ↦ s.isLt

/-- Characterization of `tauIndex T φ` via a witness row `r`. -/
theorem tauIndex_eq_of_lt {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ r : Fin l)
    (hr : T r φ ≠ 0) (hmax : ∀ s : Fin l, r.1 < s.1 → T s φ = 0) : tauIndex T φ = r.1 := by
  refine le_antisymm (Finset.sup_le fun s hs ↦ ?_)
    (Finset.le_sup (f := Fin.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩))
  by_contra hlt; exact (Finset.mem_filter.mp hs).2 (hmax s (Nat.lt_of_not_ge hlt))

private lemma matrix_apply_eq_zero_of_tauIndex_lt {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (φ s : Fin l) (hs : tauIndex T φ < s.1) : T s φ = 0 := by
  by_contra hne
  have hle : s.1 ≤ tauIndex T φ :=
    Finset.le_sup (f := Fin.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩)
  omega

/-- Decoding horizon $h_\phi = \max_{0 \le \phi' \le \phi} \tau_{\phi'}$ at phase `φ`. -/
def windowHorizon {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) : ℕ :=
  (Finset.univ.filter fun φ' : Fin l ↦ φ'.1 ≤ φ.1).sup (tauIndex T)

/-- Definitional unfolding of `windowHorizon`. -/
lemma windowHorizon_def {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) :
    windowHorizon T φ = (Finset.univ.filter fun φ' : Fin l ↦ φ'.1 ≤ φ.1).sup (tauIndex T) := (rfl)

/-- Upper bound `windowHorizon T φ < l` for any positive kernel size `l`. -/
theorem windowHorizon_lt {l : ℕ} (hl : 0 < l) (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) :
    windowHorizon T φ < l := (Finset.sup_lt_iff hl).mpr fun φ' _ ↦ tauIndex_lt hl T φ'

/-- Column tail `tauIndex T φ` never exceeds `windowHorizon T φ`. -/
theorem tauIndex_le_windowHorizon {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) :
    tauIndex T φ ≤ windowHorizon T φ :=
  Finset.le_sup (f := tauIndex T) (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, le_rfl⟩)

/-- Monotonicity of `windowHorizon T` in the decoding phase `φ`. -/
theorem windowHorizon_mono {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) {φ₁ φ₂ : Fin l}
    (h : φ₁ ≤ φ₂) : windowHorizon T φ₁ ≤ windowHorizon T φ₂ :=
  Finset.sup_mono fun _ hm ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hm).2 h⟩

/-- Decoding window $\mathcal{D}_\phi = [h_\phi + 1] \setminus \{\tau_0, \dots, \tau_\phi\}$. -/
def decodingWindow {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) : Finset ℕ :=
  Finset.range (windowHorizon T φ + 1) \
    (Finset.univ.filter fun φ' : Fin l ↦ φ'.1 ≤ φ.1).image (tauIndex T)

/-- Definitional unfolding of `decodingWindow`. -/
lemma decodingWindow_def {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) :
    decodingWindow T φ = Finset.range (windowHorizon T φ + 1) \
      (Finset.univ.filter fun φ' : Fin l ↦ φ'.1 ≤ φ.1).image (tauIndex T) := (rfl)

/-- Membership characterization for `decodingWindow`. -/
@[simp, grind =]
theorem mem_decodingWindow_iff {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) (s : ℕ) :
    s ∈ decodingWindow T φ ↔
      s ≤ windowHorizon T φ ∧ ∀ φ' : Fin l, φ'.1 ≤ φ.1 → tauIndex T φ' ≠ s := by
  simp only [decodingWindow_def, Finset.mem_sdiff, Finset.mem_range, Nat.lt_succ_iff,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]

/-- Set $\mathcal{Z}_\phi(u_0^{\phi - 1})$ of prefix paths compatible with `uPrev`. -/
def wpPathFinset {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) : Finset (Fin (windowHorizon T φ + 1) → ZMod 2) :=
  Finset.univ.filter fun v ↦ ∀ (ψ : Fin l) (hψ : ψ.1 < φ.1),
    (∑ s : Fin (windowHorizon T φ + 1),
      v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ ψ) = uPrev ⟨ψ.1, hψ⟩

/-- Definitional unfolding of `wpPathFinset`. -/
lemma wpPathFinset_def {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) : wpPathFinset T φ uPrev = Finset.univ.filter fun v ↦
      ∀ (ψ : Fin l) (hψ : ψ.1 < φ.1), (∑ s : Fin (windowHorizon T φ + 1),
        v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ ψ) =
      uPrev ⟨ψ.1, hψ⟩ := (rfl)

/-- Membership characterization for `wpPathFinset`. -/
@[simp, grind =]
theorem mem_wpPathFinset_iff {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) (v : Fin (windowHorizon T φ + 1) → ZMod 2) :
    v ∈ wpPathFinset T φ uPrev ↔ ∀ (ψ : Fin l) (hψ : ψ.1 < φ.1),
      (∑ s : Fin (windowHorizon T φ + 1),
        v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ ψ) =
      uPrev ⟨ψ.1, hψ⟩ := by simp [wpPathFinset_def]

/-- Branch subset $\mathcal{Z}_\phi^{(b)}(u_0^{\phi - 1})$ fixing bit `u_φ` to `b`. -/
def wpBranchPathFinset {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) (b : ZMod 2) : Finset (Fin (windowHorizon T φ + 1) → ZMod 2) :=
  (wpPathFinset T φ uPrev).filter fun v ↦ (∑ s : Fin (windowHorizon T φ + 1),
    v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ φ) = b

/-- Definitional unfolding of `wpBranchPathFinset`. -/
lemma wpBranchPathFinset_def {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) (b : ZMod 2) : wpBranchPathFinset T φ uPrev b =
      (wpPathFinset T φ uPrev).filter fun v ↦ (∑ s : Fin (windowHorizon T φ + 1),
        v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ φ) = b := (rfl)

/-- Membership characterization for `wpBranchPathFinset`. -/
@[simp, grind =]
theorem mem_wpBranchPathFinset_iff {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) (b : ZMod 2) (v : Fin (windowHorizon T φ + 1) → ZMod 2) :
    v ∈ wpBranchPathFinset T φ uPrev b ↔ v ∈ wpPathFinset T φ uPrev ∧
      (∑ s : Fin (windowHorizon T φ + 1),
        v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ φ) = b := by
  simp [wpBranchPathFinset_def]

/-- Partition $\mathcal{Z}_\phi = \mathcal{Z}_\phi^{(0)} \cup \mathcal{Z}_\phi^{(1)}$. -/
theorem wpPathFinset_eq_union {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) :
    wpPathFinset T φ uPrev = wpBranchPathFinset T φ uPrev 0 ∪ wpBranchPathFinset T φ uPrev 1 := by
  ext v; simp only [wpBranchPathFinset_def, Finset.mem_union, Finset.mem_filter]; constructor
  · intro hv; generalize (∑ s : Fin (windowHorizon T φ + 1),
      v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ φ) = val
    rcases zmod2_cases val with h0 | h1 <;> [exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, h1⟩]
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv

/-- Disjointness of the two bit branches $\mathcal{Z}_\phi^{(0)}$ and $\mathcal{Z}_\phi^{(1)}$. -/
theorem disjoint_wpBranchPathFinset {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) :
    Disjoint (wpBranchPathFinset T φ uPrev 0) (wpBranchPathFinset T φ uPrev 1) := by
  rw [Finset.disjoint_left]; intro v hv0 hv1
  have h0 := (mem_wpBranchPathFinset_iff T φ uPrev 0 v).mp hv0 |>.2
  have h1 := (mem_wpBranchPathFinset_iff T φ uPrev 1 v).mp hv1 |>.2
  rw [h0] at h1; exact absurd h1 (by decide)

private lemma mem_wpBranchPathFinset_iff_snoc {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (φ : Fin l) (uPrev : Fin φ.1 → ZMod 2) (b : ZMod 2)
    (v : Fin (windowHorizon T φ + 1) → ZMod 2) :
    v ∈ wpBranchPathFinset T φ uPrev b ↔ ∀ (ψ : Fin l), ψ.1 ≤ φ.1 →
      (∑ s : Fin (windowHorizon T φ + 1),
        v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ ψ) =
      snocNat uPrev b ψ.1 := by
  rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff]; constructor
  · rintro ⟨hprev, hlast⟩ ψ hψ; rcases Nat.lt_or_eq_of_le hψ with hlt | heq
    · rw [snocNat_of_lt uPrev b hlt]; exact hprev ψ hlt
    · obtain rfl : ψ = φ := Fin.ext heq; rw [snocNat_self]; exact hlast
  · intro h; refine ⟨fun ψ hψ ↦ snocNat_of_lt uPrev b hψ ▸ h ψ (le_of_lt hψ),
      snocNat_self uPrev b ▸ h φ le_rfl⟩

private lemma vecMul_prefix_eq_sum_windowHorizon {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (φ : Fin l) (vFull : Fin l → ZMod 2) {ψ : Fin l} (hψ : ψ.1 ≤ φ.1) :
    (vFull ᵥ* T) ψ = ∑ s : Fin (windowHorizon T φ + 1),
      vFull ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ *
        T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ ψ := by
  have htau := le_trans (tauIndex_le_windowHorizon T ψ) (windowHorizon_mono T hψ)
  have hle : windowHorizon T φ + 1 ≤ l := windowHorizon_lt (Fin.pos φ) T φ
  rw [Matrix.vecMul_eq_sum, Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
  let f : Fin (windowHorizon T φ + 1) → Fin l := fun s ↦ ⟨s.1, Nat.lt_of_lt_of_le s.2 hle⟩
  rw [← Finset.sum_image (f := fun s ↦ vFull s * T s ψ) (g := f)
    fun _ _ _ _ h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_).symm
  have hnot : ¬ s.1 < windowHorizon T φ + 1 := fun hlt ↦
    hs (Finset.mem_image.mpr ⟨⟨s.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [matrix_apply_eq_zero_of_tauIndex_lt T ψ s (by omega), mul_zero]

private noncomputable def matVecMulEquiv {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) : (Fin l → ZMod 2) ≃ (Fin l → ZMod 2) where
  toFun vFull := vFull ᵥ* T
  invFun uFull := uFull ᵥ* T⁻¹
  left_inv vFull := by
    dsimp only; rw [Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det T).mp hT), Matrix.vecMul_one]
  right_inv uFull := by
    dsimp only; rw [Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det T).mp hT), Matrix.vecMul_one]
private lemma matVecMulEquiv_mem_polarPrefixFinset_iff {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) (b : ZMod 2) (vFull : Fin l → ZMod 2) :
    matVecMulEquiv hT vFull ∈ polarPrefixFinset l φ.1 (Fin.snoc uPrev b) ↔
      (fun s : Fin (windowHorizon T φ + 1) ↦
        vFull ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩) ∈
        wpBranchPathFinset T φ uPrev b := by
  rw [mem_polarPrefixFinset_iff, mem_wpBranchPathFinset_iff_snoc]; constructor
  · intro h ψ hψ; have hu := h ⟨ψ.1, Nat.lt_succ_of_le hψ⟩ ψ.isLt
    change (vFull ᵥ* T) ψ = _ at hu; rw [vecMul_prefix_eq_sum_windowHorizon T φ vFull hψ] at hu
    exact hu.trans (by simp [snocNat, Nat.lt_succ_of_le hψ])
  · intro hv ψ hψ; have hψle : ψ.1 ≤ φ.1 := Nat.lt_succ_iff.mp ψ.isLt
    change (vFull ᵥ* T) ⟨ψ.1, hψ⟩ = @Fin.snoc φ.1 (fun _ ↦ ZMod 2) uPrev b ψ
    rw [vecMul_prefix_eq_sum_windowHorizon T φ vFull hψle]
    exact (hv ⟨ψ.1, hψ⟩ hψle).trans (by simp [snocNat, ψ.isLt])
private lemma polarPrefixFinset_eq_biUnion_wpBranch {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T) (φ : Fin l)
    (uPrev : Fin φ.1 → ZMod 2) (b : ZMod 2) :
    polarPrefixFinset l φ.1 (Fin.snoc uPrev b) =
      ((wpBranchPathFinset T φ uPrev b).biUnion
        (polarPrefixFinset l (windowHorizon T φ))).map (matVecMulEquiv hT).toEmbedding := by
  let h := windowHorizon T φ; ext uFull; rw [Finset.mem_map]; constructor
  · intro hu; let vFull := (matVecMulEquiv hT).symm uFull
    have hvFull : matVecMulEquiv hT vFull = uFull := (matVecMulEquiv hT).apply_symm_apply uFull
    have hu' := (matVecMulEquiv_mem_polarPrefixFinset_iff hT φ uPrev b vFull).mp (hvFull.symm ▸ hu)
    refine ⟨vFull, Finset.mem_biUnion.mpr ⟨fun s ↦
      vFull ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩, hu', ?_⟩, hvFull⟩
    rw [mem_polarPrefixFinset_iff]; exact fun _ _ ↦ rfl
  · rintro ⟨vFull, hvFull, rfl⟩; obtain ⟨v, hv, hpref⟩ := Finset.mem_biUnion.mp hvFull
    rw [mem_polarPrefixFinset_iff] at hpref
    simp only [Equiv.coe_toEmbedding, matVecMulEquiv_mem_polarPrefixFinset_iff]
    rwa [show (fun s : Fin (h + 1) ↦ vFull
      ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩) = v from
      funext fun s ↦ hpref s (Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ))]
private lemma disjoint_polarPrefixFinset_of_ne {n i : ℕ} (hi : i < n)
    {v₁ v₂ : Fin (i + 1) → ZMod 2} (hne : v₁ ≠ v₂) :
    Disjoint (polarPrefixFinset n i v₁) (polarPrefixFinset n i v₂) := by
  rw [Finset.disjoint_left]; intro w hw1 hw2; apply hne; ext s
  rw [mem_polarPrefixFinset_iff] at hw1 hw2
  exact (hw1 s (Nat.lt_of_lt_of_le s.2 hi)).symm.trans (hw2 s (Nat.lt_of_lt_of_le s.2 hi))
private lemma card_polarPrefixFinset {n i : ℕ} (hi : i < n) (u : Fin (i + 1) → ZMod 2) :
    (polarPrefixFinset n i u).card = 2 ^ (n - (i + 1)) := by
  rw [← Fintype.card_coe]
  let e : { w : Fin n → ZMod 2 // w ∈ polarPrefixFinset n i u } ≃ (Fin (n - (i + 1)) → ZMod 2) :=
    { toFun := fun w r ↦ w.1 ⟨i + 1 + r.1, by omega⟩
      invFun := fun tail ↦
        ⟨fun k ↦ if hk : k.1 < i + 1 then u ⟨k.1, hk⟩ else tail ⟨k.1 - (i + 1), by omega⟩, by
          rw [mem_polarPrefixFinset_iff]; intro k _; simp [k.2]⟩
      left_inv := fun w ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only; split_ifs with hlt
        · exact ((mem_polarPrefixFinset_iff.mp w.2) ⟨k.1, hlt⟩ k.2).symm
        · exact congrArg w.1 (Fin.ext (by dsimp only; omega))
      right_inv := fun tail ↦ funext fun r ↦ by
        dsimp only; simp only [show ¬ (i + 1 + r.1 < i + 1) by omega, ↓reduceDIte]
        exact congrArg tail (Fin.ext (by dsimp only; omega)) }
  exact (Fintype.card_congr e).trans (by simp)

/-! ### 2. Minimum-Span Decoding Windows and Path Cardinality -/

/-- Minimum-span decoding window $\mathcal{D}_\phi = [h_\phi + 1] \setminus \{\omega_0, \dots,
\omega_\phi\}$ defined via `minSpanWindowVarIndex (minSpanMatrix T)`. -/
def minSpanDecodingWindow {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) :
    Finset ℕ := Finset.range (windowHorizon T φ + 1) \
  (Finset.univ.filter fun ψ : Fin l ↦ ψ.1 ≤ φ.1).image
    (fun ψ ↦ (minSpanWindowVarIndex (minSpanMatrix T) ψ).1)

/-- Definitional unfolding of `minSpanDecodingWindow`. -/
lemma minSpanDecodingWindow_def {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) :
    minSpanDecodingWindow T φ = Finset.range (windowHorizon T φ + 1) \
      (Finset.univ.filter fun ψ : Fin l ↦ ψ.1 ≤ φ.1).image
        (fun ψ ↦ (minSpanWindowVarIndex (minSpanMatrix T) ψ).1) := (rfl)

/-- Membership characterization for `minSpanDecodingWindow`. -/
@[simp, grind =]
theorem mem_minSpanDecodingWindow_iff {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (φ : Fin l) (s : ℕ) : s ∈ minSpanDecodingWindow T φ ↔ s ≤ windowHorizon T φ ∧
      ∀ ψ : Fin l, ψ.1 ≤ φ.1 → (minSpanWindowVarIndex (minSpanMatrix T) ψ).1 ≠ s := by
  simp only [minSpanDecodingWindow_def, Finset.mem_sdiff, Finset.mem_range, Nat.lt_succ_iff,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]

private lemma minSpan_left_diag {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ) (ψ : Fin l) :
    Θ (revFin ψ) (revFin2 ψ) = 1 := by
  rw [isMinSpanForm_def] at hΘ; exact (hΘ.2.1 (revFin ψ)).1
private lemma minSpan_left_zero_of_gt {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ) {ψ ψ' : Fin l}
    (hgt : ψ < ψ') : Θ (revFin ψ) (revFin2 ψ') = 0 := by
  rw [isMinSpanForm_def] at hΘ
  exact (hΘ.2.1 (revFin ψ)).2 (revFin ψ')
    (show l - 1 - ψ'.1 < l - 1 - ψ.1 by have := ψ'.isLt; have : ψ.1 < ψ'.1 := hgt; omega)
private lemma minSpan_right_at_omega {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ) (ψ : Fin l) :
    Θ (revFin ψ) (rightFin2 (minSpanWindowVarIndex Θ ψ)) = 1 := by
  have hspec := minSpanSpanIndex_spec hΘ (revFin ψ); have hval := minSpanWindowVarIndex_val hΘ ψ
  exact (Fin.ext (by
    change (minSpanWindowVarIndex Θ ψ).1 = (minSpanSpanIndex Θ (revFin ψ)).1 - l at hval
    dsimp only [rightFin2]; have := hspec.1; omega) :
    rightFin2 (minSpanWindowVarIndex Θ ψ) = minSpanSpanIndex Θ (revFin ψ)) ▸ hspec.2.1
private lemma minSpan_right_eq_sum_left_mul {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ)
    (r j : Fin l) : Θ r (rightFin2 j) = ∑ ψ' : Fin l, Θ r (revFin2 ψ') * T j ψ' := by
  rw [isMinSpanForm_def] at hΘ
  obtain ⟨P, -, rfl⟩ := hΘ.1
  have hR : (P * minSpanInitMatrix T) r (rightFin2 j) = P r j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [rightFin2, minSpanInitMatrix_apply_right]
    · intro i _ hij; simp [rightFin2, minSpanInitMatrix_apply_right, hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hL : ∀ ψ' : Fin l, (P * minSpanInitMatrix T) r (revFin2 ψ') =
      ∑ i : Fin l, P r i * T⁻¹ ψ' i := fun ψ' ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmat := minSpanInitMatrix_apply_left T i (revFin ψ')
    change P r i * minSpanInitMatrix T i ⟨(revFin ψ').1, _⟩ = _
    rw [hmat, (Fin.ext (by dsimp only [revFin]; omega) :
      (⟨l - 1 - (revFin ψ').1, by omega⟩ : Fin l) = ψ')]
  rw [hR]; simp_rw [hL, Finset.sum_mul]; rw [Finset.sum_comm]
  have hinv : ∀ i : Fin l, (∑ ψ' : Fin l, P r i * T⁻¹ ψ' i * T j ψ') = P r i * (T * T⁻¹) j i :=
    fun i ↦ by rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hinv, Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; rw [Matrix.one_apply_ne hij.symm, mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- For any invertible transition matrix `T`, `windowHorizon T φ` equals the maximum of
`minSpanWindowVarIndex (minSpanMatrix T) ψ` over `ψ ≤ φ`. -/
theorem windowHorizon_eq_sup_minSpanWindowVarIndex {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T) (φ : Fin l) :
    windowHorizon T φ = (Finset.univ.filter fun ψ : Fin l ↦ ψ.1 ≤ φ.1).sup
      (fun ψ ↦ (minSpanWindowVarIndex (minSpanMatrix T) ψ).1) := by
  have hΘ := isMinSpanForm_minSpanMatrix hT
  let Mω := (Finset.univ.filter fun ψ : Fin l ↦ ψ.1 ≤ φ.1).sup
    (fun ψ ↦ (minSpanWindowVarIndex (minSpanMatrix T) ψ).1)
  refine le_antisymm ?_ ?_
  · have hzero : ∀ (n : ℕ) (ψ : Fin l), ψ.1 = n → ψ.1 ≤ φ.1 →
        ∀ j : Fin l, Mω < j.1 → T j ψ = 0 := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro ψ hψn hψφ j hj
        have hω_le : (minSpanWindowVarIndex (minSpanMatrix T) ψ).1 ≤ Mω := Finset.le_sup
          (f := fun x ↦ (minSpanWindowVarIndex (minSpanMatrix T) x).1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψφ⟩)
        have hspec := minSpanSpanIndex_spec hΘ (revFin ψ)
        have hval := minSpanWindowVarIndex_val hΘ ψ
        have hΘ0 : minSpanMatrix T (revFin ψ) (rightFin2 j) = 0 := hspec.2.2 (rightFin2 j)
          (show (minSpanSpanIndex (minSpanMatrix T) (revFin ψ)).1 < l + j.1 by
            change (minSpanWindowVarIndex (minSpanMatrix T) ψ).1 =
              (minSpanSpanIndex (minSpanMatrix T) (revFin ψ)).1 - l at hval
            have := hspec.1; omega)
        rw [minSpan_right_eq_sum_left_mul hT hΘ (revFin ψ) j, Finset.sum_eq_single ψ] at hΘ0
        · rwa [minSpan_left_diag hΘ ψ, one_mul] at hΘ0
        · intro ψ' _ hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [ih ψ'.1 (hψn ▸ hlt) ψ' rfl (le_trans (le_of_lt hlt) hψφ) j hj, mul_zero]
          · rw [minSpan_left_zero_of_gt hΘ hgt, zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ ψ))
    rw [windowHorizon_def]; refine Finset.sup_le fun ψ hψ ↦ Finset.sup_le fun j hj ↦ ?_
    by_contra hlt; exact (Finset.mem_filter.mp hj).2
      (hzero ψ.1 ψ rfl (Finset.mem_filter.mp hψ).2 j (Nat.lt_of_not_ge hlt))
  · refine Finset.sup_le fun ψ hψ ↦ ?_; have hψφ : ψ.1 ≤ φ.1 := (Finset.mem_filter.mp hψ).2
    by_contra hlt
    have hgt : windowHorizon T φ < (minSpanWindowVarIndex (minSpanMatrix T) ψ).1 := by omega
    have hΘ1 := minSpan_right_at_omega hΘ ψ
    rw [minSpan_right_eq_sum_left_mul hT hΘ (revFin ψ)
      (minSpanWindowVarIndex (minSpanMatrix T) ψ)] at hΘ1
    have hsum0 : (∑ ψ' : Fin l, minSpanMatrix T (revFin ψ) (revFin2 ψ') *
        T (minSpanWindowVarIndex (minSpanMatrix T) ψ) ψ') = 0 :=
      Finset.sum_eq_zero fun ψ' _ ↦ by
        by_cases hle : ψ'.1 ≤ ψ.1
        · rw [matrix_apply_eq_zero_of_tauIndex_lt T ψ' _ (lt_of_le_of_lt (le_trans
            (tauIndex_le_windowHorizon T ψ') (windowHorizon_mono T (le_trans hle hψφ))) hgt),
            mul_zero]
        · rw [minSpan_left_zero_of_gt hΘ (show ψ < ψ' by omega), zero_mul]
    rw [hsum0] at hΘ1; exact absurd hΘ1 (by decide)

private lemma minSpanWindowVarIndex_le_windowHorizon {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T) {φ ψ : Fin l} (hψ : ψ.1 ≤ φ.1) :
    (minSpanWindowVarIndex (minSpanMatrix T) ψ).1 ≤ windowHorizon T φ := by
  rw [windowHorizon_eq_sup_minSpanWindowVarIndex hT φ]
  exact Finset.le_sup (f := fun x ↦ (minSpanWindowVarIndex (minSpanMatrix T) x).1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hψ⟩)

private lemma card_minSpanDecodingWindow_and_le {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin l) :
    (minSpanDecodingWindow T φ).card = windowHorizon T φ - φ.1 ∧ φ.1 ≤ windowHorizon T φ := by
  have hsub : ((Finset.univ.filter fun ψ : Fin l ↦ ψ.1 ≤ φ.1).image
      fun ψ ↦ (minSpanWindowVarIndex (minSpanMatrix T) ψ).1) ⊆
      Finset.range (windowHorizon T φ + 1) := fun s hs ↦ by
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (minSpanWindowVarIndex_le_windowHorizon hT (Finset.mem_filter.mp hψ).2))
  have hinj : Function.Injective fun ψ : Fin l ↦ (minSpanWindowVarIndex (minSpanMatrix T) ψ).1 :=
    fun _ _ h ↦ injective_minSpanWindowVarIndex (isMinSpanForm_minSpanMatrix hT) (Fin.ext h)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range, Finset.card_image_of_injective _ hinj, card_filter_val_le φ] at hle
  refine ⟨?_, by omega⟩
  rw [minSpanDecodingWindow_def, Finset.card_sdiff_of_subset hsub, Finset.card_range,
    Finset.card_image_of_injective _ hinj, card_filter_val_le φ]; omega

/-- Exact cardinality $|\mathcal{D}_\phi| = h_\phi - \phi$ of `minSpanDecodingWindow`. -/
theorem card_minSpanDecodingWindow {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    (φ : Fin l) : (minSpanDecodingWindow T φ).card = windowHorizon T φ - φ.1 :=
  (card_minSpanDecodingWindow_and_le hT φ).1

/-- When `lastNonzeroRow T` is injective, `minSpanDecodingWindow` equals `decodingWindow`. -/
theorem minSpanDecodingWindow_eq_decodingWindow {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (hinj : Function.Injective (lastNonzeroRow T)) (φ : Fin l) :
    minSpanDecodingWindow T φ = decodingWindow T φ := by
  have hω := (isMinSpanForm_of_injective_lastNonzeroRow hT hinj).2.1
  have hτ : ∀ ψ : Fin l, (minSpanWindowVarIndex (minSpanMatrix T) ψ).1 = tauIndex T ψ := fun ψ ↦ by
    rw [hω ψ]; have hspec := lastNonzeroRow_spec hT ψ
    exact (tauIndex_eq_of_lt T ψ (lastNonzeroRow T ψ)
      (by rw [hspec.1]; decide) (fun s hs ↦ hspec.2 s hs)).symm
  simp_rw [minSpanDecodingWindow_def, decodingWindow_def, hτ]

/-- Exact cardinality $|\mathcal{Z}_\phi^{(b)}| = 2^{h_\phi - \phi}$ for any invertible `T`. -/
theorem card_wpBranchPathFinset {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin l) (uPrev : Fin φ.1 → ZMod 2) (b : ZMod 2) :
    (wpBranchPathFinset T φ uPrev b).card = 2 ^ (windowHorizon T φ - φ.1) := by
  let h := windowHorizon T φ; have hh_lt : h < l := windowHorizon_lt (Fin.pos φ) T φ
  have hφ_le_h : φ.1 ≤ h := (card_minSpanDecodingWindow_and_le hT φ).2
  have heq := congrArg Finset.card (polarPrefixFinset_eq_biUnion_wpBranch hT φ uPrev b)
  rw [Finset.card_map, Finset.card_biUnion
    (fun v₁ _ v₂ _ hne ↦ disjoint_polarPrefixFinset_of_ne hh_lt hne),
    card_polarPrefixFinset φ.isLt] at heq
  simp_rw [card_polarPrefixFinset hh_lt] at heq
  rw [Finset.sum_const, smul_eq_mul, show l - (φ.1 + 1) = (h - φ.1) + (l - (h + 1)) by omega,
    pow_add] at heq
  exact Nat.eq_of_mul_eq_mul_right (by positivity) heq.symm

/-- Nonemptiness of `wpBranchPathFinset T φ uPrev b` for any invertible `T`. -/
theorem wpBranchPathFinset_nonempty {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin l) (uPrev : Fin φ.1 → ZMod 2) (b : ZMod 2) :
    (wpBranchPathFinset T φ uPrev b).Nonempty := by
  rw [← Finset.card_pos, card_wpBranchPathFinset hT φ uPrev b]; positivity

/-- Exact cardinality $|\mathcal{Z}_\phi| = 2^{h_\phi - \phi + 1}$ for any invertible `T`. -/
theorem card_wpPathFinset {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) (φ : Fin l) (uPrev : Fin φ.1 → ZMod 2) :
    (wpPathFinset T φ uPrev).card = 2 ^ (windowHorizon T φ - φ.1 + 1) := by
  rw [wpPathFinset_eq_union, Finset.card_union_of_disjoint
    (disjoint_wpBranchPathFinset T φ uPrev), card_wpBranchPathFinset hT φ uPrev 0,
    card_wpBranchPathFinset hT φ uPrev 1, pow_succ]; ring

/-! ### 3. Window Processing Theorem in the Probability Domain (Theorem 1) -/

/-- Identification of single-stage `polarPrefixWeight` on `polarKernelTransformMatrix K 1` with
`K`. -/
theorem polarPrefixWeight_polarKernelTransformMatrix_one {Y : Type*} {l : ℕ}
    (W : ZMod 2 → Y → ℝ) (K : Matrix (Fin l) (Fin l) (ZMod 2)) (i : ℕ)
    (u : Fin (i + 1) → ZMod 2) (yOut : Fin l → Y) :
    polarPrefixWeight W (polarKernelTransformMatrix K 1) i u (yOut ∘ finCongr (pow_one l)) =
      polarPrefixWeight W K i u yOut := by
  let e : Fin (l ^ 1) ≃ Fin l := finCongr (pow_one l)
  let Φ : (Fin (l ^ 1) → ZMod 2) ≃ (Fin l → ZMod 2) :=
    { toFun := fun uFull k ↦ uFull (e.symm k), invFun := fun uFull k ↦ uFull (e k),
      left_inv := fun _ ↦ funext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ by simp }
  have hvec : ∀ (uFull : Fin (l ^ 1) → ZMod 2) (j : Fin (l ^ 1)),
      (uFull ᵥ* polarKernelTransformMatrix K 1) j = (Φ uFull ᵥ* K) (e j) := fun uFull j ↦ by
    rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]; rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show e.symm k = ⟨k.1, by simp [pow_one]⟩ from Fin.ext rfl,
      show j = ⟨(e j).1, by simp [pow_one]⟩ from Fin.ext rfl,
      polarKernelTransformMatrix_one_apply K k (e j)]; rfl
  rw [polarPrefixWeight_def, polarPrefixWeight_def]
  refine Finset.sum_bij (fun uFull _ ↦ Φ uFull)
    (fun uFull hu ↦ by
      rw [mem_polarPrefixFinset_iff] at hu ⊢; intro k hk
      simpa [Φ, e] using hu k (by simpa [pow_one] using hk))
    (fun _ _ _ _ h ↦ Φ.injective h)
    (fun uFull hu ↦ ⟨Φ.symm uFull, by
      rw [mem_polarPrefixFinset_iff] at hu ⊢; intro k hk1
      simpa [Φ, e] using hu k (by simpa [pow_one] using hk1), Φ.apply_symm_apply uFull⟩)
    fun uFull _ ↦ by
      rw [channelBlockLikelihood_def, channelBlockLikelihood_def, ← Equiv.prod_comp e.symm]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have h := hvec uFull (e.symm k); simp only [Equiv.apply_symm_apply] at h; rw [h]; rfl

private lemma channelBlockLikelihood_matVecMulEquiv {Y : Type*} {t : ℕ}
    (W : ZMod 2 → Y → ℝ) {K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)} (hK : IsUnit K)
    (yOut : Fin (2 ^ t) → Y) (vFull : Fin (2 ^ t) → ZMod 2) :
    channelBlockLikelihood W ((matVecMulEquiv (isUnit_transitionMatrix hK) vFull) ᵥ* K) yOut =
      channelBlockLikelihood W (vFull ᵥ* polarTransformMatrix t) yOut := by
  change channelBlockLikelihood W ((vFull ᵥ* transitionMatrix K) ᵥ* K) yOut = _
  rw [Matrix.vecMul_vecMul, transitionMatrix_mul_self hK]

/-- **Window processing theorem in the probability domain** (Theorem 1, Eq. (14)): the subchannel
prefix weight of `K` equals the sum of Arıkan prefix weights over `wpBranchPathFinset`. -/
theorem theoremWindow {Y : Type*} {t : ℕ} (W : ZMod 2 → Y → ℝ)
    (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (hK : IsUnit K)
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (b : ZMod 2) (yOut : Fin (2 ^ t) → Y) :
    polarPrefixWeight W K φ.1 (Fin.snoc uPrev b) yOut =
      ∑ v ∈ wpBranchPathFinset (transitionMatrix K) φ uPrev b,
        polarPrefixWeight W (polarTransformMatrix t)
          (windowHorizon (transitionMatrix K) φ) v yOut := by
  let T := transitionMatrix K; let h := windowHorizon T φ
  rw [polarPrefixWeight_def,
    polarPrefixFinset_eq_biUnion_wpBranch (isUnit_transitionMatrix hK) φ uPrev b, Finset.sum_map]
  simp only [Equiv.coe_toEmbedding]; simp_rw [channelBlockLikelihood_matVecMulEquiv W hK yOut]
  rw [Finset.sum_biUnion
    (fun v₁ _ v₂ _ hne ↦ disjoint_polarPrefixFinset_of_ne (windowHorizon_lt (Fin.pos φ) T φ) hne)]
  exact Finset.sum_congr rfl fun v _ ↦
    (polarPrefixWeight_def W (polarTransformMatrix t) h v yOut).symm

/-! ### 4. Max-Log and LLR-Domain Window Processing -/

/-- **Window processing in the max-product domain**: `polarApproxPrefixWeight` on `K` equals the
maximum of Arıkan `polarApproxPrefixWeight` over `wpBranchPathFinset`. -/
theorem polarApproxPrefixWeight_eq_sup_wpBranchPathFinset {Y : Type*} {t : ℕ}
    (W : ZMod 2 → Y → ℝ) (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (hK : IsUnit K)
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (b : ZMod 2) (yOut : Fin (2 ^ t) → Y) :
    polarApproxPrefixWeight W K φ.1 (Fin.snoc uPrev b) yOut =
      (wpBranchPathFinset (transitionMatrix K) φ uPrev b).sup'
        (wpBranchPathFinset_nonempty (isUnit_transitionMatrix hK) φ uPrev b) fun v ↦
          polarApproxPrefixWeight W (polarTransformMatrix t)
            (windowHorizon (transitionMatrix K) φ) v yOut := by
  let T := transitionMatrix K; let h := windowHorizon T φ; let Z := wpBranchPathFinset T φ uPrev b
  have hZ : Z.Nonempty := wpBranchPathFinset_nonempty (isUnit_transitionMatrix hK) φ uPrev b
  rw [polarApproxPrefixWeight_def]
  simp_rw [polarPrefixFinset_eq_biUnion_wpBranch (isUnit_transitionMatrix hK) φ uPrev b]
  rw [Finset.sup'_map]; simp only [Function.comp_def, Equiv.coe_toEmbedding]
  simp_rw [channelBlockLikelihood_matVecMulEquiv W hK yOut, polarApproxPrefixWeight_def]
  exact finset_sup'_biUnion Z hZ (polarPrefixFinset (2 ^ t) h)
    (fun v ↦ polarPrefixFinset_nonempty (2 ^ t) h v) _

/-- Window-processed approximate LLR (Eq. (17)) computed as the difference between the maximum
Arıkan path scores on the `0` and `1` branches of `wpBranchPathFinset`. -/
noncomputable def windowApproxBitLLR {Y : Type*} {t : ℕ} (W : ZMod 2 → Y → ℝ)
    (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t))
    (uPrev : Fin φ.1 → ZMod 2) (yOut : Fin (2 ^ t) → Y) : ℝ :=
  let T := transitionMatrix K
  let llr : Fin (2 ^ t) → ℝ := fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))
  if h : (wpBranchPathFinset T φ uPrev 0).Nonempty ∧
      (wpBranchPathFinset T φ uPrev 1).Nonempty then
    (wpBranchPathFinset T φ uPrev 0).sup' h.1
      (fun v ↦ arikanPathScore t (windowHorizon T φ) v llr) -
    (wpBranchPathFinset T φ uPrev 1).sup' h.2
      (fun v ↦ arikanPathScore t (windowHorizon T φ) v llr)
  else 0

/-- Definitional unfolding of `windowApproxBitLLR`. -/
lemma windowApproxBitLLR_def {Y : Type*} {t : ℕ} (W : ZMod 2 → Y → ℝ)
    (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t))
    (uPrev : Fin φ.1 → ZMod 2) (yOut : Fin (2 ^ t) → Y) :
    windowApproxBitLLR W K φ uPrev yOut =
      let T := transitionMatrix K
      let llr : Fin (2 ^ t) → ℝ := fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))
      if h : (wpBranchPathFinset T φ uPrev 0).Nonempty ∧
          (wpBranchPathFinset T φ uPrev 1).Nonempty then
        (wpBranchPathFinset T φ uPrev 0).sup' h.1
          (fun v ↦ arikanPathScore t (windowHorizon T φ) v llr) -
        (wpBranchPathFinset T φ uPrev 1).sup' h.2
          (fun v ↦ arikanPathScore t (windowHorizon T φ) v llr)
      else 0 := (rfl)

/-- Explicit difference-of-suprema expansion of `windowApproxBitLLR` for invertible `K`. -/
theorem windowApproxBitLLR_eq_sub {Y : Type*} {t : ℕ} (W : ZMod 2 → Y → ℝ)
    (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (hK : IsUnit K)
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (yOut : Fin (2 ^ t) → Y) :
    windowApproxBitLLR W K φ uPrev yOut =
      (wpBranchPathFinset (transitionMatrix K) φ uPrev 0).sup'
        (wpBranchPathFinset_nonempty (isUnit_transitionMatrix hK) φ uPrev 0)
        (fun v ↦ arikanPathScore t (windowHorizon (transitionMatrix K) φ) v
          (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k)))) -
      (wpBranchPathFinset (transitionMatrix K) φ uPrev 1).sup'
        (wpBranchPathFinset_nonempty (isUnit_transitionMatrix hK) φ uPrev 1)
        (fun v ↦ arikanPathScore t (windowHorizon (transitionMatrix K) φ) v
          (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k)))) := by
  rw [windowApproxBitLLR_def]; dsimp only; split_ifs with h
  · rfl
  · exact False.elim (h ⟨wpBranchPathFinset_nonempty (isUnit_transitionMatrix hK) φ uPrev 0,
      wpBranchPathFinset_nonempty (isUnit_transitionMatrix hK) φ uPrev 1⟩)

/-- **Equivalence between window-processed LLR and approximate kernel bit LLR** (Eqs. (16)--(17)):
for invertible `K` and positive channel weights, `windowApproxBitLLR` equals
`polarApproxBitLLR`. -/
theorem windowApproxBitLLR_eq_polarApproxBitLLR {Y : Type*} {t : ℕ} (W : ZMod 2 → Y → ℝ)
    (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (hK : IsUnit K)
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (yOut : Fin (2 ^ t) → Y)
    (hy : ∀ k, 0 < W 0 (yOut k) ∧ 0 < W 1 (yOut k)) :
    windowApproxBitLLR W K φ uPrev yOut = polarApproxBitLLR W K φ.1 uPrev yOut := by
  let T := transitionMatrix K; let h := windowHorizon T φ
  let C := Real.log (⨆ w : Fin (2 ^ t) → ZMod 2,
    channelBlockLikelihood W (w ᵥ* polarTransformMatrix t) yOut)
  have hlt : h < 2 ^ t := windowHorizon_lt (Fin.pos φ) T φ
  have hbranch : ∀ b : ZMod 2,
      (wpBranchPathFinset T φ uPrev b).sup'
        (wpBranchPathFinset_nonempty (isUnit_transitionMatrix hK) φ uPrev b)
        (fun v ↦ arikanPathScore t h v (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k)))) =
      Real.log (polarApproxPrefixWeight W K φ.1 (Fin.snoc uPrev b) yOut) - C := fun b ↦ by
    simp_rw [fun v ↦ arikanPathScore_eq_log_sub_max W t h hlt v yOut hy]
    rw [finset_sup'_comp_mono (wpBranchPathFinset T φ uPrev b)
      (wpBranchPathFinset_nonempty (isUnit_transitionMatrix hK) φ uPrev b)
      (fun v ↦ polarApproxPrefixWeight W (polarTransformMatrix t) h v yOut)
      (fun x ↦ Real.log x - C)
      (fun x _ y _ hxy ↦ sub_le_sub_right (Real.log_le_log
        (polarApproxPrefixWeight_pos W (polarTransformMatrix t) h x yOut hy) hxy) C),
      ← polarApproxPrefixWeight_eq_sup_wpBranchPathFinset W K hK φ uPrev b yOut]
  rw [windowApproxBitLLR_eq_sub W K hK, hbranch 0, hbranch 1,
    polarApproxBitLLR_eq_log_sub W K φ.1 uPrev yOut
      (polarApproxPrefixWeight_pos W K φ.1 _ yOut hy)
      (polarApproxPrefixWeight_pos W K φ.1 _ yOut hy)]; ring

/-! ### 5. Last-Step Nonzero Path-Penalty Bound -/

private lemma matrix_apply_windowHorizon_of_eq_omega {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T) (φ : Fin l)
    (hω : windowHorizon T φ = (minSpanWindowVarIndex (minSpanMatrix T) φ).1) :
    (∀ ψ : Fin l, ψ.1 < φ.1 →
      T ⟨windowHorizon T φ, windowHorizon_lt (Fin.pos φ) T φ⟩ ψ = 0) ∧
    T ⟨windowHorizon T φ, windowHorizon_lt (Fin.pos φ) T φ⟩ φ = 1 := by
  have hΘ := isMinSpanForm_minSpanMatrix hT
  let hIdx : Fin l := ⟨windowHorizon T φ, windowHorizon_lt (Fin.pos φ) T φ⟩
  have hzero_lt : ∀ ψ : Fin l, ψ.1 < φ.1 → T hIdx ψ = 0 := fun ψ hψ ↦ by
    let φ' : Fin l := ⟨φ.1 - 1, by omega⟩
    have hψle : ψ ≤ φ' := by change ψ.1 ≤ φ.1 - 1; omega
    have hpos : 0 < (minSpanWindowVarIndex (minSpanMatrix T) φ).1 := by
      have := (card_minSpanDecodingWindow_and_le hT φ).2; omega
    have hlt_h : windowHorizon T φ' < windowHorizon T φ := by
      rw [windowHorizon_eq_sup_minSpanWindowVarIndex hT φ', hω]
      refine (Finset.sup_lt_iff hpos).mpr fun ψ' hψ' ↦ ?_
      have hψ'lt : ψ'.1 < φ.1 := by have := (Finset.mem_filter.mp hψ').2; dsimp [φ'] at this; omega
      have hle := minSpanWindowVarIndex_le_windowHorizon hT (le_of_lt hψ'lt)
      rw [hω] at hle; exact lt_of_le_of_ne hle fun heq ↦ (ne_of_lt hψ'lt)
        (congrArg Fin.val (injective_minSpanWindowVarIndex hΘ (Fin.ext heq)))
    exact matrix_apply_eq_zero_of_tauIndex_lt T ψ hIdx
      (lt_of_le_of_lt (le_trans (tauIndex_le_windowHorizon T ψ) (windowHorizon_mono T hψle)) hlt_h)
  refine ⟨hzero_lt, ?_⟩
  have hΘ1 : minSpanMatrix T (revFin φ) (rightFin2 hIdx) = 1 :=
    (Fin.ext hω : hIdx = minSpanWindowVarIndex (minSpanMatrix T) φ).symm ▸
      minSpan_right_at_omega hΘ φ
  rw [minSpan_right_eq_sum_left_mul hT hΘ (revFin φ) hIdx, Finset.sum_eq_single φ] at hΘ1
  · rwa [minSpan_left_diag hΘ φ, one_mul] at hΘ1
  · intro ψ' _ hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hzero_lt ψ' hlt, mul_zero]
    · rw [minSpan_left_zero_of_gt hΘ hgt, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ φ))

/-- **Last-step nonzero penalty bound** (`window.tex` lines 335--339, repaired): when
$h_\phi = \omega_\phi$, at most $2^{h_\phi - \phi}$ paths in $\mathcal{Z}_\phi$ have nonzero
final penalty. -/
theorem card_nonzero_last_scPathPenalty_le {t : ℕ}
    {T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)} (hT : IsUnit T)
    (φ : Fin (2 ^ t)) (uPrev : Fin φ.1 → ZMod 2) (llr : Fin (2 ^ t) → ℝ)
    (hω : windowHorizon T φ = (minSpanWindowVarIndex (minSpanMatrix T) φ).1) :
    ((wpPathFinset T φ uPrev).filter fun v ↦
      scPathPenalty (arikanLLR t (windowHorizon T φ) (fun k ↦ v k.castSucc) llr)
        (v ⟨windowHorizon T φ, Nat.lt_succ_self _⟩) ≠ 0).card ≤
      2 ^ (windowHorizon T φ - φ.1) := by
  let h := windowHorizon T φ
  obtain ⟨hT_lt, hT_eq⟩ := matrix_apply_windowHorizon_of_eq_omega hT φ hω
  let flipLast : (Fin (h + 1) → ZMod 2) → (Fin (h + 1) → ZMod 2) :=
    fun v k ↦ if k.1 = h then v k + 1 else v k
  have hflip_invol : Function.Involutive flipLast := fun v ↦ funext fun k ↦ by
    dsimp only [flipLast]; split_ifs <;>
      [rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]; rfl]
  have hflip_branch : ∀ {b : ZMod 2} {v : Fin (h + 1) → ZMod 2},
      v ∈ wpBranchPathFinset T φ uPrev b → flipLast v ∈ wpBranchPathFinset T φ uPrev (b + 1) := by
    intro b v hv; rw [mem_wpBranchPathFinset_iff, mem_wpPathFinset_iff] at hv ⊢
    refine ⟨fun ψ hψ ↦ ?_, ?_⟩
    · rw [← hv.1 ψ hψ]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [flipLast]; split_ifs with hs
      · rw [(Fin.ext hs : (⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ :
          Fin (2 ^ t)) = ⟨h, windowHorizon_lt (Fin.pos φ) T φ⟩), hT_lt ψ hψ, mul_zero, mul_zero]
      · rfl
    · rw [← hv.2]; let hLast : Fin (h + 1) := ⟨h, Nat.lt_succ_self h⟩
      simp_rw [show ∀ s : Fin (h + 1),
          flipLast v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ φ =
          v s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 (windowHorizon_lt (Fin.pos φ) T φ)⟩ φ +
            if s = hLast then 1 else 0 from fun s ↦ by
        by_cases hs : s = hLast
        · subst hs; simp only [flipLast, ↓reduceIte, add_mul, one_mul, hLast]; rw [hT_eq]
        · simp only [flipLast, show s.1 ≠ h from fun heq ↦ hs (Fin.ext heq), hs, ↓reduceIte,
            add_zero]]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ hLast]; simp [Finset.mem_univ]
  let P : (Fin (h + 1) → ZMod 2) → Prop := fun v ↦
    scPathPenalty (arikanLLR t h (fun k ↦ v k.castSucc) llr) (v ⟨h, Nat.lt_succ_self _⟩) ≠ 0
  have hle : ((wpBranchPathFinset T φ uPrev 1).filter P).card ≤
      ((wpBranchPathFinset T φ uPrev 0).filter (fun v ↦ ¬ P v)).card := by
    refine Finset.card_le_card_of_injOn flipLast (fun v hv ↦ ?_) fun v₁ _ v₂ _ h' ↦ ?_
    · rw [Finset.coe_filter, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨by simpa [show (1 : ZMod 2) + 1 = 0 from rfl] using hflip_branch hv.1, ?_⟩
      dsimp only [P]; push Not
      rw [show (fun k : Fin h ↦ flipLast v k.castSucc) = (fun k : Fin h ↦ v k.castSucc) from
        funext fun k ↦ by simp only [flipLast, Fin.val_castSucc, ne_of_lt k.isLt, ↓reduceIte],
        show flipLast v ⟨h, Nat.lt_succ_self _⟩ = v ⟨h, Nat.lt_succ_self _⟩ + 1 by
          simp only [flipLast, ↓reduceIte]]
      obtain ⟨a, ha⟩ := exists_scPathPenalty_eq_zero (arikanLLR t h (fun k ↦ v k.castSucc) llr)
      rw [zmod2_ne_eq_add_one (fun heq ↦ hv.2 (by rw [heq]; exact ha))]; exact ha
    · have h'' := congrArg flipLast h'; rwa [hflip_invol v₁, hflip_invol v₂] at h''
  rw [wpPathFinset_eq_union, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (disjoint_wpBranchPathFinset T φ uPrev))]
  exact (Nat.add_le_add_left hle _).trans_eq
    ((Finset.card_filter_add_card_filter_not P).trans (card_wpBranchPathFinset hT φ uPrev 0))

end Papers.arxiv_2010_07884
