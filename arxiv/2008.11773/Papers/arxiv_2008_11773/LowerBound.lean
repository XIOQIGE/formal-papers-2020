module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gvozdevsky, "Commutator lengths in
   general linear group over a skew-field", arXiv:2008.11773 (v3),
   https://arxiv.org/abs/2008.11773, DOI: https://doi.org/10.1007/s10958-022-05975-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2008_11773.BruhatGaussLower
public import PaperLib.LinearAlgebra.GeneralLinearGroup.DieudonneDeterminant
public import Mathlib.Algebra.Quaternion

import Papers.arxiv_2008_11773.DivisionAlgebraRescaling
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bound on Commutator Lengths in `GL(n, D)` (Theorem 1 and Corollary 1)

Section 3 lower-bound argument of Pavel Gvozdevsky, *Commutator lengths in general linear group
over a skew-field* (`arXiv:2008.11773v3`): Lemma 4 (`[H, H]_{≤ 1} ⊆ H_{≤ μ}`),
Lemma 5 (`[GL(n, D), GL(n, D)]_{≤ p} ⊆ H_{≤ κ^p} U V U`), Lemma 6
(`(H_{≤ κ} U V U) ∩ H = H_{≤ κ}`), `sKappa` and Lemma 9, exact `s(κ^d)`, Theorem 1,
Corollary 1, and an `ℍ[ℝ]` (`n = 2`) witness.

## Source correspondence
Anchored to `main.tex` (`arXiv:2008.11773v3`, Section 3, lines 309–321 and 396–501):
Lemmas 4–6 and 9, Theorem 1, and Corollary 1.

## Formalization notes
`main.tex` line 500 writes `s(κ^d) = d(8n² - 13n + 8) - 2n² + 3n - 1` rather than the sharp `- 2`
(both representability and width lower bounds remain valid as stated), line 426 prints `H_{κ^p}`
for `H_{≤ κ^p}`, and line 430 prints `κ ∈ ℕ₀^{d-1}` for `κ ∈ ℕ₀^{n-1}`; see `README.md`
(`## Formalization Notes`).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2008_11773

/-! ### Diagonal commutators (Lemma 4) and bounded `GL(n, D)` words (Lemma 5) -/
section CommutatorContainment

private lemma diag_conj_mem_upper {n : ℕ} {R : Type*} [Ring R] {h u : GL (Fin n) R}
    (hh : h ∈ TauCeti.diagonalSubgroup (Fin n) R)
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) R) :
    h * u * h⁻¹ ∈ TauCeti.upperUnitriangularGroup (Fin n) R := by
  obtain ⟨d, hd⟩ := TauCeti.mem_diagonalSubgroup_iff_exists_diagGL.mp hh
  rw [← hd]; exact diagGL_conj_mem_upperUnitriangularGroup d hu

private lemma diag_conj_mem_lower {n : ℕ} {R : Type*} [Ring R] {h v : GL (Fin n) R}
    (hh : h ∈ TauCeti.diagonalSubgroup (Fin n) R)
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) R) :
    h * v * h⁻¹ ∈ Matrix.lowerUnitriangularGroup (Fin n) R := by
  obtain ⟨d, hd⟩ := TauCeti.mem_diagonalSubgroup_iff_exists_diagGL.mp hh
  rw [← hd]; exact diagGL_conj_mem_lowerUnitriangularGroup d hv

private lemma diag_inv_conj_mem_upper_lb {n : ℕ} {R : Type*} [Ring R] {h u : GL (Fin n) R}
    (hh : h ∈ TauCeti.diagonalSubgroup (Fin n) R)
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) R) :
    h⁻¹ * u * h ∈ TauCeti.upperUnitriangularGroup (Fin n) R := by
  simpa using diag_conj_mem_upper ((TauCeti.diagonalSubgroup (Fin n) R).inv_mem hh) hu

private lemma diag_inv_conj_mem_lower_lb {n : ℕ} {R : Type*} [Ring R] {h v : GL (Fin n) R}
    (hh : h ∈ TauCeti.diagonalSubgroup (Fin n) R)
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) R) :
    h⁻¹ * v * h ∈ Matrix.lowerUnitriangularGroup (Fin n) R := by
  simpa using diag_conj_mem_lower ((TauCeti.diagonalSubgroup (Fin n) R).inv_mem hh) hv

private lemma hAdj_triple_left {n : ℕ} {R : Type*} [Ring R] (k : Fin (n - 1)) (ξ ζ : Rˣ) :
    hAdj k ξ * hAdj k ζ * hAdj k (ζ * ξ)⁻¹ =
      TauCeti.diagGL (fun p : Fin n ↦ if p = adjLeft k then ⁅ξ, ζ⁆ else 1) := by
  rw [hAdj_def, hAdj_def, hAdj_def, hMat_def, hMat_def, hMat_def, ← map_mul, ← map_mul]
  congr 1; funext p; simp only [Pi.mul_apply]
  by_cases hp1 : p = adjLeft k
  · subst hp1; simp only [↓reduceIte, commutatorElement_def]; group
  · by_cases hp2 : p = adjRight k
    · subst hp2; simp only [hp1, ↓reduceIte]; group
    · simp [hp1, hp2]

private lemma hAdj_triple_right {n : ℕ} {R : Type*} [Ring R] (k : Fin (n - 1)) (ξ ζ : Rˣ) :
    hAdj k ξ⁻¹ * hAdj k ζ⁻¹ * hAdj k (ζ * ξ) =
      TauCeti.diagGL (fun p : Fin n ↦ if p = adjRight k then ⁅ξ, ζ⁆ else 1) := by
  rw [hAdj_def, hAdj_def, hAdj_def, hMat_def, hMat_def, hMat_def, ← map_mul, ← map_mul]
  congr 1; funext p; simp only [Pi.mul_apply]
  by_cases hp1 : p = adjLeft k
  · subst hp1; simp only [↓reduceIte, adjLeft_ne_adjRight k]; group
  · by_cases hp2 : p = adjRight k
    · subst hp2; simp only [hp1, ↓reduceIte, commutatorElement_def]; group
    · simp [hp1, hp2]

private lemma list_ofFn_ite_eq {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (j : Fin n) (x : G), (List.ofFn fun i : Fin n ↦ if i = j then x else 1).prod = x
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, x => by
    rw [List.ofFn_succ, List.prod_cons]
    induction j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j' =>
      have h0 : (if (0 : Fin (n + 1)) = j'.succ then x else 1) = 1 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero j')
      have htail : (List.ofFn fun k : Fin n ↦ if k.succ = j'.succ then x else 1) =
          List.ofFn fun k : Fin n ↦ if k = j' then x else 1 := by
        congr 1; ext k; simp [Fin.succ_inj]
      rw [h0, one_mul, htail, list_ofFn_ite_eq j' x]

private lemma list_sum_finRange_ite_eq {m : ℕ} (i : Fin m) (c : ℕ) :
    ((List.finRange m).map fun k ↦ if k = i then c else 0).sum = c := by
  rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]; simp

private lemma list_prod_map_flatMap {α β G : Type*} [Monoid G] :
    ∀ (L : List α) (f : α → List β) (g : β → G),
      ((L.flatMap f).map g).prod = (L.map fun a ↦ ((f a).map g).prod).prod
  | [], _, _ => by simp
  | a :: tl, f, g => by simp [list_prod_map_flatMap tl f g]

private lemma diagGL_list_prod {n : ℕ} {R : Type*} [Ring R] {α : Type*} :
    ∀ (L : List α) (f : α → Fin n → Rˣ), (L.map fun a ↦ TauCeti.diagGL (f a)).prod =
      TauCeti.diagGL (fun p : Fin n ↦ (L.map fun a ↦ f a p).prod)
  | [], _ => by simp [map_one]
  | a :: tl, f => by
    simp only [List.map_cons, List.prod_cons, diagGL_list_prod tl f, ← map_mul]; rfl

/-- **Lemma 4**: `[H, H]_{≤ 1} ⊆ H_{≤ μ}` for `2 ≤ n`. -/
theorem commutatorElement_mem_hBoundedSet_of_mem_diagonalSubgroup
    {n : ℕ} {R : Type*} [Ring R] (hn : 2 ≤ n) {h₁ h₂ : GL (Fin n) R}
    (hh₁ : h₁ ∈ TauCeti.diagonalSubgroup (Fin n) R)
    (hh₂ : h₂ ∈ TauCeti.diagonalSubgroup (Fin n) R) :
    ⁅h₁, h₂⁆ ∈ hBoundedSet n R (muBounds n) := by
  obtain ⟨a, rfl⟩ := TauCeti.mem_diagonalSubgroup_iff_exists_diagGL.mp hh₁
  obtain ⟨b, rfl⟩ := TauCeti.mem_diagonalSubgroup_iff_exists_diagGL.mp hh₂
  rw [← map_commutatorElement]
  let k₀ : Fin (n - 1) := ⟨0, by omega⟩
  let l₁ : List (Fin (n - 1) × Rˣ) :=
    [(k₀, a (adjLeft k₀)), (k₀, b (adjLeft k₀)), (k₀, (b (adjLeft k₀) * a (adjLeft k₀))⁻¹)]
  let l₂ : List (Fin (n - 1) × Rˣ) := (List.finRange (n - 1)).flatMap fun k ↦
    [(k, (a (adjRight k))⁻¹), (k, (b (adjRight k))⁻¹), (k, b (adjRight k) * a (adjRight k))]
  refine mem_hBoundedSet_iff.mpr ⟨l₁ ++ l₂, fun i ↦ ?_, ?_⟩
  · rw [List.countP_append]
    have hc₁ : l₁.countP (fun p ↦ p.1 == i) = if k₀ = i then 3 else 0 := by
      by_cases hki : k₀ = i <;> simp [l₁, hki, beq_iff_eq]
    have hc₂ : l₂.countP (fun p ↦ p.1 == i) = 3 := by
      dsimp only [l₂]; simp only [List.countP_flatMap, Function.comp_def]
      rw [show ((List.finRange (n - 1)).map fun k ↦ ([(k, (a (adjRight k))⁻¹),
          (k, (b (adjRight k))⁻¹), (k, b (adjRight k) * a (adjRight k))].countP
          fun p ↦ p.1 == i)) = (List.finRange (n - 1)).map fun k ↦ if k = i then 3 else 0 by
        congr 1; ext k; by_cases hki : k = i <;> simp [hki, beq_iff_eq],
        list_sum_finRange_ite_eq]
    rw [hc₁, hc₂]
    by_cases hi0 : i.1 = 0
    · have hik : k₀ = i := Fin.ext hi0.symm; simp [hi0, hik]
    · have hik : k₀ ≠ i := fun h ↦ hi0 (congrArg Fin.val h).symm
      simp [Nat.pos_of_ne_zero hi0, hik]
  · rw [List.map_append, List.prod_append]
    have hp₁ : (l₁.map fun p ↦ hAdj p.1 p.2).prod = TauCeti.diagGL (fun p : Fin n ↦
        if p = adjLeft k₀ then ⁅a (adjLeft k₀), b (adjLeft k₀)⁆ else 1) := by
      simpa [l₁, mul_assoc] using hAdj_triple_left k₀ (a (adjLeft k₀)) (b (adjLeft k₀))
    have hp₂ : (l₂.map fun p ↦ hAdj p.1 p.2).prod =
        TauCeti.diagGL (fun p : Fin n ↦ ((List.finRange (n - 1)).map fun k ↦
          if p = adjRight k then ⁅a (adjRight k), b (adjRight k)⁆ else 1).prod) := by
      dsimp only [l₂]; rw [list_prod_map_flatMap, ← diagGL_list_prod]
      congr 1; congr 1; funext k
      simpa [mul_assoc] using hAdj_triple_right k (a (adjRight k)) (b (adjRight k))
    rw [hp₁, hp₂, ← map_mul]; congr 1; funext p; simp only [Pi.mul_apply]
    by_cases hp0 : p.1 = 0
    · have hp_eq : p = adjLeft k₀ := Fin.ext (by simp [k₀, hp0])
      have hprod1 : ((List.finRange (n - 1)).map fun k ↦
          if p = adjRight k then ⁅a (adjRight k), b (adjRight k)⁆ else 1).prod = 1 :=
        List.prod_eq_one fun x hx ↦ by
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
          exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (by simp [hp0])
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp_eq h), hprod1, mul_one, hp_eq]; rfl
    · have hp_ne : p ≠ adjLeft k₀ := fun h ↦ hp0 (by simp [h, k₀])
      let kp : Fin (n - 1) := ⟨p.1 - 1, by omega⟩
      have hpk : p = adjRight kp := Fin.ext (by simp [kp]; omega)
      have hcongr : (List.finRange (n - 1)).map (fun k ↦
          if p = adjRight k then ⁅a (adjRight k), b (adjRight k)⁆ else 1) =
          List.ofFn (fun k : Fin (n - 1) ↦ if k = kp then ⁅a p, b p⁆ else 1) := by
        rw [← List.ofFn_id, List.map_ofFn]; congr 1; ext k; dsimp only [Function.comp_apply, id_eq]
        by_cases hkk : k = kp
        · subst hkk; simp [hpk]
        · have hne : p ≠ adjRight k := fun h ↦ hkk (Fin.ext (by
            have hv := congrArg Fin.val h; simp only [adjRight_val, hpk] at hv; omega))
          simp [hkk, hne]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp_ne), hcongr, list_ofFn_ite_eq kp, one_mul]; rfl

private lemma mem_hBounded_mul_uvu_of_isCommutatorProduct_one
    {n : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n) {g : GL (Fin n) D}
    (hg : Group.IsCommutatorProduct 1 g) :
    ∃ h ∈ hBoundedSet n D (kappaPow n 1), ∃ u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
      ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
        ∃ u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) D, g = h * u₁ * v * u₂ := by
  obtain ⟨x, y, rfl⟩ := Group.isCommutatorProduct_one_iff_mem_commutatorSet.mp hg
  obtain ⟨h₁, hh₁, u₁, hu₁, v₁, hv₁, u₂, hu₂, rfl⟩ := exists_diag_mul_uvu_of_gl x
  obtain ⟨h₂, hh₂, u₃, hu₃, v₂, hv₂, u₄, hu₄, rfl⟩ := exists_diag_mul_uvu_of_gl y
  let H := TauCeti.diagonalSubgroup (Fin n) D
  let U := TauCeti.upperUnitriangularGroup (Fin n) D
  let V := Matrix.lowerUnitriangularGroup (Fin n) D
  let H₁₂ := h₂ * h₁ * h₂⁻¹; let H₂₁ := h₂ * h₁
  have hH₁₂ : H₁₂ ∈ H := H.mul_mem (H.mul_mem hh₂ hh₁) (H.inv_mem hh₂)
  have hH₂₁ : H₂₁ ∈ H := H.mul_mem hh₂ hh₁
  have hexp : ⁅h₁ * u₁ * v₁ * u₂, h₂ * u₃ * v₂ * u₄⁆ = ⁅h₁, h₂⁆ *
      ((H₁₂ * u₁ * H₁₂⁻¹) * (H₁₂ * v₁ * H₁₂⁻¹) * ((H₁₂ * u₂ * H₁₂⁻¹) * (H₂₁ * u₃ * H₂₁⁻¹)) *
        (H₂₁ * v₂ * H₂₁⁻¹)) * ((H₂₁ * u₄ * H₂₁⁻¹) * (H₂₁ * u₂⁻¹ * H₂₁⁻¹)) *
      (H₂₁ * v₁⁻¹ * H₂₁⁻¹) * ((H₂₁ * u₁⁻¹ * H₂₁⁻¹) * (h₂ * u₄⁻¹ * h₂⁻¹)) *
      (h₂ * v₂⁻¹ * h₂⁻¹) * (h₂ * u₃⁻¹ * h₂⁻¹) := by
    rw [commutatorElement_def]; dsimp only [H₁₂, H₂₁]; group
  obtain ⟨k₁, hk₁, a₁, ha₁, b₁, hb₁, c₁, hc₁, hstep1⟩ := exists_hBounded_mul_uvu_of_uvuv
    (diag_conj_mem_upper hH₁₂ hu₁) (diag_conj_mem_lower hH₁₂ hv₁)
    (U.mul_mem (diag_conj_mem_upper hH₁₂ hu₂) (diag_conj_mem_upper hH₂₁ hu₃))
    (diag_conj_mem_lower hH₂₁ hv₂)
  obtain ⟨k₂, hk₂, a₂, ha₂, b₂, hb₂, c₂, hc₂, hstep2⟩ := exists_hBounded_mul_uvu_of_uvuv
    ha₁ hb₁ (U.mul_mem hc₁ (U.mul_mem (diag_conj_mem_upper hH₂₁ hu₄)
      (diag_conj_mem_upper hH₂₁ (U.inv_mem hu₂)))) (diag_conj_mem_lower hH₂₁ (V.inv_mem hv₁))
  obtain ⟨k₃, hk₃, a₃, ha₃, b₃, hb₃, c₃, hc₃, hstep3⟩ := exists_hBounded_mul_uvu_of_uvuv
    ha₂ hb₂ (U.mul_mem hc₂ (U.mul_mem (diag_conj_mem_upper hH₂₁ (U.inv_mem hu₁))
      (diag_conj_mem_upper hh₂ (U.inv_mem hu₄)))) (diag_conj_mem_lower hh₂ (V.inv_mem hv₂))
  have hcomm := commutatorElement_mem_hBoundedSet_of_mem_diagonalSubgroup hn hh₁ hh₂
  have hH_mem : ⁅h₁, h₂⁆ * k₁ * k₂ * k₃ ∈ hBoundedSet n D (kappaPow n 1) := by
    refine hBoundedSet_mono (fun i ↦ ?_)
      (mul_mem_hBoundedSet (mul_mem_hBoundedSet (mul_mem_hBoundedSet hcomm hk₁) hk₂) hk₃)
    simp only [Pi.add_apply, kappaPow_one_apply]; omega
  refine ⟨⁅h₁, h₂⁆ * k₁ * k₂ * k₃, hH_mem, a₃, ha₃, b₃, hb₃, c₃ * (h₂ * u₃⁻¹ * h₂⁻¹),
    U.mul_mem hc₃ (diag_conj_mem_upper hh₂ (U.inv_mem hu₃)), ?_⟩
  calc ⁅h₁ * u₁ * v₁ * u₂, h₂ * u₃ * v₂ * u₄⁆
      = ⁅h₁, h₂⁆ * k₁ * (a₁ * b₁ * (c₁ * ((H₂₁ * u₄ * H₂₁⁻¹) * (H₂₁ * u₂⁻¹ * H₂₁⁻¹))) *
          (H₂₁ * v₁⁻¹ * H₂₁⁻¹)) * ((H₂₁ * u₁⁻¹ * H₂₁⁻¹) * (h₂ * u₄⁻¹ * h₂⁻¹)) *
          (h₂ * v₂⁻¹ * h₂⁻¹) * (h₂ * u₃⁻¹ * h₂⁻¹) := by rw [hexp, hstep1]; group
    _ = ⁅h₁, h₂⁆ * k₁ * k₂ * (a₂ * b₂ * (c₂ * ((H₂₁ * u₁⁻¹ * H₂₁⁻¹) * (h₂ * u₄⁻¹ * h₂⁻¹))) *
          (h₂ * v₂⁻¹ * h₂⁻¹)) * (h₂ * u₃⁻¹ * h₂⁻¹) := by rw [hstep2]; group
    _ = (⁅h₁, h₂⁆ * k₁ * k₂ * k₃) * a₃ * b₃ * (c₃ * (h₂ * u₃⁻¹ * h₂⁻¹)) := by rw [hstep3]; group

/-- **Lemma 5**: `[GL(n, D), GL(n, D)]_{≤ p} ⊆ H_{≤ κ^p} U V U` for
`2 ≤ n` and `1 ≤ p`. -/
theorem mem_hBounded_mul_uvu_of_isCommutatorProduct {n p : ℕ} {D : Type*} [DivisionRing D]
    (hn : 2 ≤ n) (hp : 1 ≤ p) {g : GL (Fin n) D} (hg : Group.IsCommutatorProduct p g) :
    ∃ h ∈ hBoundedSet n D (kappaPow n p), ∃ u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
      ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
        ∃ u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) D, g = h * u₁ * v * u₂ := by
  induction p generalizing g with
  | zero => omega
  | succ p ih =>
    rcases p with _ | p
    · exact mem_hBounded_mul_uvu_of_isCommutatorProduct_one hn hg
    · obtain ⟨L, hL_len, rfl⟩ := hg
      rcases L with _ | ⟨q, tl⟩
      · simp at hL_len
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hL_len
        have hq1 : Group.IsCommutatorProduct 1 ⁅q.1, q.2⁆ := ⟨[q], rfl, by simp⟩
        obtain ⟨h₁, hh₁, u₁, hu₁, v₁, hv₁, u₂, hu₂, h1⟩ :=
          mem_hBounded_mul_uvu_of_isCommutatorProduct_one hn hq1
        obtain ⟨h₂, hh₂, u₃, hu₃, v₂, hv₂, u₄, hu₄, h2⟩ := ih (Nat.succ_pos p) ⟨tl, hL_len, rfl⟩
        have hh₂D := hBoundedSet_subset_diagonalSubgroup _ hh₂
        obtain ⟨h₃, hh₃, u_a, hu_a, v_b, hv_b, u_c, hu_c, huv⟩ :=
          exists_hBounded_mul_uvu_of_uvuv (diag_inv_conj_mem_upper_lb hh₂D hu₁)
            (diag_inv_conj_mem_lower_lb hh₂D hv₁)
            ((TauCeti.upperUnitriangularGroup (Fin n) D).mul_mem
              (diag_inv_conj_mem_upper_lb hh₂D hu₂) hu₃) hv₂
        have hH_mem : h₁ * h₂ * h₃ ∈ hBoundedSet n D (kappaPow n (p + 1 + 1)) := by
          refine hBoundedSet_mono (fun i ↦ ?_)
            (mul_mem_hBoundedSet (mul_mem_hBoundedSet hh₁ hh₂) hh₃)
          simp only [Pi.add_apply] at hh₂ ⊢; rw [kappaPow_succ_apply (by omega : 1 ≤ p + 1)]; omega
        refine ⟨h₁ * h₂ * h₃, hH_mem, u_a, hu_a, v_b, hv_b, u_c * u₄,
          (TauCeti.upperUnitriangularGroup (Fin n) D).mul_mem hu_c hu₄, ?_⟩
        rw [List.map_cons, List.prod_cons, h1, h2, show (h₁ * u₁ * v₁ * u₂) * (h₂ * u₃ * v₂ * u₄) =
            (h₁ * h₂) * ((h₂⁻¹ * u₁ * h₂) * (h₂⁻¹ * v₁ * h₂) *
              ((h₂⁻¹ * u₂ * h₂) * u₃) * v₂) * u₄ by group, huv]
        group

end CommutatorContainment

/-! ### Diagonal intersection (Lemma 6) and row extraction (Lemma 9) -/
section IntersectionAndSKappa

/-- **Lemma 6 (elementwise)**: if `g ∈ H` decomposes as `h * u₁ * v * u₂` with
`h ∈ H_{≤ κ}`, `u₁, u₂ ∈ U`, `v ∈ V`, then `g = h`. -/
theorem eq_of_eq_mul_uvu_of_mem_diagonalSubgroup {n : ℕ} {D : Type*} [DivisionRing D]
    {κ : Fin (n - 1) → ℕ} {g h u₁ v u₂ : GL (Fin n) D}
    (hgH : g ∈ TauCeti.diagonalSubgroup (Fin n) D) (hh : h ∈ hBoundedSet n D κ)
    (hu₁ : u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) D)
    (hu₂ : u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) D) (heq : g = h * u₁ * v * u₂) :
    g = h := by
  let B := upperTriangularSubgroup (Fin n) D
  let H := TauCeti.diagonalSubgroup (Fin n) D; let U := TauCeti.upperUnitriangularGroup (Fin n) D
  have hhH := hBoundedSet_subset_diagonalSubgroup κ hh
  have hvB : v ∈ B := by
    rw [show v = (h * u₁)⁻¹ * g * u₂⁻¹ by rw [heq]; group]
    exact B.mul_mem (B.mul_mem (B.inv_mem (B.mul_mem (diagonalSubgroup_le_upperTriangularSubgroup
      (Fin n) D hhH) (upperUnitriangularGroup_le_upperTriangularSubgroup (Fin n) D hu₁)))
      (diagonalSubgroup_le_upperTriangularSubgroup (Fin n) D hgH))
      (B.inv_mem (upperUnitriangularGroup_le_upperTriangularSubgroup (Fin n) D hu₂))
  have hv1 : v = 1 := by
    have hvbot : v ∈ Matrix.lowerUnitriangularGroup (Fin n) D ⊓ B := ⟨hv, hvB⟩
    rwa [lowerUnitriangularGroup_inf_upperTriangularSubgroup, Subgroup.mem_bot] at hvbot
  have hu12 : u₁ * u₂ = 1 := by
    have huH : u₁ * u₂ ∈ H := by
      rw [show u₁ * u₂ = h⁻¹ * g by rw [heq, hv1]; group]; exact H.mul_mem (H.inv_mem hhH) hgH
    have hubot : u₁ * u₂ ∈ U ⊓ H := ⟨U.mul_mem hu₁ hu₂, huH⟩
    rwa [upperUnitriangularGroup_inf_diagonalSubgroup, Subgroup.mem_bot] at hubot
  rw [heq, hv1, mul_one, mul_assoc, hu12, mul_one]

/-- **Lemma 6 (membership)**: if `g ∈ H ∩ (H_{≤ κ} U V U)`, then `g ∈ H_{≤ κ}`. -/
theorem mem_hBoundedSet_of_eq_mul_uvu_of_mem_diagonalSubgroup {n : ℕ} {D : Type*} [DivisionRing D]
    {κ : Fin (n - 1) → ℕ} {g h u₁ v u₂ : GL (Fin n) D}
    (hgH : g ∈ TauCeti.diagonalSubgroup (Fin n) D) (hh : h ∈ hBoundedSet n D κ)
    (hu₁ : u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) D)
    (hu₂ : u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) D) (heq : g = h * u₁ * v * u₂) :
    g ∈ hBoundedSet n D κ := by
  rwa [eq_of_eq_mul_uvu_of_mem_diagonalSubgroup hgH hh hu₁ hv hu₂ heq]

open scoped Pointwise in
/-- **Lemma 6 (set equality)**: `(H_{≤ κ} U V U) ∩ H = H_{≤ κ}`. -/
theorem hBoundedSet_mul_uvu_inter_diagonalSubgroup {n : ℕ} {D : Type*} [DivisionRing D]
    (κ : Fin (n - 1) → ℕ) :
    (hBoundedSet n D κ * (TauCeti.upperUnitriangularGroup (Fin n) D : Set (GL (Fin n) D)) *
      (Matrix.lowerUnitriangularGroup (Fin n) D : Set (GL (Fin n) D)) *
      (TauCeti.upperUnitriangularGroup (Fin n) D : Set (GL (Fin n) D))) ∩
      (TauCeti.diagonalSubgroup (Fin n) D : Set (GL (Fin n) D)) = hBoundedSet n D κ := by
  apply Set.Subset.antisymm
  · rintro g ⟨hgUVU, hgH⟩
    obtain ⟨_, hw, u₂, hu₂, rfl⟩ := Set.mem_mul.mp hgUVU
    obtain ⟨_, hy, v, hv, rfl⟩ := Set.mem_mul.mp hw
    obtain ⟨h, hh, u₁, hu₁, rfl⟩ := Set.mem_mul.mp hy
    exact mem_hBoundedSet_of_eq_mul_uvu_of_mem_diagonalSubgroup hgH hh hu₁ hv hu₂ rfl
  · intro h hh
    refine ⟨Set.mem_mul.mpr ⟨h * 1 * 1, Set.mem_mul.mpr ⟨h * 1, Set.mem_mul.mpr ⟨h, hh, 1,
        (TauCeti.upperUnitriangularGroup (Fin n) D).one_mem, rfl⟩,
      1, (Matrix.lowerUnitriangularGroup (Fin n) D).one_mem, rfl⟩,
      1, (TauCeti.upperUnitriangularGroup (Fin n) D).one_mem, by simp⟩,
      hBoundedSet_subset_diagonalSubgroup κ hh⟩

/-- Functional `s(κ) = max 0 (κ_0 - 2) + ∑_{i ≥ 1} max 0 (κ_i - 1)`. -/
def sKappa {n : ℕ} (κ : Fin (n - 1) → ℕ) : ℕ :=
  ∑ i : Fin (n - 1), if i.1 = 0 then κ i - 2 else κ i - 1

/-- Definitional unfolding of `sKappa`. -/
theorem sKappa_def {n : ℕ} (κ : Fin (n - 1) → ℕ) :
    sKappa κ = ∑ i : Fin (n - 1), if i.1 = 0 then κ i - 2 else κ i - 1 := by rfl

/-- Integer-cast form of `sKappa` using explicit `max 0 ((κ i : ℤ) - 2)` and
`max 0 ((κ i : ℤ) - 1)`. -/
theorem sKappa_eq_int {n : ℕ} (κ : Fin (n - 1) → ℕ) :
    (sKappa κ : ℤ) =
      ∑ i : Fin (n - 1), if i.1 = 0 then max 0 ((κ i : ℤ) - 2) else max 0 ((κ i : ℤ) - 1) := by
  rw [sKappa_def, Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega

private lemma list_prod_ite_eq_filter {n : ℕ} {G : Type*} [Group G] :
    ∀ (l : List (Fin (n - 1) × G)) (k : Fin (n - 1)),
      (l.map fun p ↦ if p.1 == k then p.2 else 1).prod =
          ((l.filter fun p ↦ p.1 == k).map Prod.snd).prod ∧
        (l.map fun p ↦ if p.1 == k then p.2⁻¹ else 1).prod =
          ((l.filter fun p ↦ p.1 == k).map (Inv.inv ∘ Prod.snd)).prod
  | [], _ => by simp
  | p :: tl, k => by
    have ih := list_prod_ite_eq_filter tl k
    simp only [List.map_cons, List.prod_cons, List.filter_cons]
    by_cases hp : p.1 = k
    · simp only [beq_iff_eq.mpr hp, ↓reduceIte, List.map_cons, List.prod_cons,
        Function.comp_apply, ih.1, ih.2, and_self]
    · simp only [beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte, one_mul,
        ih.1, ih.2, and_self]

private lemma list_two_adj_eq {n : ℕ} {G : Type*} [Group G] :
    ∀ (l : List (Fin (n - 1) × G)) {i_prev i : Fin (n - 1)}, i_prev ≠ i →
      let L := (l.filter fun p ↦ p.1 == i_prev || p.1 == i).map (fun p ↦ (p.1 == i, p.2))
      (l.map fun p ↦ if p.1 == i then p.2 else if p.1 == i_prev then p.2⁻¹ else 1).prod =
          (L.map fun q ↦ if q.1 then q.2 else q.2⁻¹).prod ∧
        (L.filter fun q ↦ q.1).map Prod.snd = (l.filter fun p ↦ p.1 == i).map Prod.snd ∧
        (L.filter fun q ↦ !q.1).map Prod.snd = (l.filter fun p ↦ p.1 == i_prev).map Prod.snd
  | [], _, _, _ => by simp
  | p :: tl, i_prev, i, hne => by
    rcases list_two_adj_eq tl hne with ⟨ih1, ih2, ih3⟩; dsimp only at ih1 ih2 ih3 ⊢
    simp only [List.map_cons, List.prod_cons, List.filter_cons]
    by_cases hi : p.1 = i
    · have hb2 : (p.1 == i_prev) = false := beq_false_of_ne (hi ▸ hne.symm)
      simp only [beq_iff_eq.mpr hi, hb2, Bool.or_true, ↓reduceIte, List.filter_cons,
        List.map_cons, List.prod_cons, Bool.not_true, Bool.false_eq_true, ih1, ih2, ih3, and_self]
    · by_cases hp : p.1 = i_prev
      · simp only [beq_false_of_ne hi, beq_iff_eq.mpr hp, Bool.true_or, Bool.false_eq_true,
          ↓reduceIte, List.filter_cons, List.map_cons, List.prod_cons, Bool.not_false,
          ih1, ih2, ih3, and_self]
      · simp only [beq_false_of_ne hi, beq_false_of_ne hp, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte, one_mul, ih1, ih2, ih3, and_self]

/-- **Lemma 9**: if `diag(1, ..., 1, τ) ∈ H_{≤ κ}` with `2 ≤ n`, then
`τ` is a product of `sKappa κ` commutators in `Dˣ`. -/
theorem isCommutatorProduct_sKappa_of_lastDiag_mem_hBoundedSet
    {n : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n) (κ : Fin (n - 1) → ℕ) (τ : Dˣ)
    (hg : TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1) ∈ hBoundedSet n D κ) :
    Group.IsCommutatorProduct (sKappa κ) τ := by
  obtain ⟨l, hl_cnt, hl_prod⟩ := mem_hBoundedSet_iff.mp hg
  have hdiag : TauCeti.diagGL (fun j : Fin n ↦ (l.map fun p ↦
      if j = adjLeft p.1 then p.2 else if j = adjRight p.1 then p.2⁻¹ else 1).prod) =
      TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1) := by
    rw [← hl_prod, ← diagGL_list_prod]; congr 1; ext p; simp only [hAdj_def, hMat_def]
  have hdiag_eq : ∀ j : Fin n, (l.map fun p ↦
      if j = adjLeft p.1 then p.2 else if j = adjRight p.1 then p.2⁻¹ else 1).prod =
      if j.1 + 1 = n then τ else 1 := fun j ↦ Units.ext (by
    simpa [TauCeti.diagGL_apply] using congrArg
      (fun x : GL (Fin n) D ↦ (x : Matrix (Fin n) (Fin n) D) j j) hdiag)
  let prefInv : Fin (n - 1) → Dˣ := fun i ↦
    ((l.filter fun p ↦ p.1 == i).map (Inv.inv ∘ Prod.snd)).prod
  let S : ℕ → Finset (Fin (n - 1)) := fun m ↦ Finset.univ.filter fun j ↦ j.1 ≤ m
  have hpref_len : ∀ i : Fin (n - 1), (l.filter fun p ↦ p.1 == i).length ≤ κ i := fun i ↦ by
    rw [← List.countP_eq_length_filter]; exact hl_cnt i
  have hrec : ∀ (m : ℕ) (hm : m < n - 1), Group.IsCommutatorProduct
      (∑ j ∈ S m, if j.1 = 0 then κ j - 2 else κ j - 1) (prefInv ⟨m, hm⟩) := by
    intro m; induction m with
    | zero =>
      intro hm; let i₀ : Fin (n - 1) := ⟨0, hm⟩
      have h0 : ((l.filter fun p ↦ p.1 == i₀).map Prod.snd).prod = 1 := by
        rw [← (list_prod_ite_eq_filter l i₀).1]
        have h := hdiag_eq ⟨0, by omega⟩
        rw [ite_eq_right_iff.mpr (fun he ↦ by simp at he; omega)] at h
        refine Eq.trans ?_ h; congr 2; funext p
        have hL : ((⟨0, by omega⟩ : Fin n) = adjLeft p.1) ↔ p.1 = i₀ := by
          simp [Fin.ext_iff, i₀, eq_comm]
        have hR : ((⟨0, by omega⟩ : Fin n) = adjRight p.1) ↔ False :=
          iff_false_intro fun he ↦ by have hv := congrArg Fin.val he; simp at hv
        simp only [beq_iff_eq, hL, hR, ↓reduceIte]
      have hfilt : S 0 = {i₀} := by ext j; simp [S, i₀, Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton]; simp only [i₀, ↓reduceIte]
      have hcomm := (isCommutatorProduct_map_inv_prod_of_prod_eq_one h0).mono
        (Nat.sub_le_sub_right (by simpa using hpref_len i₀) 2)
      simpa only [prefInv, List.map_map] using hcomm
    | succ m ih =>
      intro hm; let i_prev : Fin (n - 1) := ⟨m, by omega⟩; let i : Fin (n - 1) := ⟨m + 1, hm⟩
      let c_i := (l.filter fun p ↦ p.1 == i).map Prod.snd
      have hsum_split : (∑ j ∈ S (m + 1), if j.1 = 0 then κ j - 2 else κ j - 1) =
          (∑ j ∈ S m, if j.1 = 0 then κ j - 2 else κ j - 1) + (κ i - 1) := by
        have hfilt : S (m + 1) = insert i (S m) := by
          ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; dsimp only [i]; omega
        rw [hfilt, Finset.sum_insert (by simp [S, i])]; simp [i, add_comm]
      by_cases hci : c_i.length = 0
      · have hl_nil : l.filter (fun p ↦ p.1 == i) = [] :=
          List.length_eq_zero_iff.mp (by simpa [c_i] using hci)
        have h1 : prefInv i = 1 := by simp [prefInv, hl_nil]
        exact (Group.isCommutatorProduct_zero_iff.mpr h1).mono (Nat.zero_le _)
      · have hpos : 1 ≤ c_i.length := Nat.pos_of_ne_zero hci
        have hne : i_prev ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [i_prev, i] at this
        have h := hdiag_eq ⟨m + 1, by omega⟩
        rw [ite_eq_right_iff.mpr (fun he ↦ by simp at he; omega)] at h
        have hdiag_mid : (l.map fun p ↦
            if p.1 == i then p.2 else if p.1 == i_prev then p.2⁻¹ else 1).prod = 1 := by
          refine Eq.trans ?_ h; congr 2; funext p
          have hL : ((⟨m + 1, by omega⟩ : Fin n) = adjLeft p.1) ↔ p.1 = i := by
            simp [Fin.ext_iff, i, eq_comm]
          have hR : ((⟨m + 1, by omega⟩ : Fin n) = adjRight p.1) ↔ p.1 = i_prev := by
            simp only [Fin.ext_iff, adjRight_val, i_prev]; omega
          simp only [beq_iff_eq, hL, hR]
        rcases list_two_adj_eq l hne with ⟨hL_prod, hL_true, hL_false⟩; rw [hL_prod] at hdiag_mid
        have hstep := isCommutatorProduct_filter_true_of_prod_eq_one hdiag_mid
          (by rw [hL_true]; exact hpos)
          (by simpa [hL_false, prefInv, List.map_map] using ih (by omega))
        rw [hL_true, List.map_map] at hstep; rw [hsum_split]
        exact hstep.mono (Nat.add_le_add_left (Nat.sub_le_sub_right
          (by simpa [c_i] using hpref_len i) 1) _)
  have hlast := hrec (n - 2) (by omega)
  have hfilt_univ : S (n - 2) = Finset.univ := by
    ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [hfilt_univ, ← sKappa_def] at hlast
  have htau : prefInv ⟨n - 2, by omega⟩ = τ := by
    have h := hdiag_eq ⟨n - 1, by omega⟩
    rw [ite_eq_left_iff.mpr (fun he ↦ absurd (by dsimp; omega) he)] at h
    dsimp only [prefInv]; rw [← (list_prod_ite_eq_filter l ⟨n - 2, by omega⟩).2, ← h]
    congr 2; funext p
    have hL : ((⟨n - 1, by omega⟩ : Fin n) = adjLeft p.1) ↔ False :=
      iff_false_intro fun he ↦ by have hv := congrArg Fin.val he; simp at hv; omega
    have hR : ((⟨n - 1, by omega⟩ : Fin n) = adjRight p.1) ↔
        p.1 = (⟨n - 2, by omega⟩ : Fin (n - 1)) := by simp only [Fin.ext_iff, adjRight_val]; omega
    simp only [beq_iff_eq, hL, hR, ↓reduceIte]
  rwa [htau] at hlast

end IntersectionAndSKappa

/-! ### Exact `s(κ^d)`, Theorem 1, and Corollary 1 -/
section TheoremAndCorollary

private lemma two_mul_sum_fin_sub (m : ℕ) : 2 * ∑ k : Fin m, (m - k.1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hsub : ∑ k : Fin m, (m + 1 - k.succ.1) = ∑ k : Fin m, (m - k.1) :=
      Finset.sum_congr rfl fun k _ ↦ by simp
    simp only [Fin.val_zero, Nat.sub_zero, hsub, mul_add]; rw [ih]; ring

/-- Exact formula for `s(κ^d)` (`2 ≤ n`, `1 ≤ d`):
`sKappa (kappaPow n d) = d * (8 * n ^ 2 - 13 * n + 8) - (2 * n ^ 2 - 3 * n + 2)`. -/
theorem sKappa_kappaPow {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    sKappa (kappaPow n d) = d * (8 * n ^ 2 - 13 * n + 8) - (2 * n ^ 2 - 3 * n + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [sKappa_def]
  change (∑ i : Fin (m + 1), if i.1 = 0 then kappaPow (m + 2) d i - 2
    else kappaPow (m + 2) d i - 1) = _
  rw [Fin.sum_univ_succ]; let z : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  rw [show (0 : Fin (m + 1)) = z from rfl]
  have h0 : (if z.1 = 0 then kappaPow (m + 2) d z - 2 else kappaPow (m + 2) d z - 1) =
      d * (8 * m + 14) - (2 * m + 4) := by
    simp only [z, ↓reduceIte, kappaPow_apply]
    rw [muBounds_of_val_eq_zero rfl, lambdaBounds_of_val_eq_zero rfl,
      show m + 2 - 1 = m + 1 from rfl]
    have h4 : 1 ≤ 4 * d := (by omega); have h3 : 3 ≤ 4 * d - 1 := by omega
    have h1 : 2 * m + 4 ≤ d * (8 * m + 14) := by nlinarith
    have h2 : 2 ≤ d * 6 + (4 * d - 1) * (2 * (m + 1)) := by nlinarith
    zify [h4, h1, h2]; ring
  have htail : (∑ k : Fin m, if k.succ.1 = 0 then kappaPow (m + 2) d k.succ - 2
      else kappaPow (m + 2) d k.succ - 1) =
      ∑ k : Fin m, ((3 * d - 1) + (4 * d - 1) * 4 * (m - k.1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkpos : 0 < k.succ.1 := Nat.succ_pos k.1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkpos.ne'), kappaPow_apply,
      muBounds_of_pos hkpos, lambdaBounds_of_pos hkpos, show m + 2 - 1 - k.succ.1 = m - k.1 by simp]
    have h3 : 1 ≤ d * 3 + (4 * d - 1) * (4 * (m - k.1)) := by omega
    have h4 : 1 ≤ 3 * d := (by omega); have h5 : 1 ≤ 4 * d := by omega
    zify [h3, h4, h5]; ring
  rw [h0, htail, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    ← Finset.mul_sum, show (4 * d - 1) * 4 * ∑ k : Fin m, (m - k.1) =
      (4 * d - 1) * 2 * (m * (m + 1)) by rw [← two_mul_sum_fin_sub]; ring]
  have hpoly1 : 8 * (m + 2) ^ 2 - 13 * (m + 2) + 8 = 8 * m ^ 2 + 19 * m + 14 := by
    have hge : 13 * (m + 2) ≤ 8 * (m + 2) ^ 2 := (by nlinarith); zify [hge]; ring
  have hpoly2 : 2 * (m + 2) ^ 2 - 3 * (m + 2) + 2 = 2 * m ^ 2 + 5 * m + 4 := by
    have hge : 3 * (m + 2) ≤ 2 * (m + 2) ^ 2 := (by nlinarith); zify [hge]; ring
  rw [hpoly1, hpoly2]
  have hA1 : 2 * m + 4 ≤ d * (8 * m + 14) := by nlinarith
  have hA2 : 1 ≤ 3 * d := (by omega); have hA3 : 1 ≤ 4 * d := by omega
  have hA4 : 2 * m ^ 2 + 5 * m + 4 ≤ d * (8 * m ^ 2 + 19 * m + 14) := by nlinarith
  zify [hA1, hA2, hA3, hA4]; ring

/-- Integer-cast formula for `sKappa (kappaPow n d)` (`2 ≤ n`, `1 ≤ d`). -/
theorem sKappa_kappaPow_int {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (sKappa (kappaPow n d) : ℤ) =
      (d : ℤ) * (8 * (n : ℤ) ^ 2 - 13 * (n : ℤ) + 8) - 2 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 2 := by
  rw [sKappa_kappaPow hn hd]
  have h1 : 13 * n ≤ 8 * n ^ 2 := (by nlinarith); have h2 : 3 * n ≤ 2 * n ^ 2 := by nlinarith
  have h3 : 2 * n ^ 2 - 3 * n + 2 ≤ d * (8 * n ^ 2 - 13 * n + 8) :=
    (by zify [h1, h2]; nlinarith : 2 * n ^ 2 - 3 * n + 2 ≤ 8 * n ^ 2 - 13 * n + 8).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  zify [h3, h1, h2]; ring

/-- Upper bound
`sKappa (kappaPow n d) ≤ d * (8 * n ^ 2 - 13 * n + 8) - (2 * n ^ 2 - 3 * n + 1)`. -/
theorem sKappa_kappaPow_le {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    sKappa (kappaPow n d) ≤ d * (8 * n ^ 2 - 13 * n + 8) - (2 * n ^ 2 - 3 * n + 1) := by
  rw [sKappa_kappaPow hn hd]; exact Nat.sub_le_sub_left (by omega) _

/-- Sharp form of **Theorem 1**: if `diag(1, ..., 1, τ)` is a product
of `d ≥ 1` commutators in `GL(n, D)` (`2 ≤ n`), then `τ` is a product of
`d * (8 * n ^ 2 - 13 * n + 8) - (2 * n ^ 2 - 3 * n + 2)` commutators in `Dˣ`. -/
theorem theorem_lengthOfTau_sharp {n d : ℕ} {D : Type*} [DivisionRing D]
    (hn : 2 ≤ n) (hd : 1 ≤ d) (τ : Dˣ)
    (hg : Group.IsCommutatorProduct d
      (TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1) : GL (Fin n) D)) :
    Group.IsCommutatorProduct
      (d * (8 * n ^ 2 - 13 * n + 8) - (2 * n ^ 2 - 3 * n + 2)) τ := by
  obtain ⟨h, hh, u₁, hu₁, v, hv, u₂, hu₂, heq⟩ :=
    mem_hBounded_mul_uvu_of_isCommutatorProduct hn hd hg
  have hmem := mem_hBoundedSet_of_eq_mul_uvu_of_mem_diagonalSubgroup
    (TauCeti.diagGL_mem_diagonalSubgroup _) hh hu₁ hv hu₂ heq
  rw [← sKappa_kappaPow hn hd]
  exact isCommutatorProduct_sKappa_of_lastDiag_mem_hBoundedSet hn (kappaPow n d) τ hmem

/-- **Theorem 1**: if `diag(1, ..., 1, τ)` is a product of `d ≥ 1`
commutators in `GL(n, D)` (`2 ≤ n`), then `τ` is a product of
`d * (8 * n ^ 2 - 13 * n + 8) - (2 * n ^ 2 - 3 * n + 1)` commutators in `Dˣ`. -/
theorem theorem_lengthOfTau {n d : ℕ} {D : Type*} [DivisionRing D]
    (hn : 2 ≤ n) (hd : 1 ≤ d) (τ : Dˣ)
    (hg : Group.IsCommutatorProduct d
      (TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1) : GL (Fin n) D)) :
    Group.IsCommutatorProduct
      (d * (8 * n ^ 2 - 13 * n + 8) - (2 * n ^ 2 - 3 * n + 1)) τ :=
  (theorem_lengthOfTau_sharp hn hd τ hg).mono (Nat.sub_le_sub_left (by omega) _)

private lemma not_isMulCommutative_units {D : Type*} [DivisionRing D]
    (hc : 1 ≤ divUnitsCommutatorWidth D) : ¬ IsMulCommutative Dˣ := by
  have hne0 : Group.commutatorWidth Dˣ ≠ 0 := by
    intro h0; rw [divUnitsCommutatorWidth_def, h0] at hc; exact absurd hc (by simp)
  exact (Group.commutatorWidth_eq_zero_iff.not).mp hne0

private lemma exists_ne_zero_ne_one_of_one_le_divUnitsCommutatorWidth {D : Type*}
    [DivisionRing D] (hc : 1 ≤ divUnitsCommutatorWidth D) : ∃ a : D, a ≠ 0 ∧ a ≠ 1 := by
  by_contra! hall; apply not_isMulCommutative_units hc
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  have ha : a = 1 := Units.ext (hall (a : D) a.ne_zero)
  have hb : b = 1 := Units.ext (hall (b : D) b.ne_zero); rw [ha, hb]

private lemma lastDiag_mem_elementarySubgroup {n : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n)
    {τ : Dˣ} (hτ : τ ∈ _root_.commutator Dˣ) :
    TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1) ∈
      TauCeti.elementarySubgroup (Fin n) D := by
  rw [Matrix.GeneralLinearGroup.diagGL_fin_mem_elementarySubgroup_iff hn]
  have hcongr : (List.ofFn fun i : Fin n ↦ if i.1 + 1 = n then τ else 1) =
      List.ofFn fun i : Fin n ↦ if i = ⟨n - 1, by omega⟩ then τ else 1 := by
    congr 1; funext i; split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
  rw [hcongr, list_ofFn_ite_eq ⟨n - 1, by omega⟩]; exact hτ

private lemma lastDiag_nonCentral_of_ne_one {n : ℕ} {D : Type*} [DivisionRing D]
    (hn : 2 ≤ n) {τ : Dˣ} (hτ : τ ≠ 1)
    (hE : TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1) ∈
      TauCeti.elementarySubgroup (Fin n) D) :
    (⟨TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1), hE⟩ :
      TauCeti.elementarySubgroup (Fin n) D) ∉
        Subgroup.center (TauCeti.elementarySubgroup (Fin n) D) := by
  intro hZ; have hZg := (center_elementarySubgroup_eq hn _).mp hZ
  let i0 : Fin n := ⟨0, by omega⟩; let il : Fin n := ⟨n - 1, by omega⟩
  have hi0l : i0 ≠ il := fun h ↦ by have := congrArg Fin.val h; simp only [i0, il] at this; omega
  have hmat := congrArg (fun x : GL (Fin n) D ↦ (x : Matrix (Fin n) (Fin n) D) i0 il)
    (Subgroup.mem_center_iff.mp hZg (TauCeti.transvectionUnit hi0l (1 : D))).symm
  rw [Units.val_mul, Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.mul_diagonal,
    transvectionUnit_apply] at hmat
  have hd0 : (if i0.1 + 1 = n then τ else 1) = 1 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [i0]; omega)
  have hdl : (if il.1 + 1 = n then τ else 1) = τ :=
    ite_eq_left_iff.mpr fun h ↦ absurd (by simp [il]; omega) h
  simp only [hi0l, ↓reduceIte, true_and, zero_add, hd0, hdl, Units.val_one, one_mul,
    mul_one] at hmat
  exact hτ (Units.ext hmat.symm)

private lemma one_le_commutatorLength_lastDiag {n : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n)
    {τ : Dˣ} (hτ : τ ≠ 1)
    (hgC : TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1) ∈
      _root_.commutator (GL (Fin n) D)) :
    1 ≤ Group.commutatorLength
      ⟨TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1), hgC⟩ := by
  by_contra hlt
  have hz : Group.commutatorLength
      ⟨TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1), hgC⟩ = 0 := by omega
  rw [Group.commutatorLength_eq_zero_iff, Subtype.ext_iff] at hz
  have hmat := congrArg (fun z : GL (Fin n) D ↦
    (z : Matrix (Fin n) (Fin n) D) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) hz
  simp only [Subgroup.coe_one, Units.val_one, Matrix.one_apply_eq, TauCeti.diagGL_apply,
    ↓reduceIte] at hmat
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)] at hmat; exact hτ (Units.ext hmat)

private lemma lastDiag_commutatorLength_le_nonCentralElemGLWidth {n : ℕ} {D : Type*}
    [DivisionRing D] (hn : 2 ≤ n) (hc : 1 ≤ divUnitsCommutatorWidth D)
    (ξ : ↥(_root_.commutator Dˣ)) :
    (Group.commutatorLength ξ : ℕ∞) + ((2 * n ^ 2 - 3 * n + 2 : ℕ) : ℕ∞) ≤
      nonCentralElemGLWidth n D * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) := by
  have hE_eq_comm : _root_.commutator (GL (Fin n) D) = TauCeti.elementarySubgroup (Fin n) D :=
    Matrix.GeneralLinearGroup.commutator_eq_elementarySubgroup (by simpa using hn)
      (Or.inr (exists_ne_zero_ne_one_of_one_le_divUnitsCommutatorWidth hc))
  by_cases hξ1 : (ξ : Dˣ) = 1
  · rw [Group.commutatorLength_eq_zero_iff.mpr (Subtype.ext hξ1), Nat.cast_zero, zero_add]
    have hnc_ge1 : (1 : ℕ∞) ≤ nonCentralElemGLWidth n D := by
      have hnc := not_isMulCommutative_units hc
      rw [isMulCommutative_iff] at hnc; push Not at hnc; obtain ⟨x, y, hxy⟩ := hnc
      have hcomm1 : ⁅x, y⁆ ≠ 1 := fun h ↦ hxy (commutatorElement_eq_one_iff_commute.mp h).eq
      have hg₀E := lastDiag_mem_elementarySubgroup hn
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
      have hg₀C : TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then ⁅x, y⁆ else 1) ∈
          _root_.commutator (GL (Fin n) D) := hE_eq_comm ▸ hg₀E
      exact le_trans (by exact_mod_cast one_le_commutatorLength_lastDiag hn hcomm1 hg₀C)
        (le_nonCentralElemGLWidth (g := ⟨_, hg₀C⟩) hg₀E
          (lastDiag_nonCentral_of_ne_one hn hcomm1 hg₀E))
    have h1 : 13 * n ≤ 8 * n ^ 2 := (by nlinarith); have h2 : 3 * n ≤ 2 * n ^ 2 := by nlinarith
    calc ((2 * n ^ 2 - 3 * n + 2 : ℕ) : ℕ∞)
        ≤ ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) := by exact_mod_cast (by zify [h1, h2]; nlinarith :
          2 * n ^ 2 - 3 * n + 2 ≤ 8 * n ^ 2 - 13 * n + 8)
      _ = 1 * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) := (one_mul _).symm
      _ ≤ nonCentralElemGLWidth n D * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) := by gcongr
  · have hgE := lastDiag_mem_elementarySubgroup hn ξ.2
    have hgC : TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then (ξ : Dˣ) else 1) ∈
        _root_.commutator (GL (Fin n) D) := hE_eq_comm ▸ hgE
    have hg_le := le_nonCentralElemGLWidth (g := ⟨_, hgC⟩) hgE
      (lastDiag_nonCentral_of_ne_one hn hξ1 hgE)
    cases hW : nonCentralElemGLWidth n D with
    | top =>
      have hpos : (8 * n ^ 2 - 13 * n + 8 : ℕ) ≠ 0 := by
        have h1 : 13 * n ≤ 8 * n ^ 2 := (by nlinarith); zify [h1]; nlinarith
      rw [ENat.top_mul (by exact_mod_cast hpos)]; exact le_top
    | coe C₀ =>
      rw [hW] at hg_le
      have hd_le : Group.commutatorLength ⟨_, hgC⟩ ≤ C₀ := by exact_mod_cast hg_le
      have hd_ge1 := one_le_commutatorLength_lastDiag hn hξ1 hgC
      have hξ_le := Group.commutatorLength_le_of_isCommutatorProduct (g := ξ)
        (theorem_lengthOfTau_sharp hn hd_ge1 (ξ : Dˣ)
          (Group.isCommutatorProduct_commutatorLength ⟨_, hgC⟩))
      have h1 : 13 * n ≤ 8 * n ^ 2 := (by nlinarith); have h2 : 3 * n ≤ 2 * n ^ 2 := by nlinarith
      have hsub : 2 * n ^ 2 - 3 * n + 2 ≤
          Group.commutatorLength ⟨_, hgC⟩ * (8 * n ^ 2 - 13 * n + 8) :=
        (by zify [h1, h2]; nlinarith : 2 * n ^ 2 - 3 * n + 2 ≤ 8 * n ^ 2 - 13 * n + 8).trans
          (Nat.le_mul_of_pos_left _ hd_ge1)
      exact_mod_cast (Nat.add_le_of_le_sub hsub hξ_le).trans (Nat.mul_le_mul_right _ hd_le)

/-- Sharp `ℕ∞` form of **Corollary 1**:
`c + (2n² - 3n + 2) ≤ C * (8n² - 13n + 8)` whenever `2 ≤ n` and `1 ≤ c`. -/
theorem corollary_lower_sharp {n : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n)
    (hc : 1 ≤ divUnitsCommutatorWidth D) :
    divUnitsCommutatorWidth D + ((2 * n ^ 2 - 3 * n + 2 : ℕ) : ℕ∞) ≤
      nonCentralElemGLWidth n D * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) := by
  have hpt := lastDiag_commutatorLength_le_nonCentralElemGLWidth hn hc
  cases hB : nonCentralElemGLWidth n D * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) with
  | top => exact le_top
  | coe b =>
    have h1 := hpt (1 : ↥(_root_.commutator Dˣ))
    rw [Group.commutatorLength_one, hB, Nat.cast_zero, zero_add] at h1
    have hle_ab : 2 * n ^ 2 - 3 * n + 2 ≤ b := by exact_mod_cast h1
    have hc_le : divUnitsCommutatorWidth D ≤ ((b - (2 * n ^ 2 - 3 * n + 2) : ℕ) : ℕ∞) := by
      rw [divUnitsCommutatorWidth_le_iff]; intro ξ; have hξ := hpt ξ; rw [hB] at hξ
      have hξ' : Group.commutatorLength ξ + (2 * n ^ 2 - 3 * n + 2) ≤ b := by exact_mod_cast hξ
      exact_mod_cast show Group.commutatorLength ξ ≤ b - (2 * n ^ 2 - 3 * n + 2) by omega
    calc divUnitsCommutatorWidth D + ((2 * n ^ 2 - 3 * n + 2 : ℕ) : ℕ∞)
        ≤ ((b - (2 * n ^ 2 - 3 * n + 2) : ℕ) : ℕ∞) + _ := add_le_add_left hc_le _
      _ = (b : ℕ∞) := by exact_mod_cast Nat.sub_add_cancel hle_ab

/-- **Corollary 1 (`ℕ∞` form)**:
`c + (2n² - 3n + 1) ≤ C * (8n² - 13n + 8)` whenever `2 ≤ n` and `1 ≤ c`. -/
theorem corollary_lower {n : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n)
    (hc : 1 ≤ divUnitsCommutatorWidth D) :
    divUnitsCommutatorWidth D + ((2 * n ^ 2 - 3 * n + 1 : ℕ) : ℕ∞) ≤
      nonCentralElemGLWidth n D * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) :=
  le_trans (add_le_add_right (by exact_mod_cast (by omega : 2 * n ^ 2 - 3 * n + 1 ≤
    2 * n ^ 2 - 3 * n + 2)) _) (corollary_lower_sharp hn hc)

/-- Infinite-width consequence of **Corollary 1**: if `c = ⊤` then `C = ⊤`
(`2 ≤ n`). -/
theorem corollary_lower_top {n : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n)
    (htop : divUnitsCommutatorWidth D = ⊤) : nonCentralElemGLWidth n D = ⊤ := by
  have hlow := corollary_lower hn (htop ▸ le_top); rw [htop, top_add] at hlow
  cases hW : nonCentralElemGLWidth n D with
  | top => rfl
  | coe C₀ =>
    rw [hW] at hlow
    have hlt : (C₀ : ℕ∞) * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) < ⊤ := by
      exact_mod_cast WithTop.coe_lt_top (C₀ * (8 * n ^ 2 - 13 * n + 8))
    exact absurd hlow (not_le_of_gt hlt)

/-- Finite real-division form of **Corollary 1**:
`(c₀ + 2n² - 3n + 1) / (8n² - 13n + 8) ≤ C₀`. -/
theorem corollary_lower_real {n c₀ C₀ : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n)
    (hc : 1 ≤ divUnitsCommutatorWidth D) (hc₀ : divUnitsCommutatorWidth D = (c₀ : ℕ∞))
    (hC₀ : nonCentralElemGLWidth n D = (C₀ : ℕ∞)) :
    ((c₀ : ℝ) + 2 * (n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) /
        (8 * (n : ℝ) ^ 2 - 13 * (n : ℝ) + 8) ≤ (C₀ : ℝ) := by
  have hlow := corollary_lower hn hc; rw [hc₀, hC₀] at hlow
  have hreal : (c₀ : ℝ) + ((2 * n ^ 2 - 3 * n + 1 : ℕ) : ℝ) ≤
      (C₀ : ℝ) * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℝ) := by
    exact_mod_cast (by exact_mod_cast hlow :
      c₀ + (2 * n ^ 2 - 3 * n + 1) ≤ C₀ * (8 * n ^ 2 - 13 * n + 8))
  have hge1 : 3 * n ≤ 2 * n ^ 2 := (by nlinarith); have hge2 : 13 * n ≤ 8 * n ^ 2 := by nlinarith
  have hc1 : ((2 * n ^ 2 - 3 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) ^ 2 - 3 * (n : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hge1]; push_cast; ring
  have hc2 : ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℝ) = 8 * (n : ℝ) ^ 2 - 13 * (n : ℝ) + 8 := by
    rw [Nat.cast_add, Nat.cast_sub hge2]; push_cast; ring
  have hden_pos : (0 : ℝ) < 8 * (n : ℝ) ^ 2 - 13 * (n : ℝ) + 8 := by
    have h14 : (14 : ℝ) ≤ ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℝ) := by
      exact_mod_cast (by zify [hge2]; nlinarith : 14 ≤ 8 * n ^ 2 - 13 * n + 8)
    linarith [hc2]
  rw [hc1, hc2] at hreal; rw [div_le_iff₀ hden_pos]; linarith

end TheoremAndCorollary

/-! ### Non-vacuity witness on Hamilton quaternions `ℍ[ℝ]` (`n = 2`) -/
section QuaternionWitness

open scoped Quaternion

/-- Non-vacuity instantiation of Corollary 1 on `D = ℍ[ℝ]` and `n = 2`:
`c = 1`, `4 ≤ 14 * C` (sharp `5 ≤ 14 * C`), and `1 ≤ C`. -/
theorem corollary_lower_quaternion_real_witness :
    divUnitsCommutatorWidth ℍ[ℝ] = 1 ∧ ((4 : ℕ∞) ≤ nonCentralElemGLWidth 2 ℍ[ℝ] * 14) ∧
      ((5 : ℕ∞) ≤ nonCentralElemGLWidth 2 ℍ[ℝ] * 14) ∧
      (1 : ℕ∞) ≤ nonCentralElemGLWidth 2 ℍ[ℝ] := by
  have hc_eq : divUnitsCommutatorWidth ℍ[ℝ] = 1 := by
    rw [divUnitsCommutatorWidth_def, commutatorWidth_quaternion_real_units]
  have hlow := corollary_lower (n := 2) (D := ℍ[ℝ]) le_rfl (hc_eq ▸ le_rfl)
  have hsharp := corollary_lower_sharp (n := 2) (D := ℍ[ℝ]) le_rfl (hc_eq ▸ le_rfl)
  rw [hc_eq, show (1 : ℕ∞) + ((2 * 2 ^ 2 - 3 * 2 + 1 : ℕ) : ℕ∞) = 4 by decide,
    show ((8 * 2 ^ 2 - 13 * 2 + 8 : ℕ) : ℕ∞) = 14 by decide] at hlow
  rw [hc_eq, show (1 : ℕ∞) + ((2 * 2 ^ 2 - 3 * 2 + 2 : ℕ) : ℕ∞) = 5 by decide,
    show ((8 * 2 ^ 2 - 13 * 2 + 8 : ℕ) : ℕ∞) = 14 by decide] at hsharp
  have hge1 : (1 : ℕ∞) ≤ nonCentralElemGLWidth 2 ℍ[ℝ] := by
    by_contra hlt
    have h0 : nonCentralElemGLWidth 2 ℍ[ℝ] = 0 := by
      cases hW : nonCentralElemGLWidth 2 ℍ[ℝ] with
      | top => rw [hW] at hlt; exact absurd le_top hlt
      | coe k =>
        rw [hW] at hlt; have : ¬ 1 ≤ k := fun h ↦ hlt (by exact_mod_cast h)
        simp [show k = 0 by omega]
    rw [h0, zero_mul] at hlow; exact absurd hlow (by decide)
  exact ⟨hc_eq, hlow, hsharp, hge1⟩

end QuaternionWitness

end Papers.arxiv_2008_11773
