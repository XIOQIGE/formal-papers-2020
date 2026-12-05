module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "The achromatic number of
   $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd", arXiv:2009.06955,
   https://arxiv.org/abs/2009.06955. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Component Classification of 6-Vertex Graphs of Maximum Degree at Most 2

This module proves the finite graph-theoretic decomposition used in Section 5 of Mirko Horňák,
*"The achromatic number of $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd"*
(`arXiv:2009.06955`): every simple graph `G` on `Fin 6` whose vertices all have degree at most `2`
is, up to vertex permutation, either edgeless (`6K_1`), contains a `K_2` component, contains a `K_3`
component, is `2P_3`, has a unique nontrivial path component `P_p` (`3 ≤ p ≤ 6`), is `C_4 ⊔ 2K_1`,
is `C_5 ⊔ K_1`, or is `C_6`.

## Main declarations

- **Component predicates on `SimpleGraph (Fin 6)`**: `IsEdgeless`, `HasK2Component`,
  `HasK3Component`, `HasPathGeThreeComponent`, `HasC4Component`, `IsTwoP3`, `IsSinglePath`,
  `IsC4PlusTwoK1`, `IsC5PlusK1`, `IsC6`.
- **Classification theorem**: `classify_graph_six`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2009.06955`):
- Section 5, line 314 & line 560: decomposition of a 6-vertex graph with `Δ(G) ≤ 2` into paths
  and cycles (`6K_1`, `K_2`, `K_3`, `P_n`, `C_4`, `C_5`, `C_6`).
-/

public section

namespace Papers.arxiv_2009_06955

open SimpleGraph Finset

section GraphClassification

/-- A simple graph on `Fin 6` is edgeless (`6K_1`). -/
@[expose] def IsEdgeless (G : SimpleGraph (Fin 6)) : Prop :=
  ∀ i k : Fin 6, ¬ G.Adj i k

/-- `G` has a `K_2` connected component (up to vertex permutation, `{0, 1}`). -/
@[expose] def HasK2Component (G : SimpleGraph (Fin 6)) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 6),
    (G.comap ρ).Adj 0 1 ∧
      ∀ i : Fin 6, i.val < 2 → ∀ k : Fin 6, 2 ≤ k.val → ¬ (G.comap ρ).Adj i k

/-- `G` has a `K_3` connected component (up to vertex permutation, `{0, 1, 2}`). -/
@[expose] def HasK3Component (G : SimpleGraph (Fin 6)) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 6),
    (G.comap ρ).Adj 0 1 ∧ (G.comap ρ).Adj 0 2 ∧ (G.comap ρ).Adj 1 2 ∧
      ∀ i : Fin 6, i.val < 3 → ∀ k : Fin 6, 3 ≤ k.val → ¬ (G.comap ρ).Adj i k

/-- `G` has a connected component that is a path `P_p` of order `p ≥ 3`
(up to vertex permutation, `{0, ..., p - 1}` with no edges to `{p, ..., 5}`). -/
@[expose] def HasPathGeThreeComponent (G : SimpleGraph (Fin 6)) : Prop :=
  ∃ (ρ : Equiv.Perm (Fin 6)) (p : ℕ), 3 ≤ p ∧ p ≤ 6 ∧
    (∀ i k : Fin 6, i.val < p → k.val < p →
      ((G.comap ρ).Adj i k ↔ (i.val + 1 = k.val ∨ k.val + 1 = i.val))) ∧
    (∀ i : Fin 6, i.val < p → ∀ k : Fin 6, p ≤ k.val → ¬ (G.comap ρ).Adj i k)

/-- `G` has a `4`-cycle connected component (up to vertex permutation, `{0, 1, 2, 3}` with no
edges to `{4, 5}`). -/
@[expose] def HasC4Component (G : SimpleGraph (Fin 6)) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 6),
    (∀ i k : Fin 6, i.val < 4 → k.val < 4 →
      ((G.comap ρ).Adj i k ↔ ((i.val + 1) % 4 = k.val ∨ (k.val + 1) % 4 = i.val))) ∧
    (∀ i : Fin 6, i.val < 4 → ∀ k : Fin 6, 4 ≤ k.val → ¬ (G.comap ρ).Adj i k)

/-- `G` is isomorphic to `2P_3` (`0-1-2` and `3-4-5`). -/
@[expose] def IsTwoP3 (G : SimpleGraph (Fin 6)) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 6),
    ∀ i k : Fin 6, (G.comap ρ).Adj i k ↔
      ((i.val = 0 ∧ k.val = 1) ∨ (i.val = 1 ∧ k.val = 0) ∨
        (i.val = 1 ∧ k.val = 2) ∨ (i.val = 2 ∧ k.val = 1) ∨
        (i.val = 3 ∧ k.val = 4) ∨ (i.val = 4 ∧ k.val = 3) ∨
        (i.val = 4 ∧ k.val = 5) ∨ (i.val = 5 ∧ k.val = 4))

/-- `G` has a unique nontrivial connected component, which is a path `P_p` (`3 ≤ p ≤ 6`). -/
@[expose] def IsSinglePath (G : SimpleGraph (Fin 6)) : Prop :=
  ∃ (ρ : Equiv.Perm (Fin 6)) (p : ℕ), 3 ≤ p ∧ p ≤ 6 ∧
    ∀ i k : Fin 6, (G.comap ρ).Adj i k ↔
      (i.val < p ∧ k.val < p ∧ (i.val + 1 = k.val ∨ k.val + 1 = i.val))

/-- `G` is isomorphic to `C_4 ⊔ 2K_1`. -/
@[expose] def IsC4PlusTwoK1 (G : SimpleGraph (Fin 6)) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 6),
    ∀ i k : Fin 6, (G.comap ρ).Adj i k ↔
      (i.val < 4 ∧ k.val < 4 ∧ ((i.val + 1) % 4 = k.val ∨ (k.val + 1) % 4 = i.val))

/-- `G` is isomorphic to `C_5 ⊔ K_1`. -/
@[expose] def IsC5PlusK1 (G : SimpleGraph (Fin 6)) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 6),
    ∀ i k : Fin 6, (G.comap ρ).Adj i k ↔
      (i.val < 5 ∧ k.val < 5 ∧ ((i.val + 1) % 5 = k.val ∨ (k.val + 1) % 5 = i.val))

/-- `G` is isomorphic to `C_6`. -/
@[expose] def IsC6 (G : SimpleGraph (Fin 6)) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 6),
    ∀ i k : Fin 6, (G.comap ρ).Adj i k ↔
      ((i.val + 1) % 6 = k.val ∨ (k.val + 1) % 6 = i.val)

private def IsSimplePath (G : SimpleGraph (Fin 6)) (k : ℕ) (v : Fin k → Fin 6) : Prop :=
  Function.Injective v ∧ ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)

private lemma isSimplePath_le_six {G : SimpleGraph (Fin 6)} {k : ℕ} {v : Fin k → Fin 6}
    (hv : IsSimplePath G k v) : k ≤ 6 := by
  simpa using Fintype.card_le_of_injective v hv.1

private lemma isSimplePath_rev {G : SimpleGraph (Fin 6)} {k : ℕ} {v : Fin k → Fin 6}
    (hv : IsSimplePath G k v) :
    IsSimplePath G k (fun i ↦ v ⟨k - 1 - i.val, by omega⟩) := by
  refine ⟨fun a b h ↦ ?_, fun i hi ↦ ?_⟩
  · have heq := hv.1 h
    have hval : k - 1 - a.val = k - 1 - b.val := congrArg Fin.val heq
    ext
    omega
  · dsimp only
    have hidx1 : (⟨k - 1 - (i + 1), by omega⟩ : Fin k) = ⟨k - 2 - i, by omega⟩ := by
      ext; dsimp; omega
    have hidx2 : (⟨k - 1 - i, by omega⟩ : Fin k) = ⟨(k - 2 - i) + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx1, hidx2]
    exact (hv.2 (k - 2 - i) (by omega)).symm

private lemma isSimplePath_cons {G : SimpleGraph (Fin 6)} {k : ℕ} {v : Fin k → Fin 6}
    (hv : IsSimplePath G k v) {w : Fin 6} (hw : ∀ j : Fin k, v j ≠ w)
    (hk : 0 < k) (hadj : G.Adj w (v ⟨0, hk⟩)) :
    IsSimplePath G (k + 1) (Fin.cons w v) := by
  refine ⟨fun a b ↦ ?_, fun i hi ↦ ?_⟩
  · refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;> intro h
    · rfl
    · simp only [Fin.cons_zero, Fin.cons_succ] at h
      exact absurd h.symm (hw b')
    · simp only [Fin.cons_succ, Fin.cons_zero] at h
      exact absurd h (hw a')
    · simp only [Fin.cons_succ] at h
      exact congrArg Fin.succ (hv.1 h)
  · cases i with
    | zero =>
      have h0 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
      have h1 : (⟨1, hi⟩ : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).succ := rfl
      rw [h0, h1, Fin.cons_zero, Fin.cons_succ]
      exact hadj
    | succ i' =>
      have hi' : i' + 1 < k := by omega
      have h1 : (⟨i' + 1, by omega⟩ : Fin (k + 1)) = (⟨i', by omega⟩ : Fin k).succ := rfl
      have h2 : (⟨i' + 1 + 1, hi⟩ : Fin (k + 1)) = (⟨i' + 1, hi'⟩ : Fin k).succ := rfl
      rw [h1, h2, Fin.cons_succ, Fin.cons_succ]
      exact hv.2 i' hi'

private lemma exists_max_simple_path {G : SimpleGraph (Fin 6)} (hG : ¬ IsEdgeless G) :
    ∃ (k : ℕ) (v : Fin k → Fin 6), 2 ≤ k ∧ k ≤ 6 ∧ IsSimplePath G k v ∧
      ∀ (m : ℕ) (w : Fin m → Fin 6), IsSimplePath G m w → m ≤ k := by
  let P : ℕ → Prop := fun m ↦ ∃ w : Fin m → Fin 6, IsSimplePath G m w
  have hP2 : P 2 := by
    simp only [IsEdgeless, not_forall, Classical.not_not] at hG
    obtain ⟨u, w, huw⟩ := hG
    refine ⟨![u, w], fun a b h ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases a <;> fin_cases b
      · rfl
      · exact absurd h (G.ne_of_adj huw)
      · exact absurd h.symm (G.ne_of_adj huw)
      · rfl
    · have hi0 : i = 0 := by omega
      subst hi0
      simpa using huw
  have hle6 : ∀ m, P m → m ≤ 6 := fun m ⟨w, hw⟩ ↦ isSimplePath_le_six hw
  by_cases h6 : P 6
  · obtain ⟨v, hv⟩ := h6
    exact ⟨6, v, by omega, le_rfl, hv, fun m w hw ↦ hle6 m ⟨w, hw⟩⟩
  by_cases h5 : P 5
  · obtain ⟨v, hv⟩ := h5
    refine ⟨5, v, by omega, by omega, hv, fun m w hw ↦ ?_⟩
    have hm6 := hle6 m ⟨w, hw⟩
    by_cases hm_eq : m = 6
    · exact absurd (hm_eq ▸ ⟨w, hw⟩) h6
    · omega
  by_cases h4 : P 4
  · obtain ⟨v, hv⟩ := h4
    refine ⟨4, v, by omega, by omega, hv, fun m w hw ↦ ?_⟩
    have hm6 := hle6 m ⟨w, hw⟩
    by_cases hm_eq6 : m = 6
    · exact absurd (hm_eq6 ▸ ⟨w, hw⟩) h6
    by_cases hm_eq5 : m = 5
    · exact absurd (hm_eq5 ▸ ⟨w, hw⟩) h5
    · omega
  by_cases h3 : P 3
  · obtain ⟨v, hv⟩ := h3
    refine ⟨3, v, by omega, by omega, hv, fun m w hw ↦ ?_⟩
    have hm6 := hle6 m ⟨w, hw⟩
    by_cases hm_eq6 : m = 6
    · exact absurd (hm_eq6 ▸ ⟨w, hw⟩) h6
    by_cases hm_eq5 : m = 5
    · exact absurd (hm_eq5 ▸ ⟨w, hw⟩) h5
    by_cases hm_eq4 : m = 4
    · exact absurd (hm_eq4 ▸ ⟨w, hw⟩) h4
    · omega
  · obtain ⟨v, hv⟩ := hP2
    refine ⟨2, v, le_rfl, by omega, hv, fun m w hw ↦ ?_⟩
    have hm6 := hle6 m ⟨w, hw⟩
    by_cases hm_eq6 : m = 6
    · exact absurd (hm_eq6 ▸ ⟨w, hw⟩) h6
    by_cases hm_eq5 : m = 5
    · exact absurd (hm_eq5 ▸ ⟨w, hw⟩) h5
    by_cases hm_eq4 : m = 4
    · exact absurd (hm_eq4 ▸ ⟨w, hw⟩) h4
    by_cases hm_eq3 : m = 3
    · exact absurd (hm_eq3 ▸ ⟨w, hw⟩) h3
    · omega

private lemma eq_or_eq_of_degree_le_two {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    {u a b w : Fin 6} (hdeg : G.degree u ≤ 2) (ha : G.Adj u a) (hb : G.Adj u b)
    (hab : a ≠ b) (hw : G.Adj u w) :
    w = a ∨ w = b := by
  by_contra hne
  push Not at hne
  obtain ⟨hwa, hwb⟩ := hne
  have hsub : ({a, b, w} : Finset (Fin 6)) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hw
  have hcard : ({a, b, w} : Finset (Fin 6)).card = 3 := by
    rw [card_insert_of_notMem, card_pair hwb.symm]
    simp [hab, hwa.symm]
  have hle : 3 ≤ G.degree u := by
    rw [← hcard, ← card_neighborFinset_eq_degree]
    exact card_le_card hsub
  omega

private lemma perm_of_injective_six {k : ℕ} (hk : k ≤ 6) (v : Fin k → Fin 6)
    (hv : Function.Injective v) :
    ∃ ρ : Equiv.Perm (Fin 6), ∀ (i : ℕ) (hi6 : i < 6) (hik : i < k),
      ρ ⟨i, hi6⟩ = v ⟨i, hik⟩ := by
  classical
  let S : Finset (Fin 6) := univ.image v
  have hS_card : S.card = k := by
    rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin]
  let g : Fin k → {x : Fin 6 // x ∈ S} := fun i ↦ ⟨v i, mem_image_of_mem v (mem_univ i)⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun a b h ↦ hv (Subtype.ext_iff.mp h), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨i, rfl⟩
  let e₁ : Fin k ≃ {x : Fin 6 // x ∈ S} := Equiv.ofBijective g hg_bij
  have hSc_card : Fintype.card {x : Fin 6 // x ∉ S} = 6 - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hS_fintype : Fintype.card {x : Fin 6 // x ∈ S} = k := by
      rw [← Fintype.card_fin k]
      exact (Fintype.card_congr e₁).symm
    rw [hS_fintype]
  let e₂ : Fin (6 - k) ≃ {x : Fin 6 // x ∉ S} := (Fintype.equivFinOfCardEq hSc_card).symm
  let eSum : Fin k ⊕ Fin (6 - k) ≃ Fin 6 :=
    (e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ S))
  let eFin : Fin k ⊕ Fin (6 - k) ≃ Fin 6 :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  refine ⟨eFin.symm.trans eSum, fun i hi6 hik ↦ ?_⟩
  have hFin : eFin (Sum.inl ⟨i, hik⟩) = ⟨i, hi6⟩ := by
    ext
    simp [eFin]
  rw [Equiv.trans_apply, ← hFin, Equiv.symm_apply_apply]
  rfl

private lemma perm_of_six_tuple (x₀ x₁ x₂ x₃ x₄ x₅ : Fin 6)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h04 : x₀ ≠ x₄) (h05 : x₀ ≠ x₅)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h15 : x₁ ≠ x₅)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h25 : x₂ ≠ x₅)
    (h34 : x₃ ≠ x₄) (h35 : x₃ ≠ x₅)
    (h45 : x₄ ≠ x₅) :
    ∃ ρ : Equiv.Perm (Fin 6),
      ρ 0 = x₀ ∧ ρ 1 = x₁ ∧ ρ 2 = x₂ ∧ ρ 3 = x₃ ∧ ρ 4 = x₄ ∧ ρ 5 = x₅ := by
  let f : Fin 6 → Fin 6 := ![x₀, x₁, x₂, x₃, x₄, x₅]
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> dsimp only [f] at h
    all_goals first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  let ρ : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  exact ⟨ρ, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every simple graph on `Fin 6` with maximum vertex degree at most `2` belongs to one of the
eight canonical component types (`6K_1`, `K_2` component, `K_3` component, `2P_3`, single path
`P_p`, `C_4 ⊔ 2K_1`, `C_5 ⊔ K_1`, or `C_6`). -/
theorem classify_graph_six (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin 6, G.degree v ≤ 2) :
    IsEdgeless G ∨ HasK2Component G ∨ HasK3Component G ∨ IsTwoP3 G ∨
      IsSinglePath G ∨ IsC4PlusTwoK1 G ∨ IsC5PlusK1 G ∨ IsC6 G := by
  by_cases hG : IsEdgeless G
  · exact Or.inl hG
  right
  obtain ⟨k, v, hk2, hk6, hv, hmax⟩ := exists_max_simple_path hG
  have hv_left : ∀ w : Fin 6, G.Adj w (v ⟨0, by omega⟩) → ∃ j : Fin k, v j = w := by
    intro w hw
    by_contra hno
    push Not at hno
    have hcons := isSimplePath_cons hv hno (by omega) hw
    have hle := hmax (k + 1) (Fin.cons w v) hcons
    omega
  have hv_right : ∀ w : Fin 6, G.Adj (v ⟨k - 1, by omega⟩) w → ∃ j : Fin k, v j = w := by
    intro w hw
    let vrev : Fin k → Fin 6 := fun i ↦ v ⟨k - 1 - i.val, by omega⟩
    have hvrev : IsSimplePath G k vrev := isSimplePath_rev hv
    have hw' : G.Adj w (vrev ⟨0, by omega⟩) := by
      have hidx : (⟨k - 1 - 0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := by ext; simp
      simpa [vrev, hidx] using hw.symm
    by_contra hno
    push Not at hno
    have hno' : ∀ j : Fin k, vrev j ≠ w := fun j ↦ hno ⟨k - 1 - j.val, by omega⟩
    have hcons := isSimplePath_cons hvrev hno' (by omega) hw'
    have hle := hmax (k + 1) (Fin.cons w vrev) hcons
    omega
  have hv_interior : ∀ (i : ℕ) (hi1 : 0 < i) (hi2 : i + 1 < k) (w : Fin 6),
      G.Adj (v ⟨i, by omega⟩) w ↔ w = v ⟨i - 1, by omega⟩ ∨ w = v ⟨i + 1, hi2⟩ := by
    intro i hi1 hi2 w
    have hadj_prev : G.Adj (v ⟨i, by omega⟩) (v ⟨i - 1, by omega⟩) := by
      have hidx : (⟨(i - 1) + 1, by omega⟩ : Fin k) = ⟨i, by omega⟩ := by ext; dsimp; omega
      rw [← hidx]
      exact (hv.2 (i - 1) (by omega)).symm
    have hadj_next : G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi2⟩) := hv.2 i hi2
    have hne : v ⟨i - 1, by omega⟩ ≠ v ⟨i + 1, hi2⟩ := by
      intro heq
      have hfin := hv.1 heq
      have hval : i - 1 = i + 1 := congrArg Fin.val hfin
      omega
    refine ⟨fun hw ↦ eq_or_eq_of_degree_le_two (hdeg _) hadj_prev hadj_next hne hw, ?_⟩
    rintro (rfl | rfl)
    · exact hadj_prev
    · exact hadj_next
  have hv_no_chord0 : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j + 1 < k),
      ¬ G.Adj (v ⟨0, by omega⟩) (v ⟨j, by omega⟩) := by
    intro j hj1 hj2 hadj
    have hmem := (hv_interior j (by omega) hj2 (v ⟨0, by omega⟩)).mp hadj.symm
    rcases hmem with h1 | h2
    · have hval : (0 : ℕ) = j - 1 := congrArg Fin.val (hv.1 h1)
      omega
    · have hval : (0 : ℕ) = j + 1 := congrArg Fin.val (hv.1 h2)
      omega
  by_cases hcycle_cond : 3 ≤ k ∧ G.Adj (v ⟨0, by omega⟩) (v ⟨k - 1, by omega⟩)
  · -- Cycle case: k ∈ {3, 4, 5, 6}
    obtain ⟨hk3, hcycle⟩ := hcycle_cond
    have hv0_adj : ∀ w : Fin 6, G.Adj (v ⟨0, by omega⟩) w ↔
        w = v ⟨1, by omega⟩ ∨ w = v ⟨k - 1, by omega⟩ := by
      intro w
      have h1 : G.Adj (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) := hv.2 0 (by omega)
      have hne : v ⟨1, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := by
        intro heq
        have hval : (1 : ℕ) = k - 1 := congrArg Fin.val (hv.1 heq)
        omega
      exact ⟨fun hw ↦ eq_or_eq_of_degree_le_two (hdeg _) h1 hcycle hne hw,
        fun h ↦ h.elim (fun e ↦ e ▸ h1) (fun e ↦ e ▸ hcycle)⟩
    have hvk_adj : ∀ w : Fin 6, G.Adj (v ⟨k - 1, by omega⟩) w ↔
        w = v ⟨k - 2, by omega⟩ ∨ w = v ⟨0, by omega⟩ := by
      intro w
      have h1 : G.Adj (v ⟨k - 1, by omega⟩) (v ⟨k - 2, by omega⟩) := by
        have hidx : (⟨(k - 2) + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := by ext; dsimp; omega
        rw [← hidx]
        exact (hv.2 (k - 2) (by omega)).symm
      have hne : v ⟨k - 2, by omega⟩ ≠ v ⟨0, by omega⟩ := by
        intro heq
        have hval : k - 2 = 0 := congrArg Fin.val (hv.1 heq)
        omega
      exact ⟨fun hw ↦ eq_or_eq_of_degree_le_two (hdeg _) h1 hcycle.symm hne hw,
        fun h ↦ h.elim (fun e ↦ e ▸ h1) (fun e ↦ e ▸ hcycle.symm)⟩
    have hcycle_adj : ∀ (a b : Fin k), G.Adj (v a) (v b) ↔
        (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
          (a.val = 0 ∧ b.val = k - 1) ∨ (a.val = k - 1 ∧ b.val = 0)) := by
      intro a b
      by_cases ha0 : a.val = 0
      · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha_eq, hv0_adj]
        refine ⟨?_, ?_⟩
        · rintro (hb | hb)
          · have hbv : b.val = 1 := congrArg Fin.val (hv.1 hb)
            left; omega
          · have hbv : b.val = k - 1 := congrArg Fin.val (hv.1 hb)
            right; right; left; exact ⟨rfl, hbv⟩
        · rintro (h | h | ⟨_, h⟩ | ⟨h, _⟩)
          · left; congr 1; ext; dsimp; omega
          · omega
          · right; congr 1; ext; dsimp; omega
          · omega
      by_cases hak : a.val = k - 1
      · have ha_eq : a = ⟨k - 1, by omega⟩ := Fin.ext hak
        rw [ha_eq, hvk_adj]
        refine ⟨?_, ?_⟩
        · rintro (hb | hb)
          · have hbv : b.val = k - 2 := congrArg Fin.val (hv.1 hb)
            right; left; omega
          · have hbv : b.val = 0 := congrArg Fin.val (hv.1 hb)
            right; right; right; exact ⟨rfl, hbv⟩
        · rintro (h | h | ⟨h, _⟩ | ⟨_, h⟩)
          · omega
          · left; congr 1; ext; dsimp; omega
          · omega
          · right; congr 1; ext; dsimp; omega
      · have ha_eq : a = ⟨a.val, a.isLt⟩ := rfl
        rw [ha_eq, hv_interior a.val (by omega) (by omega)]
        refine ⟨?_, ?_⟩
        · rintro (hb | hb)
          · have hbv : b.val = a.val - 1 := congrArg Fin.val (hv.1 hb)
            right; left; omega
          · have hbv : b.val = a.val + 1 := congrArg Fin.val (hv.1 hb)
            left; omega
        · rintro (h | h | ⟨h, _⟩ | ⟨h, _⟩)
          · right; congr 1; ext; dsimp; omega
          · left; congr 1; ext; dsimp; omega
          · omega
          · omega
    have hcycle_ext : ∀ (a : Fin k) (w : Fin 6), (∀ b : Fin k, v b ≠ w) → ¬ G.Adj (v a) w := by
      intro a w hw hadj
      by_cases ha0 : a.val = 0
      · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha_eq, hv0_adj] at hadj
        rcases hadj with rfl | rfl
        · exact hw ⟨1, by omega⟩ rfl
        · exact hw ⟨k - 1, by omega⟩ rfl
      by_cases hak : a.val = k - 1
      · have ha_eq : a = ⟨k - 1, by omega⟩ := Fin.ext hak
        rw [ha_eq, hvk_adj] at hadj
        rcases hadj with rfl | rfl
        · exact hw ⟨k - 2, by omega⟩ rfl
        · exact hw ⟨0, by omega⟩ rfl
      · have ha_eq : a = ⟨a.val, a.isLt⟩ := rfl
        rw [ha_eq, hv_interior a.val (by omega) (by omega)] at hadj
        rcases hadj with rfl | rfl
        · exact hw ⟨a.val - 1, by omega⟩ rfl
        · exact hw ⟨a.val + 1, by omega⟩ rfl
    obtain ⟨ρ, hρ⟩ := perm_of_injective_six hk6 v hv.1
    have hρ_lt : ∀ i : Fin 6, (hi : i.val < k) → ρ i = v ⟨i.val, hi⟩ :=
      fun i hi ↦ hρ i.val i.isLt hi
    have hρ_ge : ∀ i : Fin 6, k ≤ i.val → ∀ b : Fin k, v b ≠ ρ i := by
      intro i hi b heq
      have h1 : ρ i = ρ ⟨b.val, by omega⟩ := heq.symm.trans (hρ b.val (by omega) b.isLt).symm
      have hval : i.val = b.val := congrArg Fin.val (ρ.injective h1)
      omega
    interval_cases hk_val : k
    · -- k = 3: HasK3Component
      right; left
      refine ⟨ρ, ?_, ?_, ?_, ?_⟩
      · change G.Adj (ρ 0) (ρ 1)
        rw [hρ_lt 0 (by omega), hρ_lt 1 (by omega), hcycle_adj]
        left; simp
      · change G.Adj (ρ 0) (ρ 2)
        rw [hρ_lt 0 (by omega), hρ_lt 2 (by omega), hcycle_adj]
        right; right; left; simp
      · change G.Adj (ρ 1) (ρ 2)
        rw [hρ_lt 1 (by omega), hρ_lt 2 (by omega), hcycle_adj]
        left; simp
      · intro i hi m hm
        change ¬ G.Adj (ρ i) (ρ m)
        rw [hρ_lt i hi]
        exact hcycle_ext ⟨i.val, hi⟩ (ρ m) (hρ_ge m hm)
    · -- k = 4: either HasK2Component or IsC4PlusTwoK1
      let u := ρ 4
      let w := ρ 5
      by_cases huw : G.Adj u w
      · -- {u, w} is a K_2 component!
        left
        obtain ⟨ρ', h0, h1, h2, h3, h4, h5⟩ := perm_of_six_tuple (ρ 4) (ρ 5) (ρ 0) (ρ 1) (ρ 2) (ρ 3)
          (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
          (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
          (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
          (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
          (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
        refine ⟨ρ', ?_, ?_⟩
        · change G.Adj (ρ' 0) (ρ' 1)
          rw [h0, h1]
          exact huw
        · intro i hi m hm
          change ¬ G.Adj (ρ' i) (ρ' m)
          have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp at hi ⊢
          have hm2345 : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by fin_cases m <;> simp at hm ⊢
          have hρ'i : ρ' i = ρ 4 ∨ ρ' i = ρ 5 := by
            rcases hi01 with rfl | rfl
            · exact Or.inl h0
            · exact Or.inr h1
          have hρ'm : ρ' m = v ⟨0, by omega⟩ ∨ ρ' m = v ⟨1, by omega⟩ ∨
              ρ' m = v ⟨2, by omega⟩ ∨ ρ' m = v ⟨3, by omega⟩ := by
            rcases hm2345 with rfl | rfl | rfl | rfl
            · exact Or.inl (h2.trans (hρ_lt 0 (by omega)))
            · exact Or.inr (Or.inl (h3.trans (hρ_lt 1 (by omega))))
            · exact Or.inr (Or.inr (Or.inl (h4.trans (hρ_lt 2 (by omega)))))
            · exact Or.inr (Or.inr (Or.inr (h5.trans (hρ_lt 3 (by omega)))))
          rcases hρ'i with heq_i | heq_i <;> rcases hρ'm with heq_m | heq_m | heq_m | heq_m
          all_goals rw [heq_i, heq_m]
          all_goals first
            | exact fun hadj ↦ hcycle_ext ⟨0, by omega⟩ (ρ 4) (hρ_ge 4 (by omega)) hadj.symm
            | exact fun hadj ↦ hcycle_ext ⟨1, by omega⟩ (ρ 4) (hρ_ge 4 (by omega)) hadj.symm
            | exact fun hadj ↦ hcycle_ext ⟨2, by omega⟩ (ρ 4) (hρ_ge 4 (by omega)) hadj.symm
            | exact fun hadj ↦ hcycle_ext ⟨3, by omega⟩ (ρ 4) (hρ_ge 4 (by omega)) hadj.symm
            | exact fun hadj ↦ hcycle_ext ⟨0, by omega⟩ (ρ 5) (hρ_ge 5 (by omega)) hadj.symm
            | exact fun hadj ↦ hcycle_ext ⟨1, by omega⟩ (ρ 5) (hρ_ge 5 (by omega)) hadj.symm
            | exact fun hadj ↦ hcycle_ext ⟨2, by omega⟩ (ρ 5) (hρ_ge 5 (by omega)) hadj.symm
            | exact fun hadj ↦ hcycle_ext ⟨3, by omega⟩ (ρ 5) (hρ_ge 5 (by omega)) hadj.symm
      · -- C_4 ⊔ 2K_1
        right; right; right; right; left
        refine ⟨ρ, fun i m ↦ ?_⟩
        change G.Adj (ρ i) (ρ m) ↔ _
        by_cases hi : i.val < 4
        · by_cases hm : m.val < 4
          · rw [hρ_lt i hi, hρ_lt m hm, hcycle_adj]
            simp only [hi, hm, true_and]
            omega
          · simp only [hm, and_false, false_and, iff_false]
            rw [hρ_lt i hi]
            exact hcycle_ext ⟨i.val, hi⟩ (ρ m) (hρ_ge m (by omega))
        · simp only [hi, false_and, iff_false]
          by_cases hm : m.val < 4
          · rw [hρ_lt m hm]
            exact fun hadj ↦ hcycle_ext ⟨m.val, hm⟩ (ρ i) (hρ_ge i (by omega)) hadj.symm
          · have hi45 : i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
            have hm45 : m = 4 ∨ m = 5 := by fin_cases m <;> simp at hm ⊢
            rcases hi45 with rfl | rfl <;> rcases hm45 with rfl | rfl
            · exact SimpleGraph.irrefl _
            · exact huw
            · exact fun h ↦ huw h.symm
            · exact SimpleGraph.irrefl _
    · -- k = 5: IsC5PlusK1
      right; right; right; right; right; left
      refine ⟨ρ, fun i m ↦ ?_⟩
      change G.Adj (ρ i) (ρ m) ↔ _
      by_cases hi : i.val < 5
      · by_cases hm : m.val < 5
        · rw [hρ_lt i hi, hρ_lt m hm, hcycle_adj]
          simp only [hi, hm, true_and]
          omega
        · simp only [hm, and_false, false_and, iff_false]
          rw [hρ_lt i hi]
          exact hcycle_ext ⟨i.val, hi⟩ (ρ m) (hρ_ge m (by omega))
      · simp only [hi, false_and, iff_false]
        by_cases hm : m.val < 5
        · rw [hρ_lt m hm]
          exact fun hadj ↦ hcycle_ext ⟨m.val, hm⟩ (ρ i) (hρ_ge i (by omega)) hadj.symm
        · have hi5 : i = m := by ext; omega
          rw [hi5]
          exact SimpleGraph.irrefl _
    · -- k = 6: IsC6
      right; right; right; right; right; right
      refine ⟨ρ, fun i m ↦ ?_⟩
      change G.Adj (ρ i) (ρ m) ↔ _
      rw [hρ_lt i i.isLt, hρ_lt m m.isLt, hcycle_adj]
      dsimp only
      omega
  · -- Path case: ¬ (3 ≤ k ∧ G.Adj (v 0) (v (k - 1)))
    have hv0_adj : ∀ w : Fin 6, G.Adj (v ⟨0, by omega⟩) w ↔ w = v ⟨1, by omega⟩ := by
      intro w
      refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ hv.2 0 (by omega)⟩
      obtain ⟨j, rfl⟩ := hv_left w hw.symm
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq] at hw
        exact absurd hw (SimpleGraph.irrefl _)
      by_cases hj1 : j.val = 1
      · congr 1; ext; exact hj1
      by_cases hjk : j.val = k - 1
      · have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext hjk
        rw [hj_eq] at hw
        exact absurd ⟨by omega, hw⟩ hcycle_cond
      · have hj_eq : j = ⟨j.val, j.isLt⟩ := rfl
        rw [hj_eq] at hw
        exact absurd hw (hv_no_chord0 j.val (by omega) (by omega))
    have hvk_adj : ∀ w : Fin 6, G.Adj (v ⟨k - 1, by omega⟩) w ↔ w = v ⟨k - 2, by omega⟩ := by
      intro w
      have h1 : G.Adj (v ⟨k - 1, by omega⟩) (v ⟨k - 2, by omega⟩) := by
        have hidx : (⟨(k - 2) + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := by ext; dsimp; omega
        rw [← hidx]
        exact (hv.2 (k - 2) (by omega)).symm
      refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ h1⟩
      obtain ⟨j, rfl⟩ := hv_right w hw
      by_cases hjk1 : j.val = k - 1
      · have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext hjk1
        rw [hj_eq] at hw
        exact absurd hw (SimpleGraph.irrefl _)
      by_cases hjk2 : j.val = k - 2
      · congr 1; ext; exact hjk2
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq] at hw
        exact absurd ⟨by omega, hw.symm⟩ hcycle_cond
      · have hj_eq : j = ⟨j.val, j.isLt⟩ := rfl
        rw [hj_eq] at hw
        have hmem := (hv_interior j.val (by omega) (by omega) (v ⟨k - 1, by omega⟩)).mp hw.symm
        rcases hmem with h_eq1 | h_eq2
        · have hval : k - 1 = j.val - 1 := congrArg Fin.val (hv.1 h_eq1)
          omega
        · have hval : k - 1 = j.val + 1 := congrArg Fin.val (hv.1 h_eq2)
          omega
    have hpath_adj :
        ∀ (a b : Fin k), G.Adj (v a) (v b) ↔ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
      intro a b
      by_cases ha0 : a.val = 0
      · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha_eq, hv0_adj]
        refine ⟨fun hb ↦ ?_, ?_⟩
        · have hbv : b.val = 1 := congrArg Fin.val (hv.1 hb)
          left; omega
        · rintro (h | h)
          · congr 1; ext; dsimp; omega
          · omega
      by_cases hak : a.val = k - 1
      · have ha_eq : a = ⟨k - 1, by omega⟩ := Fin.ext hak
        rw [ha_eq, hvk_adj]
        refine ⟨fun hb ↦ ?_, ?_⟩
        · have hbv : b.val = k - 2 := congrArg Fin.val (hv.1 hb)
          right; omega
        · rintro (h | h)
          · omega
          · congr 1; ext; dsimp; omega
      · have ha_eq : a = ⟨a.val, a.isLt⟩ := rfl
        rw [ha_eq, hv_interior a.val (by omega) (by omega)]
        refine ⟨?_, ?_⟩
        · rintro (hb | hb)
          · have hbv : b.val = a.val - 1 := congrArg Fin.val (hv.1 hb)
            right; omega
          · have hbv : b.val = a.val + 1 := congrArg Fin.val (hv.1 hb)
            left; omega
        · rintro (h | h)
          · right; congr 1; ext; dsimp; omega
          · left; congr 1; ext; dsimp; omega
    have hpath_ext : ∀ (a : Fin k) (w : Fin 6), (∀ b : Fin k, v b ≠ w) → ¬ G.Adj (v a) w := by
      intro a w hw hadj
      by_cases ha0 : a.val = 0
      · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha_eq, hv0_adj] at hadj
        exact hw ⟨1, by omega⟩ hadj.symm
      by_cases hak : a.val = k - 1
      · have ha_eq : a = ⟨k - 1, by omega⟩ := Fin.ext hak
        rw [ha_eq, hvk_adj] at hadj
        exact hw ⟨k - 2, by omega⟩ hadj.symm
      · have ha_eq : a = ⟨a.val, a.isLt⟩ := rfl
        rw [ha_eq, hv_interior a.val (by omega) (by omega)] at hadj
        rcases hadj with rfl | rfl
        · exact hw ⟨a.val - 1, by omega⟩ rfl
        · exact hw ⟨a.val + 1, by omega⟩ rfl
    obtain ⟨ρ, hρ⟩ := perm_of_injective_six hk6 v hv.1
    have hρ_lt : ∀ i : Fin 6, (hi : i.val < k) → ρ i = v ⟨i.val, hi⟩ :=
      fun i hi ↦ hρ i.val i.isLt hi
    have hρ_ge : ∀ i : Fin 6, k ≤ i.val → ∀ b : Fin k, v b ≠ ρ i := by
      intro i hi b heq
      have h1 : ρ i = ρ ⟨b.val, by omega⟩ := heq.symm.trans (hρ b.val (by omega) b.isLt).symm
      have hval : i.val = b.val := congrArg Fin.val (ρ.injective h1)
      omega
    interval_cases hk_val : k
    · -- k = 2: HasK2Component
      left
      refine ⟨ρ, ?_, ?_⟩
      · change G.Adj (ρ 0) (ρ 1)
        rw [hρ_lt 0 (by omega), hρ_lt 1 (by omega), hpath_adj]
        left; simp
      · intro i hi m hm
        change ¬ G.Adj (ρ i) (ρ m)
        rw [hρ_lt i hi]
        exact hpath_ext ⟨i.val, hi⟩ (ρ m) (hρ_ge m hm)
    · -- k = 3: remaining 3 vertices {ρ 3, ρ 4, ρ 5}
      let x := ρ 3
      let y := ρ 4
      let z := ρ 5
      have hx_ext : ∀ b : Fin 3, v b ≠ x := hρ_ge 3 (by omega)
      have hy_ext : ∀ b : Fin 3, v b ≠ y := hρ_ge 4 (by omega)
      have hz_ext : ∀ b : Fin 3, v b ≠ z := hρ_ge 5 (by omega)
      by_cases hxyz : ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z
      · -- IsSinglePath with p = 3
        obtain ⟨hxy, hxz, hyz⟩ := hxyz
        right; right; right; left
        refine ⟨ρ, 3, le_rfl, by omega, fun i m ↦ ?_⟩
        change G.Adj (ρ i) (ρ m) ↔ _
        by_cases hi : i.val < 3
        · by_cases hm : m.val < 3
          · rw [hρ_lt i hi, hρ_lt m hm, hpath_adj]
            simp [hi, hm]
          · simp only [hm, and_false, false_and, iff_false]
            rw [hρ_lt i hi]
            exact hpath_ext ⟨i.val, hi⟩ (ρ m) (hρ_ge m (by omega))
        · simp only [hi, false_and, iff_false]
          by_cases hm : m.val < 3
          · rw [hρ_lt m hm]
            exact fun hadj ↦ hpath_ext ⟨m.val, hm⟩ (ρ i) (hρ_ge i (by omega)) hadj.symm
          · have hi345 : i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
            have hm345 : m = 3 ∨ m = 4 ∨ m = 5 := by fin_cases m <;> simp at hm ⊢
            rcases hi345 with rfl | rfl | rfl <;> rcases hm345 with rfl | rfl | rfl
            all_goals first | exact SimpleGraph.irrefl _ | exact hxy | exact hxz | exact hyz |
              exact fun h ↦ hxy h.symm | exact fun h ↦ hxz h.symm | exact fun h ↦ hyz h.symm
      · -- At least one edge among {x, y, z}; pick an adjacent pair (a, b) and third vertex c
        have hex : ∃ a b c : Fin 6,
            ({a, b, c} : Finset (Fin 6)) = {x, y, z} ∧
            a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj a b := by
          by_cases hxy : G.Adj x y
          · exact ⟨x, y, z, rfl, ρ.injective.ne (by decide), ρ.injective.ne (by decide),
              ρ.injective.ne (by decide), hxy⟩
          by_cases hxz : G.Adj x z
          · refine ⟨x, z, y, ?_, ρ.injective.ne (by decide), ρ.injective.ne (by decide),
              ρ.injective.ne (by decide), hxz⟩
            ext w; simp [or_comm]
          · have hyz : G.Adj y z := by
              by_contra hyz; exact hxyz ⟨hxy, hxz, hyz⟩
            refine ⟨y, z, x, ?_, ρ.injective.ne (by decide), ρ.injective.ne (by decide),
              ρ.injective.ne (by decide), hyz⟩
            ext w; simp [or_left_comm, or_comm]
        obtain ⟨a, b, c, habc_eq, hab, hac, hbc, hadj_ab⟩ := hex
        have habc_ext : ∀ u ∈ ({a, b, c} : Finset (Fin 6)), ∀ j : Fin 3, v j ≠ u := by
          intro u hu j
          rw [habc_eq] at hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact hx_ext j
          · exact hy_ext j
          · exact hz_ext j
        have ha_ext : ∀ j : Fin 3, v j ≠ a := habc_ext a (by simp)
        have hb_ext : ∀ j : Fin 3, v j ≠ b := habc_ext b (by simp)
        have hc_ext : ∀ j : Fin 3, v j ≠ c := habc_ext c (by simp)
        have ha_ne_v : ∀ j : Fin 3, a ≠ v j := fun j h ↦ ha_ext j h.symm
        have hb_ne_v : ∀ j : Fin 3, b ≠ v j := fun j h ↦ hb_ext j h.symm
        have hc_ne_v : ∀ j : Fin 3, c ≠ v j := fun j h ↦ hc_ext j h.symm
        have hv01 : v 0 ≠ v 1 := hv.1.ne (by decide)
        have hv02 : v 0 ≠ v 2 := hv.1.ne (by decide)
        have hv12 : v 1 ≠ v 2 := hv.1.ne (by decide)
        by_cases hac_adj : G.Adj a c
        · by_cases hbc_adj : G.Adj b c
          · -- {a, b, c} is K_3: HasK3Component
            right; left
            obtain ⟨ρ', h0, h1, h2, h3, h4, h5⟩ := perm_of_six_tuple a b c (v 0) (v 1) (v 2)
              hab hac (ha_ne_v 0) (ha_ne_v 1) (ha_ne_v 2)
              hbc (hb_ne_v 0) (hb_ne_v 1) (hb_ne_v 2)
              (hc_ne_v 0) (hc_ne_v 1) (hc_ne_v 2)
              hv01 hv02 hv12
            refine ⟨ρ', ?_, ?_, ?_, ?_⟩
            · change G.Adj (ρ' 0) (ρ' 1); rw [h0, h1]; exact hadj_ab
            · change G.Adj (ρ' 0) (ρ' 2); rw [h0, h2]; exact hac_adj
            · change G.Adj (ρ' 1) (ρ' 2); rw [h1, h2]; exact hbc_adj
            · intro i hi m hm
              change ¬ G.Adj (ρ' i) (ρ' m)
              have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
              have hm345 : m = 3 ∨ m = 4 ∨ m = 5 := by fin_cases m <;> simp at hm ⊢
              have hi_mem : ρ' i ∈ ({a, b, c} : Finset (Fin 6)) := by
                rcases hi012 with rfl | rfl | rfl
                · simp [h0]
                · simp [h1]
                · simp [h2]
              have hm_eq : ρ' m = v 0 ∨ ρ' m = v 1 ∨ ρ' m = v 2 := by
                rcases hm345 with rfl | rfl | rfl
                · exact Or.inl h3
                · exact Or.inr (Or.inl h4)
                · exact Or.inr (Or.inr h5)
              rcases hm_eq with heq_m | heq_m | heq_m
              all_goals rw [heq_m]
              · exact fun hadj ↦ hpath_ext 0 (ρ' i) (habc_ext _ hi_mem) hadj.symm
              · exact fun hadj ↦ hpath_ext 1 (ρ' i) (habc_ext _ hi_mem) hadj.symm
              · exact fun hadj ↦ hpath_ext 2 (ρ' i) (habc_ext _ hi_mem) hadj.symm
          · -- Path b - a - c: IsTwoP3 with ρ' = [v 0, v 1, v 2, b, a, c]
            right; right; left
            obtain ⟨ρ', h0, h1, h2, h3, h4, h5⟩ := perm_of_six_tuple (v 0) (v 1) (v 2) b a c
              hv01 hv02 (hb_ne_v 0).symm (ha_ne_v 0).symm (hc_ne_v 0).symm
              hv12 (hb_ne_v 1).symm (ha_ne_v 1).symm (hc_ne_v 1).symm
              (hb_ne_v 2).symm (ha_ne_v 2).symm (hc_ne_v 2).symm
              hab.symm hbc hac
            refine ⟨ρ', fun i m ↦ ?_⟩
            change G.Adj (ρ' i) (ρ' m) ↔ _
            by_cases hi : i.val < 3
            · have hi' : ρ' i = v ⟨i.val, hi⟩ := by
                have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
                rcases hi012 with rfl | rfl | rfl <;> simp [h0, h1, h2]
              by_cases hm : m.val < 3
              · have hm' : ρ' m = v ⟨m.val, hm⟩ := by
                  have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp at hm ⊢
                  rcases hm012 with rfl | rfl | rfl <;> simp [h0, h1, h2]
                rw [hi', hm', hpath_adj]
                dsimp only
                omega
              · have hm345 : m = 3 ∨ m = 4 ∨ m = 5 := by fin_cases m <;> simp at hm ⊢
                have hm_mem : ρ' m ∈ ({a, b, c} : Finset (Fin 6)) := by
                  rcases hm345 with rfl | rfl | rfl <;> simp [h3, h4, h5]
                rw [hi']
                refine ⟨fun hadj ↦ absurd hadj (hpath_ext ⟨i.val, hi⟩ _ (habc_ext _ hm_mem)), ?_⟩
                omega
            · by_cases hm : m.val < 3
              · have hm' : ρ' m = v ⟨m.val, hm⟩ := by
                  have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp at hm ⊢
                  rcases hm012 with rfl | rfl | rfl <;> simp [h0, h1, h2]
                have hi345 : i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
                have hi_mem : ρ' i ∈ ({a, b, c} : Finset (Fin 6)) := by
                  rcases hi345 with rfl | rfl | rfl <;> simp [h3, h4, h5]
                rw [hm']
                refine ⟨fun hadj ↦ absurd hadj.symm
                  (hpath_ext ⟨m.val, hm⟩ _ (habc_ext _ hi_mem)), ?_⟩
                omega
              · have hi345 : i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
                have hm345 : m = 3 ∨ m = 4 ∨ m = 5 := by fin_cases m <;> simp at hm ⊢
                rcases hi345 with rfl | rfl | rfl <;> rcases hm345 with rfl | rfl | rfl
                all_goals simp only [h3, h4, h5]
                all_goals first
                  | exact ⟨fun h ↦ absurd h (SimpleGraph.irrefl _), by omega⟩
                  | exact ⟨fun _ ↦ by omega, fun _ ↦ hadj_ab.symm⟩
                  | exact ⟨fun _ ↦ by omega, fun _ ↦ hadj_ab⟩
                  | exact ⟨fun _ ↦ by omega, fun _ ↦ hac_adj⟩
                  | exact ⟨fun _ ↦ by omega, fun _ ↦ hac_adj.symm⟩
                  | exact ⟨fun h ↦ absurd h hbc_adj, by omega⟩
                  | exact ⟨fun h ↦ absurd h (fun h' ↦ hbc_adj h'.symm), by omega⟩
        · by_cases hbc_adj : G.Adj b c
          · -- Path a - b - c: IsTwoP3 with ρ' = [v 0, v 1, v 2, a, b, c]
            right; right; left
            obtain ⟨ρ', h0, h1, h2, h3, h4, h5⟩ := perm_of_six_tuple (v 0) (v 1) (v 2) a b c
              hv01 hv02 (ha_ne_v 0).symm (hb_ne_v 0).symm (hc_ne_v 0).symm
              hv12 (ha_ne_v 1).symm (hb_ne_v 1).symm (hc_ne_v 1).symm
              (ha_ne_v 2).symm (hb_ne_v 2).symm (hc_ne_v 2).symm
              hab hac hbc
            refine ⟨ρ', fun i m ↦ ?_⟩
            change G.Adj (ρ' i) (ρ' m) ↔ _
            by_cases hi : i.val < 3
            · have hi' : ρ' i = v ⟨i.val, hi⟩ := by
                have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
                rcases hi012 with rfl | rfl | rfl <;> simp [h0, h1, h2]
              by_cases hm : m.val < 3
              · have hm' : ρ' m = v ⟨m.val, hm⟩ := by
                  have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp at hm ⊢
                  rcases hm012 with rfl | rfl | rfl <;> simp [h0, h1, h2]
                rw [hi', hm', hpath_adj]
                dsimp only
                omega
              · have hm345 : m = 3 ∨ m = 4 ∨ m = 5 := by fin_cases m <;> simp at hm ⊢
                have hm_mem : ρ' m ∈ ({a, b, c} : Finset (Fin 6)) := by
                  rcases hm345 with rfl | rfl | rfl <;> simp [h3, h4, h5]
                rw [hi']
                refine ⟨fun hadj ↦ absurd hadj (hpath_ext ⟨i.val, hi⟩ _ (habc_ext _ hm_mem)), ?_⟩
                omega
            · by_cases hm : m.val < 3
              · have hm' : ρ' m = v ⟨m.val, hm⟩ := by
                  have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp at hm ⊢
                  rcases hm012 with rfl | rfl | rfl <;> simp [h0, h1, h2]
                have hi345 : i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
                have hi_mem : ρ' i ∈ ({a, b, c} : Finset (Fin 6)) := by
                  rcases hi345 with rfl | rfl | rfl <;> simp [h3, h4, h5]
                rw [hm']
                refine ⟨fun hadj ↦ absurd hadj.symm
                  (hpath_ext ⟨m.val, hm⟩ _ (habc_ext _ hi_mem)), ?_⟩
                omega
              · have hi345 : i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
                have hm345 : m = 3 ∨ m = 4 ∨ m = 5 := by fin_cases m <;> simp at hm ⊢
                rcases hi345 with rfl | rfl | rfl <;> rcases hm345 with rfl | rfl | rfl
                all_goals simp only [h3, h4, h5]
                all_goals first
                  | exact ⟨fun h ↦ absurd h (SimpleGraph.irrefl _), by omega⟩
                  | exact ⟨fun _ ↦ by omega, fun _ ↦ hadj_ab⟩
                  | exact ⟨fun _ ↦ by omega, fun _ ↦ hadj_ab.symm⟩
                  | exact ⟨fun _ ↦ by omega, fun _ ↦ hbc_adj⟩
                  | exact ⟨fun _ ↦ by omega, fun _ ↦ hbc_adj.symm⟩
                  | exact ⟨fun h ↦ absurd h hac_adj, by omega⟩
                  | exact ⟨fun h ↦ absurd h (fun h' ↦ hac_adj h'.symm), by omega⟩
          · -- {a, b} is a K_2 component!
            left
            obtain ⟨ρ', h0, h1, h2, h3, h4, h5⟩ := perm_of_six_tuple a b c (v 0) (v 1) (v 2)
              hab hac (ha_ne_v 0) (ha_ne_v 1) (ha_ne_v 2)
              hbc (hb_ne_v 0) (hb_ne_v 1) (hb_ne_v 2)
              (hc_ne_v 0) (hc_ne_v 1) (hc_ne_v 2)
              hv01 hv02 hv12
            refine ⟨ρ', ?_, ?_⟩
            · change G.Adj (ρ' 0) (ρ' 1); rw [h0, h1]; exact hadj_ab
            · intro i hi m hm
              change ¬ G.Adj (ρ' i) (ρ' m)
              have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp at hi ⊢
              have hm2345 : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by fin_cases m <;> simp at hm ⊢
              have hi_ab : ρ' i = a ∨ ρ' i = b := by
                rcases hi01 with rfl | rfl
                · exact Or.inl h0
                · exact Or.inr h1
              have hm_rest : ρ' m = c ∨ ρ' m = v 0 ∨ ρ' m = v 1 ∨ ρ' m = v 2 := by
                rcases hm2345 with rfl | rfl | rfl | rfl
                · exact Or.inl h2
                · exact Or.inr (Or.inl h3)
                · exact Or.inr (Or.inr (Or.inl h4))
                · exact Or.inr (Or.inr (Or.inr h5))
              rcases hi_ab with heq_i | heq_i <;> rcases hm_rest with heq_m | heq_m | heq_m | heq_m
              all_goals rw [heq_i, heq_m]
              all_goals first
                | exact hac_adj
                | exact hbc_adj
                | exact fun h ↦ hpath_ext 0 _ ha_ext h.symm
                | exact fun h ↦ hpath_ext 1 _ ha_ext h.symm
                | exact fun h ↦ hpath_ext 2 _ ha_ext h.symm
                | exact fun h ↦ hpath_ext 0 _ hb_ext h.symm
                | exact fun h ↦ hpath_ext 1 _ hb_ext h.symm
                | exact fun h ↦ hpath_ext 2 _ hb_ext h.symm
    · -- k = 4: remaining 2 vertices {ρ 4, ρ 5}
      by_cases huw : G.Adj (ρ 4) (ρ 5)
      · left
        obtain ⟨ρ', h0, h1, h2, h3, h4, h5⟩ := perm_of_six_tuple (ρ 4) (ρ 5) (ρ 0) (ρ 1) (ρ 2) (ρ 3)
          (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
          (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
          (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
          (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
          (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
        refine ⟨ρ', ?_, ?_⟩
        · change G.Adj (ρ' 0) (ρ' 1); rw [h0, h1]; exact huw
        · intro i hi m hm
          change ¬ G.Adj (ρ' i) (ρ' m)
          have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp at hi ⊢
          have hm2345 : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by fin_cases m <;> simp at hm ⊢
          have hρ'i : ρ' i = ρ 4 ∨ ρ' i = ρ 5 := by
            rcases hi01 with rfl | rfl
            · exact Or.inl h0
            · exact Or.inr h1
          have hρ'm : ρ' m = v ⟨0, by omega⟩ ∨ ρ' m = v ⟨1, by omega⟩ ∨
              ρ' m = v ⟨2, by omega⟩ ∨ ρ' m = v ⟨3, by omega⟩ := by
            rcases hm2345 with rfl | rfl | rfl | rfl
            · exact Or.inl (h2.trans (hρ_lt 0 (by omega)))
            · exact Or.inr (Or.inl (h3.trans (hρ_lt 1 (by omega))))
            · exact Or.inr (Or.inr (Or.inl (h4.trans (hρ_lt 2 (by omega)))))
            · exact Or.inr (Or.inr (Or.inr (h5.trans (hρ_lt 3 (by omega)))))
          rcases hρ'i with heq_i | heq_i <;> rcases hρ'm with heq_m | heq_m | heq_m | heq_m
          all_goals rw [heq_i, heq_m]
          all_goals first
            | exact fun hadj ↦ hpath_ext ⟨0, by omega⟩ (ρ 4) (hρ_ge 4 (by omega)) hadj.symm
            | exact fun hadj ↦ hpath_ext ⟨1, by omega⟩ (ρ 4) (hρ_ge 4 (by omega)) hadj.symm
            | exact fun hadj ↦ hpath_ext ⟨2, by omega⟩ (ρ 4) (hρ_ge 4 (by omega)) hadj.symm
            | exact fun hadj ↦ hpath_ext ⟨3, by omega⟩ (ρ 4) (hρ_ge 4 (by omega)) hadj.symm
            | exact fun hadj ↦ hpath_ext ⟨0, by omega⟩ (ρ 5) (hρ_ge 5 (by omega)) hadj.symm
            | exact fun hadj ↦ hpath_ext ⟨1, by omega⟩ (ρ 5) (hρ_ge 5 (by omega)) hadj.symm
            | exact fun hadj ↦ hpath_ext ⟨2, by omega⟩ (ρ 5) (hρ_ge 5 (by omega)) hadj.symm
            | exact fun hadj ↦ hpath_ext ⟨3, by omega⟩ (ρ 5) (hρ_ge 5 (by omega)) hadj.symm
      · right; right; right; left
        refine ⟨ρ, 4, by omega, by omega, fun i m ↦ ?_⟩
        change G.Adj (ρ i) (ρ m) ↔ _
        by_cases hi : i.val < 4
        · by_cases hm : m.val < 4
          · rw [hρ_lt i hi, hρ_lt m hm, hpath_adj]
            simp [hi, hm]
          · simp only [hm, and_false, false_and, iff_false]
            rw [hρ_lt i hi]
            exact hpath_ext ⟨i.val, hi⟩ (ρ m) (hρ_ge m (by omega))
        · simp only [hi, false_and, iff_false]
          by_cases hm : m.val < 4
          · rw [hρ_lt m hm]
            exact fun hadj ↦ hpath_ext ⟨m.val, hm⟩ (ρ i) (hρ_ge i (by omega)) hadj.symm
          · have hi45 : i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
            have hm45 : m = 4 ∨ m = 5 := by fin_cases m <;> simp at hm ⊢
            rcases hi45 with rfl | rfl <;> rcases hm45 with rfl | rfl
            · exact SimpleGraph.irrefl _
            · exact huw
            · exact fun h ↦ huw h.symm
            · exact SimpleGraph.irrefl _
    · -- k = 5: IsSinglePath with p = 5
      right; right; right; left
      refine ⟨ρ, 5, by omega, by omega, fun i m ↦ ?_⟩
      change G.Adj (ρ i) (ρ m) ↔ _
      by_cases hi : i.val < 5
      · by_cases hm : m.val < 5
        · rw [hρ_lt i hi, hρ_lt m hm, hpath_adj]
          simp [hi, hm]
        · simp only [hm, and_false, false_and, iff_false]
          rw [hρ_lt i hi]
          exact hpath_ext ⟨i.val, hi⟩ (ρ m) (hρ_ge m (by omega))
      · simp only [hi, false_and, iff_false]
        by_cases hm : m.val < 5
        · rw [hρ_lt m hm]
          exact fun hadj ↦ hpath_ext ⟨m.val, hm⟩ (ρ i) (hρ_ge i (by omega)) hadj.symm
        · have hi5 : i = m := by ext; omega
          rw [hi5]
          exact SimpleGraph.irrefl _
    · -- k = 6: IsSinglePath with p = 6
      right; right; right; left
      refine ⟨ρ, 6, by omega, le_rfl, fun i m ↦ ?_⟩
      change G.Adj (ρ i) (ρ m) ↔ _
      rw [hρ_lt i i.isLt, hρ_lt m m.isLt, hpath_adj]
      simp [i.isLt, m.isLt]

end GraphClassification

end Papers.arxiv_2009_06955
