module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "On Tur\'an-good graphs",
   arXiv:2012.12646, https://arxiv.org/abs/2012.12646. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12646.Defs
public import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteMultipartiteTuran
public import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Multipartite Turán Reductions (`arXiv:2012.12646`, Section 3 Infrastructure)

Formalizes complete-multipartite copy-counting, Turán deletion isomorphisms, the paragraph-1
extra-edge invariance lemma (`copyCount_eq_turanGraph_of_free_of_turanGraph_isContained`), and
the `k`-partite Turán containment criterion needed for `Theorem \ref{compl}` in Section 3 of
Dániel Gerbner's "On Turán-good graphs" (`arXiv:2012.12646`), using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_12646

open Filter Finset SimpleGraph

/-! ### 1. Complete Multipartite Abbreviations, Chromatic Numbers, and Deletion Isomorphisms -/

private noncomputable def cfilter {α : Type*} [Fintype α] (p : α → Prop) : Finset α :=
  @Finset.filter α p (Classical.decPred p) Finset.univ

private lemma mem_cfilter {α : Type*} [Fintype α] {p : α → Prop} {x : α} :
    x ∈ cfilter p ↔ p x := by
  simp [cfilter]

private lemma fin_heq_of_val_eq {m n : ℕ} (h : m = n) (x : Fin m) (y : Fin n)
    (hv : x.val = y.val) : x ≍ y := by
  subst h; exact heq_of_eq (Fin.ext hv)

lemma copyCount_eq_nat_card {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H = Nat.card {K : G.Subgraph // Nonempty (H ≃g K.coe)} := by
  classical
  rw [SimpleGraph.copyCount, ← Fintype.card_subtype, Fintype.card_eq_nat_card]

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  let e : {x : α // x ≠ a} ≃ (Finset.univ.erase a : Finset α) :=
    ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
     fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

private lemma nat_card_lt_of_injective_of_notMem {α β : Type*} [Finite β]
    (f : α → β) (hf : Function.Injective f) {y : β} (hy : y ∉ Set.range f) :
    Nat.card α < Nat.card β := by
  have : Finite α := Finite.of_injective f hf
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  let g : Option α → β := Option.elim' y f
  have hg : Function.Injective g := by
    rintro (_ | a₁) (_ | a₂) h
    · rfl
    · exact absurd ⟨a₂, h.symm⟩ hy
    · exact absurd ⟨a₁, h⟩ hy
    · exact congrArg some (hf h)
  have hle := Fintype.card_le_of_injective g hg
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hle; omega

private abbrev complTarget (k b : ℕ) :=
  completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)

private abbrev complForbidden (k a : ℕ) :=
  completeMultipartiteGraph (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))

private abbrev complSmaller (k b : ℕ) :=
  completeMultipartiteGraph (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b))

lemma chromaticNumber_completeMultipartiteGraph_one_const {k a : ℕ} (ha : 1 ≤ a) :
    (completeMultipartiteGraph
      (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))).chromaticNumber = (k + 1 : ℕ) := by
  let F := complForbidden k a
  have hcol : F.Colorable (k + 1) := ⟨Coloring.mk Sigma.fst fun h ↦ h⟩
  refine le_antisymm hcol.chromaticNumber_le ?_
  have hhom : (⊤ : SimpleGraph (Fin (k + 1))) →g F :=
    ⟨fun i ↦ ⟨i, ⟨0, by split_ifs <;> omega⟩⟩, fun {i j} hij ↦ hij⟩
  simpa [chromaticNumber_top, Fintype.card_fin] using chromaticNumber_mono_of_hom hhom

lemma free_completeMultipartiteGraph_one_const_turanGraph (n k a : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) :
    (completeMultipartiteGraph
      (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))).Free (turanGraph n k) :=
  free_of_chromaticNumber_eq_of_colorable
    (chromaticNumber_completeMultipartiteGraph_one_const ha)
    ⟨Coloring.mk (fun v : Fin n ↦ ⟨v.val % k, Nat.mod_lt v.val hk⟩)
      fun huv hEq ↦ huv (congrArg Fin.val hEq)⟩

lemma generalizedExtremalNumber_completeMultipartiteGraph_sub_one_top {k b : ℕ}
    (hk : 2 ≤ k) (hb : 1 ≤ b) (m : ℕ) :
    generalizedExtremalNumber m
      (completeMultipartiteGraph (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b)))
      (⊤ : SimpleGraph (Fin (k + 1))) =
      (turanGraph m k).copyCount
        (completeMultipartiteGraph (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b))) := by
  by_cases hb1 : b = 1
  · subst hb1
    let iso : complSmaller k 1 ≃g (⊤ : SimpleGraph (Fin (k - 1))) :=
      { toFun := fun x ↦ ⟨x.1.val - 1, by
          have hne : x.1.val ≠ 0 := fun h ↦ by have := x.2.isLt; simp [h] at this
          omega⟩
        invFun := fun j ↦ ⟨⟨j.val + 1, by omega⟩, ⟨0, by simp⟩⟩
        left_inv := fun ⟨i, x⟩ ↦ by
          have hne : i.val ≠ 0 := fun h ↦ by have := x.isLt; simp [h] at this
          have hx : x.val < if i.val = 0 then 0 else 1 := x.isLt
          simp only [hne, ↓reduceIte] at hx
          exact Sigma.ext (Fin.ext (by dsimp; omega))
            (fin_heq_of_val_eq (congrArg (fun r : Fin k ↦ if r.val = 0 then 0 else 1)
              (Fin.ext (by dsimp; omega))) _ _ (by dsimp; omega))
        right_inv := fun j ↦ Fin.ext rfl
        map_rel_iff' := fun {x y} ↦ by
          have hx : x.1.val ≠ 0 := fun h ↦ by have := x.2.isLt; simp [h] at this
          have hy : y.1.val ≠ 0 := fun h ↦ by have := y.2.isLt; simp [h] at this
          change (⟨x.1.val - 1, _⟩ : Fin (k - 1)) ≠ ⟨y.1.val - 1, _⟩ ↔ x.1 ≠ y.1
          simp only [ne_eq, Fin.ext_iff]; omega }
    rw [generalizedExtremalNumber_iso_congr iso .refl, copyCount_iso_congr .refl iso]
    exact generalizedExtremalNumber_top_top_eq_copyCount_turanGraph (by omega) (by omega) m
  · exact generalizedExtremalNumber_completeMultipartiteGraph_top (by omega)
      (fun i : Fin k ↦ if i.val = 0 then b - 1 else b)
      (fun i ↦ by split_ifs <;> omega) (fun i j ↦ by split_ifs <;> omega) m

lemma not_free_completeMultipartiteGraph_one_const_of_sets {V : Type*} {G : SimpleGraph V}
    {k a : ℕ} (v : V) (S : Fin k → Finset V) (hv : ∀ i : Fin k, v ∉ S i)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hcard : ∀ i : Fin k, a ≤ (S i).card)
    (hadj_v : ∀ i : Fin k, ∀ u ∈ S i, G.Adj v u)
    (hadj_cross : ∀ i j : Fin k, i ≠ j → ∀ u ∈ S i, ∀ w ∈ S j, G.Adj u w) :
    ¬ (completeMultipartiteGraph
        (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))).Free G := by
  classical
  have hex : ∀ i : Fin k, ∃ emb : Fin a ↪ V, ∀ y : Fin a, emb y ∈ S i := fun i ↦ by
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (hcard i)
    let eT : Fin a ≃ T := Fintype.equivOfCardEq (by simp [hTcard])
    exact ⟨⟨fun y ↦ (eT y).1, fun _ _ h ↦ eT.injective (Subtype.ext h)⟩, fun y ↦ hTsub (eT y).2⟩
  let emb : ∀ i : Fin k, Fin a ↪ V := fun i ↦ (hex i).choose
  have hemb_mem : ∀ i y, emb i y ∈ S i := fun i ↦ (hex i).choose_spec
  let f : (Σ i : Fin (k + 1), Fin (if i = 0 then 1 else a)) → V := fun x ↦
    if hx : x.1 = 0 then v
    else emb ⟨x.1.val - 1, by omega⟩
      ⟨x.2.val, by have := x.2.isLt; simp only [hx, ↓reduceIte] at this; exact this⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ hEq
    by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
    · subst h1; subst h2
      have hy1 : y₁.val = 0 := Nat.lt_one_iff.mp (by simpa using y₁.isLt)
      have hy2 : y₂.val = 0 := Nat.lt_one_iff.mp (by simpa using y₂.isLt)
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (hy1.trans hy2.symm)))
    · simp only [f, h1, h2, ↓reduceDIte] at hEq
      exact absurd (hEq ▸ hemb_mem _ _) (hv _)
    · simp only [f, h1, h2, ↓reduceDIte] at hEq
      exact absurd (hEq.symm ▸ hemb_mem _ _) (hv _)
    · simp only [f, h1, h2, ↓reduceDIte] at hEq
      have h1v : i₁.val ≠ 0 := fun h ↦ h1 (Fin.ext h)
      have h2v : i₂.val ≠ 0 := fun h ↦ h2 (Fin.ext h)
      have hy1_lt : y₁.val < a := by
        have := y₁.isLt; simp only [h1, ↓reduceIte] at this; exact this
      have hy2_lt : y₂.val < a := by
        have := y₂.isLt; simp only [h2, ↓reduceIte] at this; exact this
      have hi_eq : (⟨i₁.val - 1, by omega⟩ : Fin k) = ⟨i₂.val - 1, by omega⟩ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne)
          (hemb_mem ⟨i₁.val - 1, by omega⟩ ⟨y₁.val, hy1_lt⟩)
          (hEq ▸ hemb_mem ⟨i₂.val - 1, by omega⟩ ⟨y₂.val, hy2_lt⟩)
      have hival := congrArg Fin.val hi_eq; dsimp at hival
      have hi12 : i₁ = i₂ := Fin.ext (by omega)
      subst hi12
      have hy_val : y₁.val = y₂.val := by
        have := congrArg Fin.val ((emb ⟨i₁.val - 1, by omega⟩).injective hEq)
        simpa using this
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hy_val))
  intro hfree; refine hfree ⟨⟨⟨f, fun {x₁ x₂} hne ↦ ?_⟩, hf_inj⟩⟩
  change x₁.1 ≠ x₂.1 at hne
  by_cases h1 : x₁.1 = 0 <;> by_cases h2 : x₂.1 = 0
  · exact absurd (h1.trans h2.symm) hne
  · simp only [f, h1, h2, ↓reduceDIte]; exact hadj_v _ _ (hemb_mem _ _)
  · simp only [f, h1, h2, ↓reduceDIte]; exact (hadj_v _ _ (hemb_mem _ _)).symm
  · simp only [f, h1, h2, ↓reduceDIte]
    have hne' : (⟨x₁.1.val - 1, by omega⟩ : Fin k) ≠ ⟨x₂.1.val - 1, by omega⟩ := fun h ↦ by
      have hv1 : x₁.1.val ≠ 0 := fun hz ↦ h1 (Fin.ext hz)
      have hv2 : x₂.1.val ≠ 0 := fun hz ↦ h2 (Fin.ext hz)
      exact hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    exact hadj_cross _ _ hne' _ (hemb_mem _ _) _ (hemb_mem _ _)

/-- Deleting the last vertex `n - 1` from `turanGraph n k` yields `turanGraph (n - 1) k`. -/
def turanGraphInduceLastIso (n k : ℕ) (hn : 1 ≤ n) :
    (turanGraph n k).induce ({(⟨n - 1, by omega⟩ : Fin n)}ᶜ : Set (Fin n)) ≃g
      turanGraph (n - 1) k where
  toFun v := ⟨v.1.val, by
    have hne : v.1 ≠ ⟨n - 1, by omega⟩ := v.2
    have hlt := v.1.isLt
    have hval : v.1.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
    omega⟩
  invFun w := ⟨⟨w.val, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := Iff.rfl

/-- The first `k * c` vertices `{0, ..., k * c - 1}` of `Fin n`, forming a balanced `K_{c,...,c}`
in `turanGraph n k`. -/
def turanFirstBlock (n k c : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v.val < k * c

lemma card_turanFirstBlock {n k c : ℕ} (hn : k * c ≤ n) :
    (turanFirstBlock n k c).card = k * c := by
  have heq : turanFirstBlock n k c = Finset.univ.map
      ⟨fun j : Fin (k * c) ↦ ⟨j.val, lt_of_lt_of_le j.isLt hn⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext v; simp only [turanFirstBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Deleting `turanFirstBlock n k c` from `turanGraph n k` yields `turanGraph (n - k * c) k`. -/
def turanGraphInduceFirstBlockIso (n k c : ℕ) (hn : k * c ≤ n) :
    (turanGraph n k).induce ((turanFirstBlock n k c : Set (Fin n))ᶜ) ≃g
      turanGraph (n - k * c) k where
  toFun v := ⟨v.1.val - k * c, by
    have hv : ¬ v.1.val < k * c := fun h ↦
      v.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    omega⟩
  invFun w := ⟨⟨w.val + k * c, by omega⟩, by simp [turanFirstBlock]⟩
  left_inv v := Subtype.ext (Fin.ext (by
    have hv : ¬ v.1.val < k * c := fun h ↦
      v.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    dsimp only; omega))
  right_inv w := Fin.ext (by dsimp only; omega)
  map_rel_iff' {a b} := by
    have ha : ¬ a.1.val < k * c := fun h ↦
      a.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hb : ¬ b.1.val < k * c := fun h ↦
      b.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hmod : ∀ x : ℕ, k * c ≤ x → (x - k * c) % k = x % k := fun x hx ↦ by
      have h1 := Nat.add_mul_mod_self_left (x - k * c) k c
      rw [Nat.sub_add_cancel hx] at h1; exact h1.symm
    change (a.1.val - k * c) % k ≠ (b.1.val - k * c) % k ↔ a.1.val % k ≠ b.1.val % k
    rw [hmod a.1.val (by omega), hmod b.1.val (by omega)]

/-- Deleting any single vertex from `K_{b,...,b}` yields `K_{b-1, b, ..., b}`. -/
noncomputable def complTargetInduceComplSingletonIso {k b : ℕ} (hk : 1 ≤ k)
    (w : Σ _ : Fin k, Fin b) :
    (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)).induce
        ({w}ᶜ : Set (Σ _ : Fin k, Fin b)) ≃g
      completeMultipartiteGraph (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b)) := by
  classical
  rcases w with ⟨i₀, y₀⟩
  let z0 : Fin k := ⟨0, hk⟩
  let swapK : Equiv.Perm (Fin k) := Equiv.swap z0 i₀
  have hsw0 : swapK i₀ = z0 := Equiv.swap_apply_right z0 i₀
  have hsw_ne : ∀ {i : Fin k}, i ≠ i₀ → (swapK i).val ≠ 0 := fun hi hv ↦
    hi (swapK.injective ((Fin.ext hv).trans hsw0.symm))
  let eFin : {y : Fin b // y ≠ y₀} ≃ Fin (b - 1) :=
    Fintype.equivOfCardEq (by rw [card_subtype_ne y₀, Fintype.card_fin, Fintype.card_fin])
  have h0_eq : b - 1 = if z0.val = 0 then b - 1 else b := by simp [z0]
  have hne_eq : ∀ {i : Fin k}, i ≠ i₀ → b = if (swapK i).val = 0 then b - 1 else b :=
    fun hi ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h (hsw_ne hi)).symm
  let toF : ↥({(⟨i₀, y₀⟩ : Σ _ : Fin k, Fin b)}ᶜ : Set _) →
      (Σ i : Fin k, Fin (if i.val = 0 then b - 1 else b)) := fun ⟨⟨i, y⟩, hne⟩ ↦
    if hi : i = i₀ then
      ⟨z0, Fin.cast h0_eq (eFin ⟨y, fun hy ↦ hne (Sigma.ext hi (heq_of_eq hy))⟩)⟩
    else ⟨swapK i, Fin.cast (hne_eq hi) y⟩
  have h0_inv : ∀ {j : Fin k}, j = z0 → (if j.val = 0 then b - 1 else b) = b - 1 := by
    intro j hj; subst hj; simp [z0]
  have hne_inv : ∀ {j : Fin k}, j ≠ z0 → (if j.val = 0 then b - 1 else b) = b :=
    fun hj ↦ ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext hv) hj
  let invF : (Σ i : Fin k, Fin (if i.val = 0 then b - 1 else b)) →
      ↥({(⟨i₀, y₀⟩ : Σ _ : Fin k, Fin b)}ᶜ : Set _) := fun ⟨j, z⟩ ↦
    if hj : j = z0 then
      ⟨⟨i₀, (eFin.symm (Fin.cast (h0_inv hj) z)).1⟩, fun h ↦
        (eFin.symm _).2 (eq_of_heq (Sigma.ext_iff.mp (Set.mem_singleton_iff.mp h)).2)⟩
    else
      ⟨⟨swapK.symm j, Fin.cast (hne_inv hj) z⟩, fun h ↦ hj (by
        have h1 := (Sigma.ext_iff.mp (Set.mem_singleton_iff.mp h)).1
        dsimp only at h1; rw [← swapK.apply_symm_apply j, h1, hsw0])⟩
  refine ⟨⟨toF, invF, fun ⟨⟨i, y⟩, hne⟩ ↦ ?_, fun ⟨j, z⟩ ↦ ?_⟩, ?_⟩
  · by_cases hi : i = i₀
    · subst hi; dsimp only [toF]; rw [dite_eq_left rfl]; dsimp only [invF]; rw [dite_eq_left rfl]
      refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
      have hcast : Fin.cast (h0_inv rfl) (Fin.cast h0_eq
          (eFin ⟨y, fun hy ↦ hne (Sigma.ext rfl (heq_of_eq hy))⟩)) =
          eFin ⟨y, fun hy ↦ hne (Sigma.ext rfl (heq_of_eq hy))⟩ := Fin.ext rfl
      rw [hcast, Equiv.symm_apply_apply]
    · have hnz : swapK i ≠ z0 := fun h ↦ hi (swapK.injective (h.trans hsw0.symm))
      dsimp only [toF]; rw [dite_eq_right hi]; dsimp only [invF]; rw [dite_eq_right hnz]
      exact Subtype.ext (Sigma.ext (swapK.symm_apply_apply i)
        (fin_heq_of_val_eq (congrArg (fun _ : Fin k ↦ b) (swapK.symm_apply_apply i)) _ _ rfl))
  · by_cases hj : j = z0
    · subst hj; dsimp only [invF]; rw [dite_eq_left rfl]; dsimp only [toF]; rw [dite_eq_left rfl]
      refine Sigma.ext rfl (fin_heq_of_val_eq rfl _ _ ?_)
      change (eFin ⟨(eFin.symm (Fin.cast (h0_inv rfl) z)).1, _⟩).val = z.val
      rw [Subtype.coe_eta, Equiv.apply_symm_apply]; rfl
    · have hne : swapK.symm j ≠ i₀ := fun h ↦ hj (by rw [← swapK.apply_symm_apply j, h, hsw0])
      dsimp only [invF]; rw [dite_eq_right hj]; dsimp only [toF]; rw [dite_eq_right hne]
      exact Sigma.ext (swapK.apply_symm_apply j)
        (fin_heq_of_val_eq (congrArg (fun i : Fin k ↦ if i.val = 0 then b - 1 else b)
          (swapK.apply_symm_apply j)) _ _ rfl)
  · rintro ⟨⟨i₁, y₁⟩, h₁⟩ ⟨⟨i₂, y₂⟩, h₂⟩
    change (toF ⟨⟨i₁, y₁⟩, h₁⟩).1 ≠ (toF ⟨⟨i₂, y₂⟩, h₂⟩).1 ↔ i₁ ≠ i₂
    by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
    · simp [toF, h1, h2]
    · have h02 : z0 ≠ swapK i₂ := fun h ↦ h2 (swapK.injective (h.symm.trans hsw0.symm))
      simp [toF, h1, h2, h02, Ne.symm h2]
    · have h10 : swapK i₁ ≠ z0 := fun h ↦ h1 (swapK.injective (h.trans hsw0.symm))
      simp [toF, h1, h2, h10]
    · simp [toF, h1, h2, swapK.injective.ne_iff]

private lemma card_cfilter_eq_nat_card {α : Type*} [Fintype α] (p : α → Prop) :
    (cfilter p).card = Nat.card {z : α // p z} := by
  rw [← Fintype.card_coe (cfilter p), Fintype.card_eq_nat_card]
  exact Nat.card_congr ⟨fun x ↦ ⟨x.1, mem_cfilter.mp x.2⟩,
    fun x ↦ ⟨x.1, mem_cfilter.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma complTarget_iso_of_partition {V : Type*} [Finite V] {G : SimpleGraph V}
    {k b : ℕ} (S : Set V) (P : V → Fin k)
    (hG : ∀ x ∈ S, ∀ y ∈ S, (G.Adj x y ↔ P x ≠ P y))
    (hcard : ∀ r : Fin k, Nat.card {z : V // z ∈ S ∧ P z = r} = b) :
    Nonempty (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b) ≃g
      ((⊤ : G.Subgraph).induce S).coe) := by
  classical
  have := Fintype.ofFinite V
  let C : G.Subgraph := (⊤ : G.Subgraph).induce S
  let partSet (r : Fin k) : Finset V := cfilter fun z : V ↦ z ∈ S ∧ P z = r
  have hcard' (r : Fin k) : (partSet r).card = b := by
    simpa only [partSet, card_cfilter_eq_nat_card] using hcard r
  let ePart (r : Fin k) : Fin b ≃ partSet r :=
    Fintype.equivOfCardEq (by simp [partSet, hcard' r])
  have hsame : ∀ (r₁ r₂ : Fin k) (_ : r₁ = r₂) (z : V) (h1 : z ∈ partSet r₁)
      (h2 : z ∈ partSet r₂), ((ePart r₁).symm ⟨z, h1⟩).val = ((ePart r₂).symm ⟨z, h2⟩).val := by
    rintro r₁ _ rfl _ _ _; rfl
  refine ⟨{
    toFun := fun ⟨r, y⟩ ↦ ⟨(ePart r y).1, (mem_cfilter.mp (ePart r y).2).1⟩
    invFun := fun ⟨z, hz⟩ ↦
      ⟨P z, (ePart (P z)).symm ⟨z, mem_cfilter.mpr ⟨hz, rfl⟩⟩⟩
    left_inv := fun ⟨r, y⟩ ↦ by
      have hr : P (ePart r y).1 = r := (mem_cfilter.mp (ePart r y).2).2
      refine Sigma.ext hr ?_
      exact fin_heq_of_val_eq (congrArg (fun _ : Fin k ↦ b) hr) _ _
        ((hsame _ r hr _ _ (ePart r y).2).trans (congrArg Fin.val (Equiv.symm_apply_apply _ _)))
    right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (by
      change (ePart (P z) ((ePart (P z)).symm _)).1 = z
      rw [Equiv.apply_symm_apply])
    map_rel_iff' := fun {a b'} ↦ by
      rcases a with ⟨r₁, y₁⟩; rcases b' with ⟨r₂, y₂⟩
      have h1 := mem_cfilter.mp (ePart r₁ y₁).2
      have h2 := mem_cfilter.mp (ePart r₂ y₂).2
      change C.coe.Adj ⟨(ePart r₁ y₁).1, h1.1⟩ ⟨(ePart r₂ y₂).1, h2.1⟩ ↔ r₁ ≠ r₂
      simp [C, hG _ h1.1 _ h2.1, h1.1, h2.1, h1.2, h2.2] }⟩

private lemma complTarget_iso_of_partition' {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k b : ℕ} (S : Set V) (P : V → Fin k)
    (hG : ∀ x ∈ S, ∀ y ∈ S, (G.Adj x y ↔ P x ≠ P y))
    (hcard : ∀ r : Fin k, (cfilter fun z : V ↦ z ∈ S ∧ P z = r).card = b) :
    Nonempty (complTarget k b ≃g ((⊤ : G.Subgraph).induce S).coe) :=
  complTarget_iso_of_partition S P hG fun r ↦
    (card_cfilter_eq_nat_card _).symm.trans (hcard r)

private lemma complGraph_indep_card_le {k b : ℕ} (s : Fin k → ℕ) (hs : ∀ j, s j ≤ b)
    {V : Type*} {G : SimpleGraph V} {K : G.Subgraph}
    (hK : Nonempty (completeMultipartiteGraph (fun j : Fin k ↦ Fin (s j)) ≃g K.coe))
    (S : Finset V) (hS : ∀ u ∈ S, ∀ v ∈ S, u ∈ K.verts ∧ ¬ K.Adj u v) :
    S.card ≤ b := by
  classical
  obtain ⟨φ⟩ := hK
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  · have hu₀K := (hS u₀ hu₀ u₀ hu₀).1
    let i₀ := (φ.symm ⟨u₀, hu₀K⟩).1
    have hsame : ∀ u (hu : u ∈ S), (φ.symm ⟨u, (hS u hu u hu).1⟩).1 = i₀ := fun u hu ↦ by
      by_contra hne
      have hadj : K.coe.Adj (φ (φ.symm ⟨u, (hS u hu u hu).1⟩)) (φ (φ.symm ⟨u₀, hu₀K⟩)) :=
        φ.map_rel_iff.mpr hne
      simp only [RelIso.apply_symm_apply] at hadj
      exact (hS u hu u₀ hu₀).2 hadj
    have hinj : Function.Injective (fun x : S ↦
        (⟨(φ.symm ⟨x.1, (hS x.1 x.2 x.1 x.2).1⟩).2.val,
          lt_of_lt_of_le (φ.symm ⟨x.1, (hS x.1 x.2 x.1 x.2).1⟩).2.isLt (hs _)⟩ : Fin b)) :=
      fun x₁ x₂ hEq ↦ by
        have hp := (hsame x₁.1 x₁.2).trans (hsame x₂.1 x₂.2).symm
        have hphi := Sigma.ext hp (fin_heq_of_val_eq (congrArg s hp) _ _ (congrArg Fin.val hEq))
        exact Subtype.ext (congrArg (Subtype.val : K.verts → V) (φ.symm.injective hphi))
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

private lemma complGraph_part_card_le_of_adj {V : Type*} [Fintype V] {k a : ℕ}
    (G : SimpleGraph V) (P : Fin k → Finset V)
    (hdeg : ∀ i : Fin k, ∀ v ∈ P i, (cfilter fun w ↦ w ∈ P i ∧ G.Adj v w).card < a)
    {s : Fin k → ℕ} {K : G.Subgraph}
    (hK : Nonempty (completeMultipartiteGraph (fun j : Fin k ↦ Fin (s j)) ≃g K.coe))
    (i : Fin k) {u v : V} (huK : u ∈ K.verts) (huP : u ∈ P i)
    (hvK : v ∈ K.verts) (hvP : v ∈ P i) (huv : K.Adj u v) :
    (cfilter fun w ↦ w ∈ K.verts ∧ w ∈ P i).card ≤ 2 * a - 2 := by
  classical
  obtain ⟨φ⟩ := hK
  have huv_part : (φ.symm ⟨u, huK⟩).1 ≠ (φ.symm ⟨v, hvK⟩).1 := φ.symm.map_rel_iff.mpr huv
  let Nu := cfilter fun w ↦ w ∈ P i ∧ G.Adj u w
  let Nv := cfilter fun w ↦ w ∈ P i ∧ G.Adj v w
  have ha2 : 2 ≤ a := by
    have hlt := hdeg i u huP
    have hpos : 0 < Nu.card := Finset.card_pos.mpr ⟨v, mem_cfilter.mpr ⟨hvP, K.adj_sub huv⟩⟩
    dsimp only [Nu] at hpos; omega
  have hsub : cfilter (fun w ↦ w ∈ K.verts ∧ w ∈ P i) ⊆
      insert u (insert v (Nu.erase v ∪ Nv.erase u)) := fun w hw ↦ by
    rcases mem_cfilter.mp hw with ⟨hwK, hwP⟩
    by_cases hwu : w = u
    · subst hwu; simp
    · by_cases hwv : w = v
      · subst hwv; simp
      · have hne : (φ.symm ⟨w, hwK⟩).1 ≠ (φ.symm ⟨u, huK⟩).1 ∨
            (φ.symm ⟨w, hwK⟩).1 ≠ (φ.symm ⟨v, hvK⟩).1 := by
          by_contra hboth; push Not at hboth; exact huv_part (hboth.1.symm.trans hboth.2)
        rcases hne with h1 | h2
        · have hwu' : K.coe.Adj (φ (φ.symm ⟨w, hwK⟩)) (φ (φ.symm ⟨u, huK⟩)) :=
            φ.map_rel_iff.mpr h1
          simp only [RelIso.apply_symm_apply] at hwu'
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hwv, mem_cfilter.mpr ⟨hwP, (K.adj_sub hwu').symm⟩⟩)))
        · have hwv' : K.coe.Adj (φ (φ.symm ⟨w, hwK⟩)) (φ (φ.symm ⟨v, hvK⟩)) :=
            φ.map_rel_iff.mpr h2
          simp only [RelIso.apply_symm_apply] at hwv'
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hwu, mem_cfilter.mpr ⟨hwP, (K.adj_sub hwv').symm⟩⟩)))
  have hNu_le : (Nu.erase v).card ≤ a - 2 := by
    rw [Finset.card_erase_of_mem (mem_cfilter.mpr ⟨hvP, K.adj_sub huv⟩)]
    have := hdeg i u huP; omega
  have hNv_le : (Nv.erase u).card ≤ a - 2 := by
    rw [Finset.card_erase_of_mem (mem_cfilter.mpr ⟨huP, (K.adj_sub huv).symm⟩)]
    have := hdeg i v hvP; omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le u (insert v (Nu.erase v ∪ Nv.erase u))
  have h3 := Finset.card_insert_le v (Nu.erase v ∪ Nv.erase u)
  have h4 := Finset.card_union_le (Nu.erase v) (Nv.erase u)
  omega

private lemma complGraph_partition_sum_and_le
    {V : Type*} [Fintype V] {k a b : ℕ} (hb : 2 * a - 2 < b)
    (G : SimpleGraph V) (P : Fin k → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : ∀ v : V, ∃ i : Fin k, v ∈ P i)
    (hdeg : ∀ i : Fin k, ∀ v ∈ P i, (cfilter fun w ↦ w ∈ P i ∧ G.Adj v w).card < a)
    {s : Fin k → ℕ} (hs : ∀ j, s j ≤ b) {K : G.Subgraph}
    (φ : completeMultipartiteGraph (fun j : Fin k ↦ Fin (s j)) ≃g K.coe) :
    (∀ i : Fin k, (cfilter fun v ↦ v ∈ K.verts ∧ v ∈ P i).card ≤ b) ∧
    (∑ i : Fin k, (cfilter fun v ↦ v ∈ K.verts ∧ v ∈ P i).card = ∑ j : Fin k, s j) := by
  classical
  let partK (i : Fin k) : Finset V := cfilter fun v : V ↦ v ∈ K.verts ∧ v ∈ P i
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hadj : ∃ u ∈ partK i, ∃ v ∈ partK i, K.Adj u v
    · obtain ⟨u, hu, v, hv, huv⟩ := hadj
      exact (complGraph_part_card_le_of_adj G P hdeg ⟨φ⟩ i
        (mem_cfilter.mp hu).1 (mem_cfilter.mp hu).2
        (mem_cfilter.mp hv).1 (mem_cfilter.mp hv).2 huv).trans (by omega)
    · push Not at hadj
      exact complGraph_indep_card_le s hs ⟨φ⟩ (partK i)
        fun u hu v hv ↦ ⟨(mem_cfilter.mp hu).1, hadj u hu v hv⟩
  · have hbi : Finset.univ.biUnion partK = cfilter (fun v : V ↦ v ∈ K.verts) := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, partK, mem_cfilter]
      exact ⟨fun ⟨_, hvK, _⟩ ↦ hvK, fun hvK ↦ let ⟨i, hi⟩ := hcov v; ⟨i, hvK, hi⟩⟩
    have hdisjK : Pairwise fun i j : Fin k ↦ Disjoint (partK i) (partK j) := fun i j hij ↦
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦ Finset.disjoint_left.mp (hdisj hij)
        (mem_cfilter.mp hv1).2 (mem_cfilter.mp hv2).2
    have hcardK : (cfilter (fun v : V ↦ v ∈ K.verts)).card = ∑ j : Fin k, s j := by
      rw [← Fintype.card_coe (cfilter fun v : V ↦ v ∈ K.verts)]
      have he : {v : V // v ∈ cfilter fun v : V ↦ v ∈ K.verts} ≃ K.verts :=
        ⟨fun v ↦ ⟨v.1, mem_cfilter.mp v.2⟩, fun v ↦ ⟨v.1, mem_cfilter.mpr v.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Fintype.card_congr he, ← Fintype.card_congr φ.toEquiv, Fintype.card_sigma]
      simp_rw [Fintype.card_fin]
    change (∑ i : Fin k, (partK i).card) = ∑ j : Fin k, s j
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisjK hij), hbi, hcardK]

private lemma complTarget_subgraph_respects_partition
    {V : Type*} [Fintype V] {k a b : ℕ} (hb : 2 * a - 2 < b)
    (G : SimpleGraph V) (P : Fin k → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : ∀ v : V, ∃ i : Fin k, v ∈ P i)
    (hdeg : ∀ i : Fin k, ∀ v ∈ P i, (cfilter fun w ↦ w ∈ P i ∧ G.Adj v w).card < a)
    {K : G.Subgraph} (hK : Nonempty (complTarget k b ≃g K.coe)) :
    (∀ i : Fin k, (cfilter fun v ↦ v ∈ K.verts ∧ v ∈ P i).card = b) ∧
    (∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i, ¬ K.Adj u v) := by
  classical
  obtain ⟨φ⟩ := hK
  obtain ⟨hle_b, hsum⟩ := complGraph_partition_sum_and_le hb G P hdisj hcov hdeg
    (s := fun _ ↦ b) (fun _ ↦ le_rfl) φ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have heq_b : ∀ i : Fin k, (cfilter fun v ↦ v ∈ K.verts ∧ v ∈ P i).card = b := fun i ↦ by
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun j _ ↦ hle_b j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle_b i) hne⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega
  refine ⟨heq_b, fun i u huP v hvP huv ↦ ?_⟩
  have h1 := complGraph_part_card_le_of_adj G P hdeg ⟨φ⟩ i
    (K.edge_vert huv) huP (K.edge_vert huv.symm) hvP huv
  have h2 := heq_b i
  omega

private lemma complGraph_induced_of_part {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (s : Fin k → ℕ) (hbal : ∀ i j : Fin k, s i ≤ s j + 1) (P : V → Fin k)
    (hG : ∀ x y : V, G.Adj x y ↔ P x ≠ P y)
    {C : G.Subgraph} (φ : completeMultipartiteGraph (fun i : Fin k ↦ Fin (s i)) ≃g C.coe) :
    ∀ x y : V, x ∈ C.verts → y ∈ C.verts → (C.Adj x y ↔ G.Adj x y) := by
  classical
  intro x y hx hy
  refine ⟨C.adj_sub, fun hGT ↦ ?_⟩
  by_contra hno
  have hPxy : P x ≠ P y := (hG x y).mp hGT
  have hxy : x ≠ y := fun h ↦ hPxy (congrArg P h)
  have hp : (φ.symm ⟨x, hx⟩).1 = (φ.symm ⟨y, hy⟩).1 := by
    by_contra hne
    have hadj : C.coe.Adj (φ (φ.symm ⟨x, hx⟩)) (φ (φ.symm ⟨y, hy⟩)) := φ.map_rel_iff.mpr hne
    simp only [RelIso.apply_symm_apply] at hadj; exact hno hadj
  let j_part := (φ.symm ⟨x, hx⟩).1
  have hne_val : (φ.symm ⟨x, hx⟩).2.val ≠ (φ.symm ⟨y, hy⟩).2.val := fun hval ↦ by
    have hphi := Sigma.ext hp (fin_heq_of_val_eq (congrArg s hp) _ _ hval)
    exact hxy (congrArg Subtype.val (φ.symm.injective hphi))
  have hsj_ge2 : 2 ≤ s j_part := by
    have hxlt : (φ.symm ⟨x, hx⟩).2.val < s j_part := (φ.symm ⟨x, hx⟩).2.isLt
    have hylt : (φ.symm ⟨y, hy⟩).2.val < s j_part := by
      rw [show j_part = (φ.symm ⟨y, hy⟩).1 from hp]; exact (φ.symm ⟨y, hy⟩).2.isLt
    omega
  have hs_pos : ∀ r : Fin k, 1 ≤ s r := fun r ↦ by have := hbal j_part r; omega
  let rep (r : Fin k) : Σ i : Fin k, Fin (s i) := ⟨r, ⟨0, hs_pos r⟩⟩
  let modOf (r : Fin k) : Fin k := P (φ (rep r)).1
  have hmod_inj : Function.Injective modOf := fun r₁ r₂ hEq ↦ by
    by_contra hne
    have hadj : (completeMultipartiteGraph (fun i : Fin k ↦ Fin (s i))).Adj (rep r₁) (rep r₂) := hne
    exact ((hG _ _).mp (C.adj_sub (φ.map_rel_iff.mpr hadj))) hEq
  have hmod_ne (z : V) (hz : z ∈ C.verts) (hzp : (φ.symm ⟨z, hz⟩).1 = j_part) :
      ∀ r ≠ j_part, modOf r ≠ P z := fun r hr hEq ↦ by
    have hne : (completeMultipartiteGraph (fun i : Fin k ↦ Fin (s i))).Adj
        (rep r) (φ.symm ⟨z, hz⟩) := fun h ↦ hr (h.trans hzp)
    have hadj : C.coe.Adj (φ (rep r)) (φ (φ.symm ⟨z, hz⟩)) := φ.map_rel_iff.mpr hne
    simp only [RelIso.apply_symm_apply] at hadj
    exact ((hG _ _).mp (C.adj_sub hadj)) hEq
  let Smods : Finset (Fin k) := (Finset.univ.erase j_part).image modOf
  have hSmods_card : Smods.card = k - 1 := by
    rw [Finset.card_image_of_injective _ hmod_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hmx_not : P x ∉ Smods := by
    simp only [Smods, Finset.mem_image, Finset.mem_erase]
    rintro ⟨r, ⟨hr, _⟩, hEq⟩; exact hmod_ne x hx rfl r hr hEq
  have hmy_not : P y ∉ Smods := by
    simp only [Smods, Finset.mem_image, Finset.mem_erase]
    rintro ⟨r, ⟨hr, _⟩, hEq⟩; exact hmod_ne y hy hp.symm r hr hEq
  have hle_k : (insert (P x) (insert (P y) Smods)).card ≤ k :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  rw [Finset.card_insert_of_notMem (by simp [hPxy, hmx_not]),
    Finset.card_insert_of_notMem hmy_not, hSmods_card] at hle_k
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (P x).isLt
  omega

/-- Claim `L435` infrastructure: in any `k`-partite graph `G` whose intra-part degrees are `< a`,
every copy of `H₀ = K_{b-1, b, ..., b}` (`b > 2a - 2`) uses `b - 1` vertices from a unique part
`i₀` and `b` vertices from every other part `j ≠ i₀`, with no edges inside any `j ≠ i₀`. -/
lemma completeMultipartite_sub_one_part_sizes
    {V : Type*} [Finite V] {k a b : ℕ} (hk : 2 ≤ k) (hb : 2 * a - 2 < b)
    (G : SimpleGraph V) (P : Fin k → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : ∀ v : V, ∃ i : Fin k, v ∈ P i)
    (hdeg : ∀ i : Fin k, ∀ v ∈ P i,
      Nat.card {w : V // w ∈ P i ∧ G.Adj v w} < a)
    {K : G.Subgraph}
    (hK : Nonempty (completeMultipartiteGraph
      (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b)) ≃g K.coe)) :
    ∃! i₀ : Fin k,
      Nat.card {v : V // v ∈ K.verts ∧ v ∈ P i₀} = b - 1 ∧
      (∀ j : Fin k, j ≠ i₀ →
        Nat.card {v : V // v ∈ K.verts ∧ v ∈ P j} = b) ∧
      (∀ j : Fin k, j ≠ i₀ → ∀ u ∈ P j, ∀ v ∈ P j, ¬ K.Adj u v) := by
  classical
  have := Fintype.ofFinite V
  have hdeg' : ∀ i : Fin k, ∀ v ∈ P i, (cfilter fun w ↦ w ∈ P i ∧ G.Adj v w).card < a :=
    fun i v hv ↦ by rw [card_cfilter_eq_nat_card]; exact hdeg i v hv
  have hb1 : 1 ≤ b := by omega
  obtain ⟨φ⟩ := hK
  obtain ⟨hle_b, hsum_raw⟩ := complGraph_partition_sum_and_le hb G P hdisj hcov hdeg'
    (s := fun j ↦ if j.val = 0 then b - 1 else b) (fun j ↦ by split_ifs <;> omega) φ
  have hkb : k * b = b + (k - 1) * b := by rw [← one_add_mul, Nat.add_sub_cancel' (by omega)]
  have hkb_pos : 1 ≤ k * b := Nat.mul_pos (by omega) hb1
  have hsum : ∑ i : Fin k, (cfilter fun v ↦ v ∈ K.verts ∧ v ∈ P i).card = k * b - 1 := by
    let z0 : Fin k := ⟨0, by omega⟩
    rw [hsum_raw, ← Finset.add_sum_erase Finset.univ
      (fun i : Fin k ↦ if i.val = 0 then b - 1 else b) (Finset.mem_univ z0)]
    have hrest : ∑ i ∈ (Finset.univ : Finset (Fin k)).erase z0,
        (if i.val = 0 then b - 1 else b) = (k - 1) * b := by
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun hv ↦
          absurd (Fin.ext hv) (Finset.mem_erase.mp hi).1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    simp only [z0, ↓reduceIte, hrest]; omega
  have hex_lt : ∃ i₀ : Fin k, (cfilter fun v ↦ v ∈ K.verts ∧ v ∈ P i₀).card < b := by
    by_contra hall; push Not at hall
    have hge : k * b ≤ ∑ i : Fin k, (cfilter fun v ↦ v ∈ K.verts ∧ v ∈ P i).card := by
      calc k * b = ∑ _i : Fin k, b := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hall i
    omega
  obtain ⟨i₀, hi₀⟩ := hex_lt
  let c (j : Fin k) : ℕ := (cfilter fun v ↦ v ∈ K.verts ∧ v ∈ P j).card
  change ∀ j, c j ≤ b at hle_b; change c i₀ < b at hi₀
  have hsum' : c i₀ + ∑ j ∈ Finset.univ.erase i₀, c j = k * b - 1 := by
    rw [← hsum]; exact Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀)
  have hrest_le : ∑ j ∈ Finset.univ.erase i₀, c j ≤ (k - 1) * b := by
    calc ∑ j ∈ Finset.univ.erase i₀, c j ≤ ∑ _j ∈ Finset.univ.erase i₀, b :=
          Finset.sum_le_sum fun j _ ↦ hle_b j
      _ = (k - 1) * b := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hi₀_eq : c i₀ = b - 1 := by omega
  have hrest_eq : ∑ j ∈ Finset.univ.erase i₀, c j = (k - 1) * b := by omega
  have hrest : ∀ j : Fin k, j ≠ i₀ → c j = b := fun j hj ↦ by
    by_contra hne
    have hlt_sum := Finset.sum_lt_sum (fun r _ ↦ hle_b r)
      ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, lt_of_le_of_ne (hle_b j) hne⟩
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
    omega
  have hno_other : ∀ j : Fin k, j ≠ i₀ → ∀ u ∈ P j, ∀ v ∈ P j, ¬ K.Adj u v :=
    fun j hj u huP v hvP huv ↦ by
      have h1 := complGraph_part_card_le_of_adj G P hdeg' ⟨φ⟩ j
        (K.edge_vert huv) huP (K.edge_vert huv.symm) hvP huv
      have h2 := hrest j hj; dsimp only [c] at h2; omega
  simp_rw [← card_cfilter_eq_nat_card]
  exact ⟨i₀, ⟨hi₀_eq, hrest, hno_other⟩, fun i₁ ⟨hi₁, _⟩ ↦ by
    by_contra hne; have h2 := hrest i₁ hne; dsimp only [c] at h2; omega⟩

lemma copyCountIntersecting_turanGraph_firstBlock_ge
    (n k b c : ℕ) (hk : 2 ≤ k) (hb : 1 ≤ b) (_hc : 1 ≤ c) (hn : k * c ≤ n) :
    c * (turanGraph (n - k * c) k).copyCount
        (completeMultipartiteGraph (fun i : Fin k ↦ Fin (if i.val = 0 then b - 1 else b))) ≤
      copyCountIntersecting (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b))
        (turanGraph n k) (turanFirstBlock n k c) := by
  classical
  let S₀ := turanFirstBlock n k c
  let V' := ↥((S₀ : Set (Fin n))ᶜ)
  let T' : SimpleGraph V' := (turanGraph n k).induce (S₀ : Set (Fin n))ᶜ
  rw [← copyCount_iso_congr (turanGraphInduceFirstBlockIso n k c hn) .refl]
  let P' : V' → Fin k := fun u ↦ ⟨u.1.val % k, Nat.mod_lt _ (by omega)⟩
  let Pset (i : Fin k) : Finset V' := Finset.univ.filter fun u : V' ↦ P' u = i
  have hT'_adj : ∀ x y : V', T'.Adj x y ↔ P' x ≠ P' y := fun x y ↦ by
    simp only [T', P', induce_adj, turanGraph_adj, ne_eq]
    exact ⟨fun h hEq ↦ h (congrArg Fin.val hEq), fun h hEq ↦ h (Fin.ext hEq)⟩
  have hbal_smaller : ∀ i j : Fin k,
      (if i.val = 0 then b - 1 else b) ≤ (if j.val = 0 then b - 1 else b) + 1 := fun i j ↦ by
    split_ifs <;> omega
  have hP_disj : Pairwise fun i j ↦ Disjoint (Pset i) (Pset j) := fun i j hij ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hij (h1.symm.trans h2)
  have hP_cov : ∀ v : V', ∃ i : Fin k, v ∈ Pset i := fun v ↦
    ⟨P' v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hP_deg : ∀ i : Fin k, ∀ v ∈ Pset i,
      Nat.card {w : V' // w ∈ Pset i ∧ T'.Adj v w} < 1 := fun i v hv ↦ by
    rw [← card_cfilter_eq_nat_card]
    have h0 : cfilter (fun w : V' ↦ w ∈ Pset i ∧ T'.Adj v w) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        (hT'_adj v w).mp (mem_cfilter.mp hw).2
          ((Finset.mem_filter.mp hv).2.trans
            (Finset.mem_filter.mp (mem_cfilter.mp hw).1).2.symm)
    rw [h0, Finset.card_empty]; omega
  let A := {C₀ : T'.Subgraph // Nonempty (complSmaller k b ≃g C₀.coe)}
  let B := {C : (turanGraph n k).Subgraph //
    Nonempty (complTarget k b ≃g C.coe) ∧ (C.verts ∩ (S₀ : Set (Fin n))).Nonempty}
  have hpart_C₀ : ∀ C₀ : A, ∃! i₀ : Fin k,
      (cfilter fun u : V' ↦ u ∈ C₀.1.verts ∧ P' u = i₀).card = b - 1 ∧
      ∀ j : Fin k, j ≠ i₀ → (cfilter fun u : V' ↦ u ∈ C₀.1.verts ∧ P' u = j).card = b := by
    intro C₀
    obtain ⟨i₀, ⟨hi₀, hrest, _⟩, huniq⟩ :=
      completeMultipartite_sub_one_part_sizes (a := 1) hk (by omega)
        T' Pset hP_disj hP_cov hP_deg C₀.2
    have hcard_eq (r : Fin k) : (cfilter fun u : V' ↦ u ∈ C₀.1.verts ∧ P' u = r).card =
        Nat.card {u : V' // u ∈ C₀.1.verts ∧ u ∈ Pset r} := by
      rw [card_cfilter_eq_nat_card]
      exact Nat.card_congr
        ⟨fun x ↦ ⟨x.1, x.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.2⟩⟩,
         fun x ↦ ⟨x.1, x.2.1, (Finset.mem_filter.mp x.2.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact ⟨i₀, ⟨(hcard_eq i₀).trans hi₀, fun j hj ↦ (hcard_eq j).trans (hrest j hj)⟩,
      fun i₁ ⟨h1, h2⟩ ↦ huniq i₁ ⟨(hcard_eq i₁).symm.trans h1,
        fun j hj ↦ (hcard_eq j).symm.trans (h2 j hj),
        fun j hj u huP v hvP huv ↦ (hT'_adj u v).mp (C₀.1.adj_sub huv)
          ((Finset.mem_filter.mp huP).2.trans (Finset.mem_filter.mp hvP).2.symm)⟩⟩
  let mkU (C₀ : A) (m : Fin c) : Fin n :=
    ⟨m.val * k + (hpart_C₀ C₀).choose.val, by
      have hm : m.val + 1 ≤ c := m.isLt; have hi := (hpart_C₀ C₀).choose.isLt
      have : (m.val + 1) * k ≤ c * k := Nat.mul_le_mul_right k hm
      nlinarith⟩
  have hmkU_mem (C₀ : A) (m : Fin c) : mkU C₀ m ∈ S₀ := by
    simp only [S₀, turanFirstBlock, Finset.mem_filter, Finset.mem_univ, true_and, mkU]
    have hm : m.val + 1 ≤ c := m.isLt; have hi := (hpart_C₀ C₀).choose.isLt
    have : (m.val + 1) * k ≤ c * k := Nat.mul_le_mul_right k hm
    nlinarith
  let mkV (C₀ : A) (m : Fin c) : Set (Fin n) := insert (mkU C₀ m) (Subtype.val '' C₀.1.verts)
  let mkC : A × Fin c → B := fun ⟨C₀, m⟩ ↦
    let i₀ := (hpart_C₀ C₀).choose
    let u := mkU C₀ m
    let Vset := mkV C₀ m
    let C : (turanGraph n k).Subgraph := (⊤ : (turanGraph n k).Subgraph).induce Vset
    have hu_mem : u ∈ S₀ := hmkU_mem C₀ m
    have hu_not_C₀ : u ∉ Subtype.val '' C₀.1.verts := fun ⟨x, _, hx⟩ ↦ x.2 (hx ▸ hu_mem)
    have hC_iso : Nonempty (complTarget k b ≃g C.coe) := by
      refine complTarget_iso_of_partition' Vset (fun z ↦ ⟨z.val % k, Nat.mod_lt _ (by omega)⟩)
        (fun x _ y _ ↦ by simp [turanGraph_adj, Fin.ext_iff]) fun r ↦ ?_
      let S_C₀ : Finset (Fin n) :=
        (cfilter fun z : V' ↦ z ∈ C₀.1.verts ∧ P' z = r).image Subtype.val
      have hS_C₀_card : S_C₀.card = if r = i₀ then b - 1 else b := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective]
        split_ifs with hr
        · subst hr; exact (hpart_C₀ C₀).choose_spec.1.1
        · exact (hpart_C₀ C₀).choose_spec.1.2 r hr
      have hu_mod : (⟨u.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i₀ :=
        Fin.ext (by dsimp [u, mkU, i₀]; exact Nat.mul_add_mod_of_lt i₀.isLt)
      by_cases hr : r = i₀
      · subst hr
        have hfilt_eq : cfilter (fun z : Fin n ↦
            z ∈ Vset ∧ (⟨z.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i₀) = insert u S_C₀ := by
          ext z; simp only [mem_cfilter, Vset, mkV, Set.mem_insert_iff, Set.mem_image, S_C₀,
            Finset.mem_insert, Finset.mem_image, P']
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun ⟨x, hx, hxz⟩ ↦ Or.inr ⟨x, ⟨hx, hxz ▸ h2⟩, hxz⟩,
            fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hu_mod⟩)
              fun ⟨x, ⟨hx, hm⟩, hxz⟩ ↦ ⟨Or.inr ⟨x, hx, hxz⟩, hxz ▸ hm⟩⟩
        have hu_not_S : u ∉ S_C₀ := fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨x, hx, hxu⟩
          exact hu_not_C₀ ⟨x, (mem_cfilter.mp hx).1, hxu⟩
        rw [hfilt_eq, Finset.card_insert_of_notMem hu_not_S, hS_C₀_card,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; omega
      · have hfilt_eq : cfilter (fun z : Fin n ↦
            z ∈ Vset ∧ (⟨z.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = r) = S_C₀ := by
          ext z; simp only [mem_cfilter, Vset, mkV, Set.mem_insert_iff, Set.mem_image, S_C₀,
            Finset.mem_image, P']
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ absurd ((h ▸ h2).symm.trans hu_mod) hr)
              fun ⟨x, hx, hxz⟩ ↦ ⟨x, ⟨hx, hxz ▸ h2⟩, hxz⟩,
            fun ⟨x, ⟨hx, hm⟩, hxz⟩ ↦ ⟨Or.inr ⟨x, hx, hxz⟩, hxz ▸ hm⟩⟩
        rw [hfilt_eq, hS_C₀_card, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    ⟨C, hC_iso, ⟨u, Or.inl rfl, hu_mem⟩⟩
  have hmkC_inj : Function.Injective mkC := by
    rintro ⟨C₁, m₁⟩ ⟨C₂, m₂⟩ hEq
    have hV_eq : mkV C₁ m₁ = mkV C₂ m₂ := congrArg (fun x : B ↦ x.1.verts) hEq
    let i₁ := (hpart_C₀ C₁).choose; let i₂ := (hpart_C₀ C₂).choose
    have hu1_eq : mkU C₁ m₁ = mkU C₂ m₂ := by
      have hu1_mem : mkU C₁ m₁ ∈ mkV C₂ m₂ := by rw [← hV_eq]; exact Or.inl rfl
      rcases hu1_mem with h | ⟨x, -, hx⟩
      · exact h
      · exact absurd (hx ▸ hmkU_mem C₁ m₁) x.2
    have hval_eq : m₁.val * k + i₁.val = m₂.val * k + i₂.val := congrArg Fin.val hu1_eq
    have hi_eq : i₁ = i₂ := Fin.ext (by
      have h1 := Nat.mul_add_mod_of_lt i₁.isLt (a := m₁.val)
      have h2 := Nat.mul_add_mod_of_lt i₂.isLt (a := m₂.val)
      rw [← h1, ← h2, hval_eq])
    have hm_eq : m₁ = m₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by
      have h12 : i₁.val = i₂.val := congrArg Fin.val hi_eq
      rw [h12] at hval_eq
      exact Nat.add_right_cancel hval_eq))
    have hC₀_verts : C₁.1.verts = C₂.1.verts := by
      ext x
      have hx1 : x.1 ∈ mkV C₁ m₁ ↔ x ∈ C₁.1.verts :=
        ⟨fun h ↦ h.elim (fun h ↦ absurd (h ▸ hmkU_mem C₁ m₁) x.2) fun ⟨_, hy, hyEq⟩ ↦
          Subtype.ext hyEq ▸ hy, fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩
      have hx2 : x.1 ∈ mkV C₂ m₂ ↔ x ∈ C₂.1.verts :=
        ⟨fun h ↦ h.elim (fun h ↦ absurd (h ▸ hmkU_mem C₂ m₂) x.2) fun ⟨_, hy, hyEq⟩ ↦
          Subtype.ext hyEq ▸ hy, fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩
      rw [← hx1, ← hx2, hV_eq]
    have h1 := complGraph_induced_of_part _ hbal_smaller P' hT'_adj C₁.2.some
    have h2 := complGraph_induced_of_part _ hbal_smaller P' hT'_adj C₂.2.some
    have hC_eq : C₁ = C₂ := Subtype.ext (Subgraph.ext hC₀_verts (by
      funext x y; apply propext
      by_cases hx : x ∈ C₁.1.verts <;> by_cases hy : y ∈ C₁.1.verts
      · rw [h1 x y hx hy, h2 x y (hC₀_verts ▸ hx) (hC₀_verts ▸ hy)]
      · exact ⟨fun h ↦ absurd (C₁.1.edge_vert h.symm) hy,
          fun h ↦ absurd (C₂.1.edge_vert h.symm) (fun h' ↦ hy (hC₀_verts ▸ h'))⟩
      · exact ⟨fun h ↦ absurd (C₁.1.edge_vert h) hx,
          fun h ↦ absurd (C₂.1.edge_vert h) (fun h' ↦ hx (hC₀_verts ▸ h'))⟩
      · exact ⟨fun h ↦ absurd (C₁.1.edge_vert h) hx,
          fun h ↦ absurd (C₂.1.edge_vert h) (fun h' ↦ hx (hC₀_verts ▸ h'))⟩))
    exact Prod.ext hC_eq hm_eq
  calc c * T'.copyCount (complSmaller k b)
      = Nat.card (A × Fin c) := by
          rw [copyCount_eq_nat_card, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin c),
            Fintype.card_fin, mul_comm]
    _ ≤ Nat.card B := Nat.card_le_card_of_injective mkC hmkC_inj
    _ = copyCountIntersecting (complTarget k b) (turanGraph n k) S₀ := by
          rw [copyCountIntersecting_def, copyCountIntersectingSet_def]

private def mapSubgraphIso {V W : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (H : SimpleGraph W) :
    {K : G₁.Subgraph // Nonempty (H ≃g K.coe)} ↪
      {K : G₂.Subgraph // Nonempty (H ≃g K.coe)} :=
  let inc : G₁ →g G₂ := ⟨id, fun h ↦ hle h⟩
  ⟨fun ⟨K, hK⟩ ↦ ⟨K.map inc, hK.map fun φ ↦ φ.trans
    { toFun := fun x ↦ ⟨x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨y.1, by rcases y.2 with ⟨a, ha, rfl⟩; exact ha⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by rintro ⟨a, _⟩ ⟨b, _⟩; simp [Subgraph.map_adj, Relation.Map, inc] }⟩,
   fun ⟨K₁, _⟩ ⟨K₂, _⟩ hEq ↦ by
    have hK : K₁.map inc = K₂.map inc := congrArg Subtype.val hEq
    refine Subtype.ext (Subgraph.ext ?_ ?_)
    · ext v; simpa [Subgraph.map_verts, inc] using Set.ext_iff.mp (congrArg Subgraph.verts hK) v
    · funext u v; apply propext
      simpa [Subgraph.map_adj, Relation.Map, inc] using congrFun₂ (congrArg Subgraph.Adj hK) u v⟩

private lemma copyCount_le_of_le {V W : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (H : SimpleGraph W) :
    G₁.copyCount H ≤ G₂.copyCount H := by
  rw [copyCount_eq_nat_card, copyCount_eq_nat_card]
  exact Nat.card_le_card_of_injective _ (mapSubgraphIso hle H).injective

private lemma free_complForbidden_of_turanGraph_le_deg_lt
    {n k a : ℕ} (hk : 1 ≤ k) (hn : k * a ≤ n)
    {G : SimpleGraph (Fin n)} (hfree : (complForbidden k a).Free G)
    (hT_le : turanGraph n k ≤ G) :
    let P : Fin k → Finset (Fin n) := fun i ↦
      Finset.univ.filter fun v : Fin n ↦ v.val % k = i.val
    ∀ i : Fin k, ∀ v ∈ P i, (cfilter fun w ↦ w ∈ P i ∧ G.Adj v w).card < a := by
  classical
  intro P i v hv
  have hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j) := fun i j hij ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hij (Fin.ext (h1.symm.trans h2))
  have hP_card : ∀ j : Fin k, a ≤ (P j).card := fun j ↦ by
    let g : Fin a → Fin n := fun m ↦
      ⟨m.val * k + j.val, by have hm := m.isLt; have hj := j.isLt; nlinarith⟩
    have hle : (Finset.univ : Finset (Fin a)).card ≤ (P j).card :=
      Finset.card_le_card_of_injOn g
        (fun m _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp only [g]; exact Nat.mul_add_mod_of_lt j.isLt⟩))
        fun m₁ _ m₂ _ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_right hk (by
          have := congrArg Fin.val h; dsimp [g] at this; omega))
    simpa [Fintype.card_fin] using hle
  by_contra! hge
  let S : Fin k → Finset (Fin n) := fun j ↦
    if j = i then cfilter fun w ↦ w ∈ P i ∧ G.Adj v w else P j
  have hS_in (j : Fin k) : S j ⊆ P j := fun w hw ↦ by
    dsimp only [S] at hw; split_ifs at hw with h
    · subst h; exact (mem_cfilter.mp hw).1
    · exact hw
  have hv_not : ∀ j : Fin k, v ∉ S j := fun j hj ↦ by
    by_cases hji : j = i
    · subst hji; simp only [S, ↓reduceIte, mem_cfilter] at hj; exact G.loopless.irrefl v hj.2
    · exact Finset.disjoint_left.mp (hP_disj hji) (hS_in j hj) hv
  have hS_disj : Pairwise fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂) := fun j₁ j₂ hne ↦
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦
      Finset.disjoint_left.mp (hP_disj hne) (hS_in j₁ hw1) (hS_in j₂ hw2)
  have hS_card : ∀ j : Fin k, a ≤ (S j).card := fun j ↦ by
    dsimp only [S]; split_ifs with h <;> [exact hge; exact hP_card j]
  have hadj_v : ∀ j : Fin k, ∀ u ∈ S j, G.Adj v u := fun j u hu ↦ by
    dsimp only [S] at hu; split_ifs at hu with h
    · exact (mem_cfilter.mp hu).2
    · refine hT_le (turanGraph_adj.mpr fun hEq ↦ h (Fin.ext ?_))
      exact ((Finset.mem_filter.mp hu).2.symm.trans (hEq.symm.trans (Finset.mem_filter.mp hv).2))
  have hadj_cross : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      ∀ u ∈ S j₁, ∀ w ∈ S j₂, G.Adj u w :=
    fun j₁ j₂ hne u hu w hw ↦ hT_le (turanGraph_adj.mpr fun hEq ↦ hne (Fin.ext (by
      exact (Finset.mem_filter.mp (hS_in j₁ hu)).2.symm.trans
        (hEq.trans (Finset.mem_filter.mp (hS_in j₂ hw)).2))))
  exact not_free_completeMultipartiteGraph_one_const_of_sets
    v S hv_not hS_disj hS_card hadj_v hadj_cross hfree

/-- Paragraph 1 of the proof of `Theorem \ref{compl}`: if `G` on `Fin n` (`n ≥ k * a`) is
`K_{1, a, ..., a}`-free and contains `turanGraph n k`, then `G` and `turanGraph n k` have the
same number of copies of `K_{b, ..., b}` (`b > 2a - 2`). -/
theorem copyCount_eq_turanGraph_of_free_of_turanGraph_isContained
    {n k a b : ℕ} (hk : 1 ≤ k) (_ha : 1 ≤ a) (hb : 2 * a - 2 < b) (hn : k * a ≤ n)
    {G : SimpleGraph (Fin n)}
    (hfree : (completeMultipartiteGraph
      (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))).Free G)
    (hsub : turanGraph n k ⊑ G) :
    G.copyCount (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)) =
      (turanGraph n k).copyCount (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)) := by
  classical
  obtain ⟨f⟩ := hsub
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
  let G' : SimpleGraph (Fin n) := G.comap e
  have hG'_iso : G' ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hG'_free : (complForbidden k a).Free G' := (free_congr .refl hG'_iso).mpr hfree
  have hT_le : turanGraph n k ≤ G' := fun {u v} huv ↦ f.toHom.map_adj huv
  rw [← copyCount_iso_congr hG'_iso .refl]
  apply le_antisymm _ (copyCount_le_of_le hT_le _)
  let P (i : Fin k) : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.val % k = i.val
  have hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j) := fun i j hij ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hij (Fin.ext (h1.symm.trans h2))
  have hP_cov : ∀ v : Fin n, ∃ i : Fin k, v ∈ P i := fun v ↦
    ⟨⟨v.val % k, Nat.mod_lt _ hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hdeg := free_complForbidden_of_turanGraph_le_deg_lt hk hn hG'_free hT_le
  let mapK : {K : G'.Subgraph // Nonempty (complTarget k b ≃g K.coe)} →
      {K : (turanGraph n k).Subgraph // Nonempty (complTarget k b ≃g K.coe)} := fun ⟨K, hK⟩ ↦
    have hresp := (complTarget_subgraph_respects_partition hb G' P hP_disj hP_cov hdeg hK).2
    ⟨{ verts := K.verts
       Adj := K.Adj
       adj_sub := fun {u v} huv ↦ turanGraph_adj.mpr fun hmod ↦
         hresp ⟨u.val % k, Nat.mod_lt _ hk⟩ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
           v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod.symm⟩) huv
       edge_vert := K.edge_vert
       symm := K.symm }, hK⟩
  have hmap_inj : Function.Injective mapK := fun ⟨K₁, _⟩ ⟨K₂, _⟩ hEq ↦
    Subtype.ext (Subgraph.ext (congrArg (fun x ↦ x.1.verts) hEq)
      (congrArg (fun x ↦ x.1.Adj) hEq))
  rw [copyCount_eq_nat_card, copyCount_eq_nat_card]
  exact Nat.card_le_card_of_injective mapK hmap_inj

private lemma complTarget_iso_of_sigma_sets {k b : ℕ} {m : Fin k → ℕ}
    (S : ∀ i : Fin k, Finset (Fin (m i))) (hS : ∀ i : Fin k, (S i).card = b) :
    Nonempty (complTarget k b ≃g ((⊤ : (completeMultipartiteGraph
      (fun i : Fin k ↦ Fin (m i))).Subgraph).induce
        {z : Σ i : Fin k, Fin (m i) | z.2 ∈ S z.1}).coe) := by
  classical
  let Vset : Set (Σ i : Fin k, Fin (m i)) := {z | z.2 ∈ S z.1}
  refine complTarget_iso_of_partition' Vset Sigma.fst (fun _ _ _ _ ↦ Iff.rfl) fun r ↦ ?_
  let e : (S r) ≃ cfilter (fun z : Σ i, Fin (m i) ↦ z ∈ Vset ∧ z.1 = r) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨⟨r, y⟩, mem_cfilter.mpr ⟨hy, rfl⟩⟩
      invFun := fun ⟨⟨i, y⟩, hmem⟩ ↦ ⟨Fin.cast (congrArg m (mem_cfilter.mp hmem).2) y, by
        have hi := (mem_cfilter.mp hmem).2; subst hi; exact (mem_cfilter.mp hmem).1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨i, y⟩, hmem⟩ ↦ by
        have hi := (mem_cfilter.mp hmem).2; subst hi; rfl }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_coe]; exact hS r

lemma partGraph_copyCount_completeMultipartiteGraph {k b : ℕ} (hb : 1 ≤ b) (m : Fin k → ℕ) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))).copyCount
        (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)) =
      ∏ i : Fin k, (m i).choose b := by
  classical
  let PG := completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))
  let Target := ∀ i : Fin k, {S : Finset (Fin (m i)) // S.card = b}
  have hTarget_card : Nat.card Target = ∏ i : Fin k, (m i).choose b := by
    rw [Nat.card_pi]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    let e : {S : Finset (Fin (m i)) // S.card = b} ≃
        (Finset.univ : Finset (Fin (m i))).powersetCard b :=
      ⟨fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩,
       fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [← hTarget_card, copyCount_eq_nat_card]
  let P (i : Fin k) : Finset (Σ r : Fin k, Fin (m r)) := Finset.univ.filter fun z ↦ z.1 = i
  have hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j) := fun i j hij ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hij (h1.symm.trans h2)
  have hP_cov : ∀ z, ∃ i : Fin k, z ∈ P i := fun z ↦
    ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hP_deg : ∀ i : Fin k, ∀ v ∈ P i,
      (cfilter fun w ↦ w ∈ P i ∧ PG.Adj v w).card < 1 := fun i v hv ↦ by
    have hv1 : v.1 = i := (Finset.mem_filter.mp hv).2
    have h0 : cfilter (fun w ↦ w ∈ P i ∧ PG.Adj v w) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        (mem_cfilter.mp hw).2 (hv1.trans (Finset.mem_filter.mp (mem_cfilter.mp hw).1).2.symm)
    rw [h0, Finset.card_empty]; omega
  refine Nat.card_congr (Equiv.mk
    (fun (K : {K : PG.Subgraph // Nonempty (complTarget k b ≃g K.coe)}) i ↦
      have hresp := complTarget_subgraph_respects_partition (by omega : 2 * 1 - 2 < b)
        PG P hP_disj hP_cov hP_deg K.2
      ⟨cfilter fun y : Fin (m i) ↦ (⟨i, y⟩ : Σ r, Fin (m r)) ∈ K.1.verts, by
        let e : ↥(cfilter fun y : Fin (m i) ↦ (⟨i, y⟩ : Σ r, Fin (m r)) ∈ K.1.verts) ≃
            ↥(cfilter fun z : Σ r, Fin (m r) ↦ z ∈ K.1.verts ∧ z ∈ P i) :=
          { toFun := fun ⟨y, hy⟩ ↦ ⟨⟨i, y⟩, mem_cfilter.mpr ⟨(mem_cfilter (p := fun y : Fin (m i) ↦
              (⟨i, y⟩ : Σ r, Fin (m r)) ∈ K.1.verts)).mp hy,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
            invFun := fun ⟨⟨r, y⟩, hmem⟩ ↦
              ⟨Fin.cast (congrArg m (Finset.mem_filter.mp (mem_cfilter.mp hmem).2).2) y, by
                have hr : r = i := (Finset.mem_filter.mp (mem_cfilter.mp hmem).2).2
                subst hr; exact mem_cfilter.mpr (mem_cfilter.mp hmem).1⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨⟨r, y⟩, hmem⟩ ↦ by
              have hr : r = i := (Finset.mem_filter.mp (mem_cfilter.mp hmem).2).2
              subst hr; rfl }
        rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe]; exact hresp.1 i⟩)
    (fun (S : Target) ↦ ⟨(⊤ : PG.Subgraph).induce {z | z.2 ∈ (S z.1).1},
      complTarget_iso_of_sigma_sets (fun i ↦ (S i).1) (fun i ↦ (S i).2)⟩)
    (fun ⟨K, hK⟩ ↦ by
      have hv_iff : ∀ z : Σ i, Fin (m i),
          z ∈ {z : Σ i, Fin (m i) |
            z.2 ∈ cfilter fun y ↦ (⟨z.1, y⟩ : Σ r, Fin (m r)) ∈ K.verts} ↔ z ∈ K.verts :=
        fun ⟨i, y⟩ ↦ by simp [mem_cfilter]
      refine Subtype.ext (Subgraph.ext (by ext z; simpa [Subgraph.induce_verts] using hv_iff z) ?_)
      have hind := complGraph_induced_of_part (fun _ ↦ b) (fun _ _ ↦ by omega)
        Sigma.fst (fun _ _ ↦ Iff.rfl) hK.some
      funext u v; apply propext
      rw [Subgraph.induce_adj, Subgraph.top_adj, hv_iff u, hv_iff v]
      by_cases hu : u ∈ K.verts <;> by_cases hv : v ∈ K.verts
      · simp [hu, hv, hind u v hu hv]
      · exact iff_of_false (fun h ↦ hv h.2.1) fun h ↦ hv (K.edge_vert h.symm)
      · exact iff_of_false (fun h ↦ hu h.1) fun h ↦ hu (K.edge_vert h)
      · exact iff_of_false (fun h ↦ hu h.1) fun h ↦ hu (K.edge_vert h))
    (fun S ↦ by ext i y; simp [Subgraph.induce_verts, mem_cfilter]))

private lemma exists_perm_balancedPartSizes' {k : ℕ} (N : ℕ) (m : Fin k → ℕ)
    (hnear : ∀ i j : Fin k, m i ≤ m j + 1) (hsum : ∑ i : Fin k, m i = N) :
    ∃ ρ : Equiv.Perm (Fin k), ∀ i : Fin k, balancedPartSizes N k (ρ i) = m i := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  · have hq : ∀ i : Fin k, m i = N / k ∨ m i = N / k + 1 := fun i ↦ by
      by_cases hlt : m i < N / k
      · have hslt := Finset.sum_lt_sum (fun j _ ↦ show m j ≤ N / k by have := hnear j i; omega)
          ⟨i, Finset.mem_univ i, hlt⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hslt
        have := Nat.div_add_mod N k; omega
      · by_cases hgt : N / k + 1 < m i
        · have hsgt := Finset.sum_lt_sum
            (fun j _ ↦ show N / k + 1 ≤ m j by have := hnear i j; omega)
            ⟨i, Finset.mem_univ i, hgt⟩
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsgt
          have := Nat.div_add_mod N k; have := Nat.mod_lt N hk_pos
          have : k * (N / k + 1) = k * (N / k) + k := Nat.mul_succ k (N / k); omega
        · omega
    let Shi := Finset.univ.filter fun i : Fin k ↦ m i = N / k + 1
    have hShi : Shi.card = N % k := by
      have hs : ∑ i : Fin k, m i = k * (N / k) + Shi.card := by
        have hd (i : Fin k) : m i = N / k + if i ∈ Shi then 1 else 0 := by
          by_cases hi : i ∈ Shi
          · simp [hi, (Finset.mem_filter.mp hi).2]
          · rcases hq i with h0 | h1
            · simp [hi, h0]
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hi
        simp_rw [hd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      have := Nat.div_add_mod N k; omega
    let Thi := Finset.univ.filter fun i : Fin k ↦ i.val < N % k
    have hThi : Thi.card = N % k := by
      have heq : Thi = Finset.univ.map ⟨fun j : Fin (N % k) ↦
          ⟨j.val, lt_of_lt_of_le j.isLt (le_of_lt (Nat.mod_lt N hk_pos))⟩,
          fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
        ext i; simp only [Thi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h ↦ ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let eHi : {i : Fin k // i ∈ Shi} ≃ {i : Fin k // i ∈ Thi} :=
      Fintype.equivOfCardEq (by simp [hShi, hThi])
    let eLo : {i : Fin k // i ∉ Shi} ≃ {i : Fin k // i ∉ Thi} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hShi, hThi])
    let f : Fin k → Fin k := fun i ↦ if hi : i ∈ Shi then (eHi ⟨i, hi⟩).1 else (eLo ⟨i, hi⟩).1
    have hfinj : Function.Injective f := fun i j hEq ↦ by
      dsimp only [f] at hEq; split_ifs at hEq with hi hj hj
      · exact congrArg Subtype.val (eHi.injective (Subtype.ext hEq))
      · exact absurd (hEq ▸ (eHi ⟨i, hi⟩).2) (eLo ⟨j, hj⟩).2
      · exact absurd (hEq.symm ▸ (eHi ⟨j, hj⟩).2) (eLo ⟨i, hi⟩).2
      · exact congrArg Subtype.val (eLo.injective (Subtype.ext hEq))
    refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩),
      fun i ↦ ?_⟩
    rw [Equiv.ofBijective_apply]; dsimp only [f]; split_ifs with hi
    · simp [balancedPartSizes_def, (Finset.mem_filter.mp (eHi ⟨i, hi⟩).2).2,
        (Finset.mem_filter.mp hi).2]
    · have hnot : ¬ (eLo ⟨i, hi⟩).1.val < N % k := fun hlt ↦
        (eLo ⟨i, hi⟩).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rcases hq i with h0 | h1
      · simp [balancedPartSizes_def, hnot, h0]
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hi

/-- If `G` on `Fin n` is `k`-partite and attains `(turanGraph n k).copyCount K_{b,...,b}`, then
`turanGraph n k ⊑ G`. -/
lemma turanGraph_isContained_of_kPartite_copyCount_eq
    {n k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hn : k * b ≤ n)
    {G : SimpleGraph (Fin n)} (P : Fin k → Finset (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : ∀ v : Fin n, ∃ i : Fin k, v ∈ P i)
    (hno : ∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G.Adj u v)
    (hcnt : G.copyCount (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)) =
      (turanGraph n k).copyCount (completeMultipartiteGraph (fun _ : Fin k ↦ Fin b))) :
    turanGraph n k ⊑ G := by
  classical
  let m : Fin k → ℕ := fun i ↦ (P i).card
  have hm_sum : ∑ i : Fin k, m i = n := by
    have hbi : Finset.univ.biUnion P = Finset.univ := by ext v; simp [hcov v]
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij), hbi, Finset.card_univ,
      Fintype.card_fin]
  let cls (v : Fin n) : Fin k := (hcov v).choose
  have hv_mem : ∀ v : Fin n, v ∈ P (cls v) := fun v ↦ (hcov v).choose_spec
  have hcls_eq : ∀ {i : Fin k} {v : Fin n}, v ∈ P i → cls v = i := fun {i v} hv ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (hv_mem v) hv
  let ePart (i : Fin k) : P i ≃ Fin (m i) :=
    (Fintype.equivFin (P i)).trans (finCongr (Fintype.card_coe (P i)))
  let eV : Fin n ≃ Σ i : Fin k, Fin (m i) :=
    { toFun := fun v ↦ ⟨cls v, ePart (cls v) ⟨v, hv_mem v⟩⟩
      invFun := fun ⟨i, y⟩ ↦ ((ePart i).symm y).1
      left_inv := fun v ↦ by simp
      right_inv := fun ⟨i, y⟩ ↦ by
        have hmem := ((ePart i).symm y).2; have hci := hcls_eq hmem
        refine Sigma.ext hci ?_
        have hs : ∀ (j₁ j₂ : Fin k) (_ : j₁ = j₂) (z : Fin n) (h1 : z ∈ P j₁) (h2 : z ∈ P j₂),
            (ePart j₁ ⟨z, h1⟩).val = (ePart j₂ ⟨z, h2⟩).val := by rintro j₁ _ rfl _ _ _; rfl
        exact fin_heq_of_val_eq (congrArg m hci) _ _
          ((hs _ i hci _ _ hmem).trans (congrArg Fin.val (Equiv.apply_symm_apply (ePart i) y))) }
  let PG := completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))
  let G' : SimpleGraph (Σ i : Fin k, Fin (m i)) := G.map eV.toEmbedding
  have hG'_iso : G ≃g G' := Iso.map eV G
  have hG'_le : G' ≤ PG := fun {x y} hxy ↦ by
    rcases hxy with ⟨_, u, v, huv, hux, hvy⟩; rw [← hux, ← hvy]
    change cls u ≠ cls v; intro hEq
    exact hno (cls u) u (hv_mem u) v (hEq ▸ hv_mem v) huv
  have hG'_cnt : G'.copyCount (complTarget k b) =
      (turanGraph n k).copyCount (complTarget k b) := by
    rw [← copyCount_iso_congr hG'_iso .refl, hcnt]
  have hT_pos : 0 < (turanGraph n k).copyCount (complTarget k b) := by
    rw [← copyCount_iso_congr (completeMultipartiteBalancedIsoTuranGraph n k hk) .refl,
      partGraph_copyCount_completeMultipartiteGraph hb]
    refine Finset.prod_pos fun i _ ↦ Nat.choose_pos ?_
    rw [balancedPartSizes_def]
    have hdiv : b ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hn)
    omega
  have hPG_ge : (turanGraph n k).copyCount (complTarget k b) ≤ PG.copyCount (complTarget k b) := by
    rw [← hG'_cnt]; exact copyCount_le_of_le hG'_le _
  have hPG_le : PG.copyCount (complTarget k b) ≤ (turanGraph n k).copyCount (complTarget k b) := by
    have hcf : PG.CliqueFree (k + 1) :=
      SimpleGraph.Colorable.cliqueFree ⟨Coloring.mk Sigma.fst fun h ↦ h⟩ (by omega)
    have hle := copyCount_completeMultipartiteGraph_le_turanGraph PG hk hcf (fun _ ↦ b)
      (fun _ ↦ hb) (fun _ _ ↦ by omega)
    have hcard : Fintype.card (Σ i : Fin k, Fin (m i)) = n := by
      rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]; exact hm_sum
    rwa [hcard] at hle
  have hm_ge : ∀ i : Fin k, b ≤ m i := fun i ↦ by
    by_contra! hlt
    have h0 : PG.copyCount (complTarget k b) = 0 := by
      rw [partGraph_copyCount_completeMultipartiteGraph hb]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hlt)
    omega
  have hnear : ∀ i j : Fin k, m i ≤ m j + 1 := by
    by_contra! hbad; obtain ⟨i₀, j₀, hgt⟩ := hbad
    have hij : i₀ ≠ j₀ := fun h ↦ by subst h; omega
    let m' : Fin k → ℕ := Function.update (Function.update m i₀ (m i₀ - 1)) j₀ (m j₀ + 1)
    have hm'_i : m' i₀ = m i₀ - 1 := by simp [m', Function.update_of_ne hij, Function.update_self]
    have hm'_j : m' j₀ = m j₀ + 1 := by simp [m', Function.update_self]
    let rest := (Finset.univ.erase i₀).erase j₀
    have hrest_val : ∀ r ∈ rest, m' r = m r := fun r hr ↦ by
      simp [m', Function.update_of_ne (Finset.mem_erase.mp hr).1,
        Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1]
    have hm'_sum : ∑ i : Fin k, m' i = n := by
      have hsp (f : Fin k → ℕ) : ∑ i : Fin k, f i = f i₀ + f j₀ + ∑ r ∈ rest, f r := by
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
          ← Finset.add_sum_erase (Finset.univ.erase i₀) f
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
        dsimp only [rest]; ring
      have h1 := hsp m'; have h2 := hsp m
      have hrest_sum : ∑ r ∈ rest, m' r = ∑ r ∈ rest, m r :=
        Finset.sum_congr rfl fun r hr ↦ hrest_val r hr
      omega
    have hswap_pair : (m i₀).choose b * (m j₀).choose b <
        (m' i₀).choose b * (m' j₀).choose b := by
      let x := m i₀ - 1; let y := m j₀
      have hmi : m i₀ = x + 1 := by dsimp only [x]; omega
      have hxy : y + 1 ≤ x := by dsimp only [x, y]; omega
      have hyb : b ≤ y := hm_ge j₀
      rw [hmi, hm'_i, hm'_j]
      change (x + 1).choose b * y.choose b < x.choose b * (y + 1).choose b
      have hmul : (x + 1 - b) * (y + 1) * ((x + 1).choose b * y.choose b) =
          (x + 1) * (y + 1 - b) * (x.choose b * (y + 1).choose b) := by
        calc (x + 1 - b) * (y + 1) * ((x + 1).choose b * y.choose b)
            = ((x + 1).choose b * (x + 1 - b)) * (y.choose b * (y + 1)) := by ring
          _ = (x.choose b * (x + 1)) * ((y + 1).choose b * (y + 1 - b)) := by
                rw [← Nat.choose_mul_succ_eq x b, Nat.choose_mul_succ_eq y b]
          _ = (x + 1) * (y + 1 - b) * (x.choose b * (y + 1).choose b) := by ring
      have hcoef : (x + 1) * (y + 1 - b) < (x + 1 - b) * (y + 1) := by
        zify [show b ≤ x + 1 by omega, show b ≤ y + 1 by omega]
        have : (y : ℤ) + 1 ≤ x := by exact_mod_cast hxy
        have : (1 : ℤ) ≤ b := by exact_mod_cast hb
        nlinarith
      have hpos : 0 < x.choose b * (y + 1).choose b :=
        Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
      by_contra! hle
      have h1 := Nat.mul_lt_mul_of_pos_right hcoef hpos
      have h2 := Nat.mul_le_mul_left ((x + 1 - b) * (y + 1)) hle
      omega
    let PG' := completeMultipartiteGraph (fun i : Fin k ↦ Fin (m' i))
    have hlt_PG : PG.copyCount (complTarget k b) < PG'.copyCount (complTarget k b) := by
      dsimp only [PG']
      rw [partGraph_copyCount_completeMultipartiteGraph hb,
        partGraph_copyCount_completeMultipartiteGraph hb]
      have hsplit (f : Fin k → ℕ) : ∏ i : Fin k, (f i).choose b =
          ((f i₀).choose b * (f j₀).choose b) * ∏ r ∈ rest, (f r).choose b := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
        dsimp only [rest]; ring
      have hrest_prod : ∏ r ∈ rest, (m' r).choose b = ∏ r ∈ rest, (m r).choose b :=
        Finset.prod_congr rfl fun r hr ↦ congrArg (·.choose b) (hrest_val r hr)
      rw [hsplit m, hsplit m', hrest_prod]
      exact Nat.mul_lt_mul_of_pos_right hswap_pair
        (Finset.prod_pos fun r _ ↦ Nat.choose_pos (hm_ge r))
    have hcf' : PG'.CliqueFree (k + 1) :=
      SimpleGraph.Colorable.cliqueFree ⟨Coloring.mk Sigma.fst fun h ↦ h⟩ (by omega)
    have hle' := copyCount_completeMultipartiteGraph_le_turanGraph PG' hk hcf' (fun _ ↦ b)
      (fun _ ↦ hb) (fun _ _ ↦ by omega)
    have hcard' : Fintype.card (Σ i : Fin k, Fin (m' i)) = n := by
      rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]; exact hm'_sum
    rw [hcard'] at hle'
    change PG'.copyCount (complTarget k b) ≤ (turanGraph n k).copyCount (complTarget k b) at hle'
    omega
  have hPG_eq_G' : PG = G' := by
    refine le_antisymm ?_ hG'_le
    intro x y hxy; by_contra hno_edge
    have hpick_z (i : Fin k) (z : Fin (m i)) : ∃ T : Finset (Fin (m i)), T.card = b ∧ z ∈ T := by
      obtain ⟨U, hUs, hUc⟩ := Finset.exists_subset_card_eq (show b - 1 ≤
          (Finset.univ.erase z : Finset (Fin (m i))).card by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have := hm_ge i; omega)
      refine ⟨insert z U, ?_, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem fun hz ↦ (Finset.mem_erase.mp (hUs hz)).1 rfl, hUc]; omega
    have hpick (i : Fin k) : ∃ S : Finset (Fin (m i)), S.card = b ∧
        (∀ hix : i = x.1, Fin.cast (congrArg m hix.symm) x.2 ∈ S) ∧
        (∀ hiy : i = y.1, Fin.cast (congrArg m hiy.symm) y.2 ∈ S) := by
      by_cases hix : i = x.1
      · subst hix; obtain ⟨S, hSc, hSx⟩ := hpick_z x.1 x.2
        exact ⟨S, hSc, fun _ ↦ hSx, fun h ↦ absurd h hxy⟩
      · by_cases hiy : i = y.1
        · subst hiy; obtain ⟨S, hSc, hSy⟩ := hpick_z y.1 y.2
          exact ⟨S, hSc, fun h ↦ absurd h hix, fun _ ↦ hSy⟩
        · obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq (show b ≤
              (Finset.univ : Finset (Fin (m i))).card by
            rw [Finset.card_univ, Fintype.card_fin]; exact hm_ge i)
          exact ⟨S, hSc, fun h ↦ absurd h hix, fun h ↦ absurd h hiy⟩
    let S (i : Fin k) : Finset (Fin (m i)) := (hpick i).choose
    let Vset : Set (Σ i : Fin k, Fin (m i)) := {z | z.2 ∈ S z.1}
    let K₀ : PG.Subgraph := (⊤ : PG.Subgraph).induce Vset
    have hK₀_iso : Nonempty (complTarget k b ≃g K₀.coe) :=
      complTarget_iso_of_sigma_sets S fun r ↦ (hpick r).choose_spec.1
    let mapG := mapSubgraphIso hG'_le (complTarget k b)
    have hnot_mem : (⟨K₀, hK₀_iso⟩ : {K : PG.Subgraph // Nonempty (complTarget k b ≃g K.coe)}) ∉
        Set.range mapG := by
      rintro ⟨⟨K, _⟩, hEq⟩
      have hK_eq : K.map ⟨id, fun h ↦ hG'_le h⟩ = K₀ := congrArg Subtype.val hEq
      have hmap_adj : (K.map ⟨id, fun h ↦ hG'_le h⟩).Adj x y := hK_eq ▸ (by
        simp only [K₀, Subgraph.induce_adj, Subgraph.top_adj]
        exact ⟨(hpick x.1).choose_spec.2.1 rfl, (hpick y.1).choose_spec.2.2 rfl, hxy⟩)
      simp only [Subgraph.map_adj, Relation.Map] at hmap_adj
      rcases hmap_adj with ⟨a, b', hab, rfl, rfl⟩
      exact hno_edge (K.adj_sub hab)
    have hlt : G'.copyCount (complTarget k b) < PG.copyCount (complTarget k b) := by
      rw [copyCount_eq_nat_card, copyCount_eq_nat_card]
      exact nat_card_lt_of_injective_of_notMem mapG mapG.injective hnot_mem
    omega
  obtain ⟨ρ, hρ⟩ := exists_perm_balancedPartSizes' n m hnear hm_sum
  have hiso_bal : completeMultipartiteGraph (fun i : Fin k ↦ Fin (balancedPartSizes n k i)) ≃g
      PG :=
    { toFun := fun ⟨i, y⟩ ↦ ⟨ρ.symm i, Fin.cast (by
        have := hρ (ρ.symm i); simp only [Equiv.apply_symm_apply] at this; exact this) y⟩
      invFun := fun ⟨j, z⟩ ↦ ⟨ρ j, Fin.cast (hρ j).symm z⟩
      left_inv := fun ⟨i, y⟩ ↦ Sigma.ext (ρ.apply_symm_apply i)
        (fin_heq_of_val_eq (congrArg (balancedPartSizes n k) (ρ.apply_symm_apply i)) _ _ rfl)
      right_inv := fun ⟨j, z⟩ ↦ Sigma.ext (ρ.symm_apply_apply j)
        (fin_heq_of_val_eq (congrArg m (ρ.symm_apply_apply j)) _ _ rfl)
      map_rel_iff' := fun {a b'} ↦ by change ρ.symm a.1 ≠ ρ.symm b'.1 ↔ a.1 ≠ b'.1
                                      exact ρ.symm.injective.ne_iff }
  let φ := (completeMultipartiteBalancedIsoTuranGraph n k hk).symm.trans
    (hiso_bal.trans (hPG_eq_G' ▸ hG'_iso.symm))
  exact ⟨⟨⟨φ, fun huv ↦ φ.map_rel_iff.mpr huv⟩, φ.injective⟩⟩

end Papers.arxiv_2012_12646
