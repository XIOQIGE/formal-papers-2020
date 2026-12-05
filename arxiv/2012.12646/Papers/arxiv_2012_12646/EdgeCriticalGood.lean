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
public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalClique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteMultipartiteTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.GraphRemovalTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovMultipartite
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Edge-Critical Turán-Good Results (`arXiv:2012.12646`, Sections 1–2)

Formalizes the clique-extension and edge-critical Turán-goodness results from Sections 1–2 of
Dániel Gerbner's "On Turán-good graphs" (`arXiv:2012.12646`), using standard Lean axioms:

1. Literal counterexample and repaired proof of `Theorem \ref{turgood}`
   (`turgood_literal_counterexample`, `isKTuranGood_cliqueExtension`).
2. `Proposition \ref{newturgoo}` (`isKTuranGood_orderedCliqueExtension`).
3. Literal counterexample and repaired proofs of `Theorem \ref{turgoodcrit}`
   (`turgoodcrit_literal_counterexample`, `isFTuranGood_cliqueExtension_of_isEdgeCritical`)
   and `Proposition \ref{newturgoocrit}` (`isFTuranGood_orderedCliqueExtension_of_isEdgeCritical`).
4. `Corollary 1.7` and `Corollary 1.8`: `P_m` and `C_{2m}` are `C_{2ℓ+1}`-Turán-good, and `P_m`
   is `B_t`-Turán-good (`m, ℓ, t ≥ 1`).
-/

public section

namespace Papers.arxiv_2012_12646

open Filter Finset SimpleGraph
open scoped Asymptotics

/-! ### 1. Structural Helpers, Hall Matching, and Clique-Extension Counting -/

section Helpers

private noncomputable local instance instFintypeRelHom {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} : Fintype (RelHom r s) := by
  classical exact Fintype.ofInjective (fun f : RelHom r s ↦ (f : α → β)) RelHom.coe_fn_injective

private def padGraph {W : Type*} [Fintype W] (H : SimpleGraph W) (n : ℕ)
    (_hn : Fintype.card W ≤ n) : SimpleGraph (Fin n) where
  Adj u v := ∃ hu : u.1 < Fintype.card W, ∃ hv : v.1 < Fintype.card W,
    H.Adj ((Fintype.equivFin W).symm ⟨u.1, hu⟩) ((Fintype.equivFin W).symm ⟨v.1, hv⟩)
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ H.loopless.irrefl _ hadj⟩

private lemma isContained_padGraph {W : Type*} [Fintype W] (H : SimpleGraph W) (n : ℕ)
    (hn : Fintype.card W ≤ n) : H ⊑ padGraph H n hn := by
  let e := Fintype.equivFin W
  refine ⟨⟨⟨fun w ↦ ⟨(e w).1, lt_of_lt_of_le (e w).2 hn⟩, fun {a b} hab ↦ ?_⟩, ?_⟩⟩
  · refine ⟨(e a).2, (e b).2, ?_⟩
    convert hab using 1 <;> simp [e]
  · intro a b hEq
    have hval : (e a).1 = (e b).1 := congrArg (fun x : Fin n ↦ x.1) hEq
    exact e.injective (Fin.ext hval)

private lemma free_padGraph_of_free {W U : Type*} [Fintype W] {F : SimpleGraph U}
    (hnoIso : ∀ u : U, ∃ v : U, F.Adj u v) {H : SimpleGraph W} (hfree : F.Free H) (n : ℕ)
    (hn : Fintype.card W ≤ n) : F.Free (padGraph H n hn) := by
  rintro ⟨f⟩
  let e := Fintype.equivFin W
  have hlt : ∀ u : U, (f u).1 < Fintype.card W := fun u ↦ by
    obtain ⟨v, huv⟩ := hnoIso u
    exact (f.toHom.map_adj huv).1
  refine hfree ⟨⟨⟨fun u ↦ e.symm ⟨(f u).1, hlt u⟩, fun {a b} hab ↦ ?_⟩, fun a b hEq ↦ ?_⟩⟩
  · obtain ⟨_, _, hadj⟩ := f.toHom.map_adj hab
    exact hadj
  · have hval : (f a).1 = (f b).1 := by
      simpa [e] using congrArg (fun x ↦ (e x).1) hEq
    exact f.injective (Fin.ext hval)

private lemma two_le_of_isKTuranGood {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (hgood : IsKTuranGood H k) : 2 ≤ k := by
  by_contra hlt
  have hk1 : k ≤ 1 := by omega
  rcases hgood.isTuranGood with ⟨r, hr, hev⟩
  rw [chromaticNumber_top, Fintype.card_fin] at hr
  have hk_eq : k = r + 1 := Nat.cast_injective hr
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
  · omega
  · have hr0 : r = 0 := by omega
    subst hr0
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    let n : ℕ := max N₀ 1
    have hhex : generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin 1)) = 0 := by
      rw [← Nat.le_zero, generalizedExtremalNumber_le_iff]
      intro G hG
      exfalso
      exact hG ⟨⟨⟨fun _ ↦ ⟨0, by omega⟩,
        fun {a b} hab ↦ False.elim (hab (Subsingleton.elim a b))⟩,
        fun a b _ ↦ Subsingleton.elim a b⟩⟩
    have hTn : (turanGraph n 0).copyCount H = 0 := by
      have h := hN₀ n (le_max_left _ _)
      omega
    have hW_emp : IsEmpty W := ⟨fun w ↦ hgood.free ⟨⟨⟨fun _ ↦ w,
      fun {a b} hab ↦ False.elim (hab (Subsingleton.elim a b))⟩,
      fun a b _ ↦ Subsingleton.elim a b⟩⟩⟩
    have hcop : 1 ≤ (turanGraph n 0).copyCount H := by
      rw [Nat.one_le_iff_ne_zero, ne_eq, copyCount_eq_zero]
      exact fun h ↦ h ⟨⟨⟨isEmptyElim, fun {a} _ ↦ isEmptyElim a⟩, fun a ↦ isEmptyElim a⟩⟩
    omega

private lemma colorable_of_isKTuranGood {W : Type*} [Finite W] {H : SimpleGraph W} {k : ℕ}
    (hk : 2 ≤ k) (hgood : IsKTuranGood H k) : H.Colorable (k - 1) := by
  have := Fintype.ofFinite W
  classical
  by_contra hnot
  have hev := ((isKTuranGood_iff_of_two_le H hk).mp hgood).2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let n : ℕ := max N₀ (Fintype.card W)
  have hN₀_le : N₀ ≤ n := le_max_left _ _
  have hW_le : Fintype.card W ≤ n := le_max_right _ _
  have : NeZero (k - 1) := ⟨by omega⟩
  have hT_zero : (turanGraph n (k - 1)).copyCount H = 0 := by
    rw [copyCount_eq_zero]
    rintro ⟨f⟩
    exact hnot ((Colorable.turanGraph n (k - 1)).of_hom f.toHom)
  have hG_free : (⊤ : SimpleGraph (Fin k)).Free (padGraph H n hW_le) :=
    free_padGraph_of_free (fun u : Fin k ↦ ⟨⟨(u.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, by
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp only at hval
      have hlt := u.isLt
      by_cases hlt1 : u.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlt1] at hval; omega
      · have heq1 : u.1 + 1 = k := by omega
        rw [heq1, Nat.mod_self] at hval; omega⟩) hgood.free n hW_le
  have hpos : 1 ≤ (padGraph H n hW_le).copyCount H := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, copyCount_eq_zero]
    exact fun h ↦ h (isContained_padGraph H n hW_le)
  have hle := copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hG_free (H := H)
  rw [hN₀ n hN₀_le, hT_zero] at hle
  omega

private noncomputable def turanGraphCliqueEquiv {n r : ℕ} (hr : 1 ≤ r)
    (S : Finset (Fin n)) (hS : (turanGraph n r).IsNClique r S) : S ≃ Fin r :=
  let modR (v : Fin n) : Fin r := ⟨v.1 % r, Nat.mod_lt v.1 hr⟩
  Equiv.ofBijective (fun s : S ↦ modR s.1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun s₁ s₂ hEq ↦ by
      by_contra hne
      have hadj := hS.isClique s₁.2 s₂.2 (fun h ↦ hne (Subtype.ext h))
      rw [turanGraph_adj] at hadj
      exact hadj (congrArg Fin.val hEq), by simp [hS.card_eq]⟩)

private lemma turanGraph_induce_compl_clique_iso {n r : ℕ} (hr : 1 ≤ r)
    (S : Finset (Fin n)) (hS : (turanGraph n r).IsNClique r S) :
    Nonempty ((turanGraph n r).induce (S : Set (Fin n))ᶜ ≃g turanGraph (n - r) r) := by
  have hn : r ≤ n := by simpa [hS.card_eq] using Finset.card_le_univ S
  let modR (v : Fin n) : Fin r := ⟨v.1 % r, Nat.mod_lt v.1 hr⟩
  let eS : S ≃ Fin r := turanGraphCliqueEquiv hr S hS
  let s (j : Fin r) : Fin n := (eS.symm j).1
  let f (j : Fin r) : Fin n := ⟨j.1, lt_of_lt_of_le j.isLt hn⟩
  let swapV (v : Fin n) : Fin n := Equiv.swap (f (modR v)) (s (modR v)) v
  have hswap_mod : ∀ v : Fin n, modR (swapV v) = modR v := fun v ↦ by
    dsimp only [swapV]; by_cases h1 : v = f (modR v)
    · rw [show Equiv.swap (f (modR v)) (s (modR v)) v = s (modR v) by
        nth_rw 3 [h1]; exact Equiv.swap_apply_left _ _]; exact eS.apply_symm_apply _
    · by_cases h2 : v = s (modR v)
      · rw [show Equiv.swap (f (modR v)) (s (modR v)) v = f (modR v) by
          nth_rw 3 [h2]; exact Equiv.swap_apply_right _ _]
        exact Fin.ext (Nat.mod_eq_of_lt (modR v).isLt)
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hswap_invol : Function.Involutive swapV := fun v ↦ by
    dsimp only [swapV]; rw [hswap_mod v, Equiv.swap_apply_self]
  have hswap_mem : ∀ v : Fin n, v ∈ turanFirstClique n r hn ↔ swapV v ∈ S := fun v ↦ by
    constructor
    · intro hv; rw [mem_turanFirstClique_iff] at hv
      have hfv : f (modR v) = v := Fin.ext (Nat.mod_eq_of_lt hv)
      rw [show swapV v = s (modR v) by dsimp only [swapV]; rw [hfv, Equiv.swap_apply_left]]
      exact (eS.symm _).2
    · intro hsw; let w := swapV v
      have hws : s (modR w) = w := congrArg Subtype.val (eS.symm_apply_apply ⟨w, hsw⟩)
      rw [← hswap_invol v]; change swapV w ∈ turanFirstClique n r hn
      rw [show swapV w = f (modR w) by dsimp only [swapV]; rw [hws, Equiv.swap_apply_right],
        mem_turanFirstClique_iff]
      exact (modR w).isLt
  let iso : (turanGraph n r).induce (S : Set (Fin n))ᶜ ≃g
      (turanGraph n r).induce (turanFirstClique n r hn : Set (Fin n))ᶜ :=
    { toFun := fun v ↦ ⟨swapV v.1, fun hv ↦ v.2 (by
        have h := (hswap_mem (swapV v.1)).mp hv; rwa [hswap_invol v.1] at h)⟩
      invFun := fun w ↦ ⟨swapV w.1, fun hw ↦ w.2 ((hswap_mem w.1).mpr hw)⟩
      left_inv := fun v ↦ Subtype.ext (hswap_invol v.1)
      right_inv := fun w ↦ Subtype.ext (hswap_invol w.1)
      map_rel_iff' := fun {a b} ↦ by
        change (turanGraph n r).Adj (swapV a.1) (swapV b.1) ↔ (turanGraph n r).Adj a.1 b.1
        rw [turanGraph_adj, turanGraph_adj,
          show (swapV a.1).1 % r = a.1.1 % r from congrArg Fin.val (hswap_mod a.1),
          show (swapV b.1).1 % r = b.1.1 % r from congrArg Fin.val (hswap_mod b.1)] }
  exact ⟨iso.trans (turanGraphInduceComplCliqueIso n r hn)⟩

private lemma exists_missing_matching_of_no_clique {V W : Type*} [DecidableEq V]
    {H : SimpleGraph W} (G : SimpleGraph V) (S : Finset V) (k : ℕ)
    (hS : G.IsNClique (k - 1) S) {Xf : Finset W} (ψ : H →g G.induce (Sᶜ : Set V))
    (hX : H.IsClique (Xf : Set W))
    (hnoK : ∀ Q : Finset V, G.IsNClique k Q → ¬ (Q ⊆ S ∪ Xf.image (fun x ↦ (ψ x).1))) :
    ∃ τ : Xf ↪ S, ∀ x : Xf, ¬ G.Adj (ψ x.1).1 (τ x).1 := by
  classical
  let t (x : Xf) : Finset S := Finset.univ.filter fun s : S ↦ ¬ G.Adj (ψ x.1).1 s.1
  have hHall : ∀ A : Finset Xf, #A ≤ #(A.biUnion t) := fun A ↦ by
    by_contra hlt; push Not at hlt
    let B : Finset S := Finset.univ \ A.biUnion t
    let imgB : Finset V := B.image Subtype.val
    let imgA : Finset V := A.image fun x ↦ (ψ x.1).1
    have hdisj : Disjoint imgB imgA := Finset.disjoint_left.mpr fun v hvB hvA ↦ by
      rcases Finset.mem_image.mp hvB with ⟨s, _, rfl⟩
      rcases Finset.mem_image.mp hvA with ⟨x, _, hx⟩; exact (ψ x.1).2 (hx ▸ s.2)
    have hψA_inj : Function.Injective (fun x : A ↦ (ψ x.1.1).1) := fun x₁ x₂ hEq ↦ by
      by_contra hne
      have hadj : G.Adj (ψ x₁.1.1).1 (ψ x₂.1.1).1 :=
        ψ.map_adj (hX x₁.1.2 x₂.1.2 fun h ↦ hne (Subtype.ext (Subtype.ext h)))
      dsimp only at hEq; rw [hEq] at hadj; exact G.loopless.irrefl _ hadj
    have himgA_card : #imgA = #A := by
      rw [show imgA = Finset.univ.image (fun x : A ↦ (ψ x.1.1).1) by ext v; simp [imgA],
        Finset.card_image_of_injective _ hψA_inj, Finset.card_univ, Fintype.card_coe]
    have hB_card : #B = (k - 1) - #(A.biUnion t) := by
      rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_coe, hS.card_eq, Finset.inter_univ]
    have hsub_tot : imgB ∪ imgA ⊆ S ∪ Xf.image (fun x ↦ (ψ x).1) := fun v hv ↦ by
      rcases Finset.mem_union.mp hv with hvB | hvA
      · rcases Finset.mem_image.mp hvB with ⟨s, _, rfl⟩; exact Finset.mem_union_left _ s.2
      · rcases Finset.mem_image.mp hvA with ⟨x, _, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ x.2)
    have hcard_tot : k ≤ #(imgB ∪ imgA) := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective B Subtype.val_injective, himgA_card, hB_card]
      have h1 : #(A.biUnion t) ≤ Fintype.card S := Finset.card_le_univ _
      rw [Fintype.card_coe, hS.card_eq] at h1; omega
    obtain ⟨Q, hQ_sub, hQ_card⟩ := Finset.exists_subset_card_eq hcard_tot
    have hadj_BA : ∀ s ∈ B, ∀ x ∈ A, G.Adj (ψ x.1).1 s.1 := fun s hsB x hxA ↦ by
      by_contra hnad
      exact (Finset.mem_sdiff.mp hsB).2 (Finset.mem_biUnion.mpr
        ⟨x, hxA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnad⟩⟩)
    refine hnoK Q ⟨fun u hu v hv huv ↦ ?_, hQ_card⟩ (hQ_sub.trans hsub_tot)
    rcases Finset.mem_union.mp (hQ_sub hu) with huB | huA <;>
      rcases Finset.mem_union.mp (hQ_sub hv) with hvB | hvA
    · rcases Finset.mem_image.mp huB with ⟨s₁, _, rfl⟩
      rcases Finset.mem_image.mp hvB with ⟨s₂, _, rfl⟩; exact hS.isClique s₁.2 s₂.2 huv
    · rcases Finset.mem_image.mp huB with ⟨s, hsB, rfl⟩
      rcases Finset.mem_image.mp hvA with ⟨x, hxA, rfl⟩; exact (hadj_BA s hsB x hxA).symm
    · rcases Finset.mem_image.mp huA with ⟨x, hxA, rfl⟩
      rcases Finset.mem_image.mp hvB with ⟨s, hsB, rfl⟩; exact hadj_BA s hsB x hxA
    · rcases Finset.mem_image.mp huA with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hvA with ⟨x₂, _, rfl⟩
      exact ψ.map_adj (hX x₁.2 x₂.2 fun h ↦ huv (by rw [h]))
  obtain ⟨τ, hτ_inj, hτ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  exact ⟨⟨τ, hτ_inj⟩, fun x ↦ (Finset.mem_filter.mp (hτ_mem x)).2⟩

private lemma exists_equiv_comp_inj {α β γ : Type*} [Finite α] [Fintype β] [Fintype γ]
    (hcard : Fintype.card β = Fintype.card γ) (τ₁ : α ↪ β) (τ₂ : α ↪ γ) :
    ∃ ρ : β ≃ γ, ∀ x : α, ρ (τ₁ x) = τ₂ x := by
  have := Fintype.ofFinite α; classical
  let S₁ : Finset β := Finset.univ.image τ₁
  let S₂ : Finset γ := Finset.univ.image τ₂
  have hcompl_card : Fintype.card {b : β // b ∉ S₁} = Fintype.card {c : γ // c ∉ S₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      hcard, Finset.card_image_of_injective _ τ₁.injective,
      Finset.card_image_of_injective _ τ₂.injective]
  let eC : {b : β // b ∉ S₁} ≃ {c : γ // c ∉ S₂} := Fintype.equivOfCardEq hcompl_card
  have hex₁ : ∀ b ∈ S₁, ∃ x : α, τ₁ x = b := fun b hb ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hb; exact ⟨x, hx⟩
  have hex₂ : ∀ c ∈ S₂, ∃ x : α, τ₂ x = c := fun c hc ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hc; exact ⟨x, hx⟩
  refine ⟨{
    toFun := fun b ↦ if hb : b ∈ S₁ then τ₂ (hex₁ b hb).choose else (eC ⟨b, hb⟩).1
    invFun := fun c ↦ if hc : c ∈ S₂ then τ₁ (hex₂ c hc).choose else (eC.symm ⟨c, hc⟩).1
    left_inv := fun b ↦ by
      by_cases hb : b ∈ S₁
      · have hc : τ₂ (hex₁ b hb).choose ∈ S₂ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        simp only [hb, hc, ↓reduceDIte]
        rw [τ₂.injective (hex₂ _ hc).choose_spec, (hex₁ b hb).choose_spec]
      · simp only [hb, (eC ⟨b, hb⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    right_inv := fun c ↦ by
      by_cases hc : c ∈ S₂
      · have hb : τ₁ (hex₂ c hc).choose ∈ S₁ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        simp only [hc, hb, ↓reduceDIte]
        rw [τ₁.injective (hex₁ _ hb).choose_spec, (hex₂ c hc).choose_spec]
      · simp only [hc, (eC.symm ⟨c, hc⟩).2, ↓reduceDIte, Subtype.coe_eta,
          Equiv.apply_symm_apply] }, fun x ↦ ?_⟩
  have hb : τ₁ x ∈ S₁ := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  change (if hb' : τ₁ x ∈ S₁ then τ₂ (hex₁ (τ₁ x) hb').choose else (eC ⟨τ₁ x, hb'⟩).1) = τ₂ x
  simp only [hb, ↓reduceDIte]; rw [τ₁.injective (hex₁ _ hb).choose_spec]

private lemma card_valid_perm_eq_of_inj {k : ℕ} {α β γ : Type*}
    [Finite α] [Fintype β] [Fintype γ]
    (hcard : Fintype.card β = Fintype.card γ) (τ₁ : α ↪ β) (τ₂ : α ↪ γ)
    (P : α → Fin (k - 1) → Prop) :
    Nat.card {σ : Fin (k - 1) ≃ β // ∀ x i, P x i → σ i ≠ τ₁ x} =
      Nat.card {σ : Fin (k - 1) ≃ γ // ∀ x i, P x i → σ i ≠ τ₂ x} := by
  obtain ⟨ρ, hρ⟩ := exists_equiv_comp_inj hcard τ₁ τ₂
  refine Nat.card_congr
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ.trans ρ, fun x i hP hEq ↦ hσ x i hP (ρ.injective (by
        simpa [hρ x] using hEq))⟩
      invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ.trans ρ.symm, fun x i hP hEq ↦ hσ x i hP (by
        have := congrArg ρ hEq; simpa [hρ x] using this)⟩
      left_inv := fun ⟨σ, _⟩ ↦ by ext i; simp
      right_inv := fun ⟨σ, _⟩ ↦ by ext i; simp }

private def mkExtHom {V W : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (H : SimpleGraph W)
    {E : W → Fin (k - 1) → Prop} {Xf : Finset W} (hE_dom : ∀ w i, E w i → w ∈ Xf)
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : G.cliqueFinset (k - 1))
    (ψ : {ψ : H →g G.induce (S.1ᶜ : Set V) // Function.Injective ψ})
    (σ : Fin (k - 1) ≃ S.1)
    (hσ : ∀ x : Xf, ∀ i : Fin (k - 1), E x.1 i → G.Adj (ψ.1 x.1).1 (σ i).1) :
    {φ : cliqueExtension H E →g G // Function.Injective φ} :=
  let φFun : W ⊕ Fin (k - 1) → V := Sum.elim (fun w ↦ (ψ.1 w).1) (fun i ↦ (σ i).1)
  have hφ_adj : ∀ {a b}, (cliqueExtension H E).Adj a b → G.Adj (φFun a) (φFun b) := by
    rintro (w₁ | i₁) (w₂ | i₂) hab
    · exact ψ.1.map_adj ((cliqueExtension_adj_inl_inl H E w₁ w₂).mp hab)
    · have hE := (cliqueExtension_adj_inl_inr H E w₁ i₂).mp hab
      exact hσ ⟨w₁, hE_dom w₁ i₂ hE⟩ i₂ hE
    · have hE := (cliqueExtension_adj_inr_inl H E i₁ w₂).mp hab
      exact (hσ ⟨w₂, hE_dom w₂ i₁ hE⟩ i₁ hE).symm
    · exact (mem_cliqueFinset_iff.mp S.2).isClique (σ i₁).2 (σ i₂).2
        fun hEq ↦ ((cliqueExtension_adj_inr_inr H E i₁ i₂).mp hab) (σ.injective (Subtype.ext hEq))
  have hφ_inj : Function.Injective φFun := by
    rintro (w₁ | i₁) (w₂ | i₂) hEq
    · exact congrArg Sum.inl (ψ.2 (Subtype.ext hEq))
    · change (ψ.1 w₁).1 = (σ i₂).1 at hEq; exact absurd (hEq ▸ (σ i₂).2) (ψ.1 w₁).2
    · change (σ i₁).1 = (ψ.1 w₂).1 at hEq; exact absurd (hEq.symm ▸ (σ i₁).2) (ψ.1 w₂).2
    · exact congrArg Sum.inr (σ.injective (Subtype.ext hEq))
  ⟨⟨φFun, hφ_adj⟩, hφ_inj⟩

private lemma card_cliqueExtension_hom_filter_eq_sum
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {k : ℕ} (H : SimpleGraph W) {E : W → Fin (k - 1) → Prop} {Xf : Finset W}
    (hE_dom : ∀ w i, E w i → w ∈ Xf) (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : {φ : cliqueExtension H E →g G // Function.Injective φ} → Prop) :
    Nat.card {φ : {φ : cliqueExtension H E →g G // Function.Injective φ} // P φ} =
      ∑ S : G.cliqueFinset (k - 1),
        ∑ ψ : {ψ : H →g G.induce (S.1ᶜ : Set V) // Function.Injective ψ},
          Nat.card {σ : Fin (k - 1) ≃ S.1 //
            ∃ hσ : ∀ x : Xf, ∀ i : Fin (k - 1), E x.1 i → G.Adj (ψ.1 x.1).1 (σ i).1,
              P (mkExtHom H hE_dom G S ψ σ hσ)} := by
  classical
  let HomInj := {φ : cliqueExtension H E →g G // Function.Injective φ}
  let sOf (φ : HomInj) : G.cliqueFinset (k - 1) :=
    ⟨Finset.univ.image fun i : Fin (k - 1) ↦ φ.1 (.inr i), by
      rw [mem_cliqueFinset_iff]
      refine ⟨fun u hu v hv huv ↦ ?_, by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (φ.2 h)),
          Finset.card_univ, Fintype.card_fin]⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, _, rfl⟩
      exact φ.1.map_adj ((cliqueExtension_adj_inr_inr H E i j).mpr fun hij ↦ huv (by rw [hij]))⟩
  have hsplit1 : Nat.card {φ : HomInj // P φ} =
      ∑ S : G.cliqueFinset (k - 1), Nat.card {φ : {φ : HomInj // P φ} // sOf φ.1 = S} := by
    rw [← Nat.card_sigma]; simp_rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (fun x : {φ : HomInj // P φ} ↦ sOf x.1)).symm
  rw [hsplit1]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  let Hψ := {ψ : H →g G.induce (S.1ᶜ : Set V) // Function.Injective ψ}
  let psiOf (x : {φ : {φ : HomInj // P φ} // sOf φ.1 = S}) : Hψ :=
    ⟨{ toFun := fun w ↦ ⟨x.1.1.1 (.inl w), fun hw ↦ by
         have hmem : x.1.1.1 (.inl w) ∈ (sOf x.1.1).1 := x.2.symm ▸ hw
         rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
         exact absurd (x.1.1.2 hi) (by simp)⟩
       map_rel' := fun hab ↦ x.1.1.1.map_adj ((cliqueExtension_adj_inl_inl H E _ _).mpr hab) },
     fun _ _ hEq ↦ Sum.inl.inj (x.1.1.2 (congrArg Subtype.val hEq))⟩
  have hsplit2 : Nat.card {φ : {φ : HomInj // P φ} // sOf φ.1 = S} =
      ∑ ψ : Hψ, Nat.card {x : {φ : {φ : HomInj // P φ} // sOf φ.1 = S} // psiOf x = ψ} := by
    rw [← Nat.card_sigma]; simp_rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv psiOf).symm
  rw [hsplit2]; refine Finset.sum_congr rfl fun ψ _ ↦ Nat.card_congr ?_
  refine
    { toFun := fun ⟨⟨⟨φ, hP⟩, hs⟩, hpsi⟩ ↦
        let σFun : Fin (k - 1) → S.1 := fun i ↦ ⟨φ.1 (.inr i), by
          rw [← hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        let σ := Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card σFun).mpr
          ⟨fun _ _ h ↦ Sum.inr.inj (φ.2 (congrArg Subtype.val h)), by
            rw [Fintype.card_fin, Fintype.card_coe, (mem_cliqueFinset_iff.mp S.2).card_eq]⟩)
        have hσ : ∀ x : Xf, ∀ i : Fin (k - 1), E x.1 i → G.Adj (ψ.1 x.1).1 (σ i).1 := by
          intro x i hEx
          rw [show (ψ.1 x.1).1 = φ.1 (.inl x.1) from
            (congrArg (fun p : Hψ ↦ (p.1 x.1).1) hpsi).symm]
          exact φ.1.map_adj ((cliqueExtension_adj_inl_inr H E x.1 i).mpr hEx)
        have hmk : mkExtHom H hE_dom G S ψ σ hσ = φ := by
          apply Subtype.ext; ext (w | i)
          · exact (congrArg (fun p : Hψ ↦ (p.1 w).1) hpsi).symm
          · rfl
        ⟨σ, hσ, hmk.symm ▸ hP⟩
      invFun := fun ⟨σ, hEx⟩ ↦
        ⟨⟨⟨mkExtHom H hE_dom G S ψ σ hEx.choose, hEx.choose_spec⟩, Subtype.ext (by
          ext v; simp only [sOf, mkExtHom, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (σ i).2, fun hv ↦
            ⟨σ.symm ⟨v, hv⟩, congrArg Subtype.val (σ.apply_symm_apply ⟨v, hv⟩)⟩⟩)⟩,
          Subtype.ext (by ext w; rfl)⟩
      left_inv := fun ⟨⟨⟨φ, hP⟩, hs⟩, hpsi⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext (w | i)
        · exact (congrArg (fun p : Hψ ↦ (p.1 w).1) hpsi).symm
        · rfl
      right_inv := fun ⟨σ, _⟩ ↦ by apply Subtype.ext; ext i; rfl }

private lemma bad_labelledCopyCount_le {V Z : Type*} [Fintype V] [DecidableEq V]
    [Fintype Z] (H' : SimpleGraph Z) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    Nat.card {φ : {φ : H' →g G // Function.Injective φ} //
        ∃ Q ∈ G.cliqueFinset k, Q ⊆ Finset.univ.image φ.1} ≤
      #(G.cliqueFinset k) *
        ((Fintype.card Z).choose k * k.factorial * (Fintype.card V) ^ (Fintype.card Z - k)) := by
  classical
  rw [Nat.card_eq_fintype_card]
  by_cases hkZ : k ≤ Fintype.card Z
  · let Bad := {φ : {φ : H' →g G // Function.Injective φ} //
        ∃ Q ∈ G.cliqueFinset k, Q ⊆ Finset.univ.image φ.1}
    let Dom := Σ (Q : G.cliqueFinset k) (A : (Finset.univ : Finset Z).powersetCard k),
      (A.1 ≃ Q.1) × ({z : Z // z ∉ A.1} → V)
    let evalDom : Dom → Z → V := fun ⟨_, A, σ, g⟩ z ↦
      if hz : z ∈ A.1 then (σ ⟨z, hz⟩).1 else g ⟨z, hz⟩
    have hDom_card : Fintype.card Dom =
        #(G.cliqueFinset k) *
          ((Fintype.card Z).choose k * k.factorial * (Fintype.card V) ^ (Fintype.card Z - k)) := by
      have hA : ∀ (Q : G.cliqueFinset k) (A : (Finset.univ : Finset Z).powersetCard k),
          Fintype.card ((A.1 ≃ Q.1) × ({z : Z // z ∉ A.1} → V)) =
            k.factorial * (Fintype.card V) ^ (Fintype.card Z - k) := fun Q A ↦ by
        have hAc : Fintype.card A.1 = k := by
          rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp A.2).2
        have hQc : Fintype.card Q.1 = k := by
          rw [Fintype.card_coe]; exact (mem_cliqueFinset_iff.mp Q.2).card_eq
        have hAc_c : Fintype.card {z : Z // z ∉ A.1} = Fintype.card Z - k := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, (Finset.mem_powersetCard.mp A.2).2]
        rw [Fintype.card_prod, Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hAc)
          (Fintype.equivFinOfCardEq hQc)), Fintype.card_perm, Fintype.card_fin,
          Fintype.card_fun, hAc_c]
      simp only [Dom, Fintype.card_sigma]
      rw [Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun A _ ↦ hA Q A]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
        smul_eq_mul]
      ring
    rw [← hDom_card]
    let mkD : Bad → Dom := fun x ↦
      let Q : Finset V := x.2.choose
      have hQmem : Q ∈ G.cliqueFinset k := x.2.choose_spec.1
      have hQsub : Q ⊆ Finset.univ.image x.1.1 := x.2.choose_spec.2
      let A : Finset Z := Finset.univ.filter fun z ↦ x.1.1 z ∈ Q
      have hA_card : #A = k := by
        have h1 : #A = #Q := Finset.card_bij (fun a _ ↦ x.1.1 a)
          (fun _ hz ↦ (Finset.mem_filter.mp hz).2) (fun _ _ _ _ h ↦ x.1.2 h)
          (fun q hq ↦ by
            obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (hQsub hq)
            exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.symm ▸ hq⟩, hz⟩)
        rw [h1, (mem_cliqueFinset_iff.mp hQmem).card_eq]
      let σ : A ≃ Q := Equiv.ofBijective
        (fun a ↦ ⟨x.1.1 a.1, (Finset.mem_filter.mp a.2).2⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h ↦ Subtype.ext (x.1.2 (congrArg Subtype.val h)), by
            rw [Fintype.card_coe, Fintype.card_coe, hA_card,
              (mem_cliqueFinset_iff.mp hQmem).card_eq]⟩)
      ⟨⟨Q, hQmem⟩, ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA_card⟩⟩,
        σ, fun z ↦ x.1.1 z.1⟩
    have heval : ∀ x : Bad, evalDom (mkD x) = x.1.1 := fun x ↦ by
      funext z; dsimp only [evalDom, mkD]; split_ifs <;> rfl
    refine Fintype.card_le_of_injective mkD fun x₁ x₂ hEq ↦ ?_
    have hfun : (x₁.1.1 : Z → V) = (x₂.1.1 : Z → V) := by rw [← heval x₁, ← heval x₂, hEq]
    exact Subtype.ext (Subtype.ext (RelHom.ext fun z ↦ congrFun hfun z))
  · have hlt : Fintype.card Z < k := Nat.lt_of_not_le hkZ
    have hisEmpty : IsEmpty {φ : {φ : H' →g G // Function.Injective φ} //
        ∃ Q ∈ G.cliqueFinset k, Q ⊆ Finset.univ.image φ.1} := ⟨fun x ↦ by
      obtain ⟨Q, hQ, hsub⟩ := x.2
      have h1 := (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ]))
      rw [(mem_cliqueFinset_iff.mp hQ).card_eq] at h1; omega⟩
    rw [Fintype.card_eq_zero_iff.mpr hisEmpty]; exact Nat.zero_le _

private lemma cliqueExtension_colorable_of_free {W : Type*} [Finite W] {H : SimpleGraph W}
    {k : ℕ} (hH_col : H.Colorable (k - 1)) {E : W → Fin (k - 1) → Prop}
    {X : Set W} (hsup : IsCliqueExtensionSupport H E X)
    (hfree : (⊤ : SimpleGraph (Fin k)).Free (cliqueExtension H E)) :
    (cliqueExtension H E).Colorable (k - 1) := by
  have := Fintype.ofFinite W; classical
  have hsup' := (isCliqueExtensionSupport_iff H E X).mp hsup
  obtain ⟨C⟩ := hH_col
  let Xf : Finset W := X.toFinset
  have hXf_clique : H.IsClique (Xf : Set W) := by simpa [Xf] using hsup'.1
  let H' := cliqueExtension H E
  let S : Finset (W ⊕ Fin (k - 1)) := Finset.univ.image Sum.inr
  have hS_cl : H'.IsNClique (k - 1) S := by
    refine ⟨fun u hu v hv huv ↦ ?_, by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, _, rfl⟩
    exact (cliqueExtension_adj_inr_inr H E i j).mpr fun hij ↦ huv (by rw [hij])
  let ψ : H →g H'.induce (Sᶜ : Set (W ⊕ Fin (k - 1))) :=
    { toFun := fun w ↦ ⟨.inl w, fun hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨i, _, hi⟩; exact absurd hi (by simp)⟩
      map_rel' := fun hab ↦ (cliqueExtension_adj_inl_inl H E _ _).mpr hab }
  have hnoK : ∀ Q : Finset (W ⊕ Fin (k - 1)), H'.IsNClique k Q →
      ¬ (Q ⊆ S ∪ Xf.image (fun x ↦ (ψ x).1)) := fun Q hQ _ ↦ by
    have hcardQ : Fintype.card Q = k := by rw [Fintype.card_coe, hQ.card_eq]
    let eQ : Fin k ≃ Q := (Fintype.equivFinOfCardEq hcardQ).symm
    exact hfree ⟨⟨⟨fun i ↦ (eQ i).1, fun {a b} hab ↦
      hQ.isClique (eQ a).2 (eQ b).2 (fun hEq ↦ hab (eQ.injective (Subtype.ext hEq)))⟩,
      fun a b hEq ↦ eQ.injective (Subtype.ext hEq)⟩⟩
  obtain ⟨τ, hτ⟩ := exists_missing_matching_of_no_clique H' S k hS_cl ψ hXf_clique hnoK
  have hex_i : ∀ x : Xf, ∃ i : Fin (k - 1), (τ x).1 = .inr i := fun x ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (τ x).2; exact ⟨i, hi.symm⟩
  let τ₁ : Xf ↪ Fin (k - 1) := ⟨fun x ↦ (hex_i x).choose, fun x₁ x₂ hEq ↦ τ.injective
    (Subtype.ext (by dsimp only at hEq; rw [(hex_i x₁).choose_spec, (hex_i x₂).choose_spec, hEq]))⟩
  let τC : Xf ↪ Fin (k - 1) := ⟨fun x ↦ C x.1, fun x₁ x₂ hEq ↦ by
    by_contra hne
    exact C.valid (hsup'.1 (Set.mem_toFinset.mp x₁.2) (Set.mem_toFinset.mp x₂.2)
      (fun h ↦ hne (Subtype.ext h))) hEq⟩
  obtain ⟨π, hπ⟩ := exists_equiv_comp_inj rfl τC τ₁
  have hcross : ∀ (w : W) (i : Fin (k - 1)), E w i → π (C w) ≠ i := fun w i hE hEq ↦ by
    have hw : w ∈ Xf := Set.mem_toFinset.mpr (hsup'.2 w i hE)
    apply hτ ⟨w, hw⟩
    change H'.Adj (.inl w) (τ ⟨w, hw⟩).1
    rw [(hex_i ⟨w, hw⟩).choose_spec, cliqueExtension_adj_inl_inr]
    change E w (τ₁ ⟨w, hw⟩)
    rw [← hπ ⟨w, hw⟩]
    exact hEq ▸ hE
  refine ⟨Coloring.mk (Sum.elim (fun w ↦ π (C w)) id) ?_⟩
  rintro (w₁ | i₁) (w₂ | i₂) hab
  · exact π.injective.ne (C.valid ((cliqueExtension_adj_inl_inl H E w₁ w₂).mp hab))
  · exact hcross w₁ i₂ ((cliqueExtension_adj_inl_inr H E w₁ i₂).mp hab)
  · exact (hcross w₂ i₁ ((cliqueExtension_adj_inr_inl H E i₁ w₂).mp hab)).symm
  · exact (cliqueExtension_adj_inr_inr H E i₁ i₂).mp hab

private lemma natCard_iso_self_pos {W : Type*} [Finite W] (H : SimpleGraph W) :
    0 < Nat.card (H ≃g H) :=
  Nat.card_pos_iff.mpr ⟨⟨Iso.refl⟩,
    Finite.of_injective (fun e : H ≃g H ↦ (e : W → W)) RelIso.coe_fn_injective⟩

private lemma labelledCopyCount_eq_good_add_bad {V Z : Type*} [Fintype V] [Fintype Z]
    (G : SimpleGraph V) (H' : SimpleGraph Z) (Bad : {φ : H' →g G // Function.Injective φ} → Prop) :
    G.labelledCopyCount H' =
      Nat.card {φ : {φ : H' →g G // Function.Injective φ} // ¬ Bad φ} +
      Nat.card {φ : {φ : H' →g G // Function.Injective φ} // Bad φ} := by
  classical
  rw [← card_injective_hom_eq_labelledCopyCount, ← Nat.card_sum]
  exact Nat.card_congr ((Equiv.sumCompl Bad).symm.trans (Equiv.sumComm _ _))

private lemma card_no_clique_cliqueExtension_le {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] {k : ℕ} (H : SimpleGraph W) {E : W → Fin (k - 1) → Prop} {Xf : Finset W}
    (hE_dom : ∀ w i, E w i → w ∈ Xf) (hX : H.IsClique (Xf : Set W))
    (τ₀ : Xf ↪ Fin (k - 1)) (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card {φ : {φ : cliqueExtension H E →g G // Function.Injective φ} //
        ¬ ∃ Q ∈ G.cliqueFinset k, Q ⊆ Finset.univ.image φ.1} ≤
      Nat.card {σ : Fin (k - 1) ≃ Fin (k - 1) // ∀ x i, E x.1 i → σ i ≠ τ₀ x} *
        ∑ S : G.cliqueFinset (k - 1), (G.induce (S.1ᶜ : Set V)).labelledCopyCount H := by
  classical
  let Good (φ : {φ : cliqueExtension H E →g G // Function.Injective φ}) : Prop :=
    ¬ ∃ Q ∈ G.cliqueFinset k, Q ⊆ Finset.univ.image φ.1
  let Cext := Nat.card {σ : Fin (k - 1) ≃ Fin (k - 1) // ∀ x i, E x.1 i → σ i ≠ τ₀ x}
  rw [card_cliqueExtension_hom_filter_eq_sum H hE_dom G Good, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have hψ_le : ∀ ψ : {ψ : H →g G.induce (S.1ᶜ : Set V) // Function.Injective ψ},
      Nat.card {σ : Fin (k - 1) ≃ S.1 //
        ∃ hσ : ∀ x : Xf, ∀ i : Fin (k - 1), E x.1 i → G.Adj (ψ.1 x.1).1 (σ i).1,
          Good (mkExtHom H hE_dom G S ψ σ hσ)} ≤ Cext := fun ψ ↦ by
    by_cases hexQ : ∃ Q ∈ G.cliqueFinset k, Q ⊆ S.1 ∪ Xf.image (fun x ↦ (ψ.1 x).1)
    · obtain ⟨Q, hQ, hQsub⟩ := hexQ
      have hEmp : IsEmpty {σ : Fin (k - 1) ≃ S.1 //
          ∃ hσ : ∀ x : Xf, ∀ i : Fin (k - 1), E x.1 i → G.Adj (ψ.1 x.1).1 (σ i).1,
            Good (mkExtHom H hE_dom G S ψ σ hσ)} := ⟨fun ⟨σ, _, hGood⟩ ↦ by
        refine hGood ⟨Q, hQ, hQsub.trans fun v hv ↦ ?_⟩
        rcases Finset.mem_union.mp hv with hvS | hvX
        · refine Finset.mem_image.mpr ⟨.inr (σ.symm ⟨v, hvS⟩), Finset.mem_univ _, ?_⟩
          exact congrArg Subtype.val (σ.apply_symm_apply ⟨v, hvS⟩)
        · rcases Finset.mem_image.mp hvX with ⟨x, _, rfl⟩
          exact Finset.mem_image.mpr ⟨.inl x, Finset.mem_univ _, rfl⟩⟩
      rw [@Nat.card_of_isEmpty _ hEmp]
      exact Nat.zero_le _
    · have hnoK : ∀ Q : Finset V, G.IsNClique k Q →
          ¬ (Q ⊆ S.1 ∪ Xf.image (fun x ↦ (ψ.1 x).1)) :=
        fun Q hQ hsub ↦ hexQ ⟨Q, mem_cliqueFinset_iff.mpr hQ, hsub⟩
      obtain ⟨τ, hτ⟩ :=
        exists_missing_matching_of_no_clique G S.1 k (mem_cliqueFinset_iff.mp S.2) ψ.1 hX hnoK
      have hle1 : Nat.card {σ : Fin (k - 1) ≃ S.1 //
          ∃ hσ : ∀ x : Xf, ∀ i : Fin (k - 1), E x.1 i → G.Adj (ψ.1 x.1).1 (σ i).1,
            Good (mkExtHom H hE_dom G S ψ σ hσ)} ≤
          Nat.card {σ : Fin (k - 1) ≃ S.1 // ∀ x i, E x.1 i → σ i ≠ τ x} :=
        Nat.card_le_card_of_injective
          (fun x ↦ ⟨x.1, fun x' i hEx hEq ↦ hτ x' (by
            have hadj := x.2.choose x' i hEx; rwa [hEq] at hadj)⟩)
          (fun _ _ h ↦ Subtype.ext (congrArg
            (fun p : {σ : Fin (k - 1) ≃ S.1 // ∀ x i, E x.1 i → σ i ≠ τ x} ↦ p.1) h))
      have hcardS : Fintype.card S.1 = Fintype.card (Fin (k - 1)) := by
        rw [Fintype.card_coe, Fintype.card_fin, (mem_cliqueFinset_iff.mp S.2).card_eq]
      exact hle1.trans_eq (card_valid_perm_eq_of_inj hcardS τ τ₀ (fun x i ↦ E x.1 i))
  calc ∑ ψ : {ψ : H →g G.induce (S.1ᶜ : Set V) // Function.Injective ψ},
          Nat.card {σ : Fin (k - 1) ≃ S.1 //
            ∃ hσ : ∀ x : Xf, ∀ i : Fin (k - 1), E x.1 i → G.Adj (ψ.1 x.1).1 (σ i).1,
              Good (mkExtHom H hE_dom G S ψ σ hσ)}
      ≤ ∑ _ψ : {ψ : H →g G.induce (S.1ᶜ : Set V) // Function.Injective ψ}, Cext :=
        Finset.sum_le_sum fun ψ _ ↦ hψ_le ψ
    _ = Cext * (G.induce (S.1ᶜ : Set V)).labelledCopyCount H := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          card_injective_hom_eq_labelledCopyCount, smul_eq_mul, mul_comm]

private lemma labelledCopyCount_cliqueExtension_turanGraph_of_fiber_eq
    {W : Type*} [Fintype W] {k : ℕ} (hk : 2 ≤ k) (H : SimpleGraph W)
    {E : W → Fin (k - 1) → Prop} {Xf : Finset W} (hE_dom : ∀ w i, E w i → w ∈ Xf)
    (n Cext : ℕ)
    (hfiber : ∀ (S : (turanGraph n (k - 1)).cliqueFinset (k - 1))
      (ψ : {ψ : H →g (turanGraph n (k - 1)).induce (S.1ᶜ : Set (Fin n)) //
        Function.Injective ψ}),
      Nat.card {σ : Fin (k - 1) ≃ S.1 //
        ∃ _ : ∀ x : Xf, ∀ i : Fin (k - 1),
          E x.1 i → (turanGraph n (k - 1)).Adj (ψ.1 x.1).1 (σ i).1, True} = Cext) :
    (turanGraph n (k - 1)).labelledCopyCount (cliqueExtension H E) =
      Cext * (#((turanGraph n (k - 1)).cliqueFinset (k - 1)) *
        (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H) := by
  classical
  let T := turanGraph n (k - 1)
  rw [← card_injective_hom_eq_labelledCopyCount]
  have htrue : Nat.card {φ : cliqueExtension H E →g T // Function.Injective φ} =
      Nat.card {φ : {φ : cliqueExtension H E →g T // Function.Injective φ} // True} :=
    Nat.card_congr ⟨fun x ↦ ⟨x, trivial⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [htrue, card_cliqueExtension_hom_filter_eq_sum H hE_dom T (fun _ ↦ True)]
  have hS_term : ∀ S : T.cliqueFinset (k - 1),
      ∑ ψ : {ψ : H →g T.induce (S.1ᶜ : Set (Fin n)) // Function.Injective ψ},
        Nat.card {σ : Fin (k - 1) ≃ S.1 //
          ∃ _ : ∀ x : Xf, ∀ i : Fin (k - 1), E x.1 i → T.Adj (ψ.1 x.1).1 (σ i).1, True} =
        Cext * (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H := fun S ↦ by
    obtain ⟨iso⟩ := turanGraph_induce_compl_clique_iso (by omega : 1 ≤ k - 1) S.1
      (mem_cliqueFinset_iff.mp S.2)
    calc ∑ ψ : {ψ : H →g T.induce (S.1ᶜ : Set (Fin n)) // Function.Injective ψ},
            Nat.card {σ : Fin (k - 1) ≃ S.1 //
              ∃ _ : ∀ x : Xf, ∀ i : Fin (k - 1), E x.1 i → T.Adj (ψ.1 x.1).1 (σ i).1, True}
        = ∑ _ψ : {ψ : H →g T.induce (S.1ᶜ : Set (Fin n)) // Function.Injective ψ}, Cext :=
          Finset.sum_congr rfl fun ψ _ ↦ hfiber S ψ
      _ = Cext * (T.induce (S.1ᶜ : Set (Fin n))).labelledCopyCount H := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
            card_injective_hom_eq_labelledCopyCount, smul_eq_mul, mul_comm]
      _ = Cext * (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H := by
          rw [labelledCopyCount_iso_congr iso .refl]
  calc ∑ S : T.cliqueFinset (k - 1),
          ∑ ψ : {ψ : H →g T.induce (S.1ᶜ : Set (Fin n)) // Function.Injective ψ},
            Nat.card {σ : Fin (k - 1) ≃ S.1 //
              ∃ _ : ∀ x : Xf, ∀ i : Fin (k - 1), E x.1 i → T.Adj (ψ.1 x.1).1 (σ i).1, True}
      = ∑ _S : T.cliqueFinset (k - 1),
          (Cext * (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H) :=
        Finset.sum_congr rfl fun S _ ↦ hS_term S
    _ = Cext * (#(T.cliqueFinset (k - 1)) *
          (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]; ring

private lemma labelledCopyCount_cliqueExtension_turanGraph {W : Type*} [Fintype W] {k : ℕ}
    (hk : 2 ≤ k) (H : SimpleGraph W) {E : W → Fin (k - 1) → Prop} {Xf : Finset W}
    (hE_dom : ∀ w i, E w i → w ∈ Xf) (hX : H.IsClique (Xf : Set W))
    (τ₀ : Xf ↪ Fin (k - 1)) (n : ℕ) :
    (turanGraph n (k - 1)).labelledCopyCount (cliqueExtension H E) =
      Nat.card {σ : Fin (k - 1) ≃ Fin (k - 1) // ∀ x i, E x.1 i → σ i ≠ τ₀ x} *
        (#((turanGraph n (k - 1)).cliqueFinset (k - 1)) *
          (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H) := by
  classical
  refine labelledCopyCount_cliqueExtension_turanGraph_of_fiber_eq hk H hE_dom n _ fun S ψ ↦ ?_
  let T := turanGraph n (k - 1)
  have hScl : T.IsNClique (k - 1) S.1 := mem_cliqueFinset_iff.mp S.2
  let modK (v : Fin n) : Fin (k - 1) := ⟨v.1 % (k - 1), Nat.mod_lt _ (by omega)⟩
  let eS : S.1 ≃ Fin (k - 1) := turanGraphCliqueEquiv (by omega) S.1 hScl
  let τ : Xf ↪ S.1 :=
    ⟨fun x ↦ eS.symm (modK (ψ.1 x.1).1), fun x₁ x₂ hEq ↦ by
      by_contra hne
      have hmod : modK (ψ.1 x₁.1).1 = modK (ψ.1 x₂.1).1 := by
        simpa [eS] using congrArg eS hEq
      have hadj : T.Adj (ψ.1 x₁.1).1 (ψ.1 x₂.1).1 :=
        ψ.1.map_adj (hX x₁.2 x₂.2 (fun h ↦ hne (Subtype.ext h)))
      rw [turanGraph_adj] at hadj
      exact hadj (congrArg Fin.val hmod)⟩
  have hadj_iff : ∀ (x : Xf) (s : S.1), T.Adj (ψ.1 x.1).1 s.1 ↔ s ≠ τ x := fun x s ↦ by
    rw [turanGraph_adj]
    have h1 : eS (τ x) = modK (ψ.1 x.1).1 := eS.apply_symm_apply _
    have h2 : eS s = modK s.1 := rfl
    constructor
    · intro hadj hEq
      have h2' : modK s.1 = modK (ψ.1 x.1).1 := by rw [← h2, hEq, h1]
      exact hadj (congrArg Fin.val h2').symm
    · intro hne hmod
      apply hne; apply eS.injective; rw [h1, h2]; exact Fin.ext hmod.symm
  have heqv : {σ : Fin (k - 1) ≃ S.1 //
      ∃ _ : ∀ x : Xf, ∀ i : Fin (k - 1), E x.1 i → T.Adj (ψ.1 x.1).1 (σ i).1, True} ≃
      {σ : Fin (k - 1) ≃ S.1 // ∀ x i, E x.1 i → σ i ≠ τ x} :=
    { toFun := fun ⟨σ, h⟩ ↦ ⟨σ, fun x i hEx ↦ (hadj_iff x (σ i)).mp (h.choose x i hEx)⟩
      invFun := fun ⟨σ, h⟩ ↦ ⟨σ, ⟨fun x i hEx ↦ (hadj_iff x (σ i)).mpr (h x i hEx), trivial⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcardS : Fintype.card S.1 = Fintype.card (Fin (k - 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin, hScl.card_eq]
  exact (Nat.card_congr heqv).trans (card_valid_perm_eq_of_inj hcardS τ τ₀ (fun x i ↦ E x.1 i))

private lemma subsingleton_orderedCliqueExtension_sig {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] {k : ℕ} (H : SimpleGraph W) {E : W → Fin (k - 1) → Prop}
    (hord : IsOrderedCliqueExtension H E) (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : G.cliqueFinset (k - 1))
    (ψ : {ψ : H →g G.induce (S.1ᶜ : Set V) // Function.Injective ψ}) :
    Subsingleton {σ : Fin (k - 1) ≃ S.1 //
      ∃ hσ : ∀ x : (Finset.univ : Finset W), ∀ i : Fin (k - 1),
        E x.1 i → G.Adj (ψ.1 x.1).1 (σ i).1,
        ¬ ∃ Q ∈ G.cliqueFinset k, Q ⊆ Finset.univ.image
          (mkExtHom H (fun _ _ _ ↦ Finset.mem_univ _) G S ψ σ hσ).1} := by
  classical
  let hE_dom : ∀ w i, E w i → w ∈ (Finset.univ : Finset W) := fun _ _ _ ↦ Finset.mem_univ _
  refine ⟨fun ⟨σ₁, hσ₁, hGood₁⟩ ⟨σ₂, hσ₂, _⟩ ↦ Subtype.ext (Equiv.ext fun i₀ ↦ ?_)⟩
  have hstrong : ∀ i : ℕ, ∀ hi : i < k - 1, σ₁ ⟨i, hi⟩ = σ₂ ⟨i, hi⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      let ii : Fin (k - 1) := ⟨i, hi⟩
      obtain ⟨K, hK, hiK, hno⟩ := ((isOrderedCliqueExtension_iff H E).mp hord).2 ii
      let K₀ := K.erase (.inr ii)
      let φ₁ := mkExtHom H hE_dom G S ψ σ₁ hσ₁
      let φ₂ := mkExtHom H hE_dom G S ψ σ₂ hσ₂
      have hK₀_eq : ∀ z ∈ K₀, φ₁.1 z = φ₂.1 z := fun z hz ↦ by
        rcases z with w | j
        · rfl
        · have hjlt : j < ii := by
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
            · exact Finset.ne_of_mem_erase hz rfl
            · exact hno j hgt (Finset.mem_of_mem_erase hz)
          exact congrArg Subtype.val (ih j.1 hjlt j.isLt)
      by_contra hne_σ
      have hne_v : (σ₁ ii).1 ≠ (σ₂ ii).1 := fun h ↦ hne_σ (Subtype.ext h)
      let A := K₀.image φ₁.1
      have hA_card : #A = k - 2 := by
        rw [Finset.card_image_of_injective _ φ₁.2, Finset.card_erase_of_mem hiK, hK.card_eq]
        omega
      have hu₁_not : (σ₁ ii).1 ∉ A := by
        rintro hmem; rcases Finset.mem_image.mp hmem with ⟨z, hz, hzEq⟩
        exact Finset.ne_of_mem_erase hz (φ₁.2 hzEq)
      have hu₂_not : (σ₂ ii).1 ∉ A := by
        rintro hmem; rcases Finset.mem_image.mp hmem with ⟨z, hz, hzEq⟩
        exact Finset.ne_of_mem_erase hz (φ₂.2 ((hK₀_eq z hz).symm.trans hzEq))
      let Q := insert (σ₁ ii).1 (insert (σ₂ ii).1 A)
      have hQ_card : #Q = k := by
        rw [Finset.card_insert_of_notMem (by simp [hne_v, hu₁_not]),
          Finset.card_insert_of_notMem hu₂_not, hA_card]; omega
      have hQ_cl : G.IsClique (Q : Set V) := fun x hx y hy hxy ↦ by
        simp only [Q, A, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          Finset.mem_image] at hx hy
        rcases hx with rfl | rfl | ⟨z₁, hz₁, rfl⟩ <;> rcases hy with rfl | rfl | ⟨z₂, hz₂, rfl⟩
        · exact absurd rfl hxy
        · exact (mem_cliqueFinset_iff.mp S.2).isClique (σ₁ ii).2 (σ₂ ii).2 hxy
        · exact φ₁.1.map_adj (hK.isClique hiK (Finset.mem_of_mem_erase hz₂)
            fun h ↦ Finset.ne_of_mem_erase hz₂ h.symm)
        · exact (mem_cliqueFinset_iff.mp S.2).isClique (σ₂ ii).2 (σ₁ ii).2 hxy
        · exact absurd rfl hxy
        · rw [hK₀_eq z₂ hz₂]; exact φ₂.1.map_adj (hK.isClique hiK (Finset.mem_of_mem_erase hz₂)
            fun h ↦ Finset.ne_of_mem_erase hz₂ h.symm)
        · exact φ₁.1.map_adj (hK.isClique (Finset.mem_of_mem_erase hz₁) hiK
            fun h ↦ Finset.ne_of_mem_erase hz₁ h)
        · rw [hK₀_eq z₁ hz₁]; exact φ₂.1.map_adj (hK.isClique (Finset.mem_of_mem_erase hz₁) hiK
            fun h ↦ Finset.ne_of_mem_erase hz₁ h)
        · exact φ₁.1.map_adj (hK.isClique (Finset.mem_of_mem_erase hz₁)
            (Finset.mem_of_mem_erase hz₂) fun h ↦ hxy (congrArg φ₁.1 h))
      have hQ_sub : Q ⊆ Finset.univ.image φ₁.1 := fun v hv ↦ by
        simp only [Q, Finset.mem_insert] at hv
        rcases hv with rfl | rfl | hvA
        · exact Finset.mem_image.mpr ⟨.inr ii, Finset.mem_univ _, rfl⟩
        · refine Finset.mem_image.mpr ⟨.inr (σ₁.symm (σ₂ ii)), Finset.mem_univ _, ?_⟩
          exact congrArg Subtype.val (σ₁.apply_symm_apply (σ₂ ii))
        · rcases Finset.mem_image.mp hvA with ⟨z, _, rfl⟩
          exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
      exact hGood₁ ⟨Q, mem_cliqueFinset_iff.mpr ⟨hQ_cl, hQ_card⟩, hQ_sub⟩
  exact hstrong i₀.1 i₀.isLt

private lemma card_no_clique_orderedCliqueExtension_le {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] {k : ℕ} (H : SimpleGraph W) {E : W → Fin (k - 1) → Prop}
    (hord : IsOrderedCliqueExtension H E) (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card {φ : {φ : cliqueExtension H E →g G // Function.Injective φ} //
        ¬ ∃ Q ∈ G.cliqueFinset k, Q ⊆ Finset.univ.image φ.1} ≤
      1 * ∑ S : G.cliqueFinset (k - 1), (G.induce (S.1ᶜ : Set V)).labelledCopyCount H := by
  classical
  let hE_dom : ∀ w i, E w i → w ∈ (Finset.univ : Finset W) := fun _ _ _ ↦ Finset.mem_univ _
  let Good (φ : {φ : cliqueExtension H E →g G // Function.Injective φ}) : Prop :=
    ¬ ∃ Q ∈ G.cliqueFinset k, Q ⊆ Finset.univ.image φ.1
  rw [one_mul, card_cliqueExtension_hom_filter_eq_sum H hE_dom G Good]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  calc ∑ ψ : {ψ : H →g G.induce (S.1ᶜ : Set V) // Function.Injective ψ},
          Nat.card {σ : Fin (k - 1) ≃ S.1 //
            ∃ hσ : ∀ x : (Finset.univ : Finset W), ∀ i : Fin (k - 1),
              E x.1 i → G.Adj (ψ.1 x.1).1 (σ i).1,
              Good (mkExtHom H hE_dom G S ψ σ hσ)}
      ≤ ∑ _ψ : {ψ : H →g G.induce (S.1ᶜ : Set V) // Function.Injective ψ}, 1 :=
        Finset.sum_le_sum fun ψ _ ↦ by
          rw [Nat.card_eq_fintype_card]
          exact Fintype.card_le_one_iff_subsingleton.mpr
            (subsingleton_orderedCliqueExtension_sig H hord G S ψ)
    _ = (G.induce (S.1ᶜ : Set V)).labelledCopyCount H := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          card_injective_hom_eq_labelledCopyCount, smul_eq_mul, mul_one]

private lemma labelledCopyCount_orderedCliqueExtension_turanGraph {W : Type*} [Fintype W] {k : ℕ}
    (hk : 2 ≤ k) (H : SimpleGraph W) (huniq : HasUniqueProperColoring H (k - 1))
    {E : W → Fin (k - 1) → Prop} (hord : IsOrderedCliqueExtension H E) (n : ℕ) :
    (turanGraph n (k - 1)).labelledCopyCount (cliqueExtension H E) =
      1 * (#((turanGraph n (k - 1)).cliqueFinset (k - 1)) *
        (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H) := by
  classical
  let hE_dom : ∀ w i, E w i → w ∈ (Finset.univ : Finset W) := fun _ _ _ ↦ Finset.mem_univ _
  let T := turanGraph n (k - 1)
  have hT_cf : T.CliqueFree k := by
    have := turanGraph_cliqueFree (n := n) (r := k - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  refine labelledCopyCount_cliqueExtension_turanGraph_of_fiber_eq hk H hE_dom n 1 fun S ψ ↦ ?_
  have hScl : T.IsNClique (k - 1) S.1 := mem_cliqueFinset_iff.mp S.2
  let modK (v : Fin n) : Fin (k - 1) := ⟨v.1 % (k - 1), Nat.mod_lt _ (by omega)⟩
  let eS : S.1 ≃ Fin (k - 1) := turanGraphCliqueEquiv (by omega) S.1 hScl
  obtain ⟨C'⟩ := hord.colorable
  let C'_H : H.Coloring (Fin (k - 1)) :=
    C'.comap ⟨Sum.inl, fun hab ↦ (cliqueExtension_adj_inl_inl H E _ _).mpr hab⟩
  let eC' : Fin (k - 1) ≃ Fin (k - 1) := Equiv.ofBijective (fun i ↦ C' (.inr i))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hEq ↦ by
      by_contra hne; exact C'.valid ((cliqueExtension_adj_inr_inr H E i j).mpr hne) hEq, rfl⟩)
  have hsub : Subsingleton {σ : Fin (k - 1) ≃ S.1 //
      ∃ _ : ∀ x : (Finset.univ : Finset W), ∀ i : Fin (k - 1),
        E x.1 i → T.Adj (ψ.1 x.1).1 (σ i).1, True} := by
    have hsub0 := subsingleton_orderedCliqueExtension_sig H hord T S ψ
    refine ⟨fun a b ↦ ?_⟩
    have hno : ∀ σ hσ, ¬ ∃ Q ∈ T.cliqueFinset k,
        Q ⊆ Finset.univ.image (mkExtHom H hE_dom T S ψ σ hσ).1 :=
      fun _ _ ⟨Q, hQ, _⟩ ↦ hT_cf Q (mem_cliqueFinset_iff.mp hQ)
    have hEq := @Subsingleton.elim _ hsub0 ⟨a.1, a.2.choose, hno _ _⟩ ⟨b.1, b.2.choose, hno _ _⟩
    exact Subtype.ext (congrArg (fun p : {σ : Fin (k - 1) ≃ S.1 //
      ∃ hσ : ∀ x : (Finset.univ : Finset W), ∀ i : Fin (k - 1),
        E x.1 i → T.Adj (ψ.1 x.1).1 (σ i).1,
        ¬ ∃ Q ∈ T.cliqueFinset k, Q ⊆ Finset.univ.image
          (mkExtHom H hE_dom T S ψ σ hσ).1} ↦ p.1) hEq)
  let C_ψ : H.Coloring (Fin (k - 1)) := Coloring.mk (fun w ↦ modK (ψ.1 w).1) fun {a b} hab ↦ by
    have hadj : T.Adj (ψ.1 a).1 (ψ.1 b).1 := ψ.1.map_adj hab
    rw [turanGraph_adj] at hadj
    exact fun hEq ↦ hadj (congrArg Fin.val hEq)
  obtain ⟨π, hπ⟩ := huniq.perm_of_colorings C'_H C_ψ
  let σ : Fin (k - 1) ≃ S.1 := (eC'.trans π).trans eS.symm
  have hσ : ∀ x : (Finset.univ : Finset W), ∀ i : Fin (k - 1),
      E x.1 i → T.Adj (ψ.1 x.1).1 (σ i).1 := fun x i hEx ↦ by
    have hne' : π (C'_H x.1) ≠ π (eC' i) :=
      π.injective.ne (C'.valid ((cliqueExtension_adj_inl_inr H E x.1 i).mpr hEx))
    have hmod_σ : modK (σ i).1 = π (eC' i) := eS.apply_symm_apply _
    rw [← hπ x.1] at hne'
    rw [turanGraph_adj]
    intro hEq
    exact hne' (Fin.ext (by change (modK (ψ.1 x.1).1).1 = (π (eC' i)).1; rw [← hmod_σ]; exact hEq))
  exact @Nat.card_unique _ ⟨⟨σ, hσ, trivial⟩⟩ hsub

private lemma induce_compl_labelledCopyCount_le_turan {U W : Type*} [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} {k n N₀ : ℕ} (hn : N₀ + (k - 1) ≤ n)
    (hN₀ : ∀ b : ℕ, N₀ ≤ b → generalizedExtremalNumber b H F = (turanGraph b (k - 1)).copyCount H)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG_free : F.Free G)
    (S : G.cliqueFinset (k - 1)) :
    (G.induce (S.1ᶜ : Set (Fin n))).labelledCopyCount H ≤
      (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H := by
  classical
  have hS_card : Fintype.card (S.1ᶜ : Set (Fin n)) = n - (k - 1) := by
    change Fintype.card {v : Fin n // v ∉ S.1} = n - (k - 1)
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
      (mem_cliqueFinset_iff.mp S.2).card_eq]
  have hInd_free : F.Free (G.induce (S.1ᶜ : Set (Fin n))) :=
    fun ⟨f⟩ ↦ hG_free ⟨((Embedding.induce (S.1ᶜ : Set (Fin n))).toCopy).comp f⟩
  have hcop_le := copyCount_le_generalizedExtremalNumber hS_card hInd_free (H := H)
  rw [hN₀ (n - (k - 1)) (by omega)] at hcop_le
  rw [labelledCopyCount_eq_card_iso_mul_copyCount, labelledCopyCount_eq_card_iso_mul_copyCount]
  exact Nat.mul_le_mul_left _ hcop_le

private lemma isKTuranGood_cliqueExtension_core {W : Type*} [Fintype W] {H : SimpleGraph W}
    {k : ℕ} (hk : 2 ≤ k) (hgood : IsKTuranGood H k) {E : W → Fin (k - 1) → Prop}
    (hfree : (⊤ : SimpleGraph (Fin k)).Free (cliqueExtension H E)) (Cext : ℕ)
    (hgood_le : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Nat.card {φ : {φ : cliqueExtension H E →g G // Function.Injective φ} //
        ¬ ∃ Q ∈ G.cliqueFinset k, Q ⊆ Finset.univ.image φ.1} ≤
        Cext * ∑ S : G.cliqueFinset (k - 1), (G.induce (S.1ᶜ : Set (Fin n))).labelledCopyCount H)
    (htur_eq : ∀ n : ℕ, (turanGraph n (k - 1)).labelledCopyCount (cliqueExtension H E) =
      Cext * (#((turanGraph n (k - 1)).cliqueFinset (k - 1)) *
        (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H)) :
    IsKTuranGood (cliqueExtension H E) k := by
  classical
  let H' := cliqueExtension H E
  rw [isKTuranGood_iff_of_two_le H' hk]
  refine ⟨hfree, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((isKTuranGood_iff_of_two_le H hk).mp hgood).2
  filter_upwards [eventually_ge_atTop (N₀ + (k - 1))] with n hn
  refine le_antisymm ?_ (copyCount_le_generalizedExtremalNumber (Fintype.card_fin n)
    (cliqueFree_iff_free_top_fin.mp (by
      have := turanGraph_cliqueFree (n := n) (r := k - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this)))
  rw [generalizedExtremalNumber_le_iff]
  intro G hG_free
  let Bad (φ : {φ : H' →g G // Function.Injective φ}) : Prop :=
    ∃ Q ∈ G.cliqueFinset k, Q ⊆ Finset.univ.image φ.1
  have hBad_zero : Nat.card {φ : {φ : H' →g G // Function.Injective φ} // Bad φ} = 0 :=
    @Nat.card_of_isEmpty _ ⟨fun ⟨_, Q, hQ, _⟩ ↦
      (cliqueFree_iff_free_top_fin.mpr hG_free) Q (mem_cliqueFinset_iff.mp hQ)⟩
  have hG_lab : G.labelledCopyCount H' ≤ Cext * ∑ S : G.cliqueFinset (k - 1),
      (G.induce (S.1ᶜ : Set (Fin n))).labelledCopyCount H := by
    rw [labelledCopyCount_eq_good_add_bad G H' Bad, hBad_zero, add_zero]; exact hgood_le n G
  have hcl_le : #(G.cliqueFinset (k - 1)) ≤ #((turanGraph n (k - 1)).cliqueFinset (k - 1)) := by
    rw [← copyCount_top_fin, ← copyCount_top_fin]
    have h1 := copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hG_free
      (H := (⊤ : SimpleGraph (Fin (k - 1))))
    have h2 := generalizedExtremalNumber_top_top_eq_copyCount_turanGraph
      (r := k - 1) (k := k - 1) (by omega) le_rfl n
    rw [Nat.sub_add_cancel (by omega)] at h2
    rwa [h2] at h1
  have hlab_le : G.labelledCopyCount H' ≤ (turanGraph n (k - 1)).labelledCopyCount H' := by
    calc G.labelledCopyCount H'
        ≤ Cext * ∑ S : G.cliqueFinset (k - 1),
            (G.induce (S.1ᶜ : Set (Fin n))).labelledCopyCount H := hG_lab
      _ ≤ Cext * ∑ _S : G.cliqueFinset (k - 1),
            (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun S _ ↦
            induce_compl_labelledCopyCount_le_turan hn hN₀ hG_free S)
      _ = Cext * (#(G.cliqueFinset (k - 1)) *
            (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      _ ≤ Cext * (#((turanGraph n (k - 1)).cliqueFinset (k - 1)) *
            (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcl_le)
      _ = (turanGraph n (k - 1)).labelledCopyCount H' := (htur_eq n).symm
  rw [labelledCopyCount_eq_card_iso_mul_copyCount, labelledCopyCount_eq_card_iso_mul_copyCount]
    at hlab_le
  exact Nat.le_of_mul_le_mul_left hlab_le (natCard_iso_self_pos H')

private lemma eq_bot_of_free_single_edge {U : Type*} [Fintype U] {F : SimpleGraph U}
    {u₀ v₀ : U} (huv : F.Adj u₀ v₀) (hF_bot : F.deleteEdges {s(u₀, v₀)} = ⊥)
    {n : ℕ} (hn : Fintype.card U ≤ n) {G : SimpleGraph (Fin n)} (hG_free : F.Free G) :
    G = ⊥ := by
  refine eq_bot_iff_forall_not_adj.mpr fun a b hab ↦ ?_
  have hF_edge : ∀ x y : U, F.Adj x y → s(x, y) = s(u₀, v₀) := fun x y hxy ↦ by
    by_contra hne
    have hbad : (F.deleteEdges {s(u₀, v₀)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, hne⟩
    rw [hF_bot] at hbad; exact hbad
  let e₀ : U ↪ Fin n := (Function.Embedding.nonempty_of_card_le (by simpa using hn)).some
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap (e₀ u₀) a
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ (e₀ v₀)) b
  let fEmb : U ↪ Fin n := e₀.trans (σ₁.trans σ₂).toEmbedding
  have h1 : σ₁ (e₀ u₀) = a := Equiv.swap_apply_left _ _
  have hne_a : σ₁ (e₀ v₀) ≠ a := by
    rw [← h1]; exact σ₁.injective.ne (e₀.injective.ne huv.ne.symm)
  have hfu : fEmb u₀ = a := by
    change σ₂ (σ₁ (e₀ u₀)) = a; rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hne_a.symm hab.ne
  have hfv : fEmb v₀ = b := Equiv.swap_apply_left _ _
  refine hG_free ⟨⟨⟨fEmb, fun {x y} hxy ↦ ?_⟩, fEmb.injective⟩⟩
  have hsym := hF_edge x y hxy
  simp only [Sym2.eq_iff] at hsym
  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rwa [hfu, hfv]
  · rw [hfu, hfv]; exact hab.symm

private lemma isFTuranGood_cliqueExtension_core {U W : Type*} [Finite U] [Fintype W]
    {F : SimpleGraph U} {k : ℕ} (hχ : F.chromaticNumber = (k : ℕ)) (hcrit : F.IsEdgeCritical)
    (hlittleO : (fun n : ℕ ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin k)) F : ℝ))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (k - 1))
    {H : SimpleGraph W} (hHF : IsFTuranGood H F) (hHk : IsKTuranGood H k)
    {E : W → Fin (k - 1) → Prop} (hH'_col : (cliqueExtension H E).Colorable (k - 1))
    (hkGood : IsKTuranGood (cliqueExtension H E) k) (Cext : ℕ) (hCext : 1 ≤ Cext)
    (hgood_le : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Nat.card {φ : {φ : cliqueExtension H E →g G // Function.Injective φ} //
        ¬ ∃ Q ∈ G.cliqueFinset k, Q ⊆ Finset.univ.image φ.1} ≤
        Cext * ∑ S : G.cliqueFinset (k - 1), (G.induce (S.1ᶜ : Set (Fin n))).labelledCopyCount H)
    (htur_eq : ∀ n : ℕ, (turanGraph n (k - 1)).labelledCopyCount (cliqueExtension H E) =
      Cext * (#((turanGraph n (k - 1)).cliqueFinset (k - 1)) *
        (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H)) :
    IsFTuranGood (cliqueExtension H E) F ∧
      ∃ c > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ G : SimpleGraph (Fin n),
        F.Free G → ¬ G.Colorable (k - 1) →
          c * (n : ℝ) ^ (Nat.card (W ⊕ Fin (k - 1)) - 1) ≤
            (generalizedExtremalNumber n (cliqueExtension H E) F : ℝ) -
              (G.copyCount (cliqueExtension H E) : ℝ) := by
  have := Fintype.ofFinite U; classical
  let H' := cliqueExtension H E
  have hk2 : 2 ≤ k := two_le_of_isKTuranGood hHk
  have hH_col : H.Colorable (k - 1) := colorable_of_isKTuranGood hk2 hHk
  have hH'_free : F.Free H' :=
    free_of_chromaticNumber_eq_of_colorable_sub_one (by omega) hχ hH'_col
  have hχ_sub : F.chromaticNumber = ((k - 1) + 1 : ℕ) := by
    rw [Nat.sub_add_cancel (by omega)]; exact hχ
  have hT_free : ∀ n : ℕ, F.Free (turanGraph n (k - 1)) :=
    free_turanGraph_of_chromaticNumber_eq (by omega) hχ_sub
  by_cases hk2_eq : k = 2
  · subst hk2_eq
    obtain ⟨u₀, v₀, huv, hcol⟩ := (isEdgeCritical_iff_exists_adj_colorable hχ_sub).mp hcrit
    have hF_bot : F.deleteEdges {s(u₀, v₀)} = ⊥ := colorable_one_iff.mp hcol
    refine ⟨(isFTuranGood_iff_of_chromaticNumber_eq hχ_sub).mpr ⟨hH'_free, ?_⟩,
      1, one_pos, Fintype.card U, fun n hn G hG_free hnotCol ↦ ?_⟩
    · filter_upwards [eventually_ge_atTop (Fintype.card U)] with n hn
      refine le_antisymm ?_
        (copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) (hT_free n))
      rw [generalizedExtremalNumber_le_iff]; intro G hG_free
      rw [eq_bot_of_free_single_edge huv hF_bot hn hG_free, turanGraph_one]
    · exfalso; apply hnotCol
      rw [eq_bot_of_free_single_edge huv hF_bot hn hG_free]
      exact colorable_one_iff.mpr rfl
  · have hk3 : 3 ≤ k := by omega
    have hℓ2 : 2 ≤ k - 1 := by omega
    obtain ⟨c_stab, hc_stab_pos, N_stab, hstab⟩ :=
      exists_copyCount_top_sub_ge_of_isEdgeCritical F hcrit hℓ2 hχ_sub hℓ2 le_rfl
    obtain ⟨c_H, hc_H_pos, N_H, hTur_H⟩ :=
      exists_mul_pow_le_copyCount_turanGraph H (by omega : 1 ≤ k - 1) hH_col
    obtain ⟨N_HF, hN_HF⟩ := eventually_atTop.mp
      ((isFTuranGood_iff_of_chromaticNumber_eq hχ_sub).mp hHF).2
    let m : ℕ := Fintype.card W
    let Z := W ⊕ Fin (k - 1)
    let c_H' : ℝ := c_H / (2 : ℝ) ^ m
    have hc_H'_pos : 0 < c_H' := by positivity
    let K_bad : ℝ := (((Fintype.card Z).choose k * k.factorial : ℕ) : ℝ)
    let ε : ℝ := (c_stab * c_H') / (2 * (K_bad + 1))
    have hε_pos : 0 < ε := by positivity
    obtain ⟨N_o, hN_o⟩ := eventually_atTop.mp (hlittleO.bound hε_pos)
    let N_base : ℕ := 2 * (k - 1) + N_HF + N_H + N_stab + N_o + (k - 1)
    let aut : ℕ := Nat.card (H' ≃g H')
    have haut_pos : (0 : ℝ) < (aut : ℝ) := by exact_mod_cast natCard_iso_self_pos H'
    let c_final : ℝ := (c_stab * c_H') / (2 * (aut : ℝ))
    have hc_final_pos : 0 < c_final := by positivity
    have hstab_tur : ∀ n : ℕ, N_base ≤ n → ∀ G : SimpleGraph (Fin n),
        F.Free G → ¬ G.Colorable (k - 1) →
        c_final * (n : ℝ) ^ (Nat.card Z - 1) ≤
          ((turanGraph n (k - 1)).copyCount H' : ℝ) - (G.copyCount H' : ℝ) := by
      intro n hn G hG_free hnotCol
      let Bad (φ : {φ : H' →g G // Function.Injective φ}) : Prop :=
        ∃ Q ∈ G.cliqueFinset k, Q ⊆ Finset.univ.image φ.1
      have hGood_le : Nat.card {φ : {φ : H' →g G // Function.Injective φ} // ¬ Bad φ} ≤
          Cext * (#(G.cliqueFinset (k - 1)) *
            (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H) := by
        calc Nat.card {φ : {φ : H' →g G // Function.Injective φ} // ¬ Bad φ}
            ≤ Cext * ∑ S : G.cliqueFinset (k - 1),
                (G.induce (S.1ᶜ : Set (Fin n))).labelledCopyCount H := hgood_le n G
          _ ≤ Cext * ∑ _S : G.cliqueFinset (k - 1),
                (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum fun S _ ↦
                induce_compl_labelledCopyCount_le_turan (by omega) hN_HF hG_free S)
          _ = Cext * (#(G.cliqueFinset (k - 1)) *
                (turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      have hH_lab_ge : c_H' * (n : ℝ) ^ m ≤
          ((turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H : ℝ) := by
        have hsub_ge : (n : ℝ) / 2 ≤ ((n - (k - 1) : ℕ) : ℝ) := by
          have hreal : (n : ℝ) ≤ 2 * ((n - (k - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ _)
          linarith
        have hpow_le : (n : ℝ) ^ m / (2 : ℝ) ^ m ≤ ((n - (k - 1) : ℕ) : ℝ) ^ m := by
          rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hsub_ge m
        have htur_m := hTur_H (n - (k - 1)) (by omega)
        have hautH : (1 : ℝ) ≤ (Nat.card (H ≃g H) : ℝ) := by
          exact_mod_cast natCard_iso_self_pos H
        have hmul_le : ((turanGraph (n - (k - 1)) (k - 1)).copyCount H : ℝ) ≤
            ((turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H : ℝ) := by
          rw [labelledCopyCount_eq_card_iso_mul_copyCount, Nat.cast_mul]
          exact le_mul_of_one_le_left (Nat.cast_nonneg _) hautH
        calc c_H' * (n : ℝ) ^ m = c_H * ((n : ℝ) ^ m / (2 : ℝ) ^ m) := by dsimp only [c_H']; ring
          _ ≤ c_H * ((n - (k - 1) : ℕ) : ℝ) ^ m := by gcongr
          _ ≤ ((turanGraph (n - (k - 1)) (k - 1)).copyCount H : ℝ) := htur_m
          _ ≤ ((turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H : ℝ) := hmul_le
      have hstab_cl := hstab n (by omega) G hG_free hnotCol
      rw [copyCount_top_fin, copyCount_top_fin] at hstab_cl
      have hZ_exp : Nat.card Z - 1 = (k - 2) + m := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]; dsimp only [m]; omega
      have hCextR : (1 : ℝ) ≤ (Cext : ℝ) := by exact_mod_cast hCext
      have hGood_gap : (c_stab * c_H') * (n : ℝ) ^ (Nat.card Z - 1) ≤
          ((turanGraph n (k - 1)).labelledCopyCount H' : ℝ) -
            (Nat.card {φ : {φ : H' →g G // Function.Injective φ} // ¬ Bad φ} : ℝ) := by
        have h1 : (Nat.card {φ : {φ : H' →g G // Function.Injective φ} // ¬ Bad φ} : ℝ) ≤
            (Cext : ℝ) * ((#(G.cliqueFinset (k - 1)) : ℝ) *
              ((turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H : ℝ)) := by
          exact_mod_cast hGood_le
        have h2 : ((turanGraph n (k - 1)).labelledCopyCount H' : ℝ) =
            (Cext : ℝ) * ((#((turanGraph n (k - 1)).cliqueFinset (k - 1)) : ℝ) *
              ((turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H : ℝ)) := by
          exact_mod_cast htur_eq n
        have hdiff_cl : c_stab * (n : ℝ) ^ (k - 2) ≤
            (#((turanGraph n (k - 1)).cliqueFinset (k - 1)) : ℝ) -
              (#(G.cliqueFinset (k - 1)) : ℝ) := by
          simpa [show (k - 1) - 1 = k - 2 by omega] using hstab_cl
        have hb_nn : 0 ≤ (#((turanGraph n (k - 1)).cliqueFinset (k - 1)) : ℝ) -
            (#(G.cliqueFinset (k - 1)) : ℝ) := by
          linarith [show 0 ≤ c_stab * (n : ℝ) ^ (k - 2) by positivity]
        calc (c_stab * c_H') * (n : ℝ) ^ (Nat.card Z - 1)
            = (c_stab * (n : ℝ) ^ (k - 2)) * (c_H' * (n : ℝ) ^ m) := by
                rw [hZ_exp, pow_add]; ring
          _ ≤ (#((turanGraph n (k - 1)).cliqueFinset (k - 1)) - #(G.cliqueFinset (k - 1)) : ℝ) *
                ((turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H : ℝ) :=
              mul_le_mul hdiff_cl hH_lab_ge (by positivity) hb_nn
          _ ≤ (Cext : ℝ) * ((#((turanGraph n (k - 1)).cliqueFinset (k - 1)) -
                #(G.cliqueFinset (k - 1)) : ℝ) *
                ((turanGraph (n - (k - 1)) (k - 1)).labelledCopyCount H : ℝ)) :=
              le_mul_of_one_le_left (mul_nonneg hb_nn (Nat.cast_nonneg _)) hCextR
          _ ≤ ((turanGraph n (k - 1)).labelledCopyCount H' : ℝ) -
                (Nat.card {φ : {φ : H' →g G // Function.Injective φ} // ¬ Bad φ} : ℝ) := by
              rw [h2]; linarith
      have hBad_bound : (Nat.card {φ : {φ : H' →g G // Function.Injective φ} // Bad φ} : ℝ) ≤
          ((c_stab * c_H') / 2) * (n : ℝ) ^ (Nat.card Z - 1) := by
        by_cases hkZ : k ≤ Fintype.card Z
        · have hkZ_exp : (k - 1) + (Fintype.card Z - k) = Nat.card Z - 1 := by
            rw [Nat.card_eq_fintype_card]; omega
          have hbad1 : (Nat.card {φ : {φ : H' →g G // Function.Injective φ} // Bad φ} : ℝ) ≤
              (#(G.cliqueFinset k) : ℝ) * (K_bad * (n : ℝ) ^ (Fintype.card Z - k)) := by
            have hb := bad_labelledCopyCount_le H' G k; rw [Fintype.card_fin] at hb
            have hbr : (Nat.card {φ : {φ : H' →g G // Function.Injective φ} // Bad φ} : ℝ) ≤
                (#(G.cliqueFinset k) : ℝ) *
                  ((((Fintype.card Z).choose k * k.factorial : ℕ) : ℝ) *
                    (n : ℝ) ^ (Fintype.card Z - k)) := by
              change Nat.card {φ : {φ : H' →g G // Function.Injective φ} // Bad φ} ≤ _ at hb
              exact_mod_cast hb
            simpa [K_bad] using hbr
          have hcl_o : (#(G.cliqueFinset k) : ℝ) ≤ ε * (n : ℝ) ^ (k - 1) := by
            have hcl_ex : #(G.cliqueFinset k) ≤
                generalizedExtremalNumber n (⊤ : SimpleGraph (Fin k)) F := by
              rw [← copyCount_top_fin]
              exact copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hG_free
            have ho_b := hN_o n (by omega)
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
              at ho_b
            exact (Nat.cast_le.mpr hcl_ex).trans ho_b
          have hεK : ε * K_bad ≤ (c_stab * c_H') / 2 := by
            have hpos : (0 : ℝ) < K_bad + 1 := by positivity
            calc ε * K_bad ≤ ε * (K_bad + 1) := by gcongr; linarith
              _ = (c_stab * c_H') / 2 := by dsimp only [ε]; field_simp [hpos.ne']
          calc (Nat.card {φ : {φ : H' →g G // Function.Injective φ} // Bad φ} : ℝ)
              ≤ (#(G.cliqueFinset k) : ℝ) * (K_bad * (n : ℝ) ^ (Fintype.card Z - k)) := hbad1
            _ ≤ (ε * (n : ℝ) ^ (k - 1)) * (K_bad * (n : ℝ) ^ (Fintype.card Z - k)) := by gcongr
            _ = (ε * K_bad) * (n : ℝ) ^ (Nat.card Z - 1) := by rw [← hkZ_exp, pow_add]; ring
            _ ≤ ((c_stab * c_H') / 2) * (n : ℝ) ^ (Nat.card Z - 1) := by gcongr
        · have hEmp : IsEmpty {φ : {φ : H' →g G // Function.Injective φ} // Bad φ} := ⟨fun x ↦ by
            obtain ⟨Q, hQ, hsub⟩ := x.2
            have h1 := (Finset.card_le_card hsub).trans
              (Finset.card_image_le.trans (by rw [Finset.card_univ]))
            rw [(mem_cliqueFinset_iff.mp hQ).card_eq] at h1
            dsimp only [Z] at hkZ; omega⟩
          rw [@Nat.card_of_isEmpty _ hEmp, Nat.cast_zero]; positivity
      have hsplit : (G.labelledCopyCount H' : ℝ) =
          (Nat.card {φ : {φ : H' →g G // Function.Injective φ} // ¬ Bad φ} : ℝ) +
            (Nat.card {φ : {φ : H' →g G // Function.Injective φ} // Bad φ} : ℝ) := by
        exact_mod_cast labelledCopyCount_eq_good_add_bad G H' Bad
      have hlab_gap : ((c_stab * c_H') / 2) * (n : ℝ) ^ (Nat.card Z - 1) ≤
          ((turanGraph n (k - 1)).labelledCopyCount H' : ℝ) - (G.labelledCopyCount H' : ℝ) := by
        linarith
      have hT_lab : ((turanGraph n (k - 1)).labelledCopyCount H' : ℝ) =
          (aut : ℝ) * ((turanGraph n (k - 1)).copyCount H' : ℝ) := by
        exact_mod_cast labelledCopyCount_eq_card_iso_mul_copyCount (turanGraph n (k - 1)) H'
      have hG_lab : (G.labelledCopyCount H' : ℝ) = (aut : ℝ) * (G.copyCount H' : ℝ) := by
        exact_mod_cast labelledCopyCount_eq_card_iso_mul_copyCount G H'
      rw [hT_lab, hG_lab, ← mul_sub] at hlab_gap
      calc c_final * (n : ℝ) ^ (Nat.card Z - 1)
          = (((c_stab * c_H') / 2) * (n : ℝ) ^ (Nat.card Z - 1)) / (aut : ℝ) := by
              dsimp only [c_final]; field_simp [haut_pos.ne']
        _ ≤ ((aut : ℝ) * (((turanGraph n (k - 1)).copyCount H' : ℝ) -
              (G.copyCount H' : ℝ))) / (aut : ℝ) :=
            div_le_div_of_nonneg_right hlab_gap haut_pos.le
        _ = ((turanGraph n (k - 1)).copyCount H' : ℝ) - (G.copyCount H' : ℝ) :=
            mul_div_cancel_left₀ _ haut_pos.ne'
    obtain ⟨N_k, hN_k⟩ := eventually_atTop.mp ((isKTuranGood_iff_of_two_le H' hk2).mp hkGood).2
    let N_ev : ℕ := N_base + N_k + 1
    have hev_ex : ∀ n : ℕ, N_ev ≤ n →
        generalizedExtremalNumber n H' F = (turanGraph n (k - 1)).copyCount H' := fun n hn ↦ by
      refine le_antisymm ?_
        (copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) (hT_free n))
      rw [generalizedExtremalNumber_le_iff]; intro G hG_free
      by_cases hcol : G.Colorable (k - 1)
      · have hG_cf : G.CliqueFree k := by
          rw [show k = k - 1 + 1 by omega]; exact hcol.cliqueFree (Nat.lt_succ_self (k - 1))
        have h1 := copyCount_le_generalizedExtremalNumber (Fintype.card_fin n)
          (cliqueFree_iff_free_top_fin.mp hG_cf) (H := H')
        rwa [hN_k n (by omega)] at h1
      · have hgap := hstab_tur n (by omega) G hG_free hcol
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hc_pos : 0 < c_final * (n : ℝ) ^ (Nat.card Z - 1) := by positivity
        have hlt : (G.copyCount H' : ℝ) < ((turanGraph n (k - 1)).copyCount H' : ℝ) := by linarith
        exact (Nat.cast_lt (α := ℝ)).mp hlt |>.le
    exact ⟨(isFTuranGood_iff_of_chromaticNumber_eq hχ_sub).mpr
      ⟨hH'_free, eventually_atTop.mpr ⟨N_ev, hev_ex⟩⟩,
      c_final, hc_final_pos, N_ev, fun n hn G hG_free hnotCol ↦ by
        rw [hev_ex n hn]; exact hstab_tur n (by omega) G hG_free hnotCol⟩

end Helpers

/-! ### 2. Repaired Clique-Extension Theorem and Counterexample (`Theorem \ref{turgood}`) -/

/-- Counterexample to the literal statement of `Theorem \ref{turgood}` (`main.tex:182-186`)
when `H'` is not assumed `K_k`-free: joining both vertices of `H = K_2` to both vertices of
`K_2` gives `K_4`, which is not `K_3`-free and hence not `3`-Turán-good. -/
theorem turgood_literal_counterexample :
    IsKTuranGood (⊤ : SimpleGraph (Fin 2)) 3 ∧
      IsCliqueExtensionSupport (⊤ : SimpleGraph (Fin 2)) (fun _ _ : Fin 2 ↦ True) Set.univ ∧
      ¬ IsKTuranGood
        (cliqueExtension (⊤ : SimpleGraph (Fin 2)) (fun _ _ : Fin 2 ↦ True)) 3 := by
  refine ⟨isKTuranGood_top_fin_two (by omega),
    (isCliqueExtensionSupport_iff _ _ _).mpr ⟨fun _ _ _ _ h ↦ h, fun _ _ _ ↦ trivial⟩, ?_⟩
  intro hgood
  refine hgood.free ⟨⟨⟨![Sum.inl 0, Sum.inl 1, Sum.inr 0], fun {a b} hab ↦ ?_⟩, ?_⟩⟩
  · fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · intro a b hEq; fin_cases a <;> fin_cases b <;> simp_all

/-- Repaired `Theorem \ref{turgood}` (`main.tex:182-186`, Gerbner–Palmer): extending a
`k`-Turán-good graph `H` by a disjoint `K_{k-1}` joined to a clique `X` of `H` yields a
`k`-Turán-good graph `cliqueExtension H E` whenever the result is `K_k`-free. -/
theorem isKTuranGood_cliqueExtension {W : Type*} [Finite W] {H : SimpleGraph W} {k : ℕ}
    (hgood : IsKTuranGood H k) {E : W → Fin (k - 1) → Prop} {X : Set W}
    (hsup : IsCliqueExtensionSupport H E X)
    (hfree : (⊤ : SimpleGraph (Fin k)).Free (cliqueExtension H E)) :
    IsKTuranGood (cliqueExtension H E) k := by
  have := Fintype.ofFinite W; classical
  have hk2 : 2 ≤ k := two_le_of_isKTuranGood hgood
  have hH_col : H.Colorable (k - 1) := colorable_of_isKTuranGood hk2 hgood
  have hsup' := (isCliqueExtensionSupport_iff H E X).mp hsup
  let Xf : Finset W := X.toFinset
  have hXf_cl : H.IsClique (Xf : Set W) := by simpa [Xf] using hsup'.1
  have hE_dom : ∀ w i, E w i → w ∈ Xf := fun w i hw ↦ Set.mem_toFinset.mpr (hsup'.2 w i hw)
  have hcardX : Fintype.card Xf ≤ Fintype.card (Fin (k - 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact hXf_cl.card_le_of_colorable hH_col
  let τ₀ : Xf ↪ Fin (k - 1) := (Function.Embedding.nonempty_of_card_le hcardX).some
  exact isKTuranGood_cliqueExtension_core hk2 hgood hfree _
    (fun n G _ ↦ card_no_clique_cliqueExtension_le H hE_dom hXf_cl τ₀ G)
    (fun n ↦ labelledCopyCount_cliqueExtension_turanGraph hk2 H hE_dom hXf_cl τ₀ n)

/-! ### 3. Ordered Clique Extensions (`Proposition \ref{newturgoo}`) -/

/-- `Proposition \ref{newturgoo}` (`main.tex:194-196, 254-268`): if `H` is `k`-Turán-good
with a unique proper `(k - 1)`-coloring and `E` is an ordered `(k - 1)`-clique extension, then
`cliqueExtension H E` is `k`-Turán-good. -/
theorem isKTuranGood_orderedCliqueExtension {W : Type*} [Finite W] {H : SimpleGraph W} {k : ℕ}
    (hgood : IsKTuranGood H k) (huniq : HasUniqueProperColoring H (k - 1))
    {E : W → Fin (k - 1) → Prop} (hord : IsOrderedCliqueExtension H E) :
    IsKTuranGood (cliqueExtension H E) k := by
  have := Fintype.ofFinite W; classical
  have hk2 : 2 ≤ k := two_le_of_isKTuranGood hgood
  have hfree : (⊤ : SimpleGraph (Fin k)).Free (cliqueExtension H E) :=
    cliqueFree_iff_free_top_fin.mp (hord.colorable.cliqueFree (by omega))
  exact isKTuranGood_cliqueExtension_core hk2 hgood hfree 1
    (fun n G _ ↦ card_no_clique_orderedCliqueExtension_le H hord G)
    (fun n ↦ labelledCopyCount_orderedCliqueExtension_turanGraph hk2 H huniq hord n)

/-! ### 4. Edge-Critical Stability and `Theorem \ref{turgoodcrit}` -/

/-- `Lemma \ref{stabi}` (`main.tex:203-204`, Gerbner): if `F` is `k`-chromatic and
edge-critical (`3 ≤ k`) and `2 ≤ r < k`, then every `F`-free graph `G` on `Fin n` that is not
`(k - 1)`-colorable has `ex(n, K_r, F) - N(K_r, G) = Ω(n ^ (r - 1))`. -/
theorem exists_copyCount_top_sub_ge_of_isEdgeCritical_paper {U : Type*} [Finite U]
    (F : SimpleGraph U) (hcrit : F.IsEdgeCritical) {k r : ℕ}
    (hk : 3 ≤ k) (hχ : F.chromaticNumber = (k : ℕ)) (hr2 : 2 ≤ r) (hrk : r < k) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ (G : SimpleGraph (Fin n)),
      F.Free G → ¬ G.Colorable (k - 1) →
        c * (n : ℝ) ^ (r - 1) ≤
          (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin r)) F : ℝ) -
            (G.copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) := by
  classical
  have hℓ : 2 ≤ k - 1 := by omega
  have hrℓ : r ≤ k - 1 := by omega
  have hχ' : F.chromaticNumber = ((k - 1) + 1 : ℕ) := by
    rw [Nat.sub_add_cancel (by omega)]; exact hχ
  obtain ⟨c, hc_pos, N₁, hstab⟩ :=
    SimpleGraph.exists_copyCount_top_sub_ge_of_isEdgeCritical F hcrit hℓ hχ' hr2 hrℓ
  obtain ⟨N₂, hMaQiu⟩ := eventually_atTop.mp
    (SimpleGraph.eventually_generalizedExtremalNumber_top_of_isEdgeCritical
      F hcrit hℓ hχ' (by omega : 1 ≤ r) hrℓ)
  refine ⟨c, hc_pos, max N₁ N₂, fun n hn G hG_free hnotCol ↦ ?_⟩
  rw [hMaQiu n ((le_max_right _ _).trans hn)]
  exact hstab n ((le_max_left _ _).trans hn) G hG_free hnotCol

/-- Counterexample to the literal statement of `Theorem \ref{turgoodcrit}` (`main.tex:208-213`)
when `H'` is not assumed `K_k`-free: with `k = 3`, `F = C_5`, `H = K_2`, `X = Set.univ`, and
`E = fun _ _ ↦ True`, `H' ≃g K_4` is not `2`-colorable (so `N(H', T_2(n)) = 0`) whereas
`K_4` padded to `n ≥ 4` vertices is `C_5`-free and contains `H'`. -/
theorem turgoodcrit_literal_counterexample :
    (cycleGraph 5).chromaticNumber = 3 ∧
      (cycleGraph 5).IsEdgeCritical ∧
      ((fun n : ℕ ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3))
        (cycleGraph 5) : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
      IsFTuranGood (⊤ : SimpleGraph (Fin 2)) (cycleGraph 5) ∧
      IsKTuranGood (⊤ : SimpleGraph (Fin 2)) 3 ∧
      IsCliqueExtensionSupport (⊤ : SimpleGraph (Fin 2)) (fun _ _ : Fin 2 ↦ True) Set.univ ∧
      ¬ IsFTuranGood
        (cliqueExtension (⊤ : SimpleGraph (Fin 2)) (fun _ _ : Fin 2 ↦ True))
        (cycleGraph 5) := by
  obtain ⟨hχ, hcrit, hK2⟩ := cycleGraph_five_edgeCritical_clique_witness
  have hHF : IsFTuranGood (⊤ : SimpleGraph (Fin 2)) (cycleGraph 5) :=
    (isFTuranGood_iff _ _).mpr ⟨free_of_chromaticNumber_eq_of_colorable
      (by simpa using hχ) (colorable_of_fintype _), hK2⟩
  refine ⟨hχ, hcrit,
    isLittleO_generalizedExtremalNumber_top_fin_three_cycleGraph_odd (ℓ := 2) (by omega),
    hHF, isKTuranGood_top_fin_two (by omega),
    (isCliqueExtensionSupport_iff _ _ _).mpr ⟨fun _ _ _ _ h ↦ h, fun _ _ _ ↦ trivial⟩, ?_⟩
  let H' := cliqueExtension (⊤ : SimpleGraph (Fin 2)) (fun _ _ : Fin 2 ↦ True)
  intro hgood
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((isFTuranGood_iff_of_chromaticNumber_eq
      (show (cycleGraph 5).chromaticNumber = (2 + 1 : ℕ) by simpa using hχ)).mp hgood).2
  let n : ℕ := max N₀ 4
  have hn4 : 4 ≤ n := le_max_right _ _
  have hH'_iso : H' ≃g (⊤ : SimpleGraph (Fin 4)) :=
    { toEquiv := finSumFinEquiv
      map_rel_iff' := by rintro (a | a) (b | b) <;> simp [H', Fin.ext_iff] }
  have hC5_free_K4 : (cycleGraph 5).Free (⊤ : SimpleGraph (Fin 4)) := by
    rintro ⟨f⟩; have hle := Fintype.card_le_of_injective f f.injective; simp at hle
  have hC5_noIso : ∀ u : Fin 5, ∃ v : Fin 5, (cycleGraph 5).Adj u v := fun u ↦ by
    fin_cases u
    exacts [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩]
  let G := padGraph (⊤ : SimpleGraph (Fin 4)) n (by simpa using hn4)
  have hG_free : (cycleGraph 5).Free G := free_padGraph_of_free hC5_noIso hC5_free_K4 n _
  have hG_pos : 1 ≤ G.copyCount H' := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, copyCount_eq_zero]
    have hpad := (isContained_padGraph (⊤ : SimpleGraph (Fin 4)) n (by simpa using hn4)).some
    exact fun h ↦ h ⟨hpad.comp hH'_iso.toCopy⟩
  have hT_zero : (turanGraph n 2).copyCount H' = 0 := by
    rw [copyCount_eq_zero]; rintro ⟨f⟩
    have hhom := f.toHom.comp hH'_iso.symm.toHom
    have hle := ((Colorable.turanGraph n 2).of_hom hhom).chromaticNumber_le
    rw [chromaticNumber_top, Fintype.card_fin] at hle; exact absurd hle (by decide)
  have hle := copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hG_free (H := H')
  rw [hN₀ n (le_max_left _ _), hT_zero] at hle; omega

/-- Repaired `Theorem \ref{turgoodcrit}` (`main.tex:208-213, 280-300`): if `F` is `k`-chromatic
and edge-critical with `ex(n, K_k, F) = o(n ^ (k - 1))`, `H` is both `F`-Turán-good and
`k`-Turán-good, `IsCliqueExtensionSupport H E X`, and `cliqueExtension H E` is `K_k`-free, then
`cliqueExtension H E` is `F`-Turán-good with `Ω(n ^ (|V(H')| - 1))` copy-count stability. -/
theorem isFTuranGood_cliqueExtension_of_isEdgeCritical
    {U : Type*} [Finite U] {F : SimpleGraph U} {k : ℕ}
    (hχ : F.chromaticNumber = (k : ℕ)) (hcrit : F.IsEdgeCritical)
    (hlittleO : (fun n : ℕ ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin k)) F : ℝ))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (k - 1))
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hHF : IsFTuranGood H F) (hHk : IsKTuranGood H k)
    {E : W → Fin (k - 1) → Prop} {X : Set W}
    (hsup : IsCliqueExtensionSupport H E X)
    (hfree : (⊤ : SimpleGraph (Fin k)).Free (cliqueExtension H E)) :
    IsFTuranGood (cliqueExtension H E) F ∧
      ∃ c > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ G : SimpleGraph (Fin n),
        F.Free G → ¬ G.Colorable (k - 1) →
          c * (n : ℝ) ^ (Nat.card (W ⊕ Fin (k - 1)) - 1) ≤
            (generalizedExtremalNumber n (cliqueExtension H E) F : ℝ) -
              (G.copyCount (cliqueExtension H E) : ℝ) := by
  have := Fintype.ofFinite U; have := Fintype.ofFinite W; classical
  have hk2 : 2 ≤ k := two_le_of_isKTuranGood hHk
  have hH_col : H.Colorable (k - 1) := colorable_of_isKTuranGood hk2 hHk
  have hH'_col : (cliqueExtension H E).Colorable (k - 1) :=
    cliqueExtension_colorable_of_free hH_col hsup hfree
  have hkGood : IsKTuranGood (cliqueExtension H E) k := isKTuranGood_cliqueExtension hHk hsup hfree
  have hsup' := (isCliqueExtensionSupport_iff H E X).mp hsup
  let Xf : Finset W := X.toFinset
  have hXf_cl : H.IsClique (Xf : Set W) := by simpa [Xf] using hsup'.1
  have hE_dom : ∀ w i, E w i → w ∈ Xf := fun w i hw ↦ Set.mem_toFinset.mpr (hsup'.2 w i hw)
  have hcardX : Fintype.card Xf ≤ Fintype.card (Fin (k - 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact hXf_cl.card_le_of_colorable hH_col
  let τ₀ : Xf ↪ Fin (k - 1) := (Function.Embedding.nonempty_of_card_le hcardX).some
  let C' := hH'_col.some
  let τ' : Xf ↪ Fin (k - 1) := ⟨fun x ↦ C' (.inl x.1), fun x₁ x₂ hEq ↦ by
    by_contra hne
    exact C'.valid ((cliqueExtension_adj_inl_inl H E _ _).mpr
      (hXf_cl x₁.2 x₂.2 (fun h ↦ hne (Subtype.ext h)))) hEq⟩
  let σ' : Fin (k - 1) ≃ Fin (k - 1) := Equiv.ofBijective (fun i ↦ C' (.inr i))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hEq ↦ by
      by_contra hne; exact C'.valid ((cliqueExtension_adj_inr_inr H E i j).mpr hne) hEq, rfl⟩)
  have hCext_pos : 1 ≤ Nat.card {σ : Fin (k - 1) ≃ Fin (k - 1) //
      ∀ x i, E x.1 i → σ i ≠ τ₀ x} := by
    rw [← card_valid_perm_eq_of_inj rfl τ' τ₀ (fun x i ↦ E x.1 i)]
    exact @Nat.card_pos _ ⟨⟨σ', fun x i hEx hEq ↦
      C'.valid ((cliqueExtension_adj_inr_inl H E i x.1).mpr hEx) hEq⟩⟩ (Finite.of_fintype _)
  exact isFTuranGood_cliqueExtension_core hχ hcrit hlittleO hHF hHk hH'_col hkGood _ hCext_pos
    (fun n G _ ↦ card_no_clique_cliqueExtension_le H hE_dom hXf_cl τ₀ G)
    (fun n ↦ labelledCopyCount_cliqueExtension_turanGraph hk2 H hE_dom hXf_cl τ₀ n)

/-- `Proposition \ref{newturgoocrit}` (`main.tex:215-217, 305-316`): ordered clique-extension
analogue of `Theorem \ref{turgoodcrit}` for graphs `H` with a unique proper
`(k - 1)`-coloring. -/
theorem isFTuranGood_orderedCliqueExtension_of_isEdgeCritical
    {U : Type*} [Finite U] {F : SimpleGraph U} {k : ℕ}
    (hχ : F.chromaticNumber = (k : ℕ)) (hcrit : F.IsEdgeCritical)
    (hlittleO : (fun n : ℕ ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin k)) F : ℝ))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (k - 1))
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hHF : IsFTuranGood H F) (hHk : IsKTuranGood H k)
    (huniq : HasUniqueProperColoring H (k - 1))
    {E : W → Fin (k - 1) → Prop} (hord : IsOrderedCliqueExtension H E) :
    IsFTuranGood (cliqueExtension H E) F ∧
      ∃ c > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ G : SimpleGraph (Fin n),
        F.Free G → ¬ G.Colorable (k - 1) →
          c * (n : ℝ) ^ (Nat.card (W ⊕ Fin (k - 1)) - 1) ≤
            (generalizedExtremalNumber n (cliqueExtension H E) F : ℝ) -
              (G.copyCount (cliqueExtension H E) : ℝ) := by
  have := Fintype.ofFinite U; have := Fintype.ofFinite W; classical
  have hk2 : 2 ≤ k := two_le_of_isKTuranGood hHk
  exact isFTuranGood_cliqueExtension_core hχ hcrit hlittleO hHF hHk hord.colorable
    (isKTuranGood_orderedCliqueExtension hHk huniq hord) 1 le_rfl
    (fun n G _ ↦ card_no_clique_orderedCliqueExtension_le H hord G)
    (fun n ↦ labelledCopyCount_orderedCliqueExtension_turanGraph hk2 H huniq hord n)

end Papers.arxiv_2012_12646
