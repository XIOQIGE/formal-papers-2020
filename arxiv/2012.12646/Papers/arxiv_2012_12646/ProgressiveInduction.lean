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
public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphRemovalTuran

import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Progressive Induction and Gerbner–Palmer Reduction (`arXiv:2012.12646`, Section 3)

Formalizes the progressive induction lemma and Gerbner–Palmer reduction from Section 3 of Dániel
Gerbner, "On Turán-good graphs" (`arXiv:2012.12646`), on canonical `Mathlib` and `PaperLib`
`SimpleGraph` carriers using standard Lean axioms:

1. `progin_literal_counterexample`: counterexample to the literal progressive induction lemma when
   the hereditary deletion bound on `𝒢` is omitted (`H = K_2`, `F = K_3`, `𝒢_n = {K_{1, n-1}}`).
2. `progressive_induction`: repaired `Lemma \ref{progin}` incorporating the hereditary deletion
   condition on `𝒢`.
3. `exists_isLittleO_generalizedExtremalNumber_le_top_paper`: `Theorem \ref{gepa}` (Gerbner–Palmer
   copy-count reduction).
-/

public section

namespace Papers.arxiv_2012_12646

open Filter Finset SimpleGraph
open scoped Asymptotics

/-! ### 1. Counterexample to Literal Progressive Induction and Repaired Lemma -/

private lemma copyCountIntersecting_top_fin_two_singleton
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    copyCountIntersecting (⊤ : SimpleGraph (Fin 2)) G {v} = G.degree v := by
  classical
  have hsplit := copyCount_eq_copyCountIntersecting_add_induce
    (⊤ : SimpleGraph (Fin 2)) G ({v} : Finset V)
  let e : G.induce (({v} : Finset V) : Set V)ᶜ ≃g G.induce ({v}ᶜ : Set V) :=
    ⟨⟨fun x ↦ ⟨x.1, fun h ↦ x.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))⟩,
      fun x ↦ ⟨x.1, fun h ↦ x.2 (Finset.mem_singleton.mp (Finset.mem_coe.mp h))⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hInd : (G.induce (({v} : Finset V) : Set V)ᶜ).copyCount (⊤ : SimpleGraph (Fin 2)) =
      #G.edgeFinset - G.degree v := by
    rw [copyCount_iso_congr e .refl, copyCount_top_fin_two,
      G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v]
  have hdeg : G.degree v ≤ #G.edgeFinset := by
    rw [← G.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (G.incidenceFinset_subset v)
  rw [copyCount_top_fin_two, hInd] at hsplit; omega

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  let e : {x : α // x ≠ a} ≃ (Finset.univ.erase a : Finset α) :=
    ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
     fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

private lemma copyCountIntersecting_completeBipartiteGraph_one_inl_zero (m : ℕ) :
    copyCountIntersecting (⊤ : SimpleGraph (Fin 2))
      (completeBipartiteGraph (Fin 1) (Fin m)) {.inl 0} = m := by
  classical
  rw [copyCountIntersecting_top_fin_two_singleton, ← card_neighborFinset_eq_degree]
  have hset : (completeBipartiteGraph (Fin 1) (Fin m)).neighborFinset (.inl 0) =
      Finset.univ.image Sum.inr := by
    ext x; rcases x with i | j <;> simp [completeBipartiteGraph_adj]
  rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
    Fintype.card_fin]

private lemma copyCount_top_fin_two_completeBipartiteGraph_one (m : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin m)).copyCount (⊤ : SimpleGraph (Fin 2)) = m := by
  classical
  rw [copyCount_top_fin_two]
  let f : Fin m → Sym2 (Fin 1 ⊕ Fin m) := fun j ↦ s(.inl 0, .inr j)
  have hset : (completeBipartiteGraph (Fin 1) (Fin m)).edgeFinset = Finset.univ.image f := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, completeBipartiteGraph_adj, Finset.mem_image,
      Finset.mem_univ, true_and, f, Sym2.eq_iff]
    rcases u with i | j <;> rcases v with i' | j'
    · simp
    · fin_cases i; exact ⟨fun _ ↦ ⟨j', Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩
    · fin_cases i'; exact ⟨fun _ ↦ ⟨j, Or.inr ⟨rfl, rfl⟩⟩, fun _ ↦ Or.inr ⟨rfl, rfl⟩⟩
    · simp
  have hfinj : Function.Injective f := fun j₁ j₂ h ↦ by
    simp only [f, Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inr.inj h2
    · exact absurd h1 (by simp)
  rw [hset, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private lemma degree_turanGraph_two_le' (n : ℕ) (v : Fin n) :
    (turanGraph n 2).degree v ≤ (n + 1) / 2 := by
  classical
  let samePar : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ w.val % 2 = v.val % 2
  have hdisj : Disjoint ((turanGraph n 2).neighborFinset v) samePar :=
    Finset.disjoint_left.mpr fun w hw hm ↦ by
      rw [mem_neighborFinset, turanGraph_adj] at hw
      exact hw (Finset.mem_filter.mp hm).2.symm
  have hle_n : ((turanGraph n 2).neighborFinset v).card + samePar.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hsame_ge : n / 2 ≤ samePar.card := by
    calc n / 2 = (Finset.univ : Finset (Fin (n / 2))).card := (Fintype.card_fin (n / 2)).symm
      _ ≤ samePar.card := Finset.card_le_card_of_injOn
          (fun j ↦ ⟨2 * j.val + v.val % 2, by omega⟩)
          (fun j _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp; have := Nat.mod_lt v.val (by omega : 0 < 2); omega⟩))
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  rw [← card_neighborFinset_eq_degree]; omega

private def starGraphOnFin (n : ℕ) (v : Fin n) : SimpleGraph (Fin n) where
  Adj x y := (x = v ∧ y ≠ v) ∨ (y = v ∧ x ≠ v)
  symm := ⟨by rintro x y (h | h); exacts [Or.inr h, Or.inl h]⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

private noncomputable def starGraphOnFinIso {n : ℕ} (v : Fin n) :
    starGraphOnFin n v ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1)) := by
  classical
  have hcard : Fintype.card {x : Fin n // x ≠ v} = n - 1 := by
    rw [card_subtype_ne v, Fintype.card_fin]
  let eRem : {x : Fin n // x ≠ v} ≃ Fin (n - 1) := Fintype.equivOfCardEq (by simp [hcard])
  refine
    { toFun := fun x ↦ if hx : x = v then .inl 0 else .inr (eRem ⟨x, hx⟩)
      invFun := Sum.elim (fun _ ↦ v) (fun j ↦ (eRem.symm j).1)
      left_inv := fun x ↦ by by_cases hx : x = v <;> simp [hx]
      right_inv := by
        rintro (i | j)
        · fin_cases i; simp
        · simp [(eRem.symm j).2]
      map_rel_iff' := fun {x y} ↦ by
        change (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj
          (if hx : x = v then Sum.inl 0 else Sum.inr (eRem ⟨x, hx⟩))
          (if hy : y = v then Sum.inl 0 else Sum.inr (eRem ⟨y, hy⟩)) ↔ _
        by_cases hx : x = v <;> by_cases hy : y = v <;>
          simp [hx, hy, starGraphOnFin, completeBipartiteGraph] }

/-- Counterexample showing that the literal progressive induction statement fails when the
hereditary deletion condition on `𝒢` is omitted: take `H = K_2`, `F = K_3`, `n₀ = 4`, and
`𝒢_n` consisting of stars `K_{1, n-1}` (`n ≥ 1`). -/
theorem progin_literal_counterexample :
    let H : SimpleGraph (Fin 2) := ⊤
    let F : SimpleGraph (Fin 3) := ⊤
    let 𝒢 : (n : ℕ) → SimpleGraph (Fin n) → Prop := fun n G ↦
      if n = 0 then True else Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1)))
    (∀ n : ℕ, ∃ G : SimpleGraph (Fin n), 𝒢 n G) ∧
    (∀ n : ℕ, ∀ G : SimpleGraph (Fin n), 𝒢 n G → F.Free G) ∧
    (∀ n : ℕ, ∀ G₁ G₂ : SimpleGraph (Fin n), 𝒢 n G₁ → 𝒢 n G₂ →
      G₁.copyCount H = G₂.copyCount H) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ G : SimpleGraph (Fin n), IsExtremalGraph G H F →
      ∀ v : Fin n, ∃ (S : Finset (Fin n)) (G₀ : SimpleGraph (Fin n)) (S₀ : Finset (Fin n)),
        S = {v} ∧ 𝒢 n G₀ ∧ 1 ≤ S.card ∧ S.card ≤ n / 2 ∧ S₀.card = S.card ∧
        copyCountIntersecting H G S <
          copyCountIntersecting H (completeBipartiteGraph (Fin 1) (Fin (n - 1))) {.inl 0} ∧
        copyCountIntersecting H G S < copyCountIntersecting H G₀ S₀ ∧
        (copyCountIntersecting H G S = copyCountIntersecting H G₀ S₀ → 𝒢 n G) ∧
        (completeBipartiteGraph (Fin 1) (Fin (n - 1))).copyCount H <
          generalizedExtremalNumber n H F ∧
        G₀.copyCount H < generalizedExtremalNumber n H F) := by
  classical
  intro H F 𝒢
  have hK3_free_star : ∀ m : ℕ, F.Free (completeBipartiteGraph (Fin 1) (Fin m)) := fun m ↦
    free_of_chromaticNumber_eq_of_colorable (k := 2) (by simp [F, chromaticNumber_top])
      ⟨Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))) fun {u v} h ↦ by
        rcases u with _ | _ <;> rcases v with _ | _ <;> simp_all⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨⊥, trivial⟩
    · refine ⟨starGraphOnFin n ⟨0, hn⟩, ?_⟩
      dsimp only [𝒢]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']
      exact ⟨starGraphOnFinIso ⟨0, hn⟩⟩
  · intro n G hG; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun ⟨f⟩ ↦ Fin.elim0 (f 0)
    · simp only [𝒢, hn.ne', ↓reduceIte] at hG
      exact (free_congr .refl hG.some.symm).mp (hK3_free_star (n - 1))
  · intro n G₁ G₂ hG₁ hG₂; rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Subsingleton.elim G₁ G₂]
    · simp only [𝒢, hn.ne', ↓reduceIte] at hG₁ hG₂
      exact (copyCount_iso_congr hG₁.some .refl).trans (copyCount_iso_congr hG₂.some .refl).symm
  · intro n hn G hG v
    let G₀ : SimpleGraph (Fin n) := starGraphOnFin n v
    let e₀ : G₀ ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1)) := starGraphOnFinIso v
    have he₀_v : e₀ v = .inl 0 := by change (if hv : v = v then Sum.inl 0 else _) = .inl 0; simp
    have hG₀_mem : 𝒢 n G₀ := by
      dsimp only [𝒢]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; exact ⟨e₀⟩
    have hG_iso : Nonempty (G ≃g turanGraph n 2) := by
      have hcnt : #G.edgeFinset = extremalNumber n (⊤ : SimpleGraph (Fin 3)) := by
        simpa [H, F, Fintype.card_fin, generalizedExtremalNumber_top_fin_two_eq_extremalNumber,
          copyCount_top_fin_two] using hG.copyCount_eq
      have htmp := (card_edgeFinset_eq_extremalNumber_top_iff_nonempty_iso_turanGraph
        (V := Fin n) (α := Fin 3) (G := G)).mp ⟨hG.free, by simpa [Fintype.card_fin] using hcnt⟩
      rwa [Fintype.card_fin] at htmp
    obtain ⟨eG⟩ := hG_iso
    have hcnt_G : copyCountIntersecting H G {v} ≤ (n + 1) / 2 := by
      rw [copyCountIntersecting_iso_congr (H₁ := H) (H₂ := H) .refl eG (S₁ := {v}) (S₂ := {eG v})
        (fun x ↦ by simp [eG.injective.eq_iff]), copyCountIntersecting_top_fin_two_singleton]
      exact degree_turanGraph_two_le' n (eG v)
    have hcnt_star : copyCountIntersecting H (completeBipartiteGraph (Fin 1) (Fin (n - 1)))
        {.inl 0} = n - 1 := copyCountIntersecting_completeBipartiteGraph_one_inl_zero (n - 1)
    have hcnt_G₀ : copyCountIntersecting H G₀ {v} = n - 1 := by
      rw [copyCountIntersecting_iso_congr (H₁ := H) (H₂ := H) .refl e₀ (S₁ := {v}) (S₂ := {.inl 0})
        (fun x ↦ by simp only [Finset.mem_singleton]
                    exact ⟨fun h ↦ h ▸ he₀_v, fun h ↦ e₀.injective (h.trans he₀_v.symm)⟩),
        hcnt_star]
    have hstar_copy : (completeBipartiteGraph (Fin 1) (Fin (n - 1))).copyCount H = n - 1 :=
      copyCount_top_fin_two_completeBipartiteGraph_one (n - 1)
    have hex_val : generalizedExtremalNumber n H F = n ^ 2 / 4 := by
      rw [generalizedExtremalNumber_top_fin_two_eq_extremalNumber, extremalNumber_top,
        Fintype.card_fin, show (3 - 1 : ℕ) = 2 from rfl, ← turanNumber_two]
    have hgt_ex : n - 1 < n ^ 2 / 4 := by
      have hdiv := Nat.div_le_div_right (by nlinarith : 4 * n ≤ n ^ 2) (c := 4)
      rw [Nat.mul_div_cancel_left n (by omega)] at hdiv; omega
    refine ⟨{v}, G₀, {v}, rfl, hG₀_mem, by simp, by simp; omega, rfl, by omega, by omega,
      fun heq ↦ by omega, ?_, ?_⟩
    · rw [hstar_copy, hex_val]; exact hgt_ex
    · rw [copyCount_iso_congr e₀ .refl, hstar_copy, hex_val]; exact hgt_ex

private lemma free_induce {W V : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    (hG : F.Free G) (S : Set V) : F.Free (G.induce S) :=
  fun ⟨f⟩ ↦ hG ⟨(Embedding.induce S).toCopy.comp f⟩

/-- Repaired progressive induction lemma: if every extremal `(H, F)`-graph `G` not in `𝒢_n` has
a bounded deletion witness `S` (`1 ≤ |S| ≤ n / 2`) matching a witness `S₀` in some `G₀ ∈ 𝒢_n`
with strictly smaller intersecting copy count and hereditary copy count bound
`N(H, G') ≤ N(H, G₀[S₀ᶜ])`, then for all sufficiently large `n`, `ex(n, H, F) = N(H, G₀)` for
every `G₀ ∈ 𝒢_n` and every extremal graph belongs to `𝒢_n`. -/
theorem progressive_induction
    {W U : Type*} (H : SimpleGraph W) (F : SimpleGraph U)
    (𝒢 : (n : ℕ) → SimpleGraph (Fin n) → Prop) (n₀ : ℕ)
    (h𝒢_nonempty : ∀ n : ℕ, ∃ G : SimpleGraph (Fin n), 𝒢 n G)
    (h𝒢_free : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), 𝒢 n G → F.Free G)
    (h𝒢_const : ∀ n : ℕ, ∀ G₁ G₂ : SimpleGraph (Fin n), 𝒢 n G₁ → 𝒢 n G₂ →
      G₁.copyCount H = G₂.copyCount H)
    (hstep : ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n), IsExtremalGraph G H F →
      ∃ (S : Finset (Fin n)) (G₀ : SimpleGraph (Fin n)) (S₀ : Finset (Fin n)),
        𝒢 n G₀ ∧ 1 ≤ S.card ∧ S.card ≤ n / 2 ∧
        copyCountIntersecting H G S ≤ copyCountIntersecting H G₀ S₀ ∧
        (copyCountIntersecting H G S = copyCountIntersecting H G₀ S₀ → 𝒢 n G) ∧
        ∃ G' : SimpleGraph (Fin (n - S.card)), 𝒢 (n - S.card) G' ∧
          G'.copyCount H ≤ (G₀.induce (S₀ : Set (Fin n))ᶜ).copyCount H) :
    ∀ᶠ n in atTop,
      (∀ G₀ : SimpleGraph (Fin n), 𝒢 n G₀ →
        generalizedExtremalNumber n H F = G₀.copyCount H) ∧
      (∀ G : SimpleGraph (Fin n), IsExtremalGraph G H F → 𝒢 n G) := by
  classical
  let M : ℕ → ℕ := fun n ↦ (h𝒢_nonempty n).choose.copyCount H
  have hM_eq : ∀ n (G₀ : SimpleGraph (Fin n)), 𝒢 n G₀ → G₀.copyCount H = M n :=
    fun n G₀ hG₀ ↦ h𝒢_const n G₀ _ hG₀ (h𝒢_nonempty n).choose_spec
  have hex_ext : ∀ n : ℕ, ∃ G : SimpleGraph (Fin n), IsExtremalGraph G H F := fun n ↦ by
    obtain ⟨G, hGf, hGc⟩ := exists_free_copyCount_eq_generalizedExtremalNumber (n := n) (H := H)
      ⟨(h𝒢_nonempty n).choose, h𝒢_free n _ (h𝒢_nonempty n).choose_spec⟩
    exact ⟨G, (isExtremalGraph_iff G H F).mpr ⟨hGf, by simpa [Fintype.card_fin] using hGc⟩⟩
  have hM_le : ∀ n, M n ≤ generalizedExtremalNumber n H F := fun n ↦ by
    obtain ⟨G₀, hG₀⟩ := h𝒢_nonempty n
    have hle := copyCount_le_generalizedExtremalNumber (H := H) (Fintype.card_fin n)
      (h𝒢_free n G₀ hG₀)
    rwa [hM_eq n G₀ hG₀] at hle
  let Δ : ℕ → ℕ := fun n ↦ generalizedExtremalNumber n H F - M n
  have hΔ_eq : ∀ n, generalizedExtremalNumber n H F = M n + Δ n := fun n ↦ by
    have := hM_le n; dsimp only [Δ]; omega
  have hStepΔ : ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n), IsExtremalGraph G H F →
      ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ n / 2 ∧
        Δ n ≤ Δ (n - S.card) ∧ (¬ 𝒢 n G → Δ n + 1 ≤ Δ (n - S.card)) := by
    intro n hn G hG
    obtain ⟨S, G₀, S₀, hG₀, hS1, hS2, hI_le, hI_eq, G', hG', hind⟩ := hstep n hn G hG
    have hsplitG := copyCount_eq_copyCountIntersecting_add_induce H G S
    have hsplitG₀ := copyCount_eq_copyCountIntersecting_add_induce H G₀ S₀
    have hcard_compl : Fintype.card ↥((S : Set (Fin n))ᶜ) = n - S.card := by
      have he : ↥((S : Set (Fin n))ᶜ) ≃ (Sᶜ : Finset (Fin n)) :=
        ⟨fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩,
         fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Fintype.card_congr he, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    have hG_ind_le : (G.induce (S : Set (Fin n))ᶜ).copyCount H ≤
        generalizedExtremalNumber (n - S.card) H F :=
      copyCount_le_generalizedExtremalNumber hcard_compl (free_induce hG.free _)
    have hG_copy : G.copyCount H = generalizedExtremalNumber n H F := by
      simpa [Fintype.card_fin] using hG.copyCount_eq
    have hG₀_copy := hM_eq n G₀ hG₀
    have hG'_copy := hM_eq (n - S.card) G' hG'
    have hΔn := hΔ_eq n; have hΔm := hΔ_eq (n - S.card)
    refine ⟨S, hS1, hS2, by omega, fun hnot ↦ ?_⟩
    have hI_lt : copyCountIntersecting H G S < copyCountIntersecting H G₀ S₀ :=
      lt_of_le_of_ne hI_le fun h ↦ hnot (hI_eq h)
    omega
  let N₀ : ℕ := max n₀ 2
  let M₀ : ℕ := (Finset.range N₀).sup Δ
  have hΔ_bound : ∀ n, Δ n ≤ M₀ := fun n ↦ by
    induction n using Nat.strong_induction_on with | _ n ih =>
    by_cases hn : n < N₀
    · exact Finset.le_sup (Finset.mem_range.mpr hn)
    · push Not at hn
      obtain ⟨G, hG⟩ := hex_ext n
      obtain ⟨S, hS1, -, hle_step, -⟩ := hStepΔ n (le_trans (le_max_left _ _) hn) G hG
      have hSc : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
      exact hle_step.trans (ih (n - S.card) (by omega))
  have hDown : ∀ k n : ℕ, 2 ^ k * N₀ ≤ n →
      (∀ G : SimpleGraph (Fin n), IsExtremalGraph G H F → 𝒢 n G) ∨ Δ n + k ≤ M₀ := by
    intro k; induction k with
    | zero => intro n _; exact Or.inr (by simpa using hΔ_bound n)
    | succ k ih =>
      intro n hn
      by_cases hall : ∀ G : SimpleGraph (Fin n), IsExtremalGraph G H F → 𝒢 n G
      · exact Or.inl hall
      · push Not at hall; obtain ⟨G, hG, hnot⟩ := hall
        have hn_ge : n₀ ≤ n := le_trans (le_max_left n₀ 2)
          ((Nat.le_mul_of_pos_left N₀ (Nat.one_le_pow _ _ (by omega))).trans hn)
        obtain ⟨S, -, hS2, -, hlt_step⟩ := hStepΔ n hn_ge G hG
        have hm_ge : 2 ^ k * N₀ ≤ n - S.card := by
          have : 2 ^ (k + 1) * N₀ = 2 * (2 ^ k * N₀) := by ring
          omega
        rcases ih (n - S.card) hm_ge with hall_m | hΔm
        · obtain ⟨Gm, hGm⟩ := hex_ext (n - S.card)
          have hGm_mem := hall_m Gm hGm
          have hGm_copy : Gm.copyCount H = generalizedExtremalNumber (n - S.card) H F := by
            simpa [Fintype.card_fin] using hGm.copyCount_eq
          have := hM_eq (n - S.card) Gm hGm_mem
          have := hlt_step hnot; dsimp only [Δ] at *; omega
        · exact Or.inr (by have := hlt_step hnot; omega)
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (M₀ + 1) * N₀, fun n hn ↦ ?_⟩
  rcases hDown (M₀ + 1) n hn with hall | himp
  · refine ⟨fun G₀ hG₀ ↦ ?_, hall⟩
    obtain ⟨G, hG⟩ := hex_ext n
    have hG_copy : G.copyCount H = generalizedExtremalNumber n H F := by
      simpa [Fintype.card_fin] using hG.copyCount_eq
    rw [← hG_copy]
    exact h𝒢_const n G G₀ (hall G hG) hG₀
  · exfalso; omega

/-! ### 2. Gerbner–Palmer Reduction (`Theorem \ref{gepa}`) -/

/-- `Theorem \ref{gepa}` (`main.tex:348-350`, Gerbner–Palmer): for every finite pattern `H` and
every finite forbidden graph `F` with `χ(F) = k` (`2 ≤ k`), there exists `f = o(n^{|V(H)|})` such
that `ex(n, H, F) ≤ ex(n, H, K_k) + f(n)` for all `n`. -/
theorem exists_isLittleO_generalizedExtremalNumber_le_top_paper
    {W U : Type*} [Fintype W] [Finite U] (H : SimpleGraph W) (F : SimpleGraph U)
    {k : ℕ} (hk : 2 ≤ k) (hχ : F.chromaticNumber = (k : ℕ)) :
    ∃ f : ℕ → ℝ, f =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ Fintype.card W) ∧
      ∀ n : ℕ, (generalizedExtremalNumber n H F : ℝ) ≤
        (generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) : ℝ) + f n :=
  exists_isLittleO_generalizedExtremalNumber_le_top H F hk hχ

end Papers.arxiv_2012_12646
