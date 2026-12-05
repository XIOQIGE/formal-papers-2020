module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "On Turán-good graphs",
   arXiv:2012.12646 (v1), https://arxiv.org/abs/2012.12646. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import PaperLib.Combinatorics.ExtremalGraphTheory.TuranGood
public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Perm

/-!
# Core Definitions for "On Turán-good graphs"

Formalizes paper-specific definitions and basic API for Dániel Gerbner's "On Turán-good graphs"
(`arXiv:2012.12646`) on canonical `Mathlib` and `PaperLib` `SimpleGraph` carriers using
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_12646

open Filter Finset SimpleGraph

variable {W U V W₁ W₂ U₁ U₂ V₁ V₂ : Type*}

/-! ### 1. `F`-Turán-good and `k`-Turán-good Graphs -/

/-- `H` is **$F$-Turán-good** if `H` is `F`-free and `ex(n, H, F) = N(H, T_{n, χ(F)-1})`
eventually. -/
def IsFTuranGood (H : SimpleGraph W) (F : SimpleGraph U) : Prop :=
  F.Free H ∧ H.IsTuranGood F

theorem isFTuranGood_def (H : SimpleGraph W) (F : SimpleGraph U) :
    IsFTuranGood H F = (F.Free H ∧ H.IsTuranGood F) := by rfl
-- `@[simp]` omitted because `SimpleGraph.isTuranGood_iff` is `@[simp]`.
@[grind =] theorem isFTuranGood_iff (H : SimpleGraph W) (F : SimpleGraph U) :
    IsFTuranGood H F ↔ F.Free H ∧ H.IsTuranGood F := by rfl
theorem IsFTuranGood.free {H : SimpleGraph W} {F : SimpleGraph U} (h : IsFTuranGood H F) :
    F.Free H := ((isFTuranGood_iff H F).mp h).1
theorem IsFTuranGood.isTuranGood {H : SimpleGraph W} {F : SimpleGraph U}
    (h : IsFTuranGood H F) : H.IsTuranGood F := ((isFTuranGood_iff H F).mp h).2
theorem isFTuranGood_iff_of_chromaticNumber_eq {H : SimpleGraph W} {F : SimpleGraph U} {k : ℕ}
    (hχ : F.chromaticNumber = (k + 1 : ℕ)) :
    IsFTuranGood H F ↔ F.Free H ∧ ∀ᶠ n in atTop,
      generalizedExtremalNumber n H F = (turanGraph n k).copyCount H := by
  rw [isFTuranGood_iff, isTuranGood_iff_of_chromaticNumber_eq hχ]
theorem isFTuranGood_congr {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂} (eH : H₁ ≃g H₂) (eF : F₁ ≃g F₂) :
    IsFTuranGood H₁ F₁ ↔ IsFTuranGood H₂ F₂ := by
  rw [isFTuranGood_iff, isFTuranGood_iff, free_congr eF eH, isTuranGood_congr eH eF]

/-- If `χ(F) = k + 1` and `H` is `k`-colorable, then `H` is `F`-free. -/
theorem free_of_chromaticNumber_eq_of_colorable {H : SimpleGraph W} {F : SimpleGraph U} {k : ℕ}
    (hχ : F.chromaticNumber = (k + 1 : ℕ)) (hcol : H.Colorable k) : F.Free H :=
  free_of_colorable (chromaticNumber_eq_iff_colorable_not_colorable.mp (by simpa using hχ)).2 hcol

/-- If `χ(F) = k` (`1 ≤ k`) and `H` is `(k - 1)`-colorable, then `H` is `F`-free. -/
theorem free_of_chromaticNumber_eq_of_colorable_sub_one {H : SimpleGraph W} {F : SimpleGraph U}
    {k : ℕ} (hk : 1 ≤ k) (hχ : F.chromaticNumber = (k : ℕ)) (hcol : H.Colorable (k - 1)) :
    F.Free H :=
  match k, hk with
  | _ + 1, _ => free_of_chromaticNumber_eq_of_colorable hχ (by simpa using hcol)

/-- Positive witness: for every `r ≥ 2`, `K₂` is `K_{r+1}`-Turán-good. -/
theorem isFTuranGood_top_fin_two_top {r : ℕ} (hr : 2 ≤ r) :
    IsFTuranGood (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin (r + 1))) :=
  (isFTuranGood_iff _ _).mpr ⟨free_of_chromaticNumber_eq_of_colorable
    (by rw [chromaticNumber_top, Fintype.card_fin])
    ((colorable_of_fintype _).mono (by simpa using hr)), isTuranGood_top_fin_two_top (by omega)⟩

/-- A graph `H` is **$k$-Turán-good** if it is `K_k`-Turán-good. -/
def IsKTuranGood (H : SimpleGraph W) (k : ℕ) : Prop :=
  IsFTuranGood H (⊤ : SimpleGraph (Fin k))

theorem isKTuranGood_def (H : SimpleGraph W) (k : ℕ) :
    IsKTuranGood H k = IsFTuranGood H (⊤ : SimpleGraph (Fin k)) := by rfl
@[simp, grind =] theorem isKTuranGood_iff (H : SimpleGraph W) (k : ℕ) :
    IsKTuranGood H k ↔ IsFTuranGood H (⊤ : SimpleGraph (Fin k)) := by rfl
theorem IsKTuranGood.free {H : SimpleGraph W} {k : ℕ} (h : IsKTuranGood H k) :
    (⊤ : SimpleGraph (Fin k)).Free H := ((isKTuranGood_iff H k).mp h).free
theorem IsKTuranGood.isTuranGood {H : SimpleGraph W} {k : ℕ} (h : IsKTuranGood H k) :
    H.IsTuranGood (⊤ : SimpleGraph (Fin k)) := ((isKTuranGood_iff H k).mp h).isTuranGood
theorem isKTuranGood_iff_of_two_le (H : SimpleGraph W) {k : ℕ} (hk : 2 ≤ k) :
    IsKTuranGood H k ↔ (⊤ : SimpleGraph (Fin k)).Free H ∧ ∀ᶠ n in atTop,
      generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) =
        (turanGraph n (k - 1)).copyCount H :=
  (isKTuranGood_iff H k).trans (isFTuranGood_iff_of_chromaticNumber_eq (by
    rw [chromaticNumber_top, Fintype.card_fin, Nat.sub_add_cancel (by omega)]))
theorem isKTuranGood_congr {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eH : H₁ ≃g H₂)
    (k : ℕ) : IsKTuranGood H₁ k ↔ IsKTuranGood H₂ k := isFTuranGood_congr eH .refl

/-- Positive witness: for every `k ≥ 3`, `K₂` is `k`-Turán-good. -/
theorem isKTuranGood_top_fin_two {k : ℕ} (hk : 3 ≤ k) :
    IsKTuranGood (⊤ : SimpleGraph (Fin 2)) k :=
  match k, hk with | _ + 1, _ => isFTuranGood_top_fin_two_top (by omega)

/-- Negative witness: `K_{1, 4}` is not `3`-Turán-good. -/
theorem not_isKTuranGood_completeBipartiteGraph_one_four_three :
    ¬ IsKTuranGood (completeBipartiteGraph (Fin 1) (Fin 4)) 3 := fun h ↦
  not_isTuranGood_completeBipartiteGraph_one_four_top_fin_three h.isTuranGood

/-! ### 2. Unique Proper Colorings -/

/-- `H` has a **unique proper `c`-coloring** if every `c`-coloring equals `π ∘ C₀` for a fixed
`C₀` and some `π : Equiv.Perm (Fin c)`. -/
def HasUniqueProperColoring (H : SimpleGraph W) (c : ℕ) : Prop :=
  ∃ C₀ : H.Coloring (Fin c),
    ∀ C : H.Coloring (Fin c), ∃ π : Equiv.Perm (Fin c), ∀ w : W, C w = π (C₀ w)

theorem hasUniqueProperColoring_def (H : SimpleGraph W) (c : ℕ) :
    HasUniqueProperColoring H c = (∃ C₀ : H.Coloring (Fin c),
      ∀ C : H.Coloring (Fin c), ∃ π : Equiv.Perm (Fin c), ∀ w : W, C w = π (C₀ w)) := by rfl
@[simp, grind =] theorem hasUniqueProperColoring_iff (H : SimpleGraph W) (c : ℕ) :
    HasUniqueProperColoring H c ↔ ∃ C₀ : H.Coloring (Fin c),
      ∀ C : H.Coloring (Fin c), ∃ π : Equiv.Perm (Fin c), ∀ w : W, C w = π (C₀ w) := by rfl
theorem HasUniqueProperColoring.colorable {H : SimpleGraph W} {c : ℕ}
    (h : HasUniqueProperColoring H c) : H.Colorable c :=
  ⟨((hasUniqueProperColoring_iff H c).mp h).choose⟩
theorem HasUniqueProperColoring.perm_of_colorings {H : SimpleGraph W} {c : ℕ}
    (h : HasUniqueProperColoring H c) (C₁ C₂ : H.Coloring (Fin c)) :
    ∃ π : Equiv.Perm (Fin c), ∀ w : W, C₂ w = π (C₁ w) := by
  rcases (hasUniqueProperColoring_iff H c).mp h with ⟨C₀, hC₀⟩
  obtain ⟨π₁, hπ₁⟩ := hC₀ C₁; obtain ⟨π₂, hπ₂⟩ := hC₀ C₂
  exact ⟨π₁.symm.trans π₂, fun w ↦ by rw [hπ₁ w, hπ₂ w, Equiv.trans_apply, Equiv.symm_apply_apply]⟩
theorem hasUniqueProperColoring_congr {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (c : ℕ) : HasUniqueProperColoring H₁ c ↔ HasUniqueProperColoring H₂ c := by
  rw [hasUniqueProperColoring_iff, hasUniqueProperColoring_iff]
  refine ⟨fun ⟨C₀, hC₀⟩ ↦ ⟨C₀.comap e.symm.toHom, fun C ↦ ?_⟩,
    fun ⟨C₀, hC₀⟩ ↦ ⟨C₀.comap e.toHom, fun C ↦ ?_⟩⟩
  · obtain ⟨π, hπ⟩ := hC₀ (C.comap e.toHom); exact ⟨π, fun w ↦ by simpa using hπ (e.symm w)⟩
  · obtain ⟨π, hπ⟩ := hC₀ (C.comap e.symm.toHom); exact ⟨π, fun w ↦ by simpa using hπ (e w)⟩

/-- Positive witness: `K_c` has a unique proper `c`-coloring for every `c : ℕ`. -/
theorem hasUniqueProperColoring_top (c : ℕ) :
    HasUniqueProperColoring (⊤ : SimpleGraph (Fin c)) c :=
  (hasUniqueProperColoring_iff _ _).mpr ⟨selfColoring _, fun C ↦ ⟨Equiv.ofBijective C
    ((Fintype.bijective_iff_injective_and_card C).mpr ⟨Hom.injective_of_top_hom C, rfl⟩),
    fun _ ↦ rfl⟩⟩

private lemma fin_two_eq_of_ne {x y z : Fin 2} (hx : x ≠ z) (hy : y ≠ z) : x = y := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
private lemma swap_fin_two {x y : Fin 2} (h : x ≠ y) :
    Equiv.swap 0 x 0 = x ∧ Equiv.swap 0 x 1 = y := by
  fin_cases x <;> fin_cases y <;> simp_all

/-- Positive witness: `K_{a, b}` (`a, b ≥ 1`) has a unique proper `2`-coloring. -/
theorem hasUniqueProperColoring_completeBipartiteGraph {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    HasUniqueProperColoring (completeBipartiteGraph (Fin a) (Fin b)) 2 := by
  let C₀ : (completeBipartiteGraph (Fin a) (Fin b)).Coloring (Fin 2) :=
    Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) fun {u v} h ↦ by
      cases u <;> cases v <;> simp_all
  refine (hasUniqueProperColoring_iff _ _).mpr ⟨C₀, fun C ↦ ⟨Equiv.swap 0 (C (.inl ⟨0, ha⟩)), ?_⟩⟩
  have hne : C (.inl ⟨0, ha⟩) ≠ C (.inr ⟨0, hb⟩) := C.valid (by simp)
  rintro (i | j)
  · rw [fin_two_eq_of_ne (C.valid (by simp)) hne]; exact (swap_fin_two hne).1.symm
  · rw [fin_two_eq_of_ne (C.valid (by simp)).symm hne.symm]; exact (swap_fin_two hne).2.symm

/-- Negative witness: `⊥ : SimpleGraph (Fin 2)` does not have a unique proper `2`-coloring. -/
theorem not_hasUniqueProperColoring_bot_two :
    ¬ HasUniqueProperColoring (⊥ : SimpleGraph (Fin 2)) 2 := by
  rw [hasUniqueProperColoring_iff]; rintro ⟨C₀, hC₀⟩
  obtain ⟨π₁, hπ₁⟩ := hC₀ (Coloring.mk (fun _ ↦ 0) fun h ↦ False.elim h)
  obtain ⟨π₂, hπ₂⟩ := hC₀ (Coloring.mk id fun h ↦ False.elim h)
  have h01 : C₀ 0 = C₀ 1 := π₁.injective ((hπ₁ 0).symm.trans (hπ₁ 1))
  exact absurd ((hπ₂ 0).trans ((congrArg π₂ h01).trans (hπ₂ 1).symm)) (by decide)

/-! ### 3. Color-Critical Vertices -/

/-- `F` **has a color-critical vertex** if deleting some `v` lowers `F.chromaticNumber`. -/
def HasColorCriticalVertex (F : SimpleGraph U) : Prop :=
  ∃ v : U, (F.induce ({v}ᶜ : Set U)).chromaticNumber < F.chromaticNumber

theorem hasColorCriticalVertex_def (F : SimpleGraph U) :
    HasColorCriticalVertex F =
      (∃ v : U, (F.induce ({v}ᶜ : Set U)).chromaticNumber < F.chromaticNumber) := by rfl
@[simp, grind =] theorem hasColorCriticalVertex_iff (F : SimpleGraph U) :
    HasColorCriticalVertex F ↔
      ∃ v : U, (F.induce ({v}ᶜ : Set U)).chromaticNumber < F.chromaticNumber := by rfl

private def isoInduceComplSingleton {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂}
    (e : F₁ ≃g F₂) (v : U₁) : F₁.induce ({v}ᶜ : Set U₁) ≃g F₂.induce ({e v}ᶜ : Set U₂) where
  toFun x := ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩
  invFun y := ⟨e.symm y.1, fun h ↦ y.2 ((e.apply_symm_apply y.1).symm.trans (congrArg e h))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := fun {_ _} ↦ e.map_rel_iff'

theorem hasColorCriticalVertex_congr {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂}
    (e : F₁ ≃g F₂) : HasColorCriticalVertex F₁ ↔ HasColorCriticalVertex F₂ := by
  rw [hasColorCriticalVertex_iff, hasColorCriticalVertex_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨e v, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨e.symm w, ?_⟩⟩
  · rwa [← chromaticNumber_congr (isoInduceComplSingleton e v), ← chromaticNumber_congr e]
  · have hiso := isoInduceComplSingleton e (e.symm w); rw [e.apply_symm_apply] at hiso
    rwa [chromaticNumber_congr hiso, chromaticNumber_congr e]
theorem hasColorCriticalVertex_iff_exists_colorable {F : SimpleGraph U} {k : ℕ}
    (hχ : F.chromaticNumber = (k + 1 : ℕ)) :
    HasColorCriticalVertex F ↔ ∃ v : U, (F.induce ({v}ᶜ : Set U)).Colorable k := by
  simp only [hasColorCriticalVertex_iff, hχ]; refine exists_congr fun v ↦ ?_
  rw [Nat.cast_add_one, ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable]
theorem hasColorCriticalVertex_of_isVertexCritical [Nonempty U] {F : SimpleGraph U} {k : ℕ}
    (h : F.IsVertexCritical k) : HasColorCriticalVertex F :=
  (hasColorCriticalVertex_iff F).mpr ⟨Classical.arbitrary U,
    h.chromaticNumber_eq ▸ h.chromaticNumber_induce_compl_singleton_lt _⟩

/-- Positive witness: `K_k` (`k ≥ 1`) has a color-critical vertex. -/
theorem hasColorCriticalVertex_top {k : ℕ} (hk : 1 ≤ k) :
    HasColorCriticalVertex (⊤ : SimpleGraph (Fin k)) :=
  @hasColorCriticalVertex_of_isVertexCritical _ ⟨⟨0, hk⟩⟩ _ _ isVertexCritical_top

/-- Negative witness: `K₃ ⊕g K₃` does not have a color-critical vertex. -/
theorem not_hasColorCriticalVertex_sum_top_fin_three :
    ¬ HasColorCriticalVertex ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) := by
  rw [hasColorCriticalVertex_iff]; rintro ⟨v, hv⟩
  set K : SimpleGraph (Fin 3 ⊕ Fin 3) := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))
  rw [show K.chromaticNumber = 3 by simp [K]] at hv; refine hv.not_ge ?_
  rcases v with a | b
  · simpa using chromaticNumber_mono_of_hom (⟨fun i ↦ ⟨.inr i, by simp⟩,
      fun {i j} hij ↦ by simp [K, hij]⟩ : (⊤ : SimpleGraph (Fin 3)) →g K.induce _)
  · simpa using chromaticNumber_mono_of_hom (⟨fun i ↦ ⟨.inl i, by simp⟩,
      fun {i j} hij ↦ by simp [K, hij]⟩ : (⊤ : SimpleGraph (Fin 3)) →g K.induce _)

/-! ### 4. Intersecting Copy Counts -/

/-- Number of unlabelled copies of `H` in `G` whose vertex set intersects `S : Set V`. -/
noncomputable def copyCountIntersectingSet (H : SimpleGraph W) (G : SimpleGraph V)
    (S : Set V) : ℕ :=
  Nat.card {G₁ : G.Subgraph // Nonempty (H ≃g G₁.coe) ∧ (G₁.verts ∩ S).Nonempty}

/-- Number of unlabelled copies of `H` in `G` whose vertex set intersects `S : Finset V`. -/
noncomputable def copyCountIntersecting (H : SimpleGraph W) (G : SimpleGraph V)
    (S : Finset V) : ℕ :=
  copyCountIntersectingSet H G (S : Set V)

/-- Number of unlabelled copies of `H` in `G` meeting `G' : G.Subgraph` (`\mathcal{N}_I`). -/
noncomputable def copyCountIntersectingSubgraph (H : SimpleGraph W) (G : SimpleGraph V)
    (G' : G.Subgraph) : ℕ :=
  copyCountIntersectingSet H G G'.verts

theorem copyCountIntersectingSet_def (H : SimpleGraph W) (G : SimpleGraph V)
    (S : Set V) : copyCountIntersectingSet H G S =
      Nat.card {G₁ : G.Subgraph // Nonempty (H ≃g G₁.coe) ∧ (G₁.verts ∩ S).Nonempty} := by rfl
theorem copyCountIntersecting_def (H : SimpleGraph W) (G : SimpleGraph V)
    (S : Finset V) : copyCountIntersecting H G S = copyCountIntersectingSet H G (S : Set V) := by
  rfl
theorem copyCountIntersectingSubgraph_def (H : SimpleGraph W) (G : SimpleGraph V)
    (G' : G.Subgraph) :
    copyCountIntersectingSubgraph H G G' = copyCountIntersectingSet H G G'.verts := by rfl

theorem copyCountIntersectingSet_mono_right [Finite V] (H : SimpleGraph W) (G : SimpleGraph V)
    {S₁ S₂ : Set V} (hS : S₁ ⊆ S₂) :
    copyCountIntersectingSet H G S₁ ≤ copyCountIntersectingSet H G S₂ := by
  rw [copyCountIntersectingSet_def, copyCountIntersectingSet_def]
  exact Nat.card_le_card_of_injective
    (fun x ↦ ⟨x.1, x.2.1, x.2.2.mono (Set.inter_subset_inter_right _ hS)⟩)
    fun a b h ↦ by cases a; cases b; cases h; rfl
theorem copyCountIntersecting_mono_right [Finite V] (H : SimpleGraph W) (G : SimpleGraph V)
    {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) :
    copyCountIntersecting H G S₁ ≤ copyCountIntersecting H G S₂ :=
  copyCountIntersectingSet_mono_right H G (Finset.coe_subset.mpr hS)

private def splitCopiesEquiv (H : SimpleGraph W) (G : SimpleGraph V) (S : Set V)
    [DecidablePred (fun G₁ : G.Subgraph ↦ (G₁.verts ∩ S).Nonempty)] :
    {G₁ : G.Subgraph // Nonempty (H ≃g G₁.coe)} ≃
      {G₁ : G.Subgraph // Nonempty (H ≃g G₁.coe) ∧ (G₁.verts ∩ S).Nonempty} ⊕
      {K : (G.induce (Sᶜ : Set V)).Subgraph // Nonempty (H ≃g K.coe)} where
  toFun := fun ⟨G₁, hG₁⟩ ↦
    if h : (G₁.verts ∩ S).Nonempty then .inl ⟨G₁, hG₁, h⟩
    else
      have hsub : G₁.verts ⊆ Sᶜ := fun v hv hvS ↦ h ⟨v, hv, hvS⟩
      let iso : G₁.coe ≃g (G₁.comap (Embedding.induce (Sᶜ : Set V)).toHom).coe :=
        ⟨⟨fun ⟨v, hv⟩ ↦ ⟨⟨v, hsub hv⟩, hv⟩, fun ⟨x, hx⟩ ↦ ⟨x.1, hx⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
          fun {a b} ↦ and_iff_right_of_imp (G₁.adj_sub : G₁.Adj a.1 b.1 → G.Adj a.1 b.1)⟩
      .inr ⟨G₁.comap (Embedding.induce (Sᶜ : Set V)).toHom, hG₁.map fun φ ↦ iso.comp φ⟩
  invFun
    | .inl ⟨G₁, hG₁, _⟩ => ⟨G₁, hG₁⟩
    | .inr ⟨K, hK⟩ => ⟨K.map (Embedding.induce (Sᶜ : Set V)).toHom,
        hK.map fun ψ ↦ ((Embedding.induce (Sᶜ : Set V)).toCopy.isoSubgraphMap K).comp ψ⟩
  left_inv := fun ⟨G₁, _⟩ ↦ by
    dsimp only; by_cases h : (G₁.verts ∩ S).Nonempty
    · simp only [h, ↓reduceDIte]
    · have hsub : G₁.verts ⊆ Sᶜ := fun v hv hvS ↦ h ⟨v, hv, hvS⟩
      simp only [h, ↓reduceDIte]; refine Subtype.ext (Subgraph.ext ?_ ?_)
      · ext u; simp only [Subgraph.map_verts, Subgraph.comap_verts, Set.mem_image,
          Set.mem_preimage, Subtype.exists]
        exact ⟨fun ⟨_, _, ha, ha'⟩ ↦ ha' ▸ ha, fun hu ↦ ⟨u, hsub hu, hu, rfl⟩⟩
      · funext u v; apply propext
        simp only [Subgraph.map_adj, Relation.Map, Subgraph.comap_adj, Subtype.exists]
        exact ⟨fun ⟨_, _, _, _, ⟨_, hab⟩, ha, hb⟩ ↦ ha ▸ hb ▸ hab, fun huv ↦
          ⟨u, hsub (G₁.edge_vert huv), v, hsub (G₁.edge_vert huv.symm),
            ⟨G₁.adj_sub huv, huv⟩, rfl, rfl⟩⟩
  right_inv := by
    rintro (⟨G₁, hG₁, h⟩ | ⟨K, hK⟩)
    · simp only [h, ↓reduceDIte]
    · have hnot : ¬ ((K.map (Embedding.induce (Sᶜ : Set V)).toHom).verts ∩ S).Nonempty :=
        fun ⟨_, ⟨x, _, rfl⟩, hxS⟩ ↦ x.2 hxS
      simp only [hnot, ↓reduceDIte]; congr 1; refine Subtype.ext (Subgraph.ext ?_ ?_)
      · ext z; simp only [Subgraph.comap_verts, Set.mem_preimage, Subgraph.map_verts, Set.mem_image]
        exact ⟨fun ⟨w, hw, hwEq⟩ ↦ Subtype.ext hwEq ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
      · funext x y; apply propext; simp only [Subgraph.comap_adj, Subgraph.map_adj, Relation.Map]
        exact ⟨fun ⟨_, _, _, hab, ha, hb⟩ ↦ Subtype.ext ha ▸ Subtype.ext hb ▸ hab,
          fun hxy ↦ ⟨K.adj_sub hxy, x, y, hxy, rfl, rfl⟩⟩

/-- Splitting `G.copyCount H` by `S : Set V`: `N(H, G) = N_I(H, G, S) + N(H, G[Sᶜ])`. -/
theorem copyCount_eq_copyCountIntersectingSet_add_induce [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (S : Set V) [Fintype (Sᶜ : Set V)] :
    G.copyCount H = copyCountIntersectingSet H G S + (G.induce (Sᶜ : Set V)).copyCount H := by
  classical
  simpa only [copyCount, copyCountIntersectingSet_def, ← Fintype.card_subtype,
    Fintype.card_eq_nat_card, Nat.card_sum] using Nat.card_congr (splitCopiesEquiv H G S)

theorem copyCount_eq_copyCountIntersecting_add_induce [Fintype V] [DecidableEq V]
    (H : SimpleGraph W) (G : SimpleGraph V) (S : Finset V) :
    G.copyCount H = copyCountIntersecting H G S + (G.induce ((S : Set V)ᶜ)).copyCount H :=
  copyCount_eq_copyCountIntersectingSet_add_induce H G (S : Set V)
theorem copyCount_eq_copyCountIntersectingSubgraph_add_induce [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (G' : G.Subgraph) [Fintype (G'.vertsᶜ : Set V)] :
    G.copyCount H = copyCountIntersectingSubgraph H G G' + (G.induce G'.vertsᶜ).copyCount H :=
  copyCount_eq_copyCountIntersectingSet_add_induce H G G'.verts

theorem copyCountIntersectingSet_le_copyCount [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (S : Set V) :
    copyCountIntersectingSet H G S ≤ G.copyCount H := by
  classical
  have h := copyCount_eq_copyCountIntersectingSet_add_induce H G S; omega
theorem copyCountIntersecting_le_copyCount [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (S : Finset V) :
    copyCountIntersecting H G S ≤ G.copyCount H :=
  copyCountIntersectingSet_le_copyCount H G (S : Set V)
theorem copyCountIntersectingSubgraph_le_copyCount [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (G' : G.Subgraph) :
    copyCountIntersectingSubgraph H G G' ≤ G.copyCount H :=
  copyCountIntersectingSet_le_copyCount H G G'.verts

theorem copyCountIntersectingSet_iso_congr
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) {S₁ : Set V₁} {S₂ : Set V₂}
    (hS : ∀ v : V₁, v ∈ S₁ ↔ eG v ∈ S₂) :
    copyCountIntersectingSet H₁ G₁ S₁ = copyCountIntersectingSet H₂ G₂ S₂ := by
  let eSub : {G' : G₁.Subgraph // Nonempty (H₁ ≃g G'.coe) ∧ (G'.verts ∩ S₁).Nonempty} ≃
      {G' : G₂.Subgraph // Nonempty (H₂ ≃g G'.coe) ∧ (G'.verts ∩ S₂).Nonempty} :=
    { toFun := fun x ↦ ⟨x.1.map eG.toHom,
        x.2.1.map fun φ ↦ ((eG.toCopy.isoSubgraphMap x.1).comp φ).comp eH.symm,
        let ⟨v, hv, hvS⟩ := x.2.2; ⟨eG v, ⟨v, hv, rfl⟩, (hS v).mp hvS⟩⟩
      invFun := fun x ↦ ⟨x.1.map eG.symm.toHom,
        x.2.1.map fun ψ ↦ ((eG.symm.toCopy.isoSubgraphMap x.1).comp ψ).comp eH,
        let ⟨w, hw, hwS⟩ := x.2.2
        ⟨eG.symm w, ⟨w, hw, rfl⟩,
          (hS (eG.symm w)).symm.mp (by simpa [eG.apply_symm_apply] using hwS)⟩⟩
      left_inv := fun x ↦ Subtype.ext <| by
        simp [← Subgraph.map_comp, show eG.symm.toHom.comp eG.toHom = Hom.id by ext; simp]
      right_inv := fun x ↦ Subtype.ext <| by
        simp [← Subgraph.map_comp, show eG.toHom.comp eG.symm.toHom = Hom.id by ext; simp] }
  rw [copyCountIntersectingSet_def, copyCountIntersectingSet_def]; exact Nat.card_congr eSub

theorem copyCountIntersecting_iso_congr
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) {S₁ : Finset V₁} {S₂ : Finset V₂}
    (hS : ∀ v : V₁, v ∈ S₁ ↔ eG v ∈ S₂) :
    copyCountIntersecting H₁ G₁ S₁ = copyCountIntersecting H₂ G₂ S₂ :=
  copyCountIntersectingSet_iso_congr eH eG hS
theorem copyCountIntersectingSubgraph_iso_congr
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) {G'₁ : G₁.Subgraph} {G'₂ : G₂.Subgraph}
    (hG' : ∀ v : V₁, v ∈ G'₁.verts ↔ eG v ∈ G'₂.verts) :
    copyCountIntersectingSubgraph H₁ G₁ G'₁ = copyCountIntersectingSubgraph H₂ G₂ G'₂ :=
  copyCountIntersectingSet_iso_congr eH eG hG'

@[simp] theorem copyCountIntersectingSet_empty (H : SimpleGraph W)
    (G : SimpleGraph V) : copyCountIntersectingSet H G ∅ = 0 := by
  rw [copyCountIntersectingSet_def]
  exact @Nat.card_of_isEmpty _ ⟨fun x ↦ by simpa using x.2.2⟩
@[simp] theorem copyCountIntersecting_empty (H : SimpleGraph W) (G : SimpleGraph V) :
    copyCountIntersecting H G ∅ = 0 := by simp [copyCountIntersecting_def]
@[simp] theorem copyCountIntersectingSubgraph_bot (H : SimpleGraph W)
    (G : SimpleGraph V) : copyCountIntersectingSubgraph H G ⊥ = 0 := by
  simp [copyCountIntersectingSubgraph_def]

/-- Concrete witness: `K₃` has `2` copies of `K₂` intersecting `{0}`. -/
theorem copyCountIntersecting_top_fin_two_top_fin_three :
    copyCountIntersecting (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3))
      {(0 : Fin 3)} = 2 := by
  have hsplit := copyCount_eq_copyCountIntersecting_add_induce
    (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) {(0 : Fin 3)}
  have hK3 : (⊤ : SimpleGraph (Fin 3)).copyCount (⊤ : SimpleGraph (Fin 2)) = 3 := by
    rw [copyCount_top_fin_two]; decide
  have hInd : ((⊤ : SimpleGraph (Fin 3)).induce
      ((({(0 : Fin 3)} : Finset (Fin 3)) : Set (Fin 3))ᶜ)).copyCount
      (⊤ : SimpleGraph (Fin 2)) = 1 := by rw [copyCount_top_fin_two]; decide
  omega

/-! ### 5. Extremal Graphs -/

/-- A finite graph `G` is **extremal** for `(H, F)` if `G` is `F`-free and attains
`ex(|V|, H, F)`. -/
def IsExtremalGraph [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) (F : SimpleGraph U) :
    Prop := F.Free G ∧ G.copyCount H = generalizedExtremalNumber (Fintype.card V) H F

theorem isExtremalGraph_def [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W)
    (F : SimpleGraph U) : IsExtremalGraph G H F =
      (F.Free G ∧ G.copyCount H = generalizedExtremalNumber (Fintype.card V) H F) := by rfl
@[simp, grind =] theorem isExtremalGraph_iff [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W)
    (F : SimpleGraph U) : IsExtremalGraph G H F ↔
      F.Free G ∧ G.copyCount H = generalizedExtremalNumber (Fintype.card V) H F := by rfl
theorem IsExtremalGraph.free [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {F : SimpleGraph U} (h : IsExtremalGraph G H F) : F.Free G :=
  ((isExtremalGraph_iff G H F).mp h).1
theorem IsExtremalGraph.copyCount_eq [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {F : SimpleGraph U} (h : IsExtremalGraph G H F) :
    G.copyCount H = generalizedExtremalNumber (Fintype.card V) H F :=
  ((isExtremalGraph_iff G H F).mp h).2
theorem isExtremalGraph_congr [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂}
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) (eF : F₁ ≃g F₂) :
    IsExtremalGraph G₁ H₁ F₁ ↔ IsExtremalGraph G₂ H₂ F₂ := by
  rw [isExtremalGraph_iff, isExtremalGraph_iff, free_congr eF eG, copyCount_iso_congr eG eH,
    generalizedExtremalNumber_iso_congr eH eF, Fintype.card_congr eG.toEquiv]

/-- Non-vacuity witness: if `F ≠ ⊥`, every finite `V` admits an extremal `(H, F)`-graph. -/
theorem exists_isExtremalGraph [Fintype V] (H : SimpleGraph W) {F : SimpleGraph U}
    (hF : F ≠ ⊥) : ∃ G : SimpleGraph V, IsExtremalGraph G H F := by
  obtain ⟨G₀, hG₀_free, hG₀_count⟩ := exists_free_copyCount_eq_generalizedExtremalNumber
    (n := Fintype.card V) (H := H) (F := F) ⟨⊥, free_bot hF⟩
  let iso : G₀ ≃g G₀.map (Fintype.equivFin V).symm.toEmbedding :=
    Iso.map (Fintype.equivFin V).symm G₀
  exact ⟨_, (isExtremalGraph_iff _ _ _).mpr ⟨(free_congr .refl iso).mp hG₀_free,
    by rw [← copyCount_iso_congr iso .refl, hG₀_count]⟩⟩

/-- Concrete witness: `turanGraph n r` (`1 ≤ r`) is extremal for `(K₂, K_{r+1})`. -/
theorem isExtremalGraph_turanGraph_top_fin_two (n r : ℕ) (hr : 1 ≤ r) :
    IsExtremalGraph (turanGraph n r) (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin (r + 1))) := by
  classical
  have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine (isExtremalGraph_iff _ _ _).mpr ⟨cliqueFree_card_iff_free_top.mp (by
    simpa [Fintype.card_fin] using turanGraph_cliqueFree (n := n) hr), ?_⟩
  rw [Fintype.card_fin, generalizedExtremalNumber_top_fin_two_eq_extremalNumber,
    extremalNumber_top, Fintype.card_fin, Nat.add_sub_cancel, copyCount_top_fin_two]

/-! ### 6. Clique Extensions and Ordered Clique Extensions -/

/-- Extend `H` by a disjoint `K_c` on `Fin c` with cross-edges `E w i`. -/
def cliqueExtension (H : SimpleGraph W) {c : ℕ} (E : W → Fin c → Prop) :
    SimpleGraph (W ⊕ Fin c) where
  Adj
    | .inl w₁, .inl w₂ => H.Adj w₁ w₂
    | .inr i, .inr j => i ≠ j
    | .inl w, .inr i | .inr i, .inl w => E w i
  symm := ⟨by rintro (w₁ | i₁) (w₂ | i₂) h; exacts [H.adj_symm h, h, h, h.symm]⟩
  loopless := ⟨by rintro (w | i) h; exacts [H.loopless.irrefl w h, h rfl]⟩

/-- Decidable adjacency instance for `cliqueExtension H E`. -/
scoped instance instDecidableRelCliqueExtension (H : SimpleGraph W) [DecidableRel H.Adj]
    {c : ℕ} (E : W → Fin c → Prop) [∀ w i, Decidable (E w i)] :
    DecidableRel (cliqueExtension H E).Adj
  | .inl w₁, .inl w₂ => inferInstanceAs (Decidable (H.Adj w₁ w₂))
  | .inr i, .inr j => inferInstanceAs (Decidable (i ≠ j))
  | .inl w, .inr i | .inr i, .inl w => inferInstanceAs (Decidable (E w i))

@[simp] theorem cliqueExtension_adj_inl_inl (H : SimpleGraph W) {c : ℕ} (E : W → Fin c → Prop)
    (w₁ w₂ : W) : (cliqueExtension H E).Adj (.inl w₁) (.inl w₂) ↔ H.Adj w₁ w₂ := by rfl
@[simp] theorem cliqueExtension_adj_inr_inr (H : SimpleGraph W) {c : ℕ} (E : W → Fin c → Prop)
    (i j : Fin c) : (cliqueExtension H E).Adj (.inr i) (.inr j) ↔ i ≠ j := by rfl
@[simp] theorem cliqueExtension_adj_inl_inr (H : SimpleGraph W) {c : ℕ} (E : W → Fin c → Prop)
    (w : W) (i : Fin c) : (cliqueExtension H E).Adj (.inl w) (.inr i) ↔ E w i := by rfl
@[simp] theorem cliqueExtension_adj_inr_inl (H : SimpleGraph W) {c : ℕ} (E : W → Fin c → Prop)
    (i : Fin c) (w : W) : (cliqueExtension H E).Adj (.inr i) (.inl w) ↔ E w i := by rfl

private def cliqueExtensionIso {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) {c : ℕ}
    {E₁ : W₁ → Fin c → Prop} {E₂ : W₂ → Fin c → Prop} (hE : ∀ w i, E₁ w i ↔ E₂ (e w) i) :
    cliqueExtension H₁ E₁ ≃g cliqueExtension H₂ E₂ where
  toEquiv := e.toEquiv.sumCongr (Equiv.refl (Fin c))
  map_rel_iff' {u v} := by
    rcases u with w₁ | i <;> rcases v with w₂ | j
    exacts [by simpa using e.map_rel_iff, by simpa using (hE w₁ j).symm,
      by simpa using (hE w₂ i).symm, Iff.rfl]

/-- Because `cliqueExtension H E` contains `K_c`, `c`-colorability equals `χ = c`. -/
theorem cliqueExtension_colorable_iff_chromaticNumber_eq (H : SimpleGraph W) {c : ℕ}
    (E : W → Fin c → Prop) :
    (cliqueExtension H E).Colorable c ↔ (cliqueExtension H E).chromaticNumber = (c : ℕ) := by
  refine ⟨fun hc ↦ le_antisymm hc.chromaticNumber_le ?_, fun hχ ↦
    chromaticNumber_le_iff_colorable.mp hχ.le⟩
  have hhom : (⊤ : SimpleGraph (Fin c)) →g cliqueExtension H E :=
    ⟨Sum.inr, fun {i j} hij ↦ (cliqueExtension_adj_inr_inr H E i j).mpr hij⟩
  simpa [chromaticNumber_top, Fintype.card_fin] using chromaticNumber_mono_of_hom hhom

/-- `cliqueExtension H E` is an **ordered clique extension** if it is `c`-colorable and each
`.inr i` lies in a `c`-clique avoiding `.inr j` for `i < j`. -/
def IsOrderedCliqueExtension (H : SimpleGraph W) {c : ℕ} (E : W → Fin c → Prop) : Prop :=
  (cliqueExtension H E).Colorable c ∧ ∀ i : Fin c, ∃ S : Finset (W ⊕ Fin c),
    (cliqueExtension H E).IsNClique c S ∧ Sum.inr i ∈ S ∧ ∀ j : Fin c, i < j → Sum.inr j ∉ S

theorem isOrderedCliqueExtension_def (H : SimpleGraph W) {c : ℕ} (E : W → Fin c → Prop) :
    IsOrderedCliqueExtension H E = ((cliqueExtension H E).Colorable c ∧
      ∀ i : Fin c, ∃ S : Finset (W ⊕ Fin c), (cliqueExtension H E).IsNClique c S ∧
        Sum.inr i ∈ S ∧ ∀ j : Fin c, i < j → Sum.inr j ∉ S) := by rfl
@[simp, grind =] theorem isOrderedCliqueExtension_iff (H : SimpleGraph W) {c : ℕ}
    (E : W → Fin c → Prop) : IsOrderedCliqueExtension H E ↔ (cliqueExtension H E).Colorable c ∧
      ∀ i : Fin c, ∃ S : Finset (W ⊕ Fin c), (cliqueExtension H E).IsNClique c S ∧
        Sum.inr i ∈ S ∧ ∀ j : Fin c, i < j → Sum.inr j ∉ S := by rfl
theorem IsOrderedCliqueExtension.colorable {H : SimpleGraph W} {c : ℕ} {E : W → Fin c → Prop}
    (h : IsOrderedCliqueExtension H E) : (cliqueExtension H E).Colorable c :=
  ((isOrderedCliqueExtension_iff H E).mp h).1
theorem IsOrderedCliqueExtension.chromaticNumber_eq {H : SimpleGraph W} {c : ℕ}
    {E : W → Fin c → Prop} (h : IsOrderedCliqueExtension H E) :
    (cliqueExtension H E).chromaticNumber = (c : ℕ) :=
  (cliqueExtension_colorable_iff_chromaticNumber_eq H E).mp h.colorable

private lemma isOrderedCliqueExtension_of_iso {A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} {c : ℕ} {EA : A → Fin c → Prop} {EB : B → Fin c → Prop}
    (φ : cliqueExtension GA EA ≃g cliqueExtension GB EB)
    (hφ : ∀ i : Fin c, φ (.inr i) = .inr i) (h : IsOrderedCliqueExtension GA EA) :
    IsOrderedCliqueExtension GB EB := by
  classical
  rcases (isOrderedCliqueExtension_iff GA EA).mp h with ⟨hcol, hcl⟩
  refine (isOrderedCliqueExtension_iff GB EB).mpr ⟨(colorable_congr φ).mp hcol, fun i ↦ ?_⟩
  obtain ⟨S, hS, hiS, hno⟩ := hcl i
  refine ⟨S.map φ.toEquiv.toEmbedding, ⟨fun x hx y hy hxy ↦ ?_, by simp [hS.card_eq]⟩,
    by simpa [hφ i] using Finset.mem_map_of_mem φ.toEquiv.toEmbedding hiS, fun j hij hm ↦ ?_⟩
  · rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact φ.map_rel_iff.mpr (hS.isClique ha hb fun hab ↦ hxy (congrArg φ hab))
  · rcases Finset.mem_map.mp hm with ⟨u, huS, hu⟩
    exact hno j hij (φ.injective (hu.trans (hφ j).symm) ▸ huS)

theorem isOrderedCliqueExtension_congr {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) {c : ℕ} {E₁ : W₁ → Fin c → Prop} {E₂ : W₂ → Fin c → Prop}
    (hE : ∀ w i, E₁ w i ↔ E₂ (e w) i) :
    IsOrderedCliqueExtension H₁ E₁ ↔ IsOrderedCliqueExtension H₂ E₂ :=
  let iso := cliqueExtensionIso e hE
  ⟨isOrderedCliqueExtension_of_iso iso (fun _ ↦ rfl),
    isOrderedCliqueExtension_of_iso iso.symm (fun _ ↦ iso.symm_apply_eq.mpr rfl)⟩

/-- `X : Set W` is a **clique-extension support** for `(H, E)` if `X` is a clique in `H` and
all cross-edges `E w i` satisfy `w ∈ X`. -/
def IsCliqueExtensionSupport (H : SimpleGraph W) {c : ℕ} (E : W → Fin c → Prop) (X : Set W) :
    Prop := H.IsClique X ∧ ∀ w : W, ∀ i : Fin c, E w i → w ∈ X

theorem isCliqueExtensionSupport_def (H : SimpleGraph W) {c : ℕ} (E : W → Fin c → Prop)
    (X : Set W) : IsCliqueExtensionSupport H E X =
      (H.IsClique X ∧ ∀ w : W, ∀ i : Fin c, E w i → w ∈ X) := by rfl
@[simp, grind =] theorem isCliqueExtensionSupport_iff (H : SimpleGraph W) {c : ℕ}
    (E : W → Fin c → Prop) (X : Set W) : IsCliqueExtensionSupport H E X ↔
      H.IsClique X ∧ ∀ w : W, ∀ i : Fin c, E w i → w ∈ X := by rfl
theorem isCliqueExtensionSupport_congr {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) {c : ℕ} {E₁ : W₁ → Fin c → Prop} {E₂ : W₂ → Fin c → Prop}
    (hE : ∀ w i, E₁ w i ↔ E₂ (e w) i) {X₁ : Set W₁} {X₂ : Set W₂}
    (hX : ∀ w : W₁, w ∈ X₁ ↔ e w ∈ X₂) :
    IsCliqueExtensionSupport H₁ E₁ X₁ ↔ IsCliqueExtensionSupport H₂ E₂ X₂ := by
  have hX' (w₂ : W₂) : w₂ ∈ X₂ ↔ e.symm w₂ ∈ X₁ := by
    simpa [e.apply_symm_apply] using (hX (e.symm w₂)).symm
  rw [isCliqueExtensionSupport_iff, isCliqueExtensionSupport_iff]
  refine ⟨fun ⟨hcl, hsup⟩ ↦ ⟨fun u hu v hv huv ↦ (by
      simpa [e.apply_symm_apply] using
        e.symm.map_rel_iff.mp (hcl ((hX' u).mp hu) ((hX' v).mp hv) (e.symm.injective.ne huv))),
      fun w₂ i hw ↦ (hX' w₂).mpr (hsup _ i ((hE _ i).mpr (by simpa using hw)))⟩,
    fun ⟨hcl, hsup⟩ ↦ ⟨fun u hu v hv huv ↦ e.map_rel_iff.mp
        (hcl ((hX u).mp hu) ((hX v).mp hv) (e.injective.ne huv)),
      fun w₁ i hw ↦ (hX w₁).mpr (hsup _ i ((hE w₁ i).mp hw))⟩⟩

/-- Non-vacuity witness: extending `K₂` by `K₂` with matching edges `w = i`. -/
theorem isOrderedCliqueExtension_top_fin_two_witness :
    let E : Fin 2 → Fin 2 → Prop := fun w i ↦ w = i
    IsOrderedCliqueExtension (⊤ : SimpleGraph (Fin 2)) E ∧
      IsCliqueExtensionSupport (⊤ : SimpleGraph (Fin 2)) E Set.univ := by
  intro E
  refine ⟨(isOrderedCliqueExtension_iff _ _).mpr ⟨⟨Coloring.mk
      (Sum.elim (fun w ↦ w) (fun i ↦ 1 - i)) ?_⟩, ?_⟩,
    (isCliqueExtensionSupport_iff _ _ _).mpr ⟨fun _ _ _ _ h ↦ h, fun _ _ _ ↦ trivial⟩⟩
  · rintro (w₁ | i₁) (w₂ | i₂) h
    · exact (cliqueExtension_adj_inl_inl _ _ _ _).mp h
    · obtain rfl := (cliqueExtension_adj_inl_inr _ _ _ _).mp h; fin_cases w₁ <;> decide
    · obtain rfl := (cliqueExtension_adj_inr_inl _ _ _ _).mp h; fin_cases w₂ <;> decide
    · have := (cliqueExtension_adj_inr_inr _ _ _ _).mp h
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · intro i; refine ⟨{.inl i, .inr i}, ⟨fun x hx y hy hxy ↦ ?_, Finset.card_pair (by simp)⟩,
      by simp, fun j hij ↦ by simp [hij.ne.symm]⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [E]
end Papers.arxiv_2012_12646
