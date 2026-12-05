module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture",
arXiv:2011.14394 (v1), https://arxiv.org/abs/2011.14394v1. Original paper copyright (c) 2020
Charbel Bou Hanna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.TournamentPath

/-!
# Tournament Type $T^+_4$, Path Reversals, and Block Decompositions

Foundational tournament and oriented-path definitions, path reversals and arc flips, block
decompositions, and first-block extraction for oriented paths in tournaments, supporting the
formalization of Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's
Conjecture" (`arXiv:2011.14394v1`).

## Main declarations

- `Papers.arxiv_2011_14394.tFourPlus`, `Papers.arxiv_2011_14394.IsTFourPlus`,
  `Papers.arxiv_2011_14394.isTFourPlus_iff_exists_source_induce_cyc`,
  `Papers.arxiv_2011_14394.isTFourPlus_reverse_iff_exists_sink_induce_cyc`
- `Papers.arxiv_2011_14394.reverseDirs`, `Papers.arxiv_2011_14394.flipDirs`,
  `Papers.arxiv_2011_14394.revFlipDirs`, `Papers.arxiv_2011_14394.isoOrientedPathReverseDirs`,
  `Papers.arxiv_2011_14394.containsCopy_orientedPath_flipDirs_same_iff`,
  `Papers.arxiv_2011_14394.containsCopy_orientedPath_revFlipDirs_iff`
- `Papers.arxiv_2011_14394.pPlusOneTwo`, `Papers.arxiv_2011_14394.pMinusOneTwo`,
  `Papers.arxiv_2011_14394.blockDirsList`, `Papers.arxiv_2011_14394.blockDirs`,
  `Papers.arxiv_2011_14394.orientedPathOfBlocks`, `Papers.arxiv_2011_14394.directedDirs`,
  `Papers.arxiv_2011_14394.firstBlockLen`, `Papers.arxiv_2011_14394.firstBlockLen_spec`

## Source correspondence

- `arXiv:2011.14394v1` (`Thesis.tex`, Sections 1–2): $T^+_4$ (`tFourPlus`, `IsTFourPlus`,
  `isTFourPlus_iff_exists_source_induce_cyc`, `isTFourPlus_reverse_iff_exists_sink_induce_cyc`);
  $\widetilde{P}$, $\overline{P}$, $\overline{\widetilde{P}}$, $\overline{D}$ (`reverseDirs`,
  `isoOrientedPathReverseDirs`, `flipDirs`, `revFlipDirs`,
  `containsCopy_orientedPath_flipDirs_same_iff`, `containsCopy_orientedPath_revFlipDirs_iff`);
  blocks $P^\pm(b_1, \dots, b_m)$, $P^\pm(1, 2)$, directed paths, and first-block length
  (`blockDirsList`, `blockDirs`, `orientedPathOfBlocks`, `pPlusOneTwo`, `pMinusOneTwo`,
  `directedDirs`, `firstBlockLen`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

/-! ### Section 1: The 4-Tournament `tFourPlus` (`T^+_4`) -/

section TFourPlus

/-- The canonical 4-vertex tournament `T^+_4`, consisting of a source `0` dominating a cyclic
triangle `1 → 2 → 3 → 1`. -/
def tFourPlus : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
lemma tFourPlus_def :
    tFourPlus = ⟨fun u v ↦
      (u = 0 ∧ v ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)⟩ := by rfl
@[simp, grind =] theorem tFourPlus_adj (u v : Fin 4) :
    tFourPlus.Adj u v ↔
      (u = 0 ∧ v ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by rfl
/-- Decidable adjacency instance for `tFourPlus`. -/
instance instDecidableRelTFourPlusAdj : DecidableRel tFourPlus.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)))

/-- `tFourPlus` is a tournament on `Fin 4`. -/
theorem isTournament_tFourPlus : tFourPlus.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨by decide, fun u v hne ↦ ?_⟩; fin_cases u <;> fin_cases v <;> simp_all
/-- Vertex `0` has indegree `0` in `tFourPlus`. -/
theorem inDegree_zero_tFourPlus : tFourPlus.inDegree 0 = 0 := by
  rw [inDegree_eq_zero_iff]; decide
/-- Deleting vertex `0` from `tFourPlus` yields a digraph isomorphic to `cycTournamentFinThree`. -/
theorem induce_compl_zero_iso_cycTournamentFinThree :
    Nonempty ((tFourPlus.induce ({0}ᶜ : Set (Fin 4))).Iso cycTournamentFinThree) := by
  refine ⟨⟨{
    toFun := fun x ↦ ⟨x.1.val - 1, by
      have hxlt := x.1.isLt; have hx0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h); omega⟩
    invFun := fun y ↦ ⟨⟨y.val + 1, by omega⟩, fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv⟩
    left_inv := fun x ↦ Subtype.ext (Fin.ext (by
      have hx0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h); dsimp; omega))
    right_inv := fun y ↦ Fin.ext (by simp) }, fun {x y} ↦ ?_⟩⟩
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  simp only [Equiv.coe_fn_mk, induce_adj, tFourPlus_adj, cycTournamentFinThree_adj,
    Set.mem_compl_iff, Set.mem_singleton_iff] at hx hy ⊢
  fin_cases x <;> fin_cases y <;> simp_all

/-- A digraph `D` is of type `T^+_4` (`IsTFourPlus`) if it is isomorphic to `tFourPlus`. -/
def IsTFourPlus {V : Type*} (D : Digraph V) : Prop := Nonempty (D.Iso tFourPlus)
lemma isTFourPlus_def {V : Type*} (D : Digraph V) :
    IsTFourPlus D = Nonempty (D.Iso tFourPlus) := by rfl
@[grind =] theorem isTFourPlus_iff {V : Type*} {D : Digraph V} :
    IsTFourPlus D ↔ Nonempty (D.Iso tFourPlus) := by rfl
/-- `tFourPlus` satisfies `IsTFourPlus`. -/
theorem isTFourPlus_tFourPlus : IsTFourPlus tFourPlus := ⟨RelIso.refl _⟩
/-- Every digraph satisfying `IsTFourPlus` is a tournament. -/
theorem IsTFourPlus.isTournament {V : Type*} {D : Digraph V} (h : IsTFourPlus D) :
    D.IsTournament := let ⟨φ⟩ := h; φ.isTournament_iff.mpr isTournament_tFourPlus
/-- Digraph isomorphisms preserve and reflect `IsTFourPlus`. -/
theorem isTFourPlus_iff_of_iso {U V : Type*} {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    IsTFourPlus D ↔ IsTFourPlus E := ⟨fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

/-- A `4`-vertex tournament `D` satisfies `IsTFourPlus` if and only if it has an indegree-`0`
vertex whose complement induces a cyclic triangle isomorphic to `cycTournamentFinThree`. -/
theorem isTFourPlus_iff_exists_source_induce_cyc {V : Type*} [Fintype V] {D : Digraph V}
    (hcard : Fintype.card V = 4) (hD : D.IsTournament) :
    IsTFourPlus D ↔
      ∃ v : V, D.inDegree v = 0 ∧
        Nonempty ((D.induce ({v}ᶜ : Set V)).Iso cycTournamentFinThree) := by
  classical
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.symm 0, ?_, ?_⟩
    · have hin := φ.inDegree_eq (φ.symm 0)
      rw [φ.apply_symm_apply, inDegree_zero_tFourPlus] at hin; exact hin.symm
    · have himg : φ '' ({φ.symm 0}ᶜ : Set V) = ({0}ᶜ : Set (Fin 4)) := by
        ext y; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨x, hx, heq⟩ hy0 ↦ hx (by rw [← hy0, ← heq, φ.symm_apply_apply]),
          fun hy ↦ ⟨φ.symm y, fun hEq ↦ hy (by simpa using congrArg φ hEq), φ.apply_symm_apply y⟩⟩
      obtain ⟨χ⟩ := induce_compl_zero_iso_cycTournamentFinThree
      exact ⟨(φ.induce himg).trans χ⟩
  · rintro ⟨v, hv, ⟨ψ⟩⟩
    obtain ⟨χ⟩ := induce_compl_zero_iso_cycTournamentFinThree
    let η := ψ.trans χ.symm
    let f : V → Fin 4 := fun x ↦ if hx : x = v then 0 else (η ⟨x, hx⟩).1
    have hfinj : Function.Injective f := fun x y hxy ↦ by
      by_cases hx : x = v <;> by_cases hy : y = v
      · exact hx.trans hy.symm
      · simp only [f, hx, hy, ↓reduceDIte] at hxy; exact ((η ⟨y, hy⟩).2 hxy.symm).elim
      · simp only [f, hx, hy, ↓reduceDIte] at hxy; exact ((η ⟨x, hx⟩).2 hxy).elim
      · simp only [f, hx, hy, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (η.injective (Subtype.ext hxy))
    let e : V ≃ Fin 4 := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, hcard.trans (Fintype.card_fin 4).symm⟩)
    refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩
    change tFourPlus.Adj (f x) (f y) ↔ D.Adj x y
    by_cases hx : x = v <;> by_cases hy : y = v
    · rw [hx, hy]; simp [f, hD.isLoopless.not_adj_self]
    · have hfx : f x = 0 := by simp [f, hx]
      have hfy : f y ≠ 0 := fun h0 ↦ (η ⟨y, hy⟩).2 (by simpa [f, hy] using h0)
      rw [hfx, tFourPlus_adj]; simp [hfy, hx, hD.inDegree_eq_zero_iff_forall_ne_adj.mp hv y hy]
    · have hfx : f x ≠ 0 := fun h0 ↦ (η ⟨x, hx⟩).2 (by simpa [f, hx] using h0)
      have hfy : f y = 0 := by simp [f, hy]
      rw [hfy, tFourPlus_adj]; simp [hfx, hy, inDegree_eq_zero_iff.mp hv x]
    · simp only [f, hx, hy, ↓reduceDIte]
      simpa [induce_adj] using η.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)

/-- `cycTournamentFinThree.reverse` is isomorphic to `cycTournamentFinThree`. -/
theorem iso_cycTournamentFinThree_reverse :
    Nonempty (cycTournamentFinThree.reverse.Iso cycTournamentFinThree) := by
  refine ⟨⟨Equiv.neg (Fin 3), fun {u v} ↦ ?_⟩⟩
  simp only [Equiv.neg_apply, reverse_adj, cycTournamentFinThree_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- For a `4`-vertex tournament `D`, `D.reverse` satisfies `IsTFourPlus` if and only if `D` has an
outdegree-`0` vertex whose complement induces a cyclic triangle isomorphic to
`cycTournamentFinThree`. -/
theorem isTFourPlus_reverse_iff_exists_sink_induce_cyc {V : Type*} [Fintype V] {D : Digraph V}
    (hcard : Fintype.card V = 4) (hD : D.IsTournament) :
    IsTFourPlus D.reverse ↔
      ∃ v : V, D.outDegree v = 0 ∧
        Nonempty ((D.induce ({v}ᶜ : Set V)).Iso cycTournamentFinThree) := by
  rw [isTFourPlus_iff_exists_source_induce_cyc hcard (isTournament_reverse_iff.mpr hD)]
  obtain ⟨χ⟩ := iso_cycTournamentFinThree_reverse
  refine exists_congr fun v ↦ and_congr (by simp) ⟨fun ⟨ψ⟩ ↦ ?_, fun ⟨ψ⟩ ↦ ?_⟩
  · exact ⟨(RelIso.mk ψ.toEquiv fun {x y} ↦ by
      simpa [reverse_adj, induce_adj] using ψ.map_rel_iff (a := y) (b := x)).trans χ⟩
  · exact ⟨(RelIso.mk ψ.toEquiv fun {x y} ↦ by
      simpa [reverse_adj, induce_adj] using ψ.map_rel_iff (a := y) (b := x)).trans χ⟩
end TFourPlus

/-! ### Section 2: Path Reversals, Flips, Block Structure, and First-Block Extraction -/

section ReversalsAndBlocks

/-- Reverse vertex traversal order (`\widetilde{P}`): `reverseDirs dirs i = !dirs i.rev`. -/
def reverseDirs {k : ℕ} (dirs : Fin k → Bool) : Fin k → Bool := fun i ↦ !dirs i.rev
lemma reverseDirs_def {k : ℕ} (dirs : Fin k → Bool) :
    reverseDirs dirs = fun i ↦ !dirs i.rev := by rfl
@[simp, grind =] theorem reverseDirs_apply {k : ℕ} (dirs : Fin k → Bool) (i : Fin k) :
    reverseDirs dirs i = !dirs i.rev := by rfl
@[simp] theorem reverseDirs_reverseDirs {k : ℕ} (dirs : Fin k → Bool) :
    reverseDirs (reverseDirs dirs) = dirs := by funext i; simp
/-- Flip all arc orientations (`\overline{P}`): `flipDirs dirs i = !dirs i`. -/
def flipDirs {k : ℕ} (dirs : Fin k → Bool) : Fin k → Bool := fun i ↦ !dirs i
lemma flipDirs_def {k : ℕ} (dirs : Fin k → Bool) : flipDirs dirs = fun i ↦ !dirs i := by rfl
@[simp, grind =] theorem flipDirs_apply {k : ℕ} (dirs : Fin k → Bool) (i : Fin k) :
    flipDirs dirs i = !dirs i := by rfl
@[simp] theorem flipDirs_flipDirs {k : ℕ} (dirs : Fin k → Bool) :
    flipDirs (flipDirs dirs) = dirs := by funext i; simp
theorem flipDirs_reverseDirs {k : ℕ} (dirs : Fin k → Bool) :
    flipDirs (reverseDirs dirs) = reverseDirs (flipDirs dirs) := by rfl
/-- Simultaneously reverse vertex order and flip all arcs (`\overline{\widetilde{P}}`). -/
def revFlipDirs {k : ℕ} (dirs : Fin k → Bool) : Fin k → Bool := flipDirs (reverseDirs dirs)
lemma revFlipDirs_def {k : ℕ} (dirs : Fin k → Bool) :
    revFlipDirs dirs = flipDirs (reverseDirs dirs) := by rfl
theorem revFlipDirs_eq_reverseDirs_flipDirs {k : ℕ} (dirs : Fin k → Bool) :
    revFlipDirs dirs = reverseDirs (flipDirs dirs) := by rfl
@[simp, grind =] theorem revFlipDirs_apply {k : ℕ} (dirs : Fin k → Bool) (i : Fin k) :
    revFlipDirs dirs i = dirs i.rev := by simp [revFlipDirs_def]
@[simp] theorem revFlipDirs_revFlipDirs {k : ℕ} (dirs : Fin k → Bool) :
    revFlipDirs (revFlipDirs dirs) = dirs := by funext i; simp
/-- `Fin.rev` maps arcs of `orientedPath k dirs` to arcs of `orientedPath k (reverseDirs dirs)`. -/
theorem orientedPath_reverseDirs_adj_of_adj {k : ℕ} (dirs : Fin k → Bool)
    {i j : Fin (k + 1)} (hij : (orientedPath k dirs).Adj i j) :
    (orientedPath k (reverseDirs dirs)).Adj i.rev j.rev := by
  rw [orientedPath_adj] at hij ⊢
  rcases hij with ⟨hi, _, hd⟩ | ⟨hj, _, hd⟩
  · have hjv : j.rev.val < k := by rw [Fin.val_rev]; have := j.isLt; omega
    refine .inr ⟨hjv, by rw [Fin.val_rev, Fin.val_rev]; omega, ?_⟩
    rw [reverseDirs_apply, show (⟨j.rev.val, hjv⟩ : Fin k).rev = ⟨i.val, hi⟩ from
      Fin.ext (by simp [Fin.val_rev]; omega), hd]; rfl
  · have hiv : i.rev.val < k := by rw [Fin.val_rev]; have := i.isLt; omega
    refine .inl ⟨hiv, by rw [Fin.val_rev, Fin.val_rev]; omega, ?_⟩
    rw [reverseDirs_apply, show (⟨i.rev.val, hiv⟩ : Fin k).rev = ⟨j.val, hj⟩ from
      Fin.ext (by simp [Fin.val_rev]; omega), hd]; rfl

/-- Canonical isomorphism between `orientedPath k dirs` and `orientedPath k (reverseDirs dirs)`
sending `i ↦ i.rev`. -/
def isoOrientedPathReverseDirs (k : ℕ) (dirs : Fin k → Bool) :
    (orientedPath k dirs).Iso (orientedPath k (reverseDirs dirs)) where
  toEquiv := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  map_rel_iff' := fun {i j} ↦
    ⟨fun h ↦ by
      simpa [Fin.rev_rev, reverseDirs_reverseDirs] using
        orientedPath_reverseDirs_adj_of_adj (reverseDirs dirs) h,
     orientedPath_reverseDirs_adj_of_adj dirs⟩
@[simp] theorem isoOrientedPathReverseDirs_apply (k : ℕ) (dirs : Fin k → Bool)
    (i : Fin (k + 1)) : isoOrientedPathReverseDirs k dirs i = i.rev := by rfl
@[simp] theorem isoOrientedPathReverseDirs_symm_apply (k : ℕ) (dirs : Fin k → Bool)
    (i : Fin (k + 1)) : (isoOrientedPathReverseDirs k dirs).symm i = i.rev := by rfl

/-- A digraph `D` contains a copy of `orientedPath k (reverseDirs dirs)` iff it contains a copy
of `orientedPath k dirs`. -/
theorem containsCopy_orientedPath_reverseDirs_iff {V : Type*} (D : Digraph V) {k : ℕ}
    (dirs : Fin k → Bool) :
    (orientedPath k (reverseDirs dirs)).ContainsCopy D ↔ (orientedPath k dirs).ContainsCopy D :=
  (isoOrientedPathReverseDirs k dirs).containsCopy_iff_left.symm
/-- Reversing all bits of `dirs` yields the converse digraph `(orientedPath k dirs).reverse`. -/
theorem orientedPath_flipDirs_eq_reverse (k : ℕ) (dirs : Fin k → Bool) :
    orientedPath k (flipDirs dirs) = (orientedPath k dirs).reverse := by
  rw [orientedPath_reverse]; rfl
/-- `D.reverse` contains a copy of `orientedPath k (flipDirs dirs)` iff `D` contains a copy of
`orientedPath k dirs`. -/
theorem containsCopy_orientedPath_flipDirs_iff {V : Type*} (D : Digraph V) {k : ℕ}
    (dirs : Fin k → Bool) :
    (orientedPath k (flipDirs dirs)).ContainsCopy D.reverse ↔
      (orientedPath k dirs).ContainsCopy D := by
  rw [orientedPath_flipDirs_eq_reverse, containsCopy_reverse_iff]
/-- In any finite tournament `D`, `orientedPath k (flipDirs dirs)` embeds in `D` if and only if
`orientedPath k dirs` embeds in `D`. -/
theorem containsCopy_orientedPath_flipDirs_same_iff {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {k : ℕ} (dirs : Fin k → Bool) :
    (orientedPath k (flipDirs dirs)).ContainsCopy D ↔ (orientedPath k dirs).ContainsCopy D := by
  rw [← hD.containsCopy_orientedPath_reverse_iff, containsCopy_orientedPath_flipDirs_iff]
/-- `D.reverse` contains a copy of `orientedPath k (revFlipDirs dirs)` iff `D` contains a copy of
`orientedPath k dirs`. -/
theorem containsCopy_orientedPath_revFlipDirs_reverse_iff {V : Type*} (D : Digraph V) {k : ℕ}
    (dirs : Fin k → Bool) :
    (orientedPath k (revFlipDirs dirs)).ContainsCopy D.reverse ↔
      (orientedPath k dirs).ContainsCopy D := by
  rw [revFlipDirs_def, containsCopy_orientedPath_flipDirs_iff,
    containsCopy_orientedPath_reverseDirs_iff]
/-- In any finite tournament `D`, `orientedPath k (revFlipDirs dirs)` embeds in `D` if and only if
`orientedPath k dirs` embeds in `D`. -/
theorem containsCopy_orientedPath_revFlipDirs_iff {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {k : ℕ} (dirs : Fin k → Bool) :
    (orientedPath k (revFlipDirs dirs)).ContainsCopy D ↔ (orientedPath k dirs).ContainsCopy D := by
  rw [revFlipDirs_def, containsCopy_orientedPath_flipDirs_same_iff hD,
    containsCopy_orientedPath_reverseDirs_iff]

/-- `orientedPath k (reverseDirs dirs)` is anti-directed iff `orientedPath k dirs` is. -/
theorem isAntiDirected_orientedPath_reverseDirs_iff {k : ℕ} {dirs : Fin k → Bool} :
    (orientedPath k (reverseDirs dirs)).IsAntiDirected ↔ (orientedPath k dirs).IsAntiDirected := by
  let φ := isoOrientedPathReverseDirs k dirs
  refine ⟨fun h u v w ⟨huv, hvw⟩ ↦
    h (φ u) (φ v) (φ w) ⟨φ.map_rel_iff.mpr huv, φ.map_rel_iff.mpr hvw⟩, fun h u v w ⟨huv, hvw⟩ ↦ ?_⟩
  obtain ⟨u', rfl⟩ := φ.surjective u; obtain ⟨v', rfl⟩ := φ.surjective v
  obtain ⟨w', rfl⟩ := φ.surjective w
  exact h u' v' w' ⟨φ.map_rel_iff.mp huv, φ.map_rel_iff.mp hvw⟩
/-- `orientedPath k (flipDirs dirs)` is anti-directed iff `orientedPath k dirs` is. -/
theorem isAntiDirected_orientedPath_flipDirs_iff {k : ℕ} {dirs : Fin k → Bool} :
    (orientedPath k (flipDirs dirs)).IsAntiDirected ↔ (orientedPath k dirs).IsAntiDirected := by
  rw [orientedPath_flipDirs_eq_reverse, isAntiDirected_reverse_iff]
/-- `orientedPath k (revFlipDirs dirs)` is anti-directed iff `orientedPath k dirs` is. -/
theorem isAntiDirected_orientedPath_revFlipDirs_iff {k : ℕ} {dirs : Fin k → Bool} :
    (orientedPath k (revFlipDirs dirs)).IsAntiDirected ↔ (orientedPath k dirs).IsAntiDirected := by
  rw [revFlipDirs_def, isAntiDirected_orientedPath_flipDirs_iff,
    isAntiDirected_orientedPath_reverseDirs_iff]

/-- The 4-vertex path `P^+(1, 2)` with edge directions `![true, false, false]`. -/
def pPlusOneTwo : Fin 3 → Bool := ![true, false, false]
lemma pPlusOneTwo_def : pPlusOneTwo = ![true, false, false] := by rfl
@[simp] theorem pPlusOneTwo_zero : pPlusOneTwo 0 = true := by rfl
@[simp] theorem pPlusOneTwo_one : pPlusOneTwo 1 = false := by rfl
@[simp] theorem pPlusOneTwo_two : pPlusOneTwo 2 = false := by rfl
/-- The 4-vertex path `P^-(1, 2)` with edge directions `![false, true, true]`. -/
def pMinusOneTwo : Fin 3 → Bool := ![false, true, true]
lemma pMinusOneTwo_def : pMinusOneTwo = ![false, true, true] := by rfl
@[simp] theorem pMinusOneTwo_zero : pMinusOneTwo 0 = false := by rfl
@[simp] theorem pMinusOneTwo_one : pMinusOneTwo 1 = true := by rfl
@[simp] theorem pMinusOneTwo_two : pMinusOneTwo 2 = true := by rfl
@[simp] theorem flipDirs_pPlusOneTwo : flipDirs pPlusOneTwo = pMinusOneTwo := by
  funext i; fin_cases i <;> rfl
@[simp] theorem flipDirs_pMinusOneTwo : flipDirs pMinusOneTwo = pPlusOneTwo := by
  funext i; fin_cases i <;> rfl

/-- Edge-direction list associated to alternating block lengths `bs : List ℕ` starting with
orientation bit `b`. -/
@[expose] def blockDirsList : Bool → List ℕ → List Bool
  | _, [] => []
  | b, n :: ns => List.replicate n b ++ blockDirsList (!b) ns
@[simp] theorem blockDirsList_nil (b : Bool) : blockDirsList b [] = [] := rfl
@[simp] theorem blockDirsList_cons (b : Bool) (n : ℕ) (ns : List ℕ) :
    blockDirsList b (n :: ns) = List.replicate n b ++ blockDirsList (!b) ns := rfl
@[simp] theorem length_blockDirsList (b : Bool) (bs : List ℕ) :
    (blockDirsList b bs).length = bs.sum := by
  induction bs generalizing b with
  | nil => simp
  | cons n ns ih => simp [ih]

/-- Direction tuple `Fin (blockDirsList b bs).length → Bool` for block decomposition `(b, bs)`. -/
def blockDirs (b : Bool) (bs : List ℕ) : Fin (blockDirsList b bs).length → Bool :=
  fun i ↦ (blockDirsList b bs)[i]
lemma blockDirs_def (b : Bool) (bs : List ℕ) :
    blockDirs b bs = fun i ↦ (blockDirsList b bs)[i] := by rfl
@[simp, grind =] theorem blockDirs_apply (b : Bool) (bs : List ℕ)
    (i : Fin (blockDirsList b bs).length) : blockDirs b bs i = (blockDirsList b bs)[i] := by rfl
/-- The oriented path `P^+(b_1, ..., b_m)` (`b = true`) or `P^-(b_1, ..., b_m)` (`b = false`). -/
def orientedPathOfBlocks (b : Bool) (bs : List ℕ) :
    Digraph (Fin ((blockDirsList b bs).length + 1)) :=
  orientedPath (blockDirsList b bs).length (blockDirs b bs)
lemma orientedPathOfBlocks_def (b : Bool) (bs : List ℕ) :
    orientedPathOfBlocks b bs =
      orientedPath (blockDirsList b bs).length (blockDirs b bs) := by rfl
/-- `pPlusOneTwo` equals the block direction tuple for `P^+(1, 2)`. -/
theorem pPlusOneTwo_eq_blockDirs : pPlusOneTwo = blockDirs true [1, 2] := by
  funext i; fin_cases i <;> rfl
/-- `pMinusOneTwo` equals the block direction tuple for `P^-(1, 2)`. -/
theorem pMinusOneTwo_eq_blockDirs : pMinusOneTwo = blockDirs false [1, 2] := by
  funext i; fin_cases i <;> rfl
/-- `orientedPath 3 pPlusOneTwo` coincides with `orientedPathOfBlocks true [1, 2]`. -/
theorem orientedPath_pPlusOneTwo :
    orientedPath 3 pPlusOneTwo = orientedPathOfBlocks true [1, 2] := by
  rw [orientedPathOfBlocks_def]; exact congrArg (orientedPath 3) pPlusOneTwo_eq_blockDirs
/-- `orientedPath 3 pMinusOneTwo` coincides with `orientedPathOfBlocks false [1, 2]`. -/
theorem orientedPath_pMinusOneTwo :
    orientedPath 3 pMinusOneTwo = orientedPathOfBlocks false [1, 2] := by
  rw [orientedPathOfBlocks_def]; exact congrArg (orientedPath 3) pMinusOneTwo_eq_blockDirs

/-- The constant direction tuple of length `k` with all edges oriented according to `b`. -/
def directedDirs (b : Bool) (k : ℕ) : Fin k → Bool := fun _ ↦ b
lemma directedDirs_def (b : Bool) (k : ℕ) : directedDirs b k = fun _ ↦ b := by rfl
@[simp, grind =] theorem directedDirs_apply (b : Bool) (k : ℕ) (i : Fin k) :
    directedDirs b k i = b := by rfl
@[simp] theorem flipDirs_directedDirs (b : Bool) (k : ℕ) :
    flipDirs (directedDirs b k) = directedDirs (!b) k := by rfl
@[simp] theorem reverseDirs_directedDirs (b : Bool) (k : ℕ) :
    reverseDirs (directedDirs b k) = directedDirs (!b) k := by rfl
@[simp] theorem revFlipDirs_directedDirs (b : Bool) (k : ℕ) :
    revFlipDirs (directedDirs b k) = directedDirs b k := by funext i; simp
/-- A direction tuple is directed iff it equals `directedDirs true k` or `directedDirs false k`. -/
@[simp] theorem isDirectedDirs_iff_eq_directedDirs {k : ℕ} {dirs : Fin k → Bool} :
    IsDirectedDirs k dirs ↔ dirs = directedDirs true k ∨ dirs = directedDirs false k := by
  rw [isDirectedDirs_iff]
  refine ⟨fun h ↦ h.elim (fun ht ↦ .inl (funext ht)) (fun hf ↦ .inr (funext hf)),
    fun h ↦ h.elim (fun h1 ↦ .inl (h1 ▸ fun _ ↦ by rfl)) (fun h2 ↦ .inr (h2 ▸ fun _ ↦ by rfl))⟩
/-- Number of consecutive indices starting at `i` on which `dirs` takes the value `true`. -/
def firstBlockLen {k : ℕ} (dirs : Fin k → Bool) (i : ℕ) : ℕ :=
  if h : i < k then if dirs ⟨i, h⟩ then 1 + firstBlockLen dirs (i + 1) else 0 else 0
termination_by k - i
private lemma firstBlockLen_unfold {k : ℕ} (dirs : Fin k → Bool) (i : ℕ) :
    firstBlockLen dirs i =
      if h : i < k then if dirs ⟨i, h⟩ then 1 + firstBlockLen dirs (i + 1) else 0 else 0 := by
  rw [firstBlockLen]
theorem firstBlockLen_of_ge {k : ℕ} (dirs : Fin k → Bool) {i : ℕ} (hi : k ≤ i) :
    firstBlockLen dirs i = 0 := by rw [firstBlockLen_unfold]; simp [hi]
theorem firstBlockLen_of_false {k : ℕ} (dirs : Fin k → Bool) {i : ℕ} (hi : i < k)
    (hf : dirs ⟨i, hi⟩ = false) : firstBlockLen dirs i = 0 := by
  rw [firstBlockLen_unfold]; simp [hi, hf]
theorem firstBlockLen_of_true {k : ℕ} (dirs : Fin k → Bool) {i : ℕ} (hi : i < k)
    (ht : dirs ⟨i, hi⟩ = true) : firstBlockLen dirs i = 1 + firstBlockLen dirs (i + 1) := by
  rw [firstBlockLen_unfold]; simp [hi, ht]
/-- If `dirs ⟨i, hi⟩ = true`, then `1 ≤ firstBlockLen dirs i`. -/
theorem one_le_firstBlockLen {k : ℕ} (dirs : Fin k → Bool) {i : ℕ} (hi : i < k)
    (hdir : dirs ⟨i, hi⟩ = true) : 1 ≤ firstBlockLen dirs i := by
  rw [firstBlockLen_of_true dirs hi hdir]; omega
/-- The forward block starting at `i ≤ k` stays within `[0, k)`. -/
theorem add_firstBlockLen_le {k : ℕ} (dirs : Fin k → Bool) :
    ∀ i : ℕ, i ≤ k → i + firstBlockLen dirs i ≤ k
  | i, hik => by
    by_cases hi : i < k
    · cases hdir : dirs ⟨i, hi⟩
      · rw [firstBlockLen_of_false dirs hi hdir]; omega
      · rw [firstBlockLen_of_true dirs hi hdir]
        have ih := add_firstBlockLen_le dirs (i + 1) hi; omega
    · rw [firstBlockLen_of_ge dirs (Nat.not_lt.mp hi)]; omega
termination_by i => k - i
/-- Maximal-block specification for `firstBlockLen dirs i`: all indices in
`[i, i + firstBlockLen dirs i)` have direction `true`, and if `i + firstBlockLen dirs i < k` then
the boundary edge has direction `false`. -/
theorem firstBlockLen_spec {k : ℕ} (dirs : Fin k → Bool) :
    ∀ i : ℕ,
      (∀ (j : ℕ), i ≤ j → j < i + firstBlockLen dirs i → ∃ hjk : j < k, dirs ⟨j, hjk⟩ = true) ∧
      (∀ h : i + firstBlockLen dirs i < k, dirs ⟨i + firstBlockLen dirs i, h⟩ = false)
  | i => by
    by_cases hi : i < k
    · cases hdir : dirs ⟨i, hi⟩
      · rw [firstBlockLen_of_false dirs hi hdir]; exact ⟨fun j hij hj ↦ by omega, fun _ ↦ hdir⟩
      · rw [firstBlockLen_of_true dirs hi hdir]
        obtain ⟨ih1, ih2⟩ := firstBlockLen_spec dirs (i + 1)
        refine ⟨fun j hij hj ↦ ?_, fun h ↦ ?_⟩
        · by_cases hjEq : j = i
          · subst hjEq; exact ⟨hi, hdir⟩
          · exact ih1 j (by omega) (by omega)
        · have h' : (i + 1) + firstBlockLen dirs (i + 1) < k := by omega
          simpa [Nat.add_assoc, Nat.add_comm] using ih2 h'
    · rw [firstBlockLen_of_ge dirs (Nat.not_lt.mp hi)]
      exact ⟨fun j hij hj ↦ by omega, fun h ↦ by omega⟩
termination_by i => k - i
/-- Every index `j ∈ [i, i + firstBlockLen dirs i)` has `dirs ⟨j, hjk⟩ = true`. -/
theorem firstBlockLen_true_of_mem {k : ℕ} (dirs : Fin k → Bool) {i j : ℕ}
    (hij : i ≤ j) (hj : j < i + firstBlockLen dirs i) (hjk : j < k) :
    dirs ⟨j, hjk⟩ = true := (firstBlockLen_spec dirs i).1 j hij hj |>.2
/-- For `i ≤ k`, `i + firstBlockLen dirs i = k` holds if and only if every edge from `i` to the
end of `dirs` has direction `true`. -/
theorem add_firstBlockLen_eq_iff {k : ℕ} (dirs : Fin k → Bool) {i : ℕ} (hik : i ≤ k) :
    i + firstBlockLen dirs i = k ↔
      ∀ (j : ℕ), i ≤ j → ∀ (hj : j < k), dirs ⟨j, hj⟩ = true := by
  refine ⟨fun heq j hij hj ↦ firstBlockLen_true_of_mem dirs hij (by omega) hj, fun hall ↦ ?_⟩
  have hle := add_firstBlockLen_le dirs i hik
  by_contra hne; have hlt : i + firstBlockLen dirs i < k := by omega
  exact Bool.false_ne_true (((firstBlockLen_spec dirs i).2 hlt).symm.trans
    (hall (i + firstBlockLen dirs i) (Nat.le_add_right _ _) hlt))

end ReversalsAndBlocks

end Papers.arxiv_2011_14394
