module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Switching for Small
   Strongly Regular Graphs", arXiv:2012.08390 (source file paper_all_srgs_v16.tex, 2022 revision),
   https://arxiv.org/abs/2012.08390. Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.PartialGeometry
public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Steiner Triple System and Bilinear Forms Seed Graphs

Strongly regular seed graphs derived from Steiner triple systems and bilinear forms over finite
fields, as used in Sections 3.2, 3.4, 3.7, and 3.10 of Ferdinand Ihringer, *Switching for Small
Strongly Regular Graphs* (`arXiv:2012.08390`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2012.08390».steinerBlockGraph`,
  `Papers.«arxiv-2012.08390».isSRGWith_steinerBlockGraph`: block-intersection graph of a Steiner
  triple system on `v ≥ 9` points and proof that it is strongly regular with parameters
  `(v * (v - 1) / 6, 3 * (v - 3) / 2, (v + 3) / 2, 9)`.
- `Papers.«arxiv-2012.08390».sts19Blocks`, `Papers.«arxiv-2012.08390».instIsSteinerTripleSts19`,
  `Papers.«arxiv-2012.08390».isSRGWith_steinerBlockGraph_sts19`: cyclic Steiner triple system of
  order `19` yielding `SRG(57, 24, 11, 9)`.
- `Papers.«arxiv-2012.08390».sts21Blocks`, `Papers.«arxiv-2012.08390».instIsSteinerTripleSts21`,
  `Papers.«arxiv-2012.08390».isSRGWith_steinerBlockGraph_sts21`: cyclic Steiner triple system of
  order `21` yielding `SRG(70, 27, 12, 9)`.
- `Papers.«arxiv-2012.08390».pg_6_6_4_compl_has_seventy_cocliques`,
  `Papers.«arxiv-2012.08390».not_compl_collinearityGraph_pg_6_6_4_of_coclique_le_sixteen`:
  70-coclique necessary condition for the complement of an `SRG(70, 27, 12, 9)` to be the
  collinearity graph of a partial geometry `pg(6, 6, 4)`.
- `Papers.«arxiv-2012.08390».bilinGraph`,
  `Papers.«arxiv-2012.08390».bilinGraph_subspace_characterization`,
  `Papers.«arxiv-2012.08390».isSRGWith_bilinGraph`,
  `Papers.«arxiv-2012.08390».isSRGWith_bilinGraph_2_3_2`,
  `Papers.«arxiv-2012.08390».isSRGWith_bilinGraph_2_2_3`: bilinear forms graph `Bilin(2, d, q)`,
  its `2`-subspace intersection characterization in `K^(2 + d)`, proof that it is strongly regular
  with parameters `(q^(2d), (q + 1)(q^d - 1), q^2 + q^d - q - 2, q(q + 1))`, and specializations
  `Bilin(2, 3, 2)` (`SRG(64, 21, 8, 6)`) and `Bilin(2, 2, 3)` (`SRG(81, 32, 13, 12)`).
-/

@[expose] public section

namespace Papers.arxiv_2012_08390

open Finset Matrix

/-! ### Part 1: Steiner Triple System Block-Intersection Graphs -/

section SteinerBlockGraph

/-- The block-intersection graph of a block family `blocks : Finset (Finset V)`: vertices are
blocks `B ∈ blocks`, and two distinct blocks are adjacent iff they share at least one point. -/
def steinerBlockGraph {V : Type*} [DecidableEq V] (blocks : Finset (Finset V)) :
    SimpleGraph {B : Finset V // B ∈ blocks} where
  Adj B₁ B₂ := B₁ ≠ B₂ ∧ (B₁.1 ∩ B₂.1).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `steinerBlockGraph`. -/
lemma steinerBlockGraph_def {V : Type*} [DecidableEq V] (blocks : Finset (Finset V)) :
    steinerBlockGraph blocks =
      { Adj := fun B₁ B₂ ↦ B₁ ≠ B₂ ∧ (B₁.1 ∩ B₂.1).Nonempty
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `steinerBlockGraph`. -/
@[simp, grind =]
lemma steinerBlockGraph_adj {V : Type*} [DecidableEq V] (blocks : Finset (Finset V))
    (B₁ B₂ : {B : Finset V // B ∈ blocks}) :
    (steinerBlockGraph blocks).Adj B₁ B₂ ↔ B₁ ≠ B₂ ∧ (B₁.1 ∩ B₂.1).Nonempty := Iff.rfl

/-- Canonical decidable adjacency for `steinerBlockGraph`. -/
instance instDecidableRelSteinerBlockGraph {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) : DecidableRel (steinerBlockGraph blocks).Adj :=
  fun B₁ B₂ ↦ inferInstanceAs (Decidable (B₁ ≠ B₂ ∧ (B₁.1 ∩ B₂.1).Nonempty))

private lemma card_blocksContaining_eq {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) [IsSteinerTriple blocks] (x : V) :
    #(SteinerTriple.blocksContaining blocks x) = (Fintype.card V - 1) / 2 := by
  have h := SteinerTriple.two_mul_card_blocksContaining blocks x
  omega

private lemma card_steinerBlockGraph_commonNeighbors_eq_filter {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) [DecidableRel (steinerBlockGraph blocks).Adj]
    (B₁ B₂ : {B : Finset V // B ∈ blocks}) :
    Fintype.card ((steinerBlockGraph blocks).commonNeighbors B₁ B₂) =
      #(blocks.filter fun C ↦
        C ≠ B₁.1 ∧ C ≠ B₂.1 ∧ (B₁.1 ∩ C).Nonempty ∧ (B₂.1 ∩ C).Nonempty) := by
  rw [← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun C : (steinerBlockGraph blocks).commonNeighbors B₁ B₂ ↦
    (⟨C.1.1, by
      have hC := C.2
      simp only [SimpleGraph.mem_commonNeighbors, steinerBlockGraph_adj] at hC
      exact Finset.mem_filter.mpr ⟨C.1.2, fun h ↦ hC.1.1 (Subtype.ext h).symm,
        fun h ↦ hC.2.1 (Subtype.ext h).symm, hC.1.2, hC.2.2⟩⟩ :
      {C // C ∈ blocks.filter fun C ↦
        C ≠ B₁.1 ∧ C ≠ B₂.1 ∧ (B₁.1 ∩ C).Nonempty ∧ (B₂.1 ∩ C).Nonempty})) ⟨?_, ?_⟩
  · intro C₁ C₂ h
    have hval : C₁.1.1 = C₂.1.1 := congrArg
      (fun C : {C // C ∈ blocks.filter fun C ↦
        C ≠ B₁.1 ∧ C ≠ B₂.1 ∧ (B₁.1 ∩ C).Nonempty ∧ (B₂.1 ∩ C).Nonempty} ↦ C.1) h
    exact Subtype.ext (Subtype.ext hval)
  · intro C
    rcases Finset.mem_filter.mp C.2 with ⟨hCb, hc1, hc2, hm1, hm2⟩
    refine ⟨⟨⟨C.1, hCb⟩, ?_⟩, Subtype.ext rfl⟩
    simp only [SimpleGraph.mem_commonNeighbors, steinerBlockGraph_adj]
    exact ⟨⟨fun h ↦ hc1 (congrArg Subtype.val h).symm, hm1⟩,
      ⟨fun h ↦ hc2 (congrArg Subtype.val h).symm, hm2⟩⟩

private lemma card_steinerBlockGraph_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) [IsSteinerTriple blocks]
    [DecidableRel (steinerBlockGraph blocks).Adj] (hv : 9 ≤ Fintype.card V)
    (B : {B : Finset V // B ∈ blocks}) :
    #((steinerBlockGraph blocks).neighborFinset B) = 3 * (Fintype.card V - 3) / 2 := by
  have hodd : Fintype.card V % 2 = 1 := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hadm :=
      SteinerTriple.isAdmissibleOrder_iff.mp (SteinerTriple.isAdmissibleOrder_card blocks)
    omega
  let N : Finset (Finset V) :=
    B.1.biUnion (fun x ↦ (SteinerTriple.blocksContaining blocks x).erase B.1)
  have hbij : #((steinerBlockGraph blocks).neighborFinset B) = #N := by
    refine Finset.card_bij (fun B' _ ↦ B'.1) (fun B' hB' ↦ ?_)
      (fun B₁ _ B₂ _ h ↦ Subtype.ext h) (fun C hC ↦ ?_)
    · simp only [SimpleGraph.mem_neighborFinset, steinerBlockGraph_adj, Finset.Nonempty] at hB'
      rcases hB' with ⟨hne, x, hx⟩
      rw [Finset.mem_inter] at hx
      exact Finset.mem_biUnion.mpr ⟨x, hx.1, Finset.mem_erase.mpr
        ⟨fun h ↦ hne (Subtype.ext h.symm), SteinerTriple.mem_blocksContaining.mpr ⟨B'.2, hx.2⟩⟩⟩
    · rcases Finset.mem_biUnion.mp hC with ⟨x, hxB, hxC⟩
      rw [Finset.mem_erase, SteinerTriple.mem_blocksContaining] at hxC
      refine ⟨⟨C, hxC.2.1⟩, ?_, rfl⟩
      simp only [SimpleGraph.mem_neighborFinset, steinerBlockGraph_adj, Finset.Nonempty]
      exact ⟨fun h ↦ hxC.1 (congrArg Subtype.val h).symm, x,
        Finset.mem_inter.mpr ⟨hxB, hxC.2.2⟩⟩
  have hdisj : Set.PairwiseDisjoint (B.1 : Set V)
      (fun x ↦ (SteinerTriple.blocksContaining blocks x).erase B.1) := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro C hC₁ hC₂
    rw [Finset.mem_erase, SteinerTriple.mem_blocksContaining] at hC₁ hC₂
    exact hC₁.1 (SteinerTriple.eq_of_mem_of_mem hC₁.2.1 B.2 hne hC₁.2.2 hC₂.2.2 hx₁ hx₂)
  rw [hbij, Finset.card_biUnion hdisj,
    Finset.sum_const_nat (m := (Fintype.card V - 1) / 2 - 1) fun x hx ↦ ?_,
    SteinerTriple.card_of_mem B.2]
  · omega
  · have hmem : B.1 ∈ SteinerTriple.blocksContaining blocks x :=
      SteinerTriple.mem_blocksContaining.mpr ⟨B.2, hx⟩
    rw [Finset.card_erase_of_mem hmem, card_blocksContaining_eq blocks x]

private lemma card_steinerBlockGraph_common_adj {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) [IsSteinerTriple blocks]
    [DecidableRel (steinerBlockGraph blocks).Adj] (hv : 9 ≤ Fintype.card V)
    {B₁ B₂ : {B : Finset V // B ∈ blocks}} (hadj : (steinerBlockGraph blocks).Adj B₁ B₂) :
    Fintype.card ((steinerBlockGraph blocks).commonNeighbors B₁ B₂) =
      (Fintype.card V + 3) / 2 := by
  have hodd : Fintype.card V % 2 = 1 := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hadm :=
      SteinerTriple.isAdmissibleOrder_iff.mp (SteinerTriple.isAdmissibleOrder_card blocks)
    omega
  rcases hadj with ⟨hne, x, hx⟩
  rw [Finset.mem_inter] at hx
  have hne_val : B₁.1 ≠ B₂.1 := fun h ↦ hne (Subtype.ext h)
  let CN : Finset (Finset V) :=
    blocks.filter fun C ↦ C ≠ B₁.1 ∧ C ≠ B₂.1 ∧ (B₁.1 ∩ C).Nonempty ∧ (B₂.1 ∩ C).Nonempty
  let throughX : Finset (Finset V) :=
    ((SteinerTriple.blocksContaining blocks x).erase B₁.1).erase B₂.1
  let offX : Finset (Finset V) := CN.filter (fun C ↦ x ∉ C)
  have hpart : #CN = #throughX + #offX := by
    have hsplit := (Finset.card_filter_add_card_filter_not (p := (x ∈ ·)) (s := CN)).symm
    have htx : CN.filter (x ∈ ·) = throughX := by
      ext C
      simp only [CN, throughX, Finset.mem_filter, Finset.mem_erase,
        SteinerTriple.mem_blocksContaining]
      exact ⟨fun ⟨⟨hCb, hc1, hc2, _, _⟩, hxC⟩ ↦ ⟨hc2, hc1, hCb, hxC⟩,
        fun ⟨hc2, hc1, hCb, hxC⟩ ↦ ⟨⟨hCb, hc1, hc2, ⟨x, Finset.mem_inter.mpr ⟨hx.1, hxC⟩⟩,
          ⟨x, Finset.mem_inter.mpr ⟨hx.2, hxC⟩⟩⟩, hxC⟩⟩
    rwa [htx] at hsplit
  have htx_card : #throughX = (Fintype.card V - 1) / 2 - 2 := by
    have hm1 : B₁.1 ∈ SteinerTriple.blocksContaining blocks x :=
      SteinerTriple.mem_blocksContaining.mpr ⟨B₁.2, hx.1⟩
    have hm2 : B₂.1 ∈ (SteinerTriple.blocksContaining blocks x).erase B₁.1 :=
      Finset.mem_erase.mpr ⟨hne_val.symm, SteinerTriple.mem_blocksContaining.mpr ⟨B₂.2, hx.2⟩⟩
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1,
      card_blocksContaining_eq blocks x]
    omega
  have hpair_ne : ∀ p ∈ (B₁.1.erase x) ×ˢ (B₂.1.erase x), p.1 ≠ p.2 := by
    intro p hp heq
    have hp' := Finset.mem_product.mp hp
    have hy1 := Finset.mem_erase.mp hp'.1
    have hy2 := Finset.mem_erase.mp hp'.2
    exact hne_val (SteinerTriple.eq_of_mem_of_mem B₁.2 B₂.2 hy1.1 hy1.2 hx.1 (heq ▸ hy2.2) hx.2)
  have hoff_card : #offX = #((B₁.1.erase x) ×ˢ (B₂.1.erase x)) := by
    symm
    refine Finset.card_bij (fun p hp ↦ SteinerTriple.blockOfPair blocks (hpair_ne p hp))
      (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_) (fun C hC ↦ ?_)
    · have hp' := Finset.mem_product.mp hp
      have hy1 := Finset.mem_erase.mp hp'.1
      have hy2 := Finset.mem_erase.mp hp'.2
      set C := SteinerTriple.blockOfPair blocks (hpair_ne p hp)
      have hCb : C ∈ blocks := SteinerTriple.blockOfPair_mem blocks _
      have hp1C : p.1 ∈ C := SteinerTriple.fst_mem_blockOfPair blocks _
      have hp2C : p.2 ∈ C := SteinerTriple.snd_mem_blockOfPair blocks _
      have hc1 : C ≠ B₁.1 := fun h ↦ hne_val
        (SteinerTriple.eq_of_mem_of_mem B₁.2 B₂.2 hy2.1 (h ▸ hp2C) hx.1 hy2.2 hx.2)
      have hc2 : C ≠ B₂.1 := fun h ↦ hne_val
        (SteinerTriple.eq_of_mem_of_mem B₁.2 B₂.2 hy1.1 hy1.2 hx.1 (h ▸ hp1C) hx.2)
      have hxC : x ∉ C := fun hxC ↦
        hc1 (SteinerTriple.eq_of_mem_of_mem hCb B₁.2 hy1.1.symm hxC hp1C hx.1 hy1.2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hCb, hc1, hc2,
        ⟨p.1, Finset.mem_inter.mpr ⟨hy1.2, hp1C⟩⟩,
        ⟨p.2, Finset.mem_inter.mpr ⟨hy2.2, hp2C⟩⟩⟩, hxC⟩
    · have hp' := Finset.mem_product.mp hp
      have hq' := Finset.mem_product.mp hq
      have hp1 := Finset.mem_erase.mp hp'.1; have hp2 := Finset.mem_erase.mp hp'.2
      have hq1 := Finset.mem_erase.mp hq'.1; have hq2 := Finset.mem_erase.mp hq'.2
      set Cp := SteinerTriple.blockOfPair blocks (hpair_ne p hp)
      have hp1C : p.1 ∈ Cp := SteinerTriple.fst_mem_blockOfPair blocks _
      have hp2C : p.2 ∈ Cp := SteinerTriple.snd_mem_blockOfPair blocks _
      have hq1C : q.1 ∈ Cp := by rw [heq]; exact SteinerTriple.fst_mem_blockOfPair blocks _
      have hq2C : q.2 ∈ Cp := by rw [heq]; exact SteinerTriple.snd_mem_blockOfPair blocks _
      refine Prod.ext (by_contra fun hne1 ↦ ?_) (by_contra fun hne2 ↦ ?_)
      · have hC_eq := SteinerTriple.eq_of_mem_of_mem
          (SteinerTriple.blockOfPair_mem blocks _) B₁.2 hne1 hp1C hq1C hp1.2 hq1.2
        exact hne_val (SteinerTriple.eq_of_mem_of_mem
          B₁.2 B₂.2 hp2.1 (hC_eq ▸ hp2C) hx.1 hp2.2 hx.2)
      · have hC_eq := SteinerTriple.eq_of_mem_of_mem
          (SteinerTriple.blockOfPair_mem blocks _) B₂.2 hne2 hp2C hq2C hp2.2 hq2.2
        exact hne_val (SteinerTriple.eq_of_mem_of_mem
          B₁.2 B₂.2 hp1.1 hp1.2 hx.1 (hC_eq ▸ hp1C) hx.2)
    · rcases Finset.mem_filter.mp hC with ⟨hCCN, hxC⟩
      rcases Finset.mem_filter.mp hCCN with ⟨hCb, _, _, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
      rw [Finset.mem_inter] at hy₁ hy₂
      exact ⟨(y₁, y₂), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ hxC (h ▸ hy₁.2),
        hy₁.1⟩, Finset.mem_erase.mpr ⟨fun h ↦ hxC (h ▸ hy₂.2), hy₂.1⟩⟩,
        (SteinerTriple.eq_blockOfPair _ hCb hy₁.2 hy₂.2).symm⟩
  have hprod_card : #((B₁.1.erase x) ×ˢ (B₂.1.erase x)) = 4 := by
    rw [Finset.card_product, Finset.card_erase_of_mem hx.1, Finset.card_erase_of_mem hx.2,
      SteinerTriple.card_of_mem B₁.2, SteinerTriple.card_of_mem B₂.2]
  rw [card_steinerBlockGraph_commonNeighbors_eq_filter, hpart, htx_card, hoff_card, hprod_card]
  omega

private lemma card_steinerBlockGraph_common_not_adj {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) [IsSteinerTriple blocks]
    [DecidableRel (steinerBlockGraph blocks).Adj]
    {B₁ B₂ : {B : Finset V // B ∈ blocks}} (hne : B₁ ≠ B₂)
    (hnadj : ¬ (steinerBlockGraph blocks).Adj B₁ B₂) :
    Fintype.card ((steinerBlockGraph blocks).commonNeighbors B₁ B₂) = 9 := by
  have hdisj : Disjoint B₁.1 B₂.1 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    hnadj ⟨hne, x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
  have hpair_ne : ∀ p ∈ B₁.1 ×ˢ B₂.1, p.1 ≠ p.2 := fun p hp heq ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp).1 (heq ▸ (Finset.mem_product.mp hp).2)
  have hbij : #(B₁.1 ×ˢ B₂.1) =
      #(blocks.filter fun C ↦
        C ≠ B₁.1 ∧ C ≠ B₂.1 ∧ (B₁.1 ∩ C).Nonempty ∧ (B₂.1 ∩ C).Nonempty) := by
    refine Finset.card_bij (fun p hp ↦ SteinerTriple.blockOfPair blocks (hpair_ne p hp))
      (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_) (fun C hC ↦ ?_)
    · have hp' := Finset.mem_product.mp hp
      set C := SteinerTriple.blockOfPair blocks (hpair_ne p hp)
      have hp1C : p.1 ∈ C := SteinerTriple.fst_mem_blockOfPair blocks _
      have hp2C : p.2 ∈ C := SteinerTriple.snd_mem_blockOfPair blocks _
      exact Finset.mem_filter.mpr ⟨SteinerTriple.blockOfPair_mem blocks _,
        fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ hp2C) hp'.2,
        fun h ↦ Finset.disjoint_left.mp hdisj hp'.1 (h ▸ hp1C),
        ⟨p.1, Finset.mem_inter.mpr ⟨hp'.1, hp1C⟩⟩, ⟨p.2, Finset.mem_inter.mpr ⟨hp'.2, hp2C⟩⟩⟩
    · have hp' := Finset.mem_product.mp hp; have hq' := Finset.mem_product.mp hq
      set Cp := SteinerTriple.blockOfPair blocks (hpair_ne p hp)
      have hp1C : p.1 ∈ Cp := SteinerTriple.fst_mem_blockOfPair blocks _
      have hp2C : p.2 ∈ Cp := SteinerTriple.snd_mem_blockOfPair blocks _
      have hq1C : q.1 ∈ Cp := by rw [heq]; exact SteinerTriple.fst_mem_blockOfPair blocks _
      have hq2C : q.2 ∈ Cp := by rw [heq]; exact SteinerTriple.snd_mem_blockOfPair blocks _
      refine Prod.ext (by_contra fun hne1 ↦ ?_) (by_contra fun hne2 ↦ ?_)
      · have hC_eq := SteinerTriple.eq_of_mem_of_mem
          (SteinerTriple.blockOfPair_mem blocks _) B₁.2 hne1 hp1C hq1C hp'.1 hq'.1
        exact Finset.disjoint_left.mp hdisj (hC_eq ▸ hp2C) hp'.2
      · have hC_eq := SteinerTriple.eq_of_mem_of_mem
          (SteinerTriple.blockOfPair_mem blocks _) B₂.2 hne2 hp2C hq2C hp'.2 hq'.2
        exact Finset.disjoint_left.mp hdisj hp'.1 (hC_eq ▸ hp1C)
    · rcases Finset.mem_filter.mp hC with ⟨hCb, _, _, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
      rw [Finset.mem_inter] at hy₁ hy₂
      exact ⟨(y₁, y₂), Finset.mem_product.mpr ⟨hy₁.1, hy₂.1⟩,
        (SteinerTriple.eq_blockOfPair _ hCb hy₁.2 hy₂.2).symm⟩
  rw [card_steinerBlockGraph_commonNeighbors_eq_filter, ← hbij, Finset.card_product,
    SteinerTriple.card_of_mem B₁.2, SteinerTriple.card_of_mem B₂.2]

/-- The block-intersection graph of a Steiner triple system on `v ≥ 9` points is a strongly
regular graph with parameters `(v * (v - 1) / 6, 3 * (v - 3) / 2, (v + 3) / 2, 9)`. -/
theorem isSRGWith_steinerBlockGraph {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) [IsSteinerTriple blocks]
    [DecidableRel (steinerBlockGraph blocks).Adj] (hv : 9 ≤ Fintype.card V) :
    (steinerBlockGraph blocks).IsSRGWith
      (Fintype.card V * (Fintype.card V - 1) / 6)
      (3 * (Fintype.card V - 3) / 2)
      ((Fintype.card V + 3) / 2)
      9 where
  card := by
    rw [Fintype.card_coe, SteinerTriple.card_blocks blocks, Nat.choose_two_right,
      Nat.div_div_eq_div_mul]
  regular B := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_steinerBlockGraph_neighbors blocks hv B
  of_adj _ _ hadj := card_steinerBlockGraph_common_adj blocks hv hadj
  of_not_adj _ _ hne hnadj := card_steinerBlockGraph_common_not_adj blocks hne hnadj

/-! ### Cyclic Steiner Triple Systems (`v = 19`, `v = 21`) and `pg(6, 6, 4)` Criterion -/

private lemma isSteinerTriple_of_cyclic {G : Type*} [AddCommGroup G] [DecidableEq G]
    (blocks : Finset (Finset G))
    (hinv : ∀ (a : G) (B : Finset G), B ∈ blocks → B.image (a + ·) ∈ blocks)
    (h3 : ∀ B ∈ blocks, #B = 3)
    (h1 : ∀ d : G, d ≠ 0 →
      #(blocks.filter (fun B ↦ (0 : G) ∈ B ∧ d ∈ B)) = 1) :
    IsSteinerTriple blocks where
  card_eq_three := h3
  existsUnique_block {x y} hxy := by
    have hdiff : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    obtain ⟨B₀, hB₀⟩ := Finset.card_eq_one.mp (h1 (y - x) hdiff)
    have hB₀_mem : B₀ ∈ blocks.filter (fun B ↦ (0 : G) ∈ B ∧ y - x ∈ B) :=
      hB₀ ▸ Finset.mem_singleton_self B₀
    rw [Finset.mem_filter] at hB₀_mem
    refine ⟨B₀.image (x + ·), ⟨hinv x B₀ hB₀_mem.1,
      Finset.mem_image.mpr ⟨0, hB₀_mem.2.1, add_zero x⟩,
      Finset.mem_image.mpr ⟨y - x, hB₀_mem.2.2, add_sub_cancel x y⟩⟩, fun B ⟨hB, hxB, hyB⟩ ↦ ?_⟩
    have htr : B.image (-x + ·) ∈ blocks.filter (fun B' ↦ (0 : G) ∈ B' ∧ y - x ∈ B') := by
      refine Finset.mem_filter.mpr ⟨hinv (-x) B hB,
        Finset.mem_image.mpr ⟨x, hxB, neg_add_cancel x⟩,
        Finset.mem_image.mpr ⟨y, hyB, neg_add_eq_sub x y⟩⟩
    rw [hB₀, Finset.mem_singleton] at htr
    calc B = (B.image (-x + ·)).image (x + ·) := by ext z; simp
      _ = B₀.image (x + ·) := by rw [htr]

/-- Cyclic Steiner triple system of order `19` on `ZMod 19`, generated by the `ZMod 19`-orbits
of `{0, 1, 8}`, `{0, 2, 5}`, and `{0, 4, 13}` (`57` blocks). -/
def sts19Blocks : Finset (Finset (ZMod 19)) :=
  Finset.univ.biUnion fun x : ZMod 19 ↦
    {({0, 1, 8} : Finset (ZMod 19)).image (x + ·),
     ({0, 2, 5} : Finset (ZMod 19)).image (x + ·),
     ({0, 4, 13} : Finset (ZMod 19)).image (x + ·)}

/-- `sts19Blocks` is a Steiner triple system on `ZMod 19`. -/
instance instIsSteinerTripleSts19 : IsSteinerTriple sts19Blocks := by
  refine isSteinerTriple_of_cyclic sts19Blocks (fun a B hB ↦ ?_) (fun B hB ↦ ?_) (fun d hd ↦ ?_)
  · rcases Finset.mem_biUnion.mp hB with ⟨x, _, hx⟩
    refine Finset.mem_biUnion.mpr ⟨a + x, Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · left; ext z; simp [add_assoc]
    · right; left; ext z; simp [add_assoc]
    · right; right; ext z; simp [add_assoc]
  · rcases Finset.mem_biUnion.mp hB with ⟨x, _, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      rw [Finset.card_image_of_injective _ (add_right_injective x)] <;> decide
  · have hlist : ∀ k ∈ (List.range 19).erase 0,
        #(sts19Blocks.filter (fun B ↦ (0 : ZMod 19) ∈ B ∧ (k : ZMod 19) ∈ B)) = 1 := by
      decide +kernel
    have hval : d.val ∈ (List.range 19).erase 0 := by
      rw [List.mem_erase_of_ne (fun h0 ↦ hd (by
        calc d = ((d.val : ℕ) : ZMod 19) := (ZMod.natCast_zmod_val d).symm
          _ = 0 := by simp [h0])), List.mem_range]
      exact ZMod.val_lt d
    simpa [ZMod.natCast_zmod_val] using hlist d.val hval

/-- The block-intersection graph of `sts19Blocks` is strongly regular with parameters
`(57, 24, 11, 9)`. -/
theorem isSRGWith_steinerBlockGraph_sts19
    [DecidableRel (steinerBlockGraph sts19Blocks).Adj] :
    (steinerBlockGraph sts19Blocks).IsSRGWith 57 24 11 9 := by
  simpa using isSRGWith_steinerBlockGraph sts19Blocks (by decide)

/-- Cyclic Steiner triple system of order `21` on `ZMod 21`, formed by the short orbit
`{x, x + 7, x + 14}` and the `ZMod 21`-orbits of `{0, 1, 3}`, `{0, 4, 12}`, and `{0, 5, 11}`
(`70` blocks). -/
def sts21Blocks : Finset (Finset (ZMod 21)) :=
  Finset.univ.biUnion fun x : ZMod 21 ↦
    {({0, 7, 14} : Finset (ZMod 21)).image (x + ·),
     ({0, 1, 3} : Finset (ZMod 21)).image (x + ·),
     ({0, 4, 12} : Finset (ZMod 21)).image (x + ·),
     ({0, 5, 11} : Finset (ZMod 21)).image (x + ·)}

/-- `sts21Blocks` is a Steiner triple system on `ZMod 21`. -/
instance instIsSteinerTripleSts21 : IsSteinerTriple sts21Blocks := by
  refine isSteinerTriple_of_cyclic sts21Blocks (fun a B hB ↦ ?_) (fun B hB ↦ ?_) (fun d hd ↦ ?_)
  · rcases Finset.mem_biUnion.mp hB with ⟨x, _, hx⟩
    refine Finset.mem_biUnion.mpr ⟨a + x, Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · left; ext z; simp [add_assoc]
    · right; left; ext z; simp [add_assoc]
    · right; right; left; ext z; simp [add_assoc]
    · right; right; right; ext z; simp [add_assoc]
  · rcases Finset.mem_biUnion.mp hB with ⟨x, _, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      rw [Finset.card_image_of_injective _ (add_right_injective x)] <;> decide
  · have hlist : ∀ k ∈ (List.range 21).erase 0,
        #(sts21Blocks.filter (fun B ↦ (0 : ZMod 21) ∈ B ∧ (k : ZMod 21) ∈ B)) = 1 := by
      decide +kernel
    have hval : d.val ∈ (List.range 21).erase 0 := by
      rw [List.mem_erase_of_ne (fun h0 ↦ hd (by
        calc d = ((d.val : ℕ) : ZMod 21) := (ZMod.natCast_zmod_val d).symm
          _ = 0 := by simp [h0])), List.mem_range]
      exact ZMod.val_lt d
    simpa [ZMod.natCast_zmod_val] using hlist d.val hval

/-- The block-intersection graph of `sts21Blocks` is strongly regular with parameters
`(70, 27, 12, 9)`. -/
theorem isSRGWith_steinerBlockGraph_sts21
    [DecidableRel (steinerBlockGraph sts21Blocks).Adj] :
    (steinerBlockGraph sts21Blocks).IsSRGWith 70 27 12 9 := by
  simpa using isSRGWith_steinerBlockGraph sts21Blocks (by decide)

/-- If the complement `Gᶜ` of a simple graph `G` is the collinearity graph of a partial geometry
`pg(6, 6, 4)`, then `G` contains `70` independent sets of size `7` that pairwise intersect in
at most one vertex. -/
theorem pg_6_6_4_compl_has_seventy_cocliques {V L : Type*} [DecidableEq V] [Fintype L]
    (G : SimpleGraph V) (blocks : L → Finset V) [BlockIncidence.IsPartialGeometry blocks 6 6 4]
    (hG : Gᶜ = BlockIncidence.collinearityGraph blocks) :
    ∃ 𝒞 : Finset (Finset V),
      𝒞.card = 70 ∧
      (∀ C ∈ 𝒞, G.IsNIndepSet 7 C) ∧
      ∀ ⦃C₁ : Finset V⦄, C₁ ∈ 𝒞 → ∀ ⦃C₂ : Finset V⦄, C₂ ∈ 𝒞 → C₁ ≠ C₂ →
        (C₁ ∩ C₂).card ≤ 1 := by
  have hG' : G = (BlockIncidence.collinearityGraph blocks)ᶜ := by rw [← hG, compl_compl]
  rw [hG']
  simpa using BlockIncidence.IsPartialGeometry.exists_indepSets_compl_pairwise_inter_le_one
    (blocks := blocks) (s := 6) (t := 6) (α := 4) (by decide)

/-- Any graph `G` having at most `16` independent sets of size `7` pairwise intersecting in at
most one vertex cannot have complement equal to the collinearity graph of a `pg(6, 6, 4)`. -/
theorem not_compl_collinearityGraph_pg_6_6_4_of_coclique_le_sixteen {V L : Type*}
    [DecidableEq V] [Fintype L] (G : SimpleGraph V) (blocks : L → Finset V)
    [BlockIncidence.IsPartialGeometry blocks 6 6 4]
    (hmax : ∀ 𝒞 : Finset (Finset V),
      (∀ C ∈ 𝒞, G.IsNIndepSet 7 C) →
      (∀ ⦃C₁ : Finset V⦄, C₁ ∈ 𝒞 → ∀ ⦃C₂ : Finset V⦄, C₂ ∈ 𝒞 → C₁ ≠ C₂ →
        (C₁ ∩ C₂).card ≤ 1) →
      𝒞.card ≤ 16) :
    Gᶜ ≠ BlockIncidence.collinearityGraph blocks := by
  intro hG
  obtain ⟨𝒞, hcard, hind, hinter⟩ := pg_6_6_4_compl_has_seventy_cocliques G blocks hG
  have hle := hmax 𝒞 hind hinter
  omega

end SteinerBlockGraph

/-! ### Part 2: Bilinear Forms Graphs `Bilin(2, d, q)` -/

section BilinearFormsGraph

/-- The bilinear forms graph `Bilin(2, d, K)` on `d × 2` matrices over a field `K`: two matrices
`A` and `B` are adjacent iff `rank (A - B) = 1`. -/
noncomputable def bilinGraph (K : Type*) [Field K] (d : ℕ) :
    SimpleGraph (Matrix (Fin d) (Fin 2) K) where
  Adj A B := (A - B).rank = 1
  symm := ⟨fun A B h ↦ by
    have hneg : B - A = (-1 : K) • (A - B) := by ext i j; simp
    rw [hneg, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by simp)),
      h]⟩
  loopless := ⟨fun A h ↦ by simp at h⟩

/-- Classical decidable adjacency instance for `bilinGraph K d`. -/
noncomputable instance instDecidableRelBilinGraphAdj (K : Type*) [Field K] (d : ℕ) :
    DecidableRel (bilinGraph K d).Adj :=
  Classical.decRel _

/-- Definitional unfolding of `bilinGraph`. -/
lemma bilinGraph_def (K : Type*) [Field K] (d : ℕ) :
    bilinGraph K d =
      { Adj := fun A B ↦ (A - B).rank = 1
        symm := ⟨fun A B h ↦ by
          have hneg : B - A = (-1 : K) • (A - B) := by ext i j; simp
          rw [hneg, Matrix.rank_smul_of_mem_nonZeroDivisors _
            (mem_nonZeroDivisors_of_ne_zero (by simp)), h]⟩
        loopless := ⟨fun A h ↦ by simp at h⟩ } := rfl

/-- Adjacency characterization for `bilinGraph`. -/
@[simp, grind =]
lemma bilinGraph_adj (K : Type*) [Field K] (d : ℕ) (A B : Matrix (Fin d) (Fin 2) K) :
    (bilinGraph K d).Adj A B ↔ (A - B).rank = 1 := Iff.rfl

private noncomputable def graphMap {K : Type*} [Field K] {d : ℕ}
    (A : Matrix (Fin d) (Fin 2) K) : (Fin 2 → K) →ₗ[K] (Fin (2 + d) → K) where
  toFun u := Fin.append u (A *ᵥ u)
  map_add' u v := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp
    · simp [Matrix.mulVec_add]
  map_smul' c u := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp
    · simp [Matrix.mulVec_smul]

private lemma graphMap_injective {K : Type*} [Field K] {d : ℕ}
    (A : Matrix (Fin d) (Fin 2) K) : Function.Injective (graphMap A) := by
  intro u v huv
  ext j
  simpa [graphMap] using congrFun huv (Fin.castAdd d j)

private lemma span_graph_eq_range {K : Type*} [Field K] {d : ℕ}
    (A : Matrix (Fin d) (Fin 2) K) :
    Submodule.span K {x : Fin (2 + d) → K | ∃ u : Fin 2 → K, x = Fin.append u (A *ᵥ u)} =
      LinearMap.range (graphMap A) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨u, rfl⟩; exact ⟨u, rfl⟩)
  · rintro _ ⟨u, rfl⟩; exact Submodule.subset_span ⟨u, rfl⟩

/-- Subspace characterization of `Bilin(2, d, K)`: the graph-subspace map
`A ↦ span { (u, A u) | u ∈ K^2 }` is a bijection from `d × 2` matrices over `K` onto the
`2`-dimensional subspaces of `K^(2 + d)` disjoint from `{ x | ∀ i < 2, x i = 0 }`, under which
`rank (A - B) = 1 ↔ dim (U_A ∩ U_B) = 1`. -/
theorem bilinGraph_subspace_characterization (K : Type*) [Field K] (d : ℕ) :
    let U : Matrix (Fin d) (Fin 2) K → Submodule K (Fin (2 + d) → K) := fun A ↦
      Submodule.span K {x : Fin (2 + d) → K | ∃ u : Fin 2 → K, x = Fin.append u (A *ᵥ u)}
    let W : Submodule K (Fin (2 + d) → K) :=
      { carrier := {x | ∀ i : Fin 2, x (Fin.castAdd d i) = 0}
        zero_mem' := fun _ ↦ rfl
        add_mem' := fun hx hy i ↦ by simp [hx i, hy i]
        smul_mem' := fun c _ hx i ↦ by simp [hx i] }
    Set.BijOn U Set.univ {V : Submodule K (Fin (2 + d) → K) |
      Module.finrank K V = 2 ∧ Disjoint V W} ∧
    ∀ A B : Matrix (Fin d) (Fin 2) K,
      (A - B).rank = 1 ↔ Module.finrank K (U A ⊓ U B : Submodule K (Fin (2 + d) → K)) = 1 := by
  intro U W
  have hU_eq : ∀ A, U A = LinearMap.range (graphMap A) := span_graph_eq_range
  have hu_decomp : ∀ u : Fin 2 → K, u = ∑ k : Fin 2, u k • Pi.single k 1 := fun u ↦ by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro A _
    rw [hU_eq A]
    refine ⟨?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj (graphMap_injective A), Module.finrank_fin_fun]
    · rw [Submodule.disjoint_def]
      rintro _ ⟨u, rfl⟩ hxW
      have hu : u = 0 := funext fun i ↦ by simpa [graphMap] using hxW i
      ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [graphMap, hu]
  · intro A _ B _ hAB
    rw [hU_eq A, hU_eq B] at hAB
    ext j k
    have hmem : graphMap A (Pi.single k 1) ∈ LinearMap.range (graphMap B) := by
      rw [← hAB]; exact ⟨Pi.single k 1, rfl⟩
    rcases hmem with ⟨v, hv⟩
    have hv_eq : v = Pi.single k 1 := funext fun i ↦ by
      simpa [graphMap] using congrFun hv (Fin.castAdd d i)
    have hrow := congrFun hv (Fin.natAdd 2 j)
    rw [hv_eq] at hrow
    simpa [graphMap, Matrix.mulVec_single] using hrow.symm
  · rintro V ⟨hdim, hdisj⟩
    let π : V →ₗ[K] (Fin 2 → K) :=
      { toFun := fun x i ↦ x.1 (Fin.castAdd d i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hπ_inj : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      exact Subtype.ext (Submodule.disjoint_def.mp hdisj x.1 x.2 fun i ↦ congrFun hx i)
    have hfin_eq : Module.finrank K V = Module.finrank K (Fin 2 → K) := by
      rw [hdim, Module.finrank_fin_fun]
    let e : V ≃ₗ[K] (Fin 2 → K) := LinearEquiv.ofBijective π ⟨hπ_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hπ_inj⟩
    let A : Matrix (Fin d) (Fin 2) K :=
      Matrix.of fun j k ↦ (e.symm (Pi.single k 1)).1 (Fin.natAdd 2 j)
    refine ⟨A, Set.mem_univ A, ?_⟩
    rw [hU_eq A]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      have hvec : graphMap A u = ∑ k : Fin 2, u k • (e.symm (Pi.single k 1)).1 := by
        ext i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · have h1 : (∑ k : Fin 2, u k • (e.symm (Pi.single k 1)).1) (Fin.castAdd d j) =
              π (∑ k : Fin 2, u k • e.symm (Pi.single k 1)) j := by simp [π, Finset.sum_apply]
          rw [h1, map_sum π]
          have h2 : (∑ k : Fin 2, π (u k • e.symm (Pi.single k 1))) = u := by
            calc ∑ k : Fin 2, π (u k • e.symm (Pi.single k 1))
                = ∑ k : Fin 2, u k • e (e.symm (Pi.single k 1)) := by
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    rw [map_smul]; rfl
              _ = ∑ k : Fin 2, u k • Pi.single k 1 := by simp
              _ = u := (hu_decomp u).symm
          rw [h2]; simp [graphMap]
        · simp [graphMap, A, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hvec]
      exact Submodule.sum_mem V fun k _ ↦ Submodule.smul_mem V _ (e.symm (Pi.single k 1)).2
    · intro hxV
      let u : Fin 2 → K := π ⟨x, hxV⟩
      refine ⟨u, ?_⟩
      have hx_decomp : x = ∑ k : Fin 2, u k • (e.symm (Pi.single k 1)).1 := by
        have h1 : (e.symm u : Fin (2 + d) → K) = x :=
          congrArg (fun z : V ↦ z.1) (e.symm_apply_apply ⟨x, hxV⟩)
        rw [hu_decomp u, map_sum] at h1
        simpa [Submodule.coe_sum] using h1.symm
      ext i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp [graphMap, u, π]
      · rw [hx_decomp]; simp [graphMap, A, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  · intro A B
    rw [hU_eq A, hU_eq B]
    let RA := LinearMap.range (graphMap A)
    let RB := LinearMap.range (graphMap B)
    let eA : (Fin 2 → K) ≃ₗ[K] RA := LinearEquiv.ofInjective (graphMap A) (graphMap_injective A)
    let K_ker : Submodule K (Fin 2 → K) := LinearMap.ker (A - B).mulVecLin
    have heA_val : ∀ u, ((eA.toLinearMap u : RA) : Fin (2 + d) → K) = graphMap A u := fun _ ↦ rfl
    have hmap : Submodule.map eA.toLinearMap K_ker = (RA ⊓ RB).comap RA.subtype := by
      ext z
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
        z.2, true_and, K_ker, LinearMap.mem_ker]
      constructor
      · rintro ⟨u, hu_ker, rfl⟩
        refine ⟨u, ?_⟩
        ext i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · rw [heA_val]; simp [graphMap]
        · have hrow := congrFun hu_ker j
          simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply,
            sub_eq_zero] at hrow
          rw [heA_val]; simp [graphMap, hrow]
      · rintro ⟨v, hv⟩
        rcases z.2 with ⟨u, hu⟩
        have huv : v = u := funext fun j ↦ by
          simpa [graphMap] using
            (congrFun hv (Fin.castAdd d j)).trans (congrFun hu (Fin.castAdd d j)).symm
        subst huv
        refine ⟨v, ?_, Subtype.ext hu⟩
        ext j
        have hrow : (A *ᵥ v) j = (B *ᵥ v) j := by
          simpa [graphMap] using
            (congrFun hu (Fin.natAdd 2 j)).trans (congrFun hv (Fin.natAdd 2 j)).symm
        simp [hrow]
    have hfin_inf : Module.finrank K (RA ⊓ RB : Submodule K (Fin (2 + d) → K)) =
        Module.finrank K K_ker := by
      have h1 : Module.finrank K (Submodule.map eA.toLinearMap K_ker) = Module.finrank K K_ker :=
        (eA.submoduleMap K_ker).finrank_eq.symm
      rw [hmap] at h1
      have h2 : Module.finrank K ((RA ⊓ RB).comap RA.subtype) =
          Module.finrank K (RA ⊓ RB : Submodule K (Fin (2 + d) → K)) :=
        LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (inf_le_left : RA ⊓ RB ≤ RA))
      omega
    dsimp only [K_ker, RA, RB] at hfin_inf
    have hrk := LinearMap.finrank_range_add_finrank_ker (A - B).mulVecLin
    rw [Module.finrank_fin_fun] at hrk
    have hrk_def : (A - B).rank = Module.finrank K (LinearMap.range (A - B).mulVecLin) := rfl
    rw [hrk_def]
    constructor <;> intro h <;> omega

/-! ### Counting Rank-1 Matrices and Common Neighbors in `Bilin(2, d, q)` -/

private def ofCols {K : Type*} {d : ℕ} (c₀ c₁ : Fin d → K) : Matrix (Fin d) (Fin 2) K :=
  Matrix.of fun i j ↦ if j = 0 then c₀ i else c₁ i

@[simp]
private lemma ofCols_col_zero {K : Type*} {d : ℕ} (c₀ c₁ : Fin d → K) :
    (ofCols c₀ c₁).col 0 = c₀ := by ext i; simp [ofCols, Matrix.col_apply]

@[simp]
private lemma ofCols_col_one {K : Type*} {d : ℕ} (c₀ c₁ : Fin d → K) :
    (ofCols c₀ c₁).col 1 = c₁ := by ext i; simp [ofCols, Matrix.col_apply]

private lemma ofCols_eq_self {K : Type*} {d : ℕ} (M : Matrix (Fin d) (Fin 2) K) :
    ofCols (M.col 0) (M.col 1) = M := by
  ext i j; fin_cases j <;> rfl

private lemma ofCols_inj {K : Type*} {d : ℕ} {c₀ c₁ d₀ d₁ : Fin d → K}
    (h : ofCols c₀ c₁ = ofCols d₀ d₁) : c₀ = d₀ ∧ c₁ = d₁ :=
  ⟨by simpa using congrArg (fun M ↦ M.col 0) h, by simpa using congrArg (fun M ↦ M.col 1) h⟩

private lemma range_mulVecLin_eq_span_cols {K : Type*} [Field K] {d : ℕ}
    (M : Matrix (Fin d) (Fin 2) K) :
    LinearMap.range M.mulVecLin = Submodule.span K ({M.col 0, M.col 1} : Set (Fin d → K)) := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    have hdecomp : M *ᵥ u = u 0 • M.col 0 + u 1 • M.col 1 := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [Matrix.mulVecLin_apply, hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact ⟨Pi.single 0 1, by ext i; simp [Matrix.mulVec_single]⟩
    · exact ⟨Pi.single 1 1, by ext i; simp [Matrix.mulVec_single]⟩

private lemma rank_eq_one_iff_cols {K : Type*} [Field K] {d : ℕ}
    (M : Matrix (Fin d) (Fin 2) K) :
    M.rank = 1 ↔
      (M.col 0 = 0 ∧ M.col 1 ≠ 0) ∨ (M.col 0 ≠ 0 ∧ ∃ α : K, M.col 1 = α • M.col 0) := by
  rw [Matrix.rank, range_mulVecLin_eq_span_cols]
  by_cases hc0 : M.col 0 = 0
  · simp only [hc0, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    have hsp : Submodule.span K ({(0 : Fin d → K), M.col 1} : Set (Fin d → K)) =
        Submodule.span K ({M.col 1} : Set (Fin d → K)) := by simp [Submodule.span_insert_zero]
    rw [hc0, hsp]
    by_cases hc1 : M.col 1 = 0
    · rw [hc1, Submodule.span_singleton_eq_bot.mpr rfl]; simp
    · simp [hc1, finrank_span_singleton hc1]
  · simp only [hc0, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    constructor
    · intro hfin
      by_contra hnot
      push Not at hnot
      have hli : LinearIndependent K ![M.col 0, M.col 1] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_two] at hg
        have hg1 : g 1 = 0 := by
          by_contra hb
          apply hnot (-(g 1)⁻¹ * g 0)
          have h1 : g 1 • M.col 1 = -(g 0 • M.col 0) := eq_neg_of_add_eq_zero_right hg
          calc M.col 1 = (g 1)⁻¹ • (g 1 • M.col 1) := by rw [inv_smul_smul₀ hb]
            _ = (g 1)⁻¹ • (-(g 0 • M.col 0)) := by rw [h1]
            _ = (-(g 1)⁻¹ * g 0) • M.col 0 := by module
        have hg0 : g 0 = 0 := by
          rw [hg1, zero_smul, add_zero, smul_eq_zero] at hg
          exact hg.resolve_right hc0
        intro i; fin_cases i <;> assumption
      have hset : ({M.col 0, M.col 1} : Set (Fin d → K)) = Set.range ![M.col 0, M.col 1] := by
        ext x; simp; tauto
      rw [hset, finrank_span_eq_card hli, Fintype.card_fin] at hfin
      omega
    · rintro ⟨α, hα⟩
      have hsp : Submodule.span K ({M.col 0, M.col 1} : Set (Fin d → K)) =
          Submodule.span K ({M.col 0} : Set (Fin d → K)) := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ (rfl | rfl)
          · exact Submodule.subset_span rfl
          · rw [hα]; exact Submodule.smul_mem _ α (Submodule.subset_span rfl)
        · exact Submodule.span_mono (by simp)
      rw [hsp, finrank_span_singleton hc0]

private lemma rank_equiv_left_right {K : Type*} [Field K] {d : ℕ}
    (eL : (Fin d → K) ≃ₗ[K] (Fin d → K)) (eR : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K))
    (A B : Matrix (Fin d) (Fin 2) K)
    (hAB : ∀ u : Fin 2 → K, B *ᵥ u = eL (A *ᵥ eR u)) :
    B.rank = A.rank := by
  have hlin : B.mulVecLin = eL.toLinearMap.comp (A.mulVecLin.comp eR.toLinearMap) :=
    LinearMap.ext fun u ↦ funext fun i ↦ congrFun (hAB u) i
  rw [Matrix.rank, Matrix.rank, hlin, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top]
  exact (eL.submoduleMap (LinearMap.range A.mulVecLin)).finrank_eq.symm

private noncomputable def linearEquivOfEndo {K : Type*} [Field K] {d : ℕ}
    (S : (Fin d → K) →ₗ[K] (Fin d → K)) (hS : Function.Injective S) :
    (Fin d → K) ≃ₗ[K] (Fin d → K) :=
  LinearEquiv.ofBijective S
    ⟨hS, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hS⟩

@[simp]
private lemma linearEquivOfEndo_apply {K : Type*} [Field K] {d : ℕ}
    (S : (Fin d → K) →ₗ[K] (Fin d → K)) (hS : Function.Injective S) (u : Fin d → K) :
    linearEquivOfEndo S hS u = S u := rfl

private noncomputable def basisExtendOne {K : Type*} [Field K] {d : ℕ} (hd : 0 < d)
    (v : Fin d → K) (hv : v ≠ 0) : (Fin d → K) ≃ₗ[K] (Fin d → K) := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hex : ∃ j₀ : Fin d, v j₀ ≠ 0 := Function.ne_iff.mp hv
  let σ : Equiv.Perm (Fin d) := Equiv.swap i₀ (Classical.choose hex)
  have hw0 : (v ∘ σ) i₀ ≠ 0 := by simpa [σ] using Classical.choose_spec hex
  let S : (Fin d → K) →ₗ[K] (Fin d → K) :=
    { toFun := fun u ↦ u i₀ • (v ∘ σ) + (u - u i₀ • Pi.single i₀ 1)
      map_add' := fun u₁ u₂ ↦ by ext k; simp; ring
      map_smul' := fun c u ↦ by ext k; simp; ring }
  have hS_inj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hu0 : u i₀ = 0 := by
      have h0 := congrFun hu i₀; simp [S] at h0; exact h0.resolve_right hw0
    ext i
    have hi := congrFun hu i
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, hu0, zero_smul, sub_zero, zero_add,
      Pi.zero_apply] at hi
    exact hi
  exact (linearEquivOfEndo S hS_inj).trans (LinearEquiv.funCongrLeft K K σ)

private lemma basisExtendOne_single_zero {K : Type*} [Field K] {d : ℕ} (hd : 0 < d)
    (v : Fin d → K) (hv : v ≠ 0) :
    basisExtendOne hd v hv (Pi.single ⟨0, hd⟩ 1) = v := by
  ext i
  simp [basisExtendOne]

private noncomputable def basisExtendTwo {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (w : Fin d → K) (hw1 : w ⟨1, by omega⟩ ≠ 0) : (Fin d → K) ≃ₗ[K] (Fin d → K) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let S : (Fin d → K) →ₗ[K] (Fin d → K) :=
    { toFun := fun u ↦ u i₀ • Pi.single i₀ 1 + u i₁ • w +
        (u - u i₀ • Pi.single i₀ 1 - u i₁ • Pi.single i₁ 1)
      map_add' := fun u₁ u₂ ↦ by ext k; simp; ring
      map_smul' := fun c u ↦ by ext k; simp; ring }
  have hS_inj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hu1 : u i₁ = 0 := by
      have h1 := congrFun hu i₁; simp [S, i₀, i₁, hi01.symm] at h1; exact h1.resolve_right hw1
    ext i
    have hi := congrFun hu i
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, hu1, zero_smul, sub_zero, add_zero,
      add_sub_cancel, Pi.zero_apply] at hi
    exact hi
  exact linearEquivOfEndo S hS_inj

private lemma exists_equiv_rank_one {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    {D : Matrix (Fin d) (Fin 2) K} (hD : D.rank = 1) :
    ∃ (eL : (Fin d → K) ≃ₗ[K] (Fin d → K)) (eR : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)),
      ∀ u : Fin 2 → K, ofCols (Pi.single ⟨0, by omega⟩ 1) 0 *ᵥ u = eL (D *ᵥ eR u) := by
  let E₁ := ofCols (Pi.single ⟨0, by omega⟩ 1) (0 : Fin d → K)
  have hE₁ : ∀ u : Fin 2 → K, E₁ *ᵥ u = u 0 • Pi.single ⟨0, by omega⟩ 1 := fun u ↦ by
    ext i; simp [E₁, ofCols, Matrix.mulVec, dotProduct, mul_comm]
  rcases (rank_eq_one_iff_cols D).mp hD with ⟨hc0, hc1⟩ | ⟨hc0, α, hα⟩
  · refine ⟨(basisExtendOne (by omega) (D.col 1) hc1).symm,
      LinearEquiv.funCongrLeft K K (Equiv.swap 0 1), fun u ↦ ?_⟩
    have h1 : D *ᵥ LinearEquiv.funCongrLeft K K (Equiv.swap 0 1) u = u 0 • D.col 1 := by
      ext i; have hc0i : D i 0 = 0 := congrFun hc0 i
      simp [LinearEquiv.funCongrLeft, Matrix.mulVec, dotProduct, hc0i, Matrix.col_apply, mul_comm]
    rw [hE₁, h1, map_smul]; congr 1
    exact ((basisExtendOne (by omega) (D.col 1) hc1).symm_apply_eq.mpr
      (basisExtendOne_single_zero (by omega) (D.col 1) hc1).symm).symm
  · let eR_lin : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
      { toFun := fun u ↦ ![u 0 - α * u 1, u 1]
        map_add' := fun u v ↦ by
          ext i; fin_cases i
          · simp; ring
          · simp
        map_smul' := fun c u ↦ by
          ext i; fin_cases i
          · simp; ring
          · simp }
    have heR_inj : Function.Injective eR_lin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu; rw [LinearMap.mem_ker] at hu
      have h1 : u 1 = 0 := congrFun hu 1
      have h0 : u 0 - α * u 1 = 0 := congrFun hu 0
      ext i; fin_cases i <;> simp_all
    let eR : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := LinearEquiv.ofBijective eR_lin
      ⟨heR_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp heR_inj⟩
    have heR_val : ∀ u, eR u = eR_lin u := fun _ ↦ rfl
    refine ⟨(basisExtendOne (by omega) (D.col 0) hc0).symm, eR, fun u ↦ ?_⟩
    have h1 : D *ᵥ eR u = u 0 • D.col 0 := by
      rw [heR_val]
      ext i; have hαi : D i 1 = α * D i 0 := by simpa [Matrix.col_apply] using congrFun hα i
      simp [eR_lin, Matrix.mulVec, dotProduct, hαi, Matrix.col_apply]; ring
    rw [hE₁, h1, map_smul]; congr 1
    exact ((basisExtendOne (by omega) (D.col 0) hc0).symm_apply_eq.mpr
      (basisExtendOne_single_zero (by omega) (D.col 0) hc0).symm).symm

private lemma exists_equiv_rank_two {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    {D : Matrix (Fin d) (Fin 2) K} (hD : D.rank = 2) :
    ∃ eL : (Fin d → K) ≃ₗ[K] (Fin d → K),
      ∀ u : Fin 2 → K,
        ofCols (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1) *ᵥ u = eL (D *ᵥ u) := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩
  let j₁ : Fin d := ⟨1, by omega⟩
  have hc0 : D.col 0 ≠ 0 := by
    intro h0
    have hle : D.rank ≤ 1 := by
      rw [Matrix.rank, range_mulVecLin_eq_span_cols, h0]
      have hsp : Submodule.span K ({(0 : Fin d → K), D.col 1} : Set (Fin d → K)) =
          Submodule.span K ({D.col 1} : Set (Fin d → K)) := by simp [Submodule.span_insert_zero]
      rw [hsp]; exact finrank_span_le_card _
    omega
  let e₁ : (Fin d → K) ≃ₗ[K] (Fin d → K) := (basisExtendOne (by omega) (D.col 0) hc0).symm
  have he₁_col0 : e₁ (D.col 0) = Pi.single i₀ 1 :=
    (basisExtendOne (by omega) (D.col 0) hc0).symm_apply_eq.mpr
      (basisExtendOne_single_zero (by omega) (D.col 0) hc0).symm
  let w : Fin d → K := e₁ (D.col 1)
  have hw_not_smul : ∀ α : K, w ≠ α • Pi.single i₀ 1 := fun α hα ↦ by
    have h1 : D.rank = 1 := (rank_eq_one_iff_cols D).mpr
      (Or.inr ⟨hc0, α, e₁.injective (by rw [map_smul, he₁_col0]; exact hα)⟩)
    omega
  have hex_i₁ : ∃ i : Fin d, i ≠ i₀ ∧ w i ≠ 0 := by
    by_contra hall; push Not at hall; apply hw_not_smul (w i₀)
    ext i; by_cases hi : i = i₀
    · simp [hi]
    · simp [hi, hall i hi]
  let i₁ := Classical.choose hex_i₁
  have hi₁_ne : i₁ ≠ i₀ := (Classical.choose_spec hex_i₁).1
  let σ : Equiv.Perm (Fin d) := Equiv.swap j₁ i₁
  let eσ : (Fin d → K) ≃ₗ[K] (Fin d → K) := LinearEquiv.funCongrLeft K K σ
  let w' : Fin d → K := eσ w
  have hw'_1 : w' j₁ ≠ 0 := by simpa [w', eσ, σ, j₁] using (Classical.choose_spec hex_i₁).2
  have heσ_e0 : eσ (Pi.single i₀ 1) = Pi.single i₀ 1 := by
    ext i
    have hσ0 : σ i₀ = i₀ := Equiv.swap_apply_of_ne_of_ne (by simp [i₀, j₁]) hi₁_ne.symm
    simp only [eσ, LinearEquiv.funCongrLeft_apply, Pi.single_apply]
    by_cases hi : i = i₀
    · subst hi; simp [hσ0]
    · have hne : σ i ≠ i₀ := fun h ↦ hi (σ.injective (h.trans hσ0.symm)); simp [hi, hne]
  let e₂ : (Fin d → K) ≃ₗ[K] (Fin d → K) := (basisExtendTwo hd w' hw'_1).symm
  have he₂_e0 : e₂ (Pi.single i₀ 1) = Pi.single i₀ 1 :=
    (basisExtendTwo hd w' hw'_1).symm_apply_eq.mpr (by ext i; simp [basisExtendTwo, i₀])
  have he₂_w' : e₂ w' = Pi.single j₁ 1 :=
    (basisExtendTwo hd w' hw'_1).symm_apply_eq.mpr (by ext i; simp [basisExtendTwo, j₁])
  refine ⟨(e₁.trans eσ).trans e₂, fun u ↦ ?_⟩
  have hDu : D *ᵥ u = u 0 • D.col 0 + u 1 • D.col 1 := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
  have hE₂u : ofCols (Pi.single i₀ 1) (Pi.single j₁ 1) *ᵥ u =
      u 0 • Pi.single i₀ 1 + u 1 • Pi.single j₁ 1 := by
    ext i; simp [ofCols, Matrix.mulVec, dotProduct, mul_comm]
  rw [hDu, map_add, map_smul, map_smul, hE₂u]; congr 2
  · simp [he₁_col0, heσ_e0, he₂_e0]
  · simp [w, w', he₂_w']

private lemma card_rank_one_matrices (K : Type*) [Field K] [Fintype K] (d : ℕ) :
    #(Finset.univ.filter fun M : Matrix (Fin d) (Fin 2) K ↦ M.rank = 1) =
      (Fintype.card K + 1) * (Fintype.card K ^ d - 1) := by
  classical
  let q := Fintype.card K
  let N₀ : Finset (Fin d → K) := Finset.univ.erase 0
  have hN₀ : #N₀ = q ^ d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  let S₁ := Finset.univ.filter fun M : Matrix (Fin d) (Fin 2) K ↦ M.col 0 = 0 ∧ M.col 1 ≠ 0
  let S₂ := Finset.univ.filter fun M : Matrix (Fin d) (Fin 2) K ↦
    M.col 0 ≠ 0 ∧ ∃ α : K, M.col 1 = α • M.col 0
  have hunion : (Finset.univ.filter fun M : Matrix (Fin d) (Fin 2) K ↦ M.rank = 1) = S₁ ∪ S₂ := by
    ext M; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      rank_eq_one_iff_cols]
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hS₁ : S₁ = N₀.image (fun c ↦ ofCols 0 c) := by
    ext M; simp only [S₁, N₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase]
    exact ⟨fun ⟨hc0, hc1⟩ ↦ ⟨M.col 1, ⟨hc1, trivial⟩, by rw [← hc0, ofCols_eq_self]⟩,
      fun ⟨c, ⟨hc, _⟩, hM⟩ ↦ by subst hM; simp [hc]⟩
  let P₀ : Finset ((Fin d → K) × K) := N₀ ×ˢ (Finset.univ : Finset K)
  have hS₂ : S₂ = P₀.image (fun p ↦ ofCols p.1 (p.2 • p.1)) := by
    ext M; simp only [S₂, P₀, N₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Finset.mem_erase, and_true]
    exact ⟨fun ⟨hc0, α, hα⟩ ↦ ⟨(M.col 0, α), hc0, by rw [← hα, ofCols_eq_self]⟩,
      fun ⟨⟨c, α⟩, hc, hM⟩ ↦ by subst hM; exact ⟨by simpa using hc, α, by simp⟩⟩
  have hinj₂ : Set.InjOn (fun p : (Fin d → K) × K ↦ ofCols p.1 (p.2 • p.1)) P₀ := by
    intro p hp q _ h
    have hp1 : p.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
    obtain ⟨h1, hcol1⟩ := ofCols_inj h
    rw [← h1, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at hcol1
    exact Prod.ext h1 (sub_eq_zero.mp (hcol1.resolve_right hp1))
  rw [hunion, Finset.card_union_of_disjoint hdisj, hS₁, hS₂,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (ofCols_inj h).2),
    Finset.card_image_of_injOn hinj₂]
  dsimp [P₀]; rw [Finset.card_product, Finset.card_univ, hN₀]; ring

private lemma card_common_E₁ (K : Type*) [Field K] [Fintype K] {d : ℕ} (hd : 2 ≤ d) :
    let E₁ := ofCols (Pi.single ⟨0, by omega⟩ 1) (0 : Fin d → K);
    #(Finset.univ.filter fun X : Matrix (Fin d) (Fin 2) K ↦ X.rank = 1 ∧ (X - E₁).rank = 1) =
      Fintype.card K ^ 2 + Fintype.card K ^ d - Fintype.card K - 2 := by
  classical
  intro E₁
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : Fin d → K := Pi.single i₀ 1
  have he₀ : e₀ ≠ 0 := by intro h; simpa [e₀] using congrFun h i₀
  let S := Finset.univ.filter fun X : Matrix (Fin d) (Fin 2) K ↦ X.rank = 1 ∧ (X - E₁).rank = 1
  let S₀ := S.filter fun X ↦ X.col 1 = 0
  let S₁ := S.filter fun X ↦ X.col 1 ≠ 0
  have hpart : #S = #S₀ + #S₁ :=
    (Finset.card_filter_add_card_filter_not (p := fun X ↦ X.col 1 = 0) (s := S)).symm
  let D₀ : Finset (Fin d → K) := (Finset.univ.erase (0 : Fin d → K)).erase e₀
  have hS₀_eq : S₀ = D₀.image (fun x ↦ ofCols x 0) := by
    ext X
    simp only [S₀, S, D₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase]
    constructor
    · rintro ⟨⟨hrk1, hrk2⟩, hcol1⟩
      have hx0 : X.col 0 ≠ 0 := fun h0 ↦ by
        rcases (rank_eq_one_iff_cols X).mp hrk1 with ⟨_, h1⟩ | ⟨h0', _⟩
        · exact h1 hcol1
        · exact h0' h0
      have hxe₀ : X.col 0 ≠ e₀ := fun heq ↦ by
        have hX_eq : X = E₁ := by rw [← ofCols_eq_self X, heq, hcol1]
        rw [hX_eq, sub_self, Matrix.rank_zero] at hrk2; omega
      exact ⟨X.col 0, ⟨hxe₀, hx0, trivial⟩, by rw [← hcol1, ofCols_eq_self]⟩
    · rintro ⟨x, ⟨hxe₀, hx0, _⟩, rfl⟩
      have hsub : ofCols x 0 - E₁ = ofCols (x - e₀) 0 := by
        ext i j; fin_cases j <;> simp [E₁, e₀, i₀, ofCols]
      have hr1 : (ofCols x 0).rank = 1 :=
        (rank_eq_one_iff_cols _).mpr (Or.inr ⟨by simpa using hx0, 0, by simp⟩)
      have hr2 : (ofCols (x - e₀) 0).rank = 1 :=
        (rank_eq_one_iff_cols _).mpr (Or.inr ⟨by simpa [sub_eq_zero] using hxe₀, 0, by simp⟩)
      exact ⟨⟨hr1, by rw [hsub]; exact hr2⟩, by simp⟩
  let D₁ := (Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset K)
  have hS₁_eq : S₁ = D₁.image (fun p ↦ ofCols (p.2 • (p.1 • e₀)) (p.1 • e₀)) := by
    ext X
    simp only [S₁, S, D₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨⟨hrk1, hrk2⟩, hcol1⟩
      obtain ⟨a, ha⟩ : ∃ a : K, X.col 0 = a • X.col 1 := by
        rcases (rank_eq_one_iff_cols X).mp hrk1 with ⟨h0, _⟩ | ⟨_, α, hα⟩
        · exact ⟨0, by simp [h0]⟩
        · by_cases hα0 : α = 0
          · exfalso; apply hcol1; simp [hα, hα0]
          · exact ⟨α⁻¹, by rw [hα, inv_smul_smul₀ hα0]⟩
      have hsub1 : (X - E₁).col 1 = X.col 1 := by ext i; simp [E₁, ofCols, Matrix.col_apply]
      obtain ⟨b, hb⟩ : ∃ b : K, (X - E₁).col 0 = b • X.col 1 := by
        rw [← hsub1]
        rcases (rank_eq_one_iff_cols (X - E₁)).mp hrk2 with ⟨h0, _⟩ | ⟨_, β, hβ⟩
        · exact ⟨0, by simp [h0]⟩
        · by_cases hβ0 : β = 0
          · exfalso; apply hcol1; rw [← hsub1]; simp [hβ, hβ0]
          · exact ⟨β⁻¹, by rw [hβ, inv_smul_smul₀ hβ0]⟩
      have he₀_eq : e₀ = (a - b) • X.col 1 := by
        have hsub0 : (X - E₁).col 0 = X.col 0 - e₀ := by
          ext i; simp [E₁, e₀, i₀, ofCols, Matrix.col_apply]
        rw [hsub0, ha] at hb; rw [sub_smul, ← hb]; abel
      have hab : a - b ≠ 0 := fun h0 ↦ he₀ (by simp [he₀_eq, h0])
      have hcol1_eq : X.col 1 = (a - b)⁻¹ • e₀ := by rw [he₀_eq, inv_smul_smul₀ hab]
      exact ⟨((a - b)⁻¹, a), inv_ne_zero hab, by rw [← hcol1_eq, ← ha, ofCols_eq_self]⟩
    · rintro ⟨⟨c, a⟩, hc, rfl⟩
      have hcol1 : c • e₀ ≠ 0 := smul_ne_zero hc he₀
      have hsub : ofCols (a • (c • e₀)) (c • e₀) - E₁ = ofCols ((a * c - 1) • e₀) (c • e₀) := by
        ext i j; fin_cases j
        · simp [E₁, e₀, i₀, ofCols]; ring
        · simp [E₁, e₀, i₀, ofCols]
      refine ⟨⟨?_, ?_⟩, by simpa using hcol1⟩
      · by_cases ha0 : a = 0
        · exact (rank_eq_one_iff_cols _).mpr (Or.inl ⟨by simp [ha0], by simpa using hcol1⟩)
        · exact (rank_eq_one_iff_cols _).mpr
            (Or.inr ⟨by simp [smul_ne_zero ha0 hcol1], a⁻¹, by simp [inv_smul_smul₀ ha0]⟩)
      · rw [hsub]
        by_cases hac : a * c = 1
        · exact (rank_eq_one_iff_cols _).mpr (Or.inl ⟨by simp [hac], by simpa using hcol1⟩)
        · have hne : a * c - 1 ≠ 0 := sub_ne_zero.mpr hac
          exact (rank_eq_one_iff_cols _).mpr (Or.inr ⟨by simp [smul_ne_zero hne he₀],
            c * (a * c - 1)⁻¹, by simp [mul_smul, inv_smul_smul₀ hne]⟩)
  have hinj₁ : Set.InjOn (fun p : K × K ↦ ofCols (p.2 • (p.1 • e₀)) (p.1 • e₀)) D₁ := by
    intro p hp q _ h
    have hp1 : p.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
    obtain ⟨hcol0, hcol1⟩ := ofCols_inj h
    have h1 : p.1 = q.1 := by
      rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at hcol1
      exact sub_eq_zero.mp (hcol1.resolve_right he₀)
    rw [← h1, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at hcol0
    exact Prod.ext h1 (sub_eq_zero.mp (hcol0.resolve_right (smul_ne_zero hp1 he₀)))
  have hqd : 2 ≤ Fintype.card K ^ d :=
    calc 2 ≤ Fintype.card K := Fintype.one_lt_card
      _ = Fintype.card K ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card K ^ d := Nat.pow_le_pow_right Fintype.card_pos (by omega)
  have hq1 : 1 ≤ Fintype.card K := Fintype.card_pos
  have hq2 : Fintype.card K ≤ Fintype.card K ^ 2 := Nat.le_self_pow (by decide) _
  have hsub1 : Fintype.card K ≤ Fintype.card K ^ 2 + Fintype.card K ^ d := by omega
  have hsub2 : 2 ≤ Fintype.card K ^ 2 + Fintype.card K ^ d - Fintype.card K := by omega
  have hS₀_card : #S₀ = Fintype.card K ^ d - 2 := by
    rw [hS₀_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (ofCols_inj h).1)]
    dsimp [D₀]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he₀, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
    omega
  rw [hpart, hS₀_card, hS₁_eq, Finset.card_image_of_injOn hinj₁]
  dsimp [D₁]
  rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  zify [hqd, hq1, hsub1, hsub2]; ring

private lemma card_common_E₂ (K : Type*) [Field K] [Fintype K] {d : ℕ} (hd : 2 ≤ d) :
    let E₂ := ofCols (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1);
    #(Finset.univ.filter fun X : Matrix (Fin d) (Fin 2) K ↦ X.rank = 1 ∧ (X - E₂).rank = 1) =
      Fintype.card K * (Fintype.card K + 1) := by
  classical
  intro E₂
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let e₀ : Fin d → K := Pi.single i₀ 1
  let e₁ : Fin d → K := Pi.single i₁ 1
  have he₀ : e₀ ≠ 0 := by intro h; simpa [e₀] using congrFun h i₀
  let S := Finset.univ.filter fun X : Matrix (Fin d) (Fin 2) K ↦ X.rank = 1 ∧ (X - E₂).rank = 1
  let S₀ := S.filter fun X ↦ X.col 0 = 0
  let S₁ := S.filter fun X ↦ X.col 0 = e₀
  let S₂ := S.filter fun X ↦ X.col 0 ≠ 0 ∧ X.col 0 ≠ e₀
  have hpart : #S = #S₀ + #S₁ + #S₂ := by
    have h1 := (Finset.card_filter_add_card_filter_not (p := fun X ↦ X.col 0 = 0) (s := S)).symm
    have h2 := (Finset.card_filter_add_card_filter_not (p := fun X ↦ X.col 0 = e₀)
      (s := S.filter fun X ↦ ¬ X.col 0 = 0)).symm
    have hS₁' : (S.filter fun X ↦ ¬ X.col 0 = 0).filter (fun X ↦ X.col 0 = e₀) = S₁ := by
      ext X; simp only [S₁, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ he₀⟩, h.2⟩⟩
    have hS₂' : (S.filter fun X ↦ ¬ X.col 0 = 0).filter (fun X ↦ ¬ X.col 0 = e₀) = S₂ := by
      ext X; simp only [S₂, Finset.mem_filter, and_assoc]
    rw [h1, h2, hS₁', hS₂', add_assoc]
  have hS₀_eq : S₀ = (Finset.univ : Finset K).image (fun b ↦ ofCols 0 (e₁ - b • e₀)) := by
    ext X
    simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, hrk2⟩, hcol0⟩
      have hsub0 : (X - E₂).col 0 = -e₀ := by
        ext i; have hcol0i : X i 0 = 0 := congrFun hcol0 i
        simp [E₂, e₀, i₀, ofCols, Matrix.col_apply, hcol0i]
      obtain ⟨b, hb⟩ : ∃ b : K, (X - E₂).col 1 = b • (-e₀) := by
        rw [← hsub0]
        rcases (rank_eq_one_iff_cols (X - E₂)).mp hrk2 with ⟨h0, _⟩ | ⟨_, b, hb⟩
        · exact False.elim (neg_ne_zero.mpr he₀ (hsub0 ▸ h0))
        · exact ⟨b, hb⟩
      have hcol1 : X.col 1 = e₁ - b • e₀ := by
        ext i; have hbi := congrFun hb i
        have hE₂ : E₂ i 1 = e₁ i := by simp [E₂, e₁, i₁, ofCols]
        simp only [Fin.isValue, Matrix.col_apply, Matrix.sub_apply, Pi.sub_apply, Pi.smul_apply,
          Pi.neg_apply, smul_eq_mul, hE₂] at hbi ⊢
        calc X i 1 = (X i 1 - e₁ i) + e₁ i := by ring
          _ = b * -e₀ i + e₁ i := by rw [hbi]
          _ = e₁ i - b * e₀ i := by ring
      exact ⟨b, by rw [← hcol0, ← hcol1, ofCols_eq_self]⟩
    · rintro ⟨b, rfl⟩
      have hcol1 : e₁ - b • e₀ ≠ 0 := fun h0 ↦ by
        have hi := congrFun h0 i₁; simp [e₀, e₁, hi01.symm] at hi
      have hsub : ofCols 0 (e₁ - b • e₀) - E₂ = ofCols (-e₀) (b • (-e₀)) := by
        ext i j; fin_cases j <;> simp [E₂, e₀, e₁, i₀, i₁, ofCols]
      have hr1 : (ofCols 0 (e₁ - b • e₀)).rank = 1 :=
        (rank_eq_one_iff_cols _).mpr (Or.inl ⟨by simp, by simpa using hcol1⟩)
      have hr2 : (ofCols (-e₀) (b • (-e₀))).rank = 1 :=
        (rank_eq_one_iff_cols _).mpr (Or.inr ⟨by simp [he₀], b, by simp⟩)
      exact ⟨⟨hr1, by rw [hsub]; exact hr2⟩, by simp⟩
  have hS₁_eq : S₁ = (Finset.univ : Finset K).image (fun a ↦ ofCols e₀ (a • e₀)) := by
    ext X
    simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨hrk1, _⟩, hcol0⟩
      obtain ⟨a, ha⟩ : ∃ a : K, X.col 1 = a • e₀ := by
        rw [← hcol0]
        rcases (rank_eq_one_iff_cols X).mp hrk1 with ⟨h0, _⟩ | ⟨_, a, ha⟩
        · exact False.elim (he₀ (hcol0 ▸ h0))
        · exact ⟨a, ha⟩
      exact ⟨a, by rw [← ha, ← hcol0, ofCols_eq_self]⟩
    · rintro ⟨a, rfl⟩
      have hcol1 : a • e₀ - e₁ ≠ 0 := fun h0 ↦ by
        have hi := congrFun h0 i₁; simp [e₀, e₁, hi01.symm] at hi
      have hsub : ofCols e₀ (a • e₀) - E₂ = ofCols 0 (a • e₀ - e₁) := by
        ext i j; fin_cases j <;> simp [E₂, e₀, e₁, i₀, i₁, ofCols]
      have hr1 : (ofCols e₀ (a • e₀)).rank = 1 :=
        (rank_eq_one_iff_cols _).mpr (Or.inr ⟨by simpa using he₀, a, by simp⟩)
      have hr2 : (ofCols 0 (a • e₀ - e₁)).rank = 1 :=
        (rank_eq_one_iff_cols _).mpr (Or.inl ⟨by simp, by simpa using hcol1⟩)
      exact ⟨⟨hr1, by rw [hsub]; exact hr2⟩, by simp⟩
  let D₂ := (Finset.univ : Finset K) ×ˢ (Finset.univ.erase (0 : K))
  have hS₂_eq : S₂ = D₂.image
      (fun p ↦ ofCols (p.2⁻¹ • (e₁ - p.1 • e₀)) ((p.1 + p.2) • (p.2⁻¹ • (e₁ - p.1 • e₀)))) := by
    ext X
    simp only [S₂, S, D₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hrk1, hrk2⟩, hcol0_ne0, hcol0_nee0⟩
      obtain ⟨a, ha⟩ : ∃ a : K, X.col 1 = a • X.col 0 := by
        rcases (rank_eq_one_iff_cols X).mp hrk1 with ⟨h0, _⟩ | ⟨_, a, ha⟩
        · exact False.elim (hcol0_ne0 h0)
        · exact ⟨a, ha⟩
      have hsub0 : (X - E₂).col 0 = X.col 0 - e₀ := by
        ext i; simp [E₂, e₀, i₀, ofCols, Matrix.col_apply]
      have hsub1 : (X - E₂).col 1 = X.col 1 - e₁ := by
        ext i; simp [E₂, e₁, i₁, ofCols, Matrix.col_apply]
      obtain ⟨b, hb⟩ : ∃ b : K, X.col 1 - e₁ = b • (X.col 0 - e₀) := by
        rw [← hsub0, ← hsub1]
        rcases (rank_eq_one_iff_cols (X - E₂)).mp hrk2 with ⟨h0, _⟩ | ⟨_, b, hb⟩
        · exact False.elim (sub_ne_zero.mpr hcol0_nee0 (hsub0 ▸ h0))
        · exact ⟨b, hb⟩
      have hrel : (a - b) • X.col 0 = e₁ - b • e₀ := by
        rw [ha] at hb
        ext i; have hbi := congrFun hb i
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hbi ⊢
        calc (a - b) * X.col 0 i = a * X.col 0 i - e₁ i + (e₁ i - b * X.col 0 i) := by ring
          _ = b * (X.col 0 i - e₀ i) + (e₁ i - b * X.col 0 i) := by rw [hbi]
          _ = e₁ i - b * e₀ i := by ring
      have hab : a - b ≠ 0 := fun h0 ↦ by
        have hi := congrFun hrel i₁; simp [h0, e₀, e₁, hi01.symm] at hi
      have hcol0_eq : X.col 0 = (a - b)⁻¹ • (e₁ - b • e₀) := by rw [← hrel, inv_smul_smul₀ hab]
      exact ⟨(b, a - b), ⟨hab, trivial⟩,
        by rw [add_sub_cancel, ← hcol0_eq, ← ha, ofCols_eq_self]⟩
    · rintro ⟨⟨b, c⟩, ⟨hc, _⟩, rfl⟩
      have hcol0_ne0 : c⁻¹ • (e₁ - b • e₀) ≠ 0 := fun h0 ↦ by
        have hi := congrFun h0 i₁; simp [e₀, e₁, hi01.symm, hc] at hi
      have hcol0_nee0 : c⁻¹ • (e₁ - b • e₀) ≠ e₀ := fun h0 ↦ by
        have hi := congrFun h0 i₁; simp [e₀, e₁, hi01.symm, hc] at hi
      have hsub : ofCols (c⁻¹ • (e₁ - b • e₀)) ((b + c) • (c⁻¹ • (e₁ - b • e₀))) - E₂ =
          ofCols (c⁻¹ • (e₁ - b • e₀) - e₀) (b • (c⁻¹ • (e₁ - b • e₀) - e₀)) := by
        ext i j; fin_cases j <;> simp [E₂, e₀, e₁, i₀, i₁, ofCols]; field_simp [hc]; ring
      have hr1 : (ofCols (c⁻¹ • (e₁ - b • e₀)) ((b + c) • (c⁻¹ • (e₁ - b • e₀)))).rank = 1 :=
        (rank_eq_one_iff_cols _).mpr (Or.inr ⟨by simpa using hcol0_ne0, b + c, by simp⟩)
      have hr2 : (ofCols (c⁻¹ • (e₁ - b • e₀) - e₀) (b • (c⁻¹ • (e₁ - b • e₀) - e₀))).rank = 1 :=
        (rank_eq_one_iff_cols _).mpr (Or.inr ⟨by simpa [sub_eq_zero] using hcol0_nee0, b, by simp⟩)
      exact ⟨⟨hr1, by rw [hsub]; exact hr2⟩, by simpa using hcol0_ne0, by simpa using hcol0_nee0⟩
  have hinj₀ : Function.Injective (fun b : K ↦ ofCols 0 (e₁ - b • e₀)) := fun b₁ b₂ h ↦ by
    have hi := congrFun (ofCols_inj h).2 i₀; simpa [e₀, e₁, hi01] using hi
  have hinj₁ : Function.Injective (fun a : K ↦ ofCols e₀ (a • e₀)) := fun a₁ a₂ h ↦ by
    have hcol1 := (ofCols_inj h).2
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at hcol1
    exact sub_eq_zero.mp (hcol1.resolve_right he₀)
  have hinj₂ : Set.InjOn
      (fun p : K × K ↦ ofCols (p.2⁻¹ • (e₁ - p.1 • e₀)) ((p.1 + p.2) • (p.2⁻¹ • (e₁ - p.1 • e₀))))
      D₂ := by
    intro p _ q hq h
    have hq2 : q.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hq).2).1
    have hcol0 := (ofCols_inj h).1
    have h2 : p.2 = q.2 := by
      have hi := congrFun hcol0 i₁; simpa [e₀, e₁, hi01.symm] using hi
    have h1 : p.1 = q.1 := by
      have hi := congrFun hcol0 i₀; simpa [e₀, e₁, hi01, h2, hq2] using hi
    exact Prod.ext h1 h2
  rw [hpart, hS₀_eq, hS₁_eq, hS₂_eq, Finset.card_image_of_injective _ hinj₀,
    Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injOn hinj₂]
  dsimp [D₂]
  rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hq1 : 1 ≤ Fintype.card K := Fintype.card_pos
  zify [hq1]; ring

private lemma rank_sub_comm {K : Type*} [Field K] {d : ℕ}
    (A B : Matrix (Fin d) (Fin 2) K) : (B - A).rank = (A - B).rank := by
  have hneg : B - A = (-1 : K) • (A - B) := by ext i j; simp
  rw [hneg, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by simp))]

private lemma card_bilinGraph_commonNeighbors (K : Type*) [Field K] [Fintype K] {d : ℕ}
    [DecidableRel (bilinGraph K d).Adj] (A B : Matrix (Fin d) (Fin 2) K) :
    Fintype.card ((bilinGraph K d).commonNeighbors A B) =
      #(Finset.univ.filter fun X : Matrix (Fin d) (Fin 2) K ↦
        X.rank = 1 ∧ (X - (B - A)).rank = 1) := by
  rw [← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun C : (bilinGraph K d).commonNeighbors A B ↦
    (⟨C.1 - A, by
      have hC := C.2
      rw [SimpleGraph.mem_commonNeighbors] at hC
      have hsub : C.1 - A - (B - A) = C.1 - B := by ext i j; simp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rank_sub_comm A C.1).trans hC.1,
        by rw [hsub]; exact (rank_sub_comm B C.1).trans hC.2⟩⟩ :
      {X : Matrix (Fin d) (Fin 2) K // X ∈ Finset.univ.filter fun X ↦
        X.rank = 1 ∧ (X - (B - A)).rank = 1})) ⟨?_, ?_⟩
  · intro C₁ C₂ h; exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))
  · intro X
    rcases Finset.mem_filter.mp X.2 with ⟨_, hr1, hr2⟩
    have hsub : X.1 + A - B = X.1 - (B - A) := by ext i j; simp [sub_eq_add_neg, add_assoc]
    refine ⟨⟨X.1 + A, ?_⟩, Subtype.ext (add_sub_cancel_right X.1 A)⟩
    simp only [SimpleGraph.mem_commonNeighbors, bilinGraph_adj]
    refine ⟨(rank_sub_comm (X.1 + A) A).trans ?_, (rank_sub_comm (X.1 + A) B).trans ?_⟩
    · rw [add_sub_cancel_right]; exact hr1
    · rw [hsub]; exact hr2

private lemma card_filter_rank_equiv {K : Type*} [Field K] [Fintype K] {d : ℕ}
    (eL : (Fin d → K) ≃ₗ[K] (Fin d → K)) (eR : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K))
    (D E : Matrix (Fin d) (Fin 2) K)
    (hred : ∀ u : Fin 2 → K, E *ᵥ u = eL (D *ᵥ eR u)) :
    #(Finset.univ.filter fun X : Matrix (Fin d) (Fin 2) K ↦ X.rank = 1 ∧ (X - D).rank = 1) =
    #(Finset.univ.filter fun Y : Matrix (Fin d) (Fin 2) K ↦ Y.rank = 1 ∧ (Y - E).rank = 1) := by
  have hmul : ∀ (fL : (Fin d → K) ≃ₗ[K] (Fin d → K)) (fR : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K))
      (X : Matrix (Fin d) (Fin 2) K) (u : Fin 2 → K),
      (Matrix.of fun i j ↦ fL (X *ᵥ fR (Pi.single j 1)) i) *ᵥ u = fL (X *ᵥ fR u) := by
    intro fL fR X u
    have hu : u = ∑ j : Fin 2, u j • Pi.single j 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    calc (Matrix.of fun i j ↦ fL (X *ᵥ fR (Pi.single j 1)) i) *ᵥ u
        = ∑ j : Fin 2, u j • fL (X *ᵥ fR (Pi.single j 1)) := by
          ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
      _ = fL (X *ᵥ fR (∑ j : Fin 2, u j • Pi.single j 1)) := by
          rw [map_sum, Matrix.mulVec_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, Matrix.mulVec_smul, map_smul]
      _ = fL (X *ᵥ fR u) := by rw [← hu]
  refine Finset.card_bij (fun X _ ↦ Matrix.of fun i j ↦ eL (X *ᵥ eR (Pi.single j 1)) i)
    (fun X hX ↦ ?_) (fun X₁ _ X₂ _ heq ↦ ?_) (fun Y hY ↦ ?_)
  · rcases Finset.mem_filter.mp hX with ⟨_, hr1, hr2⟩
    have hY1 : (Matrix.of fun i j ↦ eL (X *ᵥ eR (Pi.single j 1)) i).rank = X.rank :=
      rank_equiv_left_right eL eR X _ (hmul eL eR X)
    have hY2 : ((Matrix.of fun i j ↦ eL (X *ᵥ eR (Pi.single j 1)) i) - E).rank = (X - D).rank := by
      refine rank_equiv_left_right eL eR (X - D) _ fun u ↦ ?_
      rw [Matrix.sub_mulVec, hmul eL eR X u, hred u, Matrix.sub_mulVec, map_sub]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY1.trans hr1, hY2.trans hr2⟩
  · ext i j
    have heR : ∀ w : Fin 2 → K, X₁ *ᵥ w = X₂ *ᵥ w := fun w ↦ by
      rw [← eR.apply_symm_apply w]
      have hdecomp : eR.symm w = ∑ k : Fin 2, (eR.symm w k) • Pi.single k 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_smul, Matrix.mulVec_smul]; congr 1
      exact eL.injective (funext fun i' ↦ by simpa using congrFun (congrFun heq i') k)
    simpa [Matrix.mulVec_single] using congrFun (heR (Pi.single j 1)) i
  · rcases Finset.mem_filter.mp hY with ⟨_, hr1, hr2⟩
    let X := Matrix.of fun i j ↦ eL.symm (Y *ᵥ eR.symm (Pi.single j 1)) i
    have hX1 : X.rank = Y.rank := rank_equiv_left_right eL.symm eR.symm Y X (hmul eL.symm eR.symm Y)
    have hX2 : (X - D).rank = (Y - E).rank := by
      refine rank_equiv_left_right eL.symm eR.symm (Y - E) (X - D) fun u ↦ ?_
      rw [Matrix.sub_mulVec, hmul eL.symm eR.symm Y u, Matrix.sub_mulVec, map_sub]
      congr 1; apply eL.injective
      rw [eL.apply_symm_apply, hred (eR.symm u), eR.apply_symm_apply]
    refine ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX1.trans hr1, hX2.trans hr2⟩, ?_⟩
    ext i j
    have hcol : X *ᵥ eR (Pi.single j 1) = eL.symm (Y *ᵥ Pi.single j 1) := by
      simpa [X, eR.symm_apply_apply] using hmul eL.symm eR.symm Y (eR (Pi.single j 1))
    simp [hcol, Matrix.mulVec_single]

/-- The bilinear forms graph `Bilin(2, d, q)` over a finite field `K` of cardinality `q` with
`d ≥ 2` is strongly regular with parameters
`(q^(2d), (q + 1)(q^d - 1), q^2 + q^d - q - 2, q(q + 1))`. -/
theorem isSRGWith_bilinGraph (K : Type*) [Field K] [Fintype K] {d : ℕ}
    [DecidableRel (bilinGraph K d).Adj] (hd : 2 ≤ d) :
    (bilinGraph K d).IsSRGWith (Fintype.card K ^ (2 * d))
      ((Fintype.card K + 1) * (Fintype.card K ^ d - 1))
      (Fintype.card K ^ 2 + Fintype.card K ^ d - Fintype.card K - 2)
      (Fintype.card K * (Fintype.card K + 1)) where
  card := by
    change Fintype.card (Fin d → Fin 2 → K) = Fintype.card K ^ (2 * d)
    simp [← pow_mul, mul_comm]
  regular A := by
    classical
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (bilinGraph K d).neighborFinset A =
        (Finset.univ.filter fun M : Matrix (Fin d) (Fin 2) K ↦ M.rank = 1).image (· + A) := by
      ext B; simp only [SimpleGraph.mem_neighborFinset, bilinGraph_adj, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ⟨B - A, (rank_sub_comm A B).trans h, sub_add_cancel B A⟩, ?_⟩
      rintro ⟨M, hM, rfl⟩
      have hsub : A - (M + A) = -M := by ext i j; simp
      rw [hsub, ← zero_sub M]; exact (rank_sub_comm M 0).trans (by simpa using hM)
    rw [hbij, Finset.card_image_of_injective _ (add_left_injective A), card_rank_one_matrices]
  of_adj A B hadj := by
    rw [card_bilinGraph_commonNeighbors]
    obtain ⟨eL, eR, hred⟩ := exists_equiv_rank_one hd ((rank_sub_comm A B).trans hadj)
    rw [card_filter_rank_equiv eL eR _ _ hred]; exact card_common_E₁ K hd
  of_not_adj A B hne hnadj := by
    rw [card_bilinGraph_commonNeighbors]
    have hBA_rk_ne0 : (B - A).rank ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hne.symm (by
      ext i j
      have hmem : (B - A).col j ∈ LinearMap.range (B - A).mulVecLin :=
        ⟨Pi.single j 1, by ext i'; simp [Matrix.mulVec_single]⟩
      rw [Submodule.finrank_eq_zero.mp h0, Submodule.mem_bot] at hmem
      exact congrFun hmem i)
    have hBA_le2 : (B - A).rank ≤ 2 := (B - A).rank_le_width
    have hBA_ne1 : (B - A).rank ≠ 1 := fun h1 ↦ hnadj ((rank_sub_comm B A).trans h1)
    obtain ⟨eL, hred⟩ := exists_equiv_rank_two hd (by omega : (B - A).rank = 2)
    rw [card_filter_rank_equiv eL (LinearEquiv.refl K _) _ _ hred]; exact card_common_E₂ K hd

/-- The bilinear forms graph `Bilin(2, 3, 2)` is strongly regular with parameters
`(64, 21, 8, 6)`. -/
theorem isSRGWith_bilinGraph_2_3_2 [DecidableRel (bilinGraph (ZMod 2) 3).Adj] :
    (bilinGraph (ZMod 2) 3).IsSRGWith 64 21 8 6 := by
  simpa using isSRGWith_bilinGraph (ZMod 2) (by decide : 2 ≤ 3)

/-- The bilinear forms graph `Bilin(2, 2, 3)` is strongly regular with parameters
`(81, 32, 13, 12)`. -/
theorem isSRGWith_bilinGraph_2_2_3 [DecidableRel (bilinGraph (ZMod 3) 2).Adj] :
    (bilinGraph (ZMod 3) 2).IsSRGWith 81 32 13 12 := by
  simpa using isSRGWith_bilinGraph (ZMod 3) (by decide : 2 ≤ 2)

end BilinearFormsGraph

end Papers.arxiv_2012_08390
