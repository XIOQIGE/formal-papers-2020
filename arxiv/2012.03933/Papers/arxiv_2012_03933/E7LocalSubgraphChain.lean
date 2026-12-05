module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2012_03933.BinaryDecompGraphs
public import Papers.arxiv_2012_03933.RootLineSystems
public import Papers.arxiv_2012_03933.StronglyRegularModels
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Basic

import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Papers.arxiv_2012_03933.SchlafliUniqueness
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Datum

/-!
# The `E₇` Local Subgraph Chain `Schläfliᶜ → Clebschᶜ → T(5) → K₂ □ K₃ → K₁ ⊔ K₂`

Formalizes the local-subgraph descent of the `E₇` binary decomposition graph along the Section 4
exceptional combinatorial sequence in Benjamin Nasmith's *An Exceptional Combinatorial Sequence
and Standard Model Particles* (`arXiv:2012.03933`):

* `e7Step1Roots` (`27` roots, `{c₆ = 1}`): `srg(27, 16, 10, 8)`, vertex-transitive and
  isomorphic to `schlafliGraphᶜ` (hence `schlafliGraphᶜ` and `schlafliGraph` are
  vertex-transitive);
* `e7Step2Roots` (`16` roots, `{c₆ = c₅ = 1}`): local subgraph of `e7Step1Roots`
  (`schlafliGraphᶜ`) and isomorphic to `clebschComplGraph` (`srg(16, 10, 6, 6)`);
* `e7Step3Roots` (`10` roots, `{c₆ = c₅ = c₄ = 1}`): local subgraph of `e7Step2Roots` and
  isomorphic to `triangularGraph 5`;
* `e7Step4Roots` (`6` roots, `{c₆ = c₅ = c₄ = c₃ = 1}`): local subgraph of `e7Step3Roots` and
  isomorphic to `rookGraph 2 3`;
* `e7Step5Roots` (`3` roots, `{c₆ = c₅ = c₄ = c₃ = 1, c₁ + c₂ = 1}`): local subgraph of
  `e7Step4Roots` and isomorphic to `K₁ ⊔ K₂`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped Matrix
open SimpleGraph TauCeti.DynkinType

section ComputableE7Tables

private def e7Cartan : Matrix (Fin 7) (Fin 7) ℤ := !![
  2, 0, -1, 0, 0, 0, 0;
  0, 2, 0, -1, 0, 0, 0;
  -1, 0, 2, -1, 0, 0, 0;
  0, -1, -1, 2, -1, 0, 0;
  0, 0, 0, -1, 2, -1, 0;
  0, 0, 0, 0, -1, 2, -1;
  0, 0, 0, 0, 0, -1, 2]

private lemma e7Cartan_eq : e7Cartan = CartanMatrix.E 7 := by
  rw [CartanMatrix.E_seven_eq]; rfl

/-- Embeds a positive root index `i : Fin 63` into `Fin E7.numRoots`. -/
@[expose] def e7PosIdx (i : Fin 63) : Fin TauCeti.DynkinType.E7.numRoots :=
  Fin.cast TauCeti.DynkinType.numRoots_E7.symm (Fin.castAdd 63 i)

lemma e7PosIdx_injective : Function.Injective e7PosIdx := fun _ _ h ↦
  Fin.castAdd_injective 63 63 (Fin.ext (by simpa [e7PosIdx] using congrArg Fin.val h))

private def posCoroot (i : Fin 63) (k : Fin 7) : ℤ := e7PositiveCoroot i k

private def posPairing (i j : Fin 63) : ℤ :=
  ∑ a : Fin 7, ∑ b : Fin 7, posCoroot i a * e7Cartan a b * posCoroot j b

/-- The simple-coroot vector of positive `E₇` root `e7PosIdx i` is `e7PositiveCoroot i`. -/
lemma e7_coroot_posIdx (i : Fin 63) :
    (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).coroot (e7PosIdx i) =
      e7PositiveCoroot i := by
  simp only [simplyConnectedRootDatum_E7]
  change e7SimplyConnectedRootDatum.coroot (Fin.castAdd 63 i) = e7PositiveCoroot i
  rw [e7SimplyConnectedRootDatum_coroot, e7Coroot_apply,
    dite_eq_left (show (Fin.castAdd 63 i : ℕ) < 63 from i.isLt)]
  rfl

private lemma e7_pairing_posIdx (i j : Fin 63) :
    (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).pairing
      (e7PosIdx i) (e7PosIdx j) = posPairing i j := by
  simp only [simplyConnectedRootDatum_E7]
  change e7SimplyConnectedRootDatum.pairing (Fin.castAdd 63 i) (Fin.castAdd 63 j) =
    posPairing i j
  rw [e7SimplyConnectedRootDatum_pairing, e7Root_eq_mulVec, e7Coroot_apply,
    dite_eq_left (show (Fin.castAdd 63 i : ℕ) < 63 from i.isLt), e7Coroot_apply,
    dite_eq_left (show (Fin.castAdd 63 j : ℕ) < 63 from j.isLt), ← e7Cartan_eq]
  change (e7Cartan *ᵥ e7PositiveCoroot i) ⬝ᵥ e7PositiveCoroot j = posPairing i j
  simp only [dotProduct, Matrix.mulVec, posPairing, posCoroot, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hsym : e7Cartan b a = e7Cartan a b := by
    have h := congrFun (congrFun (CartanMatrix.E_isSymm 7) b) a
    rw [Matrix.transpose_apply, ← e7Cartan_eq] at h; exact h.symm
  rw [hsym]; ring

private def s1Idxs : Vector (Fin 63) 27 :=
  #v[6, 7, 13, 19, 25, 26, 31, 33, 36, 38, 41, 42, 45, 46,
     47, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62]

private def s1Idx (i : Fin 27) : Fin 63 := s1Idxs[i.1]

private def s1Inv : Vector (Fin 27) 63 := #v[
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0,
  0, 0, 0, 0, 4, 5, 0, 0, 0, 0, 6, 0, 7, 0, 0, 8, 0, 9, 0, 0, 10,
  11, 0, 0, 12, 13, 14, 0, 15, 16, 0, 17, 18, 0, 19, 20, 21, 22, 23, 24, 25, 26]

private def s1InvIdx (k : Fin 63) : Fin 27 := s1Inv[k.1]

private def s1Coroots : Vector (Vector ℤ 7) 27 := #v[
  #v[0, 0, 0, 0, 0, 0, 1], #v[0, 0, 0, 0, 0, 1, 1], #v[0, 0, 0, 0, 1, 1, 1],
  #v[0, 0, 0, 1, 1, 1, 1], #v[0, 0, 1, 1, 1, 1, 1], #v[0, 1, 0, 1, 1, 1, 1],
  #v[0, 1, 1, 1, 1, 1, 1], #v[1, 0, 1, 1, 1, 1, 1], #v[0, 1, 1, 2, 1, 1, 1],
  #v[1, 1, 1, 1, 1, 1, 1], #v[0, 1, 1, 2, 2, 1, 1], #v[1, 1, 1, 2, 1, 1, 1],
  #v[0, 1, 1, 2, 2, 2, 1], #v[1, 1, 1, 2, 2, 1, 1], #v[1, 1, 2, 2, 1, 1, 1],
  #v[1, 1, 1, 2, 2, 2, 1], #v[1, 1, 2, 2, 2, 1, 1], #v[1, 1, 2, 2, 2, 2, 1],
  #v[1, 1, 2, 3, 2, 1, 1], #v[1, 1, 2, 3, 2, 2, 1], #v[1, 2, 2, 3, 2, 1, 1],
  #v[1, 1, 2, 3, 3, 2, 1], #v[1, 2, 2, 3, 2, 2, 1], #v[1, 2, 2, 3, 3, 2, 1],
  #v[1, 2, 2, 4, 3, 2, 1], #v[1, 2, 3, 4, 3, 2, 1], #v[2, 2, 3, 4, 3, 2, 1]]

private def s1CorootVal (i : Fin 27) (k : Fin 7) : ℤ := (s1Coroots[i.1])[k.1]

private def s1AdjTable : Vector (Vector Bool 27) 27 := #v[
  #v[false, true, true, true, true, true, true, true, true, true, true, true, false, true,
     true, false, true, false, true, false, true, false, false, false, false, false, false],
  #v[true, false, true, true, true, true, true, true, true, true, false, true, true, false,
     true, true, false, true, false, true, false, false, true, false, false, false, false],
  #v[true, true, false, true, true, true, true, true, false, true, true, false, true, true,
     false, true, true, true, false, false, false, true, false, true, false, false, false],
  #v[true, true, true, false, true, true, false, true, true, false, true, true, true, true,
     false, true, false, false, true, true, false, true, false, false, true, false, false],
  #v[true, true, true, true, false, false, true, true, true, false, true, false, true, false,
     true, false, true, true, true, true, false, true, false, false, false, true, false],
  #v[true, true, true, true, false, false, true, false, true, true, true, true, true, true,
     false, true, false, false, false, false, true, false, true, true, true, false, false],
  #v[true, true, true, false, true, true, false, false, true, true, true, false, true, false,
     true, false, true, true, false, false, true, false, true, true, false, true, false],
  #v[true, true, true, true, true, false, false, false, false, true, false, true, false, true,
     true, true, true, true, true, true, false, true, false, false, false, false, true],
  #v[true, true, false, true, true, true, true, false, false, false, true, true, true, false,
     true, false, false, false, true, true, true, false, true, false, true, true, false],
  #v[true, true, true, false, false, true, true, true, false, false, false, true, false, true,
     true, true, true, true, false, false, true, false, true, true, false, false, true],
  #v[true, false, true, true, true, true, true, false, true, false, false, false, true, true,
     false, false, true, false, true, false, true, true, false, true, true, true, false],
  #v[true, true, false, true, false, true, false, true, true, true, false, false, false, true,
     true, true, false, false, true, true, true, false, true, false, true, false, true],
  #v[false, true, true, true, true, true, true, false, true, false, true, false, false, false,
     false, true, false, true, false, true, false, true, true, true, true, true, false],
  #v[true, false, true, true, false, true, false, true, false, true, true, true, false, false,
     false, true, true, false, true, false, true, true, false, true, true, false, true],
  #v[true, true, false, false, true, false, true, true, true, true, false, true, false, false,
     false, false, true, true, true, true, true, false, true, false, false, true, true],
  #v[false, true, true, true, false, true, false, true, false, true, false, true, true, true,
     false, false, false, true, false, true, false, true, true, true, true, false, true],
  #v[true, false, true, false, true, false, true, true, false, true, true, false, false, true,
     true, false, false, true, true, false, true, true, false, true, false, true, true],
  #v[false, true, true, false, true, false, true, true, false, true, false, false, true, false,
     true, true, true, false, false, true, false, true, true, true, false, true, true],
  #v[true, false, false, true, true, false, false, true, true, false, true, true, false, true,
     true, false, true, false, false, true, true, true, false, false, true, true, true],
  #v[false, true, false, true, true, false, false, true, true, false, false, true, true, false,
     true, true, false, true, true, false, false, true, true, false, true, true, true],
  #v[true, false, false, false, false, true, true, false, true, true, true, true, false, true,
     true, false, true, false, true, false, false, false, true, true, true, true, true],
  #v[false, false, true, true, true, false, false, true, false, false, true, false, true, true,
     false, true, true, true, true, true, false, false, false, true, true, true, true],
  #v[false, true, false, false, false, true, true, false, true, true, false, true, true, false,
     true, true, false, true, false, true, true, false, false, true, true, true, true],
  #v[false, false, true, false, false, true, true, false, false, true, true, false, true, true,
     false, true, true, true, false, false, true, true, true, false, true, true, true],
  #v[false, false, false, true, false, true, false, false, true, false, true, true, true, true,
     false, true, false, false, true, true, true, true, true, true, false, true, true],
  #v[false, false, false, false, true, false, true, false, true, false, true, false, true, false,
     true, false, true, true, true, true, true, true, true, true, true, false, true],
  #v[false, false, false, false, false, false, false, true, false, true, false, true, false, true,
     true, true, true, true, true, true, true, true, true, true, true, true, false]]

private def s1Gens : Vector (Vector (Fin 27) 27) 6 := #v[
  #v[0, 1, 2, 3, 7, 5, 9, 4, 11, 6, 13, 8, 15, 10, 14, 12,
     16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 25],
  #v[0, 1, 2, 5, 6, 3, 4, 9, 8, 7, 10, 11, 12, 13, 14, 15,
     16, 17, 20, 22, 18, 23, 19, 21, 24, 25, 26],
  #v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 14, 12, 16, 11, 17,
     13, 15, 18, 19, 20, 21, 22, 23, 25, 24, 26],
  #v[0, 1, 3, 2, 4, 5, 8, 7, 6, 11, 10, 9, 12, 13, 14, 15,
     18, 19, 16, 17, 20, 21, 22, 24, 23, 25, 26],
  #v[0, 2, 1, 3, 4, 5, 6, 7, 10, 9, 8, 13, 12, 11, 16, 15,
     14, 17, 18, 21, 20, 19, 23, 22, 24, 25, 26],
  #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 11, 10, 15, 14, 13,
     17, 16, 19, 18, 22, 21, 20, 23, 24, 25, 26]]

private def s1GenFn (m : Fin 6) (i : Fin 27) : Fin 27 := (s1Gens[m.1])[i.1]

private def s1Words : Vector (List (Fin 6)) 27 := #v[
  [], [5], [4, 5], [3, 4, 5], [2, 3, 4, 5], [1, 3, 4, 5], [2, 1, 3, 4, 5], [0, 2, 3, 4, 5],
  [3, 2, 1, 3, 4, 5], [0, 2, 1, 3, 4, 5], [4, 3, 2, 1, 3, 4, 5], [3, 0, 2, 1, 3, 4, 5],
  [5, 4, 3, 2, 1, 3, 4, 5], [4, 3, 0, 2, 1, 3, 4, 5], [2, 3, 0, 2, 1, 3, 4, 5],
  [5, 4, 3, 0, 2, 1, 3, 4, 5], [4, 2, 3, 0, 2, 1, 3, 4, 5], [5, 4, 2, 3, 0, 2, 1, 3, 4, 5],
  [3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
  [1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [4, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
  [5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
  [3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
  [2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
  [0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5]]

private def s1FinAdj (i j : Fin 27) : Bool := (s1AdjTable[i.1])[j.1]

private lemma s1AdjTable_symm : ∀ i j : Fin 27, s1FinAdj i j = s1FinAdj j i := by decide
private lemma s1AdjTable_loopless : ∀ i : Fin 27, s1FinAdj i i = false := by decide

private def s1FinGraph : SimpleGraph (Fin 27) where
  Adj i j := s1FinAdj i j = true
  symm := ⟨fun i j h ↦ by rwa [s1AdjTable_symm j i]⟩
  loopless := ⟨fun i h ↦ by simp [s1AdjTable_loopless i] at h⟩

private instance instDecidableRelS1FinGraph : DecidableRel s1FinGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (s1FinAdj i j = true))

private lemma s1Inv_left : ∀ i : Fin 27, s1InvIdx (s1Idx i) = i := by decide
private lemma s1Inv_right : ∀ k : Fin 63,
    e7PositiveCoroot k 6 = 1 ↔ s1Idx (s1InvIdx k) = k := by decide
private lemma s1Coroots_eq : ∀ (i : Fin 27) (k : Fin 7),
    posCoroot (s1Idx i) k = s1CorootVal i k := by decide +kernel
private lemma s1Pairing_eq : ∀ i j : Fin 27,
    ((i ≠ j ∧ (∑ a : Fin 7, ∑ b : Fin 7,
      s1CorootVal i a * e7Cartan a b * s1CorootVal j b) ≠ 0) ↔
      s1FinAdj i j = true) := by decide +kernel

private lemma card_filter_eq_countP {n : ℕ} (p : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n ↦ p i = true).card = (List.finRange n).countP p := by
  have h1 : (Finset.univ.filter fun i : Fin n ↦ p i = true) =
      ((List.finRange n).filter p).toFinset := by
    ext i; simp
  rw [h1, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p),
    List.countP_eq_length_filter]

private lemma s1_deg_16 :
    ∀ a : Fin 27, (List.finRange 27).countP (fun c ↦ s1FinAdj a c) = 16 := by decide +kernel
private lemma s1_common_10_8 :
    ∀ a b : Fin 27, a ≠ b →
      (List.finRange 27).countP (fun c ↦ s1FinAdj a c && s1FinAdj b c) =
        if s1FinAdj a b then 10 else 8 := by decide +kernel

private lemma s1FinGraph_isSRG : s1FinGraph.IsSRGWith 27 16 10 8 where
  card := Fintype.card_fin 27
  regular a := by
    rw [← card_neighborFinset_eq_degree]
    have hf : s1FinGraph.neighborFinset a =
        Finset.univ.filter (fun c : Fin 27 ↦ s1FinAdj a c = true) := by
      ext c; simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [hf, card_filter_eq_countP (fun c ↦ s1FinAdj a c), s1_deg_16 a]
  of_adj a b hab := by
    have hf : (Finset.univ.filter fun c : Fin 27 ↦
        (s1FinAdj a c && s1FinAdj b c) = true).card =
        Fintype.card (s1FinGraph.commonNeighbors a b) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun c ↦ ?_)
      simp [SimpleGraph.commonNeighbors, s1FinGraph, Bool.and_eq_true]
    have hta : s1FinAdj a b = true := hab
    rw [← hf, card_filter_eq_countP, s1_common_10_8 a b hab.ne, hta]; rfl
  of_not_adj a b hne hna := by
    have hfa : s1FinAdj a b = false := Bool.eq_false_iff.mpr hna
    have hf : (Finset.univ.filter fun c : Fin 27 ↦
        (s1FinAdj a c && s1FinAdj b c) = true).card =
        Fintype.card (s1FinGraph.commonNeighbors a b) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun c ↦ ?_)
      simp [SimpleGraph.commonNeighbors, s1FinGraph, Bool.and_eq_true]
    rw [← hf, card_filter_eq_countP, s1_common_10_8 a b hne, hfa]; rfl

private lemma s1Gens_invol : ∀ m : Fin 6, ∀ i : Fin 27, s1GenFn m (s1GenFn m i) = i := by
  decide
private lemma s1Gens_adj : ∀ m : Fin 6, ∀ i j : Fin 27,
    s1FinAdj (s1GenFn m i) (s1GenFn m j) = s1FinAdj i j := by decide +kernel
private lemma s1Words_reach : ∀ v : Fin 27,
    (s1Words[v.1]).foldl (fun x m ↦ s1GenFn m x) v = 0 := by decide

private def s1GenIso (m : Fin 6) : s1FinGraph ≃g s1FinGraph where
  toEquiv := ⟨s1GenFn m, s1GenFn m, s1Gens_invol m, s1Gens_invol m⟩
  map_rel_iff' {a b} := by simp [s1FinGraph, s1Gens_adj m a b]

private def s1WordIso : List (Fin 6) → (s1FinGraph ≃g s1FinGraph)
  | [] => RelIso.refl s1FinGraph.Adj
  | m :: ms => (s1GenIso m).trans (s1WordIso ms)

private lemma s1WordIso_apply (l : List (Fin 6)) (x : Fin 27) :
    s1WordIso l x = l.foldl (fun acc m ↦ s1GenFn m acc) x := by
  induction l generalizing x with
  | nil => simp [s1WordIso]
  | cons m ms ih =>
    simp only [s1WordIso, RelIso.trans_apply, List.foldl_cons]
    exact ih (s1GenFn m x)

private lemma isVertexTransitive_s1FinGraph : s1FinGraph.IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]; intro u v
  refine ⟨(s1WordIso s1Words[u.1]).trans (s1WordIso s1Words[v.1]).symm, ?_⟩
  simp only [RelIso.trans_apply]
  have hu : s1WordIso s1Words[u.1] u = 0 := by rw [s1WordIso_apply]; exact s1Words_reach u
  have hv : s1WordIso s1Words[v.1] v = 0 := by rw [s1WordIso_apply]; exact s1Words_reach v
  rw [hu, ← hv, RelIso.symm_apply_apply]

end ComputableE7Tables

section StepDefinitions

/-- Step 1 of the `E₇` sequence (`27` roots with `c₆ = 1`). -/
@[expose] def e7Step1Roots : Set (Fin TauCeti.DynkinType.E7.numRoots) :=
  {k | ∃ i : Fin 63, k = e7PosIdx i ∧ e7PositiveCoroot i 6 = 1}

/-- Step 2 of the `E₇` sequence (`16` roots with `c₆ = c₅ = 1`). -/
@[expose] def e7Step2Roots : Set (Fin TauCeti.DynkinType.E7.numRoots) :=
  {k | ∃ i : Fin 63, k = e7PosIdx i ∧
    e7PositiveCoroot i 6 = 1 ∧ e7PositiveCoroot i 5 = 1}

/-- Step 3 of the `E₇` sequence (`10` roots with `c₆ = c₅ = c₄ = 1`). -/
@[expose] def e7Step3Roots : Set (Fin TauCeti.DynkinType.E7.numRoots) :=
  {k | ∃ i : Fin 63, k = e7PosIdx i ∧
    e7PositiveCoroot i 6 = 1 ∧ e7PositiveCoroot i 5 = 1 ∧ e7PositiveCoroot i 4 = 1}

/-- Step 4 of the `E₇` sequence (`6` roots with `c₆ = c₅ = c₄ = c₃ = 1`). -/
@[expose] def e7Step4Roots : Set (Fin TauCeti.DynkinType.E7.numRoots) :=
  {k | ∃ i : Fin 63, k = e7PosIdx i ∧
    e7PositiveCoroot i 6 = 1 ∧ e7PositiveCoroot i 5 = 1 ∧
    e7PositiveCoroot i 4 = 1 ∧ e7PositiveCoroot i 3 = 1}

/-- Step 5 of the `E₇` sequence (`3` roots with `c₆ = c₅ = c₄ = c₃ = 1` and `c₁ + c₂ = 1`). -/
@[expose] def e7Step5Roots : Set (Fin TauCeti.DynkinType.E7.numRoots) :=
  {k | ∃ i : Fin 63, k = e7PosIdx i ∧
    e7PositiveCoroot i 6 = 1 ∧ e7PositiveCoroot i 5 = 1 ∧
    e7PositiveCoroot i 4 = 1 ∧ e7PositiveCoroot i 3 = 1 ∧
    e7PositiveCoroot i 1 + e7PositiveCoroot i 2 = 1}

theorem mem_e7Step1Roots {k : Fin TauCeti.DynkinType.E7.numRoots} :
    k ∈ e7Step1Roots ↔ ∃ i : Fin 63, k = e7PosIdx i ∧ e7PositiveCoroot i 6 = 1 := Iff.rfl

theorem mem_e7Step2Roots {k : Fin TauCeti.DynkinType.E7.numRoots} :
    k ∈ e7Step2Roots ↔
      ∃ i : Fin 63, k = e7PosIdx i ∧ e7PositiveCoroot i 6 = 1 ∧ e7PositiveCoroot i 5 = 1 :=
  Iff.rfl

theorem mem_e7Step3Roots {k : Fin TauCeti.DynkinType.E7.numRoots} :
    k ∈ e7Step3Roots ↔
      ∃ i : Fin 63, k = e7PosIdx i ∧ e7PositiveCoroot i 6 = 1 ∧
        e7PositiveCoroot i 5 = 1 ∧ e7PositiveCoroot i 4 = 1 := Iff.rfl

theorem mem_e7Step4Roots {k : Fin TauCeti.DynkinType.E7.numRoots} :
    k ∈ e7Step4Roots ↔
      ∃ i : Fin 63, k = e7PosIdx i ∧ e7PositiveCoroot i 6 = 1 ∧
        e7PositiveCoroot i 5 = 1 ∧ e7PositiveCoroot i 4 = 1 ∧
        e7PositiveCoroot i 3 = 1 := Iff.rfl

theorem mem_e7Step5Roots {k : Fin TauCeti.DynkinType.E7.numRoots} :
    k ∈ e7Step5Roots ↔
      ∃ i : Fin 63, k = e7PosIdx i ∧ e7PositiveCoroot i 6 = 1 ∧
        e7PositiveCoroot i 5 = 1 ∧ e7PositiveCoroot i 4 = 1 ∧
        e7PositiveCoroot i 3 = 1 ∧
        e7PositiveCoroot i 1 + e7PositiveCoroot i 2 = 1 := Iff.rfl

lemma e7Step1Roots_no_opp (a : Fin TauCeti.DynkinType.E7.numRoots) (ha : a ∈ e7Step1Roots)
    (b : Fin TauCeti.DynkinType.E7.numRoots) (hb : b ∈ e7Step1Roots) :
    b ≠ (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).reflectionPerm a a := by
  rcases ha with ⟨i, rfl, hi6⟩; rcases hb with ⟨j, rfl, hj6⟩
  intro h
  have hr := congrArg (fun k ↦
    (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).coroot k ⟨6, by decide⟩) h
  rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self,
    Pi.neg_apply, e7_coroot_posIdx, e7_coroot_posIdx] at hr
  change e7PositiveCoroot j 6 = -e7PositiveCoroot i 6 at hr
  omega

private lemma e7Step2_sub_1 : e7Step2Roots ⊆ e7Step1Roots :=
  fun _ ⟨i, hk, h6, _⟩ ↦ ⟨i, hk, h6⟩
private lemma e7Step3_sub_2 : e7Step3Roots ⊆ e7Step2Roots :=
  fun _ ⟨i, hk, h6, h5, _⟩ ↦ ⟨i, hk, h6, h5⟩
private lemma e7Step4_sub_3 : e7Step4Roots ⊆ e7Step3Roots :=
  fun _ ⟨i, hk, h6, h5, h4, _⟩ ↦ ⟨i, hk, h6, h5, h4⟩
private lemma e7Step5_sub_4 : e7Step5Roots ⊆ e7Step4Roots :=
  fun _ ⟨i, hk, h6, h5, h4, h3, _⟩ ↦ ⟨i, hk, h6, h5, h4, h3⟩

private lemma e7Step1_iso_finGraph :
    Nonempty (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step1Roots ≃g s1FinGraph) := by
  classical
  let toFin (x : e7Step1Roots) : Fin 27 := s1InvIdx x.2.choose
  have hmem (i : Fin 27) : e7PosIdx (s1Idx i) ∈ e7Step1Roots :=
    ⟨s1Idx i, rfl, (s1Inv_right _).mpr (by rw [s1Inv_left])⟩
  let ofFin (i : Fin 27) : e7Step1Roots := ⟨e7PosIdx (s1Idx i), hmem i⟩
  have hcho (x : e7Step1Roots) :
      e7PosIdx x.2.choose = x.1 ∧ e7PositiveCoroot x.2.choose 6 = 1 :=
    ⟨x.2.choose_spec.1.symm, x.2.choose_spec.2⟩
  refine ⟨{ toEquiv := ⟨toFin, ofFin, ?_, ?_⟩, map_rel_iff' := ?_ }⟩
  · intro ⟨x, hx⟩; apply Subtype.ext; dsimp only [toFin, ofFin]
    have h6 : e7PositiveCoroot hx.choose 6 = 1 := (hcho ⟨x, hx⟩).2
    rw [(s1Inv_right hx.choose).mp h6]
    exact (hcho ⟨x, hx⟩).1
  · intro i; dsimp only [toFin, ofFin]
    have hc : (hmem i).choose = s1Idx i := e7PosIdx_injective (hmem i).choose_spec.1.symm
    rw [hc]; exact s1Inv_left i
  · intro x y
    simp only [Equiv.coe_fn_mk, rootSubGraph_adj, ne_eq, Subtype.ext_iff, toFin]
    have hx_val : x.1 = e7PosIdx (s1Idx (s1InvIdx x.2.choose)) := by
      rw [(s1Inv_right x.2.choose).mp (hcho x).2]; exact (hcho x).1.symm
    have hy_val : y.1 = e7PosIdx (s1Idx (s1InvIdx y.2.choose)) := by
      rw [(s1Inv_right y.2.choose).mp (hcho y).2]; exact (hcho y).1.symm
    have hxy : s1InvIdx x.2.choose = s1InvIdx y.2.choose ↔ x.1 = y.1 := by
      constructor
      · intro h; rw [hx_val, hy_val, h]
      · intro h
        have h1 := e7PosIdx_injective (hx_val.symm.trans (h.trans hy_val))
        have h2 := congrArg s1InvIdx h1
        simpa only [s1Inv_left] using h2
    rw [← hxy]
    conv_rhs => rhs; rw [hx_val, hy_val, e7_pairing_posIdx]
    have hsum : posPairing (s1Idx (s1InvIdx x.2.choose)) (s1Idx (s1InvIdx y.2.choose)) =
        ∑ a : Fin 7, ∑ b : Fin 7,
          s1CorootVal (s1InvIdx x.2.choose) a * e7Cartan a b *
            s1CorootVal (s1InvIdx y.2.choose) b :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        rw [s1Coroots_eq _ a, s1Coroots_eq _ b]
    rw [hsum]
    exact (s1Pairing_eq (s1InvIdx x.2.choose) (s1InvIdx y.2.choose)).symm

theorem e7Step1_iso_schlafliCompl :
    Nonempty (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step1Roots ≃g schlafliGraphᶜ) := by
  obtain ⟨e1⟩ := e7Step1_iso_finGraph
  obtain ⟨e2⟩ := srg_27_16_10_8_unique s1FinGraph_isSRG
  exact ⟨e1.trans e2⟩

theorem isVertexTransitive_e7Step1 :
    (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step1Roots).IsVertexTransitive := by
  obtain ⟨e1⟩ := e7Step1_iso_finGraph
  exact isVertexTransitive_of_iso e1.symm isVertexTransitive_s1FinGraph

theorem isVertexTransitive_schlafliGraph_compl : schlafliGraphᶜ.IsVertexTransitive := by
  obtain ⟨e⟩ := e7Step1_iso_schlafliCompl
  exact isVertexTransitive_of_iso e isVertexTransitive_e7Step1

theorem isVertexTransitive_schlafliGraph : schlafliGraph.IsVertexTransitive :=
  (isVertexTransitive_compl_iff schlafliGraph).mp isVertexTransitive_schlafliGraph_compl

end StepDefinitions

section Step2AndStep3AndStep4AndStep5

private def s2Idxs : Vector (Fin 63) 16 :=
  #v[7, 13, 19, 25, 26, 31, 33, 36, 38, 41, 42, 46, 47, 50, 53, 56]

private def s2Idx (i : Fin 16) : Fin 63 := s2Idxs[i.1]

private def s2Inv : Vector (Fin 16) 63 := #v[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0,
  0, 0, 0, 0, 3, 4, 0, 0, 0, 0, 5, 0, 6, 0, 0, 7, 0, 8, 0, 0, 9,
  10, 0, 0, 0, 11, 12, 0, 0, 13, 0, 0, 14, 0, 0, 15, 0, 0, 0, 0, 0, 0]

private def s2InvIdx (k : Fin 63) : Fin 16 := s2Inv[k.1]

private def s2ClebschBits : Vector (Vector Bool 5) 16 := #v[
  #v[false, false, false, false, false], #v[false, false, false, true, true],
  #v[false, false, true, false, true], #v[false, true, false, false, true],
  #v[false, false, true, true, false], #v[false, true, false, true, false],
  #v[true, false, false, false, true], #v[false, true, true, false, false],
  #v[true, false, false, true, false], #v[false, true, true, true, true],
  #v[true, false, true, false, false], #v[true, false, true, true, true],
  #v[true, true, false, false, false], #v[true, true, false, true, true],
  #v[true, true, true, false, true], #v[true, true, true, true, false]]

private def s2Bits (i : Fin 16) (k : Fin 5) : Bool := (s2ClebschBits[i.1])[k.1]

private lemma s2Inv_left : ∀ i : Fin 16, s2InvIdx (s2Idx i) = i := by decide
private lemma s2Inv_right : ∀ k : Fin 63,
    (e7PositiveCoroot k 6 = 1 ∧ e7PositiveCoroot k 5 = 1) ↔
      s2Idx (s2InvIdx k) = k := by decide
private lemma s2Bits_even : ∀ i : Fin 16,
    hammingWeightBool (s2Bits i) % 2 = 0 := by decide
private lemma s2Bits_inj : ∀ i j : Fin 16, s2Bits i = s2Bits j → i = j := by decide
private lemma s2Bits_surj : ∀ w : Fin 5 → Bool, hammingWeightBool w % 2 = 0 →
    ∃ i : Fin 16, s2Bits i = w := by decide
private lemma s2Clebsch_adj : ∀ i j : Fin 16,
    (i ≠ j ∧ posPairing (s2Idx i) (s2Idx j) ≠ 0) ↔
      hammingDist (s2Bits i) (s2Bits j) = 2 := by decide +kernel

private lemma e7Step1_nb6_iff (k : Fin 63) (h6 : e7PositiveCoroot k 6 = 1) :
    (k ≠ 6 ∧ posPairing 6 k ≠ 0) ↔ e7PositiveCoroot k 5 = 1 := by
  revert k h6; decide +kernel

private lemma e7Step2_nb7_iff (k : Fin 63) (h6 : e7PositiveCoroot k 6 = 1)
    (h5 : e7PositiveCoroot k 5 = 1) :
    (k ≠ 7 ∧ posPairing 7 k ≠ 0) ↔ e7PositiveCoroot k 4 = 1 := by
  revert k h6 h5; decide +kernel

private lemma e7Step3_nb13_iff (k : Fin 63) (h6 : e7PositiveCoroot k 6 = 1)
    (h5 : e7PositiveCoroot k 5 = 1) (h4 : e7PositiveCoroot k 4 = 1) :
    (k ≠ 13 ∧ posPairing 13 k ≠ 0) ↔ e7PositiveCoroot k 3 = 1 := by
  revert k h6 h5 h4; decide +kernel

private lemma e7Step4_nb19_iff (k : Fin 63) (h6 : e7PositiveCoroot k 6 = 1)
    (h5 : e7PositiveCoroot k 5 = 1) (h4 : e7PositiveCoroot k 4 = 1)
    (h3 : e7PositiveCoroot k 3 = 1) :
    (k ≠ 19 ∧ posPairing 19 k ≠ 0) ↔
      e7PositiveCoroot k 1 + e7PositiveCoroot k 2 = 1 := by
  revert k h6 h5 h4 h3; decide +kernel

private lemma localSubgraph_rootChain {A B : Set (Fin TauCeti.DynkinType.E7.numRoots)}
    (hAB : B ⊆ A) (v : A)
    (hnb : ∀ x : A, (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 A).Adj v x ↔ x.1 ∈ B) :
    Nonempty (localSubgraph (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 A) v ≃g
      rootSubGraph .E7 isSimplyLaced_E7 valid_E7 B) := by
  refine ⟨{ toEquiv := ?_, map_rel_iff' := ?_ }⟩
  · exact
      { toFun := fun x ↦ ⟨x.1.1, (hnb x.1).mp x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hAB y.2⟩, (hnb ⟨y.1, hAB y.2⟩).mpr y.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  · intro a b
    simp only [Equiv.coe_fn_mk, rootSubGraph_adj, localSubgraph_adj, ne_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by simpa [Subtype.ext_iff] using h1, h2⟩

private lemma localSubgraph_rootChain_of_vt {A B : Set (Fin TauCeti.DynkinType.E7.numRoots)}
    (hAB : B ⊆ A) (hvt : (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 A).IsVertexTransitive)
    (v v0 : A)
    (hnb : ∀ x : A, (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 A).Adj v0 x ↔ x.1 ∈ B) :
    Nonempty (localSubgraph (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 A) v ≃g
      rootSubGraph .E7 isSimplyLaced_E7 valid_E7 B) := by
  obtain ⟨φ, hφ⟩ := (isVertexTransitive_iff.mp hvt) v v0
  let e1 : localSubgraph (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 A) v ≃g
      localSubgraph (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 A) v0 :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨φ x.1, by rw [← hφ]; exact φ.map_rel_iff.mpr x.2⟩
          invFun := fun y ↦ ⟨φ.symm y.1, by
            have hy : (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 A).Adj (φ v) y.1 :=
              Eq.subst (motive := fun z ↦
                (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 A).Adj z y.1) hφ.symm y.2
            rw [← φ.apply_symm_apply y.1, φ.map_rel_iff] at hy; exact hy⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (φ.symm_apply_apply _)
          right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (φ.apply_symm_apply _) }
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, localSubgraph_adj, RelIso.map_rel_iff] }
  obtain ⟨e2⟩ := localSubgraph_rootChain hAB v0 hnb
  exact ⟨e1.trans e2⟩

theorem localSubgraph_e7Step1_iso_e7Step2 (v : e7Step1Roots) :
    Nonempty (localSubgraph (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step1Roots) v ≃g
      rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step2Roots) := by
  let v0 : e7Step1Roots := ⟨e7PosIdx 6, ⟨6, rfl, by decide⟩⟩
  refine localSubgraph_rootChain_of_vt e7Step2_sub_1 isVertexTransitive_e7Step1 v v0
    fun ⟨x, hx⟩ ↦ ?_
  rcases hx with ⟨k, rfl, hk6⟩
  simp only [rootSubGraph_adj, ne_eq, Subtype.ext_iff, v0]
  rw [e7_pairing_posIdx, e7PosIdx_injective.eq_iff, eq_comm (a := 6)]
  constructor
  · intro hk; exact ⟨k, rfl, hk6, (e7Step1_nb6_iff k hk6).mp hk⟩
  · rintro ⟨j, hj, _, hj5⟩
    obtain rfl := e7PosIdx_injective hj
    exact (e7Step1_nb6_iff k hk6).mpr hj5

theorem e7Step2_iso_clebschCompl :
    Nonempty (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step2Roots ≃g clebschComplGraph) := by
  classical
  let toFin (x : e7Step2Roots) : Fin 16 := s2InvIdx x.2.choose
  have hmem (i : Fin 16) : e7PosIdx (s2Idx i) ∈ e7Step2Roots := by
    have h65 := (s2Inv_right (s2Idx i)).mpr (by rw [s2Inv_left])
    exact ⟨s2Idx i, rfl, h65.1, h65.2⟩
  let toClebsch (i : Fin 16) : ClebschVert := ⟨s2Bits i, s2Bits_even i⟩
  let ofClebsch (w : ClebschVert) : e7Step2Roots :=
    ⟨e7PosIdx (s2Idx (s2Bits_surj w.1 w.2).choose), hmem _⟩
  let toFun (x : e7Step2Roots) : ClebschVert := toClebsch (toFin x)
  have hcho (x : e7Step2Roots) :
      e7PosIdx x.2.choose = x.1 ∧
      e7PositiveCoroot x.2.choose 6 = 1 ∧ e7PositiveCoroot x.2.choose 5 = 1 :=
    ⟨x.2.choose_spec.1.symm, x.2.choose_spec.2⟩
  have hto_inj : Function.Injective toClebsch := fun i j h ↦
    s2Bits_inj i j (congrArg Subtype.val h)
  refine ⟨{ toEquiv := ⟨toFun, ofClebsch, ?_, ?_⟩, map_rel_iff' := ?_ }⟩
  · intro ⟨x, hx⟩; apply Subtype.ext
    dsimp only [toFun, ofClebsch, toFin]
    have hcho_w := (s2Bits_surj (toClebsch (s2InvIdx hx.choose)).1 (s2Bits_even _)).choose_spec
    have hid_i : (s2Bits_surj (toClebsch (s2InvIdx hx.choose)).1 (s2Bits_even _)).choose =
        s2InvIdx hx.choose :=
      hto_inj (Subtype.ext hcho_w)
    rw [hid_i, (s2Inv_right hx.choose).mp (hcho ⟨x, hx⟩).2]
    exact (hcho ⟨x, hx⟩).1
  · intro w; apply Subtype.ext
    dsimp only [toFun, ofClebsch, toFin]
    set j := (s2Bits_surj w.1 w.2).choose
    have hj_eq : (hmem j).choose = s2Idx j := e7PosIdx_injective (hmem j).choose_spec.1.symm
    rw [hj_eq, s2Inv_left]
    exact (s2Bits_surj w.1 w.2).choose_spec
  · intro x y
    simp only [Equiv.coe_fn_mk, clebschComplGraph_adj, rootSubGraph_adj, ne_eq, Subtype.ext_iff,
      toFun, toClebsch, toFin]
    have hx_val : x.1 = e7PosIdx (s2Idx (toFin x)) := by
      rw [(s2Inv_right x.2.choose).mp (hcho x).2]; exact (hcho x).1.symm
    have hy_val : y.1 = e7PosIdx (s2Idx (toFin y)) := by
      rw [(s2Inv_right y.2.choose).mp (hcho y).2]; exact (hcho y).1.symm
    have hxy_iff : x.1 = y.1 ↔ toFin x = toFin y := by
      constructor
      · intro h
        have h1 : s2Idx (toFin x) = s2Idx (toFin y) :=
          e7PosIdx_injective (hx_val.symm.trans (h.trans hy_val))
        have h2 := congrArg s2InvIdx h1
        simpa only [s2Inv_left] using h2
      · intro h; rw [hx_val, hy_val, h]
    rw [hxy_iff]
    conv_rhs => rw [hx_val, hy_val]
    rw [e7_pairing_posIdx]
    exact (s2Clebsch_adj (toFin x) (toFin y)).symm

theorem localSubgraph_schlafliCompl_iso (v : SchlafliVert) :
    Nonempty (localSubgraph (schlafliGraphᶜ) v ≃g clebschComplGraph) := by
  obtain ⟨e1⟩ := e7Step1_iso_schlafliCompl
  obtain ⟨e2⟩ := localSubgraph_e7Step1_iso_e7Step2 (e1.symm v)
  obtain ⟨e3⟩ := e7Step2_iso_clebschCompl
  exact ⟨(localSubgraph_iso_of_iso e1.symm v).trans (e2.trans e3)⟩

theorem localSubgraph_e7Step2_iso_e7Step3 (v : e7Step2Roots) :
    Nonempty (localSubgraph (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step2Roots) v ≃g
      rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step3Roots) := by
  obtain ⟨e2⟩ := e7Step2_iso_clebschCompl
  have hvt2 : (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step2Roots).IsVertexTransitive :=
    isVertexTransitive_of_iso e2.symm isVertexTransitive_clebschComplGraph
  let v0 : e7Step2Roots := ⟨e7PosIdx 7, ⟨7, rfl, by decide, by decide⟩⟩
  refine localSubgraph_rootChain_of_vt e7Step3_sub_2 hvt2 v v0 fun ⟨x, hx⟩ ↦ ?_
  rcases hx with ⟨k, rfl, hk6, hk5⟩
  simp only [rootSubGraph_adj, ne_eq, Subtype.ext_iff, v0]
  rw [e7_pairing_posIdx, e7PosIdx_injective.eq_iff, eq_comm (a := 7)]
  constructor
  · intro hk; exact ⟨k, rfl, hk6, hk5, (e7Step2_nb7_iff k hk6 hk5).mp hk⟩
  · rintro ⟨j, hj, _, _, hj4⟩
    obtain rfl := e7PosIdx_injective hj
    exact (e7Step2_nb7_iff k hk6 hk5).mpr hj4

theorem e7Step3_iso_triangular5 :
    Nonempty (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step3Roots ≃g triangularGraph 5) := by
  let v0 : e7Step2Roots := ⟨e7PosIdx 7, ⟨7, rfl, by decide, by decide⟩⟩
  obtain ⟨e1⟩ := localSubgraph_e7Step2_iso_e7Step3 v0
  obtain ⟨e2⟩ := e7Step2_iso_clebschCompl
  obtain ⟨e3⟩ := localSubgraph_clebschComplGraph_iso (e2 v0)
  exact ⟨e1.symm.trans ((localSubgraph_iso_of_iso e2 v0).trans e3)⟩

theorem localSubgraph_e7Step3_iso_e7Step4 (v : e7Step3Roots) :
    Nonempty (localSubgraph (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step3Roots) v ≃g
      rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step4Roots) := by
  obtain ⟨e3⟩ := e7Step3_iso_triangular5
  have hvt3 : (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step3Roots).IsVertexTransitive :=
    isVertexTransitive_of_iso e3.symm (isVertexTransitive_triangularGraph 5)
  let v0 : e7Step3Roots := ⟨e7PosIdx 13, ⟨13, rfl, by decide, by decide, by decide⟩⟩
  refine localSubgraph_rootChain_of_vt e7Step4_sub_3 hvt3 v v0 fun ⟨x, hx⟩ ↦ ?_
  rcases hx with ⟨k, rfl, hk6, hk5, hk4⟩
  simp only [rootSubGraph_adj, ne_eq, Subtype.ext_iff, v0]
  rw [e7_pairing_posIdx, e7PosIdx_injective.eq_iff, eq_comm (a := 13)]
  constructor
  · intro hk; exact ⟨k, rfl, hk6, hk5, hk4, (e7Step3_nb13_iff k hk6 hk5 hk4).mp hk⟩
  · rintro ⟨j, hj, _, _, _, hj3⟩
    obtain rfl := e7PosIdx_injective hj
    exact (e7Step3_nb13_iff k hk6 hk5 hk4).mpr hj3

theorem e7Step4_iso_rookGraph :
    Nonempty (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step4Roots ≃g rookGraph 2 3) := by
  let v0 : e7Step3Roots := ⟨e7PosIdx 13, ⟨13, rfl, by decide, by decide, by decide⟩⟩
  obtain ⟨e1⟩ := localSubgraph_e7Step3_iso_e7Step4 v0
  obtain ⟨e2⟩ := e7Step3_iso_triangular5
  obtain ⟨e3⟩ := localSubgraph_triangularGraph_iso (e2 v0)
  exact ⟨e1.symm.trans ((localSubgraph_iso_of_iso e2 v0).trans e3)⟩

theorem localSubgraph_e7Step4_iso_k1_sum_k2 (v : e7Step4Roots) :
    Nonempty (localSubgraph (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step4Roots) v ≃g
      ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2)))) := by
  obtain ⟨e4⟩ := e7Step4_iso_rookGraph
  exact ⟨(localSubgraph_iso_of_iso e4 v).trans
    (localSubgraph_rookGraph_iso (by decide) (by decide) (e4 v)).some⟩

theorem e7Step5_iso_k1_sum_k2 :
    Nonempty (rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step5Roots ≃g
      ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2)))) := by
  let v0 : e7Step4Roots :=
    ⟨e7PosIdx 19, ⟨19, rfl, by decide, by decide, by decide, by decide⟩⟩
  obtain ⟨e1⟩ := localSubgraph_rootChain e7Step5_sub_4 v0 fun ⟨x, hx⟩ ↦ by
    rcases hx with ⟨k, rfl, hk6, hk5, hk4, hk3⟩
    simp only [rootSubGraph_adj, ne_eq, Subtype.ext_iff, v0]
    rw [e7_pairing_posIdx, e7PosIdx_injective.eq_iff, eq_comm (a := 19)]
    constructor
    · intro hk
      exact ⟨k, rfl, hk6, hk5, hk4, hk3, (e7Step4_nb19_iff k hk6 hk5 hk4 hk3).mp hk⟩
    · rintro ⟨j, hj, _, _, _, _, hj12⟩
      obtain rfl := e7PosIdx_injective hj
      exact (e7Step4_nb19_iff k hk6 hk5 hk4 hk3).mpr hj12
  obtain ⟨e2⟩ := localSubgraph_e7Step4_iso_k1_sum_k2 v0
  exact ⟨e1.symm.trans e2⟩

/-- The binary decomposition non-orthogonality graphs along `E₇ → E₆ → D₅ → A₄ → A₁ × A₂` are
isomorphic to `Schläfliᶜ`, `Clebschᶜ`, `T(5)`, `K₂ □ K₃`, and `K₁ ⊔ K₂`. -/
theorem nonOrthGraph_e7Step_isos :
    Nonempty (nonOrthGraph (rootLineImage .E7 isSimplyLaced_E7 valid_E7 e7Step1Roots) ≃g
      schlafliGraphᶜ) ∧
    Nonempty (nonOrthGraph (rootLineImage .E7 isSimplyLaced_E7 valid_E7 e7Step2Roots) ≃g
      clebschComplGraph) ∧
    Nonempty (nonOrthGraph (rootLineImage .E7 isSimplyLaced_E7 valid_E7 e7Step3Roots) ≃g
      triangularGraph 5) ∧
    Nonempty (nonOrthGraph (rootLineImage .E7 isSimplyLaced_E7 valid_E7 e7Step4Roots) ≃g
      rookGraph 2 3) ∧
    Nonempty (nonOrthGraph (rootLineImage .E7 isSimplyLaced_E7 valid_E7 e7Step5Roots) ≃g
      ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2)))) := by
  have no1 := e7Step1Roots_no_opp
  have no2 : ∀ a ∈ e7Step2Roots, ∀ b ∈ e7Step2Roots,
      b ≠ (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).reflectionPerm a a :=
    fun a ha b hb ↦ no1 a (e7Step2_sub_1 ha) b (e7Step2_sub_1 hb)
  have no3 : ∀ a ∈ e7Step3Roots, ∀ b ∈ e7Step3Roots,
      b ≠ (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).reflectionPerm a a :=
    fun a ha b hb ↦ no2 a (e7Step3_sub_2 ha) b (e7Step3_sub_2 hb)
  have no4 : ∀ a ∈ e7Step4Roots, ∀ b ∈ e7Step4Roots,
      b ≠ (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).reflectionPerm a a :=
    fun a ha b hb ↦ no3 a (e7Step4_sub_3 ha) b (e7Step4_sub_3 hb)
  have no5 : ∀ a ∈ e7Step5Roots, ∀ b ∈ e7Step5Roots,
      b ≠ (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).reflectionPerm a a :=
    fun a ha b hb ↦ no4 a (e7Step5_sub_4 ha) b (e7Step5_sub_4 hb)
  obtain ⟨g1⟩ := nonOrthGraph_rootLineImage_iso_rootSubGraph .E7 isSimplyLaced_E7 valid_E7 _ no1
  obtain ⟨g2⟩ := nonOrthGraph_rootLineImage_iso_rootSubGraph .E7 isSimplyLaced_E7 valid_E7 _ no2
  obtain ⟨g3⟩ := nonOrthGraph_rootLineImage_iso_rootSubGraph .E7 isSimplyLaced_E7 valid_E7 _ no3
  obtain ⟨g4⟩ := nonOrthGraph_rootLineImage_iso_rootSubGraph .E7 isSimplyLaced_E7 valid_E7 _ no4
  obtain ⟨g5⟩ := nonOrthGraph_rootLineImage_iso_rootSubGraph .E7 isSimplyLaced_E7 valid_E7 _ no5
  exact ⟨⟨g1.trans e7Step1_iso_schlafliCompl.some⟩,
    ⟨g2.trans e7Step2_iso_clebschCompl.some⟩,
    ⟨g3.trans e7Step3_iso_triangular5.some⟩,
    ⟨g4.trans e7Step4_iso_rookGraph.some⟩,
    ⟨g5.trans e7Step5_iso_k1_sum_k2.some⟩⟩

end Step2AndStep3AndStep4AndStep5

end Papers.arxiv_2012_03933
