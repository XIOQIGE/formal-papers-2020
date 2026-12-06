module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Laplante, Reza Naserasr, and Anupa
   Sunny, "Sensitivity Lower Bounds from Linear Dependencies", lipics-mfcs-2020-62, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2020.62. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Papers.lipics_mfcs_2020_62.LinearDependencies
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Hypercubes, Tightness, Minimal Dependencies, and Bases of `V⁺`

This module formalizes Section 6 of Sophie Laplante, Reza Naserasr, and Anupa Sunny,
*Sensitivity Lower Bounds from Linear Dependencies* (LIPIcs MFCS 2020, `lipics-mfcs-2020-62`,
DOI: `10.4230/LIPIcs.MFCS.2020.62`).

## Main definitions

- `Papers.lipics_mfcs_2020_62.weightedVecPlus`,
  `Papers.lipics_mfcs_2020_62.weightedVecMinus`: the weighted vectors `x⁺, x⁻` of Section 6.1.
- `Papers.lipics_mfcs_2020_62.andOfOrsFn`: the `k`-block AND-of-ORs Boolean function of
  Section 6.2.

## Main results

- `Papers.lipics_mfcs_2020_62.theorem24_weighted_huang`: Theorem 24 (weighted hypercube).
- `Papers.lipics_mfcs_2020_62.theorem25_all_degrees_eq_of_max_le_sqrt`,
  `Papers.lipics_mfcs_2020_62.theorem25_regular_subgraph`: Theorem 25.
- `Papers.lipics_mfcs_2020_62.andOfOrs_witness_tight`: AND-of-ORs tightness construction for
  `n = k²` (`k = 2`, 9 vertices in `H_4`, max degree `2`, `2`-regular dependency subgraph).
- `Papers.lipics_mfcs_2020_62.minimal_linear_dependency`,
  `Papers.lipics_mfcs_2020_62.orthogonal_vecPlus_of_same_parity`,
  `Papers.lipics_mfcs_2020_62.subspacePlus_eq_span_odd`,
  `Papers.lipics_mfcs_2020_62.subspacePlus_eq_span_even`,
  `Papers.lipics_mfcs_2020_62.linearIndependent_halfCube`,
  `Papers.lipics_mfcs_2020_62.subspacePlus_eq_span_halfCube`: Section 6.3.
-/

public section

namespace Papers.lipics_mfcs_2020_62

open Cslib Cslib.BitString Finset SimpleGraph

/-! ### Section 6.1: Weighted hypercube and Theorem 24 -/

/-- The unique coordinate on which two adjacent vertices `x, y` of `H_n` differ. -/
private noncomputable def diffCoord {n : ℕ} {x y : BitString n}
    (h : (hypercubeGraph n).Adj x y) : Fin n :=
  Classical.choose (adj_iff_exists_flipBit.mp h)

private theorem flipBit_diffCoord {n : ℕ} {x y : BitString n}
    (h : (hypercubeGraph n).Adj x y) : flipBit x (diffCoord h) = y :=
  Classical.choose_spec (adj_iff_exists_flipBit.mp h)

/-- Weight of an edge `(x, y)` given coordinate weights `a : Fin n → ℝ`, returning `a i` when `x`
and `y` differ in coordinate `i` and `0` when non-adjacent. -/
noncomputable def edgeWeight {n : ℕ} (a : Fin n → ℝ) (x y : BitString n) : ℝ :=
  if h : (hypercubeGraph n).Adj x y then a (diffCoord h) else 0

theorem edgeWeight_flipBit {n : ℕ} (a : Fin n → ℝ) (x : BitString n) (i : Fin n) :
    edgeWeight a x (flipBit x i) = a i := by
  have hadj := adj_flipBit x i
  simp only [edgeWeight, hadj, ↓reduceDIte]
  have hflip : flipBit x (diffCoord hadj) = flipBit x i := flipBit_diffCoord hadj
  rw [flipBit_injective x hflip]

theorem edgeWeight_symm {n : ℕ} (a : Fin n → ℝ) (x y : BitString n) :
    edgeWeight a x y = edgeWeight a y x := by
  by_cases hadj : (hypercubeGraph n).Adj x y
  · obtain ⟨i, rfl⟩ := adj_iff_exists_flipBit.mp hadj
    rw [edgeWeight_flipBit]
    have hback : x = flipBit (flipBit x i) i := (flipBit_flipBit x i).symm
    nth_rw 2 [hback]
    rw [edgeWeight_flipBit]
  · have hadj' : ¬ (hypercubeGraph n).Adj y x := fun h => hadj h.symm
    simp only [edgeWeight, hadj, hadj', ↓reduceDIte]

/-- Euclidean norm `√(∑ i, (a i)²)` of the coordinate weights. -/
noncomputable def weightNorm {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  √(∑ i : Fin n, a i ^ 2)

/-- Weighted vector `x⁺` of Section 6.1: `√(∑ aᵢ²)` at `x`, `σ(x, y) aᵢ` at `y = x ⊕ eᵢ`,
and `0` elsewhere. -/
noncomputable def weightedVecPlus {n : ℕ} (σ : HypercubeSignature n) (a : Fin n → ℝ)
    (x : BitString n) : BitString n → ℝ :=
  fun y => if x = y then weightNorm a else σ.sign x y * edgeWeight a x y

/-- Weighted vector `x⁻` of Section 6.1: `-√(∑ aᵢ²)` at `x`, `σ(x, y) aᵢ` at `y = x ⊕ eᵢ`,
and `0` elsewhere. -/
noncomputable def weightedVecMinus {n : ℕ} (σ : HypercubeSignature n) (a : Fin n → ℝ)
    (x : BitString n) : BitString n → ℝ :=
  fun y => if x = y then -weightNorm a else σ.sign x y * edgeWeight a x y

@[simp]
theorem weightedVecPlus_self {n : ℕ} (σ : HypercubeSignature n) (a : Fin n → ℝ)
    (x : BitString n) : weightedVecPlus σ a x x = weightNorm a := by
  simp [weightedVecPlus]

theorem weightedVecPlus_ne {n : ℕ} (σ : HypercubeSignature n) (a : Fin n → ℝ)
    {x y : BitString n} (h : x ≠ y) :
    weightedVecPlus σ a x y = σ.sign x y * edgeWeight a x y := by
  simp [weightedVecPlus, h]

@[simp]
theorem weightedVecMinus_self {n : ℕ} (σ : HypercubeSignature n) (a : Fin n → ℝ)
    (x : BitString n) : weightedVecMinus σ a x x = -weightNorm a := by
  simp [weightedVecMinus]

theorem weightedVecMinus_ne {n : ℕ} (σ : HypercubeSignature n) (a : Fin n → ℝ)
    {x y : BitString n} (h : x ≠ y) :
    weightedVecMinus σ a x y = σ.sign x y * edgeWeight a x y := by
  simp [weightedVecMinus, h]

theorem weightedVecPlus_eq_zero_of_ne_of_not_adj {n : ℕ} (σ : HypercubeSignature n)
    (a : Fin n → ℝ) {x y : BitString n} (hne : x ≠ y)
    (hnot : ¬ (hypercubeGraph n).Adj x y) :
    weightedVecPlus σ a x y = 0 := by
  rw [weightedVecPlus_ne σ a hne, σ.eq_zero_of_not_adj hnot, zero_mul]

theorem weightedVecMinus_eq_zero_of_ne_of_not_adj {n : ℕ} (σ : HypercubeSignature n)
    (a : Fin n → ℝ) {x y : BitString n} (hne : x ≠ y)
    (hnot : ¬ (hypercubeGraph n).Adj x y) :
    weightedVecMinus σ a x y = 0 := by
  rw [weightedVecMinus_ne σ a hne, σ.eq_zero_of_not_adj hnot, zero_mul]

/-- Orthogonality `⟨x⁺, y⁻⟩ = 0` for the weighted vectors of Section 6.1. -/
theorem dotProduct_weightedVecPlus_weightedVecMinus {n : ℕ} (σ : HypercubeSignature n)
    (a : Fin n → ℝ) (x y : BitString n) :
    dotProduct (weightedVecPlus σ a x) (weightedVecMinus σ a y) = 0 := by
  rcases lt_or_ge (hammingDist x y) 3 with hlt | hge
  · interval_cases hdist : hammingDist x y
    · have hxy : x = y := hammingDist_eq_zero.mp hdist
      subst hxy
      rw [dotProduct, ← add_sum_erase _ _ (mem_univ x), weightedVecPlus_self,
        weightedVecMinus_self]
      have hsum : (∑ z ∈ univ.erase x, weightedVecPlus σ a x z * weightedVecMinus σ a x z) =
          ∑ i : Fin n, a i ^ 2 := by
        rw [← sum_filter_of_ne (p := fun z => (hypercubeGraph n).Adj x z)]
        · have hset : (univ.erase x).filter (fun z => (hypercubeGraph n).Adj x z) =
              univ.image (flipBit x) := by
            ext z
            simp only [mem_filter, mem_erase, mem_univ, and_true, mem_image, true_and]
            exact ⟨fun ⟨_, h⟩ => adj_iff_exists_flipBit.mp h,
              fun ⟨i, hi⟩ => hi ▸ ⟨flipBit_ne x i, adj_flipBit x i⟩⟩
          rw [hset, sum_image (fun _ _ _ _ h => flipBit_injective x h)]
          refine sum_congr rfl fun i _ => ?_
          have hne := (flipBit_ne x i).symm
          rw [weightedVecPlus_ne σ a hne, weightedVecMinus_ne σ a hne, edgeWeight_flipBit]
          have hsq := σ.sq_eq_one (adj_flipBit x i)
          calc (σ.sign x (flipBit x i) * a i) * (σ.sign x (flipBit x i) * a i)
              = (σ.sign x (flipBit x i) * σ.sign x (flipBit x i)) * a i ^ 2 := by ring
            _ = a i ^ 2 := by rw [hsq, one_mul]
        · intro z hz hnz
          have hxz : x ≠ z := (mem_erase.mp hz).1.symm
          by_contra hnot
          apply hnz
          rw [weightedVecPlus_eq_zero_of_ne_of_not_adj σ a hxz hnot, zero_mul]
      rw [hsum, weightNorm, mul_neg, Real.mul_self_sqrt (sum_nonneg fun i _ => sq_nonneg _),
        neg_add_cancel]
    · have hadj : (hypercubeGraph n).Adj x y :=
        hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hdist
      have hxy : x ≠ y := hadj.ne
      rw [dotProduct]
      have hzero : ∀ z ∈ (univ : Finset (BitString n)), z ∉ ({x, y} : Finset (BitString n)) →
          weightedVecPlus σ a x z * weightedVecMinus σ a y z = 0 := by
        intro z _ hz
        have hzx : z ≠ x := fun h => hz (by simp [h])
        have hzy : z ≠ y := fun h => hz (by simp [h])
        by_cases hxz : (hypercubeGraph n).Adj x z
        · have hnotyz : ¬ (hypercubeGraph n).Adj y z := by
            intro hyz
            have h1 := parity_ne_of_adj hadj
            have h2 := parity_ne_of_adj hxz
            have h3 := parity_ne_of_adj hyz
            cases px : parity n x <;> cases py : parity n y <;> cases pz : parity n z <;>
              simp_all
          rw [weightedVecMinus_eq_zero_of_ne_of_not_adj σ a hzy.symm hnotyz, mul_zero]
        · rw [weightedVecPlus_eq_zero_of_ne_of_not_adj σ a hzx.symm hxz, zero_mul]
      rw [← sum_subset (subset_univ ({x, y} : Finset (BitString n))) hzero, sum_pair hxy,
        weightedVecPlus_self, weightedVecMinus_ne σ a hxy.symm, weightedVecPlus_ne σ a hxy,
        weightedVecMinus_self, σ.symm y x, edgeWeight_symm a y x]
      ring
    · obtain ⟨i, j, hij, rfl, hcommon⟩ := common_neighbors_of_hammingDist_two hdist
      set v := flipBit x i
      set v' := flipBit x j
      set y := flipBit v j
      have hvv' : v ≠ v' := fun h => hij (flipBit_injective x h)
      have hxy : x ≠ y := fun h => by rw [h, hammingDist_self] at hdist; omega
      have hzero : ∀ z ∈ (univ : Finset (BitString n)), z ∉ ({v, v'} : Finset (BitString n)) →
          weightedVecPlus σ a x z * weightedVecMinus σ a y z = 0 := by
        intro z _ hz
        by_cases hzx : z = x
        · subst z
          have hnot : ¬ (hypercubeGraph n).Adj y x := by
            rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hammingDist_comm, hdist]; omega
          rw [weightedVecMinus_eq_zero_of_ne_of_not_adj σ a hxy.symm hnot, mul_zero]
        · by_cases hzy : z = y
          · subst z
            have hnot : ¬ (hypercubeGraph n).Adj x y := by
              rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hdist]; omega
            rw [weightedVecPlus_eq_zero_of_ne_of_not_adj σ a hxy hnot, zero_mul]
          · by_cases hxz : (hypercubeGraph n).Adj x z
            · have hnotyz : ¬ (hypercubeGraph n).Adj y z := by
                intro hyz
                have hmem := (hcommon z).mp ⟨hxz, hyz.symm⟩
                exact hz (by rcases hmem with rfl | rfl <;> simp)
              rw [weightedVecMinus_eq_zero_of_ne_of_not_adj σ a (Ne.symm hzy) hnotyz, mul_zero]
            · rw [weightedVecPlus_eq_zero_of_ne_of_not_adj σ a (Ne.symm hzx) hxz, zero_mul]
      rw [dotProduct, ← sum_subset (subset_univ ({v, v'} : Finset (BitString n))) hzero,
        sum_pair hvv']
      have hxv : x ≠ v := (flipBit_ne x i).symm
      have hxv' : x ≠ v' := (flipBit_ne x j).symm
      have hyv : y ≠ v := flipBit_ne v j
      have hyv' : y ≠ v' := by
        change flipBit (flipBit x i) j ≠ flipBit x j
        rw [flipBit_comm x hij]
        exact flipBit_ne (flipBit x j) i
      rw [weightedVecPlus_ne σ a hxv, weightedVecMinus_ne σ a hyv,
        weightedVecPlus_ne σ a hxv', weightedVecMinus_ne σ a hyv', σ.symm y v, σ.symm y v']
      have he1 : edgeWeight a x v = a i := edgeWeight_flipBit a x i
      have he2 : edgeWeight a y v = a j := by
        change edgeWeight a (flipBit v j) v = a j
        rw [edgeWeight_symm, edgeWeight_flipBit]
      have he3 : edgeWeight a x v' = a j := edgeWeight_flipBit a x j
      have he4 : edgeWeight a y v' = a i := by
        change edgeWeight a (flipBit (flipBit x i) j) (flipBit x j) = a i
        rw [flipBit_comm x hij, edgeWeight_symm, edgeWeight_flipBit]
      rw [he1, he2, he3, he4]
      have hneg := σ.neg_four_cycle_eq x hij
      calc (σ.sign x v * a i) * (σ.sign v y * a j) +
            (σ.sign x v' * a j) * (σ.sign v' y * a i)
          = (σ.sign x v * σ.sign v y + σ.sign x v' * σ.sign v' y) * (a i * a j) := by ring
        _ = 0 * (a i * a j) := by rw [show σ.sign x v * σ.sign v y +
              σ.sign x v' * σ.sign v' y = 0 by linarith]
        _ = 0 := zero_mul _
  · rw [dotProduct]
    refine sum_eq_zero fun z _ => ?_
    by_cases hxz : hammingDist x z ≤ 1
    · have hzy : 2 ≤ hammingDist y z := by
        have htri := hammingDist_triangle x z y
        rw [hammingDist_comm y z]
        omega
      have hne : y ≠ z := fun h => by rw [h, hammingDist_self] at hzy; omega
      have hnot : ¬ (hypercubeGraph n).Adj y z := by
        rw [hypercubeGraph_adj_iff_hammingDist_eq_one]; omega
      rw [weightedVecMinus_eq_zero_of_ne_of_not_adj σ a hne hnot, mul_zero]
    · have hne : x ≠ z := fun h => by rw [h, hammingDist_self] at hxz; omega
      have hnot : ¬ (hypercubeGraph n).Adj x z := by
        rw [hypercubeGraph_adj_iff_hammingDist_eq_one]; omega
      rw [weightedVecPlus_eq_zero_of_ne_of_not_adj σ a hne hnot, zero_mul]

/-- The subspace spanned by `{weightedVecPlus σ a x | x ∈ V(H_n)}`. -/
noncomputable def weightedSubspacePlus {n : ℕ} (σ : HypercubeSignature n) (a : Fin n → ℝ) :
    Submodule ℝ (BitString n → ℝ) :=
  Submodule.span ℝ (Set.range (weightedVecPlus σ a))

/-- The subspace spanned by `{weightedVecMinus σ a x | x ∈ V(H_n)}`. -/
noncomputable def weightedSubspaceMinus {n : ℕ} (σ : HypercubeSignature n) (a : Fin n → ℝ) :
    Submodule ℝ (BitString n → ℝ) :=
  Submodule.span ℝ (Set.range (weightedVecMinus σ a))

/-- For `1 ≤ n` and nonzero weights `a : Fin n → ℝ`, both weighted subspaces have dimension
`2 ^ (n - 1)`. -/
theorem weightedSubspace_finrank_eq {n : ℕ} (hn : 1 ≤ n) (σ : HypercubeSignature n)
    {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) :
    Module.finrank ℝ (weightedSubspacePlus σ a) = 2 ^ (n - 1) ∧
      Module.finrank ℝ (weightedSubspaceMinus σ a) = 2 ^ (n - 1) := by
  have hwpos : 0 < weightNorm a := by
    have hsum : 0 < ∑ i : Fin n, a i ^ 2 := by
      have i0 : Fin n := ⟨0, hn⟩
      exact Finset.sum_pos' (fun i _ => sq_nonneg (a i))
        ⟨i0, mem_univ i0, sq_pos_iff.mpr (ha i0)⟩
    exact Real.sqrt_pos.mpr hsum
  have hliP : LinearIndependent ℝ (fun x : oddVertices n =>
      (⟨weightedVecPlus σ a x.1, Submodule.subset_span ⟨x.1, rfl⟩⟩ :
        weightedSubspacePlus σ a)) := by
    refine LinearIndependent.of_comp (weightedSubspacePlus σ a).subtype ?_
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨x, hxO⟩
    have hrow := congrFun hg x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Function.comp_apply, Submodule.coe_subtype] at hrow
    rw [Fintype.sum_eq_single (⟨x, hxO⟩ : oddVertices n)] at hrow
    · rw [weightedVecPlus_self] at hrow
      exact (mul_eq_zero.mp hrow).resolve_right hwpos.ne'
    · intro ⟨y, hyO⟩ hne
      have hyx : y ≠ x := fun h => hne (Subtype.ext h)
      have hnot : ¬ (hypercubeGraph n).Adj y x := (oddVertices_isIndepSet n) hyO hxO hyx
      rw [weightedVecPlus_eq_zero_of_ne_of_not_adj σ a hyx hnot, mul_zero]
  have hliM : LinearIndependent ℝ (fun x : oddVertices n =>
      (⟨weightedVecMinus σ a x.1, Submodule.subset_span ⟨x.1, rfl⟩⟩ :
        weightedSubspaceMinus σ a)) := by
    refine LinearIndependent.of_comp (weightedSubspaceMinus σ a).subtype ?_
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨x, hxO⟩
    have hrow := congrFun hg x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Function.comp_apply, Submodule.coe_subtype] at hrow
    rw [Fintype.sum_eq_single (⟨x, hxO⟩ : oddVertices n)] at hrow
    · rw [weightedVecMinus_self] at hrow
      exact (mul_eq_zero.mp hrow).resolve_right (neg_ne_zero.mpr hwpos.ne')
    · intro ⟨y, hyO⟩ hne
      have hyx : y ≠ x := fun h => hne (Subtype.ext h)
      have hnot : ¬ (hypercubeGraph n).Adj y x := (oddVertices_isIndepSet n) hyO hxO hyx
      rw [weightedVecMinus_eq_zero_of_ne_of_not_adj σ a hyx hnot, mul_zero]
  have hgeP : 2 ^ (n - 1) ≤ Module.finrank ℝ (weightedSubspacePlus σ a) := by
    have hcard := hliP.fintype_card_le_finrank
    rwa [Fintype.card_coe, card_oddVertices hn] at hcard
  have hgeM : 2 ^ (n - 1) ≤ Module.finrank ℝ (weightedSubspaceMinus σ a) := by
    have hcard := hliM.fintype_card_le_finrank
    rwa [Fintype.card_coe, card_oddVertices hn] at hcard
  have horth : ∀ u ∈ weightedSubspacePlus σ a, ∀ v ∈ weightedSubspaceMinus σ a,
      dotProduct u v = 0 := by
    intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      induction hv using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨q, rfl⟩ := hy
        exact dotProduct_weightedVecPlus_weightedVecMinus σ a p q
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [dotProduct_add, ih₁, ih₂, add_zero]
      | smul r y _ ih => rw [dotProduct_smul, ih, smul_zero]
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_dotProduct, ih₁, ih₂, add_zero]
    | smul r x _ ih => rw [smul_dotProduct, ih, smul_zero]
  have hdisj : Disjoint (weightedSubspacePlus σ a) (weightedSubspaceMinus σ a) := by
    rw [Submodule.disjoint_def]
    intro v hvP hvM
    have hdot : dotProduct v v = 0 := horth v hvP v hvM
    funext x
    have hnonneg : ∀ y ∈ (univ : Finset (BitString n)), 0 ≤ v y * v y :=
      fun y _ => mul_self_nonneg _
    exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnonneg).mp hdot x (mem_univ x))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (weightedSubspacePlus σ a) (weightedSubspaceMinus σ a)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
  have hle : Module.finrank ℝ ↥(weightedSubspacePlus σ a ⊔ weightedSubspaceMinus σ a) ≤ 2 ^ n := by
    calc Module.finrank ℝ ↥(weightedSubspacePlus σ a ⊔ weightedSubspaceMinus σ a)
        ≤ Module.finrank ℝ (BitString n → ℝ) :=
          Submodule.finrank_le (weightedSubspacePlus σ a ⊔ weightedSubspaceMinus σ a)
      _ = 2 ^ n := by rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
    rw [← two_mul, mul_comm, Nat.two_pow_pred_mul_two hn]
  omega

/-- **Theorem 24 (Weighted Huang)**: Given nonzero coordinate weights `a : Fin n → ℝ` on `H_n`,
any induced subgraph on more than half of the vertices (`2 ^ n < 2 * #S`) has a vertex `x ∈ S`
whose incident edge weight-magnitudes sum to at least `√(∑ i, (a i)²)`. -/
theorem theorem24_weighted_huang {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    {S : Finset (BitString n)} (hS : 2 ^ n < 2 * #S) :
    ∃ x ∈ S, √(∑ i : Fin n, a i ^ 2) ≤
      ∑ y ∈ inducedNeighbors S x, |edgeWeight a x y| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hSne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hxS⟩ := hSne
    refine ⟨x, hxS, ?_⟩
    simp only [Finset.univ_eq_empty, sum_empty, Real.sqrt_zero]
    exact sum_nonneg fun y _ => abs_nonneg _
  · have hgt : 2 ^ (n - 1) < #S := by
      have hpow := Nat.two_pow_pred_mul_two hn
      omega
    set σ := HypercubeSignature.canonicalSignature n
    have hdim : Module.finrank ℝ (weightedSubspacePlus σ a) < Fintype.card S := by
      rw [(weightedSubspace_finrank_eq hn σ ha).1, Fintype.card_coe]
      exact hgt
    have hnotli : ¬ LinearIndependent ℝ (fun x : S =>
        (⟨weightedVecPlus σ a x.1, Submodule.subset_span ⟨x.1, rfl⟩⟩ :
          weightedSubspacePlus σ a)) := fun hli => not_lt_of_ge hli.fintype_card_le_finrank hdim
    rw [Fintype.linearIndependent_iff] at hnotli
    push Not at hnotli
    obtain ⟨g, hgs, ⟨x₀, hx₀S⟩, hgx₀⟩ := hnotli
    let c : BitString n → ℝ := fun x => if hx : x ∈ S then g ⟨x, hx⟩ else 0
    have hdep : ∑ x ∈ S, c x • weightedVecPlus σ a x = 0 := by
      have hsub : (∑ x : S, g x • weightedVecPlus σ a x.1) = 0 := by
        have := congrArg Subtype.val hgs
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using
          this
      rw [← hsub, ← Finset.sum_attach S]
      refine sum_congr rfl fun x _ => ?_
      simp [c, x.2]
    have hSne : S.Nonempty := ⟨x₀, hx₀S⟩
    obtain ⟨j, hjS, hjmax⟩ := exists_max_image S (fun x => |c x|) hSne
    have hjpos : 0 < |c j| := by
      have hcx₀ : c x₀ ≠ 0 := by simpa [c, hx₀S] using hgx₀
      exact lt_of_lt_of_le (abs_pos.mpr hcx₀) (hjmax x₀ hx₀S)
    have hrow := congrFun hdep j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
    rw [← add_sum_erase _ _ hjS, weightedVecPlus_self] at hrow
    have hsum_eq : -(c j * weightNorm a) = ∑ x ∈ S.erase j, c x * weightedVecPlus σ a x j := by
      linarith
    have hsum_nbr : ∑ x ∈ S.erase j, c x * weightedVecPlus σ a x j =
        ∑ x ∈ inducedNeighbors S j, c x * (σ.sign x j * edgeWeight a x j) := by
      rw [← sum_filter_of_ne (p := fun x => (hypercubeGraph n).Adj j x)]
      · refine sum_congr ?_ fun x hx => ?_
        · ext x
          simp only [mem_filter, mem_erase, mem_inducedNeighbors]
          exact ⟨fun ⟨⟨_, hxS⟩, hadj⟩ => ⟨hxS, hadj⟩,
            fun ⟨hxS, hadj⟩ => ⟨⟨hadj.ne.symm, hxS⟩, hadj⟩⟩
        · rw [weightedVecPlus_ne σ a (mem_inducedNeighbors.mp hx).2.ne.symm]
      · intro x hx hnz
        have hxne : x ≠ j := (mem_erase.mp hx).1
        by_contra hnot
        apply hnz
        rw [weightedVecPlus_eq_zero_of_ne_of_not_adj σ a hxne (fun h => hnot h.symm), mul_zero]
    have hineq : weightNorm a * |c j| ≤
        (∑ y ∈ inducedNeighbors S j, |edgeWeight a j y|) * |c j| := by
      calc weightNorm a * |c j|
          = |-(c j * weightNorm a)| := by
            have hw_nonneg : 0 ≤ weightNorm a := by unfold weightNorm; exact Real.sqrt_nonneg _
            rw [abs_neg, abs_mul, abs_of_nonneg hw_nonneg, mul_comm]
        _ = |∑ x ∈ inducedNeighbors S j, c x * (σ.sign x j * edgeWeight a x j)| := by
            rw [hsum_eq, hsum_nbr]
        _ ≤ ∑ x ∈ inducedNeighbors S j, |c x * (σ.sign x j * edgeWeight a x j)| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ x ∈ inducedNeighbors S j, |c x| * |edgeWeight a j x| := by
            refine sum_congr rfl fun x hx => ?_
            rw [abs_mul, abs_mul, σ.abs_sign_eq_one (mem_inducedNeighbors.mp hx).2.symm,
              one_mul, edgeWeight_symm a j x]
        _ ≤ ∑ x ∈ inducedNeighbors S j, |c j| * |edgeWeight a j x| :=
            sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_right (hjmax x (mem_inducedNeighbors.mp hx).1) (abs_nonneg _)
        _ = (∑ y ∈ inducedNeighbors S j, |edgeWeight a j y|) * |c j| := by
            rw [← Finset.mul_sum, mul_comm]
    exact ⟨j, hjS, le_of_mul_le_mul_right hineq hjpos⟩

/-- **Theorem 24 (Weighted Huang, `2 ^ (n - 1) + 1` form)**: Any induced subgraph of `H_n` on at
least `2 ^ (n - 1) + 1` vertices has a vertex `x ∈ S` whose incident edge weight-magnitudes sum
to at least `√(∑ i, (a i)²)`. -/
theorem theorem24_weighted_huang_ge_add_one {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    {S : Finset (BitString n)} (hS : 2 ^ (n - 1) + 1 ≤ #S) :
    ∃ x ∈ S, √(∑ i : Fin n, a i ^ 2) ≤
      ∑ y ∈ inducedNeighbors S x, |edgeWeight a x y| := by
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hle : #S ≤ 1 := by
      simpa [Fintype.card_fun, Fintype.card_bool] using card_le_univ S
    omega
  apply theorem24_weighted_huang ha
  have hpow := Nat.two_pow_pred_mul_two hn
  omega

/-- **Theorem 24 (Positive weights)**: When all coordinate weights `a i` are positive and
`2 ^ n < 2 * #S`, the sum of weights of incident edges at `x ∈ S` is at least
`√(∑ i, (a i)²)`. -/
theorem theorem24_weighted_huang_pos {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {S : Finset (BitString n)} (hS : 2 ^ n < 2 * #S) :
    ∃ x ∈ S, √(∑ i : Fin n, a i ^ 2) ≤ ∑ y ∈ inducedNeighbors S x, edgeWeight a x y := by
  obtain ⟨x, hxS, hle⟩ := theorem24_weighted_huang (fun i => (ha i).ne') hS
  refine ⟨x, hxS, hle.trans_eq (sum_congr rfl fun y hy => abs_of_nonneg ?_)⟩
  obtain ⟨i, rfl⟩ := adj_iff_exists_flipBit.mp (mem_inducedNeighbors.mp hy).2
  rw [edgeWeight_flipBit]
  exact (ha i).le

/-- **Theorem 24 (Positive weights, `2 ^ (n - 1) + 1` form)**: When all coordinate weights `a i`
are positive and `2 ^ (n - 1) + 1 ≤ #S`, the sum of weights of incident edges at `x ∈ S` is at
least `√(∑ i, (a i)²)`. -/
theorem theorem24_weighted_huang_pos_ge_add_one {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {S : Finset (BitString n)} (hS : 2 ^ (n - 1) + 1 ≤ #S) :
    ∃ x ∈ S, √(∑ i : Fin n, a i ^ 2) ≤ ∑ y ∈ inducedNeighbors S x, edgeWeight a x y := by
  obtain ⟨x, hxS, hle⟩ := theorem24_weighted_huang_ge_add_one (fun i => (ha i).ne') hS
  refine ⟨x, hxS, hle.trans_eq (sum_congr rfl fun y hy => abs_of_nonneg ?_)⟩
  obtain ⟨i, rfl⟩ := adj_iff_exists_flipBit.mp (mem_inducedNeighbors.mp hy).2
  rw [edgeWeight_flipBit]
  exact (ha i).le

/-! ### Section 6.2: Tightness (`Theorem 25` and AND-of-ORs) -/

/-- **Theorem 25**: If `F` is a nontrivial linear dependency relation on `H_n` (`n = k²`)
and every vertex of `H_F` has degree at most `k = √n` in `H_F`, then in fact *every* vertex of
`H_F` has degree exactly `k` in `H_F` (so in particular the vertices of degree `√n` induce a
`√n`-regular subgraph). -/
theorem theorem25_all_degrees_eq_of_max_le_sqrt {k : ℕ} {σ : HypercubeSignature (k * k)}
    (F : LinearRelation σ) (_hnt : F.Nontrivial)
    (hmax : ∀ x ∈ F.support, inducedDegree F.support x ≤ k) :
    ∀ x ∈ F.support, inducedDegree F.support x = k := by
  intro x₀ hx₀S
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact Nat.le_zero.mp (hmax x₀ hx₀S)
  · have hsqrt : √((k * k : ℕ) : ℝ) = (k : ℝ) := by
      push_cast
      exact Real.sqrt_mul_self (Nat.cast_nonneg k)
    let R : BitString (k * k) → BitString (k * k) → Prop :=
      fun a b => a ∈ F.support ∧ b ∈ F.support ∧ (hypercubeGraph (k * k)).Adj a b
    have hR_symm : ∀ {a b}, R a b → R b a :=
      fun ⟨ha, hb, hadj⟩ => ⟨hb, ha, hadj.symm⟩
    have hrtg_symm : ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head (hR_symm hstep) ih
    set comp : Finset (BitString (k * k)) :=
      @Finset.filter (BitString (k * k)) (fun z => Relation.ReflTransGen R x₀ z)
        (Classical.decPred _) F.support
    have hx₀_comp : x₀ ∈ comp := @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mpr
      ⟨hx₀S, Relation.ReflTransGen.refl⟩
    obtain ⟨y, hy_comp, hymax⟩ := exists_max_image comp (fun z => |F.coeff z|) ⟨x₀, hx₀_comp⟩
    set M : ℝ := |F.coeff y|
    have hyS : y ∈ F.support := (@Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mp hy_comp).1
    have hM_pos : 0 < M := abs_pos.mpr (LinearRelation.mem_support.mp hyS)
    have hstep : ∀ a ∈ comp, |F.coeff a| = M →
        inducedDegree F.support a = k ∧
          ∀ b ∈ inducedNeighbors F.support a, b ∈ comp ∧ |F.coeff b| = M := by
      intro a ha_comp ha_abs
      have haS : a ∈ F.support :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mp ha_comp).1
      have ha_rtg : Relation.ReflTransGen R x₀ a :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mp ha_comp).2
      have hnbr_comp : ∀ b ∈ inducedNeighbors F.support a, b ∈ comp ∧ |F.coeff b| ≤ M := by
        intro b hb
        have hbS : b ∈ F.support := (mem_inducedNeighbors.mp hb).1
        have hab : (hypercubeGraph (k * k)).Adj a b := (mem_inducedNeighbors.mp hb).2
        have hb_comp : b ∈ comp :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨hbS, Relation.ReflTransGen.tail ha_rtg ⟨haS, hbS, hab⟩⟩
        exact ⟨hb_comp, hymax b hb_comp⟩
      have hrow := congrFun F.sum_coeff_smul_vecPlus_eq_zero a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
      rw [← add_sum_erase _ _ (mem_univ a), vecPlus_self, hsqrt] at hrow
      have hsum_nbr : ∑ z ∈ univ.erase a, F.coeff z * vecPlus σ z a =
          ∑ b ∈ inducedNeighbors F.support a, F.coeff b * σ.sign b a := by
        rw [← sum_filter_of_ne (p := fun z => z ∈ inducedNeighbors F.support a)]
        · refine sum_congr ?_ fun b hb => ?_
          · ext z
            simp only [mem_filter, mem_erase, mem_univ, and_true, mem_inducedNeighbors]
            exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨hz.2.ne.symm, hz⟩⟩
          · rw [vecPlus_ne σ (mem_inducedNeighbors.mp hb).2.ne.symm]
        · intro z hz hnz
          have hza : z ≠ a := (mem_erase.mp hz).1
          by_contra hnot
          apply hnz
          by_cases hzS : z ∈ F.support
          · have hadj : ¬ (hypercubeGraph (k * k)).Adj z a :=
              fun h => hnot (mem_inducedNeighbors.mpr ⟨hzS, h.symm⟩)
            rw [vecPlus_eq_zero_of_ne_of_not_adj σ hza hadj, mul_zero]
          · have hc0 : F.coeff z = 0 := by
              by_contra hne
              exact hzS (LinearRelation.mem_support.mpr hne)
            rw [hc0, zero_mul]
      have hsum_eq : -(F.coeff a * (k : ℝ)) =
          ∑ b ∈ inducedNeighbors F.support a, F.coeff b * σ.sign b a := by
        linarith
      have h1 : (k : ℝ) * M = |-(F.coeff a * (k : ℝ))| := by
        rw [abs_neg, abs_mul, ha_abs, abs_of_nonneg (Nat.cast_nonneg k), mul_comm]
      have h2 : |-(F.coeff a * (k : ℝ))| ≤
          ∑ b ∈ inducedNeighbors F.support a, |F.coeff b| := by
        rw [hsum_eq]
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun b hb => ?_)
        rw [abs_mul, σ.abs_sign_eq_one (mem_inducedNeighbors.mp hb).2.symm, mul_one]
      have h3 : ∑ b ∈ inducedNeighbors F.support a, |F.coeff b| ≤
          (inducedDegree F.support a : ℝ) * M := by
        calc ∑ b ∈ inducedNeighbors F.support a, |F.coeff b|
            ≤ ∑ _b ∈ inducedNeighbors F.support a, M :=
              sum_le_sum fun b hb => (hnbr_comp b hb).2
          _ = (inducedDegree F.support a : ℝ) * M := by
              rw [sum_const, nsmul_eq_mul, inducedDegree_eq_card]
      have h4 : (inducedDegree F.support a : ℝ) * M ≤ (k : ℝ) * M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmax a haS) hM_pos.le
      have hdeg_le : (k : ℝ) ≤ (inducedDegree F.support a : ℝ) :=
        le_of_mul_le_mul_right (h1 ▸ h2.trans h3) hM_pos
      have hdeg_eq : inducedDegree F.support a = k :=
        le_antisymm (hmax a haS) (by exact_mod_cast hdeg_le)
      have hsum_abs_eq : ∑ b ∈ inducedNeighbors F.support a, |F.coeff b| =
          (inducedDegree F.support a : ℝ) * M := by
        have hkm : (inducedDegree F.support a : ℝ) * M = (k : ℝ) * M := by rw [hdeg_eq]
        linarith [h1 ▸ h2]
      have hdiff_zero : ∑ b ∈ inducedNeighbors F.support a, (M - |F.coeff b|) = 0 := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← inducedDegree_eq_card, hsum_abs_eq,
          sub_self]
      have hnonneg : ∀ b ∈ inducedNeighbors F.support a, 0 ≤ M - |F.coeff b| :=
        fun b hb => sub_nonneg.mpr (hnbr_comp b hb).2
      refine ⟨hdeg_eq, fun b hb => ⟨(hnbr_comp b hb).1, ?_⟩⟩
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero b hb
      linarith
    have hreach : ∀ {z : BitString (k * k)},
        Relation.ReflTransGen R y z → z ∈ comp ∧ |F.coeff z| = M := by
      intro z hyz
      induction hyz with
      | refl => exact ⟨hy_comp, rfl⟩
      | @tail b c _ hbc ih =>
        have hbn : c ∈ inducedNeighbors F.support b :=
          mem_inducedNeighbors.mpr ⟨hbc.2.1, hbc.2.2⟩
        exact (hstep b ih.1 ih.2).2 c hbn
    have hyx₀ : Relation.ReflTransGen R y x₀ :=
      hrtg_symm (@Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mp hy_comp).2
    have hx₀_res := hreach hyx₀
    exact (hstep x₀ hx₀_res.1 hx₀_res.2).1

/-- **Theorem 25 (Regular Subgraph)**: Under the hypotheses of
`theorem25_all_degrees_eq_of_max_le_sqrt`, the vertices of `H_F` having degree `k = √n` form a
nonempty `k`-regular induced subgraph (in fact coinciding with `H_F`). -/
theorem theorem25_regular_subgraph {k : ℕ} {σ : HypercubeSignature (k * k)}
    (F : LinearRelation σ) (hnt : F.Nontrivial)
    (hmax : ∀ x ∈ F.support, inducedDegree F.support x ≤ k) :
    let Smax := F.support.filter fun x => inducedDegree F.support x = k
    Smax.Nonempty ∧ ∀ x ∈ Smax, inducedDegree Smax x = k := by
  intro Smax
  have hall : ∀ x ∈ F.support, inducedDegree F.support x = k :=
    theorem25_all_degrees_eq_of_max_le_sqrt F hnt hmax
  have heq : Smax = F.support := by
    ext x
    simp only [Smax, mem_filter]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hall x hx⟩⟩
  obtain ⟨x₀, hx₀, _⟩ := F.corollary19_degree_ge_sqrt hnt
  refine ⟨⟨x₀, by rw [heq]; exact hx₀⟩, fun x hx => ?_⟩
  rw [heq] at hx ⊢
  exact hall x hx

/-- The `k`-block AND-of-ORs Boolean function on `k * k` bits of Section 6.2:
outputs `true` iff every block of `k` consecutive coordinates contains at least one `true` bit. -/
def andOfOrsFn (k : ℕ) (x : BitString (k * k)) : Bool :=
  decide (∀ i : Fin k, ∃ j : Fin k, x ⟨i.1 * k + j.1, by nlinarith [i.isLt, j.isLt]⟩ = true)

/-- **AND-of-ORs Tightness Witness (`k = 2`, `n = 4`)**:
For `f = andOfOrsFn 2`, the twisted set `S = {x | x ∈ even ∧ f x} ∪ {x | x ∈ odd ∧ ¬ f x}` has
size `9 = 2 ^ 3 + 1`, maximum induced degree `2 = √4`, and supports a nontrivial linear
dependency `F` whose support `H_F` is a `2`-regular subgraph (`C_8`, of size `8`). -/
theorem andOfOrs_witness_tight :
    ∃ (S : Finset (BitString 4)),
      #S = 2 ^ (4 - 1) + 1 ∧
      (∀ x ∈ S, inducedDegree S x ≤ 2) ∧
      ∃ (F : LinearRelation (HypercubeSignature.canonicalSignature 4)),
        F.Nontrivial ∧ F.support ⊆ S ∧
        (∀ x ∈ F.support, inducedDegree F.support x = 2) ∧
        #(F.support) = 8 := by
  let S : Finset (BitString 4) := univ.filter fun x =>
    (parity 4 x = false ∧ andOfOrsFn 2 x = true) ∨
      (parity 4 x = true ∧ andOfOrsFn 2 x = false)
  have hflip_upd : ∀ (x : BitString 4) (i : Fin 4),
      flipBit x i = Function.update x i (!x i) := by
    intro x i
    funext k
    by_cases h : k = i
    · subst h; simp [flipBit_apply_self]
    · rw [flipBit_apply_of_ne _ h, Function.update_of_ne h]
  have hcard : #S = 2 ^ (4 - 1) + 1 := by decide
  have hmaxS : ∀ x ∈ S, inducedDegree S x ≤ 2 := by
    intro x hx
    rw [inducedDegree_eq_card_flipBit]
    simp only [hflip_upd]
    revert x hx
    decide
  have hgt : 2 ^ (4 - 1) < #S := by omega
  set σ := HypercubeSignature.canonicalSignature 4
  obtain ⟨c, _, hne, hdep⟩ := exists_linear_dep_of_card_gt (by decide : 1 ≤ 4) σ hgt
  set F := LinearRelation.ofZeroSum σ hdep
  have hFK : F.support ⊆ S := LinearRelation.ofZeroSum_support_subset hdep
  have hnt : F.Nontrivial := LinearRelation.ofZeroSum_nontrivial hdep hne
  have hmaxF : ∀ x ∈ F.support, inducedDegree F.support x ≤ 2 :=
    fun x hx => (inducedDegree_mono hFK x).trans (hmaxS x (hFK hx))
  have hall2 : ∀ x ∈ F.support, inducedDegree F.support x = 2 :=
    theorem25_all_degrees_eq_of_max_le_sqrt (k := 2) F hnt hmaxF
  let allOnes : BitString 4 := fun _ => true
  have hallOnes_S : allOnes ∈ S := by decide
  have hallOnes_deg0 : inducedDegree S allOnes = 0 := by
    rw [inducedDegree_eq_card_flipBit]
    simp only [hflip_upd]
    decide
  have hallOnes_notF : allOnes ∉ F.support := by
    intro hmem
    have h2 : inducedDegree F.support allOnes = 2 := hall2 allOnes hmem
    have hle : inducedDegree F.support allOnes ≤ inducedDegree S allOnes := inducedDegree_mono hFK _
    omega
  let C8 : Finset (BitString 4) := S.erase allOnes
  have hF_sub_C8 : F.support ⊆ C8 := subset_erase.mpr ⟨hFK, hallOnes_notF⟩
  have hC8_card : #C8 = 8 := by rw [card_erase_of_mem hallOnes_S, hcard]; norm_num
  have hF_ne : F.support.Nonempty :=
    let ⟨u, huS, _⟩ := F.corollary19_degree_ge_sqrt hnt
    ⟨u, huS⟩
  have hnbr_C8 : ∀ x ∈ F.support, inducedNeighbors F.support x = inducedNeighbors C8 x := by
    intro x hx
    have hsub : inducedNeighbors F.support x ⊆ inducedNeighbors C8 x := by
      intro y hy
      exact mem_inducedNeighbors.mpr ⟨hF_sub_C8 (mem_inducedNeighbors.mp hy).1,
        (mem_inducedNeighbors.mp hy).2⟩
    have hdeg_C8_le : #(inducedNeighbors C8 x) ≤ 2 := by
      calc #(inducedNeighbors C8 x)
          ≤ #(inducedNeighbors S x) := card_le_card fun y hy =>
            mem_inducedNeighbors.mpr ⟨erase_subset _ _ (mem_inducedNeighbors.mp hy).1,
              (mem_inducedNeighbors.mp hy).2⟩
        _ = inducedDegree S x := (inducedDegree_eq_card S x).symm
        _ ≤ 2 := hmaxS x (hFK hx)
    have hdeg_F : #(inducedNeighbors F.support x) = 2 := by
      rw [← inducedDegree_eq_card]
      exact hall2 x hx
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  let mk4 : Bool → Bool → Bool → Bool → BitString 4 :=
    fun b0 b1 b2 b3 k => match k with
      | ⟨0, _⟩ => b0
      | ⟨1, _⟩ => b1
      | ⟨2, _⟩ => b2
      | ⟨3, _⟩ => b3
  let cyc : Fin 8 → BitString 4 := fun i => match i with
    | ⟨0, _⟩ => mk4 true  false true  false
    | ⟨1, _⟩ => mk4 true  false false false
    | ⟨2, _⟩ => mk4 true  false false true
    | ⟨3, _⟩ => mk4 false false false true
    | ⟨4, _⟩ => mk4 false true  false true
    | ⟨5, _⟩ => mk4 false true  false false
    | ⟨6, _⟩ => mk4 false true  true  false
    | ⟨7, _⟩ => mk4 false false true  false
  have hcyc_mem : ∀ i : Fin 8, cyc i ∈ C8 := by decide
  have hcyc_adj : ∀ i : Fin 8, (hypercubeGraph 4).Adj (cyc i) (cyc (i + 1)) := by
    intro i
    rw [hypercubeGraph_adj_iff_hammingDist_eq_one]
    revert i
    decide
  have hC8_cyc : ∀ x ∈ C8, ∃ i : Fin 8, cyc i = x := by decide
  have hstep_cyc : ∀ i : Fin 8, cyc i ∈ F.support → cyc (i + 1) ∈ F.support := by
    intro i hi
    have hmem : cyc (i + 1) ∈ inducedNeighbors C8 (cyc i) :=
      mem_inducedNeighbors.mpr ⟨hcyc_mem (i + 1), hcyc_adj i⟩
    rw [← hnbr_C8 (cyc i) hi] at hmem
    exact (mem_inducedNeighbors.mp hmem).1
  have hadd_cyc : ∀ (m : ℕ) (i : Fin 8),
      cyc i ∈ F.support → cyc ⟨(i.1 + m) % 8, Nat.mod_lt _ (by omega)⟩ ∈ F.support := by
    intro m
    induction m with
    | zero =>
      intro i hi
      simpa [Nat.mod_eq_of_lt i.isLt] using hi
    | succ m ih =>
      intro i hi
      have ih1 := ih i hi
      have h1 := hstep_cyc ⟨(i.1 + m) % 8, Nat.mod_lt _ (by omega)⟩ ih1
      have hfin : (⟨(i.1 + m) % 8, Nat.mod_lt _ (by omega)⟩ + 1 : Fin 8) =
          ⟨(i.1 + (m + 1)) % 8, Nat.mod_lt _ (by omega)⟩ := by
        ext
        simp only [Fin.val_add, Fin.val_one]
        omega
      rwa [← hfin]
  have hC8_sub_F : C8 ⊆ F.support := by
    obtain ⟨x₀, hx₀⟩ := hF_ne
    obtain ⟨i₀, hi₀⟩ := hC8_cyc x₀ (hF_sub_C8 hx₀)
    intro y hyC8
    obtain ⟨j₀, rfl⟩ := hC8_cyc y hyC8
    have h0 := hadd_cyc ((8 - i₀.1) + j₀.1) i₀ (hi₀ ▸ hx₀)
    have heq_add : i₀.1 + ((8 - i₀.1) + j₀.1) = 8 + j₀.1 := by
      have hi_lt := i₀.isLt
      omega
    have hidx : (⟨(i₀.1 + ((8 - i₀.1) + j₀.1)) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = j₀ := by
      ext
      simp [heq_add, Nat.mod_eq_of_lt j₀.isLt]
    rwa [hidx] at h0
  have hF_eq_C8 : F.support = C8 := Subset.antisymm hF_sub_C8 hC8_sub_F
  exact ⟨S, hcard, hmaxS, F, hnt, hFK, hall2, by rw [hF_eq_C8, hC8_card]⟩

/-! ### Section 6.3: Minimal linear dependencies, Problem 26, and bases of `V⁺` -/

/-- The canonical minimal linear dependency of size `n + 1` in Section 6.3 (`1 ≤ n`):
`x⁺ = (√n)⁻¹ • ∑_{y ~ x} σ(x, y) y⁺`. -/
theorem minimal_linear_dependency {n : ℕ} (hn : 1 ≤ n) (σ : HypercubeSignature n)
    (x : BitString n) :
    vecPlus σ x =
      (√(n : ℝ))⁻¹ •
        ∑ y ∈ univ.filter (fun y => (hypercubeGraph n).Adj x y), σ.sign x y • vecPlus σ y := by
  have hsq : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn)
  have hnbr : univ.filter (fun y => (hypercubeGraph n).Adj x y) = univ.image (flipBit x) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => adj_iff_exists_flipBit.mp h, fun ⟨i, hi⟩ => hi ▸ adj_flipBit x i⟩
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hnbr,
    sum_image (fun _ _ _ _ h => flipBit_injective x h)]
  rcases eq_or_ne x z with rfl | hxz
  · rw [vecPlus_self]
    have hsum : ∑ i : Fin n, σ.sign x (flipBit x i) * vecPlus σ (flipBit x i) x = (n : ℝ) := by
      calc ∑ i : Fin n, σ.sign x (flipBit x i) * vecPlus σ (flipBit x i) x
          = ∑ i : Fin n, σ.sign x (flipBit x i) * σ.sign (flipBit x i) x := by
            refine sum_congr rfl fun i _ => ?_
            rw [vecPlus_ne σ (flipBit_ne x i)]
        _ = ∑ i : Fin n, (1 : ℝ) := by
            refine sum_congr rfl fun i _ => ?_
            rw [σ.symm (flipBit x i) x]
            exact σ.sq_eq_one (adj_flipBit x i)
        _ = (n : ℝ) := by simp
    calc √(n : ℝ)
        = 1 * √(n : ℝ) := (one_mul _).symm
      _ = ((√(n : ℝ))⁻¹ * √(n : ℝ)) * √(n : ℝ) := by rw [inv_mul_cancel₀ hsq]
      _ = (√(n : ℝ))⁻¹ * (√(n : ℝ) * √(n : ℝ)) := mul_assoc _ _ _
      _ = (√(n : ℝ))⁻¹ *
            ∑ i : Fin n, σ.sign x (flipBit x i) * vecPlus σ (flipBit x i) x := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n), hsum]
  · by_cases hadj : (hypercubeGraph n).Adj x z
    · obtain ⟨i₀, rfl⟩ := adj_iff_exists_flipBit.mp hadj
      rw [vecPlus_ne σ hxz]
      have hsum : ∑ i : Fin n, σ.sign x (flipBit x i) * vecPlus σ (flipBit x i) (flipBit x i₀) =
          σ.sign x (flipBit x i₀) * √(n : ℝ) := by
        rw [Finset.sum_eq_single i₀]
        · rw [vecPlus_self]
        · intro i _ hi
          have hne : flipBit x i ≠ flipBit x i₀ := fun h => hi (flipBit_injective x h)
          have hnot : ¬ (hypercubeGraph n).Adj (flipBit x i) (flipBit x i₀) := by
            intro h
            have h1 := parity_ne_of_adj (adj_flipBit x i)
            have h2 := parity_ne_of_adj (adj_flipBit x i₀)
            have h3 := parity_ne_of_adj h
            cases px : parity n x <;> cases p1 : parity n (flipBit x i) <;>
              cases p2 : parity n (flipBit x i₀) <;> simp_all
          rw [vecPlus_eq_zero_of_ne_of_not_adj σ hne hnot, mul_zero]
        · intro h; exact (h (mem_univ i₀)).elim
      rw [hsum]
      field_simp [hsq]
    · rw [vecPlus_eq_zero_of_ne_of_not_adj σ hxz hadj]
      have hsum : ∑ i : Fin n, σ.sign x (flipBit x i) * vecPlus σ (flipBit x i) z = 0 := by
        rcases eq_or_ne (hammingDist x z) 2 with hd2 | hdne2
        · obtain ⟨i, j, hij, hflip, hcommon⟩ := common_neighbors_of_hammingDist_two hd2
          have hsub : ∀ k : Fin n, k ∉ ({i, j} : Finset (Fin n)) →
              σ.sign x (flipBit x k) * vecPlus σ (flipBit x k) z = 0 := by
            intro k hk
            have hkne : flipBit x k ≠ z := fun h => hadj (h ▸ adj_flipBit x k)
            have hk_not : ¬ (hypercubeGraph n).Adj (flipBit x k) z := by
              intro hadjk
              have hmem := (hcommon (flipBit x k)).mp ⟨adj_flipBit x k, hadjk⟩
              rcases hmem with hk1 | hk2
              · exact hk (by simp [flipBit_injective x hk1])
              · exact hk (by simp [flipBit_injective x hk2])
            rw [vecPlus_eq_zero_of_ne_of_not_adj σ hkne hk_not, mul_zero]
          rw [← sum_subset (subset_univ ({i, j} : Finset (Fin n))) (fun k _ hk => hsub k hk),
            sum_pair hij]
          have hzi : flipBit x i ≠ z := fun h => hadj (h ▸ adj_flipBit x i)
          have hzj : flipBit x j ≠ z := fun h => hadj (h ▸ adj_flipBit x j)
          rw [vecPlus_ne σ hzi, vecPlus_ne σ hzj, hflip]
          have hneg := σ.neg_four_cycle_eq x hij
          linarith
        · refine sum_eq_zero fun i _ => ?_
          have hne : flipBit x i ≠ z := fun h => hadj (h ▸ adj_flipBit x i)
          have hnot : ¬ (hypercubeGraph n).Adj (flipBit x i) z := by
            intro hadjiz
            have h1 := hammingDist_triangle x (flipBit x i) z
            have hdxi : hammingDist x (flipBit x i) = 1 :=
              hypercubeGraph_adj_iff_hammingDist_eq_one.mp (adj_flipBit x i)
            have hdiz : hammingDist (flipBit x i) z = 1 :=
              hypercubeGraph_adj_iff_hammingDist_eq_one.mp hadjiz
            have hdneq0 : hammingDist x z ≠ 0 := fun h => hxz (hammingDist_eq_zero.mp h)
            have hdneq1 : hammingDist x z ≠ 1 := fun h =>
              hadj (hypercubeGraph_adj_iff_hammingDist_eq_one.mpr h)
            omega
          rw [vecPlus_eq_zero_of_ne_of_not_adj σ hne hnot, mul_zero]
      rw [hsum, mul_zero]

/-- Two distinct vertices of the same parity have orthogonal `vecPlus` vectors. -/
theorem orthogonal_vecPlus_of_same_parity {n : ℕ} (σ : HypercubeSignature n)
    {u v : BitString n} (hpar : parity n u = parity n v) (hne : u ≠ v) :
    dotProduct (vecPlus σ u) (vecPlus σ v) = 0 := by
  have hdist2_or_ge3 : hammingDist u v = 2 ∨ 3 ≤ hammingDist u v := by
    have hd0 : hammingDist u v ≠ 0 := fun h => hne (hammingDist_eq_zero.mp h)
    have hd1 : hammingDist u v ≠ 1 := fun h =>
      parity_ne_of_adj (hypercubeGraph_adj_iff_hammingDist_eq_one.mpr h) hpar
    omega
  rcases hdist2_or_ge3 with hdist2 | hge3
  · obtain ⟨i, j, hij, rfl, hcommon⟩ := common_neighbors_of_hammingDist_two hdist2
    set w := flipBit u i
    set w' := flipBit u j
    set z := flipBit w j
    have hww' : w ≠ w' := fun h => hij (flipBit_injective u h)
    have hzero : ∀ t ∈ (univ : Finset (BitString n)), t ∉ ({w, w'} : Finset (BitString n)) →
        vecPlus σ u t * vecPlus σ z t = 0 := by
      intro t _ ht
      by_cases htu : t = u
      · subst t
        have hnot : ¬ (hypercubeGraph n).Adj z u := by
          rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hammingDist_comm, hdist2]; omega
        rw [vecPlus_eq_zero_of_ne_of_not_adj σ hne.symm hnot, mul_zero]
      · by_cases htz : t = z
        · subst t
          have hnot : ¬ (hypercubeGraph n).Adj u z := by
            rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hdist2]; omega
          rw [vecPlus_eq_zero_of_ne_of_not_adj σ hne hnot, zero_mul]
        · by_cases hut : (hypercubeGraph n).Adj u t
          · have hnotzt : ¬ (hypercubeGraph n).Adj z t := by
              intro hzt
              have hmem := (hcommon t).mp ⟨hut, hzt.symm⟩
              exact ht (by rcases hmem with rfl | rfl <;> simp)
            rw [vecPlus_eq_zero_of_ne_of_not_adj σ (Ne.symm htz) hnotzt, mul_zero]
          · rw [vecPlus_eq_zero_of_ne_of_not_adj σ (Ne.symm htu) hut, zero_mul]
    rw [dotProduct, ← sum_subset (subset_univ ({w, w'} : Finset (BitString n))) hzero,
      sum_pair hww']
    have huw : u ≠ w := (flipBit_ne u i).symm
    have huw' : u ≠ w' := (flipBit_ne u j).symm
    have hzw : z ≠ w := flipBit_ne w j
    have hzw' : z ≠ w' := by
      change flipBit (flipBit u i) j ≠ flipBit u j
      rw [flipBit_comm u hij]
      exact flipBit_ne (flipBit u j) i
    rw [vecPlus_ne σ huw, vecPlus_ne σ hzw, vecPlus_ne σ huw', vecPlus_ne σ hzw',
      σ.symm z w, σ.symm z w']
    have hneg := σ.neg_four_cycle_eq u hij
    linarith
  · rw [dotProduct]
    refine sum_eq_zero fun t _ => ?_
    by_cases hut : hammingDist u t ≤ 1
    · have hvt : 2 ≤ hammingDist v t := by
        have htri := hammingDist_triangle u t v
        rw [hammingDist_comm v t]
        omega
      have hnevt : v ≠ t := fun h => by rw [h, hammingDist_self] at hvt; omega
      have hnotvt : ¬ (hypercubeGraph n).Adj v t := by
        rw [hypercubeGraph_adj_iff_hammingDist_eq_one]; omega
      rw [vecPlus_eq_zero_of_ne_of_not_adj σ hnevt hnotvt, mul_zero]
    · have hneut : u ≠ t := fun h => by rw [h, hammingDist_self] at hut; omega
      have hnotut : ¬ (hypercubeGraph n).Adj u t := by
        rw [hypercubeGraph_adj_iff_hammingDist_eq_one]; omega
      rw [vecPlus_eq_zero_of_ne_of_not_adj σ hneut hnotut, zero_mul]

/-- A set `I ⊆ V(H_n)` is a *basic linearly independent set* (Section 6.3) if for every `x ∈ I`
there exists a coordinate `u` where `x⁺` is nonzero and `y⁺` vanishes for all `y ∈ I \ {x}`. -/
def IsBasicLinearIndependent {n : ℕ} (σ : HypercubeSignature n) (I : Finset (BitString n)) :
    Prop :=
  ∀ x ∈ I, ∃ u : BitString n, vecPlus σ x u ≠ 0 ∧ ∀ y ∈ I, y ≠ x → vecPlus σ y u = 0

/-- Any basic linearly independent set produces linearly independent `vecPlus` vectors. -/
theorem linearIndependent_of_isBasic {n : ℕ} {σ : HypercubeSignature n} {I : Finset (BitString n)}
    (hI : IsBasicLinearIndependent σ I) :
    LinearIndependent ℝ (fun x : I =>
      (⟨vecPlus σ x.1, vecPlus_mem_subspacePlus σ x.1⟩ : subspacePlus σ)) := by
  refine LinearIndependent.of_comp (subspacePlus σ).subtype ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨x, hxI⟩
  obtain ⟨u, hxu, hyu⟩ := hI x hxI
  have hrow := congrFun hg u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Function.comp_apply, Submodule.coe_subtype] at hrow
  rw [Fintype.sum_eq_single (⟨x, hxI⟩ : I)] at hrow
  · exact (mul_eq_zero.mp hrow).resolve_right hxu
  · intro ⟨y, hyI⟩ hne
    rw [hyu y hyI (fun h => hne (Subtype.ext h)), mul_zero]

/-- For `1 ≤ n`, `{u⁺ | u ∈ U^{odd}}` is a basis (spanning set) of `V⁺`. -/
theorem subspacePlus_eq_span_odd {n : ℕ} (hn : 1 ≤ n) (σ : HypercubeSignature n) :
    subspacePlus σ = Submodule.span ℝ (vecPlus σ '' (oddVertices n : Set (BitString n))) := by
  let S : Submodule ℝ (BitString n → ℝ) :=
    Submodule.span ℝ (vecPlus σ '' (oddVertices n : Set (BitString n)))
  have hsub : S ≤ subspacePlus σ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, _, rfl⟩
    exact vecPlus_mem_subspacePlus σ u
  have hfin : Module.finrank ℝ S = Module.finrank ℝ (subspacePlus σ) := by
    have hli : LinearIndependent ℝ (fun x : oddVertices n =>
        (⟨vecPlus σ x.1, Submodule.subset_span ⟨x.1, mem_coe.mpr x.2, rfl⟩⟩ : S)) := by
      refine LinearIndependent.of_comp S.subtype ?_
      exact proposition13_vecPlus_linearIndependent hn σ (oddVertices_isIndepSet n)
    have hle : 2 ^ (n - 1) ≤ Module.finrank ℝ S := by
      have hcard := hli.fintype_card_le_finrank
      rwa [Fintype.card_coe, card_oddVertices hn] at hcard
    exact le_antisymm (Submodule.finrank_mono hsub)
      ((proposition11_finrank_eq hn σ).1 ▸ hle)
  exact (Submodule.eq_of_le_of_finrank_eq hsub hfin).symm

/-- For `1 ≤ n`, `{v⁺ | v ∈ U^{even}}` is a basis (spanning set) of `V⁺`. -/
theorem subspacePlus_eq_span_even {n : ℕ} (hn : 1 ≤ n) (σ : HypercubeSignature n) :
    subspacePlus σ = Submodule.span ℝ (vecPlus σ '' (evenVertices n : Set (BitString n))) := by
  let S : Submodule ℝ (BitString n → ℝ) :=
    Submodule.span ℝ (vecPlus σ '' (evenVertices n : Set (BitString n)))
  have hsub : S ≤ subspacePlus σ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, _, rfl⟩
    exact vecPlus_mem_subspacePlus σ v
  have hfin : Module.finrank ℝ S = Module.finrank ℝ (subspacePlus σ) := by
    have hli : LinearIndependent ℝ (fun x : evenVertices n =>
        (⟨vecPlus σ x.1, Submodule.subset_span ⟨x.1, mem_coe.mpr x.2, rfl⟩⟩ : S)) := by
      refine LinearIndependent.of_comp S.subtype ?_
      exact proposition13_vecPlus_linearIndependent hn σ (evenVertices_isIndepSet n)
    have hle : 2 ^ (n - 1) ≤ Module.finrank ℝ S := by
      have hcard := hli.fintype_card_le_finrank
      rwa [Fintype.card_coe, card_evenVertices hn] at hcard
    exact le_antisymm (Submodule.finrank_mono hsub)
      ((proposition11_finrank_eq hn σ).1 ▸ hle)
  exact (Submodule.eq_of_le_of_finrank_eq hsub hfin).symm

/-- The half-cube `{u : BitString n | u i = true}` of Section 6.3. -/
def halfCube (n : ℕ) (i : Fin n) : Finset (BitString n) :=
  univ.filter fun u => u i = true

/-- The half-cube has cardinality `2 ^ (n - 1)` when `1 ≤ n`. -/
theorem card_halfCube {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : #(halfCube n i) = 2 ^ (n - 1) := by
  have heq : #(halfCube n i) + #(univ.filter fun u : BitString n => u i = false) =
      #(univ : Finset (BitString n)) := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext u
      simp only [halfCube, mem_union, mem_filter, mem_univ, true_and]
      cases u i <;> simp
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [halfCube, mem_filter, mem_univ, true_and] at hu1 hu2
      simp_all
  have hbij : #(halfCube n i) = #(univ.filter fun u : BitString n => u i = false) := by
    refine Finset.card_bij (fun u _ => flipBit u i) ?_ ?_ ?_
    · intro u hu
      simp only [halfCube, mem_filter, mem_univ, true_and] at hu ⊢
      simp [hu]
    · intro u₁ _ u₂ _ h
      exact flipBit_injective_left i h
    · intro v hv
      simp only [halfCube, mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨flipBit v i, by simp [hv], flipBit_flipBit v i⟩
  have huniv : #(univ : Finset (BitString n)) = 2 ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
    rw [← two_mul, mul_comm, Nat.two_pow_pred_mul_two hn]
  omega

/-- The half-cube `{u | u i = true}` is a basic linearly independent set (using private witness
`u ⊕ eᵢ`), hence yields `2 ^ (n - 1)` linearly independent vectors in `V⁺`. -/
theorem linearIndependent_halfCube {n : ℕ} (σ : HypercubeSignature n) (i : Fin n) :
    LinearIndependent ℝ (fun u : halfCube n i =>
      (⟨vecPlus σ u.1, vecPlus_mem_subspacePlus σ u.1⟩ : subspacePlus σ)) := by
  refine linearIndependent_of_isBasic ?_
  intro x hx
  simp only [halfCube, mem_filter, mem_univ, true_and] at hx
  refine ⟨flipBit x i, ?_, ?_⟩
  · rw [vecPlus_ne σ (flipBit_ne x i).symm]
    intro h0
    have h1 := σ.sq_eq_one (adj_flipBit x i)
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  · intro y hy hyx
    simp only [halfCube, mem_filter, mem_univ, true_and] at hy
    have hne : y ≠ flipBit x i := by
      intro h
      have h1 := congrFun h i
      rw [flipBit_apply_self, hy, hx] at h1
      simp at h1
    have hnot : ¬ (hypercubeGraph n).Adj y (flipBit x i) := by
      intro hadj
      obtain ⟨j, hj⟩ := adj_iff_exists_flipBit.mp hadj
      have hflip : y = flipBit (flipBit x i) j := by
        rw [← hj]
        exact (flipBit_flipBit y j).symm
      by_cases hji : j = i
      · subst hji
        rw [flipBit_flipBit] at hflip
        exact hyx hflip
      · have hval := congrFun hflip i
        rw [flipBit_apply_of_ne _ (Ne.symm hji), flipBit_apply_self, hy, hx] at hval
        simp at hval
    exact vecPlus_eq_zero_of_ne_of_not_adj σ hne hnot

/-- For `1 ≤ n` and any coordinate `i : Fin n`, the half-cube vectors `{u⁺ | u i = true}` span
`V⁺`, giving Knuth's non-orthogonal basis (Section 6.3). -/
theorem subspacePlus_eq_span_halfCube {n : ℕ} (hn : 1 ≤ n) (σ : HypercubeSignature n) (i : Fin n) :
    subspacePlus σ = Submodule.span ℝ (vecPlus σ '' (halfCube n i : Set (BitString n))) := by
  let S : Submodule ℝ (BitString n → ℝ) :=
    Submodule.span ℝ (vecPlus σ '' (halfCube n i : Set (BitString n)))
  have hsub : S ≤ subspacePlus σ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, _, rfl⟩
    exact vecPlus_mem_subspacePlus σ u
  have hfin : Module.finrank ℝ S = Module.finrank ℝ (subspacePlus σ) := by
    have hli : LinearIndependent ℝ (fun u : halfCube n i =>
        (⟨vecPlus σ u.1, Submodule.subset_span ⟨u.1, mem_coe.mpr u.2, rfl⟩⟩ : S)) := by
      refine LinearIndependent.of_comp S.subtype ?_
      exact (linearIndependent_halfCube σ i).map' (subspacePlus σ).subtype (Submodule.ker_subtype _)
    have hle : 2 ^ (n - 1) ≤ Module.finrank ℝ S := by
      have hcard := hli.fintype_card_le_finrank
      rwa [Fintype.card_coe, card_halfCube hn i] at hcard
    exact le_antisymm (Submodule.finrank_mono hsub)
      ((proposition11_finrank_eq hn σ).1 ▸ hle)
  exact (Submodule.eq_of_le_of_finrank_eq hsub hfin).symm

end Papers.lipics_mfcs_2020_62

end
