module

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import Papers.arxiv_2002_12813.QuaternionsAndOrders

/-!
# Lipschitz and Hurwitz Unit Subgroups (`Q` and `2·T = A₂₄`)

This module identifies the finite subgroups `Q = binaryDihedralUnitarySubgroup 2` and
`2·T = A₂₄ = binaryTetrahedralSubgroup` of `unitary ℍ[ℝ]` with the unit groups of the Lipschitz and
Hurwitz quaternion orders respectively, enumerating `Q = {±1, ±i, ±j, ±k}` and proving the
coordinate dichotomy for `2·T` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2002_12813.mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz`,
  `mem_binaryDihedralUnitarySubgroup_two_iff_cases`, `binaryDihedralTwoEquivQuatGroup`:
  `Q = {±1, ±i, ±j, ±k} ≃* QuaternionGroup 2`.
* `Papers.arxiv_2002_12813.negOneQ`, `unitIQ`, `unitJQ`, `unitKQ`, `eq_cases_of_mem_Q`,
  `mulAutQ_negOneQ`: canonical generators of `Q` and invariance of `-1 ∈ Q` under `MulAut Q`.
* `Papers.arxiv_2002_12813.mem_binaryTetrahedralSubgroup_iff_hurwitz`,
  `mem_binaryTetrahedralSubgroup_iff_coords`: `2·T = A₂₄` equals the Hurwitz unit group.

## Source correspondence

Formalizes `main.tex` (`arXiv:2002.12813v1`):
* §3.2.1 (lines 264–272) & §3.3 (lines 358–369): `Q ⊂ A₂₄ = 2·T ⊂ SU(2)` as Lipschitz and Hurwitz
  unit groups.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_12813

open scoped Quaternion

/-! ### 1. Lipschitz unit group `Q` -/

private theorem binaryDihedralUnitaryRotation_two_eq :
    Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by
  ext <;> simp

private theorem unitary_neg_one_coe : ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := by
  rw [Unitary.coe_neg, OneMemClass.coe_one]

private def lipschitzUnitSubgroup : Subgroup (unitary ℍ[ℝ]) where
  carrier := {q | (q : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ}
  one_mem' := by change (1 : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ; exact one_mem _
  mul_mem' {a b} ha hb := by
    change (a : ℍ[ℝ]) * (b : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ
    exact mul_mem ha hb
  inv_mem' {a} ha := by
    change ((a⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
    exact Quaternion.star_mem_lipschitzSubring ha

private noncomputable def lipschitzUnitSubgroupToFinset
    (q : lipschitzUnitSubgroup) : {z : ℍ[ℤ] // z ∈ Quaternion.lipschitzUnitFinset} := by
  let z : ℍ[ℤ] := (Quaternion.lipschitzSubringEquiv ℝ).symm ⟨(q.1 : ℍ[ℝ]), q.2⟩
  refine ⟨z, (Quaternion.mem_lipschitzUnitFinset_iff_normSq_eq_one z).mpr ?_⟩
  have hmap : Quaternion.mapRingHom (Int.castRingHom ℝ) z = (q.1 : ℍ[ℝ]) :=
    Quaternion.mapRingHom_lipschitzSubringEquiv_symm ℝ ⟨(q.1 : ℍ[ℝ]), q.2⟩
  have hnorm : ((z.normSq : ℤ) : ℝ) = (q.1 : ℍ[ℝ]).normSq := by
    have hns := congrArg Quaternion.normSq hmap
    rw [Quaternion.normSq_mapRingHom] at hns
    simpa using hns
  rw [(Quaternion.mem_unitary_iff_normSq_eq_one (q.1 : ℍ[ℝ])).mp q.1.2] at hnorm
  exact_mod_cast hnorm

private theorem lipschitzUnitSubgroupToFinset_injective :
    Function.Injective lipschitzUnitSubgroupToFinset := by
  intro a b hab
  have hz : (Quaternion.lipschitzSubringEquiv ℝ).symm ⟨(a.1 : ℍ[ℝ]), a.2⟩ =
      (Quaternion.lipschitzSubringEquiv ℝ).symm ⟨(b.1 : ℍ[ℝ]), b.2⟩ := congrArg Subtype.val hab
  have hsub : (⟨(a.1 : ℍ[ℝ]), a.2⟩ : Quaternion.lipschitzSubring ℝ) = ⟨(b.1 : ℍ[ℝ]), b.2⟩ :=
    (Quaternion.lipschitzSubringEquiv ℝ).symm.injective hz
  have hcoe : (a.1 : ℍ[ℝ]) = (b.1 : ℍ[ℝ]) :=
    congrArg (fun x : Quaternion.lipschitzSubring ℝ ↦ (x : ℍ[ℝ])) hsub
  exact Subtype.ext (Subtype.ext hcoe)

private theorem binaryDihedralTwo_eq_lipschitzUnitSubgroup :
    Quaternion.binaryDihedralUnitarySubgroup 2 = lipschitzUnitSubgroup := by
  have hle : Quaternion.binaryDihedralUnitarySubgroup 2 ≤ lipschitzUnitSubgroup := by
    rw [Quaternion.binaryDihedralUnitarySubgroup_eq_closure, Subgroup.closure_le,
      Set.insert_subset_iff, Set.singleton_subset_iff, binaryDihedralUnitaryRotation_two_eq]
    refine ⟨?_, ?_⟩
    · change (Quaternion.unitI : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ
      rw [Quaternion.coe_unitI]
      exact Quaternion.basisI_mem_lipschitzSubring (A := ℝ)
    · change (Quaternion.unitJ : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ
      rw [Quaternion.coe_unitJ]
      exact Quaternion.basisJ_mem_lipschitzSubring (A := ℝ)
  have hfin : Finite lipschitzUnitSubgroup :=
    Finite.of_injective lipschitzUnitSubgroupToFinset lipschitzUnitSubgroupToFinset_injective
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [Quaternion.natCard_binaryDihedralUnitarySubgroup,
    show 4 * 2 = Quaternion.lipschitzUnitFinset.card by
      rw [Quaternion.card_lipschitzUnitFinset]]
  have hle_card : Nat.card lipschitzUnitSubgroup ≤
      Nat.card {z : ℍ[ℤ] // z ∈ Quaternion.lipschitzUnitFinset} :=
    Nat.card_le_card_of_injective lipschitzUnitSubgroupToFinset
      lipschitzUnitSubgroupToFinset_injective
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hle_card

/-- Characterization of the Lipschitz unit quaternion group `Q = binaryDihedralUnitarySubgroup 2`:
`q ∈ binaryDihedralUnitarySubgroup 2 ↔ (q : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ`. -/
theorem mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz (q : unitary ℍ[ℝ]) :
    q ∈ Quaternion.binaryDihedralUnitarySubgroup 2 ↔
      (q : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ := by
  rw [binaryDihedralTwo_eq_lipschitzUnitSubgroup]; rfl

/-- Canonical isomorphism `Q ≃* QuaternionGroup 2`. -/
noncomputable def binaryDihedralTwoEquivQuatGroup :
    Quaternion.binaryDihedralUnitarySubgroup 2 ≃* QuaternionGroup 2 :=
  (Quaternion.binaryDihedralUnitaryEquiv (n := 2)).symm

/-- Explicit `8`-element enumeration `Q = {±1, ±i, ±j, ±k}`. -/
theorem mem_binaryDihedralUnitarySubgroup_two_iff_cases (q : unitary ℍ[ℝ]) :
    q ∈ Quaternion.binaryDihedralUnitarySubgroup 2 ↔
      q = 1 ∨ q = -1 ∨ q = Quaternion.unitI ∨ q = -Quaternion.unitI ∨
        q = Quaternion.unitJ ∨ q = -Quaternion.unitJ ∨
        q = Quaternion.unitK ∨ q = -Quaternion.unitK := by
  have hi : Quaternion.unitI ∈ Quaternion.binaryDihedralUnitarySubgroup 2 :=
    binaryDihedralUnitaryRotation_two_eq ▸ Quaternion.binaryDihedralUnitaryRotation_mem (n := 2)
  have hj : Quaternion.unitJ ∈ Quaternion.binaryDihedralUnitarySubgroup 2 :=
    Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup (n := 2)
  have hk : Quaternion.unitK ∈ Quaternion.binaryDihedralUnitarySubgroup 2 := by
    rw [show Quaternion.unitK = Quaternion.unitI * Quaternion.unitJ from
      Subtype.ext (by ext <;> simp)]
    exact mul_mem hi hj
  have hneg1 : (-1 : unitary ℍ[ℝ]) ∈ Quaternion.binaryDihedralUnitarySubgroup 2 :=
    Quaternion.neg_one_mem_binaryDihedralUnitarySubgroup (n := 2)
  have hneg : ∀ u ∈ Quaternion.binaryDihedralUnitarySubgroup 2,
      -u ∈ Quaternion.binaryDihedralUnitarySubgroup 2 := fun u hu ↦ by
    rw [show -u = (-1 : unitary ℍ[ℝ]) * u by simp]
    exact mul_mem hneg1 hu
  constructor
  · intro hq
    rw [mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz,
      mem_lipschitzSubring_real_iff_coords] at hq
    obtain ⟨⟨a₀, h0⟩, ⟨a₁, h1⟩, ⟨a₂, h2⟩, ⟨a₃, h3⟩⟩ := hq
    have hns : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1 := by
      have hn := (Quaternion.mem_unitary_iff_normSq_eq_one (q : ℍ[ℝ])).mp q.2
      rw [Quaternion.normSq_def', h0, h1, h2, h3] at hn
      exact_mod_cast hn
    have hsq : ∀ x : ℤ, x ^ 2 ≤ 1 → x = 0 ∨ x = 1 ∨ x = -1 := fun x hx ↦ by
      have hb : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    rcases hsq a₀ (by nlinarith [sq_nonneg a₁, sq_nonneg a₂, sq_nonneg a₃]) with rfl | rfl | rfl
    · rcases hsq a₁ (by nlinarith [sq_nonneg a₂, sq_nonneg a₃]) with rfl | rfl | rfl
      · rcases hsq a₂ (by nlinarith [sq_nonneg a₃]) with rfl | rfl | rfl
        · rcases hsq a₃ (by nlinarith) with rfl | rfl | rfl
          · norm_num at hns
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (Subtype.ext (by ext <;> simp [h0, h1, h2, h3]))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Subtype.ext (by ext <;> simp [h0, h1, h2, h3, Unitary.coe_neg]))))))))
        · obtain rfl : a₃ = 0 := by nlinarith
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (Subtype.ext (by ext <;> simp [h0, h1, h2, h3]))))))
        · obtain rfl : a₃ = 0 := by nlinarith
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (Subtype.ext (by ext <;> simp [h0, h1, h2, h3, Unitary.coe_neg])))))))
      · obtain ⟨rfl, rfl⟩ : a₂ = 0 ∧ a₃ = 0 :=
          ⟨by nlinarith [sq_nonneg a₃], by nlinarith [sq_nonneg a₂]⟩
        exact Or.inr (Or.inr (Or.inl (Subtype.ext (by ext <;> simp [h0, h1, h2, h3]))))
      · obtain ⟨rfl, rfl⟩ : a₂ = 0 ∧ a₃ = 0 :=
          ⟨by nlinarith [sq_nonneg a₃], by nlinarith [sq_nonneg a₂]⟩
        exact Or.inr (Or.inr (Or.inr (Or.inl
          (Subtype.ext (by ext <;> simp [h0, h1, h2, h3, Unitary.coe_neg])))))
    · obtain ⟨rfl, rfl, rfl⟩ : a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 :=
        ⟨by nlinarith [sq_nonneg a₂, sq_nonneg a₃], by nlinarith [sq_nonneg a₁, sq_nonneg a₃],
          by nlinarith [sq_nonneg a₁, sq_nonneg a₂]⟩
      exact Or.inl (Subtype.ext (by ext <;> simp [h0, h1, h2, h3]))
    · obtain ⟨rfl, rfl, rfl⟩ : a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 :=
        ⟨by nlinarith [sq_nonneg a₂, sq_nonneg a₃], by nlinarith [sq_nonneg a₁, sq_nonneg a₃],
          by nlinarith [sq_nonneg a₁, sq_nonneg a₂]⟩
      exact Or.inr (Or.inl (Subtype.ext (by ext <;> simp [h0, h1, h2, h3, unitary_neg_one_coe])))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [one_mem _, hneg1, hi, hneg _ hi, hj, hneg _ hj, hk, hneg _ hk]

/-- The central element `-1` inside `Q = binaryDihedralUnitarySubgroup 2`. -/
noncomputable def negOneQ : Quaternion.binaryDihedralUnitarySubgroup 2 :=
  ⟨-1, Quaternion.neg_one_mem_binaryDihedralUnitarySubgroup (n := 2)⟩

/-- The basis element `i` inside `Q = binaryDihedralUnitarySubgroup 2`. -/
noncomputable def unitIQ : Quaternion.binaryDihedralUnitarySubgroup 2 :=
  ⟨Quaternion.unitI, (mem_binaryDihedralUnitarySubgroup_two_iff_cases _).mpr
    (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- The basis element `j` inside `Q = binaryDihedralUnitarySubgroup 2`. -/
noncomputable def unitJQ : Quaternion.binaryDihedralUnitarySubgroup 2 :=
  ⟨Quaternion.unitJ, Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup (n := 2)⟩

/-- The basis element `k` inside `Q = binaryDihedralUnitarySubgroup 2`. -/
noncomputable def unitKQ : Quaternion.binaryDihedralUnitarySubgroup 2 :=
  ⟨Quaternion.unitK, (mem_binaryDihedralUnitarySubgroup_two_iff_cases _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩

@[simp] theorem coe_negOneQ : (negOneQ : unitary ℍ[ℝ]) = -1 := (rfl)
@[simp] theorem coe_unitIQ : (unitIQ : unitary ℍ[ℝ]) = Quaternion.unitI := (rfl)
@[simp] theorem coe_unitJQ : (unitJQ : unitary ℍ[ℝ]) = Quaternion.unitJ := (rfl)
@[simp] theorem coe_unitKQ : (unitKQ : unitary ℍ[ℝ]) = Quaternion.unitK := (rfl)

/-- Enumeration of the `8` elements of `Q` as a `Subgroup` subtype. -/
theorem eq_cases_of_mem_Q (q : Quaternion.binaryDihedralUnitarySubgroup 2) :
    q = 1 ∨ q = negOneQ ∨ q = unitIQ ∨ q = negOneQ * unitIQ ∨
      q = unitJQ ∨ q = negOneQ * unitJQ ∨ q = unitKQ ∨ q = negOneQ * unitKQ := by
  rcases (mem_binaryDihedralUnitarySubgroup_two_iff_cases q.1).mp q.2 with
    h | h | h | h | h | h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (by simp [h])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (by simp [h])))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Subtype.ext (by simp [h]))))))))

private theorem sq_eq_one_iff_mem_Q (q : Quaternion.binaryDihedralUnitarySubgroup 2) :
    q ^ 2 = 1 ↔ q = 1 ∨ q = negOneQ := by
  constructor
  · intro hsq
    rcases eq_cases_of_mem_Q q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    all_goals
      exfalso
      have hc := congrArg (fun x : Quaternion.binaryDihedralUnitarySubgroup 2 ↦
        ((x : unitary ℍ[ℝ]) : ℍ[ℝ]).re) hsq
      simp [Subgroup.coe_mul, sq] at hc
      linarith
  · rintro (rfl | rfl)
    · simp
    · apply Subtype.ext; apply Subtype.ext; simp [sq]

/-- Every automorphism of `Q` fixes the unique involution `negOneQ = -1`. -/
@[simp]
theorem mulAutQ_negOneQ (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) :
    α negOneQ = negOneQ := by
  have hsq : (α negOneQ) ^ 2 = 1 := by
    rw [← map_pow, (sq_eq_one_iff_mem_Q negOneQ).mpr (Or.inr rfl), map_one]
  rcases (sq_eq_one_iff_mem_Q (α negOneQ)).mp hsq with h1 | hneg
  · exfalso
    have heq : negOneQ = 1 := α.injective (h1.trans (map_one α).symm)
    have hc := congrArg (fun x : Quaternion.binaryDihedralUnitarySubgroup 2 ↦
      ((x : unitary ℍ[ℝ]) : ℍ[ℝ]).re) heq
    simp [unitary_neg_one_coe] at hc
    linarith
  · exact hneg

/-! ### 2. Hurwitz unit group `2·T = A₂₄` -/

private theorem re_mem_binaryTet_set (g : Quaternion.binaryTetrahedralSubgroup) :
    (g.1 : ℍ[ℝ]).re = 1 ∨ (g.1 : ℍ[ℝ]).re = -1 ∨ (g.1 : ℍ[ℝ]).re = 0 ∨
      (g.1 : ℍ[ℝ]).re = 1 / 2 ∨ (g.1 : ℍ[ℝ]).re = -1 / 2 := by
  classical
  let f : ℝ → ℕ := fun r ↦
    if r = 1 ∨ r = -1 ∨ r = 0 ∨ r = 1 / 2 ∨ r = -1 / 2 then 0 else 1
  have hsum := Quaternion.sum_binaryTetrahedralSubgroup_re f
  have hf0 : f 1 = 0 ∧ f (-1) = 0 ∧ f 0 = 0 ∧ f (1 / 2) = 0 ∧ f (-1 / 2) = 0 := by
    dsimp only [f]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  rw [hf0.1, hf0.2.1, hf0.2.2.1, hf0.2.2.2.1, hf0.2.2.2.2] at hsum
  simp only [nsmul_zero, add_zero] at hsum
  have hfg := Finset.sum_eq_zero_iff.mp hsum g (Finset.mem_univ g)
  dsimp only [f] at hfg
  split_ifs at hfg with hmem
  exact hmem

private theorem binaryTet_subset_hurwitz (q : unitary ℍ[ℝ])
    (hq : q ∈ Quaternion.binaryTetrahedralSubgroup) :
    (q : ℍ[ℝ]) ∈ hurwitzSubring := by
  have hqI : (-Quaternion.unitI) ∈ Quaternion.binaryTetrahedralSubgroup :=
    Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
      ((mem_binaryDihedralUnitarySubgroup_two_iff_cases _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hqJ : (-Quaternion.unitJ) ∈ Quaternion.binaryTetrahedralSubgroup :=
    Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
      ((mem_binaryDihedralUnitarySubgroup_two_iff_cases _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have hqK : (-Quaternion.unitK) ∈ Quaternion.binaryTetrahedralSubgroup :=
    Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
      ((mem_binaryDihedralUnitarySubgroup_two_iff_cases _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  have hre : (q : ℍ[ℝ]).re = 1 ∨ (q : ℍ[ℝ]).re = -1 ∨ (q : ℍ[ℝ]).re = 0 ∨
      (q : ℍ[ℝ]).re = 1 / 2 ∨ (q : ℍ[ℝ]).re = -1 / 2 :=
    re_mem_binaryTet_set ⟨q, hq⟩
  have himI : (q : ℍ[ℝ]).imI = 1 ∨ (q : ℍ[ℝ]).imI = -1 ∨ (q : ℍ[ℝ]).imI = 0 ∨
      (q : ℍ[ℝ]).imI = 1 / 2 ∨ (q : ℍ[ℝ]).imI = -1 / 2 := by
    simpa [Submonoid.coe_mul, Unitary.coe_neg] using
      re_mem_binaryTet_set ⟨q * (-Quaternion.unitI), mul_mem hq hqI⟩
  have himJ : (q : ℍ[ℝ]).imJ = 1 ∨ (q : ℍ[ℝ]).imJ = -1 ∨ (q : ℍ[ℝ]).imJ = 0 ∨
      (q : ℍ[ℝ]).imJ = 1 / 2 ∨ (q : ℍ[ℝ]).imJ = -1 / 2 := by
    simpa [Submonoid.coe_mul, Unitary.coe_neg] using
      re_mem_binaryTet_set ⟨q * (-Quaternion.unitJ), mul_mem hq hqJ⟩
  have himK : (q : ℍ[ℝ]).imK = 1 ∨ (q : ℍ[ℝ]).imK = -1 ∨ (q : ℍ[ℝ]).imK = 0 ∨
      (q : ℍ[ℝ]).imK = 1 / 2 ∨ (q : ℍ[ℝ]).imK = -1 / 2 := by
    simpa [Submonoid.coe_mul, Unitary.coe_neg] using
      re_mem_binaryTet_set ⟨q * (-Quaternion.unitK), mul_mem hq hqK⟩
  have hns : (q : ℍ[ℝ]).re ^ 2 + (q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 +
      (q : ℍ[ℝ]).imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def'] using
      (Quaternion.mem_unitary_iff_normSq_eq_one (q : ℍ[ℝ])).mp q.2
  have hsq : ∀ x : ℝ, (x = 1 ∨ x = -1 ∨ x = 0 ∨ x = 1 / 2 ∨ x = -1 / 2) →
      x ^ 2 = 1 ∨ x ^ 2 = 0 ∨ x ^ 2 = 1 / 4 := by
    rintro x (rfl | rfl | rfl | rfl | rfl) <;> norm_num
  have hhc : ∀ x : ℝ, x ^ 2 = 1 / 4 → ∃ m : ℤ, x = (2 * (m : ℝ) + 1) / 2 := fun x hx ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x ^ 2 = (1 / 2 : ℝ) ^ 2 by linarith) with
      rfl | hx2
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num [hx2]⟩
  rw [mem_hurwitzSubring_iff_coords]
  rcases hre with h | h | h | h | h
  · have hr2 : (q : ℍ[ℝ]).re ^ 2 = 1 := by rw [h]; norm_num
    have hI0 : (q : ℍ[ℝ]).imI = 0 :=
      by nlinarith [sq_nonneg (q : ℍ[ℝ]).imJ, sq_nonneg (q : ℍ[ℝ]).imK]
    have hJ0 : (q : ℍ[ℝ]).imJ = 0 :=
      by nlinarith [sq_nonneg (q : ℍ[ℝ]).imI, sq_nonneg (q : ℍ[ℝ]).imK]
    have hK0 : (q : ℍ[ℝ]).imK = 0 :=
      by nlinarith [sq_nonneg (q : ℍ[ℝ]).imI, sq_nonneg (q : ℍ[ℝ]).imJ]
    exact Or.inl ⟨⟨1, by norm_num [h]⟩, ⟨0, by norm_num [hI0]⟩, ⟨0, by norm_num [hJ0]⟩,
      ⟨0, by norm_num [hK0]⟩⟩
  · have hr2 : (q : ℍ[ℝ]).re ^ 2 = 1 := by rw [h]; norm_num
    have hI0 : (q : ℍ[ℝ]).imI = 0 :=
      by nlinarith [sq_nonneg (q : ℍ[ℝ]).imJ, sq_nonneg (q : ℍ[ℝ]).imK]
    have hJ0 : (q : ℍ[ℝ]).imJ = 0 :=
      by nlinarith [sq_nonneg (q : ℍ[ℝ]).imI, sq_nonneg (q : ℍ[ℝ]).imK]
    have hK0 : (q : ℍ[ℝ]).imK = 0 :=
      by nlinarith [sq_nonneg (q : ℍ[ℝ]).imI, sq_nonneg (q : ℍ[ℝ]).imJ]
    exact Or.inl ⟨⟨-1, by norm_num [h]⟩, ⟨0, by norm_num [hI0]⟩, ⟨0, by norm_num [hJ0]⟩,
      ⟨0, by norm_num [hK0]⟩⟩
  · have hr2 : (q : ℍ[ℝ]).re ^ 2 = 0 := by rw [h]; norm_num
    have hno : (q : ℍ[ℝ]).imI ^ 2 ≠ 1 / 4 ∧ (q : ℍ[ℝ]).imJ ^ 2 ≠ 1 / 4 ∧
        (q : ℍ[ℝ]).imK ^ 2 ≠ 1 / 4 := by
      rcases hsq _ himI with h1 | h1 | h1 <;> rcases hsq _ himJ with h2 | h2 | h2 <;>
        rcases hsq _ himK with h3 | h3 | h3 <;>
        exact ⟨by linarith, by linarith, by linarith⟩
    have hc : ∀ x : ℝ, (x = 1 ∨ x = -1 ∨ x = 0 ∨ x = 1 / 2 ∨ x = -1 / 2) → x ^ 2 ≠ 1 / 4 →
        ∃ a : ℤ, x = a := fun x hx hne ↦ by
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩,
        absurd (by norm_num) hne, absurd (by norm_num) hne]
    exact Or.inl ⟨⟨0, by norm_num [h]⟩, hc _ himI hno.1, hc _ himJ hno.2.1, hc _ himK hno.2.2⟩
  · have hr2 : (q : ℍ[ℝ]).re ^ 2 = 1 / 4 := by rw [h]; norm_num
    have hhalf_sq : (q : ℍ[ℝ]).imI ^ 2 = 1 / 4 ∧ (q : ℍ[ℝ]).imJ ^ 2 = 1 / 4 ∧
        (q : ℍ[ℝ]).imK ^ 2 = 1 / 4 := by
      rcases hsq _ himI with h1 | h1 | h1 <;> rcases hsq _ himJ with h2 | h2 | h2 <;>
        rcases hsq _ himK with h3 | h3 | h3 <;>
        first | exact ⟨h1, h2, h3⟩ | (exfalso; linarith)
    exact Or.inr ⟨hhc _ hr2, hhc _ hhalf_sq.1, hhc _ hhalf_sq.2.1, hhc _ hhalf_sq.2.2⟩
  · have hr2 : (q : ℍ[ℝ]).re ^ 2 = 1 / 4 := by rw [h]; norm_num
    have hhalf_sq : (q : ℍ[ℝ]).imI ^ 2 = 1 / 4 ∧ (q : ℍ[ℝ]).imJ ^ 2 = 1 / 4 ∧
        (q : ℍ[ℝ]).imK ^ 2 = 1 / 4 := by
      rcases hsq _ himI with h1 | h1 | h1 <;> rcases hsq _ himJ with h2 | h2 | h2 <;>
        rcases hsq _ himK with h3 | h3 | h3 <;>
        first | exact ⟨h1, h2, h3⟩ | (exfalso; linarith)
    exact Or.inr ⟨hhc _ hr2, hhc _ hhalf_sq.1, hhc _ hhalf_sq.2.1, hhc _ hhalf_sq.2.2⟩

private noncomputable def hurwitzUnitSubgroup : Subgroup (unitary ℍ[ℝ]) where
  carrier := {q | (q : ℍ[ℝ]) ∈ hurwitzSubring}
  one_mem' := by change (1 : ℍ[ℝ]) ∈ hurwitzSubring; exact one_mem _
  mul_mem' {a b} ha hb := by
    change (a : ℍ[ℝ]) * (b : ℍ[ℝ]) ∈ hurwitzSubring; exact mul_mem ha hb
  inv_mem' {a} ha := by
    change ((a⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) ∈ hurwitzSubring
    rw [← Unitary.star_eq_inv, Unitary.coe_star]; exact star_mem_hurwitzSubring ha

private theorem hurwitzUnitSubgroup_card_le :
    Finite hurwitzUnitSubgroup ∧ Nat.card hurwitzUnitSubgroup ≤ 24 := by
  classical
  let φ : hurwitzUnitSubgroup →
      Quaternion.binaryDihedralUnitarySubgroup 2 ⊕ (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
    fun q ↦
      if hlip : (q.1 : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ then
        Sum.inl ⟨q.1, (mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz q.1).mpr hlip⟩
      else
        Sum.inr
          (if (q.1 : ℍ[ℝ]).re = 1 / 2 then 0 else 1,
           if (q.1 : ℍ[ℝ]).imI = 1 / 2 then 0 else 1,
           if (q.1 : ℍ[ℝ]).imJ = 1 / 2 then 0 else 1,
           if (q.1 : ℍ[ℝ]).imK = 1 / 2 then 0 else 1)
  have hinj : Function.Injective φ := by
    intro a b hab
    have hdichot : ∀ u : hurwitzUnitSubgroup,
        (u.1 : ℍ[ℝ]) ∉ Quaternion.lipschitzSubring ℝ →
          ((u.1 : ℍ[ℝ]).re = 1 / 2 ∨ (u.1 : ℍ[ℝ]).re = -1 / 2) ∧
          ((u.1 : ℍ[ℝ]).imI = 1 / 2 ∨ (u.1 : ℍ[ℝ]).imI = -1 / 2) ∧
          ((u.1 : ℍ[ℝ]).imJ = 1 / 2 ∨ (u.1 : ℍ[ℝ]).imJ = -1 / 2) ∧
          ((u.1 : ℍ[ℝ]).imK = 1 / 2 ∨ (u.1 : ℍ[ℝ]).imK = -1 / 2) := by
      intro u hlip
      rcases (mem_hurwitzSubring_iff_coords (u.1 : ℍ[ℝ])).mp u.2 with hcoords |
          ⟨⟨m₀, h0⟩, ⟨m₁, h1⟩, ⟨m₂, h2⟩, ⟨m₃, h3⟩⟩
      · exact absurd ((mem_lipschitzSubring_real_iff_coords _).mpr hcoords) hlip
      · have hns := (Quaternion.mem_unitary_iff_normSq_eq_one (u.1 : ℍ[ℝ])).mp u.1.2
        rw [Quaternion.normSq_def', h0, h1, h2, h3] at hns
        have h4r : ((2 * m₀ + 1 : ℤ) : ℝ) ^ 2 + ((2 * m₁ + 1 : ℤ) : ℝ) ^ 2 +
            ((2 * m₂ + 1 : ℤ) : ℝ) ^ 2 + ((2 * m₃ + 1 : ℤ) : ℝ) ^ 2 = 4 := by
          push_cast; linarith
        have h4 : (2 * m₀ + 1) ^ 2 + (2 * m₁ + 1) ^ 2 + (2 * m₂ + 1) ^ 2 +
            (2 * m₃ + 1) ^ 2 = 4 := by exact_mod_cast h4r
        have hodd : ∀ m : ℤ, 1 ≤ (2 * m + 1) ^ 2 := fun m ↦ by
          have : m ≤ -1 ∨ 0 ≤ m := by omega
          rcases this with _ | _ <;> nlinarith
        have hle : ∀ m : ℤ, (2 * m + 1) ^ 2 ≤ 1 → m = 0 ∨ m = -1 := fun m hm ↦ by
          have hb : -1 ≤ 2 * m + 1 ∧ 2 * m + 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
          omega
        have hval : ∀ x : ℝ, ∀ m : ℤ, x = (2 * (m : ℝ) + 1) / 2 → (m = 0 ∨ m = -1) →
            x = 1 / 2 ∨ x = -1 / 2 := by
          rintro x m hx (rfl | rfl)
          exacts [Or.inl (by norm_num [hx]), Or.inr (by norm_num [hx])]
        exact ⟨hval _ m₀ h0 (hle m₀ (by linarith [hodd m₁, hodd m₂, hodd m₃])),
          hval _ m₁ h1 (hle m₁ (by linarith [hodd m₀, hodd m₂, hodd m₃])),
          hval _ m₂ h2 (hle m₂ (by linarith [hodd m₀, hodd m₁, hodd m₃])),
          hval _ m₃ h3 (hle m₃ (by linarith [hodd m₀, hodd m₁, hodd m₂]))⟩
    dsimp only [φ] at hab
    by_cases hlipa : (a.1 : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ <;>
      by_cases hlipb : (b.1 : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ
    · simp only [hlipa, hlipb, ↓reduceDIte, Sum.inl.injEq] at hab
      exact Subtype.ext
        (congrArg (fun x : Quaternion.binaryDihedralUnitarySubgroup 2 ↦ (x : unitary ℍ[ℝ])) hab)
    · simp only [hlipa, hlipb, ↓reduceDIte, reduceCtorEq] at hab
    · simp only [hlipa, hlipb, ↓reduceDIte, reduceCtorEq] at hab
    · simp only [hlipa, hlipb, ↓reduceDIte, Sum.inr.injEq] at hab
      obtain ⟨ha0, ha1, ha2, ha3⟩ := hdichot a hlipa
      obtain ⟨hb0, hb1, hb2, hb3⟩ := hdichot b hlipb
      have heq : ∀ x y : ℝ, (x = 1 / 2 ∨ x = -1 / 2) → (y = 1 / 2 ∨ y = -1 / 2) →
          (if x = 1 / 2 then (0 : Fin 2) else 1) = (if y = 1 / 2 then 0 else 1) → x = y := by
        rintro x y (rfl | rfl) (rfl | rfl) h
        · rfl
        · exfalso; norm_num at h
        · exfalso; norm_num at h
        · rfl
      have h0 := heq _ _ ha0 hb0 (congrArg Prod.fst hab)
      have h1 := heq _ _ ha1 hb1 (congrArg (fun p ↦ p.2.1) hab)
      have h2 := heq _ _ ha2 hb2 (congrArg (fun p ↦ p.2.2.1) hab)
      have h3 := heq _ _ ha3 hb3 (congrArg (fun p ↦ p.2.2.2) hab)
      exact Subtype.ext (Subtype.ext (QuaternionAlgebra.ext h0 h1 h2 h3))
  have hfin : Finite hurwitzUnitSubgroup := Finite.of_injective φ hinj
  refine ⟨hfin, ?_⟩
  have hle := Nat.card_le_card_of_injective φ hinj
  have hcod : Nat.card
      (Quaternion.binaryDihedralUnitarySubgroup 2 ⊕ (Fin 2 × Fin 2 × Fin 2 × Fin 2)) = 24 := by
    rw [Nat.card_sum, Quaternion.natCard_binaryDihedralUnitarySubgroup]
    rw [Nat.card_eq_fintype_card]; decide
  rwa [hcod] at hle

/-- Characterization of `2·T = A₂₄` (`binaryTetrahedralSubgroup`) as the Hurwitz unit group:
`q ∈ binaryTetrahedralSubgroup ↔ (q : ℍ[ℝ]) ∈ hurwitzSubring`. -/
theorem mem_binaryTetrahedralSubgroup_iff_hurwitz (q : unitary ℍ[ℝ]) :
    q ∈ Quaternion.binaryTetrahedralSubgroup ↔ (q : ℍ[ℝ]) ∈ hurwitzSubring := by
  have heq : Quaternion.binaryTetrahedralSubgroup = hurwitzUnitSubgroup := by
    have ⟨hfin, hle24⟩ := hurwitzUnitSubgroup_card_le
    refine Subgroup.eq_of_le_of_card_ge binaryTet_subset_hurwitz ?_
    rwa [Quaternion.natCard_binaryTetrahedralSubgroup]
  rw [heq]; rfl

/-- Explicit coordinate dichotomy for `2·T = A₂₄`: either `q ∈ Q` or all four coordinates of `q`
equal `± 1 / 2`. -/
theorem mem_binaryTetrahedralSubgroup_iff_coords (q : unitary ℍ[ℝ]) :
    q ∈ Quaternion.binaryTetrahedralSubgroup ↔
      q ∈ Quaternion.binaryDihedralUnitarySubgroup 2 ∨
        (|(q : ℍ[ℝ]).re| = 1 / 2 ∧ |(q : ℍ[ℝ]).imI| = 1 / 2 ∧
          |(q : ℍ[ℝ]).imJ| = 1 / 2 ∧ |(q : ℍ[ℝ]).imK| = 1 / 2) := by
  rw [mem_binaryTetrahedralSubgroup_iff_hurwitz,
    mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz,
    mem_hurwitzSubring_iff_coords, mem_lipschitzSubring_real_iff_coords]
  constructor
  · rintro (h | ⟨⟨m₀, h0⟩, ⟨m₁, h1⟩, ⟨m₂, h2⟩, ⟨m₃, h3⟩⟩)
    · exact Or.inl h
    · right
      have hns := (Quaternion.mem_unitary_iff_normSq_eq_one (q : ℍ[ℝ])).mp q.2
      rw [Quaternion.normSq_def', h0, h1, h2, h3] at hns
      have h4r : ((2 * m₀ + 1 : ℤ) : ℝ) ^ 2 + ((2 * m₁ + 1 : ℤ) : ℝ) ^ 2 +
          ((2 * m₂ + 1 : ℤ) : ℝ) ^ 2 + ((2 * m₃ + 1 : ℤ) : ℝ) ^ 2 = 4 := by
        push_cast; linarith
      have h4 : (2 * m₀ + 1) ^ 2 + (2 * m₁ + 1) ^ 2 + (2 * m₂ + 1) ^ 2 +
          (2 * m₃ + 1) ^ 2 = 4 := by exact_mod_cast h4r
      have hodd : ∀ m : ℤ, 1 ≤ (2 * m + 1) ^ 2 := fun m ↦ by
        have : m ≤ -1 ∨ 0 ≤ m := by omega
        rcases this with _ | _ <;> nlinarith
      have hle : ∀ m : ℤ, (2 * m + 1) ^ 2 ≤ 1 → m = 0 ∨ m = -1 := fun m hm ↦ by
        have hb : -1 ≤ 2 * m + 1 ∧ 2 * m + 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        omega
      have habs : ∀ x : ℝ, ∀ m : ℤ, x = (2 * (m : ℝ) + 1) / 2 → (m = 0 ∨ m = -1) →
          |x| = 1 / 2 := by
        rintro x m hx (rfl | rfl) <;> rw [hx] <;> norm_num
      exact ⟨habs _ m₀ h0 (hle m₀ (by linarith [hodd m₁, hodd m₂, hodd m₃])),
        habs _ m₁ h1 (hle m₁ (by linarith [hodd m₀, hodd m₂, hodd m₃])),
        habs _ m₂ h2 (hle m₂ (by linarith [hodd m₀, hodd m₁, hodd m₃])),
        habs _ m₃ h3 (hle m₃ (by linarith [hodd m₀, hodd m₁, hodd m₂]))⟩
  · rintro (h | ⟨h0, h1, h2, h3⟩)
    · exact Or.inl h
    · right
      have hhh : ∀ x : ℝ, |x| = 1 / 2 → ∃ m : ℤ, x = (2 * (m : ℝ) + 1) / 2 := fun x hx ↦ by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hx with rfl | rfl
        exacts [⟨0, by norm_num⟩, ⟨-1, by norm_num⟩]
      exact ⟨hhh _ h0, hhh _ h1, hhh _ h2, hhh _ h3⟩

end Papers.arxiv_2002_12813
