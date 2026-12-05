module

public import Papers.arxiv_2002_12813.PolyhedralExactSequences
import Mathlib.Tactic.Group

/-!
# Binary Polyhedral Quotient Sequences and Centers (`2·O`, `2·T`)

Formalizes the cube-diagonal permutation action `Aut(Q) →* Σ₄` and `2·O →* Σ₄`, the short exact
sequences `1 → C₂ → 2·O → Σ₄ → 1`, `1 → C₂ → 2·T → A₄ → 1`, and `1 → Q → 2·O → Σ₃ → 1`, and the
centers of `2·O` and `2·T` (`arXiv:2002.12813v1`, §3.4.1).

## Main declarations

* `Papers.arxiv_2002_12813.mulAutQToPerm4Hom`, `mulAutQToPerm4Hom_injective`,
  `mulAutQToPerm4Hom_c3ActionQ_one`, `binaryOctConjQHom`: injective permutation action of
  `Aut(Q)` on the four cube body diagonals `±(i ± j ± k)` and conjugation action `2·O →* Aut(Q)`.
* `Papers.arxiv_2002_12813.binaryOctToPerm4`, `binaryOctPerm4Extension`,
  `center_binaryOctahedralSubgroup`: `1 → C₂ → 2·O → Σ₄ → 1` and `Z(2·O) = {±1}`.
* `Papers.arxiv_2002_12813.binaryTetToAlt4`, `binaryTetAlt4Extension`,
  `center_binaryTetrahedralSubgroup`: `1 → C₂ → 2·T → A₄ → 1` and `Z(2·T) = {±1}`.
* `Papers.arxiv_2002_12813.binaryOctToPerm3`, `binaryOctPerm3Extension`:
  `1 → Q → 2·O → Σ₃ → 1`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2002.12813v1`), §3.4.1
(lines 449–466).

## Formalization Notes

* §3.4.1 (line 460): the quotient of `2·O` by `{±1}` is `O ≅ Σ₄` (`binaryOctPerm4Extension`),
  not `2·T`.
-/

public section

namespace Papers.arxiv_2002_12813

open scoped Quaternion

local notation "Q₂" => Quaternion.binaryDihedralUnitarySubgroup 2
local notation "BT₂" => Quaternion.binaryTetrahedralSubgroup
local notation "BO₂" => Quaternion.binaryOctahedralSubgroup
local notation "C₂" => Multiplicative (ZMod 2)
local notation "C₃" => Multiplicative (ZMod 3)

private theorem neg1_coe' : ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := by
  rw [Unitary.coe_neg, OneMemClass.coe_one]

private theorem sub_ne_one_of_neg1' {S : Subgroup (unitary ℍ[ℝ])} {x : S}
    (hx : (x : unitary ℍ[ℝ]) = -1) : x ≠ 1 := fun h ↦ by
  have hc := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re)
    (hx.symm.trans (congrArg Subtype.val h))
  simp [neg1_coe'] at hc; linarith

private theorem c2_cases' (c : C₂) : c = 1 ∨ c = Multiplicative.ofAdd 1 := by
  rcases Multiplicative.ofAdd.surjective c with ⟨z, rfl⟩
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem c3_cases' (r : C₃) :
    r = 1 ∨ r = Multiplicative.ofAdd 1 ∨ r = Multiplicative.ofAdd 2 := by
  rcases Multiplicative.ofAdd.surjective r with ⟨z, rfl⟩
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private theorem c3_cube (r : C₃) : r ^ 3 = 1 := by
  rcases c3_cases' r with rfl | rfl | rfl <;>
    first | simp | exact congrArg Multiplicative.ofAdd (by decide)

private theorem card_c2_range {G : Type*} [Group G] (f : C₂ →* G) (hf : Function.Injective f) :
    Nat.card f.range = 2 := by
  rw [Nat.card_congr (Equiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩).symm,
    Nat.card_congr Multiplicative.toAdd, card_zmod (by omega)]

private theorem q_ext' {a b : Q₂}
    (h : ((a : unitary ℍ[ℝ]) : ℍ[ℝ]) = ((b : unitary ℍ[ℝ]) : ℍ[ℝ])) : a = b :=
  Subtype.ext (Subtype.ext h)

private theorem quat_decomp (x : ℍ[ℝ]) :
    x = x.re • (1 : ℍ[ℝ]) + x.imI • (unitIQ.1 : ℍ[ℝ]) +
      x.imJ • (unitJQ.1 : ℍ[ℝ]) + x.imK • (unitKQ.1 : ℍ[ℝ]) := by ext <;> simp

private theorem q_mul_table' :
    unitIQ * unitIQ = negOneQ ∧ unitJQ * unitJQ = negOneQ ∧ unitKQ * unitKQ = negOneQ ∧
      unitIQ * unitJQ = unitKQ ∧ unitJQ * unitIQ = negOneQ * unitKQ ∧
      unitJQ * unitKQ = unitIQ ∧ unitKQ * unitJQ = negOneQ * unitIQ ∧
      unitKQ * unitIQ = unitJQ ∧ unitIQ * unitKQ = negOneQ * unitJQ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact q_ext' (by ext <;> simp [Subgroup.coe_mul, Submonoid.coe_mul, Unitary.coe_neg])

private theorem unitary_comm_IQ_JQ_iff (g : unitary ℍ[ℝ]) :
    ((g : ℍ[ℝ]) * (unitIQ.1 : ℍ[ℝ]) = (unitIQ.1 : ℍ[ℝ]) * (g : ℍ[ℝ]) ∧
      (g : ℍ[ℝ]) * (unitJQ.1 : ℍ[ℝ]) = (unitJQ.1 : ℍ[ℝ]) * (g : ℍ[ℝ])) ↔ g = 1 ∨ g = -1 := by
  refine ⟨fun ⟨hI, hJ⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> [simp; simp [neg1_coe']]⟩
  have h1 := congrArg QuaternionAlgebra.imK hI; have h2 := congrArg QuaternionAlgebra.imJ hI
  have h3 := congrArg QuaternionAlgebra.imK hJ; simp at h1 h2 h3
  have hns := (Quaternion.mem_unitary_iff_normSq_eq_one (g : ℍ[ℝ])).mp g.2
  rw [Quaternion.normSq_def', show (g : ℍ[ℝ]).imI = 0 by linarith,
    show (g : ℍ[ℝ]).imJ = 0 by linarith, show (g : ℍ[ℝ]).imK = 0 by linarith] at hns
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (g : ℍ[ℝ]).re ^ 2 = 1 ^ 2 by linarith) with hr | hr
  · exact Or.inl (Subtype.ext (by ext <;> simp [hr]; all_goals linarith))
  · exact Or.inr (Subtype.ext (by rw [neg1_coe']; ext <;> simp [hr]; all_goals linarith))

private theorem subgroup_eq_c2Range_of_comm {G : Type*} [Group G] (toU : G →* unitary ℍ[ℝ])
    (hinj : Function.Injective toU) (iG jG : G) (hi : toU iG = unitIQ.1) (hj : toU jG = unitJQ.1)
    (c2 : C₂ →* G) (hc2 : toU (c2 (Multiplicative.ofAdd 1)) = -1) (S : Subgroup G)
    (hcomm : ∀ g ∈ S, g * iG = iG * g ∧ g * jG = jG * g)
    (hmem : c2 (Multiplicative.ofAdd 1) ∈ S) : S = c2.range := by
  ext g; refine ⟨fun hg ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hI : (toU g : ℍ[ℝ]) * (unitIQ.1 : ℍ[ℝ]) = (unitIQ.1 : ℍ[ℝ]) * (toU g : ℍ[ℝ]) := by
      simpa [hi] using congrArg (fun x ↦ (toU x : ℍ[ℝ])) (hcomm g hg).1
    have hJ : (toU g : ℍ[ℝ]) * (unitJQ.1 : ℍ[ℝ]) = (unitJQ.1 : ℍ[ℝ]) * (toU g : ℍ[ℝ]) := by
      simpa [hj] using congrArg (fun x ↦ (toU x : ℍ[ℝ])) (hcomm g hg).2
    rcases (unitary_comm_IQ_JQ_iff (toU g)).mp ⟨hI, hJ⟩ with h1 | hneg
    exacts [⟨1, hinj (by rw [map_one, map_one, h1])⟩,
      ⟨Multiplicative.ofAdd 1, hinj (hc2.trans hneg.symm)⟩]
  · subst hc; rcases c2_cases' c with rfl | rfl <;> [simp [one_mem]; exact hmem]

private theorem center_eq_c2Range {S : Subgroup (unitary ℍ[ℝ])} (iS jS : S)
    (hi : iS.1 = unitIQ.1) (hj : jS.1 = unitJQ.1) (c2 : C₂ →* S)
    (hc2 : (c2 (Multiplicative.ofAdd 1)).1 = -1) : Subgroup.center S = c2.range :=
  subgroup_eq_c2Range_of_comm (Subgroup.subtype _) Subtype.val_injective iS jS hi hj c2 hc2 _
    (fun g hg ↦ ⟨(Subgroup.mem_center_iff.mp hg iS).symm,
      (Subgroup.mem_center_iff.mp hg jS).symm⟩)
    (Subgroup.mem_center_iff.mpr fun _ ↦ Subtype.ext (Subtype.ext <| by
      simp [Subgroup.coe_mul, hc2, Unitary.coe_neg]))

private theorem q_mem_of_gen {G : Type*} [Group G] (f : Q₂ →* G) (S : Subgroup G)
    (hI : f unitIQ ∈ S) (hJ : f unitJQ ∈ S) (q : Q₂) : f q ∈ S := by
  have hK : f unitKQ ∈ S := by
    rw [show unitKQ = unitIQ * unitJQ from q_mul_table'.2.2.2.1.symm, map_mul]; exact mul_mem hI hJ
  have hneg : f negOneQ ∈ S := by
    rw [show negOneQ = unitIQ * unitIQ from q_mul_table'.1.symm, map_mul]; exact mul_mem hI hI
  rcases eq_cases_of_mem_Q q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [by simp [one_mem], hneg, hI, by rw [map_mul]; exact mul_mem hneg hI,
    hJ, by rw [map_mul]; exact mul_mem hneg hJ, hK, by rw [map_mul]; exact mul_mem hneg hK]

private theorem cubic_eq_one_iff' (t : BT₂) :
    Quaternion.binaryTetrahedralCubicHom t = 1 ↔ t.1 ∈ Q₂ := by
  rw [← MonoidHom.mem_ker, Quaternion.ker_binaryTetrahedralCubicHom, Subgroup.mem_subgroupOf]

/-! ### 1. Cube body diagonals, `2·O` & `2·T` quotient sequences, and centers -/

private def diagVec : Fin 4 → ℍ[ℝ]
  | 0 => ⟨0, 1, 1, 1⟩ | 1 => ⟨0, 1, -1, -1⟩ | 2 => ⟨0, -1, 1, -1⟩ | 3 => ⟨0, -1, -1, 1⟩

private theorem diagVec_ne_pm {a b : Fin 4} (hab : a ≠ b) :
    diagVec a ≠ diagVec b ∧ diagVec a ≠ -diagVec b := by
  refine ⟨fun h ↦ hab ?_, fun h ↦ hab ?_⟩ <;>
  · have hI := congrArg QuaternionAlgebra.imI h; have hJ := congrArg QuaternionAlgebra.imJ h
    have hK := congrArg QuaternionAlgebra.imK h
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp [diagVec] at hI hJ hK; linarith)

private theorem re_mulAutQToAlgEquiv (α : MulAut Q₂) (x : ℍ[ℝ]) :
    (mulAutQToAlgEquiv α x).re = x.re := by
  have hs : ∀ y : ℍ[ℝ], y + star y = (2 * y.re) • (1 : ℍ[ℝ]) := fun y ↦ by ext <;> simp; ring
  have h2 := congrArg (mulAutQToAlgEquiv α) (hs x)
  rw [map_add, mulAutQToAlgEquiv_star, map_smul, map_one, hs] at h2
  have h2r := congrArg QuaternionAlgebra.re h2
  simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.re_one, smul_eq_mul, mul_one] at h2r
  linarith

private theorem mulAutQToAlgEquiv_diagVec (α : MulAut Q₂) (d : Fin 4) :
    ∃ e : Fin 4, mulAutQToAlgEquiv α (diagVec d) = diagVec e ∨
      mulAutQToAlgEquiv α (diagVec d) = -diagVec e := by
  let w := mulAutQToAlgEquiv α (diagVec d)
  have hqL : ∀ x : Q₂, mulAutQToAlgEquiv α (x.1 : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ :=
    fun x ↦ by rw [mulAutQToAlgEquiv_coe_Q]; exact
      (mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz _).mp (α x).2
  have hw_lip : w ∈ Quaternion.lipschitzSubring ℝ := by
    have hd : ∃ e₁ e₂ e₃ : ℤ, diagVec d =
        e₁ • (unitIQ.1 : ℍ[ℝ]) + e₂ • (unitJQ.1 : ℍ[ℝ]) + e₃ • (unitKQ.1 : ℍ[ℝ]) := by
      fin_cases d <;> [refine ⟨1, 1, 1, ?_⟩; refine ⟨1, -1, -1, ?_⟩;
        refine ⟨-1, 1, -1, ?_⟩; refine ⟨-1, -1, 1, ?_⟩] <;> ext <;> simp [diagVec]
    obtain ⟨e₁, e₂, e₃, he⟩ := hd
    dsimp only [w]; rw [he, map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
    exact add_mem (add_mem (zsmul_mem (hqL _) _) (zsmul_mem (hqL _) _)) (zsmul_mem (hqL _) _)
  obtain ⟨⟨b₀, hb0⟩, ⟨b₁, hb1⟩, ⟨b₂, hb2⟩, ⟨b₃, hb3⟩⟩ :=
    (mem_lipschitzSubring_real_iff_coords w).mp hw_lip
  have hre0 : w.re = 0 := (re_mulAutQToAlgEquiv α (diagVec d)).trans (by fin_cases d <;> rfl)
  have hns : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = 3 := by
    have hn : Quaternion.normSq w = 3 := by
      dsimp only [w]; rw [normSq_mulAutQToAlgEquiv, Quaternion.normSq_def']
      fin_cases d <;> simp [diagVec] <;> norm_num
    rw [Quaternion.normSq_def', hb0, hb1, hb2, hb3,
      show b₀ = 0 by exact_mod_cast (hb0.symm.trans hre0), Int.cast_zero] at hn
    exact_mod_cast (by linarith : ((b₁ : ℝ) ^ 2 + (b₂ : ℝ) ^ 2 + (b₃ : ℝ) ^ 2) = 3)
  have hle1 : ∀ x : ℤ, x ^ 2 ≤ 3 → x ^ 2 ≤ 1 := fun x hx ↦ by
    have : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩; nlinarith
  have hsq1 : b₁ ^ 2 ≤ 1 := hle1 b₁ (by nlinarith [sq_nonneg b₂, sq_nonneg b₃])
  have hsq2 : b₂ ^ 2 ≤ 1 := hle1 b₂ (by nlinarith [sq_nonneg b₁, sq_nonneg b₃])
  have hsq3 : b₃ ^ 2 ≤ 1 := hle1 b₃ (by nlinarith [sq_nonneg b₁, sq_nonneg b₂])
  have hw_eq : w = ⟨0, (b₁ : ℝ), (b₂ : ℝ), (b₃ : ℝ)⟩ := QuaternionAlgebra.ext hre0 hb1 hb2 hb3
  rcases sq_eq_one_iff.mp (by linarith : b₁ ^ 2 = 1) with rfl | rfl <;>
    rcases sq_eq_one_iff.mp (by linarith : b₂ ^ 2 = 1) with rfl | rfl <;>
    rcases sq_eq_one_iff.mp (by linarith : b₃ ^ 2 = 1) with rfl | rfl
  exacts [⟨0, Or.inl (hw_eq.trans (by ext <;> simp [diagVec]))⟩,
    ⟨3, Or.inr (hw_eq.trans (by ext <;> simp [diagVec]))⟩,
    ⟨2, Or.inr (hw_eq.trans (by ext <;> simp [diagVec]))⟩,
    ⟨1, Or.inl (hw_eq.trans (by ext <;> simp [diagVec]))⟩,
    ⟨1, Or.inr (hw_eq.trans (by ext <;> simp [diagVec]))⟩,
    ⟨2, Or.inl (hw_eq.trans (by ext <;> simp [diagVec]))⟩,
    ⟨3, Or.inl (hw_eq.trans (by ext <;> simp [diagVec]))⟩,
    ⟨0, Or.inr (hw_eq.trans (by ext <;> simp [diagVec]))⟩]

private noncomputable def diagPermFun (α : MulAut Q₂) (d : Fin 4) : Fin 4 :=
  (mulAutQToAlgEquiv_diagVec α d).choose

private theorem diagPermFun_spec (α : MulAut Q₂) (d : Fin 4) :
    mulAutQToAlgEquiv α (diagVec d) = diagVec (diagPermFun α d) ∨
      mulAutQToAlgEquiv α (diagVec d) = -diagVec (diagPermFun α d) :=
  (mulAutQToAlgEquiv_diagVec α d).choose_spec

private theorem diagPermFun_unique {α : MulAut Q₂} {d e : Fin 4}
    (he : mulAutQToAlgEquiv α (diagVec d) = diagVec e ∨
      mulAutQToAlgEquiv α (diagVec d) = -diagVec e) : diagPermFun α d = e := by
  by_contra hne; obtain ⟨h1, h2⟩ := diagVec_ne_pm hne
  rcases diagPermFun_spec α d with ha | ha <;> rcases he with hb | hb
  exacts [h1 (ha.symm.trans hb), h2 (ha.symm.trans hb),
    h2 (neg_eq_iff_eq_neg.mp (ha.symm.trans hb)), h1 (neg_inj.mp (ha.symm.trans hb))]

private theorem diagPermFun_mul (α β : MulAut Q₂) (d : Fin 4) :
    diagPermFun (α * β) d = diagPermFun α (diagPermFun β d) := by
  apply diagPermFun_unique; rw [map_mul, AlgEquiv.mul_apply]
  rcases diagPermFun_spec β d with hb | hb <;> rw [hb]
  · exact diagPermFun_spec α (diagPermFun β d)
  · rw [map_neg]; rcases diagPermFun_spec α (diagPermFun β d) with h | h <;>
      [exact Or.inr (by rw [h]); exact Or.inl (by rw [h, neg_neg])]

/-- The homomorphism `Aut(Q) →* Σ₄` induced by permuting the four cube body diagonals
`±(i ± j ± k)`. -/
noncomputable def mulAutQToPerm4Hom :
    MulAut (Quaternion.binaryDihedralUnitarySubgroup 2) →* Equiv.Perm (Fin 4) where
  toFun α :=
    { toFun := diagPermFun α, invFun := diagPermFun α⁻¹
      left_inv := fun d ↦ by
        rw [← diagPermFun_mul, inv_mul_cancel]
        exact diagPermFun_unique (Or.inl (by rw [map_one]; rfl))
      right_inv := fun d ↦ by
        rw [← diagPermFun_mul, mul_inv_cancel]
        exact diagPermFun_unique (Or.inl (by rw [map_one]; rfl)) }
  map_one' := Equiv.ext fun _ ↦ diagPermFun_unique (Or.inl (by rw [map_one]; rfl))
  map_mul' α β := Equiv.ext (diagPermFun_mul α β)

/-- The action homomorphism `mulAutQToPerm4Hom : Aut(Q) →* Σ₄` is injective. -/
theorem mulAutQToPerm4Hom_injective : Function.Injective mulAutQToPerm4Hom := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro α hα
  have hd : ∀ d : Fin 4, mulAutQToAlgEquiv α (diagVec d) = diagVec d ∨
      mulAutQToAlgEquiv α (diagVec d) = -diagVec d := fun d ↦ by
    have hsp := diagPermFun_spec α d
    rwa [show diagPermFun α d = d from Equiv.congr_fun hα d] at hsp
  obtain ⟨s, hs, h0⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      mulAutQToAlgEquiv α (diagVec 0) = s • diagVec 0 := by
    rcases hd 0 with h | h
    exacts [⟨1, Or.inl rfl, by simpa using h⟩, ⟨-1, Or.inr rfl, by simpa using h⟩]
  have hre1 : ∀ a b : Fin 4, a ≠ b → (diagVec a * diagVec b).re = 1 := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [diagVec]
  have hall : ∀ d : Fin 4, mulAutQToAlgEquiv α (diagVec d) = s • diagVec d := fun d ↦ by
    by_cases hd0 : d = 0
    · exact hd0 ▸ h0
    · have hprod : ∀ t : ℝ, mulAutQToAlgEquiv α (diagVec d) = t • diagVec d → t = s := fun t ht ↦ by
        have hr := congrArg QuaternionAlgebra.re
          (map_mul (mulAutQToAlgEquiv α) (diagVec 0) (diagVec d))
        rw [re_mulAutQToAlgEquiv, hre1 0 d (Ne.symm hd0), h0, ht, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, smul_smul, QuaternionAlgebra.re_smul, smul_eq_mul,
          hre1 0 d (Ne.symm hd0), mul_one] at hr
        rcases hs with rfl | rfl <;> linarith
      rcases hd d with h | h
      · have h' : mulAutQToAlgEquiv α (diagVec d) = (1 : ℝ) • diagVec d := by simpa using h
        rwa [← hprod 1 h']
      · have h' : mulAutQToAlgEquiv α (diagVec d) = (-1 : ℝ) • diagVec d := by simpa using h
        rwa [← hprod (-1) h']
  have hbasis : ∀ (u : ℍ[ℝ]) (d : Fin 4), u = (1 / 2 : ℝ) • (diagVec 0 + diagVec d) →
      mulAutQToAlgEquiv α u = s • u := fun u d hu ↦ by
    rw [hu, map_smul, map_add, hall 0, hall d, ← smul_add, smul_comm]
  have hi := hbasis (unitIQ.1 : ℍ[ℝ]) 1 (by ext <;> simp [diagVec]; norm_num)
  have hj := hbasis (unitJQ.1 : ℍ[ℝ]) 2 (by ext <;> simp [diagVec]; norm_num)
  have hk := hbasis (unitKQ.1 : ℍ[ℝ]) 3 (by ext <;> simp [diagVec]; norm_num)
  have hs1 : s = 1 := by
    have hk_ij : (unitKQ.1 : ℍ[ℝ]) = (unitIQ.1 : ℍ[ℝ]) * (unitJQ.1 : ℍ[ℝ]) := by ext <;> simp
    have hm := congrArg QuaternionAlgebra.imK
      (map_mul (mulAutQToAlgEquiv α) (unitIQ.1 : ℍ[ℝ]) (unitJQ.1 : ℍ[ℝ]))
    rw [← hk_ij, hi, hj, hk, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← hk_ij,
      QuaternionAlgebra.imK_smul, QuaternionAlgebra.imK_smul] at hm
    rcases hs with rfl | rfl <;> [rfl; (simp at hm; linarith)]
  refine DFunLike.ext _ _ fun x ↦ q_ext' ?_
  change ((α x : unitary ℍ[ℝ]) : ℍ[ℝ]) = (x.1 : ℍ[ℝ]); rw [← mulAutQToAlgEquiv_coe_Q]
  conv_lhs => rw [quat_decomp (x.1 : ℍ[ℝ])]
  simp only [map_add, map_smul, map_one, hi, hj, hk, hs1, one_smul]
  exact (quat_decomp (x.1 : ℍ[ℝ])).symm

private theorem mulAutQToAlgEquiv_c3ActionQ_one (x : ℍ[ℝ]) :
    mulAutQToAlgEquiv (c3ActionQ (Multiplicative.ofAdd 1)) x = sigmaIJK x := by
  conv_lhs => rw [quat_decomp x]
  conv_rhs => rw [quat_decomp x]
  simp only [map_add, map_smul, map_one, mulAutQToAlgEquiv_coe_Q, coe_c3ActionQ_one]

/-- Under `mulAutQToPerm4Hom : Aut(Q) →* Σ₄`, the `C₃` generator `σ = c3ActionQ (ofAdd 1)` maps
to the 3-cycle `[1, 2, 3].formPerm` fixing the body diagonal `diagVec 0 = i + j + k`. -/
theorem mulAutQToPerm4Hom_c3ActionQ_one :
    mulAutQToPerm4Hom (c3ActionQ (Multiplicative.ofAdd 1)) = [(1 : Fin 4), 2, 3].formPerm := by
  refine Equiv.ext fun d ↦ diagPermFun_unique (Or.inl ?_)
  rw [mulAutQToAlgEquiv_c3ActionQ_one]
  fin_cases d <;> dsimp only
  · rw [show [(1 : Fin 4), 2, 3].formPerm ⟨0, by decide⟩ = 0 from by decide]
    ext <;> simp [diagVec]
  · rw [show [(1 : Fin 4), 2, 3].formPerm ⟨1, by decide⟩ = 2 from by decide]
    ext <;> simp [diagVec]
  · rw [show [(1 : Fin 4), 2, 3].formPerm ⟨2, by decide⟩ = 3 from by decide]
    ext <;> simp [diagVec]
  · rw [show [(1 : Fin 4), 2, 3].formPerm ⟨3, by decide⟩ = 1 from by decide]
    ext <;> simp [diagVec]

private theorem octGen_conj_quat (x : ℍ[ℝ]) :
    (Quaternion.octahedralGen : ℍ[ℝ]) * x * star (Quaternion.octahedralGen : ℍ[ℝ]) =
      ⟨x.re, x.imI, -x.imK, x.imJ⟩ := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext <;> simp only [Quaternion.coe_octahedralGen, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star] <;> ring_nf <;> rw [hsq2] <;> ring

private theorem binaryOct_conj_mem_Q (g : BO₂) {q : unitary ℍ[ℝ]} (hq : q ∈ Q₂) :
    g.1 * q * g.1⁻¹ ∈ Q₂ := by
  have hT : ∀ {t : unitary ℍ[ℝ]}, t ∈ BT₂ → ∀ {u : unitary ℍ[ℝ]}, u ∈ Q₂ → t * u * t⁻¹ ∈ Q₂ :=
    fun {t} ht {u} hu ↦ by
      have hcu : Quaternion.binaryTetrahedralCubicHom
          (⟨t, ht⟩ * qToBinaryTet ⟨u, hu⟩ * (⟨t, ht⟩)⁻¹) = 1 := by
        rw [map_mul, map_mul, map_inv,
          (cubic_eq_one_iff' (qToBinaryTet ⟨u, hu⟩)).mpr (by simpa using hu),
          mul_one, mul_inv_cancel]
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, coe_qToBinaryTet] using
        (cubic_eq_one_iff' _).mp hcu
  rcases Quaternion.mem_binaryOctahedralSubgroup_iff.mp g.2 with hgT | hgS
  · exact hT hgT hq
  · rw [show g.1 * q * g.1⁻¹ = (g.1 * Quaternion.octahedralGen⁻¹) *
        (Quaternion.octahedralGen * q * Quaternion.octahedralGen⁻¹) *
        (g.1 * Quaternion.octahedralGen⁻¹)⁻¹ by group]
    refine hT hgS ?_
    rw [mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz,
      mem_lipschitzSubring_real_iff_coords] at hq ⊢
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
      octGen_conj_quat]
    obtain ⟨⟨a₀, h0⟩, ⟨a₁, h1⟩, ⟨a₂, h2⟩, ⟨a₃, h3⟩⟩ := hq
    exact ⟨⟨a₀, h0⟩, ⟨a₁, h1⟩, ⟨-a₃, by simp [h3]⟩, ⟨a₂, h2⟩⟩

/-- Conjugation action `2·O →* Aut(Q)` restricting `g • q = g q g⁻¹` to the normal subgroup
`Q ⊴ 2·O`. -/
noncomputable def binaryOctConjQHom :
    Quaternion.binaryOctahedralSubgroup →*
      MulAut (Quaternion.binaryDihedralUnitarySubgroup 2) where
  toFun g :=
    { toFun := fun q ↦ ⟨g.1 * q.1 * g.1⁻¹, binaryOct_conj_mem_Q g q.2⟩
      invFun := fun q ↦ ⟨g.1⁻¹ * q.1 * g.1, by simpa using binaryOct_conj_mem_Q g⁻¹ q.2⟩
      left_inv := fun _ ↦ Subtype.ext (by group)
      right_inv := fun _ ↦ Subtype.ext (by group)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  map_one' := DFunLike.ext _ _ fun _ ↦ Subtype.ext (by simp)
  map_mul' g h := DFunLike.ext _ _ fun q ↦ Subtype.ext (by
    change (g * h).1 * q.1 * (g * h).1⁻¹ = g.1 * (h.1 * q.1 * h.1⁻¹) * g.1⁻¹
    simp only [Subgroup.coe_mul]; group)

private theorem qToBinaryOct_inj : Function.Injective qToBinaryOct := fun a b hab ↦
  Subtype.ext (by rw [← coe_qToBinaryOct a, ← coe_qToBinaryOct b, hab])

/-- The action homomorphism `2·O →* Σ₄` permuting the four cube body diagonals `±(i ± j ± k)`. -/
noncomputable def binaryOctToPerm4 : Quaternion.binaryOctahedralSubgroup →* Equiv.Perm (Fin 4) :=
  mulAutQToPerm4Hom.comp binaryOctConjQHom

@[simp] theorem binaryOctToPerm4_apply (g : Quaternion.binaryOctahedralSubgroup) :
    binaryOctToPerm4 g = mulAutQToPerm4Hom (binaryOctConjQHom g) := (rfl)

private theorem c2ToBinaryOct_inj : Function.Injective c2ToBinaryOct := by
  rw [injective_iff_map_eq_one]; intro c hc
  rcases c2_cases' c with rfl | rfl
  · rfl
  · exact absurd (Subtype.ext (coe_c2ToBinaryOct_one.symm.trans (congrArg Subtype.val hc)))
      (sub_ne_one_of_neg1' (x := ⟨-1, Quaternion.neg_one_mem_binaryOctahedralSubgroup⟩) rfl)

private theorem binaryOctToPerm4_ker : binaryOctToPerm4.ker = c2ToBinaryOct.range := by
  rw [binaryOctToPerm4, MonoidHom.ker_comp_of_injective _ _ mulAutQToPerm4Hom_injective]
  exact subgroup_eq_c2Range_of_comm (Subgroup.subtype _) Subtype.val_injective
    (qToBinaryOct unitIQ) (qToBinaryOct unitJQ) (coe_qToBinaryOct unitIQ)
    (coe_qToBinaryOct unitJQ) c2ToBinaryOct coe_c2ToBinaryOct_one _
    (fun g hg ↦ by
      have h : ∀ q, g * qToBinaryOct q = qToBinaryOct q * g := fun q ↦ Subtype.ext <| by
        have hq := congrArg (fun x : Q₂ ↦ x.1) (DFunLike.congr_fun hg q)
        change g.1 * q.1 * g.1⁻¹ = q.1 at hq
        rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_qToBinaryOct]
        calc g.1 * q.1 = (g.1 * q.1 * g.1⁻¹) * g.1 := by group
          _ = q.1 * g.1 := by rw [hq]
      exact ⟨h unitIQ, h unitJQ⟩)
    (DFunLike.ext _ _ fun q ↦ q_ext' (by
      change ((c2ToBinaryOct (Multiplicative.ofAdd 1)).1 : ℍ[ℝ]) * (q.1 : ℍ[ℝ]) *
        (((c2ToBinaryOct (Multiplicative.ofAdd 1)).1⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = (q.1 : ℍ[ℝ])
      simp [coe_c2ToBinaryOct_one, neg1_coe']))

private theorem binaryOctToPerm4_surjective : Function.Surjective binaryOctToPerm4 := by
  have hcard : Nat.card binaryOctToPerm4.range = 24 := by
    have hmul := Subgroup.card_ker_mul_card_range binaryOctToPerm4
    rw [Quaternion.natCard_binaryOctahedralSubgroup, binaryOctToPerm4_ker,
      card_c2_range c2ToBinaryOct c2ToBinaryOct_inj] at hmul; omega
  exact MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_card_eq _
    (by rw [hcard, card_perm_fin 4]; rfl))

/-- The group extension `1 → C₂ → 2·O → Σ₄ → 1`, realizing `Σ₄` as the quotient of
`2·O` by its central subgroup `{±1}`. -/
noncomputable def binaryOctPerm4Extension :
    GroupExtension (Multiplicative (ZMod 2)) Quaternion.binaryOctahedralSubgroup
      (Equiv.Perm (Fin 4)) where
  inl := c2ToBinaryOct
  rightHom := binaryOctToPerm4
  inl_injective := c2ToBinaryOct_inj
  range_inl_eq_ker_rightHom := binaryOctToPerm4_ker.symm
  rightHom_surjective := binaryOctToPerm4_surjective

@[simp] theorem binaryOctPerm4Extension_inl :
    binaryOctPerm4Extension.inl = c2ToBinaryOct := (rfl)

@[simp] theorem binaryOctPerm4Extension_rightHom :
    binaryOctPerm4Extension.rightHom = binaryOctToPerm4 := (rfl)

/-- The center of `2·O` is `{±1} = c2ToBinaryOct.range`. -/
theorem center_binaryOctahedralSubgroup :
    Subgroup.center Quaternion.binaryOctahedralSubgroup = c2ToBinaryOct.range :=
  center_eq_c2Range (qToBinaryOct unitIQ) (qToBinaryOct unitJQ) (coe_qToBinaryOct unitIQ)
    (coe_qToBinaryOct unitJQ) c2ToBinaryOct coe_c2ToBinaryOct_one

private theorem binaryOctToPerm4_eq_of {g : BO₂} {p : Equiv.Perm (Fin 4)} {s : ℝ}
    (hs : s = 1 ∨ s = -1)
    (h : ∀ d : Fin 4, (g.1 : ℍ[ℝ]) * diagVec d * star (g.1 : ℍ[ℝ]) = s • diagVec (p d)) :
    binaryOctToPerm4 g = p := Equiv.ext fun d ↦ diagPermFun_unique <| by
  have hAlg : ∀ x : ℍ[ℝ], mulAutQToAlgEquiv (binaryOctConjQHom g) x =
      (g.1 : ℍ[ℝ]) * x * star (g.1 : ℍ[ℝ]) := fun x ↦ by
    have hQ : ∀ q : Q₂, mulAutQToAlgEquiv (binaryOctConjQHom g) (q.1 : ℍ[ℝ]) =
        (g.1 : ℍ[ℝ]) * (q.1 : ℍ[ℝ]) * ((g.1⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) := fun q ↦ by
      rw [mulAutQToAlgEquiv_coe_Q]; rfl
    have h1 : (g.1 : ℍ[ℝ]) * ((g.1⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 :=
      congrArg Subtype.val (mul_inv_cancel g.1)
    rw [← Unitary.coe_star, Unitary.star_eq_inv]
    conv_lhs => rw [quat_decomp x]
    conv_rhs => rw [quat_decomp x]
    simp only [map_add, map_smul, map_one, hQ, add_mul, mul_add, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, mul_one, h1]
  rw [hAlg]
  rcases hs with rfl | rfl
  · exact Or.inl (by simpa using h d)
  · exact Or.inr (by simpa using h d)

private theorem binaryOctToPerm4_qToBinaryOct_I_J :
    binaryOctToPerm4 (qToBinaryOct unitIQ) = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∧
      binaryOctToPerm4 (qToBinaryOct unitJQ) = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := by
  refine ⟨binaryOctToPerm4_eq_of (Or.inl rfl) fun d ↦ ?_,
      binaryOctToPerm4_eq_of (Or.inl rfl) fun d ↦ ?_⟩
  · fin_cases d <;> simp only [coe_qToBinaryOct, coe_unitIQ, Quaternion.coe_unitI,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def, one_smul] <;> ext <;> simp [diagVec]
  · fin_cases d <;> simp only [coe_qToBinaryOct, coe_unitJQ, Quaternion.coe_unitJ,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def, one_smul] <;> ext <;> simp [diagVec]

private theorem binaryOctToPerm4_mem_alt4_iff (g : BO₂) :
    binaryOctToPerm4 g ∈ alternatingGroup (Fin 4) ↔ g.1 ∈ BT₂ := by
  have hQ : ∀ q : Q₂, binaryOctToPerm4 (qToBinaryOct q) ∈ alternatingGroup (Fin 4) :=
    q_mem_of_gen (binaryOctToPerm4.comp qToBinaryOct) (alternatingGroup (Fin 4))
      (by rw [MonoidHom.comp_apply, Equiv.Perm.mem_alternatingGroup,
        binaryOctToPerm4_qToBinaryOct_I_J.1]; decide)
      (by rw [MonoidHom.comp_apply, Equiv.Perm.mem_alternatingGroup,
        binaryOctToPerm4_qToBinaryOct_I_J.2]; decide)
  have hT : ∀ t : BT₂, binaryOctToPerm4 (binaryTetToBinaryOct t) ∈ alternatingGroup (Fin 4) :=
    fun t ↦ by
      have h3 := hQ ⟨(t ^ 3).1, (cubic_eq_one_iff' _).mp (by rw [map_pow, c3_cube])⟩
      rw [show qToBinaryOct ⟨(t ^ 3).1, _⟩ = binaryTetToBinaryOct (t ^ 3) from
          Subtype.ext (by simp [coe_qToBinaryOct]),
        map_pow, map_pow, Equiv.Perm.mem_alternatingGroup, map_pow] at h3
      rw [Equiv.Perm.mem_alternatingGroup]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (binaryOctToPerm4 (binaryTetToBinaryOct t)))
        with h | h <;> [exact h; (rw [h] at h3; exact absurd h3 (by decide))]
  refine ⟨fun hg ↦ ?_, fun h ↦ by
    rw [show g = binaryTetToBinaryOct ⟨g.1, h⟩ from
      Subtype.ext (coe_binaryTetToBinaryOct ⟨g.1, h⟩).symm]
    exact hT ⟨g.1, h⟩⟩
  by_contra hnot
  have hS := (Quaternion.mem_binaryOctahedralSubgroup_iff.mp g.2).resolve_left hnot
  have hgt : g = binaryTetToBinaryOct ⟨g.1 * Quaternion.octahedralGen⁻¹, hS⟩ *
      ⟨Quaternion.octahedralGen, Quaternion.octahedralGen_mem_binaryOctahedralSubgroup⟩ :=
    Subtype.ext (by simp [mul_assoc])
  rw [hgt, map_mul, mul_mem_cancel_left (hT _)] at hg
  have heq : binaryOctToPerm4 ⟨Quaternion.octahedralGen,
      Quaternion.octahedralGen_mem_binaryOctahedralSubgroup⟩ =
      Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 2 :=
    binaryOctToPerm4_eq_of (Or.inr rfl) fun d ↦ by
      change (Quaternion.octahedralGen : ℍ[ℝ]) * diagVec d *
        star (Quaternion.octahedralGen : ℍ[ℝ]) = _
      rw [octGen_conj_quat]
      fin_cases d <;> simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;>
        ext <;> simp [diagVec]
  rw [heq, Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)] at hg
  exact absurd hg (by decide)

/-- The surjective homomorphism `2·T →* A₄` with kernel `{±1}`. -/
noncomputable def binaryTetToAlt4 :
    Quaternion.binaryTetrahedralSubgroup →* alternatingGroup (Fin 4) where
  toFun t := ⟨binaryOctToPerm4 (binaryTetToBinaryOct t),
    (binaryOctToPerm4_mem_alt4_iff (binaryTetToBinaryOct t)).mpr
      ((coe_binaryTetToBinaryOct t).symm ▸ t.2)⟩
  map_one' := Subtype.ext (by
    change binaryOctToPerm4 (binaryTetToBinaryOct 1) = (1 : Equiv.Perm (Fin 4))
    rw [map_one, map_one])
  map_mul' a b := Subtype.ext (by
    change binaryOctToPerm4 (binaryTetToBinaryOct (a * b)) =
      binaryOctToPerm4 (binaryTetToBinaryOct a) * binaryOctToPerm4 (binaryTetToBinaryOct b)
    rw [map_mul, map_mul])

private theorem c2ToBinaryTet_inj : Function.Injective c2ToBinaryTet := by
  rw [injective_iff_map_eq_one]; intro c hc
  rcases c2_cases' c with rfl | rfl
  · rfl
  · exact absurd (Subtype.ext (coe_c2ToBinaryTet_one.symm.trans (congrArg Subtype.val hc)))
      (sub_ne_one_of_neg1' (x := ⟨-1, Quaternion.neg_one_mem_binaryTetrahedralSubgroup⟩) rfl)

private theorem binaryTetToAlt4_ker : binaryTetToAlt4.ker = c2ToBinaryTet.range := by
  ext t; rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one]
  have hcoe : (binaryTetToAlt4 t : Equiv.Perm (Fin 4)) =
      binaryOctToPerm4 (binaryTetToBinaryOct t) := rfl
  rw [hcoe, ← MonoidHom.mem_ker, binaryOctToPerm4_ker, MonoidHom.mem_range,
    MonoidHom.mem_range]
  exact exists_congr fun c ↦ by
    simp only [Subtype.ext_iff, coe_binaryTetToBinaryOct]
    rcases c2_cases' c with rfl | rfl <;> simp [coe_c2ToBinaryTet_one, coe_c2ToBinaryOct_one]

/-- The group extension `1 → C₂ → 2·T → A₄ → 1`. -/
noncomputable def binaryTetAlt4Extension :
    GroupExtension (Multiplicative (ZMod 2)) Quaternion.binaryTetrahedralSubgroup
      (alternatingGroup (Fin 4)) where
  inl := c2ToBinaryTet
  rightHom := binaryTetToAlt4
  inl_injective := c2ToBinaryTet_inj
  range_inl_eq_ker_rightHom := binaryTetToAlt4_ker.symm
  rightHom_surjective := by
    have hcard : Nat.card binaryTetToAlt4.range = 12 := by
      have hmul := Subgroup.card_ker_mul_card_range binaryTetToAlt4
      rw [Quaternion.natCard_binaryTetrahedralSubgroup, binaryTetToAlt4_ker,
        card_c2_range c2ToBinaryTet c2ToBinaryTet_inj] at hmul; omega
    exact MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_card_eq _ (by
      rw [hcard, nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide))

@[simp] theorem binaryTetAlt4Extension_inl :
    binaryTetAlt4Extension.inl = c2ToBinaryTet := (rfl)

@[simp] theorem binaryTetAlt4Extension_rightHom :
    binaryTetAlt4Extension.rightHom = binaryTetToAlt4 := (rfl)

/-- The center of `2·T` is `{±1} = c2ToBinaryTet.range`. -/
theorem center_binaryTetrahedralSubgroup :
    Subgroup.center Quaternion.binaryTetrahedralSubgroup = c2ToBinaryTet.range :=
  center_eq_c2Range (qToBinaryTet unitIQ) (qToBinaryTet unitJQ) (coe_qToBinaryTet unitIQ)
    (coe_qToBinaryTet unitJQ) c2ToBinaryTet coe_c2ToBinaryTet_one

/-- The surjective homomorphism `2·O →* Σ₃` via `2·O →* Σ₄ →* Σ₃`. -/
noncomputable def binaryOctToPerm3 :
    Quaternion.binaryOctahedralSubgroup →* Equiv.Perm (Fin 3) :=
  TauCeti.symmetricGroupFourMatchingHom.comp binaryOctToPerm4

/-- The group extension `1 → Q → 2·O → Σ₃ → 1`. -/
noncomputable def binaryOctPerm3Extension :
    GroupExtension (Quaternion.binaryDihedralUnitarySubgroup 2)
      Quaternion.binaryOctahedralSubgroup (Equiv.Perm (Fin 3)) where
  inl := qToBinaryOct
  rightHom := binaryOctToPerm3
  inl_injective := qToBinaryOct_inj
  range_inl_eq_ker_rightHom := by
    have hle : qToBinaryOct.range ≤ binaryOctToPerm3.ker := by
      rintro _ ⟨q, rfl⟩
      rw [binaryOctToPerm3, MonoidHom.mem_ker, MonoidHom.comp_apply,
        ← MonoidHom.mem_ker, TauCeti.ker_symmetricGroupFourMatchingHom]
      exact q_mem_of_gen (binaryOctToPerm4.comp qToBinaryOct)
        ((alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype)
        (by rw [MonoidHom.comp_apply, binaryOctToPerm4_qToBinaryOct_I_J.1, ← coe_kleinI]
            exact Subgroup.mem_map_of_mem _ kleinI.2)
        (by rw [MonoidHom.comp_apply, binaryOctToPerm4_qToBinaryOct_I_J.2, ← coe_kleinJ]
            exact Subgroup.mem_map_of_mem _ kleinJ.2) q
    have hsurj : Function.Surjective binaryOctToPerm3 :=
      TauCeti.symmetricGroupFourMatchingHom_surjective.comp binaryOctToPerm4_surjective
    have hcard : Nat.card binaryOctToPerm3.ker = 8 := by
      have hmul := Subgroup.card_ker_mul_card_range binaryOctToPerm3
      rw [MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, card_perm_fin 3,
        Quaternion.natCard_binaryOctahedralSubgroup, show Nat.factorial 3 = 6 by decide] at hmul
      omega
    exact Subgroup.eq_of_le_of_card_ge hle
      (by rw [Nat.card_congr (Equiv.ofBijective qToBinaryOct.rangeRestrict
          ⟨fun _ _ h ↦ qToBinaryOct_inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩).symm,
        card_binaryDihedralTwo, hcard])
  rightHom_surjective :=
    TauCeti.symmetricGroupFourMatchingHom_surjective.comp binaryOctToPerm4_surjective

@[simp] theorem binaryOctPerm3Extension_inl :
    binaryOctPerm3Extension.inl = qToBinaryOct := (rfl)

@[simp] theorem binaryOctPerm3Extension_rightHom :
    binaryOctPerm3Extension.rightHom = binaryOctToPerm3 := (rfl)

end Papers.arxiv_2002_12813
