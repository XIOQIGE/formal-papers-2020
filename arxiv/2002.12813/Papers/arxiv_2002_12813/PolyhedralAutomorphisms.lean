module

public import Papers.arxiv_2002_12813.PolyhedralQuotients
import Mathlib.Tactic.Group

/-!
# Automorphism Groups of Binary Polyhedral Groups (`Q`, `2·T`, `2·O`)

Formalizes the automorphism group isomorphisms `Aut(Q) ≃* Σ₄`, `Aut(2·T) ≃* Aut(Q) ≃* Σ₄`,
`In(2·O) ≃* Σ₄`, `Aut(2·O) ≃* C₂ × Σ₄`, and the surjective quotient `Aut(2·O) ↠ Σ₃`
(`arXiv:2002.12813v1`, §3.4.3, §4.2.1).

## Main declarations

* `Papers.arxiv_2002_12813.mulAutQEquivPerm4`, `mulAutQEquivPerm4_c3ActionQ_one`,
  `mulAutBinaryTetEquivMulAutQ`, `mulAutBinaryTetEquivPerm4`: `Aut(Q) ≃* Σ₄`,
  `Aut(2·T) ≃* Aut(Q) ≃* Σ₄`, and the `C₃ ⊂ Σ₃ ⊂ Σ₄` cycle `c3ActionQ (ofAdd 1)`.
* `Papers.arxiv_2002_12813.innerAutBinaryOctEquivPerm4`,
  `mulAutBinaryOctEquivC2ProdPerm4`, `mulAutQBinaryOct`: `In(2·O) ≃* Σ₄`, `Aut(2·O) ≃* C₂ × Σ₄`,
  and the embedding `Aut(Q) →* Aut(2·O)`.
* `Papers.arxiv_2002_12813.mulAutBinaryOctToPerm3`, `mulAutBinaryOctToPerm3_surjective`,
  `mulAutBinaryOctToPerm3_mulAutQBinaryOct`, `mulAutBinaryOctToPerm3_c3ActionQ_one`:
  the quotient `Aut(2·O) →* Σ₃` and its image on `Aut(Q)`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2002.12813v1`), §3.4.3
(lines 477–484) and §4.2.1 (lines 557–566).

## Formalization Notes

* §3.4.3 (line 483) & §4.2.1 (lines 559–560): `In(2·O) ≃* Σ₄` (`innerAutBinaryOctEquivPerm4`)
  and `Aut(2·O) ≃* C₂ × Σ₄` (`mulAutBinaryOctEquivC2ProdPerm4`), rather than `A₂₄` and
  `C₂ × (2·T)`.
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

private theorem c3_pow_surj {a : C₃} (ha : a ≠ 1) (b : C₃) : ∃ k : ℕ, a ^ k = b := by
  rcases c3_cases' a with rfl | rfl | rfl
  · exact absurd rfl ha
  · rcases c3_cases' b with rfl | rfl | rfl
    · exact ⟨0, pow_zero _⟩
    · exact ⟨1, pow_one _⟩
    · exact ⟨2, by rw [sq, ← ofAdd_add]; rfl⟩
  · rcases c3_cases' b with rfl | rfl | rfl
    · exact ⟨0, pow_zero _⟩
    · exact ⟨2, by rw [sq, ← ofAdd_add]; rfl⟩
    · exact ⟨1, pow_one _⟩

private theorem q_ext' {a b : Q₂}
    (h : ((a : unitary ℍ[ℝ]) : ℍ[ℝ]) = ((b : unitary ℍ[ℝ]) : ℍ[ℝ])) : a = b :=
  Subtype.ext (Subtype.ext h)

private theorem q_mul_table' :
    unitIQ * unitIQ = negOneQ ∧ unitJQ * unitJQ = negOneQ ∧ unitKQ * unitKQ = negOneQ ∧
      unitIQ * unitJQ = unitKQ ∧ unitJQ * unitIQ = negOneQ * unitKQ ∧
      unitJQ * unitKQ = unitIQ ∧ unitKQ * unitJQ = negOneQ * unitIQ ∧
      unitKQ * unitIQ = unitJQ ∧ unitIQ * unitKQ = negOneQ * unitJQ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact q_ext' (by ext <;> simp [Subgroup.coe_mul, Submonoid.coe_mul, Unitary.coe_neg])

private theorem q_sq_cases' (q : Q₂) : q = 1 ∨ q = negOneQ ∨ q ^ 2 = negOneQ := by
  rcases eq_cases_of_mem_Q q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (q_ext' (by ext <;> simp [sq, Subgroup.coe_mul, Unitary.coe_neg])))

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

private theorem q_mem_of_gen {G : Type*} [Group G] (f : Q₂ →* G) (S : Subgroup G)
    (hI : f unitIQ ∈ S) (hJ : f unitJQ ∈ S) (q : Q₂) : f q ∈ S := by
  have hK : f unitKQ ∈ S := by
    rw [show unitKQ = unitIQ * unitJQ from q_mul_table'.2.2.2.1.symm, map_mul]; exact mul_mem hI hJ
  have hneg : f negOneQ ∈ S := by
    rw [show negOneQ = unitIQ * unitIQ from q_mul_table'.1.symm, map_mul]; exact mul_mem hI hI
  rcases eq_cases_of_mem_Q q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [by simp [one_mem], hneg, hI, by rw [map_mul]; exact mul_mem hneg hI,
    hJ, by rw [map_mul]; exact mul_mem hneg hJ, hK, by rw [map_mul]; exact mul_mem hneg hK]

private noncomputable def zmodHom' {G : Type*} [Group G] {n : ℕ} [NeZero n] (g : G)
    (hg : g ^ n = 1) : Multiplicative (ZMod n) →* G where
  toFun r := g ^ (Multiplicative.toAdd r).val
  map_one' := by simp
  map_mul' a b := by
    have hmod : ∀ k : ℕ, g ^ k = g ^ (k % n) := fun k ↦ by
      conv_lhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hg, one_pow, one_mul]
    rw [toAdd_mul, ZMod.val_add, ← pow_add, ← hmod]

private theorem zmodHom_one' {G : Type*} [Group G] {n : ℕ} [NeZero n] (hn : n ≠ 1) (g : G)
    (hg : g ^ n = 1) : zmodHom' g hg (Multiplicative.ofAdd 1) = g := by
  change g ^ (1 : ZMod n).val = g; rw [ZMod.val_one'' hn, pow_one]

private theorem c2Hom_inj' {G : Type*} [Group G] {g : G} (hg : g ^ 2 = 1) (hne : g ≠ 1) :
    Function.Injective (zmodHom' g hg) := fun a b hab ↦ by
  rcases c2_cases' a with rfl | rfl <;> rcases c2_cases' b with rfl | rfl
  exacts [rfl, absurd ((zmodHom_one' (by decide) g hg).symm.trans (hab.symm.trans (map_one _))) hne,
    absurd ((zmodHom_one' (by decide) g hg).symm.trans (hab.trans (map_one _))) hne, rfl]

private theorem cubic_eq_one_iff' (t : BT₂) :
    Quaternion.binaryTetrahedralCubicHom t = 1 ↔ t.1 ∈ Q₂ := by
  rw [← MonoidHom.mem_ker, Quaternion.ker_binaryTetrahedralCubicHom, Subgroup.mem_subgroupOf]

private noncomputable def omegaTet' : BT₂ :=
  ⟨⟨⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩, (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr
      (by simp [Quaternion.normSq_def']; norm_num)⟩,
    (mem_binaryTetrahedralSubgroup_iff_coords _).mpr
      (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)⟩

private theorem omegaTet_cube' : omegaTet' ^ 3 = 1 := Subtype.ext (Subtype.ext (by
  rw [pow_succ, pow_succ, pow_one, Subgroup.coe_mul, Subgroup.coe_mul, Submonoid.coe_mul,
    Submonoid.coe_mul]; ext <;> simp [omegaTet'] <;> norm_num))

private theorem binaryTetCubicHom_omegaTet_ne_one' :
    Quaternion.binaryTetrahedralCubicHom omegaTet' ≠ 1 := fun h ↦ by
  obtain ⟨⟨a, ha⟩, _⟩ := (mem_lipschitzSubring_real_iff_coords _).mp
    ((mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz _).mp
      ((cubic_eq_one_iff' omegaTet').mp h))
  have hr : (a : ℝ) = -1 / 2 := ha.symm.trans (by simp [omegaTet'])
  exact (by omega : (2 * a : ℤ) ≠ -1) (by exact_mod_cast (by linarith : (2 * (a : ℝ)) = -1))

/-! ### 1. Automorphisms `Aut(Q) ≃* Σ₄` and `Aut(2·T) ≃* Aut(Q) ≃* Σ₄` -/

/-- Canonical isomorphism `Aut(Q) ≃* Σ₄` induced by permuting the four cube body diagonals. -/
noncomputable def mulAutQEquivPerm4 :
    MulAut (Quaternion.binaryDihedralUnitarySubgroup 2) ≃* Equiv.Perm (Fin 4) :=
  MulEquiv.ofBijective mulAutQToPerm4Hom ⟨mulAutQToPerm4Hom_injective, fun σ ↦ by
    obtain ⟨g, hg⟩ := binaryOctPerm4Extension.rightHom_surjective σ
    rw [binaryOctPerm4Extension_rightHom] at hg
    exact ⟨binaryOctConjQHom g, hg ▸ (binaryOctToPerm4_apply g).symm⟩⟩

@[simp] theorem mulAutQEquivPerm4_apply
    (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) :
    mulAutQEquivPerm4 α = mulAutQToPerm4Hom α := (rfl)

/-- Under `mulAutQEquivPerm4 : Aut(Q) ≃* Σ₄`, the `C₃` generator `c3ActionQ (ofAdd 1)` maps to
the 3-cycle `[1, 2, 3].formPerm` fixing `0` (`diagVec 0 = i + j + k`), inside `Σ₃ ⊂ Σ₄`. -/
theorem mulAutQEquivPerm4_c3ActionQ_one :
    mulAutQEquivPerm4 (c3ActionQ (Multiplicative.ofAdd 1)) = [(1 : Fin 4), 2, 3].formPerm :=
  mulAutQToPerm4Hom_c3ActionQ_one

/-- Conjugating `mulAutQEquivPerm4 (c3ActionQ (ofAdd 1)) = [1, 2, 3].formPerm` by `kleinK` sends
it to the section image `sym4Section [0, 1, 2].formPerm⁻¹` inside the `Σ₃` section fixing `3`. -/
theorem mulAutQEquivPerm4_c3ActionQ_one_conj_kleinK :
    ((kleinK : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4))⁻¹ *
        mulAutQEquivPerm4 (c3ActionQ (Multiplicative.ofAdd 1)) *
        ((kleinK : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) =
      sym4Section ([0, 1, 2].formPerm⁻¹) := by
  rw [mulAutQEquivPerm4_c3ActionQ_one, coe_kleinK]
  have h012 : sym4Section [0, 1, 2].formPerm = [(0 : Fin 4), 1, 2].formPerm := by
    have h := DFunLike.congr_fun alt4_sym4_ladder_commutes.2.2 (Multiplicative.ofAdd 1)
    change sym4Splitting (sym3Incl (Multiplicative.ofAdd 1)) =
      ((alt4Splitting (Multiplicative.ofAdd 1) : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4))
      at h
    rw [sym4Splitting_apply, alt4Splitting_apply, sym3Incl_apply, coe_alt4Section, toAdd_ofAdd,
      show (1 : ZMod 3).val = 1 from rfl, pow_one, pow_one] at h
    exact h
  rw [map_inv, h012]
  decide

private theorem binaryTet_decomp_pow {w : BT₂}
    (hw : Quaternion.binaryTetrahedralCubicHom w ≠ 1) (t : BT₂) :
    ∃ (q : Q₂) (k : ℕ), t = qToBinaryTet q * w ^ k := by
  obtain ⟨k, hk⟩ := c3_pow_surj hw (Quaternion.binaryTetrahedralCubicHom t)
  have hq : (t * (w ^ k)⁻¹).1 ∈ Q₂ := (cubic_eq_one_iff' _).mp
    (by rw [map_mul, map_inv, map_pow, hk, mul_inv_cancel])
  refine ⟨⟨(t * (w ^ k)⁻¹).1, hq⟩, k, Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, coe_qToBinaryTet]
  exact (congrArg (fun x : BT₂ ↦ x.1) (inv_mul_cancel_right t (w ^ k))).symm

private theorem mem_Q_iff_pow_four_eq_one (t : BT₂) : t.1 ∈ Q₂ ↔ t ^ 4 = 1 := by
  refine ⟨fun ht ↦ ?_, fun h4 ↦ ?_⟩
  · have hq : (⟨t.1, ht⟩ : Q₂) ^ 4 = 1 := by
      rcases q_sq_cases' ⟨t.1, ht⟩ with h | h | h
      · rw [h, one_pow]
      · rw [h]; exact q_ext' (by ext <;> simp [pow_succ, Subgroup.coe_mul])
      · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h]
        exact q_ext' (by ext <;> simp [sq, Subgroup.coe_mul])
    exact Subtype.ext (congrArg (fun x : Q₂ ↦ x.1) hq)
  · by_contra hnot
    have hc : Quaternion.binaryTetrahedralCubicHom t = 1 := by
      calc Quaternion.binaryTetrahedralCubicHom t
          = Quaternion.binaryTetrahedralCubicHom t *
              (Quaternion.binaryTetrahedralCubicHom t) ^ 3 := by rw [c3_cube, mul_one]
        _ = Quaternion.binaryTetrahedralCubicHom (t ^ 4) := by rw [← pow_succ', map_pow]
        _ = 1 := by rw [h4, map_one]
    exact hnot ((cubic_eq_one_iff' t).mp hc)

private noncomputable def mulAutQToSubgroup (S : Subgroup (unitary ℍ[ℝ]))
    (hS : ∀ α {u}, u ∈ S → mulAutQToUnitary α u ∈ S) : MulAut Q₂ →* MulAut S where
  toFun α :=
    { toFun := fun x ↦ ⟨mulAutQToUnitary α x.1, hS α x.2⟩
      invFun := fun x ↦ ⟨mulAutQToUnitary α⁻¹ x.1, hS α⁻¹ x.2⟩
      left_inv := fun x ↦ Subtype.ext (by
        change mulAutQToUnitary α⁻¹ (mulAutQToUnitary α x.1) = x.1
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun x ↦ Subtype.ext (by
        change mulAutQToUnitary α (mulAutQToUnitary α⁻¹ x.1) = x.1
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a.1 b.1) }
  map_one' := DFunLike.ext _ _ fun _ ↦ Subtype.ext (by simp)
  map_mul' _ _ := DFunLike.ext _ _ fun _ ↦ Subtype.ext (by simp [map_mul])

private noncomputable def restrictMulAut {G : Type*} [Group G] {A B : Subgroup G} (f : A →* B)
    (hf : ∀ a : A, (f a).1 = a.1) (hchar : ∀ (α : MulAut B) (a : A), (α (f a)).1 ∈ A) :
    MulAut B →* MulAut A where
  toFun α :=
    { toFun := fun a ↦ ⟨(α (f a)).1, hchar α a⟩
      invFun := fun a ↦ ⟨(α⁻¹ (f a)).1, hchar α⁻¹ a⟩
      left_inv := fun a ↦ Subtype.ext (by
        have hfa : f ⟨(α (f a)).1, hchar α a⟩ = α (f a) := Subtype.ext (hf _)
        change (α⁻¹ (f ⟨(α (f a)).1, hchar α a⟩)).1 = a.1
        rw [hfa, ← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply, hf])
      right_inv := fun a ↦ Subtype.ext (by
        have hfa : f ⟨(α⁻¹ (f a)).1, hchar α⁻¹ a⟩ = α⁻¹ (f a) := Subtype.ext (hf _)
        change (α (f ⟨(α⁻¹ (f a)).1, hchar α⁻¹ a⟩)).1 = a.1
        rw [hfa, ← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply, hf])
      map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul, map_mul]) }
  map_one' := DFunLike.ext _ _ fun a ↦ Subtype.ext (hf a)
  map_mul' α β := DFunLike.ext _ _ fun a ↦ Subtype.ext (by
    have hfa : f ⟨(β (f a)).1, hchar β a⟩ = β (f a) := Subtype.ext (hf _)
    change ((α * β) (f a)).1 = (α (f ⟨(β (f a)).1, hchar β a⟩)).1
    rw [hfa]; rfl)

private theorem conj_fix_comm_of_fix_normal {G : Type*} [Group G] {A B : Subgroup G} (f : A →* B)
    (hf : ∀ a : A, (f a).1 = a.1) (α : MulAut B) (x : B) (hfix : ∀ a : A, α (f a) = f a)
    (hnorm : ∀ a : A, (x⁻¹ * f a * x).1 ∈ A) (a : A) :
    (α x * x⁻¹) * f a = f a * (α x * x⁻¹) := by
  have hx : x⁻¹ * f a * x = f ⟨(x⁻¹ * f a * x).1, hnorm a⟩ :=
    Subtype.ext (hf ⟨(x⁻¹ * f a * x).1, hnorm a⟩).symm
  have h1 : α (x⁻¹ * f a * x) = x⁻¹ * f a * x := by rw [hx, hfix ⟨_, hnorm a⟩]
  have hconj : α x * (x⁻¹ * f a * x) * (α x)⁻¹ = f a := by
    rw [← h1, ← map_inv, ← map_mul, ← map_mul,
      show x * (x⁻¹ * f a * x) * x⁻¹ = f a by group, hfix a]
  calc (α x * x⁻¹) * f a
      = (α x * (x⁻¹ * f a * x) * (α x)⁻¹) * (α x * x⁻¹) := by group
    _ = f a * (α x * x⁻¹) := by rw [hconj]

private noncomputable def restrictBinaryTetToQ : MulAut BT₂ →* MulAut Q₂ :=
  restrictMulAut qToBinaryTet coe_qToBinaryTet
    fun β q ↦ (mem_Q_iff_pow_four_eq_one _).mpr <| by
      have hq4 : (qToBinaryTet q) ^ 4 = 1 :=
        (mem_Q_iff_pow_four_eq_one _).mp ((coe_qToBinaryTet q).symm ▸ q.2)
      exact Subtype.ext (congrArg (fun x : BT₂ ↦ x.1)
        (show β (qToBinaryTet q) ^ 4 = 1 by rw [← map_pow, hq4, map_one]))

private theorem restrictBinaryTetToQ_injective : Function.Injective restrictBinaryTetToQ := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro β hβ
  have hQ : ∀ q : Q₂, β (qToBinaryTet q) = qToBinaryTet q := fun q ↦ Subtype.ext <|
    (congrArg (fun x : Q₂ ↦ x.1) (DFunLike.congr_fun hβ q)).trans (coe_qToBinaryTet q).symm
  have hnorm : ∀ q : Q₂, (omegaTet'⁻¹ * qToBinaryTet q * omegaTet').1 ∈ Q₂ := fun q ↦
    (cubic_eq_one_iff' (omegaTet'⁻¹ * qToBinaryTet q * omegaTet')).mp (by
      rw [map_mul, map_mul, map_inv,
        (cubic_eq_one_iff' (qToBinaryTet q)).mpr ((coe_qToBinaryTet q).symm ▸ q.2),
        mul_one, inv_mul_cancel])
  have hcommQ := conj_fix_comm_of_fix_normal qToBinaryTet coe_qToBinaryTet β omegaTet' hQ hnorm
  have hω : β omegaTet' = omegaTet' := by
    rcases (unitary_comm_IQ_JQ_iff (β omegaTet' * omegaTet'⁻¹).1).mp
      ⟨by simpa [Subgroup.coe_mul, coe_qToBinaryTet, coe_unitIQ] using
          congrArg (fun x : BT₂ ↦ (x.1 : ℍ[ℝ])) (hcommQ unitIQ),
       by simpa [Subgroup.coe_mul, coe_qToBinaryTet, coe_unitJQ] using
          congrArg (fun x : BT₂ ↦ (x.1 : ℍ[ℝ])) (hcommQ unitJQ)⟩ with h1 | hneg
    · exact eq_of_mul_inv_eq_one (Subtype.ext h1)
    · exfalso; let c := c2ToBinaryTet (Multiplicative.ofAdd 1)
      have hbw : β omegaTet' = c * omegaTet' := by
        have h1 : β omegaTet' * omegaTet'⁻¹ = c :=
          Subtype.ext (hneg.trans coe_c2ToBinaryTet_one.symm)
        calc β omegaTet' = (β omegaTet' * omegaTet'⁻¹) * omegaTet' := by group
          _ = c * omegaTet' := by rw [h1]
      have hcomm : Commute c omegaTet' :=
        Subtype.ext (Subtype.ext (by simp [c, Subgroup.coe_mul, coe_c2ToBinaryTet_one]))
      have hc2 : c ^ 2 = 1 := Subtype.ext (Subtype.ext (by simp [c, sq, coe_c2ToBinaryTet_one]))
      have h3 : (c * omegaTet') ^ 3 = c := by
        rw [hcomm.mul_pow, omegaTet_cube', mul_one, show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hc2,
          one_mul]
      rw [← hbw, ← map_pow, omegaTet_cube', map_one] at h3
      exact sub_ne_one_of_neg1' coe_c2ToBinaryTet_one h3.symm
  refine DFunLike.ext _ _ fun t ↦ ?_
  obtain ⟨q, k, ht⟩ := binaryTet_decomp_pow binaryTetCubicHom_omegaTet_ne_one' t
  calc β t = β (qToBinaryTet q * omegaTet' ^ k) := by rw [ht]
    _ = qToBinaryTet q * omegaTet' ^ k := by rw [map_mul, map_pow, hQ, hω]
    _ = t := ht.symm

/-- Canonical isomorphism `Aut(2·T) ≃* Aut(Q)` given by restricting automorphisms to the
characteristic subgroup `Q ⊂ 2·T`. -/
noncomputable def mulAutBinaryTetEquivMulAutQ :
    MulAut Quaternion.binaryTetrahedralSubgroup ≃*
      MulAut (Quaternion.binaryDihedralUnitarySubgroup 2) :=
  MulEquiv.ofBijective restrictBinaryTetToQ ⟨restrictBinaryTetToQ_injective, fun α ↦ by
    have hq : ∀ q : Q₂, ((restrictBinaryTetToQ (mulAutQToSubgroup BT₂
        (fun γ _ h ↦ mulAutQToUnitary_mem_binaryTet γ h) α) q : Q₂) : unitary ℍ[ℝ]) =
        mulAutQToUnitary α q.1 := fun q ↦ by
      have hr : ((restrictBinaryTetToQ (mulAutQToSubgroup BT₂
          (fun γ _ h ↦ mulAutQToUnitary_mem_binaryTet γ h) α) q : Q₂) : unitary ℍ[ℝ]) =
          mulAutQToUnitary α (qToBinaryTet q).1 := rfl
      rw [hr, coe_qToBinaryTet]
    refine ⟨mulAutQToSubgroup BT₂ (fun γ _ h ↦ mulAutQToUnitary_mem_binaryTet γ h) α,
      DFunLike.ext _ _ fun q ↦ q_ext' ?_⟩
    rw [congrArg (fun x : unitary ℍ[ℝ] ↦ (x : ℍ[ℝ])) (hq q), coe_mulAutQToUnitary,
      mulAutQToAlgEquiv_coe_Q]⟩

/-- Canonical isomorphism `Aut(2·T) ≃* Σ₄` via `Aut(2·T) ≃* Aut(Q) ≃* Σ₄`. -/
noncomputable def mulAutBinaryTetEquivPerm4 :
    MulAut Quaternion.binaryTetrahedralSubgroup ≃* Equiv.Perm (Fin 4) :=
  mulAutBinaryTetEquivMulAutQ.trans mulAutQEquivPerm4

/-! ### 2. Inner and full automorphisms of `2·O`: `In(2·O) ≃* Σ₄` and `Aut(2·O) ≃* C₂ × Σ₄` -/

/-- Canonical isomorphism `In(2·O) ≃* Σ₄` induced by the central quotient `2·O ⧸ {±1} ≃* Σ₄`. -/
noncomputable def innerAutBinaryOctEquivPerm4 :
    MulAut.innerAut Quaternion.binaryOctahedralSubgroup ≃* Equiv.Perm (Fin 4) :=
  (MulAut.quotientCenterMulEquivInnerAut _).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq
      (center_binaryOctahedralSubgroup.trans
        (congrArg MonoidHom.range binaryOctPerm4Extension_inl.symm))).trans
      binaryOctPerm4Extension.quotientRangeInlEquivRight)

@[simp] theorem innerAutBinaryOctEquivPerm4_conj (g : Quaternion.binaryOctahedralSubgroup) :
    innerAutBinaryOctEquivPerm4 ⟨MulAut.conj g, MulAut.mem_innerAut_iff.mpr ⟨g, rfl⟩⟩ =
      binaryOctToPerm4 g := by
  have hmk : (MulAut.quotientCenterMulEquivInnerAut
      Quaternion.binaryOctahedralSubgroup).symm
      ⟨MulAut.conj g, MulAut.mem_innerAut_iff.mpr ⟨g, rfl⟩⟩ = QuotientGroup.mk g :=
    (MulAut.quotientCenterMulEquivInnerAut _).injective <| Subtype.ext <| by
      rw [MulEquiv.apply_symm_apply, MulAut.quotientCenterMulEquivInnerAut_mk]
  rw [innerAutBinaryOctEquivPerm4, MulEquiv.trans_apply, MulEquiv.trans_apply, hmk,
    QuotientGroup.quotientMulEquivOfEq_mk, groupExtension_quotientRangeInlEquivRight_mk,
    binaryOctPerm4Extension_rightHom]

private theorem mulAutBinaryOct_mem_binaryTet (α : MulAut BO₂) {g : BO₂} (hg : g.1 ∈ BT₂) :
    (α g).1 ∈ BT₂ := by
  let signα : BT₂ →* C₂ :=
    Quaternion.binaryOctahedralSignHom.comp (α.toMonoidHom.comp binaryTetToBinaryOct)
  have hcube : ∀ t : BT₂, t ^ 3 = 1 → t ∈ signα.ker := fun t ht ↦ by
    have hc3 : signα t ^ 3 = 1 := by rw [← map_pow, ht, map_one]
    rcases c2_cases' (signα t) with h1 | h1
    exacts [h1, absurd (h1 ▸ hc3) (by decide)]
  have hωker := hcube omegaTet' omegaTet_cube'
  have hconj_ker : ∀ u v : Q₂, (u.1 : ℍ[ℝ]) * (omegaTet'.1 : ℍ[ℝ]) * star (u.1 : ℍ[ℝ]) =
      (v.1 : ℍ[ℝ]) * (omegaTet'.1 : ℍ[ℝ]) → qToBinaryTet v ∈ signα.ker := fun u v huv ↦ by
    have heq : qToBinaryTet v = MulAut.conj (qToBinaryTet u) omegaTet' * omegaTet'⁻¹ :=
      eq_mul_inv_of_mul_eq (Subtype.ext (Subtype.ext (by
        simpa [Subgroup.coe_mul, Subgroup.coe_inv, Submonoid.coe_mul, ← Unitary.star_eq_inv,
          Unitary.coe_star] using huv.symm)))
    rw [heq]
    exact mul_mem (hcube _ (by rw [← map_pow, omegaTet_cube', map_one])) (inv_mem hωker)
  have hJker := hconj_ker unitIQ unitJQ (by ext <;> simp [omegaTet'] <;> norm_num)
  have hKker := hconj_ker unitJQ unitKQ (by ext <;> simp [omegaTet'] <;> norm_num)
  have hIker : qToBinaryTet unitIQ ∈ signα.ker := by
    rw [show unitIQ = unitJQ * unitKQ from q_mul_table'.2.2.2.2.2.1.symm, map_mul]
    exact mul_mem hJker hKker
  obtain ⟨q, k, hqk⟩ := binaryTet_decomp_pow binaryTetCubicHom_omegaTet_ne_one' ⟨g.1, hg⟩
  have hmem : (⟨g.1, hg⟩ : BT₂) ∈ signα.ker := by
    rw [hqk]; exact mul_mem (q_mem_of_gen qToBinaryTet signα.ker hIker hJker q) (pow_mem hωker k)
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply] at hmem
  have hbg : binaryTetToBinaryOct ⟨g.1, hg⟩ = g := Subtype.ext (coe_binaryTetToBinaryOct ⟨g.1, hg⟩)
  have hk : α g ∈ Quaternion.binaryOctahedralSignHom.ker := by
    rw [MonoidHom.mem_ker, ← hbg]; exact hmem
  rwa [Quaternion.ker_binaryOctahedralSignHom, Subgroup.mem_subgroupOf] at hk

private noncomputable def restrictBinaryOctToTet : MulAut BO₂ →* MulAut BT₂ :=
  restrictMulAut binaryTetToBinaryOct coe_binaryTetToBinaryOct
    fun α t ↦ mulAutBinaryOct_mem_binaryTet α ((coe_binaryTetToBinaryOct t).symm ▸ t.2)

private theorem mulAutBinaryOct_sign (α : MulAut BO₂) (g : BO₂) :
    Quaternion.binaryOctahedralSignHom (α g) = Quaternion.binaryOctahedralSignHom g := by
  by_cases hg : g.1 ∈ BT₂
  · rw [Quaternion.binaryOctahedralSignHom_apply_of_mem (mulAutBinaryOct_mem_binaryTet α hg),
      Quaternion.binaryOctahedralSignHom_apply_of_mem hg]
  · have hnot : (α g).1 ∉ BT₂ := fun hmem ↦ hg <| by
      have := mulAutBinaryOct_mem_binaryTet α⁻¹ hmem
      rwa [← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply] at this
    rw [Quaternion.binaryOctahedralSignHom_apply_of_notMem hnot,
      Quaternion.binaryOctahedralSignHom_apply_of_notMem hg]

private theorem signTwistAut_involutive (g : BO₂) :
    c2ToBinaryOct (Quaternion.binaryOctahedralSignHom
        (c2ToBinaryOct (Quaternion.binaryOctahedralSignHom g) * g)) *
      (c2ToBinaryOct (Quaternion.binaryOctahedralSignHom g) * g) = g := by
  have hc1 : ∀ c : C₂, Quaternion.binaryOctahedralSignHom (c2ToBinaryOct c) = 1 := fun c ↦ by
    rcases c2_cases' c with rfl | rfl
    · rw [map_one, map_one]
    · rw [Quaternion.binaryOctahedralSignHom_apply_of_mem
        (by rw [coe_c2ToBinaryOct_one]; exact Quaternion.neg_one_mem_binaryTetrahedralSubgroup)]
      rfl
  have hsq : ∀ c : C₂, c * c = 1 := fun c ↦ by
    rcases c2_cases' c with rfl | rfl <;> [exact mul_one _; (rw [← ofAdd_add]; rfl)]
  rw [map_mul, hc1, one_mul, ← mul_assoc, ← map_mul, hsq, map_one, one_mul]

private noncomputable def signTwistAut : MulAut BO₂ where
  toFun g := c2ToBinaryOct (Quaternion.binaryOctahedralSignHom g) * g
  invFun g := c2ToBinaryOct (Quaternion.binaryOctahedralSignHom g) * g
  left_inv := signTwistAut_involutive
  right_inv := signTwistAut_involutive
  map_mul' a b := by
    have hb : c2ToBinaryOct (Quaternion.binaryOctahedralSignHom b) ∈ Subgroup.center BO₂ := by
      rw [center_binaryOctahedralSubgroup]; exact ⟨_, rfl⟩
    rw [map_mul, map_mul, mul_assoc (c2ToBinaryOct _), ← mul_assoc (c2ToBinaryOct _) a,
      (Subgroup.mem_center_iff.mp hb a).symm, mul_assoc, ← mul_assoc]

private theorem signTwistAut_props :
    signTwistAut ^ 2 = 1 ∧ signTwistAut ≠ 1 ∧ restrictBinaryOctToTet signTwistAut = 1 := by
  refine ⟨DFunLike.ext _ _ signTwistAut_involutive, fun h ↦ ?_,
    DFunLike.ext _ _ fun t ↦ Subtype.ext ?_⟩
  · let og : BO₂ :=
      ⟨Quaternion.octahedralGen, Quaternion.octahedralGen_mem_binaryOctahedralSubgroup⟩
    have h1 := DFunLike.congr_fun h og
    change c2ToBinaryOct (Quaternion.binaryOctahedralSignHom og) * og = og at h1
    rw [Quaternion.binaryOctahedralSignHom_apply_of_notMem
      Quaternion.octahedralGen_notMem_binaryTetrahedralSubgroup] at h1
    exact sub_ne_one_of_neg1' coe_c2ToBinaryOct_one
      (mul_right_cancel (h1.trans (one_mul og).symm))
  · have ht : (restrictBinaryOctToTet signTwistAut t).1 =
        (c2ToBinaryOct (Quaternion.binaryOctahedralSignHom (binaryTetToBinaryOct t)) *
          binaryTetToBinaryOct t).1 := rfl
    rw [ht, Quaternion.binaryOctahedralSignHom_apply_of_mem
      ((coe_binaryTetToBinaryOct t).symm ▸ t.2)]
    change (c2ToBinaryOct 1 * binaryTetToBinaryOct t).1 = t.1
    rw [map_one, one_mul]; exact coe_binaryTetToBinaryOct t

private noncomputable def signTwistHom : C₂ →* MulAut BO₂ :=
  zmodHom' signTwistAut signTwistAut_props.1

private theorem mulAutBinaryOct_fix_tet_eq (α : MulAut BO₂)
    (hα : restrictBinaryOctToTet α = 1) : α = 1 ∨ α = signTwistAut := by
  have hT : ∀ t : BT₂, α (binaryTetToBinaryOct t) = binaryTetToBinaryOct t := fun t ↦
    Subtype.ext <| (congrArg (fun x : BT₂ ↦ x.1)
      (DFunLike.congr_fun hα t)).trans (coe_binaryTetToBinaryOct t).symm
  let og : BO₂ := ⟨Quaternion.octahedralGen, Quaternion.octahedralGen_mem_binaryOctahedralSubgroup⟩
  have hQ : ∀ u : Q₂, (α og * og⁻¹) * qToBinaryOct u = qToBinaryOct u * (α og * og⁻¹) :=
    fun u ↦ by
      have hqu : qToBinaryOct u = binaryTetToBinaryOct (qToBinaryTet u) :=
        Subtype.ext (by simp [coe_qToBinaryOct])
      rw [hqu]
      exact conj_fix_comm_of_fix_normal binaryTetToBinaryOct coe_binaryTetToBinaryOct
        α og hT (fun t ↦ by
          have hm : og⁻¹ * binaryTetToBinaryOct t * og ∈
              Quaternion.binaryOctahedralSignHom.ker := by
            rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv,
              Quaternion.binaryOctahedralSignHom_apply_of_mem
                (q := binaryTetToBinaryOct t) ((coe_binaryTetToBinaryOct t).symm ▸ t.2)]
            change _ * 1 * _ = 1; rw [mul_one, inv_mul_cancel]
          rwa [Quaternion.ker_binaryOctahedralSignHom, Subgroup.mem_subgroupOf] at hm)
        (qToBinaryTet u)
  have heq_of_gen : ∀ τ : MulAut BO₂,
      (∀ t : BT₂, α (binaryTetToBinaryOct t) = τ (binaryTetToBinaryOct t)) →
      α og = τ og → α = τ := fun τ hT' hog' ↦ DFunLike.ext _ _ fun g ↦ by
    rcases Quaternion.mem_binaryOctahedralSubgroup_iff.mp g.2 with hTm | hSm
    · rw [show g = binaryTetToBinaryOct ⟨g.1, hTm⟩ from
        Subtype.ext (coe_binaryTetToBinaryOct ⟨g.1, hTm⟩).symm]
      exact hT' ⟨g.1, hTm⟩
    · have hg : g = binaryTetToBinaryOct ⟨g.1 * Quaternion.octahedralGen⁻¹, hSm⟩ * og :=
        Subtype.ext (by simp [og, mul_assoc])
      conv_lhs => rw [hg, map_mul, hT', hog']
      rw [← map_mul, ← hg]
  rcases (unitary_comm_IQ_JQ_iff (α og * og⁻¹).1).mp
    ⟨by simpa [Subgroup.coe_mul, coe_qToBinaryOct, coe_unitIQ] using
        congrArg (fun x : BO₂ ↦ (x.1 : ℍ[ℝ])) (hQ unitIQ),
     by simpa [Subgroup.coe_mul, coe_qToBinaryOct, coe_unitJQ] using
        congrArg (fun x : BO₂ ↦ (x.1 : ℍ[ℝ])) (hQ unitJQ)⟩ with h1 | hneg
  · exact Or.inl (heq_of_gen 1 (fun t ↦ by simpa using hT t)
      (eq_of_mul_inv_eq_one (Subtype.ext h1)))
  · refine Or.inr (heq_of_gen signTwistAut (fun t ↦ ?_) ?_)
    · rw [hT]; change _ = c2ToBinaryOct (Quaternion.binaryOctahedralSignHom
        (binaryTetToBinaryOct t)) * binaryTetToBinaryOct t
      rw [Quaternion.binaryOctahedralSignHom_apply_of_mem ((coe_binaryTetToBinaryOct t).symm ▸ t.2)]
      change _ = c2ToBinaryOct 1 * _; rw [map_one, one_mul]
    · change α og = c2ToBinaryOct (Quaternion.binaryOctahedralSignHom og) * og
      rw [Quaternion.binaryOctahedralSignHom_apply_of_notMem
        Quaternion.octahedralGen_notMem_binaryTetrahedralSubgroup]
      have h' : α og * og⁻¹ = c2ToBinaryOct (Multiplicative.ofAdd 1) :=
        Subtype.ext (hneg.trans coe_c2ToBinaryOct_one.symm)
      rw [← h', inv_mul_cancel_right]

private noncomputable def secTetToOct : MulAut BT₂ →* MulAut BO₂ :=
  (mulAutQToSubgroup BO₂ (fun α _ h ↦ mulAutQToUnitary_mem_binaryOct α h)).comp
    mulAutBinaryTetEquivMulAutQ.toMonoidHom

private theorem restrictBinaryOctToTet_sec (β : MulAut BT₂) :
    restrictBinaryOctToTet (secTetToOct β) = β := by
  refine restrictBinaryTetToQ_injective (DFunLike.ext _ _ fun q ↦ q_ext' ?_)
  have h1 : ((restrictBinaryTetToQ (restrictBinaryOctToTet (secTetToOct β)) q : unitary ℍ[ℝ]) :
      ℍ[ℝ]) = ((mulAutQToUnitary (mulAutBinaryTetEquivMulAutQ β) q.1 : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
    have h0 : ((restrictBinaryTetToQ (restrictBinaryOctToTet (secTetToOct β)) q : Q₂) :
        unitary ℍ[ℝ]) = mulAutQToUnitary (mulAutBinaryTetEquivMulAutQ β)
        (binaryTetToBinaryOct (qToBinaryTet q)).1 := rfl
    rw [congrArg (fun x : unitary ℍ[ℝ] ↦ (x : ℍ[ℝ])) h0, coe_binaryTetToBinaryOct, coe_qToBinaryTet]
  rw [h1, coe_mulAutQToUnitary, mulAutQToAlgEquiv_coe_Q]; rfl

private theorem signTwistAut_comm_sec (c : C₂) (β : MulAut BT₂) :
    signTwistHom c * secTetToOct β = secTetToOct β * signTwistHom c := by
  rcases c2_cases' c with rfl | rfl
  · simp
  · rw [signTwistHom, zmodHom_one' (by decide)]; refine DFunLike.ext _ _ fun g ↦ ?_
    have hc : secTetToOct β (c2ToBinaryOct (Quaternion.binaryOctahedralSignHom g)) =
        c2ToBinaryOct (Quaternion.binaryOctahedralSignHom g) := by
      rcases c2_cases' (Quaternion.binaryOctahedralSignHom g) with hd | hd
      · rw [hd]; simp
      · rw [hd]; exact Subtype.ext (Subtype.ext (by
          change (mulAutQToUnitary (mulAutBinaryTetEquivMulAutQ β)
            (c2ToBinaryOct (Multiplicative.ofAdd 1)).1 : ℍ[ℝ]) =
            ((c2ToBinaryOct (Multiplicative.ofAdd 1)).1 : ℍ[ℝ])
          rw [coe_mulAutQToUnitary, coe_c2ToBinaryOct_one, neg1_coe', map_neg, map_one]))
    change c2ToBinaryOct (Quaternion.binaryOctahedralSignHom (secTetToOct β g)) * secTetToOct β g =
      secTetToOct β (c2ToBinaryOct (Quaternion.binaryOctahedralSignHom g) * g)
    rw [mulAutBinaryOct_sign, map_mul, hc]

private noncomputable def c2ProdPerm4ToAut : C₂ × Equiv.Perm (Fin 4) →* MulAut BO₂ where
  toFun p := signTwistHom p.1 * secTetToOct (mulAutBinaryTetEquivPerm4.symm p.2)
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]
    congr 1; rw [← mul_assoc, signTwistAut_comm_sec, mul_assoc]

/-- Canonical isomorphism `Aut(2·O) ≃* C₂ × Σ₄`, decomposing `Aut(2·O)` into the central
sign-twist involution and the conjugation action of `Aut(2·T) ≃* Σ₄`. -/
noncomputable def mulAutBinaryOctEquivC2ProdPerm4 :
    MulAut Quaternion.binaryOctahedralSubgroup ≃*
      Multiplicative (ZMod 2) × Equiv.Perm (Fin 4) := by
  refine (MulEquiv.ofBijective c2ProdPerm4ToAut ⟨?_, ?_⟩).symm
  · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; rintro ⟨c, σ⟩ hcs
    have hcz : restrictBinaryOctToTet (signTwistHom c) = 1 := by
      rcases c2_cases' c with rfl | rfl <;>
        [exact map_one _; rw [signTwistHom, zmodHom_one' (by decide), signTwistAut_props.2.2]]
    have h1 : mulAutBinaryTetEquivPerm4.symm σ = 1 := by
      have hres := congrArg restrictBinaryOctToTet hcs
      change restrictBinaryOctToTet (signTwistHom c *
        secTetToOct (mulAutBinaryTetEquivPerm4.symm σ)) = restrictBinaryOctToTet 1 at hres
      rwa [map_mul, map_one, hcz, one_mul, restrictBinaryOctToTet_sec] at hres
    obtain rfl : σ = 1 := mulAutBinaryTetEquivPerm4.symm.injective (h1.trans (map_one _).symm)
    have h2 : signTwistHom c = 1 := by simpa [c2ProdPerm4ToAut] using hcs
    obtain rfl : c = 1 :=
      c2Hom_inj' signTwistAut_props.1 signTwistAut_props.2.1 (h2.trans (map_one _).symm)
    rfl
  · intro α; let σ := mulAutBinaryTetEquivPerm4 (restrictBinaryOctToTet α)
    let γ : MulAut BO₂ := α * (secTetToOct (mulAutBinaryTetEquivPerm4.symm σ))⁻¹
    have hγ : restrictBinaryOctToTet γ = 1 := by
      dsimp only [γ, σ]
      rw [map_mul, map_inv, MulEquiv.symm_apply_apply, restrictBinaryOctToTet_sec, mul_inv_cancel]
    rcases mulAutBinaryOct_fix_tet_eq γ hγ with h1 | htw
    · refine ⟨(1, σ), ?_⟩
      change signTwistHom 1 * secTetToOct (mulAutBinaryTetEquivPerm4.symm σ) = α
      rw [map_one, one_mul]; exact (mul_inv_eq_one.mp h1).symm
    · refine ⟨(Multiplicative.ofAdd 1, σ), ?_⟩
      change signTwistHom (Multiplicative.ofAdd 1) *
        secTetToOct (mulAutBinaryTetEquivPerm4.symm σ) = α
      rw [signTwistHom, zmodHom_one' (by decide), ← htw]; dsimp only [γ]; group

/-- Restriction of `mulAutQToUnitary` to automorphisms of `2·O` (`binaryOctahedralSubgroup`). -/
noncomputable def mulAutQBinaryOct :
    MulAut (Quaternion.binaryDihedralUnitarySubgroup 2) →*
      MulAut Quaternion.binaryOctahedralSubgroup :=
  mulAutQToSubgroup Quaternion.binaryOctahedralSubgroup
    fun α _ h ↦ mulAutQToUnitary_mem_binaryOct α h

@[simp] theorem coe_mulAutQBinaryOct
    (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (q : Quaternion.binaryOctahedralSubgroup) :
    (mulAutQBinaryOct α q : unitary ℍ[ℝ]) = mulAutQToUnitary α q.1 := (rfl)

/-- Under `Aut(2·O) ≃* C₂ × Σ₄`, the `Aut(Q)`-action `mulAutQBinaryOct α` has trivial central
twist and permutation component `mulAutQEquivPerm4 α`. -/
theorem mulAutBinaryOctEquivC2ProdPerm4_mulAutQBinaryOct
    (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) :
    mulAutBinaryOctEquivC2ProdPerm4 (mulAutQBinaryOct α) = (1, mulAutQEquivPerm4 α) := by
  apply mulAutBinaryOctEquivC2ProdPerm4.symm.injective
  rw [MulEquiv.symm_apply_apply]
  change mulAutQBinaryOct α = c2ProdPerm4ToAut (1, mulAutQEquivPerm4 α)
  simp only [c2ProdPerm4ToAut, MonoidHom.coe_mk, OneHom.coe_mk, map_one, one_mul]
  change mulAutQBinaryOct α =
    mulAutQBinaryOct (mulAutBinaryTetEquivMulAutQ
      (mulAutBinaryTetEquivPerm4.symm (mulAutQEquivPerm4 α)))
  rw [show mulAutBinaryTetEquivPerm4.symm (mulAutQEquivPerm4 α) =
      mulAutBinaryTetEquivMulAutQ.symm α from
    mulAutBinaryTetEquivPerm4.injective (by simp [mulAutBinaryTetEquivPerm4]),
    MulEquiv.apply_symm_apply]

/-- Canonical surjective homomorphism `Aut(2·O) →* Σ₃` factoring through `Aut(2·O) ≃* C₂ × Σ₄`
and the matching quotient `Σ₄ →* Σ₃`. -/
noncomputable def mulAutBinaryOctToPerm3 :
    MulAut Quaternion.binaryOctahedralSubgroup →* Equiv.Perm (Fin 3) :=
  (TauCeti.symmetricGroupFourMatchingHom.comp (MonoidHom.snd _ _)).comp
    mulAutBinaryOctEquivC2ProdPerm4.toMonoidHom

/-- The quotient homomorphism `mulAutBinaryOctToPerm3 : Aut(2·O) →* Σ₃` is surjective. -/
theorem mulAutBinaryOctToPerm3_surjective : Function.Surjective mulAutBinaryOctToPerm3 := by
  intro τ; obtain ⟨σ, hσ⟩ := TauCeti.symmetricGroupFourMatchingHom_surjective τ
  exact ⟨mulAutBinaryOctEquivC2ProdPerm4.symm (1, σ), by simp [mulAutBinaryOctToPerm3, hσ]⟩

/-- Compatibility between `Aut(Q) →* Aut(2·O) →* Σ₃` and `Aut(Q) ≃* Σ₄ →* Σ₃`. -/
theorem mulAutBinaryOctToPerm3_mulAutQBinaryOct
    (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) :
    mulAutBinaryOctToPerm3 (mulAutQBinaryOct α) =
      TauCeti.symmetricGroupFourMatchingHom (mulAutQEquivPerm4 α) := by
  rw [mulAutBinaryOctToPerm3, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, mulAutBinaryOctEquivC2ProdPerm4_mulAutQBinaryOct]
  rfl

/-- Under the quotient `mulAutBinaryOctToPerm3 : Aut(2·O) →* Σ₃`, the `C₃` generator
`c3ActionQ (ofAdd 1)` maps to the 3-cycle `[0, 1, 2].formPerm⁻¹` (`(0 2 1)`). -/
theorem mulAutBinaryOctToPerm3_c3ActionQ_one :
    mulAutBinaryOctToPerm3 (mulAutQBinaryOct (c3ActionQ (Multiplicative.ofAdd 1))) =
      [(0 : Fin 3), 1, 2].formPerm⁻¹ := by
  rw [mulAutBinaryOctToPerm3_mulAutQBinaryOct, mulAutQEquivPerm4_c3ActionQ_one]
  refine Equiv.ext fun m ↦ ?_
  fin_cases m
  · apply TauCeti.symmetricGroupFourMatching_injective
    rw [TauCeti.symmetricGroupFourMatching_symmetricGroupFourMatchingHom_apply]
    change [(1 : Fin 4), 2, 3].formPerm * TauCeti.symmetricGroupFourMatching 0 *
        [(1 : Fin 4), 2, 3].formPerm⁻¹ =
      TauCeti.symmetricGroupFourMatching ([(0 : Fin 3), 1, 2].formPerm⁻¹ 0)
    rw [TauCeti.symmetricGroupFourMatching_zero,
      show ([(0 : Fin 3), 1, 2].formPerm⁻¹) 0 = 2 from by decide,
      TauCeti.symmetricGroupFourMatching_two]
    decide
  · apply TauCeti.symmetricGroupFourMatching_injective
    rw [TauCeti.symmetricGroupFourMatching_symmetricGroupFourMatchingHom_apply]
    change [(1 : Fin 4), 2, 3].formPerm * TauCeti.symmetricGroupFourMatching 1 *
        [(1 : Fin 4), 2, 3].formPerm⁻¹ =
      TauCeti.symmetricGroupFourMatching ([(0 : Fin 3), 1, 2].formPerm⁻¹ 1)
    rw [TauCeti.symmetricGroupFourMatching_one,
      show ([(0 : Fin 3), 1, 2].formPerm⁻¹) 1 = 0 from by decide,
      TauCeti.symmetricGroupFourMatching_zero]
    decide
  · apply TauCeti.symmetricGroupFourMatching_injective
    rw [TauCeti.symmetricGroupFourMatching_symmetricGroupFourMatchingHom_apply]
    change [(1 : Fin 4), 2, 3].formPerm * TauCeti.symmetricGroupFourMatching 2 *
        [(1 : Fin 4), 2, 3].formPerm⁻¹ =
      TauCeti.symmetricGroupFourMatching ([(0 : Fin 3), 1, 2].formPerm⁻¹ 2)
    rw [TauCeti.symmetricGroupFourMatching_two,
      show ([(0 : Fin 3), 1, 2].formPerm⁻¹) 2 = 1 from by decide,
      TauCeti.symmetricGroupFourMatching_one]
    decide

end Papers.arxiv_2002_12813
