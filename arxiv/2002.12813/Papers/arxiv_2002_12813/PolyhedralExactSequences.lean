module

public import Papers.arxiv_2002_12813.SpecialOctahedralAndLambda
import Mathlib.Tactic.Group

/-!
# Polyhedral Exact Sequences for `Q`, `2·T`, and `2·O`

Formalizes `In(Q) ≃* V`, the non-split short exact sequence `1 → C₂ → Q → V → 1`, the `MulAut Q`
exercise identity `(I σ²)² = J σ`, the split short exact sequence `1 → Q → 2·T → C₃ → 1` with
`Q ⋊ C₃ ≃* 2·T`, the index-`2` short exact sequence `1 → 2·T → 2·O → C₂ → 1`, and the canonical
inclusions `C₂ →* 2·O`, `C₂ →* 2·T`, and `Q →* 2·O` (`arXiv:2002.12813v1`, §3.3, §3.4.1).

## Main declarations

* `Papers.arxiv_2002_12813.card_kleinFour`, `card_binaryDihedralTwo`, `c2ToQ`, `qToKleinFour`,
  `qExtension`, `not_exists_splitting_q`, `innerAutQEquivKleinFour`, `mulAutQ_exercise_mul`:
  `|V| = 4`, `|Q| = 8`, `In(Q) ≃* V`, `1 → C₂ → Q → V → 1` (non-split), and `(I σ²)² = J σ` in
  `MulAut Q`.
* `Papers.arxiv_2002_12813.qToBinaryTet`, `binaryTetSection`, `binaryTetExtension`,
  `binaryTetSplitting`, `binaryTetEquivSemidirectProduct`: `1 → Q → 2·T → C₃ → 1` and
  `Q ⋊ C₃ ≃* 2·T`.
* `Papers.arxiv_2002_12813.c2ToBinaryOct`, `c2ToBinaryTet`, `binaryTetToBinaryOct`,
  `binaryOctSignExtension`, `qToBinaryOct`: central `C₂` inclusions, `Q →* 2·O`, and
  `1 → 2·T → 2·O → C₂ → 1`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2002.12813v1`), §3.3 (lines 371–401)
and §3.4.1 (lines 420–466).

## Formalization Notes

None (the quotient exact sequences `1 → C₂ → 2·O → Σ₄ → 1`, `1 → C₂ → 2·T → A₄ → 1`, and
`1 → Q → 2·O → Σ₃ → 1` are formalized in `Papers.arxiv_2002_12813.PolyhedralQuotients`).
-/

public section

namespace Papers.arxiv_2002_12813

open scoped Quaternion

local notation "Q₂" => Quaternion.binaryDihedralUnitarySubgroup 2
local notation "BT₂" => Quaternion.binaryTetrahedralSubgroup
local notation "BO₂" => Quaternion.binaryOctahedralSubgroup
local notation "C₂" => Multiplicative (ZMod 2)
local notation "C₃" => Multiplicative (ZMod 3)
local notation "V₄" => alternatingGroup.kleinFour (Fin 4)

/-! ### 1. Cardinalities, `In(Q) ≃* V`, `1 → C₂ → Q → V → 1`, and Exercise 3.3(iii) -/

/-- The Klein four-group `V ⊂ A₄` has cardinality `4`. -/
theorem card_kleinFour : Nat.card (alternatingGroup.kleinFour (Fin 4)) = 4 :=
  alternatingGroup.kleinFour_card_of_card_eq_four (by simp)

/-- The Lipschitz unit quaternion group `Q = binaryDihedralUnitarySubgroup 2` has order `8`. -/
theorem card_binaryDihedralTwo : Nat.card (Quaternion.binaryDihedralUnitarySubgroup 2) = 8 :=
  Quaternion.natCard_binaryDihedralUnitarySubgroup 2

private theorem neg1_coe : ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := by
  rw [Unitary.coe_neg, OneMemClass.coe_one]

private theorem sub_ne_one_of_neg1 {S : Subgroup (unitary ℍ[ℝ])} {x : S}
    (hx : (x : unitary ℍ[ℝ]) = -1) : x ≠ 1 := fun h ↦ by
  have hc := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re)
    (hx.symm.trans (congrArg Subtype.val h))
  simp [neg1_coe] at hc; linarith

private theorem c2_cases (c : C₂) : c = 1 ∨ c = Multiplicative.ofAdd 1 := by
  rcases Multiplicative.ofAdd.surjective c with ⟨z, rfl⟩
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem c3_cases (r : C₃) :
    r = 1 ∨ r = Multiplicative.ofAdd 1 ∨ r = Multiplicative.ofAdd 2 := by
  rcases Multiplicative.ofAdd.surjective r with ⟨z, rfl⟩
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private theorem q_ext {a b : Q₂}
    (h : ((a : unitary ℍ[ℝ]) : ℍ[ℝ]) = ((b : unitary ℍ[ℝ]) : ℍ[ℝ])) : a = b :=
  Subtype.ext (Subtype.ext h)

private theorem q_mul_table :
    unitIQ * unitIQ = negOneQ ∧ unitJQ * unitJQ = negOneQ ∧ unitKQ * unitKQ = negOneQ ∧
      unitIQ * unitJQ = unitKQ ∧ unitJQ * unitIQ = negOneQ * unitKQ ∧
      unitJQ * unitKQ = unitIQ ∧ unitKQ * unitJQ = negOneQ * unitIQ ∧
      unitKQ * unitIQ = unitJQ ∧ unitIQ * unitKQ = negOneQ * unitJQ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact q_ext (by ext <;> simp [Subgroup.coe_mul, Submonoid.coe_mul, Unitary.coe_neg])

private theorem q_sq_cases (q : Q₂) : q = 1 ∨ q = negOneQ ∨ q ^ 2 = negOneQ := by
  rcases eq_cases_of_mem_Q q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (q_ext (by ext <;> simp [sq, Subgroup.coe_mul, Unitary.coe_neg])))

private noncomputable def zmodHom {G : Type*} [Group G] {n : ℕ} [NeZero n] (g : G)
    (hg : g ^ n = 1) : Multiplicative (ZMod n) →* G where
  toFun r := g ^ (Multiplicative.toAdd r).val
  map_one' := by simp
  map_mul' a b := by
    have hmod : ∀ k : ℕ, g ^ k = g ^ (k % n) := fun k ↦ by
      conv_lhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hg, one_pow, one_mul]
    rw [toAdd_mul, ZMod.val_add, ← pow_add, ← hmod]

private theorem zmodHom_one {G : Type*} [Group G] {n : ℕ} [NeZero n] (hn : n ≠ 1) (g : G)
    (hg : g ^ n = 1) : zmodHom g hg (Multiplicative.ofAdd 1) = g := by
  change g ^ (1 : ZMod n).val = g; rw [ZMod.val_one'' hn, pow_one]

private theorem c2Hom_inj {G : Type*} [Group G] {g : G} (hg : g ^ 2 = 1) (hne : g ≠ 1) :
    Function.Injective (zmodHom g hg) := fun a b hab ↦ by
  rcases c2_cases a with rfl | rfl <;> rcases c2_cases b with rfl | rfl
  exacts [rfl, absurd ((zmodHom_one (by decide) g hg).symm.trans (hab.symm.trans (map_one _))) hne,
    absurd ((zmodHom_one (by decide) g hg).symm.trans (hab.trans (map_one _))) hne, rfl]

/-- The inclusion `C₂ →* Q` sending the generator `ofAdd 1` to `-1 ∈ Q`. -/
noncomputable def c2ToQ : Multiplicative (ZMod 2) →* Quaternion.binaryDihedralUnitarySubgroup 2 :=
  zmodHom negOneQ (q_ext (by ext <;> simp [sq, Subgroup.coe_mul]))

@[simp] theorem c2ToQ_ofAdd_one : c2ToQ (Multiplicative.ofAdd 1) = negOneQ :=
  zmodHom_one (by decide) negOneQ _

private noncomputable def qToK4Fun (q : Q₂) : V₄ := by
  classical exact if (q.1 : ℍ[ℝ]).re ≠ 0 then 1 else if (q.1 : ℍ[ℝ]).imI ≠ 0 then kleinI
    else if (q.1 : ℍ[ℝ]).imJ ≠ 0 then kleinJ else kleinK

private theorem qToK4Fun_vals :
    qToK4Fun 1 = 1 ∧ qToK4Fun negOneQ = 1 ∧ qToK4Fun unitIQ = kleinI ∧
      qToK4Fun unitJQ = kleinJ ∧ qToK4Fun unitKQ = kleinK := by
  classical refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [qToK4Fun, neg1_coe]

private theorem qToK4Fun_neg (x : Q₂) : qToK4Fun (negOneQ * x) = qToK4Fun x := by
  classical
  have hx : ((negOneQ * x).1 : ℍ[ℝ]) = -(x.1 : ℍ[ℝ]) := by
    rw [Subgroup.coe_mul, Submonoid.coe_mul, coe_negOneQ, neg1_coe, neg_one_mul]
  simp only [qToK4Fun, hx, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
    QuaternionAlgebra.imJ_neg, ne_eq, neg_eq_zero]

/-- The canonical quotient homomorphism `Q →* V` sending `±1 ↦ 1`, `±i ↦ I`, `±j ↦ J`, `±k ↦ K`.
-/
noncomputable def qToKleinFour :
    Quaternion.binaryDihedralUnitarySubgroup 2 →* alternatingGroup.kleinFour (Fin 4) where
  toFun := qToK4Fun
  map_one' := qToK4Fun_vals.1
  map_mul' p q := by
    have hcomm : ∀ x : Q₂, x * negOneQ = negOneQ * x :=
      fun x ↦ q_ext (by ext <;> simp [Subgroup.coe_mul, Unitary.coe_neg])
    have hmul_neg : ∀ a b : Q₂, qToK4Fun (a * (negOneQ * b)) = qToK4Fun (a * b) :=
      fun a b ↦ by rw [← mul_assoc, hcomm a, mul_assoc, qToK4Fun_neg]
    have hks : kleinI * kleinI = 1 ∧ kleinJ * kleinJ = 1 ∧ kleinK * kleinK = 1 :=
      ⟨by rw [← sq, kleinI_sq], by rw [← sq, kleinJ_sq], by rw [← sq, kleinK_sq]⟩
    have hdec : ∀ r : Q₂, ∃ b : Q₂,
        (b = 1 ∨ b = unitIQ ∨ b = unitJQ ∨ b = unitKQ) ∧ (r = b ∨ r = negOneQ * b) := fun r ↦ by
      rcases eq_cases_of_mem_Q r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨1, Or.inl rfl, Or.inl rfl⟩, ⟨1, Or.inl rfl, Or.inr (mul_one _).symm⟩,
        ⟨unitIQ, Or.inr (Or.inl rfl), Or.inl rfl⟩, ⟨unitIQ, Or.inr (Or.inl rfl), Or.inr rfl⟩,
        ⟨unitJQ, Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl⟩,
        ⟨unitJQ, Or.inr (Or.inr (Or.inl rfl)), Or.inr rfl⟩,
        ⟨unitKQ, Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩,
        ⟨unitKQ, Or.inr (Or.inr (Or.inr rfl)), Or.inr rfl⟩]
    obtain ⟨a, ha, hp⟩ := hdec p; obtain ⟨b, hb, hq⟩ := hdec q
    suffices h : qToK4Fun (a * b) = qToK4Fun a * qToK4Fun b by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      exacts [h, by rwa [hmul_neg, qToK4Fun_neg b],
        by rwa [mul_assoc, qToK4Fun_neg, qToK4Fun_neg a],
        by rwa [mul_assoc, qToK4Fun_neg, hmul_neg, qToK4Fun_neg a, qToK4Fun_neg b]]
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [q_mul_table, qToK4Fun_vals, qToK4Fun_neg, hks]

@[simp] theorem qToKleinFour_negOneQ : qToKleinFour negOneQ = 1 := qToK4Fun_vals.2.1
@[simp] theorem qToKleinFour_unitIQ : qToKleinFour unitIQ = kleinI := qToK4Fun_vals.2.2.1
@[simp] theorem qToKleinFour_unitJQ : qToKleinFour unitJQ = kleinJ := qToK4Fun_vals.2.2.2.1
@[simp] theorem qToKleinFour_unitKQ : qToKleinFour unitKQ = kleinK := qToK4Fun_vals.2.2.2.2

private theorem kleinFour_ne_one {v : V₄} (h : v = kleinI ∨ v = kleinJ ∨ v = kleinK) : v ≠ 1 :=
  fun hv ↦ by
    have hp := congrArg (fun x : V₄ ↦ ((x : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4))) hv
    rcases h with rfl | rfl | rfl <;>
      simp only [Subgroup.coe_one, coe_kleinI, coe_kleinJ, coe_kleinK] at hp <;>
      exact absurd hp (by decide)

/-- The group extension `1 → C₂ → Q → V → 1`. -/
noncomputable def qExtension :
    GroupExtension (Multiplicative (ZMod 2)) (Quaternion.binaryDihedralUnitarySubgroup 2)
      (alternatingGroup.kleinFour (Fin 4)) where
  inl := c2ToQ
  rightHom := qToKleinFour
  inl_injective := c2Hom_inj _ (sub_ne_one_of_neg1 coe_negOneQ)
  range_inl_eq_ker_rightHom := by
    ext q; simp only [MonoidHom.mem_range, MonoidHom.mem_ker]; refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨c, rfl⟩; rcases c2_cases c with rfl | rfl <;> simp
    · rcases eq_cases_of_mem_Q q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨1, map_one _⟩, ⟨Multiplicative.ofAdd 1, c2ToQ_ofAdd_one⟩,
        absurd (by simpa [qToKleinFour_negOneQ] using hq) (kleinFour_ne_one (by simp)),
        absurd (by simpa [qToKleinFour_negOneQ] using hq) (kleinFour_ne_one (by simp)),
        absurd (by simpa [qToKleinFour_negOneQ] using hq) (kleinFour_ne_one (by simp)),
        absurd (by simpa [qToKleinFour_negOneQ] using hq) (kleinFour_ne_one (by simp)),
        absurd (by simpa [qToKleinFour_negOneQ] using hq) (kleinFour_ne_one (by simp)),
        absurd (by simpa [qToKleinFour_negOneQ] using hq) (kleinFour_ne_one (by simp))]
  rightHom_surjective v := by
    rcases eq_one_or_kleinI_or_kleinJ_or_kleinK v with rfl | rfl | rfl | rfl
    exacts [⟨1, map_one _⟩, ⟨unitIQ, qToKleinFour_unitIQ⟩, ⟨unitJQ, qToKleinFour_unitJQ⟩,
      ⟨unitKQ, qToKleinFour_unitKQ⟩]

@[simp] theorem qExtension_inl : qExtension.inl = c2ToQ := (rfl)
@[simp] theorem qExtension_rightHom : qExtension.rightHom = qToKleinFour := (rfl)

/-- The short exact sequence `1 → C₂ → Q → V → 1` does not split. -/
theorem not_exists_splitting_q : IsEmpty qExtension.Splitting := ⟨fun ρ ↦ by
  have hsq : (ρ kleinI) ^ 2 = 1 := by rw [← map_pow, kleinI_sq, map_one]
  rcases q_sq_cases (ρ kleinI) with h | h | h
  exacts [kleinFour_ne_one (Or.inl rfl) (by simpa [h] using (ρ.rightHom_splitting kleinI).symm),
    kleinFour_ne_one (Or.inl rfl) (by simpa [h] using (ρ.rightHom_splitting kleinI).symm),
    sub_ne_one_of_neg1 coe_negOneQ (h.symm.trans hsq)]⟩

private theorem center_Q_eq_c2 : Subgroup.center Q₂ = c2ToQ.range := by
  ext q
  rw [Subgroup.mem_center_iff, MonoidHom.mem_range]
  refine ⟨fun hq ↦ ?_, ?_⟩
  · have h1 := congrArg (fun x : Q₂ ↦ (x.1 : ℍ[ℝ]).imJ) (hq unitIQ)
    have h2 := congrArg (fun x : Q₂ ↦ (x.1 : ℍ[ℝ]).imK) (hq unitIQ)
    have h3 := congrArg (fun x : Q₂ ↦ (x.1 : ℍ[ℝ]).imK) (hq unitJQ)
    rcases eq_cases_of_mem_Q q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Multiplicative.ofAdd 1, c2ToQ_ofAdd_one⟩
    all_goals
      simp [Subgroup.coe_mul, Unitary.coe_neg] at h1 h2 h3; linarith
  · rintro ⟨c, rfl⟩ g
    rcases c2_cases c with rfl | rfl
    · simp
    · exact q_ext (by simp [Subgroup.coe_mul])

/-- Canonical isomorphism `In(Q) ≃* V` sending `MulAut.conj unitIQ ↦ kleinI`,
`MulAut.conj unitJQ ↦ kleinJ`, and `MulAut.conj unitKQ ↦ kleinK`. -/
noncomputable def innerAutQEquivKleinFour :
    MulAut.innerAut (Quaternion.binaryDihedralUnitarySubgroup 2) ≃*
      alternatingGroup.kleinFour (Fin 4) :=
  (MulAut.quotientCenterMulEquivInnerAut _).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq
      (center_Q_eq_c2.trans (congrArg MonoidHom.range qExtension_inl.symm))).trans
      qExtension.quotientRangeInlEquivRight)

@[simp] theorem innerAutQEquivKleinFour_conj (q : Quaternion.binaryDihedralUnitarySubgroup 2) :
    innerAutQEquivKleinFour ⟨MulAut.conj q, MulAut.mem_innerAut_iff.mpr ⟨q, rfl⟩⟩ =
      qToKleinFour q := by
  have hmk : (MulAut.quotientCenterMulEquivInnerAut
      (Quaternion.binaryDihedralUnitarySubgroup 2)).symm
      ⟨MulAut.conj q, MulAut.mem_innerAut_iff.mpr ⟨q, rfl⟩⟩ = QuotientGroup.mk q :=
    (MulAut.quotientCenterMulEquivInnerAut _).injective <| Subtype.ext <| by
      rw [MulEquiv.apply_symm_apply, MulAut.quotientCenterMulEquivInnerAut_mk]
  rw [innerAutQEquivKleinFour, MulEquiv.trans_apply, MulEquiv.trans_apply, hmk,
    QuotientGroup.quotientMulEquivOfEq_mk, groupExtension_quotientRangeInlEquivRight_mk]
  rfl

theorem innerAutQEquivKleinFour_conj_unitIQ :
    innerAutQEquivKleinFour ⟨MulAut.conj unitIQ, MulAut.mem_innerAut_iff.mpr ⟨unitIQ, rfl⟩⟩ =
      kleinI := by rw [innerAutQEquivKleinFour_conj, qToKleinFour_unitIQ]

theorem innerAutQEquivKleinFour_conj_unitJQ :
    innerAutQEquivKleinFour ⟨MulAut.conj unitJQ, MulAut.mem_innerAut_iff.mpr ⟨unitJQ, rfl⟩⟩ =
      kleinJ := by rw [innerAutQEquivKleinFour_conj, qToKleinFour_unitJQ]

theorem innerAutQEquivKleinFour_conj_unitKQ :
    innerAutQEquivKleinFour ⟨MulAut.conj unitKQ, MulAut.mem_innerAut_iff.mpr ⟨unitKQ, rfl⟩⟩ =
      kleinK := by rw [innerAutQEquivKleinFour_conj, qToKleinFour_unitKQ]

/-- Identity inside `MulAut Q`: `(I σ²)² = J σ`, where `I = MulAut.conj unitIQ`,
`J = MulAut.conj unitJQ`, and `σ = c3ActionQ (ofAdd 1)`. -/
theorem mulAutQ_exercise_mul :
    (MulAut.conj unitIQ * c3ActionQ (Multiplicative.ofAdd 2)) ^ 2 =
      MulAut.conj unitJQ * c3ActionQ (Multiplicative.ofAdd 1) := by
  have hconj : ∀ (u q : Q₂), ((MulAut.conj u q : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      (u.1 : ℍ[ℝ]) * (q.1 : ℍ[ℝ]) * star (u.1 : ℍ[ℝ]) := fun u q ↦ by
    rw [MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  have hI : ∀ q : Q₂, ((MulAut.conj unitIQ q : unitary ℍ[ℝ]) : ℍ[ℝ]) = conjIHom (q.1 : ℍ[ℝ]) :=
    fun q ↦ by rw [hconj]; ext <;> simp [conjIHom_apply]
  have hJ : ∀ q : Q₂, ((MulAut.conj unitJQ q : unitary ℍ[ℝ]) : ℍ[ℝ]) = conjJHom (q.1 : ℍ[ℝ]) :=
    fun q ↦ by rw [hconj]; ext <;> simp [conjJHom_apply]
  refine DFunLike.ext _ _ fun q ↦ q_ext ?_
  rw [sq, show c3ActionQ (Multiplicative.ofAdd 2) =
      c3ActionQ (Multiplicative.ofAdd 1) * c3ActionQ (Multiplicative.ofAdd 1) by
      rw [← map_mul, ← ofAdd_add]; rfl]
  simp only [MulAut.mul_apply, hI, hJ, coe_c3ActionQ_one]; exact conjI_sigmaIJK_sq_sq (q.1 : ℍ[ℝ])

/-! ### 2. Binary tetrahedral split sequence `1 → Q → 2·T → C₃ → 1` -/

/-- The subgroup inclusion `Q →* 2·T`. -/
noncomputable def qToBinaryTet :
    Quaternion.binaryDihedralUnitarySubgroup 2 →* Quaternion.binaryTetrahedralSubgroup :=
  Subgroup.inclusion Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup

@[simp] theorem coe_qToBinaryTet (q : Quaternion.binaryDihedralUnitarySubgroup 2) :
    (qToBinaryTet q : unitary ℍ[ℝ]) = q.1 := (rfl)

private theorem cubic_eq_one_iff (t : BT₂) :
    Quaternion.binaryTetrahedralCubicHom t = 1 ↔ t.1 ∈ Q₂ := by
  rw [← MonoidHom.mem_ker, Quaternion.ker_binaryTetrahedralCubicHom, Subgroup.mem_subgroupOf]

private noncomputable def omegaTet : BT₂ :=
  ⟨⟨⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩, (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr
      (by simp [Quaternion.normSq_def']; norm_num)⟩,
    (mem_binaryTetrahedralSubgroup_iff_coords _).mpr
      (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)⟩

private theorem omegaTet_cube : omegaTet ^ 3 = 1 := Subtype.ext (Subtype.ext (by
  rw [pow_succ, pow_succ, pow_one, Subgroup.coe_mul, Subgroup.coe_mul, Submonoid.coe_mul,
    Submonoid.coe_mul]; ext <;> simp [omegaTet] <;> norm_num))

private theorem binaryTetCubicHom_omegaTet_ne_one :
    Quaternion.binaryTetrahedralCubicHom omegaTet ≠ 1 := fun h ↦ by
  obtain ⟨⟨a, ha⟩, _⟩ := (mem_lipschitzSubring_real_iff_coords _).mp
    ((mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz _).mp ((cubic_eq_one_iff omegaTet).mp h))
  have hr : (a : ℝ) = -1 / 2 := ha.symm.trans (by simp [omegaTet])
  exact (by omega : (2 * a : ℤ) ≠ -1) (by exact_mod_cast (by linarith : (2 * (a : ℝ)) = -1))

private noncomputable def binaryTetSectionGen : BT₂ := by
  classical exact if Quaternion.binaryTetrahedralCubicHom omegaTet = Multiplicative.ofAdd 1
    then omegaTet else omegaTet ^ 2

private theorem binaryTetSectionGen_cube : binaryTetSectionGen ^ 3 = 1 := by
  classical dsimp only [binaryTetSectionGen]; split_ifs <;>
    [exact omegaTet_cube; rw [← pow_mul, mul_comm, pow_mul, omegaTet_cube, one_pow]]

/-- An explicit order-3 splitting homomorphism `C₃ →* 2·T` of `binaryTetrahedralCubicHom`. -/
noncomputable def binaryTetSection :
    Multiplicative (ZMod 3) →* Quaternion.binaryTetrahedralSubgroup :=
  zmodHom binaryTetSectionGen binaryTetSectionGen_cube

/-- The group extension `1 → Q → 2·T → C₃ → 1`. -/
noncomputable def binaryTetExtension :
    GroupExtension (Quaternion.binaryDihedralUnitarySubgroup 2)
      Quaternion.binaryTetrahedralSubgroup (Multiplicative (ZMod 3)) where
  inl := qToBinaryTet
  rightHom := Quaternion.binaryTetrahedralCubicHom
  inl_injective := Subgroup.inclusion_injective _
  range_inl_eq_ker_rightHom := by
    ext x
    exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ (cubic_eq_one_iff (qToBinaryTet q)).mpr q.2,
      fun hx ↦ ⟨⟨x.1, (cubic_eq_one_iff x).mp hx⟩, rfl⟩⟩
  rightHom_surjective := Quaternion.binaryTetrahedralCubicHom_surjective

@[simp] theorem binaryTetExtension_inl : binaryTetExtension.inl = qToBinaryTet := (rfl)
@[simp] theorem binaryTetExtension_rightHom :
    binaryTetExtension.rightHom = Quaternion.binaryTetrahedralCubicHom := (rfl)

/-- The splitting homomorphism `binaryTetSection : C₃ →* 2·T` as a `GroupExtension.Splitting` of
`binaryTetExtension`. -/
noncomputable def binaryTetSplitting : binaryTetExtension.Splitting where
  toMonoidHom := binaryTetSection
  rightInverse_rightHom r := by
    have hgen : Quaternion.binaryTetrahedralCubicHom binaryTetSectionGen =
        Multiplicative.ofAdd 1 := by
      classical dsimp only [binaryTetSectionGen]
      rcases c3_cases (Quaternion.binaryTetrahedralCubicHom omegaTet) with h | h | h
      · exact absurd h binaryTetCubicHom_omegaTet_ne_one
      · split_ifs with h1 <;> [exact h1; exact absurd h h1]
      · split_ifs with h1 <;>
          [exact absurd (h.symm.trans h1) (by decide); (rw [map_pow, h, sq, ← ofAdd_add]; rfl)]
    have h1 : Quaternion.binaryTetrahedralCubicHom (binaryTetSection (Multiplicative.ofAdd 1)) =
        Multiplicative.ofAdd 1 := by rw [binaryTetSection, zmodHom_one (by decide), hgen]
    change Quaternion.binaryTetrahedralCubicHom (binaryTetSection r) = r
    rcases c3_cases r with rfl | rfl | rfl
    · rw [map_one, map_one]
    · exact h1
    · rw [show Multiplicative.ofAdd (2 : ZMod 3) =
          Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 by rw [← ofAdd_add]; rfl,
        map_mul, map_mul, h1]

@[simp] theorem binaryTetSplitting_apply (r : Multiplicative (ZMod 3)) :
    binaryTetSplitting r = binaryTetSection r := (rfl)

/-- The semidirect product isomorphism `Q ⋊ C₃ ≃* 2·T`. -/
noncomputable def binaryTetEquivSemidirectProduct :
    Quaternion.binaryDihedralUnitarySubgroup 2 ⋊[binaryTetSplitting.conjAct]
      Multiplicative (ZMod 3) ≃* Quaternion.binaryTetrahedralSubgroup :=
  binaryTetSplitting.semidirectProductMulEquiv

/-! ### 3. Central `C₂` inclusions and index-`2` sequence `1 → 2·T → 2·O → C₂ → 1` -/

/-- The central `C₂` inclusion `C₂ →* 2·O` sending `ofAdd 1` to `-1 ∈ 2·O`. -/
noncomputable def c2ToBinaryOct : Multiplicative (ZMod 2) →* Quaternion.binaryOctahedralSubgroup :=
  zmodHom ⟨-1, Quaternion.neg_one_mem_binaryOctahedralSubgroup⟩
    (Subtype.ext (Subtype.ext (by simp [sq])))

/-- The central `C₂` inclusion `C₂ →* 2·T` sending `ofAdd 1` to `-1 ∈ 2·T`. -/
noncomputable def c2ToBinaryTet :
    Multiplicative (ZMod 2) →* Quaternion.binaryTetrahedralSubgroup :=
  zmodHom ⟨-1, Quaternion.neg_one_mem_binaryTetrahedralSubgroup⟩
    (Subtype.ext (Subtype.ext (by simp [sq])))

@[simp] theorem coe_c2ToBinaryOct_one :
    (c2ToBinaryOct (Multiplicative.ofAdd 1) : unitary ℍ[ℝ]) = -1 := by
  rw [c2ToBinaryOct, zmodHom_one (by decide)]

@[simp] theorem coe_c2ToBinaryTet_one :
    (c2ToBinaryTet (Multiplicative.ofAdd 1) : unitary ℍ[ℝ]) = -1 := by
  rw [c2ToBinaryTet, zmodHom_one (by decide)]

/-- The subgroup inclusion `2·T →* 2·O`. -/
noncomputable def binaryTetToBinaryOct :
    Quaternion.binaryTetrahedralSubgroup →* Quaternion.binaryOctahedralSubgroup :=
  Subgroup.inclusion Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup

@[simp] theorem coe_binaryTetToBinaryOct (g : Quaternion.binaryTetrahedralSubgroup) :
    (binaryTetToBinaryOct g : unitary ℍ[ℝ]) = g.1 := (rfl)

/-- The index-2 group extension `1 → 2·T → 2·O → C₂ → 1`. -/
noncomputable def binaryOctSignExtension :
    GroupExtension Quaternion.binaryTetrahedralSubgroup Quaternion.binaryOctahedralSubgroup
      (Multiplicative (ZMod 2)) where
  inl := binaryTetToBinaryOct
  rightHom := Quaternion.binaryOctahedralSignHom
  inl_injective := Subgroup.inclusion_injective _
  range_inl_eq_ker_rightHom := by
    rw [Quaternion.ker_binaryOctahedralSignHom]; ext g
    simp only [MonoidHom.mem_range, Subgroup.mem_subgroupOf]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.2, fun hg ↦ ⟨⟨g.1, hg⟩, Subtype.ext rfl⟩⟩
  rightHom_surjective := Quaternion.binaryOctahedralSignHom_surjective

@[simp] theorem binaryOctSignExtension_inl : binaryOctSignExtension.inl = binaryTetToBinaryOct :=
  (rfl)

@[simp] theorem binaryOctSignExtension_rightHom :
    binaryOctSignExtension.rightHom = Quaternion.binaryOctahedralSignHom :=
  (rfl)

/-- The subgroup inclusion `Q →* 2·O`. -/
noncomputable def qToBinaryOct :
    Quaternion.binaryDihedralUnitarySubgroup 2 →* Quaternion.binaryOctahedralSubgroup :=
  binaryTetToBinaryOct.comp qToBinaryTet

@[simp] theorem coe_qToBinaryOct (q : Quaternion.binaryDihedralUnitarySubgroup 2) :
    (qToBinaryOct q : unitary ℍ[ℝ]) = q.1 := (rfl)

end Papers.arxiv_2002_12813
