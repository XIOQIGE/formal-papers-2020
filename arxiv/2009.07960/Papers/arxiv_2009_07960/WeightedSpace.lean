module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Avitabile, J. L. Davis, K. C. A.
   Wedgwood, "Bump attractors and waves in networks of leaky integrate-and-fire neurons",
   arXiv:2009.07960 (v2), https://arxiv.org/abs/2009.07960. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Exponentially Weighted Banach Space `C_η(ℝ, X)`

This module defines the two-sided exponentially weighted Banach space `C_η(ℝ, X)`
(`ExpWeightedMap η X`) of continuous curves `γ : ℝ → X` equipped with the weighted supremum norm
`‖γ‖ = sup_{x ∈ ℝ} e^{-η |x|} ‖γ x‖`, matching Section 3.1 (`da-jd-kw-SIREV.tex:948-956`) of
Avitabile, Davis, and Wedgwood (`arXiv:2009.07960v2`).

## Main declarations

- `MemExpWeighted`: predicate that `γ : ℝ → X` is continuous with bounded `e^{-η |x|} ‖γ x‖`.
- `ExpWeightedMap`, `ExpWeightedMap.mkOfBound`: bundled Banach space `C_η(ℝ, X)` with real and
  complex normed-space structures (`NormedSpace 𝕜`) and completeness (`CompleteSpace`) via the
  linear isometric equivalence `ExpWeightedMap.toWeightedBCF` onto `ℝ →ᵇ X`.
-/

public section

namespace Papers.arxiv_2009_07960

open Filter Set
open scoped BoundedContinuousFunction

section MemExpWeighted

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Predicate that `γ : ℝ → X` is continuous and satisfies `sup_{x ∈ ℝ} e^{-η |x|} ‖γ x‖ < ∞`. -/
@[expose]
def MemExpWeighted (η : ℝ) (γ : ℝ → X) : Prop :=
  Continuous γ ∧ ∃ C : ℝ, ∀ t : ℝ, Real.exp (-η * |t|) * ‖γ t‖ ≤ C

lemma memExpWeighted_def (η : ℝ) (γ : ℝ → X) :
    MemExpWeighted η γ = (Continuous γ ∧ ∃ C : ℝ, ∀ t : ℝ, Real.exp (-η * |t|) * ‖γ t‖ ≤ C) :=
  rfl

lemma memExpWeighted_zero (η : ℝ) : MemExpWeighted η (0 : ℝ → X) :=
  ⟨continuous_const, 0, fun t ↦ by simp⟩

lemma MemExpWeighted.add {η : ℝ} {γ₁ γ₂ : ℝ → X}
    (h₁ : MemExpWeighted η γ₁) (h₂ : MemExpWeighted η γ₂) : MemExpWeighted η (γ₁ + γ₂) := by
  obtain ⟨C₁, hC₁⟩ := h₁.2
  obtain ⟨C₂, hC₂⟩ := h₂.2
  refine ⟨h₁.1.add h₂.1, C₁ + C₂, fun t ↦ ?_⟩
  calc Real.exp (-η * |t|) * ‖(γ₁ + γ₂) t‖
      ≤ Real.exp (-η * |t|) * (‖γ₁ t‖ + ‖γ₂ t‖) := by gcongr; exact norm_add_le _ _
    _ = Real.exp (-η * |t|) * ‖γ₁ t‖ + Real.exp (-η * |t|) * ‖γ₂ t‖ := mul_add _ _ _
    _ ≤ C₁ + C₂ := add_le_add (hC₁ t) (hC₂ t)

lemma MemExpWeighted.neg {η : ℝ} {γ : ℝ → X} (h : MemExpWeighted η γ) :
    MemExpWeighted η (-γ) :=
  let ⟨C, hC⟩ := h.2
  ⟨h.1.neg, C, fun t ↦ by simpa using hC t⟩

lemma MemExpWeighted.sub {η : ℝ} {γ₁ γ₂ : ℝ → X}
    (h₁ : MemExpWeighted η γ₁) (h₂ : MemExpWeighted η γ₂) : MemExpWeighted η (γ₁ - γ₂) :=
  sub_eq_add_neg γ₁ γ₂ ▸ h₁.add h₂.neg

lemma MemExpWeighted.nsmul {η : ℝ} (n : ℕ) {γ : ℝ → X}
    (h : MemExpWeighted η γ) : MemExpWeighted η (n • γ) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨continuous_const.smul h.1, n * C, fun t ↦ ?_⟩
  calc Real.exp (-η * |t|) * ‖(n • γ) t‖
      ≤ Real.exp (-η * |t|) * (n * ‖γ t‖) := by gcongr; rw [Pi.smul_apply]; exact norm_nsmul_le
    _ = n * (Real.exp (-η * |t|) * ‖γ t‖) := by ring
    _ ≤ n * C := by gcongr; exact hC t

lemma MemExpWeighted.zsmul {η : ℝ} (z : ℤ) {γ : ℝ → X}
    (h : MemExpWeighted η γ) : MemExpWeighted η (z • γ) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨continuous_const.smul h.1, ‖z‖ * C, fun t ↦ ?_⟩
  calc Real.exp (-η * |t|) * ‖(z • γ) t‖
      ≤ Real.exp (-η * |t|) * (‖z‖ * ‖γ t‖) := by
        gcongr; rw [Pi.smul_apply]; exact norm_zsmul_le z (γ t)
    _ = ‖z‖ * (Real.exp (-η * |t|) * ‖γ t‖) := by ring
    _ ≤ ‖z‖ * C := by gcongr; exact hC t

lemma MemExpWeighted.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] {η : ℝ} (c : 𝕜)
    {γ : ℝ → X} (h : MemExpWeighted η γ) : MemExpWeighted η (c • γ) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨continuous_const.smul h.1, ‖c‖ * C, fun t ↦ ?_⟩
  calc Real.exp (-η * |t|) * ‖(c • γ) t‖
      = ‖c‖ * (Real.exp (-η * |t|) * ‖γ t‖) := by rw [Pi.smul_apply, norm_smul]; ring
    _ ≤ ‖c‖ * C := by gcongr; exact hC t

end MemExpWeighted

/-- Bundled Banach space `C_η(ℝ, X)` of continuous curves `γ : ℝ → X` with finite two-sided
exponential weighted norm `sup_{x ∈ ℝ} e^{-η |x|} ‖γ x‖`. -/
structure ExpWeightedMap (η : ℝ) (X : Type*) [SeminormedAddCommGroup X] where
  /-- The underlying continuous curve `ℝ → X`. -/
  toFun : ℝ → X
  /-- Continuity of the underlying curve. -/
  continuous_toFun : Continuous toFun
  /-- Existence of a uniform bound on `e^{-η |t|} ‖toFun t‖`. -/
  bdd_weighted' : ∃ C : ℝ, ∀ t : ℝ, Real.exp (-η * |t|) * ‖toFun t‖ ≤ C

namespace ExpWeightedMap

section SeminormedAddCommGroup

variable {η : ℝ} {X : Type*} [SeminormedAddCommGroup X]

/-- Function coercion from `ExpWeightedMap η X` to `ℝ → X`. -/
instance instFunLike : FunLike (ExpWeightedMap η X) ℝ X where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every `ExpWeightedMap η X` is a continuous map `ℝ → X`. -/
instance instContinuousMapClass : ContinuousMapClass (ExpWeightedMap η X) ℝ X where
  map_continuous := continuous_toFun

/-- Extensionality for `ExpWeightedMap η X`. -/
@[ext]
theorem ext {γ₁ γ₂ : ExpWeightedMap η X} (h : ∀ t : ℝ, γ₁ t = γ₂ t) : γ₁ = γ₂ :=
  DFunLike.ext γ₁ γ₂ h

@[simp]
lemma coe_mk (f : ℝ → X) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ t : ℝ, Real.exp (-η * |t|) * ‖f t‖ ≤ C) : ⇑(mk f hf hb) = f := rfl

lemma memExpWeighted (γ : ExpWeightedMap η X) : MemExpWeighted η γ :=
  ⟨γ.continuous_toFun, γ.bdd_weighted'⟩

/-- Construct an `ExpWeightedMap η X` from a continuous curve `f` and an explicit bound `C`. -/
@[expose]
def mkOfBound (f : ℝ → X) (hf : Continuous f) (C : ℝ)
    (hC : ∀ t : ℝ, Real.exp (-η * |t|) * ‖f t‖ ≤ C) : ExpWeightedMap η X :=
  ⟨f, hf, C, hC⟩

lemma coe_mkOfBound (f : ℝ → X) (hf : Continuous f) (C : ℝ)
    (hC : ∀ t : ℝ, Real.exp (-η * |t|) * ‖f t‖ ≤ C) : ⇑(mkOfBound f hf C hC) = f := rfl

@[simp]
lemma mkOfBound_apply (f : ℝ → X) (hf : Continuous f) (C : ℝ)
    (hC : ∀ t : ℝ, Real.exp (-η * |t|) * ‖f t‖ ≤ C) (t : ℝ) : mkOfBound f hf C hC t = f t := rfl

instance instZero : Zero (ExpWeightedMap η X) :=
  ⟨⟨0, continuous_const, (memExpWeighted_zero η).2⟩⟩

instance instAdd : Add (ExpWeightedMap η X) :=
  ⟨fun γ₁ γ₂ ↦ ⟨⇑γ₁ + ⇑γ₂, (map_continuous γ₁).add (map_continuous γ₂),
    (γ₁.memExpWeighted.add γ₂.memExpWeighted).2⟩⟩

instance instNeg : Neg (ExpWeightedMap η X) :=
  ⟨fun γ ↦ ⟨-⇑γ, (map_continuous γ).neg, γ.memExpWeighted.neg.2⟩⟩

instance instSub : Sub (ExpWeightedMap η X) :=
  ⟨fun γ₁ γ₂ ↦ ⟨⇑γ₁ - ⇑γ₂, (map_continuous γ₁).sub (map_continuous γ₂),
    (γ₁.memExpWeighted.sub γ₂.memExpWeighted).2⟩⟩

instance instSMulNat : SMul ℕ (ExpWeightedMap η X) :=
  ⟨fun n γ ↦ ⟨n • ⇑γ, continuous_const.smul (map_continuous γ), (γ.memExpWeighted.nsmul n).2⟩⟩

instance instSMulInt : SMul ℤ (ExpWeightedMap η X) :=
  ⟨fun z γ ↦ ⟨z • ⇑γ, continuous_const.smul (map_continuous γ), (γ.memExpWeighted.zsmul z).2⟩⟩

lemma coe_zero : ⇑(0 : ExpWeightedMap η X) = 0 := rfl

lemma coe_add (γ₁ γ₂ : ExpWeightedMap η X) : ⇑(γ₁ + γ₂) = ⇑γ₁ + ⇑γ₂ := rfl

lemma coe_neg (γ : ExpWeightedMap η X) : ⇑(-γ) = -⇑γ := rfl

lemma coe_sub (γ₁ γ₂ : ExpWeightedMap η X) : ⇑(γ₁ - γ₂) = ⇑γ₁ - ⇑γ₂ := rfl

@[simp]
lemma zero_apply (t : ℝ) : (0 : ExpWeightedMap η X) t = 0 := rfl

@[simp]
lemma add_apply (γ₁ γ₂ : ExpWeightedMap η X) (t : ℝ) : (γ₁ + γ₂) t = γ₁ t + γ₂ t := rfl

@[simp]
lemma neg_apply (γ : ExpWeightedMap η X) (t : ℝ) : (-γ) t = -γ t := rfl

@[simp]
lemma sub_apply (γ₁ γ₂ : ExpWeightedMap η X) (t : ℝ) : (γ₁ - γ₂) t = γ₁ t - γ₂ t := rfl

instance instAddCommGroup : AddCommGroup (ExpWeightedMap η X) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] : SMul 𝕜 (ExpWeightedMap η X) :=
  ⟨fun c γ ↦ ⟨c • ⇑γ, continuous_const.smul (map_continuous γ), (γ.memExpWeighted.smul c).2⟩⟩

lemma coe_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] (c : 𝕜) (γ : ExpWeightedMap η X) :
    ⇑(c • γ) = c • ⇑γ := rfl

@[simp]
lemma smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] (c : 𝕜) (γ : ExpWeightedMap η X)
    (t : ℝ) : (c • γ) t = c • γ t := rfl

instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] :
    Module 𝕜 (ExpWeightedMap η X) :=
  DFunLike.coe_injective.module 𝕜 ⟨⟨_, coe_zero⟩, coe_add⟩ coe_smul

instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedSpace 𝕜₁ X] [NormedSpace 𝕜₂ X] [SMul 𝕜₁ 𝕜₂] [IsScalarTower 𝕜₁ 𝕜₂ X] :
    IsScalarTower 𝕜₁ 𝕜₂ (ExpWeightedMap η X) where
  smul_assoc a b γ := ext fun t ↦ smul_assoc a b (γ t)

private lemma bddAbove_range_weighted (γ : ExpWeightedMap η X) :
    BddAbove (range fun t : ℝ ↦ Real.exp (-η * |t|) * ‖γ t‖) :=
  let ⟨C, hC⟩ := γ.bdd_weighted'
  ⟨C, forall_mem_range.2 hC⟩

/-- Weighted supremum seminorm `‖γ‖ = sup_{t ∈ ℝ} e^{-η |t|} ‖γ t‖` on `ExpWeightedMap η X`. -/
noncomputable instance instNorm : Norm (ExpWeightedMap η X) :=
  ⟨fun γ ↦ sSup (range fun t : ℝ ↦ Real.exp (-η * |t|) * ‖γ t‖)⟩

lemma norm_def (γ : ExpWeightedMap η X) :
    ‖γ‖ = sSup (range fun t : ℝ ↦ Real.exp (-η * |t|) * ‖γ t‖) := rfl

/-- Pointwise weighted bound `e^{-η |t|} ‖γ t‖ ≤ ‖γ‖`. -/
theorem exp_neg_mul_norm_apply_le (γ : ExpWeightedMap η X) (t : ℝ) :
    Real.exp (-η * |t|) * ‖γ t‖ ≤ ‖γ‖ :=
  le_csSup (bddAbove_range_weighted γ) (mem_range_self t)

/-- Pointwise growth bound `‖γ t‖ ≤ e^{η |t|} ‖γ‖`. -/
theorem norm_apply_le_exp_mul_norm (γ : ExpWeightedMap η X) (t : ℝ) :
    ‖γ t‖ ≤ Real.exp (η * |t|) * ‖γ‖ := by
  have h := mul_le_mul_of_nonneg_left (exp_neg_mul_norm_apply_le γ t) (Real.exp_nonneg (η * |t|))
  rwa [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at h

/-- Characterization of upper bounds on the weighted norm `‖γ‖`. -/
theorem norm_le {γ : ExpWeightedMap η X} {C : ℝ} :
    ‖γ‖ ≤ C ↔ ∀ t : ℝ, Real.exp (-η * |t|) * ‖γ t‖ ≤ C :=
  ⟨fun h t ↦ (exp_neg_mul_norm_apply_le γ t).trans h,
    fun h ↦ csSup_le (range_nonempty _) (forall_mem_range.2 h)⟩

/-- Norm bound for `ExpWeightedMap.mkOfBound`. -/
theorem norm_mkOfBound_le (f : ℝ → X) (hf : Continuous f) (C : ℝ)
    (hC : ∀ t : ℝ, Real.exp (-η * |t|) * ‖f t‖ ≤ C) : ‖mkOfBound f hf C hC‖ ≤ C :=
  norm_le.2 hC

private lemma norm_zero_eq : ‖(0 : ExpWeightedMap η X)‖ = 0 :=
  le_antisymm (norm_le.2 fun t ↦ by simp)
    ((mul_nonneg (Real.exp_nonneg (-η * |0|))
      (norm_nonneg ((0 : ExpWeightedMap η X) 0))).trans
      (exp_neg_mul_norm_apply_le (0 : ExpWeightedMap η X) 0))

private lemma norm_add_le_add (γ₁ γ₂ : ExpWeightedMap η X) : ‖γ₁ + γ₂‖ ≤ ‖γ₁‖ + ‖γ₂‖ :=
  norm_le.2 fun t ↦ by
    calc Real.exp (-η * |t|) * ‖(γ₁ + γ₂) t‖
        ≤ Real.exp (-η * |t|) * (‖γ₁ t‖ + ‖γ₂ t‖) := by gcongr; exact norm_add_le _ _
      _ = Real.exp (-η * |t|) * ‖γ₁ t‖ + Real.exp (-η * |t|) * ‖γ₂ t‖ := mul_add _ _ _
      _ ≤ ‖γ₁‖ + ‖γ₂‖ := add_le_add (exp_neg_mul_norm_apply_le γ₁ t)
          (exp_neg_mul_norm_apply_le γ₂ t)

private lemma norm_neg_eq (γ : ExpWeightedMap η X) : ‖-γ‖ = ‖γ‖ :=
  le_antisymm (norm_le.2 fun t ↦ by simpa using exp_neg_mul_norm_apply_le γ t)
    (norm_le.2 fun t ↦ by simpa using exp_neg_mul_norm_apply_le (-γ) t)

noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (ExpWeightedMap η X) where
  dist γ₁ γ₂ := ‖-γ₁ + γ₂‖
  dist_self _ := by simp [norm_zero_eq]
  dist_comm γ₁ γ₂ := by rw [show -γ₁ + γ₂ = -(-γ₂ + γ₁) by abel, norm_neg_eq]
  dist_triangle γ₁ γ₂ γ₃ := by
    rw [show -γ₁ + γ₃ = (-γ₁ + γ₂) + (-γ₂ + γ₃) by abel]; exact norm_add_le_add _ _
  dist_eq _ _ := rfl

noncomputable instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] :
    NormedSpace 𝕜 (ExpWeightedMap η X) where
  norm_smul_le c γ := norm_le.2 fun t ↦ by
    calc Real.exp (-η * |t|) * ‖(c • γ) t‖
        = ‖c‖ * (Real.exp (-η * |t|) * ‖γ t‖) := by rw [smul_apply, norm_smul]; ring
      _ ≤ ‖c‖ * ‖γ‖ := by gcongr; exact exp_neg_mul_norm_apply_le γ t

end SeminormedAddCommGroup

noncomputable instance instNormedAddCommGroup {η : ℝ} {X : Type*} [NormedAddCommGroup X] :
    NormedAddCommGroup (ExpWeightedMap η X) :=
  { instSeminormedAddCommGroup with
    eq_of_dist_eq_zero := fun {γ₁ γ₂} h ↦ by
      rw [dist_eq_norm] at h
      ext t
      have ht : Real.exp (-η * |t|) * ‖(γ₁ - γ₂) t‖ ≤ 0 :=
        h ▸ exp_neg_mul_norm_apply_le (γ₁ - γ₂) t
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right ht (Real.exp_pos _))) }

/-- Linear isometric equivalence `C_η(ℝ, X) ≃ₗᵢ[ℝ] (ℝ →ᵇ X)` multiplying `γ` by
`t ↦ e^{-η |t|}`. -/
noncomputable def toWeightedBCF (η : ℝ) (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    ExpWeightedMap η X ≃ₗᵢ[ℝ] (ℝ →ᵇ X) where
  toFun γ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ ↦ Real.exp (-η * |t|) • γ t)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).smul (map_continuous γ))
    ‖γ‖ fun t ↦ (norm_smul _ _).trans_le <| by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact exp_neg_mul_norm_apply_le γ t
  map_add' _ _ := by ext t; simp [smul_add]
  map_smul' _ _ := by
    ext t
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_apply, RingHom.id_apply,
      FunLike.coe_smul, Pi.smul_apply]
    exact smul_comm _ _ _
  invFun ψ := mkOfBound (fun t : ℝ ↦ Real.exp (η * |t|) • ψ t)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).smul ψ.continuous)
    ‖ψ‖ fun t ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add,
        neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      exact ψ.norm_coe_le_norm t
  left_inv _ := by ext t; simp [← smul_assoc, ← Real.exp_add]
  right_inv _ := by ext t; simp [← smul_assoc, ← Real.exp_add]
  norm_map' γ := by
    have hb (s : ℝ) : ‖Real.exp (-η * |s|) • γ s‖ ≤ ‖γ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact exp_neg_mul_norm_apply_le γ s
    exact le_antisymm
      (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg γ) hb)
      (norm_le.2 fun t ↦ by
        have h := (BoundedContinuousFunction.ofNormedAddCommGroup
          (fun s : ℝ ↦ Real.exp (-η * |s|) • γ s)
          ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).smul
            (map_continuous γ)) ‖γ‖ hb).norm_coe_le_norm t
        simpa [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] using h)

/-- Completeness of `C_η(ℝ, X)` whenever `X` is a complete real normed space. -/
instance instCompleteSpace {η : ℝ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] : CompleteSpace (ExpWeightedMap η X) :=
  (toWeightedBCF η X).toIsometryEquiv.completeSpace

end ExpWeightedMap

end Papers.arxiv_2009_07960
