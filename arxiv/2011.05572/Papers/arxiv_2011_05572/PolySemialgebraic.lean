module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Hyde, "Euler characteristic of the
   space of real multivariate irreducible polynomials", Proc. Amer. Math. Soc. (2022-03-07),
   arXiv:2011.05572v1, https://arxiv.org/abs/2011.05572, https://doi.org/10.1090/proc/15849.
   Original paper copyright (c) 2020 Trevor Hyde, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05572.PolySpace
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.HermitianProjectorEmbedding
public import TauCeti.Geometry.RealAlgebraic.ProjectorEmbedding

/-!
# Semialgebraic Structure of Polynomial and Irreducible Loci over `ℝ` and `ℂ`

This module embeds `PolyLe d n ℝ` and `PolyLe d n ℂ` into real affine coordinate spaces as compact
semialgebraic projector loci (`realProjectorEmbed`, `complexProjectorEmbed`) and proves that
`Poly d n K` and `Irr d n K` (`K = ℝ, ℂ`) are locally closed semialgebraic sets.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2011_05572

/-! ### 6. Projector embeddings and semialgebraic structure over `ℝ` and `ℂ` -/

/-- Real dimension `(Nat.choose (d + n) n) ^ 2` of the projector matrix ambient space for
`PolyLe d n ℝ`. -/
abbrev realProjectorDim (d n : ℕ) : ℕ :=
  Nat.choose (d + n) n * Nat.choose (d + n) n

/-- Coordinate bijection `FinMonomLe d n × FinMonomLe d n ≃ Fin (realProjectorDim d n)`. -/
noncomputable def realProjectorCoordEquiv (d n : ℕ) :
    FinMonomLe d n × FinMonomLe d n ≃ Fin (realProjectorDim d n) :=
  (((Fintype.equivFin (FinMonomLe d n)).prodCongr (Fintype.equivFin (FinMonomLe d n))).trans
    finProdFinEquiv).trans (finCongr (by rw [card_finMonomLe, realProjectorDim]))

/-- Closed embedding of `PolyLe d n ℝ` into `Fin (realProjectorDim d n) → ℝ` via the
rank-one projector model of real projective space. -/
noncomputable def realProjectorEmbed (d n : ℕ) :
    PolyLe d n ℝ → (Fin (realProjectorDim d n) → ℝ) :=
  fun p i ↦
    let q := (realProjectorCoordEquiv d n).symm i
    Projectivization.projector (polyLeEquivProjectivization d n ℝ p) q.1 q.2

/-- Over `ℝ`, `realProjectorEmbed d n` is a closed topological embedding. -/
theorem isClosedEmbedding_realProjectorEmbed (d n : ℕ) :
    Topology.IsClosedEmbedding (realProjectorEmbed d n) := by
  let eMat : Matrix (FinMonomLe d n) (FinMonomLe d n) ℝ ≃ₜ
      (FinMonomLe d n × FinMonomLe d n → ℝ) :=
    { toFun := fun A q ↦ A q.1 q.2
      invFun := fun a ↦ Matrix.of (Function.curry a)
      left_inv := fun A ↦ by ext i j; rfl
      right_inv := fun a ↦ by ext ⟨i, j⟩; rfl
      continuous_toFun := continuous_pi fun q ↦ continuous_apply_apply q.1 q.2
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j) }
  let eCoord : (FinMonomLe d n × FinMonomLe d n → ℝ) ≃ₜ (Fin (realProjectorDim d n) → ℝ) :=
    Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) (realProjectorCoordEquiv d n)
  have hcomp : realProjectorEmbed d n =
      eCoord ∘ eMat ∘ Projectivization.projector ∘ polyLeHomeomorphProjectivization d n ℝ := by
    ext p i
    simp [realProjectorEmbed, eCoord, eMat, Homeomorph.piCongrLeft, Equiv.piCongrLeft,
      Equiv.piCongrLeft']
    rfl
  rw [hcomp]
  exact eCoord.isClosedEmbedding.comp
    (eMat.isClosedEmbedding.comp
      (Projectivization.isClosedEmbedding_projector.comp
        (polyLeHomeomorphProjectivization d n ℝ).isClosedEmbedding))

/-- The image of `PolyLe d n ℝ` under `realProjectorEmbed d n` is compact. -/
theorem isCompact_range_realProjectorEmbed (d n : ℕ) :
    IsCompact (Set.range (realProjectorEmbed d n)) :=
  isCompact_range (isClosedEmbedding_realProjectorEmbed d n).continuous

/-- The image of `PolyLe d n ℝ` under `realProjectorEmbed d n` is semialgebraic. -/
theorem isSemialgebraic_range_realProjectorEmbed (d n : ℕ) :
    TauCeti.IsSemialgebraic (Set.range (realProjectorEmbed d n)) := by
  have heq : (fun a : FinMonomLe d n × FinMonomLe d n → ℝ ↦
      a ∘ (realProjectorCoordEquiv d n).symm) ⁻¹' Set.range (realProjectorEmbed d n) =
      {a : FinMonomLe d n × FinMonomLe d n → ℝ |
        Matrix.of (Function.curry a) ∈ TauCeti.projectorLocus (FinMonomLe d n) ℝ} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_range, Set.mem_ofPred_eq,
      ← Projectivization.range_projector]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨polyLeEquivProjectivization d n ℝ p, ?_⟩
      ext i j
      have h1 := congr_fun hp (realProjectorCoordEquiv d n (i, j))
      dsimp only [realProjectorEmbed, Function.comp_apply] at h1
      rw [Equiv.symm_apply_apply] at h1
      exact h1
    · rintro ⟨q, hq⟩
      refine ⟨(polyLeEquivProjectivization d n ℝ).symm q, ?_⟩
      ext k
      dsimp only [realProjectorEmbed, Function.comp_apply]
      rw [Equiv.apply_symm_apply]
      exact congr_fun₂ hq ((realProjectorCoordEquiv d n).symm k).1
        ((realProjectorCoordEquiv d n).symm k).2
  rw [← TauCeti.isSemialgebraic_preimage_comp_equiv (realProjectorCoordEquiv d n).symm, heq]
  exact TauCeti.isSemialgebraic_projectorLocus

/-- Real dimension `2 * (Nat.choose (d + n) n) ^ 2` of the Hermitian projector matrix ambient
space for `PolyLe d n ℂ`. -/
abbrev complexProjectorDim (d n : ℕ) : ℕ :=
  realProjectorDim d n + realProjectorDim d n

/-- Coordinate bijection
`(FinMonomLe d n × FinMonomLe d n) ⊕ (FinMonomLe d n × FinMonomLe d n) ≃
  Fin (complexProjectorDim d n)`. -/
noncomputable def complexProjectorCoordEquiv (d n : ℕ) :
    (FinMonomLe d n × FinMonomLe d n) ⊕ (FinMonomLe d n × FinMonomLe d n) ≃
      Fin (complexProjectorDim d n) :=
  ((realProjectorCoordEquiv d n).sumCongr (realProjectorCoordEquiv d n)).trans finSumFinEquiv

/-- Closed embedding of `PolyLe d n ℂ` into `Fin (complexProjectorDim d n) → ℝ` via the
Hermitian projector model of complex projective space. -/
noncomputable def complexProjectorEmbed (d n : ℕ) :
    PolyLe d n ℂ → (Fin (complexProjectorDim d n) → ℝ) :=
  fun p i ↦
    TauCeti.complexToRealPi (FinMonomLe d n × FinMonomLe d n)
      (fun q ↦ Projectivization.hermitianProjector (polyLeEquivProjectivization d n ℂ p) q.1 q.2)
      ((complexProjectorCoordEquiv d n).symm i)

/-- Over `ℂ`, `complexProjectorEmbed d n` is a closed topological embedding. -/
theorem isClosedEmbedding_complexProjectorEmbed (d n : ℕ) :
    Topology.IsClosedEmbedding (complexProjectorEmbed d n) := by
  let eMat : Matrix (FinMonomLe d n) (FinMonomLe d n) ℂ ≃ₜ
      (FinMonomLe d n × FinMonomLe d n → ℂ) :=
    { toFun := fun A q ↦ A q.1 q.2
      invFun := fun a ↦ Matrix.of (Function.curry a)
      left_inv := fun A ↦ by ext i j; rfl
      right_inv := fun a ↦ by ext ⟨i, j⟩; rfl
      continuous_toFun := continuous_pi fun q ↦ continuous_apply_apply q.1 q.2
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j) }
  let eC : (FinMonomLe d n × FinMonomLe d n → ℂ) ≃ₜ
      ((FinMonomLe d n × FinMonomLe d n) ⊕ (FinMonomLe d n × FinMonomLe d n) → ℝ) :=
    (TauCeti.complexToRealPi (FinMonomLe d n × FinMonomLe d n)).toHomeomorph
  let eCoord : ((FinMonomLe d n × FinMonomLe d n) ⊕ (FinMonomLe d n × FinMonomLe d n) → ℝ) ≃ₜ
      (Fin (complexProjectorDim d n) → ℝ) :=
    Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) (complexProjectorCoordEquiv d n)
  have hcomp : complexProjectorEmbed d n =
      eCoord ∘ eC ∘ eMat ∘ Projectivization.hermitianProjector ∘
        polyLeHomeomorphProjectivization d n ℂ := by
    ext p i
    simp [complexProjectorEmbed, eCoord, eC, eMat, Homeomorph.piCongrLeft, Equiv.piCongrLeft,
      Equiv.piCongrLeft']
    rfl
  rw [hcomp]
  exact eCoord.isClosedEmbedding.comp
    (eC.isClosedEmbedding.comp
      (eMat.isClosedEmbedding.comp
        (Projectivization.isClosedEmbedding_hermitianProjector.comp
          (polyLeHomeomorphProjectivization d n ℂ).isClosedEmbedding)))

/-- The image of `PolyLe d n ℂ` under `complexProjectorEmbed d n` is compact. -/
theorem isCompact_range_complexProjectorEmbed (d n : ℕ) :
    IsCompact (Set.range (complexProjectorEmbed d n)) :=
  isCompact_range (isClosedEmbedding_complexProjectorEmbed d n).continuous

/-- The image of `PolyLe d n ℂ` under `complexProjectorEmbed d n` is semialgebraic. -/
theorem isSemialgebraic_range_complexProjectorEmbed (d n : ℕ) :
    TauCeti.IsSemialgebraic (Set.range (complexProjectorEmbed d n)) := by
  have heq : (fun b : (FinMonomLe d n × FinMonomLe d n) ⊕ (FinMonomLe d n × FinMonomLe d n) → ℝ ↦
      b ∘ (complexProjectorCoordEquiv d n).symm) ⁻¹' Set.range (complexProjectorEmbed d n) =
      {b : (FinMonomLe d n × FinMonomLe d n) ⊕ (FinMonomLe d n × FinMonomLe d n) → ℝ |
        Matrix.of (fun i j ↦ (TauCeti.complexToRealPi (FinMonomLe d n × FinMonomLe d n)).symm b
          (i, j)) ∈ TauCeti.hermitianProjectorLocus (FinMonomLe d n) ℂ} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_range, Set.mem_ofPred_eq,
      ← Projectivization.range_hermitianProjector]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨polyLeEquivProjectivization d n ℂ p, ?_⟩
      ext i j
      have h1 := congr_arg
        (fun x ↦ (TauCeti.complexToRealPi (FinMonomLe d n × FinMonomLe d n)).symm x (i, j))
        (funext fun t ↦ congr_fun hp (complexProjectorCoordEquiv d n t))
      dsimp only [complexProjectorEmbed, Function.comp_apply] at h1
      simp only [Equiv.symm_apply_apply] at h1
      rw [ContinuousLinearEquiv.symm_apply_apply] at h1
      exact h1
    · rintro ⟨q, hq⟩
      refine ⟨(polyLeEquivProjectivization d n ℂ).symm q, ?_⟩
      ext k
      dsimp only [complexProjectorEmbed, Function.comp_apply]
      rw [Equiv.apply_symm_apply]
      have h1 : (fun r : FinMonomLe d n × FinMonomLe d n ↦
          Projectivization.hermitianProjector q r.1 r.2) =
          (TauCeti.complexToRealPi (FinMonomLe d n × FinMonomLe d n)).symm b := by
        ext ⟨i, j⟩
        exact congr_fun₂ hq i j
      rw [h1, ContinuousLinearEquiv.apply_symm_apply]
  rw [← TauCeti.isSemialgebraic_preimage_comp_equiv (complexProjectorCoordEquiv d n).symm, heq]
  exact TauCeti.isSemialgebraic_hermitianProjectorLocus

theorem isSemialgebraic_realProjectorEmbed_image_of_cone {d n : ℕ}
    {S : Set (PolyLe d n ℝ)} {C : Set (FinMonomLe d n → ℝ)}
    (hC : TauCeti.IsSemialgebraic C) (hC_ne : ∀ v ∈ C, v ≠ 0)
    (hSC : ∀ (v : FinMonomLe d n → ℝ) (hv : v ≠ 0),
      (polyLeEquivProjectivization d n ℝ).symm (Projectivization.mk ℝ v hv) ∈ S ↔ v ∈ C) :
    TauCeti.IsSemialgebraic (realProjectorEmbed d n '' S) := by
  let f : (FinMonomLe d n → ℝ) → (FinMonomLe d n × FinMonomLe d n → ℝ) :=
    fun v q ↦ TauCeti.rankOneProjector v q.1 q.2
  have hf : TauCeti.IsSemialgebraicOn f C := by
    refine TauCeti.isSemialgebraicOn_of_forall_eq_iff hC
      (fun q : FinMonomLe d n × FinMonomLe d n ↦
        (∑ r : FinMonomLe d n, MvPolynomial.X (.inl r) * MvPolynomial.X (.inl r)) *
          MvPolynomial.X (.inr q) - MvPolynomial.X (.inl q.1) * MvPolynomial.X (.inl q.2))
      fun v hv A ↦ ?_
    have hvv : v ⬝ᵥ v ≠ 0 := dotProduct_self_eq_zero.not.mpr (hC_ne v hv)
    simp only [map_sub, map_mul, map_sum, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
      funext_iff]
    refine forall_congr' fun q ↦ ?_
    dsimp only [f]
    rw [TauCeti.rankOneProjector_apply, div_eq_iff hvv, sub_eq_zero, eq_comm]
    simp [dotProduct, mul_comm]
  have himg : (fun a : FinMonomLe d n × FinMonomLe d n → ℝ ↦
      a ∘ (realProjectorCoordEquiv d n).symm) ⁻¹' (realProjectorEmbed d n '' S) = f '' C := by
    ext a
    simp only [Set.mem_preimage, Set.mem_image, f]
    constructor
    · rintro ⟨p, hpS, hpa⟩
      induction hp_eq : polyLeEquivProjectivization d n ℝ p using Projectivization.ind with
      | h v hv =>
        have hp_symm :
            p = (polyLeEquivProjectivization d n ℝ).symm (Projectivization.mk ℝ v hv) := by
          apply (polyLeEquivProjectivization d n ℝ).injective
          rw [Equiv.apply_symm_apply, hp_eq]
        rw [hp_symm] at hpS
        refine ⟨v, (hSC v hv).mp hpS, ?_⟩
        ext q
        have h1 := congr_fun hpa (realProjectorCoordEquiv d n q)
        dsimp only [realProjectorEmbed, Function.comp_apply] at h1
        rw [Equiv.symm_apply_apply, hp_eq, Projectivization.projector_mk] at h1
        exact h1
    · rintro ⟨v, hvC, rfl⟩
      have hv0 : v ≠ 0 := hC_ne v hvC
      refine ⟨(polyLeEquivProjectivization d n ℝ).symm (Projectivization.mk ℝ v hv0),
        (hSC v hv0).mpr hvC, ?_⟩
      ext k
      dsimp only [realProjectorEmbed, Function.comp_apply]
      rw [Equiv.apply_symm_apply, Projectivization.projector_mk]
  rw [← TauCeti.isSemialgebraic_preimage_comp_equiv (realProjectorCoordEquiv d n).symm, himg]
  exact hf.isSemialgebraic_image

theorem isSemialgebraic_complexProjectorEmbed_image_of_cone {d n : ℕ}
    {S : Set (PolyLe d n ℂ)} {C : Set (FinMonomLe d n → ℂ)}
    (hC : TauCeti.IsSemialgebraic ((TauCeti.complexToRealPi (FinMonomLe d n)).symm ⁻¹' C))
    (hC_ne : ∀ z ∈ C, z ≠ 0)
    (hSC : ∀ (z : FinMonomLe d n → ℂ) (hz : z ≠ 0),
      (polyLeEquivProjectivization d n ℂ).symm (Projectivization.mk ℂ z hz) ∈ S ↔ z ∈ C) :
    TauCeti.IsSemialgebraic (complexProjectorEmbed d n '' S) := by
  let g : (FinMonomLe d n → ℂ) → (FinMonomLe d n × FinMonomLe d n → ℂ) :=
    fun z q ↦ TauCeti.rankOneHermitianProjector z q.1 q.2
  have hg : TauCeti.IsSemialgebraicOn
      (fun a ↦ TauCeti.complexToRealPi (FinMonomLe d n × FinMonomLe d n)
        (g ((TauCeti.complexToRealPi (FinMonomLe d n)).symm a)))
      ((TauCeti.complexToRealPi (FinMonomLe d n)).symm ⁻¹' C) := by
    refine TauCeti.isSemialgebraicOn_complexToRealPi_of_forall_eq_iff hC
      (fun q : FinMonomLe d n × FinMonomLe d n ↦
        (∑ r : FinMonomLe d n, MvPolynomial.X (.inr (.inl r)) * MvPolynomial.X (.inl (.inl r))) *
          MvPolynomial.X (.inl (.inr q)) - MvPolynomial.X (.inl (.inl q.1)) *
            MvPolynomial.X (.inr (.inl q.2)))
      fun z hz A ↦ ?_
    have hzz : star z ⬝ᵥ z ≠ 0 := by
      intro h0
      apply hC_ne z hz
      have hre : ∑ m : FinMonomLe d n, Complex.normSq (z m) = 0 := by
        have h := congrArg Complex.re h0
        simpa [dotProduct, Complex.normSq_apply, mul_comm] using h
      ext m
      have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (z i)).mp
        hre m (Finset.mem_univ m)
      exact Complex.normSq_eq_zero.mp hm0
    simp only [map_sub, map_mul, map_sum, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
      funext_iff]
    refine forall_congr' fun q ↦ ?_
    dsimp only [g]
    rw [TauCeti.rankOneHermitianProjector_apply, div_eq_iff hzz, sub_eq_zero, eq_comm]
    simp [dotProduct, mul_comm]
  have himg : (fun b : (FinMonomLe d n × FinMonomLe d n) ⊕ (FinMonomLe d n × FinMonomLe d n) → ℝ ↦
      b ∘ (complexProjectorCoordEquiv d n).symm) ⁻¹' (complexProjectorEmbed d n '' S) =
      (fun a ↦ TauCeti.complexToRealPi (FinMonomLe d n × FinMonomLe d n)
        (g ((TauCeti.complexToRealPi (FinMonomLe d n)).symm a))) ''
        ((TauCeti.complexToRealPi (FinMonomLe d n)).symm ⁻¹' C) := by
    ext b
    simp only [Set.mem_preimage, Set.mem_image, g]
    constructor
    · rintro ⟨p, hpS, hpb⟩
      induction hp_eq : polyLeEquivProjectivization d n ℂ p using Projectivization.ind with
      | h z hz =>
        have hp_symm :
            p = (polyLeEquivProjectivization d n ℂ).symm (Projectivization.mk ℂ z hz) := by
          apply (polyLeEquivProjectivization d n ℂ).injective
          rw [Equiv.apply_symm_apply, hp_eq]
        rw [hp_symm] at hpS
        refine ⟨TauCeti.complexToRealPi (FinMonomLe d n) z, ?_, ?_⟩
        · simpa using (hSC z hz).mp hpS
        · ext t
          have h1 := congr_fun hpb (complexProjectorCoordEquiv d n t)
          dsimp only [complexProjectorEmbed, Function.comp_apply] at h1
          rw [Equiv.symm_apply_apply, hp_eq, Projectivization.hermitianProjector_mk] at h1
          rw [ContinuousLinearEquiv.symm_apply_apply]
          exact h1
    · rintro ⟨a, haC, rfl⟩
      set z : FinMonomLe d n → ℂ := (TauCeti.complexToRealPi (FinMonomLe d n)).symm a
      have hz0 : z ≠ 0 := hC_ne z haC
      refine ⟨(polyLeEquivProjectivization d n ℂ).symm (Projectivization.mk ℂ z hz0),
        (hSC z hz0).mpr haC, ?_⟩
      ext k
      dsimp only [complexProjectorEmbed, Function.comp_apply]
      rw [Equiv.apply_symm_apply, Projectivization.hermitianProjector_mk]
  rw [← TauCeti.isSemialgebraic_preimage_comp_equiv (complexProjectorCoordEquiv d n).symm, himg]
  exact hg.isSemialgebraic_image

/-- The image of `PolyLe a n ℝ` inside `PolyLe b n ℝ` (`a ≤ b`) is closed and semialgebraic in the
real projector model. -/
theorem isClosed_realProjectorEmbed_range_polyLeInclusion {a b : ℕ} (hab : a ≤ b) (n : ℕ) :
    IsClosed (realProjectorEmbed b n '' Set.range (polyLeInclusion hab (n := n) (K := ℝ))) :=
  (isClosedEmbedding_realProjectorEmbed b n).isClosedMap _ (isClosed_range_polyLeInclusion hab)

theorem isSemialgebraic_realProjectorEmbed_range_polyLeInclusion {a b : ℕ} (hab : a ≤ b) (n : ℕ) :
    TauCeti.IsSemialgebraic
      (realProjectorEmbed b n '' Set.range (polyLeInclusion hab (n := n) (K := ℝ))) := by
  let Hi := {m : FinMonomLe b n // a < m.1.sum (fun _ k ↦ k)}
  let C : Set (FinMonomLe b n → ℝ) :=
    (⋃ m : FinMonomLe b n, {v | MvPolynomial.eval v (MvPolynomial.X m) ≠ 0}) ∩
      (⋂ m : Hi, {v | MvPolynomial.eval v (MvPolynomial.X m.1) = 0})
  have hC : TauCeti.IsSemialgebraic C :=
    (TauCeti.IsSemialgebraic.iUnion fun m ↦ TauCeti.isSemialgebraic_eval_ne_zero _).inter
      (TauCeti.IsSemialgebraic.iInter fun m ↦ TauCeti.isSemialgebraic_eval_eq_zero _)
  refine isSemialgebraic_realProjectorEmbed_image_of_cone hC ?_ ?_
  · intro v hv h0
    simp only [C, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, MvPolynomial.eval_X,
      h0, Pi.zero_apply, ne_eq, not_true_eq_false, exists_false, false_and] at hv
  · intro v hv
    rw [polyLeEquivProjectivization_symm_mk, mem_range_polyLeInclusion_iff hab]
    simp only [C, Hi, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq,
      MvPolynomial.eval_X]
    constructor
    · intro hdeg
      refine ⟨Function.ne_iff.mp hv, fun ⟨m, hm⟩ ↦ ?_⟩
      have hnot : m.1 ∉ ((mvPolyLeLinearEquiv b n ℝ).symm v).1.support := fun hmem ↦
        (not_lt_of_ge ((MvPolynomial.le_totalDegree hmem).trans hdeg)) hm
      have hc : ((mvPolyLeLinearEquiv b n ℝ).symm v).1.coeff m.1 = v m :=
        congr_fun ((mvPolyLeLinearEquiv b n ℝ).apply_symm_apply v) m
      rw [← hc]
      exact MvPolynomial.notMem_support_iff.mp hnot
    · rintro ⟨_, hzero⟩
      change (∑ m : FinMonomLe b n, MvPolynomial.monomial m.1 (v m)).totalDegree ≤ a
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ ↦ ?_)
      by_cases hm : a < m.1.sum (fun _ k ↦ k)
      · simp [hzero ⟨m, hm⟩]
      · exact (MvPolynomial.totalDegree_monomial_le m.1 (v m)).trans (not_lt.mp hm)

/-- The image of `PolyLe a n ℂ` inside `PolyLe b n ℂ` (`a ≤ b`) is closed and semialgebraic in the
Hermitian projector model. -/
theorem isClosed_complexProjectorEmbed_range_polyLeInclusion {a b : ℕ} (hab : a ≤ b) (n : ℕ) :
    IsClosed (complexProjectorEmbed b n '' Set.range (polyLeInclusion hab (n := n) (K := ℂ))) :=
  (isClosedEmbedding_complexProjectorEmbed b n).isClosedMap _ (isClosed_range_polyLeInclusion hab)

theorem isSemialgebraic_complexProjectorEmbed_range_polyLeInclusion {a b : ℕ} (hab : a ≤ b)
    (n : ℕ) :
    TauCeti.IsSemialgebraic
      (complexProjectorEmbed b n '' Set.range (polyLeInclusion hab (n := n) (K := ℂ))) := by
  let Hi := {m : FinMonomLe b n // a < m.1.sum (fun _ k ↦ k)}
  let C : Set (FinMonomLe b n → ℂ) :=
    {z | z ≠ 0 ∧ ∀ m : FinMonomLe b n, a < m.1.sum (fun _ k ↦ k) → z m = 0}
  have hC : TauCeti.IsSemialgebraic ((TauCeti.complexToRealPi (FinMonomLe b n)).symm ⁻¹' C) := by
    have heq : (TauCeti.complexToRealPi (FinMonomLe b n)).symm ⁻¹' C =
        (⋃ m : FinMonomLe b n,
          {x | MvPolynomial.eval x (MvPolynomial.X (.inl m)) ≠ 0} ∪
            {x | MvPolynomial.eval x (MvPolynomial.X (.inr m)) ≠ 0}) ∩
          (⋂ m : Hi,
            {x | MvPolynomial.eval x (MvPolynomial.X (.inl m.1)) = 0} ∩
              {x | MvPolynomial.eval x (MvPolynomial.X (.inr m.1)) = 0}) := by
      ext x
      simp only [C, Hi, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_union, Set.mem_iInter, MvPolynomial.eval_X, TauCeti.complexToRealPi_symm_apply]
      constructor
      · rintro ⟨hz0, hzero⟩
        obtain ⟨m, hm⟩ := Function.ne_iff.mp hz0
        refine ⟨⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ?_⟩
        · by_contra hnot
          push Not at hnot
          exact hm (Complex.ext (by simpa using hnot.1) (by simpa using hnot.2))
        · have hzm := hzero m hm
          exact ⟨by simpa using congrArg Complex.re hzm, by simpa using congrArg Complex.im hzm⟩
      · rintro ⟨⟨m, hm⟩, hzero⟩
        refine ⟨fun h0 ↦ ?_, fun m hm ↦ ?_⟩
        · have h0m := congr_fun h0 m
          rcases hm with hre | him
          · exact hre (by simpa using congrArg Complex.re h0m)
          · exact him (by simpa using congrArg Complex.im h0m)
        · exact Complex.ext (by simpa using (hzero ⟨m, hm⟩).1) (by simpa using (hzero ⟨m, hm⟩).2)
    rw [heq]
    exact (TauCeti.IsSemialgebraic.iUnion fun m ↦
      (TauCeti.isSemialgebraic_eval_ne_zero _).union (TauCeti.isSemialgebraic_eval_ne_zero _)).inter
      (TauCeti.IsSemialgebraic.iInter fun m ↦
        (TauCeti.isSemialgebraic_eval_eq_zero _).inter (TauCeti.isSemialgebraic_eval_eq_zero _))
  refine isSemialgebraic_complexProjectorEmbed_image_of_cone hC (fun _ hz ↦ hz.1) ?_
  intro z hz
  rw [polyLeEquivProjectivization_symm_mk, mem_range_polyLeInclusion_iff hab]
  change ((mvPolyLeLinearEquiv b n ℂ).symm z).1.totalDegree ≤ a ↔
    (z ≠ 0 ∧ ∀ m : FinMonomLe b n, a < m.1.sum (fun _ k ↦ k) → z m = 0)
  refine ⟨fun hdeg ↦ ⟨hz, fun m hm ↦ ?_⟩, fun h ↦ ?_⟩
  · have hnot : m.1 ∉ ((mvPolyLeLinearEquiv b n ℂ).symm z).1.support := fun hmem ↦
      (not_lt_of_ge ((MvPolynomial.le_totalDegree hmem).trans hdeg)) hm
    have hc : ((mvPolyLeLinearEquiv b n ℂ).symm z).1.coeff m.1 = z m :=
      congr_fun ((mvPolyLeLinearEquiv b n ℂ).apply_symm_apply z) m
    rw [← hc]
    exact MvPolynomial.notMem_support_iff.mp hnot
  · change (∑ m : FinMonomLe b n, MvPolynomial.monomial m.1 (z m)).totalDegree ≤ a
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ ↦ ?_)
    by_cases hm : a < m.1.sum (fun _ k ↦ k)
    · simp [h.2 m hm]
    · exact (MvPolynomial.totalDegree_monomial_le m.1 (z m)).trans (not_lt.mp hm)

/-- `Poly d n ℝ` is semialgebraic in the real projector model. -/
theorem isSemialgebraic_realProjectorEmbed_poly (d n : ℕ) :
    TauCeti.IsSemialgebraic (realProjectorEmbed d n '' Poly d n ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [poly_zero_eq_univ, Set.image_univ]
    exact isSemialgebraic_range_realProjectorEmbed 0 n
  · have himg : realProjectorEmbed d n '' Poly d n ℝ =
        Set.range (realProjectorEmbed d n) \
          (realProjectorEmbed d n ''
            Set.range (polyLeInclusion (Nat.sub_le d 1) (n := n) (K := ℝ))) := by
      rw [poly_eq_compl_range_polyLeInclusion hd n ℝ]
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_range]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, rfl⟩, fun ⟨q, hq, hqp⟩ ↦
          hp ((isClosedEmbedding_realProjectorEmbed d n).injective hqp ▸ hq)⟩
      · rintro ⟨⟨p, rfl⟩, hnot⟩
        exact ⟨p, fun hp ↦ hnot ⟨p, hp, rfl⟩, rfl⟩
    rw [himg]
    exact (isSemialgebraic_range_realProjectorEmbed d n).sdiff
      (isSemialgebraic_realProjectorEmbed_range_polyLeInclusion (Nat.sub_le d 1) n)

/-- `Poly d n ℂ` is semialgebraic in the Hermitian projector model. -/
theorem isSemialgebraic_complexProjectorEmbed_poly (d n : ℕ) :
    TauCeti.IsSemialgebraic (complexProjectorEmbed d n '' Poly d n ℂ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [poly_zero_eq_univ, Set.image_univ]
    exact isSemialgebraic_range_complexProjectorEmbed 0 n
  · have himg : complexProjectorEmbed d n '' Poly d n ℂ =
        Set.range (complexProjectorEmbed d n) \
          (complexProjectorEmbed d n ''
            Set.range (polyLeInclusion (Nat.sub_le d 1) (n := n) (K := ℂ))) := by
      rw [poly_eq_compl_range_polyLeInclusion hd n ℂ]
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_range]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, rfl⟩, fun ⟨q, hq, hqp⟩ ↦
          hp ((isClosedEmbedding_complexProjectorEmbed d n).injective hqp ▸ hq)⟩
      · rintro ⟨⟨p, rfl⟩, hnot⟩
        exact ⟨p, fun hp ↦ hnot ⟨p, hp, rfl⟩, rfl⟩
    rw [himg]
    exact (isSemialgebraic_range_complexProjectorEmbed d n).sdiff
      (isSemialgebraic_complexProjectorEmbed_range_polyLeInclusion (Nat.sub_le d 1) n)

/-- The image of projective multiplication `PolyLe a n K × PolyLe b n K → PolyLe (a + b) n K` is
closed whenever `PolyLe a n K` and `PolyLe b n K` are compact and `PolyLe (a + b) n K` is
Hausdorff. -/
theorem isClosed_range_polyLeMul (a b n : ℕ) (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K]
    [CompactSpace (PolyLe a n K)] [CompactSpace (PolyLe b n K)] :
    IsClosed (Set.range fun pq : PolyLe a n K × PolyLe b n K ↦ polyLeMul pq.1 pq.2) :=
  (isCompact_range (continuous_polyLeMul a b n K)).isClosed

private theorem mem_range_polyLeMul_iff {a b n : ℕ} {K : Type*} [Field K]
    {h : MvPolyLe (a + b) n K} (hh : h ≠ 0) :
    Projectivization.mk K h hh ∈
        Set.range (fun pq : PolyLe a n K × PolyLe b n K ↦ polyLeMul pq.1 pq.2) ↔
      ∃ (f : MvPolyLe a n K) (g : MvPolyLe b n K), f ≠ 0 ∧ g ≠ 0 ∧ h.1 = f.1 * g.1 := by
  constructor
  · rintro ⟨⟨p, q⟩, hpq⟩
    induction p using Projectivization.ind with
    | h f hf =>
      induction q using Projectivization.ind with
      | h g hg =>
        dsimp only at hpq
        rw [polyLeMul_mk, Projectivization.mk_eq_mk_iff] at hpq
        obtain ⟨u, hu⟩ := hpq
        refine ⟨u⁻¹ • f, g, smul_ne_zero (Units.ne_zero u⁻¹) hf, hg, ?_⟩
        have hval : (u : K) • h.1 = f.1 * g.1 := congrArg Subtype.val hu
        change h.1 = ((u⁻¹ : Kˣ) : K) • f.1 * g.1
        rw [smul_mul_assoc, ← hval, smul_smul, Units.inv_mul, one_smul]
  · rintro ⟨f, g, hf, hg, hfg⟩
    refine ⟨(Projectivization.mk K f hf, Projectivization.mk K g hg), ?_⟩
    dsimp only
    rw [polyLeMul_mk]
    congr 1
    exact Subtype.ext hfg.symm

private theorem sum_finMonomLe_add_eq_coeff_mul {a b n : ℕ} {K : Type*} [CommRing K]
    (u : FinMonomLe a n → K) (v : FinMonomLe b n → K) (m : FinMonomLe (a + b) n) :
    (∑ p : FinMonomLe a n, ∑ q : FinMonomLe b n,
      if p.1 + q.1 = m.1 then u p * v q else 0) =
      (((mvPolyLeLinearEquiv a n K).symm u).1 *
        ((mvPolyLeLinearEquiv b n K).symm v).1).coeff m.1 := by
  rw [coeff_mul_eq_sum_finMonomLe, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hp : ((mvPolyLeLinearEquiv a n K).symm u).1.coeff p.1 = u p :=
    congr_fun ((mvPolyLeLinearEquiv a n K).apply_symm_apply u) p
  have hq : ((mvPolyLeLinearEquiv b n K).symm v).1.coeff q.1 = v q :=
    congr_fun ((mvPolyLeLinearEquiv b n K).apply_symm_apply v) q
  rw [hp, hq]

/-- The image of projective multiplication `PolyLe a n ℝ × PolyLe b n ℝ → PolyLe (a + b) n ℝ` is
semialgebraic in the real projector model. -/
theorem isSemialgebraic_realProjectorEmbed_range_polyLeMul (a b n : ℕ) :
    TauCeti.IsSemialgebraic
      (realProjectorEmbed (a + b) n ''
        Set.range (fun pq : PolyLe a n ℝ × PolyLe b n ℝ ↦ polyLeMul pq.1 pq.2)) := by
  classical
  let R : MvPolynomial (FinMonomLe (a + b) n ⊕ (FinMonomLe a n ⊕ FinMonomLe b n)) ℝ :=
    ∑ m : FinMonomLe (a + b) n,
      (MvPolynomial.X (.inl m) -
        ∑ p : FinMonomLe a n, ∑ q : FinMonomLe b n,
          if p.1 + q.1 = m.1 then
            MvPolynomial.X (.inr (.inl p)) * MvPolynomial.X (.inr (.inr q))
          else 0) ^ 2
  let S_joint : Set (FinMonomLe (a + b) n ⊕ (FinMonomLe a n ⊕ FinMonomLe b n) → ℝ) :=
    {x | MvPolynomial.eval x R = 0} ∩
      (⋃ p : FinMonomLe a n, {x | MvPolynomial.eval x (MvPolynomial.X (.inr (.inl p))) ≠ 0}) ∩
      (⋃ q : FinMonomLe b n, {x | MvPolynomial.eval x (MvPolynomial.X (.inr (.inr q))) ≠ 0})
  have hS_joint : TauCeti.IsSemialgebraic S_joint := by
    dsimp only [S_joint]
    exact ((TauCeti.isSemialgebraic_eval_eq_zero R).inter
      (TauCeti.IsSemialgebraic.iUnion fun p ↦ TauCeti.isSemialgebraic_eval_ne_zero _)).inter
      (TauCeti.IsSemialgebraic.iUnion fun q ↦ TauCeti.isSemialgebraic_eval_ne_zero _)
  let C : Set (FinMonomLe (a + b) n → ℝ) :=
    {w | ∃ uv : FinMonomLe a n ⊕ FinMonomLe b n → ℝ, Sum.elim w uv ∈ S_joint}
  have hC : TauCeti.IsSemialgebraic C := hS_joint.setOf_exists_sumElim
  have hC_iff : ∀ w : FinMonomLe (a + b) n → ℝ,
      w ∈ C ↔ ∃ (u : FinMonomLe a n → ℝ) (v : FinMonomLe b n → ℝ),
        u ≠ 0 ∧ v ≠ 0 ∧
        ∀ m : FinMonomLe (a + b) n,
          w m = ∑ p : FinMonomLe a n, ∑ q : FinMonomLe b n,
            if p.1 + q.1 = m.1 then u p * v q else 0 := by
    intro w
    change (∃ uv : FinMonomLe a n ⊕ FinMonomLe b n → ℝ, Sum.elim w uv ∈ S_joint) ↔ _
    simp only [S_joint, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      R, map_sum, map_pow, map_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨uv, ⟨⟨hR0, ⟨p₀, hp₀⟩⟩, ⟨q₀, hq₀⟩⟩⟩
      refine ⟨uv ∘ Sum.inl, uv ∘ Sum.inr, Function.ne_iff.mpr ⟨p₀, hp₀⟩,
        Function.ne_iff.mpr ⟨q₀, hq₀⟩, fun m ↦ ?_⟩
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp
        hR0 m (Finset.mem_univ m)
      have hsub : w m - ∑ p : FinMonomLe a n, ∑ q : FinMonomLe b n,
          (if p.1 + q.1 = m.1 then uv (.inl p) * uv (.inr q) else 0) = 0 := by
        simpa [apply_ite (MvPolynomial.eval (Sum.elim w uv))] using hsq
      exact sub_eq_zero.mp hsub
    · rintro ⟨u, v, hu, hv, hw⟩
      obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hu
      obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hv
      refine ⟨Sum.elim u v, ⟨⟨?_, ⟨p₀, by simpa using hp₀⟩⟩, ⟨q₀, by simpa using hq₀⟩⟩⟩
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [apply_ite (MvPolynomial.eval (Sum.elim w (Sum.elim u v))), hw m]
  refine isSemialgebraic_realProjectorEmbed_image_of_cone hC ?_ ?_
  · intro w hw h0
    obtain ⟨u, v, hu, hv, hw_eq⟩ := (hC_iff w).mp hw
    have hf0 : (mvPolyLeLinearEquiv a n ℝ).symm u ≠ 0 :=
      (map_ne_zero_iff _ (mvPolyLeLinearEquiv a n ℝ).symm.injective).mpr hu
    have hg0 : (mvPolyLeLinearEquiv b n ℝ).symm v ≠ 0 :=
      (map_ne_zero_iff _ (mvPolyLeLinearEquiv b n ℝ).symm.injective).mpr hv
    have hprod0 : ((mvPolyLeLinearEquiv a n ℝ).symm u).1 *
        ((mvPolyLeLinearEquiv b n ℝ).symm v).1 ≠ 0 :=
      mul_ne_zero (Subtype.coe_ne_coe.mpr hf0) (Subtype.coe_ne_coe.mpr hg0)
    have hdeg_le : (((mvPolyLeLinearEquiv a n ℝ).symm u).1 *
        ((mvPolyLeLinearEquiv b n ℝ).symm v).1).totalDegree ≤ a + b :=
      (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add ((mvPolyLeLinearEquiv a n ℝ).symm u).2
          ((mvPolyLeLinearEquiv b n ℝ).symm v).2)
    apply hprod0
    ext s
    by_cases hs : s.sum (fun _ k ↦ k) ≤ a + b
    · have hw0 : w ⟨s, hs⟩ = 0 := by simp [h0]
      rw [hw_eq ⟨s, hs⟩, sum_finMonomLe_add_eq_coeff_mul] at hw0
      simpa using hw0
    · exact MvPolynomial.notMem_support_iff.mp fun hmem ↦
        hs ((MvPolynomial.le_totalDegree hmem).trans hdeg_le)
  · intro w hw
    rw [polyLeEquivProjectivization_symm_mk, mem_range_polyLeMul_iff, hC_iff]
    constructor
    · rintro ⟨f, g, hf, hg, hfg⟩
      refine ⟨mvPolyLeLinearEquiv a n ℝ f, mvPolyLeLinearEquiv b n ℝ g,
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv a n ℝ).injective).mpr hf,
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv b n ℝ).injective).mpr hg, fun m ↦ ?_⟩
      have hm_coeff : ((mvPolyLeLinearEquiv (a + b) n ℝ).symm w).1.coeff m.1 = w m :=
        congr_fun ((mvPolyLeLinearEquiv (a + b) n ℝ).apply_symm_apply w) m
      rw [sum_finMonomLe_add_eq_coeff_mul, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, ← hfg, hm_coeff]
    · rintro ⟨u, v, hu, hv, hw_eq⟩
      refine ⟨(mvPolyLeLinearEquiv a n ℝ).symm u, (mvPolyLeLinearEquiv b n ℝ).symm v,
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv a n ℝ).symm.injective).mpr hu,
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv b n ℝ).symm.injective).mpr hv, ?_⟩
      have hprod_le : (((mvPolyLeLinearEquiv a n ℝ).symm u).1 *
          ((mvPolyLeLinearEquiv b n ℝ).symm v).1).totalDegree ≤ a + b :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add ((mvPolyLeLinearEquiv a n ℝ).symm u).2
            ((mvPolyLeLinearEquiv b n ℝ).symm v).2)
      ext s
      by_cases hs : s.sum (fun _ k ↦ k) ≤ a + b
      · have hm_coeff : ((mvPolyLeLinearEquiv (a + b) n ℝ).symm w).1.coeff s = w ⟨s, hs⟩ :=
          congr_fun ((mvPolyLeLinearEquiv (a + b) n ℝ).apply_symm_apply w) ⟨s, hs⟩
        rw [hm_coeff, hw_eq ⟨s, hs⟩, sum_finMonomLe_add_eq_coeff_mul]
      · have h1 : s ∉ ((mvPolyLeLinearEquiv (a + b) n ℝ).symm w).1.support := fun hmem ↦
          hs ((MvPolynomial.le_totalDegree hmem).trans
            ((mvPolyLeLinearEquiv (a + b) n ℝ).symm w).2)
        have h2 : s ∉ (((mvPolyLeLinearEquiv a n ℝ).symm u).1 *
            ((mvPolyLeLinearEquiv b n ℝ).symm v).1).support := fun hmem ↦
          hs ((MvPolynomial.le_totalDegree hmem).trans hprod_le)
        rw [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2]

/-- The image of projective multiplication `PolyLe a n ℂ × PolyLe b n ℂ → PolyLe (a + b) n ℂ` is
semialgebraic in the Hermitian projector model. -/
theorem isSemialgebraic_complexProjectorEmbed_range_polyLeMul (a b n : ℕ) :
    TauCeti.IsSemialgebraic
      (complexProjectorEmbed (a + b) n ''
        Set.range (fun pq : PolyLe a n ℂ × PolyLe b n ℂ ↦ polyLeMul pq.1 pq.2)) := by
  classical
  let α := FinMonomLe (a + b) n
  let β := FinMonomLe a n ⊕ FinMonomLe b n
  let R : α → MvPolynomial ((α ⊕ β) ⊕ (α ⊕ β)) ℂ := fun m ↦
    MvPolynomial.X (.inl (.inl m)) -
      ∑ p : FinMonomLe a n, ∑ q : FinMonomLe b n,
        if p.1 + q.1 = m.1 then
          MvPolynomial.X (.inl (.inr (.inl p))) * MvPolynomial.X (.inl (.inr (.inr q)))
        else 0
  let fRegroup : (α ⊕ β) ⊕ (α ⊕ β) → (α ⊕ α) ⊕ (β ⊕ β) :=
    Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)
  let S_joint : Set ((α ⊕ α) ⊕ (β ⊕ β) → ℝ) :=
    (⋂ m : α,
      (fun x ↦ x ∘ fRegroup) ⁻¹'
        {a | MvPolynomial.eval
          (Sum.elim (fun k ↦ (a (.inl k) : ℂ) + (a (.inr k) : ℂ) * Complex.I)
            (fun k ↦ star ((a (.inl k) : ℂ) + (a (.inr k) : ℂ) * Complex.I)))
          (R m) = 0}) ∩
      (⋃ p : FinMonomLe a n,
        {x | MvPolynomial.eval x (MvPolynomial.X (.inr (.inl (.inl p)))) ≠ 0} ∪
        {x | MvPolynomial.eval x (MvPolynomial.X (.inr (.inr (.inl p)))) ≠ 0}) ∩
      (⋃ q : FinMonomLe b n,
        {x | MvPolynomial.eval x (MvPolynomial.X (.inr (.inl (.inr q)))) ≠ 0} ∪
        {x | MvPolynomial.eval x (MvPolynomial.X (.inr (.inr (.inr q)))) ≠ 0})
  have hS_joint : TauCeti.IsSemialgebraic S_joint := by
    dsimp only [S_joint]
    exact ((TauCeti.IsSemialgebraic.iInter fun m ↦
        (TauCeti.isSemialgebraic_setOf_eval_sumElim_star_eq_zero
          (R m)).preimage_comp fRegroup).inter
      (TauCeti.IsSemialgebraic.iUnion fun _ ↦
        (TauCeti.isSemialgebraic_eval_ne_zero _).union
          (TauCeti.isSemialgebraic_eval_ne_zero _))).inter
      (TauCeti.IsSemialgebraic.iUnion fun _ ↦
        (TauCeti.isSemialgebraic_eval_ne_zero _).union (TauCeti.isSemialgebraic_eval_ne_zero _))
  let C_real : Set (α ⊕ α → ℝ) :=
    {x | ∃ y : β ⊕ β → ℝ, Sum.elim x y ∈ S_joint}
  have hC_real : TauCeti.IsSemialgebraic C_real := hS_joint.setOf_exists_sumElim
  let C : Set (α → ℂ) := TauCeti.complexToRealPi α ⁻¹' C_real
  have hC : TauCeti.IsSemialgebraic ((TauCeti.complexToRealPi α).symm ⁻¹' C) := by
    convert hC_real using 1
    ext x
    simp [C]
  have hC_iff : ∀ w : α → ℂ,
      w ∈ C ↔ ∃ (u : FinMonomLe a n → ℂ) (v : FinMonomLe b n → ℂ),
        u ≠ 0 ∧ v ≠ 0 ∧
        ∀ m : α,
          w m = ∑ p : FinMonomLe a n, ∑ q : FinMonomLe b n,
            if p.1 + q.1 = m.1 then u p * v q else 0 := by
    intro w
    let xw : α ⊕ α → ℝ := TauCeti.complexToRealPi α w
    change (∃ y : β ⊕ β → ℝ, Sum.elim xw y ∈ S_joint) ↔ _
    constructor
    · rintro ⟨y, hy⟩
      let uv : β → ℂ := (TauCeti.complexToRealPi β).symm y
      have hconv : ∀ m : α,
          MvPolynomial.eval
            (Sum.elim (Sum.elim w uv) fun t ↦ star (Sum.elim w uv t)) (R m) = 0 := by
        intro m
        have hm := hy.1.1
        rw [Set.mem_iInter] at hm
        have hm' := hm m
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hm'
        convert hm' using 1
        refine congr_arg (MvPolynomial.eval · (R m)) ?_
        funext t
        rcases t with (t | t) | (t | t)
        · dsimp only [fRegroup, xw]
          simp only [Sum.elim_inl, Sum.map_inl, Function.comp_apply]
          apply Complex.ext <;> simp
        · dsimp only [fRegroup, uv]
          simp [TauCeti.complexToRealPi_symm_apply]
        · dsimp only [fRegroup, xw]
          simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Function.comp_apply,
            star_add, RCLike.star_def, Complex.conj_ofReal, star_mul', Complex.conj_I, mul_neg]
          apply Complex.ext <;> simp
        · dsimp only [fRegroup, uv]
          simp [TauCeti.complexToRealPi_symm_apply]
      obtain ⟨p₀, hp₀⟩ := Set.mem_iUnion.mp hy.1.2
      obtain ⟨q₀, hq₀⟩ := Set.mem_iUnion.mp hy.2
      have hu0 : uv ∘ Sum.inl ≠ 0 := by
        intro h0
        simp only [Set.mem_union, Set.mem_ofPred_eq, MvPolynomial.eval_X, Sum.elim_inr] at hp₀
        have hp₀_zero := congr_fun h0 p₀
        have hre0 := congr_arg Complex.re hp₀_zero
        have him0 := congr_arg Complex.im hp₀_zero
        rcases hp₀ with hre | him
        · exact hre (by simpa [uv, TauCeti.complexToRealPi_symm_apply] using hre0)
        · exact him (by simpa [uv, TauCeti.complexToRealPi_symm_apply] using him0)
      have hv0 : uv ∘ Sum.inr ≠ 0 := by
        intro h0
        simp only [Set.mem_union, Set.mem_ofPred_eq, MvPolynomial.eval_X, Sum.elim_inr] at hq₀
        have hq₀_zero := congr_fun h0 q₀
        have hre0 := congr_arg Complex.re hq₀_zero
        have him0 := congr_arg Complex.im hq₀_zero
        rcases hq₀ with hre | him
        · exact hre (by simpa [uv, TauCeti.complexToRealPi_symm_apply] using hre0)
        · exact him (by simpa [uv, TauCeti.complexToRealPi_symm_apply] using him0)
      refine ⟨uv ∘ Sum.inl, uv ∘ Sum.inr, hu0, hv0, fun m ↦ ?_⟩
      have hm0 := hconv m
      simp only [R, map_sub, map_sum, MvPolynomial.eval_X, Sum.elim_inl] at hm0
      rw [sub_eq_zero] at hm0
      rw [hm0]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp
    · rintro ⟨u, v, hu, hv, hw⟩
      let y : β ⊕ β → ℝ := TauCeti.complexToRealPi β (Sum.elim u v)
      obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hu
      obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hv
      refine ⟨y, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · rw [Set.mem_iInter]
        intro m
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        let a_xy : (α ⊕ β) ⊕ (α ⊕ β) → ℝ := Sum.elim xw y ∘ fRegroup
        have heval_eq : MvPolynomial.eval (Sum.elim
              (fun k ↦ (a_xy (.inl k) : ℂ) + a_xy (.inr k) * Complex.I)
              (fun k ↦ star ((a_xy (.inl k) : ℂ) + a_xy (.inr k) * Complex.I))) (R m) =
            MvPolynomial.eval (Sum.elim (Sum.elim w (Sum.elim u v))
              fun t ↦ star (Sum.elim w (Sum.elim u v) t)) (R m) := by
          refine congr_arg (MvPolynomial.eval · (R m)) ?_
          funext t
          rcases t with (t | t) | (t | t)
          · dsimp only [a_xy, fRegroup, xw]
            simp only [Sum.elim_inl, Sum.map_inl, Function.comp_apply]
            apply Complex.ext <;> simp
          · dsimp only [a_xy, fRegroup, y]
            simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inr, Function.comp_apply,
              TauCeti.complexToRealPi_apply]
            apply Complex.ext <;> simp
          · dsimp only [a_xy, fRegroup, xw]
            simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Function.comp_apply,
              star_add, RCLike.star_def, Complex.conj_ofReal, star_mul',
              Complex.conj_I, mul_neg]
            apply Complex.ext <;> simp
          · dsimp only [a_xy, fRegroup, y]
            simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inr, Function.comp_apply,
              TauCeti.complexToRealPi_apply, star_add, RCLike.star_def,
              Complex.conj_ofReal, star_mul', Complex.conj_I, mul_neg]
            apply Complex.ext <;> simp
        rw [heval_eq]
        simp only [R, map_sub, map_sum, MvPolynomial.eval_X, Sum.elim_inl, sub_eq_zero, hw m]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> simp
      · refine Set.mem_iUnion.mpr ⟨p₀, ?_⟩
        simp only [Set.mem_union, Set.mem_ofPred_eq, MvPolynomial.eval_X, Sum.elim_inr, y,
          TauCeti.complexToRealPi_apply, Sum.elim_inl]
        by_contra hnot
        push Not at hnot
        exact hp₀ (Complex.ext hnot.1 hnot.2)
      · refine Set.mem_iUnion.mpr ⟨q₀, ?_⟩
        simp only [Set.mem_union, Set.mem_ofPred_eq, MvPolynomial.eval_X, Sum.elim_inr, y,
          TauCeti.complexToRealPi_apply, Sum.elim_inr]
        by_contra hnot
        push Not at hnot
        exact hq₀ (Complex.ext hnot.1 hnot.2)
  refine isSemialgebraic_complexProjectorEmbed_image_of_cone hC ?_ ?_
  · intro w hw h0
    obtain ⟨u, v, hu, hv, hw_eq⟩ := (hC_iff w).mp hw
    have hf0 : (mvPolyLeLinearEquiv a n ℂ).symm u ≠ 0 :=
      (map_ne_zero_iff _ (mvPolyLeLinearEquiv a n ℂ).symm.injective).mpr hu
    have hg0 : (mvPolyLeLinearEquiv b n ℂ).symm v ≠ 0 :=
      (map_ne_zero_iff _ (mvPolyLeLinearEquiv b n ℂ).symm.injective).mpr hv
    have hprod0 : ((mvPolyLeLinearEquiv a n ℂ).symm u).1 *
        ((mvPolyLeLinearEquiv b n ℂ).symm v).1 ≠ 0 :=
      mul_ne_zero (Subtype.coe_ne_coe.mpr hf0) (Subtype.coe_ne_coe.mpr hg0)
    have hdeg_le : (((mvPolyLeLinearEquiv a n ℂ).symm u).1 *
        ((mvPolyLeLinearEquiv b n ℂ).symm v).1).totalDegree ≤ a + b :=
      (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add ((mvPolyLeLinearEquiv a n ℂ).symm u).2
          ((mvPolyLeLinearEquiv b n ℂ).symm v).2)
    apply hprod0
    ext s
    by_cases hs : s.sum (fun _ k ↦ k) ≤ a + b
    · have hw0 : w ⟨s, hs⟩ = 0 := by simp [h0]
      rw [hw_eq ⟨s, hs⟩, sum_finMonomLe_add_eq_coeff_mul] at hw0
      simpa using hw0
    · exact MvPolynomial.notMem_support_iff.mp fun hmem ↦
        hs ((MvPolynomial.le_totalDegree hmem).trans hdeg_le)
  · intro w hw
    rw [polyLeEquivProjectivization_symm_mk, mem_range_polyLeMul_iff, hC_iff]
    constructor
    · rintro ⟨f, g, hf, hg, hfg⟩
      refine ⟨mvPolyLeLinearEquiv a n ℂ f, mvPolyLeLinearEquiv b n ℂ g,
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv a n ℂ).injective).mpr hf,
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv b n ℂ).injective).mpr hg, fun m ↦ ?_⟩
      have hm_coeff : ((mvPolyLeLinearEquiv (a + b) n ℂ).symm w).1.coeff m.1 = w m :=
        congr_fun ((mvPolyLeLinearEquiv (a + b) n ℂ).apply_symm_apply w) m
      rw [sum_finMonomLe_add_eq_coeff_mul, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, ← hfg, hm_coeff]
    · rintro ⟨u, v, hu, hv, hw_eq⟩
      refine ⟨(mvPolyLeLinearEquiv a n ℂ).symm u, (mvPolyLeLinearEquiv b n ℂ).symm v,
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv a n ℂ).symm.injective).mpr hu,
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv b n ℂ).symm.injective).mpr hv, ?_⟩
      have hprod_le : (((mvPolyLeLinearEquiv a n ℂ).symm u).1 *
          ((mvPolyLeLinearEquiv b n ℂ).symm v).1).totalDegree ≤ a + b :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add ((mvPolyLeLinearEquiv a n ℂ).symm u).2
            ((mvPolyLeLinearEquiv b n ℂ).symm v).2)
      ext s
      by_cases hs : s.sum (fun _ k ↦ k) ≤ a + b
      · have hm_coeff : ((mvPolyLeLinearEquiv (a + b) n ℂ).symm w).1.coeff s = w ⟨s, hs⟩ :=
          congr_fun ((mvPolyLeLinearEquiv (a + b) n ℂ).apply_symm_apply w) ⟨s, hs⟩
        rw [hm_coeff, hw_eq ⟨s, hs⟩, sum_finMonomLe_add_eq_coeff_mul]
      · have h1 : s ∉ ((mvPolyLeLinearEquiv (a + b) n ℂ).symm w).1.support := fun hmem ↦
          hs ((MvPolynomial.le_totalDegree hmem).trans
            ((mvPolyLeLinearEquiv (a + b) n ℂ).symm w).2)
        have h2 : s ∉ (((mvPolyLeLinearEquiv a n ℂ).symm u).1 *
            ((mvPolyLeLinearEquiv b n ℂ).symm v).1).support := fun hmem ↦
          hs ((MvPolynomial.le_totalDegree hmem).trans hprod_le)
        rw [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2]

/-- Decomposition of the non-irreducible locus `PolyLe d n K \ Irr d n K` (`1 ≤ d`) as the union
of the lower-degree locus `PolyLe (d - 1) n K` and the images of projective multiplication
`PolyLe a n K × PolyLe (d - a) n K → PolyLe d n K` for `1 ≤ a ≤ d - 1`. -/
theorem compl_irr_eq_union_polyLeInclusion_mul {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (K : Type*) [Field K] :
    (Irr d n K)ᶜ =
      Set.range (polyLeInclusion (Nat.sub_le d 1) (n := n) (K := K)) ∪
        ⋃ a ∈ Finset.Icc (1 : ℕ) (d - 1),
          Set.range fun pq : PolyLe a n K × PolyLe (d - a) n K ↦
            polyLeInclusion (le_of_eq (Nat.add_sub_of_le (by
              have ha' : 1 ≤ a ∧ a ≤ d - 1 := Finset.mem_Icc.mp ‹_›
              omega : a ≤ d)))
              (polyLeMul pq.1 pq.2) := by
  ext p
  induction p using Projectivization.ind with
  | h h hh =>
    simp only [Set.mem_compl_iff, mk_mem_irr_iff, not_and, Set.mem_union,
      mem_range_polyLeInclusion_iff (Nat.sub_le d 1) hh, Set.mem_iUnion, Finset.mem_Icc,
      Set.mem_range]
    have hh0 : h.1 ≠ 0 := Subtype.coe_ne_coe.mpr hh
    constructor
    · intro hnot
      by_cases hdeg : h.1.totalDegree = d
      · right
        have hirr : ¬ Irreducible h.1 := hnot hdeg
        have hunit : ¬ IsUnit h.1 := fun hu ↦ by
          have h0 := totalDegree_eq_zero_of_isUnit hu
          omega
        rw [irreducible_iff, not_and_or] at hirr
        rcases hirr with hnu | hnot_f
        · exact absurd hunit hnu
        · push Not at hnot_f
          obtain ⟨f, g, hfg, hnot_u1, hnot_u2⟩ := hnot_f
          have hf0 : f ≠ 0 := fun h0 ↦ hh0 (by simp [hfg, h0])
          have hg0 : g ≠ 0 := fun h0 ↦ hh0 (by simp [hfg, h0])
          have hf1 : 1 ≤ f.totalDegree := one_le_totalDegree_of_not_isUnit hf0 hnot_u1
          have hg1 : 1 ≤ g.totalDegree := one_le_totalDegree_of_not_isUnit hg0 hnot_u2
          have hsum : f.totalDegree + g.totalDegree = d := by
            rw [← MvPolynomial.totalDegree_mul_of_isDomain hf0 hg0, ← hfg, hdeg]
          let a : ℕ := f.totalDegree
          have ha_icc : 1 ≤ a ∧ a ≤ d - 1 := ⟨hf1, by omega⟩
          let f' : MvPolyLe a n K := ⟨f, by change f.totalDegree ≤ a; exact le_rfl⟩
          let g' : MvPolyLe (d - a) n K := ⟨g, by change g.totalDegree ≤ d - a; omega⟩
          have hf'0 : f' ≠ 0 := Subtype.coe_ne_coe.mp hf0
          have hg'0 : g' ≠ 0 := Subtype.coe_ne_coe.mp hg0
          refine ⟨a, ha_icc, (Projectivization.mk K f' hf'0, Projectivization.mk K g' hg'0), ?_⟩
          dsimp only
          rw [polyLeMul_mk, polyLeInclusion_mk]
          congr 1
          exact Subtype.ext hfg.symm
      · left
        have hle : h.1.totalDegree ≤ d := h.2
        omega
    · rintro (hle | ⟨a, ha, ⟨p₁, p₂⟩, hpq⟩) hdeg
      · omega
      · induction p₁ using Projectivization.ind with
        | h f hf =>
          induction p₂ using Projectivization.ind with
          | h g hg =>
            dsimp only at hpq
            rw [polyLeMul_mk, polyLeInclusion_mk, Projectivization.mk_eq_mk_iff] at hpq
            obtain ⟨u, hu⟩ := hpq
            have hval : (u : K) • h.1 = f.1 * g.1 := congrArg Subtype.val hu
            have hdeg_fg : f.1.totalDegree + g.1.totalDegree = d := by
              have hf0 : f.1 ≠ 0 := Subtype.coe_ne_coe.mpr hf
              have hg0 : g.1 ≠ 0 := Subtype.coe_ne_coe.mpr hg
              rw [← MvPolynomial.totalDegree_mul_of_isDomain hf0 hg0, ← hval,
                totalDegree_units_smul_eq u, hdeg]
            have ha1 := ha.1
            have ha2 := ha.2
            have ha_le : a ≤ d := by omega
            have hf_le : f.1.totalDegree ≤ a := f.2
            have hg_le : g.1.totalDegree ≤ d - a := g.2
            have hf_eq : f.1.totalDegree = a := by omega
            have hg_eq : g.1.totalDegree = d - a := by omega
            have hf_not_u : ¬ IsUnit f.1 := fun hu' ↦ by
              have h0 := totalDegree_eq_zero_of_isUnit hu'
              omega
            have hg_not_u : ¬ IsUnit g.1 := fun hu' ↦ by
              have h0 := totalDegree_eq_zero_of_isUnit hu'
              omega
            intro hirr
            have hirr' : Irreducible ((u : K) • h.1) :=
              (irreducible_units_smul_iff_eq u h.1).mpr hirr
            rw [hval] at hirr'
            rcases hirr'.isUnit_or_isUnit rfl with hu1 | hu2
            · exact hf_not_u hu1
            · exact hg_not_u hu2

/-- The non-irreducible locus `(Irr d n K)ᶜ` is closed in `PolyLe d n K`. -/
theorem isClosed_compl_irr (d n : ℕ) (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K]
    [CompactSpace (ℙ K (FinMonomLe d n → K))] :
    IsClosed ((Irr d n K)ᶜ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [irr_zero_eq_empty, Set.compl_empty]
    exact isClosed_univ
  · rw [compl_irr_eq_union_polyLeInclusion_mul hd n K]
    refine (isClosed_range_polyLeInclusion (Nat.sub_le d 1)).union ?_
    have hfin_cl : ∀ s : Finset ℕ, (hs : ∀ a ∈ s, a ≤ d) →
        IsClosed (⋃ a ∈ s,
          Set.range fun pq : PolyLe a n K × PolyLe (d - a) n K ↦
            polyLeInclusion (le_of_eq (Nat.add_sub_of_le (hs a ‹_›)))
              (polyLeMul pq.1 pq.2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
        refine IsClosed.union ?_ (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
        have ha_le : a ≤ d := hs a (Finset.mem_insert_self a s)
        have hcomp_a : CompactSpace (PolyLe a n K) :=
          compactSpace_polyLe_of_le ha_le n K
        have hcomp_da : CompactSpace (PolyLe (d - a) n K) :=
          compactSpace_polyLe_of_le (by omega : d - a ≤ d) n K
        have hcont : Continuous fun pq : PolyLe a n K × PolyLe (d - a) n K ↦
            polyLeInclusion (le_of_eq (Nat.add_sub_of_le ha_le))
              (polyLeMul pq.1 pq.2) :=
          (continuous_polyLeInclusion _).comp (continuous_polyLeMul a (d - a) n K)
        exact (isCompact_range hcont).isClosed
    exact hfin_cl _ fun a ha ↦ by have := Finset.mem_Icc.mp ha; omega

/-- `Irr d n K` is open in `PolyLe d n K`. -/
theorem isOpen_irr (d n : ℕ) (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K]
    [CompactSpace (ℙ K (FinMonomLe d n → K))] :
    IsOpen (Irr d n K) :=
  isClosed_compl_iff.mp (isClosed_compl_irr d n K)

private lemma isSemialgebraic_realProjectorEmbed_range_polyLeInclusion_mul
    {a b d n : ℕ} (hab : a + b = d) :
    TauCeti.IsSemialgebraic (realProjectorEmbed d n ''
      Set.range fun pq : PolyLe a n ℝ × PolyLe b n ℝ ↦
        polyLeInclusion (le_of_eq hab) (polyLeMul pq.1 pq.2)) := by
  subst hab
  convert isSemialgebraic_realProjectorEmbed_range_polyLeMul a b n using 2
  ext p
  simp [polyLeInclusion_self_eq_id]

private lemma isSemialgebraic_complexProjectorEmbed_range_polyLeInclusion_mul
    {a b d n : ℕ} (hab : a + b = d) :
    TauCeti.IsSemialgebraic (complexProjectorEmbed d n ''
      Set.range fun pq : PolyLe a n ℂ × PolyLe b n ℂ ↦
        polyLeInclusion (le_of_eq hab) (polyLeMul pq.1 pq.2)) := by
  subst hab
  convert isSemialgebraic_complexProjectorEmbed_range_polyLeMul a b n using 2
  ext p
  simp [polyLeInclusion_self_eq_id]

/-- In the real projector model, the non-irreducible locus `realProjectorEmbed d n '' (Irr d n ℝ)ᶜ`
is closed and semialgebraic. -/
theorem isClosed_realProjectorEmbed_compl_irr (d n : ℕ) :
    IsClosed (realProjectorEmbed d n '' (Irr d n ℝ)ᶜ) :=
  (isClosedEmbedding_realProjectorEmbed d n).isClosedMap _ (isClosed_compl_irr d n ℝ)

theorem isSemialgebraic_realProjectorEmbed_compl_irr (d n : ℕ) :
    TauCeti.IsSemialgebraic (realProjectorEmbed d n '' (Irr d n ℝ)ᶜ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [irr_zero_eq_empty, Set.compl_empty, Set.image_univ]
    exact isSemialgebraic_range_realProjectorEmbed 0 n
  · rw [compl_irr_eq_union_polyLeInclusion_mul hd n ℝ, Set.image_union, Set.image_iUnion₂]
    refine (isSemialgebraic_realProjectorEmbed_range_polyLeInclusion (Nat.sub_le d 1) n).union ?_
    have hfin_sa : ∀ s : Finset ℕ, (hs : ∀ a ∈ s, a ≤ d) →
        TauCeti.IsSemialgebraic (⋃ a ∈ s,
          realProjectorEmbed d n ''
            Set.range fun pq : PolyLe a n ℝ × PolyLe (d - a) n ℝ ↦
              polyLeInclusion (le_of_eq (Nat.add_sub_of_le (hs a ‹_›)))
                (polyLeMul pq.1 pq.2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
        exact TauCeti.isSemialgebraic_empty
      | insert a s ha ih =>
        intro hs
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
        refine TauCeti.IsSemialgebraic.union ?_ (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
        exact isSemialgebraic_realProjectorEmbed_range_polyLeInclusion_mul
          (Nat.add_sub_of_le (hs a (Finset.mem_insert_self a s)))
    exact hfin_sa _ fun a ha ↦ by have := Finset.mem_Icc.mp ha; omega

/-- In the real projector model, `Irr d n ℝ` embeds as a semialgebraic set. -/
theorem isSemialgebraic_realProjectorEmbed_irr (d n : ℕ) :
    TauCeti.IsSemialgebraic (realProjectorEmbed d n '' Irr d n ℝ) := by
  have hcomp : realProjectorEmbed d n '' Irr d n ℝ =
      Set.range (realProjectorEmbed d n) \ (realProjectorEmbed d n '' (Irr d n ℝ)ᶜ) := by
    ext x
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_range, Set.mem_compl_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, fun ⟨q, hq, hqp⟩ ↦
        hq ((isClosedEmbedding_realProjectorEmbed d n).injective hqp ▸ hp)⟩
    · rintro ⟨⟨p, rfl⟩, hnot⟩
      refine ⟨p, ?_, rfl⟩
      by_contra hp
      exact hnot ⟨p, hp, rfl⟩
  rw [hcomp]
  exact (isSemialgebraic_range_realProjectorEmbed d n).sdiff
    (isSemialgebraic_realProjectorEmbed_compl_irr d n)

/-- In the Hermitian projector model, the non-irreducible locus
`complexProjectorEmbed d n '' (Irr d n ℂ)ᶜ` is closed and semialgebraic. -/
theorem isClosed_complexProjectorEmbed_compl_irr (d n : ℕ) :
    IsClosed (complexProjectorEmbed d n '' (Irr d n ℂ)ᶜ) :=
  (isClosedEmbedding_complexProjectorEmbed d n).isClosedMap _ (isClosed_compl_irr d n ℂ)

theorem isSemialgebraic_complexProjectorEmbed_compl_irr (d n : ℕ) :
    TauCeti.IsSemialgebraic (complexProjectorEmbed d n '' (Irr d n ℂ)ᶜ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [irr_zero_eq_empty, Set.compl_empty, Set.image_univ]
    exact isSemialgebraic_range_complexProjectorEmbed 0 n
  · rw [compl_irr_eq_union_polyLeInclusion_mul hd n ℂ, Set.image_union, Set.image_iUnion₂]
    refine (isSemialgebraic_complexProjectorEmbed_range_polyLeInclusion
      (Nat.sub_le d 1) n).union ?_
    have hfin_sa : ∀ s : Finset ℕ, (hs : ∀ a ∈ s, a ≤ d) →
        TauCeti.IsSemialgebraic (⋃ a ∈ s,
          complexProjectorEmbed d n ''
            Set.range fun pq : PolyLe a n ℂ × PolyLe (d - a) n ℂ ↦
              polyLeInclusion (le_of_eq (Nat.add_sub_of_le (hs a ‹_›)))
                (polyLeMul pq.1 pq.2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
        exact TauCeti.isSemialgebraic_empty
      | insert a s ha ih =>
        intro hs
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
        refine TauCeti.IsSemialgebraic.union ?_ (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
        exact isSemialgebraic_complexProjectorEmbed_range_polyLeInclusion_mul
          (Nat.add_sub_of_le (hs a (Finset.mem_insert_self a s)))
    exact hfin_sa _ fun a ha ↦ by have := Finset.mem_Icc.mp ha; omega

/-- In the Hermitian projector model, `Irr d n ℂ` embeds as a semialgebraic set. -/
theorem isSemialgebraic_complexProjectorEmbed_irr (d n : ℕ) :
    TauCeti.IsSemialgebraic (complexProjectorEmbed d n '' Irr d n ℂ) := by
  have hcomp : complexProjectorEmbed d n '' Irr d n ℂ =
      Set.range (complexProjectorEmbed d n) \ (complexProjectorEmbed d n '' (Irr d n ℂ)ᶜ) := by
    ext x
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_range, Set.mem_compl_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, fun ⟨q, hq, hqp⟩ ↦
        hq ((isClosedEmbedding_complexProjectorEmbed d n).injective hqp ▸ hp)⟩
    · rintro ⟨⟨p, rfl⟩, hnot⟩
      refine ⟨p, ?_, rfl⟩
      by_contra hp
      exact hnot ⟨p, hp, rfl⟩
  rw [hcomp]
  exact (isSemialgebraic_range_complexProjectorEmbed d n).sdiff
    (isSemialgebraic_complexProjectorEmbed_compl_irr d n)

end Papers.arxiv_2011_05572
