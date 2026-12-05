module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, P. Sam Johnson,
   "Factorable Weak Operator-Valued Frames", arXiv:2011.05875, https://arxiv.org/abs/2011.05875.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05875.GroupLikeFrames

/-!
# Group-Like Frame Counterexamples and Projective Weyl–Pauli Witness

Explicit sharpness and boundary counterexamples and non-vacuity witnesses accompanying Section 5 of
`arXiv:2011.05875v1` (*Factorable Weak Operator-Valued Frames* by K. Mahesh Krishna and P. Sam
Johnson), formalized under standard Lean axioms:

- `thm55Sharpness_not_exists_unitaryRep_trivial`: sharpness of `[Nontrivial H₀]` in Theorem 5.5
  (`IsParsevalFactorableWeakOVF.exists_groupLikeUnitaryRep_iff`) on `H₀ = EuclideanSpace ℂ (Fin 0)`
  and `l804CounterexampleSet`.
- `cor56iiCounterexampleA`, `cor56iiCounterexamplePsi`, `cor56ii_literal_counterexample`:
  explicit counterexample on `EuclideanSpace ℂ (Fin 2)` for the un-starred display in
  Corollary 5.6(ii) while satisfying every hypothesis including
  `Function.Injective (ovfAnalysis A).adjoint`.
- `pauliXCLM`, `pauliZCLM`, `pauliXZCLM`, `pauliXOp`, `pauliZOp`, `pauliXZOp`,
  `pauliGroupLikeSet`, `isGroupLikeUnitarySystem_pauliGroupLikeSet`,
  `pauliGroupLikePhase_nontrivial`, `pauliWitness_nonvacuity`: four-element genuinely projective
  (non-subgroup) Weyl–Pauli group-like unitary system `{I, X, Z, X Z}` on
  `EuclideanSpace ℂ (Fin 2)` with nontrivial phase cocycle $f(Z X) = -1$ and a Parseval group-like
  operator frame generator with injective `(ovfAnalysis _).adjoint` verifying Theorem 5.5 jointly
  on a non-subgroup projective system.

## Source correspondence

Accompanies `FACTORABLE.tex` Section 5 (lines 816–927).

## Formalization notes

- `thm55Sharpness_not_exists_unitaryRep_trivial` witnesses sharpness of `[Nontrivial H₀]` in
  Theorem 5.5.
- `cor56ii_literal_counterexample` witnesses the need for the trailing adjoint $*$ on $S_{A, \Psi}$
  in Corollary 5.6(ii) on `l804CounterexampleSet` with frame operator
  $S_{A, \Psi} = i I_{\mathbb{C}^2}$.
-/

public section

namespace Papers.arxiv_2011_05875

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

/-! ### 1. Sharpness Witness for `[Nontrivial H₀]` in Theorem 5.5 -/

section Theorem55Sharpness

/-- Sharpness witness for `[Nontrivial H₀]` in Theorem 5.5: when `H₀ = EuclideanSpace ℂ (Fin 0)`
(trivial target space) and `H = EuclideanSpace ℂ (Fin 0)`, `(A, A)` for `A ≡ 0` on the
two-element group-like unitary system `l804CounterexampleSet` is a Parseval factorable weak OVF
with `(ovfAnalysis A).adjoint` injective and satisfies all three kernel-invariance equations, yet
NO unitary representation `π` of `l804CounterexampleSet` on `H` exists (since `unitary (H →L[ℂ] H)`
has only 1 element whereas `l804CounterexampleSet` has 2). -/
theorem thm55Sharpness_not_exists_unitaryRep_trivial :
    let U := l804CounterexampleSet
    let hU := isGroupLikeUnitarySystem_l804CounterexampleSet
    let A : ↥U → EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0) := fun _ ↦ 0
    IsParsevalFactorableWeakOVF A A ∧
      Function.Injective (ovfAnalysis A).adjoint ∧
      (∀ u v w : ↥U,
        (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
            (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint =
          ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : ℂ) *
            star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : ℂ)) •
            ((A v).comp (A w).adjoint)) ∧
      ¬ (∃ π : ↥U → unitary (EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0)),
        IsGroupLikeUnitaryRep hU π) := by
  intro U hU A
  have hsub_H0 : Subsingleton (EuclideanSpace ℂ (Fin 0)) := by
    refine ⟨fun x y ↦ ?_⟩
    ext i
    exact Fin.elim0 i
  have hsub_tens : Subsingleton
      (HilbertTensor ℂ (lp (fun _ : ↥l804CounterexampleSet ↦ ℂ) 2)
        (EuclideanSpace ℂ (Fin 0))) := by
    refine ⟨fun x y ↦ ?_⟩
    have hid : ContinuousLinearMap.id ℂ
        (HilbertTensor ℂ (lp (fun _ : ↥l804CounterexampleSet ↦ ℂ) 2)
          (EuclideanSpace ℂ (Fin 0))) = 0 :=
      HilbertTensor.hom_ext fun a b ↦ by
        have hb : b = 0 := Subsingleton.elim b 0
        have ha : ContinuousLinearMap.id ℂ
            (HilbertTensor ℂ (lp (fun _ : ↥l804CounterexampleSet ↦ ℂ) 2)
              (EuclideanSpace ℂ (Fin 0)))
            (HilbertTensor.tmul ℂ a b) = HilbertTensor.tmul ℂ a 0 :=
          (ContinuousLinearMap.id_apply (HilbertTensor.tmul ℂ a b)).trans
            (congrArg (HilbertTensor.tmul ℂ a) hb)
        exact ha.trans (HilbertTensor.tmul_zero (𝕜 := ℂ) a)
    have hx : x = 0 := by
      calc x = ContinuousLinearMap.id ℂ _ x := (ContinuousLinearMap.id_apply x).symm
        _ = (0 : HilbertTensor ℂ (lp (fun _ : ↥l804CounterexampleSet ↦ ℂ) 2)
            (EuclideanSpace ℂ (Fin 0)) →L[ℂ]
            HilbertTensor ℂ (lp (fun _ : ↥l804CounterexampleSet ↦ ℂ) 2)
            (EuclideanSpace ℂ (Fin 0))) x := congrArg (fun T ↦ T x) hid
        _ = 0 := rfl
    have hy : y = 0 := by
      calc y = ContinuousLinearMap.id ℂ _ y := (ContinuousLinearMap.id_apply y).symm
        _ = (0 : HilbertTensor ℂ (lp (fun _ : ↥l804CounterexampleSet ↦ ℂ) 2)
            (EuclideanSpace ℂ (Fin 0)) →L[ℂ]
            HilbertTensor ℂ (lp (fun _ : ↥l804CounterexampleSet ↦ ℂ) 2)
            (EuclideanSpace ℂ (Fin 0))) y := congrArg (fun T ↦ T y) hid
        _ = 0 := rfl
    exact hx.trans hy.symm
  have hBess : IsGBessel (fun (_ : ↥l804CounterexampleSet) ↦
      (0 : EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0))) := by
    rw [isGBessel_iff]
    refine ⟨0, isGBesselWithBound_iff.mpr ⟨le_rfl, fun x ↦ ?_⟩⟩
    simp only [zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, tsum_zero, zero_mul, summable_zero, le_refl, and_self]
  have hFrame : ovfFrameOp
      (fun (_ : ↥l804CounterexampleSet) ↦
        (0 : EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0)))
      (fun (_ : ↥l804CounterexampleSet) ↦
        (0 : EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0))) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 0)) := Subsingleton.elim _ _
  have hParseval : IsParsevalFactorableWeakOVF A A :=
    isParsevalFactorableWeakOVF_iff.mpr ⟨hBess, hBess, hFrame⟩
  have hinj : Function.Injective (ovfAnalysis A).adjoint := fun x y _ ↦
    Subsingleton.elim x y
  have hinv : ∀ u v w : ↥U,
      (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : ℂ) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : ℂ)) •
          ((A v).comp (A w).adjoint) := fun _ _ _ ↦ Subsingleton.elim _ _
  have hnot_rep : ¬ (∃ π : ↥U → unitary (EuclideanSpace ℂ (Fin 0) →L[ℂ]
      EuclideanSpace ℂ (Fin 0)), IsGroupLikeUnitaryRep hU π) := by
    rintro ⟨π, hπ⟩
    have hsub_end : Subsingleton
        (unitary (EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0))) := by
      refine ⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    have h1 : (⟨1, mem_l804CounterexampleSet_one⟩ : ↥l804CounterexampleSet) =
        ⟨l804CounterexampleZOp, mem_l804CounterexampleSet_zop⟩ :=
      ((isGroupLikeUnitaryRep_def hU π).mp hπ).1 (Subsingleton.elim _ _)
    have h1val : (1 : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
        l804CounterexampleZOp := congrArg Subtype.val h1
    exact absurd h1val.symm (by
      intro h0
      have hev := DFunLike.congr_fun (congrArg Subtype.val h0) (EuclideanSpace.single 1 (1 : ℂ))
      have hval := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hev
      simp [ContinuousLinearMap.one_def] at hval
      norm_num at hval)
  exact ⟨hParseval, hinj, hinv, hnot_rep⟩

end Theorem55Sharpness

/-! ### 2. Counterexample to Literal Un-Starred Corollary 5.6(ii) -/

section Cor56iiCounterexample

private noncomputable def coordCLM (k : Fin 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  innerSL ℂ (EuclideanSpace.single k (1 : ℂ))

@[simp, grind =] private lemma coordCLM_apply (k : Fin 2) (x : EuclideanSpace ℂ (Fin 2)) :
    coordCLM k x = x k := by
  simp [coordCLM, EuclideanSpace.inner_single_left]

private lemma adjoint_coordCLM_apply (k : Fin 2) (c : ℂ) :
    (coordCLM k).adjoint c = EuclideanSpace.single k c := by
  refine ext_inner_right ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, coordCLM_apply, EuclideanSpace.inner_single_left,
    RCLike.inner_apply, mul_comm]

private lemma euclideanSpace_single_apply (k i : Fin 2) (c : ℂ) :
    (EuclideanSpace.single k c : EuclideanSpace ℂ (Fin 2)) i = if i = k then c else 0 := by
  simp [EuclideanSpace.single]

/-- First family of the Corollary 5.6(ii) counterexample on `l804CounterexampleSet` with
`H = EuclideanSpace ℂ (Fin 2)` and `H₀ = ℂ`: `A_I x = i x₀`, `A_Z x = i x₁`. -/
noncomputable def cor56iiCounterexampleA (u : ↥l804CounterexampleSet) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := by
  classical
  exact Complex.I • (if u.1 = 1 then coordCLM 0 else coordCLM 1)

/-- Second family of the Corollary 5.6(ii) counterexample on `l804CounterexampleSet` with
`H = EuclideanSpace ℂ (Fin 2)` and `H₀ = ℂ`: `Ψ_I x = x₀`, `Ψ_Z x = x₁`. -/
noncomputable def cor56iiCounterexamplePsi (u : ↥l804CounterexampleSet) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := by
  classical
  exact if u.1 = 1 then coordCLM 0 else coordCLM 1

private noncomputable def cor56iiU0 : ↥l804CounterexampleSet :=
  ⟨1, mem_l804CounterexampleSet_one⟩

private noncomputable def cor56iiUZ : ↥l804CounterexampleSet :=
  ⟨l804CounterexampleZOp, mem_l804CounterexampleSet_zop⟩

private lemma cor56iiU0_ne_cor56iiUZ : cor56iiU0 ≠ cor56iiUZ := by
  intro heq
  have h0 : (1 : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
      l804CounterexampleZOp := congrArg Subtype.val heq
  have h1' := DFunLike.congr_fun (congrArg Subtype.val h0) (EuclideanSpace.single 1 (1 : ℂ))
  have hval := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h1'
  simp [ContinuousLinearMap.one_def] at hval
  norm_num at hval

private lemma eq_cor56iiU0_or_cor56iiUZ (u : ↥l804CounterexampleSet) :
    u = cor56iiU0 ∨ u = cor56iiUZ := by
  rcases mem_l804CounterexampleSet_iff.mp u.2 with hu1 | huZ'
  · exact Or.inl (Subtype.ext hu1)
  · exact Or.inr (Subtype.ext huZ')

private lemma cor56iiCounterexampleA_u0 :
    cor56iiCounterexampleA cor56iiU0 = Complex.I • coordCLM 0 := by
  classical
  change Complex.I • (if (cor56iiU0.1 = 1) then coordCLM 0 else coordCLM 1) =
    Complex.I • coordCLM 0
  have h1 : cor56iiU0.1 = 1 := rfl
  simp [h1]

private lemma cor56iiCounterexampleA_uZ :
    cor56iiCounterexampleA cor56iiUZ = Complex.I • coordCLM 1 := by
  classical
  have hne : cor56iiUZ.1 ≠ 1 := fun heq ↦ cor56iiU0_ne_cor56iiUZ (Subtype.ext heq.symm)
  change Complex.I • (if (cor56iiUZ.1 = 1) then coordCLM 0 else coordCLM 1) =
    Complex.I • coordCLM 1
  simp [hne]

private lemma cor56iiCounterexamplePsi_u0 :
    cor56iiCounterexamplePsi cor56iiU0 = coordCLM 0 := by
  classical
  change (if (cor56iiU0.1 = 1) then coordCLM 0 else coordCLM 1) = coordCLM 0
  have h1 : cor56iiU0.1 = 1 := rfl
  simp [h1]

private lemma cor56iiCounterexamplePsi_uZ :
    cor56iiCounterexamplePsi cor56iiUZ = coordCLM 1 := by
  classical
  have hne : cor56iiUZ.1 ≠ 1 := fun heq ↦ cor56iiU0_ne_cor56iiUZ (Subtype.ext heq.symm)
  change (if (cor56iiUZ.1 = 1) then coordCLM 0 else coordCLM 1) = coordCLM 1
  simp [hne]

private lemma cor56ii_bessel_and_frame :
    IsGBessel cor56iiCounterexampleA ∧
      IsGBessel cor56iiCounterexamplePsi ∧
      ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi =
        Complex.I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) ∧
      IsFactorableWeakOVF cor56iiCounterexampleA cor56iiCounterexamplePsi := by
  classical
  have hsSet_mem : ∀ u : ↥l804CounterexampleSet, u ∈ ({cor56iiU0, cor56iiUZ} :
      Finset ↥l804CounterexampleSet) := fun u ↦ by
    rcases eq_cor56iiU0_or_cor56iiUZ u with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hA_bess : IsGBessel cor56iiCounterexampleA := by
    rw [isGBessel_iff]
    refine ⟨1, isGBesselWithBound_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩⟩
    have hsum : Summable (fun u : ↥l804CounterexampleSet ↦ ‖cor56iiCounterexampleA u x‖ ^ 2) :=
      summable_of_ne_finset_zero (s := {cor56iiU0, cor56iiUZ}) fun u hu ↦ (hu (hsSet_mem u)).elim
    refine ⟨hsum, ?_⟩
    rw [tsum_eq_sum (s := {cor56iiU0, cor56iiUZ}) fun u hu ↦ (hu (hsSet_mem u)).elim]
    rw [Finset.sum_pair cor56iiU0_ne_cor56iiUZ, cor56iiCounterexampleA_u0,
      cor56iiCounterexampleA_uZ, smul_apply, smul_apply, coordCLM_apply, coordCLM_apply,
      norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul, one_mul]
    have hn : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      have hsq := EuclideanSpace.norm_sq_eq x
      simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    rw [hn]
  have hΨ_bess : IsGBessel cor56iiCounterexamplePsi := by
    rw [isGBessel_iff]
    refine ⟨1, isGBesselWithBound_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩⟩
    have hsum : Summable (fun u : ↥l804CounterexampleSet ↦ ‖cor56iiCounterexamplePsi u x‖ ^ 2) :=
      summable_of_ne_finset_zero (s := {cor56iiU0, cor56iiUZ}) fun u hu ↦ (hu (hsSet_mem u)).elim
    refine ⟨hsum, ?_⟩
    rw [tsum_eq_sum (s := {cor56iiU0, cor56iiUZ}) fun u hu ↦ (hu (hsSet_mem u)).elim]
    rw [Finset.sum_pair cor56iiU0_ne_cor56iiUZ, cor56iiCounterexamplePsi_u0,
      cor56iiCounterexamplePsi_uZ, coordCLM_apply, coordCLM_apply, one_mul]
    have hn : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      have hsq := EuclideanSpace.norm_sq_eq x
      simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    rw [hn]
  have hS_eq : ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi =
      Complex.I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    apply ContinuousLinearMap.ext
    intro x
    have hs := hasSum_gMixedFrameCLM hΨ_bess hA_bess x
    rw [← ovfFrameOp_eq_gMixedFrameCLM] at hs
    rw [← hs.tsum_eq, tsum_eq_sum (s := {cor56iiU0, cor56iiUZ}) fun u hu ↦ (hu (hsSet_mem u)).elim]
    rw [Finset.sum_pair cor56iiU0_ne_cor56iiUZ, cor56iiCounterexampleA_u0,
      cor56iiCounterexampleA_uZ, cor56iiCounterexamplePsi_u0, cor56iiCounterexamplePsi_uZ,
      smul_apply, smul_apply, coordCLM_apply, coordCLM_apply, adjoint_coordCLM_apply,
      adjoint_coordCLM_apply, smul_eq_mul, smul_eq_mul]
    ext i
    fin_cases i <;> simp
  let uI : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ :=
    { val := Complex.I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
      inv := (-Complex.I) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
      val_inv := by
        apply ContinuousLinearMap.ext
        intro x
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.one_def, smul_smul, mul_neg]
        rw [Complex.I_mul_I]
        simp
      inv_val := by
        apply ContinuousLinearMap.ext
        intro x
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.one_def, smul_smul, neg_mul]
        rw [Complex.I_mul_I]
        simp }
  have hS_unit : IsUnit (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi) :=
    hS_eq ▸ ⟨uI, rfl⟩
  exact ⟨hA_bess, hΨ_bess, hS_eq, isFactorableWeakOVF_iff.mpr ⟨hA_bess, hΨ_bess, hS_unit⟩⟩

private lemma adjoint_cor56iiCounterexampleA_u0 (c : ℂ) :
    (cor56iiCounterexampleA cor56iiU0).adjoint c =
      c • ((-Complex.I) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := by
  refine ext_inner_right ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, cor56iiCounterexampleA_u0, smul_apply,
    coordCLM_apply, inner_smul_right, inner_smul_left, inner_smul_left,
    EuclideanSpace.inner_single_left, RCLike.inner_apply, map_neg, Complex.conj_I, map_one]
  ring

private lemma adjoint_cor56iiCounterexampleA_uZ (c : ℂ) :
    (cor56iiCounterexampleA cor56iiUZ).adjoint c =
      c • ((-Complex.I) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by
  refine ext_inner_right ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, cor56iiCounterexampleA_uZ, smul_apply,
    coordCLM_apply, inner_smul_right, inner_smul_left, inner_smul_left,
    EuclideanSpace.inner_single_left, RCLike.inner_apply, map_neg, Complex.conj_I, map_one]
  ring

private lemma ext_hilbertTensor_of_adjoint_ovfEmbed_eq {ι : Type*}
    {z₁ z₂ : HilbertTensor ℂ (lp (fun _ : ι ↦ ℂ) 2) ℂ}
    (h : ∀ i : ι, (ovfEmbed ℂ (H₀ := ℂ) i).adjoint z₁ = (ovfEmbed ℂ (H₀ := ℂ) i).adjoint z₂) :
    z₁ = z₂ := by
  refine (ovfTensorEquivLp ℂ ι ℂ).injective ?_
  ext i
  exact (ovfTensorEquivLp_apply ℂ z₁ i).trans ((h i).trans (ovfTensorEquivLp_apply ℂ z₂ i).symm)

private lemma cor56ii_injective_adjoint :
    Function.Injective (ovfAnalysis cor56iiCounterexampleA).adjoint := by
  classical
  have hA_bess := cor56ii_bessel_and_frame.1
  have hsSet_mem : ∀ u : ↥l804CounterexampleSet, u ∈ ({cor56iiU0, cor56iiUZ} :
      Finset ↥l804CounterexampleSet) := fun u ↦ by
    rcases eq_cor56iiU0_or_cor56iiUZ u with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let e0 := (-Complex.I) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e1 := (-Complex.I) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hexpand : ∀ z : HilbertTensor ℂ (lp (fun _ : ↥l804CounterexampleSet ↦ ℂ) 2) ℂ,
      (ovfAnalysis cor56iiCounterexampleA).adjoint z =
        ((ovfEmbed ℂ (H₀ := ℂ) cor56iiU0).adjoint z) • e0 +
        ((ovfEmbed ℂ (H₀ := ℂ) cor56iiUZ).adjoint z) • e1 := by
    intro z
    have ht0 := (hasSum_adjoint_ovfAnalysis hA_bess z).tsum_eq.symm
    have hsum_pair :
        (∑' u : ↥l804CounterexampleSet,
          (cor56iiCounterexampleA u).adjoint ((ovfEmbed ℂ (H₀ := ℂ) u).adjoint z)) =
          (cor56iiCounterexampleA cor56iiU0).adjoint
            ((ovfEmbed ℂ (H₀ := ℂ) cor56iiU0).adjoint z) +
          (cor56iiCounterexampleA cor56iiUZ).adjoint
            ((ovfEmbed ℂ (H₀ := ℂ) cor56iiUZ).adjoint z) :=
      (tsum_eq_sum (s := {cor56iiU0, cor56iiUZ}) fun u hu ↦
        (hu (hsSet_mem u)).elim).trans (Finset.sum_pair cor56iiU0_ne_cor56iiUZ)
    exact ht0.trans (hsum_pair.trans (congrArg₂ (· + ·)
      (adjoint_cor56iiCounterexampleA_u0 ((ovfEmbed ℂ (H₀ := ℂ) cor56iiU0).adjoint z))
      (adjoint_cor56iiCounterexampleA_uZ ((ovfEmbed ℂ (H₀ := ℂ) cor56iiUZ).adjoint z))))
  intro z₁ z₂ hy
  have hts : ((ovfEmbed ℂ (H₀ := ℂ) cor56iiU0).adjoint z₁) • e0 +
      ((ovfEmbed ℂ (H₀ := ℂ) cor56iiUZ).adjoint z₁) • e1 =
      ((ovfEmbed ℂ (H₀ := ℂ) cor56iiU0).adjoint z₂) • e0 +
      ((ovfEmbed ℂ (H₀ := ℂ) cor56iiUZ).adjoint z₂) • e1 :=
    (hexpand z₁).symm.trans (hy.trans (hexpand z₂))
  have hc0 : (ovfEmbed ℂ (H₀ := ℂ) cor56iiU0).adjoint z₁ =
      (ovfEmbed ℂ (H₀ := ℂ) cor56iiU0).adjoint z₂ := by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hts
    simpa [e0, e1, Complex.I_ne_zero] using h0
  have hcZ : (ovfEmbed ℂ (H₀ := ℂ) cor56iiUZ).adjoint z₁ =
      (ovfEmbed ℂ (H₀ := ℂ) cor56iiUZ).adjoint z₂ := by
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hts
    simpa [e0, e1, Complex.I_ne_zero] using h1
  exact ext_hilbertTensor_of_adjoint_ovfEmbed_eq fun u ↦
    (eq_cor56iiU0_or_cor56iiUZ u).elim
      (fun hu ↦ (congrArg (fun v ↦ (ovfEmbed ℂ (H₀ := ℂ) v).adjoint z₁) hu).trans
        (hc0.trans (congrArg (fun v ↦ (ovfEmbed ℂ (H₀ := ℂ) v).adjoint z₂) hu.symm)))
      (fun hu ↦ (congrArg (fun v ↦ (ovfEmbed ℂ (H₀ := ℂ) v).adjoint z₁) hu).trans
        (hcZ.trans (congrArg (fun v ↦ (ovfEmbed ℂ (H₀ := ℂ) v).adjoint z₂) hu.symm)))

private lemma adjoint_smul_clm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (c : ℂ) (T : E →L[ℂ] F) :
    (c • T).adjoint = (star c) • T.adjoint := by
  ext1 y
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, inner_smul_left, smul_apply,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right, Complex.star_def]

private lemma cor56ii_ringInverse_frameOp :
    Ring.inverse (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi) =
      (-Complex.I) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) ∧
      (Ring.inverse (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi)).adjoint =
        Complex.I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  have hS_eq := cor56ii_bessel_and_frame.2.2.1
  let uI : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ :=
    { val := Complex.I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
      inv := (-Complex.I) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
      val_inv := by
        apply ContinuousLinearMap.ext; intro x
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.one_def, smul_smul, mul_neg]
        rw [Complex.I_mul_I]; simp
      inv_val := by
        apply ContinuousLinearMap.ext; intro x
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.one_def, smul_smul, neg_mul]
        rw [Complex.I_mul_I]; simp }
  have hSinv_eq : Ring.inverse (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi) =
      (-Complex.I) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    rw [hS_eq]
    change Ring.inverse (uI : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = _
    rw [Ring.inverse_unit uI]
    rfl
  have hSinv_adj_eq :
      (Ring.inverse (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi)).adjoint =
        Complex.I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    rw [hSinv_eq, adjoint_smul_clm, ContinuousLinearMap.adjoint_id, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg]
  exact ⟨hSinv_eq, hSinv_adj_eq⟩

private lemma coordCLM_comp_adjoint (i j : Fin 2) :
    (coordCLM i).comp (coordCLM j).adjoint =
      if i = j then ContinuousLinearMap.id ℂ ℂ else 0 := by
  apply ContinuousLinearMap.ext
  intro c
  fin_cases i <;> fin_cases j <;> simp [coordCLM_apply, adjoint_coordCLM_apply]

private lemma coordCLM_comp_self_identities (i : Fin 2) :
    ((Complex.I • coordCLM i).comp (Complex.I • coordCLM i).adjoint =
        ContinuousLinearMap.id ℂ ℂ) ∧
      ((Complex.I • coordCLM i).comp
          (((-Complex.I) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).comp
            (coordCLM i).adjoint) =
        ContinuousLinearMap.id ℂ ℂ) ∧
      ((coordCLM i).comp
          ((Complex.I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).comp
            (((-Complex.I) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).comp
              (coordCLM i).adjoint)) =
        ContinuousLinearMap.id ℂ ℂ) := by
  have hcc : (coordCLM i).comp (coordCLM i).adjoint = ContinuousLinearMap.id ℂ ℂ := by
    rw [coordCLM_comp_adjoint, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hI' : -Complex.I * Complex.I = (1 : ℂ) := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  simp only [adjoint_smul_clm, Complex.star_def, Complex.conj_I, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, smul_smul, hcc, hI', one_smul,
    and_self]

private lemma coordCLM_comp_ne_identities {i j : Fin 2} (hij : i ≠ j) :
    ((Complex.I • coordCLM i).comp (Complex.I • coordCLM j).adjoint = 0) ∧
      ((Complex.I • coordCLM i).comp
          (((-Complex.I) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).comp
            (coordCLM j).adjoint) = 0) ∧
      ((coordCLM i).comp
          ((Complex.I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).comp
            (((-Complex.I) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).comp
              (coordCLM j).adjoint)) = 0) := by
  have hcc : (coordCLM i).comp (coordCLM j).adjoint = 0 := by
    rw [coordCLM_comp_adjoint, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  simp only [adjoint_smul_clm, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.id_comp, hcc, smul_zero, and_self]

private lemma cor56ii_comp_adjoint_self (x : ↥l804CounterexampleSet) :
    ((cor56iiCounterexampleA x).comp (cor56iiCounterexampleA x).adjoint =
        ContinuousLinearMap.id ℂ ℂ) ∧
      ((cor56iiCounterexampleA x).comp
          ((Ring.inverse (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi)).comp
            (cor56iiCounterexamplePsi x).adjoint) =
        ContinuousLinearMap.id ℂ ℂ) ∧
      ((cor56iiCounterexamplePsi x).comp
          ((Ring.inverse (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi)).adjoint.comp
            ((Ring.inverse (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi)).comp
              (cor56iiCounterexamplePsi x).adjoint)) =
        ContinuousLinearMap.id ℂ ℂ) := by
  obtain ⟨hSinv_eq, hSinv_adj_eq⟩ := cor56ii_ringInverse_frameOp
  rcases eq_cor56iiU0_or_cor56iiUZ x with rfl | rfl
  · rw [cor56iiCounterexampleA_u0, cor56iiCounterexamplePsi_u0, hSinv_adj_eq, hSinv_eq]
    exact coordCLM_comp_self_identities 0
  · rw [cor56iiCounterexampleA_uZ, cor56iiCounterexamplePsi_uZ, hSinv_adj_eq, hSinv_eq]
    exact coordCLM_comp_self_identities 1

private lemma cor56ii_comp_adjoint_ne {x y : ↥l804CounterexampleSet} (hxy : x ≠ y) :
    ((cor56iiCounterexampleA x).comp (cor56iiCounterexampleA y).adjoint = 0) ∧
      ((cor56iiCounterexampleA x).comp
          ((Ring.inverse (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi)).comp
            (cor56iiCounterexamplePsi y).adjoint) = 0) ∧
      ((cor56iiCounterexamplePsi x).comp
          ((Ring.inverse (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi)).adjoint.comp
            ((Ring.inverse (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi)).comp
              (cor56iiCounterexamplePsi y).adjoint)) = 0) := by
  obtain ⟨hSinv_eq, hSinv_adj_eq⟩ := cor56ii_ringInverse_frameOp
  rcases eq_cor56iiU0_or_cor56iiUZ x with rfl | rfl <;>
    rcases eq_cor56iiU0_or_cor56iiUZ y with rfl | rfl
  · exact (hxy rfl).elim
  · rw [cor56iiCounterexampleA_u0, cor56iiCounterexampleA_uZ,
      cor56iiCounterexamplePsi_u0, cor56iiCounterexamplePsi_uZ, hSinv_adj_eq, hSinv_eq]
    exact coordCLM_comp_ne_identities (by decide)
  · rw [cor56iiCounterexampleA_u0, cor56iiCounterexampleA_uZ,
      cor56iiCounterexamplePsi_u0, cor56iiCounterexamplePsi_uZ, hSinv_adj_eq, hSinv_eq]
    exact coordCLM_comp_ne_identities (by decide)
  · exact (hxy rfl).elim

private lemma cor56ii_kernel_invariance (u v w : ↥l804CounterexampleSet) :
    let hU := isGroupLikeUnitarySystem_l804CounterexampleSet
    let A := cor56iiCounterexampleA
    let Ψ := cor56iiCounterexamplePsi
    let S := ovfFrameOp A Ψ
    (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
        (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint =
      ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : ℂ) *
        star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : ℂ)) •
        ((A v).comp (A w).adjoint) ∧
    (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
        ((Ring.inverse S).comp
          (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint) =
      ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : ℂ) *
        star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : ℂ)) •
        ((A v).comp ((Ring.inverse S).comp (Ψ w).adjoint)) ∧
    (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
        ((Ring.inverse S).adjoint.comp ((Ring.inverse S).comp
          (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint)) =
      ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : ℂ) *
        star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : ℂ)) •
        ((Ψ v).comp ((Ring.inverse S).adjoint.comp ((Ring.inverse S).comp (Ψ w).adjoint))) := by
  intro hU A Ψ S
  have hphase_one : ∀ g : Subgroup.closure l804CounterexampleSet,
      (groupLikePhase hU g : ℂ) = 1 := by
    intro g
    have hsub : ∀ k ∈ Subgroup.closure l804CounterexampleSet, k ∈ l804CounterexampleSet := by
      intro k hk
      have hle : Subgroup.closure l804CounterexampleSet ≤
          { carrier := l804CounterexampleSet
            mul_mem' := by
              intro a b ha hb
              rcases mem_l804CounterexampleSet_iff.mp ha with rfl | rfl <;>
                rcases mem_l804CounterexampleSet_iff.mp hb with rfl | rfl
              · exact mem_l804CounterexampleSet_one
              · exact mem_l804CounterexampleSet_zop
              · exact mem_l804CounterexampleSet_zop
              · have hsq : l804CounterexampleZOp * l804CounterexampleZOp = 1 := by
                  apply Subtype.ext; ext x i; fin_cases i <;>
                    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
                rw [hsq]
                exact mem_l804CounterexampleSet_one
            one_mem' := mem_l804CounterexampleSet_one
            inv_mem' := by
              intro a ha
              rcases mem_l804CounterexampleSet_iff.mp ha with rfl | rfl
              · rw [inv_one]; exact mem_l804CounterexampleSet_one
              · have hsq : l804CounterexampleZOp * l804CounterexampleZOp = 1 := by
                  apply Subtype.ext; ext x i; fin_cases i <;>
                    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
                rw [inv_eq_of_mul_eq_one_right hsq]
                exact mem_l804CounterexampleSet_zop } := by
        rw [Subgroup.closure_le]
        exact fun x hx ↦ hx
      exact hle hk
    have hmem : (g : unitary _) ∈ l804CounterexampleSet := hsub g.1 g.2
    have hg : g = groupLikeIncl ⟨g.1, hmem⟩ := Subtype.ext (coe_groupLikeIncl ⟨g.1, hmem⟩).symm
    rw [hg, groupLikePhase_incl hU ⟨g.1, hmem⟩, OneMemClass.coe_one]
  simp only [hphase_one, star_one, mul_one, one_smul]
  by_cases hvw : v = w
  · subst hvw
    have hL := cor56ii_comp_adjoint_self (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))
    have hR := cor56ii_comp_adjoint_self v
    exact ⟨hL.1.trans hR.1.symm, hL.2.1.trans hR.2.1.symm, hL.2.2.trans hR.2.2.symm⟩
  · have hne : groupLikeRep hU (groupLikeIncl u * groupLikeIncl v) ≠
        groupLikeRep hU (groupLikeIncl u * groupLikeIncl w) := fun heq ↦ by
      rw [← groupLikeMulLeftEquiv_apply, ← groupLikeMulLeftEquiv_apply] at heq
      exact hvw ((groupLikeMulLeftEquiv hU (groupLikeIncl u)).injective heq)
    have hL := cor56ii_comp_adjoint_ne hne
    have hR := cor56ii_comp_adjoint_ne hvw
    exact ⟨hL.1.trans hR.1.symm, hL.2.1.trans hR.2.1.symm, hL.2.2.trans hR.2.2.symm⟩

private lemma cor56ii_not_literal_rep :
    let hU := isGroupLikeUnitarySystem_l804CounterexampleSet
    let A := cor56iiCounterexampleA
    let Ψ := cor56iiCounterexamplePsi
    let S := ovfFrameOp A Ψ
    ¬ (∃ π : ↥l804CounterexampleSet →
          unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsGroupLikeUnitaryRep hU π ∧ ∀ u : ↥l804CounterexampleSet,
        A u = (A (groupLikeUnit hU)).comp ((π u)⁻¹ :
          unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).val ∧
        Ψ u = (Ψ (groupLikeUnit hU)).comp ((Ring.inverse S).adjoint.comp
          (((π u)⁻¹ : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2))).val.comp S))) := by
  intro hU A Ψ S
  rintro ⟨π, hπrep, hπ⟩
  have h1 := DFunLike.congr_fun (hπ (groupLikeUnit hU)).2 (EuclideanSpace.single 0 (1 : ℂ))
  have hπ1 : ((π (groupLikeUnit hU))⁻¹ :
      unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).val = 1 := by
    rw [hπrep.map_unit, inv_one, OneMemClass.coe_one]
  have hu_eq : groupLikeUnit hU = cor56iiU0 := Subtype.ext (coe_groupLikeUnit hU)
  have hS_eq := cor56ii_bessel_and_frame.2.2.1
  have hSinv_adj_eq := cor56ii_ringInverse_frameOp.2
  change cor56iiCounterexamplePsi (groupLikeUnit hU) (EuclideanSpace.single 0 (1 : ℂ)) =
    (cor56iiCounterexamplePsi (groupLikeUnit hU)).comp
      ((Ring.inverse (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi)).adjoint.comp
        (((π (groupLikeUnit hU))⁻¹ :
          unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).val.comp
          (ovfFrameOp cor56iiCounterexampleA cor56iiCounterexamplePsi)))
      (EuclideanSpace.single 0 (1 : ℂ)) at h1
  rw [hπ1, hSinv_adj_eq, hS_eq, hu_eq, cor56iiCounterexamplePsi_u0] at h1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def, smul_apply,
    ContinuousLinearMap.id_apply, coordCLM_apply, PiLp.smul_apply, smul_eq_mul,
    euclideanSpace_single_apply, ↓reduceIte, mul_one, Complex.I_mul_I] at h1
  norm_num at h1

/-- Counterexample refuting the literal un-starred Corollary 5.6(ii) for the genuine two-element
group-like unitary system `{I, diag(1, -1)}` on `ℂ²` (satisfying all hypotheses of Corollary 5.6,
including `Function.Injective (ovfAnalysis A).adjoint`): `(cor56iiCounterexampleA,
cor56iiCounterexamplePsi)` is a factorable weak OVF with `(ovfAnalysis A).adjoint` injective and
`S_{A, Ψ} = i I_{ℂ²}`, and satisfies all three right-normalized projective invariance equations,
yet no representation `π` satisfies `Ψ_u = Ψ_I (S⁻¹)^* π(u)⁻¹ S`. -/
theorem cor56ii_literal_counterexample :
    let hU := isGroupLikeUnitarySystem_l804CounterexampleSet
    let A := cor56iiCounterexampleA
    let Ψ := cor56iiCounterexamplePsi
    let S := ovfFrameOp A Ψ
    IsFactorableWeakOVF A Ψ ∧
      Function.Injective (ovfAnalysis A).adjoint ∧
      S = Complex.I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) ∧
      (∀ u v w : ↥l804CounterexampleSet,
        (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
            (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint =
          ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : ℂ) *
            star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : ℂ)) •
            ((A v).comp (A w).adjoint) ∧
        (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
            ((Ring.inverse S).comp
              (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint) =
          ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : ℂ) *
            star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : ℂ)) •
            ((A v).comp ((Ring.inverse S).comp (Ψ w).adjoint)) ∧
        (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
            ((Ring.inverse S).adjoint.comp ((Ring.inverse S).comp
              (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint)) =
          ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : ℂ) *
            star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : ℂ)) •
            ((Ψ v).comp ((Ring.inverse S).adjoint.comp ((Ring.inverse S).comp (Ψ w).adjoint)))) ∧
      ¬ (∃ π : ↥l804CounterexampleSet →
            unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        IsGroupLikeUnitaryRep hU π ∧ ∀ u : ↥l804CounterexampleSet,
          A u = (A (groupLikeUnit hU)).comp ((π u)⁻¹ :
            unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).val ∧
          Ψ u = (Ψ (groupLikeUnit hU)).comp ((Ring.inverse S).adjoint.comp
            (((π u)⁻¹ : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
              EuclideanSpace ℂ (Fin 2))).val.comp S))) :=
  ⟨cor56ii_bessel_and_frame.2.2.2, cor56ii_injective_adjoint, cor56ii_bessel_and_frame.2.2.1,
    cor56ii_kernel_invariance, cor56ii_not_literal_rep⟩

end Cor56iiCounterexample

/-! ### 3. Genuinely Projective Weyl–Pauli Witness with Nontrivial Cocycle -/

section PauliWitness

open Complex

private lemma smul_mul_unitary_pauli (α : unitary ℂ)
    (x y : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    (α • x) * y = α • (x * y) := by
  ext v i; exact congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z i)
    (smul_mul_assoc (α : ℂ) (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (y : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) |> (DFunLike.congr_fun · v))

private lemma mul_smul_unitary_pauli (α : unitary ℂ)
    (x y : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    x * (α • y) = α • (x * y) := by
  ext v i; exact congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z i)
    (mul_smul_comm (α : ℂ) (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (y : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) |> (DFunLike.congr_fun · v))

private lemma inv_smul_unitary_pauli (α : unitary ℂ)
    (x : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    (α • x)⁻¹ = α⁻¹ • x⁻¹ := by
  rw [← Unitary.star_eq_inv, star_smul, Unitary.star_eq_inv, Unitary.star_eq_inv]

private lemma one_smul_unitary_pauli
    (x : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    (1 : unitary ℂ) • x = x := by
  ext v i; exact congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z i)
    (one_smul ℂ (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) |>
      (DFunLike.congr_fun · v))

private lemma mul_smul_action_unitary_pauli (α β : unitary ℂ)
    (x : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    (α * β) • x = α • (β • x) := by
  ext v i; exact congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z i)
    (mul_smul (α : ℂ) (β : ℂ) (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) |>
      (DFunLike.congr_fun · v))

private lemma not_smul_zop_eq_one_pauli (α : unitary ℂ) :
    α • l804CounterexampleZOp ≠ (1 : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
      EuclideanSpace ℂ (Fin 2))) := by
  intro hα
  have hc0 := congrArg (fun w : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
      EuclideanSpace ℂ (Fin 2)) ↦ (w : EuclideanSpace ℂ (Fin 2) →L[ℂ]
      EuclideanSpace ℂ (Fin 2))) hα
  have hc : (α : ℂ) • l804CounterexampleZCLM =
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [Unitary.coe_smul, coe_l804CounterexampleZOp, OneMemClass.coe_one] at hc0
    exact hc0
  have hv0 : (α : ℂ) = 1 := by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun hc (EuclideanSpace.single 0 (1 : ℂ)))
    simpa [ContinuousLinearMap.one_def, euclideanSpace_single_apply,
      l804CounterexampleZCLM_apply] using h0
  have hv1 : -(α : ℂ) = 1 := by
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
      (DFunLike.congr_fun hc (EuclideanSpace.single 1 (1 : ℂ)))
    simpa [ContinuousLinearMap.one_def, euclideanSpace_single_apply,
      l804CounterexampleZCLM_apply] using h1
  have h10 : (2 : ℂ) = 0 := by
    calc (2 : ℂ) = 1 + 1 := by norm_num
      _ = (α : ℂ) + -(α : ℂ) := congrArg₂ (· + ·) hv0.symm hv1.symm
      _ = 0 := add_neg_cancel _
  norm_num at h10

private lemma not_smul_one_eq_zop_pauli (α : unitary ℂ) :
    α • (1 : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ≠
      l804CounterexampleZOp := by
  intro hα
  have hc0 := congrArg (fun w : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
      EuclideanSpace ℂ (Fin 2)) ↦ (w : EuclideanSpace ℂ (Fin 2) →L[ℂ]
      EuclideanSpace ℂ (Fin 2))) hα
  have hc : (α : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      l804CounterexampleZCLM := by
    rw [Unitary.coe_smul, OneMemClass.coe_one, coe_l804CounterexampleZOp] at hc0
    exact hc0
  have hv0 : (α : ℂ) = 1 := by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun hc (EuclideanSpace.single 0 (1 : ℂ)))
    simpa [ContinuousLinearMap.one_def, euclideanSpace_single_apply,
      l804CounterexampleZCLM_apply] using h0
  have hv1 : (α : ℂ) = -1 := by
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
      (DFunLike.congr_fun hc (EuclideanSpace.single 1 (1 : ℂ)))
    simpa [ContinuousLinearMap.one_def, euclideanSpace_single_apply,
      l804CounterexampleZCLM_apply] using h1
  have h10 : (1 : ℂ) = -1 := hv0.symm.trans hv1
  norm_num at h10

/-- Pauli $X$ bit-flip operator $\begin{pmatrix}0 & 1 \\ 1 & 0\end{pmatrix}$ on
$\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`). -/
noncomputable def pauliXCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 1 else x 0)
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp }

/-- Pauli $Z$ phase-flip operator $\begin{pmatrix}1 & 0 \\ 0 & -1\end{pmatrix}$ on
$\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`). -/
noncomputable def pauliZCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  l804CounterexampleZCLM

/-- Product $X Z = \begin{pmatrix}0 & -1 \\ 1 & 0\end{pmatrix}$ on $\mathbb{C}^2$
(`EuclideanSpace ℂ (Fin 2)`). -/
noncomputable def pauliXZCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  pauliXCLM.comp pauliZCLM

@[simp, grind =] theorem pauliXCLM_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    pauliXCLM x i = if i = 0 then x 1 else x 0 := by rfl

@[simp, grind =] theorem pauliZCLM_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    pauliZCLM x i = if i = 0 then x 0 else -x 1 := by
  exact l804CounterexampleZCLM_apply x i

@[simp, grind =] theorem pauliXZCLM_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    pauliXZCLM x i = if i = 0 then -x 1 else x 0 := by
  fin_cases i <;> simp [pauliXZCLM]

private lemma pauliXCLM_mem_unitary :
    pauliXCLM ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  have hadj : pauliXCLM.adjoint = pauliXCLM := by
    ext1 x
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [pauliXCLM_apply]
    ring
  have hsq : pauliXCLM * pauliXCLM = 1 := by
    ext x i
    fin_cases i <;>
      simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hadj, hsq]
  exact ⟨rfl, rfl⟩

/-- Unitary Pauli $X \in \mathcal{U}(\mathcal{B}(\mathbb{C}^2))$. -/
noncomputable def pauliXOp :
    unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ⟨pauliXCLM, pauliXCLM_mem_unitary⟩

@[simp, grind =] private lemma coe_pauliXOp :
    (pauliXOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = pauliXCLM := by rfl

/-- Unitary Pauli $Z \in \mathcal{U}(\mathcal{B}(\mathbb{C}^2))$. -/
noncomputable def pauliZOp :
    unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  l804CounterexampleZOp

@[simp, grind =] private lemma coe_pauliZOp :
    (pauliZOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      l804CounterexampleZCLM :=
  coe_l804CounterexampleZOp

/-- Unitary operator $X Z \in \mathcal{U}(\mathcal{B}(\mathbb{C}^2))$. -/
noncomputable def pauliXZOp :
    unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  pauliXOp * pauliZOp

@[simp, grind =] private lemma coe_pauliXZOp :
    (pauliXZOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = pauliXZCLM := by
  have h1 : (pauliXZOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (pauliXOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
        (pauliZOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := rfl
  rw [h1, coe_pauliXOp, coe_pauliZOp]
  rfl

/-- The four-element Weyl–Pauli group-like unitary system $\mathcal{U} = \{I, X, Z, X Z\}$ on
$\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), satisfying $Z X = (-1) \cdot X Z$. -/
noncomputable def pauliGroupLikeSet :
    Set (unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  {1, pauliXOp, pauliZOp, pauliXZOp}

/-- Membership of `1` in `pauliGroupLikeSet`. -/
theorem mem_pauliGroupLikeSet_one :
    (1 : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∈
      pauliGroupLikeSet :=
  Set.mem_insert 1 _

/-- Membership of `pauliXOp` in `pauliGroupLikeSet`. -/
theorem mem_pauliGroupLikeSet_X : pauliXOp ∈ pauliGroupLikeSet :=
  Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- Membership of `pauliZOp` in `pauliGroupLikeSet`. -/
theorem mem_pauliGroupLikeSet_Z : pauliZOp ∈ pauliGroupLikeSet :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

/-- Membership of `pauliXZOp` in `pauliGroupLikeSet`. -/
theorem mem_pauliGroupLikeSet_XZ : pauliXZOp ∈ pauliGroupLikeSet :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))

private lemma pauli_mul_relations :
    pauliXOp * pauliXOp = 1 ∧
      pauliZOp * pauliZOp = 1 ∧
      pauliZOp * pauliXOp = (-1 : unitary ℂ) • pauliXZOp ∧
      pauliXZOp * pauliXOp = (-1 : unitary ℂ) • pauliZOp ∧
      pauliXOp * pauliXZOp = pauliZOp ∧
      pauliZOp * pauliXZOp = (-1 : unitary ℂ) • pauliXOp ∧
      pauliXZOp * pauliZOp = pauliXOp ∧
      pauliXZOp * pauliXZOp = (-1 : unitary ℂ) • 1 := by
  have hneg1 : ((-1 : unitary ℂ) : ℂ) = -1 := rfl
  have hXX : pauliXOp * pauliXOp = 1 := by
    apply Subtype.ext; ext x i; fin_cases i <;>
      simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  have hZZ : pauliZOp * pauliZOp = 1 := by
    apply Subtype.ext; ext x i; fin_cases i <;>
      simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  have hZX : pauliZOp * pauliXOp = (-1 : unitary ℂ) • pauliXZOp := by
    apply Subtype.ext
    ext x i
    have hL : ((pauliZOp * pauliXOp : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) x i =
        pauliZCLM (pauliXCLM x) i := by
      rw [Submonoid.coe_mul, coe_pauliZOp, coe_pauliXOp, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
      rfl
    have hR : (((-1 : unitary ℂ) • pauliXZOp : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) x i =
        (-1 : ℂ) * pauliXZCLM x i := by
      change ((((-1 : unitary ℂ) : ℂ) • (pauliXZOp : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2))) x) i = _
      rw [coe_pauliXZOp, hneg1, smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hL, hR]
    fin_cases i <;> simp
  have hXZX : pauliXZOp * pauliXOp = (-1 : unitary ℂ) • pauliZOp := by
    apply Subtype.ext
    ext x i
    have hL : ((pauliXZOp * pauliXOp : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) x i =
        pauliXZCLM (pauliXCLM x) i := by
      rw [Submonoid.coe_mul, coe_pauliXZOp, coe_pauliXOp, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
    have hR : (((-1 : unitary ℂ) • pauliZOp : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) x i =
        (-1 : ℂ) * pauliZCLM x i := by
      change ((((-1 : unitary ℂ) : ℂ) • (pauliZOp : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2))) x) i = _
      rw [coe_pauliZOp, hneg1, smul_apply, PiLp.smul_apply, smul_eq_mul]
      rfl
    rw [hL, hR]
    fin_cases i <;> simp
  have hXXZ : pauliXOp * pauliXZOp = pauliZOp := by
    apply Subtype.ext; ext x i; fin_cases i <;>
      simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hZXZ : pauliZOp * pauliXZOp = (-1 : unitary ℂ) • pauliXOp := by
    apply Subtype.ext
    ext x i
    have hL : ((pauliZOp * pauliXZOp : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) x i =
        pauliZCLM (pauliXZCLM x) i := by
      rw [Submonoid.coe_mul, coe_pauliZOp, coe_pauliXZOp, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
      rfl
    have hR : (((-1 : unitary ℂ) • pauliXOp : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) x i =
        (-1 : ℂ) * pauliXCLM x i := by
      change ((((-1 : unitary ℂ) : ℂ) • (pauliXOp : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2))) x) i = _
      rw [coe_pauliXOp, hneg1, smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hL, hR]
    fin_cases i <;> simp
  have hXZZ : pauliXZOp * pauliZOp = pauliXOp := by
    apply Subtype.ext; ext x i; fin_cases i <;>
      simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hXZXZ : pauliXZOp * pauliXZOp = (-1 : unitary ℂ) • 1 := by
    apply Subtype.ext
    ext x i
    have hL : ((pauliXZOp * pauliXZOp : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) x i =
        pauliXZCLM (pauliXZCLM x) i := by
      rw [Submonoid.coe_mul, coe_pauliXZOp, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
    have hR : (((-1 : unitary ℂ) • (1 : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) x i =
        (-1 : ℂ) * x i := by
      change ((((-1 : unitary ℂ) : ℂ) • ((1 : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2))) : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2))) x) i = _
      rw [OneMemClass.coe_one, ContinuousLinearMap.one_def, hneg1, smul_apply,
        ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hL, hR]
    fin_cases i <;> simp
  exact ⟨hXX, hZZ, hZX, hXZX, hXXZ, hZXZ, hXZZ, hXZXZ⟩

/-- `pauliGroupLikeSet` is a genuine projective (non-subgroup) group-like unitary system on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem isGroupLikeUnitarySystem_pauliGroupLikeSet :
    IsGroupLikeUnitarySystem pauliGroupLikeSet := by
  rw [isGroupLikeUnitarySystem_iff_smul_eq_imp]
  obtain ⟨hXX, hZZ, hZX, hXZX, hXXZ, hZXZ, hXZZ, hXZXZ⟩ := pauli_mul_relations
  let S : Subgroup
      (unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
    { carrier := {g | ∃ α : unitary ℂ, ∃ v ∈ pauliGroupLikeSet, g = α • v}
      one_mem' := ⟨1, 1, mem_pauliGroupLikeSet_one, (one_smul_unitary_pauli 1).symm⟩
      mul_mem' := by
        rintro a b ⟨α, u, hu, rfl⟩ ⟨β, v, hv, rfl⟩
        rw [smul_mul_unitary_pauli, mul_smul_unitary_pauli, ← mul_smul_action_unitary_pauli]
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨α * β, 1, mem_pauliGroupLikeSet_one, by rw [mul_one]⟩
        · exact ⟨α * β, pauliXOp, mem_pauliGroupLikeSet_X, by rw [one_mul]⟩
        · exact ⟨α * β, pauliZOp, mem_pauliGroupLikeSet_Z, by rw [one_mul]⟩
        · exact ⟨α * β, pauliXZOp, mem_pauliGroupLikeSet_XZ, by rw [one_mul]⟩
        · exact ⟨α * β, pauliXOp, mem_pauliGroupLikeSet_X, by rw [mul_one]⟩
        · exact ⟨α * β, 1, mem_pauliGroupLikeSet_one, by rw [hXX]⟩
        · exact ⟨α * β, pauliXZOp, mem_pauliGroupLikeSet_XZ, rfl⟩
        · exact ⟨α * β, pauliZOp, mem_pauliGroupLikeSet_Z, by rw [hXXZ]⟩
        · exact ⟨α * β, pauliZOp, mem_pauliGroupLikeSet_Z, by rw [mul_one]⟩
        · exact ⟨(α * β) * (-1 : unitary ℂ), pauliXZOp, mem_pauliGroupLikeSet_XZ, by
            rw [hZX, ← mul_smul_action_unitary_pauli]⟩
        · exact ⟨α * β, 1, mem_pauliGroupLikeSet_one, by rw [hZZ]⟩
        · exact ⟨(α * β) * (-1 : unitary ℂ), pauliXOp, mem_pauliGroupLikeSet_X, by
            rw [hZXZ, ← mul_smul_action_unitary_pauli]⟩
        · exact ⟨α * β, pauliXZOp, mem_pauliGroupLikeSet_XZ, by rw [mul_one]⟩
        · exact ⟨(α * β) * (-1 : unitary ℂ), pauliZOp, mem_pauliGroupLikeSet_Z, by
            rw [hXZX, ← mul_smul_action_unitary_pauli]⟩
        · exact ⟨α * β, pauliXOp, mem_pauliGroupLikeSet_X, by rw [hXZZ]⟩
        · exact ⟨(α * β) * (-1 : unitary ℂ), 1, mem_pauliGroupLikeSet_one, by
            rw [hXZXZ, ← mul_smul_action_unitary_pauli]⟩
      inv_mem' := by
        rintro a ⟨α, u, hu, h_eq⟩
        have ha_inv : a⁻¹ = α⁻¹ • u⁻¹ := by
          rw [h_eq]
          exact inv_smul_unitary_pauli α u
        rw [ha_inv]
        rcases hu with rfl | rfl | rfl | rfl
        · have h1 : (1 : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
              EuclideanSpace ℂ (Fin 2)))⁻¹ = 1 := inv_one
          exact ⟨α⁻¹, 1, mem_pauliGroupLikeSet_one, by rw [h1]⟩
        · have hXinv : pauliXOp⁻¹ = pauliXOp := inv_eq_of_mul_eq_one_right hXX
          exact ⟨α⁻¹, pauliXOp, mem_pauliGroupLikeSet_X, by rw [hXinv]⟩
        · have hZinv : pauliZOp⁻¹ = pauliZOp := inv_eq_of_mul_eq_one_right hZZ
          exact ⟨α⁻¹, pauliZOp, mem_pauliGroupLikeSet_Z, by rw [hZinv]⟩
        · have hinv : pauliXZOp⁻¹ = (-1 : unitary ℂ) • pauliXZOp := by
            refine inv_eq_of_mul_eq_one_right ?_
            rw [mul_smul_unitary_pauli, hXZXZ, ← mul_smul_action_unitary_pauli]
            have hm : (-1 : unitary ℂ) * (-1 : unitary ℂ) = 1 := by simp
            rw [hm, one_smul_unitary_pauli]
          exact ⟨α⁻¹ * (-1 : unitary ℂ), pauliXZOp, mem_pauliGroupLikeSet_XZ, by
            rw [hinv, ← mul_smul_action_unitary_pauli]⟩ }
  refine ⟨?_, fun g hg ↦ ?_, ?_⟩
  · rw [isUnitarySystem_iff]
    exact mem_pauliGroupLikeSet_one
  · have hcl : Subgroup.closure pauliGroupLikeSet ≤ S := by
      rw [Subgroup.closure_le]
      intro u hu
      exact ⟨1, u, hu, (one_smul_unitary_pauli u).symm⟩
    exact hcl hg
  · have eval_contra : ∀ {α : unitary ℂ} {u v : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))}, α • u = v →
        ∀ k₀ k₁ : Fin 2,
          ((u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
            (EuclideanSpace.single k₀ (1 : ℂ))) k₁ = 0 →
          ((v : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
            (EuclideanSpace.single k₀ (1 : ℂ))) k₁ ≠ 0 → False := by
      intro α u v hα k₀ k₁ hu0 hv0
      have hc := congrArg (fun w : unitary _ ↦ (w : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) hα
      have hk := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z k₁)
        (DFunLike.congr_fun hc (EuclideanSpace.single k₀ (1 : ℂ)))
      have lhs0 : (α • (u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          (EuclideanSpace.single k₀ (1 : ℂ))) k₁ = 0 := by
        change (α : ℂ) * ((u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          (EuclideanSpace.single k₀ (1 : ℂ))) k₁ = 0
        rw [hu0, mul_zero]
      exact hv0 (hk.symm.trans lhs0)
    rintro u (rfl | rfl | rfl | rfl) v (rfl | rfl | rfl | rfl) α hα
    · rfl
    · exact (eval_contra hα 0 1
        (by simp [ContinuousLinearMap.one_def]) (by simp)).elim
    · exact (not_smul_one_eq_zop_pauli α hα).elim
    · exact (eval_contra hα 0 1
        (by simp [ContinuousLinearMap.one_def]) (by simp)).elim
    · exact (eval_contra hα 0 0 (by simp)
        (by simp [ContinuousLinearMap.one_def])).elim
    · rfl
    · exact (eval_contra hα 0 0 (by simp)
        (by simp [l804CounterexampleZCLM_apply])).elim
    · have hc0 := congrArg (fun w : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2)) ↦ (w : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2))) hα
      have hc : (α : ℂ) • pauliXCLM = pauliXZCLM := by
        rw [Unitary.coe_smul, coe_pauliXOp, coe_pauliXZOp] at hc0
        exact hc0
      have ha0 : (α : ℂ) = 1 := by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
          (DFunLike.congr_fun hc (EuclideanSpace.single 0 (1 : ℂ)))
        simpa [euclideanSpace_single_apply] using h0
      have ha1 : (α : ℂ) = -1 := by
        have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
          (DFunLike.congr_fun hc (EuclideanSpace.single 1 (1 : ℂ)))
        simpa [euclideanSpace_single_apply] using h1
      exfalso; have : (1 : ℂ) = -1 := ha0.symm.trans ha1; norm_num at this
    · exact (not_smul_zop_eq_one_pauli α hα).elim
    · exact (eval_contra hα 0 1
        (by simp [l804CounterexampleZCLM_apply]) (by simp)).elim
    · rfl
    · exact (eval_contra hα 0 1
        (by simp [l804CounterexampleZCLM_apply]) (by simp)).elim
    · exact (eval_contra hα 0 0 (by simp)
        (by simp [ContinuousLinearMap.one_def])).elim
    · have hc0 := congrArg (fun w : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2)) ↦ (w : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2))) hα
      have hc : (α : ℂ) • pauliXZCLM = pauliXCLM := by
        rw [Unitary.coe_smul, coe_pauliXZOp, coe_pauliXOp] at hc0
        exact hc0
      have ha0 : (α : ℂ) = 1 := by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
          (DFunLike.congr_fun hc (EuclideanSpace.single 0 (1 : ℂ)))
        simpa [euclideanSpace_single_apply] using h0
      have ha1 : -(α : ℂ) = 1 := by
        have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
          (DFunLike.congr_fun hc (EuclideanSpace.single 1 (1 : ℂ)))
        simpa [euclideanSpace_single_apply] using h1
      exfalso
      have h20 : (2 : ℂ) = 0 := by
        calc (2 : ℂ) = 1 + 1 := by norm_num
          _ = (α : ℂ) + -(α : ℂ) := congrArg₂ (· + ·) ha0.symm ha1.symm
          _ = 0 := add_neg_cancel _
      norm_num at h20
    · exact (eval_contra hα 0 0 (by simp)
        (by simp [l804CounterexampleZCLM_apply])).elim
    · rfl

/-- The Weyl–Pauli group-like unitary system has nontrivial phase cocycle $f(Z X) = -1 \ne 1$ and
is therefore not closed as a subgroup under operator multiplication. -/
theorem pauliGroupLikePhase_nontrivial :
    let hU := isGroupLikeUnitarySystem_pauliGroupLikeSet
    let z : ↥pauliGroupLikeSet := ⟨pauliZOp, mem_pauliGroupLikeSet_Z⟩
    let x : ↥pauliGroupLikeSet := ⟨pauliXOp, mem_pauliGroupLikeSet_X⟩
    let xz : ↥pauliGroupLikeSet := ⟨pauliXZOp, mem_pauliGroupLikeSet_XZ⟩
    groupLikePhase hU (groupLikeIncl z * groupLikeIncl x) = (-1 : unitary ℂ) ∧
      groupLikePhase hU (groupLikeIncl z * groupLikeIncl x) ≠ 1 ∧
      groupLikeRep hU (groupLikeIncl z * groupLikeIncl x) = xz ∧
      pauliZOp * pauliXOp ∉ pauliGroupLikeSet := by
  intro hU z x xz
  have hZX := pauli_mul_relations.2.2.1
  have hmul : ((groupLikeIncl z * groupLikeIncl x : Subgroup.closure pauliGroupLikeSet) :
      unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
      (-1 : unitary ℂ) • (xz : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) := by
    rw [Subgroup.coe_mul, coe_groupLikeIncl, coe_groupLikeIncl]
    exact hZX
  obtain ⟨hf, hσ⟩ := eq_groupLikePhase_and_groupLikeRep_of_eq_smul hU
    (g := groupLikeIncl z * groupLikeIncl x) (α := (-1 : unitary ℂ)) (v := xz) hmul
  have hne : (-1 : unitary ℂ) ≠ 1 := fun h ↦ by
    have hc : (-1 : ℂ) = 1 := congrArg Subtype.val h
    norm_num at hc
  have hnot_mem : pauliZOp * pauliXOp ∉ pauliGroupLikeSet := fun hm ↦ by
    have hsm : (-1 : unitary ℂ) • pauliXZOp = pauliZOp * pauliXOp := hZX.symm
    have heq := hU.eq_of_smul_eq mem_pauliGroupLikeSet_XZ hm hsm
    have hv := congrArg (fun w : unitary _ ↦ ((w : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) (EuclideanSpace.single 0 (1 : ℂ))) 1) heq
    have h1 : (1 : ℂ) = -1 := by
      simpa [ContinuousLinearMap.mul_def, l804CounterexampleZCLM_apply,
        euclideanSpace_single_apply] using hv
    norm_num at h1
  exact ⟨hf, hf ▸ hne, hσ, hnot_mem⟩

private noncomputable def evalAtUnitGroupLikeOrbit
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {U : Set (unitary (K →L[ℂ] K))} (u : ↥U) :
    lp (fun _ : ↥U ↦ ℂ) 2 →L[ℂ] ℂ :=
  innerSL ℂ (l2BasisVec ℂ u)

private lemma evalAtUnitGroupLikeOrbit_apply
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {U : Set (unitary (K →L[ℂ] K))} (u : ↥U) (ξ : lp (fun _ : ↥U ↦ ℂ) 2) :
    evalAtUnitGroupLikeOrbit u ξ = ξ u :=
  inner_l2BasisVec_left (𝕜 := ℂ) u ξ

private lemma adjoint_evalAtUnitGroupLikeOrbit_apply
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {U : Set (unitary (K →L[ℂ] K))} (u : ↥U) (c : ℂ) :
    (evalAtUnitGroupLikeOrbit u).adjoint c = c • l2BasisVec ℂ u := by
  refine ext_inner_right ℂ fun ξ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, evalAtUnitGroupLikeOrbit_apply, inner_smul_left,
    inner_l2BasisVec_left, RCLike.inner_apply, mul_comm]

private lemma isGBessel_evalAtUnitGroupLikeOrbit
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {U : Set (unitary (K →L[ℂ] K))} :
    IsGBessel (evalAtUnitGroupLikeOrbit (U := U)) := by
  rw [isGBessel_iff]
  refine ⟨1, isGBesselWithBound_iff.mpr ⟨zero_le_one, fun ξ ↦ ?_⟩⟩
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hs := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) ξ
  rw [h2] at hs
  have hs' : HasSum (fun u : ↥U ↦ ‖evalAtUnitGroupLikeOrbit u ξ‖ ^ 2) (‖ξ‖ ^ 2) := by
    simpa [Real.rpow_two, evalAtUnitGroupLikeOrbit_apply] using hs
  exact ⟨hs'.summable, by rw [hs'.tsum_eq, one_mul]⟩

private lemma ovfFrameOp_evalAtUnitGroupLikeOrbit
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {U : Set (unitary (K →L[ℂ] K))} :
    ovfFrameOp (evalAtUnitGroupLikeOrbit (U := U)) (evalAtUnitGroupLikeOrbit (U := U)) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ↥U ↦ ℂ) 2) := by
  have hBess := isGBessel_evalAtUnitGroupLikeOrbit (U := U)
  apply ContinuousLinearMap.ext
  intro ξ
  have hs : HasSum (fun u : ↥U ↦
      (evalAtUnitGroupLikeOrbit u).adjoint (evalAtUnitGroupLikeOrbit u ξ))
      (ovfFrameOp (evalAtUnitGroupLikeOrbit (U := U))
        (evalAtUnitGroupLikeOrbit (U := U)) ξ) := by
    simpa only [← ovfFrameOp_eq_gMixedFrameCLM] using hasSum_gMixedFrameCLM hBess hBess ξ
  have hs_xi : HasSum (fun u : ↥U ↦ (ξ u) • l2BasisVec ℂ u) ξ := by
    classical
    have hsingle := lp.hasSum_single (E := fun _ : ↥U ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top ξ
    have heq : (fun u : ↥U ↦ lp.single 2 u (ξ u)) = fun u : ↥U ↦ (ξ u) • l2BasisVec ℂ u := by
      funext u
      rw [l2BasisVec_eq_single, ← lp.single_smul, smul_eq_mul, mul_one]
    exact Eq.mp (congrArg (fun f ↦ HasSum f ξ) heq) hsingle
  have hterm : (fun u : ↥U ↦
      (evalAtUnitGroupLikeOrbit u).adjoint (evalAtUnitGroupLikeOrbit u ξ)) =
      fun u : ↥U ↦ (ξ u) • l2BasisVec ℂ u := by
    funext u
    rw [evalAtUnitGroupLikeOrbit_apply, adjoint_evalAtUnitGroupLikeOrbit_apply]
  have hs' : HasSum (fun u : ↥U ↦ (ξ u) • l2BasisVec ℂ u)
      (ovfFrameOp (evalAtUnitGroupLikeOrbit (U := U))
        (evalAtUnitGroupLikeOrbit (U := U)) ξ) :=
    Eq.mp (congrArg (fun f ↦ HasSum f _) hterm) hs
  exact hs'.unique hs_xi

private lemma injective_adjoint_ovfAnalysis_evalAtUnitGroupLikeOrbit
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {U : Set (unitary (K →L[ℂ] K))} :
    Function.Injective (ovfAnalysis (evalAtUnitGroupLikeOrbit (U := U))).adjoint := by
  classical
  have hBess := isGBessel_evalAtUnitGroupLikeOrbit (U := U)
  have hovf_basis : ∀ u : ↥U,
      ovfAnalysis (evalAtUnitGroupLikeOrbit (U := U)) (l2BasisVec ℂ u) =
        ovfEmbed ℂ (H₀ := ℂ) u (1 : ℂ) := by
    intro u
    have hs1 := hasSum_ovfAnalysis hBess (l2BasisVec ℂ u)
    have hs2 : HasSum (fun v : ↥U ↦ if v = u then ovfEmbed ℂ (H₀ := ℂ) u (1 : ℂ) else 0)
        (ovfEmbed ℂ (H₀ := ℂ) u (1 : ℂ)) :=
      hasSum_ite_eq u (ovfEmbed ℂ (H₀ := ℂ) u (1 : ℂ))
    have hterm : (fun v : ↥U ↦
        ovfEmbed ℂ (H₀ := ℂ) v (evalAtUnitGroupLikeOrbit v (l2BasisVec ℂ u))) =
        fun v : ↥U ↦ if v = u then ovfEmbed ℂ (H₀ := ℂ) u (1 : ℂ) else 0 := by
      funext v
      by_cases hvu : v = u
      · subst hvu
        simp [evalAtUnitGroupLikeOrbit_apply]
      · simp [hvu, evalAtUnitGroupLikeOrbit_apply]
    exact (Eq.mp (congrArg (fun f ↦ HasSum f _) hterm) hs1).unique hs2
  have h1_inner : ∀ w : ℂ, ⟪(1 : ℂ), w⟫_ℂ = w := fun w ↦ by
    rw [RCLike.inner_apply, map_one, mul_one]
  have heval : ∀ (u : ↥U) (z : HilbertTensor ℂ (lp (fun _ : ↥U ↦ ℂ) 2) ℂ),
      (ovfEmbed ℂ (H₀ := ℂ) u).adjoint z =
        ⟪l2BasisVec ℂ u, (ovfAnalysis (evalAtUnitGroupLikeOrbit (U := U))).adjoint z⟫_ℂ :=
    fun u z ↦ ((h1_inner ((ovfEmbed ℂ (H₀ := ℂ) u).adjoint z)).symm.trans
      ((ContinuousLinearMap.adjoint_inner_right (ovfEmbed ℂ (H₀ := ℂ) u) (1 : ℂ) z).trans
        ((congrArg (fun w ↦ ⟪w, z⟫_ℂ) (hovf_basis u).symm).trans
          (ContinuousLinearMap.adjoint_inner_right
            (ovfAnalysis (evalAtUnitGroupLikeOrbit (U := U))) (l2BasisVec ℂ u) z).symm)))
  intro z₁ z₂ hy
  exact ext_hilbertTensor_of_adjoint_ovfEmbed_eq fun u ↦
    (heval u z₁).trans
      ((congrArg (fun ξ ↦ ⟪l2BasisVec ℂ u, ξ⟫_ℂ) hy).trans (heval u z₂).symm)

private lemma groupLikeOrbitFamily_leftRegular_eq
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    {U : Set (unitary (K →L[ℂ] K))} (hU : IsGroupLikeUnitarySystem U) :
    groupLikeOrbitFamily (groupLikeLeftRegular (𝕜 := ℂ) hU)
      (innerSL ℂ (l2BasisVec ℂ (groupLikeUnit hU))) =
      evalAtUnitGroupLikeOrbit := by
  funext u
  apply ContinuousLinearMap.ext
  intro ξ
  have hinv_eq : (((groupLikeLeftRegular (𝕜 := ℂ) hU u)⁻¹ :
      unitary (lp (fun _ : ↥U ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥U ↦ ℂ) 2)) :
      lp (fun _ : ↥U ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥U ↦ ℂ) 2) =
      (groupLikeLeftRegularOp (𝕜 := ℂ) hU u).adjoint := by
    have h1 : (((groupLikeLeftRegular (𝕜 := ℂ) hU u)⁻¹ :
        unitary (lp (fun _ : ↥U ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥U ↦ ℂ) 2)) :
        lp (fun _ : ↥U ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥U ↦ ℂ) 2) =
        (star (groupLikeLeftRegular (𝕜 := ℂ) hU u) :
          lp (fun _ : ↥U ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥U ↦ ℂ) 2) :=
      congrArg Subtype.val (Unitary.star_eq_inv _).symm
    have h2 : (star (groupLikeLeftRegular (𝕜 := ℂ) hU u) :
        lp (fun _ : ↥U ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥U ↦ ℂ) 2) =
        ((groupLikeLeftRegular (𝕜 := ℂ) hU u :
          lp (fun _ : ↥U ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥U ↦ ℂ) 2)).adjoint :=
      rfl
    exact h1.trans (h2.trans (congrArg ContinuousLinearMap.adjoint (coe_groupLikeLeftRegular hU u)))
  calc groupLikeOrbitFamily (groupLikeLeftRegular (𝕜 := ℂ) hU)
          (innerSL ℂ (l2BasisVec ℂ (groupLikeUnit hU))) u ξ
      = innerSL ℂ (l2BasisVec ℂ (groupLikeUnit hU))
          ((((groupLikeLeftRegular (𝕜 := ℂ) hU u)⁻¹ :
            unitary (lp (fun _ : ↥U ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥U ↦ ℂ) 2)) :
            lp (fun _ : ↥U ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥U ↦ ℂ) 2) ξ) :=
          groupLikeOrbitFamily_apply _ _ _ _
    _ = innerSL ℂ (l2BasisVec ℂ (groupLikeUnit hU))
          ((groupLikeLeftRegularOp (𝕜 := ℂ) hU u).adjoint ξ) :=
          congrArg (fun op : lp (fun _ : ↥U ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥U ↦ ℂ) 2 ↦
            innerSL ℂ (l2BasisVec ℂ (groupLikeUnit hU)) (op ξ)) hinv_eq
    _ = ⟪l2BasisVec ℂ (groupLikeUnit hU),
          (groupLikeLeftRegularOp (𝕜 := ℂ) hU u).adjoint ξ⟫_ℂ :=
          innerSL_apply_apply (𝕜 := ℂ) (l2BasisVec ℂ (groupLikeUnit hU))
            ((groupLikeLeftRegularOp (𝕜 := ℂ) hU u).adjoint ξ)
    _ = ⟪groupLikeLeftRegularOp (𝕜 := ℂ) hU u (l2BasisVec ℂ (groupLikeUnit hU)), ξ⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ⟪l2BasisVec ℂ u, ξ⟫_ℂ := by
          have hbasis : groupLikeLeftRegularOp (𝕜 := ℂ) hU u (l2BasisVec ℂ (groupLikeUnit hU)) =
              l2BasisVec ℂ u := by
            rw [groupLikeLeftRegularOp_l2BasisVec, groupLikeIncl_unit, mul_one,
              groupLikePhase_incl, groupLikeRep_incl, OneMemClass.coe_one, one_smul ℂ]
          exact congrArg (fun v ↦ ⟪v, ξ⟫_ℂ) hbasis
    _ = evalAtUnitGroupLikeOrbit u ξ := rfl

/-- Concrete genuinely projective intended-domain non-vacuity witness on
`pauliGroupLikeSet = {I, X, Z, X Z}` over `EuclideanSpace ℂ (Fin 2)`: the left regular
representation `π = groupLikeLeftRegular hU` on `ℓ²(pauliGroupLikeSet, ℂ)` together with the
evaluation functional `A = innerSL ℂ (l2BasisVec ℂ (groupLikeUnit hU))` forms a Parseval
group-like OVF generator with nontrivial cocycle `f(Z X) = -1 ≠ 1` and injective
`(ovfAnalysis (groupLikeOrbitFamily π A)).adjoint` (verifying all hypotheses of Theorem 5.5
jointly on a non-subgroup projective unitary system). -/
theorem pauliWitness_nonvacuity :
    let hU := isGroupLikeUnitarySystem_pauliGroupLikeSet
    let π := groupLikeLeftRegular (𝕜 := ℂ) hU
    let A : lp (fun _ : ↥pauliGroupLikeSet ↦ ℂ) 2 →L[ℂ] ℂ :=
      innerSL ℂ (l2BasisVec ℂ (groupLikeUnit hU))
    groupLikePhase hU (groupLikeIncl ⟨pauliZOp, mem_pauliGroupLikeSet_Z⟩ *
      groupLikeIncl ⟨pauliXOp, mem_pauliGroupLikeSet_X⟩) ≠ 1 ∧
      IsParsevalGroupLikeOVFGenerator hU π A A ∧
      Function.Injective (ovfAnalysis (groupLikeOrbitFamily π A)).adjoint := by
  intro hU π A
  have horb : groupLikeOrbitFamily π A = evalAtUnitGroupLikeOrbit :=
    groupLikeOrbitFamily_leftRegular_eq hU
  have hParseval : IsParsevalGroupLikeOVFGenerator hU π A A := by
    rw [isParsevalGroupLikeOVFGenerator_iff]
    refine ⟨(isGroupLikeUnitaryRep_leftRegular hU).1, ?_⟩
    exact Eq.mpr (congrArg (fun F ↦ IsParsevalFactorableWeakOVF F F) horb)
      (isParsevalFactorableWeakOVF_iff.mpr
        ⟨isGBessel_evalAtUnitGroupLikeOrbit, isGBessel_evalAtUnitGroupLikeOrbit,
          ovfFrameOp_evalAtUnitGroupLikeOrbit⟩)
  have hinj : Function.Injective (ovfAnalysis (groupLikeOrbitFamily π A)).adjoint :=
    Eq.mpr (congrArg (fun F ↦ Function.Injective (ovfAnalysis F).adjoint) horb)
      injective_adjoint_ovfAnalysis_evalAtUnitGroupLikeOrbit
  exact ⟨pauliGroupLikePhase_nontrivial.2.1, hParseval, hinj⟩

end PauliWitness

end Papers.arxiv_2011_05875
