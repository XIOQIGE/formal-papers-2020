module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Krumm, Philipp A. Hoehn, Markus P.
   Mueller, "Quantum reference frame transformations as symmetries and the paradox of the third
   particle", Quantum 5, 530 (2021) (accepted 2021-06-18; arXiv:2011.01951, updated 2021-08-21),
   https://arxiv.org/abs/2011.01951, DOI: https://doi.org/10.22331/q-2021-08-27-530. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2011_01951.SubsystemDefs
public import TauCeti.Algebra.Star.Projection.Family

/-!
# $\mathcal{G}$-System Symmetry Group and Relational Physical Subspace

This module formalizes the symmetry characterization and relational subspace structure from
Sections 3.1--3.3 of `arXiv:2011.01951` (*Quantum* 5, 530 (2021)): the projective measurement
$\{\Pi_{\mathbf{h}}\}$, the
relation-conditional translation characterization of $\mathcal{U}_{\mathrm{sym}}$
(`LemDecomposeU`), the coherent group-averaging identity $\Pi_{\mathrm{phys}} =
\Pi'_{\mathrm{phys}}$ (`lem_proj`), and the relational Hilbert space isomorphism
$\mathcal{H}_{\mathrm{phys}} \cong \mathcal{H}^{\otimes (N-1)}$ (`lem_hphys`).

## Main declarations

* `Papers.arxiv_2011_01951.isCompleteOrthogonalProjectionFamily_relSectorProj`:
  $\{\Pi_{\mathbf{h}}\}$ is a complete orthogonal projection family.
* `Papers.arxiv_2011_01951.isGSystemSymmetry_iff_exists_condTransMat`,
  `Papers.arxiv_2011_01951.symmetrySubgroup`, `Papers.arxiv_2011_01951.condTransMulEquiv`:
  Lemma 5 (`LemDecomposeU`) characterizing $\mathcal{U}_{\mathrm{sym}}$.
* `Papers.arxiv_2011_01951.physAvgSym_eq_physProj`,
  `Papers.arxiv_2011_01951.physAvgGlobal_eq_physProj`,
  `Papers.arxiv_2011_01951.physAvgSym_eq_physAvgGlobal`: Lemma 11 (`lem_proj`).
* `Papers.arxiv_2011_01951.physSubspaceEquiv`, `Papers.arxiv_2011_01951.finrank_physSubspace`:
  Lemma 9 (`lem_hphys`) establishing $\mathcal{H}_{\mathrm{phys}} \simeqₗᵢ[ℂ]
  \mathcal{H}^{\otimes (N-1)}$.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex`): `LemDecomposeU`, `eqRep`, `lem_hphys`,
  `lem_proj`,
  `eqProjPhys`.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

/-! ### Relative-sector projective measurement and Lemma 5 (`LemDecomposeU`) -/

@[simp]
theorem relSectorProj_conjTranspose {G : Type*} [CommGroup G] [Fintype G] {N : ℕ}
    (h : Fin (N - 1) → G) :
    (relSectorProj h)ᴴ = relSectorProj h := by
  rw [relSectorProj_def, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun g _ ↦ ketBra_conjTranspose _ _

theorem relSectorProj_mul_relSectorProj {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (h₁ h₂ : Fin (N - 1) → G) :
    relSectorProj h₁ * relSectorProj h₂ =
      if h₁ = h₂ then relSectorProj h₁ else 0 := by
  rw [relSectorProj_def, relSectorProj_def, Finset.sum_mul]
  by_cases hh : h₁ = h₂
  · subst hh
    simp only [↓reduceIte, ← relSectorProj_def]
    rw [relSectorProj_def]
    refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single g₁]
    · rw [ketBra_mul_ketBra, inner_configKet_self, one_smul]
    · intro g₂ _ hg₂
      have hne : configOfRel g₁ h₁ ≠ configOfRel g₂ h₁ := fun hc ↦
        hg₂ ((configOfRel_eq_iff.mp hc).1.symm)
      rw [ketBra_mul_ketBra, inner_configKet_of_ne hne, zero_smul]
    · simp
  · simp only [hh, ↓reduceIte]
    refine Finset.sum_eq_zero fun g₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun g₂ _ ↦ ?_
    have hne : configOfRel g₁ h₁ ≠ configOfRel g₂ h₂ := fun hc ↦
      hh ((configOfRel_eq_iff.mp hc).2)
    rw [ketBra_mul_ketBra, inner_configKet_of_ne hne, zero_smul]

theorem sum_relSectorProj (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    (∑ h : Fin (N - 1) → G, relSectorProj h) = 1 := by
  apply Matrix.toEuclideanLin.injective
  ext ξ x
  have hsum : Matrix.toEuclideanLin (∑ h : Fin (N - 1) → G, relSectorProj h) ξ = ξ := by
    let e : G × (Fin (N - 1) → G) ≃ (Fin N → G) :=
      { toFun := fun p ↦ configOfRel p.1 p.2
        invFun := fun x ↦ (x 0, relTuple x)
        left_inv := fun p ↦ by
          ext
          · simp
          · exact congrFun (relTuple_configOfRel p.1 p.2) _
        right_inv := configOfRel_zero_relTuple }
    rw [map_sum, LinearMap.sum_apply]
    simp only [relSectorProj_def, map_sum, LinearMap.sum_apply, toEuclideanLin_ketBra,
      inner_configKet_left]
    rw [Finset.sum_comm,
      ← Fintype.sum_prod_type
        (f := fun p ↦ ξ (configOfRel p.1 p.2) • configKet (configOfRel p.1 p.2))]
    exact (e.sum_comp (fun y ↦ ξ y • configKet y)).trans (sum_smul_configKet ξ)
  rw [hsum, toEuclideanLin_one]

/-- The relative-sector projectors $\{\Pi_{\mathbf{h}}\}_{\mathbf{h} \in \mathcal{G}^{N-1}}$ form
a complete orthogonal projection family (`qrf.tex:413`). -/
theorem isCompleteOrthogonalProjectionFamily_relSectorProj (G : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] (N : ℕ) [NeZero N] :
    TauCeti.IsCompleteOrthogonalProjectionFamily (relSectorProj (G := G) (N := N)) := by
  rw [TauCeti.isCompleteOrthogonalProjectionFamily_iff,
    CompleteOrthogonalIdempotents.iff_ortho_complete]
  refine ⟨⟨fun h₁ h₂ hne ↦ ?_, sum_relSectorProj G N⟩, fun h ↦ ?_⟩
  · simpa [hne] using relSectorProj_mul_relSectorProj h₁ h₂
  · rw [isStarProjection_iff']
    refine ⟨?_, relSectorProj_conjTranspose h⟩
    simpa [IsIdempotentElem] using relSectorProj_mul_relSectorProj h h

/-- Lemma 5 (`LemDecomposeU`, `qrf.tex:415-423`): the symmetry unitaries of an $N$-particle
$\mathcal{G}$-system are precisely the relation-conditional global translations
$U = \bigoplus_{\mathbf{h} \in \mathcal{G}^{N-1}} U_{f(\mathbf{h})}^{\otimes N}$. -/
theorem isGSystemSymmetry_iff_exists_condTransMat {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {U : SystemMat G N} :
    IsGSystemSymmetry U ↔ ∃ f : (Fin (N - 1) → G) → G, U = condTransMat f := by
  refine ⟨fun hU ↦ ?_, fun ⟨f, hf⟩ ↦ hf ▸ isGSystemSymmetry_condTransMat f⟩
  rcases (isGSystemSymmetry_def U).mp hU with ⟨_, _, h2, h3⟩
  let f : (Fin (N - 1) → G) → G := fun h ↦ (h2 1 h).choose
  have hf : ∀ h : Fin (N - 1) → G,
      Matrix.toEuclideanLin U (configKet (configOfRel 1 h)) =
        configKet (configOfRel (f h) h) := fun h ↦ (h2 1 h).choose_spec
  refine ⟨f, Matrix.toEuclideanLin.injective ?_⟩
  ext ξ y
  have hket : ∀ x : Fin N → G,
      Matrix.toEuclideanLin U (configKet x) =
        Matrix.toEuclideanLin (condTransMat f) (configKet x) := by
    intro x
    have hx : configKet x =
        Matrix.toEuclideanLin (globalTransMat G N (x 0))
          (configKet (configOfRel 1 (relTuple x))) := by
      rw [toEuclideanLin_globalTransMat_configOfRel, mul_one, configOfRel_zero_relTuple]
    calc
      Matrix.toEuclideanLin U (configKet x)
        = Matrix.toEuclideanLin (globalTransMat G N (x 0))
            (Matrix.toEuclideanLin U (configKet (configOfRel 1 (relTuple x)))) :=
          h3 (x 0) x _ hx
      _ = Matrix.toEuclideanLin (globalTransMat G N (x 0))
            (configKet (configOfRel (f (relTuple x)) (relTuple x))) := by rw [hf]
      _ = configKet (configOfRel (f (relTuple x) * x 0) (relTuple x)) := by
          rw [toEuclideanLin_globalTransMat_configOfRel, mul_comm]
      _ = Matrix.toEuclideanLin (condTransMat f) (configKet x) := by
          conv_rhs => rw [← configOfRel_zero_relTuple x]
          rw [toEuclideanLin_condTransMat_configOfRel]
  have hξ : Matrix.toEuclideanLin U ξ = Matrix.toEuclideanLin (condTransMat f) ξ := by
    conv_lhs => rw [← sum_smul_configKet ξ]
    conv_rhs => rw [← sum_smul_configKet ξ]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, map_smul, hket x]
  exact congrArg (fun v : SystemSpace G N ↦ v y) hξ

theorem condTransMat_injective {G : Type*} [CommGroup G] [Finite G]
    {N : ℕ} [NeZero N] :
    Function.Injective (condTransMat (G := G) (N := N)) := by
  cases nonempty_fintype G
  classical
  intro f₁ f₂ heq
  ext h
  have hket : Matrix.toEuclideanLin (condTransMat f₁) (configKet (configOfRel 1 h)) =
      Matrix.toEuclideanLin (condTransMat f₂) (configKet (configOfRel 1 h)) := by rw [heq]
  rw [toEuclideanLin_condTransMat_configOfRel, toEuclideanLin_condTransMat_configOfRel,
    mul_one, mul_one] at hket
  exact (configOfRel_eq_iff.mp (configKet_injective hket)).1

/-- Subgroup $\mathcal{U}_{\mathrm{sym}} \le \mathcal{U}(\mathcal{H}^{\otimes N})$ of
$\mathcal{G}$-system symmetries. -/
noncomputable def symmetrySubgroup (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] : Subgroup (Matrix.unitaryGroup (Fin N → G) ℂ) where
  carrier := {U | IsGSystemSymmetry U.1}
  mul_mem' {U₁ U₂} h₁ h₂ := by
    obtain ⟨f₁, hf₁⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp h₁
    obtain ⟨f₂, hf₂⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp h₂
    change IsGSystemSymmetry (U₁.1 * U₂.1)
    rw [hf₁, hf₂, ← condTransMat_mul]
    exact isGSystemSymmetry_condTransMat (f₁ * f₂)
  one_mem' := by
    change IsGSystemSymmetry 1
    rw [← condTransMat_one]
    exact isGSystemSymmetry_condTransMat 1
  inv_mem' {U} hU := by
    change IsGSystemSymmetry U.1ᴴ
    exact isGSystemSymmetry_conjTranspose hU

/-- Group isomorphism $(\mathcal{G}^{N-1} \to \mathcal{G}) \simeq* \mathcal{U}_{\mathrm{sym}}$. -/
noncomputable def condTransMulEquiv (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    ((Fin (N - 1) → G) → G) ≃* symmetrySubgroup G N where
  toFun f := ⟨⟨condTransMat f, condTransMat_mem_unitaryGroup f⟩,
    isGSystemSymmetry_condTransMat f⟩
  invFun U := (isGSystemSymmetry_iff_exists_condTransMat.mp U.2).choose
  left_inv f := by
    have h := (isGSystemSymmetry_iff_exists_condTransMat.mp
      (isGSystemSymmetry_condTransMat f)).choose_spec
    exact condTransMat_injective h.symm
  right_inv U := by
    ext x y
    have hspec := (isGSystemSymmetry_iff_exists_condTransMat.mp U.2).choose_spec
    exact congrArg (fun M : SystemMat G N ↦ M x y) hspec.symm
  map_mul' f₁ f₂ := by
    ext x y
    exact congrArg (fun M : SystemMat G N ↦ M x y) (condTransMat_mul f₁ f₂)

/-- Equivalence between $(\mathcal{G}^{N-1} \to \mathcal{G})$ and `{U // IsGSystemSymmetry U}`. -/
noncomputable def condTransSymmetryEquiv (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    ((Fin (N - 1) → G) → G) ≃ {U : SystemMat G N // IsGSystemSymmetry U} where
  toFun f := ⟨condTransMat f, isGSystemSymmetry_condTransMat f⟩
  invFun U := (isGSystemSymmetry_iff_exists_condTransMat.mp U.2).choose
  left_inv f := by
    have h := (isGSystemSymmetry_iff_exists_condTransMat.mp
      (isGSystemSymmetry_condTransMat f)).choose_spec
    exact condTransMat_injective h.symm
  right_inv U := Subtype.ext
    (isGSystemSymmetry_iff_exists_condTransMat.mp U.2).choose_spec.symm

theorem sum_symmetrySubtype {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {α : Type*} [AddCommMonoid α] (F : SystemMat G N → α) :
    (∑ U : {U : SystemMat G N // IsGSystemSymmetry U}, F U.1) =
      ∑ f : (Fin (N - 1) → G) → G, F (condTransMat f) :=
  ((condTransSymmetryEquiv G N).sum_comp (fun U ↦ F U.1)).symm

@[simp]
theorem card_symmetrySubtype (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    Fintype.card {U : SystemMat G N // IsGSystemSymmetry U} =
      Fintype.card ((Fin (N - 1) → G) → G) :=
  Fintype.card_congr (condTransSymmetryEquiv G N).symm

/-! ### Lemma 9 (`lem_hphys`) and Lemma 11 (`lem_proj`) -/

/-- Equation (`eqProjPhys`, `qrf.tex:557`): coherent $\mathcal{G}$-averaging projects every
classical configuration $|g, \mathbf{h}g\rangle \in \mathcal{H}_{\mathbf{h}}$ to
$\frac{1}{\sqrt{|\mathcal{G}|}} |\mathbf{h}; \mathbf{1}\rangle$. -/
theorem toEuclideanLin_physAvgGlobal_configOfRel {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} (g : G) (h : Fin (N - 1) → G) :
    Matrix.toEuclideanLin (physAvgGlobal G N) (configKet (configOfRel g h)) =
      ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) • charState h 1 := by
  rw [physAvgGlobal_def, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  have hsum : (∑ g' : G, Matrix.toEuclideanLin (globalTransMat G N g')
      (configKet (configOfRel g h))) = ∑ k : G, configKet (configOfRel k h) := by
    calc
      (∑ g' : G, Matrix.toEuclideanLin (globalTransMat G N g') (configKet (configOfRel g h)))
        = ∑ g' : G, configKet (configOfRel (g' * g) h) :=
          Finset.sum_congr rfl fun g' _ ↦ toEuclideanLin_globalTransMat_configOfRel g' g h
      _ = ∑ k : G, configKet (configOfRel k h) :=
          Equiv.sum_comp (Equiv.mulRight g) fun k ↦ configKet (configOfRel k h)
  have hchar : charState h 1 =
      ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) • ∑ k : G, configKet (configOfRel k h) := by
    rw [charState_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MulChar.one_apply (Group.isUnit k⁻¹), one_smul]
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (Real.sqrt (Fintype.card G) : ℂ) * (Real.sqrt (Fintype.card G) : ℂ) =
      (Fintype.card G : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt hpos.le
  rw [hsum, hchar, smul_smul, ← mul_inv, hsq]

private theorem sum_apply_eq_zero_of_mulLeft {ι : Type*} [Group ι] [Fintype ι]
    (Φ : ι → ℂ) {a : ι} {c : ℂ} (hc : c ≠ 1) (hΦ : ∀ x : ι, Φ (a * x) = c * Φ x) :
    (∑ x : ι, Φ x) = 0 := by
  have heq : (∑ x : ι, Φ x) = c * ∑ x : ι, Φ x := by
    calc
      (∑ x : ι, Φ x) = ∑ x : ι, Φ (a * x) := (Equiv.sum_comp (Equiv.mulLeft a) Φ).symm
      _ = ∑ x : ι, c * Φ x := Finset.sum_congr rfl fun x _ ↦ hΦ x
      _ = c * ∑ x : ι, Φ x := (Finset.mul_sum _ _ _).symm
  have hsub : (1 - c) * ∑ x : ι, Φ x = 0 := by linear_combination heq
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc.symm)

theorem physAvgGlobal_eq_physProj (G : Type*) [CommGroup G] [Fintype G]
    (N : ℕ) [NeZero N] :
    physAvgGlobal G N = physProj G N := by
  classical
  refine eq_of_toEuclideanLin_charState_eq fun h χ ↦ ?_
  rw [physAvgGlobal_def, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
    toEuclideanLin_physProj_charState]
  have hsum : (∑ g : G, Matrix.toEuclideanLin (globalTransMat G N g) (charState h χ)) =
      (∑ g : G, χ g) • charState h χ := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun g _ ↦ toEuclideanLin_globalTransMat_charState g h χ
  rw [hsum, smul_smul]
  by_cases hχ : χ = 1
  · subst hχ
    have h1 : (∑ g : G, (1 : MulChar G ℂ) g) = (Fintype.card G : ℂ) := by
      calc
        (∑ g : G, (1 : MulChar G ℂ) g) = ∑ _ : G, (1 : ℂ) :=
          Finset.sum_congr rfl fun g _ ↦ MulChar.one_apply (Group.isUnit g)
        _ = (Fintype.card G : ℂ) := by simp
    rw [h1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
    simp
  · rw [MulChar.sum_eq_zero_of_ne_one hχ, mul_zero, zero_smul]
    simp [hχ]

/-- Lemma 11 (`lem_proj`, `qrf.tex:551-553`): $\Pi_{\mathrm{phys}} = \Pi_{\mathrm{phys}}'$ and
coincides with the orthogonal eigenbasis projector onto $\mathcal{H}_{\mathrm{phys}}$. -/
theorem physAvgSym_eq_physProj (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    physAvgSym G N = physProj G N := by
  classical
  refine eq_of_toEuclideanLin_charState_eq fun h χ ↦ ?_
  rw [physAvgSym_def, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
    sum_symmetrySubtype (fun U ↦ Matrix.toEuclideanLin U (charState h χ)),
    card_symmetrySubtype, toEuclideanLin_physProj_charState]
  have hsum : (∑ f : (Fin (N - 1) → G) → G,
      Matrix.toEuclideanLin (condTransMat f) (charState h χ)) =
      (∑ f : (Fin (N - 1) → G) → G, χ (f h)) • charState h χ := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun f _ ↦ toEuclideanLin_condTransMat_charState f h χ
  rw [hsum, smul_smul]
  by_cases hχ : χ = 1
  · subst hχ
    have h1 : (∑ f : (Fin (N - 1) → G) → G, (1 : MulChar G ℂ) (f h)) =
        (Fintype.card ((Fin (N - 1) → G) → G) : ℂ) := by
      calc
        (∑ f : (Fin (N - 1) → G) → G, (1 : MulChar G ℂ) (f h)) = ∑ _ : _, (1 : ℂ) :=
          Finset.sum_congr rfl fun f _ ↦ MulChar.one_apply (Group.isUnit (f h))
        _ = _ := by simp
    rw [h1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
    simp
  · have ⟨g, hg⟩ : ∃ g : G, χ g ≠ 1 := by
      by_contra! hall
      exact hχ (MulChar.ext fun u ↦
        (hall u).trans (MulChar.one_apply (R' := ℂ) u.isUnit).symm)
    have hz : (∑ f : (Fin (N - 1) → G) → G, χ (f h)) = 0 :=
      sum_apply_eq_zero_of_mulLeft (a := fun _ ↦ g) (fun f ↦ χ (f h)) hg fun f ↦ by
        change χ (g * f h) = χ g * χ (f h)
        exact map_mul χ g (f h)
    rw [hz, mul_zero, zero_smul]
    simp [hχ]

theorem physAvgSym_eq_physAvgGlobal (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    physAvgSym G N = physAvgGlobal G N :=
  (physAvgSym_eq_physProj G N).trans (physAvgGlobal_eq_physProj G N).symm

theorem physSuperop_eq_physProj_conj {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (A : SystemMat G N) :
    physSuperop G N A = physProj G N * A * physProj G N := by
  rw [physSuperop_apply, physAvgSym_eq_physProj]

theorem mem_physSubspace_iff_physProj_eq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {ψ : SystemSpace G N} :
    ψ ∈ physSubspace G N ↔ Matrix.toEuclideanLin (physProj G N) ψ = ψ := by
  classical
  refine ⟨fun hψ ↦ ?_, fun hψ ↦ ?_⟩
  · rw [physSubspace_def] at hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨h, rfl⟩; simp
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy]
    · intro c x _ hx; rw [map_smul, hx]
  · rw [← hψ, physProj_def, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun h _ ↦ ?_
    rw [toEuclideanLin_ketBra]
    exact Submodule.smul_mem _ _ (charState_mem_physSubspace h)

theorem mem_physSubspace_iff_forall_globalTrans {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {ψ : SystemSpace G N} :
    ψ ∈ physSubspace G N ↔
      ∀ g : G, Matrix.toEuclideanLin (globalTransMat G N g) ψ = ψ := by
  refine ⟨fun hψ g ↦ ?_, fun hinv ↦ ?_⟩
  · rw [physSubspace_def] at hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨h, rfl⟩
      rw [toEuclideanLin_globalTransMat_charState, MulChar.one_apply (Group.isUnit g), one_smul]
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy]
    · intro c x _ hx; rw [map_smul, hx]
  · rw [mem_physSubspace_iff_physProj_eq, ← physAvgGlobal_eq_physProj, physAvgGlobal_def,
      map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
    have hsum : (∑ g : G, Matrix.toEuclideanLin (globalTransMat G N g) ψ) =
        (Fintype.card G : ℂ) • ψ := by
      calc
        (∑ g : G, Matrix.toEuclideanLin (globalTransMat G N g) ψ) = ∑ _ : G, ψ :=
          Finset.sum_congr rfl fun g _ ↦ hinv g
        _ = Fintype.card G • ψ := Finset.sum_const ψ
        _ = (Fintype.card G : ℂ) • ψ := (Nat.cast_smul_eq_nsmul ℂ (Fintype.card G) ψ).symm
    rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

theorem mem_physSubspace_iff_forall_symmetry {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {ψ : SystemSpace G N} :
    ψ ∈ physSubspace G N ↔
      ∀ U : SystemMat G N, IsGSystemSymmetry U → Matrix.toEuclideanLin U ψ = ψ := by
  refine ⟨fun hψ U hU ↦ ?_, fun hinv ↦
    mem_physSubspace_iff_forall_globalTrans.mpr fun g ↦
      hinv _ (isGSystemSymmetry_globalTransMat g)⟩
  obtain ⟨f, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hU
  rw [physSubspace_def] at hψ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨h, rfl⟩
    rw [toEuclideanLin_condTransMat_charState, MulChar.one_apply (Group.isUnit (f h)), one_smul]
  · simp
  · intro x y _ _ hx hy; rw [map_add, hx, hy]
  · intro c x _ hx; rw [map_smul, hx]

/-- Lemma 9 (`lem_hphys`, `qrf.tex:515-517`): isometric linear isomorphism
$\mathcal{H}_{\mathrm{phys}} \simeqₗᵢ[ℂ] \mathcal{H}^{\otimes (N-1)}$ mapping
$|\mathbf{h}; \mathbf{1}\rangle \mapsto |\mathbf{h}\rangle$. -/
noncomputable def physSubspaceEquiv (G : Type*) [CommGroup G] [Fintype G]
    (N : ℕ) [NeZero N] :
    physSubspace G N ≃ₗᵢ[ℂ] SystemSpace G (N - 1) where
  toFun ψ := ∑ h : Fin (N - 1) → G, ⟪charState h 1, ψ.1⟫_ℂ • configKet h
  map_add' ψ₁ ψ₂ := by simp [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by simp [inner_smul_right, mul_smul, Finset.smul_sum]
  invFun φ := ⟨∑ h : Fin (N - 1) → G, φ h • charState h 1,
    Submodule.sum_mem _ fun h _ ↦ Submodule.smul_mem _ _ (charState_mem_physSubspace h)⟩
  left_inv ψ := by
    classical
    ext x
    have hmem : ψ.1 ∈ physSubspace G N := ψ.2
    have horth : ∀ h : Fin (N - 1) → G, ∀ χ : MulChar G ℂ, χ ≠ 1 →
        ⟪charState h χ, ψ.1⟫_ℂ = 0 := fun h χ hχ ↦
      inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal _ _).mp (charState_mem_orthogonal_physSubspace h hχ) ψ.1 hmem)
    have hrepr := (charOrthonormalBasis G N).sum_repr ψ.1
    have hexp : ∑ h : Fin (N - 1) → G, ⟪charState h 1, ψ.1⟫_ℂ • charState h 1 = ψ.1 := by
      have hfull : ∑ p : (Fin (N - 1) → G) × MulChar G ℂ,
          ⟪charState p.1 p.2, ψ.1⟫_ℂ • charState p.1 p.2 = ψ.1 := by
        simpa [OrthonormalBasis.repr_apply_apply] using hrepr
      conv_rhs => rw [← hfull, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      symm
      rw [Finset.sum_eq_single 1]
      · intro χ _ hχ; rw [horth h χ hχ, zero_smul]
      · simp
    have hcoeff : ∀ h : Fin (N - 1) → G,
        (∑ j : Fin (N - 1) → G, ⟪charState j 1, ψ.1⟫_ℂ • configKet j) h =
          ⟪charState h 1, ψ.1⟫_ℂ := by
      intro h
      rw [← inner_configKet_left, inner_sum, Finset.sum_eq_single h]
      · rw [inner_smul_right, inner_configKet_self, mul_one]
      · intro j _ hj; rw [inner_smul_right, inner_configKet_of_ne hj.symm, mul_zero]
      · simp
    simp only [hcoeff]
    exact congrArg (fun v : SystemSpace G N ↦ v x) hexp
  right_inv φ := by
    ext k
    dsimp only
    rw [← inner_configKet_left, inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_right, inner_configKet_self, mul_one, inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_right, inner_charState_self, mul_one]
      · intro j _ hj
        rw [inner_smul_right, inner_charState_of_ne (Or.inl hj.symm), mul_zero]
      · simp
    · intro h _ hk
      rw [inner_smul_right, inner_configKet_of_ne hk.symm, mul_zero]
    · simp
  norm_map' ψ := by
    classical
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    congr 2
    have hmem : ψ.1 ∈ physSubspace G N := ψ.2
    have horth : ∀ h : Fin (N - 1) → G, ∀ χ : MulChar G ℂ, χ ≠ 1 →
        ⟪charState h χ, ψ.1⟫_ℂ = 0 := fun h χ hχ ↦
      inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal _ _).mp (charState_mem_orthogonal_physSubspace h hχ) ψ.1 hmem)
    have hexp : ∑ h : Fin (N - 1) → G, ⟪charState h 1, ψ.1⟫_ℂ • charState h 1 = ψ.1 := by
      have hfull : ∑ p : (Fin (N - 1) → G) × MulChar G ℂ,
          ⟪charState p.1 p.2, ψ.1⟫_ℂ • charState p.1 p.2 = ψ.1 := by
        simpa [OrthonormalBasis.repr_apply_apply] using (charOrthonormalBasis G N).sum_repr ψ.1
      conv_rhs => rw [← hfull, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      symm
      rw [Finset.sum_eq_single 1]
      · intro χ _ hχ; rw [horth h χ hχ, zero_smul]
      · simp
    calc
      ⟪∑ h, ⟪charState h 1, ψ.1⟫_ℂ • configKet h,
          ∑ j, ⟪charState j 1, ψ.1⟫_ℂ • configKet j⟫_ℂ
        = ∑ h : Fin (N - 1) → G,
            star ⟪charState h 1, ψ.1⟫_ℂ * ⟪charState h 1, ψ.1⟫_ℂ := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [inner_sum, Finset.sum_eq_single h]
          · rw [inner_smul_left, inner_smul_right, inner_configKet_self, mul_one,
              starRingEnd_apply]
          · intro j _ hj
            rw [inner_smul_left, inner_smul_right, inner_configKet_of_ne hj.symm,
              mul_zero, mul_zero]
          · simp
      _ = ⟪∑ h, ⟪charState h 1, ψ.1⟫_ℂ • charState h 1,
            ∑ j, ⟪charState j 1, ψ.1⟫_ℂ • charState j 1⟫_ℂ := by
          symm
          rw [sum_inner]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [inner_sum, Finset.sum_eq_single h]
          · rw [inner_smul_left, inner_smul_right, inner_charState_self, mul_one,
              starRingEnd_apply]
          · intro j _ hj
            rw [inner_smul_left, inner_smul_right, inner_charState_of_ne (Or.inl hj.symm),
              mul_zero, mul_zero]
          · simp
      _ = ⟪ψ.1, ψ.1⟫_ℂ := by rw [hexp]

theorem finrank_physSubspace (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) [NeZero N] :
    Module.finrank ℂ (physSubspace G N) = Fintype.card G ^ (N - 1) := by
  rw [(physSubspaceEquiv G N).toLinearEquiv.finrank_eq, finrank_euclideanSpace,
    Fintype.card_fun, Fintype.card_fin]

end Papers.arxiv_2011_01951
