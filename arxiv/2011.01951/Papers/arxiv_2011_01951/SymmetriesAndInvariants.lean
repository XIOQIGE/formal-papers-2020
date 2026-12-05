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

public import Papers.arxiv_2011_01951.Symmetries

/-!
# Invariant Subalgebra Decomposition, Twirling Projectors, and Observational Equivalence

This module formalizes the invariant-subalgebra results of Sections 3.2--3.3 of
`arXiv:2011.01951` (*Quantum* 5, 530 (2021)): the block-diagonal decomposition of
$\mathcal{A}_{\mathrm{inv}}$
(`lem_algdecomp`), the incoherent twirling projectors $\Pi_{\mathrm{inv}}$ and
$\Pi'_{\mathrm{inv}}$ (`TheAlgebraProjections`), the strict inclusion
$\mathcal{A}_{\mathrm{inv}} \subsetneq \mathcal{A}'_{\mathrm{inv}}$, and the twirling
characterization of observational equivalence (`LemEquivProj`).

## Main declarations

* `Papers.arxiv_2011_01951.invTwirlSym_eq_decomp`,
  `Papers.arxiv_2011_01951.invTwirlGlobal_eq_isotypic`,
  `Papers.arxiv_2011_01951.invSubalgebra_lt_globalInvSubalgebra`,
  `Papers.arxiv_2011_01951.invSubalgebra_eq_globalInvSubalgebra_one`: Theorem 12
  (`TheAlgebraProjections`).
* `Papers.arxiv_2011_01951.mem_invSubalgebra_iff_decomp`: Lemma 10 (`lem_algdecomp`).
* `Papers.arxiv_2011_01951.obsEquiv_iff_invTwirlSym_eq`,
  `Papers.arxiv_2011_01951.SymEquiv.obsEquiv`,
  `Papers.arxiv_2011_01951.exists_obsEquiv_not_symEquiv`: Lemma 14 (`LemEquivProj`).

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex`): `lem_algdecomp`,
  `TheAlgebraProjections`, `LemEquivProj`.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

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

private theorem exists_apply_ne_one_of_ne_one {G : Type*} [CommGroup G] {χ : MulChar G ℂ}
    (hχ : χ ≠ 1) : ∃ g : G, χ g ≠ 1 := by
  by_contra! hall
  exact hχ (MulChar.ext fun u ↦
    (hall u).trans (MulChar.one_apply (R' := ℂ) u.isUnit).symm)

private theorem inv_apply_inv_eq {G : Type*} [CommGroup G] (χ : MulChar G ℂ) (g : G) :
    χ⁻¹ g⁻¹ = χ g := by
  simpa [inv_inv] using (MulChar.inv_apply_unit χ⁻¹ (toUnits g)).symm

/-! ### Lemma 10 (`lem_algdecomp`), Theorem 12 (`TheAlgebraProjections`), and `LemEquivProj` -/

/-- Theorem 12 (`TheAlgebraProjections`, `qrf.tex:586`): explicit block-diagonal formula for the
incoherent $\mathcal{U}_{\mathrm{sym}}$-twirling projector $\Pi_{\mathrm{inv}}$. -/
theorem invTwirlSym_eq_decomp {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (ρ : SystemMat G N) :
    invTwirlSym G N ρ =
      physSuperop G N ρ +
        (let _ := Classical.decEq (MulChar G ℂ)
         ∑ h : Fin (N - 1) → G, ∑ χ ∈ Finset.univ.erase (1 : MulChar G ℂ),
           ⟪charState h χ, Matrix.toEuclideanLin ρ (charState h χ)⟫_ℂ •
             ketBra (charState h χ) (charState h χ)) := by
  classical
  refine eq_of_toEuclideanLin_charState_eq fun j₂ χ₂ ↦ ?_
  refine ext_inner_left ℂ fun ξ ↦ ?_
  have hξ := (charOrthonormalBasis G N).sum_repr ξ
  have hexp : ∑ p : (Fin (N - 1) → G) × MulChar G ℂ,
      ⟪charState p.1 p.2, ξ⟫_ℂ • charState p.1 p.2 = ξ := by
    simpa [OrthonormalBasis.repr_apply_apply] using hξ
  rw [← hexp, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun ⟨j₁, χ₁⟩ _ ↦ ?_
  rw [inner_smul_left, inner_smul_left]
  congr 1
  have hlhs : ⟪charState j₁ χ₁, Matrix.toEuclideanLin (invTwirlSym G N ρ) (charState j₂ χ₂)⟫_ℂ =
      (((Fintype.card ((Fin (N - 1) → G) → G) : ℂ)⁻¹) *
        ∑ f : (Fin (N - 1) → G) → G, χ₁ (f j₁) * star (χ₂ (f j₂))) *
          ⟪charState j₁ χ₁, Matrix.toEuclideanLin ρ (charState j₂ χ₂)⟫_ℂ := by
    rw [invTwirlSym_apply, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
      inner_smul_right, inner_sum,
      sum_symmetrySubtype
        (fun U ↦ ⟪charState j₁ χ₁, Matrix.toEuclideanLin (conjAction U ρ) (charState j₂ χ₂)⟫_ℂ),
      card_symmetrySubtype, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [conjAction_apply_eq, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      condTransMat_conjTranspose, toEuclideanLin_condTransMat_charState, map_smul, map_smul,
      inner_smul_right, ← Matrix.conjTranspose_conjTranspose (condTransMat f),
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      condTransMat_conjTranspose, toEuclideanLin_condTransMat_charState, inner_smul_left]
    simp only [Pi.inv_apply, ← RCLike.star_def, MulChar.star_apply_complex, inv_apply_inv_eq]
    have hinv2 : χ₂ (f j₂)⁻¹ = χ₂⁻¹ (f j₂) := by
      simpa using (MulChar.inv_apply_unit χ₂ (toUnits (f j₂))).symm
    rw [hinv2]; ring
  rw [hlhs]
  let s : Finset (MulChar G ℂ) := Finset.univ.erase 1
  change _ = ⟪charState j₁ χ₁, Matrix.toEuclideanLin
    (physSuperop G N ρ + ∑ h, ∑ χ ∈ s,
      ⟪charState h χ, Matrix.toEuclideanLin ρ (charState h χ)⟫_ℂ •
        ketBra (charState h χ) (charState h χ)) (charState j₂ χ₂)⟫_ℂ
  rw [map_add, LinearMap.add_apply, inner_add_right, physSuperop_eq_physProj_conj,
    toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_physProj_charState]
  have hp1 : ⟪charState j₁ χ₁, Matrix.toEuclideanLin (physProj G N)
      (Matrix.toEuclideanLin ρ (if χ₂ = 1 then charState j₂ 1 else 0))⟫_ℂ =
      if χ₁ = 1 ∧ χ₂ = 1 then ⟪charState j₁ 1, Matrix.toEuclideanLin ρ (charState j₂ 1)⟫_ℂ
      else 0 := by
    rw [← physProj_conjTranspose G N, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, toEuclideanLin_physProj_charState]
    by_cases h1 : χ₁ = 1 <;> by_cases h2 : χ₂ = 1
    · subst h1; subst h2; simp
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hp2 : ⟪charState j₁ χ₁, Matrix.toEuclideanLin
      (∑ h, ∑ χ ∈ s, ⟪charState h χ, Matrix.toEuclideanLin ρ (charState h χ)⟫_ℂ •
        ketBra (charState h χ) (charState h χ)) (charState j₂ χ₂)⟫_ℂ =
      if j₁ = j₂ ∧ χ₁ = χ₂ ∧ χ₁ ≠ 1 then
        ⟪charState j₁ χ₁, Matrix.toEuclideanLin ρ (charState j₂ χ₂)⟫_ℂ
      else 0 := by
    rw [map_sum, LinearMap.sum_apply, inner_sum]
    by_cases hc : j₁ = j₂ ∧ χ₁ = χ₂ ∧ χ₁ ≠ 1
    · rcases hc with ⟨rfl, rfl, hχ₁⟩
      have hcond : (if j₁ = j₁ ∧ χ₁ = χ₁ ∧ χ₁ ≠ 1 then
          ⟪charState j₁ χ₁, Matrix.toEuclideanLin ρ (charState j₁ χ₁)⟫_ℂ else 0) =
          ⟪charState j₁ χ₁, Matrix.toEuclideanLin ρ (charState j₁ χ₁)⟫_ℂ := by simp [hχ₁]
      rw [hcond, Finset.sum_eq_single j₁]
      · rw [map_sum, LinearMap.sum_apply, inner_sum, Finset.sum_eq_single χ₁]
        · rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra, inner_charState_self,
            one_smul, inner_smul_right, inner_charState_self, mul_one]
        · intro χ _ hχ
          rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra,
            inner_charState_of_ne (Or.inr hχ), zero_smul, smul_zero, inner_zero_right]
        · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hχ₁, Finset.mem_univ χ₁⟩) hnot
      · intro h _ hh
        rw [map_sum, LinearMap.sum_apply, inner_sum]
        refine Finset.sum_eq_zero fun χ _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra,
          inner_charState_of_ne (Or.inl hh), zero_smul, smul_zero, inner_zero_right]
      · simp
    · have hcond : (if j₁ = j₂ ∧ χ₁ = χ₂ ∧ χ₁ ≠ 1 then
          ⟪charState j₁ χ₁, Matrix.toEuclideanLin ρ (charState j₂ χ₂)⟫_ℂ else 0) = 0 := by
        simp [hc]
      rw [hcond]
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      rw [map_sum, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_eq_zero fun χ hχs ↦ ?_
      have hχne1 : χ ≠ 1 := (Finset.mem_erase.mp hχs).1
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra, inner_smul_right]
      by_cases hj2 : h = j₂ ∧ χ = χ₂
      · rcases hj2 with ⟨rfl, rfl⟩
        have hj1 : j₁ ≠ h ∨ χ₁ ≠ χ := by
          by_contra hnot
          push Not at hnot
          exact hc ⟨hnot.1, hnot.2, hnot.2 ▸ hχne1⟩
        rw [inner_smul_right, inner_charState_of_ne hj1, mul_zero, mul_zero]
      · have hdisj : h ≠ j₂ ∨ χ ≠ χ₂ := by tauto
        rw [inner_charState_of_ne hdisj, zero_smul, inner_zero_right, mul_zero]
  rw [hp1, hp2]
  by_cases h11 : χ₁ = 1 ∧ χ₂ = 1
  · rcases h11 with ⟨rfl, rfl⟩
    have hrhs1 : ((if (1 : MulChar G ℂ) = 1 ∧ (1 : MulChar G ℂ) = 1 then
          ⟪charState j₁ 1, Matrix.toEuclideanLin ρ (charState j₂ 1)⟫_ℂ else 0) +
        if j₁ = j₂ ∧ (1 : MulChar G ℂ) = 1 ∧ (1 : MulChar G ℂ) ≠ 1 then
          ⟪charState j₁ 1, Matrix.toEuclideanLin ρ (charState j₂ 1)⟫_ℂ else 0) =
        ⟪charState j₁ 1, Matrix.toEuclideanLin ρ (charState j₂ 1)⟫_ℂ := by simp
    rw [hrhs1]
    have hsum1 : (∑ f : (Fin (N - 1) → G) → G,
        (1 : MulChar G ℂ) (f j₁) * star ((1 : MulChar G ℂ) (f j₂))) =
        (Fintype.card ((Fin (N - 1) → G) → G) : ℂ) := by
      calc
        _ = ∑ _ : (Fin (N - 1) → G) → G, (1 : ℂ) :=
          Finset.sum_congr rfl fun f _ ↦ by
            rw [MulChar.one_apply (Group.isUnit (f j₁)),
              MulChar.one_apply (Group.isUnit (f j₂)), star_one, mul_one]
        _ = _ := by simp
    rw [hsum1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  · simp only [h11, ↓reduceIte, zero_add]
    by_cases hdiag : j₁ = j₂ ∧ χ₁ = χ₂ ∧ χ₁ ≠ 1
    · rcases hdiag with ⟨rfl, rfl, hχ₁⟩
      have hcond : (if j₁ = j₁ ∧ χ₁ = χ₁ ∧ χ₁ ≠ 1 then
          ⟪charState j₁ χ₁, Matrix.toEuclideanLin ρ (charState j₁ χ₁)⟫_ℂ else 0) =
          ⟪charState j₁ χ₁, Matrix.toEuclideanLin ρ (charState j₁ χ₁)⟫_ℂ := by simp [hχ₁]
      rw [hcond]
      have hsum1 : (∑ f : (Fin (N - 1) → G) → G, χ₁ (f j₁) * star (χ₁ (f j₁))) =
          (Fintype.card ((Fin (N - 1) → G) → G) : ℂ) := by
        calc
          _ = ∑ _ : (Fin (N - 1) → G) → G, (1 : ℂ) :=
            Finset.sum_congr rfl fun f _ ↦ by
              rw [MulChar.star_apply_complex, ← MulChar.mul_apply, mul_inv_cancel,
                MulChar.one_apply (Group.isUnit (f j₁))]
          _ = _ := by simp
      rw [hsum1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
    · have hcond : (if j₁ = j₂ ∧ χ₁ = χ₂ ∧ χ₁ ≠ 1 then
          ⟪charState j₁ χ₁, Matrix.toEuclideanLin ρ (charState j₂ χ₂)⟫_ℂ else 0) = 0 := by
        simp [hdiag]
      rw [hcond]
      have hz : (∑ f : (Fin (N - 1) → G) → G, χ₁ (f j₁) * star (χ₂ (f j₂))) = 0 := by
        by_cases hj : j₁ = j₂
        · subst hj
          have hχne : χ₁ * χ₂⁻¹ ≠ 1 := by
            intro heq
            have hχeq : χ₁ = χ₂ := by
              calc
                χ₁ = χ₁ * 1 := (mul_one χ₁).symm
                _ = χ₁ * (χ₂ * χ₂⁻¹) := by rw [mul_inv_cancel]
                _ = (χ₁ * χ₂⁻¹) * χ₂ := by ac_rfl
                _ = χ₂ := by rw [heq, one_mul]
            subst hχeq
            by_cases h1 : χ₁ = 1
            · exact h11 ⟨h1, h1⟩
            · exact hdiag ⟨rfl, rfl, h1⟩
          obtain ⟨g, hg⟩ := exists_apply_ne_one_of_ne_one hχne
          refine sum_apply_eq_zero_of_mulLeft
            (fun f : (Fin (N - 1) → G) → G ↦ χ₁ (f j₁) * star (χ₂ (f j₁)))
            (a := fun _ ↦ g) (c := (χ₁ * χ₂⁻¹) g) hg fun f ↦ ?_
          simp only [Pi.mul_apply, map_mul, star_mul, MulChar.star_apply_complex,
            MulChar.mul_apply]
          ring
        · by_cases hχ1 : χ₁ = 1
          · have hχ2 : χ₂⁻¹ ≠ 1 := by
              intro h2; exact h11 ⟨hχ1, inv_eq_one.mp h2⟩
            obtain ⟨g, hg⟩ := exists_apply_ne_one_of_ne_one hχ2
            let a₂ : (Fin (N - 1) → G) → G := fun k ↦ if k = j₂ then g else 1
            refine sum_apply_eq_zero_of_mulLeft
              (fun f : (Fin (N - 1) → G) → G ↦ χ₁ (f j₁) * star (χ₂ (f j₂)))
              (a := a₂) (c := χ₂⁻¹ g) hg fun f ↦ ?_
            simp only [a₂, Pi.mul_apply, hj, ↓reduceIte, one_mul, map_mul, star_mul,
              MulChar.star_apply_complex]
            ring
          · obtain ⟨g, hg⟩ := exists_apply_ne_one_of_ne_one hχ1
            let a₁ : (Fin (N - 1) → G) → G := fun k ↦ if k = j₁ then g else 1
            refine sum_apply_eq_zero_of_mulLeft
              (fun f : (Fin (N - 1) → G) → G ↦ χ₁ (f j₁) * star (χ₂ (f j₂)))
              (a := a₁) (c := χ₁ g) hg fun f ↦ ?_
            simp only [a₁, Pi.mul_apply, Ne.symm hj, ↓reduceIte, one_mul, map_mul]
            ring
      rw [hz, mul_zero, zero_mul]

theorem invTwirlSym_mem_invSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (ρ : SystemMat G N) :
    invTwirlSym G N ρ ∈ invSubalgebra G N := by
  rw [mem_invSubalgebra_iff]
  intro U hU
  obtain ⟨f, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hU
  rw [invTwirlSym_apply, smul_mul_assoc, mul_smul_comm,
    sum_symmetrySubtype (fun V ↦ conjAction V ρ), Finset.mul_sum, Finset.sum_mul]
  congr 1
  calc
    (∑ g : (Fin (N - 1) → G) → G, condTransMat f * conjAction (condTransMat g) ρ)
      = ∑ g : (Fin (N - 1) → G) → G, conjAction (condTransMat (f * g)) ρ * condTransMat f := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hunit : (condTransMat f)ᴴ * condTransMat f = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp (condTransMat_mem_unitaryGroup f)
        rw [conjAction_apply_eq, conjAction_apply_eq, condTransMat_mul, Matrix.conjTranspose_mul]
        calc
          condTransMat f * (condTransMat g * ρ * (condTransMat g)ᴴ)
            = condTransMat f * condTransMat g * ρ * (condTransMat g)ᴴ * 1 := by simp [mul_assoc]
          _ = condTransMat f * condTransMat g * ρ * (condTransMat g)ᴴ *
                ((condTransMat f)ᴴ * condTransMat f) := by rw [hunit]
          _ = condTransMat f * condTransMat g * ρ *
                ((condTransMat g)ᴴ * (condTransMat f)ᴴ) * condTransMat f := by simp [mul_assoc]
    _ = ∑ k : (Fin (N - 1) → G) → G, conjAction (condTransMat k) ρ * condTransMat f :=
        Equiv.sum_comp (Equiv.mulLeft f) fun k ↦ conjAction (condTransMat k) ρ * condTransMat f

theorem invTwirlSym_eq_self_iff {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {A : SystemMat G N} :
    invTwirlSym G N A = A ↔ A ∈ invSubalgebra G N := by
  refine ⟨fun h ↦ h ▸ invTwirlSym_mem_invSubalgebra A, fun hA ↦ ?_⟩
  rw [invTwirlSym_apply]
  have hsum : (∑ U : {U : SystemMat G N // IsGSystemSymmetry U}, conjAction U.1 A) =
      (Fintype.card {U : SystemMat G N // IsGSystemSymmetry U} : ℂ) • A := by
    calc
      _ = ∑ _ : {U : SystemMat G N // IsGSystemSymmetry U}, A := by
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        have hcomm := mem_invSubalgebra_iff.mp hA U.1 U.2
        have hunit := Matrix.mem_unitaryGroup_iff.mp ((isGSystemSymmetry_def U.1).mp U.2).1
        rw [Matrix.star_eq_conjTranspose] at hunit
        rw [conjAction_apply_eq, hcomm, mul_assoc, hunit, mul_one]
      _ = Fintype.card {U : SystemMat G N // IsGSystemSymmetry U} • A := Finset.sum_const A
      _ = (Fintype.card {U : SystemMat G N // IsGSystemSymmetry U} : ℂ) • A :=
        (Nat.cast_smul_eq_nsmul ℂ _ A).symm
  rw [hsum, smul_smul, card_symmetrySubtype,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

theorem invTwirlSym_idem {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (ρ : SystemMat G N) :
    invTwirlSym G N (invTwirlSym G N ρ) = invTwirlSym G N ρ :=
  invTwirlSym_eq_self_iff.mpr (invTwirlSym_mem_invSubalgebra ρ)

theorem invTwirlSym_conjTranspose {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (X : SystemMat G N) :
    invTwirlSym G N Xᴴ = (invTwirlSym G N X)ᴴ := by
  rw [invTwirlSym_apply, invTwirlSym_apply, Matrix.conjTranspose_smul, star_inv₀, star_natCast,
    Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  simp [conjAction_apply_eq, mul_assoc]

@[simp]
theorem hsAdjoint_invTwirlSym (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    hsAdjoint (invTwirlSym G N) = invTwirlSym G N := by
  symm
  refine eq_hsAdjoint_of_forall_hsInner (invTwirlSym G N) (invTwirlSym G N) fun A B ↦ ?_
  rw [hsInner_def, hsInner_def, invTwirlSym_apply, invTwirlSym_apply,
    Matrix.conjTranspose_smul, star_inv₀, star_natCast, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.conjTranspose_sum, Finset.sum_mul,
    Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum, smul_eq_mul, smul_eq_mul]
  congr 1
  calc
    (∑ U : {U : SystemMat G N // IsGSystemSymmetry U}, ((conjAction U.1 A)ᴴ * B).trace)
      = ∑ U : {U : SystemMat G N // IsGSystemSymmetry U}, (Aᴴ * conjAction U.1ᴴ B).trace := by
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        simp only [conjAction_apply_eq, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
        calc
          (U.1 * (Aᴴ * U.1ᴴ) * B).trace = (B * (U.1 * (Aᴴ * U.1ᴴ))).trace :=
            Matrix.trace_mul_comm _ _
          _ = ((B * U.1) * (Aᴴ * U.1ᴴ)).trace := by simp [mul_assoc]
          _ = ((Aᴴ * U.1ᴴ) * (B * U.1)).trace := Matrix.trace_mul_comm _ _
          _ = (Aᴴ * (U.1ᴴ * B * U.1)).trace := by simp [mul_assoc]
    _ = ∑ V : {U : SystemMat G N // IsGSystemSymmetry U}, (Aᴴ * conjAction V.1 B).trace := by
        let e : {U : SystemMat G N // IsGSystemSymmetry U} ≃
            {U : SystemMat G N // IsGSystemSymmetry U} :=
          { toFun := fun U ↦ ⟨U.1ᴴ, isGSystemSymmetry_conjTranspose U.2⟩
            invFun := fun U ↦ ⟨U.1ᴴ, isGSystemSymmetry_conjTranspose U.2⟩
            left_inv := fun U ↦ Subtype.ext (Matrix.conjTranspose_conjTranspose U.1)
            right_inv := fun U ↦ Subtype.ext (Matrix.conjTranspose_conjTranspose U.1) }
        exact Equiv.sum_comp e fun V ↦ (Aᴴ * conjAction V.1 B).trace

theorem physSuperop_mem_physSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (A : SystemMat G N) :
    physSuperop G N A ∈ physSubalgebra G N := by
  rw [physSuperop_eq_physProj_conj, mem_physSubalgebra_iff]
  have hP := mem_physSubalgebra_iff.mp (physProj_mem_physSubalgebra G N)
  refine ⟨fun ψ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    exact hP.1 _
  · rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hP.2 ψ hψ, map_zero, map_zero]

theorem physSuperop_eq_self_iff {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {A : SystemMat G N} :
    physSuperop G N A = A ↔ A ∈ physSubalgebra G N := by
  classical
  refine ⟨fun h ↦ h ▸ physSuperop_mem_physSubalgebra A, fun hA ↦ ?_⟩
  rw [physSuperop_eq_physProj_conj]
  refine eq_of_toEuclideanLin_charState_eq fun j χ ↦ ?_
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_physProj_charState]
  by_cases hχ : χ = 1
  · subst hχ
    simp only [↓reduceIte]
    exact mem_physSubspace_iff_physProj_eq.mp ((mem_physSubalgebra_iff.mp hA).1 _)
  · simp only [hχ, ↓reduceIte, map_zero]
    exact ((mem_physSubalgebra_iff.mp hA).2 _ (charState_mem_orthogonal_physSubspace j hχ)).symm

theorem physSubalgebra_le_invSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {B : SystemMat G N} (hB : B ∈ physSubalgebra G N) :
    B ∈ invSubalgebra G N := by
  rw [mem_invSubalgebra_iff]
  intro U hU
  obtain ⟨f, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hU
  refine eq_of_toEuclideanLin_charState_eq fun j χ ↦ ?_
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_condTransMat_charState,
    map_smul]
  by_cases hχ : χ = 1
  · subst hχ
    rw [MulChar.one_apply (Group.isUnit (f j)), one_smul]
    exact mem_physSubspace_iff_forall_symmetry.mp
      ((mem_physSubalgebra_iff.mp hB).1 (charState j 1)) (condTransMat f)
        (isGSystemSymmetry_condTransMat f)
  · rw [(mem_physSubalgebra_iff.mp hB).2 _ (charState_mem_orthogonal_physSubspace j hχ),
      map_zero, smul_zero]

theorem ketBra_charState_self_mem_invSubalgebra {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (h : Fin (N - 1) → G) (χ : MulChar G ℂ) :
    ketBra (charState h χ) (charState h χ) ∈ invSubalgebra G N := by
  rw [mem_invSubalgebra_iff]
  intro U hU
  obtain ⟨f, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hU
  rw [mul_ketBra, ketBra_mul, condTransMat_conjTranspose, toEuclideanLin_condTransMat_charState,
    toEuclideanLin_condTransMat_charState, ketBra_smul_left, ketBra_smul_right]
  congr 1
  simp only [Pi.inv_apply]
  have hinv : χ (f h)⁻¹ = χ⁻¹ (f h) := by
    simpa using (MulChar.inv_apply_unit χ (toUnits (f h))).symm
  rw [hinv, MulChar.star_inv_apply_complex]

/-- Lemma 10 (`lem_algdecomp`, `qrf.tex:527-533`): block-diagonal decomposition of
$\mathcal{A}_{\mathrm{inv}}$. -/
theorem mem_invSubalgebra_iff_decomp {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {A : SystemMat G N} :
    A ∈ invSubalgebra G N ↔
      ∃ B ∈ physSubalgebra G N, ∃ a : (Fin (N - 1) → G) → MulChar G ℂ → ℂ,
        A = B + (let _ := Classical.decEq (MulChar G ℂ)
                 ∑ h : Fin (N - 1) → G, ∑ χ ∈ Finset.univ.erase (1 : MulChar G ℂ),
                   a h χ • ketBra (charState h χ) (charState h χ)) := by
  classical
  refine ⟨fun hA ↦ ⟨physSuperop G N A, physSuperop_mem_physSubalgebra A,
    fun h χ ↦ ⟪charState h χ, Matrix.toEuclideanLin A (charState h χ)⟫_ℂ, ?_⟩,
    fun ⟨B, hB, a, hdecomp⟩ ↦ ?_⟩
  · conv_lhs => rw [← invTwirlSym_eq_self_iff.mpr hA]
    exact invTwirlSym_eq_decomp A
  · rw [hdecomp]
    refine add_mem (physSubalgebra_le_invSubalgebra hB)
      (Subalgebra.sum_mem _ fun h _ ↦ Subalgebra.sum_mem _ fun χ _ ↦
        Subalgebra.smul_mem _ (ketBra_charState_self_mem_invSubalgebra h χ) _)

/-- Orthogonal projector $P_\chi = \sum_{\mathbf{h} \in \mathcal{G}^{N-1}}
|\mathbf{h}; \chi\rangle\langle\mathbf{h}; \chi|$ onto the isotypic subspace $\mathcal{H}_\chi$. -/
noncomputable def charProj (G : Type*) [CommGroup G] [Fintype G] (N : ℕ)
    (χ : MulChar G ℂ) : SystemMat G N :=
  ∑ h : Fin (N - 1) → G, ketBra (charState h χ) (charState h χ)

@[simp]
theorem charProj_conjTranspose (G : Type*) [CommGroup G] [Fintype G] (N : ℕ)
    (χ : MulChar G ℂ) :
    (charProj G N χ)ᴴ = charProj G N χ := by
  rw [charProj, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun h _ ↦ ketBra_conjTranspose _ _

@[simp]
theorem toEuclideanLin_charProj_charState {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (χ₁ χ₂ : MulChar G ℂ) (h : Fin (N - 1) → G) [Decidable (χ₁ = χ₂)] :
    Matrix.toEuclideanLin (charProj G N χ₁) (charState h χ₂) =
      if χ₁ = χ₂ then charState h χ₂ else 0 := by
  classical
  rw [charProj, map_sum, LinearMap.sum_apply, Finset.sum_eq_single h]
  · rw [toEuclideanLin_ketBra, inner_charState]
    by_cases hχ : χ₁ = χ₂
    · subst hχ; simp
    · simp [hχ]
  · intro j _ hj
    rw [toEuclideanLin_ketBra, inner_charState_of_ne (Or.inl hj), zero_smul]
  · simp

/-- Theorem 12 (`TheAlgebraProjections`, `qrf.tex:588-592`): $\Pi'_{\mathrm{inv}}$ is the
isotypic block-diagonal projection onto $\mathcal{A}'_{\mathrm{inv}} = \bigoplus_\chi A_\chi$. -/
theorem invTwirlGlobal_eq_isotypic {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} [NeZero N] (ρ : SystemMat G N) :
    invTwirlGlobal G N ρ = ∑ χ : MulChar G ℂ, charProj G N χ * ρ * charProj G N χ := by
  classical
  refine eq_of_toEuclideanLin_charState_eq fun j₂ χ₂ ↦ ?_
  refine ext_inner_left ℂ fun ξ ↦ ?_
  have hexp : ∑ p : (Fin (N - 1) → G) × MulChar G ℂ,
      ⟪charState p.1 p.2, ξ⟫_ℂ • charState p.1 p.2 = ξ := by
    simpa [OrthonormalBasis.repr_apply_apply] using (charOrthonormalBasis G N).sum_repr ξ
  rw [← hexp, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun ⟨j₁, χ₁⟩ _ ↦ ?_
  rw [inner_smul_left, inner_smul_left]
  congr 1
  have hlhs : ⟪charState j₁ χ₁, Matrix.toEuclideanLin (invTwirlGlobal G N ρ) (charState j₂ χ₂)⟫_ℂ =
      (((Fintype.card G : ℂ)⁻¹) * ∑ g : G, (χ₁ * χ₂⁻¹) g) *
        ⟪charState j₁ χ₁, Matrix.toEuclideanLin ρ (charState j₂ χ₂)⟫_ℂ := by
    rw [invTwirlGlobal_apply, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
      inner_smul_right, inner_sum, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [conjAction_apply_eq, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      globalTransMat_conjTranspose, toEuclideanLin_globalTransMat_charState, map_smul, map_smul,
      inner_smul_right, ← Matrix.conjTranspose_conjTranspose (globalTransMat G N g),
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      globalTransMat_conjTranspose, toEuclideanLin_globalTransMat_charState, inner_smul_left]
    have hinv : χ₂ g⁻¹ = χ₂⁻¹ g := by
      simpa using (MulChar.inv_apply_unit χ₂ (toUnits g)).symm
    rw [← RCLike.star_def, MulChar.star_apply_complex, inv_apply_inv_eq, hinv, MulChar.mul_apply]
    ring
  have hrhs : ⟪charState j₁ χ₁, Matrix.toEuclideanLin
      (∑ χ : MulChar G ℂ, charProj G N χ * ρ * charProj G N χ) (charState j₂ χ₂)⟫_ℂ =
      if χ₁ = χ₂ then ⟪charState j₁ χ₁, Matrix.toEuclideanLin ρ (charState j₂ χ₂)⟫_ℂ else 0 := by
    rw [map_sum, LinearMap.sum_apply, inner_sum, Finset.sum_eq_single χ₂]
    · rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_charProj_charState]
      simp only [↓reduceIte]
      rw [← charProj_conjTranspose G N χ₂, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, toEuclideanLin_charProj_charState]
      by_cases h12 : χ₁ = χ₂
      · subst h12; simp
      · simp [Ne.symm h12, h12]
    · intro χ _ hχ
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_charProj_charState]
      simp [hχ]
    · simp
  rw [hlhs, hrhs]
  by_cases h12 : χ₁ = χ₂
  · subst h12
    simp only [↓reduceIte, mul_inv_cancel]
    have h1 : (∑ g : G, (1 : MulChar G ℂ) g) = (Fintype.card G : ℂ) := by
      calc
        _ = ∑ _ : G, (1 : ℂ) := Finset.sum_congr rfl fun g _ ↦ MulChar.one_apply (Group.isUnit g)
        _ = _ := by simp
    rw [h1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  · simp only [h12, ↓reduceIte]
    have hne1 : χ₁ * χ₂⁻¹ ≠ 1 := by
      intro heq; apply h12
      calc
        χ₁ = χ₁ * (χ₂ * χ₂⁻¹) := by rw [mul_inv_cancel, mul_one]
        _ = (χ₁ * χ₂⁻¹) * χ₂ := by ac_rfl
        _ = χ₂ := by rw [heq, one_mul]
    rw [MulChar.sum_eq_zero_of_ne_one hne1, mul_zero, zero_mul]

@[simp]
theorem charProj_mul_charProj {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} [NeZero N] (χ₁ χ₂ : MulChar G ℂ) [Decidable (χ₁ = χ₂)] :
    charProj G N χ₁ * charProj G N χ₂ = if χ₁ = χ₂ then charProj G N χ₁ else 0 := by
  classical
  refine eq_of_toEuclideanLin_charState_eq fun h χ ↦ ?_
  rw [toEuclideanLin_mul_apply, toEuclideanLin_charProj_charState]
  by_cases hχ₂ : χ₂ = χ
  · subst hχ₂
    simp only [↓reduceIte, toEuclideanLin_charProj_charState]
    by_cases h12 : χ₁ = χ₂
    · subst h12; simp
    · simp [h12]
  · simp only [hχ₂, ↓reduceIte, map_zero]
    by_cases h12 : χ₁ = χ₂
    · subst h12; simp [hχ₂]
    · simp [h12]

theorem sum_charProj (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (N : ℕ) [NeZero N] :
    ∑ χ : MulChar G ℂ, charProj G N χ = 1 := by
  classical
  refine eq_of_toEuclideanLin_charState_eq fun h χ ↦ ?_
  rw [map_sum, LinearMap.sum_apply, toEuclideanLin_one, Finset.sum_eq_single χ]
  · simp
  · intro χ' _ hχ'
    rw [toEuclideanLin_charProj_charState, ite_eq_right_iff.mpr (fun heq ↦ False.elim (hχ' heq))]
  · simp

theorem invTwirlGlobal_mem_globalInvSubalgebra {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} (ρ : SystemMat G N) :
    invTwirlGlobal G N ρ ∈ globalInvSubalgebra G N := by
  rw [mem_globalInvSubalgebra_iff]
  intro g
  rw [invTwirlGlobal_apply, smul_mul_assoc, mul_smul_comm, Finset.mul_sum, Finset.sum_mul]
  congr 1
  calc
    ∑ k : G, globalTransMat G N g * conjAction (globalTransMat G N k) ρ
      = ∑ k : G, conjAction (globalTransMat G N (g * k)) ρ * globalTransMat G N g := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hunit : (globalTransMat G N g)ᴴ * globalTransMat G N g = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp (globalTransMat_mem_unitaryGroup G N g)
        rw [conjAction_apply_eq, conjAction_apply_eq, globalTransMat_mul, Matrix.conjTranspose_mul]
        calc
          globalTransMat G N g * (globalTransMat G N k * ρ * (globalTransMat G N k)ᴴ)
            = globalTransMat G N g * globalTransMat G N k * ρ * (globalTransMat G N k)ᴴ * 1 := by
              simp [mul_assoc]
          _ = globalTransMat G N g * globalTransMat G N k * ρ * (globalTransMat G N k)ᴴ *
                ((globalTransMat G N g)ᴴ * globalTransMat G N g) := by rw [hunit]
          _ = globalTransMat G N g * globalTransMat G N k * ρ *
                ((globalTransMat G N k)ᴴ * (globalTransMat G N g)ᴴ) * globalTransMat G N g := by
              simp [mul_assoc]
    _ = ∑ k : G, conjAction (globalTransMat G N k) ρ * globalTransMat G N g :=
        Equiv.sum_comp (Equiv.mulLeft g) fun k ↦
          conjAction (globalTransMat G N k) ρ * globalTransMat G N g

theorem invTwirlGlobal_eq_self_iff {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} {A : SystemMat G N} :
    invTwirlGlobal G N A = A ↔ A ∈ globalInvSubalgebra G N := by
  refine ⟨fun h ↦ h ▸ invTwirlGlobal_mem_globalInvSubalgebra A, fun hA ↦ ?_⟩
  rw [invTwirlGlobal_apply]
  have hsum : (∑ g : G, conjAction (globalTransMat G N g) A) = (Fintype.card G : ℂ) • A := by
    calc
      _ = ∑ _ : G, A := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hcomm := mem_globalInvSubalgebra_iff.mp hA g
        have hunit := Matrix.mem_unitaryGroup_iff.mp (globalTransMat_mem_unitaryGroup G N g)
        rw [Matrix.star_eq_conjTranspose] at hunit
        rw [conjAction_apply_eq, hcomm, mul_assoc, hunit, mul_one]
      _ = Fintype.card G • A := Finset.sum_const A
      _ = (Fintype.card G : ℂ) • A := (Nat.cast_smul_eq_nsmul ℂ _ A).symm
  rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

theorem invTwirlGlobal_idem {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} (ρ : SystemMat G N) :
    invTwirlGlobal G N (invTwirlGlobal G N ρ) = invTwirlGlobal G N ρ := by
  classical
  exact invTwirlGlobal_eq_self_iff.mpr (invTwirlGlobal_mem_globalInvSubalgebra ρ)

theorem invTwirlGlobal_conjTranspose {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} (X : SystemMat G N) :
    invTwirlGlobal G N Xᴴ = (invTwirlGlobal G N X)ᴴ := by
  rw [invTwirlGlobal_apply, invTwirlGlobal_apply, Matrix.conjTranspose_smul, star_inv₀,
    star_natCast, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [conjAction_apply_eq, mul_assoc]

@[simp]
theorem hsAdjoint_invTwirlGlobal (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) :
    hsAdjoint (invTwirlGlobal G N) = invTwirlGlobal G N := by
  symm
  refine eq_hsAdjoint_of_forall_hsInner (invTwirlGlobal G N) (invTwirlGlobal G N) fun A B ↦ ?_
  rw [hsInner_def, hsInner_def, invTwirlGlobal_apply, invTwirlGlobal_apply,
    Matrix.conjTranspose_smul, star_inv₀, star_natCast, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.conjTranspose_sum, Finset.sum_mul,
    Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum, smul_eq_mul, smul_eq_mul]
  congr 1
  calc
    (∑ g : G, ((conjAction (globalTransMat G N g) A)ᴴ * B).trace)
      = ∑ g : G, (Aᴴ * conjAction (globalTransMat G N g)ᴴ B).trace := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp only [conjAction_apply_eq, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
        calc
          (globalTransMat G N g * (Aᴴ * (globalTransMat G N g)ᴴ) * B).trace
            = (B * (globalTransMat G N g * (Aᴴ * (globalTransMat G N g)ᴴ))).trace :=
                Matrix.trace_mul_comm _ _
          _ = ((B * globalTransMat G N g) * (Aᴴ * (globalTransMat G N g)ᴴ)).trace := by
                simp [mul_assoc]
          _ = ((Aᴴ * (globalTransMat G N g)ᴴ) * (B * globalTransMat G N g)).trace :=
                Matrix.trace_mul_comm _ _
          _ = (Aᴴ * ((globalTransMat G N g)ᴴ * B * globalTransMat G N g)).trace := by
                simp [mul_assoc]
    _ = ∑ g : G, (Aᴴ * conjAction (globalTransMat G N g⁻¹) B).trace := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp [conjAction_apply_eq]
    _ = ∑ g : G, (Aᴴ * conjAction (globalTransMat G N g) B).trace :=
        Equiv.sum_comp (Equiv.inv G) fun g ↦ (Aᴴ * conjAction (globalTransMat G N g) B).trace

private lemma toEuclideanLin_charProj_mem_charSubspace {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} (χ : MulChar G ℂ) (ψ : SystemSpace G N) :
    Matrix.toEuclideanLin (charProj G N χ) ψ ∈ charSubspace G N χ := by
  rw [charProj, map_sum, LinearMap.sum_apply, charSubspace_def]
  refine Submodule.sum_mem _ fun h _ ↦ ?_
  rw [toEuclideanLin_ketBra]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

private lemma toEuclideanLin_charProj_eq_self {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {χ : MulChar G ℂ} {ψ : SystemSpace G N}
    (hψ : ψ ∈ charSubspace G N χ) :
    Matrix.toEuclideanLin (charProj G N χ) ψ = ψ := by
  classical
  rw [charSubspace_def] at hψ
  refine Submodule.span_induction ?_ (map_zero _) ?_ ?_ hψ
  · rintro _ ⟨h, rfl⟩; simp
  · intro x y _ _ hx hy; rw [map_add, hx, hy]
  · intro c x _ hx; rw [map_smul, hx]

private lemma toEuclideanLin_charProj_eq_zero {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} {χ : MulChar G ℂ} {ψ : SystemSpace G N}
    (hψ : ψ ∈ (charSubspace G N χ)ᗮ) :
    Matrix.toEuclideanLin (charProj G N χ) ψ = 0 := by
  rw [charProj, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  rw [toEuclideanLin_ketBra, charSubspace_def] at *
  rw [(Submodule.mem_orthogonal _ _).mp hψ _ (Submodule.subset_span ⟨h, rfl⟩), zero_smul]

/-- Block-diagonal characterization of $\mathcal{A}'_{\mathrm{inv}} = \bigoplus_\chi A_\chi$
(`TheAlgebraProjections`, `qrf.tex:590-592`). -/
theorem mem_globalInvSubalgebra_iff_isotypic {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {A : SystemMat G N} :
    A ∈ globalInvSubalgebra G N ↔
      ∃ B : MulChar G ℂ → SystemMat G N,
        (∀ χ, (∀ ψ : SystemSpace G N, Matrix.toEuclideanLin (B χ) ψ ∈ charSubspace G N χ) ∧
          (∀ ψ ∈ (charSubspace G N χ)ᗮ, Matrix.toEuclideanLin (B χ) ψ = 0)) ∧
        A = ∑ χ : MulChar G ℂ, B χ := by
  classical
  refine ⟨fun hA ↦ ⟨fun χ ↦ charProj G N χ * A * charProj G N χ, fun χ ↦ ⟨fun ψ ↦ ?_,
      fun ψ hψ ↦ ?_⟩,
      (invTwirlGlobal_eq_self_iff.mpr hA).symm.trans (invTwirlGlobal_eq_isotypic A)⟩,
      fun ⟨B, hB, hAeq⟩ ↦ ?_⟩
  · rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    exact toEuclideanLin_charProj_mem_charSubspace χ _
  · rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_charProj_eq_zero hψ,
      map_zero, map_zero]
  · rw [hAeq, ← invTwirlGlobal_eq_self_iff, invTwirlGlobal_eq_isotypic]
    refine eq_of_toEuclideanLin_charState_eq fun h η ↦ ?_
    rw [map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    have hB_on_other : ∀ χ₁ χ₂ : MulChar G ℂ, χ₁ ≠ χ₂ →
        Matrix.toEuclideanLin (B χ₁) (charState h χ₂) = 0 := fun χ₁ χ₂ hne ↦ by
      refine (hB χ₁).2 _ ((Submodule.mem_orthogonal _ _).mpr fun u hu ↦ ?_)
      rw [charSubspace_def] at hu
      refine Submodule.span_induction ?_ (by simp) ?_ ?_ hu
      · rintro _ ⟨j, rfl⟩; exact inner_charState_of_ne (Or.inr hne)
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    have hterm : ∀ χ χ' : MulChar G ℂ,
        Matrix.toEuclideanLin (charProj G N χ * B χ' * charProj G N χ) (charState h η) =
          if χ = η ∧ χ' = η then Matrix.toEuclideanLin (B η) (charState h η) else 0 := by
      intro χ χ'
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_charProj_charState]
      by_cases hχη : χ = η
      · simp only [hχη, ↓reduceIte, true_and]
        by_cases hχ'η : χ' = η
        · simp only [hχ'η, ↓reduceIte]
          exact toEuclideanLin_charProj_eq_self ((hB η).1 _)
        · simp only [hχ'η, ↓reduceIte, hB_on_other χ' η hχ'η, map_zero]
      · simp [hχη]
    have hLHS : ∑ χ : MulChar G ℂ,
        Matrix.toEuclideanLin (charProj G N χ * (∑ χ' : MulChar G ℂ, B χ') * charProj G N χ)
          (charState h η) =
        Matrix.toEuclideanLin (B η) (charState h η) := by
      rw [Finset.sum_eq_single η]
      · simp only [Finset.mul_sum, Finset.sum_mul, map_sum, LinearMap.sum_apply, hterm]
        simp
      · intro χ _ hχ
        simp only [Finset.mul_sum, Finset.sum_mul, map_sum, LinearMap.sum_apply, hterm, hχ,
          false_and, ↓reduceIte, Finset.sum_const_zero]
      · simp
    have hRHS : ∑ χ : MulChar G ℂ, Matrix.toEuclideanLin (B χ) (charState h η) =
        Matrix.toEuclideanLin (B η) (charState h η) := by
      rw [Finset.sum_eq_single η]
      · intro χ _ hχ; exact hB_on_other χ η hχ
      · simp
    exact hLHS.trans hRHS.symm

theorem invSubalgebra_le_globalInvSubalgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    invSubalgebra G N ≤ globalInvSubalgebra G N := by
  intro A hA
  rw [mem_globalInvSubalgebra_iff]
  exact fun g ↦ mem_invSubalgebra_iff.mp hA _ (isGSystemSymmetry_globalTransMat g)

/-- Theorem 12 strictness (`qrf.tex:588`): $\mathcal{A}_{\mathrm{inv}} \subsetneq
\mathcal{A}'_{\mathrm{inv}}$ whenever $|\mathcal{G}| \ge 2$ and $N \ge 2$. -/
theorem invSubalgebra_lt_globalInvSubalgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    [Nontrivial G] {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    invSubalgebra G N < globalInvSubalgebra G N := by
  refine lt_of_le_of_ne (invSubalgebra_le_globalInvSubalgebra G N) fun heq ↦ ?_
  have : NeZero (Monoid.exponent Gˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Gˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex (Monoid.exponent Gˣ)
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  obtain ⟨χ₀, hχ₀⟩ := MulChar.exists_apply_ne_one (R := ℂ) hg₀
  let h₁ : Fin (N - 1) → G := fun _ ↦ 1
  let h₂ : Fin (N - 1) → G := fun _ ↦ g₀
  have hh12 : h₁ ≠ h₂ := fun hc ↦ hg₀ (congrFun hc ⟨0, by omega⟩).symm
  let W : SystemMat G N := ketBra (charState h₁ χ₀) (charState h₂ χ₀)
  have hW_glob : W ∈ globalInvSubalgebra G N := by
    rw [mem_globalInvSubalgebra_iff]
    intro g
    rw [mul_ketBra, ketBra_mul, globalTransMat_conjTranspose,
      toEuclideanLin_globalTransMat_charState, toEuclideanLin_globalTransMat_charState,
      ketBra_smul_left, ketBra_smul_right]
    congr 1
    have hinv : χ₀ g⁻¹ = χ₀⁻¹ g := by
      simpa using (MulChar.inv_apply_unit χ₀ (toUnits g)).symm
    rw [hinv, MulChar.star_inv_apply_complex]
  have hW_inv : W ∈ invSubalgebra G N := heq ▸ hW_glob
  let f : (Fin (N - 1) → G) → G := fun k ↦ if k = h₁ then g₀ else 1
  have hcomm := mem_invSubalgebra_iff.mp hW_inv (condTransMat f) (isGSystemSymmetry_condTransMat f)
  have happ := congrArg (fun M ↦ Matrix.toEuclideanLin M (charState h₂ χ₀)) hcomm
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_ketBra,
    inner_charState_self, one_smul, toEuclideanLin_condTransMat_charState,
    toEuclideanLin_condTransMat_charState, map_smul, toEuclideanLin_ketBra,
    inner_charState_self, one_smul] at happ
  have hf1 : f h₁ = g₀ := by simp [f]
  have hf2 : f h₂ = 1 := by simp [f, hh12.symm]
  rw [hf1, hf2, MulChar.map_one, one_smul] at happ
  have hnz : charState h₁ χ₀ ≠ 0 := by
    intro hz
    have hn := norm_charState h₁ χ₀
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  exact hχ₀ (smul_left_injective ℂ hnz (happ.trans (one_smul ℂ _).symm))

/-- Theorem 12 sharpness at $N = 1$ (`qrf.tex:588`): for a single particle every conditional
translation is a global translation, so $\mathcal{A}_{\mathrm{inv}} = \mathcal{A}'_{\mathrm{inv}}$
for every finite abelian group $\mathcal{G}$. -/
theorem invSubalgebra_eq_globalInvSubalgebra_one (G : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] :
    invSubalgebra G 1 = globalInvSubalgebra G 1 := by
  refine le_antisymm (invSubalgebra_le_globalInvSubalgebra G 1) fun A hA ↦ ?_
  rw [mem_invSubalgebra_iff]
  intro U hU
  obtain ⟨f, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hU
  have hf : f = fun _ ↦ f Fin.elim0 := by
    ext x; congr 1; ext i; exact Fin.elim0 i
  rw [hf, condTransMat_const]
  exact (mem_globalInvSubalgebra_iff.mp hA) (f Fin.elim0)

/-- Theorem 12 sharpness at $|\mathcal{G}| = 1$ (`qrf.tex:588`): for the trivial group,
$\mathcal{A}_{\mathrm{inv}} = \mathcal{A}'_{\mathrm{inv}}$ for every $N \ge 1$. -/
theorem invSubalgebra_eq_globalInvSubalgebra_of_subsingleton (G : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] [Subsingleton G] (N : ℕ) [NeZero N] :
    invSubalgebra G N = globalInvSubalgebra G N := by
  refine le_antisymm (invSubalgebra_le_globalInvSubalgebra G N) fun A hA ↦ ?_
  rw [mem_invSubalgebra_iff]
  intro U hU
  obtain ⟨f, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hU
  have hf : f = fun _ ↦ (1 : G) := funext fun _ ↦ Subsingleton.elim _ _
  rw [hf, condTransMat_const]
  exact (mem_globalInvSubalgebra_iff.mp hA) 1

/-- Lemma 14 (`LemEquivProj`, `qrf.tex:612-629`): $\rho \sim \sigma \iff
\Pi_{\mathrm{inv}}(\rho) = \Pi_{\mathrm{inv}}(\sigma)$. -/
theorem obsEquiv_iff_invTwirlSym_eq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {ρ σ : SystemMat G N} :
    ObsEquiv ρ σ ↔ invTwirlSym G N ρ = invTwirlSym G N σ := by
  rw [obsEquiv_iff_forall_invSubalgebra]
  refine ⟨fun h ↦ eq_of_forall_hsInner_left fun B ↦ ?_, fun heq A hA ↦ ?_⟩
  · rw [hsInner_def, hsInner_def]
    have h1 := trace_mul_hsAdjoint (invTwirlSym G N) invTwirlSym_conjTranspose Bᴴ ρ
    have h2 := trace_mul_hsAdjoint (invTwirlSym G N) invTwirlSym_conjTranspose Bᴴ σ
    rw [hsAdjoint_invTwirlSym] at h1 h2
    rw [← h1, ← h2]
    exact h _ (invTwirlSym_mem_invSubalgebra Bᴴ)
  · have hAeq := invTwirlSym_eq_self_iff.mpr hA
    have h1 := trace_mul_hsAdjoint (invTwirlSym G N) invTwirlSym_conjTranspose A ρ
    have h2 := trace_mul_hsAdjoint (invTwirlSym G N) invTwirlSym_conjTranspose A σ
    rw [hsAdjoint_invTwirlSym, hAeq] at h1 h2
    rw [h1, heq, ← h2]

theorem SymEquiv.obsEquiv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {ρ σ : SystemMat G N} (h : SymEquiv ρ σ) :
    ObsEquiv ρ σ := by
  rcases symEquiv_def ρ σ |>.mp h with ⟨U, hU, rfl⟩
  rw [obsEquiv_iff_forall_invSubalgebra]
  intro A hA
  have hcomm := mem_invSubalgebra_iff.mp hA U hU
  have hunit := Matrix.mem_unitaryGroup_iff'.mp ((isGSystemSymmetry_def U).mp hU).1
  have hunitR := Matrix.mem_unitaryGroup_iff.mp ((isGSystemSymmetry_def U).mp hU).1
  rw [Matrix.star_eq_conjTranspose] at hunit hunitR
  calc
    (A * ρ).trace = (A * ((Uᴴ * U) * ρ)).trace := by rw [hunit, one_mul]
    _ = ((A * Uᴴ) * (U * ρ)).trace := by simp [mul_assoc]
    _ = ((U * ρ) * (A * Uᴴ)).trace := Matrix.trace_mul_comm _ _
    _ = ((U * ρ) * ((Uᴴ * U) * A * Uᴴ)).trace := by rw [hunit, one_mul]
    _ = ((U * ρ) * (Uᴴ * (U * A) * Uᴴ)).trace := by simp [mul_assoc]
    _ = ((U * ρ) * (Uᴴ * (A * U) * Uᴴ)).trace := by rw [hcomm]
    _ = ((U * ρ * Uᴴ) * (A * (U * Uᴴ))).trace := by simp [mul_assoc]
    _ = (U * ρ * Uᴴ * A).trace := by rw [hunitR, mul_one]
    _ = (A * conjAction U ρ).trace := by rw [conjAction_apply_eq, Matrix.trace_mul_comm]

/-- Observational equivalence is strictly weaker than symmetry equivalence on density matrices
whenever $|\mathcal{G}| \ge 2$ (`qrf.tex:609`). -/
theorem exists_obsEquiv_not_symEquiv (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    [Nontrivial G] (N : ℕ) [NeZero N] :
    ∃ ρ σ : SystemMat G N, ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      ObsEquiv ρ σ ∧ ¬ SymEquiv ρ σ := by
  let x₀ : Fin N → G := fun _ ↦ 1
  let ρ : SystemMat G N := ketBra (configKet x₀) (configKet x₀)
  let σ : SystemMat G N := invTwirlSym G N ρ
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_ketBra_self (norm_configKet x₀)
  have hσ : σ.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨?_, ?_⟩
    · change (invTwirlSym G N ρ).PosSemidef
      rw [invTwirlSym_apply]
      have hsum :
          (∑ U : {U : SystemMat G N // IsGSystemSymmetry U}, conjAction U.1 ρ).PosSemidef := by
        refine Finset.sum_induction _ (fun M : SystemMat G N ↦ M.PosSemidef)
          (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun U _ ↦ ?_
        rcases ((isGSystemSymmetry_def U.1).mp U.2).2.1 x₀ with ⟨y, hy⟩
        have hconj : conjAction U.1 ρ = ketBra (configKet y) (configKet y) := by
          rw [conjAction_apply_eq, mul_ketBra, ketBra_mul, Matrix.conjTranspose_conjTranspose,
            hy]
        rw [hconj]
        exact posSemidef_ketBra_self _
      have hc : (0 : ℝ) ≤ (Fintype.card {U : SystemMat G N // IsGSystemSymmetry U} : ℝ)⁻¹ :=
        inv_nonneg.mpr (Nat.cast_nonneg _)
      have hcast : ((Fintype.card {U : SystemMat G N // IsGSystemSymmetry U} : ℂ)⁻¹) •
          (∑ U : {U : SystemMat G N // IsGSystemSymmetry U}, conjAction U.1 ρ) =
          ((Fintype.card {U : SystemMat G N // IsGSystemSymmetry U} : ℝ)⁻¹) •
            (∑ U : {U : SystemMat G N // IsGSystemSymmetry U}, conjAction U.1 ρ) := by
        ext a b; simp
      rw [hcast]
      exact hsum.smul hc
    · have htr := trace_mul_hsAdjoint (invTwirlSym G N) invTwirlSym_conjTranspose 1 ρ
      have h1 : invTwirlSym G N 1 = 1 := invTwirlSym_eq_self_iff.mpr (one_mem _)
      rw [hsAdjoint_invTwirlSym, h1, one_mul, one_mul] at htr
      exact htr.symm.trans (Matrix.isDensityMatrix_iff.mp hρ).2
  refine ⟨ρ, σ, hρ, hσ, obsEquiv_iff_invTwirlSym_eq.mpr (invTwirlSym_idem ρ).symm, fun hsym ↦ ?_⟩
  rcases (symEquiv_def ρ σ).mp hsym with ⟨U, hU, hσeq⟩
  rcases ((isGSystemSymmetry_def U).mp hU).2.1 x₀ with ⟨y, hy⟩
  have hσket : σ = ketBra (configKet y) (configKet y) := by
    rw [hσeq, conjAction_apply_eq, mul_ketBra, ketBra_mul, Matrix.conjTranspose_conjTranspose, hy]
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hinv := mem_invSubalgebra_iff.mp (invTwirlSym_mem_invSubalgebra ρ)
    (globalTransMat G N g) (isGSystemSymmetry_globalTransMat g)
  have hunit := Matrix.mem_unitaryGroup_iff.mp (globalTransMat_mem_unitaryGroup G N g)
  rw [Matrix.star_eq_conjTranspose] at hunit
  have hconj : globalTransMat G N g * σ * (globalTransMat G N g)ᴴ = σ := by
    rw [hinv, mul_assoc, hunit, mul_one]
  rw [hσket, mul_ketBra, ketBra_mul, Matrix.conjTranspose_conjTranspose,
    toEuclideanLin_globalTransMat_configKet] at hconj
  have hne : (fun i : Fin N ↦ g * y i) ≠ y := fun hc ↦
    hg (by simpa using congrFun hc 0)
  have hentry := congrArg (fun M : SystemMat G N ↦ M y y) hconj
  simp [ketBra_apply, configKet_apply_of_ne hne.symm] at hentry

end Papers.arxiv_2011_01951
