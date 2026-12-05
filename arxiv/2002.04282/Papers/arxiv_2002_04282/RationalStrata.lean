module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Bès, Christian Choffrut, "Theories
   of real addition with and without a predicate for integers", arXiv:2002.04282 (v1),
   https://arxiv.org/abs/2002.04282, DOI: https://doi.org/10.23638/LMCS-17(2:18)2021. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2002_04282.Cones

/-!
# Rational Bases of Strata Subspaces and First-Order Singularity Characterization

Simultaneous strict-half-space shifting along non-parallel directions (Lemma 4.8), existence of
linearly independent rational bases for strata subspaces $\mathrm{Str}_X(\xi)$ of origin-cone
unions and $\langle \mathbb{R}, +, <, 1 \rangle$-definable sets (Proposition 4.7 core), and the
small-shift characterization of singular points together with the $\mathbb{Q}$ counterexample when
definability is dropped (Lemma 4.9 core), from Sections 4.2 and 4.3 of Alexis Bès and Christian
Choffrut, *"Theories of real addition with and without a predicate for integers"*
(`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `exists_shift_same_hyperplane_side`, `exists_shift_same_ratHyperplane_side`: given finitely many
  linear hyperplanes through $0$ and a vector $v$ parallel to none of them, any two points $y, z$
  can be translated by $\alpha v$ onto the same strict side of every hyperplane
  (`\label{le:gp-far}`).
- `IsOriginConeUnion.exists_finset_strataSubspace_zero_eq_ker`,
  `IsOriginConeUnion.exists_rat_basis_strataSubspace_zero`,
  `IsSmallDefinable.exists_rat_basis_strataSubspace`: rational-hyperplane kernel description and
  existence of linearly independent rational generating families for $\mathrm{Str}_X(\xi)$
  (`\label{pr:rational-basis}`, core for origin-cone unions and `smallLang`).
- `IsUniformSmallShiftSingular`, `IsUniformSmallShiftSingular.isSingularPoint`,
  `isSingularPoint_iff_isUniformSmallShiftSingular_of_localOriginConeUnion`,
  `IsSmallDefinable.isSingularPoint_iff_isUniformSmallShiftSingular`: equivalence of singularity
  with uniform small-shift alternation (`\label{le:equivalence-to-singularity}`, core).
- `ratRealSet`, `isSingularPoint_ratRealSet`, `not_isUniformSmallShiftSingular_ratRealSet`:
  every point of $\mathbb{R}$ is $\mathbb{Q}$-singular, yet no point satisfies
  `IsUniformSmallShiftSingular ratRealSet`.

## Source correspondence

- Section 4.2 (`\label{sec:local-properties}`):
  - `\label{le:gp-far}` $\leftrightarrow$ `exists_shift_same_hyperplane_side`,
    `exists_shift_same_ratHyperplane_side`
  - `\label{pr:rational-basis}` (core) $\leftrightarrow$
    `IsOriginConeUnion.exists_finset_strataSubspace_zero_eq_ker`,
    `IsOriginConeUnion.exists_rat_basis_strataSubspace_zero`,
    `IsSmallDefinable.exists_rat_basis_strataSubspace`
- Section 4.3 (`\label{sec:local-properties}`):
  - `\label{le:equivalence-to-singularity}` (core) and remark on $\mathbb{Q}$ $\leftrightarrow$
    `IsUniformSmallShiftSingular`, `IsUniformSmallShiftSingular.isSingularPoint`,
    `isSingularPoint_iff_isUniformSmallShiftSingular_of_localOriginConeUnion`,
    `IsSmallDefinable.isSingularPoint_iff_isUniformSmallShiftSingular`, `ratRealSet`,
    `isSingularPoint_ratRealSet`, `not_isUniformSmallShiftSingular_ratRealSet`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2002_04282

open Set

/-! ### Section 4.2.1: Lemma 4.8 — Simultaneous Strict-Half-Space Translation -/

/-- Lemma 4.8 (`\label{le:gp-far}`): given $y, z \in \mathbb{R}^n$, finitely many linear forms
$u_1, \dots, u_q$ on $\mathbb{R}^n$, and a vector $v \in \mathbb{R}^n$ with $u_i(v) \ne 0$ for all
$i$, there exists $\alpha \in \mathbb{R}$ such that for every $i$, $y + \alpha v$ and
$z + \alpha v$ lie on the same strict open side of $\ker(u_i)$. -/
theorem exists_shift_same_hyperplane_side {n q : ℕ} (y z : Fin n → ℝ)
    (u : Fin q → (Fin n → ℝ) →ₗ[ℝ] ℝ) {v : Fin n → ℝ} (hv : ∀ i, u i v ≠ 0) :
    ∃ α : ℝ, ∀ i : Fin q,
      (u i (y + α • v) < 0 ∧ u i (z + α • v) < 0) ∨
        (0 < u i (y + α • v) ∧ 0 < u i (z + α • v)) := by
  let step : Fin q → ℝ := fun i ↦ (max |u i y| |u i z| + 1) / |u i v|
  have hstep_pos : ∀ i, 0 < step i := fun i ↦ by
    have hden : 0 < |u i v| := abs_pos.mpr (hv i)
    have hnum : 0 < max |u i y| |u i z| + 1 := by positivity
    exact div_pos hnum hden
  let α : ℝ := ∑ i : Fin q, step i
  refine ⟨α, fun i ↦ ?_⟩
  have hle_α : step i ≤ α :=
    Finset.single_le_sum (fun j _ ↦ le_of_lt (hstep_pos j)) (Finset.mem_univ i)
  have hden : 0 < |u i v| := abs_pos.mpr (hv i)
  have hmul : max |u i y| |u i z| + 1 ≤ α * |u i v| := by
    have h1 : step i * |u i v| ≤ α * |u i v| := mul_le_mul_of_nonneg_right hle_α (le_of_lt hden)
    have h2 : step i * |u i v| = max |u i y| |u i z| + 1 :=
      div_mul_cancel₀ _ (ne_of_gt hden)
    linarith
  have hy_lt : |u i y| < α * |u i v| :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le (lt_add_one _) hmul)
  have hz_lt : |u i z| < α * |u i v| :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le (lt_add_one _) hmul)
  rw [abs_lt] at hy_lt hz_lt
  simp only [map_add, map_smul, smul_eq_mul]
  rcases lt_or_gt_of_ne (hv i) with hneg | hpos
  · rw [abs_of_neg hneg] at hy_lt hz_lt
    exact Or.inl ⟨by linarith, by linarith⟩
  · rw [abs_of_pos hpos] at hy_lt hz_lt
    exact Or.inr ⟨by linarith, by linarith⟩

/-- Rational-normal specialization of Lemma 4.8 (`\label{le:gp-far}`): if `evalRatLinear (a i) v`
is nonzero for every $i$, then $y + \alpha v$ and $z + \alpha v$ lie on the same strict side of
every rational hyperplane $\{x \mid a_i \cdot x = 0\}$ for a single $\alpha \in \mathbb{R}$. -/
theorem exists_shift_same_ratHyperplane_side {n q : ℕ} (y z : Fin n → ℝ)
    (a : Fin q → Fin n → ℚ) {v : Fin n → ℝ} (hv : ∀ i, evalRatLinear (a i) v ≠ 0) :
    ∃ α : ℝ, ∀ i : Fin q,
      (evalRatLinear (a i) (y + α • v) < 0 ∧ evalRatLinear (a i) (z + α • v) < 0) ∨
        (0 < evalRatLinear (a i) (y + α • v) ∧ 0 < evalRatLinear (a i) (z + α • v)) := by
  let u : Fin q → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun i ↦
    { toFun := evalRatLinear (a i)
      map_add' := evalRatLinear_add_right (a i)
      map_smul' := fun c x ↦ evalRatLinear_smul_right (a i) c x }
  exact exists_shift_same_hyperplane_side y z u hv

/-! ### Section 4.2.2: Hyperplane-Kernel Characterization of $\mathrm{Str}_Y(0)$ -/

private noncomputable def ratHomogSign {n : ℕ} (a : Fin n → ℚ) (x : Fin n → ℝ) : Fin 3 :=
  if evalRatLinear a x < 0 then 0 else if evalRatLinear a x = 0 then 1 else 2

private lemma ratHomogSign_eq_zero_iff {n : ℕ} {a : Fin n → ℚ} {x : Fin n → ℝ} :
    ratHomogSign a x = 0 ↔ evalRatLinear a x < 0 := by
  dsimp only [ratHomogSign]
  split_ifs with hlt heq
  · simp [hlt]
  · simp [hlt]
  · simp [hlt]

private lemma ratHomogSign_le_zero_iff {n : ℕ} {a : Fin n → ℚ} {x : Fin n → ℝ} :
    (ratHomogSign a x = 0 ∨ ratHomogSign a x = 1) ↔ evalRatLinear a x ≤ 0 := by
  dsimp only [ratHomogSign]
  split_ifs with hlt heq
  · simp [le_of_lt hlt]
  · simp [heq]
  · have hpos : 0 < evalRatLinear a x :=
      lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    simp [not_le_of_gt hpos]

private lemma ratHomogSign_eq_two_iff {n : ℕ} {a : Fin n → ℚ} {x : Fin n → ℝ} :
    ratHomogSign a x = 2 ↔ 0 < evalRatLinear a x := by
  dsimp only [ratHomogSign]
  split_ifs with hlt heq
  · simp [not_lt_of_gt hlt]
  · simp [heq]
  · exact iff_of_true rfl (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))

private def IsDeterminedByRatNormals {n : ℕ} (A : Finset (Fin n → ℚ))
    (Y : Set (Fin n → ℝ)) : Prop :=
  ∀ y z : Fin n → ℝ, (∀ a ∈ A, ratHomogSign a y = ratHomogSign a z) → (y ∈ Y ↔ z ∈ Y)

private lemma exists_determinedByRatNormals_of_isOriginConeUnion {n : ℕ}
    {Y : Set (Fin n → ℝ)} (hY : IsOriginConeUnion Y) :
    ∃ (m : ℕ), ∃ A : Finset (Fin n → ℚ), A.card = m ∧ IsDeterminedByRatNormals A Y := by
  classical
  rcases isOriginConeUnion_iff.mp hY with ⟨k, C, hC, rfl⟩
  choose S W hC_eq using fun i ↦ isHomogRatConeAtOrigin_iff.mp (hC i)
  let A : Finset (Fin n → ℚ) := Finset.univ.biUnion fun i ↦ S i ∪ W i
  refine ⟨A.card, A, rfl, fun y z hsign ↦ ?_⟩
  simp only [Set.mem_iUnion]
  refine exists_congr fun i ↦ ?_
  rw [hC_eq i]
  simp only [Set.mem_inter_iff, Set.mem_iInter, mem_ratStrictHalfSpace_iff,
    mem_ratWeakHalfSpace_iff, Rat.cast_zero]
  refine and_congr (forall_congr' fun a ↦ forall_congr' fun haS ↦ ?_)
    (forall_congr' fun a ↦ forall_congr' fun haW ↦ ?_)
  · have haA : a ∈ A :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ haS⟩
    rw [← ratHomogSign_eq_zero_iff, ← ratHomogSign_eq_zero_iff, hsign a haA]
  · have haA : a ∈ A :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ haW⟩
    rw [← ratHomogSign_le_zero_iff, ← ratHomogSign_le_zero_iff, hsign a haA]

/-- For every `IsOriginConeUnion` $Y \subseteq \mathbb{R}^n$, there exists a finite set $A$ of
rational linear forms whose common kernel equals $\mathrm{Str}_Y(0)$
(`\label{pr:rational-basis}`, core step). -/
theorem IsOriginConeUnion.exists_finset_strataSubspace_zero_eq_ker {n : ℕ}
    {Y : Set (Fin n → ℝ)} (hY : IsOriginConeUnion Y) :
    ∃ A : Finset (Fin n → ℚ),
      (strataSubspace Y 0 : Set (Fin n → ℝ)) =
        {v : Fin n → ℝ | ∀ a ∈ A, evalRatLinear a v = 0} := by
  classical
  have hex := exists_determinedByRatNormals_of_isOriginConeUnion hY
  let m : ℕ := Nat.find hex
  rcases Nat.find_spec hex with ⟨A, hA_card, hdet⟩
  refine ⟨A, ?_⟩
  ext v
  simp only [SetLike.mem_coe, hY.mem_strataSubspace_zero_iff, Set.mem_ofPred_eq]
  constructor
  · intro hinv a₀ ha₀
    by_contra hne₀
    let A' : Finset (Fin n → ℚ) := A.filter fun a ↦ evalRatLinear a v = 0
    have hcard_lt : A'.card < m := by
      dsimp only [m]
      rw [← hA_card]
      exact Finset.card_lt_card
        (Finset.ssubset_iff_of_subset (Finset.filter_subset _ A) |>.mpr
          ⟨a₀, ha₀, fun ha' ↦ hne₀ (Finset.mem_filter.mp ha').2⟩)
    have hdet' : IsDeterminedByRatNormals A' Y := by
      intro y z hyz
      let B : Finset (Fin n → ℚ) := A.filter fun a ↦ evalRatLinear a v ≠ 0
      let eB := (Fintype.equivFin ↥B).symm
      have hvB : ∀ i : Fin (Fintype.card ↥B), evalRatLinear (eB i).1 v ≠ 0 :=
        fun i ↦ (Finset.mem_filter.mp (eB i).2).2
      rcases exists_shift_same_ratHyperplane_side y z (fun i ↦ (eB i).1) (v := v) hvB with ⟨α, hα⟩
      have hsame_shift :
          ∀ a ∈ A, ratHomogSign a (y + α • v) = ratHomogSign a (z + α • v) := by
        intro a ha
        by_cases hav : evalRatLinear a v = 0
        · have ha' : a ∈ A' := Finset.mem_filter.mpr ⟨ha, hav⟩
          have hy_eq : evalRatLinear a (y + α • v) = evalRatLinear a y := by
            rw [evalRatLinear_add_right, evalRatLinear_smul_right, hav, mul_zero, add_zero]
          have hz_eq : evalRatLinear a (z + α • v) = evalRatLinear a z := by
            rw [evalRatLinear_add_right, evalRatLinear_smul_right, hav, mul_zero, add_zero]
          have hsy : ratHomogSign a (y + α • v) = ratHomogSign a y := by
            simp only [ratHomogSign, hy_eq]
          have hsz : ratHomogSign a (z + α • v) = ratHomogSign a z := by
            simp only [ratHomogSign, hz_eq]
          rw [hsy, hsz, hyz a ha']
        · let qb : ↥B := ⟨a, Finset.mem_filter.mpr ⟨ha, hav⟩⟩
          have hside := hα (eB.symm qb)
          simp only [Equiv.apply_symm_apply] at hside
          rcases hside with ⟨hy_neg, hz_neg⟩ | ⟨hy_pos, hz_pos⟩
          · rw [ratHomogSign_eq_zero_iff.mpr hy_neg, ratHomogSign_eq_zero_iff.mpr hz_neg]
          · rw [ratHomogSign_eq_two_iff.mpr hy_pos, ratHomogSign_eq_two_iff.mpr hz_pos]
      have hmid : y + α • v ∈ Y ↔ z + α • v ∈ Y := hdet _ _ hsame_shift
      exact (hinv y α).symm.trans (hmid.trans (hinv z α))
    exact Nat.find_min hex hcard_lt ⟨A', rfl, hdet'⟩
  · intro hv y α
    refine hdet (y + α • v) y fun a ha ↦ ?_
    have heq : evalRatLinear a (y + α • v) = evalRatLinear a y := by
      rw [evalRatLinear_add_right, evalRatLinear_smul_right, hv a ha, mul_zero, add_zero]
    simp only [ratHomogSign, heq]

/-! ### Section 4.2.3: Proposition 4.7 Core — Rational Bases of Strata Subspaces -/

private def ratOrthoSubspace {n : ℕ} (A : Finset (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∀ a ∈ A, evalRatLinear a v = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy a ha := by simp [hx a ha, hy a ha]
  smul_mem' c {x} hx a ha := by simp [hx a ha]

private lemma sum_pi_single_rat {α : Type*} [DecidableEq α] [Fintype α] (w : α → ℚ) :
    (∑ x : α, w x • Pi.single x (1 : ℚ)) = w := by
  ext y
  simp [Pi.single_apply]

private lemma exists_rat_basis_ratOrthoSubspace {n : ℕ} (A : Finset (Fin n → ℚ)) :
    ∃ (k : ℕ) (b : Fin k → Fin n → ℚ),
      LinearIndependent ℝ (fun j i ↦ (b j i : ℝ)) ∧
        Submodule.span ℝ (Set.range fun j i ↦ (b j i : ℝ)) = ratOrthoSubspace A := by
  classical
  let φ : (Fin n → ℚ) →ₗ[ℚ] (↥A → ℚ) :=
    { toFun := fun q a ↦ ∑ i : Fin n, a.1 i * q i
      map_add' := fun q₁ q₂ ↦ by ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c q ↦ by ext a; simp [Finset.mul_sum, mul_left_comm] }
  let K : Submodule ℚ (Fin n → ℚ) := LinearMap.ker φ
  let k : ℕ := Module.finrank ℚ K
  let b₀ : Module.Basis (Fin k) ℚ K := Module.finBasis ℚ K
  let b : Fin k → Fin n → ℚ := fun j ↦ (b₀ j : Fin n → ℚ)
  let bR : Fin k → Fin n → ℝ := fun j i ↦ (b j i : ℝ)
  obtain ⟨CK, hComplK⟩ := Submodule.exists_isCompl K
  let g : (Fin n → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    b₀.equivFun.toLinearMap.comp (K.projectionOnto CK hComplK)
  let G : Fin k → Fin n → ℚ := fun l i ↦ g (Pi.single i 1) l
  have hg_apply : ∀ (q : Fin n → ℚ) (l : Fin k), g q l = ∑ i : Fin n, q i * G l i := by
    intro q l
    conv_lhs => rw [← sum_pi_single_rat q]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [G]
  have hgb : ∀ j l : Fin k, ∑ i : Fin n, b j i * G l i = if j = l then 1 else 0 := by
    intro j l
    rw [← hg_apply (b j) l]
    change (b₀.equivFun ((K.projectionOnto CK hComplK) (b₀ j : Fin n → ℚ))) l = _
    rw [Submodule.projectionOnto_apply_left hComplK (b₀ j), Module.Basis.equivFun_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  have hlin : LinearIndependent ℝ bR := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l
    have hzero : ∑ i : Fin n, (G l i : ℝ) * (∑ j : Fin k, c j • bR j) i = 0 := by
      rw [hc]; simp
    have hcalc : ∑ i : Fin n, (G l i : ℝ) * (∑ j : Fin k, c j • bR j) i = c l := by
      calc
        ∑ i : Fin n, (G l i : ℝ) * (∑ j : Fin k, c j • bR j) i
          = ∑ i : Fin n, ∑ j : Fin k, c j * ((b j i : ℝ) * (G l i : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bR, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin k, c j * ∑ i : Fin n, (b j i : ℝ) * (G l i : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ j : Fin k, c j * (if j = l then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcast : ∑ i : Fin n, (b j i : ℝ) * (G l i : ℝ) =
                if j = l then (1 : ℝ) else 0 := by
              have hq := hgb j l
              have hr : ((∑ i : Fin n, b j i * G l i : ℚ) : ℝ) =
                  ((if j = l then (1 : ℚ) else 0 : ℚ) : ℝ) := congrArg Rat.cast hq
              by_cases hjl : j = l <;> simpa [hjl, Rat.cast_sum, Rat.cast_mul] using hr
            rw [hcast]
        _ = c l := by simp
    linarith
  have hb_mem : ∀ j : Fin k, bR j ∈ ratOrthoSubspace A := by
    intro j a ha
    have hker : ∑ i : Fin n, a i * b j i = 0 := by
      have hm : b j ∈ K := (b₀ j).2
      rw [LinearMap.mem_ker] at hm
      exact congrFun hm ⟨a, ha⟩
    have hr : ((∑ i : Fin n, a i * b j i : ℚ) : ℝ) = 0 := by exact_mod_cast hker
    simpa [evalRatLinear_def, bR, Rat.cast_sum, Rat.cast_mul] using hr
  let Rφ : Submodule ℚ (↥A → ℚ) := LinearMap.range φ
  obtain ⟨CR, hComplR⟩ := Submodule.exists_isCompl Rφ
  let bRφ := Module.finBasis ℚ Rφ
  choose u hu using fun l ↦ (bRφ l).2
  let s : Rφ →ₗ[ℚ] (Fin n → ℚ) := bRφ.constr ℚ u
  have hφs : φ.comp s = Rφ.subtype :=
    bRφ.ext fun l ↦ by simp [s, hu l]
  let ψ : (↥A → ℚ) →ₗ[ℚ] (Fin n → ℚ) := s.comp (Rφ.projectionOnto CR hComplR)
  have hψφ : ∀ q : Fin n → ℚ, q - ψ (φ q) ∈ K := by
    intro q
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    let yq : Rφ := ⟨φ q, ⟨q, rfl⟩⟩
    have hproj : Rφ.projectionOnto CR hComplR (φ q) = yq :=
      Submodule.projectionOnto_apply_left hComplR yq
    change φ q = (φ.comp s) (Rφ.projectionOnto CR hComplR (φ q))
    rw [hproj, hφs]
    rfl
  let Ψ : Fin n → ↥A → ℚ := fun i qa ↦ ψ (Pi.single qa 1) i
  have hψ_apply : ∀ (w : ↥A → ℚ) (i : Fin n), ψ w i = ∑ qa : ↥A, w qa * Ψ i qa := by
    intro w i
    conv_lhs => rw [← sum_pi_single_rat w]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun qa _ ↦ ?_
    simp [Ψ]
  let e_rat (m : Fin n) : Fin n → ℚ := Pi.single m 1
  let D : Fin n → Fin k → ℚ := fun m j ↦ b₀.repr ⟨e_rat m - ψ (φ (e_rat m)), hψφ (e_rat m)⟩ j
  have hD_eq : ∀ m i : Fin n,
      e_rat m i - ∑ qa : ↥A, qa.1 m * Ψ i qa = ∑ j : Fin k, D m j * b j i := by
    intro m i
    have hrepr := b₀.sum_repr ⟨e_rat m - ψ (φ (e_rat m)), hψφ (e_rat m)⟩
    have hval : ∑ j : Fin k, D m j * b j i = e_rat m i - ψ (φ (e_rat m)) i := by
      have hcoe := congrArg (fun z : K ↦ (z : Fin n → ℚ) i) hrepr
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.sub_apply, D, b] using hcoe
    rw [hval, hψ_apply]
    have hφ_single : ∀ qa : ↥A, φ (e_rat m) qa = qa.1 m := by
      intro qa
      change ∑ r : Fin n, qa.1 r * e_rat m r = qa.1 m
      rw [Finset.sum_eq_single m]
      · simp [e_rat]
      · intro r _ hrm; simp [e_rat, Pi.single_eq_of_ne hrm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    simp only [hφ_single]
  refine ⟨k, b, hlin, le_antisymm ?_ ?_⟩
  · exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hb_mem j)
  · intro v hv
    have hv_eq : v = ∑ j : Fin k, (∑ m : Fin n, v m * (D m j : ℝ)) • bR j := by
      ext i
      have hcast : ∀ m : Fin n,
          (e_rat m i : ℝ) - ∑ qa : ↥A, (qa.1 m : ℝ) * (Ψ i qa : ℝ) =
            ∑ j : Fin k, (D m j : ℝ) * (b j i : ℝ) :=
        fun m ↦ by exact_mod_cast hD_eq m i
      have hsum_lhs :
          ∑ m : Fin n, v m *
              ((e_rat m i : ℝ) - ∑ qa : ↥A, (qa.1 m : ℝ) * (Ψ i qa : ℝ)) =
            v i := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ m : Fin n, v m * (e_rat m i : ℝ) = v i := by
          rw [Finset.sum_eq_single i]
          · simp [e_rat]
          · intro m _ hmi; simp [e_rat, Pi.single_eq_of_ne (Ne.symm hmi)]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        have h2 : ∑ m : Fin n, v m * ∑ qa : ↥A, (qa.1 m : ℝ) * (Ψ i qa : ℝ) = 0 := by
          calc
            ∑ m : Fin n, v m * ∑ qa : ↥A, (qa.1 m : ℝ) * (Ψ i qa : ℝ)
              = ∑ m : Fin n, ∑ qa : ↥A, (Ψ i qa : ℝ) * ((qa.1 m : ℝ) * v m) := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun qa _ ↦ by ring
            _ = ∑ qa : ↥A, (Ψ i qa : ℝ) * evalRatLinear qa.1 v := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun qa _ ↦ by
                  rw [evalRatLinear_def, Finset.mul_sum]
            _ = 0 := by
                refine Finset.sum_eq_zero fun qa _ ↦ ?_
                rw [hv qa.1 qa.2, mul_zero]
        rw [h1, h2, sub_zero]
      have hsum_rhs :
          ∑ m : Fin n, v m * ∑ j : Fin k, (D m j : ℝ) * (b j i : ℝ) =
            (∑ j : Fin k, (∑ m : Fin n, v m * (D m j : ℝ)) • bR j) i := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bR]
        calc
          ∑ m : Fin n, v m * ∑ j : Fin k, (D m j : ℝ) * (b j i : ℝ)
            = ∑ m : Fin n, ∑ j : Fin k, (v m * (D m j : ℝ)) * (b j i : ℝ) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin k, (∑ m : Fin n, v m * (D m j : ℝ)) * (b j i : ℝ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      rw [← hsum_lhs, ← hsum_rhs]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hcast m]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Proposition 4.7 (`\label{pr:rational-basis}` for `IsOriginConeUnion`): for any finite union $Y$
of homogeneous rational cones at the origin, $\mathrm{Str}_Y(0)$ admits a linearly independent
generating family of rational vectors. -/
theorem IsOriginConeUnion.exists_rat_basis_strataSubspace_zero {n : ℕ}
    {Y : Set (Fin n → ℝ)} (hY : IsOriginConeUnion Y) :
    ∃ (k : ℕ) (b : Fin k → Fin n → ℚ),
      LinearIndependent ℝ (fun j i ↦ (b j i : ℝ)) ∧
        Submodule.span ℝ (Set.range fun j i ↦ (b j i : ℝ)) = strataSubspace Y 0 := by
  rcases hY.exists_finset_strataSubspace_zero_eq_ker with ⟨A, hA⟩
  have hsub : strataSubspace Y 0 = ratOrthoSubspace A := by
    ext v
    change v ∈ (strataSubspace Y 0 : Set (Fin n → ℝ)) ↔ v ∈ (ratOrthoSubspace A : Set (Fin n → ℝ))
    rw [hA]
    rfl
  rw [hsub]
  exact exists_rat_basis_ratOrthoSubspace A

/-- Proposition 4.7 (`\label{pr:rational-basis}` for $\langle \mathbb{R}, +, <, 1 \rangle$): for
every $\langle \mathbb{R}, +, <, 1 \rangle$-definable relation $X \subseteq \mathbb{R}^n$ and every
point $\xi \in \mathbb{R}^n$, $\mathrm{Str}_X(\xi)$ admits a linearly independent generating family
of vectors with rational coordinates. -/
theorem IsSmallDefinable.exists_rat_basis_strataSubspace {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsSmallDefinable X) (ξ : Fin n → ℝ) :
    ∃ (k : ℕ) (b : Fin k → Fin n → ℚ),
      LinearIndependent ℝ (fun j i ↦ (b j i : ℝ)) ∧
        Submodule.span ℝ (Set.range fun j i ↦ (b j i : ℝ)) = strataSubspace X ξ := by
  rcases hX.exists_finite_localNeighborhoods with ⟨m, Θ, hΘ, hloc⟩
  rcases hloc ξ with ⟨j, s, hs, hj⟩
  rw [strataSubspace_eq_strataSubspace_zero_of_local_eq hs fun t ht ↦ (hj t ht).symm]
  exact (hΘ j).exists_rat_basis_strataSubspace_zero

/-! ### Section 4.3: Lemma 4.9 Core — Uniform Small-Shift Characterization of Singularity -/

/-- Condition (2) of Lemma 4.9 (`\label{le:equivalence-to-singularity}`): for every $r > 0$ there
exists $s > 0$ such that every nonzero vector $v$ with $\|v\| < s$ separates two points
$y, z \in B(x, r)$ with $y = z + v$ across the boundary of $X$ ($y \in X \iff z \notin X$). -/
def IsUniformSmallShiftSingular {n : ℕ} (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  ∀ r > 0, ∃ s > 0, ∀ v : Fin n → ℝ, v ≠ 0 → ‖v‖ < s →
    ∃ y ∈ Metric.ball x r, ∃ z ∈ Metric.ball x r, y = z + v ∧ (y ∈ X ↔ z ∉ X)

lemma isUniformSmallShiftSingular_def {n : ℕ} (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    IsUniformSmallShiftSingular X x ↔
      ∀ r > 0, ∃ s > 0, ∀ v : Fin n → ℝ, v ≠ 0 → ‖v‖ < s →
        ∃ y ∈ Metric.ball x r, ∃ z ∈ Metric.ball x r, y = z + v ∧ (y ∈ X ↔ z ∉ X) := by rfl

@[grind =]
lemma isUniformSmallShiftSingular_iff {n : ℕ} {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    IsUniformSmallShiftSingular X x ↔
      ∀ r > 0, ∃ s > 0, ∀ v : Fin n → ℝ, v ≠ 0 → ‖v‖ < s →
        ∃ y ∈ Metric.ball x r, ∃ z ∈ Metric.ball x r, y = z + v ∧ (y ∈ X ↔ z ∉ X) := by rfl

/-- Implication `(2) → (1)` of Lemma 4.9 (`\label{le:equivalence-to-singularity}`), valid for an
arbitrary subset $X \subseteq \mathbb{R}^n$: if `IsUniformSmallShiftSingular X x` holds, then $x$
is $X$-singular. -/
theorem IsUniformSmallShiftSingular.isSingularPoint {n : ℕ} {X : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (h : IsUniformSmallShiftSingular X x) :
    IsSingularPoint X x := by
  rw [isSingularPoint_iff, Submodule.eq_bot_iff]
  intro v₀ hv₀
  by_contra hv₀_ne
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  rcases isStratumAt_iff.mp (mem_strataSubspace_iff.mp hv₀) with ⟨r, hr, hsat⟩
  have hline := ball_inter_lineHull_subset_iff.mp hsat
  rcases isUniformSmallShiftSingular_iff.mp h r hr with ⟨s, hs, hshift⟩
  let α : ℝ := s / (2 * ‖v₀‖)
  have hα_pos : 0 < α := div_pos hs (by positivity)
  have hv_ne : α • v₀ ≠ 0 := smul_ne_zero (ne_of_gt hα_pos) hv₀_ne
  have hv_lt : ‖α • v₀‖ < s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
    calc
      s / (2 * ‖v₀‖) * ‖v₀‖ = s / 2 := by field_simp [ne_of_gt hv₀_pos]
      _ < s := half_lt_self hs
  rcases hshift (α • v₀) hv_ne hv_lt with ⟨y, hy_ball, z, hz_ball, rfl, hsep⟩
  have hsame := hline z hz_ball α hy_ball
  tauto

private lemma isUniformSmallShiftSingular_zero_of_isOriginConeUnion {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : IsOriginConeUnion U) (hsing : IsSingularPoint U 0) :
    IsUniformSmallShiftSingular U 0 := by
  classical
  rcases isOriginConeUnion_iff.mp hU with ⟨k, C, hC, hU_eq⟩
  rw [isUniformSmallShiftSingular_iff]
  intro r hr
  let s : ℝ := r / (2 * (k : ℝ) + 4)
  have hs : 0 < s := div_pos hr (by positivity)
  refine ⟨s, hs, fun v hv_ne hv_lt ↦ ?_⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_not_str : ¬ IsStratumAt U 0 v := by
    rw [← mem_strataSubspace_iff, isSingularPoint_iff.mp hsing, Submodule.mem_bot]
    exact hv_ne
  have hnot_sub :
      ¬ (Metric.ball 0 (r / 4) ∩ lineHull v (U ∩ Metric.ball 0 (r / 4)) ⊆ U) :=
    fun hsub ↦ hv_not_str (isStratumAt_iff.mpr ⟨r / 4, by linarith, hsub⟩)
  rcases Set.not_subset.mp hnot_sub with ⟨z_out, ⟨hz_ball, hz_hull⟩, hz_notU⟩
  rcases mem_lineHull_iff.mp hz_hull with ⟨w, ⟨hw_U, hw_ball⟩, t_out, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hw_ball hz_ball
  let L : ℝ := 3 * r / (4 * ‖v‖)
  have hL_gt : (k : ℝ) + 2 < L := by
    have h1 : ‖v‖ * (2 * (k : ℝ) + 4) < r :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 4)).mp hv_lt
    have h4v : 0 < 4 * ‖v‖ := by positivity
    rw [lt_div_iff₀ h4v]
    nlinarith
  have htout_abs : |t_out| < L := by
    have hdiff : ‖t_out • v‖ < r / 2 := by
      have heq : t_out • v = (w + t_out • v) - w := by abel
      rw [heq]
      linarith [norm_sub_le (w + t_out • v) w]
    rw [norm_smul, Real.norm_eq_abs] at hdiff
    have h1 : |t_out| * ‖v‖ < L * ‖v‖ := by
      have hLv : L * ‖v‖ = 3 * r / 4 := by
        dsimp only [L]; field_simp [ne_of_gt hv_pos]
      linarith
    exact lt_of_mul_lt_mul_right h1 (le_of_lt hv_pos)
  let φ : ℝ → Fin n → ℝ := fun t ↦ w + t • v
  have hφ_ball : ∀ t : ℝ, |t| ≤ L → φ t ∈ Metric.ball 0 r := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    have htri := norm_add_le w (t • v)
    rw [norm_smul, Real.norm_eq_abs] at htri
    have ht_mul : |t| * ‖v‖ ≤ 3 * r / 4 := by
      calc
        |t| * ‖v‖ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right ht (le_of_lt hv_pos)
        _ = 3 * r / 4 := by dsimp only [L]; field_simp [ne_of_gt hv_pos]
    dsimp only [φ]
    linarith
  by_contra hno_pair
  push Not at hno_pair
  have hstep1 : ∀ t : ℝ, -L ≤ t → t + 1 ≤ L → (φ t ∈ U ↔ φ (t + 1) ∈ U) := by
    intro t ht1 ht2
    have htb : φ t ∈ Metric.ball 0 r := hφ_ball t (abs_le.mpr ⟨ht1, by linarith⟩)
    have ht1b : φ (t + 1) ∈ Metric.ball 0 r := hφ_ball (t + 1) (abs_le.mpr ⟨by linarith, ht2⟩)
    have hadd : φ (t + 1) = φ t + v := by
      dsimp only [φ]; rw [add_smul, one_smul, add_assoc]
    have h := hno_pair (φ (t + 1)) ht1b (φ t) htb hadd
    tauto
  have hstep_nat : ∀ (t : ℝ) (m : ℕ), -L ≤ t → t + (m : ℝ) ≤ L →
      (φ t ∈ U ↔ φ (t + (m : ℝ)) ∈ U) := by
    intro t m
    induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro ht1 ht2
      push_cast at ht2 ⊢
      have hm1 : t + (m : ℝ) ≤ L := by linarith
      have h1 := ih ht1 hm1
      have h2 := hstep1 (t + (m : ℝ)) (by linarith) (by linarith)
      have heq : t + (m : ℝ) + 1 = t + ((m : ℝ) + 1) := by ring
      rw [heq] at h2
      exact h1.trans h2
  let z_fl : ℤ := ⌊t_out⌋
  let u_out : ℝ := t_out - (z_fl : ℝ)
  have hu0 : 0 ≤ u_out := sub_nonneg.mpr (Int.floor_le t_out)
  have hu1 : u_out < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t_out)
  have htout_bounds := abs_lt.mp htout_abs
  have hu_notU : φ u_out ∉ U := by
    rcases le_or_gt 0 z_fl with hz_nonneg | hz_neg
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hz_nonneg
      have hrel : u_out + (m : ℝ) = t_out := by
        dsimp only [u_out]; rw [hm]; push_cast; ring
      have hiff := hstep_nat u_out m (by linarith) (by linarith)
      rw [hrel] at hiff
      exact fun huU ↦ hz_notU (hiff.mp huU)
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -z_fl)
      have hrel : t_out + (m : ℝ) = u_out := by
        dsimp only [u_out]
        have hz_eq : (z_fl : ℝ) = -(m : ℝ) := by
          have h1 : z_fl = -(m : ℤ) := by omega
          rw [h1]; push_cast; rfl
        linarith
      have hiff := hstep_nat t_out m (by linarith) (by linarith)
      rw [hrel] at hiff
      exact fun huU ↦ hz_notU (hiff.mpr huU)
  have hφ0_U : φ 0 ∈ U := by simpa [φ] using hw_U
  have hu_pos : 0 < u_out := lt_of_le_of_ne hu0 fun h0 ↦ hu_notU (h0 ▸ hφ0_U)
  have hnat_inU : ∀ m : Fin (k + 1), ∃ j : Fin k, φ (m.1 : ℝ) ∈ C j := by
    intro m
    have hm_le : (m.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ m.2
    have hmU : φ (m.1 : ℝ) ∈ U := by
      have hiff := hstep_nat 0 m.1 (by linarith) (by linarith)
      simpa using hiff.mp hφ0_U
    rw [hU_eq] at hmU
    exact Set.mem_iUnion.mp hmU
  choose idx hidx using hnat_inU
  have hnot_inj : ¬ Function.Injective idx := by
    intro hinj
    have hcard := Fintype.card_le_of_injective idx hinj
    simp at hcard
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨m₁, m₂, hsame_idx, hne_m⟩
  let a_idx : Fin (k + 1) := min m₁ m₂
  let b_idx : Fin (k + 1) := max m₁ m₂
  have hab_lt : a_idx < b_idx := min_lt_max.mpr hne_m
  let j₀ : Fin k := idx m₁
  have ha_mem : φ (a_idx.1 : ℝ) ∈ C j₀ := by
    rcases min_choice m₁ m₂ with ha_eq | ha_eq
    · simpa [a_idx, ha_eq, j₀] using hidx m₁
    · simpa [a_idx, ha_eq, j₀, hsame_idx] using hidx m₂
  have hb_mem : φ (b_idx.1 : ℝ) ∈ C j₀ := by
    rcases max_choice m₁ m₂ with hb_eq | hb_eq
    · simpa [b_idx, hb_eq, j₀] using hidx m₁
    · simpa [b_idx, hb_eq, j₀, hsame_idx] using hidx m₂
  let a : ℝ := (a_idx.1 : ℝ)
  let b : ℝ := (b_idx.1 : ℝ)
  let q : ℝ := u_out + a
  have ha_lt_k : a_idx.1 < k := by
    have h1 : a_idx.1 < b_idx.1 := hab_lt
    have h2 : b_idx.1 ≤ k := Nat.le_of_lt_succ b_idx.2
    omega
  have hq_notU : φ q ∉ U := by
    have hak : a ≤ (k : ℝ) := by dsimp only [a]; exact_mod_cast le_of_lt ha_lt_k
    have hiff := hstep_nat u_out a_idx.1 (by linarith) (by linarith)
    exact fun hqU ↦ hu_notU (hiff.mpr hqU)
  have haq : a < q := by dsimp only [q]; linarith
  have hqb : q < b := by
    have hab1 : a + 1 ≤ b := by
      have h1 : a_idx.1 + 1 ≤ b_idx.1 := hab_lt
      dsimp only [a, b]
      exact_mod_cast h1
    dsimp only [q]
    linarith
  have hab : a < b := lt_trans haq hqb
  let θ : ℝ := (b - q) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have h1θ0 : 0 ≤ 1 - θ := by
    have hle : θ ≤ 1 := (div_le_one (by linarith : 0 < b - a)).mpr (by linarith)
    linarith
  have hcomb : θ • φ a + (1 - θ) • φ b = φ q := by
    ext i
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    dsimp only [θ]
    field_simp [hba]
    ring
  have hq_memC : φ q ∈ C j₀ := by
    rw [← hcomb]
    exact (hC j₀).convex ha_mem hb_mem hθ0 h1θ0 (by ring)
  apply hq_notU
  rw [hU_eq]
  exact Set.mem_iUnion.mpr ⟨j₀, hq_memC⟩

/-- Equivalence `(1) ↔ (2)` of Lemma 4.9 (`\label{le:equivalence-to-singularity}`) whenever $X$
locally coincides around $x$ with a finite union of homogeneous rational cones at the origin. -/
theorem isSingularPoint_iff_isUniformSmallShiftSingular_of_localOriginConeUnion {n : ℕ}
    {X : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hloc : ∃ (U : Set (Fin n → ℝ)) (r₀ : ℝ),
      IsOriginConeUnion U ∧ 0 < r₀ ∧ ∀ t : Fin n → ℝ, ‖t‖ < r₀ → (x + t ∈ X ↔ t ∈ U)) :
    IsSingularPoint X x ↔ IsUniformSmallShiftSingular X x := by
  refine ⟨fun hsing ↦ ?_, IsUniformSmallShiftSingular.isSingularPoint⟩
  rcases hloc with ⟨U, r₀, hU, hr₀, hEq⟩
  have hsingU : IsSingularPoint U 0 :=
    (isSingularPoint_iff_isSingularPoint_zero_of_local_eq hr₀ hEq).mp hsing
  have hshiftU := isUniformSmallShiftSingular_zero_of_isOriginConeUnion hU hsingU
  rw [isUniformSmallShiftSingular_iff] at hshiftU ⊢
  intro r hr
  let r' : ℝ := min r r₀
  have hr' : 0 < r' := lt_min hr hr₀
  rcases hshiftU r' hr' with ⟨s, hs, hU_sep⟩
  refine ⟨s, hs, fun v hv_ne hv_lt ↦ ?_⟩
  rcases hU_sep v hv_ne hv_lt with ⟨y₀, hy₀, z₀, hz₀, rfl, hsep₀⟩
  rw [Metric.mem_ball, dist_zero_right] at hy₀ hz₀
  refine ⟨x + (z₀ + v), ?_, x + z₀, ?_, by abel, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hy₀ (min_le_left _ _)
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hz₀ (min_le_left _ _)
  · rw [hEq (z₀ + v) (lt_of_lt_of_le hy₀ (min_le_right _ _)),
      hEq z₀ (lt_of_lt_of_le hz₀ (min_le_right _ _))]
    exact hsep₀

/-- Lemma 4.9 (`\label{le:equivalence-to-singularity}` for $\langle \mathbb{R}, +, <, 1 \rangle$):
for every $\langle \mathbb{R}, +, <, 1 \rangle$-definable relation $X \subseteq \mathbb{R}^n$ and
every $x \in \mathbb{R}^n$, $x$ is $X$-singular if and only if
`IsUniformSmallShiftSingular X x` holds. -/
theorem IsSmallDefinable.isSingularPoint_iff_isUniformSmallShiftSingular {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsSmallDefinable X) (x : Fin n → ℝ) :
    IsSingularPoint X x ↔ IsUniformSmallShiftSingular X x := by
  rcases hX.exists_finite_localNeighborhoods with ⟨m, Θ, hΘ, hloc⟩
  rcases hloc x with ⟨j, r₀, hr₀, hj⟩
  exact isSingularPoint_iff_isUniformSmallShiftSingular_of_localOriginConeUnion
    ⟨Θ j, r₀, hΘ j, hr₀, fun t ht ↦ (hj t ht).symm⟩

/-! ### Counterexample on $\mathbb{Q} \subseteq \mathbb{R}^1$ Without Definability -/

/-- The unary relation $\mathbb{Q} \subseteq \mathbb{R}^1$ of rational points in $\mathbb{R}$
(`\label{le:equivalence-to-singularity}`, remark). -/
def ratRealSet : Set (Fin 1 → ℝ) :=
  {x | ∃ q : ℚ, x 0 = (q : ℝ)}

lemma ratRealSet_def :
    ratRealSet = {x : Fin 1 → ℝ | ∃ q : ℚ, x 0 = (q : ℝ)} := by rfl

@[simp, grind =]
lemma mem_ratRealSet_iff {x : Fin 1 → ℝ} :
    x ∈ ratRealSet ↔ ∃ q : ℚ, x 0 = (q : ℝ) := by rfl

/-- Every point $x \in \mathbb{R}^1$ is `ratRealSet`-singular
(`\label{le:equivalence-to-singularity}`, remark). -/
theorem isSingularPoint_ratRealSet (x : Fin 1 → ℝ) :
    IsSingularPoint ratRealSet x := by
  rw [isSingularPoint_iff, Submodule.eq_bot_iff]
  intro v hv
  by_contra hv_ne
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne (by ext i; rw [Subsingleton.elim i 0, h0]; rfl)
  rcases isStratumAt_iff.mp (mem_strataSubspace_iff.mp hv) with ⟨r, hr, hsat⟩
  have hlt_interval : x 0 - r / 2 < x 0 + r / 2 := by linarith
  rcases exists_rat_btwn hlt_interval with ⟨q₀, hq₀_lo, hq₀_hi⟩
  rcases exists_irrational_btwn hlt_interval with ⟨ξ, hξ_irr, hξ_lo, hξ_hi⟩
  let y : Fin 1 → ℝ := fun _ ↦ (q₀ : ℝ)
  let z : Fin 1 → ℝ := fun _ ↦ ξ
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i; rw [Subsingleton.elim i 0, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hz_ball : z ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i; rw [Subsingleton.elim i 0, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hz_hull : z ∈ lineHull v (ratRealSet ∩ Metric.ball x r) := by
    refine mem_lineHull_iff.mpr ⟨y, ⟨⟨q₀, rfl⟩, hy_ball⟩, (ξ - (q₀ : ℝ)) / v 0, ?_⟩
    ext i
    rw [Subsingleton.elim i 0]
    simp [y, z, div_mul_cancel₀ _ hv0]
  rcases mem_ratRealSet_iff.mp (hsat ⟨hz_ball, hz_hull⟩) with ⟨q, hq⟩
  exact hξ_irr.ne_rat q hq

/-- Condition (2) of Lemma 4.9 (`IsUniformSmallShiftSingular`) fails at every point
$x \in \mathbb{R}^1$ for $\mathbb{Q}$ (`ratRealSet`), showing that definability cannot be dropped
in Lemma 4.9 (`\label{le:equivalence-to-singularity}`, remark). -/
theorem not_isUniformSmallShiftSingular_ratRealSet (x : Fin 1 → ℝ) :
    ¬ IsUniformSmallShiftSingular ratRealSet x := by
  intro h
  rcases isUniformSmallShiftSingular_iff.mp h 1 zero_lt_one with ⟨s, hs, hshift⟩
  rcases exists_rat_btwn hs with ⟨q, hq_pos, hq_lt⟩
  let v : Fin 1 → ℝ := fun _ ↦ (q : ℝ)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : v 0 = 0 := congrFun hv0 0
    dsimp [v] at h0
    linarith
  have hv_lt : ‖v‖ < s := by
    rw [pi_norm_lt_iff hs]
    intro i
    dsimp only [v]
    rw [Real.norm_eq_abs, abs_of_pos hq_pos]
    exact hq_lt
  rcases hshift v hv_ne hv_lt with ⟨y, _, z, _, rfl, hsep⟩
  have hiff : z + v ∈ ratRealSet ↔ z ∈ ratRealSet := by
    simp only [mem_ratRealSet_iff, Pi.add_apply, v]
    constructor
    · rintro ⟨qy, hqy⟩
      exact ⟨qy - q, by push_cast; linarith⟩
    · rintro ⟨qz, hqz⟩
      exact ⟨qz + q, by push_cast; linarith⟩
  tauto

end Papers.arxiv_2002_04282
