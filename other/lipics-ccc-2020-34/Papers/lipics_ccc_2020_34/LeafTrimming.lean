module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", lipics-ccc-2020-34, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2020.34. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2020_34.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Papers.lipics_ccc_2020_34.DiophantineFarkas
import Papers.lipics_ccc_2020_34.CGLifting
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Leaf Trimming by Chvátal-Gomory Cuts

Formalization of Algorithm 2 (`GenerateCGCuts`) and Theorem 27 from Section 3.2 of Daniel Dadush
and Samarth Tiwari, "On the Complexity of Branching Proofs" (LIPIcs CCC 2020).

## Main definitions

- `hyperplaneAffine`: A hyperplane `{x : a ⬝ᵥ x = b}` in `ℝⁿ` as an `AffineSubspace ℝ (Fin n → ℝ)`.

## Main results

- `finrank_inf_hyperplaneAffine_lt`: Intersecting a nonempty affine subspace `V` with a hyperplane
  not containing `V` strictly decreases the dimension whenever the intersection is nonempty.
- `exists_cgCutPairs_of_substitutionSeqs`: Paired-cut form of Theorem 27 (Algorithm 2): given valid
  substitution sequences for an infeasible system `K ∩ {Ax ≤ b} = ∅`, there exist at most `n + 1`
  pairs `(a_{j, p}, -a_{j, p})` whose CG cuts empty `K ∩ {A'x ≤ b'}`.
- `exists_cgCutList_of_substitutionSeqs`: Theorem 27 in flat CG-cut list form with at most
  `2 * (n + 1)` cuts.
-/

namespace Papers.lipics_ccc_2020_34

open Optimization Matrix

public section

/-! ### Affine Hyperplanes and Dimension Drop -/

/-- A hyperplane `{x ∈ ℝⁿ | a ⬝ᵥ x = b}` as an affine subspace of `Fin n → ℝ`. -/
def hyperplaneAffine {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : AffineSubspace ℝ (Fin n → ℝ) where
  carrier := hyperplane a b
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change a ⬝ᵥ (c • (p₁ - p₂) + p₃) = b
    have h₁ : a ⬝ᵥ p₁ = b := hp₁
    have h₂ : a ⬝ᵥ p₂ = b := hp₂
    have h₃ : a ⬝ᵥ p₃ = b := hp₃
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul, h₁, h₂, h₃]
    ring

@[simp]
theorem mem_hyperplaneAffine_iff {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {x : Fin n → ℝ} :
    x ∈ hyperplaneAffine a b ↔ a ⬝ᵥ x = b := by
  change x ∈ hyperplane a b ↔ a ⬝ᵥ x = b
  exact mem_hyperplane_iff

theorem coe_hyperplaneAffine {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    ((hyperplaneAffine a b : AffineSubspace ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)) =
      hyperplane a b := by
  ext x
  simp

/-- Intersecting an affine subspace `V` with a hyperplane not containing `V` strictly lowers its
direction dimension whenever the intersection is nonempty. -/
theorem finrank_inf_hyperplaneAffine_lt {n : ℕ}
    (V : AffineSubspace ℝ (Fin n → ℝ)) (a : Fin n → ℝ) (b : ℝ)
    (hnot : ¬ ((V : Set (Fin n → ℝ)) ⊆ hyperplane a b))
    (hne : ((V ⊓ hyperplaneAffine a b : AffineSubspace ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)).Nonempty) :
    Module.finrank ℝ (V ⊓ hyperplaneAffine a b).direction < Module.finrank ℝ V.direction := by
  have hnot' : ∃ y ∈ (V : Set (Fin n → ℝ)), y ∉ hyperplane a b := by
    by_contra h
    push Not at h
    exact hnot h
  obtain ⟨y, hyV, hy_not⟩ := hnot'
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀V : x₀ ∈ V := hx₀.1
  have hx₀H : x₀ ∈ hyperplaneAffine a b := hx₀.2
  have hle : (V ⊓ hyperplaneAffine a b).direction ≤ V.direction :=
    AffineSubspace.direction_le inf_le_left
  have hlt : (V ⊓ hyperplaneAffine a b).direction < V.direction := by
    refine lt_of_le_of_ne hle fun heq ↦ hy_not ?_
    have hvV : y -ᵥ x₀ ∈ V.direction := AffineSubspace.vsub_mem_direction hyV hx₀V
    have hvInf : y -ᵥ x₀ ∈ (V ⊓ hyperplaneAffine a b).direction := heq.symm ▸ hvV
    have hvH : y -ᵥ x₀ ∈ (hyperplaneAffine a b).direction :=
      AffineSubspace.direction_le inf_le_right hvInf
    have hyH : (y -ᵥ x₀) +ᵥ x₀ ∈ hyperplaneAffine a b :=
      AffineSubspace.vadd_mem_of_mem_direction hvH hx₀H
    rw [vsub_vadd] at hyH
    exact mem_hyperplaneAffine_iff.mp hyH
  exact Submodule.finrank_lt_finrank_of_lt hlt

/-! ### Maximal Prefix Index and Algorithm 2 Step Helpers -/

/-- Predicate asserting that every hyperplane before index `p` in `seq` contains `V`. -/
private def IsPrefixOn {n : ℕ} (V : AffineSubspace ℝ (Fin n → ℝ))
    (seq : SubstitutionSeq n) (p : Fin seq.k) : Prop :=
  ∀ i : Fin seq.k, i.1 < p.1 →
    (V : Set (Fin n → ℝ)) ⊆ hyperplane (intVec (seq.aSeq i)) (seq.bSeq i : ℝ)

private lemma isPrefixOn_zero {n : ℕ} (V : AffineSubspace ℝ (Fin n → ℝ))
    (seq : SubstitutionSeq n) (hk : 0 < seq.k) :
    IsPrefixOn V seq ⟨0, hk⟩ := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- Largest index `p : Fin seq.k` whose strict prefix of equalities in `seq` all hold on `V`. -/
private noncomputable def maxPrefixIdx {n : ℕ} (V : AffineSubspace ℝ (Fin n → ℝ))
    (seq : SubstitutionSeq n) (hk : 0 < seq.k) : Fin seq.k := by
  classical
  let S : Finset (Fin seq.k) := Finset.univ.filter fun p ↦ IsPrefixOn V seq p
  have hSne : S.Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPrefixOn_zero V seq hk⟩⟩
  exact S.max' hSne

private lemma maxPrefixIdx_isPrefixOn {n : ℕ} (V : AffineSubspace ℝ (Fin n → ℝ))
    (seq : SubstitutionSeq n) (hk : 0 < seq.k) :
    IsPrefixOn V seq (maxPrefixIdx V seq hk) := by
  classical
  unfold maxPrefixIdx
  exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).2

private lemma maxPrefixIdx_not_subset {n : ℕ} (V : AffineSubspace ℝ (Fin n → ℝ))
    (seq : SubstitutionSeq n) (hk : 0 < seq.k)
    (hlt : (maxPrefixIdx V seq hk).1 + 1 < seq.k) :
    ¬ ((V : Set (Fin n → ℝ)) ⊆
      hyperplane (intVec (seq.aSeq (maxPrefixIdx V seq hk)))
        (seq.bSeq (maxPrefixIdx V seq hk) : ℝ)) := by
  classical
  intro hsub
  set p := maxPrefixIdx V seq hk
  have hp_pref : IsPrefixOn V seq p := maxPrefixIdx_isPrefixOn V seq hk
  let p' : Fin seq.k := ⟨p.1 + 1, hlt⟩
  have hp'_pref : IsPrefixOn V seq p' := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt' | heq
    · exact hp_pref i hlt'
    · have hi_eq : i = p := Fin.ext heq
      rw [hi_eq]
      exact hsub
  have hp'_mem : p' ∈ Finset.univ.filter fun q ↦ IsPrefixOn V seq q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ p', hp'_pref⟩
  have hle : p' ≤ p := by
    change p' ≤ maxPrefixIdx V seq hk
    unfold maxPrefixIdx
    exact Finset.le_max' _ p' hp'_mem
  have : p.1 + 1 ≤ p.1 := hle
  omega

private lemma maxPrefixIdx_lt_of_gamma_pos {n R N M : ℕ} {a : Fin n → ℤ} {b : ℤ}
    {seq : SubstitutionSeq n} (hseq : IsValidSubstitutionSeq a b R N M seq)
    (V : AffineSubspace ℝ (Fin n → ℝ)) (hk : 0 < seq.k)
    (hpos : 0 < seq.gamma (maxPrefixIdx V seq hk)) :
    (maxPrefixIdx V seq hk).1 + 1 < seq.k := by
  set p := maxPrefixIdx V seq hk
  by_contra hge
  have hp_last : p = ⟨seq.k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
    apply Fin.ext
    dsimp only
    omega
  have hzero : seq.gamma p = 0 := by
    rw [hp_last]
    exact (isValidSubstitutionSeq_iff.mp hseq).2.2.2.2.2.2.2.1 hk
  linarith

private lemma mulVec_map_intCast_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (x : Fin n → ℝ) (j : Fin m) :
    ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) j = intVec (A j) ⬝ᵥ x := by
  simp only [mulVec, dotProduct, Matrix.map_apply, intVec_apply]

/-- Invariant (iii): every point of `K ∩ P' ∩ V` lies in the perturbed polyhedron
`A x ≤ b + ε`, where `ε j = (s j).gamma (maxPrefixIdx V (s j))`. -/
private lemma subset_perturbed_of_sub_V {m n R N M : ℕ}
    {K : Set (Fin n → ℝ)} (hKR : K ⊆ l1Ball (R : ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (s : Fin m → SubstitutionSeq n)
    (hs : ∀ j : Fin m, IsValidSubstitutionSeq (A j) (b j) R N M (s j))
    (V : AffineSubspace ℝ (Fin n → ℝ))
    (hk : ∀ j : Fin m, 0 < (s j).k)
    {Q : Set (Fin n → ℝ)}
    (hQP' : Q ⊆ K ∩ (Matrix.of (fun j ↦ (s j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun j ↦ ((s j).b' : ℝ)))
    (hQV : Q ⊆ (V : Set (Fin n → ℝ))) :
    Q ⊆ K ∩ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (intVec b + fun j ↦ (s j).gamma (maxPrefixIdx V (s j) (hk j))) := by
  intro x hxQ
  obtain ⟨hxK, hxP'⟩ := hQP' hxQ
  refine ⟨hxK, fun j ↦ ?_⟩
  rw [mulVec_map_intCast_apply, Pi.add_apply, intVec_apply]
  have hpart3 := (isValidSubstitutionSeq_iff.mp (hs j)).2.2.2.2.2.2.2.2.2.1
  have hxa' : intVec (s j).a' ⬝ᵥ x ≤ ((s j).b' : ℝ) := by
    have hxj : (((Matrix.of (fun j ↦ (s j).a')).map (Int.cast : ℤ → ℝ)) *ᵥ x) j ≤ ((s j).b' : ℝ) :=
      hxP' j
    rw [mulVec_map_intCast_apply] at hxj
    exact hxj
  have hxpref : ∀ i : Fin (s j).k, i.1 < (maxPrefixIdx V (s j) (hk j)).1 →
      intVec ((s j).aSeq i) ⬝ᵥ x = ((s j).bSeq i : ℝ) := fun i hi ↦
    maxPrefixIdx_isPrefixOn V (s j) (hk j) i hi (hQV hxQ)
  exact hpart3 (maxPrefixIdx V (s j) (hk j)) x (hKR hxK) hxa' hxpref

/-- First CG cut in an iteration of Algorithm 2: applying `a_{j*, p*}` enforces
`a_{j*, p*} ⬝ᵥ x ≤ b_{j*, p*}`. -/
private lemma cgCut_first_le {m n R N M : ℕ}
    {K : Set (Fin n → ℝ)} (hKR : K ⊆ l1Ball (R : ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (s : Fin m → SubstitutionSeq n)
    (hs : ∀ j : Fin m, IsValidSubstitutionSeq (A j) (b j) R N M (s j))
    (V : AffineSubspace ℝ (Fin n → ℝ))
    (hk : ∀ j : Fin m, 0 < (s j).k)
    {Q : Set (Fin n → ℝ)} (hQc : IsCompact Q)
    (hQP' : Q ⊆ K ∩ (Matrix.of (fun j ↦ (s j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun j ↦ ((s j).b' : ℝ)))
    (hQV : Q ⊆ (V : Set (Fin n → ℝ)))
    (jStar : Fin m)
    (hp_lt : (maxPrefixIdx V (s jStar) (hk jStar)).1 + 1 < (s jStar).k) :
    let pStar := maxPrefixIdx V (s jStar) (hk jStar)
    cgCut Q ((s jStar).aSeq pStar) ⊆
      halfspace (intVec ((s jStar).aSeq pStar)) ((s jStar).bSeq pStar : ℝ) := by
  intro pStar x hx
  have hQne : Q.Nonempty := ⟨x, cgCut_subset Q _ hx⟩
  rw [cgCut_def, cgHalfspace_of_nonempty hQne] at hx
  have hx_le : intVec ((s jStar).aSeq pStar) ⬝ᵥ x ≤
      (⌊supportFun Q (intVec ((s jStar).aSeq pStar))⌋ : ℝ) := hx.2
  obtain ⟨y, hyQ, hyeq⟩ :=
    exists_mem_dotProduct_eq_supportFun hQne hQc (intVec ((s jStar).aSeq pStar))
  obtain ⟨hyK, hyP'⟩ := hQP' hyQ
  have hya' : intVec (s jStar).a' ⬝ᵥ y ≤ ((s jStar).b' : ℝ) := by
    have hyj : (((Matrix.of (fun j ↦ (s j).a')).map (Int.cast : ℤ → ℝ)) *ᵥ y) jStar ≤
        ((s jStar).b' : ℝ) := hyP' jStar
    rw [mulVec_map_intCast_apply] at hyj
    exact hyj
  have hypref : ∀ i : Fin (s jStar).k, i.1 < pStar.1 →
      intVec ((s jStar).aSeq i) ⬝ᵥ y = ((s jStar).bSeq i : ℝ) := fun i hi ↦
    maxPrefixIdx_isPrefixOn V (s jStar) (hk jStar) i hi (hQV hyQ)
  have hpart2 := (isValidSubstitutionSeq_iff.mp (hs jStar)).2.2.2.2.2.2.2.2.1
  have hlt : supportFun Q (intVec ((s jStar).aSeq pStar)) < ((s jStar).bSeq pStar : ℝ) + 1 := by
    rw [← hyeq]
    exact hpart2 pStar hp_lt y (hKR hyK) hya' hypref
  have hfl_lt : ⌊supportFun Q (intVec ((s jStar).aSeq pStar))⌋ < (s jStar).bSeq pStar + 1 := by
    rw [Int.floor_lt]
    push_cast
    exact hlt
  have hfl_le : (⌊supportFun Q (intVec ((s jStar).aSeq pStar))⌋ : ℝ) ≤
      ((s jStar).bSeq pStar : ℝ) := by
    exact_mod_cast Int.le_of_lt_add_one hfl_lt
  exact le_trans hx_le hfl_le

/-- Second CG cut in an iteration of Algorithm 2: applying `-a_{j*, p*}` after `a_{j*, p*}` enforces
`b_{j*, p*} ≤ a_{j*, p*} ⬝ᵥ x`, pinning the set into the hyperplane `a_{j*, p*} ⬝ᵥ x =
  b_{j*, p*}`. -/
private lemma cgCut_second_ge {m n R N M : ℕ}
    {K : Set (Fin n → ℝ)} (hKR : K ⊆ l1Ball (R : ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (s : Fin m → SubstitutionSeq n)
    (hs : ∀ j : Fin m, IsValidSubstitutionSeq (A j) (b j) R N M (s j))
    (V : AffineSubspace ℝ (Fin n → ℝ))
    (hk : ∀ j : Fin m, 0 < (s j).k)
    {Q : Set (Fin n → ℝ)} (hQc : IsCompact Q)
    (hQP' : Q ⊆ K ∩ (Matrix.of (fun j ↦ (s j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun j ↦ ((s j).b' : ℝ)))
    (hQV : Q ⊆ (V : Set (Fin n → ℝ)))
    (jStar : Fin m)
    (hp_lt : (maxPrefixIdx V (s jStar) (hk jStar)).1 + 1 < (s jStar).k)
    (hPertEmpty :
      let eps : Fin m → ℝ := fun j ↦ (s j).gamma (maxPrefixIdx V (s j) (hk j))
      K ∩ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (intVec b + eps - ((n + 1 : ℝ) * eps jStar) • Pi.single jStar 1) = ∅) :
    let pStar := maxPrefixIdx V (s jStar) (hk jStar)
    cgCut (cgCut Q ((s jStar).aSeq pStar)) (-((s jStar).aSeq pStar)) ⊆
      {x | ((s jStar).bSeq pStar : ℝ) ≤ intVec ((s jStar).aSeq pStar) ⬝ᵥ x} := by
  intro pStar x hx
  set aStar := (s jStar).aSeq pStar
  set bStar := (s jStar).bSeq pStar
  set Q₁ := cgCut Q aStar
  have hQ₁c : IsCompact Q₁ := isCompact_cgCut hQc aStar
  have hQ₁ne : Q₁.Nonempty := ⟨x, cgCut_subset Q₁ (-aStar) hx⟩
  rw [cgCut_def, cgHalfspace_of_nonempty hQ₁ne] at hx
  have hx_le : intVec (-aStar) ⬝ᵥ x ≤ (⌊supportFun Q₁ (intVec (-aStar))⌋ : ℝ) := hx.2
  obtain ⟨y, hyQ₁, hyeq⟩ := exists_mem_dotProduct_eq_supportFun hQ₁ne hQ₁c (intVec (-aStar))
  have hyQ : y ∈ Q := cgCut_subset Q aStar hyQ₁
  have hyPert := subset_perturbed_of_sub_V hKR A b s hs V hk hQP' hQV hyQ
  set eps : Fin m → ℝ := fun j ↦ (s j).gamma (maxPrefixIdx V (s j) (hk j))
  have hgt : (bStar : ℝ) - 1 < intVec aStar ⬝ᵥ y := by
    by_contra hle
    push Not at hle
    have hypref : ∀ i : Fin (s jStar).k, i.1 < pStar.1 →
        intVec ((s jStar).aSeq i) ⬝ᵥ y = ((s jStar).bSeq i : ℝ) := fun i hi ↦
      maxPrefixIdx_isPrefixOn V (s jStar) (hk jStar) i hi (hQV hyQ)
    have hpart4 := (isValidSubstitutionSeq_iff.mp (hs jStar)).2.2.2.2.2.2.2.2.2.2
    have hyjStar : intVec (A jStar) ⬝ᵥ y ≤ (b jStar : ℝ) - (n : ℝ) * eps jStar :=
      hpart4 pStar hp_lt y (hKR hyPert.1) hle hypref
    have hy_in : y ∈ K ∩ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (intVec b + eps - ((n + 1 : ℝ) * eps jStar) • Pi.single jStar 1) := by
      refine ⟨hyPert.1, fun j ↦ ?_⟩
      by_cases hj : j = jStar
      · subst hj
        rw [mulVec_map_intCast_apply]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one, intVec_apply]
        linarith
      · have hyj := hyPert.2 j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj,
          smul_eq_mul, mul_zero, sub_zero]
        exact hyj
    rw [hPertEmpty] at hy_in
    exact hy_in
  have hlt : supportFun Q₁ (intVec (-aStar)) < (-bStar : ℝ) + 1 := by
    rw [← hyeq, intVec_neg, neg_dotProduct]
    linarith
  have hfl_lt : ⌊supportFun Q₁ (intVec (-aStar))⌋ < -bStar + 1 := by
    rw [Int.floor_lt]
    push_cast
    exact hlt
  have hfl_le : (⌊supportFun Q₁ (intVec (-aStar))⌋ : ℝ) ≤ ((-bStar : ℤ) : ℝ) := by
    exact_mod_cast Int.le_of_lt_add_one hfl_lt
  rw [intVec_neg, neg_dotProduct] at hx_le
  rw [intVec_neg] at hfl_le
  push_cast at hfl_le
  change (bStar : ℝ) ≤ intVec aStar ⬝ᵥ x
  linarith

/-- One full iteration of Algorithm 2: appending `[aStar, -aStar]` maps `Q` into
`V ⊓ hyperplaneAffine (intVec aStar) bStar`. -/
private lemma cgCut_pair_subset_inf {m n R N M : ℕ}
    {K : Set (Fin n → ℝ)} (hKR : K ⊆ l1Ball (R : ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (s : Fin m → SubstitutionSeq n)
    (hs : ∀ j : Fin m, IsValidSubstitutionSeq (A j) (b j) R N M (s j))
    (V : AffineSubspace ℝ (Fin n → ℝ))
    (hk : ∀ j : Fin m, 0 < (s j).k)
    {Q : Set (Fin n → ℝ)} (hQc : IsCompact Q)
    (hQP' : Q ⊆ K ∩ (Matrix.of (fun j ↦ (s j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun j ↦ ((s j).b' : ℝ)))
    (hQV : Q ⊆ (V : Set (Fin n → ℝ)))
    (jStar : Fin m)
    (hp_lt : (maxPrefixIdx V (s jStar) (hk jStar)).1 + 1 < (s jStar).k)
    (hPertEmpty :
      let eps : Fin m → ℝ := fun j ↦ (s j).gamma (maxPrefixIdx V (s j) (hk j))
      K ∩ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (intVec b + eps - ((n + 1 : ℝ) * eps jStar) • Pi.single jStar 1) = ∅) :
    let pStar := maxPrefixIdx V (s jStar) (hk jStar)
    cgCutList Q [(s jStar).aSeq pStar, -((s jStar).aSeq pStar)] ⊆
      ((V ⊓ hyperplaneAffine (intVec ((s jStar).aSeq pStar))
        ((s jStar).bSeq pStar : ℝ) : AffineSubspace ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
  intro pStar x hx
  rw [cgCutList_cons, cgCutList_cons, cgCutList_nil] at hx
  have hx₁ : x ∈ cgCut Q ((s jStar).aSeq pStar) := cgCut_subset _ _ hx
  have hxQ : x ∈ Q := cgCut_subset _ _ hx₁
  have hle : intVec ((s jStar).aSeq pStar) ⬝ᵥ x ≤ ((s jStar).bSeq pStar : ℝ) :=
    cgCut_first_le hKR A b s hs V hk hQc hQP' hQV jStar hp_lt hx₁
  have hge : ((s jStar).bSeq pStar : ℝ) ≤ intVec ((s jStar).aSeq pStar) ⬝ᵥ x :=
    cgCut_second_ge hKR A b s hs V hk hQc hQP' hQV jStar hp_lt hPertEmpty hx
  exact ⟨hQV hxQ, mem_hyperplaneAffine_iff.mpr (le_antisymm hle hge)⟩

/-- Convert a list of `(j, p)` pairs from substitution sequences into the paired CG-cut list
`(a_{j₁, p₁}, -a_{j₁, p₁}, …, a_{jₗ, pₗ}, -a_{jₗ, pₗ})`. -/
private def expandCutPairs {m n : ℕ} (s : Fin m → SubstitutionSeq n)
    (pairs : List (Σ j : Fin m, Fin (s j).k)) : List (Fin n → ℤ) :=
  pairs.flatMap fun jp ↦ [(s jp.1).aSeq jp.2, -((s jp.1).aSeq jp.2)]

private lemma length_expandCutPairs {m n : ℕ} (s : Fin m → SubstitutionSeq n)
    (pairs : List (Σ j : Fin m, Fin (s j).k)) :
    (expandCutPairs s pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons jp rest ih =>
    simp only [expandCutPairs, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- Loop invariant for Algorithm 2 proved by induction on the step bound `d`. -/
private lemma leafTrimming_invariant {m n R N M : ℕ}
    {K : Set (Fin n → ℝ)} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (hKR : K ⊆ l1Ball (R : ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hEmpty : K ∩ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b) = ∅)
    (s : Fin m → SubstitutionSeq n)
    (hs : ∀ j : Fin m, IsValidSubstitutionSeq (A j) (b j) R N M (s j)) :
    let P' : Set (Fin n → ℝ) :=
      K ∩ (Matrix.of (fun j ↦ (s j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun j ↦ ((s j).b' : ℝ))
    ∀ d : ℕ,
      ∃ (pairs : List (Σ j : Fin m, Fin (s j).k)) (V : AffineSubspace ℝ (Fin n → ℝ)),
        pairs.length ≤ d ∧
        (∀ jp ∈ pairs, jp.2.1 + 1 < (s jp.1).k) ∧
        cgCutList P' (expandCutPairs s pairs) ⊆ (V : Set (Fin n → ℝ)) ∧
        (cgCutList P' (expandCutPairs s pairs) = ∅ ∨
          ((V : Set (Fin n → ℝ)).Nonempty ∧ Module.finrank ℝ V.direction + d ≤ n)) := by
  intro P' d
  have hk : ∀ j : Fin m, 0 < (s j).k := fun j ↦
    Nat.lt_of_lt_of_le Nat.zero_lt_one (isValidSubstitutionSeq_iff.mp (hs j)).1
  have hP'c : IsCompact P' :=
    hKc.inter_right (Matrix.isClosed_halfspacePolyhedron _ _)
  induction d with
  | zero =>
    refine ⟨[], ⊤, le_rfl, by simp, Set.subset_univ _, Or.inr ?_⟩
    refine ⟨⟨0, trivial⟩, ?_⟩
    have hdir : (⊤ : AffineSubspace ℝ (Fin n → ℝ)).direction = ⊤ :=
      AffineSubspace.direction_top ℝ _ _
    rw [hdir, finrank_top, Module.finrank_fin_fun, Nat.add_zero]
  | succ d ih =>
    obtain ⟨pairs, V, hlen, hvalid, hsubV, hcase⟩ := ih
    set L := expandCutPairs s pairs
    set Q := cgCutList P' L
    rcases hcase with hQempty | ⟨_, hdim⟩
    · exact ⟨pairs, V, Nat.le_succ_of_le hlen, hvalid, hsubV, Or.inl hQempty⟩
    · set eps : Fin m → ℝ := fun j ↦ (s j).gamma (maxPrefixIdx V (s j) (hk j))
      have hQP' : Q ⊆ P' := cgCutList_subset P' L
      have hQpert : Q ⊆ K ∩ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b + eps) :=
        subset_perturbed_of_sub_V hKR A b s hs V hk hQP' hsubV
      rcases genFarkas_perturbed_empty hKc hKconv (A.map (Int.cast : ℤ → ℝ)) (intVec b) eps hEmpty
        with hPertEmpty | ⟨jStar, heps_pos, hTightEmpty⟩
      · have hQempty : Q = ∅ := Set.eq_empty_of_subset_empty (hPertEmpty ▸ hQpert)
        exact ⟨pairs, V, Nat.le_succ_of_le hlen, hvalid, hsubV, Or.inl hQempty⟩
      · set pStar := maxPrefixIdx V (s jStar) (hk jStar)
        have hp_lt : pStar.1 + 1 < (s jStar).k :=
          maxPrefixIdx_lt_of_gamma_pos (hs jStar) V (hk jStar) heps_pos
        have hnot_sub : ¬ ((V : Set (Fin n → ℝ)) ⊆
            hyperplane (intVec ((s jStar).aSeq pStar)) ((s jStar).bSeq pStar : ℝ)) :=
          maxPrefixIdx_not_subset V (s jStar) (hk jStar) hp_lt
        let pairs' : List (Σ j : Fin m, Fin (s j).k) := pairs ++ [⟨jStar, pStar⟩]
        let V' : AffineSubspace ℝ (Fin n → ℝ) :=
          V ⊓ hyperplaneAffine (intVec ((s jStar).aSeq pStar)) ((s jStar).bSeq pStar : ℝ)
        have hexpand : expandCutPairs s pairs' =
            L ++ [(s jStar).aSeq pStar, -((s jStar).aSeq pStar)] := by
          simp [pairs', L, expandCutPairs]
        have hQc : IsCompact Q := isCompact_cgCutList hP'c L
        have hsubV' : cgCutList P' (expandCutPairs s pairs') ⊆ (V' : Set (Fin n → ℝ)) := by
          rw [hexpand, cgCutList_append]
          exact cgCut_pair_subset_inf hKR A b s hs V hk hQc hQP' hsubV jStar hp_lt hTightEmpty
        have hlen' : pairs'.length ≤ d + 1 := by
          simp only [pairs', List.length_append, List.length_singleton]
          omega
        have hvalid' : ∀ jp ∈ pairs', jp.2.1 + 1 < (s jp.1).k := by
          intro jp hjp
          simp only [pairs', List.mem_append, List.mem_singleton] at hjp
          rcases hjp with hjp | rfl
          · exact hvalid jp hjp
          · exact hp_lt
        by_cases hV'ne : (V' : Set (Fin n → ℝ)).Nonempty
        · have hlt_dim : Module.finrank ℝ V'.direction < Module.finrank ℝ V.direction :=
            finrank_inf_hyperplaneAffine_lt V (intVec ((s jStar).aSeq pStar))
              ((s jStar).bSeq pStar : ℝ) hnot_sub hV'ne
          exact ⟨pairs', V', hlen', hvalid', hsubV', Or.inr ⟨hV'ne, by omega⟩⟩
        · have hV'empty : (V' : Set (Fin n → ℝ)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hV'ne
          have hQ'empty : cgCutList P' (expandCutPairs s pairs') = ∅ :=
            Set.eq_empty_of_subset_empty (hV'empty ▸ hsubV')
          exact ⟨pairs', V', hlen', hvalid', hsubV', Or.inl hQ'empty⟩

/-! ### Theorem 27: Leaf Trimming via Substitution Sequences -/

/-- **Theorem 27 (paired-cut form)**: Given a compact convex set `K ⊆ l1Ball R`, an infeasible
integer system `K ∩ {Ax ≤ b} = ∅`, and a valid substitution sequence `s j` for each row `j`,
there exist at most `n + 1` pairs `(j, p)` with `p + 1 < (s j).k` such that applying the paired
CG cuts `(a_{j, p}, -a_{j, p})` to `K ∩ {A'x ≤ b'}` yields the empty set. -/
theorem exists_cgCutPairs_of_substitutionSeqs {m n R N M : ℕ}
    {K : Set (Fin n → ℝ)} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (hKR : K ⊆ l1Ball (R : ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hEmpty : K ∩ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b) = ∅)
    (s : Fin m → SubstitutionSeq n)
    (hs : ∀ j : Fin m, IsValidSubstitutionSeq (A j) (b j) R N M (s j)) :
    ∃ pairs : List (Σ j : Fin m, Fin (s j).k),
      pairs.length ≤ n + 1 ∧
      (∀ jp ∈ pairs, jp.2.1 + 1 < (s jp.1).k) ∧
      cgCutList (K ∩ (Matrix.of (fun j ↦ (s j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun j ↦ ((s j).b' : ℝ)))
        (pairs.flatMap fun jp ↦ [(s jp.1).aSeq jp.2, -((s jp.1).aSeq jp.2)]) = ∅ := by
  obtain ⟨pairs, V, hlen, hvalid, _, hcase⟩ :=
    leafTrimming_invariant hKc hKconv hKR A b hEmpty s hs (n + 1)
  rcases hcase with hQempty | ⟨_, hdim⟩
  · exact ⟨pairs, hlen, hvalid, hQempty⟩
  · omega

/-- **Theorem 27**: Given a compact convex set `K ⊆ l1Ball R`, an infeasible integer system
`K ∩ {Ax ≤ b} = ∅`, and a valid substitution sequence `s j` for each row `j`, there exists an
ordered list `L` of at most `2 * (n + 1)` integer CG cuts drawn from `±(s j).aSeq p`
(`p + 1 < (s j).k`) such that `CG(K ∩ {A'x ≤ b'}, L) = ∅`. -/
theorem exists_cgCutList_of_substitutionSeqs {m n R N M : ℕ}
    {K : Set (Fin n → ℝ)} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (hKR : K ⊆ l1Ball (R : ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hEmpty : K ∩ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b) = ∅)
    (s : Fin m → SubstitutionSeq n)
    (hs : ∀ j : Fin m, IsValidSubstitutionSeq (A j) (b j) R N M (s j)) :
    ∃ L : List (Fin n → ℤ),
      L.length ≤ 2 * (n + 1) ∧
      cgCutList (K ∩ (Matrix.of (fun j ↦ (s j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun j ↦ ((s j).b' : ℝ))) L = ∅ ∧
      (∀ v ∈ L, ∃ (j : Fin m) (p : Fin (s j).k),
        p.1 + 1 < (s j).k ∧ (v = (s j).aSeq p ∨ v = -((s j).aSeq p))) := by
  obtain ⟨pairs, hlen, hvalid, hEmpty'⟩ :=
    exists_cgCutPairs_of_substitutionSeqs hKc hKconv hKR A b hEmpty s hs
  refine ⟨expandCutPairs s pairs, ?_, hEmpty', ?_⟩
  · rw [length_expandCutPairs]
    omega
  · intro v hv
    simp only [expandCutPairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨jp, hjp, hveq⟩ := hv
    exact ⟨jp.1, jp.2, hvalid jp hjp, hveq⟩

end

end Papers.lipics_ccc_2020_34
