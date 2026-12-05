module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, "A New Approach to a Theorem
   of Eng", arXiv:2001.04022v1, https://arxiv.org/abs/2001.04022v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CoxeterPoset.BhzOrder
public import PaperLib.Combinatorics.SignedPermutation.Coxeter
public import Papers.arxiv_2001_04022.DescentPairing

import TauCeti.GroupTheory.Coxeter.Poincare
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Type-$B_n$ Example, Tan's Multiplicativity Lemma, and Corollary 2.4

This module formalizes the remaining results in Section 2 of Hasan Arslan's paper
*A New Approach to a Theorem of Eng* (`arXiv:2001.04022v1`):

* Type-$B_n$ Example (`main.tex:125--128`): for `(SignedPerm.coxeterSystem n)` (`n : ℕ`),
  `D_J = 0` for every proper subset `J ≠ Set.univ`, `D_{univ} = 1`, and consequently
  `∑_{J ⊆ S_n} (-1)^{|J|} D_J = (-1)^n`.
* Lemma 2.3 (Tan, `main.tex:129--135`): for `I ⊆ J ⊆ B`, setting `X_I^J := X_I ∩ W_J`, we prove
  the unique parabolic factorization `W_J = X_I^J W_I`, the descent-sum product identity
  `x_I = x_J x_I^J`, the parabolic identification of `D_{J, I}`, and multiplicativity
  `D_{S, I} = D_{S, J} D_{J, I}`.
* Corollary 2.4 (`main.tex:136--143`): for any finite Coxeter system of positive rank
  (`[Nonempty B]`), `∑_{w ∈ W} (-1)^{ℓ(w)} = 0`, proved via `Φ(x_∅)` (the regular character)
  and the unconditional symmetry identity at `(x_∅, w_0)`.
* Explicit `Equiv.Perm (Fin 3)` counterexample to the intermediate step
  `Φ(x_I) = Φ(x_J) Φ(x_I^J)` in Arslan's proof of Tan's lemma (`x_∅^{{0}} = 1 + s_0 ∉ Σ(S_3)`).

## Main declarations

* `Papers.«arxiv-2001.04022».signedPerm_longestElement_eq`,
  `Papers.«arxiv-2001.04022».typeB_proper_signedCount_eq_zero`,
  `Papers.«arxiv-2001.04022».typeB_alternating_signedCount_sum`: Type-$B_n$ example.
* `Papers.«arxiv-2001.04022».subMinimalCosetSet`,
  `Papers.«arxiv-2001.04022».subMinimalCosetFinset`,
  `Papers.«arxiv-2001.04022».subMinimalCosetSum`,
  `Papers.«arxiv-2001.04022».tan_parabolic_factorization`,
  `Papers.«arxiv-2001.04022».minimalCosetSum_eq_mul_subMinimalCosetSum`,
  `Papers.«arxiv-2001.04022».relativeParabolicSignedCount`,
  `Papers.«arxiv-2001.04022».relativeParabolicSignedCount_eq_parabolicSignedCount`,
  `Papers.«arxiv-2001.04022».tan_signedCount_mul`: Tan's factorization and signed-count lemma.
* `Papers.«arxiv-2001.04022».sum_neg_one_pow_length_eq_zero`,
  `Papers.«arxiv-2001.04022».fintype_sum_neg_one_pow_length_eq_zero`: alternating length sum.
* `Papers.«arxiv-2001.04022».tan_proof_step_counterexample`: counterexample to the intermediate
  step `Φ(x_I) = Φ(x_J) Φ(x_I^J)` on `Equiv.Perm (Fin 3)`.

## Source correspondence

* `main.tex` (`arXiv:2001.04022v1`):
  * Example (`main.tex:125--128`): `typeB_proper_signedCount_eq_zero`,
    `typeB_alternating_signedCount_sum`.
  * Lemma 2.3 (Tan, `main.tex:130--132`): `tan_parabolic_factorization`, `tan_parabolic_mul_eq`,
    `minimalCosetSum_eq_mul_subMinimalCosetSum`, `tan_signedCount_mul`.
  * Corollary 2.4 (`main.tex:136--143`): `sum_neg_one_pow_length_eq_zero`,
    `fintype_sum_neg_one_pow_length_eq_zero`.

## Formalization Notes

* In `main.tex:133--135` (`arXiv:2001.04022v1`), the proof of Tan's lemma derives
  `D_{S, I} = D_{S, J} D_{J, I}` by applying Solomon's morphism `Φ : Σ(W) → ℚ Irr(W)` to
  `x_I = x_J x_I^J` and writing `Φ(x_I) = Φ(x_J) Φ(x_I^J)`. In general `x_I^J ∉ Σ(W)` (proved in
  `tan_proof_step_counterexample` for `S_3`, `I = ∅`, `J = {0}`), and `Φ` does not extend to an
  algebra morphism on `ℚ[W]`. `tan_signedCount_mul` instead applies the global algebra map
  `cs.signAlgHom ℤ : ℤ[W] →ₐ[ℤ] ℤ` to `x_I = x_J x_I^J`.

(Note: Corollary 2.4 at `main.tex:136--139` tacitly assumes positive rank `[Nonempty B]`, which
is passed explicitly in `sum_neg_one_pow_length_eq_zero`; `rankZero_signedCount_witness` exhibits
the rank-0 value `1`.)
-/

public section

namespace Papers.arxiv_2001_04022

open CoxeterSystem

/-! ### Type-$B_n$ Example -/

section TypeBExample

/-- In the type-$B_n$ Coxeter system `SignedPerm.coxeterSystem n`, the abstract longest element
coincides with `SignedPerm.longestElement n`. -/
theorem signedPerm_longestElement_eq (n : ℕ) :
    (SignedPerm.coxeterSystem n).longestElement = SignedPerm.longestElement n := by
  apply SignedPerm.eq_longestElement_of_invCount_eq_sq
  have hle : (SignedPerm.coxeterSystem n).longestElement.invCount ≤ n ^ 2 :=
    SignedPerm.invCount_le_sq _
  have hge : n ^ 2 ≤ (SignedPerm.coxeterSystem n).longestElement.invCount := by
    rw [← SignedPerm.invCount_longestElement n, ← SignedPerm.coxeterSystem_length_eq_invCount,
      ← SignedPerm.coxeterSystem_length_eq_invCount]
    exact (SignedPerm.coxeterSystem n).length_le_length_longestElement _
  exact le_antisymm hle hge

/-- The longest element of `SignedPerm.coxeterSystem n` is central in `SignedPerm n`. -/
theorem signedPerm_longestElement_mem_center (n : ℕ) (w : SignedPerm n) :
    w * (SignedPerm.coxeterSystem n).longestElement =
      (SignedPerm.coxeterSystem n).longestElement * w := by
  rw [signedPerm_longestElement_eq]
  exact (SignedPerm.longestElement_mul_comm w).symm

/-- For any finite Coxeter system `(W, B)` and any proper subset `J ≠ Set.univ`, the longest
element `w_0` does not belong to the parabolic subgroup `W_J`. -/
theorem longestElement_not_mem_parabolic_of_ne_univ {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [Finite W] {J : Set B} (hJ : J ≠ Set.univ) :
    cs.longestElement ∉ cs.parabolic J := by
  intro hmem
  have hex : ∃ i : B, i ∉ J := by
    by_contra h
    push Not at h
    exact hJ (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨i, hi⟩ := hex
  have hsi_not_mem : cs.simple i ∉ cs.parabolic J := by
    intro hsi
    rw [cs.mem_parabolic_iff_support_subset, cs.support_simple] at hsi
    exact hi (hsi (Set.mem_singleton i))
  have hle : {t : W | cs.IsReflection t}.ncard ≤
      {t : cs.parabolic J | (cs.parabolicSystem J).IsReflection t}.ncard := by
    calc {t : W | cs.IsReflection t}.ncard
        = cs.length cs.longestElement := cs.length_longestElement.symm
      _ = (cs.parabolicSystem J).length ⟨cs.longestElement, hmem⟩ :=
          (cs.parabolicSystem_length J ⟨cs.longestElement, hmem⟩).symm
      _ ≤ (cs.parabolicSystem J).length (cs.parabolicSystem J).longestElement :=
          (cs.parabolicSystem J).length_le_length_longestElement _
      _ = {t : cs.parabolic J | (cs.parabolicSystem J).IsReflection t}.ncard :=
          (cs.parabolicSystem J).length_longestElement
  have hsub : Subtype.val '' {t : cs.parabolic J | (cs.parabolicSystem J).IsReflection t} ⊆
      {t : W | cs.IsReflection t} := by
    rintro _ ⟨t, ⟨w, j, rfl⟩, rfl⟩
    refine ⟨w.1, j.1, ?_⟩
    simp [cs.parabolicSystem_simple]
  have hssub : Subtype.val '' {t : cs.parabolic J | (cs.parabolicSystem J).IsReflection t} ⊂
      {t : W | cs.IsReflection t} := by
    refine ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    have hsi_refl : cs.simple i ∈ {t : W | cs.IsReflection t} := ⟨1, i, by group⟩
    rw [← heq] at hsi_refl
    rcases hsi_refl with ⟨t, _, ht⟩
    exact hsi_not_mem (ht ▸ t.2)
  have hlt : {t : cs.parabolic J | (cs.parabolicSystem J).IsReflection t}.ncard <
      {t : W | cs.IsReflection t}.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_lt_ncard hssub (Set.toFinite _)
  exact absurd hle (not_le_of_gt hlt)

/-- General vanishing criterion: if `w_0` is central in `W`, then `D_J = 0` for every proper
subset `J ≠ Set.univ`. -/
theorem proper_signedCount_eq_zero_of_longestElement_central {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Finite W]
    (hcent : ∀ w : W, w * cs.longestElement = cs.longestElement * w)
    {J : Set B} (hJ : J ≠ Set.univ) :
    parabolicSignedCount cs J = 0 := by
  rw [parabolicSignedCount_eq_card_fixedMinimalCosetRep]
  have hempty :
      IsEmpty {w : W // cs.IsMinimalCosetRep J w ∧
        (QuotientGroup.mk (cs.longestElement * w) : W ⧸ cs.parabolic J) =
          QuotientGroup.mk w} := by
    refine ⟨fun ⟨w, _, hq⟩ ↦ ?_⟩
    rw [fixedQuotient_mk_iff] at hq
    have hconj : w⁻¹ * cs.longestElement * w = cs.longestElement := by
      rw [mul_assoc, ← hcent w, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hconj] at hq
    exact longestElement_not_mem_parabolic_of_ne_univ cs hJ hq
  rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero]

/-- For every finite Coxeter system, `D_B = 1` since `X_B = {1}`. -/
theorem univ_signedCount_eq_one {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [Finite W] :
    parabolicSignedCount cs Set.univ = 1 := by
  rw [parabolicSignedCount_eq_sum, cs.minimalCosetRepFinset_univ, Finset.sum_singleton,
    cs.length_one, pow_zero]

/-- Type-$B_n$ vanishing of proper parabolic signed counts: for every proper subset
`J ≠ Set.univ` of `Fin n`, `D_J = 0` in the type-$B_n$ Coxeter system `SignedPerm.coxeterSystem n`,
because `w_0` is central and does not lie in `W_J`. -/
theorem typeB_proper_signedCount_eq_zero (n : ℕ) {J : Set (Fin n)} (hJ : J ≠ Set.univ) :
    parabolicSignedCount (SignedPerm.coxeterSystem n) J = 0 :=
  proper_signedCount_eq_zero_of_longestElement_central (SignedPerm.coxeterSystem n)
    (signedPerm_longestElement_mem_center n) hJ

/-- Type-$B_n$ alternating sum of signed parabolic coset counts:
`∑_{J ⊆ S_n} (-1)^{|J|} D_J = (-1)^n`. -/
theorem typeB_alternating_signedCount_sum (n : ℕ) :
    ∑ J ∈ (SignedPerm.coxeterSystem n).supersetFinset ∅,
        (-1 : ℤ) ^ J.ncard * parabolicSignedCount (SignedPerm.coxeterSystem n) J =
      (-1 : ℤ) ^ n := by
  rw [Finset.sum_eq_single Set.univ]
  · rw [univ_signedCount_eq_one, mul_one, Set.ncard_univ, Nat.card_fin]
  · intro J _ hJ
    rw [typeB_proper_signedCount_eq_zero n hJ, mul_zero]
  · intro huniv
    exact absurd ((SignedPerm.coxeterSystem n).mem_supersetFinset.mpr (Set.empty_subset _)) huniv

/-- Concrete non-vacuity witness on type $B_2$ (`SignedPerm 2`, order `8`): every proper subset
`J ≠ Set.univ` satisfies `D_J = 0`, `D_univ = 1`, and the alternating sum equals `(-1)^2 = 1`. -/
theorem typeB_two_witness :
    parabolicSignedCount (SignedPerm.coxeterSystem 2) ∅ = 0 ∧
      parabolicSignedCount (SignedPerm.coxeterSystem 2) {0} = 0 ∧
      parabolicSignedCount (SignedPerm.coxeterSystem 2) {1} = 0 ∧
      parabolicSignedCount (SignedPerm.coxeterSystem 2) Set.univ = 1 ∧
      ∑ J ∈ (SignedPerm.coxeterSystem 2).supersetFinset ∅,
          (-1 : ℤ) ^ J.ncard * parabolicSignedCount (SignedPerm.coxeterSystem 2) J = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact typeB_proper_signedCount_eq_zero 2 (by
      intro h
      have : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := h.symm ▸ trivial
      exact this)
  · exact typeB_proper_signedCount_eq_zero 2 (by
      intro h
      have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h.symm ▸ trivial
      exact absurd h1 (by decide))
  · exact typeB_proper_signedCount_eq_zero 2 (by
      intro h
      have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h.symm ▸ trivial
      exact absurd h0 (by decide))
  · exact univ_signedCount_eq_one _
  · rw [typeB_alternating_signedCount_sum 2]
    norm_num

end TypeBExample

/-! ### Tan's Factorization and Multiplicativity Lemma -/

section TansLemma

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The set `X_I^J := X_I ∩ W_J` of minimal left coset representatives of `W_I` inside `W_J`. -/
def subMinimalCosetSet (I J : Set B) : Set W :=
  {w : W | cs.IsMinimalCosetRep I w ∧ w ∈ cs.parabolic J}

/-- Definitional unfolding of `subMinimalCosetSet`. -/
theorem subMinimalCosetSet_def (I J : Set B) :
    subMinimalCosetSet cs I J = {w : W | cs.IsMinimalCosetRep I w ∧ w ∈ cs.parabolic J} := (rfl)

/-- Membership in `subMinimalCosetSet cs I J`. -/
@[simp]
theorem mem_subMinimalCosetSet {I J : Set B} {w : W} :
    w ∈ subMinimalCosetSet cs I J ↔ cs.IsMinimalCosetRep I w ∧ w ∈ cs.parabolic J :=
  Iff.rfl

/-- Finset of minimal left coset representatives `X_I^J = X_I ∩ W_J` when `W` is finite. -/
noncomputable def subMinimalCosetFinset [Finite W] (I J : Set B) : Finset W :=
  let _ := Fintype.ofFinite W
  let _ := Classical.decPred fun w : W ↦ w ∈ subMinimalCosetSet cs I J
  Finset.univ.filter fun w : W ↦ w ∈ subMinimalCosetSet cs I J

/-- Membership in `subMinimalCosetFinset cs I J`. -/
@[simp]
theorem mem_subMinimalCosetFinset [Finite W] {I J : Set B} {w : W} :
    w ∈ subMinimalCosetFinset cs I J ↔ cs.IsMinimalCosetRep I w ∧ w ∈ cs.parabolic J := by
  classical
  change w ∈ (@Finset.univ W (Fintype.ofFinite W)).filter
      (fun u : W ↦ u ∈ subMinimalCosetSet cs I J) ↔ _
  simp [Finset.mem_filter, mem_subMinimalCosetSet]

/-- The relative minimal coset sum `x_I^J := ∑_{w ∈ X_I^J} w ∈ R[W]`. -/
noncomputable def subMinimalCosetSum (R : Type*) [CommSemiring R] [Finite W]
    (I J : Set B) : MonoidAlgebra R W :=
  ∑ w ∈ subMinimalCosetFinset cs I J, MonoidAlgebra.single w 1

/-- **Tan's unique parabolic factorization**: for `I ⊆ J ⊆ B`, every element `w ∈ W_J` factors
uniquely as `w = u * v` with `u ∈ X_I^J` and `v ∈ W_I`. -/
theorem tan_parabolic_factorization {I J : Set B} (hIJ : I ⊆ J) {w : W}
    (hw : w ∈ cs.parabolic J) :
    ∃! p : W × W, p.1 ∈ subMinimalCosetSet cs I J ∧ p.2 ∈ cs.parabolic I ∧ w = p.1 * p.2 := by
  obtain ⟨⟨u, v⟩, ⟨huI, hvI, huv⟩, huniq⟩ := cs.existsUnique_isMinimalCosetRep_mul I w
  have hu_eq : u = cs.minimalCosetRep I w :=
    cs.eq_minimalCosetRep_iff.mpr ⟨huI, by
      have hinv : w⁻¹ * u = v⁻¹ := by
        rw [huv, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [hinv]
      exact (cs.parabolic I).inv_mem hvI⟩
  have huJ : u ∈ cs.parabolic J := by
    rw [hu_eq]
    exact cs.minimalCosetRep_mem_parabolic_of_subset hIJ hw
  refine ⟨(u, v), ⟨⟨huI, huJ⟩, hvI, huv⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨⟨hu'I, _⟩, hv'I, huv'⟩
  exact huniq (u', v') ⟨hu'I, hv'I, huv'⟩

/-- Set-level statement `W_J = X_I^J W_I` for `I ⊆ J`. -/
theorem tan_parabolic_mul_eq {I J : Set B} (hIJ : I ⊆ J) :
    Set.image2 (· * ·) (subMinimalCosetSet cs I J) (cs.parabolic I : Set W) =
      (cs.parabolic J : Set W) := by
  ext w
  simp only [Set.mem_image2, SetLike.mem_coe, mem_subMinimalCosetSet]
  constructor
  · rintro ⟨u, ⟨_, huJ⟩, v, hvI, rfl⟩
    exact (cs.parabolic J).mul_mem huJ (cs.parabolic_mono hIJ hvI)
  · intro hw
    obtain ⟨⟨u, v⟩, ⟨⟨huI, huJ⟩, hvI, huv⟩, _⟩ := tan_parabolic_factorization cs hIJ hw
    exact ⟨u, ⟨huI, huJ⟩, v, hvI, huv.symm⟩

/-- Constructive product bijection `X_J × X_I^J ≃ X_I` for `I ⊆ J`. -/
noncomputable def minimalCosetRepProdSubEquiv {I J : Set B} (hIJ : I ⊆ J) :
    {u : W // cs.IsMinimalCosetRep J u} × {v : W // v ∈ subMinimalCosetSet cs I J} ≃
      {w : W // cs.IsMinimalCosetRep I w} where
  toFun p :=
    ⟨p.1.1 * p.2.1,
      cs.isMinimalCosetRep_mul_of_subset hIJ p.1.2 p.2.2.2 p.2.2.1⟩
  invFun w :=
    ⟨⟨cs.minimalCosetRep J w.1, cs.isMinimalCosetRep_minimalCosetRep J w.1⟩,
      ⟨cs.minimalCosetRep I (cs.rightParabolicPart J w.1),
        cs.isMinimalCosetRep_minimalCosetRep I _,
        cs.minimalCosetRep_mem_parabolic_of_subset hIJ (cs.rightParabolicPart_mem J w.1)⟩⟩
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact cs.minimalCosetRep_mul_of_isMinimalCosetRep p.1.2 p.2.2.2
    · change cs.minimalCosetRep I (cs.rightParabolicPart J (p.1.1 * p.2.1)) = p.2.1
      rw [cs.rightParabolicPart_mul_of_isMinimalCosetRep p.1.2 p.2.2.2]
      exact p.2.2.1.minimalCosetRep_eq
  right_inv w := Subtype.ext <| by
    dsimp only
    rw [← cs.minimalCosetRep_eq_mul_of_subset hIJ w.1]
    exact w.2.minimalCosetRep_eq

/-- **Bergeron--Bergeron--Howlett--Taylor factorization in `R[W]`**: for `I ⊆ J`,
`x_I = x_J * x_I^J`. -/
theorem minimalCosetSum_eq_mul_subMinimalCosetSum (R : Type*) [CommSemiring R] [Finite W]
    {I J : Set B} (hIJ : I ⊆ J) :
    cs.minimalCosetSum R I = cs.minimalCosetSum R J * subMinimalCosetSum cs R I J := by
  classical
  let _ := Fintype.ofFinite W
  let _ : Fintype {u : W // cs.IsMinimalCosetRep J u} := Fintype.ofFinite _
  let _ : Fintype {v : W // v ∈ subMinimalCosetSet cs I J} := Fintype.ofFinite _
  let _ : Fintype {w : W // cs.IsMinimalCosetRep I w} := Fintype.ofFinite _
  rw [cs.minimalCosetSum_def, cs.minimalCosetSum_def, subMinimalCosetSum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  have h1 :
      ∑ w ∈ cs.minimalCosetRepFinset I, MonoidAlgebra.single w (1 : R) =
        ∑ w : {w : W // cs.IsMinimalCosetRep I w}, MonoidAlgebra.single w.1 (1 : R) := by
    exact Finset.sum_subtype (cs.minimalCosetRepFinset I)
      (fun _ ↦ cs.mem_minimalCosetRepFinset)
      (fun w ↦ MonoidAlgebra.single w (1 : R))
  have h2 :
      ∑ u ∈ cs.minimalCosetRepFinset J, ∑ v ∈ subMinimalCosetFinset cs I J,
          MonoidAlgebra.single (u * v) (1 : R) =
        ∑ p : {u : W // cs.IsMinimalCosetRep J u} ×
            {v : W // v ∈ subMinimalCosetSet cs I J},
          MonoidAlgebra.single (p.1.1 * p.2.1) (1 : R) := by
    have hu :
        (∑ u ∈ cs.minimalCosetRepFinset J,
            ∑ v ∈ subMinimalCosetFinset cs I J, MonoidAlgebra.single (u * v) (1 : R)) =
          ∑ u : {u : W // cs.IsMinimalCosetRep J u},
            ∑ v ∈ subMinimalCosetFinset cs I J, MonoidAlgebra.single (u.1 * v) (1 : R) :=
      Finset.sum_subtype (cs.minimalCosetRepFinset J)
        (fun _ ↦ cs.mem_minimalCosetRepFinset)
        (fun u ↦ ∑ v ∈ subMinimalCosetFinset cs I J, MonoidAlgebra.single (u * v) (1 : R))
    have hinner : ∀ u : {u : W // cs.IsMinimalCosetRep J u},
        (∑ v ∈ subMinimalCosetFinset cs I J, MonoidAlgebra.single (u.1 * v) (1 : R)) =
          ∑ v : {v : W // v ∈ subMinimalCosetSet cs I J},
            MonoidAlgebra.single (u.1 * v.1) (1 : R) := fun u ↦
      Finset.sum_subtype (subMinimalCosetFinset cs I J)
        (fun _ ↦ mem_subMinimalCosetFinset cs)
        (fun v ↦ MonoidAlgebra.single (u.1 * v) (1 : R))
    rw [hu]
    simp_rw [hinner]
    exact (Fintype.sum_prod_type' _).symm
  rw [h1, h2]
  exact ((minimalCosetRepProdSubEquiv cs hIJ).sum_comp
    (fun w ↦ MonoidAlgebra.single w.1 (1 : R))).symm

/-- The relative signed minimal coset count `D_{J, I} := ∑_{w ∈ X_I^J} (-1)^{ℓ(w)}`. -/
noncomputable def relativeParabolicSignedCount [Finite W] (J I : Set B) : ℤ :=
  ∑ w ∈ subMinimalCosetFinset cs I J, (-1 : ℤ) ^ cs.length w

/-- When `I ⊆ J`, `D_{J, I}` coincides with the signed count `parabolicSignedCount` inside the
parabolic Coxeter system `cs.parabolicSystem J` at `{j : J | j.1 ∈ I}`. -/
theorem relativeParabolicSignedCount_eq_parabolicSignedCount [Finite W]
    {I J : Set B} (hIJ : I ⊆ J) :
    relativeParabolicSignedCount cs J I =
      parabolicSignedCount (cs.parabolicSystem J) {j : J | j.1 ∈ I} := by
  classical
  let _ := Fintype.ofFinite W
  let _ : Fintype (cs.parabolic J) := Fintype.ofFinite _
  rw [parabolicSignedCount_eq_sum, relativeParabolicSignedCount]
  have himg : Subtype.val '' {j : J | j.1 ∈ I} = I := by
    ext b
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hbI⟩ ↦ hbI, fun hbI ↦ ⟨hIJ hbI, hbI⟩⟩
  refine Finset.sum_bij
    (fun (w : W) hw ↦ (⟨w, ((mem_subMinimalCosetFinset cs).mp hw).2⟩ : cs.parabolic J))
    ?_ ?_ ?_ ?_
  · intro w hw
    rw [(cs.parabolicSystem J).mem_minimalCosetRepFinset,
      cs.parabolicSystem_isMinimalCosetRep_iff, himg]
    exact ((mem_subMinimalCosetFinset cs).mp hw).1
  · intro w₁ _ w₂ _ heq
    exact congrArg Subtype.val heq
  · intro v hv
    rw [(cs.parabolicSystem J).mem_minimalCosetRepFinset,
      cs.parabolicSystem_isMinimalCosetRep_iff, himg] at hv
    exact ⟨v.1, (mem_subMinimalCosetFinset cs).mpr ⟨hv, v.2⟩, Subtype.eta v v.2⟩
  · intro w _
    rw [cs.parabolicSystem_length J _]

/-- **Tan's Lemma**: for `I ⊆ J ⊆ B`, `D_{S, I} = D_{S, J} * D_{J, I}`. -/
theorem tan_signedCount_mul [Finite W] {I J : Set B} (hIJ : I ⊆ J) :
    parabolicSignedCount cs I =
      parabolicSignedCount cs J * relativeParabolicSignedCount cs J I := by
  have heq := congrArg (cs.signAlgHom ℤ) (minimalCosetSum_eq_mul_subMinimalCosetSum cs ℤ hIJ)
  rw [map_mul] at heq
  have hsum : ∀ (s : Finset W),
      cs.signAlgHom ℤ (∑ w ∈ s, MonoidAlgebra.single w (1 : ℤ)) =
        ∑ w ∈ s, (-1 : ℤ) ^ cs.length w := by
    intro s
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [cs.signAlgHom_single, one_mul]
  rw [parabolicSignedCount_eq_sum, parabolicSignedCount_eq_sum, relativeParabolicSignedCount]
  rw [← hsum, ← hsum, ← hsum, ← cs.minimalCosetSum_def, ← cs.minimalCosetSum_def,
    ← subMinimalCosetSum]
  exact heq

end TansLemma

/-! ### Alternating Length Vanishing and Counterexample to `x_I^J ∈ Σ(W)` -/

section AlternatingVanishingAndErrataWitness

/-- The permutation character `Ind_{W_∅}^W 1_{W_∅}` is the regular character of `W`: it takes
value `|W|` at `1` and `0` at every `w ≠ 1`. -/
theorem indTrivialCharacter_empty_eq_ite {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [Finite W] (k : Type*) [Field k] [DecidableEq W] (w : W) :
    cs.indTrivialCharacter k ∅ w = if w = 1 then (Nat.card W : k) else 0 := by
  by_cases hw : w = 1
  · subst hw
    simp only [↓reduceIte]
    rw [cs.indTrivialCharacter_apply]
    congr 1
    refine Nat.card_congr ?_
    exact
      { toFun := fun q ↦ Quotient.liftOn q.1 id fun a b hab ↦ by
          have hmem : a⁻¹ * b ∈ cs.parabolic ∅ := by
            simpa only [QuotientGroup.leftRel_apply] using hab
          rw [cs.parabolic_empty, Subgroup.mem_bot] at hmem
          exact eq_of_inv_mul_eq_one hmem
        invFun := fun g ↦ ⟨QuotientGroup.mk g, one_smul W _⟩
        left_inv := fun ⟨q, hq⟩ ↦ Subtype.ext <| by
          refine Quotient.inductionOn q (fun _ _ ↦ rfl) hq
        right_inv := fun _ ↦ rfl }
  · simp only [hw, ↓reduceIte]
    rw [cs.indTrivialCharacter_apply]
    have hnone : IsEmpty {q : W ⧸ cs.parabolic ∅ // w • q = q} := by
      refine ⟨fun ⟨q, hq⟩ ↦ ?_⟩
      refine Quotient.inductionOn q (fun a hqa ↦ ?_) hq
      have hmem : (w * a)⁻¹ * a ∈ cs.parabolic ∅ := QuotientGroup.eq.mp hqa
      rw [cs.parabolic_empty, Subgroup.mem_bot] at hmem
      have hconj : a⁻¹ * w⁻¹ * a = 1 := by simpa only [mul_inv_rev, mul_assoc] using hmem
      have hw1 : w⁻¹ = 1 := by
        calc w⁻¹ = a * (a⁻¹ * w⁻¹ * a) * a⁻¹ := by group
          _ = a * 1 * a⁻¹ := by rw [hconj]
          _ = 1 := by group
      exact hw (inv_eq_one.mp hw1)
    rw [Nat.card_eq_zero.mpr (Or.inl hnone), Nat.cast_zero]

/-- Vanishing of the alternating length sum for any finite Coxeter system of positive rank
(`[Nonempty B]`): `∑_{w ∈ X_∅} (-1)^{ℓ(w)} = 0`, proved via
`ε(x_∅) = Φ(w_0)(x_∅) = Φ(x_∅)(w_0) = 0`. -/
theorem sum_neg_one_pow_length_eq_zero {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [Finite W] [Nonempty B] :
    ∑ w ∈ cs.minimalCosetRepFinset ∅, (-1 : ℤ) ^ cs.length w = 0 := by
  classical
  have hrat :
      ((∑ w ∈ cs.minimalCosetRepFinset ∅, (-1 : ℤ) ^ cs.length w : ℤ) : ℚ) = 0 := by
    calc ((∑ w ∈ cs.minimalCosetRepFinset ∅, (-1 : ℤ) ^ cs.length w : ℤ) : ℚ)
        = Group.evalGroupAlgebra ℚ W (cs.signCharacter ℚ) (cs.minimalCosetSum ℚ ∅) := by
          rw [cs.evalGroupAlgebra_minimalCosetSum, Int.cast_sum]
          refine Finset.sum_congr rfl fun w _ ↦ by simp
      _ = Group.evalGroupAlgebra ℚ W
            (cs.solomonHom ℚ ⟨MonoidAlgebra.single cs.longestElement 1,
              cs.longestElement_mem_descentAlgebra ℚ⟩ : W → ℚ)
            (cs.minimalCosetSum ℚ ∅) := by
          rw [cs.solomonHom_longestElement]
      _ = cs.indTrivialCharacter ℚ ∅ cs.longestElement := by
          rw [cs.bhs_symmetry_empty_right ℚ
            ⟨MonoidAlgebra.single cs.longestElement 1, cs.longestElement_mem_descentAlgebra ℚ⟩,
            cs.solomonHom_minimalCosetSum]
          exact Group.evalGroupAlgebra_single_one _ _
      _ = 0 := by
          have hne : cs.longestElement ≠ 1 := by
            intro h1
            obtain ⟨i⟩ := ‹Nonempty B›
            have hmem : i ∈ cs.rightAscentSet cs.longestElement := by
              rw [h1, cs.rightAscentSet_one]
              trivial
            rw [cs.rightAscentSet_longestElement] at hmem
            exact hmem
          rw [indTrivialCharacter_empty_eq_ite]
          simp only [hne, ↓reduceIte]
  exact Int.cast_injective (α := ℚ) hrat

/-- `[Fintype W]` sum form of alternating length vanishing: `∑_{w : W} (-1)^{ℓ(w)} = 0` when
`[Nonempty B]`. -/
theorem fintype_sum_neg_one_pow_length_eq_zero {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [Fintype W] [Nonempty B] :
    ∑ w : W, (-1 : ℤ) ^ cs.length w = 0 := by
  have huniv : cs.minimalCosetRepFinset ∅ = Finset.univ := by
    ext w
    simp [cs.mem_minimalCosetRepFinset_empty]
  rw [← huniv]
  exact sum_neg_one_pow_length_eq_zero cs

/-- Rank-0 witness (`SignedPerm.coxeterSystem 0`): when `B = Fin 0` is empty, `D_∅ = 1 ≠ 0`,
illustrating why `[Nonempty B]` is needed for alternating length vanishing. -/
theorem rankZero_signedCount_witness :
    parabolicSignedCount (SignedPerm.coxeterSystem 0) ∅ = 1 := by
  rw [parabolicSignedCount_eq_sum]
  have hp : (TauCeti.poincarePolynomial (SignedPerm.coxeterSystem 0)).eval (-1 : ℤ) = 1 := by
    rw [TauCeti.poincarePolynomial_of_isEmpty, Polynomial.eval_one]
  rw [TauCeti.eval_poincarePolynomial] at hp
  have huniv : (SignedPerm.coxeterSystem 0).minimalCosetRepFinset ∅ = Finset.univ := by
    ext w
    simp [(SignedPerm.coxeterSystem 0).mem_minimalCosetRepFinset_empty]
  rw [huniv]
  exact hp

/-- Counterexample showing that relative minimal coset sums need not belong to `Σ(W)` and that
Solomon's homomorphism `Φ` need not extend to `ℚ[W]`: on `Equiv.Perm (Fin 3)`
(`TauCeti.permCoxeterSystem 3`) with `I = ∅ ⊆ J = {0}`, `x_∅^{{0}} = 1 + s_0 ∉ Σ(S_3)`, and no
`ℚ`-algebra homomorphism `ℚ[S_3] →ₐ[ℚ] Group.rationalCharacterAlgebra ℚ S_3` agrees with
`cs.solomonHom ℚ` on `Σ(S_3)`. -/
theorem tan_proof_step_counterexample :
    let cs := TauCeti.permCoxeterSystem 3
    subMinimalCosetSum cs ℚ ∅ {0} =
        MonoidAlgebra.single 1 1 + MonoidAlgebra.single (cs.simple 0) 1 ∧
      subMinimalCosetSum cs ℚ ∅ {0} ∉ cs.descentAlgebra ℚ ∧
      ¬ ∃ Ψ : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₐ[ℚ]
          Group.rationalCharacterAlgebra ℚ (Equiv.Perm (Fin 3)),
        ∀ x : cs.descentAlgebra ℚ,
          Ψ (x : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) = cs.solomonHom ℚ x := by
  classical
  dsimp only
  let cs := TauCeti.permCoxeterSystem 3
  have hs0 : cs.simple 0 = Equiv.swap (0 : Fin 3) 1 := by
    rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
    rfl
  have hfin : subMinimalCosetFinset cs ∅ {0} = {1, cs.simple 0} := by
    ext w
    rw [mem_subMinimalCosetFinset, Finset.mem_insert, Finset.mem_singleton]
    have hmin : cs.IsMinimalCosetRep ∅ w :=
      cs.isMinimalCosetRep_iff.mpr fun _ hi ↦ absurd hi (Set.notMem_empty _)
    simp only [hmin, true_and]
    constructor
    · intro hw
      have hle : cs.parabolic ({0} : Set (Fin 2)) ≤ Subgroup.closure {cs.simple 0} := by
        rw [cs.parabolic_le_iff]
        intro i hi
        rw [Set.mem_singleton_iff.mp hi]
        exact Subgroup.subset_closure rfl
      have hcl : w ∈ Subgroup.closure {cs.simple 0} := hle hw
      rw [Subgroup.mem_closure_singleton] at hcl
      obtain ⟨n, rfl⟩ := hcl
      rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · left
        rw [hk, ← two_mul, zpow_mul, hs0]
        have hsq : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
        rw [hsq, one_zpow]
      · right
        rw [hk, zpow_add, zpow_mul, hs0]
        have hsq : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
        rw [hsq, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact cs.simple_mem_parabolic (Set.mem_singleton 0)
  have hsum :
      subMinimalCosetSum cs ℚ ∅ {0} =
        MonoidAlgebra.single 1 1 + MonoidAlgebra.single (cs.simple 0) 1 := by
    rw [subMinimalCosetSum, hfin, Finset.sum_pair]
    intro hne
    rw [hs0] at hne
    exact absurd hne (by decide)
  refine ⟨hsum, ?_, CoxeterSystem.permThree_no_solomonHom_extension⟩
  rw [hsum]
  exact CoxeterSystem.permThree_subMinimalCosetSum_not_mem_descentAlgebra

end AlternatingVanishingAndErrataWitness

end Papers.arxiv_2001_04022
