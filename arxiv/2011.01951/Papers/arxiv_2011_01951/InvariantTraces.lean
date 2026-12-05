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

public import PaperLib.InformationTheory.QuantumChannel.Channel
public import Papers.arxiv_2011_01951.InvariantEmbeddings

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Failure of Naive Invariant Embeddings and Symmetry-Indexed Invariant Traces

Formalizes the failure of the naive projection-after-tensor-product embedding $\tilde\Phi$
(`LemEmbeddingHomo`, `qrf.tex:1026-1046`) and the family of symmetry-indexed invariant traces
$\mathrm{Trinv}_{(M)}^U = (\Phi^U)^\dagger$ (`LemTrinvFinal`, `qrf.tex:1056-1072`), including
explicit expansions, $\mathcal{A}_{\mathrm{alg}}^{(N)}$ surjectivity, invariance under observational
and symmetry equivalence, and complete positivity / positive semidefiniteness.

## Main declarations

* `Papers.arxiv_2011_01951.naiveAlgMap`, `Papers.arxiv_2011_01951.naiveAlgMap_ketBra_charState`,
  `Papers.arxiv_2011_01951.naiveAlgMap_not_mul`,
  `Papers.arxiv_2011_01951.naiveAlgMap_not_mul_offDiag`,
  `Papers.arxiv_2011_01951.invTwirlSym_tensorMat_one_not_mul`: Lemma 29 (`LemEmbeddingHomo`) and
  its $\mathcal{A}_{\mathrm{inv}}$ counterpart.
* `Papers.arxiv_2011_01951.invTrace`, `Papers.arxiv_2011_01951.invTrace_eq_sum`,
  `Papers.arxiv_2011_01951.invTrace_symAlgEmbedFull`,
  `Papers.arxiv_2011_01951.image_invTrace_algSubalgebra`,
  `Papers.arxiv_2011_01951.invTrace_eq_of_obsEquiv`,
  `Papers.arxiv_2011_01951.invTrace_eq_of_symEquiv`,
  `Papers.arxiv_2011_01951.posSemidef_invTrace`: Lemma 30 (`LemTrinvFinal`).

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex:1026-1072`): `LemEmbeddingHomo`,
  `LemTrinvFinal`.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder CStarAlgebra

private local instance instNeZeroAddLeftTraces {n : ℕ} (m : ℕ) [NeZero n] : NeZero (n + m) :=
  ⟨by have := NeZero.ne n; omega⟩

/-! ### Failure of naive invariant embedding (`LemEmbeddingHomo`, `qrf.tex:1026-1046`) -/

private theorem ketBra_sum_left {ι κ : Type*} (s : Finset κ)
    (ψ : κ → EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ ι) :
    ketBra (∑ i ∈ s, ψ i) φ = ∑ i ∈ s, ketBra (ψ i) φ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, ketBra_add_left, ih, Finset.sum_insert ha]

private theorem ketBra_sum_right {ι κ : Type*} (s : Finset κ)
    (ψ : EuclideanSpace ℂ ι) (φ : κ → EuclideanSpace ℂ ι) :
    ketBra ψ (∑ i ∈ s, φ i) = ∑ i ∈ s, ketBra ψ (φ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, ketBra_add_right, ih, Finset.sum_insert ha]

private theorem hsInner_sum_right {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (A : Matrix ι ι ℂ) (f : κ → Matrix ι ι ℂ) :
    hsInner A (∑ i ∈ s, f i) = ∑ i ∈ s, hsInner A (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, hsInner_add_right, ih, Finset.sum_insert ha]

private theorem tensorMat_ketBra_charState_one {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N M : ℕ} [NeZero N] (h j : Fin (N - 1) → G) :
    tensorMat (ketBra (charState h 1) (charState j 1)) (1 : SystemMat G M) =
      ((Fintype.card G : ℂ)⁻¹) • ∑ g₁ : G, ∑ g₂ : G, ∑ m : Fin M → G,
        ketBra (configKet (configOfRel g₁ (appendRel h (fun l ↦ g₁⁻¹ * m l))))
          (configKet (configOfRel g₂ (appendRel j (fun l ↦ g₂⁻¹ * m l)))) := by
  have hsq : (Real.sqrt (Fintype.card G) : ℂ) * (Real.sqrt (Fintype.card G) : ℂ) =
      (Fintype.card G : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hc : ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) *
      star ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, hsq]
  have hone (x : Fin (N - 1) → G) (g : G) :
      (1 : MulChar G ℂ) g⁻¹ • configKet (configOfRel g x) = configKet (configOfRel g x) := by
    rw [MulChar.one_apply (Group.isUnit g⁻¹), one_smul]
  have hkb : ketBra (charState h 1) (charState j 1) =
      ((Fintype.card G : ℂ)⁻¹) • ∑ g₁ : G, ∑ g₂ : G,
        ketBra (configKet (configOfRel g₁ h)) (configKet (configOfRel g₂ j)) := by
    rw [charState_def, charState_def, ketBra_smul_left, ketBra_smul_right, smul_smul, hc]
    congr 1
    simp_rw [hone, ketBra_sum_left, ketBra_sum_right]
  rw [hkb, ← tensorRightOne_apply, map_smul, map_sum]
  congr 1
  simp only [map_sum, tensorRightOne_apply, tensorMat_ketBra_one]
  refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦
    Finset.sum_congr rfl fun m _ ↦ ?_
  have hm (x : Fin (N - 1) → G) (g : G) :
      (splitConfigEquiv G N M).symm (configOfRel g x, m) =
        configOfRel g (appendRel x (fun l ↦ g⁻¹ * m l)) := by
    rw [← splitConfigEquiv_symm_configOfRel]; congr 2; ext l; simp [mul_comm]
  rw [hm h g₁, hm j g₂]

/-- The naive invariant embedding $\tilde\Phi(A^{(N)}) := \Pi_{\mathrm{alg}}^{(N+M)}(A^{(N)}
\otimes \mathbf{1}^{(M)})$. -/
noncomputable def naiveAlgMap (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) (A : SystemMat G N) : SystemMat G (N + M) :=
  algProj G (N + M) (tensorMat A 1)

/-- Defining equality of `naiveAlgMap`. -/
theorem naiveAlgMap_def (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) (A : SystemMat G N) :
    naiveAlgMap G N M A = algProj G (N + M) (tensorMat A 1) := by
  rfl

/-- The image of `naiveAlgMap` lies in $\mathcal{A}_{\mathrm{alg}}^{(N+M)}$. -/
theorem naiveAlgMap_mem_algSubalgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (A : SystemMat G N) :
    naiveAlgMap G N M A ∈ algSubalgebra G (N + M) :=
  algProj_mem_algSubalgebra _

/-- Explicit action of the naive map $\tilde\Phi$ on
$|\mathbf{h};\mathbf{1}\rangle\langle\mathbf{j};\mathbf{1}|$ (`qrf.tex:1037-1038`). -/
theorem naiveAlgMap_ketBra_charState {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} [NeZero N] [NeZero M] (h j : Fin (N - 1) → G) :
    naiveAlgMap G N M (ketBra (charState h 1) (charState j 1)) =
      ((Fintype.card G : ℂ)⁻¹) •
        (∑ a : G, ∑ g : Fin M → G,
          ketBra (charState (appendRel h g) 1) (charState (appendRel j (fun m ↦ a * g m)) 1)) +
      if h = j then ((Fintype.card G : ℂ)⁻¹) • ∑ g : Fin M → G, nonTrivSectorProj (appendRel h g)
      else 0 := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [naiveAlgMap_def, tensorMat_ketBra_charState_one, map_smul, map_sum]
  simp_rw [map_sum, algProj_ketBra_configOfRel, Finset.sum_add_distrib, smul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hinner (g₁ : G) : ∑ g₂ : G, ∑ m : Fin M → G, ((Fintype.card G : ℂ)⁻¹) •
        ketBra (charState (appendRel h (fun l ↦ g₁⁻¹ * m l)) 1)
          (charState (appendRel j (fun l ↦ g₂⁻¹ * m l)) 1) =
        ((Fintype.card G : ℂ)⁻¹) • ∑ a : G, ∑ g : Fin M → G,
          ketBra (charState (appendRel h g) 1)
            (charState (appendRel j (fun m ↦ a * g m)) 1) := by
      simp_rw [← Finset.smul_sum]
      congr 1
      have hre_m (g₂ : G) : ∑ m : Fin M → G,
          ketBra (charState (appendRel h (fun l ↦ g₁⁻¹ * m l)) 1)
            (charState (appendRel j (fun l ↦ g₂⁻¹ * m l)) 1) =
          ∑ g : Fin M → G, ketBra (charState (appendRel h g) 1)
            (charState (appendRel j (fun l ↦ (g₂⁻¹ * g₁) * g l)) 1) :=
        (Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin M ↦ Equiv.mulLeft g₁)
          fun g ↦ ketBra (charState (appendRel h (fun l ↦ g₁⁻¹ * g l)) 1)
            (charState (appendRel j (fun l ↦ g₂⁻¹ * g l)) 1)).symm.trans
          (Finset.sum_congr rfl fun g _ ↦ by
            congr 2 <;> congr 1 <;> ext l <;> simp [mul_assoc])
      rw [Finset.sum_congr rfl fun g₂ _ ↦ hre_m g₂]
      refine (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft g₁))
        (fun g₂ ↦ ∑ g : Fin M → G, ketBra (charState (appendRel h g) 1)
          (charState (appendRel j (fun l ↦ (g₂⁻¹ * g₁) * g l)) 1))).symm.trans ?_
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
      have ha (a : G) : ((Equiv.inv G).trans (Equiv.mulLeft g₁) a)⁻¹ * g₁ = a := by
        change (g₁ * a⁻¹)⁻¹ * g₁ = a
        simp [mul_assoc]
      simp_rw [ha]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    field_simp
  · by_cases hhj : h = j
    · subst hhj
      simp only [↓reduceIte]
      have hterm (g₁ : G) : ∑ g₂ : G, ∑ m : Fin M → G,
          (if appendRel h (fun l ↦ g₁⁻¹ * m l) = appendRel h (fun l ↦ g₂⁻¹ * m l) then
            (if g₁ = g₂ then (Fintype.card G : ℂ)⁻¹
              else -((Fintype.card G : ℂ)⁻¹ * ((Fintype.card G : ℂ) - 1)⁻¹)) •
              nonTrivSectorProj (appendRel h (fun l ↦ g₁⁻¹ * m l)) else 0) =
          ((Fintype.card G : ℂ)⁻¹) • ∑ g : Fin M → G, nonTrivSectorProj (appendRel h g) := by
        rw [Finset.sum_eq_single g₁]
        · simp only [↓reduceIte, ← Finset.smul_sum]
          congr 1
          exact (Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin M ↦ Equiv.mulLeft g₁)
            fun g ↦ nonTrivSectorProj (appendRel h (fun l ↦ g₁⁻¹ * g l))).symm.trans
            (Finset.sum_congr rfl fun g _ ↦ by congr 1; congr 1; ext l; simp)
        · intro g₂ _ hg₂
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          have hne : appendRel h (fun l ↦ g₁⁻¹ * m l) ≠ appendRel h (fun l ↦ g₂⁻¹ * m l) := by
            intro hc
            have h0 := congrFun (appendRel_eq_iff.mp hc).2 0
            exact hg₂ (inv_injective (mul_right_cancel h0)).symm
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
        · simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      field_simp
    · simp only [hhj, ↓reduceIte, smul_eq_zero]
      right
      refine Finset.sum_eq_zero fun g₁ _ ↦ Finset.sum_eq_zero fun g₂ _ ↦
        Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : appendRel h (fun l ↦ g₁⁻¹ * m l) ≠ appendRel j (fun l ↦ g₂⁻¹ * m l) :=
        fun hc ↦ hhj (appendRel_eq_iff.mp hc).1
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]

private theorem exists_mulChar_ne_one (G : Type*) [CommGroup G] [Finite G] [Nontrivial G] :
    ∃ χ : MulChar G ℂ, χ ≠ 1 := by
  have _ := Fintype.ofFinite G
  have _ : Nontrivial (MulChar G ℂ) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_mulChar_complex]; exact Fintype.one_lt_card)
  exact exists_ne (1 : MulChar G ℂ)

private theorem toEuclideanLin_naiveAlgMap_ketBra_charState {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N M : ℕ} [NeZero N] [NeZero M] (h j : Fin (N - 1) → G) (g₀ : Fin M → G)
    {χ : MulChar G ℂ} (hχ : χ ≠ 1) :
    Matrix.toEuclideanLin (naiveAlgMap G N M (ketBra (charState h 1) (charState j 1)))
      (charState (appendRel h g₀) χ) =
      if h = j then ((Fintype.card G : ℂ)⁻¹) • charState (appendRel h g₀) χ else 0 := by
  classical
  rw [naiveAlgMap_ketBra_charState, map_add, LinearMap.add_apply]
  have hphys : ((Fintype.card G : ℂ)⁻¹) • ∑ a : G, ∑ g : Fin M → G,
      ketBra (charState (appendRel h g) 1) (charState (appendRel j (fun m ↦ a * g m)) 1) ∈
      physSubalgebra G (N + M) :=
    SMulMemClass.smul_mem _ (sum_mem fun a _ ↦ sum_mem fun g _ ↦
      ketBra_charState_mem_physSubalgebra _ _)
  rw [(mem_physSubalgebra_iff.mp hphys).2 _ (charState_mem_orthogonal_physSubspace _ hχ), zero_add]
  by_cases hhj : h = j
  · subst hhj
    simp only [↓reduceIte, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
    congr 1
    rw [Finset.sum_eq_single g₀]
    · rw [toEuclideanLin_nonTrivSectorProj_charState]; simp [hχ]
    · intro g _ hg
      have hne : appendRel h g ≠ appendRel h g₀ := fun hc ↦ hg (appendRel_eq_iff.mp hc).2
      rw [toEuclideanLin_nonTrivSectorProj_charState]; simp [hne]
    · simp
  · simp [hhj]

private theorem charState_ne_zero {G : Type*} [CommGroup G] [Fintype G] {N : ℕ} [NeZero N]
    (h : Fin (N - 1) → G) (χ : MulChar G ℂ) : charState h χ ≠ 0 := fun hz ↦ by
  have hn := norm_charState h χ
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

private theorem inv_card_ne_sq {G : Type*} [Fintype G] [Nontrivial G] :
    (Fintype.card G : ℂ)⁻¹ ≠ (Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  intro hsq
  have h1 : (1 : ℂ) = (Fintype.card G : ℂ)⁻¹ := by
    calc (1 : ℂ) = (Fintype.card G : ℂ) * (Fintype.card G : ℂ)⁻¹ := (mul_inv_cancel₀ hcard).symm
      _ = (Fintype.card G : ℂ) * ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) := by
          rw [← hsq]
      _ = ((Fintype.card G : ℂ) * (Fintype.card G : ℂ)⁻¹) * (Fintype.card G : ℂ)⁻¹ := by ring
      _ = (Fintype.card G : ℂ)⁻¹ := by rw [mul_inv_cancel₀ hcard, one_mul]
  have hc : (Fintype.card G : ℂ) = 1 := inv_eq_one.mp h1.symm
  have hle : Fintype.card G ≤ 1 := by
    have : Fintype.card G = 1 := by exact_mod_cast hc
    omega
  exact (not_le.mpr Fintype.one_lt_card) hle

/-- Failure of multiplicativity for `naiveAlgMap` (`LemEmbeddingHomo`, `qrf.tex:1032`). -/
theorem naiveAlgMap_not_mul (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] [Nontrivial G]
    {N M : ℕ} [NeZero N] [NeZero M] :
    ∃ A ∈ algSubalgebra G N, ∃ B ∈ algSubalgebra G N,
      naiveAlgMap G N M (A * B) ≠ naiveAlgMap G N M A * naiveAlgMap G N M B := by
  let h₀ : Fin (N - 1) → G := fun _ ↦ 1
  let A : SystemMat G N := ketBra (charState h₀ 1) (charState h₀ 1)
  refine ⟨A, ketBra_charState_mem_algSubalgebra h₀ h₀,
    A, ketBra_charState_mem_algSubalgebra h₀ h₀, fun hmul ↦ ?_⟩
  obtain ⟨χ, hχ⟩ := exists_mulChar_ne_one G
  let g₀ : Fin M → G := fun _ ↦ 1
  have hAA : A * A = A := by simp [A, ketBra_mul_ketBra]
  have happ := congrArg (fun Z ↦ Matrix.toEuclideanLin Z (charState (appendRel h₀ g₀) χ)) hmul
  rw [hAA, toEuclideanLin_mul_apply, toEuclideanLin_naiveAlgMap_ketBra_charState h₀ h₀ g₀ hχ]
    at happ
  simp only [↓reduceIte] at happ
  rw [map_smul, toEuclideanLin_naiveAlgMap_ketBra_charState h₀ h₀ g₀ hχ,
    ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), smul_smul] at happ
  exact inv_card_ne_sq (smul_left_injective ℂ (charState_ne_zero _ _) happ)

/-- Explicit off-diagonal non-multiplicativity witness for `naiveAlgMap` when $N \ge 2$
(`qrf.tex:1042`). -/
theorem naiveAlgMap_not_mul_offDiag {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Nontrivial G] {N M : ℕ} [NeZero N] [NeZero M] {h j : Fin (N - 1) → G} (hhj : h ≠ j) :
    naiveAlgMap G N M (ketBra (charState h 1) (charState j 1)) *
      naiveAlgMap G N M (ketBra (charState j 1) (charState h 1)) ≠
      naiveAlgMap G N M (ketBra (charState h 1) (charState h 1)) := by
  intro heq
  obtain ⟨χ, hχ⟩ := exists_mulChar_ne_one G
  let g₀ : Fin M → G := fun _ ↦ 1
  have happ := congrArg (fun Z ↦ Matrix.toEuclideanLin Z (charState (appendRel h g₀) χ)) heq
  rw [toEuclideanLin_mul_apply, toEuclideanLin_naiveAlgMap_ketBra_charState h h g₀ hχ] at happ
  have hjh : naiveAlgMap G N M (ketBra (charState j 1) (charState h 1)) ∈
      physSubalgebra G (N + M) := by
    rw [naiveAlgMap_ketBra_charState,
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hhj.symm), add_zero]
    exact SMulMemClass.smul_mem _ (sum_mem fun a _ ↦ sum_mem fun g _ ↦
      ketBra_charState_mem_physSubalgebra _ _)
  rw [(mem_physSubalgebra_iff.mp hjh).2 _ (charState_mem_orthogonal_physSubspace _ hχ),
    map_zero] at happ
  simp only [↓reduceIte] at happ
  have hnz : ((Fintype.card G : ℂ)⁻¹) • charState (appendRel h g₀) χ ≠ 0 :=
    smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (charState_ne_zero _ _)
  exact hnz happ.symm

/-- Failure of multiplicativity for the analogous naive map on $\mathcal{A}_{\mathrm{inv}}$
(`qrf.tex:1046`). -/
theorem invTwirlSym_tensorMat_one_not_mul (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    [Nontrivial G] {N M : ℕ} [NeZero N] [NeZero M] :
    ∃ A ∈ invSubalgebra G N, ∃ B ∈ invSubalgebra G N,
      invTwirlSym G (N + M) (tensorMat (A * B) 1) ≠
        invTwirlSym G (N + M) (tensorMat A 1) * invTwirlSym G (N + M) (tensorMat B 1) := by
  classical
  let h₀ : Fin (N - 1) → G := fun _ ↦ 1
  let A : SystemMat G N := ketBra (charState h₀ 1) (charState h₀ 1)
  have hAinv : A ∈ invSubalgebra G N :=
    mem_invSubalgebra_of_mem_algSubalgebra (ketBra_charState_mem_algSubalgebra h₀ h₀)
  refine ⟨A, hAinv, A, hAinv, fun hmul ↦ ?_⟩
  obtain ⟨χ, hχ⟩ := exists_mulChar_ne_one G
  let g₀ : Fin M → G := fun _ ↦ 1
  let l₀ := appendRel h₀ g₀
  have hcoeff : ⟪charState l₀ χ, Matrix.toEuclideanLin (tensorMat A 1) (charState l₀ χ)⟫_ℂ =
      (Fintype.card G : ℂ)⁻¹ := by
    rw [tensorMat_ketBra_charState_one, map_smul, LinearMap.smul_apply, inner_smul_right]
    simp only [map_sum, LinearMap.sum_apply, inner_sum]
    have hg₁ (g₁ : G) : ∑ g₂ : G, ∑ m : Fin M → G, ⟪charState l₀ χ, Matrix.toEuclideanLin
        (ketBra (configKet (configOfRel g₁ (appendRel h₀ (fun l ↦ g₁⁻¹ * m l))))
          (configKet (configOfRel g₂ (appendRel h₀ (fun l ↦ g₂⁻¹ * m l)))))
        (charState l₀ χ)⟫_ℂ = (Fintype.card G : ℂ)⁻¹ := by
      rw [Finset.sum_eq_single g₁]
      · rw [Finset.sum_eq_single (fun l ↦ g₁ * g₀ l)]
        · have hl : appendRel h₀ (fun l ↦ g₁⁻¹ * (g₁ * g₀ l)) = l₀ := by ext k; simp [l₀]
          rw [toEuclideanLin_ketBra, inner_smul_right, hl,
            ← inner_conj_symm (configKet (configOfRel g₁ l₀)) (charState l₀ χ),
            inner_charState_configKet_configOfRel l₀ χ g₁ l₀]
          simp only [↓reduceIte, map_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
            ← RCLike.star_def, MulChar.star_apply_complex]
          have hsq : (Real.sqrt (Fintype.card G) : ℂ)⁻¹ *
              (Real.sqrt (Fintype.card G) : ℂ)⁻¹ = (Fintype.card G : ℂ)⁻¹ := by
            rw [← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
          have hχg : χ⁻¹ g₁ * χ g₁ = 1 := by
            rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (Group.isUnit g₁)]
          calc (Real.sqrt (Fintype.card G) : ℂ)⁻¹ * χ⁻¹ g₁ *
              ((Real.sqrt (Fintype.card G) : ℂ)⁻¹ * χ g₁)
            = ((Real.sqrt (Fintype.card G) : ℂ)⁻¹ * (Real.sqrt (Fintype.card G) : ℂ)⁻¹) *
                (χ⁻¹ g₁ * χ g₁) := by ring
            _ = (Fintype.card G : ℂ)⁻¹ := by rw [hsq, hχg, mul_one]
        · intro m _ hm
          have hne : appendRel h₀ (fun l ↦ g₁⁻¹ * m l) ≠ l₀ := fun hc ↦ hm <| by
            have he := (appendRel_eq_iff.mp hc).2
            ext l; have := congrFun he l
            calc m l = g₁ * (g₁⁻¹ * m l) := by simp
              _ = g₁ * g₀ l := by rw [this]
          rw [toEuclideanLin_ketBra, inner_smul_right, inner_charState_configKet_configOfRel,
            ite_eq_right_iff.mpr (fun he ↦ absurd he.symm hne), mul_zero]
        · simp
      · intro g₂ _ hg₂
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [toEuclideanLin_ketBra, inner_smul_right, inner_charState_configKet_configOfRel,
          ← inner_conj_symm (configKet (configOfRel g₂ _)) (charState l₀ χ),
          inner_charState_configKet_configOfRel]
        by_cases h1 : l₀ = appendRel h₀ (fun l ↦ g₁⁻¹ * m l)
        · have hm1 := (appendRel_eq_iff.mp h1.symm).2
          have h2 : appendRel h₀ (fun l ↦ g₂⁻¹ * m l) ≠ l₀ := fun hc ↦ by
            have h0 := congrFun ((appendRel_eq_iff.mp hc).2.trans hm1.symm) 0
            exact hg₂ (inv_injective (mul_right_cancel h0))
          rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h2.symm), map_zero, zero_mul]
        · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1), mul_zero]
      · simp
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp_rw [hg₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcard, one_mul]
  have heval : Matrix.toEuclideanLin (invTwirlSym G (N + M) (tensorMat A 1)) (charState l₀ χ) =
      ((Fintype.card G : ℂ)⁻¹) • charState l₀ χ := by
    rw [invTwirlSym_eq_decomp, map_add, LinearMap.add_apply,
      (mem_physSubalgebra_iff.mp (physSuperop_mem_physSubalgebra _)).2 _
        (charState_mem_orthogonal_physSubspace _ hχ),
      zero_add, map_sum, LinearMap.sum_apply, Finset.sum_eq_single l₀]
    · rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single χ]
      · rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra, inner_charState_self,
          one_smul, hcoeff]
      · intro χ' _ hχ'
        rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra,
          inner_charState_of_ne (Or.inr hχ'), zero_smul, smul_zero]
      · simp [hχ]
    · intro l _ hl
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun χ' _ ↦ by
        rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra,
          inner_charState_of_ne (Or.inl hl), zero_smul, smul_zero]
    · simp
  have hAA : A * A = A := by simp [A, ketBra_mul_ketBra]
  have happ := congrArg (fun Z ↦ Matrix.toEuclideanLin Z (charState l₀ χ)) hmul
  rw [hAA, toEuclideanLin_mul_apply, heval, map_smul, heval, smul_smul] at happ
  exact inv_card_ne_sq (smul_left_injective ℂ (charState_ne_zero _ _) happ)

/-! ### Class of invariant traces ${\rm Trinv}_{(M)}^U$ (`LemTrinvFinal`, `qrf.tex:1056-1072`) -/

/-- The symmetry-indexed invariant trace $\mathrm{Trinv}_{(M)}^U := (\Phi^U)^\dagger$ defined as
the Hilbert-Schmidt adjoint of `symAlgEmbedFull M U hU`. -/
noncomputable def invTrace {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U) :
    SystemMat G (N + M) →ₗ[ℂ] SystemMat G N :=
  hsAdjoint (symAlgEmbedFull M U hU)

/-- Defining equality of `invTrace`. -/
theorem invTrace_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U) :
    invTrace M U hU = hsAdjoint (symAlgEmbedFull M U hU) := by
  rfl

/-- `invTrace M U hU` commutes with Hermitian conjugation. -/
@[simp]
theorem invTrace_conjTranspose {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (ρ : SystemMat G (N + M)) :
    invTrace M U hU ρᴴ = (invTrace M U hU ρ)ᴴ :=
  (hsAdjoint_conjTranspose (symAlgEmbedFull M U hU)
    (symAlgEmbedFull_conjTranspose M U hU) ρ).symm

/-- `invTrace M U hU` is trace-preserving. -/
@[simp]
theorem trace_invTrace {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (ρ : SystemMat G (N + M)) :
    (invTrace M U hU ρ).trace = ρ.trace := by
  have htr := trace_mul_hsAdjoint (symAlgEmbedFull M U hU)
    (symAlgEmbedFull_conjTranspose M U hU) 1 ρ
  rw [symAlgEmbedFull_one, one_mul, one_mul] at htr
  exact htr.symm

/-- Explicit character and sector expansion of $\mathrm{Trinv}_{(M)}^U(\rho)$ (`qrf.tex:1061`). -/
theorem invTrace_eq_sum {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (ρ : SystemMat G (N + M)) :
    invTrace M U hU ρ =
      ∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
        (∑ g : Fin M → G,
          ⟪charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1,
            Matrix.toEuclideanLin ρ
              (charState (appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m)) 1)⟫_ℂ) •
          ketBra (charState h 1) (charState j 1) +
      ∑ h : Fin (N - 1) → G,
        (∑ g : Fin M → G,
          (nonTrivSectorProj (appendRel h g) * ρ).trace / ((Fintype.card G : ℂ) - 1)) •
          nonTrivSectorProj h := by
  refine eq_of_forall_hsInner_left fun A ↦ ?_
  rw [invTrace_def, hsInner_hsAdjoint_right, hsInner_def, ← symAlgEmbedFull_conjTranspose,
    symAlgEmbedFull_apply, add_mul, Matrix.trace_add, hsInner_add_right]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp_rw [Finset.sum_mul, Matrix.trace_sum, hsInner_sum_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, hsInner_smul_right]
    have hcoeff : ⟪charState j 1, Matrix.toEuclideanLin Aᴴ (charState h 1)⟫_ℂ =
        hsInner A (ketBra (charState h 1) (charState j 1)) := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        ← inner_conj_symm, ← hsInner_ketBra_left, ← hsInner_conj_symm]
      simp
    rw [hcoeff, mul_comm]
    congr 1
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← ketBra_conjTranspose, ← hsInner_def, hsInner_ketBra_left]
  · by_cases hG : Fintype.card G ≤ 1
    · simp [hG, nonTrivSectorProj_eq_zero_of_card_le_one hG]
    · simp only [hG, ↓reduceIte, Finset.sum_mul, Matrix.trace_sum, hsInner_sum_right]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, hsInner_smul_right,
        Finset.sum_mul, Matrix.trace_sum]
      have hA : (nonTrivSectorProj h * Aᴴ).trace = hsInner A (nonTrivSectorProj h) := by
        rw [hsInner_def, Matrix.trace_mul_comm]
      rw [hA, mul_comm, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [div_eq_mul_inv]
      ring

/-- `invTrace M U hU` maps every operator into $\mathcal{A}_{\mathrm{alg}}^{(N)}$. -/
theorem invTrace_mem_algSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (ρ : SystemMat G (N + M)) :
    invTrace M U hU ρ ∈ algSubalgebra G N := by
  rw [invTrace_eq_sum, mem_algSubalgebra_iff]
  refine ⟨_, sum_mem fun h _ ↦ sum_mem fun j _ ↦
    SMulMemClass.smul_mem _ (ketBra_charState_mem_physSubalgebra h j), _, rfl⟩

/-- `invTrace M U hU` maps every operator into $\mathcal{A}_{\mathrm{inv}}^{(N)}$. -/
theorem invTrace_mem_invSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (ρ : SystemMat G (N + M)) :
    invTrace M U hU ρ ∈ invSubalgebra G N :=
  mem_invSubalgebra_of_mem_algSubalgebra (invTrace_mem_algSubalgebra M U hU ρ)

/-- Composing `invTrace` after `symAlgEmbedFull` scales $\Pi_{\mathrm{alg}}^{(N)}$ by
$|\mathcal{G}|^M$. -/
theorem invTrace_symAlgEmbedFull {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (X : SystemMat G N) :
    invTrace M U hU (symAlgEmbedFull M U hU X) = (Fintype.card G ^ M : ℂ) • algProj G N X := by
  classical
  rw [invTrace_eq_sum, algProj_apply, smul_add]
  have hB := physSubalgebra_eq_sum_ketBra (physProj_mul_mem_physSubalgebra X)
  have hphys : ∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
      (∑ g : Fin M → G,
        ⟪charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1,
          Matrix.toEuclideanLin (symAlgEmbedFull M U hU X)
            (charState (appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m)) 1)⟫_ℂ) •
        ketBra (charState h 1) (charState j 1) =
      (Fintype.card G ^ M : ℂ) • (physProj G N * X * physProj G N) := by
    conv_rhs => rw [hB, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
    congr 1
    have hcoeff_X : ⟪charState h 1,
        Matrix.toEuclideanLin (physProj G N * X * physProj G N) (charState j 1)⟫_ℂ =
        ⟪charState h 1, Matrix.toEuclideanLin X (charState j 1)⟫_ℂ := by
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_physProj_charState]
      simp only [↓reduceIte]
      rw [← physProj_conjTranspose G N, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, toEuclideanLin_physProj_charState]
      simp only [↓reduceIte]
    rw [hcoeff_X]
    have hg (g : Fin M → G) :
        ⟪charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1,
          Matrix.toEuclideanLin (symAlgEmbedFull M U hU X)
            (charState (appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m)) 1)⟫_ℂ =
          ⟪charState h 1, Matrix.toEuclideanLin X (charState j 1)⟫_ℂ := by
      rw [symAlgEmbedFull_apply, map_add, LinearMap.add_apply, inner_add_right]
      have hz : ⟪charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1,
          Matrix.toEuclideanLin (if Fintype.card G ≤ 1 then 0 else ∑ h' : Fin (N - 1) → G,
            ((((Fintype.card G : ℂ) - 1)⁻¹ * (nonTrivSectorProj h' * X).trace) •
              ∑ g' : Fin M → G, nonTrivSectorProj (appendRel h' g')))
            (charState (appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m)) 1)⟫_ℂ = 0 := by
        split_ifs
        · simp
        · simp [map_sum, map_smul, toEuclideanLin_nonTrivSectorProj_charState]
      rw [hz, add_zero, map_sum, LinearMap.sum_apply, inner_sum, Finset.sum_eq_single h]
      · rw [map_sum, LinearMap.sum_apply, inner_sum, Finset.sum_eq_single j]
        · rw [map_smul, LinearMap.smul_apply, inner_smul_right, map_sum, LinearMap.sum_apply,
            inner_sum, Finset.sum_eq_single g]
          · simp [toEuclideanLin_ketBra]
          · intro g' _ hg'
            have hne : appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g' m) ≠
                appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m) := fun hc ↦
              hg' (funext fun m ↦ mul_left_cancel (congrFun (appendRel_eq_iff.mp hc).2 m))
            simp [toEuclideanLin_ketBra, inner_charState_of_ne (Or.inl hne)]
          · simp
        · intro j' _ hj'
          rw [map_smul, LinearMap.smul_apply, inner_smul_right, map_sum, LinearMap.sum_apply,
            inner_sum]
          have h0 : ∑ g' : Fin M → G,
              ⟪charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1,
              Matrix.toEuclideanLin (ketBra
                (charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g' m)) 1)
                (charState (appendRel j' (fun m ↦ (symCondFun hU j')⁻¹ * g' m)) 1))
                (charState (appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m)) 1)⟫_ℂ = 0 :=
            Finset.sum_eq_zero fun g' _ ↦ by
              have hne : appendRel j' (fun m ↦ (symCondFun hU j')⁻¹ * g' m) ≠
                  appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m) :=
                fun hc ↦ hj' (appendRel_eq_iff.mp hc).1
              simp [toEuclideanLin_ketBra, inner_charState_of_ne (Or.inl hne)]
          rw [h0, mul_zero]
        · simp
      · intro h' _ hh'
        rw [map_sum, LinearMap.sum_apply, inner_sum]
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, inner_smul_right, map_sum, LinearMap.sum_apply,
          inner_sum]
        have h0 : ∑ g' : Fin M → G, ⟪charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1,
            Matrix.toEuclideanLin (ketBra
              (charState (appendRel h' (fun m ↦ (symCondFun hU h')⁻¹ * g' m)) 1)
              (charState (appendRel j' (fun m ↦ (symCondFun hU j')⁻¹ * g' m)) 1))
              (charState (appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m)) 1)⟫_ℂ = 0 :=
          Finset.sum_eq_zero fun g' _ ↦ by
            have hne : appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m) ≠
                appendRel h' (fun m ↦ (symCondFun hU h')⁻¹ * g' m) :=
              fun hc ↦ hh'.symm (appendRel_eq_iff.mp hc).1
            simp [toEuclideanLin_ketBra, inner_charState_of_ne (Or.inl hne)]
        rw [h0, mul_zero]
      · simp
    simp_rw [hg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
  refine congrArg₂ (· + ·) hphys ?_
  by_cases hG : Fintype.card G ≤ 1
  · simp [hG, nonTrivSectorProj_eq_zero_of_card_le_one hG]
  · have hne := card_sub_one_ne_zero hG
    simp only [hG, ↓reduceIte, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [smul_smul]
    congr 1
    have hg (g : Fin M → G) :
        (nonTrivSectorProj (appendRel h g) * symAlgEmbedFull M U hU X).trace /
            ((Fintype.card G : ℂ) - 1) =
          ((Fintype.card G : ℂ) - 1)⁻¹ * (nonTrivSectorProj h * X).trace := by
      rw [symAlgEmbedFull_apply, mul_add, Matrix.trace_add]
      have hp : ∑ h' : Fin (N - 1) → G, ∑ j' : Fin (N - 1) → G,
          ⟪charState h' 1, Matrix.toEuclideanLin X (charState j' 1)⟫_ℂ •
            (∑ g' : Fin M → G,
              ketBra (charState (appendRel h' (fun m ↦ (symCondFun hU h')⁻¹ * g' m)) 1)
                (charState (appendRel j' (fun m ↦ (symCondFun hU j')⁻¹ * g' m)) 1)) ∈
          physSubalgebra G (N + M) :=
        sum_mem fun h' _ ↦ sum_mem fun j' _ ↦
          SMulMemClass.smul_mem _ (sum_mem fun g' _ ↦ ketBra_charState_mem_physSubalgebra _ _)
      rw [nonTrivSectorProj_mul_eq_zero_of_mem_physSubalgebra hp (appendRel h g), Matrix.trace_zero,
        zero_add, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hG), Finset.mul_sum, Matrix.trace_sum,
        Finset.sum_eq_single h]
      · rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum,
          Finset.sum_eq_single g]
        · rw [trace_nonTrivSectorProj_mul, ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc),
            mul_div_assoc, div_self hne, mul_one]
        · intro g' _ hg'
          rw [trace_nonTrivSectorProj_mul,
            ite_eq_right_iff.mpr (fun hc ↦ absurd (appendRel_eq_iff.mp hc).2 hg'.symm)]
        · simp
      · intro h' _ hh'
        rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
        have h0 : ∑ g' : Fin M → G,
            (nonTrivSectorProj (appendRel h g) * nonTrivSectorProj (appendRel h' g')).trace = 0 :=
          Finset.sum_eq_zero fun g' _ ↦ by
            rw [trace_nonTrivSectorProj_mul,
              ite_eq_right_iff.mpr (fun hc ↦ absurd (appendRel_eq_iff.mp hc).1 hh'.symm)]
        rw [h0, mul_zero]
      · simp
    simp_rw [hg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]

/-- Surjectivity of $\mathrm{Trinv}_{(M)}^U$ onto $\mathcal{A}_{\mathrm{alg}}^{(N)}$:
$\mathrm{Trinv}_{(M)}^U(\mathcal{A}_{\mathrm{alg}}^{(N+M)}) = \mathcal{A}_{\mathrm{alg}}^{(N)}$. -/
theorem image_invTrace_algSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U) :
    Set.image (invTrace M U hU) (algSubalgebra G (N + M) : Set (SystemMat G (N + M))) =
      (algSubalgebra G N : Set (SystemMat G N)) := by
  ext A
  refine ⟨fun ⟨B, _, hBA⟩ ↦ hBA ▸ invTrace_mem_algSubalgebra M U hU B, fun hA ↦ ?_⟩
  have hpow : (Fintype.card G ^ M : ℂ) ≠ 0 := by
    norm_cast; exact pow_ne_zero M Fintype.card_ne_zero
  refine ⟨((Fintype.card G ^ M : ℂ)⁻¹) • symAlgEmbedFull M U hU A,
    Subalgebra.smul_mem _ (symAlgEmbedFull_mem_algSubalgebra M U hU A) _, ?_⟩
  rw [map_smul, invTrace_symAlgEmbedFull, algProj_eq_self_iff.mpr hA, smul_smul,
    inv_mul_cancel₀ hpow, one_smul]

/-- Every invariant trace $\mathrm{Trinv}_{(M)}^U$ respects observational equivalence. -/
theorem invTrace_eq_of_obsEquiv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    {ρ σ : SystemMat G (N + M)} (hobs : ObsEquiv ρ σ) :
    invTrace M U hU ρ = invTrace M U hU σ := by
  rw [obsEquiv_iff_forall_invSubalgebra] at hobs
  refine eq_of_forall_hsInner_left fun X ↦ ?_
  rw [invTrace_def, hsInner_def, hsInner_def,
    ← trace_mul_hsAdjoint (symAlgEmbedFull M U hU) (symAlgEmbedFull_conjTranspose M U hU),
    ← trace_mul_hsAdjoint (symAlgEmbedFull M U hU) (symAlgEmbedFull_conjTranspose M U hU)]
  exact hobs _
    (mem_invSubalgebra_of_mem_algSubalgebra (symAlgEmbedFull_mem_algSubalgebra M U hU Xᴴ))

/-- Every invariant trace $\mathrm{Trinv}_{(M)}^U$ respects symmetry equivalence. -/
theorem invTrace_eq_of_symEquiv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    {ρ σ : SystemMat G (N + M)} (hsym : SymEquiv ρ σ) :
    invTrace M U hU ρ = invTrace M U hU σ :=
  invTrace_eq_of_obsEquiv M U hU hsym.obsEquiv

/-- Every invariant trace $\mathrm{Trinv}_{(M)}^U$ preserves positive semidefiniteness. -/
theorem posSemidef_invTrace {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    {ρ : SystemMat G (N + M)} (hρ : ρ.PosSemidef) :
    (invTrace M U hU ρ).PosSemidef := by
  have hdual : (symAlgChannelCP M U hU).dual (CStarMatrix.ofMatrix ρ) =
      CStarMatrix.ofMatrix (invTrace M U hU ρ) := by
    rw [CStarMatrix.ext_iff_trace_mul_left]
    intro X
    rw [CompletelyPositiveMap.trace_mul_dual, CStarMatrix.trace_def, CStarMatrix.trace_def,
      CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul, symAlgChannelCP_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, invTrace_def,
      trace_mul_hsAdjoint (symAlgEmbedFull M U hU) (symAlgEmbedFull_conjTranspose M U hU)]
  have hnonneg : 0 ≤ CStarMatrix.ofMatrix ρ := CStarMatrix.nonneg_iff_posSemidef.mpr hρ
  have hpos : 0 ≤ (symAlgChannelCP M U hU).dual (CStarMatrix.ofMatrix ρ) :=
    map_nonneg (symAlgChannelCP M U hU).dual hnonneg
  rw [hdual] at hpos
  exact CStarMatrix.nonneg_iff_posSemidef.mp hpos

end Papers.arxiv_2011_01951
