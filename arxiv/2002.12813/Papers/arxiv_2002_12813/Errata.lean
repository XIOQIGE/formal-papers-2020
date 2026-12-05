module

public import Papers.arxiv_2002_12813.CanonicalFormula
public import Papers.arxiv_2002_12813.FiniteSL2AndBraid
import Papers.arxiv_2002_12813.PolyhedralAutomorphisms
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.Modular.Relations

/-!
# Source Discrepancies and Compiling Counterexamples

This module records compiling counterexamples on canonical carriers for mathematical discrepancies
between statements or intermediate displays in `main.tex`
(`arXiv:2002.12813v1`) and the verified mathematical facts formalized in this paper.

## Main declarations

* `Papers.arxiv_2002_12813.erratum_valence_nonunitary_examples`: counterexamples showing
  `Φ_x(a) ∉ unitary ℍ[ℝ]` (and hence `∉ 2·O`) on equal or antipodal pairs `(1, 1)` and `(1, -1)`.
* `Papers.arxiv_2002_12813.erratum_fixed_lambda_cyclic_counterexample`: counterexamples showing
  the canonical formula with fixed `λ = * I σ²` fails on cyclic variants `(1, j, k, i)` and
  `(1, k, i, j)` without `Aut(Q)` conjugation.
* `Papers.arxiv_2002_12813.erratum_jordanRatio_inv_exponent`: counterexample `u = 1, v = 2`
  to `{u : v} = |v|⁻² {u, v⁻¹}` (repaired by `{u : v} = |v|² {u, v⁻¹}`).
* `Papers.arxiv_2002_12813.erratum_jordanRatio_add_left_typo`: counterexample to the
  right-hand prime typo `{u + u' : v} = {u : v} + {u : v'}`.
* `Papers.arxiv_2002_12813.erratum_no_shortExact_c2_binaryOct_binaryTet`: disproof that
  `1 → C₂ → 2·O → 2·T → 1` is short exact for any homomorphisms
  (repaired by `1 → C₂ → 2·O → Σ₄ → 1`).
* `Papers.arxiv_2002_12813.erratum_innerAutBinaryOct_not_iso_binaryTet`,
  `Papers.arxiv_2002_12813.erratum_mulAutBinaryOct_not_iso_c2_prod_binaryTet`: disproofs of
  `In(2·O) ≅ A₂₄` and `Aut(2·O) ≅ C₂ × 2·T` (repaired by `In(2·O) ≃* Σ₄` and
  `Aut(2·O) ≃* C₂ × Σ₄`).
* `Papers.arxiv_2002_12813.erratum_braid3_fullTwist_not_ker_SL2Z`: disproof that `fullTwist 3`
  generates the kernel of a surjection `𝔹₃ →* SL₂(ℤ)` (repaired by `1 → ℤ → 𝔹₃ → PSL₂(ℤ) → 1`
  with generator `fullTwist 3` and `1 → ℤ → 𝔹₃ → SL₂(ℤ) → 1` with generator `fullTwist 3 ^ 2`).
* `Papers.arxiv_2002_12813.erratum_jordanRatio_one_i_j_k_sign`: disproof of the signs on the
  two intermediate Jordan-ratio evaluations on `(1, i, j, k)`.

## Source correspondence

Formalizes counterexamples to statements in `main.tex`
(`arXiv:2002.12813v1`):
* §1.2 (lines 91–102): `erratum_valence_nonunitary_examples`,
  `erratum_fixed_lambda_cyclic_counterexample`.
* §3.2.2 (lines 332, 336): `erratum_jordanRatio_inv_exponent`,
  `erratum_jordanRatio_add_left_typo`.
* §3.4.1 (line 460): `erratum_no_shortExact_c2_binaryOct_binaryTet`.
* §3.4.3 (line 483) & §4.2.1 (lines 559–560): `erratum_innerAutBinaryOct_not_iso_binaryTet`,
  `erratum_mulAutBinaryOct_not_iso_c2_prod_binaryTet`.
* §3.5 (lines 494–496, 514–515): `erratum_braid3_fullTwist_not_ker_SL2Z`.
* §4.1 (lines 536–547): `erratum_jordanRatio_one_i_j_k_sign`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2002_12813

open scoped MatrixGroups Quaternion

/-! ### 1. Valence domain and fixed-`λ` specialization -/

/-- The valence `Φ_x(a) = 2⁻¹/² (x - a)` does not land in `unitary ℍ[ℝ]` (nor in `2·O`) when
`a = x` or `a = -x`, as witnessed by `(1, 1)` and `(1, -1)` in `Q`. -/
theorem erratum_valence_nonunitary_examples :
    valence ((1 : Quaternion.binaryDihedralUnitarySubgroup 2).1 : ℍ[ℝ])
        ((1 : Quaternion.binaryDihedralUnitarySubgroup 2).1 : ℍ[ℝ]) ∉ unitary ℍ[ℝ] ∧
      valence ((1 : Quaternion.binaryDihedralUnitarySubgroup 2).1 : ℍ[ℝ])
        ((negOneQ.1 : unitary ℍ[ℝ]) : ℍ[ℝ]) ∉ unitary ℍ[ℝ] := by
  refine ⟨?_, ?_⟩
  · rw [valence_mem_unitary_iff]
    rintro ⟨hne, _⟩
    exact hne rfl
  · rw [valence_mem_unitary_iff]
    rintro ⟨_, hneg⟩
    exact hneg (mul_one negOneQ).symm

/-- With fixed anti-automorphism `λ = * I σ²`, the canonical-formula identity fails on the
distinct non-antipodal cyclic tuples `(1, j, k, i)` and `(1, k, i, j)` in `Q`. -/
theorem erratum_fixed_lambda_cyclic_counterexample :
    jordanRatio (valence (lambdaMap 1) (lambdaMap (Quaternion.basisJ ℝ)))
        (valence (lambdaMap (Quaternion.basisK ℝ)) (lambdaMap (Quaternion.basisI ℝ))) ≠
      jordanRatio (valence 1 (Quaternion.basisI ℝ))
        (valence (Quaternion.basisJ ℝ)⁻¹ (Quaternion.basisK ℝ)) ∧
      jordanRatio (valence (lambdaMap 1) (lambdaMap (Quaternion.basisK ℝ)))
          (valence (lambdaMap (Quaternion.basisI ℝ)) (lambdaMap (Quaternion.basisJ ℝ))) ≠
        jordanRatio (valence 1 (Quaternion.basisJ ℝ))
          (valence (Quaternion.basisK ℝ)⁻¹ (Quaternion.basisI ℝ)) := by
  have hnot := not_canonicalFormulaHolds_lambdaMap_cyclic
  have h1' : (((1 : Quaternion.binaryDihedralUnitarySubgroup 2) : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 :=
    (rfl)
  have hi' : (unitIQ.1 : ℍ[ℝ]) = Quaternion.basisI ℝ := by ext <;> simp
  have hj' : (unitJQ.1 : ℍ[ℝ]) = Quaternion.basisJ ℝ := by ext <;> simp
  have hk' : (unitKQ.1 : ℍ[ℝ]) = Quaternion.basisK ℝ := by ext <;> simp
  have h1 : jordanRatio (valence (lambdaMap 1) (lambdaMap (Quaternion.basisJ ℝ)))
      (valence (lambdaMap (Quaternion.basisK ℝ)) (lambdaMap (Quaternion.basisI ℝ))) ≠
      jordanRatio (valence 1 (Quaternion.basisI ℝ))
        (valence (Quaternion.basisJ ℝ)⁻¹ (Quaternion.basisK ℝ)) := by
    intro heq
    apply hnot.1
    rw [canonicalFormulaHolds_iff]
    have hj_star : star (Quaternion.basisJ ℝ) = (Quaternion.basisJ ℝ)⁻¹ := by
      rw [inv_eq_normSq_inv_smul_star, Quaternion.normSq_basisJ, inv_one, one_smul]
    refine ⟨(re_jordanRatio_coe_Q_eq_zero_iff _ _).mp ?_,
      (re_jordanRatio_coe_Q_eq_zero_iff _ _).mp ?_,
      (re_jordanRatio_coe_Q_eq_zero_iff _ _).mp ?_,
      (re_jordanRatio_coe_Q_eq_zero_iff _ _).mp ?_, ?_⟩
    · rw [h1', hj']; simp [jordanRatio_def, jordanProd_mk]
    · rw [hk', hi']; simp [jordanRatio_def, jordanProd_mk]
    · rw [h1', hi']; simp [jordanRatio_def, jordanProd_mk]
    · rw [Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star, hj', hk']
      simp [jordanRatio_def, jordanProd_mk]
    · rw [h1', hi', hj', hk', hj_star]; exact heq
  have h2 : jordanRatio (valence (lambdaMap 1) (lambdaMap (Quaternion.basisK ℝ)))
      (valence (lambdaMap (Quaternion.basisI ℝ)) (lambdaMap (Quaternion.basisJ ℝ))) ≠
      jordanRatio (valence 1 (Quaternion.basisJ ℝ))
        (valence (Quaternion.basisK ℝ)⁻¹ (Quaternion.basisI ℝ)) := by
    intro heq
    apply hnot.2
    rw [canonicalFormulaHolds_iff]
    have hk_star : star (Quaternion.basisK ℝ) = (Quaternion.basisK ℝ)⁻¹ := by
      rw [inv_eq_normSq_inv_smul_star, Quaternion.normSq_basisK, inv_one, one_smul]
    refine ⟨(re_jordanRatio_coe_Q_eq_zero_iff _ _).mp ?_,
      (re_jordanRatio_coe_Q_eq_zero_iff _ _).mp ?_,
      (re_jordanRatio_coe_Q_eq_zero_iff _ _).mp ?_,
      (re_jordanRatio_coe_Q_eq_zero_iff _ _).mp ?_, ?_⟩
    · rw [h1', hk']; simp [jordanRatio_def, jordanProd_mk]
    · rw [hi', hj']; simp [jordanRatio_def, jordanProd_mk]
    · rw [h1', hj']; simp [jordanRatio_def, jordanProd_mk]
    · rw [Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star, hk', hi']
      simp [jordanRatio_def, jordanProd_mk]
    · rw [h1', hi', hj', hk', hk_star]; exact heq
  exact ⟨h1, h2⟩

/-! ### 2. Jordan ratio inverse exponent and left-distributivity typo -/

/-- At `u = 1` and `v = 2` (`2 ≠ 0`), `{1 : 2} = 2 ≠ 1 / 8 = |2|⁻² • {1, 2⁻¹}`, disproving
the negative-exponent identity `{u : v} = |v|⁻² {u, v⁻¹}` (the valid relation is
`jordanRatio_eq_normSq_smul_jordanProd_inv`). -/
theorem erratum_jordanRatio_inv_exponent :
    (2 : ℍ[ℝ]) ≠ 0 ∧
      jordanRatio (1 : ℍ[ℝ]) 2 ≠
        (Quaternion.normSq (2 : ℍ[ℝ]))⁻¹ • jordanProd (1 : ℍ[ℝ]) (2 : ℍ[ℝ])⁻¹ := by
  have h2ne : (2 : ℍ[ℝ]) ≠ 0 := two_mem_and_inv_two_notMem_lipschitzSubring.2.1
  refine ⟨h2ne, fun h ↦ ?_⟩
  have hre := congrArg QuaternionAlgebra.re h
  have h2coe : (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) := rfl
  have hinv : (2 : ℍ[ℝ])⁻¹ = ((1 / 2 : ℝ) : ℍ[ℝ]) := by
    apply inv_eq_of_mul_eq_one_left
    change algebraMap ℝ ℍ[ℝ] (1 / 2) * (2 : ℍ[ℝ]) = 1
    rw [h2coe]
    change algebraMap ℝ ℍ[ℝ] (1 / 2) * algebraMap ℝ ℍ[ℝ] 2 = algebraMap ℝ ℍ[ℝ] 1
    rw [← map_mul, one_div_mul_cancel (by norm_num), map_one]
  rw [jordanRatio_def, hinv, h2coe, Quaternion.star_coe] at hre
  simp only [jordanProd_mk, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
    Quaternion.imK_one, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe, Quaternion.normSq_coe, QuaternionAlgebra.re_smul, smul_eq_mul] at hre
  norm_num at hre

/-- Counterexample to the literal display `{u + u' : v} = {u : v} + {u : v'}` at
`u = 1, u' = i, v = 1, v' = j` (repaired by `jordanRatio_add_left`). -/
theorem erratum_jordanRatio_add_left_typo :
    jordanRatio (1 + Quaternion.basisI ℝ) 1 ≠
      jordanRatio 1 1 + jordanRatio 1 (Quaternion.basisJ ℝ) := by
  intro h
  have hI := congrArg QuaternionAlgebra.imI h
  simp [jordanRatio_def, jordanProd_mk] at hI

/-! ### 3. Binary octahedral quotient and automorphism groups -/

private theorem unitary_sq_eq_one_cases {q : unitary ℍ[ℝ]} (h : q ^ 2 = 1) : q = 1 ∨ q = -1 := by
  have hmul : (q : ℍ[ℝ]) * (q : ℍ[ℝ]) = 1 := by
    simpa [sq, Submonoid.coe_mul] using congrArg Subtype.val h
  have heq : (q : ℍ[ℝ]) = star (q : ℍ[ℝ]) := by
    calc (q : ℍ[ℝ]) = (star (q : ℍ[ℝ]) * (q : ℍ[ℝ])) * (q : ℍ[ℝ]) := by
          rw [(Unitary.mem_iff.mp q.2).1, one_mul]
      _ = star (q : ℍ[ℝ]) * ((q : ℍ[ℝ]) * (q : ℍ[ℝ])) := by rw [mul_assoc]
      _ = star (q : ℍ[ℝ]) := by rw [hmul, mul_one]
  have hI : (q : ℍ[ℝ]).imI = 0 := by
    have h' := congrArg QuaternionAlgebra.imI heq; simp at h'; linarith
  have hJ : (q : ℍ[ℝ]).imJ = 0 := by
    have h' := congrArg QuaternionAlgebra.imJ heq; simp at h'; linarith
  have hK : (q : ℍ[ℝ]).imK = 0 := by
    have h' := congrArg QuaternionAlgebra.imK heq; simp at h'; linarith
  have hns := (Quaternion.mem_unitary_iff_normSq_eq_one (q : ℍ[ℝ])).mp q.2
  rw [Quaternion.normSq_def', hI, hJ, hK] at hns
  rcases sq_eq_one_iff.mp (by linarith : (q : ℍ[ℝ]).re ^ 2 = 1) with hr | hr
  · exact Or.inl (Subtype.ext (by ext <;> simp [hr, hI, hJ, hK]))
  · exact Or.inr (Subtype.ext (by ext <;> simp [hr, hI, hJ, hK, Unitary.coe_neg]))

private theorem perm4_not_mulEquiv_binaryTet :
    IsEmpty (Equiv.Perm (Fin 4) ≃* Quaternion.binaryTetrahedralSubgroup) := ⟨fun e ↦ by
  let s₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let s₂ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hs₁2 : s₁ ^ 2 = 1 := by decide
  have hs₂2 : s₂ ^ 2 = 1 := by decide
  have hs₁1 : s₁ ≠ 1 := by decide
  have hs₂1 : s₂ ≠ 1 := by decide
  have hsne : s₁ ≠ s₂ := by decide
  have h1 : (e s₁).1 = -1 := by
    rcases unitary_sq_eq_one_cases (congrArg (fun x : Quaternion.binaryTetrahedralSubgroup ↦ x.1)
        (show e s₁ ^ 2 = 1 by rw [← map_pow, hs₁2, map_one])) with h | h
    · exact absurd (e.injective (Subtype.ext (h.trans (congrArg Subtype.val (map_one e).symm))))
        hs₁1
    · exact h
  have h2 : (e s₂).1 = -1 := by
    rcases unitary_sq_eq_one_cases (congrArg (fun x : Quaternion.binaryTetrahedralSubgroup ↦ x.1)
        (show e s₂ ^ 2 = 1 by rw [← map_pow, hs₂2, map_one])) with h | h
    · exact absurd (e.injective (Subtype.ext (h.trans (congrArg Subtype.val (map_one e).symm))))
        hs₂1
    · exact h
  exact hsne (e.injective (Subtype.ext (h1.trans h2.symm)))⟩

private theorem zmod2_eq (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem c2_eq_cases (c : Multiplicative (ZMod 2)) :
    c = 1 ∨ c = Multiplicative.ofAdd 1 := by
  rcases Multiplicative.ofAdd.surjective c with ⟨z, rfl⟩
  rcases zmod2_eq z with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- There is no group extension `1 → C₂ → 2·O → 2·T → 1` (repaired by
`binaryOctPerm4Extension`: `1 → C₂ → 2·O → Σ₄ → 1`). -/
theorem erratum_no_shortExact_c2_binaryOct_binaryTet :
    IsEmpty (GroupExtension (Multiplicative (ZMod 2))
      Quaternion.binaryOctahedralSubgroup Quaternion.binaryTetrahedralSubgroup) := ⟨fun S ↦ by
  let x := S.inl (Multiplicative.ofAdd 1)
  have hx1 : x ≠ 1 := fun hx ↦ by
    have h0 : Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
      S.inl_injective (hx.trans (map_one S.inl).symm)
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) h0
  have hxsq : x ^ 2 = 1 := by
    rw [← map_pow, show Multiplicative.ofAdd (1 : ZMod 2) ^ 2 = 1 by rw [sq, ← ofAdd_add]; rfl,
      map_one]
  have hxneg : x = c2ToBinaryOct (Multiplicative.ofAdd 1) := by
    rcases unitary_sq_eq_one_cases (congrArg Subtype.val hxsq) with h1 | hneg
    · exact absurd (Subtype.ext h1) hx1
    · exact Subtype.ext (hneg.trans coe_c2ToBinaryOct_one.symm)
  have hrange : S.inl.range = binaryOctToPerm4.ker := by
    rw [← binaryOctPerm4Extension_rightHom, ← binaryOctPerm4Extension.range_inl_eq_ker_rightHom,
      binaryOctPerm4Extension_inl]
    ext g
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      rcases c2_eq_cases c with rfl | rfl
      · exact ⟨1, (map_one c2ToBinaryOct).trans (map_one S.inl).symm⟩
      · exact ⟨Multiplicative.ofAdd 1, hxneg.symm⟩
    · rintro ⟨c, rfl⟩
      rcases c2_eq_cases c with rfl | rfl
      · exact ⟨1, (map_one S.inl).trans (map_one c2ToBinaryOct).symm⟩
      · exact ⟨Multiplicative.ofAdd 1, hxneg⟩
  have hker : binaryOctPerm4Extension.rightHom.ker = S.inl.range := by
    rw [binaryOctPerm4Extension_rightHom, hrange]
  have he : Equiv.Perm (Fin 4) ≃* Quaternion.binaryTetrahedralSubgroup :=
    (binaryOctPerm4Extension.quotientKerRightHomEquivRight.symm.trans
      (QuotientGroup.quotientMulEquivOfEq hker)).trans S.quotientRangeInlEquivRight
  exact perm4_not_mulEquiv_binaryTet.false he⟩

/-- The inner automorphism group `In(2·O)` is not isomorphic to `2·T` (`A₂₄`)
(repaired by `innerAutBinaryOctEquivPerm4`: `In(2·O) ≃* Σ₄`). -/
theorem erratum_innerAutBinaryOct_not_iso_binaryTet :
    IsEmpty (MulAut.innerAut Quaternion.binaryOctahedralSubgroup ≃*
      Quaternion.binaryTetrahedralSubgroup) := ⟨fun e ↦
  perm4_not_mulEquiv_binaryTet.false (innerAutBinaryOctEquivPerm4.symm.trans e)⟩

private theorem perm4_eq_one_of_comm_swaps :
    ∀ σ : Equiv.Perm (Fin 4),
      (Equiv.swap 0 1 * σ = σ * Equiv.swap 0 1 ∧
        Equiv.swap 1 2 * σ = σ * Equiv.swap 1 2 ∧
        Equiv.swap 2 3 * σ = σ * Equiv.swap 2 3) → σ = 1 := by
  decide

private theorem perm4_center_eq_bot : Subgroup.center (Equiv.Perm (Fin 4)) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  have hm := Subgroup.mem_center_iff.mp hσ
  exact perm4_eq_one_of_comm_swaps σ ⟨hm (Equiv.swap 0 1), hm (Equiv.swap 1 2), hm (Equiv.swap 2 3)⟩

/-- The automorphism group `Aut(2·O)` is not isomorphic to `C₂ × 2·T`
(repaired by `mulAutBinaryOctEquivC2ProdPerm4`: `Aut(2·O) ≃* C₂ × Σ₄`). -/
theorem erratum_mulAutBinaryOct_not_iso_c2_prod_binaryTet :
    IsEmpty (MulAut Quaternion.binaryOctahedralSubgroup ≃*
      Multiplicative (ZMod 2) × Quaternion.binaryTetrahedralSubgroup) := ⟨fun e ↦ by
  let e' : Multiplicative (ZMod 2) × Equiv.Perm (Fin 4) ≃*
      Multiplicative (ZMod 2) × Quaternion.binaryTetrahedralSubgroup :=
    mulAutBinaryOctEquivC2ProdPerm4.symm.trans e
  let Z₁ := Subgroup.center (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4))
  let Z₂ := Subgroup.center (Multiplicative (ZMod 2) × Quaternion.binaryTetrahedralSubgroup)
  have heZ : Nat.card Z₁ = Nat.card Z₂ := by
    refine Nat.card_congr ⟨fun p ↦ ⟨e' p.1, ?_⟩, fun q ↦ ⟨e'.symm q.1, ?_⟩,
      fun p ↦ Subtype.ext (e'.symm_apply_apply p.1), fun q ↦ Subtype.ext (e'.apply_symm_apply q.1)⟩
    · rw [Subgroup.mem_center_iff]; intro y
      simpa [map_mul] using congrArg e' (Subgroup.mem_center_iff.mp p.2 (e'.symm y))
    · rw [Subgroup.mem_center_iff]; intro x
      simpa [map_mul] using congrArg e'.symm (Subgroup.mem_center_iff.mp q.2 (e' x))
  have hle2 : Nat.card Z₁ ≤ 2 := by
    let f : Z₁ → ZMod 2 := fun p ↦ Multiplicative.toAdd p.1.1
    have hf : Function.Injective f := fun p q hpq ↦ by
      have hp1 : p.1.1 = q.1.1 := Multiplicative.toAdd.injective hpq
      have hsnd : ∀ r : Z₁, r.1.2 = 1 := fun r ↦ by
        rw [← Subgroup.mem_bot, ← perm4_center_eq_bot, Subgroup.mem_center_iff]
        intro τ
        exact congrArg Prod.snd (Subgroup.mem_center_iff.mp r.2 (1, τ))
      exact Subtype.ext (Prod.ext hp1 ((hsnd p).trans (hsnd q).symm))
    have hc := Nat.card_le_card_of_injective f hf
    rwa [card_zmod (by omega)] at hc
  have h4le : 4 ≤ Nat.card Z₂ := by
    let negT : Quaternion.binaryTetrahedralSubgroup :=
      ⟨-1, Quaternion.neg_one_mem_binaryTetrahedralSubgroup⟩
    have hnegT_mem : negT ∈ Subgroup.center Quaternion.binaryTetrahedralSubgroup := by
      rw [center_binaryTetrahedralSubgroup]
      exact ⟨Multiplicative.ofAdd 1, Subtype.ext coe_c2ToBinaryTet_one⟩
    have hmem : ∀ (c : Multiplicative (ZMod 2)) (z : Quaternion.binaryTetrahedralSubgroup),
        z ∈ Subgroup.center Quaternion.binaryTetrahedralSubgroup → (c, z) ∈ Z₂ := fun c z hz ↦ by
      rw [Subgroup.mem_center_iff]; rintro ⟨c', g'⟩
      exact Prod.ext (mul_comm _ _) (Subgroup.mem_center_iff.mp hz g')
    let g : ZMod 2 × ZMod 2 → Z₂ := fun p ↦
      ⟨(Multiplicative.ofAdd p.1, if p.2 = 0 then 1 else negT), by
        split_ifs
        · exact hmem _ _ (one_mem _)
        · exact hmem _ _ hnegT_mem⟩
    have hg : Function.Injective g := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
      have ha : a₁ = a₂ := Multiplicative.ofAdd.injective (congrArg (fun x : Z₂ ↦ x.1.1) hab)
      have hb : b₁ = b₂ := by
        have h2 := congrArg (fun x : Z₂ ↦ ((x.1.2 : unitary ℍ[ℝ]) : ℍ[ℝ]).re) hab
        rcases zmod2_eq b₁ with rfl | rfl <;> rcases zmod2_eq b₂ with rfl | rfl
        · rfl
        · simp [g, negT, Unitary.coe_neg] at h2; linarith
        · simp [g, negT, Unitary.coe_neg] at h2; linarith
        · rfl
      exact Prod.ext ha hb
    have hc := Nat.card_le_card_of_injective g hg
    rwa [Nat.card_prod, card_zmod (by omega)] at hc
  omega⟩

/-! ### 4. Three-strand braid kernel over `SL₂(ℤ)` -/

private theorem sl2Z_sq_eq_one_cases {M : Matrix.SpecialLinearGroup (Fin 2) ℤ} (h : M ^ 2 = 1) :
    M = 1 ∨ M = -1 := by
  have hinv : M = M⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [sq] using h)
  have h01 : M 0 1 = 0 := by
    have := congrFun (congrFun (congrArg Subtype.val hinv) 0) 1
    rw [Matrix.SpecialLinearGroup.inv_apply_zero_one] at this; omega
  have h10 : M 1 0 = 0 := by
    have := congrFun (congrFun (congrArg Subtype.val hinv) 1) 0
    rw [Matrix.SpecialLinearGroup.inv_apply_one_zero] at this; omega
  have h11 : M 0 0 = M 1 1 := by
    have := congrFun (congrFun (congrArg Subtype.val hinv) 0) 0
    rwa [Matrix.SpecialLinearGroup.inv_apply_zero_zero] at this
  have hdet := M.2
  rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero, ← h11] at hdet
  have h00_cases : M 0 0 = 1 ∨ M 0 0 = -1 := by
    have hsq : M 0 0 ^ 2 = 1 := by simpa [sq] using hdet
    exact sq_eq_one_iff.mp hsq
  rcases h00_cases with h00 | h00
  · left; apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [h00, h01, h10, ← h11]
  · right; apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [h00, h01, h10, ← h11]

/-- The full twist `fullTwist 3` does not generate the kernel of any surjective homomorphism
`𝔹₃ →* SL₂(ℤ)` (repaired by `braid3ToPSL2ZExtension` with codomain `PSL₂(ℤ)` and
`braid3ToSL2ZExtension` with kernel generated by `fullTwist 3 ^ 2`). -/
theorem erratum_braid3_fullTwist_not_ker_SL2Z :
    braid3ToSL2Z (TauCeti.BraidGroup.fullTwist 3) ≠ 1 ∧
      ¬ ∃ S : GroupExtension (Multiplicative ℤ) (TauCeti.BraidGroup 3)
          (Matrix.SpecialLinearGroup (Fin 2) ℤ),
        S.inl = braid3FullTwistHom := by
  refine ⟨?_, ?_⟩
  · rw [braid3ToSL2Z_fullTwist]
    intro h
    have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp at h00
  · rintro ⟨S, hS⟩
    have hle : Subgroup.zpowers (TauCeti.BraidGroup.fullTwist 3) ≤ S.rightHom.ker := by
      intro _ hx
      rw [Subgroup.mem_zpowers_iff] at hx
      rcases hx with ⟨k, rfl⟩
      rw [← braid3FullTwistHom_ofAdd, ← hS]
      exact S.range_inl_eq_ker_rightHom.le ⟨Multiplicative.ofAdd k, rfl⟩
    let f : PSL(2, ℤ) →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      (QuotientGroup.lift (Subgroup.zpowers (TauCeti.BraidGroup.fullTwist 3)) S.rightHom hle).comp
        TauCeti.BraidGroup.quotientFullTwistEquivPSL2Z.symm.toMonoidHom
    have hf_toPSL : ∀ b : TauCeti.BraidGroup 3, f (TauCeti.BraidGroup.toPSL2Z b) = S.rightHom b :=
      fun b ↦ by
        have hmk : TauCeti.BraidGroup.quotientFullTwistEquivPSL2Z.symm
            (TauCeti.BraidGroup.toPSL2Z b) = QuotientGroup.mk b := by
          rw [← TauCeti.BraidGroup.quotientFullTwistEquivPSL2Z_mk b, MulEquiv.symm_apply_apply]
        dsimp only [f]
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hmk, QuotientGroup.lift_mk]
    have hfS_sq : (f (ModularGroup.S : PSL(2, ℤ))) ^ 2 = 1 := by
      rw [← map_pow, TauCeti.ModularGroup.coe_S_sq, map_one]
    have hfS_center : f (ModularGroup.S : PSL(2, ℤ)) ∈
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
      rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
      exact sl2Z_sq_eq_one_cases hfS_sq
    -- Every `f [γ]` lies in the closure of two commuting elements, so `SL(2, ℤ)` is commutative,
    -- contradicting `S * T ≠ T * S`.
    have hcomm_range : ∀ x y : Matrix.SpecialLinearGroup (Fin 2) ℤ, x * y = y * x := by
      let A := Subgroup.closure
        ({f (ModularGroup.S : PSL(2, ℤ)), f (ModularGroup.T * ModularGroup.S : PSL(2, ℤ))} :
          Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))
      have hA_comm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
        intro a ha b hb
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ ha
        · rintro g (rfl | rfl)
          · exact (Subgroup.mem_center_iff.mp hfS_center b).symm
          · refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hb
            · rintro u (rfl | rfl)
              · exact Subgroup.mem_center_iff.mp hfS_center _
              · rfl
            · simp
            · intro u v _ _ hu hv; rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
            · intro u _ hu
              rw [mul_inv_eq_iff_eq_mul, mul_assoc, hu, ← mul_assoc, inv_mul_cancel, one_mul]
        · simp
        · intro u v _ _ hu hv; rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
        · intro u _ hu; rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hu, mul_assoc, mul_inv_cancel,
            mul_one]
      have hsurj_A : ∀ z : Matrix.SpecialLinearGroup (Fin 2) ℤ, z ∈ A := fun z ↦ by
        obtain ⟨b, rfl⟩ := S.rightHom_surjective z
        obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (TauCeti.BraidGroup.toPSL2Z b)
        rw [← hf_toPSL b, ← hγ]
        have hγc : γ ∈ Subgroup.closure
            ({ModularGroup.S, ModularGroup.T * ModularGroup.S} :
              Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) := by
          rw [TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S]
          trivial
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hγc
        · rintro g (rfl | rfl)
          · exact Subgroup.subset_closure (Set.mem_insert _ _)
          · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        · change f (1 : PSL(2, ℤ)) ∈ A; rw [map_one]; exact one_mem _
        · intro u v _ _ hu hv
          change f ((u * v : Matrix.SpecialLinearGroup (Fin 2) ℤ) : PSL(2, ℤ)) ∈ A
          rw [QuotientGroup.mk_mul, map_mul]; exact mul_mem hu hv
        · intro u _ hu
          change f ((u⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : PSL(2, ℤ)) ∈ A
          rw [QuotientGroup.mk_inv, map_inv]; exact inv_mem hu
      intro x y
      exact hA_comm x (hsurj_A x) y (hsurj_A y)
    have hST := congrFun
      (congrFun (congrArg Subtype.val (hcomm_range ModularGroup.S ModularGroup.T)) 0) 0
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ModularGroup.coe_T,
      Matrix.mul_apply, Fin.sum_univ_two] at hST

/-! ### 5. Intermediate Jordan-ratio signs in the `(1, i, j, k)` evaluation -/

/-- The intermediate Jordan ratios on `(1, i, j, k)` carry opposite signs to `(1/2)(j - k)` and
`-(1/2)(i + j)` because `{1 : q} = {1, q*} = -q` for pure imaginary `q`; both signs cancel under
`λ` so `canonicalFormula_basis` still holds. -/
theorem erratum_jordanRatio_one_i_j_k_sign :
    jordanRatio (valence 1 (Quaternion.basisI ℝ))
        (valence (Quaternion.basisJ ℝ) (Quaternion.basisK ℝ)) ≠
      (1 / 2 : ℝ) • (Quaternion.basisJ ℝ - Quaternion.basisK ℝ) ∧
    jordanRatio (valence 1 (Quaternion.basisK ℝ))
        (valence (Quaternion.basisI ℝ)⁻¹ (Quaternion.basisJ ℝ)) ≠
      -(1 / 2 : ℝ) • (Quaternion.basisI ℝ + Quaternion.basisJ ℝ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [jordanRatio_valence_one_i_j_k] at h
    have hJ := congrArg QuaternionAlgebra.imJ h
    simp at hJ
    linarith
  · rw [jordanRatio_valence_one_k_inv_i_j] at h
    have hI := congrArg QuaternionAlgebra.imI h
    simp at hI
    linarith

end Papers.arxiv_2002_12813
