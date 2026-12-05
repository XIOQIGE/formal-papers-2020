module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Vladimir Belavin, Gleb
   Koshevoy, "Periods of the multiple Berglund–Hübsch–Krawitz mirrors", arXiv:2012.03320
   (arXiv:2012.03320v2), https://arxiv.org/abs/2012.03320, DOI:
   https://doi.org/10.1007/s11005-021-01439-5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03320.MirrorBijection

/-!
# Loop–Chain Mirror Period Coincidence

Canonical loop–chain mirror chiral equivalence `mirrorLoopChainChiralEquiv`, mirror Hodge number
equality $\bar{h}(1) = \bar{h}(2)$, repaired Belavin–Eremin pairing equivalence `\eqref{SR}`
with Row 4 cardinality separation, resonance cone coincidence, and equality of formal and analytic
Berglund–Hübsch–Krawitz period series for five-variable Calabi–Yau orbifolds (all 111 pairs of
Appendix Table 1) and arbitrary odd-dimensional generalizations ($n \ge 5$), formalized from
`arXiv:2012.03320v2` (`revised_version.tex`, Sections 3--4 and
Appendix Table 1) under standard Lean axioms.

## Main declarations

- **Canonical mirror chiral equivalence & Hodge number equality**:
  `mirrorLoopChainChiralEquiv`,
  `card_mirrorLoopChiralExponents_eq_card_mirrorChainChiralExponents`,
  `finrank_invariantWeightedJacobianPiece_loopTranspose_eq_chainTranspose`,
  `finrank_invariantChiralRingSubmodule_loopTranspose_eq_chainTranspose`.
- **Repaired pairing equivalence `\eqref{SR}` & Row 4 pairing-multiset witness**:
  `bhkPairing_common_vector_eq`, `bhkPairing_transpose_common_vector_eq`,
  `row4_no_pairing_preserving_bijection`.
- **Resonance cone & main loop–chain mirror period coincidence**:
  `mirrorPeriodExponentCone_eq`, `loop_chain_mirror_bhkPeriodPowerSeries_eq`,
  `loop_chain_mirror_bhkPeriodAnalytic_eq`,
  `loop_chain_mirror_fundamentalPeriod_summable_and_eq`,
  `section4_general_odd_n_mirror_period_coincidence`, `table1Rows_mirror_period_coincidence`,
  `row5_quintic_nonzero_psi_period_coincidence`.
-/

public section

namespace Papers.arxiv_2012_03320

open Matrix MvPolynomial

section MirrorChiralEquivalence
/-- **Canonical loop–chain mirror chiral exponent bijection**: for odd $n \ge 5$,
`loopToChainMirrorExponent aL d` and `chainToLoopMirrorExponent aL aC` form an explicit `Equiv`
between `mirrorLoopChiralExponents aL (m * (loopExponentMatrix aL)ᵀ.clearedWeightDegree)` and
`mirrorChainChiralExponents aC (m * (chainExponentMatrix aC)ᵀ.clearedWeightDegree)`. -/
noncomputable def mirrorLoopChainChiralEquiv {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (m : ℕ) :
    mirrorLoopChiralExponents aL (m * (loopExponentMatrix aL)ᵀ.clearedWeightDegree) ≃
      mirrorChainChiralExponents aC (m * (chainExponentMatrix aC)ᵀ.clearedWeightDegree) where
  toFun T := ⟨loopToChainMirrorExponent aL d T.1,
    loopToChainMirrorExponent_mem_mirrorChainChiralExponents hn hn_odd hk_pos hk_last hd haL haC
      hL hC m T.2⟩
  invFun T' := ⟨chainToLoopMirrorExponent aL aC T'.1,
    chainToLoopMirrorExponent_mem_mirrorLoopChiralExponents hn hn_odd hk_pos hk_last hd haL haC
      hL hC m T'.2⟩
  left_inv T := Subtype.ext
    (chainToLoopMirrorExponent_loopToChainMirrorExponent hn hn_odd hk_pos hk_last hd haL haC
      hL hC T.2)
  right_inv T' := Subtype.ext
    (loopToChainMirrorExponent_chainToLoopMirrorExponent hn hn_odd hk_pos hk_last hd haL haC
      hL hC T'.2)

/-- Equality of cardinalities of mirror loop and mirror chain chiral exponent finsets at every
degree multiple $m \bar{d}$ for odd $n \ge 5$. -/
theorem card_mirrorLoopChiralExponents_eq_card_mirrorChainChiralExponents {n : ℕ} (hn : 4 ≤ n)
    (hn_odd : Odd n) {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (m : ℕ) :
    (mirrorLoopChiralExponents aL (m * (loopExponentMatrix aL)ᵀ.clearedWeightDegree)).card =
      (mirrorChainChiralExponents aC (m * (chainExponentMatrix aC)ᵀ.clearedWeightDegree)).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr
    (mirrorLoopChainChiralEquiv hn hn_odd hk_pos hk_last hd haL haC hL hC m)

/-- Equality of dimensions of $\mathrm{SL}$-invariant weighted Jacobian pieces of the mirror loop
and mirror chain orbifolds at degree multiple $m \bar{d}$ for odd $n \ge 5$. -/
theorem finrank_invariantWeightedJacobianPiece_loopTranspose_eq_chainTranspose {n : ℕ}
    (hn : 4 ≤ n) (hn_odd : Odd n) {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (m : ℕ) :
    let hML := (isNonsingularExponent_transpose_iff _).mpr
      (isNonsingularExponent_loopExponentMatrix (by omega) haL)
    let hMC := (isNonsingularExponent_transpose_iff _).mpr
      ((isNonsingularExponent_chainExponentMatrix_iff aC).mpr fun i ↦ by have := haC i; omega)
    let ML := (loopExponentMatrix aL)ᵀ
    let MC := (chainExponentMatrix aC)ᵀ
    Module.finrank ℂ
        (invariantWeightedJacobianPiece hML (slSymmetrySubgroup ML)
          ML.clearedWeight (m * ML.clearedWeightDegree)) =
      Module.finrank ℂ
        (invariantWeightedJacobianPiece hMC (slSymmetrySubgroup MC)
          MC.clearedWeight (m * MC.clearedWeightDegree)) := by
  intro hML hMC ML MC
  have hposL := (loopTranspose_calabiYau hn hk_pos hk_last hd haL hL).1
  have hposC := (chainTranspose_calabiYau hn hk_pos hk_last hd haC hC).1
  have hWL := hposL.isWeightedHomogeneous_invertiblePoly ℂ
  have hWC := hposC.isWeightedHomogeneous_invertiblePoly ℂ
  rw [finrank_invariantWeightedJacobianPiece_loopTranspose (by omega) haL
      (slSymmetrySubgroup ML) hWL (m * ML.clearedWeightDegree),
    finrank_invariantWeightedJacobianPiece_chainTranspose haC
      (slSymmetrySubgroup MC) hWC (m * MC.clearedWeightDegree),
    ← mirrorLoopChiralExponents_def, ← mirrorChainChiralExponents_def]
  exact card_mirrorLoopChiralExponents_eq_card_mirrorChainChiralExponents hn hn_odd
    hk_pos hk_last hd haL haC hL hC m

/-- **Mirror Hodge number and chiral ring dimension equality ($n = 5$)**: for five-variable
loop–chain mirror pairs sharing weights $k$, the $\mathrm{SL}$-invariant mirror chiral rings
$R_{\mathrm{SL}}(L(a^L)^{\mathsf{T}})$ and $R_{\mathrm{SL}}(C(a^C)^{\mathsf{T}})$ have equal
complex dimension and equal mirror Hodge numbers $\bar{h}(1) = \bar{h}(2)$. -/
theorem finrank_invariantChiralRingSubmodule_loopTranspose_eq_chainTranspose
    {aL aC k : Fin 5 → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin 5, 1 ≤ k i) (hk_last : k ⟨4, by decide⟩ = 1)
    (hd : d = ∑ i : Fin 5, k i) (haL : ∀ i : Fin 5, 2 ≤ aL i)
    (haC : ∀ i : Fin 5, 2 ≤ aC i)
    (hL : ∀ i : Fin 5, ∑ j : Fin 5, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin 5, ∑ j : Fin 5, chainExponentMatrix aC i j * k j = d) :
    let hML := (isNonsingularExponent_transpose_iff _).mpr
      (isNonsingularExponent_loopExponentMatrix (by decide : 2 ≤ 5) haL)
    let hMC := (isNonsingularExponent_transpose_iff _).mpr
      ((isNonsingularExponent_chainExponentMatrix_iff aC).mpr fun i ↦ by have := haC i; omega)
    let ML := (loopExponentMatrix aL)ᵀ
    let MC := (chainExponentMatrix aC)ᵀ
    Module.finrank ℂ
        (invariantWeightedJacobianPiece hML (slSymmetrySubgroup ML)
          ML.clearedWeight ML.clearedWeightDegree) =
      Module.finrank ℂ
        (invariantWeightedJacobianPiece hMC (slSymmetrySubgroup MC)
          MC.clearedWeight MC.clearedWeightDegree) ∧
      Module.finrank ℂ
          (invariantChiralRingSubmodule hML (slSymmetrySubgroup ML)
            ML.clearedWeight ML.clearedWeightDegree) =
        Module.finrank ℂ
          (invariantChiralRingSubmodule hMC (slSymmetrySubgroup MC)
            MC.clearedWeight MC.clearedWeightDegree) := by
  intro hML hMC ML MC
  obtain ⟨hposL, hcyL⟩ := loopTranspose_calabiYau (by decide : 4 ≤ 5) hk_pos hk_last hd haL hL
  obtain ⟨hposC, hcyC⟩ := chainTranspose_calabiYau (by decide : 4 ≤ 5) hk_pos hk_last hd haC hC
  have hWL := hposL.isWeightedHomogeneous_invertiblePoly ℂ
  have hWC := hposC.isWeightedHomogeneous_invertiblePoly ℂ
  have hdegL : ML.clearedWeightDegree = ∑ i : Fin 5, ML.clearedWeight i :=
    (sum_clearedWeight_eq_clearedWeightDegree hcyL hposL).symm
  have hdegC : MC.clearedWeightDegree = ∑ i : Fin 5, MC.clearedWeight i :=
    (sum_clearedWeight_eq_clearedWeightDegree hcyC hposC).symm
  have hpdL := finrank_invariantChiralRingSubmodule_loopTranspose haL hposL.clearedWeight_pos
    hdegL hWL (le_refl (slSymmetrySubgroup ML))
  have hpdC := finrank_invariantChiralRingSubmodule_chainTranspose haC hposC.clearedWeight_pos
    hdegC hWC (le_refl (slSymmetrySubgroup MC))
  have hh1 : Module.finrank ℂ
      (invariantWeightedJacobianPiece hML (slSymmetrySubgroup ML)
        ML.clearedWeight ML.clearedWeightDegree) =
      Module.finrank ℂ
      (invariantWeightedJacobianPiece hMC (slSymmetrySubgroup MC)
        MC.clearedWeight MC.clearedWeightDegree) := by
    have h1 := finrank_invariantWeightedJacobianPiece_loopTranspose_eq_chainTranspose
      (by decide : 4 ≤ 5) (by decide : Odd 5) hk_pos hk_last hd haL haC hL hC 1
    dsimp only at h1
    rw [one_mul, one_mul] at h1
    exact h1
  refine ⟨hh1, ?_⟩
  have hrL := hpdL.1
  have hrC := hpdC.1
  change Module.finrank ℂ
      (invariantChiralRingSubmodule hML (slSymmetrySubgroup ML)
        ML.clearedWeight ML.clearedWeightDegree) =
      2 * Module.finrank ℂ
        (invariantWeightedJacobianPiece hML (slSymmetrySubgroup ML)
          ML.clearedWeight ML.clearedWeightDegree) + 2 at hrL
  change Module.finrank ℂ
      (invariantChiralRingSubmodule hMC (slSymmetrySubgroup MC)
        MC.clearedWeight MC.clearedWeightDegree) =
      2 * Module.finrank ℂ
        (invariantWeightedJacobianPiece hMC (slSymmetrySubgroup MC)
          MC.clearedWeight MC.clearedWeightDegree) + 2 at hrC
  omega

end MirrorChiralEquivalence

section RepairedPairingAndRow4Witness

/-- **Repaired Belavin–Eremin pairing equivalence `\eqref{SR}` (`revised_version.tex:540-544`)**:
for odd $n \ge 5$, any common integer vector $v \in \mathbb{Z}^n$, and any matched mirror pair
$(T(1), T(2))$ with $T(2) = \mathrm{loopToChainMirrorExponent}(a^L, d, T(1))$,
$(v, T(1))_{L(a^L)} = (v, T(2))_{C(a^C)}$. -/
theorem bhkPairing_common_vector_eq {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (v : Fin n → ℤ) {deg : ℕ} {T : Fin n → ℕ}
    (hT : T ∈ mirrorLoopChiralExponents aL deg) :
    bhkPairing (loopExponentMatrix aL) v (Int.ofNat ∘ T) =
      bhkPairing (chainExponentMatrix aC) v
        (Int.ofNat ∘ loopToChainMirrorExponent aL d T) := by
  have hcoord := mirrorTransformedCoord_loopToChainMirrorExponent hn hn_odd hk_pos hk_last hd
    haL haC hL hC hT
  rw [bhkPairing_eq_sum_mul_invTranspose, bhkPairing_eq_sum_mul_invTranspose]
  simp only [Function.comp_apply, Int.ofNat_eq_natCast, Int.cast_natCast,
    ← mirrorTransformedCoord_def, hcoord]

/-- Transpose-form pairing equivalence $(T(1), v)_{L(a^L)^{\mathsf{T}}} =
(T(2), v)_{C(a^C)^{\mathsf{T}}}$ for odd $n \ge 5$. -/
theorem bhkPairing_transpose_common_vector_eq {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (v : Fin n → ℤ) {deg : ℕ} {T : Fin n → ℕ}
    (hT : T ∈ mirrorLoopChiralExponents aL deg) :
    bhkPairing (loopExponentMatrix aL)ᵀ (Int.ofNat ∘ T) v =
      bhkPairing (chainExponentMatrix aC)ᵀ
        (Int.ofNat ∘ loopToChainMirrorExponent aL d T) v := by
  rw [bhkPairing_transpose, bhkPairing_transpose]
  exact bhkPairing_common_vector_eq hn hn_odd hk_pos hk_last hd haL haC hL hC v hT

private lemma sum_univ_fin5_mul_eq (k μ : Fin 5 → ℕ) :
    ∑ i : Fin 5, k i * μ i = k 0 * μ 0 + k 1 * μ 1 + k 2 * μ 2 + k 3 * μ 3 + k 4 * μ 4 := by
  rw [Fin.sum_univ_five]

private lemma forall_fin5_iff (P : Fin 5 → Prop) :
    (∀ i : Fin 5, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma row4_T1_mirrorTransformedCoord :
    mirrorTransformedCoord (loopExponentMatrix (table1Rows 3).aLoop) (vec5 0 2 2 2 1) =
      fun i : Fin 5 ↦ if i = 0 then (-1 : ℚ) / 7 else 2 / 7 := by
  let aL := (table1Rows 3).aLoop
  let y : Fin 5 → ℚ := fun i ↦ if i = 0 then (-1 : ℚ) / 7 else 2 / 7
  have hML : (loopExponentMatrix aL).IsNonsingularExponent :=
    table1Rows_loop_isNonsingularExponent 3
  have hmul : ∀ i : Fin 5, ∑ j : Fin 5, (loopExponentMatrix aL i j : ℚ) * y j =
      ((vec5 0 2 2 2 1 i : ℕ) : ℚ) := fun i ↦ by
    rw [loopExponentMatrix_mul_vec_apply (by decide : 1 ≤ 5) aL y i]
    fin_cases i <;>
      simp [aL, table1Rows_three, vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four, y] <;>
      norm_num
  ext j
  calc
    mirrorTransformedCoord (loopExponentMatrix aL) (vec5 0 2 2 2 1) j
      = ∑ i : Fin 5, ((vec5 0 2 2 2 1 i : ℕ) : ℚ) *
          invExponentMatrix (loopExponentMatrix aL) j i :=
          mirrorTransformedCoord_eq_sum_invExponentMatrix _ _ _
    _ = ∑ i : Fin 5, (∑ l : Fin 5, (loopExponentMatrix aL i l : ℚ) * y l) *
          invExponentMatrix (loopExponentMatrix aL) j i := by
          simp_rw [hmul]
    _ = ∑ l : Fin 5, y l * ∑ i : Fin 5,
          invExponentMatrix (loopExponentMatrix aL) j i * (loopExponentMatrix aL i l : ℚ) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = y j := by
          simp_rw [sum_invExponentMatrix_mul_eq hML]; simp

private lemma row4_T1_mem_mirrorLoop :
    vec5 0 2 2 2 1 ∈
      mirrorLoopChiralExponents (table1Rows 3).aLoop
        (loopExponentMatrix (table1Rows 3).aLoop)ᵀ.clearedWeightDegree := by
  rw [mem_mirrorLoopChiralExponents_iff]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;>
      simp [table1Rows_three, vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four]
  · rw [table1Rows_loopTranspose_clearedWeight 3, table1Rows_loopTranspose_clearedWeightDegree 3,
      table1Rows_three, Fin.sum_univ_five, Fin.sum_univ_five]
    decide
  · rw [loop_slInvariant_iff_forall_weightDivLattice (by decide : 4 ≤ 5)
        (table1Rows_kShared_pos 3) (table1Rows_kShared_last_eq_one 3) rfl
        (table1Rows_aLoop_ge_two 3) (table1Rows_loop_sum_mul_eq 3)]
    intro v hv
    rw [mem_weightDivLattice_iff] at hv
    obtain ⟨q, hq⟩ := hv
    have hsum_k : ∑ i : Fin 5, ((table1Rows 3).kShared i : ℤ) * v i = 7 * q := by
      have hd : (∑ i : Fin 5, (table1Rows 3).kShared i : ℕ) = 7 := by
        rw [table1Rows_three, Fin.sum_univ_five]; decide
      simpa only [hd, Nat.cast_ofNat] using hq
    refine ⟨2 * q - v 0, ?_⟩
    rw [row4_T1_mirrorTransformedCoord, Fin.sum_univ_five]
    rw [table1Rows_three, Fin.sum_univ_five] at hsum_k
    simp only [vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four, Nat.cast_ofNat, Nat.cast_one,
      one_mul] at hsum_k
    have hsum_q : (3 : ℚ) * (v 0 : ℚ) + (v 1 : ℚ) + (v 2 : ℚ) + (v 3 : ℚ) + (v 4 : ℚ) =
        7 * (q : ℚ) := by exact_mod_cast hsum_k
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    push_cast
    linarith

private lemma row4_card_loop_first_eq_one :
    ((loopChiralExponents (table1Rows 3).aLoop (table1Rows 3).kShared 7).filter
      fun s ↦ s 0 = 1).card = 34 := by
  let S := (loopChiralExponents (table1Rows 3).aLoop (table1Rows 3).kShared 7).filter
    fun s ↦ s 0 = 1
  let I := Σ x4 : Fin 4, Σ x1 : Fin (5 - x4.1), Fin (5 - x4.1 - x1.1)
  have heq : S ≃ I :=
    { toFun := fun s ↦ by
        have hs := Finset.mem_filter.mp s.2
        have hm := (mem_loopChiralExponents_iff _ _ _ _).mp hs.1
        have hlt := (forall_fin5_iff _).mp hm.1
        have hsum := hm.2
        rw [sum_univ_fin5_mul_eq, table1Rows_three] at hsum
        rw [table1Rows_three] at hlt
        simp only [vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four, one_mul] at hlt hsum
        have hs0 : s.1 0 = 1 := hs.2
        exact ⟨⟨s.1 4, hlt.2.2.2.2⟩, ⟨s.1 1, by dsimp; omega⟩, ⟨s.1 2, by dsimp; omega⟩⟩
      invFun := fun t ↦
        ⟨vec5 1 t.2.1.1 t.2.2.1 (4 - t.1.1 - t.2.1.1 - t.2.2.1) t.1.1, by
          rw [Finset.mem_filter, mem_loopChiralExponents_iff, forall_fin5_iff,
            sum_univ_fin5_mul_eq, table1Rows_three]
          have h1 := t.1.2
          have h2 := t.2.1.2
          have h3 := t.2.2.2
          simp only [vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four, one_mul]
          refine ⟨⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega⟩, trivial⟩⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        have hs := Finset.mem_filter.mp s.2
        have hm := (mem_loopChiralExponents_iff _ _ _ _).mp hs.1
        have hsum := hm.2
        rw [sum_univ_fin5_mul_eq, table1Rows_three] at hsum
        simp only [vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four, one_mul] at hsum
        have hs0 : s.1 0 = 1 := hs.2
        ext i
        fin_cases i <;> simp [vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four] <;> omega
      right_inv := fun ⟨x4, x1, x2⟩ ↦ by
        simp only [vec5_four, vec5_one, vec5_two] }
  rw [← Fintype.card_coe, Fintype.card_congr heq]
  simp only [I, Fintype.card_sigma, Fintype.card_fin]
  decide

private lemma row4_card_chain_first_eq_one :
    ((chainChiralExponents (table1Rows 3).aChain (table1Rows 3).kShared 7).filter
      fun s ↦ s 0 = 1).card = 15 := by
  let S := (chainChiralExponents (table1Rows 3).aChain (table1Rows 3).kShared 7).filter
    fun s ↦ s 0 = 1
  let I := Σ x2 : Fin 5, Fin (5 - x2.1)
  have heq : S ≃ I :=
    { toFun := fun s ↦ by
        have hs := Finset.mem_filter.mp s.2
        have hm := (mem_chainChiralExponents_iff _ _ _ _).mp hs.1
        have hch := (isChainMilnorExponent_add_two _ _).mp hm.1
        have hsum := hm.2
        rw [sum_univ_fin5_mul_eq, table1Rows_three] at hsum
        simp only [vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four, one_mul] at hsum
        have hs0 : s.1 0 = 1 := hs.2
        have ha0 : (table1Rows 3).aChain 0 = 2 := by rw [table1Rows_three]; rfl
        have hs1 : s.1 1 = 0 := by
          rcases hch.2 with hlt | ⟨_, h1, _⟩
          · omega
          · exact h1
        exact ⟨⟨s.1 2, by omega⟩, ⟨s.1 3, by dsimp; omega⟩⟩
      invFun := fun t ↦
        ⟨vec5 1 0 t.1.1 t.2.1 (4 - t.1.1 - t.2.1), by
          rw [Finset.mem_filter, mem_chainChiralExponents_iff, sum_univ_fin5_mul_eq,
            table1Rows_three]
          have h1 := t.1.2
          have h2 := t.2.2
          refine ⟨⟨?_, ?_⟩, rfl⟩
          · rw [isChainMilnorExponent_add_two]
            refine ⟨fun i ↦ by
              fin_cases i <;>
                simp [vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four] <;> omega,
              Or.inr ⟨rfl, rfl, ?_⟩⟩
            rw [isChainMilnorExponent_add_two]
            refine ⟨fun i ↦ by
              fin_cases i <;>
                simp [vec5_two, vec5_three, vec5_four] <;> omega,
              Or.inl ?_⟩
            simp [vec5_two]; omega
          · simp only [vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four, one_mul]
            omega⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        have hs := Finset.mem_filter.mp s.2
        have hm := (mem_chainChiralExponents_iff _ _ _ _).mp hs.1
        have hch := (isChainMilnorExponent_add_two _ _).mp hm.1
        have hsum := hm.2
        rw [sum_univ_fin5_mul_eq, table1Rows_three] at hsum
        simp only [vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four, one_mul] at hsum
        have hs0 : s.1 0 = 1 := hs.2
        have ha0 : (table1Rows 3).aChain 0 = 2 := by rw [table1Rows_three]; rfl
        have hs1 : s.1 1 = 0 := by
          rcases hch.2 with hlt | ⟨_, h1, _⟩
          · omega
          · exact h1
        ext i
        fin_cases i <;> simp [vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four] <;> omega
      right_inv := fun ⟨x2, x3⟩ ↦ by
        simp only [vec5_two, vec5_three] }
  rw [← Fintype.card_coe, Fintype.card_congr heq]
  simp only [I, Fintype.card_sigma, Fintype.card_fin]
  decide

/-- **Row 4 refutation of literal pairing equality `\eqref{SR}` (`revised_version.tex:540-544`)**:
on Row 4 of Appendix Table 1 (`table1Rows 3`), the matched mirror chiral deformation pair
$T_1 = (0, 2, 2, 2, 1)$ and $T_2 = (0, 2, 2, 2, 2)$ produces pairing value $1$ on $34$ elements of
$S(1)$ (`loopChiralExponents`) but only $15$ elements of $S(2)$ (`chainChiralExponents`), so no
bijection $e : S(1) \simeq S(2)$ satisfies $(s, T_1)_{B(1)} = (e(s), T_2)_{B(2)}$ for all
$s \in S(1)$. -/
theorem row4_no_pairing_preserving_bijection :
    let row := table1Rows 3
    let d := ∑ i : Fin 5, row.kShared i
    let T₁ := vec5 0 2 2 2 1
    let T₂ := loopToChainMirrorExponent row.aLoop d T₁
    T₁ ∈ mirrorLoopChiralExponents row.aLoop (loopExponentMatrix row.aLoop)ᵀ.clearedWeightDegree ∧
      T₂ ∈ mirrorChainChiralExponents row.aChain
        (chainExponentMatrix row.aChain)ᵀ.clearedWeightDegree ∧
      ¬ ∃ e : loopChiralExponents row.aLoop row.kShared d ≃
          chainChiralExponents row.aChain row.kShared d,
        ∀ s, bhkPairing (loopExponentMatrix row.aLoop) (Int.ofNat ∘ s.1) (Int.ofNat ∘ T₁) =
          bhkPairing (chainExponentMatrix row.aChain) (Int.ofNat ∘ (e s).1) (Int.ofNat ∘ T₂) := by
  intro row d T₁ T₂
  have hd7 : d = 7 := by dsimp only [d, row]; rw [table1Rows_three, Fin.sum_univ_five]; decide
  have hT₁ : T₁ ∈ mirrorLoopChiralExponents row.aLoop
      (loopExponentMatrix row.aLoop)ᵀ.clearedWeightDegree := row4_T1_mem_mirrorLoop
  have hT₂ : T₂ ∈ mirrorChainChiralExponents row.aChain
      (chainExponentMatrix row.aChain)ᵀ.clearedWeightDegree := by
    have h1 : T₁ ∈ mirrorLoopChiralExponents row.aLoop
        (1 * (loopExponentMatrix row.aLoop)ᵀ.clearedWeightDegree) := by
      simpa only [one_mul] using hT₁
    simpa only [one_mul] using loopToChainMirrorExponent_mem_mirrorChainChiralExponents
      (by decide : 4 ≤ 5) (by decide : Odd 5) (table1Rows_kShared_pos 3)
      (table1Rows_kShared_last_eq_one 3) rfl (table1Rows_aLoop_ge_two 3)
      (table1Rows_aChain_ge_two 3) (table1Rows_loop_sum_mul_eq 3)
      (table1Rows_chain_sum_mul_eq 3) 1 h1
  refine ⟨hT₁, hT₂, ?_⟩
  rintro ⟨e, he⟩
  have hpairL : ∀ s : Fin 5 → ℕ, ∑ i : Fin 5, row.kShared i * s i = 7 →
      bhkPairing (loopExponentMatrix row.aLoop) (Int.ofNat ∘ s) (Int.ofNat ∘ T₁) =
        2 - (s 0 : ℚ) := fun s hs ↦ by
    rw [bhkPairing_eq_sum_mul_invTranspose]
    simp only [Function.comp_apply, Int.ofNat_eq_natCast, Int.cast_natCast,
      ← mirrorTransformedCoord_def]
    rw [show mirrorTransformedCoord (loopExponentMatrix row.aLoop) T₁ =
      fun i : Fin 5 ↦ if i = 0 then (-1 : ℚ) / 7 else 2 / 7 from row4_T1_mirrorTransformedCoord]
    rw [Fin.sum_univ_five]
    rw [sum_univ_fin5_mul_eq, show row = table1Rows 3 from rfl, table1Rows_three] at hs
    simp only [vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four, one_mul] at hs
    have hsq : (3 : ℚ) * (s 0 : ℚ) + (s 1 : ℚ) + (s 2 : ℚ) + (s 3 : ℚ) + (s 4 : ℚ) = 7 := by
      exact_mod_cast hs
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    linarith
  have hpairC : ∀ s : Fin 5 → ℕ, ∑ i : Fin 5, row.kShared i * s i = 7 →
      bhkPairing (chainExponentMatrix row.aChain) (Int.ofNat ∘ s) (Int.ofNat ∘ T₂) =
        2 - (s 0 : ℚ) := fun s hs ↦ by
    rw [← bhkPairing_common_vector_eq (by decide : 4 ≤ 5) (by decide : Odd 5)
      (table1Rows_kShared_pos 3) (table1Rows_kShared_last_eq_one 3) rfl
      (table1Rows_aLoop_ge_two 3) (table1Rows_aChain_ge_two 3)
      (table1Rows_loop_sum_mul_eq 3) (table1Rows_chain_sum_mul_eq 3) (Int.ofNat ∘ s) hT₁]
    exact hpairL s hs
  have hpres : ∀ s : loopChiralExponents row.aLoop row.kShared d,
      s.1 0 = 1 ↔ (e s).1 0 = 1 := fun s ↦ by
    have hs1 : ∑ i : Fin 5, row.kShared i * s.1 i = 7 :=
      hd7 ▸ ((mem_loopChiralExponents_iff _ _ _ _).mp s.2).2
    have hs2 : ∑ i : Fin 5, row.kShared i * (e s).1 i = 7 :=
      hd7 ▸ ((mem_chainChiralExponents_iff _ _ _ _).mp (e s).2).2
    have hq := he s
    rw [hpairL s.1 hs1, hpairC (e s).1 hs2] at hq
    have hq_eq : (s.1 0 : ℚ) = ((e s).1 0 : ℚ) := by linarith
    have hnat : s.1 0 = (e s).1 0 := Nat.cast_injective hq_eq
    rw [hnat]
  let FL := (loopChiralExponents row.aLoop row.kShared d).filter fun s ↦ s 0 = 1
  let FC := (chainChiralExponents row.aChain row.kShared d).filter fun s ↦ s 0 = 1
  have hfe : FL ≃ FC :=
    { toFun := fun x ↦ ⟨(e ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).1,
        Finset.mem_filter.mpr ⟨(e ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).2,
          (hpres ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).mp (Finset.mem_filter.mp x.2).2⟩⟩
      invFun := fun y ↦ ⟨(e.symm ⟨y.1, (Finset.mem_filter.mp y.2).1⟩).1,
        Finset.mem_filter.mpr ⟨(e.symm ⟨y.1, (Finset.mem_filter.mp y.2).1⟩).2, by
          have h := (hpres (e.symm ⟨y.1, (Finset.mem_filter.mp y.2).1⟩)).mpr
            (by simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp y.2).2)
          exact h⟩⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }
  have hcard : FL.card = FC.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr hfe
  have h34 : FL.card = 34 := by dsimp only [FL]; rw [hd7]; exact row4_card_loop_first_eq_one
  have h15 : FC.card = 15 := by dsimp only [FC]; rw [hd7]; exact row4_card_chain_first_eq_one
  omega

end RepairedPairingAndRow4Witness

section MirrorPeriodCoincidence

private lemma sum_invExponentMatrix_transpose_eq {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M.IsNonsingularExponent)
    {k : Fin n → ℕ} {d : ℕ} (hd : 4 ≤ d)
    (hk : ∀ i : Fin n, ∑ j : Fin n, M i j * k j = d) (i : Fin n) :
    ∑ j : Fin n, invExponentMatrix Mᵀ j i = (k i : ℚ) / (d : ℚ) := by
  have hrat := (rationalWeight_eq_div_of_sum_mul_eq hM (by omega) hk).2 i
  have hsum : ∑ j : Fin n, invExponentMatrix Mᵀ j i = ∑ j : Fin n, invExponentMatrix M i j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [invExponentMatrix_transpose, transpose_apply]
  exact hsum.trans hrat

private lemma mirrorLoopChain_mul_inv_setup {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (m : ℕ) {μ₁ : Fin n → ℕ}
    (hμ₁ : μ₁ ∈ mirrorLoopChiralExponents aL (m * (loopExponentMatrix aL)ᵀ.clearedWeightDegree)) :
    let κ := { T : Fin n → ℕ //
      T ∈ mirrorLoopChiralExponents aL (loopExponentMatrix aL)ᵀ.clearedWeightDegree }
    let S₁ : κ → Fin n → ℕ := fun r ↦ r.1
    let S₂ : κ → Fin n → ℕ := fun r ↦ loopToChainMirrorExponent aL d r.1
    let μ₂ := loopToChainMirrorExponent aL d μ₁
    (loopExponentMatrix aL)ᵀ.IsNonsingularExponent ∧
      (chainExponentMatrix aC)ᵀ.IsNonsingularExponent ∧
      (∀ i : Fin n,
        ∑ j : Fin n, invExponentMatrix (loopExponentMatrix aL)ᵀ j i =
          ∑ j : Fin n, invExponentMatrix (chainExponentMatrix aC)ᵀ j i) ∧
      (∀ (r : κ) (i : Fin n),
        ∑ j : Fin n, (S₁ r j : ℚ) * invExponentMatrix (loopExponentMatrix aL)ᵀ j i =
          ∑ j : Fin n, (S₂ r j : ℚ) * invExponentMatrix (chainExponentMatrix aC)ᵀ j i) ∧
      (∀ i : Fin n,
        ∑ j : Fin n, (μ₁ j : ℚ) * invExponentMatrix (loopExponentMatrix aL)ᵀ j i =
          ∑ j : Fin n, (μ₂ j : ℚ) * invExponentMatrix (chainExponentMatrix aC)ᵀ j i) := by
  intro κ S₁ S₂ μ₂
  have hML0 := isNonsingularExponent_loopExponentMatrix (by omega) haL
  have hMC0 := (isNonsingularExponent_chainExponentMatrix_iff aC).mpr fun i ↦ by
    have := haC i; omega
  have hd_ge := d_pos_of_four_le hn hk_pos hd
  refine ⟨(isNonsingularExponent_transpose_iff _).mpr hML0,
    (isNonsingularExponent_transpose_iff _).mpr hMC0,
    fun i ↦ by
      rw [sum_invExponentMatrix_transpose_eq hML0 hd_ge hL i,
        sum_invExponentMatrix_transpose_eq hMC0 hd_ge hC i],
    fun r i ↦ ?_, fun i ↦ ?_⟩
  · have hci := congrFun (mirrorTransformedCoord_loopToChainMirrorExponent hn hn_odd hk_pos hk_last
      hd haL haC hL hC r.2) i
    simpa only [mirrorTransformedCoord_eq_sum_invExponentMatrix, invExponentMatrix_transpose,
      transpose_apply] using hci.symm
  · have hci := congrFun (mirrorTransformedCoord_loopToChainMirrorExponent hn hn_odd hk_pos hk_last
      hd haL haC hL hC hμ₁) i
    simpa only [mirrorTransformedCoord_eq_sum_invExponentMatrix, invExponentMatrix_transpose,
      transpose_apply] using hci.symm

/-- **Resonance cone, Gamma argument, and Euler–Gamma coefficient coincidence** (`\eqref{m_r}`,
`\eqref{period11}`, `\eqref{system1}`, `\eqref{system2}`): for odd $n \ge 5$, matched mirror
deformation families $S_1(r) = r$ and $S_2(r) = \mathrm{loopToChainMirrorExponent}(a^L, d, r)$
indexed by $r \in \mathrm{mirrorLoopChiralExponents}(a^L, \bar{d}_1)$, and any matched chiral shift
pair $(\mu_1, \mu_2)$, the resonance cones $\Sigma_{\mu_1}$ and $\Sigma_{\mu_2}$, Gamma arguments,
and Euler–Gamma coefficients coincide identically. -/
theorem mirrorPeriodExponentCone_eq {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (m : ℕ) {μ₁ : Fin n → ℕ}
    (hμ₁ : μ₁ ∈ mirrorLoopChiralExponents aL (m * (loopExponentMatrix aL)ᵀ.clearedWeightDegree)) :
    let κ := { T : Fin n → ℕ //
      T ∈ mirrorLoopChiralExponents aL (loopExponentMatrix aL)ᵀ.clearedWeightDegree }
    let S₁ : κ → Fin n → ℕ := fun r ↦ r.1
    let S₂ : κ → Fin n → ℕ := fun r ↦ loopToChainMirrorExponent aL d r.1
    let μ₂ := loopToChainMirrorExponent aL d μ₁
    periodExponentCone (loopExponentMatrix aL)ᵀ S₁ μ₁ =
        periodExponentCone (chainExponentMatrix aC)ᵀ S₂ μ₂ ∧
      (∀ q : κ → ℕ, ∀ i : Fin n,
        periodGammaArg (loopExponentMatrix aL)ᵀ S₁ q i =
          periodGammaArg (chainExponentMatrix aC)ᵀ S₂ q i) ∧
      ∀ q : κ → ℕ,
        periodGammaCoeff (loopExponentMatrix aL)ᵀ S₁ q =
          periodGammaCoeff (chainExponentMatrix aC)ᵀ S₂ q := by
  intro κ S₁ S₂ μ₂
  obtain ⟨hML, hMC, h1, hS, hμ⟩ :=
    mirrorLoopChain_mul_inv_setup hn hn_odd hk_pos hk_last hd haL haC hL hC m hμ₁
  exact periodExponentCone_and_coeff_eq_of_mul_inv_eq hML hMC h1 hS hμ

/-- **Formal multivariate period power series coincidence**: for odd $n \ge 5$,
$\sigma_{\vec{\mu}(1)}^{\mathrm{formal}} = \sigma_{\vec{\mu}(2)}^{\mathrm{formal}} \in
\mathbb{C}\llbracket \psi_\kappa \rrbracket$. -/
theorem loop_chain_mirror_bhkPeriodPowerSeries_eq {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (m : ℕ) {μ₁ : Fin n → ℕ}
    (hμ₁ : μ₁ ∈ mirrorLoopChiralExponents aL (m * (loopExponentMatrix aL)ᵀ.clearedWeightDegree)) :
    let κ := { T : Fin n → ℕ //
      T ∈ mirrorLoopChiralExponents aL (loopExponentMatrix aL)ᵀ.clearedWeightDegree }
    let S₁ : κ → Fin n → ℕ := fun r ↦ r.1
    let S₂ : κ → Fin n → ℕ := fun r ↦ loopToChainMirrorExponent aL d r.1
    bhkPeriodPowerSeries (loopExponentMatrix aL)ᵀ S₁ μ₁ =
      bhkPeriodPowerSeries (chainExponentMatrix aC)ᵀ S₂ (loopToChainMirrorExponent aL d μ₁) := by
  intro κ S₁ S₂
  obtain ⟨hML, hMC, h1, hS, hμ⟩ :=
    mirrorLoopChain_mul_inv_setup hn hn_odd hk_pos hk_last hd haL haC hL hC m hμ₁
  exact bhkPeriodPowerSeries_eq_of_mul_inv_eq hML hMC h1 hS hμ

/-- **Analytic BHK period coincidence**: for odd $n \ge 5$ and all complex deformation parameters
$\psi : \kappa \to \mathbb{C}$, $\sigma_{\vec{\mu}(1)}(\psi) = \sigma_{\vec{\mu}(2)}(\psi)$. -/
theorem loop_chain_mirror_bhkPeriodAnalytic_eq {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (m : ℕ) {μ₁ : Fin n → ℕ}
    (hμ₁ : μ₁ ∈ mirrorLoopChiralExponents aL (m * (loopExponentMatrix aL)ᵀ.clearedWeightDegree))
    (ψ : { T : Fin n → ℕ //
      T ∈ mirrorLoopChiralExponents aL (loopExponentMatrix aL)ᵀ.clearedWeightDegree } → ℂ) :
    let κ := { T : Fin n → ℕ //
      T ∈ mirrorLoopChiralExponents aL (loopExponentMatrix aL)ᵀ.clearedWeightDegree }
    let S₁ : κ → Fin n → ℕ := fun r ↦ r.1
    let S₂ : κ → Fin n → ℕ := fun r ↦ loopToChainMirrorExponent aL d r.1
    bhkPeriodAnalytic (loopExponentMatrix aL)ᵀ S₁ μ₁ ψ =
      bhkPeriodAnalytic (chainExponentMatrix aC)ᵀ S₂ (loopToChainMirrorExponent aL d μ₁) ψ := by
  intro κ S₁ S₂
  obtain ⟨hcone, _, hcoeff⟩ :=
    mirrorPeriodExponentCone_eq hn hn_odd hk_pos hk_last hd haL haC hL hC m hμ₁
  simp_rw [bhkPeriodAnalytic_def]
  congr 1
  ext q
  by_cases hq :
      q ∈ periodExponentCone (chainExponentMatrix aC)ᵀ S₂ (loopToChainMirrorExponent aL d μ₁)
  · rw [bhkPeriodTerm_of_mem ψ (hcone ▸ hq), bhkPeriodTerm_of_mem ψ hq, hcoeff]
  · rw [bhkPeriodTerm_of_notMem ψ (hcone ▸ hq), bhkPeriodTerm_of_notMem ψ hq]

private lemma zero_mem_mirrorLoopChiralExponents {n : ℕ}
    (aL : Fin n → ℕ) (haL : ∀ i : Fin n, 2 ≤ aL i) :
    (0 : Fin n → ℕ) ∈
      mirrorLoopChiralExponents aL (0 * (loopExponentMatrix aL)ᵀ.clearedWeightDegree) := by
  rw [mem_mirrorLoopChiralExponents_iff]
  refine ⟨fun i ↦ by have := haL i; simp; omega, by simp, fun γ _ ↦ ?_⟩
  rw [expSymmetryPolyAut_monomialProd_eq_self_iff]
  simp

/-- **Polydisc convergence and analytic fundamental period coincidence**: for odd $n \ge 5$,
$\mu_1 = 0$, and any $\psi : \kappa \to \mathbb{C}$ with $\|\psi_r\| < |\kappa|^{-1}$, both the
mirror loop and mirror chain fundamental period series are `Summable` and have equal sums. -/
theorem loop_chain_mirror_fundamentalPeriod_summable_and_eq {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (ψ : { T : Fin n → ℕ //
      T ∈ mirrorLoopChiralExponents aL (loopExponentMatrix aL)ᵀ.clearedWeightDegree } → ℂ)
    (hψ : ∀ r : { T : Fin n → ℕ //
        T ∈ mirrorLoopChiralExponents aL (loopExponentMatrix aL)ᵀ.clearedWeightDegree },
      ‖ψ r‖ < (Fintype.card { T : Fin n → ℕ //
        T ∈ mirrorLoopChiralExponents aL (loopExponentMatrix aL)ᵀ.clearedWeightDegree } : ℝ)⁻¹) :
    let κ := { T : Fin n → ℕ //
      T ∈ mirrorLoopChiralExponents aL (loopExponentMatrix aL)ᵀ.clearedWeightDegree }
    let S₁ : κ → Fin n → ℕ := fun r ↦ r.1
    let S₂ : κ → Fin n → ℕ := fun r ↦ loopToChainMirrorExponent aL d r.1
    Summable (bhkPeriodTerm (loopExponentMatrix aL)ᵀ S₁ 0 ψ) ∧
      Summable (bhkPeriodTerm (chainExponentMatrix aC)ᵀ S₂ 0 ψ) ∧
      bhkPeriodAnalytic (loopExponentMatrix aL)ᵀ S₁ 0 ψ =
        bhkPeriodAnalytic (chainExponentMatrix aC)ᵀ S₂ 0 ψ := by
  intro κ S₁ S₂
  have h0_mem := zero_mem_mirrorLoopChiralExponents aL haL
  obtain ⟨hML, hMC, _, _, _⟩ :=
    mirrorLoopChain_mul_inv_setup hn hn_odd hk_pos hk_last hd haL haC hL hC 0 h0_mem
  have hposL := (loopTranspose_calabiYau hn hk_pos hk_last hd haL hL).1
  have hposC := (chainTranspose_calabiYau hn hk_pos hk_last hd haC hC).1
  have hd_ge := d_pos_of_four_le hn hk_pos hd
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hy_bounds : ∀ i : Fin n, 0 < (k i : ℚ) / (d : ℚ) ∧ (k i : ℚ) / (d : ℚ) ≤ 1 := fun i ↦
    ⟨div_pos (Nat.cast_pos.mpr (hk_pos i)) hd_pos,
      (div_le_one hd_pos).mpr (Nat.cast_le.mpr (k_lt_d_of_four_le hn hk_pos hd i).le)⟩
  have hyL : ∀ i : Fin n,
      0 < ∑ j : Fin n, (((0 : Fin n → ℕ) j : ℚ) + 1) *
        invExponentMatrix (loopExponentMatrix aL)ᵀ j i ∧
      ∑ j : Fin n, (((0 : Fin n → ℕ) j : ℚ) + 1) *
        invExponentMatrix (loopExponentMatrix aL)ᵀ j i ≤ 1 := fun i ↦ by
    have hsum := sum_invExponentMatrix_transpose_eq
      (isNonsingularExponent_loopExponentMatrix (by omega) haL) hd_ge hL i
    simpa only [Pi.zero_apply, Nat.cast_zero, zero_add, one_mul, hsum] using hy_bounds i
  have hyC : ∀ i : Fin n,
      0 < ∑ j : Fin n, (((0 : Fin n → ℕ) j : ℚ) + 1) *
        invExponentMatrix (chainExponentMatrix aC)ᵀ j i ∧
      ∑ j : Fin n, (((0 : Fin n → ℕ) j : ℚ) + 1) *
        invExponentMatrix (chainExponentMatrix aC)ᵀ j i ≤ 1 := fun i ↦ by
    have hsum := sum_invExponentMatrix_transpose_eq
      ((isNonsingularExponent_chainExponentMatrix_iff aC).mpr fun j ↦ by have := haC j; omega)
      hd_ge hC i
    simpa only [Pi.zero_apply, Nat.cast_zero, zero_add, one_mul, hsum] using hy_bounds i
  have hdeg_S1 : ∀ r : κ,
      ∑ i : Fin n, ∑ j : Fin n,
        (S₁ r j : ℚ) * invExponentMatrix (loopExponentMatrix aL)ᵀ j i = 1 := by
    intro r
    have hr := (mem_mirrorLoopChiralExponents_iff aL _ r.1).mp r.2
    have hsum_deg : ((∑ i : Fin n, r.1 i * (loopExponentMatrix aL)ᵀ.clearedWeight i : ℕ) : ℚ) =
        ((loopExponentMatrix aL)ᵀ.clearedWeightDegree : ℚ) := by
      have hnat : ∑ i : Fin n, r.1 i * (loopExponentMatrix aL)ᵀ.clearedWeight i =
          (loopExponentMatrix aL)ᵀ.clearedWeightDegree := by
        simpa only [mul_comm] using hr.2.1
      exact_mod_cast hnat
    have hdL_ne : ((loopExponentMatrix aL)ᵀ.clearedWeightDegree : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (clearedWeightDegree_pos (loopExponentMatrix aL)ᵀ).ne'
    have hdeg := sum_mirrorTransformedCoord_eq_div_clearedWeightDegree hposL r.1
    rw [hsum_deg, div_self hdL_ne] at hdeg
    simpa only [mirrorTransformedCoord_eq_sum_invExponentMatrix, invExponentMatrix_transpose,
      transpose_apply] using hdeg.symm
  have hdeg_S2 : ∀ r : κ,
      ∑ i : Fin n, ∑ j : Fin n,
        (S₂ r j : ℚ) * invExponentMatrix (chainExponentMatrix aC)ᵀ j i = 1 := by
    intro r
    have hr_one : r.1 ∈ mirrorLoopChiralExponents aL
        (1 * (loopExponentMatrix aL)ᵀ.clearedWeightDegree) := by
      simpa only [one_mul] using r.2
    have hr2 := loopToChainMirrorExponent_mem_mirrorChainChiralExponents hn hn_odd hk_pos hk_last
      hd haL haC hL hC 1 hr_one
    rw [one_mul, mem_mirrorChainChiralExponents_iff] at hr2
    have hsum_deg : ((∑ i : Fin n, S₂ r i * (chainExponentMatrix aC)ᵀ.clearedWeight i : ℕ) : ℚ) =
        ((chainExponentMatrix aC)ᵀ.clearedWeightDegree : ℚ) := by
      have hnat : ∑ i : Fin n, S₂ r i * (chainExponentMatrix aC)ᵀ.clearedWeight i =
          (chainExponentMatrix aC)ᵀ.clearedWeightDegree := by
        simpa only [mul_comm] using hr2.2.1
      exact_mod_cast hnat
    have hdC_ne : ((chainExponentMatrix aC)ᵀ.clearedWeightDegree : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (clearedWeightDegree_pos (chainExponentMatrix aC)ᵀ).ne'
    have hdeg := sum_mirrorTransformedCoord_eq_div_clearedWeightDegree hposC (S₂ r)
    rw [hsum_deg, div_self hdC_ne] at hdeg
    simpa only [mirrorTransformedCoord_eq_sum_invExponentMatrix, invExponentMatrix_transpose,
      transpose_apply] using hdeg.symm
  have hdeg_zero : ∀ M : Matrix (Fin n) (Fin n) ℕ,
      (0 : ℚ) ≤ ∑ i : Fin n, ∑ j : Fin n,
        ((0 : Fin n → ℕ) j : ℚ) * invExponentMatrix M j i := fun M ↦ by
    simp
  have hana := loop_chain_mirror_bhkPeriodAnalytic_eq hn hn_odd hk_pos hk_last hd haL haC hL hC
    0 h0_mem ψ
  rw [loopToChainMirrorExponent_zero] at hana
  exact ⟨summable_bhkPeriodTerm_of_norm_lt hML hyL hdeg_S1 (hdeg_zero _) hψ,
    summable_bhkPeriodTerm_of_norm_lt hMC hyC hdeg_S2 (hdeg_zero _) hψ, hana⟩

/-- **Section 4 General Odd-Dimensional Loop–Chain Mirror Period Coincidence**:
for any odd $n \ge 5$, if a loop potential $W_{L(a^L)}$ and a chain potential $W_{C(a^C)}$ share
positive coprime weights $k$ of degree $d = \sum_i k_i$, then $k_{n-1} = 1$, both shifted chiral
exponent spans contain the lattice basis $\{\vec{V}_a\}_{a < n - 1}$, the mirror chiral exponent
sets have equal cardinality at every degree multiple $m \bar{d}$, and the formal and analytic BHK
periods of $Y(L(a^L)^{\mathsf{T}})$ and $Y(C(a^C)^{\mathsf{T}})$ coincide across all chiral sectors
$m \in \mathrm{Fin}(n - 1)$ as well as on the polydisc of convergence for $\mu_1 = 0$. -/
theorem section4_general_odd_n_mirror_period_coincidence {n : ℕ} (hn : 5 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i)
    (hk_gcd : (Finset.univ : Finset (Fin n)).gcd k = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d) :
    let κ := { T : Fin n → ℕ //
      T ∈ mirrorLoopChiralExponents aL (loopExponentMatrix aL)ᵀ.clearedWeightDegree }
    let S₁ : κ → Fin n → ℕ := fun r ↦ r.1
    let S₂ : κ → Fin n → ℕ := fun r ↦ loopToChainMirrorExponent aL d r.1
    k ⟨n - 1, by omega⟩ = 1 ∧
      (Set.range (latticeBasisVec k) ⊆
        Submodule.span ℤ
          ((fun s : Fin n → ℕ ↦ fun i ↦ (s i : ℤ) - 1) ''
            (loopChiralExponents aL k d : Set (Fin n → ℕ))) ∧
      Set.range (latticeBasisVec k) ⊆
        Submodule.span ℤ
          ((fun s : Fin n → ℕ ↦ fun i ↦ (s i : ℤ) - 1) ''
            (chainChiralExponents aC k d : Set (Fin n → ℕ)))) ∧
      (∀ m : ℕ,
        (mirrorLoopChiralExponents aL (m * (loopExponentMatrix aL)ᵀ.clearedWeightDegree)).card =
          (mirrorChainChiralExponents aC
            (m * (chainExponentMatrix aC)ᵀ.clearedWeightDegree)).card) ∧
      (∀ (m : Fin (n - 1)) {μ₁ : Fin n → ℕ},
        μ₁ ∈ mirrorLoopChiralExponents aL (m.1 * (loopExponentMatrix aL)ᵀ.clearedWeightDegree) →
        let μ₂ := loopToChainMirrorExponent aL d μ₁
        μ₂ ∈ mirrorChainChiralExponents aC (m.1 * (chainExponentMatrix aC)ᵀ.clearedWeightDegree) ∧
          periodExponentCone (loopExponentMatrix aL)ᵀ S₁ μ₁ =
            periodExponentCone (chainExponentMatrix aC)ᵀ S₂ μ₂ ∧
          bhkPeriodPowerSeries (loopExponentMatrix aL)ᵀ S₁ μ₁ =
            bhkPeriodPowerSeries (chainExponentMatrix aC)ᵀ S₂ μ₂ ∧
          ∀ ψ : κ → ℂ,
            bhkPeriodAnalytic (loopExponentMatrix aL)ᵀ S₁ μ₁ ψ =
              bhkPeriodAnalytic (chainExponentMatrix aC)ᵀ S₂ μ₂ ψ) ∧
      ∀ ψ : κ → ℂ, (∀ r : κ, ‖ψ r‖ < (Fintype.card κ : ℝ)⁻¹) →
        Summable (bhkPeriodTerm (loopExponentMatrix aL)ᵀ S₁ 0 ψ) ∧
          Summable (bhkPeriodTerm (chainExponentMatrix aC)ᵀ S₂ 0 ψ) ∧
          bhkPeriodAnalytic (loopExponentMatrix aL)ᵀ S₁ 0 ψ =
            bhkPeriodAnalytic (chainExponentMatrix aC)ᵀ S₂ 0 ψ := by
  intro κ S₁ S₂
  have hk_last : k ⟨n - 1, by omega⟩ = 1 :=
    k_last_eq_one_of_loop_chain_same_weights (by omega) hk_gcd hL hC
  have hspanL := span_loopChiralExponents_sub_one (by omega) hk_pos hk_last hd haL hL
  have hspanC := span_chainChiralExponents_sub_one (by omega) hk_pos hk_last hd haC hC
  have hsubL : Set.range (latticeBasisVec k) ⊆
      Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ fun i ↦ (s i : ℤ) - 1) ''
          (loopChiralExponents aL k d : Set (Fin n → ℕ))) := by
    rw [hspanL, ← span_latticeBasisVec_eq_weightKernelLattice (by omega) hk_last]
    exact Submodule.subset_span
  have hsubC : Set.range (latticeBasisVec k) ⊆
      Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ fun i ↦ (s i : ℤ) - 1) ''
          (chainChiralExponents aC k d : Set (Fin n → ℕ))) := by
    rw [hspanC, ← span_latticeBasisVec_eq_weightKernelLattice (by omega) hk_last]
    exact Submodule.subset_span
  refine ⟨hk_last, ⟨hsubL, hsubC⟩,
    fun m ↦ card_mirrorLoopChiralExponents_eq_card_mirrorChainChiralExponents (by omega) hn_odd
      hk_pos hk_last hd haL haC hL hC m,
    fun m μ₁ hμ₁ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · refine ⟨loopToChainMirrorExponent_mem_mirrorChainChiralExponents (by omega) hn_odd hk_pos
        hk_last hd haL haC hL hC m.1 hμ₁,
      (mirrorPeriodExponentCone_eq (by omega) hn_odd hk_pos hk_last hd haL haC hL hC m.1 hμ₁).1,
      loop_chain_mirror_bhkPeriodPowerSeries_eq (by omega) hn_odd hk_pos hk_last hd haL haC
        hL hC m.1 hμ₁,
      loop_chain_mirror_bhkPeriodAnalytic_eq (by omega) hn_odd hk_pos hk_last hd haL haC
        hL hC m.1 hμ₁⟩
  · exact loop_chain_mirror_fundamentalPeriod_summable_and_eq (by omega) hn_odd hk_pos hk_last
      hd haL haC hL hC ψ hψ

/-- **Appendix Table 1 Loop–Chain Mirror Period Coincidence**: for every one of the $111$
five-variable Calabi–Yau loop–chain mirror pairs in Appendix Table 1 (`idx : Fin 111`), the
mirror chiral rings have equal dimension and equal Hodge numbers $\bar{h}(1) = \bar{h}(2)$, and the
formal and analytic BHK periods coincide across all $m \in \mathrm{Fin}\, 4$. -/
theorem table1Rows_mirror_period_coincidence (idx : Fin 111) :
    let row := table1Rows idx
    let d := ∑ i : Fin 5, row.kShared i
    let ML := (loopExponentMatrix row.aLoop)ᵀ
    let MC := (chainExponentMatrix row.aChain)ᵀ
    let hML := (isNonsingularExponent_transpose_iff _).mpr
      (table1Rows_loop_isNonsingularExponent idx)
    let hMC := (isNonsingularExponent_transpose_iff _).mpr
      (table1Rows_chain_isNonsingularExponent idx)
    let κ := { T : Fin 5 → ℕ // T ∈ mirrorLoopChiralExponents row.aLoop ML.clearedWeightDegree }
    let S₁ : κ → Fin 5 → ℕ := fun r ↦ r.1
    let S₂ : κ → Fin 5 → ℕ := fun r ↦ loopToChainMirrorExponent row.aLoop d r.1
    (Module.finrank ℂ
        (invariantWeightedJacobianPiece hML (slSymmetrySubgroup ML)
          ML.clearedWeight ML.clearedWeightDegree) =
      Module.finrank ℂ
        (invariantWeightedJacobianPiece hMC (slSymmetrySubgroup MC)
          MC.clearedWeight MC.clearedWeightDegree) ∧
      Module.finrank ℂ
          (invariantChiralRingSubmodule hML (slSymmetrySubgroup ML)
            ML.clearedWeight ML.clearedWeightDegree) =
        Module.finrank ℂ
          (invariantChiralRingSubmodule hMC (slSymmetrySubgroup MC)
            MC.clearedWeight MC.clearedWeightDegree)) ∧
      (∀ (m : Fin 4) {μ₁ : Fin 5 → ℕ},
        μ₁ ∈ mirrorLoopChiralExponents row.aLoop (m.1 * ML.clearedWeightDegree) →
        let μ₂ := loopToChainMirrorExponent row.aLoop d μ₁
        μ₂ ∈ mirrorChainChiralExponents row.aChain (m.1 * MC.clearedWeightDegree) ∧
          bhkPeriodPowerSeries ML S₁ μ₁ = bhkPeriodPowerSeries MC S₂ μ₂ ∧
          ∀ ψ : κ → ℂ, bhkPeriodAnalytic ML S₁ μ₁ ψ = bhkPeriodAnalytic MC S₂ μ₂ ψ) ∧
      ∀ ψ : κ → ℂ, (∀ r : κ, ‖ψ r‖ < (Fintype.card κ : ℝ)⁻¹) →
        Summable (bhkPeriodTerm ML S₁ 0 ψ) ∧
          Summable (bhkPeriodTerm MC S₂ 0 ψ) ∧
          bhkPeriodAnalytic ML S₁ 0 ψ = bhkPeriodAnalytic MC S₂ 0 ψ := by
  intro row d ML MC hML hMC κ S₁ S₂
  have hk_pos := table1Rows_kShared_pos idx
  have hk_last : row.kShared ⟨4, by decide⟩ = 1 := table1Rows_kShared_last_eq_one idx
  have haL := table1Rows_aLoop_ge_two idx
  have haC := table1Rows_aChain_ge_two idx
  have hL := table1Rows_loop_sum_mul_eq idx
  have hC := table1Rows_chain_sum_mul_eq idx
  have hsec := section4_general_odd_n_mirror_period_coincidence (by decide : 5 ≤ 5)
    (by decide : Odd 5) hk_pos (table1Rows_gcd_kShared_eq_one idx) rfl haL haC hL hC
  refine ⟨finrank_invariantChiralRingSubmodule_loopTranspose_eq_chainTranspose
      hk_pos hk_last rfl haL haC hL hC,
    fun m μ₁ hμ₁ ↦ ?_, hsec.2.2.2.2⟩
  obtain ⟨hmem, _, hps, hana⟩ := hsec.2.2.2.1 m hμ₁
  exact ⟨hmem, hps, hana⟩

/-- **Non-degenerate positive-radius analytic witness on Row 5 (`table1Rows 4`, quintic
$\mathbb{P}^4_{(1,1,1,1,1)}$)**: the mirror deformation index type $\kappa$ is nonempty (containing
the fundamental deformation $\mathbf{1} = (1, 1, 1, 1, 1)$), and there exists a non-zero complex
deformation vector $\psi : \kappa \to \mathbb{C}$ strictly inside the convergence polydisc at which
both mirror loop and mirror chain fundamental period series are `Summable` and coincide. -/
theorem row5_quintic_nonzero_psi_period_coincidence :
    let row := table1Rows 4
    let d := ∑ i : Fin 5, row.kShared i
    let ML := (loopExponentMatrix row.aLoop)ᵀ
    let MC := (chainExponentMatrix row.aChain)ᵀ
    let κ := { T : Fin 5 → ℕ // T ∈ mirrorLoopChiralExponents row.aLoop ML.clearedWeightDegree }
    let S₁ : κ → Fin 5 → ℕ := fun r ↦ r.1
    let S₂ : κ → Fin 5 → ℕ := fun r ↦ loopToChainMirrorExponent row.aLoop d r.1
    Nonempty κ ∧
      ∃ ψ : κ → ℂ, (∀ r : κ, ψ r ≠ 0) ∧
        (∀ r : κ, ‖ψ r‖ < (Fintype.card κ : ℝ)⁻¹) ∧
        Summable (bhkPeriodTerm ML S₁ 0 ψ) ∧
        Summable (bhkPeriodTerm MC S₂ 0 ψ) ∧
        bhkPeriodAnalytic ML S₁ 0 ψ = bhkPeriodAnalytic MC S₂ 0 ψ := by
  intro row d ML MC κ S₁ S₂
  have h1_mem : (1 : Fin 5 → ℕ) ∈ mirrorLoopChiralExponents row.aLoop ML.clearedWeightDegree := by
    rw [mem_mirrorLoopChiralExponents_iff]
    refine ⟨fun i ↦ by have := table1Rows_aLoop_ge_two 4 i; dsimp only [row]; simp; omega, ?_,
      fun γ hγ ↦ ?_⟩
    · have hsum := sum_clearedWeight_transpose_eq_clearedWeightDegree
        (table1Rows_loop_isStrictCalabiYauExponent 4)
        (table1Rows_loopTranspose_hasPositiveRationalWeights 4)
      simpa only [Pi.one_apply, mul_one] using hsum
    · rw [expSymmetryPolyAut_monomialProd_eq_self_iff]
      simpa only [Pi.one_apply, one_smul] using (mem_slSymmetrySubgroup_iff ML γ).mp hγ
  have hne : Nonempty κ := ⟨⟨1, h1_mem⟩⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := (2 * (Fintype.card κ : ℝ))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by linarith)
  have hc_lt : c < (Fintype.card κ : ℝ)⁻¹ :=
    inv_strictAnti₀ hcard_pos (by linarith)
  let ψ : κ → ℂ := fun _ ↦ (c : ℂ)
  have hψ_ne : ∀ r : κ, ψ r ≠ 0 := fun _ ↦ Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hψ_norm : ∀ r : κ, ‖ψ r‖ < (Fintype.card κ : ℝ)⁻¹ := fun _ ↦ by
    simpa only [ψ, Complex.norm_real, Real.norm_of_nonneg hc_pos.le] using hc_lt
  obtain ⟨hS1, hS2, heq⟩ := (table1Rows_mirror_period_coincidence 4).2.2 ψ hψ_norm
  exact ⟨hne, ψ, hψ_ne, hψ_norm, hS1, hS2, heq⟩

end MirrorPeriodCoincidence

end Papers.arxiv_2012_03320
