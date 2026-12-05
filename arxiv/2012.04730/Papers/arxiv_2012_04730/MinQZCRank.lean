module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wayne W. Wheeler, "An Axiomatic Approach to
   Tensor Rank Functions", arXiv:2012.04730, https://arxiv.org/abs/2012.04730. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04730.LargeModeRank
public import Mathlib.Order.Lattice.Nat

/-!
# Minimum QZC Rank Function and Characterization Sets

Formalizes Proposition 3.3 (`prop:min`, Qi et al. Theorem 2.3) and sets up the candidate
characterization sets $S_0(\mathcal{X})$ and $S_1(\mathcal{X})$ for Proposition 3.7
(`prop:mincond`) from Section 3 (`sec:QZCrank`) of Wayne W. Wheeler, *An Axiomatic Approach to
Tensor Rank Functions* (`arXiv:2012.04730`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `QZCRankLE`, `minQZCRank`, `minQZCRank_le`: partial order on QZC rank functions and the
  minimum QZC rank function $\mu(\mathcal{X})$.
- `isQZCRankFunction_minQZCRank`, `minQZCRank_unique`: Proposition 3.3, existence and uniqueness
  of the minimum QZC rank function $\mu$.
- `minCondIdentitySet`, `minCondSubmatrixSet`, `charMinQZCRank`: the identity-subtensor set
  $S_0(\mathcal{X})$, submatrix-rank set $S_1(\mathcal{X})$, and candidate characterization function
  of Proposition 3.7.
-/

public section

namespace Papers.arxiv_2012_04730

/-! ### 1. Proposition 3.3 (`prop:min`): Existence and uniqueness of $\mu$ -/

/-- Partial ordering $r_1 \preceq r_2$ on QZC rank functions:
$r_1(\mathcal{X}) \le r_2(\mathcal{X})$ for every tensor $\mathcal{X}$. -/
def QZCRankLE (r₁ r₂ : RealTensor → ℕ) : Prop :=
  ∀ X, r₁ X ≤ r₂ X

theorem qzcRankLE_def (r₁ r₂ : RealTensor → ℕ) :
    QZCRankLE r₁ r₂ ↔ ∀ X, r₁ X ≤ r₂ X := Iff.rfl

/-- The minimum QZC rank function
$\mu(\mathcal{X}) = \min \{r(\mathcal{X}) \mid r \text{ is a QZC rank function}\}$. -/
noncomputable def minQZCRank (X : RealTensor) : ℕ :=
  sInf {k : ℕ | ∃ r, IsQZCRankFunction r ∧ r X = k}

theorem minQZCRank_def (X : RealTensor) :
    minQZCRank X = sInf {k : ℕ | ∃ r, IsQZCRankFunction r ∧ r X = k} := by
  unfold minQZCRank
  rfl

theorem minQZCRank_le {r : RealTensor → ℕ} (hr : IsQZCRankFunction r) :
    QZCRankLE minQZCRank r :=
  fun _ => Nat.sInf_le ⟨r, hr, rfl⟩

private theorem exists_isQZCRankFunction_eq_minQZCRank (X : RealTensor) :
    ∃ r, IsQZCRankFunction r ∧ r X = minQZCRank X :=
  Nat.sInf_mem (s := {k : ℕ | ∃ r, IsQZCRankFunction r ∧ r X = k})
    ⟨largeModeQZCRank X, largeModeQZCRank, isQZCRankFunction_largeModeQZCRank, rfl⟩

/-- Proposition 3.3 (`prop:min`, Qi et al., Theorem 2.3): `minQZCRank` is a QZC rank function. -/
theorem isQZCRankFunction_minQZCRank : IsQZCRankFunction minQZCRank where
  zero_iff X := by
    obtain ⟨r, hr, hreq⟩ := exists_isQZCRankFunction_eq_minQZCRank X
    rw [← hreq]
    exact hr.zero_iff X
  one_iff X := by
    obtain ⟨r, hr, hreq⟩ := exists_isQZCRankFunction_eq_minQZCRank X
    rw [← hreq]
    exact hr.one_iff X
  identity_eq hM hN := by
    obtain ⟨r, hr, hreq⟩ := exists_isQZCRankFunction_eq_minQZCRank _
    rw [← hreq, hr.identity_eq hM hN]
  embedMatrix_eq hI₁ hI₂ N hN A := by
    obtain ⟨r, hr, hreq⟩ := exists_isQZCRankFunction_eq_minQZCRank _
    rw [← hreq, hr.embedMatrix_eq hI₁ hI₂ N hN A]
  smul_eq {α} hα X := by
    refine le_antisymm ?_ ?_
    · obtain ⟨r, hr, hreq⟩ := exists_isQZCRankFunction_eq_minQZCRank X
      calc minQZCRank (smulTensor α X) ≤ r (smulTensor α X) := minQZCRank_le hr _
        _ = r X := hr.smul_eq hα X
        _ = minQZCRank X := hreq
    · obtain ⟨r, hr, hreq⟩ := exists_isQZCRankFunction_eq_minQZCRank (smulTensor α X)
      have hback : X = smulTensor α⁻¹ (smulTensor α X) := by
        rw [smulTensor_smulTensor, inv_mul_cancel₀ hα, one_smulTensor]
      calc minQZCRank X = minQZCRank (smulTensor α⁻¹ (smulTensor α X)) := by rw [← hback]
        _ ≤ r (smulTensor α⁻¹ (smulTensor α X)) := minQZCRank_le hr _
        _ = r (smulTensor α X) := hr.smul_eq (inv_ne_zero hα) _
        _ = minQZCRank (smulTensor α X) := hreq
  permuteModes_eq X π := by
    refine le_antisymm ?_ ?_
    · obtain ⟨r, hr, hreq⟩ := exists_isQZCRankFunction_eq_minQZCRank X
      calc minQZCRank (permuteModes X π) ≤ r (permuteModes X π) := minQZCRank_le hr _
        _ = r X := hr.permuteModes_eq X π
        _ = minQZCRank X := hreq
    · obtain ⟨r, hr, hreq⟩ := exists_isQZCRankFunction_eq_minQZCRank (permuteModes X π)
      let π' : Equiv.Perm (Fin (permuteModes X π).order) := π⁻¹
      have hback : X = permuteModes (permuteModes X π) π' := by
        change X = permuteModes (permuteModes X π) (π⁻¹ : Equiv.Perm (Fin X.order))
        rw [permuteModes_permuteModes, mul_inv_cancel, permuteModes_one]
      calc minQZCRank X = minQZCRank (permuteModes (permuteModes X π) π') := by rw [← hback]
        _ ≤ r (permuteModes (permuteModes X π) π') := minQZCRank_le hr _
        _ = r (permuteModes X π) := hr.permuteModes_eq (permuteModes X π) π'
        _ = minQZCRank (permuteModes X π) := hreq
  subtensor_le {Y X} hYX := by
    obtain ⟨r, hr, hreq⟩ := exists_isQZCRankFunction_eq_minQZCRank X
    calc minQZCRank Y ≤ r Y := minQZCRank_le hr Y
      _ ≤ r X := hr.subtensor_le hYX
      _ = minQZCRank X := hreq

/-- Proposition 3.3 (`prop:min`, Qi et al., Theorem 2.3): Uniqueness of the minimum QZC rank
function $\mu$. -/
theorem minQZCRank_unique {r : RealTensor → ℕ} (hr : IsQZCRankFunction r)
    (hmin : ∀ r', IsQZCRankFunction r' → QZCRankLE r r') :
    r = minQZCRank := by
  funext X
  exact le_antisymm (hmin minQZCRank isQZCRankFunction_minQZCRank X) (minQZCRank_le hr X)

/-! ### 2. Characterization sets and candidate function for Proposition 3.7 (`prop:mincond`) -/

/-- The set $S_0(\mathcal{X}) = \{M \mid \mathcal{I}_{M, N} \text{ is a subtensor of some }
\mathcal{Y} \sim \mathcal{X}\}$ for tensors of order $N \ge 2$. -/
def minCondIdentitySet (X : RealTensor) : Set ℕ :=
  {M : ℕ | ∃ (hM : 0 < M) (hN : 2 ≤ X.order) (Y : RealTensor),
    TensorEquiv Y X ∧ IsSubtensor (identityTensor M X.order hM (by omega)) Y}

theorem mem_minCondIdentitySet {X : RealTensor} {M : ℕ} :
    M ∈ minCondIdentitySet X ↔
      ∃ (hM : 0 < M) (hN : 2 ≤ X.order) (Y : RealTensor),
        TensorEquiv Y X ∧ IsSubtensor (identityTensor M X.order hM (by omega)) Y := by
  unfold minCondIdentitySet
  exact Set.mem_ofPred

/-- The set $S_1(\mathcal{X}) = \{\mathrm{rank}(\mathbf{A}) \mid \mathbf{A} \text{ is a
submatrix of some } \mathcal{Y} \sim \mathcal{X}\}$. -/
def minCondSubmatrixSet (X : RealTensor) : Set ℕ :=
  {k : ℕ | ∃ (m l : ℕ) (A : Matrix (Fin m) (Fin l) ℝ) (Y : RealTensor),
    TensorEquiv Y X ∧ IsSubmatrixOf A Y ∧ A.rank = k}

theorem mem_minCondSubmatrixSet {X : RealTensor} {k : ℕ} :
    k ∈ minCondSubmatrixSet X ↔
      ∃ (m l : ℕ) (A : Matrix (Fin m) (Fin l) ℝ) (Y : RealTensor),
        TensorEquiv Y X ∧ IsSubmatrixOf A Y ∧ A.rank = k := by
  unfold minCondSubmatrixSet
  exact Set.mem_ofPred

/-- Upper boundedness of $S_0(\mathcal{X}) \cup S_1(\mathcal{X}) \cup \{2\}$. -/
theorem minCondSet_bddAbove (X : RealTensor) :
    BddAbove (minCondIdentitySet X ∪ minCondSubmatrixSet X ∪ {2}) := by
  refine ⟨max 2 (Finset.univ.sup X.dims), fun k hk => ?_⟩
  rcases hk with (hM | hk1) | hk2
  · rcases hM with ⟨hM, _, Y, hYX, hsub⟩
    rw [isSubtensor_def] at hsub
    rcases hsub with ⟨hord, ι, hmono, _⟩
    have hcard := Fintype.card_le_of_injective (ι ⟨0, Y.order_pos⟩) (hmono _).injective
    simp only [Fintype.card_fin] at hcard
    rw [identityTensor_dims] at hcard
    dsimp only at hcard
    have hsup : Y.dims ⟨0, Y.order_pos⟩ ≤ Finset.univ.sup X.dims := by
      rw [← tensorEquiv_sup_dims_eq hYX]
      exact Finset.le_sup (Finset.mem_univ _)
    exact le_trans (hcard.trans hsup) (le_max_right _ _)
  · rcases hk1 with ⟨m, l, A, Y, hYX, hsubmat, rfl⟩
    rw [isSubmatrixOf_def] at hsubmat
    rcases hsubmat with ⟨Z, hZY, hmat⟩
    rw [isSubtensor_def] at hZY
    rcases hZY with ⟨hord, ι, hmono, _⟩
    have hZ_le : ∀ n : Fin Z.order, Z.dims n ≤ Finset.univ.sup X.dims := by
      intro n
      have hcard := Fintype.card_le_of_injective (ι (finCongr hord n)) (hmono _).injective
      have hm_eq : finCongr hord.symm (finCongr hord n) = n := Fin.ext rfl
      simp only [Fintype.card_fin, hm_eq] at hcard
      rw [← tensorEquiv_sup_dims_eq hYX]
      exact hcard.trans (Finset.le_sup (Finset.mem_univ _))
    rcases hmat with ⟨_, hm, _, _⟩ | ⟨_, _, hk, _⟩ | ⟨n₁, _, _, hm, _, _, _⟩
    · exact ((le_trans (Matrix.rank_le_height A) hm.le).trans (hZ_le _)).trans (le_max_right _ _)
    · exact ((le_trans (Matrix.rank_le_width A) hk.le).trans (hZ_le _)).trans (le_max_right _ _)
    · exact ((le_trans (Matrix.rank_le_height A) hm.le).trans (hZ_le _)).trans (le_max_right _ _)
  · simp only [Set.mem_singleton_iff] at hk2
    rw [hk2]
    exact le_max_left _ _

/-- The candidate minimum QZC rank function defined by the three conditions of
Proposition 3.7. -/
noncomputable def charMinQZCRank (X : RealTensor) : ℕ :=
  @ite ℕ (IsZero X) (Classical.propDecidable _) 0
    (@ite ℕ (IsRankOne X) (Classical.propDecidable _) 1
      (sSup (minCondIdentitySet X ∪ minCondSubmatrixSet X ∪ {2})))

theorem charMinQZCRank_def (X : RealTensor) :
    charMinQZCRank X =
      @ite ℕ (IsZero X) (Classical.propDecidable _) 0
        (@ite ℕ (IsRankOne X) (Classical.propDecidable _) 1
          (sSup (minCondIdentitySet X ∪ minCondSubmatrixSet X ∪ {2}))) := by
  unfold charMinQZCRank
  rfl

@[simp]
theorem charMinQZCRank_of_isZero {X : RealTensor} (h : IsZero X) :
    charMinQZCRank X = 0 := by
  rw [charMinQZCRank_def]
  split_ifs
  rfl

@[simp]
theorem charMinQZCRank_of_isRankOne {X : RealTensor} (h : IsRankOne X) :
    charMinQZCRank X = 1 := by
  rw [charMinQZCRank_def]
  split_ifs with hz
  · exact absurd hz h.ne_zero
  · rfl

theorem charMinQZCRank_of_not {X : RealTensor} (h0 : ¬IsZero X) (h1 : ¬IsRankOne X) :
    charMinQZCRank X = sSup (minCondIdentitySet X ∪ minCondSubmatrixSet X ∪ {2}) := by
  rw [charMinQZCRank_def]
  split_ifs
  rfl

private theorem identityTensor_order_congr_aux {M N₁ N₂ : ℕ} (hM : 0 < M)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (h : N₁ = N₂) :
    identityTensor M N₁ hM hN₁ = identityTensor M N₂ hM hN₂ := by
  subst h; rfl

/-- `charMinQZCRank` is invariant under tensor equivalence $\sim$. -/
theorem charMinQZCRank_tensorEquiv {X Y : RealTensor} (h : TensorEquiv X Y) :
    charMinQZCRank X = charMinQZCRank Y := by
  have h0 : IsZero X ↔ IsZero Y := h.isZero_iff
  have h1 : IsRankOne X ↔ IsRankOne Y := h.isRankOne_iff
  have hord : X.order = Y.order := h.order_eq
  have hS0 : minCondIdentitySet X = minCondIdentitySet Y := by
    ext M
    simp only [minCondIdentitySet, Set.mem_ofPred]
    refine ⟨fun ⟨hM, hN, Z, hZX, hsub⟩ => ?_, fun ⟨hM, hN, Z, hZY, hsub⟩ => ?_⟩
    · refine ⟨hM, hord ▸ hN, Z, tensorEquiv_trans hZX h, ?_⟩
      rw [identityTensor_order_congr_aux hM (by omega) (by omega) hord.symm]
      exact hsub
    · refine ⟨hM, hord.symm ▸ hN, Z, tensorEquiv_trans hZY (tensorEquiv_symm h), ?_⟩
      rw [identityTensor_order_congr_aux hM (by omega) (by omega) hord]
      exact hsub
  have hS1 : minCondSubmatrixSet X = minCondSubmatrixSet Y := by
    ext k
    simp only [minCondSubmatrixSet, Set.mem_ofPred]
    exact ⟨fun ⟨m, l, A, Z, hZX, hsub, hr⟩ => ⟨m, l, A, Z, tensorEquiv_trans hZX h, hsub, hr⟩,
      fun ⟨m, l, A, Z, hZY, hsub, hr⟩ =>
        ⟨m, l, A, Z, tensorEquiv_trans hZY (tensorEquiv_symm h), hsub, hr⟩⟩
  by_cases hz : IsZero X
  · rw [charMinQZCRank_of_isZero hz, charMinQZCRank_of_isZero (h0.mp hz)]
  · have hz' : ¬IsZero Y := fun h' => hz (h0.mpr h')
    by_cases hr1 : IsRankOne X
    · rw [charMinQZCRank_of_isRankOne hr1, charMinQZCRank_of_isRankOne (h1.mp hr1)]
    · have hr1' : ¬IsRankOne Y := fun h' => hr1 (h1.mpr h')
      rw [charMinQZCRank_of_not hz hr1, charMinQZCRank_of_not hz' hr1', hS0, hS1]

/-- For every nonzero tensor $\mathcal{X}$ that is not rank-one, `2 ≤ charMinQZCRank X`. -/
theorem two_le_charMinQZCRank_of_not_isRankOne {X : RealTensor}
    (h0 : ¬IsZero X) (h1 : ¬IsRankOne X) : 2 ≤ charMinQZCRank X := by
  rw [charMinQZCRank_of_not h0 h1]
  exact le_csSup (minCondSet_bddAbove X) (Or.inr rfl)

end Papers.arxiv_2012_04730
