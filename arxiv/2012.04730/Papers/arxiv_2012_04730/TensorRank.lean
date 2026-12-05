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

public import Papers.arxiv_2012_04730.QZCRank
public import Papers.arxiv_2012_04730.Unfolding
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Axioms for Tensor Rank Functions, CP Rank, and Tucker Monotonicity

Formalizes Definition 4.1 (`IsTensorRankFunction`), the verification that canonical polyadic (CP)
rank is a tensor rank function (`cpRankTensor`), and Tucker monotonicity and left-inverse invariance
from Section 4 (`sec:rank`) of Wayne W. Wheeler, *An Axiomatic Approach to Tensor Rank Functions*
(`arXiv:2012.04730`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `IsTensorRankFunction`: Definition 4.1, the six axioms (TR1)–(TR6) for a tensor rank function.
- `IsTensorRankFunction.order_two_eq`: agreement with matrix rank on all order-$2$ tensors.
- `cpRankTensor`, `isTensorRankFunction_cpRankTensor`: the canonical polyadic rank is a tensor
  rank function.
- `IsTensorRankFunction.tucker_le`, `IsTensorRankFunction.modeMul_eq_of_leftInverse`,
  `IsTensorRankFunction.tucker_eq_of_leftInverse`: monotonicity under the Tucker operator and
  invariance under left-invertible mode factors.
-/

public section

namespace Papers.arxiv_2012_04730

open scoped Matrix

/-! ### 1. Definition 4.1: Tensor rank functions -/

/-- A function $r : \mathcal{T} \to \mathbb{N}$ is a *tensor rank function* if it satisfies the
six axioms (TR1)–(TR6). -/
structure IsTensorRankFunction (r : RealTensor → ℕ) : Prop where
  /-- (TR1) $r(\mathcal{X}) = 1 \iff \mathcal{X}$ is a rank-one tensor. -/
  one_iff : ∀ X, r X = 1 ↔ IsRankOne X
  /-- (TR2) $r(\mathcal{I}_{M, N}) = M$ for $N \ge 2$. -/
  identity_eq : ∀ {M N : ℕ} (hM : 0 < M) (hN : 2 ≤ N),
    r (identityTensor M N hM (by omega)) = M
  /-- (TR3) If $\mathcal{X} \in \mathbb{R}^{I_1 \times I_2}$, then $r(\mathcal{X})$ equals the
  matrix rank of $\mathcal{X}$. -/
  matrix_eq : ∀ {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (A : Matrix (Fin I₁) (Fin I₂) ℝ),
    r (embedMatrix hI₁ hI₂ 2 le_rfl A) = A.rank
  /-- (TR4) Appending a trailing mode of dimension $1$ preserves $r$. -/
  appendOneDim_eq : ∀ X : RealTensor, r (appendOneDim X) = r X
  /-- (TR5) Mode permutation preserves $r$. -/
  permuteModes_eq : ∀ (X : RealTensor) (π : Equiv.Perm (Fin X.order)),
    r (permuteModes X π) = r X
  /-- (TR6) Mode-$n$ matrix multiplication cannot increase $r$. -/
  modeMul_le : ∀ (X : RealTensor) (n : Fin X.order) {J : ℕ} (hJ : 0 < J)
    (A : Matrix (Fin J) (Fin (X.dims n)) ℝ), r (modeMul X n hJ A) ≤ r X

/-- For any tensor of order $2$, a tensor rank function agrees with the matrix rank of its
underlying $I_1 \times I_2$ matrix. -/
theorem IsTensorRankFunction.order_two_eq {r : RealTensor → ℕ} (hr : IsTensorRankFunction r)
    {X : RealTensor} (hord : X.order = 2) :
    r X = (sliceMatrix X ⟨0, by omega⟩ ⟨1, by omega⟩).rank := by
  rcases X with ⟨N, hN, d, hd, e⟩
  dsimp at hord
  subst hord
  have h1 : ∀ n : Fin 2, 2 ≤ n.val → d n = 1 := fun n hn => by omega
  have hX := eq_embedMatrix_sliceMatrix (X := ⟨2, hN, d, hd, e⟩) le_rfl h1
  conv_lhs => rw [hX]
  exact hr.matrix_eq _ _ _

/-! ### 2. Canonical polyadic (CP) rank as a tensor rank function -/

/-- The canonical polyadic (CP) rank of a real tensor $\mathcal{X}$. -/
noncomputable def cpRankTensor (X : RealTensor) : ℕ :=
  Matrix.cpRank X.entry

theorem cpRankTensor_def (X : RealTensor) :
    cpRankTensor X = Matrix.cpRank X.entry := by
  unfold cpRankTensor
  rfl

private theorem cpRankTensor_one_iff (X : RealTensor) :
    cpRankTensor X = 1 ↔ IsRankOne X := by
  constructor
  · intro hr1
    rw [cpRankTensor_def] at hr1
    have hle : Matrix.cpRank X.entry ≤ 1 := hr1.le
    rw [Matrix.cpRank_le_iff, Matrix.isCPDecomp_iff_unweighted X.order_pos] at hle
    rcases hle with ⟨u, hu⟩
    rw [Fin.sum_univ_one] at hu
    rw [isRankOne_def]
    refine ⟨u 0, fun n hn => ?_, hu⟩
    have hzero : X.entry = 0 := by
      rw [hu]
      ext idx
      rw [Matrix.outerProd_apply, Pi.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ n) (congr_fun hn (idx n))
    have hcp0 : Matrix.cpRank X.entry = 0 := Matrix.cpRank_eq_zero_iff.mpr hzero
    omega
  · rw [isRankOne_def]
    rintro ⟨a, ha, hentry⟩
    rw [cpRankTensor_def, hentry]
    refine Matrix.cpRank_outerProd_eq_one ?_
    have hex : ∀ n : Fin X.order, ∃ i : Fin (X.dims n), a n i ≠ 0 := fun n => by
      by_contra h
      push Not at h
      exact ha n (funext h)
    choose idx hidx using hex
    intro hzero
    have hval := congr_fun hzero idx
    rw [Matrix.outerProd_apply, Pi.zero_apply] at hval
    exact Finset.prod_ne_zero_iff.mpr (fun n _ => hidx n) hval

private theorem cpRankTensor_identity_eq {M N : ℕ} (hM : 0 < M) (hN : 2 ≤ N) :
    cpRankTensor (identityTensor M N hM (by omega)) = M := by
  classical
  let f : (Fin N → Fin M) → ℝ := (identityTensor M N hM (by omega)).entry
  have hf : cpRankTensor (identityTensor M N hM (by omega)) = Matrix.cpRank f := by
    rw [cpRankTensor_def]
    rfl
  rw [hf]
  have hup : Matrix.cpRank f ≤ M := by
    refine Matrix.cpRank_le_of_isCPDecomp
      ((Matrix.isCPDecomp_iff_unweighted (by omega : 0 < N)).mpr ?_)
    refine ⟨fun i _ => Pi.single i (1 : ℝ), ?_⟩
    ext idx
    dsimp only [f]
    simp only [Finset.sum_apply, Matrix.outerProd_apply]
    have hi0 : idx ⟨0, by omega⟩ ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
    rw [Finset.sum_eq_single (idx ⟨0, by omega⟩)]
    · by_cases hall : ∀ k : Fin N, idx k = idx ⟨0, by omega⟩
      · rw [identityTensor_entry_of_eq hall]
        symm
        exact Finset.prod_eq_one fun k _ => by rw [hall k, Pi.single_eq_same]
      · rw [identityTensor_entry_of_ne hall]
        push Not at hall
        rcases hall with ⟨k₀, hk₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
    · intro i _ hi
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp [hi.symm])
    · intro h
      exact False.elim (h hi0)
  have hlow : M ≤ Matrix.cpRank f := by
    let k0 : Fin N := ⟨0, by omega⟩
    let k1 : Fin N := ⟨1, by omega⟩
    have hk10 : k1 ≠ k0 := by simp [Fin.ext_iff, k0, k1]
    let c : Fin M → ((j : {j : Fin N // j ≠ k0}) → Fin M) := fun j _ => j
    have hsub :
        (Matrix.modeUnfold k0 f).submatrix id c = (1 : Matrix (Fin M) (Fin M) ℝ) := by
      ext i j
      rw [Matrix.submatrix_apply, id_eq, Matrix.modeUnfold_apply, Matrix.one_apply]
      dsimp only [f]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        refine identityTensor_entry_of_eq fun m => ?_
        by_cases hm : m = k0 <;> simp [hm, k0, c]
      · simp only [hij, ↓reduceIte]
        refine identityTensor_entry_of_ne fun hall => hij ?_
        have h0 := hall k1
        simp only [k0, hk10, ↓reduceDIte, c] at h0
        exact h0.symm
    have hrank : M ≤ (Matrix.modeUnfold k0 f).rank := by
      have h1 : (1 : Matrix (Fin M) (Fin M) ℝ).rank = M := by
        rw [Matrix.rank_one, Fintype.card_fin]
      calc
        M = (1 : Matrix (Fin M) (Fin M) ℝ).rank := h1.symm
        _ = ((Matrix.modeUnfold k0 f).submatrix id c).rank := by rw [hsub]
        _ ≤ (Matrix.modeUnfold k0 f).rank := Matrix.rank_submatrix_le _ id c
    exact hrank.trans (Matrix.rank_modeUnfold_le_cpRank k0 f)
  exact le_antisymm hup hlow

private theorem cpRankTensor_matrix_eq {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂)
    (A : Matrix (Fin I₁) (Fin I₂) ℝ) :
    cpRankTensor (embedMatrix hI₁ hI₂ 2 le_rfl A) = A.rank := by
  let f := (embedMatrix hI₁ hI₂ 2 le_rfl A).entry
  have hf : cpRankTensor (embedMatrix hI₁ hI₂ 2 le_rfl A) = Matrix.cpRank f := by
    rw [cpRankTensor_def]
  rw [hf]
  have hup : Matrix.cpRank f ≤ A.rank := by
    obtain ⟨L, R, hLR⟩ := Matrix.exists_eq_mul_fin_rank A
    refine Matrix.cpRank_le_of_isCPDecomp
      ((Matrix.isCPDecomp_iff_unweighted (embedMatrix hI₁ hI₂ 2 le_rfl A).order_pos).mpr ?_)
    let u : Fin A.rank → (k : Fin (embedMatrix hI₁ hI₂ 2 le_rfl A).order) →
        Fin ((embedMatrix hI₁ hI₂ 2 le_rfl A).dims k) → ℝ := fun t k i =>
      if hk : k.val = 0 then
        L (Fin.cast (by rw [embedMatrix_dims]; split_ifs; omega) i) t
      else
        have hklt : k.val < 2 := Nat.lt_of_lt_of_eq k.isLt (embedMatrix_order hI₁ hI₂ 2 le_rfl A)
        R t (Fin.cast (by rw [embedMatrix_dims]; split_ifs <;> omega) i)
    refine ⟨u, ?_⟩
    ext idx
    dsimp only [f]
    simp only [Finset.sum_apply, Matrix.outerProd_apply]
    have hprod : ∀ x : Fin A.rank,
        (∏ k : Fin (embedMatrix hI₁ hI₂ 2 le_rfl A).order, u x k (idx k)) =
          u x ⟨0, by simp⟩ (idx ⟨0, by simp⟩) * u x ⟨1, by simp⟩ (idx ⟨1, by simp⟩) :=
      fun x => by simp only [embedMatrix_order]; exact Fin.prod_univ_two _
    simp_rw [hprod]
    rw [embedMatrix_entry]
    have hLR_ij : ∀ a b, A a b = (L * R) a b := fun a b => congr_fun (congr_fun hLR a) b
    rw [hLR_ij, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [u]
  have hlow : A.rank ≤ Matrix.cpRank f := by
    let k0 : Fin (embedMatrix hI₁ hI₂ 2 le_rfl A).order := ⟨0, by simp⟩
    let r_map : Fin I₁ → Fin ((embedMatrix hI₁ hI₂ 2 le_rfl A).dims k0) :=
      Fin.cast (embedMatrix_dims_zero hI₁ hI₂ 2 le_rfl A).symm
    let c_map : Fin I₂ →
        ((j : {j : Fin (embedMatrix hI₁ hI₂ 2 le_rfl A).order // j ≠ k0}) →
          Fin ((embedMatrix hI₁ hI₂ 2 le_rfl A).dims j.1)) := fun j j' =>
      have hne0 : j'.1.val ≠ 0 := fun h => j'.2 (Fin.ext h)
      have hjlt : j'.1.val < 2 :=
        Nat.lt_of_lt_of_eq j'.1.isLt (embedMatrix_order hI₁ hI₂ 2 le_rfl A)
      Fin.cast (by rw [embedMatrix_dims]; split_ifs <;> omega) j
    have hsub : (Matrix.modeUnfold k0 f).submatrix r_map c_map = A := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.modeUnfold_apply]
      dsimp only [f]
      rw [embedMatrix_entry]
      congr 1
    rw [← hsub]
    exact (Matrix.rank_submatrix_le _ r_map c_map).trans
      (Matrix.rank_modeUnfold_le_cpRank k0 f)
  exact le_antisymm hup hlow

private theorem cpRankTensor_appendOneDim_eq (X : RealTensor) :
    cpRankTensor (appendOneDim X) = cpRankTensor X := by
  refine le_antisymm ?_ ?_
  · rw [cpRankTensor_def, cpRankTensor_def]
    set r := Matrix.cpRank X.entry
    have hcp := Matrix.isCPDecomp_cpRank X.entry
    rw [Matrix.isCPDecomp_iff_unweighted X.order_pos] at hcp
    rcases hcp with ⟨u, hu⟩
    refine Matrix.cpRank_le_of_isCPDecomp
      ((Matrix.isCPDecomp_iff_unweighted (appendOneDim X).order_pos).mpr ?_)
    let u' : Fin r → (k : Fin (appendOneDim X).order) → Fin ((appendOneDim X).dims k) → ℝ :=
      fun t k i =>
        if hk : k.val < X.order then
          u t ⟨k.val, hk⟩ (Fin.cast (appendOneDim_dims_castSucc X ⟨k.val, hk⟩) i)
        else 1
    refine ⟨u', ?_⟩
    ext idx
    let idx' : ∀ m : Fin (X.order + 1), Fin ((appendOneDim X).dims m) := idx
    have hentry :
        (appendOneDim X).entry idx =
          X.entry fun n => Fin.cast (appendOneDim_dims_castSucc X n) (idx' n.castSucc) :=
      appendOneDim_entry X idx'
    rw [hentry, hu, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.outerProd_apply, Matrix.outerProd_apply]
    have hprod :
        (∏ k : Fin (appendOneDim X).order, u' t k (idx k)) =
          (∏ n : Fin X.order, u' t n.castSucc (idx' n.castSucc)) *
            u' t (Fin.last X.order) (idx' (Fin.last X.order)) :=
      Fin.prod_univ_castSucc (fun k : Fin (X.order + 1) => u' t k (idx' k))
    rw [hprod]
    have hlast : u' t (Fin.last X.order) (idx' (Fin.last X.order)) = 1 := by
      simp [u']
    rw [hlast, mul_one]
    refine Finset.prod_congr rfl fun n _ => ?_
    simp [u', n.isLt, idx']
  · rw [cpRankTensor_def, cpRankTensor_def]
    set r := Matrix.cpRank (appendOneDim X).entry
    have hcp := Matrix.isCPDecomp_cpRank (appendOneDim X).entry
    rw [Matrix.isCPDecomp_iff_unweighted (appendOneDim X).order_pos] at hcp
    rcases hcp with ⟨v, hv⟩
    let klast : Fin (appendOneDim X).order := Fin.last X.order
    let c : Fin r → ℝ := fun t => v t klast ⟨0, by simp [klast]⟩
    let w : Fin r → (n : Fin X.order) → Fin (X.dims n) → ℝ := fun t n i =>
      v t n.castSucc (Fin.cast (appendOneDim_dims_castSucc X n).symm i)
    refine Matrix.cpRank_le_of_isCPDecomp ⟨c, w, ?_⟩
    ext idx
    let idx' : (k : Fin (appendOneDim X).order) → Fin ((appendOneDim X).dims k) := fun k =>
      if hk : k.val < X.order then
        Fin.cast (appendOneDim_dims_castSucc X ⟨k.val, hk⟩).symm (idx ⟨k.val, hk⟩)
      else ⟨0, (appendOneDim X).dims_pos k⟩
    have hentry : X.entry idx = (appendOneDim X).entry idx' := by
      have h' := appendOneDim_entry X idx'
      rw [h']
      congr 1
      funext n
      simp [idx', n.isLt]
    rw [hentry, hv, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Matrix.outerProd_apply, Matrix.outerProd_apply]
    have hprod :
        (∏ k : Fin (appendOneDim X).order, v t k (idx' k)) =
          (∏ n : Fin X.order, v t n.castSucc (idx' n.castSucc)) *
            v t klast (idx' klast) :=
      Fin.prod_univ_castSucc (fun k : Fin (X.order + 1) => v t k (idx' k))
    rw [hprod]
    have hlast_idx : idx' klast = ⟨0, by simp [klast]⟩ := by
      apply Fin.ext
      have hklast_dim : (appendOneDim X).dims klast = 1 := appendOneDim_dims_last X
      have hlt : (idx' klast).val < 1 := hklast_dim ▸ (idx' klast).isLt
      omega
    rw [hlast_idx, mul_comm (c t)]
    congr 1
    refine Finset.prod_congr rfl fun n _ => ?_
    simp [w, idx', n.isLt]

/-- The canonical polyadic rank `cpRankTensor` is a tensor rank function. -/
theorem isTensorRankFunction_cpRankTensor : IsTensorRankFunction cpRankTensor where
  one_iff := cpRankTensor_one_iff
  identity_eq := cpRankTensor_identity_eq
  matrix_eq := cpRankTensor_matrix_eq
  appendOneDim_eq := cpRankTensor_appendOneDim_eq
  permuteModes_eq X π := Matrix.cpRank_permuteModes π X.entry
  modeMul_le X n {J} hJ A := by
    rw [cpRankTensor_def, cpRankTensor_def]
    obtain ⟨c, u, hcu⟩ := Matrix.isCPDecomp_cpRank X.entry
    have hprod : Matrix.modeProd n A X.entry =
        ∑ t, c t • Matrix.outerProd (Matrix.updateModeFactor (u t) n (A *ᵥ u t n)) := by
      calc
        Matrix.modeProd n A X.entry =
            Matrix.modeProd n A (∑ t, c t • Matrix.outerProd (u t)) :=
          congr_arg (Matrix.modeProd n A) hcu
        _ = ∑ t, Matrix.modeProd n A (c t • Matrix.outerProd (u t)) := by
          rw [← Matrix.modeProdLinearMap_apply, map_sum]
          simp only [Matrix.modeProdLinearMap_apply]
        _ = ∑ t, c t • Matrix.outerProd (Matrix.updateModeFactor (u t) n (A *ᵥ u t n)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Matrix.modeProdLinearMap_apply, map_smul, Matrix.modeProdLinearMap_apply,
            Matrix.modeProd_outerProd]
    exact Matrix.cpRank_le_of_isCPDecomp
      ⟨c, fun t => Matrix.updateModeFactor (u t) n (A *ᵥ u t n),
        (modeMul_entry_eq_modeProd X n hJ A).trans hprod⟩

/-! ### 3. Tucker monotonicity and left-inverse invariance -/

private def seqTucker (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ)
    (k : ℕ) (hk : k ≤ X.order) : RealTensor where
  order := X.order
  order_pos := X.order_pos
  dims := Matrix.seqModeProdDim X.dims J k
  dims_pos := fun m => by
    rw [Matrix.seqModeProdDim_def]
    split_ifs
    · exact hJ m
    · exact X.dims_pos m
  entry := Matrix.seqModeProd A X.entry k hk

private theorem seqTucker_zero (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) :
    seqTucker X hJ A 0 (Nat.zero_le _) = X := by
  dsimp only [seqTucker]
  exact realTensor_ext_same_order (Matrix.seqModeProdDim_zero X.dims J)
    (by rw [Matrix.seqModeProd_zero, Matrix.castDimTensor_castDimTensor,
      Matrix.castDimTensor_rfl])

private theorem seqTucker_succ (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ)
    (k : ℕ) (hk : k + 1 ≤ X.order) :
    seqTucker X hJ A (k + 1) hk =
      modeMul (seqTucker X hJ A k (Nat.le_of_succ_le hk)) ⟨k, hk⟩ (hJ ⟨k, hk⟩)
        ((A ⟨k, hk⟩).submatrix id
          (Fin.cast (Matrix.seqModeProdDim_apply_ge X.dims J (Nat.lt_irrefl k)))) := by
  dsimp only [seqTucker]
  rw [modeMul_def]
  refine realTensor_ext_same_order (Matrix.seqModeProdDim_succ X.dims J hk).symm ?_
  rw [Matrix.seqModeProd_succ, Matrix.castDimTensor_castDimTensor, Matrix.castDimTensor_rfl]

private theorem seqTucker_order (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) :
    seqTucker X hJ A X.order le_rfl = tucker X hJ A := by
  dsimp only [seqTucker]
  rw [tucker_def]
  exact realTensor_ext_same_order (Matrix.seqModeProdDim_self X.dims J)
    (tucker_entry_eq_seqModeProd X hJ A)

/-- Applying the Tucker operator $\llbracket \mathcal{X}; \mathbf{A}^{(1)}, \dots,
\mathbf{A}^{(N)} \rrbracket$ cannot increase any tensor rank function. -/
theorem IsTensorRankFunction.tucker_le {r : RealTensor → ℕ} (hr : IsTensorRankFunction r)
    (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) :
    r (tucker X hJ A) ≤ r X := by
  have hle : ∀ (k : ℕ) (hk : k ≤ X.order), r (seqTucker X hJ A k hk) ≤ r X := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [seqTucker_zero]
    | succ k ih =>
      intro hk
      rw [seqTucker_succ]
      exact (hr.modeMul_le _ _ _ _).trans (ih (Nat.le_of_succ_le hk))
  rw [← seqTucker_order X hJ A]
  exact hle X.order le_rfl

private theorem modeMul_one (X : RealTensor) (n : Fin X.order) :
    modeMul X n (X.dims_pos n)
      (1 : Matrix (Fin (X.dims n)) (Fin (X.dims n)) ℝ) = X := by
  refine realTensor_ext (modeMul_order X n (X.dims_pos n) 1)
    (fun m => by rw [modeMul_dims, Function.update_eq_self]; exact congrArg X.dims (Fin.ext rfl))
    (fun idx => ?_)
  rw [modeMul_entry]
  let s₀ : Fin (X.dims n) := Fin.cast (Function.update_self n (X.dims n) X.dims) (idx n)
  rw [Finset.sum_eq_single s₀]
  · have hone : (1 : Matrix (Fin (X.dims n)) (Fin (X.dims n)) ℝ) s₀ s₀ = 1 :=
      Matrix.one_apply_eq s₀
    rw [hone, mul_one]
    congr 1
    funext m
    by_cases hm : m = n
    · subst hm
      exact Fin.ext ((congrArg Fin.val (Matrix.updateModeIndex_same m idx s₀)).trans
        (congrArg (fun k => (idx k).val) (Fin.ext rfl)))
    · exact Fin.ext ((congrArg Fin.val (Matrix.updateModeIndex_ne hm idx s₀)).trans
        (congrArg (fun k => (idx k).val) (Fin.ext rfl)))
  · intro s _ hs
    have h0 : (1 : Matrix (Fin (X.dims n)) (Fin (X.dims n)) ℝ) s₀ s = 0 :=
      Matrix.one_apply_ne hs.symm
    rw [h0, mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Mode-$n$ multiplication by a matrix with a left inverse preserves every tensor rank function.
-/
theorem IsTensorRankFunction.modeMul_eq_of_leftInverse {r : RealTensor → ℕ}
    (hr : IsTensorRankFunction r) (X : RealTensor) (n : Fin X.order) {J : ℕ} (hJ : 0 < J)
    (A : Matrix (Fin J) (Fin (X.dims n)) ℝ) (B : Matrix (Fin (X.dims n)) (Fin J) ℝ)
    (hBA : B * A = 1) :
    r (modeMul X n hJ A) = r X := by
  refine le_antisymm (hr.modeMul_le X n hJ A) ?_
  have hback :
      modeMul (modeMul X n hJ A) n (X.dims_pos n)
          (B.submatrix id (Fin.cast (modeMul_dims_self X n hJ A))) =
        X := by
    rw [modeMul_modeMul, hBA, modeMul_one]
  calc
    r X = r (modeMul (modeMul X n hJ A) n (X.dims_pos n)
        (B.submatrix id (Fin.cast (modeMul_dims_self X n hJ A)))) := by rw [hback]
    _ ≤ r (modeMul X n hJ A) := hr.modeMul_le _ _ _ _

/-- Simultaneous Tucker multiplication by mode matrices admitting left inverses preserves every
tensor rank function. -/
theorem IsTensorRankFunction.tucker_eq_of_leftInverse {r : RealTensor → ℕ}
    (hr : IsTensorRankFunction r) (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ)
    (B : (n : Fin X.order) → Matrix (Fin (X.dims n)) (Fin (J n)) ℝ)
    (hBA : ∀ n, B n * A n = 1) :
    r (tucker X hJ A) = r X := by
  refine le_antisymm (hr.tucker_le X hJ A) ?_
  have hback : tucker (tucker X hJ A) X.dims_pos B = X := by
    rw [tucker_tucker]
    simp_rw [hBA]
    exact tucker_one X
  calc
    r X = r (tucker (tucker X hJ A) X.dims_pos B) := by rw [hback]
    _ ≤ r (tucker X hJ A) := hr.tucker_le _ _ _

end Papers.arxiv_2012_04730
