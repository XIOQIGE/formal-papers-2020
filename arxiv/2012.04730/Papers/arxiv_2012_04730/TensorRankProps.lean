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

public import Papers.arxiv_2012_04730.TensorRank
public import Papers.arxiv_2012_04730.DiagonalCounterexample

/-!
# Properties of Tensor Rank Functions: Subtensors, Diagonal Bounds, and Zeros

Formalizes Propositions 4.2 (`prop:subtensor`) and 4.3 (`prop:zero`), the superdiagonal lower
bound, zero-slab invariance, and the QZC implication from Section 4 (`sec:rank`) of Wayne W.
Wheeler, *An Axiomatic Approach to Tensor Rank Functions* (`arXiv:2012.04730`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsTensorRankFunction.subtensor_le`, `IsTensorRankFunction.diagCount_le`,
  `diagCount_diagThreeNeg`, `IsTensorRankFunction.three_le_diagThreeNeg`: Proposition 4.2
  (`prop:subtensor`) and the superdiagonal lower bound $\mathrm{diagCount}(\mathcal{D}) \le
  r(\mathcal{D})$.
- `IsTensorRankFunction.zero_iff`, `appendZeroSlabMatrix`,
  `IsTensorRankFunction.modeMul_appendZeroSlab_eq`, `IsTensorRankFunction.isQZCRankFunction`:
  Proposition 4.3 (`prop:zero`), zero-slab invariance, and QZC rank implication.
-/

public section

namespace Papers.arxiv_2012_04730

open scoped Matrix

/-! ### 1. Proposition 4.2: Subtensor monotonicity and diagonal lower bound -/

/-- Proposition 4.2 (`prop:subtensor`): If $\mathcal{Y}$ is a subtensor of $\mathcal{X}$, then
$r(\mathcal{Y}) \le r(\mathcal{X})$ for every tensor rank function $r$. -/
theorem IsTensorRankFunction.subtensor_le {r : RealTensor → ℕ} (hr : IsTensorRankFunction r)
    {Y X : RealTensor} (hYX : IsSubtensor Y X) : r Y ≤ r X := by
  rw [isSubtensor_def] at hYX
  rcases Y with ⟨NY, hNY, dY, hdY, eY⟩
  rcases hYX with ⟨hN, ι, _, he⟩
  dsimp at hN ι he
  subst hN
  let A : (n : Fin X.order) → Matrix (Fin (dY n)) (Fin (X.dims n)) ℝ :=
    fun n => Matrix.of fun j t => if t = ι n j then 1 else 0
  have hYtucker : (⟨X.order, hNY, dY, hdY, eY⟩ : RealTensor) = tucker X hdY A := by
    rw [tucker_def]
    refine realTensor_ext_same_order rfl ?_
    rw [Matrix.castDimTensor_rfl]
    ext idx
    rw [he idx, Matrix.multilinearContract_apply]
    let θ₀ : ∀ n : Fin X.order, Fin (X.dims n) := fun n => ι n (idx n)
    have hθ : (fun n => ι n (idx (finCongr rfl n))) = θ₀ :=
      funext fun n => by congr 1
    rw [hθ]
    symm
    rw [Finset.sum_eq_single θ₀]
    · have hprod1 : ∏ n : Fin X.order, A n (idx n) (θ₀ n) = 1 :=
        Finset.prod_eq_one fun n _ => by simp [A, θ₀]
      rw [hprod1, one_mul]
    · intro θ _ hne
      have hex : ∃ n : Fin X.order, θ n ≠ θ₀ n := by
        by_contra h
        push Not at h
        exact hne (funext h)
      rcases hex with ⟨n₀, hn₀⟩
      have h0 : A n₀ (idx n₀) (θ n₀) = 0 := by simp [A, θ₀, hn₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ n₀) h0, zero_mul]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hYtucker]
  exact hr.tucker_le X hdY A

/-- For any diagonal tensor $\mathcal{D}$ of order $N \ge 2$ with $K$ nonzero diagonal entries,
every tensor rank function satisfies $K \le r(\mathcal{D})$. -/
theorem IsTensorRankFunction.diagCount_le {r : RealTensor → ℕ} (hr : IsTensorRankFunction r)
    {D : RealTensor} (hD : IsDiagonal D) (hN : 2 ≤ D.order) : diagCount D ≤ r D := by
  let minDim : ℕ := Finset.univ.inf' ⟨⟨0, D.order_pos⟩, Finset.mem_univ _⟩ D.dims
  have hmin_le : ∀ n : Fin D.order, minDim ≤ D.dims n :=
    fun n => Finset.inf'_le _ (Finset.mem_univ n)
  have hmin_pos : 0 < minDim := (Finset.lt_inf'_iff _).mpr fun n _ => D.dims_pos n
  let S : Finset (Fin minDim) := Finset.univ.filter fun i : Fin minDim =>
    D.entry (fun n => ⟨i.val, lt_of_lt_of_le i.isLt (hmin_le n)⟩) ≠ 0
  have hcount : diagCount D = S.card := by rw [diagCount_def]
  rw [hcount]
  rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | h2
  · have hz : S.card = 0 := by omega
    rw [hz]
    exact Nat.zero_le _
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hi₀_mem : i₀ ∈ S := by rw [hi₀]; exact Finset.mem_singleton_self i₀
    have hc_ne : D.entry (fun n => ⟨i₀.val, lt_of_lt_of_le i₀.isLt (hmin_le n)⟩) ≠ 0 :=
      (Finset.mem_filter.mp hi₀_mem).2
    let c : ℝ := D.entry (fun n => ⟨i₀.val, lt_of_lt_of_le i₀.isLt (hmin_le n)⟩)
    let a : (n : Fin D.order) → Fin (D.dims n) → ℝ := fun n j =>
      if j.val = i₀.val then (if n.val = 0 then c else 1) else 0
    have hR1 : IsRankOne D := by
      rw [isRankOne_def]
      refine ⟨a, fun n ha0 => ?_, ?_⟩
      · let j₀ : Fin (D.dims n) := ⟨i₀.val, lt_of_lt_of_le i₀.isLt (hmin_le n)⟩
        have hv : a n j₀ = 0 := congr_fun ha0 j₀
        simp only [a, j₀, ↓reduceIte] at hv
        split_ifs at hv
        · exact hc_ne hv
        · exact one_ne_zero hv
      · ext idx
        rw [Matrix.outerProd_apply]
        by_cases hall : ∀ n : Fin D.order, (idx n).val = i₀.val
        · have hidx_eq : idx = fun n => ⟨i₀.val, lt_of_lt_of_le i₀.isLt (hmin_le n)⟩ :=
            funext fun n => Fin.ext (hall n)
          rw [hidx_eq]
          let n0 : Fin D.order := ⟨0, D.order_pos⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n0)]
          have hprod1 :
              ∏ n ∈ Finset.univ.erase n0,
                  a n ⟨i₀.val, lt_of_lt_of_le i₀.isLt (hmin_le n)⟩ = 1 := by
            refine Finset.prod_eq_one fun n hn => ?_
            have hne0 : n.val ≠ 0 := fun h => (Finset.mem_erase.mp hn).1 (Fin.ext h)
            simp [a, hne0]
          rw [hprod1, mul_one]
          simp [a, n0, c]
        · push Not at hall
          rcases hall with ⟨n₁, hn₁⟩
          have hprod0 : (∏ n : Fin D.order, a n (idx n)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ n₁) ?_
            simp [a, hn₁]
          rw [hprod0]
          by_contra hnz
          have hsame := (isDiagonal_def D).mp hD idx hnz
          have hlt_min : (idx ⟨0, D.order_pos⟩).val < minDim :=
            (Finset.lt_inf'_iff _).mpr fun n _ => (hsame n ⟨0, D.order_pos⟩) ▸ (idx n).isLt
          let k : Fin minDim := ⟨(idx ⟨0, D.order_pos⟩).val, hlt_min⟩
          have hidx_k : idx = fun n => ⟨k.val, lt_of_lt_of_le k.isLt (hmin_le n)⟩ :=
            funext fun n => Fin.ext (hsame n ⟨0, D.order_pos⟩)
          have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hidx_k ▸ hnz⟩
          rw [hi₀, Finset.mem_singleton] at hk_mem
          exact hn₁ ((hsame n₁ ⟨0, D.order_pos⟩).trans (congr_arg Fin.val hk_mem))
    rw [h1, (hr.one_iff D).mpr hR1]
  · set K := S.card
    have hK : 0 < K := by omega
    let e : Fin K ↪o Fin minDim := S.orderEmbOfFin rfl
    let n0 : Fin D.order := ⟨0, D.order_pos⟩
    let diagVal : Fin (D.dims n0) → ℝ := fun i =>
      if hi : i.val < minDim then
        D.entry (fun n => ⟨i.val, lt_of_lt_of_le hi (hmin_le n)⟩)
      else 0
    let d : Fin (D.dims n0) → ℝ := fun i => if diagVal i = 0 then 1 else (diagVal i)⁻¹
    have hd_ne : ∀ i : Fin (D.dims n0), d i ≠ 0 := fun i => by
      dsimp only [d]
      split_ifs with hdv
      · exact one_ne_zero
      · exact inv_ne_zero hdv
    let A : Matrix (Fin (D.dims n0)) (Fin (D.dims n0)) ℝ := Matrix.diagonal d
    let B : Matrix (Fin (D.dims n0)) (Fin (D.dims n0)) ℝ := Matrix.diagonal (fun i => (d i)⁻¹)
    have hBA : B * A = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      rw [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · exact inv_mul_cancel₀ (hd_ne i)
      · rfl
    have hD'_eq : r (modeMul D n0 (D.dims_pos n0) A) = r D :=
      hr.modeMul_eq_of_leftInverse D n0 (D.dims_pos n0) A B hBA
    have hsub : IsSubtensor (identityTensor K D.order hK (by omega))
        (modeMul D n0 (D.dims_pos n0) A) := by
      rw [isSubtensor_def]
      have hord :
          (identityTensor K D.order hK (by omega)).order =
            (modeMul D n0 (D.dims_pos n0) A).order := rfl
      have hD'_dims : (modeMul D n0 (D.dims_pos n0) A).dims = D.dims :=
        Function.update_eq_self n0 D.dims
      have hfin_rfl : ∀ m : Fin D.order, finCongr hord.symm m = m := fun _ => Fin.ext rfl
      let ι : (n : Fin (modeMul D n0 (D.dims_pos n0) A).order) →
          Fin ((identityTensor K D.order hK (by omega)).dims (finCongr hord.symm n)) →
          Fin ((modeMul D n0 (D.dims_pos n0) A).dims n) := fun n k =>
        Fin.cast (congrFun hD'_dims.symm n)
          ⟨(e k).val, lt_of_lt_of_le (e k).isLt (hmin_le n)⟩
      refine ⟨hord, ι, fun n a b hab => e.strictMono hab, fun j => ?_⟩
      let j' : Fin D.order → Fin K := j
      let idx : ∀ n : Fin D.order, Fin (Function.update D.dims n0 (D.dims n0) n) := fun n =>
        Fin.cast (congrFun (modeMul_dims D n0 (D.dims_pos n0) A) n)
          (ι n (j (finCongr hord.symm n)))
      change (identityTensor K D.order hK (by omega)).entry j' =
        Matrix.modeProd n0 A D.entry idx
      rw [Matrix.modeProd_apply]
      let s₀ : Fin (D.dims n0) := Fin.cast (Function.update_self n0 (D.dims n0) D.dims) (idx n0)
      rw [Finset.sum_eq_single s₀]
      · have hAs₀ : A (Fin.cast (Function.update_self n0 (D.dims n0) D.dims) (idx n0)) s₀ =
            d s₀ := Matrix.diagonal_apply_eq d s₀
        rw [hAs₀]
        have hs₀_val : s₀.val = (e (j' n0)).val :=
          congr_arg (fun m => (e (j' m)).val) (hfin_rfl n0)
        by_cases hall : ∀ n : Fin D.order, j' n = j' n0
        · have hLHS : (identityTensor K D.order hK (by omega)).entry j' = 1 :=
            identityTensor_entry_of_eq hall
          rw [hLHS]
          have he_mem : e (j' n0) ∈ S := Finset.orderEmbOfFin_mem S rfl (j' n0)
          have hdv_ne : diagVal s₀ ≠ 0 := by
            have hs₀_lt : s₀.val < minDim := hs₀_val ▸ (e (j' n0)).isLt
            simp only [diagVal, hs₀_lt, ↓reduceDIte]
            have hmem := (Finset.mem_filter.mp he_mem).2
            convert hmem using 2
            funext n
            exact Fin.ext hs₀_val
          have hd_eq : d s₀ = (diagVal s₀)⁻¹ := by simp only [d, hdv_ne, ↓reduceIte]
          have hD_eq : D.entry (Matrix.updateModeIndex n0 idx s₀) = diagVal s₀ := by
            have hs₀_lt : s₀.val < minDim := hs₀_val ▸ (e (j' n0)).isLt
            simp only [diagVal, hs₀_lt, ↓reduceDIte]
            congr 1
            funext n
            apply Fin.ext
            by_cases hn : n = n0
            · subst hn
              rw [Matrix.updateModeIndex_same]
            · rw [Matrix.updateModeIndex_ne hn, hs₀_val]
              simp only [idx, ι, Fin.val_cast]
              exact congr_arg (fun k => (e k).val) (hall n)
          rw [hD_eq, hd_eq, inv_mul_cancel₀ hdv_ne]
        · have hLHS : (identityTensor K D.order hK (by omega)).entry j' = 0 :=
            identityTensor_entry_of_ne hall
          rw [hLHS]
          push Not at hall
          rcases hall with ⟨n₁, hn₁⟩
          have hn₁0 : n₁ ≠ n0 := fun h => hn₁ (by rw [h])
          have hD_zero : D.entry (Matrix.updateModeIndex n0 idx s₀) = 0 := by
            by_contra hnz
            have hsame := (isDiagonal_def D).mp hD _ hnz n₁ n0
            rw [Matrix.updateModeIndex_ne hn₁0, Matrix.updateModeIndex_same] at hsame
            have hidx_n₁ : (idx n₁).val = (e (j' n₁)).val :=
              congr_arg (fun m => (e (j' m)).val) (hfin_rfl n₁)
            have he_eq : e (j' n₁) = e (j' n0) := by
              apply Fin.ext
              change (idx n₁).val = s₀.val at hsame
              rw [hidx_n₁, hs₀_val] at hsame
              exact hsame
            exact hn₁ (e.injective he_eq)
          rw [hD_zero, mul_zero]
      · intro s _ hs
        have h0 : A (Fin.cast (Function.update_self n0 (D.dims n0) D.dims) (idx n0)) s = 0 :=
          Matrix.diagonal_apply_ne d hs.symm
        rw [h0, zero_mul]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    calc
      K = r (identityTensor K D.order hK (by omega)) := (hr.identity_eq hK hN).symm
      _ ≤ r (modeMul D n0 (D.dims_pos n0) A) := hr.subtensor_le hsub
      _ = r D := hD'_eq

/-- Wheeler's diagonal counterexample tensor `diagThreeNeg` has $3$ nonzero superdiagonal
entries. -/
theorem diagCount_diagThreeNeg : diagCount diagThreeNeg = 3 := by
  rw [diagCount_def]
  set minDim : ℕ := Finset.univ.inf' ⟨⟨0, diagThreeNeg.order_pos⟩, Finset.mem_univ _⟩
    diagThreeNeg.dims
  have hmin : minDim = 3 :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ ⟨0, diagThreeNeg.order_pos⟩))
      (Finset.le_inf' _ _ fun n _ => (diagThreeNeg_dims n).ge)
  have huniv :
      (Finset.univ.filter fun i : Fin minDim =>
        diagThreeNeg.entry (fun n =>
          ⟨i.val, lt_of_lt_of_le i.isLt (Finset.inf'_le _ (Finset.mem_univ n))⟩) ≠ 0) =
        Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [diagThreeNeg_entry]
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · exact absurd ⟨rfl, rfl⟩ h1
  have hcard :
      (Finset.univ.filter fun i : Fin minDim =>
        diagThreeNeg.entry (fun n =>
          ⟨i.val, lt_of_lt_of_le i.isLt (Finset.inf'_le _ (Finset.mem_univ n))⟩) ≠ 0).card =
        3 := by
    rw [huniv, Finset.card_univ, Fintype.card_fin, hmin]
  exact hcard

/-- In contrast to QZC rank functions (where `minQZCRank diagThreeNeg = 2`), every tensor rank
function satisfies $3 \le r(\mathcal{D})$ on `diagThreeNeg`. -/
theorem IsTensorRankFunction.three_le_diagThreeNeg {r : RealTensor → ℕ}
    (hr : IsTensorRankFunction r) : 3 ≤ r diagThreeNeg := by
  simpa only [diagCount_diagThreeNeg] using
    hr.diagCount_le diagThreeNeg_isDiagonal (by simp)

/-! ### 2. Proposition 4.3: Zero characterization, zero-slab invariance, and QZC rank -/

/-- The $(I + J) \times I$ block matrix $\begin{bmatrix} \mathbf{I}_I \\ \mathbf{0} \end{bmatrix}$
that appends $J$ zero slabs along a mode of dimension $I$. -/
def appendZeroSlabMatrix (I J : ℕ) : Matrix (Fin (I + J)) (Fin I) ℝ :=
  Matrix.of fun i k => if i.val = k.val then 1 else 0

theorem appendZeroSlabMatrix_def (I J : ℕ) :
    appendZeroSlabMatrix I J = Matrix.of fun i k => if i.val = k.val then 1 else 0 := by
  unfold appendZeroSlabMatrix
  rfl

@[simp]
theorem appendZeroSlabMatrix_apply (I J : ℕ) (i : Fin (I + J)) (k : Fin I) :
    appendZeroSlabMatrix I J i k = if i.val = k.val then 1 else 0 := by
  unfold appendZeroSlabMatrix
  rfl

/-- Left-invertibility $\mathbf{A}^{\mathsf{T}} \mathbf{A} = \mathbf{I}_I$ for
`appendZeroSlabMatrix I J`. -/
theorem transpose_mul_appendZeroSlabMatrix (I J : ℕ) :
    (appendZeroSlabMatrix I J)ᵀ * appendZeroSlabMatrix I J = 1 := by
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  let i₀ : Fin (I + J) := ⟨k₁.val, Nat.lt_of_lt_of_le k₁.isLt (Nat.le_add_right I J)⟩
  rw [Finset.sum_eq_single i₀]
  · simp only [Matrix.transpose_apply, appendZeroSlabMatrix_apply, i₀, ↓reduceIte, one_mul]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · have hv : k₁.val ≠ k₂.val := fun h => hk (Fin.ext h)
      simp [hk, hv]
  · intro i _ hi
    have hv : i.val ≠ k₁.val := fun h => hi (Fin.ext h)
    simp [hv]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Proposition 4.3 (`prop:zero`): Every tensor rank function satisfies
$r(\mathcal{X}) = 0 \iff \mathcal{X} = \mathbf{0}$. -/
theorem IsTensorRankFunction.zero_iff {r : RealTensor → ℕ} (hr : IsTensorRankFunction r)
    (X : RealTensor) : r X = 0 ↔ IsZero X := by
  classical
  constructor
  · intro hr0
    by_contra hnz
    rw [isZero_def] at hnz
    push Not at hnz
    rcases hnz with ⟨idx, hidx⟩
    let Y : RealTensor :=
      { order := X.order
        order_pos := X.order_pos
        dims := fun _ => 1
        dims_pos := fun _ => Nat.zero_lt_one
        entry := fun _ => X.entry idx }
    have hsub : IsSubtensor Y X := by
      rw [isSubtensor_def]
      refine ⟨rfl, fun n _ => idx n, fun n a b hab => ?_, fun _ => rfl⟩
      have ha : a.val < 1 := by dsimp only [Y] at a; exact a.isLt
      have hb : b.val < 1 := by dsimp only [Y] at b; exact b.isLt
      have habv : a.val < b.val := hab
      omega
    have hY1 : IsRankOne Y := by
      rw [isRankOne_def]
      let n0 : Fin X.order := ⟨0, X.order_pos⟩
      let a : (n : Fin X.order) → Fin 1 → ℝ := fun n _ => if n = n0 then X.entry idx else 1
      refine ⟨a, fun n ha0 => ?_, ?_⟩
      · have hval : a n ⟨0, Nat.zero_lt_one⟩ = 0 := congr_fun ha0 ⟨0, Nat.zero_lt_one⟩
        dsimp only [a] at hval
        split_ifs at hval
        · exact hidx hval
        · exact one_ne_zero hval
      · ext j
        rw [Matrix.outerProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n0)]
        have hprod1 : ∏ n ∈ Finset.univ.erase n0, a n (j n) = 1 := by
          refine Finset.prod_eq_one fun n hn => ?_
          have hne := (Finset.mem_erase.mp hn).1
          simp [a, hne]
        rw [hprod1, mul_one]
        simp [a, Y]
    have hle := hr.subtensor_le hsub
    rw [(hr.one_iff Y).mpr hY1, hr0] at hle
    omega
  · intro hz
    let R : RealTensor :=
      { order := X.order
        order_pos := X.order_pos
        dims := X.dims
        dims_pos := X.dims_pos
        entry := fun _ => 1 }
    have hR1 : IsRankOne R := by
      rw [isRankOne_def]
      refine ⟨fun _ _ => 1, fun n ha0 => ?_, ?_⟩
      · exact one_ne_zero (congr_fun ha0 ⟨0, R.dims_pos n⟩)
      · ext idx
        simp [R, Matrix.outerProd_apply]
    let n0 : Fin R.order := ⟨0, R.order_pos⟩
    let I₁ := X.dims ⟨0, X.order_pos⟩
    have hI₁ : 0 < I₁ := X.dims_pos ⟨0, X.order_pos⟩
    let A : Matrix (Fin (I₁ + I₁)) (Fin I₁) ℝ := appendZeroSlabMatrix I₁ I₁
    let R' := modeMul R n0 (Nat.add_pos_left hI₁ I₁) A
    have hdim_self : R'.dims n0 = I₁ + I₁ :=
      modeMul_dims_self R n0 (Nat.add_pos_left hI₁ I₁) A
    have hdim_ne : ∀ {n : Fin R'.order}, n ≠ n0 → R'.dims n = X.dims n :=
      fun {n} hn => modeMul_dims_ne R hn (Nat.add_pos_left hI₁ I₁) A
    have hsub : IsSubtensor X R' := by
      rw [isSubtensor_def]
      have hord : X.order = R'.order := rfl
      let ι : (n : Fin R'.order) → Fin (X.dims (finCongr hord.symm n)) → Fin (R'.dims n) :=
        fun n j =>
          if hn : n = n0 then
            Fin.cast (by
              have h1 : R'.dims n = R'.dims n0 :=
                congrArg R'.dims (Fin.ext (congrArg Fin.val hn))
              exact (h1.trans hdim_self).symm)
              ⟨I₁ + j.val, by
                have h1 : finCongr hord.symm n = n0 := Fin.ext (congrArg Fin.val hn)
                have h2 : X.dims (finCongr hord.symm n) = I₁ := by rw [h1]
                have hj : j.val < I₁ := h2 ▸ j.isLt
                omega⟩
          else
            Fin.cast ((congrArg X.dims (Fin.ext rfl)).trans (hdim_ne hn).symm) j
      refine ⟨hord, ι, fun n a b hab => ?_, fun j => ?_⟩
      · dsimp only [ι]
        split_ifs with hn
        · exact Nat.add_lt_add_left hab I₁
        · exact hab
      · rw [hz.entry_eq j]
        let idx : ∀ n : Fin R.order, Fin (Function.update R.dims n0 (I₁ + I₁) n) := fun n =>
          Fin.cast (congrFun (modeMul_dims R n0 (Nat.add_pos_left hI₁ I₁) A) n)
            (ι (finCongr rfl n) (j (finCongr hord.symm (finCongr rfl n))))
        have hRHS :
            R'.entry (fun n => ι n (j (finCongr hord.symm n))) =
              Matrix.modeProd n0 A R.entry idx := rfl
        rw [hRHS, Matrix.modeProd_apply]
        symm
        refine Finset.sum_eq_zero fun s _ => ?_
        have hlt : I₁ ≤
            (Fin.cast (Function.update_self n0 (I₁ + I₁) R.dims) (idx n0)).val := by
          dsimp only [idx, ι]
          split_ifs with h
          · exact Nat.le_add_right _ _
          · exact absurd (Fin.ext rfl) h
        have hne :
            (Fin.cast (Function.update_self n0 (I₁ + I₁) R.dims) (idx n0)).val ≠ s.val := by
          have hs : s.val < I₁ := s.isLt
          omega
        have hA0 :
            A (Fin.cast (Function.update_self n0 (I₁ + I₁) R.dims) (idx n0)) s = 0 := by
          dsimp only [A]
          rw [appendZeroSlabMatrix_apply]
          split_ifs with heq
          · exact absurd heq hne
          · rfl
        rw [hA0, zero_mul]
    have hle1 : r X ≤ 1 := by
      calc
        r X ≤ r R' := hr.subtensor_le hsub
        _ ≤ r R := hr.modeMul_le R n0 (Nat.add_pos_left hI₁ I₁) A
        _ = 1 := (hr.one_iff R).mpr hR1
    have hne1 : r X ≠ 1 := fun h1 => ((hr.one_iff X).mp h1).ne_zero hz
    omega

/-- Appending $J$ slabs of zeros along mode $n$ preserves every tensor rank function. -/
theorem IsTensorRankFunction.modeMul_appendZeroSlab_eq {r : RealTensor → ℕ}
    (hr : IsTensorRankFunction r) (X : RealTensor) (n : Fin X.order) (J : ℕ) :
    r (modeMul X n (Nat.add_pos_left (X.dims_pos n) J)
        (appendZeroSlabMatrix (X.dims n) J)) = r X :=
  hr.modeMul_eq_of_leftInverse X n (Nat.add_pos_left (X.dims_pos n) J)
    (appendZeroSlabMatrix (X.dims n) J) (appendZeroSlabMatrix (X.dims n) J)ᵀ
    (transpose_mul_appendZeroSlabMatrix (X.dims n) J)

private theorem embedMatrix_succ {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂)
    (N : ℕ) (hN : 2 ≤ N) (A : Matrix (Fin I₁) (Fin I₂) ℝ) :
    embedMatrix hI₁ hI₂ (N + 1) (by omega) A = appendOneDim (embedMatrix hI₁ hI₂ N hN A) := by
  have hord :
      (embedMatrix hI₁ hI₂ (N + 1) (by omega) A).order =
        (appendOneDim (embedMatrix hI₁ hI₂ N hN A)).order := rfl
  have hdims : ∀ m : Fin (embedMatrix hI₁ hI₂ (N + 1) (by omega) A).order,
      (embedMatrix hI₁ hI₂ (N + 1) (by omega) A).dims m =
        (appendOneDim (embedMatrix hI₁ hI₂ N hN A)).dims (finCongr hord m) := by
    intro m
    by_cases hm : m.val = N
    · have hlast : finCongr hord m = Fin.last (embedMatrix hI₁ hI₂ N hN A).order :=
        Fin.ext (hm.trans (by simp))
      rw [hlast, appendOneDim_dims_last, embedMatrix_dims]
      simp [show m.val ≠ 0 by omega, show m.val ≠ 1 by omega]
    · let k : Fin (embedMatrix hI₁ hI₂ N hN A).order :=
        ⟨m.val, by simp only [embedMatrix_order]; omega⟩
      have hcast : finCongr hord m = k.castSucc := Fin.ext rfl
      rw [hcast, appendOneDim_dims_castSucc, embedMatrix_dims, embedMatrix_dims]
  refine realTensor_ext hord hdims fun idx => ?_
  let idx' : ∀ m : Fin ((embedMatrix hI₁ hI₂ N hN A).order + 1),
      Fin ((appendOneDim (embedMatrix hI₁ hI₂ N hN A)).dims m) :=
    fun k => Fin.cast (hdims (finCongr hord.symm k)) (idx (finCongr hord.symm k))
  have h1 : (appendOneDim (embedMatrix hI₁ hI₂ N hN A)).entry
      (fun k => Fin.cast (hdims (finCongr hord.symm k)) (idx (finCongr hord.symm k))) =
      (appendOneDim (embedMatrix hI₁ hI₂ N hN A)).entry idx' := rfl
  rw [h1, appendOneDim_entry, embedMatrix_entry, embedMatrix_entry]
  congr 1

private theorem smulTensor_eq_modeMul {α : ℝ} (X : RealTensor) :
    smulTensor α X =
      modeMul X ⟨0, X.order_pos⟩ (X.dims_pos ⟨0, X.order_pos⟩)
        (α • (1 : Matrix (Fin (X.dims ⟨0, X.order_pos⟩))
          (Fin (X.dims ⟨0, X.order_pos⟩)) ℝ)) := by
  let n0 : Fin X.order := ⟨0, X.order_pos⟩
  change (⟨X.order, X.order_pos, X.dims, X.dims_pos, fun idx => α * X.entry idx⟩ : RealTensor) =
    modeMul X n0 (X.dims_pos n0)
      (α • (1 : Matrix (Fin (X.dims n0)) (Fin (X.dims n0)) ℝ))
  rw [modeMul_def]
  refine realTensor_ext_same_order (Function.update_eq_self n0 X.dims).symm ?_
  ext idx
  rw [Matrix.castDimTensor_apply, Matrix.modeProd_apply]
  let s₀ : Fin (X.dims n0) := Fin.cast (Function.update_self n0 (X.dims n0) X.dims) (idx n0)
  symm
  rw [Finset.sum_eq_single s₀]
  · have h1 : (α • (1 : Matrix (Fin (X.dims n0)) (Fin (X.dims n0)) ℝ))
        (Fin.cast (Function.update_self n0 (X.dims n0) X.dims) (idx n0)) s₀ = α := by
      simp [s₀, Matrix.smul_apply, Matrix.one_apply_eq]
    rw [h1]
    congr 2
    funext m
    by_cases hm : m = n0
    · subst hm
      rw [Matrix.updateModeIndex_same]
    · rw [Matrix.updateModeIndex_ne hm]
  · intro s _ hs
    have h0 : (α • (1 : Matrix (Fin (X.dims n0)) (Fin (X.dims n0)) ℝ))
        (Fin.cast (Function.update_self n0 (X.dims n0) X.dims) (idx n0)) s = 0 := by
      have hne : s₀ ≠ s := hs.symm
      simp [s₀, Matrix.smul_apply, Matrix.one_apply_ne hne]
    rw [h0, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Every tensor rank function is a QZC rank function. -/
theorem IsTensorRankFunction.isQZCRankFunction {r : RealTensor → ℕ}
    (hr : IsTensorRankFunction r) : IsQZCRankFunction r where
  zero_iff := hr.zero_iff
  one_iff := hr.one_iff
  identity_eq := hr.identity_eq
  embedMatrix_eq {I₁ I₂} hI₁ hI₂ N hN A := by
    induction N, hN using Nat.le_induction with
    | base => exact hr.matrix_eq hI₁ hI₂ A
    | succ N hN ih =>
      rw [embedMatrix_succ hI₁ hI₂ N hN A, hr.appendOneDim_eq, ih]
  smul_eq {α} hα X := by
    let n0 : Fin X.order := ⟨0, X.order_pos⟩
    let I0 := X.dims n0
    rw [smulTensor_eq_modeMul]
    refine hr.modeMul_eq_of_leftInverse X n0 (X.dims_pos n0)
      (α • (1 : Matrix (Fin I0) (Fin I0) ℝ))
      (α⁻¹ • (1 : Matrix (Fin I0) (Fin I0) ℝ)) ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul, Matrix.mul_one]
  permuteModes_eq := hr.permuteModes_eq
  subtensor_le := hr.subtensor_le

end Papers.arxiv_2012_04730
