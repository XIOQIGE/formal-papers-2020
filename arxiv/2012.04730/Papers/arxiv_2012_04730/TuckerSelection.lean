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

public import Papers.arxiv_2012_04730.MultilinearRank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-Preserving Row Selection and Tucker Subtensor Compression

Formalizes the max-rank dimension-obstruction remark, Lemma 3.4 (`lem:rank`), Proposition 3.5, and
Corollary 3.6 (`cor:tucker`) from Section 3 (`sec:QZCrank`) of Wayne W. Wheeler, *An Axiomatic
Approach to Tensor Rank Functions* (`arXiv:2012.04730`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `maxRank_exceeds_mode_dim_example`: concrete $3$-way tensor with `maxRank X = 2 > X.dims 2 = 1`,
  showing no $R \times R \times R$ subtensor need exist.
- `selectorMatrix`, `isSubtensor_modeMul_selectorMatrix`,
  `modeMul_selectorMatrix_subtensor_and_rank`, `exists_subtensor_modeMul_selector`:
  Lemma 3.4 (`lem:rank`), rank-preserving row selection.
- `exists_subtensor_dims_eq_multilinearRank`: Proposition 3.5, compressing a nonzero tensor to a
  subtensor of shape $R_1 \times \cdots \times R_N$ preserving multilinear rank.
- `cor_tucker_maxRank`, `cor_tucker_submaxRank`: Corollary 3.6 (`cor:tucker`).
-/

public section

namespace Papers.arxiv_2012_04730

open scoped Matrix

/-! ### 1. Max-rank mode dimension obstruction and Lemma 3.4 (`lem:rank`) -/

/-- A concrete order-$3$ tensor $\mathcal{X} \in \mathbb{R}^{2 \times 2 \times 1}$ having
`maxRank X = 2 > X.dims 2 = 1`, illustrating that a tensor of max rank $R$ need not admit an
$R \times R \times R$ subtensor. -/
theorem maxRank_exceeds_mode_dim_example :
    ∃ (X : RealTensor) (hordX : X.order = 3),
      X.dims ⟨2, by omega⟩ < maxRank X ∧
      ¬∃ Y : RealTensor, IsSubtensor Y X ∧
        Y.order = 3 ∧ ∀ m : Fin Y.order, Y.dims m = maxRank X := by
  let X := embedMatrix (by omega : 0 < 2) (by omega : 0 < 2) 3 (by omega)
    (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hmax : maxRank X = 2 := by
    rw [isQZCRankFunction_maxRank.embedMatrix_eq, Matrix.rank_one, Fintype.card_fin]
  refine ⟨X, rfl, ?_, ?_⟩
  · have hx2 : X.dims ⟨2, by simp [X]⟩ = 1 :=
      embedMatrix_dims_ge _ _ 3 (by omega) _ le_rfl
    rw [hmax]
    simpa only [hx2] using (by decide : 1 < 2)
  · rintro ⟨Y, hYX, _, hdims⟩
    rcases (isSubtensor_def Y X).mp hYX with ⟨hordYX, ι, hmono, _⟩
    have hcard := Fintype.card_le_of_injective (ι ⟨2, by simp [X]⟩) (hmono _).injective
    simp only [Fintype.card_fin] at hcard
    have hm := hdims (finCongr hordYX.symm ⟨2, by simp [X]⟩)
    rw [hmax] at hm
    have hx2 : X.dims ⟨2, by simp [X]⟩ = 1 :=
      embedMatrix_dims_ge _ _ 3 (by omega) _ le_rfl
    omega

/-- Row-selection matrix $\mathbf{A} \in \mathbb{R}^{R \times I}$ associated with a strictly
increasing sequence $j_0 < \cdots < j_{R-1}$ in $\{0, \dots, I-1\}$, with $a_{st} = 1$ if
$t = j_s$ and $0$ otherwise. -/
@[expose]
def selectorMatrix {R I : ℕ} (j : Fin R ↪o Fin I) : Matrix (Fin R) (Fin I) ℝ :=
  Matrix.of fun s t => if t = j s then 1 else 0

theorem selectorMatrix_def {R I : ℕ} (j : Fin R ↪o Fin I) :
    selectorMatrix j = Matrix.of fun s t => if t = j s then 1 else 0 := rfl

@[simp]
theorem selectorMatrix_apply {R I : ℕ} (j : Fin R ↪o Fin I) (s : Fin R) (t : Fin I) :
    selectorMatrix j s t = if t = j s then 1 else 0 := rfl

/-- Multiplying $\mathcal{X}$ along mode $n$ by a selector matrix yields a subtensor of
$\mathcal{X}$. -/
theorem isSubtensor_modeMul_selectorMatrix (X : RealTensor) (n : Fin X.order) {R : ℕ}
    (hR : 0 < R) (j : Fin R ↪o Fin (X.dims n)) :
    IsSubtensor (modeMul X n hR (selectorMatrix j)) X := by
  let Y := modeMul X n hR (selectorMatrix j)
  have hord : Y.order = X.order := modeMul_order X n hR (selectorMatrix j)
  have hdim_self : Y.dims (finCongr hord.symm n) = R := modeMul_dims_self X n hR _
  let ι : (m : Fin X.order) → Fin (Y.dims (finCongr hord.symm m)) → Fin (X.dims m) :=
    fun m k =>
      if h : m = n then h ▸ j (Fin.cast (h ▸ hdim_self) k)
      else Fin.cast (modeMul_dims_ne X h hR _) k
  rw [isSubtensor_def]
  refine ⟨hord, ι, fun m a b hab => ?_, fun idx => ?_⟩
  · by_cases hm : m = n
    · subst hm; simp only [ι, ↓reduceDIte]; exact j.strictMono hab
    · simp only [ι, hm, ↓reduceDIte]; exact hab
  · rw [modeMul_entry]
    let s : Fin R := Fin.cast (Function.update_self n R X.dims) (idx n)
    rw [Finset.sum_eq_single (j s)
      (fun t _ ht => by
        rw [selectorMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h ht, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h),
      selectorMatrix_apply, ite_eq_left_iff.mpr fun h => absurd rfl h, mul_one]
    let idx' : ∀ m, Fin (Function.update X.dims n R m) := idx
    change X.entry (Matrix.updateModeIndex n idx' (j s)) =
      X.entry fun m => ι m (idx (finCongr hord.symm m))
    congr 1; funext m; apply Fin.ext
    by_cases hm : m = n
    · subst hm; rw [Matrix.updateModeIndex_same]; simp only [ι, ↓reduceDIte]; rfl
    · rw [Matrix.updateModeIndex_ne hm]; simp only [ι, hm, ↓reduceDIte]; rfl

private theorem rank_modeUnfold_eq_of_eq {A B : RealTensor} (h : A = B)
    (i : Fin A.order) (j : Fin B.order) (hij : i.val = j.val) :
    (modeUnfold A i).rank = (modeUnfold B j).rank := by
  subst h; rw [Fin.ext hij]

private theorem rank_modeUnfold_modeMul_le (Y : RealTensor) (n : Fin Y.order) {J : ℕ} (hJ : 0 < J)
    (A : Matrix (Fin J) (Fin (Y.dims n)) ℝ) (m : Fin Y.order) :
    (modeUnfold (modeMul Y n hJ A) (finCongr (modeMul_order Y n hJ A).symm m)).rank ≤
      (modeUnfold Y m).rank := by
  let F := Matrix.singleModeMatrix Y.dims n A
  have htuck : modeMul Y n hJ A = tucker Y (modeMul Y n hJ A).dims_pos F :=
    RealTensor.ext rfl (heq_of_eq rfl) (heq_of_eq (Matrix.modeProd_def n A Y.entry))
  exact (rank_modeUnfold_eq_of_eq htuck _ _ rfl).trans_le
    (rank_modeUnfold_tucker_le Y (modeMul Y n hJ A).dims_pos F m)

private theorem modeMul_eq_self_of_mul_modeUnfold_eq (X : RealTensor) (n : Fin X.order)
    (C : Matrix (Fin (X.dims n)) (Fin (X.dims n)) ℝ)
    (hC : C * modeUnfold X n = modeUnfold X n) :
    modeMul X n (X.dims_pos n) C = X := by
  have hdims : ∀ m : Fin X.order, (modeMul X n (X.dims_pos n) C).dims m = X.dims m := fun m => by
    by_cases hm : m = n
    · rw [hm]; exact modeMul_dims_self X n (X.dims_pos n) C
    · exact modeMul_dims_ne X hm (X.dims_pos n) C
  refine realTensor_ext (modeMul_order X n (X.dims_pos n) C) hdims fun idx => ?_
  rw [modeMul_entry]
  let idx' : ∀ m : Fin X.order, Fin (X.dims m) := fun m => Fin.cast (hdims m) (idx m)
  let idx₀ : ∀ m : Fin X.order, Fin (Function.update X.dims n (X.dims n) m) := idx
  have hmul : (C * modeUnfold X n) (idx' n) (fun k : {k : Fin X.order // k ≠ n} => idx' k.1) =
      modeUnfold X n (idx' n) (fun k : {k : Fin X.order // k ≠ n} => idx' k.1) :=
    congr_fun (congr_fun hC _) _
  rw [Matrix.mul_apply, modeUnfold_apply_index] at hmul
  refine Eq.trans ?_ (hmul.trans (by congr 1))
  refine Finset.sum_congr rfl fun s _ => ?_
  have hX_eq : X.entry (Matrix.updateModeIndex n idx s) = modeUnfold X n s (fun k => idx' k.1) := by
    change X.entry (Matrix.updateModeIndex n idx₀ s) = _
    rw [modeUnfold_apply]; congr 1; funext m; apply Fin.ext
    by_cases hm : m = n
    · subst hm; rw [Matrix.updateModeIndex_same]; simp
    · rw [Matrix.updateModeIndex_ne hm]; simp [hm, idx', idx₀]
  rw [hX_eq, mul_comm]

private theorem exists_left_inv_on_modeUnfold {I R : ℕ} {J : Type*} [Fintype J]
    (M : Matrix (Fin I) J ℝ) (hR : M.rank = R) (A : Matrix (Fin R) (Fin I) ℝ)
    (hli : LinearIndependent ℝ (A * M).row) :
    ∃ B : Matrix (Fin I) (Fin R) ℝ, B * (A * M) = M := by
  classical
  let P : Matrix (Fin R) J ℝ := A * M
  have hinj : Function.Injective P.vecMul := fun v₁ v₂ hv => by
    have hsum : ∑ s : Fin R, (v₁ s - v₂ s) • P.row s = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply]
      have hsub : ∀ s : Fin R, (v₁ s - v₂ s) * P s j = v₁ s * P s j - v₂ s * P s j :=
        fun s => sub_mul _ _ _
      simp_rw [hsub, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr (congr_fun hv j)
    have h0 := Fintype.linearIndependent_iff.mp hli (fun s => v₁ s - v₂ s) hsum
    funext s; exact sub_eq_zero.mp (h0 s)
  have hPr : P.rank = R := by
    simpa only [Fintype.card_fin] using (Matrix.rank_eq_card_iff_vecMul_injective P).mpr hinj
  have hPT : Pᵀ = Mᵀ * Aᵀ := Matrix.transpose_mul A M
  have hle : LinearMap.range (Pᵀ).mulVecLin ≤ LinearMap.range (Mᵀ).mulVecLin := by
    rintro y ⟨v, rfl⟩
    exact ⟨Aᵀ *ᵥ v, by simp only [Matrix.mulVecLin_apply, hPT, Matrix.mulVec_mulVec]⟩
  have hfin_P : Module.finrank ℝ (LinearMap.range (Pᵀ).mulVecLin) = R := by
    change Pᵀ.rank = R; rw [Matrix.rank_transpose, hPr]
  have hfin_M : Module.finrank ℝ (LinearMap.range (Mᵀ).mulVecLin) = R := by
    change Mᵀ.rank = R; rw [Matrix.rank_transpose, hR]
  have heq_range := Submodule.eq_of_le_of_finrank_eq hle (hfin_P.trans hfin_M.symm)
  choose b hb using fun i : Fin I =>
    LinearMap.mem_range.mp (heq_range ▸ LinearMap.mem_range_self Mᵀ.mulVecLin (Pi.single i 1))
  refine ⟨Matrix.of b, ?_⟩
  ext i j; rw [Matrix.mul_apply]
  calc ∑ s : Fin R, b i s * P s j
      = ∑ s : Fin R, Pᵀ j s * b i s := Finset.sum_congr rfl fun s _ => mul_comm _ _
    _ = (Pᵀ *ᵥ b i) j := rfl
    _ = (Mᵀ *ᵥ Pi.single i 1) j := congr_fun (hb i) j
    _ = M i j := by simp [Matrix.mulVec_single]

/-- **Lemma 3.4 (`lem:rank`, explicit selector form)**: Selecting
$R = \mathrm{rank}(\mathbf{X}_{(n)})$ linearly independent rows of $\mathbf{X}_{(n)}$ via a
selector matrix yields a subtensor of $\mathcal{X}$ with identical multilinear ranks in every
mode. -/
theorem modeMul_selectorMatrix_subtensor_and_rank (X : RealTensor) (n : Fin X.order)
    (hR : 0 < multilinearRank X n) (j : Fin (multilinearRank X n) ↪o Fin (X.dims n))
    (hli : LinearIndependent ℝ (fun s => (modeUnfold X n) (j s))) :
    IsSubtensor (modeMul X n hR (selectorMatrix j)) X ∧
      ∀ m : Fin X.order,
        multilinearRank (modeMul X n hR (selectorMatrix j))
            (finCongr (modeMul_order X n hR (selectorMatrix j)).symm m) =
          multilinearRank X m := by
  let Y := modeMul X n hR (selectorMatrix j)
  have hsub : IsSubtensor Y X := isSubtensor_modeMul_selectorMatrix X n hR j
  refine ⟨hsub, fun m => ?_⟩
  have hm_eq : finCongr (modeMul_order X n hR (selectorMatrix j))
      (finCongr (modeMul_order X n hR (selectorMatrix j)).symm m) = m := Fin.ext rfl
  have hle1 : multilinearRank Y (finCongr (modeMul_order X n hR (selectorMatrix j)).symm m) ≤
      multilinearRank X m := by
    have h := multilinearRank_subtensor_le hsub (modeMul_order X n hR (selectorMatrix j))
      (finCongr (modeMul_order X n hR (selectorMatrix j)).symm m)
    rwa [hm_eq] at h
  have hli_mul : LinearIndependent ℝ (selectorMatrix j * modeUnfold X n).row := by
    have hrow : (selectorMatrix j * modeUnfold X n).row = fun s => modeUnfold X n (j s) := by
      ext s col; rw [Matrix.row_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (j s)
        (fun t _ ht => by
          rw [selectorMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h ht, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h),
        selectorMatrix_apply, ite_eq_left_iff.mpr fun h => absurd rfl h, one_mul]
    rwa [hrow]
  obtain ⟨B, hB⟩ := exists_left_inv_on_modeUnfold (modeUnfold X n)
    (multilinearRank_def X n).symm (selectorMatrix j) hli_mul
  let B' : Matrix (Fin (X.dims n)) (Fin (Y.dims (finCongr (modeMul_order X n hR _).symm n))) ℝ :=
    B.submatrix id (Fin.cast (modeMul_dims_self X n hR (selectorMatrix j)))
  have hXeq : X = modeMul Y n (X.dims_pos n) B' := by
    symm
    calc modeMul Y n (X.dims_pos n) B'
        = modeMul X n (X.dims_pos n) (B * selectorMatrix j) :=
          modeMul_modeMul X n hR (X.dims_pos n) (selectorMatrix j) B
      _ = X := modeMul_eq_self_of_mul_modeUnfold_eq X n (B * selectorMatrix j)
          (by rw [Matrix.mul_assoc]; exact hB)
  let Y_m := finCongr (modeMul_order X n hR (selectorMatrix j)).symm m
  have hle2 : multilinearRank X m ≤ multilinearRank Y Y_m := by
    let nY : Fin Y.order := finCongr (modeMul_order X n hR (selectorMatrix j)).symm n
    have hXeq' : X = modeMul Y nY (X.dims_pos n) B' := hXeq
    have hr := rank_modeUnfold_modeMul_le Y nY (X.dims_pos n) B' Y_m
    rw [multilinearRank_def, multilinearRank_def]
    exact (rank_modeUnfold_eq_of_eq hXeq' m _ rfl).trans_le hr
  exact le_antisymm hle1 hle2

/-- **Lemma 3.4 (`lem:rank`, existential form)**: For any nonzero tensor $\mathcal{X}$ and any
mode $n$, there is a strictly increasing row selection $j$ for which
$\mathcal{Y} = \mathcal{X} \times_n \mathbf{A}$ is a subtensor of $\mathcal{X}$ preserving all
multilinear ranks. -/
theorem exists_subtensor_modeMul_selector {X : RealTensor} (hX : ¬IsZero X) (n : Fin X.order) :
    ∃ (hR : 0 < multilinearRank X n) (j : Fin (multilinearRank X n) ↪o Fin (X.dims n)),
      IsSubtensor (modeMul X n hR (selectorMatrix j)) X ∧
        ∀ m : Fin X.order,
          multilinearRank (modeMul X n hR (selectorMatrix j))
              (finCongr (modeMul_order X n hR (selectorMatrix j)).symm m) =
            multilinearRank X m := by
  have hR : 0 < multilinearRank X n := multilinearRank_pos_of_not_isZero hX n
  obtain ⟨r, c, hdet⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := modeUnfold X n)
      (p := multilinearRank X n)).mp (le_of_eq (multilinearRank_def X n).symm)
  let S : Finset (Fin (X.dims n)) := Finset.univ.image r
  have hcard : S.card = multilinearRank X n := by
    rw [Finset.card_image_of_injective Finset.univ r.injective, Finset.card_univ,
      Fintype.card_fin]
  let j : Fin (multilinearRank X n) ↪o Fin (X.dims n) :=
    (S.orderIsoOfFin hcard).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hli_r : LinearIndependent ℝ (fun s => modeUnfold X n (r s)) :=
    (Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero
      (A := (modeUnfold X n).submatrix r id)).mpr ⟨c, hdet⟩
  choose σ hσ using fun s => Finset.mem_image.mp (S.orderIsoOfFin hcard s).2
  have hσ_inj : Function.Injective σ := fun s₁ s₂ heq =>
    j.injective ((hσ s₁).2.symm.trans ((congr_arg r heq).trans (hσ s₂).2))
  let e : Fin (multilinearRank X n) ≃ Fin (multilinearRank X n) :=
    Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩)
  have hli_j : LinearIndependent ℝ (fun s => modeUnfold X n (j s)) := by
    have hfun : (fun s => modeUnfold X n (j s)) = (fun s => modeUnfold X n (r (e s))) :=
      funext fun s => congr_arg (modeUnfold X n) (hσ s).2.symm
    rw [hfun]; exact hli_r.comp e e.injective
  exact ⟨hR, j, modeMul_selectorMatrix_subtensor_and_rank X n hR j hli_j⟩

/-! ### 2. Proposition 3.5 and Corollary 3.6 (`cor:tucker`) -/

/-- **Proposition 3.5**: Any nonzero tensor $\mathcal{X}$ of multilinear rank
$(R_1, \dots, R_N)$ has a subtensor $\mathcal{Y} \in \mathbb{R}^{R_1 \times \cdots \times R_N}$
having the same multilinear rank $(R_1, \dots, R_N)$. -/
theorem exists_subtensor_dims_eq_multilinearRank {X : RealTensor} (hX : ¬IsZero X) :
    ∃ Y : RealTensor, IsSubtensor Y X ∧
      ∃ hord : Y.order = X.order,
        ∀ n : Fin X.order,
          Y.dims (finCongr hord.symm n) = multilinearRank X n ∧
            multilinearRank Y (finCongr hord.symm n) = multilinearRank X n := by
  have hind : ∀ k : ℕ, k ≤ X.order →
      ∃ Y : RealTensor, IsSubtensor Y X ∧
        ∃ hord : Y.order = X.order,
          (∀ n : Fin X.order, n.val < k →
            Y.dims (finCongr hord.symm n) = multilinearRank X n) ∧
          (∀ n : Fin X.order,
            multilinearRank Y (finCongr hord.symm n) = multilinearRank X n) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨X, IsSubtensor.refl X, rfl, fun n hn => absurd hn (Nat.not_lt_zero _), fun _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨Y, hYX, hord, hdims_lt, hranks⟩ := ih (Nat.le_of_succ_le hk)
      let n₀ : Fin X.order := ⟨k, hk⟩
      let m₀ : Fin Y.order := finCongr hord.symm n₀
      have hYne : ¬IsZero Y := fun hY0 => by
        have hpos := multilinearRank_pos_of_not_isZero hX n₀
        have hz := multilinearRank_eq_zero_of_isZero hY0 m₀
        rw [hranks n₀] at hz; omega
      obtain ⟨hR, j, hsub, hrank_Y'⟩ := exists_subtensor_modeMul_selector hYne m₀
      let Y' := modeMul Y m₀ hR (selectorMatrix j)
      have hord' : Y'.order = X.order := (modeMul_order Y m₀ hR (selectorMatrix j)).trans hord
      refine ⟨Y', hsub.trans hYX, hord', fun n hn => ?_, fun n => ?_⟩
      · by_cases hnk : n.val = k
        · have hn_eq : n = n₀ := Fin.ext hnk
          subst hn_eq
          have hm0_eq : finCongr hord'.symm n₀ = m₀ := Fin.ext rfl
          rw [hm0_eq, modeMul_dims_self, hranks n₀]
        · have hne_m : finCongr hord.symm n ≠ m₀ := fun h => hnk (by
            have := congr_arg Fin.val h; simpa [m₀, n₀] using this)
          have h1 : finCongr hord'.symm n = finCongr hord.symm n := Fin.ext rfl
          rw [h1, modeMul_dims_ne Y hne_m hR (selectorMatrix j)]
          exact hdims_lt n (by omega)
      · have h1 : finCongr hord'.symm n =
            finCongr (modeMul_order Y m₀ hR (selectorMatrix j)).symm (finCongr hord.symm n) :=
          Fin.ext rfl
        rw [h1, hrank_Y', hranks n]
  obtain ⟨Y, hYX, hord, hdims, hranks⟩ := hind X.order le_rfl
  exact ⟨Y, hYX, hord, fun n => ⟨hdims n n.isLt, hranks n⟩⟩

/-- **Corollary 3.6 (`cor:tucker`, max rank)**: Every nonzero tensor $\mathcal{X}$ has a
subtensor $\mathcal{Y}$ satisfying $\max(\mathcal{X}) = \max(\mathcal{Y}) = J_n$ for some mode
$n$. -/
theorem cor_tucker_maxRank {X : RealTensor} (hX : ¬IsZero X) :
    ∃ Y : RealTensor, IsSubtensor Y X ∧ maxRank X = maxRank Y ∧
      ∃ n : Fin Y.order, maxRank Y = Y.dims n := by
  obtain ⟨Y, hYX, hord, hprop⟩ := exists_subtensor_dims_eq_multilinearRank hX
  have hmax_eq : maxRank X = maxRank Y := by
    rw [maxRank_def, maxRank_def]
    refine le_antisymm (Finset.sup_le fun n _ => ?_) (Finset.sup_le fun m _ => ?_)
    · rw [← (hprop n).2]; exact Finset.le_sup (Finset.mem_univ _)
    · have hm : finCongr hord.symm (finCongr hord m) = m := Fin.ext rfl
      rw [← hm, (hprop (finCongr hord m)).2]; exact Finset.le_sup (Finset.mem_univ _)
  have : Nonempty (Fin X.order) := ⟨⟨0, X.order_pos⟩⟩
  obtain ⟨n₀, _, hn₀⟩ :=
    Finset.exists_max_image Finset.univ (multilinearRank X) Finset.univ_nonempty
  have hsup : maxRank X = multilinearRank X n₀ := by
    rw [maxRank_def]
    exact le_antisymm (Finset.sup_le fun n _ => hn₀ n (Finset.mem_univ n))
      (Finset.le_sup (Finset.mem_univ n₀))
  refine ⟨Y, hYX, hmax_eq, finCongr hord.symm n₀, ?_⟩
  rw [← hmax_eq, hsup, (hprop n₀).1]

/-- **Corollary 3.6 (`cor:tucker`, submax rank)**: Every nonzero tensor $\mathcal{X}$ has a
subtensor $\mathcal{Y}$ satisfying $\mathrm{submax}(\mathcal{X}) =
\mathrm{submax}(\mathcal{Y}) = J_n$ for some mode $n$. -/
theorem cor_tucker_submaxRank {X : RealTensor} (hX : ¬IsZero X) :
    ∃ Y : RealTensor, IsSubtensor Y X ∧ submaxRank X = submaxRank Y ∧
      ∃ n : Fin Y.order, submaxRank Y = Y.dims n := by
  obtain ⟨Y, hYX, hord, hprop⟩ := exists_subtensor_dims_eq_multilinearRank hX
  by_cases h1 : X.order = 1
  · have hY1 : Y.order = 1 := hord.trans h1
    let n₀ : Fin X.order := ⟨0, by omega⟩
    let m₀ : Fin Y.order := finCongr hord.symm n₀
    have hsub_eq : submaxRank X = submaxRank Y := by
      rw [submaxRank_def, submaxFin_of_order_one h1, submaxRank_def, submaxFin_of_order_one hY1]
      have hm : m₀ = ⟨0, by omega⟩ := Fin.ext rfl
      rw [← hm, (hprop n₀).2]
    refine ⟨Y, hYX, hsub_eq, m₀, ?_⟩
    rw [← hsub_eq, submaxRank_def, submaxFin_of_order_one h1, (hprop n₀).1]
  · have h2 : 2 ≤ X.order := by have := X.order_pos; omega
    have hY2 : 2 ≤ Y.order := by omega
    have hsub_eq : submaxRank X = submaxRank Y := by
      refine le_antisymm ?_ (isQZCRankFunction_submaxRank.subtensor_le hYX)
      obtain ⟨n₁, n₂, hne, hk1, hk2⟩ := (le_submaxFin_iff h2 (multilinearRank X) _).mp le_rfl
      rw [submaxRank_def Y, le_submaxFin_iff hY2]
      exact ⟨finCongr hord.symm n₁, finCongr hord.symm n₂,
        fun h => hne ((finCongr hord.symm).injective h),
        hk1.trans_eq (hprop n₁).2.symm, hk2.trans_eq (hprop n₂).2.symm⟩
    have : Nonempty (Fin X.order) := ⟨⟨0, X.order_pos⟩⟩
    obtain ⟨nmax, _, hmax⟩ :=
      Finset.exists_max_image Finset.univ (multilinearRank X) Finset.univ_nonempty
    have hne_er : (Finset.univ.erase nmax).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ nmax), Finset.card_univ, Fintype.card_fin]
      omega)
    obtain ⟨n₀, hn₀_mem, hn₀_max⟩ := Finset.exists_max_image _ (multilinearRank X) hne_er
    have hsub_val : submaxRank X = multilinearRank X n₀ := by
      rw [submaxRank_def, submaxFin_eq_sup_erase_max _ h2 (fun n => hmax n (Finset.mem_univ n))]
      exact le_antisymm (Finset.sup_le hn₀_max) (Finset.le_sup hn₀_mem)
    refine ⟨Y, hYX, hsub_eq, finCongr hord.symm n₀, ?_⟩
    rw [← hsub_eq, hsub_val, (hprop n₀).1]

end Papers.arxiv_2012_04730
