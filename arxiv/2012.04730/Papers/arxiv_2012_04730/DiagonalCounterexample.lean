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
public import Papers.arxiv_2012_04730.MinQZCRank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Example 3.8: Diagonal Counterexample Distinguishing $\mu$ from $\sigma$

Formalizes Example 3.8 (`ex:diagonal`) from Section 3 (`sec:QZCrank`) of Wayne W. Wheeler,
*An Axiomatic Approach to Tensor Rank Functions* (`arXiv:2012.04730`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `diagThreeNeg`: the $3 \times 3 \times 3$ diagonal tensor $\mathcal{D}$ with
  $d_{111} = d_{222} = 1$, $d_{333} = -1$, and $0$ elsewhere.
- `diagThreeNeg_isDiagonal`: proof that `diagThreeNeg` is diagonal.
- `multilinearRank_diagThreeNeg`, `submaxRank_diagThreeNeg`: proof that $\sigma(\mathcal{D}) = 3$.
- `minQZCRank_diagThreeNeg`: proof that $\mu(\mathcal{D}) = 2$.
- `minQZCRank_ne_submaxRank`: Example 3.8 (`ex:diagonal`), $\mu \ne \sigma$.
-/

public section

namespace Papers.arxiv_2012_04730

/-! ### 1. Example 3.8 (`ex:diagonal`): Minimum QZC rank vs. submax rank -/

/-- The $3 \times 3 \times 3$ diagonal tensor $\mathcal{D}$ of Example 3.8 with
$d_{111} = d_{222} = 1$, $d_{333} = -1$, and $0$ elsewhere. -/
@[expose]
def diagThreeNeg : RealTensor where
  order := 3
  order_pos := by omega
  dims := fun _ => 3
  dims_pos := fun _ => by omega
  entry := fun idx =>
    if (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val then
      if (idx 0).val = 2 then -1 else 1
    else 0

@[simp]
theorem diagThreeNeg_order : diagThreeNeg.order = 3 := rfl

@[simp]
theorem diagThreeNeg_dims (n : Fin diagThreeNeg.order) : diagThreeNeg.dims n = 3 := rfl

@[simp]
theorem diagThreeNeg_entry (idx : ∀ n : Fin diagThreeNeg.order, Fin (diagThreeNeg.dims n)) :
    diagThreeNeg.entry idx =
      if (idx ⟨0, by simp⟩).val = (idx ⟨1, by simp⟩).val ∧
         (idx ⟨1, by simp⟩).val = (idx ⟨2, by simp⟩).val then
        if (idx ⟨0, by simp⟩).val = 2 then -1 else 1
      else 0 := rfl

/-- All three unfoldings of $\mathcal{D}$ have rank $3$. -/
theorem multilinearRank_diagThreeNeg (n : Fin 3) : multilinearRank diagThreeNeg n = 3 := by
  let n' : Fin diagThreeNeg.order := finCongr diagThreeNeg_order.symm n
  have hdef : multilinearRank diagThreeNeg n = (modeUnfold diagThreeNeg n').rank := rfl
  rw [hdef]
  refine le_antisymm ?_ ?_
  · rw [← koldaModeUnfold_rank]
    exact (Matrix.rank_le_height (koldaModeUnfold diagThreeNeg n')).trans_eq
      (diagThreeNeg_dims n')
  · let r_map : Fin 3 → Fin (diagThreeNeg.dims n') := Fin.cast (diagThreeNeg_dims n').symm
    let c_map : Fin 3 → ((k : {k : Fin diagThreeNeg.order // k ≠ n'}) →
        Fin (diagThreeNeg.dims k.1)) :=
      fun j k => Fin.cast (diagThreeNeg_dims k.1).symm j
    let D3 : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => if i = j then (if i.val = 2 then -1 else 1) else 0
    have hsub_eq : (modeUnfold diagThreeNeg n').submatrix r_map c_map = D3 := by
      ext i j
      rw [Matrix.submatrix_apply, modeUnfold_apply, diagThreeNeg_entry]
      dsimp only [D3, Matrix.of_apply]
      have hval : ∀ (m : Fin diagThreeNeg.order),
          (if h : m = n' then h ▸ r_map i else c_map j ⟨m, h⟩).val =
            if m = n' then i.val else j.val := fun m => by
        split_ifs with h
        · subst h; rfl
        · rfl
      have h0 : ((⟨0, by simp⟩ : Fin diagThreeNeg.order) = n') ↔ n = 0 := by
        rw [Fin.ext_iff, Fin.ext_iff]; exact eq_comm
      have h1 : ((⟨1, by simp⟩ : Fin diagThreeNeg.order) = n') ↔ n = 1 := by
        rw [Fin.ext_iff, Fin.ext_iff]; exact eq_comm
      have h2 : ((⟨2, by simp⟩ : Fin diagThreeNeg.order) = n') ↔ n = 2 := by
        rw [Fin.ext_iff, Fin.ext_iff]; exact eq_comm
      simp only [hval]
      simp only [h0, h1, h2]
      fin_cases n <;> fin_cases i <;> fin_cases j <;> simp
    have hid : D3 * ((modeUnfold diagThreeNeg n').submatrix r_map c_map) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [hsub_eq]; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [D3]
    have hle1 : 3 ≤ ((modeUnfold diagThreeNeg n').submatrix r_map c_map).rank := by
      have hr1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).rank = 3 := by
        rw [Matrix.rank_one, Fintype.card_fin]
      calc 3 = (1 : Matrix (Fin 3) (Fin 3) ℝ).rank := hr1.symm
        _ = (D3 * ((modeUnfold diagThreeNeg n').submatrix r_map c_map)).rank := by rw [hid]
        _ ≤ ((modeUnfold diagThreeNeg n').submatrix r_map c_map).rank :=
          Matrix.rank_mul_le_right D3 _
    exact hle1.trans (Matrix.rank_submatrix_le _ r_map c_map)

/-- The submax rank of $\mathcal{D}$ is $3$. -/
theorem submaxRank_diagThreeNeg : submaxRank diagThreeNeg = 3 := by
  refine le_antisymm ?_ ?_
  · rw [submaxRank_def, submaxFin_le_iff (by simp)]
    exact ⟨⟨0, by simp⟩, fun n _ => (multilinearRank_diagThreeNeg n).le⟩
  · rw [submaxRank_def, le_submaxFin_iff (by simp)]
    exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ne_of_apply_ne Fin.val (by decide),
      (multilinearRank_diagThreeNeg 0).ge, (multilinearRank_diagThreeNeg 1).ge⟩

private def IsSparseDiagonal (X : RealTensor) : Prop :=
  ∀ idx₁ idx₂ : ∀ n : Fin X.order, Fin (X.dims n),
    X.entry idx₁ ≠ 0 → X.entry idx₂ ≠ 0 → idx₁ ≠ idx₂ → ∀ n, idx₁ n ≠ idx₂ n

private theorem diagThreeNeg_entry_ne_zero
    {idx : ∀ n : Fin diagThreeNeg.order, Fin (diagThreeNeg.dims n)}
    (h : diagThreeNeg.entry idx ≠ 0) :
    ∀ a b : Fin diagThreeNeg.order, (idx a).val = (idx b).val := by
  have hcond : (idx ⟨0, by simp⟩).val = (idx ⟨1, by simp⟩).val ∧
      (idx ⟨1, by simp⟩).val = (idx ⟨2, by simp⟩).val := by
    by_contra hnot; apply h; rw [diagThreeNeg_entry]
    exact ite_eq_right_iff.mpr fun hc => absurd hc hnot
  rcases hcond with ⟨h01, h12⟩
  rintro ⟨va, ha⟩ ⟨vb, hb⟩
  have hva : va < 3 := ha
  have hvb : vb < 3 := hb
  interval_cases va <;> interval_cases vb <;> simp only [h01, h12]

/-- Wheeler's $3 \times 3 \times 3$ counterexample tensor $\mathcal{D}$ is diagonal. -/
theorem diagThreeNeg_isDiagonal : IsDiagonal diagThreeNeg := by
  rw [isDiagonal_def]
  exact fun _ h => diagThreeNeg_entry_ne_zero h

private theorem isSparseDiagonal_diagThreeNeg : IsSparseDiagonal diagThreeNeg := by
  intro idx₁ idx₂ h1 h2 hne n heq; apply hne; funext m
  exact Fin.ext ((diagThreeNeg_entry_ne_zero h1 m n).trans
    ((congr_arg Fin.val heq).trans (diagThreeNeg_entry_ne_zero h2 m n).symm))

private theorem tensorEquiv_invariant {P : RealTensor → Prop}
    (hsmul : ∀ {α : ℝ}, α ≠ 0 → ∀ X, P X → P (smulTensor α X))
    (hperm : ∀ X (π : Equiv.Perm (Fin X.order)), P X → P (permuteModes X π))
    {X Y : RealTensor} (h : TensorEquiv X Y) : P X → P Y := by
  suffices hiff : ∀ {A B}, TensorEquiv A B → (P A ↔ P B) from (hiff h).mp
  intro A B hAB; rw [tensorEquiv_def] at hAB
  induction hAB with
  | rel A B hstep =>
    rw [tensorEquivStep_def] at hstep
    rcases hstep with ⟨α, hα, rfl⟩ | ⟨π, rfl⟩
    · refine ⟨hsmul hα A, fun hB => ?_⟩
      simpa [smulTensor_smulTensor, inv_mul_cancel₀ hα] using hsmul (inv_ne_zero hα) _ hB
    · refine ⟨hperm A π, fun hB => ?_⟩
      have hback := (permuteModes_permuteModes A π π⁻¹).trans
        (by rw [mul_inv_cancel, permuteModes_one])
      exact hback ▸ hperm (permuteModes A π) π⁻¹ hB
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem piCongrLeft_apply_val {N : ℕ} (d : Fin N → ℕ) (σ : Equiv.Perm (Fin N))
    (idx : ∀ r, Fin (d (σ r))) (m : Fin N) :
    (Equiv.piCongrLeft (fun k => Fin (d k)) σ idx (σ m)).val = (idx m).val := by
  dsimp only [Equiv.piCongrLeft, Equiv.piCongrLeft', Equiv.coe_fn_symm_mk]
  have hf : ∀ {a b : Fin N} (h : a = b) (x : Fin (d a)),
      (@Eq.rec (Fin N) a (fun r _ => Fin (d r)) x b h).val = x.val := fun h _ => by subst h; rfl
  have hc : ∀ {a b : Fin N} (h : a = b), (idx a).val = (idx b).val := fun h => by subst h; rfl
  rw [hf]; exact hc (σ.symm_apply_apply m)

private theorem subtensor_lift_inj {Y X : RealTensor} (hord : Y.order = X.order)
    (ι : (n : Fin X.order) → Fin (Y.dims (finCongr hord.symm n)) → Fin (X.dims n))
    (hmono : ∀ n, StrictMono (ι n)) :
    Function.Injective (fun (idx : ∀ m, Fin (Y.dims m)) (n : Fin X.order) =>
      ι n (idx (finCongr hord.symm n))) := by
  intro a b hab; funext m
  have hm : finCongr hord.symm (finCongr hord m) = m := Fin.ext rfl
  have hval := (hmono (finCongr hord m)).injective (congr_fun hab (finCongr hord m))
  exact Fin.ext ((congr_arg (fun r => (a r).val) hm).symm.trans
    ((congr_arg Fin.val hval).trans (congr_arg (fun r => (b r).val) hm)))

private theorem isSparseDiagonal_tensorEquiv {X Y : RealTensor} (h : TensorEquiv X Y) :
    IsSparseDiagonal X → IsSparseDiagonal Y :=
  tensorEquiv_invariant
    (fun hα A hA => by simpa [IsSparseDiagonal, smulTensor_entry, hα] using hA)
    (fun C σ hC idx₁ idx₂ h1 h2 hne m heq => by
      let e := Equiv.piCongrLeft (fun k => Fin (C.dims k)) σ
      rw [permuteModes_entry] at h1 h2
      have heq' : e idx₁ (σ m) = e idx₂ (σ m) := Fin.ext
        ((piCongrLeft_apply_val C.dims σ idx₁ m).trans
          ((congr_arg Fin.val heq).trans (piCongrLeft_apply_val C.dims σ idx₂ m).symm))
      exact hC (e idx₁) (e idx₂) h1 h2 (fun h => hne (e.injective h)) (σ m) heq')
    h

private theorem isSparseDiagonal_subtensor {Y X : RealTensor} (hYX : IsSubtensor Y X)
    (hX : IsSparseDiagonal X) : IsSparseDiagonal Y := by
  rcases (isSubtensor_def Y X).mp hYX with ⟨hord, ι, hmono, he⟩
  let lift : (∀ m, Fin (Y.dims m)) → (∀ n, Fin (X.dims n)) :=
    fun idx n => ι n (idx (finCongr hord.symm n))
  have hinj := subtensor_lift_inj hord ι hmono
  intro idx₁ idx₂ h1 h2 hne m heq
  have hm : finCongr hord.symm (finCongr hord m) = m := Fin.ext rfl
  have hdiff : lift idx₁ (finCongr hord m) = lift idx₂ (finCongr hord m) := by dsimp [lift]; congr 1
  exact hX (lift idx₁) (lift idx₂) (he idx₁ ▸ h1) (he idx₂ ▸ h2)
    (fun h => hne (hinj h)) (finCongr hord m) hdiff

private def NoThreeEqualNonzero (X : RealTensor) : Prop :=
  ∀ idx₁ idx₂ idx₃ : ∀ n, Fin (X.dims n),
    X.entry idx₁ ≠ 0 → X.entry idx₂ ≠ 0 → X.entry idx₃ ≠ 0 →
    idx₁ ≠ idx₂ → idx₁ ≠ idx₃ → idx₂ ≠ idx₃ →
    ¬(X.entry idx₁ = X.entry idx₂ ∧ X.entry idx₂ = X.entry idx₃)

private theorem noThreeEqualNonzero_diagThreeNeg : NoThreeEqualNonzero diagThreeNeg := by
  intro idx₁ idx₂ idx₃ h1 h2 h3 h12 h13 h23 ⟨e12, e23⟩
  let k0 : Fin diagThreeNeg.order := ⟨0, by simp⟩
  have he_ite : ∀ {idx : ∀ n : Fin diagThreeNeg.order, Fin (diagThreeNeg.dims n)},
      diagThreeNeg.entry idx ≠ 0 → diagThreeNeg.entry idx = if (idx k0).val = 2 then -1 else 1 :=
    fun h => by have hd := diagThreeNeg_entry_ne_zero h; rw [diagThreeNeg_entry]
                exact ite_eq_left_iff.mpr fun hc => absurd ⟨hd _ _, hd _ _⟩ hc
  have hne : ∀ {a b : ∀ n : Fin diagThreeNeg.order, Fin (diagThreeNeg.dims n)},
      diagThreeNeg.entry a ≠ 0 → diagThreeNeg.entry b ≠ 0 → a ≠ b → (a k0).val ≠ (b k0).val :=
    fun ha hb hab hv => hab (funext fun m => Fin.ext ((diagThreeNeg_entry_ne_zero ha m k0).trans
      (hv.trans (diagThreeNeg_entry_ne_zero hb m k0).symm)))
  have hc12 := hne h1 h2 h12; have hc13 := hne h1 h3 h13; have hc23 := hne h2 h3 h23
  rw [he_ite h1, he_ite h2] at e12; rw [he_ite h2, he_ite h3] at e23
  have hv1 : (idx₁ k0).val < 3 := by simpa only [diagThreeNeg_dims] using (idx₁ k0).isLt
  have hv2 : (idx₂ k0).val < 3 := by simpa only [diagThreeNeg_dims] using (idx₂ k0).isLt
  have hv3 : (idx₃ k0).val < 3 := by simpa only [diagThreeNeg_dims] using (idx₃ k0).isLt
  by_cases h1_2 : (idx₁ k0).val = 2 <;> by_cases h2_2 : (idx₂ k0).val = 2 <;>
    by_cases h3_2 : (idx₃ k0).val = 2
  · exact absurd (h1_2.trans h2_2.symm) hc12
  · exact absurd (h1_2.trans h2_2.symm) hc12
  · exact absurd (h1_2.trans h3_2.symm) hc13
  · simp only [h1_2, h2_2, ↓reduceIte] at e12; norm_num at e12
  · exact absurd (h2_2.trans h3_2.symm) hc23
  · simp only [h1_2, h2_2, ↓reduceIte] at e12; norm_num at e12
  · simp only [h2_2, h3_2, ↓reduceIte] at e23; norm_num at e23
  · omega

private theorem noThreeEqualNonzero_tensorEquiv {X Y : RealTensor} (h : TensorEquiv X Y) :
    NoThreeEqualNonzero X → NoThreeEqualNonzero Y :=
  tensorEquiv_invariant
    (fun {α} hα A hA idx₁ idx₂ idx₃ h1 h2 h3 h12 h13 h23 ⟨e12, e23⟩ => by
      exact hA idx₁ idx₂ idx₃
        (right_ne_zero_of_mul ((smulTensor_entry α A idx₁).symm ▸ h1))
        (right_ne_zero_of_mul ((smulTensor_entry α A idx₂).symm ▸ h2))
        (right_ne_zero_of_mul ((smulTensor_entry α A idx₃).symm ▸ h3)) h12 h13 h23
        ⟨mul_left_cancel₀ hα ((smulTensor_entry α A idx₁).symm.trans
          (e12.trans (smulTensor_entry α A idx₂))),
         mul_left_cancel₀ hα ((smulTensor_entry α A idx₂).symm.trans
          (e23.trans (smulTensor_entry α A idx₃)))⟩)
    (fun C σ hC idx₁ idx₂ idx₃ h1 h2 h3 h12 h13 h23 ⟨e12, e23⟩ => by
      let e := Equiv.piCongrLeft (fun k => Fin (C.dims k)) σ
      simp_rw [permuteModes_entry] at h1 h2 h3 e12 e23
      exact hC (e idx₁) (e idx₂) (e idx₃) h1 h2 h3 (fun h => h12 (e.injective h))
        (fun h => h13 (e.injective h)) (fun h => h23 (e.injective h)) ⟨e12, e23⟩) h

private theorem noThreeEqualNonzero_subtensor {Y X : RealTensor} (hYX : IsSubtensor Y X)
    (hX : NoThreeEqualNonzero X) : NoThreeEqualNonzero Y := by
  rcases (isSubtensor_def Y X).mp hYX with ⟨hord, ι, hmono, he⟩
  let lift : (∀ m, Fin (Y.dims m)) → (∀ n, Fin (X.dims n)) :=
    fun idx n => ι n (idx (finCongr hord.symm n))
  have hinj := subtensor_lift_inj hord ι hmono
  intro idx₁ idx₂ idx₃ h1 h2 h3 h12 h13 h23 ⟨e12, e23⟩
  exact hX (lift idx₁) (lift idx₂) (lift idx₃) (he idx₁ ▸ h1) (he idx₂ ▸ h2) (he idx₃ ▸ h3)
    (fun h => h12 (hinj h)) (fun h => h13 (hinj h)) (fun h => h23 (hinj h))
    ⟨(he idx₁).symm.trans (e12.trans (he idx₂)), (he idx₂).symm.trans (e23.trans (he idx₃))⟩

private theorem matrix_rank_le_one_of_unique_nonzero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (huniq : ∀ i₁ j₁ i₂ j₂, A i₁ j₁ ≠ 0 → A i₂ j₂ ≠ 0 → i₁ = i₂ ∧ j₁ = j₂) : A.rank ≤ 1 := by
  by_cases hA0 : A = 0
  · rw [hA0, Matrix.rank_zero]; exact Nat.zero_le 1
  · obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra h; push Not at h; exact hA0 (by ext i j; exact h i j)
    rw [rank_le_one_iff_vecMulVec]; refine ⟨Pi.single i₀ (A i₀ j₀), Pi.single j₀ 1, ?_⟩
    ext i j; rw [Matrix.vecMulVec_apply]
    by_cases hi : i = i₀ <;> by_cases hj : j = j₀
    · subst hi hj; simp
    · subst hi; simp only [Pi.single_eq_same, ne_eq, hj, not_false_eq_true,
        Pi.single_eq_of_ne, mul_zero]; by_contra hne0; exact hj (huniq i j i j₀ hne0 hij₀).2
    · subst hj; simp only [ne_eq, hi, not_false_eq_true, Pi.single_eq_of_ne,
        Pi.single_eq_same, zero_mul]; by_contra hne0; exact hi (huniq i j i₀ j hne0 hij₀).1
    · simp only [ne_eq, hi, not_false_eq_true, Pi.single_eq_of_ne, zero_mul]
      by_contra hne0; exact hi (huniq i j i₀ j₀ hne0 hij₀).1

private noncomputable def diagThreeBoundRank (X : RealTensor) : ℕ :=
  @ite ℕ (IsZero X) (Classical.propDecidable _) 0
    (@ite ℕ (IsRankOne X) (Classical.propDecidable _) 1
      (@ite ℕ (∃ Y, TensorEquiv Y diagThreeNeg ∧ IsSubtensor X Y) (Classical.propDecidable _) 2
        (maxRank X)))

private theorem diagThreeBoundRank_of_isZero {X : RealTensor} (h : IsZero X) :
    diagThreeBoundRank X = 0 := by dsimp only [diagThreeBoundRank]; split_ifs; rfl

private theorem diagThreeBoundRank_of_isRankOne {X : RealTensor} (h : IsRankOne X) :
    diagThreeBoundRank X = 1 := by
  dsimp only [diagThreeBoundRank]
  split_ifs with hz
  · exact absurd hz h.ne_zero
  · rfl

private theorem diagThreeBoundRank_of_sub {X : RealTensor} (h0 : ¬IsZero X) (h1 : ¬IsRankOne X)
    (hP : ∃ Y, TensorEquiv Y diagThreeNeg ∧ IsSubtensor X Y) : diagThreeBoundRank X = 2 := by
  dsimp only [diagThreeBoundRank]; split_ifs; rfl

private theorem diagThreeBoundRank_of_not_sub {X : RealTensor} (h0 : ¬IsZero X)
    (h1 : ¬IsRankOne X) (hP : ¬∃ Y, TensorEquiv Y diagThreeNeg ∧ IsSubtensor X Y) :
    diagThreeBoundRank X = maxRank X := by
  dsimp only [diagThreeBoundRank]; split_ifs; rfl

private theorem diagThreeBoundRank_tensorEquiv {X₁ X₂ : RealTensor} (h : TensorEquiv X₁ X₂) :
    diagThreeBoundRank X₁ = diagThreeBoundRank X₂ := by
  have h0 := h.isZero_iff; have h1 := h.isRankOne_iff
  have hP : (∃ Y, TensorEquiv Y diagThreeNeg ∧ IsSubtensor X₁ Y) ↔
      (∃ Y, TensorEquiv Y diagThreeNeg ∧ IsSubtensor X₂ Y) :=
    ⟨fun ⟨Y, hYD, hsub⟩ => let ⟨Y', hYY', hsub'⟩ := exists_tensorEquiv_isSubtensor h hsub
        ⟨Y', tensorEquiv_trans (tensorEquiv_symm hYY') hYD, hsub'⟩,
     fun ⟨Y, hYD, hsub⟩ =>
        let ⟨Y', hYY', hsub'⟩ := exists_tensorEquiv_isSubtensor (tensorEquiv_symm h) hsub
        ⟨Y', tensorEquiv_trans (tensorEquiv_symm hYY') hYD, hsub'⟩⟩
  by_cases hz : IsZero X₁
  · rw [diagThreeBoundRank_of_isZero hz, diagThreeBoundRank_of_isZero (h0.mp hz)]
  · have hz' : ¬IsZero X₂ := fun h' => hz (h0.mpr h')
    by_cases hr1 : IsRankOne X₁
    · rw [diagThreeBoundRank_of_isRankOne hr1, diagThreeBoundRank_of_isRankOne (h1.mp hr1)]
    · have hr1' : ¬IsRankOne X₂ := fun h' => hr1 (h1.mpr h')
      by_cases hp : ∃ Y, TensorEquiv Y diagThreeNeg ∧ IsSubtensor X₁ Y
      · rw [diagThreeBoundRank_of_sub hz hr1 hp, diagThreeBoundRank_of_sub hz' hr1' (hP.mp hp)]
      · have hp' : ¬∃ Y, TensorEquiv Y diagThreeNeg ∧ IsSubtensor X₂ Y := fun h' => hp (hP.mpr h')
        rw [diagThreeBoundRank_of_not_sub hz hr1 hp, diagThreeBoundRank_of_not_sub hz' hr1' hp',
          isQZCRankFunction_maxRank.of_tensorEquiv h]

private theorem isQZCRankFunction_diagThreeBoundRank :
    IsQZCRankFunction diagThreeBoundRank where
  zero_iff X := by
    by_cases hz : IsZero X
    · simp [diagThreeBoundRank_of_isZero hz, hz]
    · by_cases hr1 : IsRankOne X
      · simp [diagThreeBoundRank_of_isRankOne hr1, hz]
      · by_cases hp : ∃ Y, TensorEquiv Y diagThreeNeg ∧ IsSubtensor X Y
        · simp [diagThreeBoundRank_of_sub hz hr1 hp, hz]
        · simp [diagThreeBoundRank_of_not_sub hz hr1 hp, isQZCRankFunction_maxRank.zero_iff, hz]
  one_iff X := by
    by_cases hz : IsZero X
    · exact ⟨fun h => by rw [diagThreeBoundRank_of_isZero hz] at h; omega,
        fun h => absurd hz h.ne_zero⟩
    · by_cases hr1 : IsRankOne X
      · simp [diagThreeBoundRank_of_isRankOne hr1, hr1]
      · by_cases hp : ∃ Y, TensorEquiv Y diagThreeNeg ∧ IsSubtensor X Y
        · simp [diagThreeBoundRank_of_sub hz hr1 hp, hr1]
        · simp [diagThreeBoundRank_of_not_sub hz hr1 hp, isQZCRankFunction_maxRank.one_iff, hr1]
  identity_eq {M N} hM hN := by
    let I := identityTensor M N hM (by omega)
    by_cases hM1 : M = 1
    · subst hM1; rw [diagThreeBoundRank_of_isRankOne (identityTensor_one_isRankOne N (by omega))]
    · have hM2 : 2 ≤ M := by omega
      have hr1 : ¬IsRankOne I := not_identityTensor_isRankOne_of_two_le hM2 hN
      have hz : ¬IsZero I := fun h0 => one_ne_zero
        ((identityTensor_entry_of_eq (M := M) (N := N) (hM := hM) (hN := by omega)
          (idx := fun _ => ⟨0, hM⟩) (fun _ => rfl)).symm.trans (h0.entry_eq _))
      by_cases hM2eq : M = 2
      · subst hM2eq
        by_cases hP : ∃ Y, TensorEquiv Y diagThreeNeg ∧ IsSubtensor I Y
        · exact diagThreeBoundRank_of_sub hz hr1 hP
        · rw [diagThreeBoundRank_of_not_sub hz hr1 hP]
          exact isQZCRankFunction_maxRank.identity_eq hM hN
      · have hM3 : 3 ≤ M := by omega
        have hnotP : ¬∃ Y, TensorEquiv Y diagThreeNeg ∧ IsSubtensor I Y := by
          rintro ⟨Y, hYD, hsub⟩
          have hno3 := noThreeEqualNonzero_subtensor hsub (noThreeEqualNonzero_tensorEquiv
            (tensorEquiv_symm hYD) noThreeEqualNonzero_diagThreeNeg)
          let mk : Fin 3 → Fin N → Fin M := fun k _ => ⟨k.val, by omega⟩
          have he : ∀ k, I.entry (mk k) = 1 := fun k => identityTensor_entry_of_eq (fun _ => rfl)
          have hne : ∀ {a b : Fin 3}, a ≠ b → mk a ≠ mk b := fun hab h => hab (Fin.ext (by
            have := congr_arg Fin.val (congr_fun h ⟨0, by omega⟩); simpa [mk] using this))
          exact hno3 (mk 0) (mk 1) (mk 2) (he 0 ▸ one_ne_zero) (he 1 ▸ one_ne_zero)
            (he 2 ▸ one_ne_zero) (hne (by decide)) (hne (by decide)) (hne (by decide))
            ⟨(he 0).trans (he 1).symm, (he 1).trans (he 2).symm⟩
        rw [diagThreeBoundRank_of_not_sub hz hr1 hnotP]
        exact isQZCRankFunction_maxRank.identity_eq hM hN
  embedMatrix_eq {I₁ I₂} hI₁ hI₂ N hN A := by
    let X := embedMatrix hI₁ hI₂ N hN A
    by_cases hA0 : A = 0
    · have hX0 : IsZero X := (isZero_def X).mpr fun idx => by
        rw [embedMatrix_entry, hA0, Matrix.zero_apply]
      rw [diagThreeBoundRank_of_isZero hX0, hA0, Matrix.rank_zero]
    · by_cases hAr1 : A.rank ≤ 1
      · have hAr_eq : A.rank = 1 := by
          have hne0 : A.rank ≠ 0 := fun h => hA0 ((rank_eq_zero_iff_eq_zero A).mp h); omega
        have hXr1 : IsRankOne X := by
          rw [← isQZCRankFunction_maxRank.one_iff]
          exact (isQZCRankFunction_maxRank.embedMatrix_eq hI₁ hI₂ N hN A).trans hAr_eq
        rw [diagThreeBoundRank_of_isRankOne hXr1, hAr_eq]
      · have hX0 : ¬IsZero X := fun hz => by
          have h := isQZCRankFunction_maxRank.embedMatrix_eq hI₁ hI₂ N hN A
          rw [(isQZCRankFunction_maxRank.zero_iff X).mpr hz] at h; omega
        have hXr1 : ¬IsRankOne X := fun hr => by
          have h := isQZCRankFunction_maxRank.embedMatrix_eq hI₁ hI₂ N hN A
          rw [(isQZCRankFunction_maxRank.one_iff X).mpr hr] at h; omega
        have hnotP : ¬∃ Y, TensorEquiv Y diagThreeNeg ∧ IsSubtensor X Y := by
          rintro ⟨Y, hYD, hsub⟩
          have hXord : X.order = 3 := by
            rw [((isSubtensor_def X Y).mp hsub).1, (tensorEquiv_symm hYD).order_eq.symm,
              diagThreeNeg_order]
          have hXsp := isSparseDiagonal_subtensor hsub
            (isSparseDiagonal_tensorEquiv (tensorEquiv_symm hYD) isSparseDiagonal_diagThreeNeg)
          let n2 : Fin X.order := ⟨2, by rw [hXord]; omega⟩
          have hdim2 : X.dims n2 = 1 := embedMatrix_dims_ge hI₁ hI₂ N hN A (by simp [n2])
          have hA_one : ∀ i₁ j₁ i₂ j₂, A i₁ j₁ ≠ 0 → A i₂ j₂ ≠ 0 → i₁ = i₂ ∧ j₁ = j₂ := by
            intro i₁ j₁ i₂ j₂ ha1 ha2
            let mkIdx : Fin I₁ → Fin I₂ → ∀ n : Fin X.order, Fin (X.dims n) := fun i j n =>
              if hn0 : n.val = 0 then Fin.cast ((congrArg X.dims (Fin.ext hn0)).trans
                (embedMatrix_dims_zero hI₁ hI₂ N hN A)).symm i
              else if hn1 : n.val = 1 then Fin.cast ((congrArg X.dims (Fin.ext hn1)).trans
                (embedMatrix_dims_one hI₁ hI₂ N hN A)).symm j
              else ⟨0, X.dims_pos n⟩
            have he : ∀ i j, X.entry (mkIdx i j) = A i j := fun i j => by
              rw [embedMatrix_entry]; congr 1
            by_contra hne
            have hne_idx : mkIdx i₁ j₁ ≠ mkIdx i₂ j₂ := fun h => hne
              ⟨Fin.ext (by
                 simpa [mkIdx] using congr_arg Fin.val (congr_fun h ⟨0, by rw [hXord]; omega⟩)),
               Fin.ext (by
                 simpa [mkIdx] using congr_arg Fin.val (congr_fun h ⟨1, by rw [hXord]; omega⟩))⟩
            exact hXsp (mkIdx i₁ j₁) (mkIdx i₂ j₂) (he i₁ j₁ ▸ ha1) (he i₂ j₂ ▸ ha2) hne_idx n2
              (Fin.ext (by
                have h1 := (mkIdx i₁ j₁ n2).isLt; have h2 := (mkIdx i₂ j₂ n2).isLt; omega))
          exact absurd (matrix_rank_le_one_of_unique_nonzero A hA_one) hAr1
        rw [diagThreeBoundRank_of_not_sub hX0 hXr1 hnotP]
        exact isQZCRankFunction_maxRank.embedMatrix_eq hI₁ hI₂ N hN A
  smul_eq {α} hα X := (diagThreeBoundRank_tensorEquiv (TensorEquiv.of_smul hα X)).symm
  permuteModes_eq X π := (diagThreeBoundRank_tensorEquiv (TensorEquiv.of_permuteModes X π)).symm
  subtensor_le {Y X} hYX := by
    by_cases hY0 : IsZero Y
    · rw [diagThreeBoundRank_of_isZero hY0]; exact Nat.zero_le _
    · have hX0 : ¬IsZero X := fun hz => by
        rcases (isSubtensor_def Y X).mp hYX with ⟨_, ι, _, he⟩
        exact hY0 ((isZero_def Y).mpr fun j => (he j).trans (hz.entry_eq _))
      have hXmax0 : maxRank X ≠ 0 := by
        rw [ne_eq, isQZCRankFunction_maxRank.zero_iff]; exact hX0
      by_cases hY1 : IsRankOne Y
      · rw [diagThreeBoundRank_of_isRankOne hY1]
        by_cases hX1 : IsRankOne X
        · rw [diagThreeBoundRank_of_isRankOne hX1]
        · by_cases hP : ∃ Z, TensorEquiv Z diagThreeNeg ∧ IsSubtensor X Z
          · rw [diagThreeBoundRank_of_sub hX0 hX1 hP]; decide
          · rw [diagThreeBoundRank_of_not_sub hX0 hX1 hP]; omega
      · have hX1 : ¬IsRankOne X := fun h => hY1 (h.subtensor hYX hY0)
        by_cases hPX : ∃ Z, TensorEquiv Z diagThreeNeg ∧ IsSubtensor X Z
        · rcases hPX with ⟨Z, hZD, hXZ⟩
          rw [diagThreeBoundRank_of_sub hY0 hY1 ⟨Z, hZD, hYX.trans hXZ⟩,
            diagThreeBoundRank_of_sub hX0 hX1 ⟨Z, hZD, hXZ⟩]
        · by_cases hPY : ∃ Z, TensorEquiv Z diagThreeNeg ∧ IsSubtensor Y Z
          · rw [diagThreeBoundRank_of_sub hY0 hY1 hPY, diagThreeBoundRank_of_not_sub hX0 hX1 hPX]
            have hne1 : maxRank X ≠ 1 := by
              rw [ne_eq, isQZCRankFunction_maxRank.one_iff]; exact hX1
            omega
          · rw [diagThreeBoundRank_of_not_sub hY0 hY1 hPY,
              diagThreeBoundRank_of_not_sub hX0 hX1 hPX]
            exact isQZCRankFunction_maxRank.subtensor_le hYX

/-- The minimum QZC rank $\mu(\mathcal{D})$ of Wheeler's $3 \times 3 \times 3$ diagonal tensor
is $2$. -/
theorem minQZCRank_diagThreeNeg : minQZCRank diagThreeNeg = 2 := by
  have hle : minQZCRank diagThreeNeg ≤ 2 := by
    have h1 := (qzcRankLE_def _ _).mp (minQZCRank_le isQZCRankFunction_diagThreeBoundRank)
      diagThreeNeg
    have hnz : ¬IsZero diagThreeNeg := fun hz => by
      have he := hz.entry_eq (fun _ => ⟨0, by simp⟩); rw [diagThreeNeg_entry] at he; norm_num at he
    have hnr1 : ¬IsRankOne diagThreeNeg := fun hr1 => by
      have hmax := (isQZCRankFunction_maxRank.one_iff diagThreeNeg).mpr hr1
      have hle3 : multilinearRank diagThreeNeg ⟨0, by simp⟩ ≤ maxRank diagThreeNeg := by
        rw [maxRank_def]; exact Finset.le_sup (Finset.mem_univ _)
      have h0 : multilinearRank diagThreeNeg ⟨0, by simp⟩ = 3 := multilinearRank_diagThreeNeg 0
      rw [h0, hmax] at hle3; omega
    exact h1.trans_eq (diagThreeBoundRank_of_sub hnz hnr1
      ⟨diagThreeNeg, tensorEquiv_refl diagThreeNeg, IsSubtensor.refl diagThreeNeg⟩)
  have hge : 2 ≤ minQZCRank diagThreeNeg := by
    let I := identityTensor 2 3 (by omega) (by omega)
    have hsub : IsSubtensor I diagThreeNeg := by
      rw [isSubtensor_def]
      refine ⟨rfl, fun _ j => ⟨j.val, by have := j.isLt; simp [I] at this; simp; omega⟩,
        fun _ _ _ hab => hab, fun j => ?_⟩
      let k0 : Fin I.order := ⟨0, by simp [I]⟩; let k1 : Fin I.order := ⟨1, by simp [I]⟩
      let k2 : Fin I.order := ⟨2, by simp [I]⟩
      by_cases hall : ∀ n : Fin I.order, j n = j k0
      · have he1 : I.entry j = 1 := identityTensor_entry_of_eq (M := 2) (N := 3) hall
        have h01 : (j k0).val = (j k1).val := congr_arg Fin.val (hall k1).symm
        have h12 : (j k1).val = (j k2).val := congr_arg Fin.val ((hall k1).trans (hall k2).symm)
        have hne2 : (j k2).val ≠ 2 := by have := (j k2).isLt; simp [I] at this; omega
        rw [he1]; change (1 : ℝ) = if (j k0).val = (j k1).val ∧ (j k1).val = (j k2).val then
          if (j k0).val = 2 then -1 else 1 else 0; simp [h01, h12, hne2]
      · have he0 : I.entry j = 0 := identityTensor_entry_of_ne (M := 2) (N := 3) hall
        have hnot : ¬((j k0).val = (j k1).val ∧ (j k1).val = (j k2).val) := by
          rintro ⟨h01, h12⟩; apply hall; intro n
          have hv : n.val < 3 := by have := n.isLt; simp [I] at this; omega
          have hcases : n = k0 ∨ n = k1 ∨ n = k2 := by
            rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]; dsimp [k0, k1, k2]; omega
          rcases hcases with rfl | rfl | rfl
          · rfl
          · exact Fin.ext h01.symm
          · exact Fin.ext (h01.trans h12).symm
        rw [he0]; change (0 : ℝ) = if (j k0).val = (j k1).val ∧ (j k1).val = (j k2).val then
          if (j k0).val = 2 then -1 else 1 else 0; simp [hnot]
    have hle_sub := isQZCRankFunction_minQZCRank.subtensor_le hsub
    rwa [isQZCRankFunction_minQZCRank.identity_eq (M := 2) (N := 3) (by omega) (by omega)]
      at hle_sub
  exact le_antisymm hle hge

/-- Example 3.8 (`ex:diagonal`): The minimum QZC rank function $\mu$ is strictly smaller than
the submax rank $\sigma$ on `diagThreeNeg`, hence $\mu \ne \sigma$. -/
theorem minQZCRank_ne_submaxRank : minQZCRank ≠ submaxRank := by
  intro h; have h23 := congr_fun h diagThreeNeg
  rw [minQZCRank_diagThreeNeg, submaxRank_diagThreeNeg] at h23; omega

end Papers.arxiv_2012_04730
