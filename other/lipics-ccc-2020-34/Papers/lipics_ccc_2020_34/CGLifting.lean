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
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Chvátal-Gomory Cut Lifting and Enumerative Branching Simulation

This module formalizes Section 2.5 (Lemma 20, Lemma 21) and Section 4 (Lemma 30, Claim 31,
Theorem 4) of Dadush and Tiwari (LIPIcs CCC 2020): support-function continuity and attainment,
convergence of maximizing faces, single-cut and sequence Chvátal-Gomory lifting from rational
faces, and simulation of enumerative branching proofs by cutting planes.
-/

namespace Papers.lipics_ccc_2020_34

open Filter Topology

public section

/-! ### Support Function & CG Cut Basic API -/

private theorem continuous_sum_univ {α : Type*} [TopologicalSpace α] {n : ℕ}
    (f : Fin n → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin n, f i x) := by
  have : ∀ s : Finset (Fin n), Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have hfn : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hfn]
      exact (hf a).add ih
  exact this Finset.univ

private theorem continuous_dotProduct_left {n : ℕ} (a : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ a ⬝ᵥ x) := by
  simpa [dotProduct] using
    continuous_sum_univ (fun i (x : Fin n → ℝ) ↦ a i * x i) fun i ↦
      continuous_const.mul (continuous_apply i)

private theorem continuous_dotProduct_uncurry {n : ℕ} :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 ⬝ᵥ p.2) := by
  simpa [dotProduct] using
    continuous_sum_univ (fun i (p : (Fin n → ℝ) × (Fin n → ℝ)) ↦ p.1 i * p.2 i) fun i ↦
      ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

private theorem l1Norm_eq {n : ℕ} (x : Fin n → ℝ) : l1Norm x = ∑ i : Fin n, |x i| := rfl

private theorem hyperplane_eq_cutHyperplane {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    hyperplane a b = Optimization.cutHyperplane a b := by
  ext x; simp

private theorem halfspace_eq_cutHalfspace {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    halfspace a b = Optimization.cutHalfspace a b := by
  ext x; simp

private theorem continuous_l1Norm {n : ℕ} : Continuous (l1Norm (n := n)) := by
  have h : (l1Norm (n := n)) = fun x : Fin n → ℝ ↦ ∑ i : Fin n, |x i| := funext l1Norm_eq
  rw [h]
  exact continuous_sum_univ (fun i (x : Fin n → ℝ) ↦ |x i|) fun i ↦ (continuous_apply i).abs

/-- On a nonempty compact set `K ⊆ ℝⁿ`, every linear functional `a ⬝ᵥ ·` attains `supportFun K a`
on `K` and is bounded above by `supportFun K a` on `K`. -/
theorem supportFun_attained {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKc : IsCompact K) (a : Fin n → ℝ) :
    (∃ x ∈ K, a ⬝ᵥ x = supportFun K a) ∧ ∀ x ∈ K, a ⬝ᵥ x ≤ supportFun K a := by
  have himg_ne : ((fun x : Fin n → ℝ ↦ a ⬝ᵥ x) '' K).Nonempty := hKne.image _
  have himg_cpct : IsCompact ((fun x : Fin n → ℝ ↦ a ⬝ᵥ x) '' K) :=
    hKc.image (continuous_dotProduct_left a)
  have hgr := himg_cpct.isGreatest_sSup himg_ne
  rw [← supportFun_def] at hgr
  refine ⟨?_, ?_⟩
  · rcases hgr.1 with ⟨x, hxK, hxeq⟩
    exact ⟨x, hxK, hxeq⟩
  · intro x hxK
    exact hgr.2 ⟨x, hxK, rfl⟩

theorem dotProduct_le_supportFun {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKc : IsCompact K) (a : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ K) :
    a ⬝ᵥ x ≤ supportFun K a :=
  (supportFun_attained hKne hKc a).2 x hx

theorem exists_mem_dotProduct_eq_supportFun {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKc : IsCompact K) (a : Fin n → ℝ) :
    ∃ x ∈ K, a ⬝ᵥ x = supportFun K a :=
  (supportFun_attained hKne hKc a).1

theorem supportFun_le_of_forall_le {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) {a : Fin n → ℝ} {b : ℝ} (hb : ∀ x ∈ K, a ⬝ᵥ x ≤ b) :
    supportFun K a ≤ b := by
  rw [supportFun_def]
  apply csSup_le (hKne.image _)
  rintro _ ⟨x, hxK, rfl⟩
  exact hb x hxK

theorem maximizingFace_nonempty {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKc : IsCompact K) (a : Fin n → ℝ) :
    (maximizingFace K a).Nonempty := by
  obtain ⟨x, hxK, hxeq⟩ := exists_mem_dotProduct_eq_supportFun hKne hKc a
  exact ⟨x, mem_maximizingFace_iff.mpr ⟨hxK, hxeq⟩⟩

theorem isCompact_maximizingFace {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKc : IsCompact K) (a : Fin n → ℝ) :
    IsCompact (maximizingFace K a) := by
  rw [maximizingFace_def, supportingHyperplane_def, hyperplane_eq_cutHyperplane]
  exact hKc.inter_right (Optimization.isClosed_cutHyperplane a (supportFun K a))

theorem convex_maximizingFace {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKconv : Convex ℝ K) (a : Fin n → ℝ) :
    Convex ℝ (maximizingFace K a) := by
  rw [maximizingFace_def, supportingHyperplane_def, hyperplane_eq_cutHyperplane]
  exact hKconv.inter (Optimization.convex_cutHyperplane a (supportFun K a))

private theorem supportFun_smul_pos {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKc : IsCompact K) {t : ℝ} (ht : 0 < t) (a : Fin n → ℝ) :
    supportFun K (t • a) = t * supportFun K a := by
  apply le_antisymm
  · apply supportFun_le_of_forall_le hKne
    intro x hxK
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (dotProduct_le_supportFun hKne hKc a hxK) ht.le
  · obtain ⟨x, hxK, hxeq⟩ := exists_mem_dotProduct_eq_supportFun hKne hKc a
    calc
      t * supportFun K a = t * (a ⬝ᵥ x) := by rw [hxeq]
      _ = (t • a) ⬝ᵥ x := by rw [smul_dotProduct, smul_eq_mul]
      _ ≤ supportFun K (t • a) := dotProduct_le_supportFun hKne hKc (t • a) hxK

private theorem maximizingFace_smul_pos {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKc : IsCompact K) {t : ℝ} (ht : 0 < t) (a : Fin n → ℝ) :
    maximizingFace K (t • a) = maximizingFace K a := by
  ext x
  simp only [mem_maximizingFace_iff, smul_dotProduct, smul_eq_mul,
    supportFun_smul_pos hKne hKc ht a]
  exact ⟨fun ⟨hxK, h⟩ ↦ ⟨hxK, mul_left_cancel₀ ht.ne' h⟩, fun ⟨hxK, h⟩ ↦ ⟨hxK, by rw [h]⟩⟩

private theorem abs_dotProduct_le_lInfNorm_mul_l1Norm {n : ℕ} (u v : Fin n → ℝ) :
    |u ⬝ᵥ v| ≤ lInfNorm u * l1Norm v := by
  calc
    |u ⬝ᵥ v| = |∑ i : Fin n, u i * v i| := rfl
    _ ≤ ∑ i : Fin n, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |u i| * |v i| := by simp only [abs_mul]
    _ ≤ ∑ _i : Fin n, lInfNorm u * |v _i| :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (abs_le_lInfNorm u i) (abs_nonneg _)
    _ = lInfNorm u * l1Norm v := by rw [← Finset.mul_sum, ← l1Norm_eq]

/-- The support function `supportFun K` of a nonempty compact set `K ⊆ ℝⁿ` is continuous. -/
theorem continuous_supportFun {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKc : IsCompact K) : Continuous (supportFun K) := by
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : Fin n → ℝ)
  set C : ℝ := (n : ℝ) * max R 0
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg n) (le_max_right R 0)
  have hbound : ∀ x ∈ K, ∀ a b : Fin n → ℝ, |a ⬝ᵥ x - b ⬝ᵥ x| ≤ C * dist a b := by
    intro x hxK a b
    have hxR : ∀ i : Fin n, |x i| ≤ max R 0 := by
      intro i
      have hdist : dist x 0 ≤ R := hR hxK
      rw [dist_zero_right] at hdist
      calc
        |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := norm_le_pi_norm x i
        _ ≤ R := hdist
        _ ≤ max R 0 := le_max_left _ _
    calc
      |a ⬝ᵥ x - b ⬝ᵥ x| = |∑ i : Fin n, (a i - b i) * x i| := by
        congr 1; simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin n, |(a i - b i) * x i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |a i - b i| * |x i| := by simp only [abs_mul]
      _ ≤ ∑ _i : Fin n, dist a b * max R 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hai : |a i - b i| ≤ dist a b :=
          (Real.dist_eq (a i) (b i)).symm.trans_le (dist_le_pi_dist a b i)
        exact mul_le_mul hai (hxR i) (abs_nonneg _) dist_nonneg
      _ = C * dist a b := by
        simp [C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun b hab ↦ ?_⟩
  have hle : ∀ u v : Fin n → ℝ, supportFun K u - supportFun K v ≤ C * dist u v := by
    intro u v
    obtain ⟨x, hxK, hxeq⟩ := exists_mem_dotProduct_eq_supportFun hKne hKc u
    have hvx : v ⬝ᵥ x ≤ supportFun K v := dotProduct_le_supportFun hKne hKc v hxK
    have hdiff : u ⬝ᵥ x - v ⬝ᵥ x ≤ |u ⬝ᵥ x - v ⬝ᵥ x| := le_abs_self _
    linarith [hbound x hxK u v]
  have h1 := hle b a
  have h2 := hle a b
  rw [dist_comm a b] at h2
  have habs : |supportFun K b - supportFun K a| ≤ C * dist b a := abs_sub_le_iff.mpr ⟨h1, h2⟩
  rw [Real.dist_eq]
  calc
    |supportFun K b - supportFun K a| ≤ C * dist b a := habs
    _ ≤ (C + 1) * dist b a := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hab (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

theorem cgCut_subset {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) : cgCut K a ⊆ K := by
  rw [cgCut_def]
  exact Set.inter_subset_left

theorem cgCutList_subset {n : ℕ} (K : Set (Fin n → ℝ)) (L : List (Fin n → ℤ)) :
    cgCutList K L ⊆ K := by
  induction L generalizing K with
  | nil => exact Set.Subset.rfl
  | cons a rest ih =>
    rw [cgCutList_cons]
    exact (ih (cgCut K a)).trans (cgCut_subset K a)

@[simp]
theorem cgCutList_empty {n : ℕ} (L : List (Fin n → ℤ)) :
    cgCutList (∅ : Set (Fin n → ℝ)) L = ∅ := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp [cgCutList_cons, cgCut_empty, ih]

theorem cgCutList_append {n : ℕ} (K : Set (Fin n → ℝ)) (L₁ L₂ : List (Fin n → ℤ)) :
    cgCutList K (L₁ ++ L₂) = cgCutList (cgCutList K L₁) L₂ := by
  induction L₁ generalizing K with
  | nil => rfl
  | cons a rest ih => simp [List.cons_append, cgCutList_cons, ih]

/-- Applying a single CG cut preserves compactness. -/
theorem isCompact_cgCut {n : ℕ} {K : Set (Fin n → ℝ)} (hKc : IsCompact K) (a : Fin n → ℤ) :
    IsCompact (cgCut K a) := by
  by_cases hKne : K.Nonempty
  · rw [cgCut_def, cgHalfspace_of_nonempty hKne, halfspace_eq_cutHalfspace]
    exact hKc.inter_right (Optimization.isClosed_cutHalfspace _ _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne, cgCut_empty]
    exact isCompact_empty

/-- Applying a single CG cut preserves convexity. -/
theorem convex_cgCut {n : ℕ} {K : Set (Fin n → ℝ)} (hKconv : Convex ℝ K) (a : Fin n → ℤ) :
    Convex ℝ (cgCut K a) := by
  by_cases hKne : K.Nonempty
  · rw [cgCut_def, cgHalfspace_of_nonempty hKne, halfspace_eq_cutHalfspace]
    exact hKconv.inter (Optimization.convex_cutHalfspace _ _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne, cgCut_empty]
    exact convex_empty

/-- Applying a sequence of CG cuts preserves compactness. -/
theorem isCompact_cgCutList {n : ℕ} {K : Set (Fin n → ℝ)} (hKc : IsCompact K)
    (L : List (Fin n → ℤ)) : IsCompact (cgCutList K L) := by
  induction L generalizing K with
  | nil => exact hKc
  | cons a rest ih =>
    rw [cgCutList_cons]
    exact ih (isCompact_cgCut hKc a)

/-- Applying a sequence of CG cuts preserves convexity. -/
theorem convex_cgCutList {n : ℕ} {K : Set (Fin n → ℝ)} (hKconv : Convex ℝ K)
    (L : List (Fin n → ℤ)) : Convex ℝ (cgCutList K L) := by
  induction L generalizing K with
  | nil => exact hKconv
  | cons a rest ih =>
    rw [cgCutList_cons]
    exact ih (convex_cgCut hKconv a)

/-- For a compact convex set `K ⊆ ℝⁿ`, if `CG(K, a)` is nonempty then its support function along
`a` equals `⌊h_K(a)⌋`. -/
theorem supportFun_cgCut_of_nonempty {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKc : IsCompact K) (hKconv : Convex ℝ K) {a : Fin n → ℤ}
    (hne : (cgCut K a).Nonempty) :
    supportFun (cgCut K a) (intVec a) = (⌊supportFun K (intVec a)⌋ : ℝ) := by
  have hKne : K.Nonempty := hne.mono (cgCut_subset K a)
  apply le_antisymm
  · apply supportFun_le_of_forall_le hne
    intro x hx
    rw [cgCut_def, cgHalfspace_of_nonempty hKne] at hx
    exact hx.2
  · have ⟨x₀, hx₀⟩ := hne
    have hx₀K : x₀ ∈ K := cgCut_subset K a hx₀
    have hx₀_le : intVec a ⬝ᵥ x₀ ≤ (⌊supportFun K (intVec a)⌋ : ℝ) := by
      rw [cgCut_def, cgHalfspace_of_nonempty hKne] at hx₀
      exact hx₀.2
    obtain ⟨x₁, hx₁K, hx₁_eq⟩ := exists_mem_dotProduct_eq_supportFun hKne hKc (intVec a)
    have hfl_le : (⌊supportFun K (intVec a)⌋ : ℝ) ≤ intVec a ⬝ᵥ x₁ := by
      rw [hx₁_eq]
      exact Int.floor_le _
    let g : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • x₀ + t • x₁
    let f : ℝ → ℝ := fun t ↦ intVec a ⬝ᵥ g t
    have hg_cont : Continuous g :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
      ((continuous_dotProduct_left (intVec a)).comp hg_cont).continuousOn
    have hf0 : f 0 ≤ (⌊supportFun K (intVec a)⌋ : ℝ) := by
      simpa [f, g] using hx₀_le
    have hf1 : (⌊supportFun K (intVec a)⌋ : ℝ) ≤ f 1 := by
      simpa [f, g] using hfl_le
    obtain ⟨t, htIcc, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf_cont ⟨hf0, hf1⟩
    have hgtK : g t ∈ K := by
      apply hKconv hx₀K hx₁K (sub_nonneg.mpr htIcc.2) htIcc.1
      ring
    have hgt_cg : g t ∈ cgCut K a := by
      rw [cgCut_def, cgHalfspace_of_nonempty hKne, Set.mem_inter_iff, mem_halfspace_iff]
      exact ⟨hgtK, hft.le⟩
    calc
      (⌊supportFun K (intVec a)⌋ : ℝ) = f t := hft.symm
      _ ≤ supportFun (cgCut K a) (intVec a) :=
        dotProduct_le_supportFun hne (isCompact_cgCut hKc a) (intVec a) hgt_cg

/-! ### Lemma 21: Convergence of Maximizing Faces -/

/-- **Lemma 21**: If `K ⊆ ℝⁿ` is nonempty and compact and `a_i → a_∞`, then for every `ε > 0`
eventually `F_K(a_i) ⊆ F_K(a_∞) + ε B₁ⁿ`. -/
theorem maximizingFace_tendsto_neighborhood {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKc : IsCompact K)
    {aSeq : ℕ → Fin n → ℝ} {aInf : Fin n → ℝ}
    (ha : Tendsto aSeq atTop (𝓝 aInf)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ i ≥ N₀, ∀ x ∈ maximizingFace K (aSeq i),
      ∃ y ∈ maximizingFace K aInf, l1Norm (x - y) ≤ ε := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ N : ℕ, ∃ i ≥ N, ∃ x ∈ maximizingFace K (aSeq i),
      ∀ y ∈ maximizingFace K aInf, ε < l1Norm (x - y) := hnot
  let buildIdx : ℕ → ℕ :=
    Nat.rec (hstep 0).choose fun _ prev ↦ (hstep (prev + 1)).choose
  have hbuild_ge : ∀ k : ℕ, buildIdx k < buildIdx (k + 1) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hstep (buildIdx k + 1)).choose_spec.1
  have hbuild_mono : StrictMono buildIdx := strictMono_nat_of_lt_succ hbuild_ge
  have hbuild_prop : ∀ k : ℕ, ∃ x ∈ maximizingFace K (aSeq (buildIdx k)),
      ∀ y ∈ maximizingFace K aInf, ε < l1Norm (x - y) := by
    intro k
    cases k with
    | zero => exact (hstep 0).choose_spec.2
    | succ m => exact (hstep (buildIdx m + 1)).choose_spec.2
  let xSeq : ℕ → Fin n → ℝ := fun k ↦ (hbuild_prop k).choose
  have hx_face : ∀ k : ℕ, xSeq k ∈ maximizingFace K (aSeq (buildIdx k)) :=
    fun k ↦ (hbuild_prop k).choose_spec.1
  have hx_far : ∀ k : ℕ, ∀ y ∈ maximizingFace K aInf, ε < l1Norm (xSeq k - y) :=
    fun k ↦ (hbuild_prop k).choose_spec.2
  have hxK : ∀ k : ℕ, xSeq k ∈ K := fun k ↦ (mem_maximizingFace_iff.mp (hx_face k)).1
  obtain ⟨x₀, hx₀K, ψ, hψ_mono, hxψ⟩ := hKc.tendsto_subseq hxK
  have ha_sub : Tendsto (fun k ↦ aSeq (buildIdx (ψ k))) atTop (𝓝 aInf) :=
    ha.comp (hbuild_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hdot_lim : Tendsto (fun k ↦ aSeq (buildIdx (ψ k)) ⬝ᵥ xSeq (ψ k)) atTop (𝓝 (aInf ⬝ᵥ x₀)) :=
    continuous_dotProduct_uncurry.continuousAt.tendsto.comp (ha_sub.prodMk_nhds hxψ)
  have hsup_lim : Tendsto (fun k ↦ supportFun K (aSeq (buildIdx (ψ k)))) atTop
      (𝓝 (supportFun K aInf)) :=
    (continuous_supportFun hKne hKc).continuousAt.tendsto.comp ha_sub
  have hdot_eq : ∀ k : ℕ,
      aSeq (buildIdx (ψ k)) ⬝ᵥ xSeq (ψ k) = supportFun K (aSeq (buildIdx (ψ k))) :=
    fun k ↦ (mem_maximizingFace_iff.mp (hx_face (ψ k))).2
  have hlim_eq : aInf ⬝ᵥ x₀ = supportFun K aInf := by
    apply tendsto_nhds_unique hdot_lim
    simpa only [hdot_eq] using hsup_lim
  have hx₀_face : x₀ ∈ maximizingFace K aInf := mem_maximizingFace_iff.mpr ⟨hx₀K, hlim_eq⟩
  have hl1_lim : Tendsto (fun k ↦ l1Norm (xSeq (ψ k) - x₀)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ xSeq (ψ k) - x₀) atTop (𝓝 (x₀ - x₀)) :=
      hxψ.sub tendsto_const_nhds
    rw [sub_self] at hsub
    have hzero : l1Norm (0 : Fin n → ℝ) = 0 := by rw [l1Norm_eq]; simp
    rw [← hzero]
    exact continuous_l1Norm.continuousAt.tendsto.comp hsub
  obtain ⟨k, hk⟩ := (hl1_lim.eventually (gt_mem_nhds hε)).exists
  exact absurd hk (not_lt_of_ge (hx_far (ψ k) x₀ hx₀_face).le)

/-! ### Lemma 20: Lifting a Single CG Cut -/

/-- **Lemma 20**: Let `K ⊆ ℝⁿ` be nonempty compact, `c ∈ ℤⁿ`, `F = F_K(c)`, and `h_K(c) ∈ ℤ`.
Then for any `a ∈ ℤⁿ`, there exists `N₀` such that for all `i ≥ N₀`,
`H_K^{cg}(a + i c) ∩ H_K^=(c) = H_F^{cg}(a) ∩ H_K^=(c)`. -/
theorem cgHalfspace_lift_single {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKc : IsCompact K) (c : Fin n → ℤ)
    (hcInt : ∃ k : ℤ, supportFun K (intVec c) = (k : ℝ))
    (a : Fin n → ℤ) :
    ∃ N₀ : ℕ, ∀ i ≥ N₀,
      cgHalfspace K (a + (i : ℤ) • c) ∩ supportingHyperplane K (intVec c) =
        cgHalfspace (maximizingFace K (intVec c)) a ∩ supportingHyperplane K (intVec c) := by
  obtain ⟨k, hk⟩ := hcInt
  set F := maximizingFace K (intVec c)
  have hFne : F.Nonempty := maximizingFace_nonempty hKne hKc (intVec c)
  have hFc : IsCompact F := isCompact_maximizingFace hKc (intVec c)
  set b : ℝ := supportFun F (intVec a)
  let bSeq : ℕ → ℝ := fun i ↦ supportFun K (intVec (a + (i : ℤ) • c)) - (i : ℝ) * (k : ℝ)
  have hfloor_red : ∀ i : ℕ, ⌊bSeq i⌋ = ⌊b⌋ →
      cgHalfspace K (a + (i : ℤ) • c) ∩ supportingHyperplane K (intVec c) =
        cgHalfspace F a ∩ supportingHyperplane K (intVec c) := by
    intro i hfl
    ext x
    simp only [Set.mem_inter_iff, cgHalfspace_of_nonempty hKne, cgHalfspace_of_nonempty hFne,
      mem_halfspace_iff, mem_supportingHyperplane_iff]
    constructor
    · rintro ⟨hxK, hxc⟩
      refine ⟨?_, hxc⟩
      have hsup_eq : supportFun K (intVec (a + (i : ℤ) • c)) = bSeq i + ((i : ℤ) * k : ℤ) := by
        simp [bSeq]
      have hfl_add : ⌊supportFun K (intVec (a + (i : ℤ) • c))⌋ = ⌊bSeq i⌋ + (i : ℤ) * k := by
        rw [hsup_eq]
        exact Int.floor_add_intCast (bSeq i) ((i : ℤ) * k)
      rw [hfl_add, hfl] at hxK
      have hdot : intVec (a + (i : ℤ) • c) ⬝ᵥ x = intVec a ⬝ᵥ x + (i : ℝ) * (intVec c ⬝ᵥ x) := by
        simp [dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hdot, hxc, hk] at hxK
      push_cast at hxK
      linarith
    · rintro ⟨hxF, hxc⟩
      refine ⟨?_, hxc⟩
      have hsup_eq : supportFun K (intVec (a + (i : ℤ) • c)) = bSeq i + ((i : ℤ) * k : ℤ) := by
        simp [bSeq]
      have hfl_add : ⌊supportFun K (intVec (a + (i : ℤ) • c))⌋ = ⌊bSeq i⌋ + (i : ℤ) * k := by
        rw [hsup_eq]
        exact Int.floor_add_intCast (bSeq i) ((i : ℤ) * k)
      rw [hfl_add, hfl]
      have hdot : intVec (a + (i : ℤ) • c) ⬝ᵥ x = intVec a ⬝ᵥ x + (i : ℝ) * (intVec c ⬝ᵥ x) := by
        simp [dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hdot, hxc, hk]
      push_cast
      linarith
  have hb_le : ∀ i : ℕ, b ≤ bSeq i := by
    intro i
    obtain ⟨y, hyF, hyeq⟩ := exists_mem_dotProduct_eq_supportFun hFne hFc (intVec a)
    have hyK : y ∈ K := (mem_maximizingFace_iff.mp hyF).1
    have hyc : intVec c ⬝ᵥ y = (k : ℝ) := by
      rw [(mem_maximizingFace_iff.mp hyF).2, hk]
    have hdot : intVec (a + (i : ℤ) • c) ⬝ᵥ y = b + (i : ℝ) * (k : ℝ) := by
      have h1 : intVec (a + (i : ℤ) • c) ⬝ᵥ y = intVec a ⬝ᵥ y + (i : ℝ) * (intVec c ⬝ᵥ y) := by
        simp [dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      rw [h1, hyeq, hyc]
    have hle := dotProduct_le_supportFun hKne hKc (intVec (a + (i : ℤ) • c)) hyK
    rw [hdot] at hle
    dsimp only [bSeq]
    linarith
  by_cases ha0 : a = 0
  · refine ⟨0, fun i _ ↦ hfloor_red i ?_⟩
    have hb0 : b = 0 := by
      have hzero : intVec a = 0 := by simp [ha0]
      obtain ⟨y, _, hyeq⟩ := exists_mem_dotProduct_eq_supportFun hFne hFc (intVec a)
      dsimp only [b]
      rw [← hyeq, hzero, zero_dotProduct]
    have hbi_le : bSeq i ≤ 0 := by
      dsimp only [bSeq]
      have hle : supportFun K (intVec (a + (i : ℤ) • c)) ≤ (i : ℝ) * (k : ℝ) := by
        apply supportFun_le_of_forall_le hKne
        intro x hxK
        have hdot : intVec (a + (i : ℤ) • c) ⬝ᵥ x = (i : ℝ) * (intVec c ⬝ᵥ x) := by
          simp [ha0, dotProduct, mul_assoc, Finset.mul_sum]
        rw [hdot]
        exact mul_le_mul_of_nonneg_left
          ((dotProduct_le_supportFun hKne hKc (intVec c) hxK).trans_eq hk) (Nat.cast_nonneg i)
      linarith
    have hbi_eq : bSeq i = b := le_antisymm (hbi_le.trans_eq hb0.symm) (hb_le i)
    rw [hbi_eq]
  · have ha_norm_pos : (0 : ℝ) < (lInfNormInt a : ℝ) := by
      have hex : ∃ j : Fin n, a j ≠ 0 := by
        by_contra h
        push Not at h
        exact ha0 (funext h)
      obtain ⟨j, hj⟩ := hex
      have hnat : 0 < lInfNormInt a :=
        lt_of_lt_of_le (Int.natAbs_pos.mpr hj) (natAbs_le_lInfNormInt a j)
      exact Nat.cast_pos.mpr hnat
    set ε₁ : ℝ := (⌊b⌋ + 1 : ℤ) - b
    have hε₁ : 0 < ε₁ := sub_pos.mpr (by exact_mod_cast Int.lt_floor_add_one b)
    set ε₂ : ℝ := ε₁ / (2 * (lInfNormInt a : ℝ))
    have hε₂ : 0 < ε₂ := div_pos hε₁ (mul_pos zero_lt_two ha_norm_pos)
    let aSeq : ℕ → Fin n → ℝ := fun i ↦ (1 / (i : ℝ)) • intVec a + intVec c
    have ha_tendsto : Tendsto aSeq atTop (𝓝 (intVec c)) := by
      have hinv : Tendsto (fun i : ℕ ↦ (1 : ℝ) / (i : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsmul : Tendsto (fun i : ℕ ↦ (1 / (i : ℝ)) • intVec a) atTop (𝓝 0) := by
        rw [← zero_smul ℝ (intVec a)]
        exact hinv.smul tendsto_const_nhds
      simpa [aSeq] using hsmul.add tendsto_const_nhds
    obtain ⟨N₁, hN₁⟩ := maximizingFace_tendsto_neighborhood hKne hKc ha_tendsto hε₂
    refine ⟨max N₁ 1, fun i hi ↦ hfloor_red i ?_⟩
    have hi_pos : (0 : ℝ) < (i : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hi))
    have hi_N₁ : N₁ ≤ i := le_trans (le_max_left _ _) hi
    have hvec : intVec (a + (i : ℤ) • c) = (i : ℝ) • aSeq i := by
      ext j
      simp only [intVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, aSeq, one_div]
      field_simp [hi_pos.ne']
    obtain ⟨x, hxK, hxeq⟩ := exists_mem_dotProduct_eq_supportFun hKne hKc (intVec (a + (i : ℤ) • c))
    have hx_face_scaled : x ∈ maximizingFace K ((i : ℝ) • aSeq i) := by
      rw [← hvec]
      exact mem_maximizingFace_iff.mpr ⟨hxK, hxeq⟩
    have hx_face : x ∈ maximizingFace K (aSeq i) := by
      rwa [maximizingFace_smul_pos hKne hKc hi_pos] at hx_face_scaled
    obtain ⟨y, hyF, hxy⟩ := hN₁ i hi_N₁ x hx_face
    have hy_le : intVec a ⬝ᵥ y ≤ b := dotProduct_le_supportFun hFne hFc (intVec a) hyF
    have hxc_le : intVec c ⬝ᵥ x ≤ (k : ℝ) :=
      (dotProduct_le_supportFun hKne hKc (intVec c) hxK).trans_eq hk
    have hdot_x : intVec (a + (i : ℤ) • c) ⬝ᵥ x = intVec a ⬝ᵥ x + (i : ℝ) * (intVec c ⬝ᵥ x) := by
      simp [dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    have hdiff_le : intVec a ⬝ᵥ (x - y) ≤ (lInfNormInt a : ℝ) * ε₂ := by
      calc
        intVec a ⬝ᵥ (x - y) ≤ |intVec a ⬝ᵥ (x - y)| := le_abs_self _
        _ ≤ lInfNorm (intVec a) * l1Norm (x - y) := abs_dotProduct_le_lInfNorm_mul_l1Norm _ _
        _ = (lInfNormInt a : ℝ) * l1Norm (x - y) := by rw [lInfNorm_intVec]
        _ ≤ (lInfNormInt a : ℝ) * ε₂ := mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _)
    have hmul_ε₂ : (lInfNormInt a : ℝ) * ε₂ = ε₁ / 2 := by
      dsimp only [ε₂]
      field_simp [ha_norm_pos.ne']
    have hbi_lt : bSeq i < (⌊b⌋ + 1 : ℤ) := by
      have h1 : bSeq i ≤ intVec a ⬝ᵥ x := by
        dsimp only [bSeq]
        rw [← hxeq, hdot_x]
        nlinarith [hi_pos.le]
      have h2 : intVec a ⬝ᵥ x = intVec a ⬝ᵥ (x - y) + intVec a ⬝ᵥ y := by
        simp [dotProduct, sub_eq_add_neg, mul_add, Finset.sum_add_distrib]
      have h3 : intVec a ⬝ᵥ x ≤ ε₁ / 2 + b := by linarith
      have hlt_b : b < (⌊b⌋ + 1 : ℤ) := by exact_mod_cast Int.lt_floor_add_one b
      dsimp only [ε₁] at h3
      push_cast at hlt_b h3 ⊢
      linarith
    exact Int.floor_eq_iff.mpr ⟨le_trans (Int.floor_le b) (hb_le i), by exact_mod_cast hbi_lt⟩

/-! ### Lemma 30: Lifting Sequences of CG Cuts -/

private theorem cgCutList_lift_seq_aux {n : ℕ} (c : Fin n → ℤ) (k : ℤ)
    (L : List (Fin n → ℤ)) :
    ∀ {K F : Set (Fin n → ℝ)},
      IsCompact K →
      K ∩ hyperplane (intVec c) (k : ℝ) = F →
      (∀ x ∈ K, intVec c ⬝ᵥ x ≤ (k : ℝ)) →
      ∃ ns : List ℕ, ns.length = L.length ∧
        cgCutList K (List.zipWith (fun a (m : ℕ) ↦ a + (m : ℤ) • c) L ns) ∩
            hyperplane (intVec c) (k : ℝ) =
          cgCutList F L := by
  induction L with
  | nil =>
    intro K F _ hKF _
    exact ⟨[], rfl, by simpa using hKF⟩
  | cons a rest ih =>
    intro K F hKc hKF hK_le
    by_cases hFne : F.Nonempty
    · have hKne : K.Nonempty := by
        obtain ⟨y, hyF⟩ := hFne
        rw [← hKF] at hyF
        exact ⟨y, hyF.1⟩
      have hsup_c : supportFun K (intVec c) = (k : ℝ) := by
        apply le_antisymm
        · exact supportFun_le_of_forall_le hKne hK_le
        · obtain ⟨y, hyF⟩ := hFne
          rw [← hKF] at hyF
          calc
            (k : ℝ) = intVec c ⬝ᵥ y := hyF.2.symm
            _ ≤ supportFun K (intVec c) := dotProduct_le_supportFun hKne hKc (intVec c) hyF.1
      have hHyp_eq : supportingHyperplane K (intVec c) = hyperplane (intVec c) (k : ℝ) := by
        rw [supportingHyperplane_def, hsup_c]
      have hFace_eq : maximizingFace K (intVec c) = F := by
        rw [maximizingFace_def, hHyp_eq, hKF]
      obtain ⟨m, hm⟩ := cgHalfspace_lift_single hKne hKc c ⟨k, hsup_c⟩ a
      have hm_eq := hm m le_rfl
      rw [hFace_eq, hHyp_eq] at hm_eq
      set K' : Set (Fin n → ℝ) := cgCut K (a + (m : ℤ) • c)
      set F' : Set (Fin n → ℝ) := cgCut F a
      have hK'c : IsCompact K' := isCompact_cgCut hKc _
      have hK'F' : K' ∩ hyperplane (intVec c) (k : ℝ) = F' := by
        calc
          K' ∩ hyperplane (intVec c) (k : ℝ)
              = K ∩ (cgHalfspace K (a + (m : ℤ) • c) ∩ hyperplane (intVec c) (k : ℝ)) := by
            simp only [K', cgCut_def, Set.inter_assoc]
          _ = K ∩ (cgHalfspace F a ∩ hyperplane (intVec c) (k : ℝ)) := by rw [hm_eq]
          _ = (K ∩ hyperplane (intVec c) (k : ℝ)) ∩ cgHalfspace F a := by
            ext x; simp only [Set.mem_inter_iff]; tauto
          _ = F' := by rw [hKF, ← cgCut_def]
      have hK'_le : ∀ x ∈ K', intVec c ⬝ᵥ x ≤ (k : ℝ) :=
        fun x hx ↦ hK_le x (cgCut_subset K _ hx)
      obtain ⟨ns', hlen, hrec⟩ := ih hK'c hK'F' hK'_le
      refine ⟨m :: ns', by simp [hlen], ?_⟩
      simpa [List.zipWith_cons_cons, cgCutList_cons, K', F'] using hrec
    · have hF_empty : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hFne
      refine ⟨List.replicate (a :: rest).length 0, List.length_replicate, ?_⟩
      rw [hF_empty, cgCutList_empty]
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hxK : x ∈ K := cgCutList_subset K _ hx.1
      have hx_mem : x ∈ K ∩ hyperplane (intVec c) (k : ℝ) := ⟨hxK, hx.2⟩
      rw [hKF, hF_empty] at hx_mem
      exact hx_mem

/-- **Lemma 30**: A sequence of CG cuts on a rational maximizing face `F = F_K(c)` can be lifted
to a sequence of CG cuts on `K` of the same length agreeing on `H_K^=(c)`. -/
theorem cgCutList_lift_seq {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKc : IsCompact K) (c : Fin n → ℤ)
    (hcInt : ∃ k : ℤ, supportFun K (intVec c) = (k : ℝ))
    (L : List (Fin n → ℤ)) :
    ∃ ns : List ℕ, ns.length = L.length ∧
      cgCutList K (List.zipWith (fun a (m : ℕ) ↦ a + (m : ℤ) • c) L ns) ∩
          supportingHyperplane K (intVec c) =
        cgCutList (maximizingFace K (intVec c)) L := by
  obtain ⟨k, hk⟩ := hcInt
  have hHyp : supportingHyperplane K (intVec c) = hyperplane (intVec c) (k : ℝ) := by
    rw [supportingHyperplane_def, hk]
  have hKF : K ∩ hyperplane (intVec c) (k : ℝ) = maximizingFace K (intVec c) := by
    rw [← hHyp, maximizingFace_def]
  have hle : ∀ x ∈ K, intVec c ⬝ᵥ x ≤ (k : ℝ) :=
    fun x hx ↦ (dotProduct_le_supportFun hKne hKc (intVec c) hx).trans_eq hk
  simpa [hHyp] using cgCutList_lift_seq_aux c k L hKc hKF hle

/-! ### Theorem 4 & Claim 31: Simulating Enumerative Branching Proofs by CG Cuts -/

theorem IsEnumerativeBranchingProof.mono {n : ℕ} :
    ∀ {T : EnumerativeBranchingTree n} {K₁ K₂ : Set (Fin n → ℝ)},
      K₁ ⊆ K₂ → IsEnumerativeBranchingProof T K₂ → IsEnumerativeBranchingProof T K₁
  | .leaf, _, _, hsub, hT => Set.Subset.antisymm (hsub.trans hT.subset) (Set.empty_subset _)
  | .node a l u children, _, _, hsub, hT => by
    rw [isEnumerativeBranchingProof_node] at hT ⊢
    refine ⟨fun x hx ↦ hT.1 x (hsub hx), fun b hb ↦ ?_⟩
    exact IsEnumerativeBranchingProof.mono
      (Set.inter_subset_inter_left (hyperplane (intVec a) (b : ℝ)) hsub)
      (hT.2 b hb)

private theorem enumNodeCount_leaf {n : ℕ} :
    (EnumerativeBranchingTree.leaf : EnumerativeBranchingTree n).nodeCount = 1 := rfl

private theorem enumNodeCount_node {n : ℕ} (a : Fin n → ℤ) (l u : ℚ)
    (children : ∀ b ∈ Finset.Icc ⌈l⌉ ⌊u⌋, EnumerativeBranchingTree n) :
    (EnumerativeBranchingTree.node a l u children).nodeCount =
      1 + ∑ b : Finset.Icc ⌈l⌉ ⌊u⌋, (children b.1 b.2).nodeCount := rfl

private theorem one_le_enumNodeCount {n : ℕ} (T : EnumerativeBranchingTree n) :
    1 ≤ T.nodeCount := by
  cases T with
  | leaf => rw [enumNodeCount_leaf]
  | node => rw [enumNodeCount_node]; omega

private theorem enumBranching_to_cgCutList_aux {n : ℕ} :
    ∀ (N : ℕ) (T : EnumerativeBranchingTree n),
      T.nodeCount ≤ N →
      ∀ {K : Set (Fin n → ℝ)}, IsCompact K → Convex ℝ K →
        IsEnumerativeBranchingProof T K →
        ∃ L : List (Fin n → ℤ), cgCutList K L = ∅ ∧ L.length ≤ 2 * T.nodeCount - 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro T hTN K hKc hKconv hT
    cases T with
    | leaf =>
      rw [isEnumerativeBranchingProof_leaf] at hT
      exact ⟨[], by simp [hT], by rw [enumNodeCount_leaf]; simp⟩
    | node a l u children =>
      rw [isEnumerativeBranchingProof_node] at hT
      rcases hT with ⟨hbounds, hchildren⟩
      by_cases hKne : K.Nonempty
      · set K₁ : Set (Fin n → ℝ) := cgCut K a
        have hK₁c : IsCompact K₁ := isCompact_cgCut hKc a
        have hK₁conv : Convex ℝ K₁ := convex_cgCut hKconv a
        by_cases hK₁ne : K₁.Nonempty
        · have hsup₁ : supportFun K₁ (intVec a) = (⌊supportFun K (intVec a)⌋ : ℝ) :=
            supportFun_cgCut_of_nonempty hKc hKconv hK₁ne
          have hloop : ∀ (m : ℕ) (C : Set (Fin n → ℝ)) (b : ℤ),
              C ⊆ K → IsCompact C → Convex ℝ C → C.Nonempty →
              supportFun C (intVec a) = (b : ℝ) →
              (b - ⌈l⌉ + 1).toNat ≤ m →
              ∃ L : List (Fin n → ℤ), cgCutList C L = ∅ ∧
                L.length ≤ 2 * ∑ x ∈ (Finset.univ : Finset (Finset.Icc ⌈l⌉ ⌊u⌋)).filter
                  (fun x ↦ x.1 ≤ b), (children x.1 x.2).nodeCount := by
            intro m
            induction m with
            | zero =>
              intro C b hCK hCc _ hCne hCb hm
              obtain ⟨x, hxC, hxb⟩ := exists_mem_dotProduct_eq_supportFun hCne hCc (intVec a)
              have hxb' : (l : ℝ) ≤ (b : ℝ) := by
                have := (hbounds x (hCK hxC)).1
                linarith [hxb.trans hCb]
              have hlb : ⌈l⌉ ≤ b := Int.ceil_le.mpr (by exact_mod_cast hxb')
              omega
            | succ m ihm =>
              intro C b hCK hCc hCconv hCne hCb hm
              obtain ⟨x, hxC, hxb⟩ := exists_mem_dotProduct_eq_supportFun hCne hCc (intVec a)
              have hxb_bounds := hbounds x (hCK hxC)
              rw [hxb, hCb] at hxb_bounds
              have hlb : ⌈l⌉ ≤ b := Int.ceil_le.mpr (by exact_mod_cast hxb_bounds.1)
              have hbu : b ≤ ⌊u⌋ := Int.le_floor.mpr (by exact_mod_cast hxb_bounds.2)
              have hb_mem : b ∈ Finset.Icc ⌈l⌉ ⌊u⌋ := Finset.mem_Icc.mpr ⟨hlb, hbu⟩
              let childT := children b hb_mem
              have hchild_lt : childT.nodeCount < N := by
                have hle_sum : childT.nodeCount ≤
                    ∑ x : Finset.Icc ⌈l⌉ ⌊u⌋, (children x.1 x.2).nodeCount :=
                  Finset.single_le_sum
                    (f := fun x : Finset.Icc ⌈l⌉ ⌊u⌋ ↦ (children x.1 x.2).nodeCount)
                    (fun _ _ ↦ Nat.zero_le _)
                    (Finset.mem_univ (⟨b, hb_mem⟩ : Finset.Icc ⌈l⌉ ⌊u⌋))
                have hlt_node : childT.nodeCount <
                    (EnumerativeBranchingTree.node a l u children).nodeCount := by
                  rw [enumNodeCount_node]; omega
                exact lt_of_lt_of_le hlt_node hTN
              set F : Set (Fin n → ℝ) := maximizingFace C (intVec a)
              have hFc : IsCompact F := isCompact_maximizingFace hCc (intVec a)
              have hFconv : Convex ℝ F := convex_maximizingFace hCconv (intVec a)
              have hF_sub : F ⊆ K ∩ hyperplane (intVec a) (b : ℝ) := by
                intro y hy
                rw [mem_maximizingFace_iff, hCb] at hy
                exact ⟨hCK hy.1, hy.2⟩
              have hchild_proof : IsEnumerativeBranchingProof childT F :=
                IsEnumerativeBranchingProof.mono hF_sub (hchildren b hb_mem)
              obtain ⟨N', hN'_empty, hN'_len⟩ :=
                ihN childT.nodeCount hchild_lt childT le_rfl hFc hFconv hchild_proof
              obtain ⟨ns, hns_len, hns_eq⟩ := cgCutList_lift_seq hCne hCc a ⟨b, hCb⟩ N'
              set Ncut : List (Fin n → ℤ) :=
                List.zipWith (fun v (m : ℕ) ↦ v + (m : ℤ) • a) N' ns
              have hNcut_len : Ncut.length ≤ 2 * childT.nodeCount - 1 := by
                simp only [Ncut, List.length_zipWith, hns_len, min_self]
                exact hN'_len
              set C' : Set (Fin n → ℝ) := cgCutList C Ncut
              have hC'c : IsCompact C' := isCompact_cgCutList hCc Ncut
              have hC'conv : Convex ℝ C' := convex_cgCutList hCconv Ncut
              have hC'C : C' ⊆ C := cgCutList_subset C Ncut
              have hC'_inter : C' ∩ hyperplane (intVec a) (b : ℝ) = ∅ := by
                have hHyp : supportingHyperplane C (intVec a) = hyperplane (intVec a) (b : ℝ) := by
                  rw [supportingHyperplane_def, hCb]
                rw [← hHyp]
                calc
                  C' ∩ supportingHyperplane C (intVec a) = cgCutList F N' := hns_eq
                  _ = ∅ := hN'_empty
              set C'' : Set (Fin n → ℝ) := cgCut C' a
              have hC''c : IsCompact C'' := isCompact_cgCut hC'c a
              have hC''conv : Convex ℝ C'' := convex_cgCut hC'conv a
              have hC''K : C'' ⊆ K := ((cgCut_subset C' a).trans hC'C).trans hCK
              have hchild_pos : 1 ≤ childT.nodeCount := one_le_enumNodeCount childT
              have hstep_len : (Ncut ++ [a]).length ≤ 2 * childT.nodeCount := by
                simp only [List.length_append, List.length_singleton]
                omega
              by_cases hC''ne : C''.Nonempty
              · have hC'ne : C'.Nonempty := hC''ne.mono (cgCut_subset C' a)
                have hsup'' : supportFun C'' (intVec a) = (⌊supportFun C' (intVec a)⌋ : ℝ) :=
                  supportFun_cgCut_of_nonempty hC'c hC'conv hC''ne
                set b' : ℤ := ⌊supportFun C' (intVec a)⌋
                have hb'_lt : b' < b := by
                  rw [Int.floor_lt]
                  obtain ⟨z, hzC', hzeq⟩ :=
                    exists_mem_dotProduct_eq_supportFun hC'ne hC'c (intVec a)
                  have hz_le : intVec a ⬝ᵥ z ≤ (b : ℝ) :=
                    (dotProduct_le_supportFun hCne hCc (intVec a) (hC'C hzC')).trans_eq hCb
                  have hz_ne : intVec a ⬝ᵥ z ≠ (b : ℝ) := by
                    intro heq
                    have hmem : z ∈ C' ∩ hyperplane (intVec a) (b : ℝ) := ⟨hzC', heq⟩
                    rw [hC'_inter] at hmem
                    exact hmem
                  rw [← hzeq]
                  exact lt_of_le_of_ne hz_le hz_ne
                have hm' : (b' - ⌈l⌉ + 1).toNat ≤ m := by omega
                obtain ⟨Lrest, hLrest_empty, hLrest_len⟩ :=
                  ihm C'' b' hC''K hC''c hC''conv hC''ne hsup'' hm'
                refine ⟨(Ncut ++ [a]) ++ Lrest, ?_, ?_⟩
                · rw [cgCutList_append, cgCutList_append, cgCutList_cons, cgCutList_nil]
                  exact hLrest_empty
                · have hnotmem : ⟨b, hb_mem⟩ ∉
                      (Finset.univ : Finset (Finset.Icc ⌈l⌉ ⌊u⌋)).filter (fun x ↦ x.1 ≤ b') := by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    omega
                  have hsub_fin :
                      insert ⟨b, hb_mem⟩
                        ((Finset.univ : Finset (Finset.Icc ⌈l⌉ ⌊u⌋)).filter (fun x ↦ x.1 ≤ b')) ⊆
                      (Finset.univ : Finset (Finset.Icc ⌈l⌉ ⌊u⌋)).filter (fun x ↦ x.1 ≤ b) := by
                    intro x hx
                    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                      true_and] at hx ⊢
                    rcases hx with rfl | hx
                    · exact le_rfl
                    · omega
                  have hsum_le : childT.nodeCount +
                      ∑ x ∈ (Finset.univ : Finset (Finset.Icc ⌈l⌉ ⌊u⌋)).filter (fun x ↦ x.1 ≤ b'),
                        (children x.1 x.2).nodeCount ≤
                      ∑ x ∈ (Finset.univ : Finset (Finset.Icc ⌈l⌉ ⌊u⌋)).filter (fun x ↦ x.1 ≤ b),
                        (children x.1 x.2).nodeCount := by
                    calc
                      childT.nodeCount +
                          ∑ x ∈ (Finset.univ : Finset (Finset.Icc ⌈l⌉ ⌊u⌋)).filter
                            (fun x ↦ x.1 ≤ b'), (children x.1 x.2).nodeCount
                          = ∑ x ∈ insert ⟨b, hb_mem⟩
                              ((Finset.univ : Finset (Finset.Icc ⌈l⌉ ⌊u⌋)).filter
                                (fun x ↦ x.1 ≤ b')), (children x.1 x.2).nodeCount := by
                            rw [Finset.sum_insert hnotmem]
                      _ ≤ ∑ x ∈ (Finset.univ : Finset (Finset.Icc ⌈l⌉ ⌊u⌋)).filter
                            (fun x ↦ x.1 ≤ b), (children x.1 x.2).nodeCount :=
                            Finset.sum_le_sum_of_subset hsub_fin
                  rw [List.length_append]
                  omega
              · have hC''_empty : C'' = ∅ := Set.not_nonempty_iff_eq_empty.mp hC''ne
                refine ⟨Ncut ++ [a], ?_, ?_⟩
                · rw [cgCutList_append, cgCutList_cons, cgCutList_nil]
                  exact hC''_empty
                · have hmem : (⟨b, hb_mem⟩ : Finset.Icc ⌈l⌉ ⌊u⌋) ∈
                      (Finset.univ : Finset (Finset.Icc ⌈l⌉ ⌊u⌋)).filter (fun x ↦ x.1 ≤ b) := by
                    simp
                  have hsingle : childT.nodeCount ≤
                      ∑ x ∈ (Finset.univ : Finset (Finset.Icc ⌈l⌉ ⌊u⌋)).filter (fun x ↦ x.1 ≤ b),
                        (children x.1 x.2).nodeCount :=
                    Finset.single_le_sum
                      (f := fun x : Finset.Icc ⌈l⌉ ⌊u⌋ ↦ (children x.1 x.2).nodeCount)
                      (fun _ _ ↦ Nat.zero_le _) hmem
                  omega
          set b₀ : ℤ := ⌊supportFun K (intVec a)⌋
          obtain ⟨L₁, hL₁_empty, hL₁_len⟩ := hloop (b₀ - ⌈l⌉ + 1).toNat K₁ b₀
            (cgCut_subset K a) hK₁c hK₁conv hK₁ne hsup₁ le_rfl
          have hsum_full :
              ∑ x ∈ (Finset.univ : Finset (Finset.Icc ⌈l⌉ ⌊u⌋)).filter (fun x ↦ x.1 ≤ b₀),
                (children x.1 x.2).nodeCount ≤
              ∑ x : Finset.Icc ⌈l⌉ ⌊u⌋, (children x.1 x.2).nodeCount :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          refine ⟨a :: L₁, ?_, ?_⟩
          · rw [cgCutList_cons]
            exact hL₁_empty
          · simp only [List.length_cons]
            rw [enumNodeCount_node]
            omega
        · have hK₁_empty : K₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hK₁ne
          have hpos := one_le_enumNodeCount (EnumerativeBranchingTree.node a l u children)
          refine ⟨[a], ?_, ?_⟩
          · simp only [cgCutList_cons, cgCutList_nil]
            exact hK₁_empty
          · simp only [List.length_singleton]
            omega
      · have hK_empty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
        exact ⟨[], by simp [hK_empty], by simp⟩

/-- **Theorem 4 & Claim 31**: Every valid enumerative branching proof `T` of integer infeasibility
for a compact convex set `K ⊆ ℝⁿ` can be converted into a sequence `L` of CG cuts with
`CG(K, L) = ∅` and `|L| ≤ 2 |T| - 1`. -/
theorem enumBranching_to_cgCutList {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {T : EnumerativeBranchingTree n} (hT : IsEnumerativeBranchingProof T K) :
    ∃ L : List (Fin n → ℤ), cgCutList K L = ∅ ∧ L.length ≤ 2 * T.nodeCount - 1 :=
  enumBranching_to_cgCutList_aux T.nodeCount T le_rfl hKc hKconv hT

end

end Papers.lipics_ccc_2020_34
