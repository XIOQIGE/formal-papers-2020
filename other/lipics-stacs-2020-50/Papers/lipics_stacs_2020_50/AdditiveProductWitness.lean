module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.AdditiveProductSpectrum

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Witness Vectors and Spectral Endpoints for Infinite Additive Products (Section E.2)

Formalizes Section E.2 of Mohanty–O'Donnell–Paredes (STACS 2020):

* `treeBall`, `truncatedWitnessFn`, `truncatedWitnessVec` (**Eq. (11)**): radius-`L` unit vectors
  `g_L` with exact closed-form Rayleigh quotient
  `Re ⟪g_L, A_X g_L⟫ = (c L / (c L + c - 1)) · (λ₁ + λ₂ + s · r_X)`.
* `exists_spectrum_treeAdjOp_ge`, `exists_spectrum_treeAdjOp_le` (**Lemma 53**).
* `add_rX_mem_spectrum_treeAdjOp`, `sub_rX_mem_spectrum_treeAdjOp` (**Theorem 47(2)**).
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators ComplexInnerProductSpace

/-! ### Truncated witness vectors (Eq. (11)), Lemma 53, and Theorem 47(2) -/

/-- Closed ball `B(root, L)` of radius `L` in `TreeVertex r c i₀`. -/
def treeBall (r c : ℕ) (i₀ : Fin r) (L : ℕ) : Finset (TreeVertex r c i₀) :=
  (Finset.range (L + 1)).biUnion (treeSphere r c i₀)

theorem mem_treeBall_iff {r c : ℕ} {i₀ : Fin r} {L : ℕ} {v : TreeVertex r c i₀} :
    v ∈ treeBall r c i₀ L ↔ v.depth ≤ L := by
  simp only [treeBall, Finset.mem_biUnion, Finset.mem_range, mem_treeSphere_iff]
  constructor
  · rintro ⟨t, ht, hv⟩; omega
  · intro hv; exact ⟨v.depth, by omega, rfl⟩

theorem sum_treeBall {r c : ℕ} {i₀ : Fin r} (L : ℕ) (F : TreeVertex r c i₀ → ℝ) :
    ∑ v ∈ treeBall r c i₀ L, F v =
      ∑ t ∈ Finset.range (L + 1), ∑ v ∈ treeSphere r c i₀ t, F v := by
  refine Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦ ?_
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_treeSphere_iff] at hv₁ hv₂
  exact hne (hv₁.symm.trans hv₂)

/-- Unnormalized radius-`L` witness function on `TreeVertex r c i₀` with sign `s ∈ {-1, 1}`:
`f_L(u) = (s / √α_gr)^{d(root, u)} · ∏_{e ∈ P_{root, u}} (A_X)_e` for `d(root, u) ≤ L`, else `0`. -/
noncomputable def truncatedWitnessFn {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (i₀ : Fin r) (lam₁ lam₂ s : ℝ) (L : ℕ) (u : TreeVertex r c i₀) : ℝ :=
  if u.depth ≤ L then
    (s / Real.sqrt (alphaGr lam₁ lam₂ c)) ^ u.depth * treePathWeight A u
  else 0

theorem truncatedWitnessFn_eq {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (i₀ : Fin r) (lam₁ lam₂ s : ℝ) (L : ℕ) (u : TreeVertex r c i₀) :
    truncatedWitnessFn A i₀ lam₁ lam₂ s L u =
      if u.depth ≤ L then
        (s / Real.sqrt (alphaGr lam₁ lam₂ c)) ^ u.depth * treePathWeight A u
      else 0 := by
  unfold truncatedWitnessFn; rfl

/-- Squared `ℓ²`-norm `1 + c L / (c - 1)` of `truncatedWitnessFn` when `s² = 1`. -/
noncomputable def truncatedWitnessNormSq (c L : ℕ) : ℝ :=
  1 + (c : ℝ) * (L : ℝ) / ((c : ℝ) - 1)

theorem truncatedWitnessNormSq_eq (c L : ℕ) :
    truncatedWitnessNormSq c L = 1 + (c : ℝ) * (L : ℝ) / ((c : ℝ) - 1) := by
  unfold truncatedWitnessNormSq; rfl

theorem sum_sq_truncatedWitnessFn {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ s : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hc : 2 ≤ c) (hs : s ^ 2 = 1) (L : ℕ) :
    ∑ u ∈ treeBall r c i₀ L, (truncatedWitnessFn A i₀ lam₁ lam₂ s L u) ^ 2 =
      truncatedWitnessNormSq c L := by
  have hα_pos : 0 < alphaGr lam₁ lam₂ c := by
    rw [alphaGr_eq]
    have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    exact mul_pos hc1 (hA ⟨0, by omega⟩).neg_mul_pos
  have hc1_ne : ((c : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  rw [sum_treeBall, Finset.sum_range_succ']
  have h0 : ∑ u ∈ treeSphere r c i₀ 0, (truncatedWitnessFn A i₀ lam₁ lam₂ s L u) ^ 2 = 1 := by
    simp [treeSphere_zero, truncatedWitnessFn]
  have hpos : ∀ t ∈ Finset.range L,
      ∑ u ∈ treeSphere r c i₀ (t + 1), (truncatedWitnessFn A i₀ lam₁ lam₂ s L u) ^ 2 =
        (c : ℝ) / ((c : ℝ) - 1) := by
    intro t ht
    have htL : t + 1 ≤ L := Finset.mem_range.mp ht
    have hterm : ∀ u ∈ treeSphere r c i₀ (t + 1),
        (truncatedWitnessFn A i₀ lam₁ lam₂ s L u) ^ 2 =
          (alphaGr lam₁ lam₂ c)⁻¹ ^ (t + 1) * (treePathWeight A u) ^ 2 := by
      intro u hu
      have hd : u.depth = t + 1 := (mem_treeSphere_iff _ _).mp hu
      simp only [truncatedWitnessFn, hd, htL, ↓reduceIte, mul_pow]
      congr 1
      rw [← pow_mul, mul_comm (t + 1) 2, pow_mul, div_pow, hs, Real.sq_sqrt hα_pos.le, one_div]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_treePathWeight_sq_sphere hA (Nat.succ_pos t)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hα_eq : alphaGr lam₁ lam₂ c = ((c : ℝ) - 1) * (-(lam₁ * lam₂)) := alphaGr_eq _ _ _
    rw [hα_eq, inv_pow, mul_pow]
    have hneg_ne : (-(lam₁ * lam₂)) ≠ 0 := (hA ⟨0, by omega⟩).neg_mul_pos.ne'
    have hpow_ne : (-(lam₁ * lam₂)) ^ (t + 1) ≠ 0 := pow_ne_zero _ hneg_ne
    have hc_pow_ne : ((c : ℝ) - 1) ^ t ≠ 0 := pow_ne_zero _ hc1_ne
    rw [pow_succ ((c : ℝ) - 1) t]
    field_simp [hc1_ne, hpow_ne, hc_pow_ne]
  rw [h0, Finset.sum_congr rfl hpos, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    truncatedWitnessNormSq]
  ring

/-- Exact closed-form quadratic form of the truncated radius-`L` witness function on `X`:
`∑_{u ∈ B(root, L)} f_L(u) (A_X f_L)(u) = (c L / (c - 1)) · (λ₁ + λ₂ + s · r_X)`. -/
theorem sum_quad_truncatedWitnessFn {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ s : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hc : 2 ≤ c) (hs : s ^ 2 = 1)
    {L : ℕ} (hL : 1 ≤ L) :
    ∑ u ∈ treeBall r c i₀ L,
        truncatedWitnessFn A i₀ lam₁ lam₂ s L u *
          (∑ j : Fin c, ∑ i' : Fin r,
            A j u.varType i' * truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i')) =
      ((c : ℝ) * (L : ℝ) / ((c : ℝ) - 1)) * (lam₁ + lam₂ + s * rX lam₁ lam₂ c) := by
  have hα_pos : 0 < alphaGr lam₁ lam₂ c := by
    rw [alphaGr_eq]
    have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    exact mul_pos hc1 (hA ⟨0, by omega⟩).neg_mul_pos
  have hsα_pos : 0 < Real.sqrt (alphaGr lam₁ lam₂ c) := Real.sqrt_pos.mpr hα_pos
  have hs_ne : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hc1_ne : ((c : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  let ρ : ℝ := s / Real.sqrt (alphaGr lam₁ lam₂ c)
  have hρ_ne : ρ ≠ 0 := div_ne_zero hs_ne hsα_pos.ne'
  have hρ_inv : ρ⁻¹ = s * Real.sqrt (alphaGr lam₁ lam₂ c) := by
    dsimp [ρ]; rw [inv_div]
    have hs_inv : s⁻¹ = s := by
      have h1 : s * s = 1 := by simpa [sq] using hs
      exact inv_eq_of_mul_eq_one_right h1
    rw [div_eq_mul_inv, hs_inv, mul_comm]
  have hρ_alpha : ρ * alphaGr lam₁ lam₂ c = s * Real.sqrt (alphaGr lam₁ lam₂ c) := by
    have hsq := Real.sq_sqrt hα_pos.le
    dsimp [ρ]
    field_simp [hsα_pos.ne']
    rw [hsq]
  -- Sphere `t` norm-square for `1 ≤ t ≤ L`:
  have hsphere_sq : ∀ t : ℕ, 1 ≤ t → t ≤ L →
      ∑ u ∈ treeSphere r c i₀ t, (truncatedWitnessFn A i₀ lam₁ lam₂ s L u) ^ 2 =
        (c : ℝ) / ((c : ℝ) - 1) := by
    intro t ht htL
    have hterm : ∀ u ∈ treeSphere r c i₀ t,
        (truncatedWitnessFn A i₀ lam₁ lam₂ s L u) ^ 2 =
          (alphaGr lam₁ lam₂ c)⁻¹ ^ t * (treePathWeight A u) ^ 2 := by
      intro u hu
      have hd : u.depth = t := (mem_treeSphere_iff _ _).mp hu
      simp only [truncatedWitnessFn, hd, htL, ↓reduceIte, mul_pow]
      congr 1
      rw [← pow_mul, mul_comm t 2, pow_mul, div_pow, hs, Real.sq_sqrt hα_pos.le, one_div]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_treePathWeight_sq_sphere hA ht]
    have hα_eq : alphaGr lam₁ lam₂ c = ((c : ℝ) - 1) * (-(lam₁ * lam₂)) := alphaGr_eq _ _ _
    rw [hα_eq, inv_pow, mul_pow]
    have hneg_ne : (-(lam₁ * lam₂)) ≠ 0 := (hA ⟨0, by omega⟩).neg_mul_pos.ne'
    have hpow_ne : (-(lam₁ * lam₂)) ^ t ≠ 0 := pow_ne_zero _ hneg_ne
    have hc_pow_ne : ((c : ℝ) - 1) ^ (t - 1) ≠ 0 := pow_ne_zero _ hc1_ne
    have hpow_c : ((c : ℝ) - 1) ^ t = ((c : ℝ) - 1) ^ (t - 1) * ((c : ℝ) - 1) := by
      have ht1 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht1, pow_succ]
    rw [hpow_c]
    field_simp [hc1_ne, hpow_ne, hc_pow_ne]
  -- Evaluate at `u = root` (sphere `0`):
  have hroot_val :
      ∑ u ∈ treeSphere r c i₀ 0,
        truncatedWitnessFn A i₀ lam₁ lam₂ s L u *
          (∑ j : Fin c, ∑ i' : Fin r,
            A j u.varType i' * truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i')) =
      (c : ℝ) / ((c : ℝ) - 1) * (s * Real.sqrt (alphaGr lam₁ lam₂ c)) := by
    rw [treeSphere_zero, Finset.sum_singleton]
    have hf0 : truncatedWitnessFn A i₀ lam₁ lam₂ s L (TreeVertex.root r c i₀) = 1 := by
      simp [truncatedWitnessFn]
    rw [hf0, one_mul]
    have hj_term : ∀ j : Fin c,
        ∑ i' : Fin r, A j (TreeVertex.root r c i₀).varType i' *
            truncatedWitnessFn A i₀ lam₁ lam₂ s L ((TreeVertex.root r c i₀).moveInAtom j i') =
          ρ * (-(lam₁ * lam₂)) := by
      intro j
      have hterm : ∀ i' : Fin r,
          A j (TreeVertex.root r c i₀).varType i' *
              truncatedWitnessFn A i₀ lam₁ lam₂ s L ((TreeVertex.root r c i₀).moveInAtom j i') =
            ρ * (A j i₀ i') ^ 2 := by
        intro i'
        by_cases hi : i' = i₀
        · subst hi
          simp [(hA j).diag_zero i']
        · have hm : (TreeVertex.root r c i₀).moveInAtom j i' =
              (TreeVertex.root r c i₀).snoc j i' (by simp) (by simpa using hi) :=
            (TreeVertex.root r c i₀).moveInAtom_of_ne_lastGroup j i' (by simp) (by simpa using hi)
          rw [hm]
          simp only [truncatedWitnessFn, TreeVertex.snoc_depth, TreeVertex.root_depth, zero_add,
            hL, ↓reduceIte, pow_one, treePathWeight_snoc, treePathWeight_root, one_mul,
            TreeVertex.root_varType]
          dsimp [ρ]; ring
      rw [Finset.sum_congr rfl (fun i' _ ↦ hterm i'), ← Finset.mul_sum]
      congr 1
      simp_rw [(hA j).apply_symm i₀]
      exact (hA j).sum_sq_eq i₀
    rw [Finset.sum_congr rfl (fun j _ ↦ hj_term j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hα_eq : alphaGr lam₁ lam₂ c = ((c : ℝ) - 1) * (-(lam₁ * lam₂)) := alphaGr_eq _ _ _
    have hstep : (c : ℝ) * (ρ * (-(lam₁ * lam₂))) =
        (c : ℝ) / ((c : ℝ) - 1) * (ρ * alphaGr lam₁ lam₂ c) := by
      rw [hα_eq]; field_simp [hc1_ne]
    rw [hstep, hρ_alpha]
  -- Evaluate at any non-root vertex `u` with `1 ≤ u.depth ≤ L`:
  have hnonroot : ∀ u : TreeVertex r c i₀, 1 ≤ u.depth → u.depth ≤ L →
      truncatedWitnessFn A i₀ lam₁ lam₂ s L u *
        (∑ j : Fin c, ∑ i' : Fin r,
          A j u.varType i' * truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i')) =
      (truncatedWitnessFn A i₀ lam₁ lam₂ s L u) ^ 2 *
        (ρ⁻¹ + lam₁ + lam₂ + if u.depth < L then ρ * alphaGr lam₁ lam₂ c else 0) := by
    intro u hu1 huL
    obtain ⟨j₀, hlg⟩ := u.exists_lastGroup?_of_depth_pos hu1
    obtain ⟨hj_par, hi_par, hu_eq⟩ := u.eq_snoc_parent hlg
    have hpar_depth : u.parent.depth = u.depth - 1 := by
      have := congr_arg TreeVertex.depth hu_eq
      simp only [TreeVertex.snoc_depth] at this
      omega
    have hfu_eq : truncatedWitnessFn A i₀ lam₁ lam₂ s L u =
        ρ * A j₀ u.parent.varType u.varType *
          (ρ ^ u.parent.depth * treePathWeight A u.parent) := by
      simp only [truncatedWitnessFn, huL, ↓reduceIte]
      conv_lhs => rw [hu_eq]
      rw [TreeVertex.snoc_depth, treePathWeight_snoc, pow_succ]
      dsimp [ρ]; ring
    -- Split `∑ j : Fin c` into `j = j₀` (parent atom) and `j ≠ j₀` (downward atoms).
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    -- (a) Parent atom `j = j₀`:
    have hpar_atom : ∑ i' : Fin r,
        A j₀ u.varType i' * truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j₀ i') =
        (1 + ρ * (lam₁ + lam₂)) * A j₀ u.parent.varType u.varType *
          (ρ ^ u.parent.depth * treePathWeight A u.parent) := by
      have hterm : ∀ i' : Fin r,
          A j₀ u.varType i' * truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j₀ i') =
          (if i' = u.parent.varType then
            A j₀ u.varType u.parent.varType * (ρ ^ u.parent.depth * treePathWeight A u.parent)
          else
            ρ * (A j₀ u.varType i' * A j₀ i' u.parent.varType) *
              (ρ ^ u.parent.depth * treePathWeight A u.parent)) := by
        intro i'
        by_cases h1 : i' = u.parent.varType
        · subst h1
          have hm : u.moveInAtom j₀ u.parent.varType = u.parent :=
            u.moveInAtom_parent j₀ hlg
          have hparL : u.parent.depth ≤ L := by omega
          simp [hm, truncatedWitnessFn, hparL, ρ]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : i' = u.varType
          · subst h2
            simp [(hA j₀).diag_zero u.varType]
          · have hm : u.moveInAtom j₀ i' = u.parent.snoc j₀ i' hj_par h1 :=
              u.moveInAtom_sibling j₀ i' hlg h2 h1
            have hmd : (u.moveInAtom j₀ i').depth = u.depth := by
              rw [hm, TreeVertex.snoc_depth]; omega
            have hmdL : (u.moveInAtom j₀ i').depth ≤ L := hmd ▸ huL
            simp only [truncatedWitnessFn, hmdL, ↓reduceIte]
            rw [hm, TreeVertex.snoc_depth, treePathWeight_snoc, pow_succ]
            have hsym := congr_fun (congr_fun (hA j₀).isSymm u.parent.varType) i'
            rw [Matrix.transpose_apply] at hsym
            rw [← hsym]
            dsimp [ρ]; ring
      rw [Finset.sum_congr rfl (fun i' _ ↦ hterm i')]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u.parent.varType)]
      simp only [↓reduceIte]
      have herase : ∑ i' ∈ Finset.univ.erase u.parent.varType,
          (if i' = u.parent.varType then
            A j₀ u.varType u.parent.varType * (ρ ^ u.parent.depth * treePathWeight A u.parent)
          else
            ρ * (A j₀ u.varType i' * A j₀ i' u.parent.varType) *
              (ρ ^ u.parent.depth * treePathWeight A u.parent)) =
          ρ * (lam₁ + lam₂) * A j₀ u.varType u.parent.varType *
            (ρ ^ u.parent.depth * treePathWeight A u.parent) := by
        have hcongr : ∀ i' ∈ Finset.univ.erase u.parent.varType,
            (if i' = u.parent.varType then
              A j₀ u.varType u.parent.varType * (ρ ^ u.parent.depth * treePathWeight A u.parent)
            else
              ρ * (A j₀ u.varType i' * A j₀ i' u.parent.varType) *
                (ρ ^ u.parent.depth * treePathWeight A u.parent)) =
            ρ * (ρ ^ u.parent.depth * treePathWeight A u.parent) *
              (A j₀ u.varType i' * A j₀ i' u.parent.varType) := by
          intro i' hi'
          have hne : i' ≠ u.parent.varType := (Finset.mem_erase.mp hi').1
          simp only [hne, ↓reduceIte]; ring
        rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
        have hsum_full : ∑ i' ∈ Finset.univ.erase u.parent.varType,
            A j₀ u.varType i' * A j₀ i' u.parent.varType =
            (lam₁ + lam₂) * A j₀ u.varType u.parent.varType := by
          have hadd := Finset.add_sum_erase Finset.univ
            (fun i' : Fin r ↦ A j₀ u.varType i' * A j₀ i' u.parent.varType)
            (Finset.mem_univ u.parent.varType)
          rw [(hA j₀).diag_zero u.parent.varType, mul_zero, zero_add] at hadd
          rw [hadd]
          exact (hA j₀).sum_mul_eq_of_ne hi_par
        rw [hsum_full]; ring
      rw [herase]
      have hsym := congr_fun (congr_fun (hA j₀).isSymm u.parent.varType) u.varType
      rw [Matrix.transpose_apply] at hsym
      rw [hsym]; ring
    -- (b) Downward atoms `j ≠ j₀`:
    have hdown_atom : ∀ j ∈ Finset.univ.erase j₀,
        ∑ i' : Fin r,
          A j u.varType i' * truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i') =
        if u.depth < L then
          ρ * (-(lam₁ * lam₂)) * truncatedWitnessFn A i₀ lam₁ lam₂ s L u
        else 0 := by
      intro j hj
      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hlg_ne : u.lastGroup? ≠ some j := by rw [hlg]; simp [hj_ne.symm]
      by_cases hlt : u.depth < L
      · simp only [hlt, ↓reduceIte]
        have hterm : ∀ i' : Fin r,
            A j u.varType i' * truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i') =
              ρ * truncatedWitnessFn A i₀ lam₁ lam₂ s L u * (A j u.varType i') ^ 2 := by
          intro i'
          by_cases h2 : i' = u.varType
          · subst h2; simp [(hA j).diag_zero u.varType]
          · have hm : u.moveInAtom j i' = u.snoc j i' hlg_ne h2 :=
              u.moveInAtom_of_ne_lastGroup j i' hlg_ne h2
            have hmdL : (u.moveInAtom j i').depth ≤ L := by rw [hm, TreeVertex.snoc_depth]; omega
            simp only [truncatedWitnessFn, hmdL, huL, ↓reduceIte]
            rw [hm, TreeVertex.snoc_depth, treePathWeight_snoc, pow_succ]
            dsimp [ρ]; ring
        rw [Finset.sum_congr rfl (fun i' _ ↦ hterm i'), ← Finset.mul_sum]
        have hdiag : ∑ i' : Fin r, (A j u.varType i') ^ 2 = -(lam₁ * lam₂) := by
          simp_rw [(hA j).apply_symm u.varType]
          exact (hA j).sum_sq_eq u.varType
        rw [hdiag]; ring
      · simp only [hlt, ↓reduceIte]
        refine Finset.sum_eq_zero fun i' _ ↦ ?_
        by_cases h2 : i' = u.varType
        · subst h2; simp [(hA j).diag_zero u.varType]
        · have hm : u.moveInAtom j i' = u.snoc j i' hlg_ne h2 :=
            u.moveInAtom_of_ne_lastGroup j i' hlg_ne h2
          have hnotL : ¬ (u.moveInAtom j i').depth ≤ L := by
            rw [hm, TreeVertex.snoc_depth]; omega
          simp [truncatedWitnessFn, hnotL]
    rw [hpar_atom, Finset.sum_congr rfl hdown_atom, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add]
    have hpart1 : truncatedWitnessFn A i₀ lam₁ lam₂ s L u *
        ((1 + ρ * (lam₁ + lam₂)) * A j₀ u.parent.varType u.varType *
          (ρ ^ u.parent.depth * treePathWeight A u.parent)) =
        (truncatedWitnessFn A i₀ lam₁ lam₂ s L u) ^ 2 * (ρ⁻¹ + lam₁ + lam₂) := by
      rw [hfu_eq]
      field_simp [hρ_ne]
      ring
    have hc1 : 1 ≤ c := by omega
    have hpart2 : truncatedWitnessFn A i₀ lam₁ lam₂ s L u *
        (((c - 1 : ℕ) : ℝ) *
          if u.depth < L then ρ * (-(lam₁ * lam₂)) * truncatedWitnessFn A i₀ lam₁ lam₂ s L u
          else 0) =
        (truncatedWitnessFn A i₀ lam₁ lam₂ s L u) ^ 2 *
          if u.depth < L then ρ * alphaGr lam₁ lam₂ c else 0 := by
      rw [Nat.cast_sub hc1, Nat.cast_one, alphaGr_eq]
      split_ifs <;> ring
    rw [hpart1, hpart2]; ring
  -- Now sum over all spheres `t = 0, 1, ..., L`.
  rw [sum_treeBall, Finset.sum_range_succ', hroot_val]
  have hsplit_last :
      ∑ t ∈ Finset.range L, ∑ u ∈ treeSphere r c i₀ (t + 1),
        truncatedWitnessFn A i₀ lam₁ lam₂ s L u *
          (∑ j : Fin c, ∑ i' : Fin r,
            A j u.varType i' * truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i')) =
      (∑ t ∈ Finset.range (L - 1),
        (c : ℝ) / ((c : ℝ) - 1) * (lam₁ + lam₂ + s * rX lam₁ lam₂ c)) +
      (c : ℝ) / ((c : ℝ) - 1) * (lam₁ + lam₂ + s * Real.sqrt (alphaGr lam₁ lam₂ c)) := by
    have hrange : Finset.range L = Finset.range ((L - 1) + 1) := by congr 1; omega
    rw [hrange, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_lt : t + 1 < L := by have := Finset.mem_range.mp ht; omega
      have hcongr : ∀ u ∈ treeSphere r c i₀ (t + 1),
          truncatedWitnessFn A i₀ lam₁ lam₂ s L u *
            (∑ j : Fin c, ∑ i' : Fin r,
              A j u.varType i' * truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i')) =
          (truncatedWitnessFn A i₀ lam₁ lam₂ s L u) ^ 2 *
            (lam₁ + lam₂ + s * rX lam₁ lam₂ c) := by
        intro u hu
        have hd : u.depth = t + 1 := (mem_treeSphere_iff _ _).mp hu
        have hltL : u.depth < L := by omega
        rw [hnonroot u (by omega) (by omega)]
        simp only [hltL, ↓reduceIte, hρ_inv, hρ_alpha, rX_eq]
        ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
        hsphere_sq (t + 1) (Nat.succ_pos t) ht_lt.le]
    · have hcongr : ∀ u ∈ treeSphere r c i₀ (L - 1 + 1),
          truncatedWitnessFn A i₀ lam₁ lam₂ s L u *
            (∑ j : Fin c, ∑ i' : Fin r,
              A j u.varType i' * truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i')) =
          (truncatedWitnessFn A i₀ lam₁ lam₂ s L u) ^ 2 *
            (lam₁ + lam₂ + s * Real.sqrt (alphaGr lam₁ lam₂ c)) := by
        intro u hu
        have hd : u.depth = L := by have := (mem_treeSphere_iff _ _).mp hu; omega
        have hnotlt : ¬ u.depth < L := by omega
        rw [hnonroot u (by omega) (by omega)]
        simp only [hnotlt, ↓reduceIte, hρ_inv]
        ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
        hsphere_sq (L - 1 + 1) (by omega) (by omega)]
  rw [hsplit_last, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hL, Nat.cast_one,
    rX_eq]
  ring

/-- Normalized radius-`L` unit vector `g_L ∈ ℓ²(V(X), ℂ)` supported on `B(root, L)`. (Eq. (11)) -/
noncomputable def truncatedWitnessVec {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (i₀ : Fin r) (lam₁ lam₂ s : ℝ) (L : ℕ) : TreeL2 r c i₀ :=
  ∑ u ∈ treeBall r c i₀ L,
    lp.single 2 u
      (((truncatedWitnessFn A i₀ lam₁ lam₂ s L u /
          Real.sqrt (truncatedWitnessNormSq c L) : ℝ) : ℂ))

theorem truncatedWitnessVec_apply {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (i₀ : Fin r) (lam₁ lam₂ s : ℝ) (L : ℕ) (u : TreeVertex r c i₀) :
    truncatedWitnessVec A i₀ lam₁ lam₂ s L u =
      ((truncatedWitnessFn A i₀ lam₁ lam₂ s L u /
        Real.sqrt (truncatedWitnessNormSq c L) : ℝ) : ℂ) := by
  classical
  unfold truncatedWitnessVec
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hu : u ∈ treeBall r c i₀ L
  · rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hne; simp [lp.single_apply, hne.symm]
    · intro h; exact absurd hu h
  · rw [Finset.sum_eq_zero fun v hv ↦ by
      have hne : u ≠ v := fun h ↦ hu (h ▸ hv)
      simp [lp.single_apply, hne]]
    have hnot : ¬ u.depth ≤ L := fun h ↦ hu (mem_treeBall_iff.mpr h)
    simp [truncatedWitnessFn, hnot]

theorem norm_truncatedWitnessVec {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ s : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hc : 2 ≤ c) (hs : s ^ 2 = 1) (L : ℕ) :
    ‖truncatedWitnessVec A i₀ lam₁ lam₂ s L‖ = 1 := by
  have hnormsq_pos : 0 < truncatedWitnessNormSq c L := by
    unfold truncatedWitnessNormSq
    have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    positivity
  have hsum := lp.norm_sum_single (E := fun _ : TreeVertex r c i₀ ↦ ℂ) (p := 2) (by norm_num)
    (fun u ↦ ((truncatedWitnessFn A i₀ lam₁ lam₂ s L u /
        Real.sqrt (truncatedWitnessNormSq c L) : ℝ) : ℂ))
    (treeBall r c i₀ L)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hsum
  change ‖truncatedWitnessVec A i₀ lam₁ lam₂ s L‖ ^ 2 = _ at hsum
  have hrhs : ∑ u ∈ treeBall r c i₀ L,
      (truncatedWitnessFn A i₀ lam₁ lam₂ s L u /
        Real.sqrt (truncatedWitnessNormSq c L)) ^ 2 = 1 := by
    simp_rw [div_pow, Real.sq_sqrt hnormsq_pos.le, ← Finset.sum_div,
      sum_sq_truncatedWitnessFn hA hc hs L, div_self hnormsq_pos.ne']
  rw [hrhs] at hsum
  nlinarith [norm_nonneg (truncatedWitnessVec A i₀ lam₁ lam₂ s L)]

/-- **Eq. (11) (exact closed form)**: For every `L ≥ 1` and `s ∈ {-1, 1}`,
`Re ⟪g_L, A_X g_L⟫ = (c L / (c L + c - 1)) · (λ₁ + λ₂ + s · r_X)`. -/
theorem re_inner_truncatedWitnessVec_eq {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ s : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hc : 2 ≤ c) (hs : s ^ 2 = 1)
    {L : ℕ} (hL : 1 ≤ L) :
    (⟪truncatedWitnessVec A i₀ lam₁ lam₂ s L,
        treeAdjOp A i₀ (truncatedWitnessVec A i₀ lam₁ lam₂ s L)⟫).re =
      ((c : ℝ) * (L : ℝ) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) *
        (lam₁ + lam₂ + s * rX lam₁ lam₂ c) := by
  have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  have hnormsq_pos : 0 < truncatedWitnessNormSq c L := by
    unfold truncatedWitnessNormSq; positivity
  have hinner : ⟪truncatedWitnessVec A i₀ lam₁ lam₂ s L,
      treeAdjOp A i₀ (truncatedWitnessVec A i₀ lam₁ lam₂ s L)⟫ =
      ∑ u ∈ treeBall r c i₀ L,
        ⟪(((truncatedWitnessFn A i₀ lam₁ lam₂ s L u /
            Real.sqrt (truncatedWitnessNormSq c L) : ℝ) : ℂ)),
          treeAdjOp A i₀ (truncatedWitnessVec A i₀ lam₁ lam₂ s L) u⟫ := by
    unfold truncatedWitnessVec
    rw [sum_inner]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact lp.inner_single_left u _ _
  rw [hinner, Complex.re_sum]
  have hterm : ∀ u ∈ treeBall r c i₀ L,
      (⟪(((truncatedWitnessFn A i₀ lam₁ lam₂ s L u /
          Real.sqrt (truncatedWitnessNormSq c L) : ℝ) : ℂ)),
        treeAdjOp A i₀ (truncatedWitnessVec A i₀ lam₁ lam₂ s L) u⟫).re =
      (truncatedWitnessNormSq c L)⁻¹ *
        (truncatedWitnessFn A i₀ lam₁ lam₂ s L u *
          (∑ j : Fin c, ∑ i' : Fin r,
            A j u.varType i' * truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i'))) := by
    intro u _
    rw [treeAdjOp_apply]
    simp_rw [truncatedWitnessVec_apply]
    have hcast_sum : ∑ j : Fin c, ∑ i' : Fin r,
        (A j u.varType i' : ℂ) *
          ((truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i') /
            Real.sqrt (truncatedWitnessNormSq c L) : ℝ) : ℂ) =
        ((∑ j : Fin c, ∑ i' : Fin r,
          A j u.varType i' *
            (truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i') /
              Real.sqrt (truncatedWitnessNormSq c L)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast_sum, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hpull : ∑ j : Fin c, ∑ i' : Fin r,
        A j u.varType i' *
          (truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i') /
            Real.sqrt (truncatedWitnessNormSq c L)) =
        (∑ j : Fin c, ∑ i' : Fin r,
          A j u.varType i' * truncatedWitnessFn A i₀ lam₁ lam₂ s L (u.moveInAtom j i')) /
          Real.sqrt (truncatedWitnessNormSq c L) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i' _ ↦ by ring
    rw [hpull]
    have hsq := Real.sq_sqrt hnormsq_pos.le
    field_simp [hnormsq_pos.ne', (Real.sqrt_pos.mpr hnormsq_pos).ne']
    rw [hsq]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_quad_truncatedWitnessFn hA hc hs hL]
  unfold truncatedWitnessNormSq
  have hden_ne : (c : ℝ) * (L : ℝ) + ((c : ℝ) - 1) ≠ 0 := by positivity
  field_simp [hc1_pos.ne', hden_ne]
  ring

/-- **Eq. (11) (upper witness)**: For every `ε > 0`, there exists `L ≥ 1` such that the unit vector
`g_L` supported on `B(root, L)` satisfies `Re ⟪g_L, A_X g_L⟫ ≥ λ₁ + λ₂ + r_X - ε`. -/
theorem exists_truncatedWitnessVec_rayleigh_ge {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hc : 2 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧
      lam₁ + lam₂ + rX lam₁ lam₂ c - ε ≤
        (⟪truncatedWitnessVec A i₀ lam₁ lam₂ 1 L,
            treeAdjOp A i₀ (truncatedWitnessVec A i₀ lam₁ lam₂ 1 L)⟫).re := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  let V : ℝ := lam₁ + lam₂ + rX lam₁ lam₂ c
  obtain ⟨L, hLgt⟩ := exists_nat_gt (((c : ℝ) - 1) * |V| / ((c : ℝ) * ε) + 1)
  have hL1 : 1 ≤ L := by
    have h1 : (1 : ℝ) < (L : ℝ) := by
      have : (0 : ℝ) ≤ ((c : ℝ) - 1) * |V| / ((c : ℝ) * ε) := by positivity
      linarith
    exact_mod_cast h1.le
  refine ⟨L, hL1, ?_⟩
  rw [re_inner_truncatedWitnessVec_eq hA hc (by norm_num) hL1, one_mul]
  have hden_pos : (0 : ℝ) < (c : ℝ) * (L : ℝ) + ((c : ℝ) - 1) := by positivity
  have hdiff : ((c : ℝ) * (L : ℝ) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) * V - V =
      -(((c : ℝ) - 1) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) * V := by
    field_simp [hden_pos.ne']; ring
  have herr : (((c : ℝ) - 1) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) * |V| ≤ ε := by
    have h1 : ((c : ℝ) - 1) * |V| / ((c : ℝ) * ε) < (L : ℝ) := by linarith
    have h2 : ((c : ℝ) - 1) * |V| < (c : ℝ) * (L : ℝ) * ε := by
      have := (div_lt_iff₀ (mul_pos hc_pos hε)).mp h1
      linarith
    have h3 : ((c : ℝ) - 1) * |V| ≤ ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1)) * ε := by
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith [h3]
  have hfrac_nn : (0 : ℝ) ≤ ((c : ℝ) - 1) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1)) := by positivity
  have hlow : -(((c : ℝ) - 1) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) * |V| ≤
      -(((c : ℝ) - 1) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) * V := by
    nlinarith [le_abs_self V]
  linarith

/-- **Eq. (11) (lower witness)**: For every `ε > 0`, there exists `L ≥ 1` such that the unit vector
`g_L` supported on `B(root, L)` satisfies `Re ⟪g_L, A_X g_L⟫ ≤ λ₁ + λ₂ - r_X + ε`. -/
theorem exists_truncatedWitnessVec_rayleigh_le {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hc : 2 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧
      (⟪truncatedWitnessVec A i₀ lam₁ lam₂ (-1) L,
          treeAdjOp A i₀ (truncatedWitnessVec A i₀ lam₁ lam₂ (-1) L)⟫).re ≤
        lam₁ + lam₂ - rX lam₁ lam₂ c + ε := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  let V : ℝ := lam₁ + lam₂ - rX lam₁ lam₂ c
  obtain ⟨L, hLgt⟩ := exists_nat_gt (((c : ℝ) - 1) * |V| / ((c : ℝ) * ε) + 1)
  have hL1 : 1 ≤ L := by
    have h1 : (1 : ℝ) < (L : ℝ) := by
      have : (0 : ℝ) ≤ ((c : ℝ) - 1) * |V| / ((c : ℝ) * ε) := by positivity
      linarith
    exact_mod_cast h1.le
  refine ⟨L, hL1, ?_⟩
  rw [re_inner_truncatedWitnessVec_eq hA hc (by norm_num) hL1]
  have hV_eq : lam₁ + lam₂ + (-1) * rX lam₁ lam₂ c = V := by dsimp [V]; ring
  rw [hV_eq]
  have hden_pos : (0 : ℝ) < (c : ℝ) * (L : ℝ) + ((c : ℝ) - 1) := by positivity
  have hdiff : ((c : ℝ) * (L : ℝ) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) * V - V =
      -(((c : ℝ) - 1) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) * V := by
    field_simp [hden_pos.ne']; ring
  have herr : (((c : ℝ) - 1) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) * |V| ≤ ε := by
    have h1 : ((c : ℝ) - 1) * |V| / ((c : ℝ) * ε) < (L : ℝ) := by linarith
    have h2 : ((c : ℝ) - 1) * |V| < (c : ℝ) * (L : ℝ) * ε := by
      have := (div_lt_iff₀ (mul_pos hc_pos hε)).mp h1
      linarith
    have h3 : ((c : ℝ) - 1) * |V| ≤ ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1)) * ε := by
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith [h3]
  have hfrac_nn : (0 : ℝ) ≤ ((c : ℝ) - 1) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1)) := by positivity
  have hup : -(((c : ℝ) - 1) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) * V ≤
      (((c : ℝ) - 1) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) * |V| := by
    nlinarith [neg_abs_le V]
  linarith

/-- **Lemma 53 (upper part)**: Unconditionally for `c ≥ 2`, there exists
`lamPos ≥ λ₁ + λ₂ + r_X` in `Spec_ℝ(A_X)` (namely `opLambdaMax (treeAdjOp A i₀)`). -/
theorem exists_spectrum_treeAdjOp_ge {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hc : 2 ≤ c) :
    ∃ lamPos ∈ spectrum ℝ (treeAdjOp A i₀), lam₁ + lam₂ + rX lam₁ lam₂ c ≤ lamPos := by
  have hT_sa : IsSelfAdjoint (treeAdjOp A i₀) :=
    isSelfAdjoint_treeAdjOp (fun j ↦ (hA j).isSymm) i₀
  have : Nontrivial (TreeL2 r c i₀) := ⟨⟨lp.single 2 (TreeVertex.root r c i₀) 1, 0, fun h ↦ by
    have := congr_arg (fun f : TreeL2 r c i₀ ↦ f (TreeVertex.root r c i₀)) h
    simp at this⟩⟩
  refine ⟨opLambdaMax (treeAdjOp A i₀), opLambdaMax_mem_spectrum hT_sa, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨L, _, hge⟩ := exists_truncatedWitnessVec_rayleigh_ge (i₀ := i₀) hA hc hε
  have hle := re_inner_le_opLambdaMax_mul_norm_sq hT_sa
    (truncatedWitnessVec A i₀ lam₁ lam₂ 1 L)
  rw [norm_truncatedWitnessVec hA hc (by norm_num) L, one_pow, mul_one] at hle
  linarith

/-- **Lemma 53 (lower part)**: Unconditionally for `c ≥ 2`, there exists
`lamNeg ≤ λ₁ + λ₂ - r_X` in `Spec_ℝ(A_X)` (namely `opLambdaMin (treeAdjOp A i₀)`). -/
theorem exists_spectrum_treeAdjOp_le {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hc : 2 ≤ c) :
    ∃ lamNeg ∈ spectrum ℝ (treeAdjOp A i₀), lamNeg ≤ lam₁ + lam₂ - rX lam₁ lam₂ c := by
  have hT_sa : IsSelfAdjoint (treeAdjOp A i₀) :=
    isSelfAdjoint_treeAdjOp (fun j ↦ (hA j).isSymm) i₀
  have : Nontrivial (TreeL2 r c i₀) := ⟨⟨lp.single 2 (TreeVertex.root r c i₀) 1, 0, fun h ↦ by
    have := congr_arg (fun f : TreeL2 r c i₀ ↦ f (TreeVertex.root r c i₀)) h
    simp at this⟩⟩
  refine ⟨opLambdaMin (treeAdjOp A i₀), opLambdaMin_mem_spectrum hT_sa, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨L, _, hle⟩ := exists_truncatedWitnessVec_rayleigh_le (i₀ := i₀) hA hc hε
  have hge := opLambdaMin_mul_norm_sq_le_re_inner hT_sa
    (truncatedWitnessVec A i₀ lam₁ lam₂ (-1) L)
  rw [norm_truncatedWitnessVec hA hc (by norm_num) L, one_pow, mul_one] at hge
  linarith

/-- **Theorem 47(2) (upper endpoint)**: Under `-λ₂ ≤ (c - 1) λ₁`, `λ₁ + λ₂ + r_X ∈ Spec_ℝ(A_X)`. -/
theorem add_rX_mem_spectrum_treeAdjOp {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hpm : ∀ j, IsPmOneMatrix (A j))
    (hlam : lam₂ < lam₁) (hc : 2 ≤ c) (hmult₂ : -lam₂ ≤ ((c : ℝ) - 1) * lam₁) :
    lam₁ + lam₂ + rX lam₁ lam₂ c ∈ spectrum ℝ (treeAdjOp A i₀) := by
  obtain ⟨lamPos, hmem, hge⟩ := exists_spectrum_treeAdjOp_ge (i₀ := i₀) hA hc
  have hle := spectrum_treeAdjOp_le hA hpm hlam hc i₀ hmult₂ hmem
  have heq : lamPos = lam₁ + lam₂ + rX lam₁ lam₂ c := le_antisymm hle hge
  exact heq ▸ hmem

/-- **Theorem 47(2) (lower endpoint)**: Under `λ₁ ≤ (c - 1)(-λ₂)`, `λ₁ + λ₂ - r_X ∈ Spec_ℝ(A_X)`. -/
theorem sub_rX_mem_spectrum_treeAdjOp {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hpm : ∀ j, IsPmOneMatrix (A j))
    (hlam : lam₂ < lam₁) (hc : 2 ≤ c) (hmult₁ : lam₁ ≤ ((c : ℝ) - 1) * (-lam₂)) :
    lam₁ + lam₂ - rX lam₁ lam₂ c ∈ spectrum ℝ (treeAdjOp A i₀) := by
  obtain ⟨lamNeg, hmem, hle⟩ := exists_spectrum_treeAdjOp_le (i₀ := i₀) hA hc
  have hge := le_spectrum_treeAdjOp hA hpm hlam hc i₀ hmult₁ hmem
  have heq : lamNeg = lam₁ + lam₂ - rX lam₁ lam₂ c := le_antisymm hle hge
  exact heq ▸ hmem

end Papers.lipics_stacs_2020_50
