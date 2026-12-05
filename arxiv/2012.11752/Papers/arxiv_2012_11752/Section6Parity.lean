module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey A. Hogan and Joseph D. Lakey, "Some adjacency-invariant spaces on products of short
cycles", arXiv:2012.11752, https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2012_11752.Section6FourierBlocks

/-!
# Parity Decomposition and Canonical Fourier Reduction on $\mathcal{C}_5^4$

This module develops the coordinate-permutation and reflection symmetry infrastructure used to
prove injectivity of `spectralCutoffOp` ($P = F^{-1} Q F$) on
$\mathrm{range}(\text{spatialCutoffOp})$ ($Q$) in `Section6EvenBlock.lean` and
`Section6Injectivity.lean`:

1. **Permutation and reflection commutation**: `permOp σ` and `reflectOp 5 4 j` commute with both
   `spatialCutoffOp` and `graphFourierOp 5 4`.
2. **16-component parity projection and odd-coordinate sorting**: `parityProj s` decomposes any
   function on $(\mathbb{Z}_5)^4$ into `16` definite-parity components, and `sortOddPerm s`
   permutes all odd coordinates to the front indices `0, …, w - 1`.
3. **Canonical domain reduction**: For definite parity with `w` odd coordinates, vanishing on
   `IsCanon w` forces global vanishing (`eq_zero_of_canon_eq_zero`), and the Fourier transform on
   `IsCanon w` factors into `beta5 ^ w` times the `kProd w` sum over `canonFinset w`
   (`canon_kernel_eq_zero`).

## Main declarations

- `Papers.arxiv_2012_11752.SSL.permOp`, `permOp_apply`, `permOp_mul`, `permOp_one`,
  `pathDist_comp_perm`, `permOp_comm_spatialCutoffOp`, `graphFourierOp_permOp`,
  `reflectOp_comm_spatialCutoffOp`, `graphFourierOp_reflectOp`, `reflectOp_permOp`.
- `Papers.arxiv_2012_11752.SSL.oneDProj`, `parityProj`, `sum_parityProj`,
  `spatialCutoffOp_parityProj`, `graphFourierOp_parityProj`, `reflectOp_parityProj`.
- `Papers.arxiv_2012_11752.SSL.sortOddPerm`, `oddCount`, `oddCount_le_four`,
  `sortOddPerm_spec`.
- `Papers.arxiv_2012_11752.SSL.IsCanon`, `canonFinset`, `mem_canonFinset_iff`,
  `eq_zero_of_canon_eq_zero`, `emb3`, `exists_emb3_of_isCanon`, `canon_kernel_eq_zero`,
  `canon_permOp_eq_zero_iff`.

## Source correspondence

Supports Section 6 (`hl_jfaa_2020.tex`, lines 724–725) of
Hogan–Lakey (`arXiv:2012.11752`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_11752.SSL

open Finset

/-! ### 1. Coordinate Permutations, Reflections, and Fourier Commutation -/

/-- Linear operator permuting coordinates of a vertex function on `(ZMod 5)^4`:
`(permOp σ f)(v) = f(v ∘ σ)`. -/
def permOp (σ : Equiv.Perm (Fin 4)) :
    ((Fin 4 → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin 4 → ZMod 5) → ℂ) where
  toFun f v := f (v ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem permOp_apply (σ : Equiv.Perm (Fin 4)) (f : (Fin 4 → ZMod 5) → ℂ)
    (v : Fin 4 → ZMod 5) : permOp σ f v = f (v ∘ σ) := by rfl

theorem permOp_mul (σ τ : Equiv.Perm (Fin 4)) (f : (Fin 4 → ZMod 5) → ℂ) :
    permOp σ (permOp τ f) = permOp (σ * τ) f := by
  ext v; rfl

theorem permOp_one (f : (Fin 4 → ZMod 5) → ℂ) : permOp 1 f = f := by
  ext v; rfl

theorem pathDist_comp_perm {m N : ℕ} (σ : Equiv.Perm (Fin N)) (v : Fin N → ZMod m) :
    pathDist m N (v ∘ σ) = pathDist m N v := by
  rw [pathDist_def, pathDist_def]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- `permOp σ` commutes with `spatialCutoffOp`. -/
theorem permOp_comm_spatialCutoffOp (σ : Equiv.Perm (Fin 4)) :
    permOp σ ∘ₗ spatialCutoffOp = spatialCutoffOp ∘ₗ permOp σ := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  simp only [LinearMap.comp_apply, permOp_apply, spatialCutoffOp_apply, pathDist_comp_perm]

private lemma dftChar_comp_perm {m N : ℕ} (σ : Equiv.Perm (Fin N)) (k v : Fin N → ZMod m) :
    dftChar m N (k ∘ σ) (v ∘ σ) = dftChar m N k v := by
  rw [dftChar_def, dftChar_def]
  exact congrArg (fun s : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * s / m))
    (Fintype.sum_equiv σ _ _ fun _ ↦ rfl)

/-- `graphFourierOp 5 4` commutes with `permOp σ`. -/
theorem graphFourierOp_permOp (σ : Equiv.Perm (Fin 4)) (f : (Fin 4 → ZMod 5) → ℂ) :
    graphFourierOp 5 4 (permOp σ f) = permOp σ (graphFourierOp 5 4 f) := by
  ext k
  rw [permOp_apply, graphFourierOp_apply, graphFourierOp_apply]
  let e : (Fin 4 → ZMod 5) ≃ (Fin 4 → ZMod 5) :=
    { toFun := fun v ↦ v ∘ σ
      invFun := fun w ↦ w ∘ σ.symm
      left_inv := fun v ↦ funext fun i ↦ by simp
      right_inv := fun w ↦ funext fun i ↦ by simp }
  exact Fintype.sum_equiv e _ _ fun v ↦ by
    simp only [e, Equiv.coe_fn_mk, permOp_apply, ← dftChar_comp_perm σ k v]

/-- `reflectOp 5 4 j` commutes with `spatialCutoffOp`. -/
theorem reflectOp_comm_spatialCutoffOp (j : Fin 4) :
    reflectOp 5 4 j ∘ₗ spatialCutoffOp = spatialCutoffOp ∘ₗ reflectOp 5 4 j := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_apply, spatialCutoffOp_apply, pathDist_coordReflect]

private lemma dftChar_coordReflect_symm (m N : ℕ) [NeZero m] (j : Fin N)
    (k v : Fin N → ZMod m) :
    dftChar m N (coordReflect j k) v = dftChar m N k (coordReflect j v) := by
  rw [dftChar_def, dftChar_def, Complex.exp_eq_exp_iff_exists_int]
  let d : ℤ := ((-k j).val : ℤ) * (v j).val - (k j).val * (-v j).val
  have hd_mod : (d : ZMod m) = 0 := by
    simp only [d, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d m).mp hd_mod
  refine ⟨c, ?_⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hsum :
      (∑ i : Fin N, (((coordReflect j k i).val : ℂ) * (v i).val)) -
        (∑ i : Fin N, ((k i).val : ℂ) * ((coordReflect j v i).val : ℂ)) = (d : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest :
        (∑ i ∈ Finset.univ.erase j, (((coordReflect j k i).val : ℂ) * (v i).val)) =
          ∑ i ∈ Finset.univ.erase j, ((k i).val : ℂ) * ((coordReflect j v i).val : ℂ) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hij := Finset.ne_of_mem_erase hi
        simp [coordReflect_apply_ne hij]
    rw [hrest, coordReflect_apply_same, coordReflect_apply_same]
    simp only [d, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  have hdC : (d : ℂ) = (m : ℂ) * (c : ℂ) := by exact_mod_cast hc
  have hdiff :
      2 * Real.pi * Complex.I *
          (∑ i : Fin N, ((coordReflect j k i).val : ℂ) * (v i).val) / m -
        2 * Real.pi * Complex.I *
          (∑ i : Fin N, ((k i).val : ℂ) * ((coordReflect j v i).val : ℂ)) / m =
        (c : ℂ) * (2 * Real.pi * Complex.I) := by
    calc 2 * Real.pi * Complex.I *
            (∑ i : Fin N, ((coordReflect j k i).val : ℂ) * (v i).val) / m -
          2 * Real.pi * Complex.I *
            (∑ i : Fin N, ((k i).val : ℂ) * ((coordReflect j v i).val : ℂ)) / m
        = 2 * Real.pi * Complex.I *
            ((∑ i : Fin N, ((coordReflect j k i).val : ℂ) * (v i).val) -
             (∑ i : Fin N, ((k i).val : ℂ) * ((coordReflect j v i).val : ℂ))) / m := by
            ring
      _ = 2 * Real.pi * Complex.I * (d : ℂ) / m := by rw [hsum]
      _ = (c : ℂ) * (2 * Real.pi * Complex.I) := by rw [hdC]; field_simp [hm0]
  linear_combination hdiff

/-- `graphFourierOp 5 4` commutes with `reflectOp 5 4 j`. -/
theorem graphFourierOp_reflectOp (j : Fin 4) (f : (Fin 4 → ZMod 5) → ℂ) :
    graphFourierOp 5 4 (reflectOp 5 4 j f) = reflectOp 5 4 j (graphFourierOp 5 4 f) := by
  ext k
  rw [reflectOp_apply, graphFourierOp_apply, graphFourierOp_apply]
  let e : (Fin 4 → ZMod 5) ≃ (Fin 4 → ZMod 5) :=
    { toFun := coordReflect j
      invFun := coordReflect j
      left_inv := coordReflect_involutive j
      right_inv := coordReflect_involutive j }
  exact Fintype.sum_equiv e _ _ fun v ↦ by
    simp only [e, Equiv.coe_fn_mk, reflectOp_apply,
      dftChar_coordReflect_symm 5 4 j k (coordReflect j v), coordReflect_involutive]

theorem reflectOp_permOp (σ : Equiv.Perm (Fin 4)) (j : Fin 4)
    (f : (Fin 4 → ZMod 5) → ℂ) :
    reflectOp 5 4 j (permOp σ f) = permOp σ (reflectOp 5 4 (σ.symm j) f) := by
  ext v
  simp only [reflectOp_apply, permOp_apply]
  congr 1
  ext i
  by_cases h : σ i = j
  · have hi : i = σ.symm j := (Equiv.eq_symm_apply σ).mpr h
    calc (coordReflect j v ∘ σ) i = coordReflect j v (σ i) := rfl
      _ = -v (σ i) := by rw [h, coordReflect_apply_same]
      _ = -(v ∘ σ) (σ.symm j) := by rw [← hi]; rfl
      _ = coordReflect (σ.symm j) (v ∘ σ) (σ.symm j) := (coordReflect_apply_same _ _).symm
      _ = coordReflect (σ.symm j) (v ∘ σ) i := by rw [← hi]
  · have hi : i ≠ σ.symm j := fun heq ↦ h ((Equiv.eq_symm_apply σ).mp heq)
    calc (coordReflect j v ∘ σ) i = coordReflect j v (σ i) := rfl
      _ = v (σ i) := coordReflect_apply_ne h v
      _ = (v ∘ σ) i := rfl
      _ = coordReflect (σ.symm j) (v ∘ σ) i := (coordReflect_apply_ne hi (v ∘ σ)).symm

/-! ### 2. 16-Component Parity Projection and Odd-Coordinate Sorting -/

/-- One-dimensional reflection parity projector on coordinate `j` (`false` = even, `true` = odd). -/
noncomputable def oneDProj (j : Fin 4) (b : Bool) :
    ((Fin 4 → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin 4 → ZMod 5) → ℂ) :=
  (1 / 2 : ℂ) • (LinearMap.id + (if b then (-1 : ℂ) else 1) • reflectOp 5 4 j)

lemma oneDProj_false_add_true (j : Fin 4) :
    oneDProj j false + oneDProj j true = LinearMap.id := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  simp only [oneDProj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma oneDProj_true_add_false (j : Fin 4) :
    oneDProj j true + oneDProj j false = LinearMap.id :=
  (add_comm _ _).trans (oneDProj_false_add_true j)

lemma reflectOp_comp_oneDProj (j : Fin 4) (b : Bool) :
    reflectOp 5 4 j ∘ₗ oneDProj j b = (if b then (-1 : ℂ) else 1) • oneDProj j b := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  have hrr : reflectOp 5 4 j (reflectOp 5 4 j f) v = f v := by
    rw [reflectOp_apply, reflectOp_apply, coordReflect_involutive]
  simp only [oneDProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_smul, map_add, hrr, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  cases b <;> simp <;> ring

lemma oneDProj_comm_reflectOp (i j : Fin 4) (b : Bool) :
    reflectOp 5 4 i ∘ₗ oneDProj j b = oneDProj j b ∘ₗ reflectOp 5 4 i := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  have hrc := congrFun (LinearMap.congr_fun (reflectOp_comm 5 4 i j) f) v
  simp only [LinearMap.comp_apply] at hrc
  simp only [oneDProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hrc]

lemma oneDProj_comm_spatialCutoffOp (j : Fin 4) (b : Bool) :
    spatialCutoffOp ∘ₗ oneDProj j b = oneDProj j b ∘ₗ spatialCutoffOp := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  have hc := congrFun (LinearMap.congr_fun (reflectOp_comm_spatialCutoffOp j) f) v
  simp only [LinearMap.comp_apply] at hc
  simp only [oneDProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hc]

lemma graphFourierOp_oneDProj (j : Fin 4) (b : Bool) (f : (Fin 4 → ZMod 5) → ℂ) :
    graphFourierOp 5 4 (oneDProj j b f) = oneDProj j b (graphFourierOp 5 4 f) := by
  simp only [oneDProj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    map_smul, map_add, graphFourierOp_reflectOp]

/-- Full 4-coordinate parity projector indexed by `s : Fin 4 → Bool`. -/
noncomputable def parityProj (s : Fin 4 → Bool) :
    ((Fin 4 → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin 4 → ZMod 5) → ℂ) :=
  oneDProj 0 (s 0) ∘ₗ oneDProj 1 (s 1) ∘ₗ oneDProj 2 (s 2) ∘ₗ oneDProj 3 (s 3)

/-- The `16` parity projectors sum to the identity operator. -/
theorem sum_parityProj : (∑ s : Fin 4 → Bool, parityProj s) = LinearMap.id := by
  let e : (Bool × (Bool × (Bool × Bool))) ≃ (Fin 4 → Bool) :=
    { toFun := fun b ↦ ![b.1, b.2.1, b.2.2.1, b.2.2.2]
      invFun := fun s ↦ (s 0, (s 1, (s 2, s 3)))
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun s ↦ by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e
    (fun b : Bool × (Bool × (Bool × Bool)) ↦
      oneDProj 0 b.1 ∘ₗ oneDProj 1 b.2.1 ∘ₗ oneDProj 2 b.2.2.1 ∘ₗ oneDProj 3 b.2.2.2)
    parityProj (fun b ↦ by simp [parityProj, e])]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← LinearMap.comp_add,
    oneDProj_true_add_false, LinearMap.comp_id]

theorem spatialCutoffOp_parityProj (s : Fin 4 → Bool) (f : (Fin 4 → ZMod 5) → ℂ) :
    spatialCutoffOp (parityProj s f) = parityProj s (spatialCutoffOp f) := by
  simp only [parityProj, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (f := spatialCutoffOp), oneDProj_comm_spatialCutoffOp]
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (f := spatialCutoffOp),
    oneDProj_comm_spatialCutoffOp]
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (f := spatialCutoffOp),
    oneDProj_comm_spatialCutoffOp]
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (f := spatialCutoffOp),
    oneDProj_comm_spatialCutoffOp]; rfl

theorem graphFourierOp_parityProj (s : Fin 4 → Bool) (f : (Fin 4 → ZMod 5) → ℂ) :
    graphFourierOp 5 4 (parityProj s f) = parityProj s (graphFourierOp 5 4 f) := by
  simp only [parityProj, LinearMap.comp_apply, graphFourierOp_oneDProj]

theorem reflectOp_parityProj (s : Fin 4 → Bool) (j : Fin 4) (f : (Fin 4 → ZMod 5) → ℂ) :
    reflectOp 5 4 j (parityProj s f) = (if s j then (-1 : ℂ) else 1) • parityProj s f := by
  simp only [parityProj, LinearMap.comp_apply]
  fin_cases j <;> dsimp
  · rw [← LinearMap.comp_apply (f := reflectOp 5 4 0), reflectOp_comp_oneDProj]; rfl
  · rw [← LinearMap.comp_apply (f := reflectOp 5 4 1), oneDProj_comm_reflectOp,
      LinearMap.comp_apply, ← LinearMap.comp_apply (f := reflectOp 5 4 1),
      reflectOp_comp_oneDProj, LinearMap.smul_apply, map_smul]
  · rw [← LinearMap.comp_apply (f := reflectOp 5 4 2), oneDProj_comm_reflectOp,
      LinearMap.comp_apply, ← LinearMap.comp_apply (f := reflectOp 5 4 2),
      oneDProj_comm_reflectOp, LinearMap.comp_apply,
      ← LinearMap.comp_apply (f := reflectOp 5 4 2), reflectOp_comp_oneDProj,
      LinearMap.smul_apply, map_smul, map_smul]
  · rw [← LinearMap.comp_apply (f := reflectOp 5 4 3), oneDProj_comm_reflectOp,
      LinearMap.comp_apply, ← LinearMap.comp_apply (f := reflectOp 5 4 3),
      oneDProj_comm_reflectOp, LinearMap.comp_apply,
      ← LinearMap.comp_apply (f := reflectOp 5 4 3), oneDProj_comm_reflectOp,
      LinearMap.comp_apply, ← LinearMap.comp_apply (f := reflectOp 5 4 3),
      reflectOp_comp_oneDProj, LinearMap.smul_apply, map_smul, map_smul, map_smul]

private def sortPass (s : Fin 4 → Bool) (i j : Fin 4) (p : Equiv.Perm (Fin 4)) :
    Equiv.Perm (Fin 4) :=
  if !s (p i) && s (p j) then p * Equiv.swap i j else p

/-- Coordinate permutation sorting the `true` entries of `s : Fin 4 → Bool` to the front. -/
def sortOddPerm (s : Fin 4 → Bool) : Equiv.Perm (Fin 4) :=
  ((((((1 : Equiv.Perm (Fin 4)) |> sortPass s 0 1) |> sortPass s 1 2) |> sortPass s 2 3) |>
    sortPass s 0 1) |> sortPass s 1 2) |> sortPass s 0 1

/-- Number of odd coordinates (`s j = true`). -/
def oddCount (s : Fin 4 → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin 4 ↦ s j = true).card

lemma oddCount_le_four (s : Fin 4 → Bool) : oddCount s ≤ 4 :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])

lemma sortOddPerm_spec (s : Fin 4 → Bool) (j : Fin 4) :
    s (sortOddPerm s j) = decide (j.val < oddCount s) := by
  revert s j; decide

/-! ### 3. Canonical Domain Reduction and Parity-Factored Fourier Equation -/

/-- Canonical positive-level domain `IsCanon w v`: `d(v) ≤ 3`, `v j ∈ {1, 2}` for `j < w`,
and `v j ∈ {0, 1, 2}` for `j ≥ w`. -/
@[expose] def IsCanon (w : ℕ) (v : Fin 4 → ZMod 5) : Prop :=
  pathDist 5 4 v ≤ 3 ∧
  ∀ j : Fin 4, (j.val < w → (v j = 1 ∨ v j = 2)) ∧
    (¬ j.val < w → (v j = 0 ∨ v j = 1 ∨ v j = 2))

instance instDecidablePredIsCanon (w : ℕ) : DecidablePred (IsCanon w) := fun v ↦
  inferInstanceAs (Decidable (pathDist 5 4 v ≤ 3 ∧
    ∀ j : Fin 4, (j.val < w → (v j = 1 ∨ v j = 2)) ∧
      (¬ j.val < w → (v j = 0 ∨ v j = 1 ∨ v j = 2))))

/-- Finset of vertices in `IsCanon w`. -/
def canonFinset (w : ℕ) : Finset (Fin 4 → ZMod 5) :=
  Finset.univ.filter (IsCanon w)

lemma mem_canonFinset_iff {w : ℕ} {v : Fin 4 → ZMod 5} :
    v ∈ canonFinset w ↔ IsCanon w v := by
  simp [canonFinset]

private lemma canon_step_reduce {w : ℕ} {h : (Fin 4 → ZMod 5) → ℂ}
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < w then (-1 : ℂ) else 1) • h)
    (j : Fin 4) (v : Fin 4 → ZMod 5) :
    ∃ v' : Fin 4 → ZMod 5,
      pathDist 5 4 v' = pathDist 5 4 v ∧
      (∀ i : Fin 4, i ≠ j → v' i = v i) ∧
      (v' j = 0 ∨ v' j = 1 ∨ v' j = 2) ∧
      (v' j = 0 ↔ v j = 0) ∧
      (h v' = 0 → h v = 0) := by
  by_cases hbig : v j = 3 ∨ v j = 4
  · refine ⟨coordReflect j v, pathDist_coordReflect j v, fun i hi ↦ coordReflect_apply_ne hi v,
      ?_, ?_, fun hz ↦ ?_⟩
    · rcases hbig with hj | hj <;> rw [coordReflect_apply_same, hj]
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inl (by decide))
    · rcases hbig with hj | hj <;> rw [coordReflect_apply_same, hj] <;> decide
    · have hr := congrFun (href j) v
      rw [reflectOp_apply, hz, Pi.smul_apply, smul_eq_mul] at hr
      split_ifs at hr with hw
      · exact (by linear_combination hr)
      · exact (one_mul (h v)).symm.trans hr.symm
  · have hsmall : v j = 0 ∨ v j = 1 ∨ v j = 2 := by
      have : ∀ x : ZMod 5, ¬ (x = 3 ∨ x = 4) → (x = 0 ∨ x = 1 ∨ x = 2) := by decide
      exact this (v j) hbig
    exact ⟨v, rfl, fun _ _ ↦ rfl, hsmall, Iff.rfl, id⟩

lemma eq_zero_of_canon_eq_zero {w : ℕ} {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < w then (-1 : ℂ) else 1) • h)
    (hcanon : ∀ v : Fin 4 → ZMod 5, IsCanon w v → h v = 0) : h = 0 := by
  ext v; rw [Pi.zero_apply]
  by_cases hdist : pathDist 5 4 v ≤ 3
  · by_cases hodd0 : ∃ j : Fin 4, j.val < w ∧ v j = 0
    · obtain ⟨j, hjw, hvj⟩ := hodd0
      have href_v : coordReflect j v = v := by
        ext i; by_cases hij : i = j
        · subst hij; rw [coordReflect_apply_same, hvj, neg_zero]
        · exact coordReflect_apply_ne hij v
      have hr := congrFun (href j) v
      rw [reflectOp_apply, href_v, Pi.smul_apply, smul_eq_mul, ite_eq_left hjw] at hr
      linear_combination (1 / 2 : ℂ) * hr
    · push Not at hodd0
      obtain ⟨v0, hd0, h0ne, h0sm, h0z, h0imp⟩ := canon_step_reduce href 0 v
      obtain ⟨v1, hd1, h1ne, h1sm, h1z, h1imp⟩ := canon_step_reduce href 1 v0
      obtain ⟨v2, hd2, h2ne, h2sm, h2z, h2imp⟩ := canon_step_reduce href 2 v1
      obtain ⟨v3, hd3, h3ne, h3sm, h3z, h3imp⟩ := canon_step_reduce href 3 v2
      apply h0imp ∘ h1imp ∘ h2imp ∘ h3imp
      refine hcanon v3 ⟨by omega, fun j ↦ ?_⟩
      have hv3j : (v3 j = 0 ∨ v3 j = 1 ∨ v3 j = 2) ∧ (v3 j = 0 ↔ v j = 0) := by
        fin_cases j <;> dsimp
        · have e1 : v3 0 = v2 0 := h3ne 0 (by decide)
          have e2 : v2 0 = v1 0 := h2ne 0 (by decide)
          have e3 : v1 0 = v0 0 := h1ne 0 (by decide)
          rw [e1, e2, e3]; exact ⟨h0sm, h0z⟩
        · have e1 : v3 1 = v2 1 := h3ne 1 (by decide)
          have e2 : v2 1 = v1 1 := h2ne 1 (by decide)
          have e4 : v0 1 = v 1 := h0ne 1 (by decide)
          rw [e1, e2]; exact ⟨h1sm, h1z.trans (by rw [e4])⟩
        · have e1 : v3 2 = v2 2 := h3ne 2 (by decide)
          have e2 : v1 2 = v0 2 := h1ne 2 (by decide)
          have e3 : v0 2 = v 2 := h0ne 2 (by decide)
          rw [e1]; exact ⟨h2sm, h2z.trans (by rw [e2, e3])⟩
        · have e1 : v2 3 = v1 3 := h2ne 3 (by decide)
          have e2 : v1 3 = v0 3 := h1ne 3 (by decide)
          have e3 : v0 3 = v 3 := h0ne 3 (by decide)
          exact ⟨h3sm, h3z.trans (by rw [e1, e2, e3])⟩
      refine ⟨fun hjw ↦ ?_, fun _ ↦ hv3j.1⟩
      rcases hv3j.1 with hz | h12
      · exact absurd (hv3j.2.mp hz) (hodd0 j hjw)
      · exact h12
  · rw [← hQ, spatialCutoffOp_apply, ite_eq_right hdist]

private noncomputable def cexp5 (x y : ZMod 5) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) * (y.val : ℂ)) / 5)

private def cRange (b : Bool) : Finset (ZMod 5) :=
  if b then {1, 2} else {0, 1, 2}

private lemma mem_cRange_iff (b : Bool) (x : ZMod 5) :
    x ∈ cRange b ↔ if b then (x = 1 ∨ x = 2) else (x = 0 ∨ x = 1 ∨ x = 2) := by
  cases b <;> simp [cRange]

private lemma sum_zmod5_parity (b : Bool) {g : ZMod 5 → ℂ}
    (hg : ∀ y : ZMod 5, g (-y) = (if b then (-1 : ℂ) else 1) * g y)
    {x : ZMod 5} (hx : x ∈ cRange b) :
    (∑ y : ZMod 5, g y * star (cexp5 x y)) =
      (if b then beta5 else 1) *
        ∑ y ∈ cRange b, g y * zAlphaToComplex (if b then kOdd x y else kEven x y) := by
  cases b
  · rw [mem_cRange_iff] at hx
    have hsum := sum_zmod5_even (fun y ↦ by simpa using hg y) hx
    simpa only [cexp5, cRange, Bool.false_eq_true, ↓reduceIte, one_mul, Finset.sum_insert,
      Finset.mem_insert, Finset.mem_singleton, show (0 : ZMod 5) ≠ 1 by decide,
      show (0 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 2 by decide, or_self,
      not_false_eq_true, Finset.sum_singleton, add_assoc] using hsum
  · rw [mem_cRange_iff] at hx
    have hsum := sum_zmod5_odd (fun y ↦ by simpa using hg y) hx
    simpa only [cexp5, cRange, ↓reduceIte, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, show (1 : ZMod 5) ≠ 2 by decide, not_false_eq_true,
      Finset.sum_singleton] using hsum

private lemma star_dftChar_eq_prod4 (u : Fin 4 → ZMod 5) (a b c d : ZMod 5) :
    star (dftChar 5 4 u ![a, b, c, d]) =
      star (cexp5 (u 0) a) * (star (cexp5 (u 1) b) *
        (star (cexp5 (u 2) c) * star (cexp5 (u 3) d))) := by
  have hdft :
      dftChar 5 4 u ![a, b, c, d] =
        cexp5 (u 0) a * (cexp5 (u 1) b * (cexp5 (u 2) c * cexp5 (u 3) d)) := by
    rw [dftChar_def, Fin.sum_univ_four]
    simp only [cexp5, ← Complex.exp_add,
      show ![a, b, c, d] 0 = a from rfl,
      show ![a, b, c, d] 1 = b from rfl,
      show ![a, b, c, d] 2 = c from rfl,
      show ![a, b, c, d] 3 = d from rfl]
    congr 1; ring
  rw [hdft, star_mul', star_mul', star_mul']

private lemma graphFourierOp_canon_eq {w : ℕ} (hw : w ≤ 4) {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < w then (-1 : ℂ) else 1) • h)
    {u : Fin 4 → ZMod 5} (hu : IsCanon w u) :
    graphFourierOp 5 4 h u =
      beta5 ^ w * ∑ v ∈ canonFinset w, zAlphaToComplex (kProd w u v) * h v := by
  let e4 : (ZMod 5 × (ZMod 5 × (ZMod 5 × ZMod 5))) ≃ (Fin 4 → ZMod 5) :=
    { toFun := fun x ↦ ![x.1, x.2.1, x.2.2.1, x.2.2.2]
      invFun := fun v ↦ (v 0, (v 1, (v 2, v 3)))
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  let ker (j : ℕ) (x y : ZMod 5) : ZAlpha :=
    if decide (j < w) then kOdd x y else kEven x y
  have hu_mem (j : Fin 4) : u j ∈ cRange (decide (j.val < w)) := by
    rw [mem_cRange_iff]; by_cases hj : j.val < w
    · simp only [hj, decide_true, ↓reduceIte]; exact (hu.2 j).1 hj
    · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]; exact (hu.2 j).2 hj
  have href_neg (j : Fin 4) (v : Fin 4 → ZMod 5) :
      h (coordReflect j v) = (if decide (j.val < w) then (-1 : ℂ) else 1) * h v := by
    have hr := congrFun (href j) v
    simpa [reflectOp_apply] using hr
  rw [graphFourierOp_apply, ← Fintype.sum_equiv e4
    (fun x : ZMod 5 × (ZMod 5 × (ZMod 5 × ZMod 5)) ↦
      h ![x.1, x.2.1, x.2.2.1, x.2.2.2] *
        (star (cexp5 (u 0) x.1) * (star (cexp5 (u 1) x.2.1) *
          (star (cexp5 (u 2) x.2.2.1) * star (cexp5 (u 3) x.2.2.2)))))
    (fun v : Fin 4 → ZMod 5 ↦ h v * star (dftChar 5 4 u v))
    (fun x ↦ by simp [e4, star_dftChar_eq_prod4])]
  simp only [Fintype.sum_prod_type]
  have hstep3 (a b c : ZMod 5) :
      (∑ d : ZMod 5, h ![a, b, c, d] *
        (star (cexp5 (u 0) a) * (star (cexp5 (u 1) b) *
          (star (cexp5 (u 2) c) * star (cexp5 (u 3) d))))) =
      (if decide ((3 : ℕ) < w) then beta5 else 1) *
        ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
          h ![a, b, c, d] * zAlphaToComplex (ker 3 (u 3) d) *
            (star (cexp5 (u 0) a) * (star (cexp5 (u 1) b) * star (cexp5 (u 2) c))) := by
    have hmul : (∑ d : ZMod 5, h ![a, b, c, d] *
        (star (cexp5 (u 0) a) * (star (cexp5 (u 1) b) *
          (star (cexp5 (u 2) c) * star (cexp5 (u 3) d))))) =
        (∑ d : ZMod 5, h ![a, b, c, d] * star (cexp5 (u 3) d)) *
          (star (cexp5 (u 0) a) * (star (cexp5 (u 1) b) * star (cexp5 (u 2) c))) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hmul, sum_zmod5_parity (decide ((3 : ℕ) < w)) (fun d ↦ by
      have : ![a, b, c, -d] = coordReflect 3 ![a, b, c, d] := by
        ext i; fin_cases i <;> simp
      rw [this]; exact href_neg 3 ![a, b, c, d]) (hu_mem 3)]
    rw [mul_assoc, Finset.sum_mul]
  have hswap3 (a b : ZMod 5) :
      (∑ c : ZMod 5, ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
        h ![a, b, c, d] * zAlphaToComplex (ker 3 (u 3) d) *
          (star (cexp5 (u 0) a) * (star (cexp5 (u 1) b) * star (cexp5 (u 2) c)))) =
      ∑ d ∈ cRange (decide ((3 : ℕ) < w)), ∑ c : ZMod 5,
        h ![a, b, c, d] * zAlphaToComplex (ker 3 (u 3) d) *
          (star (cexp5 (u 0) a) * (star (cexp5 (u 1) b) * star (cexp5 (u 2) c))) :=
    Finset.sum_comm
  simp_rw [hstep3, ← Finset.mul_sum, hswap3]
  have hstep2 (a b : ZMod 5) (d : ZMod 5) :
      (∑ c : ZMod 5, h ![a, b, c, d] * zAlphaToComplex (ker 3 (u 3) d) *
        (star (cexp5 (u 0) a) * (star (cexp5 (u 1) b) * star (cexp5 (u 2) c)))) =
      (if decide ((2 : ℕ) < w) then beta5 else 1) *
        ∑ c ∈ cRange (decide ((2 : ℕ) < w)),
          h ![a, b, c, d] * zAlphaToComplex (ker 2 (u 2) c * ker 3 (u 3) d) *
            (star (cexp5 (u 0) a) * star (cexp5 (u 1) b)) := by
    have hmul : (∑ c : ZMod 5, h ![a, b, c, d] * zAlphaToComplex (ker 3 (u 3) d) *
        (star (cexp5 (u 0) a) * (star (cexp5 (u 1) b) * star (cexp5 (u 2) c)))) =
        (∑ c : ZMod 5, h ![a, b, c, d] * star (cexp5 (u 2) c)) *
          (zAlphaToComplex (ker 3 (u 3) d) * (star (cexp5 (u 0) a) * star (cexp5 (u 1) b))) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hmul, sum_zmod5_parity (decide ((2 : ℕ) < w)) (fun c ↦ by
      have : ![a, b, -c, d] = coordReflect 2 ![a, b, c, d] := by
        ext i; fin_cases i <;> simp
      rw [this]; exact href_neg 2 ![a, b, c, d]) (hu_mem 2)]
    rw [mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [ker, map_mul]; ring
  simp_rw [hstep2, ← Finset.mul_sum]
  have hswap2 (a b : ZMod 5) :
      (∑ d ∈ cRange (decide ((3 : ℕ) < w)), ∑ c ∈ cRange (decide ((2 : ℕ) < w)),
        h ![a, b, c, d] * zAlphaToComplex (ker 2 (u 2) c * ker 3 (u 3) d) *
          (star (cexp5 (u 0) a) * star (cexp5 (u 1) b))) =
      ∑ c ∈ cRange (decide ((2 : ℕ) < w)), ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
        h ![a, b, c, d] * zAlphaToComplex (ker 2 (u 2) c * ker 3 (u 3) d) *
          (star (cexp5 (u 0) a) * star (cexp5 (u 1) b)) := Finset.sum_comm
  simp_rw [hswap2]
  have hstep1 (a c d : ZMod 5) :
      (∑ b : ZMod 5, h ![a, b, c, d] * zAlphaToComplex (ker 2 (u 2) c * ker 3 (u 3) d) *
        (star (cexp5 (u 0) a) * star (cexp5 (u 1) b))) =
      (if decide ((1 : ℕ) < w) then beta5 else 1) *
        ∑ b ∈ cRange (decide ((1 : ℕ) < w)),
          h ![a, b, c, d] *
            zAlphaToComplex (ker 1 (u 1) b * (ker 2 (u 2) c * ker 3 (u 3) d)) *
            star (cexp5 (u 0) a) := by
    have hmul : (∑ b : ZMod 5, h ![a, b, c, d] *
        zAlphaToComplex (ker 2 (u 2) c * ker 3 (u 3) d) *
        (star (cexp5 (u 0) a) * star (cexp5 (u 1) b))) =
        (∑ b : ZMod 5, h ![a, b, c, d] * star (cexp5 (u 1) b)) *
          (zAlphaToComplex (ker 2 (u 2) c * ker 3 (u 3) d) * star (cexp5 (u 0) a)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hmul, sum_zmod5_parity (decide ((1 : ℕ) < w)) (fun b ↦ by
      have : ![a, -b, c, d] = coordReflect 1 ![a, b, c, d] := by
        ext i; fin_cases i <;> simp
      rw [this]; exact href_neg 1 ![a, b, c, d]) (hu_mem 1)]
    rw [mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [ker, map_mul]; ring
  have hpull1 (a : ZMod 5) :
      (∑ b : ZMod 5, ∑ c ∈ cRange (decide ((2 : ℕ) < w)),
        ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
        h ![a, b, c, d] * zAlphaToComplex (ker 2 (u 2) c * ker 3 (u 3) d) *
          (star (cexp5 (u 0) a) * star (cexp5 (u 1) b))) =
      (if decide ((1 : ℕ) < w) then beta5 else 1) *
        ∑ b ∈ cRange (decide ((1 : ℕ) < w)),
          ∑ c ∈ cRange (decide ((2 : ℕ) < w)),
          ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
          h ![a, b, c, d] *
            zAlphaToComplex (ker 1 (u 1) b * (ker 2 (u 2) c * ker 3 (u 3) d)) *
            star (cexp5 (u 0) a) := by
    rw [Finset.sum_comm]
    have hinner (c : ZMod 5) :
        (∑ b : ZMod 5, ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
          h ![a, b, c, d] * zAlphaToComplex (ker 2 (u 2) c * ker 3 (u 3) d) *
            (star (cexp5 (u 0) a) * star (cexp5 (u 1) b))) =
        (if decide ((1 : ℕ) < w) then beta5 else 1) *
          ∑ b ∈ cRange (decide ((1 : ℕ) < w)),
            ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
            h ![a, b, c, d] *
              zAlphaToComplex (ker 1 (u 1) b * (ker 2 (u 2) c * ker 3 (u 3) d)) *
              star (cexp5 (u 0) a) := by
      rw [Finset.sum_comm]
      simp_rw [hstep1, ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1; exact Finset.sum_comm
  simp_rw [hpull1, ← Finset.mul_sum]
  have hstep0 (b c d : ZMod 5) :
      (∑ a : ZMod 5, h ![a, b, c, d] *
        zAlphaToComplex (ker 1 (u 1) b * (ker 2 (u 2) c * ker 3 (u 3) d)) *
        star (cexp5 (u 0) a)) =
      (if decide ((0 : ℕ) < w) then beta5 else 1) *
        ∑ a ∈ cRange (decide ((0 : ℕ) < w)),
          h ![a, b, c, d] *
            zAlphaToComplex (kProd w u ![a, b, c, d]) := by
    have hmul : (∑ a : ZMod 5, h ![a, b, c, d] *
        zAlphaToComplex (ker 1 (u 1) b * (ker 2 (u 2) c * ker 3 (u 3) d)) *
        star (cexp5 (u 0) a)) =
        (∑ a : ZMod 5, h ![a, b, c, d] * star (cexp5 (u 0) a)) *
          zAlphaToComplex (ker 1 (u 1) b * (ker 2 (u 2) c * ker 3 (u 3) d)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hmul, sum_zmod5_parity (decide ((0 : ℕ) < w)) (fun a ↦ by
      have : ![-a, b, c, d] = coordReflect 0 ![a, b, c, d] := by
        ext i; fin_cases i <;> simp
      rw [this]; exact href_neg 0 ![a, b, c, d]) (hu_mem 0)]
    rw [mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hk : ker 0 (u 0) a * (ker 1 (u 1) b * (ker 2 (u 2) c * ker 3 (u 3) d)) =
        kProd w u ![a, b, c, d] := by
      rw [kProd_eq_prod, Fin.prod_univ_four]
      simp only [ker, show ![a, b, c, d] 0 = a from rfl,
        show ![a, b, c, d] 1 = b from rfl,
        show ![a, b, c, d] 2 = c from rfl,
        show ![a, b, c, d] 3 = d from rfl,
        show ((0 : Fin 4) : ℕ) = 0 from rfl,
        show ((1 : Fin 4) : ℕ) = 1 from rfl,
        show ((2 : Fin 4) : ℕ) = 2 from rfl,
        show ((3 : Fin 4) : ℕ) = 3 from rfl, decide_eq_true_eq]
      ring
    rw [← hk]; simp only [ker, map_mul]; ring
  have hpull0 :
      (∑ a : ZMod 5, ∑ b ∈ cRange (decide ((1 : ℕ) < w)),
        ∑ c ∈ cRange (decide ((2 : ℕ) < w)),
        ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
        h ![a, b, c, d] *
          zAlphaToComplex (ker 1 (u 1) b * (ker 2 (u 2) c * ker 3 (u 3) d)) *
          star (cexp5 (u 0) a)) =
      (if decide ((0 : ℕ) < w) then beta5 else 1) *
        ∑ a ∈ cRange (decide ((0 : ℕ) < w)),
          ∑ b ∈ cRange (decide ((1 : ℕ) < w)),
          ∑ c ∈ cRange (decide ((2 : ℕ) < w)),
          ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
          h ![a, b, c, d] * zAlphaToComplex (kProd w u ![a, b, c, d]) := by
    rw [Finset.sum_comm]
    have hinner1 (b : ZMod 5) :
        (∑ a : ZMod 5, ∑ c ∈ cRange (decide ((2 : ℕ) < w)),
          ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
          h ![a, b, c, d] *
            zAlphaToComplex (ker 1 (u 1) b * (ker 2 (u 2) c * ker 3 (u 3) d)) *
            star (cexp5 (u 0) a)) =
        (if decide ((0 : ℕ) < w) then beta5 else 1) *
          ∑ a ∈ cRange (decide ((0 : ℕ) < w)),
            ∑ c ∈ cRange (decide ((2 : ℕ) < w)),
            ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
            h ![a, b, c, d] * zAlphaToComplex (kProd w u ![a, b, c, d]) := by
      rw [Finset.sum_comm]
      have hinner2 (c : ZMod 5) :
          (∑ a : ZMod 5, ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
            h ![a, b, c, d] *
              zAlphaToComplex (ker 1 (u 1) b * (ker 2 (u 2) c * ker 3 (u 3) d)) *
              star (cexp5 (u 0) a)) =
          (if decide ((0 : ℕ) < w) then beta5 else 1) *
            ∑ a ∈ cRange (decide ((0 : ℕ) < w)),
              ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
              h ![a, b, c, d] * zAlphaToComplex (kProd w u ![a, b, c, d]) := by
        rw [Finset.sum_comm]
        simp_rw [hstep0, ← Finset.mul_sum]
        congr 1; exact Finset.sum_comm
      simp_rw [hinner2, ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    simp_rw [hinner1, ← Finset.mul_sum]
    congr 1; exact Finset.sum_comm
  rw [hpull0]
  have hpow :
      (if decide ((3 : ℕ) < w) then beta5 else 1) *
        ((if decide ((2 : ℕ) < w) then beta5 else 1) *
          ((if decide ((1 : ℕ) < w) then beta5 else 1) *
            (if decide ((0 : ℕ) < w) then beta5 else 1))) = beta5 ^ w := by
    interval_cases w <;> simp [pow_succ] <;> ring
  have hbox :
      (∑ a ∈ cRange (decide ((0 : ℕ) < w)),
        ∑ b ∈ cRange (decide ((1 : ℕ) < w)),
        ∑ c ∈ cRange (decide ((2 : ℕ) < w)),
        ∑ d ∈ cRange (decide ((3 : ℕ) < w)),
        h ![a, b, c, d] * zAlphaToComplex (kProd w u ![a, b, c, d])) =
      ∑ v ∈ canonFinset w, zAlphaToComplex (kProd w u v) * h v := by
    have hcRange_sum (b : Bool) (f : ZMod 5 → ℂ) :
        (∑ x ∈ cRange b, f x) = ∑ x : ZMod 5, if x ∈ cRange b then f x else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hcRange_sum]
    have h4 :
        (∑ a : ZMod 5, if a ∈ cRange (decide ((0 : ℕ) < w)) then
          ∑ b : ZMod 5, if b ∈ cRange (decide ((1 : ℕ) < w)) then
            ∑ c : ZMod 5, if c ∈ cRange (decide ((2 : ℕ) < w)) then
              ∑ d : ZMod 5, if d ∈ cRange (decide ((3 : ℕ) < w)) then
                h ![a, b, c, d] * zAlphaToComplex (kProd w u ![a, b, c, d])
              else 0
            else 0
          else 0
        else 0) =
        ∑ x : ZMod 5 × (ZMod 5 × (ZMod 5 × ZMod 5)),
          if x.1 ∈ cRange (decide ((0 : ℕ) < w)) ∧ x.2.1 ∈ cRange (decide ((1 : ℕ) < w)) ∧
             x.2.2.1 ∈ cRange (decide ((2 : ℕ) < w)) ∧ x.2.2.2 ∈ cRange (decide ((3 : ℕ) < w)) then
            h ![x.1, x.2.1, x.2.2.1, x.2.2.2] *
              zAlphaToComplex (kProd w u ![x.1, x.2.1, x.2.2.1, x.2.2.2])
          else 0 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ cRange (decide ((0 : ℕ) < w))
      · simp only [ha, ↓reduceIte, true_and]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : b ∈ cRange (decide ((1 : ℕ) < w))
        · simp only [hb, ↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hc : c ∈ cRange (decide ((2 : ℕ) < w))
          · simp only [hc, ↓reduceIte, true_and]
          · simp only [hc, ↓reduceIte, false_and, Finset.sum_const_zero]
        · simp only [hb, ↓reduceIte, false_and, Finset.sum_const_zero]
      · simp only [ha, ↓reduceIte, false_and, Finset.sum_const_zero]
    have h4iff (x : ZMod 5 × (ZMod 5 × (ZMod 5 × ZMod 5))) :
        (x.1 ∈ cRange (decide ((0 : ℕ) < w)) ∧ x.2.1 ∈ cRange (decide ((1 : ℕ) < w)) ∧
           x.2.2.1 ∈ cRange (decide ((2 : ℕ) < w)) ∧
           x.2.2.2 ∈ cRange (decide ((3 : ℕ) < w))) ↔
        ∀ j : Fin 4, (![x.1, x.2.1, x.2.2.1, x.2.2.2]) j ∈ cRange (decide (j.val < w)) := by
      refine ⟨fun ⟨h0, h1, h2, h3⟩ j ↦ by fin_cases j <;> assumption,
        fun hj ↦ ⟨hj 0, hj 1, hj 2, hj 3⟩⟩
    rw [h4, Fintype.sum_equiv e4
      (fun x : ZMod 5 × (ZMod 5 × (ZMod 5 × ZMod 5)) ↦
        if x.1 ∈ cRange (decide ((0 : ℕ) < w)) ∧ x.2.1 ∈ cRange (decide ((1 : ℕ) < w)) ∧
           x.2.2.1 ∈ cRange (decide ((2 : ℕ) < w)) ∧ x.2.2.2 ∈ cRange (decide ((3 : ℕ) < w)) then
          h ![x.1, x.2.1, x.2.2.1, x.2.2.2] *
            zAlphaToComplex (kProd w u ![x.1, x.2.1, x.2.2.1, x.2.2.2])
        else 0)
      (fun v : Fin 4 → ZMod 5 ↦
        if ∀ j : Fin 4, v j ∈ cRange (decide (j.val < w)) then
          zAlphaToComplex (kProd w u v) * h v else 0)
      (fun x ↦ by
        simp only [e4, Equiv.coe_fn_mk, h4iff x]
        split_ifs
        · exact mul_comm _ _
        · rfl)]
    rw [canonFinset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : ∀ j : Fin 4, v j ∈ cRange (decide (j.val < w))
    · have hc_iff : IsCanon w v ↔ pathDist 5 4 v ≤ 3 := by
        refine ⟨fun h1 ↦ h1.1, fun hd ↦ ⟨hd, fun j ↦ ?_⟩⟩
        have hmem := mem_cRange_iff (decide (j.val < w)) (v j) |>.mp (hv j)
        by_cases hj : j.val < w
        · simp only [hj, decide_true, ↓reduceIte] at hmem
          exact ⟨fun _ ↦ hmem, fun hn ↦ absurd hj hn⟩
        · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte] at hmem
          exact ⟨fun h ↦ absurd h hj, fun _ ↦ hmem⟩
      rw [ite_eq_left hv]; simp only [hc_iff]
      by_cases hd : pathDist 5 4 v ≤ 3
      · simp only [hd, ↓reduceIte]
      · simp only [hd, ↓reduceIte]; rw [← hQ, spatialCutoffOp_apply, ite_eq_right hd, mul_zero]
    · have hnot : ¬ IsCanon w v := fun h1 ↦ hv fun j ↦ by
        rw [mem_cRange_iff]; by_cases hj : j.val < w
        · simp only [hj, decide_true, ↓reduceIte]; exact (h1.2 j).1 hj
        · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]; exact (h1.2 j).2 hj
      rw [ite_eq_right hv, ite_eq_right hnot]
  rw [hbox, ← hpow]; ring

/-- Canonical positive-level encoding `(Fin 4 → Fin 3) → (Fin 4 → ZMod 5)`. -/
@[expose] def emb3 (a : Fin 4 → Fin 3) : Fin 4 → ZMod 5 := fun j ↦ (a j).val

lemma exists_emb3_of_isCanon {w : ℕ} {v : Fin 4 → ZMod 5} (hv : IsCanon w v) :
    ∃ a : Fin 4 → Fin 3, emb3 a = v := by
  refine ⟨fun j ↦ ⟨(v j).val, ?_⟩, funext fun j ↦ ?_⟩
  · by_cases hj : j.val < w
    · rcases (hv.2 j).1 hj with h | h <;> rw [h] <;> decide
    · rcases (hv.2 j).2 hj with h | h | h <;> rw [h] <;> decide
  · simp [emb3]

lemma canon_kernel_eq_zero {w : ℕ} (hw : w ≤ 4) {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < w then (-1 : ℂ) else 1) • h)
    {u : Fin 4 → ZMod 5} (hu : IsCanon w u) :
    ∑ v ∈ canonFinset w, zAlphaToComplex (kProd w u v) * h v = 0 := by
  have hFu0 : graphFourierOp 5 4 h u = 0 := by
    have hz := congrFun hFQ u
    rw [spatialCutoffOp_apply, ite_eq_left hu.1, Pi.zero_apply] at hz
    exact hz
  rw [graphFourierOp_canon_eq hw hQ href hu, mul_eq_zero] at hFu0
  exact hFu0.resolve_left (pow_ne_zero w beta5_ne_zero)

lemma canon_permOp_eq_zero_iff {w : ℕ} (_hw : w ≤ 4) (σ : Equiv.Perm (Fin 4))
    (hσ : ∀ j : Fin 4, (σ.symm j).val < w ↔ j.val < w)
    {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < w then (-1 : ℂ) else 1) • h) :
    (spatialCutoffOp (permOp σ h) = permOp σ h) ∧
    (spatialCutoffOp (graphFourierOp 5 4 (permOp σ h)) = 0) ∧
    (∀ j : Fin 4, reflectOp 5 4 j (permOp σ h) =
      (if j.val < w then (-1 : ℂ) else 1) • permOp σ h) := by
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · rw [← LinearMap.comp_apply, ← permOp_comm_spatialCutoffOp, LinearMap.comp_apply, hQ]
  · rw [graphFourierOp_permOp, ← LinearMap.comp_apply, ← permOp_comm_spatialCutoffOp,
      LinearMap.comp_apply, hFQ, map_zero]
  · have heq : (if (σ.symm j).val < w then (-1 : ℂ) else 1) =
        (if j.val < w then (-1 : ℂ) else 1) := by simp [hσ j]
    rw [reflectOp_permOp, href (σ.symm j), map_smul, heq]

end Papers.arxiv_2012_11752.SSL
