module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Snowball, Sheehan Olver, "Sparse
   spectral methods for partial differential equations on spherical caps", arXiv:2012.11493,
   https://arxiv.org/abs/2012.11493. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11493.OperatorClenshaw

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variable-Coefficient Helmholtz Matrix Sparsity and Radial Decoupling (§5.2)

Formalizes the matrix assembly, flattened index conversions, banded-block-banded sparsity, and
azimuthal mode decoupling for the inhomogeneous variable-coefficient Helmholtz operator
$\Delta_W^{(1)} + k^2 T^{(0)\to(1)} V T_W^{(1)\to(0)}$ (§5.2, Figure `\label{fig:sparsity}`(c),
and Figure `\label{fig:complexity}`) of Snowball & Olver (`arXiv:2012.11493`):

1. **Flattened Fourier-mode and degree-grouped conversions**: `modeVecToFlat`, `flatToModeVec`,
   `blockDiagModeMat`, and their exact multiplication bridge `blockDiagModeMat_mulVec`.
2. **Helmholtz operator matrices**: `opHelmholtzModeMat`, `opHelmholtzTruncMat`, and
   `opHelmholtzMulVec`, together with `opHelmholtzModeMat_mulVec_eq` and
   `opHelmholtzTruncMat_mulVec_eq`.
3. **General sparsity (Figure `\label{fig:sparsity}`(c))**: `hasTruncBand_opHelmholtzTruncMat` and
   `opHelmholtzTruncMat_sparsity` proving block-bandwidths `(Nv + 1, Nv + 1)` and sub-block
   bandwidths `(3 * Nv, 3 * Nv)` in degree-grouped ordering `TruncIdx M`.
4. **Radial decoupling (Figure `\label{fig:complexity}`)**: when $v(x, y, z) = v(z)$ is supported
   solely on azimuthal mode $k = 0$, `hasTruncBand_opClenshawMat_of_radial`,
   `opHelmholtzTruncMat_radial_sparsity`, and `opHelmholtzModeMat_radial_decouples` prove exact
   sub-block bandwidths `(0, 0)` in `TruncIdx M` and complete Fourier-mode and parity decoupling
   into `(M + 1)` independent mode blocks of bandwidth `(2 * (Nv + 1), 2 * (Nv + 1))`.

## Source correspondence

`spherical-caps.tex` (`arXiv:2012.11493`):
* Figure `\label{fig:sparsity}`(c) (lines 817–828).
* Figure `\label{fig:complexity}` (lines 1120–1126).
* Section 5.2 (lines 1167–1187).

-/

public section

open Finset Matrix Set
open scoped Matrix

namespace Papers.arxiv_2012_11493

local notation "MBlk(" M ", " N ", " k ")" =>
  Matrix (Fin (modeBlockSize M k)) (Fin (modeBlockSize N k)) ℝ

/-! ### Flattened Fourier-mode vectors and block-diagonal matrices -/

/-- Flatten a `ModeVec M` into a single vector indexed by `ModeIdx M`. -/
@[expose] def modeVecToFlat (M : ℕ) (f : ModeVec M) : ModeIdx M → ℝ :=
  fun idx ↦ f idx.1.1 idx.2

theorem modeVecToFlat_def (M : ℕ) (f : ModeVec M) (idx : ModeIdx M) :
    modeVecToFlat M f idx = f idx.1.1 idx.2 := rfl

/-- Unflatten a vector `g : ModeIdx M → ℝ` back into a `ModeVec M`. -/
@[expose] def flatToModeVec (M : ℕ) (g : ModeIdx M → ℝ) : ModeVec M :=
  fun k q ↦ if hk : k ≤ M then g ⟨⟨k, Nat.lt_succ_of_le hk⟩, q⟩ else 0

theorem flatToModeVec_def (M : ℕ) (g : ModeIdx M → ℝ) (k : ℕ) (q : Fin (modeBlockSize M k)) :
    flatToModeVec M g k q =
      if hk : k ≤ M then g ⟨⟨k, Nat.lt_succ_of_le hk⟩, q⟩ else 0 := rfl

theorem flatToModeVec_modeVecToFlat (M : ℕ) (f : ModeVec M) {k : ℕ} (hk : k ≤ M)
    (q : Fin (modeBlockSize M k)) :
    flatToModeVec M (modeVecToFlat M f) k q = f k q := by
  simp [flatToModeVec_def, hk, modeVecToFlat_def]

theorem modeVecToFlat_flatToModeVec (M : ℕ) (g : ModeIdx M → ℝ) :
    modeVecToFlat M (flatToModeVec M g) = g := by
  ext idx
  simp [modeVecToFlat_def, flatToModeVec_def, Nat.le_of_lt_succ idx.1.2]

theorem modeToTruncVec_eq_comp (M : ℕ) (f : ModeVec M) :
    modeToTruncVec M f = modeVecToFlat M f ∘ degToModeEquiv M := by
  ext idx
  rfl

/-- Assemble a family of square mode-`k` blocks `B k` into a matrix on `ModeIdx M`. -/
@[expose] noncomputable def blockDiagModeMat {M : ℕ} (B : ∀ k, MBlk(M, M, k)) :
    Matrix (ModeIdx M) (ModeIdx M) ℝ :=
  Matrix.of fun r c ↦
    if h : r.1 = c.1 then
      B r.1.1 r.2 (Fin.cast (congrArg (fun k : Fin (M + 1) ↦ modeBlockSize M k.1) h.symm) c.2)
    else 0

theorem blockDiagModeMat_def {M : ℕ} (B : ∀ k, MBlk(M, M, k)) (r c : ModeIdx M) :
    blockDiagModeMat B r c =
      if h : r.1 = c.1 then
        B r.1.1 r.2 (Fin.cast (congrArg (fun k : Fin (M + 1) ↦ modeBlockSize M k.1) h.symm) c.2)
      else 0 := rfl

theorem blockDiagModeMat_mulVec {M : ℕ} (B : ∀ k, MBlk(M, M, k)) (f : ModeVec M) :
    blockDiagModeMat B *ᵥ modeVecToFlat M f = modeVecToFlat M (blockDiagMulVec B f) := by
  ext r
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single r.1
    (fun k _ hne ↦ Finset.sum_eq_zero fun q _ ↦ by
      simp [blockDiagModeMat_def, hne.symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [blockDiagModeMat_def, ↓reduceDIte, Fin.cast_refl, modeVecToFlat_def,
    blockDiagMulVec_def, Nat.le_of_lt_succ r.1.2, ↓reduceIte]
  rfl

/-! ### Helmholtz operator matrices (`\label{fig:sparsity}`(c), §5.2) -/

/-- Variable-coefficient Helmholtz operator matrix
$\Delta_W^{(1)} + k^2 T^{(0)\to(1)} V T_W^{(1)\to(0)}$ in Fourier-mode ordering `ModeIdx M`. -/
@[expose] noncomputable def opHelmholtzModeMat (α k : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) : Matrix (ModeIdx M) (ModeIdx M) ℝ :=
  blockDiagModeMat (opLaplaceW1Block α M M) +
    (k ^ 2) • (blockDiagModeMat (opConvertBlock α 0 1 M M) *
      opVarCoeffModeMat α 0 Nv M v *
      blockDiagModeMat (opWeightedConvertBlock α 1 1 M M))

theorem opHelmholtzModeMat_def (α k : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) :
    opHelmholtzModeMat α k Nv M v =
      blockDiagModeMat (opLaplaceW1Block α M M) +
        (k ^ 2) • (blockDiagModeMat (opConvertBlock α 0 1 M M) *
          opVarCoeffModeMat α 0 Nv M v *
          blockDiagModeMat (opWeightedConvertBlock α 1 1 M M)) := rfl

/-- Variable-coefficient Helmholtz operator matrix in degree-grouped ordering `TruncIdx M`
(Figure `\label{fig:sparsity}`(c)). -/
@[expose] noncomputable def opHelmholtzTruncMat (α k : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) : TruncMat M :=
  (opHelmholtzModeMat α k Nv M v).submatrix (degToModeEquiv M) (degToModeEquiv M)

theorem opHelmholtzTruncMat_def (α k : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) :
    opHelmholtzTruncMat α k Nv M v =
      (opHelmholtzModeMat α k Nv M v).submatrix (degToModeEquiv M) (degToModeEquiv M) := rfl

/-- Matrix-free `ModeVec M` action corresponding to `opHelmholtzModeMat`. -/
@[expose] noncomputable def opHelmholtzMulVec (α k : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (f : ModeVec M) : ModeVec M :=
  fun m ↦ blockDiagMulVec (opLaplaceW1Block α M M) f m +
    (k ^ 2) • blockDiagMulVec (opConvertBlock α 0 1 M M)
      (opVarCoeffMulVec α 0 Nv M v
        (blockDiagMulVec (opWeightedConvertBlock α 1 1 M M) f)) m

theorem opHelmholtzMulVec_def (α k : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (f : ModeVec M) (m : ℕ) :
    opHelmholtzMulVec α k Nv M v f m =
      blockDiagMulVec (opLaplaceW1Block α M M) f m +
        (k ^ 2) • blockDiagMulVec (opConvertBlock α 0 1 M M)
          (opVarCoeffMulVec α 0 Nv M v
            (blockDiagMulVec (opWeightedConvertBlock α 1 1 M M) f)) m := rfl

private lemma opVarCoeffModeMat_mulVec_flat {α a : ℝ} (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (f : ModeVec M) :
    opVarCoeffModeMat α a Nv M v *ᵥ modeVecToFlat M f =
      modeVecToFlat M (opVarCoeffMulVec α a Nv M v f) := by
  ext idx
  rcases idx with ⟨⟨k, hk⟩, q⟩
  exact opVarCoeffModeMat_mulVec_eq Nv M v f (Nat.le_of_lt_succ hk) q

theorem opHelmholtzModeMat_mulVec_eq (α k : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (f : ModeVec M) :
    opHelmholtzModeMat α k Nv M v *ᵥ modeVecToFlat M f =
      modeVecToFlat M (opHelmholtzMulVec α k Nv M v f) := by
  rw [opHelmholtzModeMat_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    blockDiagModeMat_mulVec, blockDiagModeMat_mulVec,
    opVarCoeffModeMat_mulVec_flat, blockDiagModeMat_mulVec]
  ext idx
  rfl

theorem opHelmholtzTruncMat_mulVec_eq (α k : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (f : ModeVec M) :
    opHelmholtzTruncMat α k Nv M v *ᵥ modeToTruncVec M f =
      modeToTruncVec M (opHelmholtzMulVec α k Nv M v f) := by
  ext r
  simp only [opHelmholtzTruncMat_def, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    modeToTruncVec_eq_comp, Function.comp_apply]
  rw [(degToModeEquiv M).sum_comp (fun y ↦
    opHelmholtzModeMat α k Nv M v (degToModeEquiv M r) y * modeVecToFlat M f y)]
  exact congrFun (opHelmholtzModeMat_mulVec_eq α k Nv M v f) (degToModeEquiv M r)

/-! ### Banded-block-banded sparsity of `opHelmholtzTruncMat` -/

private lemma hasTruncBand_mono {M : ℕ} {A : TruncMat M} {L L' U U' lam lam' mu mu' : ℕ}
    (hA : HasTruncBand A L U lam mu)
    (hL : L ≤ L') (hU : U ≤ U') (hlam : lam ≤ lam') (hmu : mu ≤ mu') :
    HasTruncBand A L' U' lam' mu' := fun r c h ↦ by
  have ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hA r c h
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma hasTruncBand_zero {M : ℕ} (L U lam mu : ℕ) :
    HasTruncBand (0 : TruncMat M) L U lam mu := fun _ _ h ↦ (h rfl).elim

private lemma hasTruncBand_one {M : ℕ} :
    HasTruncBand (1 : TruncMat M) 0 0 0 0 := fun r c h ↦ by
  rw [Matrix.one_apply] at h
  have hrc : r = c := by by_contra hne; simp [hne] at h
  subst hrc; simp

private lemma hasTruncBand_add {M : ℕ} {A B : TruncMat M} {L U lam mu : ℕ}
    (hA : HasTruncBand A L U lam mu) (hB : HasTruncBand B L U lam mu) :
    HasTruncBand (A + B) L U lam mu := fun r c h ↦ by
  by_cases hAr : A r c = 0
  · exact hB r c fun hBr ↦ h (by simp [hAr, hBr])
  · exact hA r c hAr

private lemma hasTruncBand_sub {M : ℕ} {A B : TruncMat M} {L U lam mu : ℕ}
    (hA : HasTruncBand A L U lam mu) (hB : HasTruncBand B L U lam mu) :
    HasTruncBand (A - B) L U lam mu := fun r c h ↦ by
  by_cases hAr : A r c = 0
  · exact hB r c fun hBr ↦ h (by simp [hAr, hBr])
  · exact hA r c hAr

private lemma hasTruncBand_smul {M : ℕ} (s : ℝ) {A : TruncMat M} {L U lam mu : ℕ}
    (hA : HasTruncBand A L U lam mu) : HasTruncBand (s • A) L U lam mu := fun r c h ↦
  hA r c fun h0 ↦ h (by simp [h0])

private lemma hasTruncBand_mul {M : ℕ} {A B : TruncMat M} {LA UA LB UB lA uA lB uB : ℕ}
    (hA : HasTruncBand A LA UA lA uA) (hB : HasTruncBand B LB UB lB uB) :
    HasTruncBand (A * B) (LA + LB) (UA + UB) (lA + lB) (uA + uB) := fun r c h ↦ by
  rw [Matrix.mul_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hA r k (left_ne_zero_of_mul hk)
  have ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := hB k c (right_ne_zero_of_mul hk)
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma degTruncEquiv_symm_eq {M : ℕ} (r : TruncIdx M) :
    (degTruncEquiv M).symm r =
      ⟨((degIdxEquiv r.1.1).symm r.2).1, by
        rw [((degIdxEquiv r.1.1).symm r.2).2]
        exact Nat.le_of_lt_succ r.1.2⟩ := by
  symm
  refine (degTruncEquiv M).eq_symm_apply.mpr ?_
  let idx := (degIdxEquiv r.1.1).symm r.2
  have h1 : (degTruncEquiv M ⟨idx.1, by rw [idx.2]; exact Nat.le_of_lt_succ r.1.2⟩).1 = r.1 :=
    Fin.ext idx.2
  have hfun : ∀ {m₁ m₂ : ℕ} (a : CapIdxEq m₁) (b : CapIdxEq m₂),
      m₁ = m₂ → a.1 = b.1 → degIdxEquiv m₁ a ≍ degIdxEquiv m₂ b := by
    rintro m₁ _ a b rfl hab
    exact heq_of_eq (congrArg (degIdxEquiv m₁) (Subtype.ext hab))
  refine Sigma.ext h1 ?_
  change degIdxEquiv idx.1.n ⟨idx.1, rfl⟩ ≍ r.2
  rw [← (degIdxEquiv r.1.1).apply_symm_apply r.2]
  exact hfun ⟨idx.1, rfl⟩ idx idx.2 rfl

private lemma modeTruncEquiv_coords {M : ℕ} (c : CapIdxLE M) :
    (modeTruncEquiv M c).1.1 = c.1.k ∧
    ((modeTruncEquiv M c).1.1 = 0 → (modeTruncEquiv M c).2.1 = c.1.n) ∧
    ((modeTruncEquiv M c).1.1 ≠ 0 →
      (modeTruncEquiv M c).2.1 / 2 = c.1.n - c.1.k ∧
      (modeTruncEquiv M c).2.1 % 2 = c.1.i.1) := by
  rcases c with ⟨⟨n, k, i, hkn, hi0⟩, hnM⟩
  have h1 : (modeTruncEquiv M ⟨⟨n, k, i, hkn, hi0⟩, hnM⟩).1.1 = k := rfl
  have h2 : (modeTruncEquiv M ⟨⟨n, k, i, hkn, hi0⟩, hnM⟩).2 =
      modeIdxEquiv M k (hkn.trans hnM) ⟨⟨⟨n, k, i, hkn, hi0⟩, hnM⟩, rfl⟩ := rfl
  refine ⟨h1, fun hk0 ↦ ?_, fun hkpos ↦ ?_⟩
  · have hk : k = 0 := h1 ▸ hk0
    subst hk
    have hi : i = 0 := hi0 rfl
    subst hi
    simpa [h2] using modeIdxEquiv_zero_apply M n hnM
  · have hk1 : 1 ≤ k := by omega
    have hval : (modeTruncEquiv M ⟨⟨n, k, i, hkn, hi0⟩, hnM⟩).2.1 = 2 * (n - k) + i.1 := by
      rw [h2]
      exact modeIdxEquiv_pos_apply M k n i hk1 hkn hnM
    have hi : i.1 ≤ 1 := Nat.le_of_lt_succ i.2
    rw [hval]
    dsimp only
    exact ⟨by omega, by omega⟩

private lemma degToModeEquiv_coords {M : ℕ} (r : TruncIdx M) :
    let m := degToModeEquiv M r
    m.1.1 = ((degIdxEquiv r.1.1).symm r.2).1.k ∧
    modeEntryDeg m.1.1 m.2.1 = r.1.1 ∧
    modeEntryParity m.1.1 m.2.1 = ((degIdxEquiv r.1.1).symm r.2).1.i ∧
    (m.1.1 = 0 → m.2.1 = r.1.1) ∧
    (m.1.1 ≠ 0 → m.2.1 / 2 = r.1.1 - m.1.1 ∧
      m.2.1 % 2 = ((degIdxEquiv r.1.1).symm r.2).1.i.1) := by
  let idx := (degIdxEquiv r.1.1).symm r.2
  let c : CapIdxLE M := ⟨idx.1, by rw [idx.2]; exact Nat.le_of_lt_succ r.1.2⟩
  have hm : degToModeEquiv M r = modeTruncEquiv M c := by
    change modeTruncEquiv M ((degTruncEquiv M).symm r) = _
    rw [degTruncEquiv_symm_eq]
  have hf : (degToModeEquiv M r).1.1 = (modeTruncEquiv M c).1.1 :=
    congrArg (fun x : ModeIdx M ↦ x.1.1) hm
  have hs : (degToModeEquiv M r).2.1 = (modeTruncEquiv M c).2.1 :=
    congrArg (fun x : ModeIdx M ↦ x.2.1) hm
  obtain ⟨hc1, hc0, hcpos⟩ := modeTruncEquiv_coords c
  have hkn : idx.1.k ≤ r.1.1 := by have := idx.1.hk; have := idx.2; omega
  have hm1 : (degToModeEquiv M r).1.1 = idx.1.k := hf.trans hc1
  have hm0 : (degToModeEquiv M r).1.1 = 0 → (degToModeEquiv M r).2.1 = r.1.1 := fun hk0 ↦
    hs.trans ((hc0 (hf.symm.trans hk0)).trans idx.2)
  have hmpos : (degToModeEquiv M r).1.1 ≠ 0 →
      (degToModeEquiv M r).2.1 / 2 = r.1.1 - (degToModeEquiv M r).1.1 ∧
      (degToModeEquiv M r).2.1 % 2 = idx.1.i.1 := fun hk0 ↦ by
    obtain ⟨hq, hrem⟩ := hcpos (fun h ↦ hk0 (hf.trans h))
    rw [hs, hm1]
    exact ⟨hq.trans (congrArg (· - idx.1.k) idx.2), hrem⟩
  refine ⟨hm1, ?_, ?_, hm0, hmpos⟩
  · by_cases hk0 : (degToModeEquiv M r).1.1 = 0
    · simp only [modeEntryDeg_def, hk0, ↓reduceIte, hm0 hk0]
    · simp only [modeEntryDeg_def, hk0, ↓reduceIte, (hmpos hk0).1]
      omega
  · by_cases hk0 : (degToModeEquiv M r).1.1 = 0
    · simp only [modeEntryParity_def, hk0, ↓reduceIte]
      exact (idx.1.hi (hm1 ▸ hk0)).symm
    · simp only [modeEntryParity_def, hk0, ↓reduceIte, Fin.ext_iff, (hmpos hk0).2]
      rfl

private lemma fin_cast_val {a b : ℕ} (h : a = b) (x : Fin a) : (Fin.cast h x).1 = x.1 := rfl

private lemma trunc_sub_eq_of_mode_eq {M : ℕ} {r c : TruncIdx M}
    (h1 : ((degIdxEquiv r.1.1).symm r.2).1.k = ((degIdxEquiv c.1.1).symm c.2).1.k)
    (h2 : ((degIdxEquiv r.1.1).symm r.2).1.i = ((degIdxEquiv c.1.1).symm c.2).1.i) :
    r.2.1 = c.2.1 := by
  have hk_eq : (if r.2.1 = 0 then 0 else (r.2.1 + 1) / 2) =
      if c.2.1 = 0 then 0 else (c.2.1 + 1) / 2 := by
    rw [← degIdxEquiv_symm_k, ← degIdxEquiv_symm_k, h1]
  have hi_eq : (if r.2.1 = 0 then 0 else (r.2.1 + 1) % 2) =
      if c.2.1 = 0 then 0 else (c.2.1 + 1) % 2 := by
    rw [← degIdxEquiv_symm_i_val, ← degIdxEquiv_symm_i_val]; exact congrArg Fin.val h2
  by_cases hr : r.2.1 = 0 <;> by_cases hc : c.2.1 = 0 <;> simp [hr, hc] at hk_eq hi_eq <;> omega

private lemma hasTruncBand_diagModeBlock_submatrix {M L U : ℕ} (c : ℕ → ℕ → ℕ → ℝ)
    (hc : ∀ k j l, c k j l ≠ 0 → -(L : ℤ) ≤ (l : ℤ) - (j : ℤ) ∧ (l : ℤ) - (j : ℤ) ≤ (U : ℤ)) :
    HasTruncBand
      ((blockDiagModeMat (fun k ↦ diagModeBlock (c k) M M k)).submatrix
        (degToModeEquiv M) (degToModeEquiv M)) L U 0 0 := by
  intro r col hne
  simp only [Matrix.submatrix_apply, blockDiagModeMat_def] at hne
  have hm : (degToModeEquiv M r).1 = (degToModeEquiv M col).1 := by
    by_contra h
    exact hne (by simp [h])
  simp only [hm, ↓reduceDIte] at hne
  set mr := degToModeEquiv M r
  set mc := degToModeEquiv M col
  have hrc := degToModeEquiv_coords r
  have hcc := degToModeEquiv_coords col
  have hk_eq : mr.1.1 = mc.1.1 := congrArg Fin.val hm
  have hkc : ((degIdxEquiv r.1.1).symm r.2).1.k = ((degIdxEquiv col.1.1).symm col.2).1.k := by
    rw [← hrc.1, ← hcc.1, hk_eq]
  change (if mr.1.1 = 0 then
      c mc.1.1 mr.2.1 (Fin.cast (congrArg (fun k : Fin (M + 1) ↦ modeBlockSize M k.1) hm.symm)
        mc.2).1
    else if mr.2.1 % 2 =
        (Fin.cast (congrArg (fun k : Fin (M + 1) ↦ modeBlockSize M k.1) hm.symm) mc.2).1 % 2
      then c mc.1.1 (mr.2.1 / 2)
        ((Fin.cast (congrArg (fun k : Fin (M + 1) ↦ modeBlockSize M k.1) hm.symm) mc.2).1 / 2)
    else 0) ≠ 0 at hne
  simp only [fin_cast_val, ← hk_eq] at hne
  dsimp only [mr, mc] at hne hk_eq ⊢
  by_cases hk0 : (degToModeEquiv M r).1.1 = 0
  · simp only [hk0, ↓reduceIte] at hne
    have h0r := hrc.2.2.2.1 hk0
    have h0c := hcc.2.2.2.1 (hk_eq ▸ hk0)
    have hbd := hc 0 (degToModeEquiv M r).2.1 (degToModeEquiv M col).2.1 (hk0 ▸ hne)
    have hi_eq : ((degIdxEquiv r.1.1).symm r.2).1.i =
        ((degIdxEquiv col.1.1).symm col.2).1.i := by
      have hi1 := ((degIdxEquiv r.1.1).symm r.2).1.hi (hrc.1 ▸ hk0)
      have hi2 := ((degIdxEquiv col.1.1).symm col.2).1.hi (hcc.1 ▸ hk_eq ▸ hk0)
      exact hi1.trans hi2.symm
    have hsub := trunc_sub_eq_of_mode_eq hkc hi_eq
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · simp only [hk0, ↓reduceIte] at hne
    have hpar : (degToModeEquiv M r).2.1 % 2 = (degToModeEquiv M col).2.1 % 2 := by
      by_contra h
      exact hne (by simp [h])
    simp only [hpar, ↓reduceIte] at hne
    have hpr := hrc.2.2.2.2 hk0
    have hpc := hcc.2.2.2.2 (hk_eq ▸ hk0)
    have hbd := hc (degToModeEquiv M r).1.1 ((degToModeEquiv M r).2.1 / 2)
      ((degToModeEquiv M col).2.1 / 2) hne
    have hi_eq : ((degIdxEquiv r.1.1).symm r.2).1.i =
        ((degIdxEquiv col.1.1).symm col.2).1.i := Fin.ext (by omega)
    have hsub := trunc_sub_eq_of_mode_eq hkc hi_eq
    have hkr : (degToModeEquiv M r).1.1 ≤ r.1.1 := by
      have h1 := hrc.1
      have h2 := ((degIdxEquiv r.1.1).symm r.2).1.hk
      have h3 := ((degIdxEquiv r.1.1).symm r.2).2
      omega
    have hkc_le : (degToModeEquiv M r).1.1 ≤ col.1.1 := by
      have h1 := hcc.1
      have h2 := ((degIdxEquiv col.1.1).symm col.2).1.hk
      have h3 := ((degIdxEquiv col.1.1).symm col.2).2
      omega
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma opHelmholtzTruncMat_eq_add (α k : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) :
    opHelmholtzTruncMat α k Nv M v =
      (blockDiagModeMat (opLaplaceW1Block α M M)).submatrix
          (degToModeEquiv M) (degToModeEquiv M) +
        (k ^ 2) •
          ((blockDiagModeMat (opConvertBlock α 0 1 M M)).submatrix
              (degToModeEquiv M) (degToModeEquiv M) *
            opClenshawMat α 0 Nv M v *
            (blockDiagModeMat (opWeightedConvertBlock α 1 1 M M)).submatrix
              (degToModeEquiv M) (degToModeEquiv M)) := by
  have hsub_mul : ∀ A B : Matrix (ModeIdx M) (ModeIdx M) ℝ,
      (A * B).submatrix (degToModeEquiv M) (degToModeEquiv M) =
        A.submatrix (degToModeEquiv M) (degToModeEquiv M) *
          B.submatrix (degToModeEquiv M) (degToModeEquiv M) := fun A B ↦ by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact ((degToModeEquiv M).sum_comp _).symm
  have hv : (opVarCoeffModeMat α 0 Nv M v).submatrix (degToModeEquiv M) (degToModeEquiv M) =
      opClenshawMat α 0 Nv M v := by
    ext r c
    change opClenshawMat α 0 Nv M v ((degToModeEquiv M).symm (degToModeEquiv M r))
        ((degToModeEquiv M).symm (degToModeEquiv M c)) = opClenshawMat α 0 Nv M v r c
    rw [(degToModeEquiv M).symm_apply_apply, (degToModeEquiv M).symm_apply_apply]
  ext r c
  simp only [opHelmholtzTruncMat_def, Matrix.submatrix_apply, opHelmholtzModeMat_def,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  congr 2
  rw [← hv, ← hsub_mul, ← hsub_mul]
  rfl

private lemma hasTruncBand_laplaceW1_trunc {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (M : ℕ) :
    HasTruncBand
      ((blockDiagModeMat (opLaplaceW1Block α M M)).submatrix
        (degToModeEquiv M) (degToModeEquiv M)) 1 1 0 0 :=
  hasTruncBand_diagModeBlock_submatrix (laplaceW1Coeff α)
    (fun k j l h ↦ laplaceW1Coeff_bandwidth hα0 hα1 k j l h)

private lemma hasTruncBand_convert_trunc {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (M : ℕ) :
    HasTruncBand
      ((blockDiagModeMat (opConvertBlock α 0 1 M M)).submatrix
        (degToModeEquiv M) (degToModeEquiv M)) 0 1 0 0 :=
  hasTruncBand_diagModeBlock_submatrix (convertCoeff α 0 1)
    (fun k j l h ↦ convertCoeff_bandwidth hα0 hα1 le_rfl 1 k j l h)

private lemma hasTruncBand_weightedConvert_trunc {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (M : ℕ) :
    HasTruncBand
      ((blockDiagModeMat (opWeightedConvertBlock α 1 1 M M)).submatrix
        (degToModeEquiv M) (degToModeEquiv M)) 1 0 0 0 :=
  hasTruncBand_diagModeBlock_submatrix (weightedConvertCoeff α 1 1)
    (fun k j l h ↦ weightedConvertCoeff_bandwidth hα0 hα1 (le_refl 1) k j l h)

/-- `opHelmholtzTruncMat` satisfies `HasTruncBand (Nv + 1) (Nv + 1) (3 * Nv) (3 * Nv)` (§5.2). -/
theorem hasTruncBand_opHelmholtzTruncMat {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (k : ℝ) (Nv M : ℕ) (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) :
    HasTruncBand (opHelmholtzTruncMat α k Nv M v) (Nv + 1) (Nv + 1) (3 * Nv) (3 * Nv) := by
  rw [opHelmholtzTruncMat_eq_add]
  refine hasTruncBand_add
    (hasTruncBand_mono (hasTruncBand_laplaceW1_trunc hα0 hα1 M)
      (by omega) (by omega) (by omega) (by omega))
    (hasTruncBand_smul _ ?_)
  have h1 := hasTruncBand_mul
    (hasTruncBand_mul (hasTruncBand_convert_trunc hα0 hα1 M)
      (hasTruncBand_opClenshawMat α 0 Nv M v))
    (hasTruncBand_weightedConvert_trunc hα0 hα1 M)
  exact hasTruncBand_mono h1 (by omega) (by omega) (by omega) (by omega)

/-- Banded-block-banded sparsity of `opHelmholtzTruncMat` in degree-grouped ordering (§5.2,
Figure `\label{fig:sparsity}`(c)): block-bandwidths `(Nv + 1, Nv + 1)` and sub-block-bandwidths
`(3 * Nv, 3 * Nv)`. -/
theorem opHelmholtzTruncMat_sparsity {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (k : ℝ) (Nv M : ℕ) (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) :
    IsBandedBlockBanded (truncBlock (opHelmholtzTruncMat α k Nv M v))
      (Nv + 1) (Nv + 1) (3 * Nv) (3 * Nv) :=
  hasTruncBand_iff_isBandedBlockBanded _ (Nv + 1) (Nv + 1) (3 * Nv) (3 * Nv)
    (hasTruncBand_opHelmholtzTruncMat hα0 hα1 k Nv M v)

/-! ### Azimuthal decoupling for radially symmetric potentials $v(x, y, z) = v(z)$ -/

private lemma jacZBlock_row_zero (n m : ℕ) (coeff : ℕ → ℝ) (q : Fin (2 * m + 1)) :
    jacZBlock n m coeff ⟨0, Nat.zero_lt_succ _⟩ q = if q.1 = 0 then coeff 0 else 0 := by
  change (if ((degIdxEquiv m).symm q).1.k = ((degIdxEquiv n).symm ⟨0, Nat.zero_lt_succ _⟩).1.k ∧
      ((degIdxEquiv m).symm q).1.i = ((degIdxEquiv n).symm ⟨0, Nat.zero_lt_succ _⟩).1.i
      then coeff ((degIdxEquiv n).symm ⟨0, Nat.zero_lt_succ _⟩).1.k else 0) = _
  have hk0 : ((degIdxEquiv n).symm ⟨0, Nat.zero_lt_succ _⟩).1.k = 0 := by
    rw [degIdxEquiv_symm_k]; rfl
  have hi0 : ((degIdxEquiv n).symm ⟨0, Nat.zero_lt_succ _⟩).1.i = 0 :=
    Fin.ext (by rw [degIdxEquiv_symm_i_val]; rfl)
  rw [hk0, hi0]
  have hcond : (((degIdxEquiv m).symm q).1.k = 0 ∧ ((degIdxEquiv m).symm q).1.i = 0) ↔
      q.1 = 0 := by
    rw [Fin.ext_iff, Fin.val_zero, degIdxEquiv_symm_k, degIdxEquiv_symm_i_val]
    by_cases hq : q.1 = 0 <;> simp [hq]
  simp only [hcond]

private lemma clenshawLeftInv_row_zero (α a : ℝ) (n : ℕ) (s : Fin (3 * (2 * n + 1))) :
    clenshawLeftInv α a n 0 s =
      if s.1 = 2 * (2 * n + 1) then (jacGamma3 α a n 0)⁻¹ else 0 := by
  by_cases hn : n = 0
  · subst hn
    change (if (0 : ℕ) = 0 ∧ s.1 = 2 then (jacGamma3 α a 0 0)⁻¹
      else if (0 : ℕ) = 1 ∧ s.1 = 0 then (jacAlpha6 α a 0 0)⁻¹
      else if (0 : ℕ) = 2 ∧ s.1 = 1 then (jacBeta6 α a 0 0 0)⁻¹ else 0) = _
    simp
  · change (if n = 0 then
        (Matrix.of fun (r : Fin (2 * n + 3)) (j : Fin (3 * (2 * n + 1))) ↦
          if r.1 = 0 ∧ j.1 = 2 then (jacGamma3 α a 0 0)⁻¹
          else if r.1 = 1 ∧ j.1 = 0 then (jacAlpha6 α a 0 0)⁻¹
          else if r.1 = 2 ∧ j.1 = 1 then (jacBeta6 α a 0 0 0)⁻¹ else 0)
      else
        Matrix.of fun r j ↦
          if hr : r.1 < 2 * n + 1 then
            if j.1 = 2 * (2 * n + 1) + r.1 then
              (jacGamma3 α a n ((degIdxEquiv n).symm ⟨r.1, hr⟩).1.k)⁻¹
            else 0
          else if r.1 = 2 * n + 1 then clenshawEta0 α a n j
          else clenshawEta1 α a n j) 0 s = _
    simp only [hn, ↓reduceIte, Matrix.of_apply, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte,
      add_zero]
    have hk0 : ((degIdxEquiv n).symm ⟨0, Nat.zero_lt_succ _⟩).1.k = 0 := by
      rw [degIdxEquiv_symm_k]; rfl
    rw [hk0]

private lemma opClenshawMatB_row_zero (α a : ℝ) (n M : ℕ) (j : Fin (2 * n + 1)) :
    (j.1 ≠ 0 → opClenshawMatB α a n (truncJacXT α a M) (truncJacYT α a M)
      (truncJacZT α a M) 0 j = 0) ∧
    (j.1 = 0 → HasTruncBand (opClenshawMatB α a n (truncJacXT α a M)
      (truncJacYT α a M) (truncJacZT α a M) 0 j) 1 1 0 0) := by
  let s₀ : Fin (3 * (2 * n + 1)) := ⟨2 * (2 * n + 1), by omega⟩
  have hmul : opClenshawMatB α a n (truncJacXT α a M) (truncJacYT α a M) (truncJacZT α a M)
      0 j =
      ((clenshawLeftInv α a n) 0 s₀) •
        (algebraMap ℝ (TruncMat M) ((clenshawB α a n) s₀ j) -
          (opClenshawG n (truncJacXT α a M) (truncJacYT α a M) (truncJacZT α a M)) s₀ j) := by
    rw [opClenshawMatB_def, Matrix.mul_apply]
    rw [Finset.sum_eq_single s₀
      (fun s _ hne ↦ by
        have hs : s.1 ≠ 2 * (2 * n + 1) := fun h ↦ hne (Fin.ext h)
        simp [clenshawLeftInv_row_zero, hs])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [Matrix.sub_apply, Algebra.smul_def]
  have hB : clenshawB α a n s₀ j = if j.1 = 0 then jacGamma2 α a n 0 else 0 := by
    have hr0 : ¬ s₀.1 < 2 * n + 1 := by dsimp [s₀]; omega
    have hr1 : ¬ s₀.1 < 2 * (2 * n + 1) := by dsimp [s₀]; omega
    change stackThreeRows (jacBx α a n) (jacBy α a n) (jacBz α a n) s₀ j = _
    rw [stackThreeRows_def, Matrix.of_apply]
    simp only [hr0, ↓reduceDIte, hr1]
    have hidx : (⟨s₀.1 - 2 * (2 * n + 1), by dsimp [s₀]; omega⟩ : Fin (2 * n + 1)) =
        ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp [s₀]; omega)
    rw [hidx]
    exact jacZBlock_row_zero n n (jacGamma2 α a n) j
  have hG : opClenshawG n (truncJacXT α a M) (truncJacYT α a M) (truncJacZT α a M) s₀ j =
      if j.1 = 0 then truncJacZT α a M else 0 := by
    have hr0 : ¬ s₀.1 < 2 * n + 1 := by dsimp [s₀]; omega
    have hr1 : ¬ s₀.1 < 2 * (2 * n + 1) := by dsimp [s₀]; omega
    rw [opClenshawG_def, stackThreeRows_def, Matrix.of_apply]
    simp only [hr0, ↓reduceDIte, hr1]
    have hidx : (⟨s₀.1 - 2 * (2 * n + 1), by dsimp [s₀]; omega⟩ : Fin (2 * n + 1)) = 0 :=
      Fin.ext (by dsimp [s₀]; omega)
    rw [hidx, Matrix.diagonal_apply]
    by_cases hj : j.1 = 0
    · have h0j : (0 : Fin (2 * n + 1)) = j := Fin.ext hj.symm
      simp [hj, h0j]
    · have h0j : (0 : Fin (2 * n + 1)) ≠ j := fun h ↦ hj (congrArg Fin.val h).symm
      simp [hj, h0j]
  constructor
  · intro hj
    rw [hmul, hB, hG]
    simp [hj]
  · intro hj
    rw [hmul, hB, hG]
    simp only [hj, ↓reduceIte, Algebra.algebraMap_eq_smul_one]
    exact hasTruncBand_smul _ (hasTruncBand_sub
      (hasTruncBand_mono (hasTruncBand_smul _ hasTruncBand_one)
        (by omega) (by omega) (by omega) (by omega))
      (hasTruncBand_truncJacZT α a M))

private lemma opClenshawMatCNext_row_zero (α a : ℝ) (n M : ℕ) (j : Fin (2 * n + 1)) :
    (j.1 ≠ 0 → (opClenshawMatCNext α a n : Matrix _ _ (TruncMat M)) 0 j = 0) ∧
    (j.1 = 0 → HasTruncBand
      ((opClenshawMatCNext α a n : Matrix _ _ (TruncMat M)) 0 j) 0 0 0 0) := by
  let s₀ : Fin (3 * (2 * (n + 1) + 1)) := ⟨2 * (2 * (n + 1) + 1), by omega⟩
  have hc : clenshawMatCNext α a n 0 j =
      if j.1 = 0 then (jacGamma3 α a (n + 1) 0)⁻¹ * jacGamma1 α a (n + 1) 0 else 0 := by
    change (clenshawLeftInv α a (n + 1) * clenshawC α a (n + 1)) 0 j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single s₀
      (fun s _ hne ↦ by
        have hs : s.1 ≠ 2 * (2 * (n + 1) + 1) := fun h ↦ hne (Fin.ext h)
        simp [clenshawLeftInv_row_zero, hs])
      (fun h ↦ (h (Finset.mem_univ _)).elim), clenshawLeftInv_row_zero]
    simp only [show s₀.1 = 2 * (2 * (n + 1) + 1) by rfl, ↓reduceIte]
    have hr0 : ¬ s₀.1 < 2 * (n + 1) + 1 := by dsimp [s₀]; omega
    have hr1 : ¬ s₀.1 < 2 * (2 * (n + 1) + 1) := by dsimp [s₀]; omega
    have hC : clenshawC α a (n + 1) s₀ j = if j.1 = 0 then jacGamma1 α a (n + 1) 0 else 0 := by
      change stackThreeRows (jacCx α a (n + 1)) (jacCy α a (n + 1)) (jacCz α a (n + 1)) s₀ j = _
      rw [stackThreeRows_def, Matrix.of_apply]
      simp only [hr0, ↓reduceDIte, hr1]
      have hidx : (⟨s₀.1 - 2 * (2 * (n + 1) + 1), by dsimp [s₀]; omega⟩ :
          Fin (2 * (n + 1) + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp [s₀]; omega)
      rw [hidx, jacCz_def]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact jacZBlock_row_zero (n + 1) n (jacGamma1 α a (n + 1)) j
    rw [hC]
    split_ifs <;> simp
  rw [opClenshawMatCNext_def, Matrix.map_apply, hc]
  constructor
  · intro hj; simp [hj]
  · intro hj; simp only [hj, ↓reduceIte, Algebra.algebraMap_eq_smul_one]
    exact hasTruncBand_smul _ hasTruncBand_one

private lemma opClenshawVec_radial (α a : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (hv : ∀ n (p : Fin (2 * n + 1)), p.1 ≠ 0 → v n p = 0) :
    ∀ d n : ℕ, Nv + 1 - n = d → ∀ j : Fin (2 * n + 1),
      (j.1 ≠ 0 → opClenshawVec α a Nv v (truncJacXT α a M) (truncJacYT α a M)
        (truncJacZT α a M) n j = 0) ∧
      (j.1 = 0 → HasTruncBand (opClenshawVec α a Nv v (truncJacXT α a M) (truncJacYT α a M)
        (truncJacZT α a M) n j) (Nv - n) (Nv - n) 0 0) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro n hd j
    rw [opClenshawVec_def]
    split_ifs with hn
    · have ih1 := ih (Nv + 1 - (n + 1)) (by omega) (n + 1) rfl
      have ih2 := ih (Nv + 1 - (n + 2)) (by omega) (n + 2) rfl
      let r0_1 : Fin (2 * n + 3) := 0
      let r0_2 : Fin (2 * (n + 2) + 1) := 0
      have hBsum : (opClenshawVec α a Nv v (truncJacXT α a M) (truncJacYT α a M)
            (truncJacZT α a M) (n + 1) ᵥ* opClenshawMatB α a n (truncJacXT α a M)
            (truncJacYT α a M) (truncJacZT α a M)) j =
          opClenshawVec α a Nv v (truncJacXT α a M) (truncJacYT α a M)
            (truncJacZT α a M) (n + 1) 0 *
            opClenshawMatB α a n (truncJacXT α a M) (truncJacYT α a M)
              (truncJacZT α a M) 0 j := by
        change (∑ r : Fin (2 * n + 3), opClenshawVec α a Nv v _ _ _ (n + 1) r *
            opClenshawMatB α a n _ _ _ r j) = _
        exact Finset.sum_eq_single r0_1
          (fun r _ hne ↦ by
            have hr : r.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
            rw [(ih1 r).1 hr, zero_mul])
          (fun h ↦ (h (Finset.mem_univ _)).elim)
      have hCsum : (opClenshawVec α a Nv v (truncJacXT α a M) (truncJacYT α a M)
            (truncJacZT α a M) (n + 2) ᵥ*
            (opClenshawMatCNext α a n : Matrix _ _ (TruncMat M))) j =
          opClenshawVec α a Nv v (truncJacXT α a M) (truncJacYT α a M)
            (truncJacZT α a M) (n + 2) 0 *
            (opClenshawMatCNext α a n : Matrix _ _ (TruncMat M)) 0 j := by
        change (∑ r : Fin (2 * (n + 2) + 1), opClenshawVec α a Nv v _ _ _ (n + 2) r *
            (opClenshawMatCNext α a n : Matrix _ _ (TruncMat M)) r j) = _
        exact Finset.sum_eq_single r0_2
          (fun r _ hne ↦ by
            have hr : r.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
            rw [(ih2 r).1 hr, zero_mul])
          (fun h ↦ (h (Finset.mem_univ _)).elim)
      rw [opClenshawStep_def, Pi.sub_apply, Pi.sub_apply, hBsum, hCsum]
      constructor
      · intro hj
        have hb0 := (opClenshawMatB_row_zero α a n M j).1 hj
        have hc0 := (opClenshawMatCNext_row_zero α a n M j).1 hj
        rw [hv n j hj, map_zero, hb0, hc0, mul_zero, mul_zero, sub_zero, sub_zero]
      · intro hj
        have h0 : HasTruncBand (algebraMap ℝ (TruncMat M) (v n j)) (Nv - n) (Nv - n) 0 0 := by
          rw [Algebra.algebraMap_eq_smul_one]
          exact hasTruncBand_mono (hasTruncBand_smul _ hasTruncBand_one)
            (by omega) (by omega) (by omega) (by omega)
        have hB : HasTruncBand (opClenshawVec α a Nv v (truncJacXT α a M) (truncJacYT α a M)
              (truncJacZT α a M) (n + 1) 0 *
            opClenshawMatB α a n (truncJacXT α a M) (truncJacYT α a M)
              (truncJacZT α a M) 0 j) (Nv - n) (Nv - n) 0 0 := by
          by_cases hnN : n = Nv
          · have hgt : opClenshawVec α a Nv v (truncJacXT α a M) (truncJacYT α a M)
                (truncJacZT α a M) (n + 1) 0 = 0 :=
              congrFun (opClenshawVec_of_gt α a Nv v _ _ _ (by omega : Nv < n + 1)) 0
            rw [hgt, zero_mul]; exact hasTruncBand_zero _ _ _ _
          · have h1 := hasTruncBand_mul ((ih1 r0_1).2 rfl)
              ((opClenshawMatB_row_zero α a n M j).2 hj)
            exact hasTruncBand_mono h1 (by omega) (by omega) (by omega) (by omega)
        have hC : HasTruncBand (opClenshawVec α a Nv v (truncJacXT α a M) (truncJacYT α a M)
              (truncJacZT α a M) (n + 2) 0 *
            (opClenshawMatCNext α a n : Matrix _ _ (TruncMat M)) 0 j)
            (Nv - n) (Nv - n) 0 0 :=
          hasTruncBand_mono
            (hasTruncBand_mul ((ih2 r0_2).2 rfl) ((opClenshawMatCNext_row_zero α a n M j).2 hj))
            (by omega) (by omega) (by omega) (by omega)
        exact hasTruncBand_sub (hasTruncBand_sub h0 hB) hC
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hasTruncBand_zero _ _ _ _⟩

/-- When $v$ is radially symmetric ($v(x, y, z) = v(z)$, i.e. supported solely on Fourier mode
$k = 0$), `opClenshawMat` has sub-block bandwidths `(0, 0)` in `TruncIdx M`. -/
theorem hasTruncBand_opClenshawMat_of_radial (α a : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (hv : ∀ n (p : Fin (2 * n + 1)), p.1 ≠ 0 → v n p = 0) :
    HasTruncBand (opClenshawMat α a Nv M v) Nv Nv 0 0 := by
  have h0 := (opClenshawVec_radial α a Nv M v hv (Nv + 1) 0 rfl 0).2 rfl
  rw [Nat.sub_zero] at h0
  change HasTruncBand (opClenshawEval α a Nv v (truncJacXT α a M)
    (truncJacYT α a M) (truncJacZT α a M)) Nv Nv 0 0
  rw [opClenshawEval_def]
  exact hasTruncBand_smul Y0 h0

/-- For a radially symmetric potential $v(x, y, z) = v(z)$, `opHelmholtzTruncMat` satisfies
`HasTruncBand (Nv + 1) (Nv + 1) 0 0` (§5.2, Figure `\label{fig:complexity}`). -/
theorem hasTruncBand_opHelmholtzTruncMat_of_radial {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (k : ℝ) (Nv M : ℕ) (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ)
    (hv : ∀ n (p : Fin (2 * n + 1)), p.1 ≠ 0 → v n p = 0) :
    HasTruncBand (opHelmholtzTruncMat α k Nv M v) (Nv + 1) (Nv + 1) 0 0 := by
  rw [opHelmholtzTruncMat_eq_add]
  refine hasTruncBand_add
    (hasTruncBand_mono (hasTruncBand_laplaceW1_trunc hα0 hα1 M)
      (by omega) (by omega) (by omega) (by omega))
    (hasTruncBand_smul _ ?_)
  have h1 := hasTruncBand_mul
    (hasTruncBand_mul (hasTruncBand_convert_trunc hα0 hα1 M)
      (hasTruncBand_opClenshawMat_of_radial α 0 Nv M v hv))
    (hasTruncBand_weightedConvert_trunc hα0 hα1 M)
  exact hasTruncBand_mono h1 (by omega) (by omega) (by omega) (by omega)

/-- Radial banded-block-banded sparsity `(Nv + 1, Nv + 1)`, `(0, 0)` in `TruncIdx M`. -/
theorem opHelmholtzTruncMat_radial_sparsity {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (k : ℝ) (Nv M : ℕ) (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ)
    (hv : ∀ n (p : Fin (2 * n + 1)), p.1 ≠ 0 → v n p = 0) :
    IsBandedBlockBanded (truncBlock (opHelmholtzTruncMat α k Nv M v)) (Nv + 1) (Nv + 1) 0 0 :=
  hasTruncBand_iff_isBandedBlockBanded _ (Nv + 1) (Nv + 1) 0 0
    (hasTruncBand_opHelmholtzTruncMat_of_radial hα0 hα1 k Nv M v hv)

/-- Complete Fourier-mode and parity decoupling for radially symmetric potentials
$v(x, y, z) = v(z)$ (§5.2, Figure `\label{fig:complexity}`): `opHelmholtzModeMat` is
block-diagonal across Fourier modes `m : Fin (M + 1)`, preserves parity within each nonzero mode,
and has bandwidth `(2 * (Nv + 1), 2 * (Nv + 1))` on every diagonal mode block. -/
theorem opHelmholtzModeMat_radial_decouples {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (k : ℝ) (Nv M : ℕ) (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ)
    (hv : ∀ n (p : Fin (2 * n + 1)), p.1 ≠ 0 → v n p = 0) :
    (∀ r c : ModeIdx M, opHelmholtzModeMat α k Nv M v r c ≠ 0 →
      r.1 = c.1 ∧ (r.1.1 ≠ 0 → r.2.1 % 2 = c.2.1 % 2)) ∧
    (∀ m : Fin (M + 1),
      HasBandwidth (Matrix.of fun p q ↦ opHelmholtzModeMat α k Nv M v ⟨m, p⟩ ⟨m, q⟩)
        (2 * (Nv + 1)) (2 * (Nv + 1))) := by
  have htr := hasTruncBand_opHelmholtzTruncMat_of_radial hα0 hα1 k Nv M v hv
  have hentry : ∀ r c : ModeIdx M, opHelmholtzModeMat α k Nv M v r c ≠ 0 →
      r.1 = c.1 ∧ (r.1.1 ≠ 0 → r.2.1 % 2 = c.2.1 % 2) ∧
        -(Nv + 1 : ℤ) ≤ (modeEntryDeg c.1.1 c.2.1 : ℤ) - (modeEntryDeg r.1.1 r.2.1 : ℤ) ∧
        (modeEntryDeg c.1.1 c.2.1 : ℤ) - (modeEntryDeg r.1.1 r.2.1 : ℤ) ≤ (Nv + 1 : ℤ) := by
    intro r c hne
    let tr := (degToModeEquiv M).symm r
    let tc := (degToModeEquiv M).symm c
    have htr_eq : degToModeEquiv M tr = r := (degToModeEquiv M).apply_symm_apply r
    have htc_eq : degToModeEquiv M tc = c := (degToModeEquiv M).apply_symm_apply c
    have hband := htr tr tc (by
      simpa only [opHelmholtzTruncMat_def, Matrix.submatrix_apply, htr_eq, htc_eq] using hne)
    have hsub : tr.2.1 = tc.2.1 := by omega
    have hrc := degToModeEquiv_coords tr
    have hcc := degToModeEquiv_coords tc
    rw [htr_eq] at hrc
    rw [htc_eq] at hcc
    have hk_eq : r.1.1 = c.1.1 := by
      rw [hrc.1, hcc.1, degIdxEquiv_symm_k, degIdxEquiv_symm_k, hsub]
    have hi_eq : ((degIdxEquiv tr.1.1).symm tr.2).1.i = ((degIdxEquiv tc.1.1).symm tc.2).1.i := by
      apply Fin.ext
      rw [degIdxEquiv_symm_i_val, degIdxEquiv_symm_i_val, hsub]
    refine ⟨Fin.ext hk_eq, fun hr0 ↦ ?_, by omega, by omega⟩
    have hc0 : c.1.1 ≠ 0 := hk_eq ▸ hr0
    rw [(hrc.2.2.2.2 hr0).2, (hcc.2.2.2.2 hc0).2]
    exact congrArg Fin.val hi_eq
  refine ⟨fun r c hne ↦ ⟨(hentry r c hne).1, (hentry r c hne).2.1⟩, fun m p q hne ↦ ?_⟩
  have he := hentry ⟨m, p⟩ ⟨m, q⟩ (by simpa using hne)
  by_cases hm0 : m.1 = 0
  · have h1 := he.2.2.1
    have h2 := he.2.2.2
    simp only [modeEntryDeg_def, hm0, ↓reduceIte] at h1 h2
    omega
  · have hpar : p.1 % 2 = q.1 % 2 := he.2.1 hm0
    have h1 := he.2.2.1
    have h2 := he.2.2.2
    simp only [modeEntryDeg_def, hm0, ↓reduceIte] at h1 h2
    omega

end Papers.arxiv_2012_11493
