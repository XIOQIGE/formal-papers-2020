module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Glover and Mark Kempton,
   "Spectral properties of the non-backtracking matrix of a graph", arXiv:2011.09385 (v1),
   https://arxiv.org/abs/2011.09385. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2011_09385.Constructions
public import Papers.arxiv_2011_09385.Defs

import PaperLib.Analysis.Matrix.Perturbation
import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.RootsOfUnity.Complex
import Papers.arxiv_2011_09385.RegularIrreducible
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Section 3.2 Spectra of Cycles, Pendant-Cycle Amalgamations, and Pinwheel Graphs

Formalization of Section 3.2 of Cory Glover and Mark Kempton, *Spectral properties of the
non-backtracking matrix of a graph* (`arXiv:2011.09385v1`), together with counterexamples and
sharp complex-root repairs for Theorems 3.4 and 3.5, proved under standard Lean axioms strictly
inside `namespace Papers.arxiv_2011_09385`.

## Main declarations
- **Lemma 3.3**: `Papers.arxiv_2011_09385.directedCycleMatrix_mulVec_pow`,
  `Papers.arxiv_2011_09385.charpoly_directedCycleMatrix`,
  `Papers.arxiv_2011_09385.spectrum_directedCycleMatrix_complex`,
  `Papers.arxiv_2011_09385.spectrum_directedCycleMatrix_complex_eq_range`.
- **Theorem 3.4**: `Papers.arxiv_2011_09385.cycleDartEquiv`,
  `Papers.arxiv_2011_09385.reindex_nonBacktrackingMatrix_cycleGraph`,
  `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_cycleGraph`,
  `Papers.arxiv_2011_09385.rootMultiplicity_charpoly_nonBacktrackingMatrix_cycleGraph`,
  `Papers.arxiv_2011_09385.spectrum_nonBacktrackingMatrix_cycleGraph_complex`,
  `Papers.arxiv_2011_09385.realSpectralRadius_nonBacktrackingMatrix_cycleGraph`,
  `Papers.arxiv_2011_09385.erratum_mem_spectrum_nonBacktrackingMatrix_cycleGraph`,
  `Papers.arxiv_2011_09385.erratum_mem_spectrum_nonBacktrackingMatrix_cycleGraph_three`.
- **Theorem 3.5**:
  `Papers.arxiv_2011_09385.exp_mem_spectrum_nonBacktrackingMatrix_wedgeSum_cycleGraph`,
  `Papers.arxiv_2011_09385.erratum_mem_spectrum_nonBacktrackingMatrix_wedgeSum_K3_C3`.
- **Corollary 3.5.1**: `Papers.arxiv_2011_09385.petalVert`,
  `Papers.arxiv_2011_09385.pinwheelDartEquiv`,
  `Papers.arxiv_2011_09385.pinwheelGraphOneIsoCycle`,
  `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_pinwheelGraph`,
  `Papers.arxiv_2011_09385.rootMultiplicity_charpoly_nonBacktrackingMatrix_pinwheelGraph`,
  `Papers.arxiv_2011_09385.rootMultiplicity_exp_one_charpoly_pinwheelGraph`,
  `Papers.arxiv_2011_09385.rootMultiplicity_exp_neg_one_charpoly_pinwheelGraph`,
  `Papers.arxiv_2011_09385.rootMultiplicity_pow_eq_charpoly_pinwheelGraph`,
  `Papers.arxiv_2011_09385.rootMultiplicity_exp_one_charpoly_pinwheelGraph_one`,
  `Papers.arxiv_2011_09385.mem_spectrum_nonBacktrackingMatrix_pinwheelGraph_complex_iff`,
  `Papers.arxiv_2011_09385.spectrum_nonBacktrackingMatrix_pinwheelGraph_complex`,
  `Papers.arxiv_2011_09385.spectrum_nonBacktrackingMatrix_pinwheelGraph_one_complex`,
  `Papers.arxiv_2011_09385.isIrreducible_nonBacktrackingMatrix_pinwheelGraph`,
  `Papers.arxiv_2011_09385.realSpectralRadius_nonBacktrackingMatrix_pinwheelGraph`.

## Source correspondence

`arXiv:2011.09385v1` (`draft.tex:285-456`):
- Lemma 3.3 (`draft.tex:292-296`): `directedCycleMatrix_mulVec_pow`,
  `charpoly_directedCycleMatrix`, `spectrum_directedCycleMatrix_complex`,
  `spectrum_directedCycleMatrix_complex_eq_range`.
- Theorem 3.4 (`draft.tex:302-305`): `cycleDartEquiv`,
  `reindex_nonBacktrackingMatrix_cycleGraph`, `charpoly_nonBacktrackingMatrix_cycleGraph`,
  `rootMultiplicity_charpoly_nonBacktrackingMatrix_cycleGraph`,
  `spectrum_nonBacktrackingMatrix_cycleGraph_complex`,
  `realSpectralRadius_nonBacktrackingMatrix_cycleGraph`.
- Theorem 3.5 (`draft.tex:350-353`, Fig 2):
  `exp_mem_spectrum_nonBacktrackingMatrix_wedgeSum_cycleGraph`.
- Corollary 3.5.1 (`draft.tex:400-403`, Fig 3): `petalVert`, `pinwheelDartEquiv`,
  `pinwheelGraphOneIsoCycle`, `charpoly_nonBacktrackingMatrix_pinwheelGraph`,
  `rootMultiplicity_charpoly_nonBacktrackingMatrix_pinwheelGraph`,
  `rootMultiplicity_exp_one_charpoly_pinwheelGraph`,
  `rootMultiplicity_exp_neg_one_charpoly_pinwheelGraph`,
  `rootMultiplicity_pow_eq_charpoly_pinwheelGraph`,
  `rootMultiplicity_exp_one_charpoly_pinwheelGraph_one`,
  `mem_spectrum_nonBacktrackingMatrix_pinwheelGraph_complex_iff`,
  `spectrum_nonBacktrackingMatrix_pinwheelGraph_complex`,
  `spectrum_nonBacktrackingMatrix_pinwheelGraph_one_complex`,
  `isIrreducible_nonBacktrackingMatrix_pinwheelGraph`,
  `realSpectralRadius_nonBacktrackingMatrix_pinwheelGraph`.

## Formalization notes
- **Theorem 3.4 (`draft.tex:303`)**: The literal eigenvalue formula `e^{2πj/n}` omits the
  imaginary unit `i`; the true eigenvalues are `e^{2πij/n}`, whereas `exp(2π/3) ∉ σ(B(C_3))`
  (`erratum_mem_spectrum_nonBacktrackingMatrix_cycleGraph_three`) and `exp(2πj/n) ∉ σ(B(C_n))` for
  all `n ≥ 3, j ≥ 1`.
- **Theorem 3.5 (`draft.tex:352`)**: The literal formula `e^{2πj/n} ∈ σ(B)` omits `i`; on
  `wedgeSum (completeGraph (Fin 3)) (cycleGraph 3) 0 0`, Gershgorin row sums are at most `3 <
  exp(2π/3)`, so `exp(2π/3) ∉ σ(B)` (`erratum_mem_spectrum_nonBacktrackingMatrix_wedgeSum_K3_C3`).
-/

public section

namespace Papers.arxiv_2011_09385

open Finset Matrix SimpleGraph
open scoped Polynomial

/-! ### 1. Directed Cycles (Lemma 3.3) -/

section DirectedCycles

/-- Explicit eigenvector property for `directedCycleMatrix R n` at any `z` with `z ^ n = 1`. -/
theorem directedCycleMatrix_mulVec_pow {R : Type*} [CommSemiring R] {n : ℕ} (hn : 1 ≤ n)
    {z : R} (hz : z ^ n = 1) :
    directedCycleMatrix R n *ᵥ (fun m : Fin n ↦ z ^ (m : ℕ)) =
      z • (fun m : Fin n ↦ z ^ (m : ℕ)) := by
  ext m
  rw [directedCycleMatrix_mulVec_apply hn, Pi.smul_apply, smul_eq_mul]
  by_cases hm : m.val + 1 < n
  · dsimp only; rw [Nat.mod_eq_of_lt hm, pow_succ']
  · have hlast : m.val + 1 = n := by omega
    have hval : (m.val + 1) % n = 0 := by rw [hlast, Nat.mod_self]
    have hpow : z ^ (m.val + 1) = z ^ n := congrArg (z ^ ·) hlast
    dsimp only; rw [hval, pow_zero, ← hz, ← hpow, pow_succ']

private lemma directedCycleMatrix_eq_rowCirculant {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    directedCycleMatrix R n = Matrix.rowCirculant (Pi.single ⟨1, by omega⟩ (1 : R)) := by
  have : NeZero n := ⟨by omega⟩
  let one : Fin n := ⟨1, by omega⟩
  ext i j
  rw [directedCycleMatrix_apply, Matrix.rowCirculant_apply, Pi.single_apply]
  have h1 : j.val = (i.val + 1) % n ↔ j = i + one := by rw [Fin.ext_iff, Fin.val_add]
  have h2 : j = i + one ↔ j - i = one :=
    ⟨fun h ↦ by rw [h, add_sub_cancel_left], fun h ↦ by rw [← h, add_sub_cancel]⟩
  have hiff := h1.trans h2
  by_cases h : j.val = (i.val + 1) % n
  · simp [h, hiff.mp h, one]
  · have h' : j - i ≠ one := mt hiff.mpr h
    simp [h, h', one]

private lemma charpoly_directedCycleMatrix_complex {n : ℕ} (hn : 1 ≤ n) :
    (directedCycleMatrix ℂ n).charpoly = Polynomial.X ^ n - 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 : directedCycleMatrix ℂ 1 = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [directedCycleMatrix_apply]
    rw [h1, Matrix.charpoly_one, Fintype.card_fin, pow_one, pow_one]
  · have : NeZero n := ⟨by omega⟩
    have hε : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
      Complex.isPrimitiveRoot_exp n (by omega)
    have heq : ∀ t : ℂ, (directedCycleMatrix ℂ n).charpoly.eval t =
        (Polynomial.X ^ n - 1 : ℂ[X]).eval t := by
      intro t
      have hsc : Matrix.scalar (Fin n) t = t • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [Matrix.eval_charpoly, hsc, directedCycleMatrix_eq_rowCirculant hn2]
      have hmat : t • (1 : Matrix (Fin n) (Fin n) ℂ) -
          Matrix.rowCirculant (Pi.single ⟨1, by omega⟩ (1 : ℂ)) =
          Matrix.rowCirculant (Pi.single (0 : Fin n) t - Pi.single ⟨1, by omega⟩ (1 : ℂ)) := by
        rw [Matrix.rowCirculant_sub]; congr 1
        ext i j; by_cases hij : i = j
        · subst hij; simp [Matrix.rowCirculant_apply]
        · simp [Matrix.one_apply_ne hij, Matrix.rowCirculant_apply, sub_ne_zero.mpr (Ne.symm hij)]
      rw [hmat, Matrix.det_rowCirculant_eq_prod_eval hε]
      have hcirc : ∀ j : Fin n,
          (Matrix.circulantPoly (Pi.single (0 : Fin n) t -
              Pi.single ⟨1, by omega⟩ (1 : ℂ))).eval
              ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j : ℕ)) =
            t - (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j : ℕ) := fun j ↦ by
        rw [Matrix.circulantPoly_sub, Polynomial.eval_sub, Matrix.eval_circulantPoly,
          Matrix.eval_circulantPoly]
        simp [Pi.single_apply]
      simp_rw [hcirc]
      have hprod := congrArg (Polynomial.eval t)
        (Polynomial.X_pow_sub_one_eq_prod (by omega : 0 < n) hε)
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_prod, Polynomial.eval_C] at hprod ⊢
      rw [hprod]
      refine Finset.prod_bij (fun j _ ↦ (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j : ℕ))
        ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j _
        rw [Polynomial.mem_nthRootsFinset (by omega : 0 < n), ← pow_mul, mul_comm (j : ℕ) n,
          pow_mul, hε.pow_eq_one, one_pow]
      · intro j₁ _ j₂ _ h
        exact Fin.ext (hε.pow_inj j₁.isLt j₂.isLt h)
      · intro ζ hζ
        rw [Polynomial.mem_nthRootsFinset (by omega : 0 < n)] at hζ
        obtain ⟨k, hk, rfl⟩ := hε.eq_pow_of_pow_eq_one hζ
        exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
    exact Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.infinite_univ_iff.mpr (inferInstance : Infinite ℂ)).mono fun x _ ↦ heq x)

/-- Characteristic polynomial of `directedCycleMatrix R n` for `1 ≤ n` over any commutative ring
`R`: `(directedCycleMatrix R n).charpoly = Polynomial.X ^ n - 1`. -/
theorem charpoly_directedCycleMatrix (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (directedCycleMatrix R n).charpoly = Polynomial.X ^ n - 1 := by
  have hint : (directedCycleMatrix ℤ n).charpoly = Polynomial.X ^ n - 1 := by
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [← Matrix.charpoly_map, map_directedCycleMatrix, charpoly_directedCycleMatrix_complex hn,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  calc (directedCycleMatrix R n).charpoly
      = ((directedCycleMatrix ℤ n).map (Int.castRingHom R)).charpoly := by
          rw [map_directedCycleMatrix]
    _ = ((directedCycleMatrix ℤ n).charpoly).map (Int.castRingHom R) := Matrix.charpoly_map _ _
    _ = (Polynomial.X ^ n - 1 : ℤ[X]).map (Int.castRingHom R) := by rw [hint]
    _ = Polynomial.X ^ n - 1 := by
          rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]

/-- Complex spectrum of `directedCycleMatrix ℂ n` for `1 ≤ n`: `{z : ℂ | z ^ n = 1}`. -/
theorem spectrum_directedCycleMatrix_complex {n : ℕ} (hn : 1 ≤ n) :
    spectrum ℂ (directedCycleMatrix ℂ n) = {z : ℂ | z ^ n = 1} := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_directedCycleMatrix ℂ hn]
  simp [sub_eq_zero]

private lemma exp_two_pi_mul_I_div_pow_nat {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (Complex.exp (2 * Real.pi * Complex.I * j / n)) ^ n = 1 := by
  rw [← Complex.exp_nat_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℂ) * (2 * Real.pi * Complex.I * j / n) =
      (j : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn0]
  rw [hmul, Complex.exp_nat_mul_two_pi_mul_I]

/-- Complex spectrum of `directedCycleMatrix ℂ n` for `1 ≤ n` as the range of
`j ↦ Complex.exp (2 * Real.pi * Complex.I * j / n)`. -/
theorem spectrum_directedCycleMatrix_complex_eq_range {n : ℕ} (hn : 1 ≤ n) :
    spectrum ℂ (directedCycleMatrix ℂ n) =
      Set.range (fun j : Fin n ↦ Complex.exp (2 * Real.pi * Complex.I * j / n)) := by
  have : NeZero n := ⟨by omega⟩
  rw [spectrum_directedCycleMatrix_complex hn]
  have hε := Complex.isPrimitiveRoot_exp n (by omega)
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hz
    obtain ⟨k, hk, rfl⟩ := hε.eq_pow_of_pow_eq_one hz
    refine ⟨⟨k, hk⟩, ?_⟩
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  · rintro ⟨j, rfl⟩
    exact exp_two_pi_mul_I_div_pow_nat hn j

end DirectedCycles

/-! ### 2. Cycle Graph Spectrum and Erratum 2a (Theorem 3.4) -/

section CycleGraphSpectrum

private lemma rootMultiplicity_X_pow_sub_C_complex {k : ℕ} (hk : 1 ≤ k) {c : ℂ} (hc : c ≠ 0)
    (μ : ℂ) :
    (Polynomial.X ^ k - Polynomial.C c).rootMultiplicity μ = if μ ^ k = c then 1 else 0 := by
  by_cases hμ : μ ^ k = c
  · simp only [hμ, ↓reduceIte]
    have hp0 : (Polynomial.X ^ k - Polynomial.C c : ℂ[X]) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero (by omega) c
    have hroot : (Polynomial.X ^ k - Polynomial.C c : ℂ[X]).IsRoot μ := by
      simp [Polynomial.IsRoot.def, hμ]
    have hge : 1 ≤ (Polynomial.X ^ k - Polynomial.C c).rootMultiplicity μ :=
      (Polynomial.rootMultiplicity_pos hp0).mpr hroot
    have hle : (Polynomial.X ^ k - Polynomial.C c).rootMultiplicity μ ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (Polynomial.X ^ k - Polynomial.C c).rootMultiplicity μ := by omega
      have hdvd : (Polynomial.X - Polynomial.C μ) ^ 2 ∣ (Polynomial.X ^ k - Polynomial.C c) :=
        (pow_dvd_pow _ h2).trans (Polynomial.pow_rootMultiplicity_dvd _ μ)
      rcases hdvd with ⟨q, hq⟩
      have hderiv := congrArg Polynomial.derivative hq
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        sub_zero, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        mul_one] at hderiv
      have heval := congrArg (Polynomial.eval μ) hderiv
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_C, sub_self] at heval
      norm_num at heval
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hμ; exact hc hμ.symm
      rcases heval with h | ⟨rfl, _⟩
      · exact hk0 (Nat.cast_eq_zero.mpr h)
      · exact hμ0 rfl
    omega
  · simp only [hμ, ↓reduceIte]
    exact Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def, sub_eq_zero, hμ])

private lemma cycleGraph_adj_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) :
    (cycleGraph n).Adj u (u - 1) := by
  simpa using (TauCeti.cycleGraph_adj_add_one hn (u - 1)).symm

private lemma cycleGraph_sub_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n)
    (h1 : b = a + 1) (h2 : a = b + 1) : False := by
  have h1v : (1 : Fin n).val = 1 := Fin.val_one_of_two_le (by omega)
  have hb := congrArg Fin.val h1; rw [Fin.val_add, h1v] at hb
  have ha := congrArg Fin.val h2; rw [Fin.val_add, h1v] at ha
  have ha_lt := a.isLt; have hb_lt := b.isLt
  by_cases ha1 : a.val + 1 < n <;> by_cases hb1 : b.val + 1 < n
  · rw [Nat.mod_eq_of_lt ha1] at hb; rw [Nat.mod_eq_of_lt hb1] at ha; omega
  · have hb_eq : b.val + 1 = n := by omega
    rw [hb_eq, Nat.mod_self] at ha; rw [Nat.mod_eq_of_lt ha1] at hb; omega
  · have ha_eq : a.val + 1 = n := by omega
    rw [ha_eq, Nat.mod_self] at hb; rw [Nat.mod_eq_of_lt hb1] at ha; omega
  · have ha_eq : a.val + 1 = n := by omega
    have hb_eq : b.val + 1 = n := by omega
    rw [ha_eq, Nat.mod_self] at hb; rw [hb_eq, Nat.mod_self] at ha; omega

/-- Canonical equivalence `(cycleGraph n).Dart ≃ Fin n ⊕ Fin n` for `3 ≤ n` splitting the
cycle darts into the forward directed cycle `v₀ + i ↦ v₀ + (i + 1)` (`Sum.inl`) and backward
directed cycle `v₀ - i ↦ v₀ - (i + 1)` (`Sum.inr`). -/
def cycleDartEquiv {n : ℕ} (v₀ : Fin n) (hn : 3 ≤ n) :
    (cycleGraph n).Dart ≃ Fin n ⊕ Fin n :=
  have : NeZero n := ⟨by omega⟩
  { toFun := fun d ↦
      if d.snd = d.fst + 1 then Sum.inl (d.fst - v₀) else Sum.inr (v₀ - d.fst)
    invFun := fun
      | .inl i => ⟨(v₀ + i, v₀ + (i + 1)), by
          simpa [add_assoc] using TauCeti.cycleGraph_adj_add_one hn (v₀ + i)⟩
      | .inr i => ⟨(v₀ - i, v₀ - (i + 1)), by
          simpa [sub_add_eq_sub_sub] using cycleGraph_adj_sub_one hn (v₀ - i)⟩
    left_inv := fun d ↦ by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj d.adj with hfwd | hrev
      · simp only [hfwd, ↓reduceIte]
        ext <;> simp [hfwd, ← add_assoc]
      · have hnot : ¬ (d.snd = d.fst + 1) := fun h ↦ cycleGraph_sub_ne_add_one hn d.fst d.snd h hrev
        simp only [hnot, ↓reduceIte]
        ext
        · simp
        · simp [sub_add_eq_sub_sub, hrev]
    right_inv := by
      rintro (i | i)
      · dsimp only
        have hadd : v₀ + (i + 1) = v₀ + i + 1 := (add_assoc v₀ i 1).symm
        simp only [hadd, ↓reduceIte, add_sub_cancel_left]
      · dsimp only
        have hnot : ¬ (v₀ - (i + 1) = v₀ - i + 1) := fun h ↦
          cycleGraph_sub_ne_add_one hn (v₀ - i) (v₀ - (i + 1)) h
            (by rw [sub_add_eq_sub_sub, sub_add_cancel])
        simp only [hnot, ↓reduceIte, sub_sub_cancel] }

@[simp, grind =] theorem cycleDartEquiv_symm_inl_fst {n : ℕ} (v₀ : Fin n) (hn : 3 ≤ n)
    (i : Fin n) : ((cycleDartEquiv v₀ hn).symm (Sum.inl i)).fst = v₀ + i := by rfl

@[simp, grind =] theorem cycleDartEquiv_symm_inl_snd {n : ℕ} [NeZero n] (v₀ : Fin n) (hn : 3 ≤ n)
    (i : Fin n) : ((cycleDartEquiv v₀ hn).symm (Sum.inl i)).snd = v₀ + (i + 1) := by rfl

@[simp, grind =] theorem cycleDartEquiv_symm_inr_fst {n : ℕ} (v₀ : Fin n) (hn : 3 ≤ n)
    (i : Fin n) : ((cycleDartEquiv v₀ hn).symm (Sum.inr i)).fst = v₀ - i := by rfl

@[simp, grind =] theorem cycleDartEquiv_symm_inr_snd {n : ℕ} [NeZero n] (v₀ : Fin n) (hn : 3 ≤ n)
    (i : Fin n) : ((cycleDartEquiv v₀ hn).symm (Sum.inr i)).snd = v₀ - (i + 1) := by rfl

/-- **Theorem 3.4 (block-diagonalization)**: for `3 ≤ n`, reindexing
`nonBacktrackingMatrix (cycleGraph n) R` along `cycleDartEquiv v₀ hn` yields the block-diagonal
matrix `fromBlocks (directedCycleMatrix R n) 0 0 (directedCycleMatrix R n)`. -/
theorem reindex_nonBacktrackingMatrix_cycleGraph (R : Type*) [Zero R] [One R] {n : ℕ}
    (v₀ : Fin n) (hn : 3 ≤ n) :
    (nonBacktrackingMatrix (cycleGraph n) R).reindex
        (cycleDartEquiv v₀ hn) (cycleDartEquiv v₀ hn) =
      Matrix.fromBlocks (directedCycleMatrix R n) 0 0 (directedCycleMatrix R n) := by
  have : NeZero n := ⟨by omega⟩
  have hadj : ∀ i j : Fin n,
      (j.val = (i.val + 1) % n ↔ j = i + 1) := fun i j ↦ by
    rw [Fin.ext_iff, Fin.val_add]
    have h1 : (1 : Fin n).val = 1 := Fin.val_one_of_two_le (by omega)
    rw [h1]
  ext (i | i) (j | j)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, nonBacktrackingMatrix_apply,
      cycleDartEquiv_symm_inl_fst, cycleDartEquiv_symm_inl_snd, Matrix.fromBlocks_apply₁₁,
      directedCycleMatrix_apply, hadj]
    have h1 : v₀ + (i + 1) = v₀ + j ↔ j = i + 1 :=
      ⟨fun h ↦ (add_left_cancel h).symm, fun h ↦ by rw [h]⟩
    have h2 : j = i + 1 → v₀ + i ≠ v₀ + (j + 1) := fun hj heq ↦
      cycleGraph_sub_ne_add_one hn (v₀ + i) (v₀ + (i + 1)) (add_assoc v₀ i 1).symm
        (by rw [heq, hj, ← add_assoc])
    by_cases hij : j = i + 1
    · have hne := h2 hij
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd ⟨h1.mpr hij, hne⟩ h',
        ite_eq_left_iff.mpr fun h' ↦ absurd hij h']
    · simp [h1, hij]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, nonBacktrackingMatrix_apply,
      cycleDartEquiv_symm_inl_fst, cycleDartEquiv_symm_inl_snd, cycleDartEquiv_symm_inr_fst,
      cycleDartEquiv_symm_inr_snd, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    split_ifs with h
    · exfalso
      have hij : i = -(j + 1) := by
        have h' : i + 1 = -j := add_left_cancel (a := v₀) (by simpa [sub_eq_add_neg] using h.1)
        rw [← add_sub_cancel_right i 1, h', sub_eq_add_neg, neg_add]
      exact h.2 (by rw [hij, sub_eq_add_neg])
    · rfl
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, nonBacktrackingMatrix_apply,
      cycleDartEquiv_symm_inr_fst, cycleDartEquiv_symm_inr_snd, cycleDartEquiv_symm_inl_fst,
      cycleDartEquiv_symm_inl_snd, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    split_ifs with h
    · exfalso
      have hij : i = -(j + 1) := by
        have h' : -(i + 1) = j := add_left_cancel (a := v₀) (by simpa [sub_eq_add_neg] using h.1)
        have h'' : i + 1 = -j := by rw [← h', neg_neg]
        rw [← add_sub_cancel_right i 1, h'', sub_eq_add_neg, neg_add]
      exact h.2 (by rw [hij, sub_neg_eq_add])
    · rfl
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, nonBacktrackingMatrix_apply,
      cycleDartEquiv_symm_inr_fst, cycleDartEquiv_symm_inr_snd, Matrix.fromBlocks_apply₂₂,
      directedCycleMatrix_apply, hadj]
    have h1 : v₀ - (i + 1) = v₀ - j ↔ j = i + 1 := by
      constructor
      · intro h
        exact (sub_right_injective h).symm
      · intro h; rw [h]
    have h2 : j = i + 1 → v₀ - i ≠ v₀ - (j + 1) := fun hj heq ↦
      cycleGraph_sub_ne_add_one hn (v₀ - (i + 1)) (v₀ - i)
        (by rw [sub_add_eq_sub_sub, sub_add_cancel])
        (by rw [heq, hj]; rw [sub_add_eq_sub_sub v₀ (i + 1) 1, sub_add_cancel])
    by_cases hij : j = i + 1
    · have hne := h2 hij
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd ⟨h1.mpr hij, hne⟩ h',
        ite_eq_left_iff.mpr fun h' ↦ absurd hij h']
    · simp [h1, hij]

/-- **Theorem 3.4 (characteristic polynomial)**: for `3 ≤ n` and any commutative ring `R`,
`(nonBacktrackingMatrix (cycleGraph n) R).charpoly = (Polynomial.X ^ n - 1) ^ 2`. -/
theorem charpoly_nonBacktrackingMatrix_cycleGraph (R : Type*) [CommRing R] {n : ℕ}
    (hn : 3 ≤ n) :
    (nonBacktrackingMatrix (cycleGraph n) R).charpoly =
      ((Polynomial.X : R[X]) ^ n - 1) ^ 2 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  rw [← Matrix.charpoly_reindex (cycleDartEquiv v₀ hn),
    reindex_nonBacktrackingMatrix_cycleGraph R v₀ hn,
    Matrix.charpoly_fromBlocks_zero₁₂, charpoly_directedCycleMatrix R (by omega), sq]

/-- **Theorem 3.4 (algebraic multiplicity)**: for `3 ≤ n` and `j : Fin n`,
`Complex.exp (2 * Real.pi * Complex.I * j / n)` is a root of multiplicity `2` of
`(nonBacktrackingMatrix (cycleGraph n) ℂ).charpoly`. -/
theorem rootMultiplicity_charpoly_nonBacktrackingMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (j : Fin n) :
    (nonBacktrackingMatrix (cycleGraph n) ℂ).charpoly.rootMultiplicity
        (Complex.exp (2 * Real.pi * Complex.I * j / n)) = 2 := by
  rw [charpoly_nonBacktrackingMatrix_cycleGraph ℂ hn, sq]
  have hne : (Polynomial.X : ℂ[X]) ^ n - 1 ≠ 0 := by
    simpa using Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < n) (1 : ℂ)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hne hne)]
  have h1 : ((Polynomial.X : ℂ[X]) ^ n - 1).rootMultiplicity
      (Complex.exp (2 * Real.pi * Complex.I * j / n)) = 1 := by
    simpa [exp_two_pi_mul_I_div_pow_nat (by omega) j] using
      rootMultiplicity_X_pow_sub_C_complex (by omega : 1 ≤ n) one_ne_zero
        (Complex.exp (2 * Real.pi * Complex.I * j / n))
  omega

/-- **Theorem 3.4 (complex spectrum)**: for `3 ≤ n`, `spectrum ℂ (nonBacktrackingMatrix
(cycleGraph n) ℂ)` equals `Set.range (fun j : Fin n ↦ Complex.exp (2 * π * I * j / n))`. -/
theorem spectrum_nonBacktrackingMatrix_cycleGraph_complex {n : ℕ} (hn : 3 ≤ n) :
    spectrum ℂ (nonBacktrackingMatrix (cycleGraph n) ℂ) =
      Set.range (fun j : Fin n ↦ Complex.exp (2 * Real.pi * Complex.I * j / n)) := by
  rw [← spectrum_directedCycleMatrix_complex_eq_range (by omega)]
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_nonBacktrackingMatrix_cycleGraph ℂ hn,
    charpoly_directedCycleMatrix ℂ (n := n) (by omega),
    Polynomial.eval_pow, pow_eq_zero_iff (by norm_num : 2 ≠ 0)]

/-- Real spectral radius of `nonBacktrackingMatrix (cycleGraph n) ℝ` equals `1` for `3 ≤ n`. -/
theorem realSpectralRadius_nonBacktrackingMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (nonBacktrackingMatrix (cycleGraph n) ℝ).realSpectralRadius = 1 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let : Nonempty (cycleGraph n).Dart := ⟨(cycleDartEquiv v₀ hn).symm (Sum.inl v₀)⟩
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (nonBacktrackingMatrix_nonneg (cycleGraph n) ℝ)
    (v := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ?_
  ext d₁
  rw [Matrix.mulVec, dotProduct]
  simp_rw [mul_one]
  rw [sum_nonBacktrackingMatrix_row]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_degree_three_le]
  norm_num

/-- **Erratum 2a (general)**: for `3 ≤ n` and `1 ≤ j`, the real number `exp (2 * π * j / n)`
(literal formula without `i`) does not lie in `spectrum ℂ (nonBacktrackingMatrix (cycleGraph n)
ℂ)`. -/
theorem erratum_mem_spectrum_nonBacktrackingMatrix_cycleGraph {n j : ℕ} (hn : 3 ≤ n) (hj : 1 ≤ j) :
    ((Real.exp (2 * Real.pi * j / n) : ℝ) : ℂ) ∉
      spectrum ℂ (nonBacktrackingMatrix (cycleGraph n) ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_nonBacktrackingMatrix_cycleGraph ℂ hn, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    pow_eq_zero_iff (by norm_num : 2 ≠ 0), sub_eq_zero]
  intro hpow
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul] at hpow
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℝ) * (2 * Real.pi * j / n) = 2 * Real.pi * j := by field_simp [hn0]
  rw [hmul] at hpow
  have hreal : Real.exp (2 * Real.pi * j) = 1 := Complex.ofReal_injective (by simpa using hpow)
  have hpos : 0 < 2 * Real.pi * (j : ℝ) :=
    mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr hj)
  exact (Real.one_lt_exp_iff.mpr hpos).ne' hreal

/-- **Erratum 2a**: `((Real.exp (2 * Real.pi / 3) : ℝ) : ℂ) ∉ spectrum ℂ (nonBacktrackingMatrix
(cycleGraph 3) ℂ)`. -/
theorem erratum_mem_spectrum_nonBacktrackingMatrix_cycleGraph_three :
    ((Real.exp (2 * Real.pi / 3) : ℝ) : ℂ) ∉
      spectrum ℂ (nonBacktrackingMatrix (cycleGraph 3) ℂ) := by
  simpa using erratum_mem_spectrum_nonBacktrackingMatrix_cycleGraph (n := 3) (j := 1) le_rfl le_rfl

end CycleGraphSpectrum

/-! ### 3. Pendant Cycles and Erratum 2b (Theorem 3.5) -/

section PendantCycles

/-- **Theorem 3.5**: attaching a cycle `cycleGraph n` (`3 ≤ n`) to any finite simple graph `G` at a
single vertex inserts every `n`-th root of unity `Complex.exp (2 * π * I * j / n)` into
`spectrum ℂ (nonBacktrackingMatrix (wedgeSum G (cycleGraph n) u₀ v₀) ℂ)`. -/
theorem exp_mem_spectrum_nonBacktrackingMatrix_wedgeSum_cycleGraph {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u₀ : V) {n : ℕ} (hn : 3 ≤ n)
    (v₀ : Fin n) (j : Fin n) :
    Complex.exp (2 * Real.pi * Complex.I * j / n) ∈
      spectrum ℂ (nonBacktrackingMatrix (wedgeSum G (cycleGraph n) u₀ v₀) ℂ) := by
  have : NeZero n := ⟨by omega⟩
  let W := wedgeSum G (cycleGraph n) u₀ v₀
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * j / n)
  have hζn : ζ ^ n = 1 := exp_two_pi_mul_I_div_pow_nat (by omega) j
  let wCyc : Fin n ⊕ Fin n → ℂ := Sum.elim (fun i ↦ ζ ^ (i : ℕ)) (fun i ↦ -(ζ ^ (i : ℕ)))
  let x : W.Dart → ℂ := fun d ↦ match wedgeSumDartEquiv G (cycleGraph n) u₀ v₀ d with
    | .inl _ => 0
    | .inr d₂ => wCyc (cycleDartEquiv v₀ hn d₂)
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x, ?_, ?_⟩
  · intro hx0
    let d₀ : (cycleGraph n).Dart := (cycleDartEquiv v₀ hn).symm (Sum.inl 0)
    let dstar : W.Dart := (wedgeSumDartEquiv G (cycleGraph n) u₀ v₀).symm (Sum.inr d₀)
    have hval := congrFun hx0 dstar
    simp [x, dstar, d₀, wCyc] at hval
  · ext d₁
    rw [nonBacktrackingMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_filter]
    have hsum : (∑ d₂ : W.Dart, if d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd then x d₂ else 0) =
        ∑ d₂ : (cycleGraph n).Dart,
          (if d₁.snd = ((wedgeSumDartEquiv G (cycleGraph n) u₀ v₀).symm (Sum.inr d₂)).fst ∧
              d₁.fst ≠ ((wedgeSumDartEquiv G (cycleGraph n) u₀ v₀).symm (Sum.inr d₂)).snd
            then wCyc (cycleDartEquiv v₀ hn d₂) else 0) := by
      let wE := wedgeSumDartEquiv G (cycleGraph n) u₀ v₀
      rw [Fintype.sum_equiv wE _
        (fun s ↦ if d₁.snd = (wE.symm s).fst ∧ d₁.fst ≠ (wE.symm s).snd
          then x (wE.symm s) else 0)
        (fun d ↦ by simp [wE]), Fintype.sum_sum_type]
      simp [x, wE]
    rw [hsum]
    cases hs₁ : wedgeSumDartEquiv G (cycleGraph n) u₀ v₀ d₁ with
    | inl d₁' =>
      have hd₁ : d₁ = (wedgeSumDartEquiv G (cycleGraph n) u₀ v₀).symm (Sum.inl d₁') := by
        rw [← hs₁]; exact ((wedgeSumDartEquiv G (cycleGraph n) u₀ v₀).symm_apply_apply d₁).symm
      rw [show x d₁ = 0 by simp [x, hs₁], mul_zero]
      by_cases hu : d₁'.snd = u₀
      · have hfst : d₁.fst = Sum.inl d₁'.fst := by rw [hd₁]; simp
        have hsnd : d₁.snd = Sum.inl u₀ := by rw [hd₁]; simp [hu]
        have hfne : d₁'.fst ≠ u₀ := hu ▸ d₁'.fst_ne_snd
        rw [Fintype.sum_equiv (cycleDartEquiv v₀ hn) _ (fun s ↦
          if (Sum.inl u₀ : V ⊕ {y : Fin n // y ≠ v₀}) =
              wedgeInr u₀ v₀ ((cycleDartEquiv v₀ hn).symm s).fst ∧
            (Sum.inl d₁'.fst : V ⊕ {y : Fin n // y ≠ v₀}) ≠
              wedgeInr u₀ v₀ ((cycleDartEquiv v₀ hn).symm s).snd
          then wCyc s else 0) (fun d ↦ by simp [hsnd, hfst])]
        have hne_inl : ∀ y : Fin n,
            (Sum.inl d₁'.fst : V ⊕ {y : Fin n // y ≠ v₀}) ≠ wedgeInr u₀ v₀ y := fun y heq ↦ by
          by_cases hy : y = v₀ <;> [subst hy; skip] <;> simp_all
        have heq_inl : ∀ y : Fin n,
            (Sum.inl u₀ : V ⊕ {y : Fin n // y ≠ v₀}) = wedgeInr u₀ v₀ y ↔ y = v₀ := fun y ↦ by
          by_cases hy : y = v₀ <;> simp [hy]
        have hterm : ∀ s : Fin n ⊕ Fin n,
            (if (Sum.inl u₀ : V ⊕ {y : Fin n // y ≠ v₀}) =
                wedgeInr u₀ v₀ ((cycleDartEquiv v₀ hn).symm s).fst ∧
                (Sum.inl d₁'.fst : V ⊕ {y : Fin n // y ≠ v₀}) ≠
                wedgeInr u₀ v₀ ((cycleDartEquiv v₀ hn).symm s).snd
              then wCyc s else 0) =
            if s = Sum.inl 0 ∨ s = Sum.inr 0 then wCyc s else 0 := by
          rintro (i | i)
          · simp only [cycleDartEquiv_symm_inl_fst, cycleDartEquiv_symm_inl_snd, heq_inl,
              add_eq_left, Sum.inl.injEq, reduceCtorEq, or_false]; simp [hne_inl]
          · simp only [cycleDartEquiv_symm_inr_fst, cycleDartEquiv_symm_inr_snd, heq_inl,
              sub_eq_self, Sum.inr.injEq, reduceCtorEq, false_or]; simp [hne_inl]
        simp_rw [hterm]
        rw [Fintype.sum_sum_type]
        have hL : (∑ i : Fin n, if (Sum.inl i : Fin n ⊕ Fin n) = Sum.inl 0 ∨
            (Sum.inl i : Fin n ⊕ Fin n) = Sum.inr 0 then wCyc (Sum.inl i) else 0) = 1 := by
          rw [Finset.sum_eq_single 0] <;> [simp [wCyc]; (intro i _ hi; simp [hi]);
            (intro hmem; exact absurd (Finset.mem_univ _) hmem)]
        have hR : (∑ i : Fin n, if (Sum.inr i : Fin n ⊕ Fin n) = Sum.inl 0 ∨
            (Sum.inr i : Fin n ⊕ Fin n) = Sum.inr 0 then wCyc (Sum.inr i) else 0) = -1 := by
          rw [Finset.sum_eq_single 0] <;> [simp [wCyc]; (intro i _ hi; simp [hi]);
            (intro hmem; exact absurd (Finset.mem_univ _) hmem)]
        rw [hL, hR, add_neg_cancel]
      · refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
        have hsnd : d₁.snd = Sum.inl d₁'.snd := by rw [hd₁]; simp
        rw [hsnd]; simp only [wedgeSumDartEquiv_symm_inr_fst, wedgeSumDartEquiv_symm_inr_snd]
        rw [ite_eq_right_iff]; rintro ⟨h1, _⟩
        by_cases hy : d₂.fst = v₀ <;> [subst hy; skip] <;> simp_all
    | inr d₁' =>
      have hd₁ : d₁ = (wedgeSumDartEquiv G (cycleGraph n) u₀ v₀).symm (Sum.inr d₁') := by
        rw [← hs₁]; exact ((wedgeSumDartEquiv G (cycleGraph n) u₀ v₀).symm_apply_apply d₁).symm
      have hfst : d₁.fst = wedgeInr u₀ v₀ d₁'.fst := by rw [hd₁]; simp
      have hsnd : d₁.snd = wedgeInr u₀ v₀ d₁'.snd := by rw [hd₁]; simp
      have hinj : Function.Injective (wedgeInr u₀ v₀) := (wedgeInr u₀ v₀).injective
      have hcong : ∀ d₂ : (cycleGraph n).Dart,
          (if d₁.snd = ((wedgeSumDartEquiv G (cycleGraph n) u₀ v₀).symm (Sum.inr d₂)).fst ∧
              d₁.fst ≠ ((wedgeSumDartEquiv G (cycleGraph n) u₀ v₀).symm (Sum.inr d₂)).snd
            then wCyc (cycleDartEquiv v₀ hn d₂) else 0) =
          nonBacktrackingMatrix (cycleGraph n) ℂ d₁' d₂ *
            wCyc (cycleDartEquiv v₀ hn d₂) := fun d₂ ↦ by
        simp only [hsnd, hfst, wedgeSumDartEquiv_symm_inr_fst, wedgeSumDartEquiv_symm_inr_snd,
          hinj.eq_iff, ne_eq, nonBacktrackingMatrix_apply]
        split_ifs <;> simp
      simp_rw [hcong]
      change (nonBacktrackingMatrix (cycleGraph n) ℂ *ᵥ (wCyc ∘ cycleDartEquiv v₀ hn)) d₁' =
        ζ * x d₁
      have heig := directedCycleMatrix_mulVec_pow (R := ℂ) (by omega) hζn
      have heig_neg : directedCycleMatrix ℂ n *ᵥ (fun m : Fin n ↦ -(ζ ^ (m : ℕ))) =
          ζ • (fun m : Fin n ↦ -(ζ ^ (m : ℕ))) := by
        change directedCycleMatrix ℂ n *ᵥ (-(fun m : Fin n ↦ ζ ^ (m : ℕ))) =
          ζ • (-(fun m : Fin n ↦ ζ ^ (m : ℕ)))
        rw [Matrix.mulVec_neg, heig, smul_neg]
      have hmul : nonBacktrackingMatrix (cycleGraph n) ℂ *ᵥ (wCyc ∘ cycleDartEquiv v₀ hn) =
          ζ • (wCyc ∘ cycleDartEquiv v₀ hn) := by
        ext d
        have hre := congrFun
          (congrArg (· *ᵥ wCyc) (reindex_nonBacktrackingMatrix_cycleGraph ℂ v₀ hn))
          (cycleDartEquiv v₀ hn d)
        have hleft : ((nonBacktrackingMatrix (cycleGraph n) ℂ).reindex
              (cycleDartEquiv v₀ hn) (cycleDartEquiv v₀ hn) *ᵥ wCyc)
            (cycleDartEquiv v₀ hn d) =
            (nonBacktrackingMatrix (cycleGraph n) ℂ *ᵥ (wCyc ∘ cycleDartEquiv v₀ hn)) d := by
          simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply]
          exact Fintype.sum_equiv (cycleDartEquiv v₀ hn).symm _ _ fun s ↦ by
            simp [Function.comp_apply]
        rw [hleft, Matrix.fromBlocks_mulVec] at hre
        have hw : wCyc = Sum.elim (fun m : Fin n ↦ ζ ^ (m : ℕ))
            (fun m : Fin n ↦ -(ζ ^ (m : ℕ))) := rfl
        rw [hw] at hre
        simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl,
          Sum.elim_comp_inr, heig, heig_neg] at hre
        rw [hre]; cases hc : cycleDartEquiv v₀ hn d <;> simp [wCyc, hc]
      rw [hmul, Pi.smul_apply, smul_eq_mul]; simp [x, hs₁]

/-- **Erratum 2b**: `((Real.exp (2 * Real.pi / 3) : ℝ) : ℂ) ∉ spectrum ℂ (nonBacktrackingMatrix
(wedgeSum (completeGraph (Fin 3)) (cycleGraph 3) 0 0) ℂ)`. -/
theorem erratum_mem_spectrum_nonBacktrackingMatrix_wedgeSum_K3_C3 :
    ((Real.exp (2 * Real.pi / 3) : ℝ) : ℂ) ∉
      spectrum ℂ (nonBacktrackingMatrix
        (wedgeSum (completeGraph (Fin 3)) (cycleGraph 3) 0 0) ℂ) := by
  let W := wedgeSum (completeGraph (Fin 3)) (cycleGraph 3) (0 : Fin 3) (0 : Fin 3)
  let B := nonBacktrackingMatrix W ℂ
  let μ : ℂ := ((Real.exp (2 * Real.pi / 3) : ℝ) : ℂ)
  intro hmem
  have heig : Module.End.HasEigenvalue (Matrix.toLin' B) μ := by
    rwa [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
  obtain ⟨d₁, hd₁⟩ := Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue heig
  rw [Matrix.mem_gershgorinRowDisk_iff] at hd₁
  have hdiag : B d₁ d₁ = 0 := by
    simp [B, nonBacktrackingMatrix_apply, W.ne_of_adj d₁.adj]
  have hnorm_μ : ‖μ - B d₁ d₁‖ = Real.exp (2 * Real.pi / 3) := by
    rw [hdiag, sub_zero, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hoff : B.offDiagRowSum d₁ ≤ 3 := by
    rw [Matrix.offDiagRowSum_def]
    have hle_all : ∑ d₂ ∈ Finset.univ.erase d₁, ‖B d₁ d₂‖ ≤ ∑ d₂ : W.Dart, ‖B d₁ d₂‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ norm_nonneg _
    have hsum_eq : ∑ d₂ : W.Dart, ‖B d₁ d₂‖ = (W.degree d₁.snd - 1 : ℕ) := by
      have hterm : ∀ d₂ : W.Dart, ‖B d₁ d₂‖ = (nonBacktrackingMatrix W ℕ d₁ d₂ : ℝ) := fun d₂ ↦ by
        simp only [B, nonBacktrackingMatrix_apply]
        split_ifs <;> simp
      simp_rw [hterm, ← Nat.cast_sum, sum_nonBacktrackingMatrix_row_nat]
    have hdeg_lt : W.degree d₁.snd <
        Fintype.card (Fin 3 ⊕ {y : Fin 3 // y ≠ (0 : Fin 3)}) := W.degree_lt_card_verts d₁.snd
    have hcard : Fintype.card (Fin 3 ⊕ {y : Fin 3 // y ≠ (0 : Fin 3)}) = 5 := by decide
    have hnat : W.degree d₁.snd - 1 ≤ 3 := by omega
    calc ∑ d₂ ∈ Finset.univ.erase d₁, ‖B d₁ d₂‖
        ≤ ∑ d₂ : W.Dart, ‖B d₁ d₂‖ := hle_all
      _ = ((W.degree d₁.snd - 1 : ℕ) : ℝ) := hsum_eq
      _ ≤ (3 : ℕ) := Nat.cast_le.mpr hnat
      _ = 3 := by norm_num
  have hle3 : Real.exp (2 * Real.pi / 3) ≤ 3 := by linarith [hnorm_μ, hoff, hd₁]
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpi : (2 : ℝ) < 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hexp2 : (3 : ℝ) < Real.exp 2 := by
    have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    have h2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlt : (3 : ℝ) < Real.exp (2 * Real.pi / 3) :=
    hexp2.trans (Real.exp_strictMono hpi)
  linarith

end PendantCycles

/-! ### 4. Pinwheel Graphs (Corollary 3.5.1) -/

section PinwheelGraphs

/-- Canonical embedding of the `i`-th vertex (`i : Fin k`) of the `c`-th petal (`c : Fin p`) of
`pinwheelGraph p k` (`3 ≤ k`), sending `0 ↦ Sum.inl ()` and `m ≠ 0 ↦ Sum.inr (c, m - 1)`. -/
def petalVert {p k : ℕ} (hk : 3 ≤ k) (c : Fin p) (i : Fin k) :
    Unit ⊕ (Fin p × Fin (k - 1)) :=
  if i.val = 0 then Sum.inl () else Sum.inr (c, ⟨i.val - 1, by have := i.isLt; omega⟩)

theorem petalVert_def {p k : ℕ} (hk : 3 ≤ k) (c : Fin p) (i : Fin k) :
    petalVert hk c i =
      if i.val = 0 then Sum.inl ()
      else Sum.inr (c, ⟨i.val - 1, by have := i.isLt; omega⟩) := by
  rfl

@[simp, grind =] theorem petalVert_zero {p k : ℕ} (hk : 3 ≤ k) (c : Fin p) :
    petalVert hk c ⟨0, by omega⟩ = Sum.inl () := by
  simp [petalVert]

theorem petalVert_of_ne_zero {p k : ℕ} (hk : 3 ≤ k) (c : Fin p) {i : Fin k} (hi : i.val ≠ 0) :
    petalVert hk c i = Sum.inr (c, ⟨i.val - 1, by have := i.isLt; omega⟩) := by
  simp [petalVert, hi]

@[simp, grind =] theorem petalVert_eq_inl_iff {p k : ℕ} (hk : 3 ≤ k) (c : Fin p) (i : Fin k) :
    petalVert hk c i = Sum.inl () ↔ i.val = 0 := by
  rw [petalVert_def]; split_ifs with h <;> simp [h]

theorem petalVert_eq_iff {p k : ℕ} (hk : 3 ≤ k) (c₁ c₂ : Fin p) (i₁ i₂ : Fin k) :
    petalVert hk c₁ i₁ = petalVert hk c₂ i₂ ↔
      (i₁.val = 0 ∧ i₂.val = 0) ∨ (c₁ = c₂ ∧ i₁ = i₂) := by
  rw [petalVert_def, petalVert_def]
  split_ifs with h1 h2 h2
  · simp [h1, h2]
  · simp [h1, h2, Fin.ext_iff, Ne.symm h2]
  · simp [h1, h2, Fin.ext_iff]
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq]
    constructor
    · rintro ⟨rfl, hi⟩; exact Or.inr ⟨rfl, Fin.ext (by omega)⟩
    · rintro (⟨hz, _⟩ | ⟨rfl, rfl⟩)
      · exact absurd hz h1
      · exact ⟨rfl, rfl⟩

theorem petalVert_adj_add_one {p k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : Fin p) (i : Fin k) :
    (pinwheelGraph p k).Adj (petalVert hk c i) (petalVert hk c (i + 1)) := by
  have h1 : (1 : Fin k).val = 1 := Fin.val_one_of_two_le (by omega)
  by_cases hi0 : i.val = 0
  · have hi1 : (i + 1).val = 1 := by
      rw [Fin.val_add, h1, hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [(petalVert_eq_inl_iff hk c i).mpr hi0, petalVert_of_ne_zero hk c (by omega)]
    simp [hi1]
  · by_cases hilast : i.val + 1 = k
    · have hi1 : (i + 1).val = 0 := by rw [Fin.val_add, h1, hilast, Nat.mod_self]
      rw [petalVert_of_ne_zero hk c hi0, (petalVert_eq_inl_iff hk c (i + 1)).mpr hi1]
      simp only [pinwheelGraph_adj_inr_inl]; omega
    · have hlt : i.val + 1 < k := by have := i.isLt; omega
      have hi1 : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
      rw [petalVert_of_ne_zero hk c hi0, petalVert_of_ne_zero hk c (by omega)]
      simp only [pinwheelGraph_adj_inr_inr, true_and]; omega

/-- Canonical dart equivalence `(pinwheelGraph p k).Dart ≃ Fin p × Bool × Fin k` for `3 ≤ k`,
with `false` traversing `petalVert hk c i ↦ petalVert hk c (i + 1)` and `true` traversing
`petalVert hk c (-i) ↦ petalVert hk c (-(i + 1))`. -/
def pinwheelDartEquiv (p : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    (pinwheelGraph p k).Dart ≃ Fin p × Bool × Fin k :=
  have : NeZero k := ⟨by omega⟩
  have h1 : (1 : Fin k).val = 1 := Fin.val_one_of_two_le (by omega)
  have hneg_val : ∀ x : Fin k, x.val ≠ 0 → (-x).val = k - x.val := fun x hx ↦ by
    have hne : x ≠ 0 := fun h' ↦ hx (by simpa using congrArg Fin.val h')
    rw [Fin.val_neg, ite_eq_right_iff.mpr fun h' ↦ absurd h' hne]
  have hadd1_val : ∀ x : Fin k, (x + 1).val = (x.val + 1) % k := fun x ↦ by
    rw [Fin.val_add, h1]
  { toFun := fun
      | ⟨(.inl _, .inl _), h⟩ => False.elim (pinwheelGraph_adj_inl_inl p k _ _ h)
      | ⟨(.inl _, .inr (c, j)), _⟩ =>
          if j.val = 0 then (c, false, ⟨0, by omega⟩) else (c, true, ⟨0, by omega⟩)
      | ⟨(.inr (c, j), .inl _), _⟩ =>
          if j.val = 0 then (c, true, ⟨k - 1, by omega⟩) else (c, false, ⟨k - 1, by omega⟩)
      | ⟨(.inr (c₁, j₁), .inr (_, j₂)), _⟩ =>
          if j₁.val + 1 = j₂.val then (c₁, false, ⟨j₁.val + 1, by have := j₁.isLt; omega⟩)
          else (c₁, true, ⟨k - (j₁.val + 1), by have := j₁.isLt; omega⟩)
    invFun := fun
      | (c, false, i) => ⟨(petalVert hk c i, petalVert hk c (i + 1)), petalVert_adj_add_one hk c i⟩
      | (c, true, i) => ⟨(petalVert hk c (-i), petalVert hk c (-(i + 1))), by
          simpa [neg_add] using (petalVert_adj_add_one hk c (-(i + 1))).symm⟩
    left_inv := fun d ↦ by
      rcases d with ⟨⟨⟨⟩ | ⟨c₁, j₁⟩, ⟨⟩ | ⟨c₂, j₂⟩⟩, h⟩ <;> dsimp only
      · exact False.elim (pinwheelGraph_adj_inl_inl p k _ _ h)
      · rw [pinwheelGraph_adj_inl_inr] at h
        by_cases h0 : j₂.val = 0 <;> simp only [h0, ↓reduceIte]
        · ext <;> dsimp only
          · simp [petalVert]
          · rw [petalVert_of_ne_zero hk c₂
              (by dsimp; rw [hadd1_val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
            simp [Fin.ext_iff, h0, Nat.mod_eq_of_lt (by omega : 1 < k)]
        · have h1_val : ((⟨0, by omega⟩ : Fin k) + 1).val = 1 := by
            rw [hadd1_val]; dsimp; exact Nat.mod_eq_of_lt (by omega)
          have hneg := hneg_val (⟨0, by omega⟩ + 1) (by omega)
          ext <;> dsimp only
          · simp [petalVert]
          · rw [petalVert_of_ne_zero hk c₂ (by rw [hneg]; omega)]
            simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, true_and]; omega
      · rw [pinwheelGraph_adj_inr_inl] at h
        have hlast0 : (⟨k - 1, by omega⟩ + (1 : Fin k)) = 0 := Fin.ext <| by
          rw [hadd1_val]; dsimp; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        by_cases h0 : j₁.val = 0 <;> simp only [h0, ↓reduceIte]
        · have hneg1 : (-⟨k - 1, by omega⟩ : Fin k).val = 1 := by
            have := hneg_val ⟨k - 1, by omega⟩ (by dsimp; omega); dsimp at this; omega
          ext <;> dsimp only
          · rw [petalVert_of_ne_zero hk c₁ (by rw [hneg1]; omega)]; simp [Fin.ext_iff, hneg1, h0]
          · simp [petalVert, hlast0]
        · ext <;> dsimp only
          · rw [petalVert_of_ne_zero hk c₁ (by dsimp; omega)]; simp [Fin.ext_iff]; omega
          · simp [petalVert, hlast0]
      · rw [pinwheelGraph_adj_inr_inr] at h
        rcases h with ⟨rfl, hj | hj⟩
        · simp only [hj, ↓reduceIte]
          have hi1 : (⟨j₂.val, by have := j₂.isLt; omega⟩ + (1 : Fin k)).val = j₂.val + 1 := by
            rw [hadd1_val]; dsimp; exact Nat.mod_eq_of_lt (by have := j₂.isLt; omega)
          ext <;> dsimp only
          · rw [petalVert_of_ne_zero hk c₁ (by dsimp; omega)]; simp [Fin.ext_iff]; omega
          · rw [petalVert_of_ne_zero hk c₁ (by rw [hi1]; omega)]; simp [hi1]
        · have hne : ¬ (j₁.val + 1 = j₂.val) := by omega
          simp only [hne, ↓reduceIte]
          have hj1_lt : j₁.val + 1 < k := by have := j₁.isLt; omega
          have hneg1 : (-⟨k - (j₁.val + 1), by omega⟩ : Fin k).val = j₁.val + 1 := by
            have := hneg_val ⟨k - (j₁.val + 1), by omega⟩ (by dsimp; omega); dsimp at this; omega
          have hadd1 : (⟨k - (j₁.val + 1), by omega⟩ + (1 : Fin k)).val = k - (j₂.val + 1) := by
            rw [hadd1_val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hneg2 : (-(⟨k - (j₁.val + 1), by omega⟩ + 1 : Fin k)).val = j₂.val + 1 := by
            have := hneg_val _ (by rw [hadd1]; have := j₂.isLt; omega)
            rw [hadd1] at this; have := j₂.isLt; omega
          ext <;> dsimp only
          · rw [petalVert_of_ne_zero hk c₁ (by rw [hneg1]; omega)]
            simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, true_and]; omega
          · rw [petalVert_of_ne_zero hk c₁ (by rw [hneg2]; omega)]
            simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, true_and]; omega
    right_inv := by
      rintro ⟨c, false | true, i⟩ <;> dsimp only
      · by_cases hi0 : i.val = 0
        · have hi1 : (i + 1).val = 1 := by
            rw [hadd1_val, hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
          have hp0 := (petalVert_eq_inl_iff hk c i).mpr hi0
          have hp1 := petalVert_of_ne_zero hk c (by omega : (i + 1).val ≠ 0)
          simp [hp0, hp1, hi1, Fin.ext_iff, hi0]
        · by_cases hilast : i.val + 1 = k
          · have hi1 : (i + 1).val = 0 := by rw [hadd1_val, hilast, Nat.mod_self]
            have hp0 := petalVert_of_ne_zero hk c hi0
            have hp1 := (petalVert_eq_inl_iff hk c (i + 1)).mpr hi1
            have hne : i.val - 1 ≠ 0 := by omega
            simp [hp0, hp1, hne, Fin.ext_iff]; omega
          · have hlt : i.val + 1 < k := by have := i.isLt; omega
            have hi1 : (i + 1).val = i.val + 1 := by rw [hadd1_val, Nat.mod_eq_of_lt hlt]
            have hp0 := petalVert_of_ne_zero hk c hi0
            have hp1 := petalVert_of_ne_zero hk c (by omega : (i + 1).val ≠ 0)
            have heq : (i.val - 1) + 1 = (i + 1).val - 1 := by omega
            simp [hp0, hp1, heq, Fin.ext_iff]; omega
      · by_cases hi0 : i.val = 0
        · have hi_eq : i = 0 := Fin.val_eq_zero_iff.mp hi0
          have hneg0 : (-i).val = 0 := by simp [hi_eq]
          have hi1 : (i + 1).val = 1 := by
            rw [hadd1_val, hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
          have hneg1 := hneg_val (i + 1) (by omega)
          have hp0 := (petalVert_eq_inl_iff hk c (-i)).mpr hneg0
          have hp1 := petalVert_of_ne_zero hk c (by omega : (-(i + 1)).val ≠ 0)
          have hne : (-(i + 1)).val - 1 ≠ 0 := by omega
          simp only [hp0, hp1]
          rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hne]; simp [Fin.ext_iff, hi0]
        · by_cases hilast : i.val + 1 = k
          · have hneg0 := hneg_val i hi0
            have hi1 : i + 1 = 0 := Fin.ext <| by rw [hadd1_val, hilast, Nat.mod_self]; rfl
            have hneg1 : (-(i + 1)).val = 0 := by simp [hi1]
            have hp0 := petalVert_of_ne_zero hk c (by omega : (-i).val ≠ 0)
            have hp1 := (petalVert_eq_inl_iff hk c (-(i + 1))).mpr hneg1
            have hz : (-i).val - 1 = 0 := by omega
            simp only [hp0, hp1]
            rw [ite_eq_left_iff.mpr fun h' ↦ absurd hz h']
            simp only [Prod.mk.injEq, Fin.ext_iff, true_and]; omega
          · have hlt : i.val + 1 < k := by have := i.isLt; omega
            have hi1 : (i + 1).val = i.val + 1 := by rw [hadd1_val, Nat.mod_eq_of_lt hlt]
            have hneg0 := hneg_val i hi0
            have hneg1 := hneg_val (i + 1) (by omega)
            have hp0 := petalVert_of_ne_zero hk c (by omega : (-i).val ≠ 0)
            have hp1 := petalVert_of_ne_zero hk c (by omega : (-(i + 1)).val ≠ 0)
            have hne : ¬ (((-i).val - 1) + 1 = (-(i + 1)).val - 1) := by omega
            simp only [hp0, hp1]
            rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hne]
            simp only [Prod.mk.injEq, Fin.ext_iff, true_and]; omega }

@[simp, grind =] theorem pinwheelDartEquiv_symm_fst (p : ℕ) {k : ℕ} (hk : 3 ≤ k) (c : Fin p)
    (b : Bool) (i : Fin k) :
    ((pinwheelDartEquiv p hk).symm (c, b, i)).fst =
      if b then petalVert hk c (-i) else petalVert hk c i := by
  cases b <;> rfl

@[simp, grind =] theorem pinwheelDartEquiv_symm_snd (p : ℕ) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (c : Fin p) (b : Bool) (i : Fin k) :
    ((pinwheelDartEquiv p hk).symm (c, b, i)).snd =
      if b then petalVert hk c (-(i + 1)) else petalVert hk c (i + 1) := by
  cases b <;> rfl

@[simp, grind =] theorem pinwheelDartEquiv_symm_map_symm (p : ℕ) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (c : Fin p) (b : Bool) (i : Fin k) :
    ((pinwheelDartEquiv p hk).symm (c, b, i)).symm =
      (pinwheelDartEquiv p hk).symm (c, !b, -(i + 1)) := by
  cases b <;> ext <;> simp

/-- Graph isomorphism `pinwheelGraph 1 k ≃g cycleGraph k` for `3 ≤ k`. -/
def pinwheelGraphOneIsoCycle {k : ℕ} (hk : 3 ≤ k) :
    pinwheelGraph 1 k ≃g cycleGraph k :=
  have : NeZero k := ⟨by omega⟩
  have h1 : (1 : Fin k).val = 1 := Fin.val_one_of_two_le (by omega)
  let f : Unit ⊕ (Fin 1 × Fin (k - 1)) → Fin k := fun
    | .inl _ => ⟨0, by omega⟩
    | .inr (_, j) => ⟨j.val + 1, by have := j.isLt; omega⟩
  have hleft : ∀ x, petalVert hk 0 (f x) = x := by
    rintro (⟨⟩ | ⟨c, j⟩)
    · rfl
    · rw [Subsingleton.elim c 0, petalVert_of_ne_zero hk 0 (by dsimp [f]; omega)]; simp [f]
  have h_inl_inr : ∀ (c : Fin 1) (j : Fin (k - 1)),
      (pinwheelGraph 1 k).Adj (.inl ()) (.inr (c, j)) →
      (cycleGraph k).Adj (f (.inl ())) (f (.inr (c, j))) := by
    intro c j hadj; rw [pinwheelGraph_adj_inl_inr] at hadj
    rcases hadj with h0 | hlast
    · have : f (.inr (c, j)) = f (.inl ()) + 1 := by
        ext; rw [Fin.val_add, h1]; dsimp [f]; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [this]; exact TauCeti.cycleGraph_adj_add_one hk (f (.inl ()))
    · have : f (.inl ()) = f (.inr (c, j)) + 1 := by
        ext; rw [Fin.val_add, h1]; dsimp [f]; rw [show j.val + 1 + 1 = k by omega, Nat.mod_self]
      rw [this]; exact (TauCeti.cycleGraph_adj_add_one hk (f (.inr (c, j)))).symm
  { toFun := f
    invFun := fun i ↦ petalVert hk 0 i
    left_inv := hleft
    right_inv := fun i ↦ by
      by_cases hi : i.val = 0
      · simp [petalVert, f, Fin.ext_iff, hi]
      · simp [petalVert_of_ne_zero hk 0 hi, f, Fin.ext_iff]; omega
    map_rel_iff' := by
      intro u v
      change (cycleGraph k).Adj (f u) (f v) ↔ (pinwheelGraph 1 k).Adj u v
      constructor
      · intro hadj
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
        · rw [← hleft u, ← hleft v, h]; exact petalVert_adj_add_one hk 0 (f u)
        · rw [← hleft u, ← hleft v, h]; exact (petalVert_adj_add_one hk 0 (f v)).symm
      · intro hadj
        rcases u with ⟨⟩ | ⟨c₁, j₁⟩ <;> rcases v with ⟨⟩ | ⟨c₂, j₂⟩
        · exact False.elim (pinwheelGraph_adj_inl_inl 1 k _ _ hadj)
        · exact h_inl_inr c₂ j₂ hadj
        · exact (h_inl_inr c₁ j₁ hadj.symm).symm
        · rw [pinwheelGraph_adj_inr_inr] at hadj
          rcases hadj with ⟨_, h0 | h0⟩
          · have : f (.inr (c₂, j₂)) = f (.inr (c₁, j₁)) + 1 := by
              ext; rw [Fin.val_add, h1]; dsimp [f]
              rw [Nat.mod_eq_of_lt (by have := j₂.isLt; omega)]; omega
            rw [this]; exact TauCeti.cycleGraph_adj_add_one hk (f (.inr (c₁, j₁)))
          · have : f (.inr (c₁, j₁)) = f (.inr (c₂, j₂)) + 1 := by
              ext; rw [Fin.val_add, h1]; dsimp [f]
              rw [Nat.mod_eq_of_lt (by have := j₁.isLt; omega)]; omega
            rw [this]; exact (TauCeti.cycleGraph_adj_add_one hk (f (.inr (c₂, j₂)))).symm }

private lemma nonBacktrackingMatrix_pinwheelGraph_mulVec {R : Type*} [CommRing R] {p k : ℕ}
    [NeZero k] (hk : 3 ≤ k) (w : (pinwheelGraph p k).Dart → R) (c : Fin p) (b : Bool)
    (i : Fin k) :
    (nonBacktrackingMatrix (pinwheelGraph p k) R *ᵥ w)
        ((pinwheelDartEquiv p hk).symm (c, b, i)) =
      if i.val + 1 < k then
        w ((pinwheelDartEquiv p hk).symm (c, b, i + 1))
      else
        (∑ c' : Fin p, ∑ b' : Bool, w ((pinwheelDartEquiv p hk).symm (c', b', 0))) -
          w ((pinwheelDartEquiv p hk).symm (c, !b, 0)) := by
  let e := pinwheelDartEquiv p hk
  rw [nonBacktrackingMatrix_mulVec_apply, Finset.sum_filter,
    Fintype.sum_equiv e _ (fun t ↦ if (e.symm (c, b, i)).snd = (e.symm t).fst ∧
      (e.symm (c, b, i)).fst ≠ (e.symm t).snd then w (e.symm t) else 0) (fun d ↦ by simp [e])]
  have h1 : (1 : Fin k).val = 1 := Fin.val_one_of_two_le (by omega)
  have hne_iff : ∀ c' b' i',
      ((e.symm (c, b, i)).snd = (e.symm (c', b', i')).fst ∧
        (e.symm (c, b, i)).fst ≠ (e.symm (c', b', i')).snd) ↔
      ((e.symm (c, b, i)).snd = (e.symm (c', b', i')).fst ∧
        (c', b', i') ≠ (c, !b, -(i + 1))) := fun c' b' i' ↦ by
    rw [dart_snd_eq_fst_and_fst_ne_snd_iff]
    refine and_congr_right fun _ ↦ ?_
    rw [pinwheelDartEquiv_symm_map_symm, ne_eq, ne_eq, e.symm.injective.eq_iff]
  by_cases hi : i.val + 1 < k
  · simp only [hi, ↓reduceIte]
    have hi1_val : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hi]
    have hi1_ne : (i + 1).val ≠ 0 := by omega
    have hi1_ne0 : i + 1 ≠ 0 := fun h' ↦ hi1_ne (congrArg Fin.val h')
    have hneg_i1_ne : (-(i + 1)).val ≠ 0 := by
      rw [Fin.val_neg, ite_eq_right_iff.mpr fun h' ↦ absurd h' hi1_ne0]
      have := (i + 1).isLt; omega
    have htarget : ∀ t : Fin p × Bool × Fin k,
        ((e.symm (c, b, i)).snd = (e.symm t).fst ∧
          (e.symm (c, b, i)).fst ≠ (e.symm t).snd) ↔ t = (c, b, i + 1) := by
      rintro ⟨c', b', i'⟩; rw [hne_iff c' b' i']; constructor
      · rintro ⟨hfst, hne⟩
        cases b <;> cases b' <;>
          simp only [e, pinwheelDartEquiv_symm_snd, pinwheelDartEquiv_symm_fst,
            Bool.false_eq_true, ↓reduceIte, petalVert_eq_iff] at hfst
        · rcases hfst with ⟨hz, _⟩ | ⟨rfl, rfl⟩
          · exact absurd hz hi1_ne
          · rfl
        · rcases hfst with ⟨hz, _⟩ | ⟨rfl, hneg⟩
          · exact absurd hz hi1_ne
          · exact absurd (congrArg (c, true, ·) (by rw [← neg_neg i', ← hneg])) hne
        · rcases hfst with ⟨hz, _⟩ | ⟨rfl, rfl⟩
          · exact absurd hz hneg_i1_ne
          · exact absurd rfl hne
        · rcases hfst with ⟨hz, _⟩ | ⟨rfl, hneg⟩
          · exact absurd hz hneg_i1_ne
          · rw [(neg_inj.mp hneg).symm]
      · rintro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
        cases b' <;> simp [e]
    simp_rw [htarget, Finset.sum_ite_eq']; simp [e]
  · simp only [hi, ↓reduceIte]
    have hilast : i.val + 1 = k := by have := i.isLt; omega
    have hi1_zero : i + 1 = 0 := Fin.ext <| by
      rw [Fin.val_add, h1, hilast, Nat.mod_self, Fin.val_zero]
    have htarget : ∀ c' b' i',
        ((e.symm (c, b, i)).snd = (e.symm (c', b', i')).fst ∧
          (e.symm (c, b, i)).fst ≠ (e.symm (c', b', i')).snd) ↔
        (i' = 0 ∧ ¬ (c' = c ∧ b' = !b)) := fun c' b' i' ↦ by
      rw [hne_iff c' b' i', hi1_zero, neg_zero]
      have hsnd_inl : (e.symm (c, b, i)).snd = Sum.inl () := by
        cases b <;> simp [e, pinwheelDartEquiv_symm_snd, hi1_zero]
      have hfst_inl : (e.symm (c', b', i')).fst = Sum.inl () ↔ i' = 0 := by
        cases b' <;> rw [pinwheelDartEquiv_symm_fst] <;>
          simp [petalVert_eq_inl_iff, Fin.val_eq_zero_iff]
      rw [hsnd_inl, eq_comm, hfst_inl]
      refine and_congr_right fun hi' ↦ ?_; subst hi'; simp [Prod.ext_iff]
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, htarget]
    have hinner : ∀ c' b', (∑ i' : Fin k,
        if i' = 0 ∧ ¬ (c' = c ∧ b' = !b) then w (e.symm (c', b', i')) else 0) =
        w (e.symm (c', b', 0)) -
          if c' = c ∧ b' = !b then w (e.symm (c', b', 0)) else 0 := fun c' b' ↦ by
      rw [Finset.sum_eq_single 0] <;> [by_cases hcb : c' = c ∧ b' = !b <;> simp [hcb];
        (intro i' _ hi'; simp [hi']); (intro hmem; exact absurd (Finset.mem_univ _) hmem)]
    simp_rw [hinner, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single !b] <;> [simp [e]; (intro b' _ hb'; simp [hb']);
        (intro hmem; exact absurd (Finset.mem_univ _) hmem)]
    · intro c' _ hc'; simp [hc']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sum_eq_zero_of_eigenspace_indep {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : Module.End ℂ M} {E : Type*} [Finite E] {I : E → Type*} [∀ e, Finite (I e)]
    {μ : E → ℂ} (hμ : Function.Injective μ) (v : ∀ e, I e → M)
    (heig : ∀ e j, v e j ∈ f.eigenspace (μ e))
    (hlin : ∀ e, LinearIndependent ℂ (v e)) :
    LinearIndependent ℂ (fun p : Σ e, I e ↦ v p.1 p.2) := by
  let : Fintype E := Fintype.ofFinite E
  let : ∀ e, Fintype (I e) := fun e ↦ Fintype.ofFinite (I e)
  rw [Fintype.linearIndependent_iff]; intro a ha ⟨e, i⟩
  have hsum : ∑ e' : E, (∑ j : I e', a ⟨e', j⟩ • v e' j) = 0 := by
    simpa [Fintype.sum_sigma] using ha
  have hzero : ∀ e' : E, ∑ j : I e', a ⟨e', j⟩ • v e' j = 0 := fun e' ↦
    ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (f.eigenspaces_iSupIndep.comp hμ))
      Finset.univ _ (fun e'' _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (heig e'' j)) hsum e' (Finset.mem_univ e')
  exact Fintype.linearIndependent_iff.mp (hlin e) _ (hzero e) i

private lemma prod_X_sub_C_mul_primitive {k : ℕ} (hk : 1 ≤ k) {c : ℂ} (hc : c ≠ 0) :
    ∏ j : Fin k, ((Polynomial.X : ℂ[X]) -
        Polynomial.C (c * (Complex.exp (2 * Real.pi * Complex.I / k)) ^ (j : ℕ))) =
      Polynomial.X ^ k - Polynomial.C (c ^ k) := by
  have : NeZero k := ⟨by omega⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  let f : Fin k → ℂ := fun j ↦ c * ζ ^ (j : ℕ)
  have hf : Function.Injective f := fun j₁ j₂ h ↦
    Fin.ext (hζ.pow_inj j₁.isLt j₂.isLt (mul_left_cancel₀ hc h))
  let S : Finset ℂ := Finset.univ.image f
  have hS_card :
      (S.card : WithBot ℕ) = (Polynomial.X ^ k - Polynomial.C (c ^ k) : ℂ[X]).degree := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin,
      Polynomial.degree_X_pow_sub_C (by omega : 0 < k) (c ^ k)]
  have hS_roots : ∀ y ∈ S, (Polynomial.X ^ k - Polynomial.C (c ^ k) : ℂ[X]).eval y = 0 := by
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, f]
    rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) k, pow_mul, hζ.pow_eq_one, one_pow, mul_one, sub_self]
  have hroots := Polynomial.roots_eq_of_degree_eq_card hS_roots hS_card
  have hcard_nat : (Polynomial.X ^ k - Polynomial.C (c ^ k) : ℂ[X]).roots.card =
      (Polynomial.X ^ k - Polynomial.C (c ^ k) : ℂ[X]).natDegree := by
    rw [hroots]; change S.card = _
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin,
      Polynomial.natDegree_X_pow_sub_C]
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (Polynomial.monic_X_pow_sub_C (c ^ k) (by omega)) hcard_nat
  rw [hroots] at hprod
  change ∏ y ∈ S, ((Polynomial.X : ℂ[X]) - Polynomial.C y) = _ at hprod
  rw [← hprod]; symm; exact Finset.prod_image (fun x _ y _ hxy ↦ hf hxy)

private lemma charpoly_nonBacktrackingMatrix_pinwheelGraph_complex {p k : ℕ} (hp : 2 ≤ p)
    (hk : 3 ≤ k) :
    (nonBacktrackingMatrix (pinwheelGraph p k) ℂ).charpoly =
      ((Polynomial.X : ℂ[X]) ^ k - 1) ^ p *
        ((Polynomial.X : ℂ[X]) ^ k + 1) ^ (p - 1) *
        ((Polynomial.X : ℂ[X]) ^ k - Polynomial.C (2 * (p : ℂ) - 1)) := by
  have : NeZero k := ⟨by omega⟩
  have h1 : (1 : Fin k).val = 1 := Fin.val_one_of_two_le (by omega)
  let B := nonBacktrackingMatrix (pinwheelGraph p k) ℂ
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  let η₀ : ℂ := Complex.exp (Real.pi * Complex.I / k)
  have hη₀_pow : η₀ ^ k = -1 := by
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk0, Complex.exp_pi_mul_I]
  let r₀ : ℝ := (2 * (p : ℝ) - 1) ^ (1 / (k : ℝ))
  have hr₀_base : 0 < 2 * (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
    linarith
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hr₀_base _
  have hr₀_pow : r₀ ^ k = 2 * (p : ℝ) - 1 := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀_base.le, one_div_mul_cancel hk0, Real.rpow_one]
  let ξ₀ : ℂ := (r₀ : ℂ)
  have hξ₀_pow : ξ₀ ^ k = 2 * (p : ℂ) - 1 := by
    rw [← Complex.ofReal_pow, hr₀_pow]; push_cast; ring
  let base : Bool ⊕ Unit → ℂ
    | .inl false => 1
    | .inl true => η₀
    | .inr () => ξ₀
  have hbase_ne : ∀ a, base a ≠ 0
    | .inl false => one_ne_zero
    | .inl true => Complex.exp_ne_zero _
    | .inr () => Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  have hbase_pow : ∀ a : Bool ⊕ Unit, base a ^ k =
      match a with | .inl false => 1 | .inl true => -1 | .inr () => 2 * (p : ℂ) - 1 := by
    rintro ((_ | _) | ⟨⟩) <;> simp [base, hη₀_pow, hξ₀_pow]
  let μ : (Bool ⊕ Unit) × Fin k → ℂ := fun ⟨a, j⟩ ↦ base a * ζ ^ (j : ℕ)
  have hμ_pow : ∀ a j, μ (a, j) ^ k = base a ^ k := fun a j ↦ by
    dsimp only [μ]
    rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) k, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hμ : Function.Injective μ := by
    rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h
    have hpow : base a₁ ^ k = base a₂ ^ k := by rw [← hμ_pow a₁ j₁, ← hμ_pow a₂ j₂, h]
    have ha : a₁ = a₂ := by
      have hp_re : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
      have hre1 : (1 : ℂ) ≠ 2 * (p : ℂ) - 1 := fun h' ↦ by
        have := congrArg Complex.re h'; simp at this; linarith
      have hre2 : (-1 : ℂ) ≠ 2 * (p : ℂ) - 1 := fun h' ↦ by
        have := congrArg Complex.re h'; simp at this; linarith
      rw [hbase_pow a₁, hbase_pow a₂] at hpow
      rcases a₁ with (false | true) | ⟨⟩ <;> rcases a₂ with (false | true) | ⟨⟩ <;>
        dsimp only at hpow
      all_goals try rfl
      · norm_num at hpow
      · exact absurd hpow hre1
      · norm_num at hpow
      · exact absurd hpow hre2
      · exact absurd hpow.symm hre1
      · exact absurd hpow.symm hre2
    subst ha
    exact Prod.ext rfl (Fin.ext (hζ.pow_inj j₁.isLt j₂.isLt (mul_left_cancel₀ (hbase_ne a₁) h)))
  let I : (Bool ⊕ Unit) × Fin k → Type := fun s ↦
    Fin (match s.1 with | .inl false => p | .inl true => p - 1 | .inr () => 1)
  let v : ∀ s : (Bool ⊕ Unit) × Fin k, I s → ((pinwheelGraph p k).Dart → ℂ)
    | (.inl false, j), u, d =>
        let cb := pinwheelDartEquiv p hk d; let z := μ (.inl false, j)
        if cb.1 = u then (if cb.2.1 then -(z ^ (cb.2.2 : ℕ)) else z ^ (cb.2.2 : ℕ)) else 0
    | (.inl true, j), u, d =>
        let cb := pinwheelDartEquiv p hk d; let z := μ (.inl true, j)
        if cb.1.val = u.val + 1 then z ^ (cb.2.2 : ℕ)
        else if cb.1.val = 0 then -(z ^ (cb.2.2 : ℕ)) else 0
    | (.inr (), j), _, d => μ (.inr (), j) ^ ((pinwheelDartEquiv p hk d).2.2 : ℕ)
  have heig : ∀ s u, v s u ∈ Module.End.eigenspace (Matrix.toLin' B) (μ s) := by
    rintro ⟨a, j⟩ u
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    ext d
    obtain ⟨⟨c, b, m⟩, rfl⟩ : ∃ x, (pinwheelDartEquiv p hk).symm x = d :=
      ⟨_, (pinwheelDartEquiv p hk).symm_apply_apply d⟩
    rw [nonBacktrackingMatrix_pinwheelGraph_mulVec hk, Pi.smul_apply, smul_eq_mul]
    by_cases hm : m.val + 1 < k
    · have hm1 : (m + 1).val = m.val + 1 := by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hm]
      rcases a with (false | true) | ⟨⟩ <;>
        simp only [hm, ↓reduceIte, v, Equiv.apply_symm_apply, hm1]
      · by_cases hc : c = u <;> cases b <;> simp [hc, pow_succ']
      · split_ifs <;> simp [pow_succ']
      · rw [pow_succ']
    · have hmlast : m.val + 1 = k := by have := m.isLt; omega
      rcases a with (false | true) | ⟨⟩ <;>
        simp only [hm, ↓reduceIte, v, Equiv.apply_symm_apply, Fin.val_zero, pow_zero]
      · have hsum0 : (∑ c' : Fin p, ∑ b' : Bool,
            if c' = u then (if b' then (-1 : ℂ) else 1) else 0) = 0 :=
          Finset.sum_eq_zero fun c' _ ↦ by
            rw [Fintype.sum_bool]; by_cases hc' : c' = u <;> simp [hc']
        have hz : μ (.inl false, j) ^ (m.val + 1) = 1 := by
          rw [hmlast]; exact (hμ_pow (.inl false) j).trans (hbase_pow (.inl false))
        rw [hsum0, zero_sub]
        by_cases hc : c = u <;> cases b <;> simp [hc, ← pow_succ', hz]
      · have hu_lt : u.val < p - 1 := u.isLt
        have hu1 : u.val + 1 < p := by omega
        have hsum_f : ∀ c' : Fin p, (if c'.val = u.val + 1 then (1 : ℂ)
            else if c'.val = 0 then -1 else 0) =
            (if c' = ⟨u.val + 1, hu1⟩ then 1 else 0) - (if c' = ⟨0, by omega⟩ then 1 else 0) :=
          fun c' ↦ by
            by_cases h1' : c'.val = u.val + 1 <;> by_cases h2' : c'.val = 0 <;>
              simp [Fin.ext_iff, h1', h2']
        have hsum0 : (∑ c' : Fin p, ∑ _ : Bool,
            (if c'.val = u.val + 1 then (1 : ℂ) else if c'.val = 0 then -1 else 0)) = 0 := by
          simp_rw [Fintype.sum_bool, hsum_f, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          norm_num
        have hz : μ (.inl true, j) ^ (m.val + 1) = -1 := by
          rw [hmlast]; exact (hμ_pow (.inl true) j).trans (hbase_pow (.inl true))
        rw [hsum0, zero_sub]
        split_ifs <;> simp [← pow_succ', hz]
      · have hz : μ (.inr (), j) ^ (m.val + 1) = 2 * (p : ℂ) - 1 := by
          rw [hmlast]; exact (hμ_pow (.inr ()) j).trans (hbase_pow (.inr ()))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul, Nat.cast_ofNat]
        rw [← pow_succ', hz]; ring
  have hlin : ∀ s, LinearIndependent ℂ (v s) := by
    rintro ⟨(false | true) | ⟨⟩, j⟩ <;> rw [Fintype.linearIndependent_iff] <;> intro f hf u
    · have hd := congrFun hf ((pinwheelDartEquiv p hk).symm (u, false, 0))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
        Equiv.apply_symm_apply, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, pow_zero] at hd
      simpa using hd
    · have hu_lt : u.val < p - 1 := u.isLt
      have hu : u.val + 1 < p := by omega
      have hd := congrFun hf ((pinwheelDartEquiv p hk).symm (⟨u.val + 1, hu⟩, false, 0))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
        Equiv.apply_symm_apply, Fin.val_zero, pow_zero, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_right_cancel_iff, Fin.val_inj] at hd
      simpa using hd
    · have hd := congrFun hf ((pinwheelDartEquiv p hk).symm (⟨0, by omega⟩, false, 0))
      have hsub : ∀ x : Fin 1, x = u := fun x ↦ Subsingleton.elim x u
      simpa [v, Equiv.apply_symm_apply, hsub] using hd
  have hv_lin := sum_eq_zero_of_eigenspace_indep hμ v heig hlin
  have hcard : Fintype.card (Σ s : (Bool ⊕ Unit) × Fin k, I s) =
      Module.finrank ℂ ((pinwheelGraph p k).Dart → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr (pinwheelDartEquiv p hk),
      Fintype.card_sigma, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [I, Fintype.card_fin, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, one_mul]
    have hp1 : p = p - 1 + 1 := by omega
    calc k * (p - 1) + k * p + k * 1 = k * p + k * (p - 1 + 1) := by ring
      _ = k * p + k * p := by rw [← hp1]
      _ = p * (2 * k) := by ring
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hv_lin hcard
  have hmat : LinearMap.toMatrix b b (Matrix.toLin' B) = Matrix.diagonal (fun q ↦ μ q.1) := by
    ext q₁ q₂
    have hbq₂ : Matrix.toLin' B (b q₂) = μ q₂.1 • b q₂ := by
      rw [congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ hv_lin hcard) q₂]
      exact Module.End.mem_eigenspace_iff.mp (heig q₂.1 q₂.2)
    rw [LinearMap.toMatrix_apply, hbq₂, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      b.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hq : q₁ = q₂
    · subst hq; simp
    · simp [hq, Ne.symm hq]
  rw [← Matrix.charpoly_toLin' B, ← LinearMap.charpoly_toMatrix (Matrix.toLin' B) b, hmat,
    Matrix.charpoly_diagonal, Fintype.prod_sigma, Fintype.prod_prod_type, Fintype.prod_sum_type,
    Fintype.prod_bool]
  have hprod0 :
      (∏ j : Fin k, ∏ _ : I (.inl false, j), (Polynomial.X - Polynomial.C (μ (.inl false, j)))) =
        ((Polynomial.X : ℂ[X]) ^ k - 1) ^ p := by
    simp only [I, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
    simpa [μ, base, ζ] using
      congrArg (· ^ p) (prod_X_sub_C_mul_primitive (by omega : 1 ≤ k) one_ne_zero)
  have hprod1 :
      (∏ j : Fin k, ∏ _ : I (.inl true, j), (Polynomial.X - Polynomial.C (μ (.inl true, j)))) =
        ((Polynomial.X : ℂ[X]) ^ k + 1) ^ (p - 1) := by
    have hηp := prod_X_sub_C_mul_primitive (by omega : 1 ≤ k)
      (Complex.exp_ne_zero (Real.pi * Complex.I / k))
    change (∏ j : Fin k, (Polynomial.X - Polynomial.C (η₀ * ζ ^ (j : ℕ)))) = _ at hηp
    rw [show η₀ ^ k = -1 from hη₀_pow, map_neg, map_one, sub_neg_eq_add] at hηp
    simp only [I, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
    simpa [μ, base, ζ] using congrArg (· ^ (p - 1)) hηp
  have hprod2 :
      (∏ a : Unit, ∏ j : Fin k, ∏ _ : I (.inr a, j),
          (Polynomial.X - Polynomial.C (μ (.inr a, j)))) =
        (Polynomial.X : ℂ[X]) ^ k - Polynomial.C (2 * (p : ℂ) - 1) := by
    rw [Fintype.prod_unique]
    have hξp := prod_X_sub_C_mul_primitive (by omega : 1 ≤ k)
      (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
    change (∏ j : Fin k, (Polynomial.X - Polynomial.C (ξ₀ * ζ ^ (j : ℕ)))) = _ at hξp
    rw [hξ₀_pow] at hξp
    simp only [I, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    simpa [μ, base, ζ] using hξp
  rw [hprod0, hprod1, hprod2, mul_comm (((Polynomial.X : ℂ[X]) ^ k + 1) ^ (p - 1))]

/-- **Corollary 3.5.1 (characteristic polynomial)**: for `1 ≤ p`, `3 ≤ k`, and any commutative
ring `R`, `(nonBacktrackingMatrix (pinwheelGraph p k) R).charpoly =
(X ^ k - 1) ^ p * (X ^ k + 1) ^ (p - 1) * (X ^ k - C (2 * p - 1))`. -/
theorem charpoly_nonBacktrackingMatrix_pinwheelGraph (R : Type*) [CommRing R] {p k : ℕ}
    (hp : 1 ≤ p) (hk : 3 ≤ k) :
    (nonBacktrackingMatrix (pinwheelGraph p k) R).charpoly =
      ((Polynomial.X : R[X]) ^ k - 1) ^ p *
        ((Polynomial.X : R[X]) ^ k + 1) ^ (p - 1) *
        ((Polynomial.X : R[X]) ^ k - Polynomial.C (2 * (p : R) - 1)) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [← reindex_nonBacktrackingMatrix R (pinwheelGraphOneIsoCycle hk).symm,
      Matrix.charpoly_reindex, charpoly_nonBacktrackingMatrix_cycleGraph R hk]
    norm_num; simp [sq]
  · have hint : (nonBacktrackingMatrix (pinwheelGraph p k) ℤ).charpoly =
        ((Polynomial.X : ℤ[X]) ^ k - 1) ^ p *
          ((Polynomial.X : ℤ[X]) ^ k + 1) ^ (p - 1) *
          ((Polynomial.X : ℤ[X]) ^ k - Polynomial.C (2 * (p : ℤ) - 1)) := by
      apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
      rw [← Matrix.charpoly_map, map_nonBacktrackingMatrix,
        charpoly_nonBacktrackingMatrix_pinwheelGraph_complex hp2 hk]
      simp [map_sub, map_mul, map_ofNat, map_natCast]
    calc (nonBacktrackingMatrix (pinwheelGraph p k) R).charpoly
        = ((nonBacktrackingMatrix (pinwheelGraph p k) ℤ).map (Int.castRingHom R)).charpoly := by
            rw [map_nonBacktrackingMatrix]
      _ = ((nonBacktrackingMatrix (pinwheelGraph p k) ℤ).charpoly).map (Int.castRingHom R) :=
            Matrix.charpoly_map _ _
      _ = _ := by rw [hint]; simp [map_sub, map_mul, map_ofNat, map_natCast]

/-- **Corollary 3.5.1 (unified root multiplicity)**: for `1 ≤ p` and `3 ≤ k`, the algebraic
multiplicity of `μ : ℂ` in `(nonBacktrackingMatrix (pinwheelGraph p k) ℂ).charpoly` is
`p * 𝟙_{μ^k = 1} + (p - 1) * 𝟙_{μ^k = -1} + 𝟙_{μ^k = 2p - 1}`. -/
theorem rootMultiplicity_charpoly_nonBacktrackingMatrix_pinwheelGraph {p k : ℕ} (hp : 1 ≤ p)
    (hk : 3 ≤ k) (μ : ℂ) :
    (nonBacktrackingMatrix (pinwheelGraph p k) ℂ).charpoly.rootMultiplicity μ =
      p * (if μ ^ k = 1 then 1 else 0) +
        (p - 1) * (if μ ^ k = -1 then 1 else 0) +
        (if μ ^ k = 2 * (p : ℂ) - 1 then 1 else 0) := by
  have hrm_pow : ∀ (q : ℂ[X]) (m : ℕ), q ≠ 0 →
      (q ^ m).rootMultiplicity μ = m * q.rootMultiplicity μ := by
    intro q m hq; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Polynomial.rootMultiplicity_mul (mul_ne_zero hq (pow_ne_zero m hq)), ih]; ring
  have h1_ne : (Polynomial.X : ℂ[X]) ^ k - 1 ≠ 0 := by
    simpa using Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < k) (1 : ℂ)
  have hm1_ne : (Polynomial.X : ℂ[X]) ^ k + 1 ≠ 0 := by
    simpa [sub_neg_eq_add] using Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < k) (-1 : ℂ)
  have h2p_ne : (Polynomial.X : ℂ[X]) ^ k - Polynomial.C (2 * (p : ℂ) - 1) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < k) _
  have hc2p : 2 * (p : ℂ) - 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
    have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; linarith
  rw [charpoly_nonBacktrackingMatrix_pinwheelGraph ℂ hp hk,
    Polynomial.rootMultiplicity_mul (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ h1_ne) (pow_ne_zero _ hm1_ne)) h2p_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ h1_ne) (pow_ne_zero _ hm1_ne)),
    hrm_pow _ p h1_ne, hrm_pow _ (p - 1) hm1_ne,
    show ((Polynomial.X : ℂ[X]) ^ k - 1).rootMultiplicity μ = if μ ^ k = 1 then 1 else 0 by
      simpa using rootMultiplicity_X_pow_sub_C_complex (by omega : 1 ≤ k) one_ne_zero μ,
    show ((Polynomial.X : ℂ[X]) ^ k + 1).rootMultiplicity μ = if μ ^ k = -1 then 1 else 0 by
      simpa [sub_neg_eq_add] using
        rootMultiplicity_X_pow_sub_C_complex (by omega : 1 ≤ k) (neg_ne_zero.mpr one_ne_zero) μ,
    rootMultiplicity_X_pow_sub_C_complex (by omega : 1 ≤ k) hc2p μ]

/-- **Corollary 3.5.1 (multiplicity of `exp(2πij/k)` for `2 ≤ p`)**: `p`. -/
theorem rootMultiplicity_exp_one_charpoly_pinwheelGraph {p k : ℕ} (hp : 2 ≤ p) (hk : 3 ≤ k)
    (j : Fin k) :
    (nonBacktrackingMatrix (pinwheelGraph p k) ℂ).charpoly.rootMultiplicity
        (Complex.exp (2 * Real.pi * Complex.I * j / k)) = p := by
  have hpow := exp_two_pi_mul_I_div_pow_nat (by omega : 1 ≤ k) j
  rw [rootMultiplicity_charpoly_nonBacktrackingMatrix_pinwheelGraph (by omega) hk, hpow]
  simp only [↓reduceIte]
  have hp_r : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
  have hne1 : (1 : ℂ) ≠ -1 := by norm_num
  have hne2 : (1 : ℂ) ≠ 2 * (p : ℂ) - 1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  simp [hne1, hne2]

/-- **Corollary 3.5.1 (multiplicity of `exp(2πi(2j+1)/(2k))` for `2 ≤ p`)**: `p - 1`. -/
theorem rootMultiplicity_exp_neg_one_charpoly_pinwheelGraph {p k : ℕ} (hp : 2 ≤ p) (hk : 3 ≤ k)
    (j : Fin k) :
    (nonBacktrackingMatrix (pinwheelGraph p k) ℂ).charpoly.rootMultiplicity
        (Complex.exp (2 * Real.pi * Complex.I * ((2 * (j : ℕ) + 1 : ℕ) : ℂ) / (2 * k))) =
      p - 1 := by
  have hpow : (Complex.exp
      (2 * Real.pi * Complex.I * ((2 * (j : ℕ) + 1 : ℕ) : ℂ) / (2 * k))) ^ k = -1 := by
    rw [← Complex.exp_nat_mul]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (k : ℂ) * (2 * Real.pi * Complex.I * ((2 * (j : ℕ) + 1 : ℕ) : ℂ) / (2 * k)) =
        Real.pi * Complex.I + (j : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hk0]; ring
    rw [hmul, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [rootMultiplicity_charpoly_nonBacktrackingMatrix_pinwheelGraph (by omega) hk, hpow]
  simp only [↓reduceIte]
  have hp_r : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
  have hne1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hne2 : (-1 : ℂ) ≠ 2 * (p : ℂ) - 1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  simp [hne1, hne2]

/-- **Corollary 3.5.1 (multiplicity of `k`-th roots of `2p - 1` for `2 ≤ p`)**: `1`. -/
theorem rootMultiplicity_pow_eq_charpoly_pinwheelGraph {p k : ℕ} (hp : 2 ≤ p) (hk : 3 ≤ k)
    {μ : ℂ} (hμ : μ ^ k = 2 * (p : ℂ) - 1) :
    (nonBacktrackingMatrix (pinwheelGraph p k) ℂ).charpoly.rootMultiplicity μ = 1 := by
  rw [rootMultiplicity_charpoly_nonBacktrackingMatrix_pinwheelGraph (by omega) hk, hμ]
  simp only [↓reduceIte]
  have hp_r : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
  have hne1 : 2 * (p : ℂ) - 1 ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hne2 : 2 * (p : ℂ) - 1 ≠ -1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  simp [hne1, hne2]

/-- **Corollary 3.5.1 (multiplicity for `p = 1`)**: `exp(2πij/k)` has multiplicity `2`. -/
theorem rootMultiplicity_exp_one_charpoly_pinwheelGraph_one {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    (nonBacktrackingMatrix (pinwheelGraph 1 k) ℂ).charpoly.rootMultiplicity
        (Complex.exp (2 * Real.pi * Complex.I * j / k)) = 2 := by
  have hpow := exp_two_pi_mul_I_div_pow_nat (by omega : 1 ≤ k) j
  rw [rootMultiplicity_charpoly_nonBacktrackingMatrix_pinwheelGraph le_rfl hk, hpow]; norm_num

/-- **Corollary 3.5.1 (spectrum characterization)**: `μ ∈ spectrum ℂ (nonBacktrackingMatrix
(pinwheelGraph p k) ℂ)` iff `μ ^ k = 1`, `2 ≤ p ∧ μ ^ k = -1`, or `μ ^ k = 2 * p - 1`. -/
theorem mem_spectrum_nonBacktrackingMatrix_pinwheelGraph_complex_iff {p k : ℕ} (hp : 1 ≤ p)
    (hk : 3 ≤ k) (μ : ℂ) :
    μ ∈ spectrum ℂ (nonBacktrackingMatrix (pinwheelGraph p k) ℂ) ↔
      μ ^ k = 1 ∨ (2 ≤ p ∧ μ ^ k = -1) ∨ μ ^ k = 2 * (p : ℂ) - 1 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_nonBacktrackingMatrix_pinwheelGraph ℂ hp hk,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow]
  simp only [mul_eq_zero, pow_eq_zero_iff (by omega : p ≠ 0), Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C, sub_eq_zero]
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp
  · have hpos : p - 1 ≠ 0 := by omega
    have h2p : 2 ≤ p := hp2
    simp [pow_eq_zero_iff hpos, add_eq_zero_iff_eq_neg, h2p]; tauto

/-- **Corollary 3.5.1 (complex spectrum for `2 ≤ p`)**: complete set equality for
`spectrum ℂ (nonBacktrackingMatrix (pinwheelGraph p k) ℂ)`. -/
theorem spectrum_nonBacktrackingMatrix_pinwheelGraph_complex {p k : ℕ} (hp : 2 ≤ p)
    (hk : 3 ≤ k) :
    spectrum ℂ (nonBacktrackingMatrix (pinwheelGraph p k) ℂ) =
      {μ : ℂ | μ ^ k = 1} ∪ {μ : ℂ | μ ^ k = -1} ∪ {μ : ℂ | μ ^ k = 2 * (p : ℂ) - 1} := by
  ext μ
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  rw [mem_spectrum_nonBacktrackingMatrix_pinwheelGraph_complex_iff (by omega : 1 ≤ p) hk]
  simp [hp]; tauto

/-- **Corollary 3.5.1 (complex spectrum for `p = 1`)**. -/
theorem spectrum_nonBacktrackingMatrix_pinwheelGraph_one_complex {k : ℕ} (hk : 3 ≤ k) :
    spectrum ℂ (nonBacktrackingMatrix (pinwheelGraph 1 k) ℂ) =
      Set.range (fun j : Fin k ↦ Complex.exp (2 * Real.pi * Complex.I * j / k)) := by
  rw [← spectrum_nonBacktrackingMatrix_cycleGraph_complex hk]
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← reindex_nonBacktrackingMatrix ℂ (pinwheelGraphOneIsoCycle hk).symm, Matrix.charpoly_reindex]

/-- Irreducibility of `nonBacktrackingMatrix (pinwheelGraph p k) ℝ` for `2 ≤ p` and `3 ≤ k`
via Proposition 2.3. -/
theorem isIrreducible_nonBacktrackingMatrix_pinwheelGraph {p k : ℕ} (hp : 2 ≤ p) (hk : 3 ≤ k) :
    (nonBacktrackingMatrix (pinwheelGraph p k) ℝ).IsIrreducible := by
  refine nonBacktrackingMatrix_isIrreducible (pinwheelGraph p k) (connected_pinwheelGraph p k)
    ?_ ?_
  · intro hreg; have hdeg := hreg (Sum.inl ()); rw [degree_pinwheelGraph_inl p hk] at hdeg; omega
  · rintro (⟨⟩ | ⟨c, j⟩)
    · rw [degree_pinwheelGraph_inl p hk]; omega
    · rw [degree_pinwheelGraph_inr hk c j]

/-- **Corollary 3.5.1 (spectral radius)**: for `1 ≤ p` and `3 ≤ k`,
`(nonBacktrackingMatrix (pinwheelGraph p k) ℝ).realSpectralRadius = (2 * p - 1) ^ (1 / k)`. -/
theorem realSpectralRadius_nonBacktrackingMatrix_pinwheelGraph {p k : ℕ} (hp : 1 ≤ p)
    (hk : 3 ≤ k) :
    (nonBacktrackingMatrix (pinwheelGraph p k) ℝ).realSpectralRadius =
      (2 * (p : ℝ) - 1) ^ (1 / (k : ℝ)) := by
  have : NeZero k := ⟨by omega⟩
  let e := pinwheelDartEquiv p hk
  let : Nonempty (pinwheelGraph p k).Dart := ⟨e.symm (⟨0, by omega⟩, false, 0)⟩
  let r : ℝ := (2 * (p : ℝ) - 1) ^ (1 / (k : ℝ))
  have hr_base_pos : 0 < 2 * (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; linarith
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hr_base_pos _
  have hr_pow : r ^ k = 2 * (p : ℝ) - 1 := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_base_pos.le]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hk0, Real.rpow_one]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (nonBacktrackingMatrix_nonneg (pinwheelGraph p k) ℝ)
    (v := fun d ↦ r ^ ((e d).2.2 : ℕ)) (fun d ↦ pow_pos hr_pos _) ?_
  ext d
  obtain ⟨⟨c, b, i⟩, rfl⟩ : ∃ x, e.symm x = d := ⟨e d, e.symm_apply_apply d⟩
  rw [nonBacktrackingMatrix_pinwheelGraph_mulVec hk, Pi.smul_apply, smul_eq_mul]
  dsimp only [e]
  rw [(pinwheelDartEquiv p hk).apply_symm_apply]
  split_ifs with hi
  · have h1 : (1 : Fin k).val = 1 := Fin.val_one_of_two_le (by omega)
    have hi1 : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hi]
    rw [(pinwheelDartEquiv p hk).apply_symm_apply, hi1, pow_succ']
  · have hlast : i.val + 1 = k := by have := i.isLt; omega
    simp_rw [(pinwheelDartEquiv p hk).apply_symm_apply, Fin.val_zero, pow_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    rw [← pow_succ', hlast, hr_pow]; ring

end PinwheelGraphs

end Papers.arxiv_2011_09385
