module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aninda Chakraborty, "Abundance of Matrices
   In Gaussian Integers", arXiv:2010.10305 (v1), https://arxiv.org/abs/2010.10305v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2010_10305.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2010_10305.CentralPreservation
import Papers.arxiv_2010_10305.StoneCechKernel

/-!
# Unit-Vector Characterizations for Image Partition Regular Matrices Over Gaussian Rationals

This module proves the Stone-Čech minimal-ideal and piecewise-syndetic characterizations of
when an image partition regular matrix over `FractionRing GaussianInt` (`ℚ[i]`) admits rational
or Gaussian-integer preimages of the all-ones vector `1⃗`, under standard Lean axioms for Aninda
Chakraborty's *"Abundance of Matrices In Gaussian Integers"* (`arXiv:2010.10305v1`).

## Main declarations

1. **Minimal-ideal ultrafilter shifting and congruence test sets**: right-identity minimal
   idempotent selection (`p + q = p`) for `p ∈ K(βℤ[i])`, norm-controlled shifting of central
   solutions along constant-image vectors, and divisibility-congruence neighborhoods in
   `pure l + q ∈ K(βℤ[i])`.
2. **Rational all-ones preimage characterizations**: equivalence between `∃ s ∈ ℚ[i]^v, A s = 1⃗`
   and coordinatewise `P^u`-solvability along `lℤ[i]`-concentrated minimal-ideal ultrafilters
   both with coordinatewise nonzero inputs (`exists_mulVec_eq_one_iff_exists_nonzero_ideal_sol`)
   and with arbitrary Gaussian-integer inputs (`exists_mulVec_eq_one_iff_exists_ideal_sol`).
3. **Gaussian-integer all-ones preimage and piecewise-syndetic characterization**: equivalence
   between coordinatewise nonzero solvability `A z ∈ P^u` in every piecewise syndetic subset
   `P ⊆ ℤ[i] \ {0}` and `∃ z ∈ ℤ[i]^v, A z = 1⃗`
   (`forall_piecewiseSyndetic_sol_iff_exists_gaussianInt_mulVec_eq_one`), using Smith normal form
   over the principal ideal domain `GaussianInt` (`Submodule.smithNormalForm`) to separate `1⃗`
   from `A(ℤ[i]^v) ∩ ℤ[i]^u` modulo a nonzero invariant factor or Gaussian prime.
4. **Sharpness and non-vacuity witnesses**: positive witness on the `3 × 2` arithmetic progression
   matrix (`arithProg_unitVector_witness`), strict separation between `ℚ[i]`-solvability and
   `ℤ[i]`-solvability on the `1 × 1` matrix `(2)`
   (`two_one_by_one_separates_rational_and_integral_unitVec`), and negative witness on the `3 × 2`
   Schur matrix (`schur_not_exists_mulVec_eq_one_witness`).

## Source correspondence

- `main.tex` (`arXiv:2010.10305v1`):
  - Lemma 1.2 (`main.tex:111-160`): `exists_mulVec_eq_one_iff_exists_ideal_sol`
  - Lemma 2.4 (, `main.tex:253-305`):
    `exists_mulVec_eq_one_iff_exists_nonzero_ideal_sol`
  - Theorem 2.5 (`main.tex:308-324`):
    `forall_piecewiseSyndetic_sol_iff_exists_gaussianInt_mulVec_eq_one`,
    `arithProg_unitVector_witness`,
    `two_one_by_one_separates_rational_and_integral_unitVec`,
    `schur_not_exists_mulVec_eq_one_witness`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_10305

open Filter Set Topology Matrix
open scoped PaperLib.UltrafilterSemigroup

local instance instT2SpaceMultiplicativeUnitVec {X : Type*} [TopologicalSpace X] [T2Space X] :
    T2Space (Multiplicative X) :=
  (Homeomorph.ofAdd (X := X)).symm.isEmbedding.t2Space

/-! ### 1. Minimal-Ideal Shifting, Norm Bounds, and Congruence Ultrafilter Helpers -/

private lemma exists_minimalIdempotent_add_eq_self {p : Ultrafilter GaussianInt}
    (hp : p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)) :
    ∃ q : Ultrafilter GaussianInt, AddSemigroup.IsMinimalIdempotentElem q ∧ p + q = p := by
  obtain ⟨L, hL, hpL⟩ := AddSemigroup.mem_minimalIdeal_iff.mp hp
  have hLM := AddSemigroup.isMinimalLeftIdeal_multiplicative_iff.mpr hL
  obtain ⟨qM, hqM_L, hqM_idem⟩ := Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hLM
  have hq : AddSemigroup.IsMinimalIdempotentElem qM.toAdd :=
    AddSemigroup.isMinimalIdempotentElem_multiplicative_iff.mp
      (Semigroup.isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hLM hqM_L hqM_idem)
  have hmul : Multiplicative.ofAdd p * qM = Multiplicative.ofAdd p :=
    Semigroup.mul_eq_self_of_mem_isMinimalLeftIdeal_of_isIdempotentElem hLM hpL hqM_L hqM_idem
  exact ⟨qM.toAdd, hq, congrArg Multiplicative.toAdd hmul⟩

private lemma exists_gaussianInt_const_mulVec_of_mulVec_eq_one {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    {s : Fin v → FractionRing GaussianInt} (hs : A.mulVec s = fun _ ↦ 1) :
    ∃ (l : GaussianInt) (w : Fin v → GaussianInt),
      l ≠ 0 ∧ ∀ i : Fin u,
        mulVecGaussian A w i = algebraMap GaussianInt (FractionRing GaussianInt) l := by
  let F := FractionRing GaussianInt
  obtain ⟨d, B, hd_pos, hdB⟩ := exists_pos_nat_smul_entries_gaussianInt
    (Matrix.of fun (_ : Fin 1) (j : Fin v) ↦ s j)
  refine ⟨(d : GaussianInt), fun j ↦ B 0 j, Nat.cast_ne_zero.mpr hd_pos.ne', fun i ↦ ?_⟩
  rw [mulVecGaussian_apply]
  have hsum : ∑ j : Fin v, A i j * algebraMap GaussianInt F (B 0 j) =
      (d : F) * (A.mulVec s i) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hdB 0 j]
    simp only [Matrix.of_apply]
    ring
  rw [hsum, congrFun hs i, mul_one, map_natCast]

private lemma add_ne_zero_of_norm_lt {a b : GaussianInt} (hlt : a.norm < b.norm) :
    a + b ≠ 0 := by
  intro hzero
  have hb : b = -a := eq_neg_of_add_eq_zero_right hzero
  have hnorm_eq : b.norm = a.norm := by rw [hb]; simp [Zsqrtd.norm]
  omega

private lemma exists_nonzero_sol_of_mulVecGaussian_const {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (hA : IsImagePartitionRegularGaussian A)
    {l : GaussianInt} {w : Fin v → GaussianInt}
    (hw : ∀ i : Fin u,
      mulVecGaussian A w i = algebraMap GaussianInt (FractionRing GaussianInt) l)
    {p : Ultrafilter GaussianInt}
    (hp : p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt))
    (hlp : {x : GaussianInt | l ∣ x} ∈ p)
    {P : Set GaussianInt} (hPp : P ∈ p) :
    ∃ (z : Fin v → GaussianInt) (y : Fin u → GaussianInt),
      (∀ j : Fin v, z j ≠ 0) ∧
      ∀ i : Fin u, y i ∈ P ∧
        mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) (y i) := by
  obtain ⟨q, hq, hpq⟩ := exists_minimalIdempotent_add_eq_self hp
  have hP'_mem : {b : GaussianInt | Set.leftAddPreimageSet b P ∈ q} ∈ p :=
    Ultrafilter.mem_add_iff_leftAddPreimageSet.mp (hpq.symm ▸ hPp)
  obtain ⟨b, ⟨hbP, hQb⟩, ⟨t, rfl⟩⟩ :=
    Ultrafilter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hPp hP'_mem) hlp)
  let R : ℕ := Finset.univ.sup (fun j : Fin v ↦ (t * w j).norm.natAbs)
  obtain ⟨x, yx, hx_norm, hyx⟩ := isIPRGaussian_preserves_central hA hq hQb R
  refine ⟨(fun j ↦ t * w j) + x, fun i ↦ l * t + yx i, fun j ↦ ?_, fun i ↦ ?_⟩
  · change t * w j + x j ≠ 0
    let tw : GaussianInt := t * w j
    have hnn : 0 ≤ tw.norm := by
      change 0 ≤ tw.re * tw.re - -1 * tw.im * tw.im
      nlinarith [mul_self_nonneg tw.re, mul_self_nonneg tw.im]
    have hnat_le : tw.norm.natAbs ≤ R :=
      Finset.le_sup (f := fun b : Fin v ↦ (t * w b).norm.natAbs) (Finset.mem_univ j)
    have hint_le : tw.norm ≤ (R : ℤ) := by omega
    exact add_ne_zero_of_norm_lt (lt_of_le_of_lt hint_le (hx_norm j))
  · refine ⟨Set.mem_leftAddPreimageSet_iff.mp (hyx i).2.1, ?_⟩
    rw [mulVecGaussian_add, Pi.add_apply, mulVecGaussian_smul]
    dsimp only
    rw [hw i, (hyx i).2.2, map_add, map_mul, mul_comm]

private lemma not_natCast_dvd_of_norm_lt {w : GaussianInt} (hw : w ≠ 0) {r : ℕ}
    (hr : w.norm.natAbs + 1 ≤ r) : ¬ ((r : GaussianInt) ∣ w) := by
  rintro ⟨k, hk⟩
  have hk_ne : k ≠ 0 := fun h0 ↦ hw (by simp [hk, h0])
  have hk_pos : 1 ≤ k.norm := GaussianInt.norm_pos.mpr hk_ne
  have hw_pos : 0 < w.norm := GaussianInt.norm_pos.mpr hw
  have hnorm : w.norm = ((r : ℤ) * (r : ℤ)) * k.norm := by
    rw [hk, Zsqrtd.norm_mul]; simp [Zsqrtd.norm]
  have hw_le : w.norm ≤ (w.norm.natAbs : ℤ) := by omega
  have hr_int : (w.norm.natAbs : ℤ) + 1 ≤ (r : ℤ) := by exact_mod_cast hr
  nlinarith

private lemma exists_minimalIdeal_congruence_ultrafilter {l m : GaussianInt}
    (hl : l ≠ 0) (hm : m ≠ 0) :
    ∃ p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt),
      {w : GaussianInt | l ∣ w} ∈ p ∧
      {t : GaussianInt | t ≠ 0 ∧ m ∣ (t - l)} ∈ p := by
  obtain ⟨q, hq⟩ :=
    AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative (S := Ultrafilter GaussianInt)
  obtain ⟨hqK, hq_idem⟩ := AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hq
  let p : Ultrafilter GaussianInt := pure l + q
  have hpK : p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt) :=
    AddSemigroup.isTwoSidedIdeal_minimalIdeal.add_left (pure l) hqK
  have hldvd_p : {w : GaussianInt | l ∣ w} ∈ p := by
    rw [Ultrafilter.mem_pure_add_iff]
    refine Filter.mem_of_superset (dvd_mem_of_isIdempotentElem hl hq_idem) fun y hy ↦ ?_
    rw [Set.mem_leftAddPreimageSet_iff]
    exact dvd_add dvd_rfl hy
  have hmdvd_p : {t : GaussianInt | m ∣ (t - l)} ∈ p := by
    rw [Ultrafilter.mem_pure_add_iff]
    refine Filter.mem_of_superset (dvd_mem_of_isIdempotentElem hm hq_idem) fun y hy ↦ ?_
    rw [Set.mem_leftAddPreimageSet_iff]
    simpa [add_sub_cancel_left] using hy
  have hne_p : {t : GaussianInt | t ≠ 0} ∈ p := compl_singleton_zero_mem_of_mem_minimalIdeal hpK
  exact ⟨p, hpK, hldvd_p, Filter.inter_mem hne_p hmdvd_p⟩

/-! ### 2. Rational All-Ones Preimages and Minimal-Ideal Solvability -/

private lemma exists_mulVec_eq_one_of_exists_ideal_sol {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (hsol : ∃ l : GaussianInt, l ≠ 0 ∧
      ∀ p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt),
        {w : GaussianInt | l ∣ w} ∈ p →
        ∀ P ∈ p, ∃ (z : Fin v → GaussianInt) (y : Fin u → GaussianInt),
          ∀ i : Fin u, y i ∈ P ∧
            mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) (y i)) :
    ∃ s : Fin v → FractionRing GaussianInt, A.mulVec s = fun _ ↦ 1 := by
  classical
  let F := FractionRing GaussianInt
  let oneF : Fin u → F := fun _ ↦ 1
  by_contra hnot_ex
  have hnot_mem : oneF ∉ LinearMap.range A.mulVecLin := fun ⟨s, hs⟩ ↦
    hnot_ex ⟨s, by simpa [Matrix.mulVecLin_apply, oneF] using hs⟩
  obtain ⟨f, hf_one, hf_map⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot_mem inferInstance
  have hf_rep : ∀ w : Fin u → F, f w = ∑ i : Fin u, f (Pi.single i 1) * w i := fun w ↦ by
    conv_lhs => rw [show w = ∑ i : Fin u, w i • Pi.single i (1 : F) by
      ext j; simp [Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨d, M_u, hd_pos, hdM⟩ := exists_pos_nat_smul_entries_gaussianInt
    (Matrix.of fun (_ : Fin 1) (i : Fin u) ↦ f (Pi.single i 1))
  let u_vec : Fin u → GaussianInt := fun i ↦ M_u 0 i
  have hu_cast : ∀ w : Fin u → F,
      ∑ i : Fin u, algebraMap GaussianInt F (u_vec i) * w i = (d : F) * f w := fun w ↦ by
    rw [hf_rep w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [u_vec]
    rw [← hdM 0 i]
    simp only [Matrix.of_apply]
    ring
  let S : GaussianInt := ∑ i : Fin u, u_vec i
  have hS_ne : S ≠ 0 := by
    intro hS0
    have hcast : algebraMap GaussianInt F S = (d : F) * f oneF := by
      simpa [S, oneF, map_sum] using hu_cast oneF
    rw [hS0, map_zero] at hcast
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne') hf_one hcast.symm
  obtain ⟨l, hl_ne, hl_sol⟩ := hsol
  have hlS_ne : l * S ≠ 0 := mul_ne_zero hl_ne hS_ne
  obtain ⟨r, hr_ge, hr_prime, _⟩ :=
    exists_prime_mod_four_eq_three ((l * S).norm.natAbs + l.norm.natAbs + 1)
  have hr_ne : (r : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hr_prime.ne_zero
  have hr_ndvd : ¬ ((r : GaussianInt) ∣ l * S) :=
    not_natCast_dvd_of_norm_lt hlS_ne (by omega)
  obtain ⟨p, hpK, hlp, hPp⟩ := exists_minimalIdeal_congruence_ultrafilter hl_ne hr_ne
  obtain ⟨z, y, hy⟩ := hl_sol p hpK hlp {t : GaussianInt | t ≠ 0 ∧ (r : GaussianInt) ∣ (t - l)} hPp
  have hy_mem_range : (fun i ↦ algebraMap GaussianInt F (y i)) ∈ LinearMap.range A.mulVecLin :=
    ⟨fun j ↦ algebraMap GaussianInt F (z j), funext fun i ↦ by
      simpa [Matrix.mulVecLin_apply, mulVecGaussian_apply, Matrix.mulVec, dotProduct] using
        (hy i).2⟩
  have hfy_zero : f (fun i ↦ algebraMap GaussianInt F (y i)) = 0 := by
    have hmem_bot : f (fun i ↦ algebraMap GaussianInt F (y i)) ∈ (⊥ : Submodule F F) :=
      hf_map ▸ Submodule.mem_map_of_mem hy_mem_range
    simpa using hmem_bot
  have hdot_zero : ∑ i : Fin u, u_vec i * y i = 0 := by
    apply IsFractionRing.injective GaussianInt F
    rw [map_zero, map_sum]
    simpa [map_mul, hfy_zero] using hu_cast (fun i ↦ algebraMap GaussianInt F (y i))
  have hdvd_diff : (r : GaussianInt) ∣ ∑ i : Fin u, u_vec i * (y i - l) :=
    Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hy i).1.2 (u_vec i)
  have hdiff_eq : ∑ i : Fin u, u_vec i * (y i - l) =
      (∑ i : Fin u, u_vec i * y i) - l * S := by
    simp only [mul_sub, Finset.sum_sub_distrib, S, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (u_vec i) l
  rw [hdiff_eq, hdot_zero, zero_sub, dvd_neg] at hdvd_diff
  exact hr_ndvd hdvd_diff

/-- For every image partition regular matrix `A` over `FractionRing GaussianInt`, `A` maps some
vector in `(FractionRing GaussianInt)^v` to the all-ones vector if and only if there exists a
nonzero `l : GaussianInt` such that for every `p` in the minimal ideal of
`Ultrafilter GaussianInt` concentrating on multiples of `l` and every `P ∈ p`, there exists a
coordinatewise nonzero vector `z : Fin v → GaussianInt` whose image under `A` lies in `P^u`. -/
theorem exists_mulVec_eq_one_iff_exists_nonzero_ideal_sol {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (hA : IsImagePartitionRegularGaussian A) :
    (∃ s : Fin v → FractionRing GaussianInt, A.mulVec s = fun _ ↦ 1) ↔
      ∃ l : GaussianInt, l ≠ 0 ∧
        ∀ p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt),
          {w : GaussianInt | l ∣ w} ∈ p →
          ∀ P ∈ p, ∃ (z : Fin v → GaussianInt) (y : Fin u → GaussianInt),
            (∀ j : Fin v, z j ≠ 0) ∧
            ∀ i : Fin u, y i ∈ P ∧
              mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) (y i) := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨l, hl_ne, hl_sol⟩ ↦
    exists_mulVec_eq_one_of_exists_ideal_sol
      ⟨l, hl_ne, fun p hpK hlp P hPp ↦
        let ⟨z, y, _, hy⟩ := hl_sol p hpK hlp P hPp; ⟨z, y, hy⟩⟩⟩
  obtain ⟨l, w, hl_ne, hw⟩ := exists_gaussianInt_const_mulVec_of_mulVec_eq_one hs
  exact ⟨l, hl_ne, fun p hpK hlp P hPp ↦
    exists_nonzero_sol_of_mulVecGaussian_const hA hw hpK hlp hPp⟩

/-- For every image partition regular matrix `A` over `FractionRing GaussianInt`, `A` maps some
vector in `(FractionRing GaussianInt)^v` to the all-ones vector if and only if there exists a
nonzero `l : GaussianInt` such that for every `p` in the minimal ideal of
`Ultrafilter GaussianInt` concentrating on multiples of `l` and every `P ∈ p`, there exists a
vector `z : Fin v → GaussianInt` whose image under `A` lies in `P^u`. -/
theorem exists_mulVec_eq_one_iff_exists_ideal_sol {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (hA : IsImagePartitionRegularGaussian A) :
    (∃ s : Fin v → FractionRing GaussianInt, A.mulVec s = fun _ ↦ 1) ↔
      ∃ l : GaussianInt, l ≠ 0 ∧
        ∀ p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt),
          {w : GaussianInt | l ∣ w} ∈ p →
          ∀ P ∈ p, ∃ (z : Fin v → GaussianInt) (y : Fin u → GaussianInt),
            ∀ i : Fin u, y i ∈ P ∧
              mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) (y i) := by
  refine ⟨fun hs ↦ ?_, exists_mulVec_eq_one_of_exists_ideal_sol⟩
  obtain ⟨l, hl_ne, hl_sol⟩ := (exists_mulVec_eq_one_iff_exists_nonzero_ideal_sol hA).mp hs
  exact ⟨l, hl_ne, fun p hpK hlp P hPp ↦
    let ⟨z, y, _, hy⟩ := hl_sol p hpK hlp P hPp; ⟨z, y, hy⟩⟩

/-! ### 3. Smith Normal Form Separation and Piecewise-Syndetic Characterization -/

private lemma exists_linearMap_dvd_sep_of_notMem_submodule {u : ℕ}
    {N : Submodule GaussianInt (Fin u → GaussianInt)} {x : Fin u → GaussianInt} (hx : x ∉ N) :
    ∃ (m : GaussianInt) (φ : (Fin u → GaussianInt) →ₗ[GaussianInt] GaussianInt),
      m ≠ 0 ∧ (∀ y ∈ N, m ∣ φ y) ∧ ¬ (m ∣ φ x) := by
  classical
  obtain ⟨n, snf⟩ := N.smithNormalForm (Pi.basisFun GaussianInt (Fin u))
  have hnot_both : ¬ ((∀ i : Fin u, i ∉ Set.range snf.f → snf.bM.coord i x = 0) ∧
      ∀ k : Fin n, snf.a k ∣ snf.bM.coord (snf.f k) x) := by
    rintro ⟨hout, hin⟩
    apply hx
    rw [← snf.bM.sum_repr x]
    refine Submodule.sum_mem N fun i _ ↦ ?_
    by_cases hi : i ∈ Set.range snf.f
    · obtain ⟨k, rfl⟩ := hi
      obtain ⟨c, hc⟩ := hin k
      change snf.bM.coord (snf.f k) x • snf.bM (snf.f k) ∈ N
      rw [hc, mul_comm, mul_smul, ← snf.snf k]
      exact Submodule.smul_mem N c (snf.bN k).2
    · change snf.bM.coord i x • snf.bM i ∈ N
      rw [hout i hi, zero_smul]
      exact N.zero_mem
  by_cases hout_all : ∀ i : Fin u, i ∉ Set.range snf.f → snf.bM.coord i x = 0
  · have hnot_in : ¬ ∀ k : Fin n, snf.a k ∣ snf.bM.coord (snf.f k) x :=
      fun hin ↦ hnot_both ⟨hout_all, hin⟩
    push Not at hnot_in
    obtain ⟨k, hk_ndvd⟩ := hnot_in
    let φ : (Fin u → GaussianInt) →ₗ[GaussianInt] GaussianInt := snf.bM.coord (snf.f k)
    have hφ_N : ∀ y ∈ N, snf.a k ∣ φ y := fun y hy ↦ by
      refine ⟨snf.bN.coord k ⟨y, hy⟩, ?_⟩
      change (snf.bM.coord (snf.f k) ∘ₗ N.subtype) ⟨y, hy⟩ = _
      rw [snf.coord_apply_embedding_eq_smul_coord]
      simp [smul_eq_mul]
    by_cases ha0 : snf.a k = 0
    · have hφx_ne : φ x ≠ 0 := fun h0 ↦ hk_ndvd (by simp [ha0, h0, φ])
      obtain ⟨r, hr_ge, hr_prime, _⟩ :=
        exists_prime_mod_four_eq_three ((φ x).norm.natAbs + 1)
      refine ⟨(r : GaussianInt), φ, Nat.cast_ne_zero.mpr hr_prime.ne_zero, fun y hy ↦ ?_,
        not_natCast_dvd_of_norm_lt hφx_ne hr_ge⟩
      have hy0 : φ y = 0 := zero_dvd_iff.mp (ha0 ▸ hφ_N y hy)
      simp [hy0]
    · exact ⟨snf.a k, φ, ha0, hφ_N, hk_ndvd⟩
  · push Not at hout_all
    obtain ⟨i₀, hi₀_not, hi₀_ne⟩ := hout_all
    let φ : (Fin u → GaussianInt) →ₗ[GaussianInt] GaussianInt := snf.bM.coord i₀
    obtain ⟨r, hr_ge, hr_prime, _⟩ :=
      exists_prime_mod_four_eq_three ((φ x).norm.natAbs + 1)
    refine ⟨(r : GaussianInt), φ, Nat.cast_ne_zero.mpr hr_prime.ne_zero, fun y hy ↦ ?_,
      not_natCast_dvd_of_norm_lt hi₀_ne hr_ge⟩
    have hy0 : φ y = 0 := snf.le_ker_coord_of_notMem_range hi₀_not hy
    simp [hy0]

private def integralImageSubmodule {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) :
    Submodule GaussianInt (Fin u → GaussianInt) where
  carrier := {y : Fin u → GaussianInt |
    ∃ z : Fin v → GaussianInt,
      mulVecGaussian A z = fun i ↦ algebraMap GaussianInt (FractionRing GaussianInt) (y i)}
  zero_mem' := ⟨0, by funext i; simp⟩
  add_mem' := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ⟨z₁ + z₂, by
    rw [mulVecGaussian_add, hz₁, hz₂]
    funext i; simp [map_add]⟩
  smul_mem' := fun c _ ⟨z, hz⟩ ↦ ⟨fun j ↦ c * z j, by
    rw [mulVecGaussian_smul, hz]
    funext i; simp [map_mul]⟩

/-- For every image partition regular matrix `A` over `FractionRing GaussianInt`, every additively
piecewise syndetic subset `P ⊆ {0}ᶜ` of `GaussianInt` contains all coordinates of `A z` for some
coordinatewise nonzero `z : Fin v → GaussianInt` if and only if there exists a Gaussian-integer
vector `z : Fin v → GaussianInt` mapped by `A` to the all-ones vector. -/
theorem forall_piecewiseSyndetic_sol_iff_exists_gaussianInt_mulVec_eq_one {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (hA : IsImagePartitionRegularGaussian A) :
    (∀ P : Set GaussianInt, P ⊆ {0}ᶜ → P.IsAddPiecewiseSyndeticSet →
      ∃ (z : Fin v → GaussianInt) (y : Fin u → GaussianInt),
        (∀ j : Fin v, z j ≠ 0) ∧
        ∀ i : Fin u, y i ∈ P ∧
          mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) (y i)) ↔
      ∃ z : Fin v → GaussianInt, mulVecGaussian A z = fun _ ↦ 1 := by
  refine ⟨fun hPS_sol ↦ ?_, fun ⟨w, hw⟩ P _ hPS ↦ ?_⟩
  · let N := integralImageSubmodule A
    let oneZ : Fin u → GaussianInt := fun _ ↦ 1
    by_contra hnot_ex
    have hnot_mem : oneZ ∉ N := fun ⟨z, hz⟩ ↦ hnot_ex ⟨z, by simpa [oneZ] using hz⟩
    obtain ⟨m, φ, hm_ne, hφ_N, hφ_one⟩ := exists_linearMap_dvd_sep_of_notMem_submodule hnot_mem
    obtain ⟨p, hpK, _, hPp⟩ :=
      exists_minimalIdeal_congruence_ultrafilter (l := 1) one_ne_zero hm_ne
    let P : Set GaussianInt := {t : GaussianInt | t ≠ 0 ∧ m ∣ (t - 1)}
    have hP_sub : P ⊆ {0}ᶜ := fun _ ht ↦ ht.1
    have hP_ps : P.IsAddPiecewiseSyndeticSet :=
      Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr ⟨p, hpK, hPp⟩
    obtain ⟨z, y, _, hy⟩ := hPS_sol P hP_sub hP_ps
    have hyN : y ∈ N := ⟨z, funext fun i ↦ (hy i).2⟩
    have hdvd_diff : m ∣ φ (y - oneZ) := by
      have hsum : y - oneZ = ∑ i : Fin u, (y i - 1) • Pi.single i (1 : GaussianInt) := by
        funext j; simp [oneZ, Pi.single_apply]
      rw [hsum, map_sum]
      refine Finset.dvd_sum fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      exact dvd_mul_of_dvd_left (hy i).1.2 _
    rw [map_sub] at hdvd_diff
    have hdvd_one : m ∣ φ oneZ := by
      have hsub := dvd_sub (hφ_N y hyN) hdvd_diff
      rwa [sub_sub_cancel] at hsub
    exact hφ_one hdvd_one
  · obtain ⟨p, hpK, hPp⟩ := Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mp hPS
    have hw_cast : ∀ i : Fin u,
        mulVecGaussian A w i = algebraMap GaussianInt (FractionRing GaussianInt) 1 := fun i ↦ by
      simpa using congrFun hw i
    have h1p : {x : GaussianInt | (1 : GaussianInt) ∣ x} ∈ p :=
      Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ one_dvd _
    exact exists_nonzero_sol_of_mulVecGaussian_const hA hw_cast hpK h1p hPp

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

/-- Positive witness on the `3 × 2` arithmetic progression matrix: it is image partition regular
over `FractionRing GaussianInt`, admits an integral all-ones preimage `![1, 0]`, and therefore
satisfies both the piecewise-syndetic solvability condition and the minimal-ideal ultrafilter
characterization. -/
theorem arithProg_unitVector_witness :
    let A : Matrix (Fin 3) (Fin 2) (FractionRing GaussianInt) :=
      Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
        if j = 0 then (1 : FractionRing GaussianInt)
        else ((i : ℕ) : FractionRing GaussianInt)
    IsImagePartitionRegularGaussian A ∧
    (∃ z : Fin 2 → GaussianInt, mulVecGaussian A z = fun _ ↦ 1) ∧
    (∃ s : Fin 2 → FractionRing GaussianInt, A.mulVec s = fun _ ↦ 1) ∧
    ∀ P : Set GaussianInt, P ⊆ {0}ᶜ → P.IsAddPiecewiseSyndeticSet →
      ∃ (z : Fin 2 → GaussianInt) (y : Fin 3 → GaussianInt),
        (∀ j : Fin 2, z j ≠ 0) ∧
        ∀ i : Fin 3, y i ∈ P ∧
          mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) (y i) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) (FractionRing GaussianInt) :=
    Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      if j = 0 then (1 : FractionRing GaussianInt)
      else ((i : ℕ) : FractionRing GaussianInt)
  have hA : IsImagePartitionRegularGaussian A := isImagePartitionRegularGaussian_arithProg
  have hz : ∃ z : Fin 2 → GaussianInt, mulVecGaussian A z = fun _ ↦ 1 := by
    refine ⟨![1, 0], funext fun i ↦ ?_⟩
    rw [mulVecGaussian_apply, Fin.sum_univ_two]
    simp [A]
  refine ⟨hA, hz, ⟨![1, 0], ?_⟩,
    (forall_piecewiseSyndetic_sol_iff_exists_gaussianInt_mulVec_eq_one hA).mpr hz⟩
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Separation witness on the `1 × 1` matrix `(2)` over `FractionRing GaussianInt`: it is image
partition regular and admits the rational all-ones preimage `(1 / 2)` (hence satisfies the
minimal-ideal ultrafilter characterization with `l = 2`), yet admits no Gaussian-integer all-ones
preimage (and hence fails universal piecewise-syndetic solvability). -/
theorem two_one_by_one_separates_rational_and_integral_unitVec :
    let A : Matrix (Fin 1) (Fin 1) (FractionRing GaussianInt) :=
      Matrix.of fun _ _ : Fin 1 ↦ (2 : FractionRing GaussianInt)
    IsImagePartitionRegularGaussian A ∧
    (∃ s : Fin 1 → FractionRing GaussianInt, A.mulVec s = fun _ ↦ 1) ∧
    (∃ l : GaussianInt, l ≠ 0 ∧
      ∀ p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt),
        {w : GaussianInt | l ∣ w} ∈ p →
        ∀ P ∈ p, ∃ (z : Fin 1 → GaussianInt) (y : Fin 1 → GaussianInt),
          (∀ j : Fin 1, z j ≠ 0) ∧
          ∀ i : Fin 1, y i ∈ P ∧
            mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) (y i)) ∧
    ¬ (∃ z : Fin 1 → GaussianInt, mulVecGaussian A z = fun _ ↦ 1) ∧
    ¬ (∀ P : Set GaussianInt, P ⊆ {0}ᶜ → P.IsAddPiecewiseSyndeticSet →
      ∃ (z : Fin 1 → GaussianInt) (y : Fin 1 → GaussianInt),
        (∀ j : Fin 1, z j ≠ 0) ∧
        ∀ i : Fin 1, y i ∈ P ∧
          mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) (y i)) := by
  dsimp only
  let F := FractionRing GaussianInt
  let A : Matrix (Fin 1) (Fin 1) F := Matrix.of fun _ _ : Fin 1 ↦ (2 : F)
  have hA_eq : A = ((2 : ℕ) : F) • Matrix.of (fun _ _ : Fin 1 ↦ (1 : F)) := by
    ext i j; simp [A]
  have hA : IsImagePartitionRegularGaussian A :=
    hA_eq ▸ isImagePartitionRegularGaussian_one_by_one.smul_pos (by omega)
  have hrat : ∃ s : Fin 1 → F, A.mulVec s = fun _ ↦ 1 := by
    refine ⟨fun _ ↦ (2 : F)⁻¹, funext fun _ ↦ ?_⟩
    simp [Matrix.mulVec, dotProduct, A]
  have hnot_int : ¬ ∃ z : Fin 1 → GaussianInt, mulVecGaussian A z = fun _ ↦ 1 := by
    rintro ⟨z, hz⟩
    have h0 := congrFun hz 0
    rw [mulVecGaussian_apply, Fin.sum_univ_one] at h0
    simp only [A, Matrix.of_apply] at h0
    have hcast : algebraMap GaussianInt F (2 * z 0) = algebraMap GaussianInt F 1 := by
      simpa [map_mul, map_ofNat, map_one] using h0
    have heq := IsFractionRing.injective GaussianInt F hcast
    have hre := congrArg Zsqrtd.re heq
    simp at hre
    omega
  exact ⟨hA, hrat, (exists_mulVec_eq_one_iff_exists_nonzero_ideal_sol hA).mp hrat, hnot_int,
    mt (forall_piecewiseSyndetic_sol_iff_exists_gaussianInt_mulVec_eq_one hA).mp hnot_int⟩

/-- Non-vacuity witness on the `3 × 2` Schur matrix `![![1, 0], ![0, 1], ![1, 1]]`: it is image
partition regular over `FractionRing GaussianInt`, yet admits no rational all-ones preimage and
therefore fails both minimal-ideal ultrafilter solvability conditions. -/
theorem schur_not_exists_mulVec_eq_one_witness :
    let A : Matrix (Fin 3) (Fin 2) (FractionRing GaussianInt) :=
      Matrix.of ![![(1 : FractionRing GaussianInt), 0], ![0, 1], ![1, 1]]
    IsImagePartitionRegularGaussian A ∧
    ¬ (∃ s : Fin 2 → FractionRing GaussianInt, A.mulVec s = fun _ ↦ 1) ∧
    ¬ (∃ l : GaussianInt, l ≠ 0 ∧
      ∀ p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt),
        {w : GaussianInt | l ∣ w} ∈ p →
        ∀ P ∈ p, ∃ (z : Fin 2 → GaussianInt) (y : Fin 3 → GaussianInt),
          (∀ j : Fin 2, z j ≠ 0) ∧
          ∀ i : Fin 3, y i ∈ P ∧
            mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) (y i)) ∧
    ¬ (∃ l : GaussianInt, l ≠ 0 ∧
      ∀ p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt),
        {w : GaussianInt | l ∣ w} ∈ p →
        ∀ P ∈ p, ∃ (z : Fin 2 → GaussianInt) (y : Fin 3 → GaussianInt),
          ∀ i : Fin 3, y i ∈ P ∧
            mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) (y i)) := by
  dsimp only
  let F := FractionRing GaussianInt
  let A : Matrix (Fin 3) (Fin 2) F := Matrix.of ![![(1 : F), 0], ![0, 1], ![1, 1]]
  have hA : IsImagePartitionRegularGaussian A := isImagePartitionRegularGaussian_schur
  have hnot_rat : ¬ ∃ s : Fin 2 → F, A.mulVec s = fun _ ↦ 1 := by
    rintro ⟨s, hs⟩
    have hs0 : s 0 = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A] using congrFun hs 0
    have hs1 : s 1 = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A] using congrFun hs 1
    have hs2 : s 0 + s 1 = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A] using congrFun hs 2
    rw [hs0, hs1] at hs2
    exact one_ne_zero (add_left_cancel (hs2.trans (add_zero (1 : F)).symm))
  exact ⟨hA, hnot_rat,
    mt (exists_mulVec_eq_one_iff_exists_nonzero_ideal_sol hA).mpr hnot_rat,
    mt (exists_mulVec_eq_one_iff_exists_ideal_sol hA).mpr hnot_rat⟩

end Papers.arxiv_2010_10305
