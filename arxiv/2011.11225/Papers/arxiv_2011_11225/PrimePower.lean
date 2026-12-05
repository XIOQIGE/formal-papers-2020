module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, Zeev Dvir, "Proof of the Kakeya
   set conjecture over rings of integers modulo square-free $N$", arXiv:2011.11225,
   https://arxiv.org/abs/2011.11225, DOI: https://doi.org/10.5070/c61055361. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11225.Defs
public import PaperLib.LinearAlgebra.Matrix.PointHyperplaneIncidence

import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Exponential
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Kakeya Bounds over Prime Powers `ZMod (p ^ k)` and Matching Vector Families

This module formalizes the prime-power rank reduction and matching vector lower bound for Kakeya
sets over `ZMod (p ^ k)` (`arXiv:2011.11225`, Section 5) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2011.11225».rank_zmod_le_rank_complex_of_isPrimitiveRoot`: complex-to-`ZMod p`
  rank reduction for matrices with entries in `{0, 1, γ, ..., γ ^ (p ^ k - 1)}` (Lemma 5.1).
* `Papers.«arxiv-2011.11225».rank_pointHyperplane_zmod_le_card_of_isRingKakeyaSet`: every ring
  Kakeya set `S ⊆ Fin n → ZMod (p ^ k)` (`1 ≤ n`) satisfies
  `(Matrix.pointHyperplane (ZMod p) (ZMod (p ^ k)) n).rank ≤ S.card` (Theorem 1.6).
* `Papers.«arxiv-2011.11225».MatchingVectorFamily`,
  `Papers.«arxiv-2011.11225».MatchingVectorFamily.u_injective`,
  `Papers.«arxiv-2011.11225».MatchingVectorFamily.v_injective`: matching vector families over
  `ZMod N`.
* `Papers.«arxiv-2011.11225».rank_pointHyperplane_ge_of_matchingVector`: a matching vector family
  of size `m` over `ZMod N` yields `m ≤ (Matrix.pointHyperplane F (ZMod N) n).rank`
  (Lemma 5.3).
* `Papers.«arxiv-2011.11225».yuanGuoKanFamily` and
  `Papers.«arxiv-2011.11225».exists_matchingVectorFamily_ge`: explicit quadratic matching vector
  family construction of size `⌈√(N / (n - 2))⌉ ^ (n - 2) ≥ (N / (n - 2)) ^ ((n - 2) / 2)` for
  all `N ≥ 1` and `n ≥ 3`.
* `Papers.«arxiv-2011.11225».card_ge_of_primePow_isRingKakeyaSet_matchingVector`: combined lower
  bound `((p : ℝ) ^ k / (n - 2)) ^ ((n - 2) / 2) ≤ S.card` for Kakeya sets over `ZMod (p ^ k)`.

## Source correspondence

* Section 1: Theorem 1.6.
* Section 5: Lemma 5.1, Theorem 1.6, Definition 5.2 (Matching Vectors), Lemma 5.3,
  Theorem 5.4 (Yuan--Guo--Kan), and final prime-power Kakeya lower bound.
-/

namespace Papers.arxiv_2011_11225

public section

/-! ### 1. Complex-to-`ZMod p` rank reduction for prime-power roots of unity -/

/-- Complex-to-`ZMod p` rank reduction: if `γ : ℂ` is a primitive `p ^ k`-th root of unity
(`p` prime) and every entry of `M : Matrix m n ℂ` is either `0` or a power `γ ^ t`, then the
support-indicator matrix over `ZMod p` has rank at most `M.rank`. -/
theorem rank_zmod_le_rank_complex_of_isPrimitiveRoot
    [DecidableEq ℂ] {p k : ℕ} [Fact p.Prime] {γ : ℂ} (hγ : IsPrimitiveRoot γ (p ^ k))
    {m n : Type*} [Finite m] [Fintype n] (M : Matrix m n ℂ)
    (hM : ∀ i j, M i j = 0 ∨ ∃ t : Fin (p ^ k), M i j = γ ^ (t : ℕ)) :
    (Matrix.of fun i j ↦ if M i j = 0 then (0 : ZMod p) else 1).rank ≤ M.rank := by
  have hp : p.Prime := Fact.out
  let Mhat : Matrix m n (ZMod p) := Matrix.of fun i j ↦ if M i j = 0 then (0 : ZMod p) else 1
  set r : ℕ := Mhat.rank
  obtain ⟨row, col, hdet_ne⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := Mhat) (p := r)).mp le_rfl
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨row, col, ?_⟩
  intro hdet_C
  have hex_t : ∀ i j, ∃ t : Fin (p ^ k), M i j ≠ 0 → M i j = γ ^ (t : ℕ) := by
    intro i j
    by_cases hij : M i j = 0
    · exact ⟨⟨0, pow_pos hp.pos k⟩, fun hne ↦ absurd hij hne⟩
    · obtain ⟨t, ht⟩ := (hM i j).resolve_left hij
      exact ⟨t, fun _ ↦ ht⟩
  choose t ht using hex_t
  let Q : Matrix (Fin r) (Fin r) (Polynomial ℤ) := Matrix.of fun a b ↦
    if M (row a) (col b) = 0 then 0 else Polynomial.X ^ ((t (row a) (col b) : Fin (p ^ k)) : ℕ)
  let f : Polynomial ℤ := Q.det
  let φ₁ : Polynomial ℤ →+* ZMod p :=
    (Int.castRingHom (ZMod p)).comp (Polynomial.evalRingHom (1 : ℤ))
  have hQ₁ : Q.map φ₁ = Mhat.submatrix row col := by
    ext a b
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Q, Mhat, Matrix.of_apply, φ₁,
      RingHom.comp_apply, Polynomial.coe_evalRingHom]
    by_cases h : M (row a) (col b) = 0
    · simp [h]
    · simp [h]
  have hnotdvd : ¬ ((p : ℤ) ∣ f.eval 1) := by
    intro hdvd
    apply hdet_ne
    have hzero : ((f.eval 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval 1) p).mpr hdvd
    have hmap : φ₁ f = (Q.map φ₁).det := RingHom.map_det φ₁ Q
    change ((f.eval 1 : ℤ) : ZMod p) = (Q.map φ₁).det at hmap
    rw [hQ₁] at hmap
    rw [← hmap]
    exact hzero
  let φ₂ : Polynomial ℤ →+* ℂ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) γ
  have hQ₂ : Q.map φ₂ = M.submatrix row col := by
    ext a b
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Q, Matrix.of_apply, φ₂,
      Polynomial.coe_eval₂RingHom]
    split_ifs with h
    · simp [h]
    · simp only [Polynomial.eval₂_X_pow]
      exact (ht (row a) (col b) h).symm
  have hφ₂_zero : φ₂ f = 0 := by
    have hmap : φ₂ f = (Q.map φ₂).det := RingHom.map_det φ₂ Q
    rw [hQ₂] at hmap
    rw [hmap]
    exact hdet_C
  have haeval : Polynomial.aeval γ (f.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ := by
      ext
      simp
    rw [hcomp]
    exact hφ₂_zero
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hmin : Polynomial.cyclotomic (p ^ k) ℚ = minpoly ℚ γ :=
    hγ.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (pow_pos hp.pos k))
  have hdvd_rat : (Polynomial.cyclotomic (p ^ k) ℤ).map (algebraMap ℤ ℚ) ∣
      f.map (algebraMap ℤ ℚ) := by
    rw [Polynomial.map_cyclotomic, hmin]
    exact minpoly.dvd ℚ γ haeval
  have hg_monic : (Polynomial.cyclotomic (p ^ k) ℤ).Monic :=
    Polynomial.cyclotomic.monic (p ^ k) ℤ
  have hdvd_int : Polynomial.cyclotomic (p ^ k) ℤ ∣ f := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hg_monic]
    apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    rw [Polynomial.map_modByMonic (algebraMap ℤ ℚ) hg_monic, Polynomial.map_zero,
      Polynomial.modByMonic_eq_zero_iff_dvd (hg_monic.map (algebraMap ℤ ℚ))]
    exact hdvd_rat
  have hdvd_eval : (Polynomial.cyclotomic (p ^ k) ℤ).eval 1 ∣ f.eval 1 :=
    map_dvd (Polynomial.evalRingHom (1 : ℤ)) hdvd_int
  cases k with
  | zero =>
    simp only [pow_zero, Polynomial.cyclotomic_one, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, zero_dvd_iff] at hdvd_eval
    exact hnotdvd ⟨0, by simp [hdvd_eval]⟩
  | succ k' =>
    rw [Polynomial.eval_one_cyclotomic_prime_pow k'] at hdvd_eval
    exact hnotdvd hdvd_eval

/-! ### 2. Rank lower bound for Kakeya sets over `ZMod (p ^ k)` -/

private lemma pow_zmod_val_eq_pow {N : ℕ} (hN : N ≠ 0) {γ : ℂ} (hγ : γ ^ N = 1)
    (m : ℕ) (z : ZMod N) (hm : (m : ZMod N) = z) :
    γ ^ z.val = γ ^ m := by
  let _ : NeZero N := ⟨hN⟩
  have hmod : m % N = z.val := by
    rw [← ZMod.val_natCast (n := N) m, hm]
  calc
    γ ^ z.val = γ ^ (m % N) := by rw [hmod]
    _ = 1 ^ (m / N) * γ ^ (m % N) := by rw [one_pow, one_mul]
    _ = (γ ^ N) ^ (m / N) * γ ^ (m % N) := by rw [hγ]
    _ = γ ^ (N * (m / N) + m % N) := by rw [pow_add, pow_mul]
    _ = γ ^ m := by rw [Nat.div_add_mod]

private lemma primePow_vec_decomp {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {x : Fin n → ZMod (p ^ k)} (hx : x ≠ 0) :
    ∃ j < k, ∃ b : Fin n → ZMod (p ^ k),
      isRingDirectionVec (p ^ k) n b ∧
      (∃ i₀ : Fin n, IsUnit (b i₀)) ∧
      x = (p ^ j : ZMod (p ^ k)) • b := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let J : Finset ℕ := (Finset.range k).filter fun j ↦ ∀ i : Fin n, p ^ j ∣ (x i).val
  have hJ0 : 0 ∈ J := by
    simp only [J, Finset.mem_filter, Finset.mem_range, pow_zero, one_dvd, implies_true, and_true]
    omega
  let j : ℕ := J.max' ⟨0, hJ0⟩
  have hj_mem : j ∈ J := Finset.max'_mem J ⟨0, hJ0⟩
  have hj_lt : j < k := (Finset.mem_filter.mp hj_mem).1 |> Finset.mem_range.mp
  have hj_dvd : ∀ i : Fin n, p ^ j ∣ (x i).val := (Finset.mem_filter.mp hj_mem).2
  have hex_not_dvd : ∃ i₀ : Fin n, ¬ (p ^ (j + 1) ∣ (x i₀).val) := by
    by_cases hjk : j + 1 < k
    · by_contra hall
      push Not at hall
      have hmem1 : j + 1 ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hall⟩
      have hle := Finset.le_max' J (j + 1) hmem1
      omega
    · have hjk_eq : j + 1 = k := by omega
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      refine ⟨i₀, fun hdvd ↦ ?_⟩
      have hval_pos : 0 < (x i₀).val :=
        Nat.pos_of_ne_zero fun h0 ↦ hi₀ (ZMod.val_injective (p ^ k) (h0.trans ZMod.val_zero.symm))
      have hval_lt : (x i₀).val < p ^ (j + 1) := by
        rw [hjk_eq]
        exact ZMod.val_lt (x i₀)
      exact Nat.not_lt_of_ge (Nat.le_of_dvd hval_pos hdvd) hval_lt
  obtain ⟨i₀, hi₀_not_dvd⟩ := hex_not_dvd
  let b : Fin n → ZMod (p ^ k) := fun i ↦ (((x i).val / p ^ j : ℕ) : ZMod (p ^ k))
  have hb_unit : IsUnit (b i₀) := by
    have hnotp : ¬ (p ∣ (x i₀).val / p ^ j) := by
      intro hdvd
      apply hi₀_not_dvd
      calc
        p ^ (j + 1) = p ^ j * p := by rw [pow_succ]
        _ ∣ p ^ j * ((x i₀).val / p ^ j) := Nat.mul_dvd_mul_left (p ^ j) hdvd
        _ = (x i₀).val := Nat.mul_div_cancel' (hj_dvd i₀)
    have hcop_p : ((x i₀).val / p ^ j).Coprime p := (hp.coprime_iff_not_dvd.mpr hnotp).symm
    have hcop_pk : ((x i₀).val / p ^ j).Coprime (p ^ k) := hcop_p.pow_right k
    exact ⟨ZMod.unitOfCoprime _ hcop_pk, rfl⟩
  have hb_dir : isRingDirectionVec (p ^ k) n b :=
    (isRingDirectionVec_primePow_iff hp hk b).mpr ⟨i₀, hb_unit⟩
  have hx_eq : x = (p ^ j : ZMod (p ^ k)) • b := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, b]
    norm_cast
    rw [Nat.mul_div_cancel' (hj_dvd i), ZMod.natCast_zmod_val]
  exact ⟨j, hj_lt, b, hb_dir, ⟨i₀, hb_unit⟩, hx_eq⟩

private lemma exists_supported_row_for_primePow
    {p k n : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hn : 1 ≤ n)
    {S : Finset (Fin n → ZMod (p ^ k))} (hS : IsRingKakeyaSet (p ^ k) n S)
    (γ : ℂ) (hγ : IsPrimitiveRoot γ (p ^ k)) (x : Fin n → ZMod (p ^ k)) :
    ∃ r : (Fin n → ZMod (p ^ k)) → ℂ,
      (∀ z, z ∉ S → r z = 0) ∧
      (∀ y : Fin n → ZMod (p ^ k),
        (x ⬝ᵥ y = 0 → ∃ t : Fin (p ^ k), ∑ z, r z * γ ^ (z ⬝ᵥ y).val = γ ^ (t : ℕ)) ∧
        (x ⬝ᵥ y ≠ 0 → ∑ z, r z * γ ^ (z ⬝ᵥ y).val = 0)) := by
  classical
  have hp : p.Prime := Fact.out
  have hN_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  let _ : NeZero (p ^ k) := ⟨hN_ne⟩
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨a₀, ha₀⟩ := nonempty_of_isRingKakeyaSet (Nat.one_le_pow k p hp.pos) hn hS
    refine ⟨fun z ↦ if z = a₀ then (1 : ℂ) else 0, ?_, ?_⟩
    · intro z hz
      have hne : z ≠ a₀ := fun heq ↦ hz (heq ▸ ha₀)
      simp [hne]
    · intro y
      constructor
      · intro _
        refine ⟨⟨(a₀ ⬝ᵥ y).val, ZMod.val_lt _⟩, ?_⟩
        simp
      · intro hne
        simp at hne
  · obtain ⟨j, hj_lt, b, hb_dir, ⟨i₀, hi₀_unit⟩, hx_eq⟩ := primePow_vec_decomp hp hk hx0
    let d : RingDirection (p ^ k) n := RingDirection.mk b hb_dir
    let a : Fin n → ZMod (p ^ k) := chosenBasepoint S hS d
    let q : ℕ := p ^ (k - j)
    let φ : Fin q → (Fin n → ZMod (p ^ k)) := fun t ↦ a + (t : ℕ) • x
    have hφ_mem : ∀ t : Fin q, φ t ∈ S := by
      intro t
      have hline : φ t ∈ Kakeya.affineLine a b := by
        rw [Kakeya.mem_affineLine_iff]
        refine ⟨((t : ℕ) * p ^ j : ℕ), ?_⟩
        simp only [φ]
        rw [hx_eq, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ k)), smul_smul]
        congr 2
        push_cast
        ring
      rw [← RingDirection.affineLine_rep_mk a b hb_dir] at hline
      exact Finset.mem_coe.mp (affineLine_chosenBasepoint_subset S hS d hline)
    have hφ_inj : Function.Injective φ := by
      intro t₁ t₂ ht
      have hdiff_aux : ∀ s₁ s₂ : Fin q, s₁.1 ≤ s₂.1 → φ s₁ = φ s₂ → s₁ = s₂ := by
        intro s₁ s₂ hs hfeq
        have hsub : (s₂.1 - s₁.1) • x = 0 := by
          have h1 : s₁.1 • x = s₂.1 • x := add_left_cancel hfeq
          have h2 : s₁.1 • x + (s₂.1 - s₁.1) • x = s₁.1 • x := by
            rw [← add_nsmul, Nat.add_sub_cancel' hs, ← h1]
          exact add_left_cancel (h2.trans (add_zero _).symm)
        have hcoord : ((s₂.1 - s₁.1 : ℕ) : ZMod (p ^ k)) * ((p ^ j : ZMod (p ^ k)) * b i₀) =
            0 := by
          have h0 := congrFun hsub i₀
          rw [hx_eq] at h0
          simpa [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] using h0
        have hmul0 : (((s₂.1 - s₁.1) * p ^ j : ℕ) : ZMod (p ^ k)) = 0 := by
          have h1 : (((s₂.1 - s₁.1) * p ^ j : ℕ) : ZMod (p ^ k)) * b i₀ = 0 := by
            push_cast
            rw [mul_assoc]
            exact hcoord
          exact hi₀_unit.mul_left_eq_zero.mp h1
        have hdvd_pk : p ^ k ∣ (s₂.1 - s₁.1) * p ^ j :=
          (ZMod.natCast_eq_zero_iff _ _).mp hmul0
        have hpk_eq : p ^ k = q * p ^ j := by
          dsimp only [q]
          rw [← pow_add, Nat.sub_add_cancel hj_lt.le]
        rw [hpk_eq] at hdvd_pk
        have hdvd_q : q ∣ s₂.1 - s₁.1 :=
          (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos j)).mp hdvd_pk
        have hlt_q : s₂.1 - s₁.1 < q := lt_of_le_of_lt (Nat.sub_le s₂.1 s₁.1) s₂.2
        have hsub0 : s₂.1 - s₁.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_q hlt_q
        exact Fin.ext (by omega)
      rcases le_total t₁.1 t₂.1 with h12 | h21
      · exact hdiff_aux t₁ t₂ h12 ht
      · exact (hdiff_aux t₂ t₁ h21 ht.symm).symm
    let r : (Fin n → ZMod (p ^ k)) → ℂ := fun z ↦
      if z ∈ Finset.univ.image φ then (q : ℂ)⁻¹ else 0
    refine ⟨r, ?_, ?_⟩
    · intro z hz
      have hnot : z ∉ Finset.univ.image φ := by
        intro himg
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp himg
        exact hz (hφ_mem t)
      exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot
    · intro y
      let ζ : ℂ := γ ^ (x ⬝ᵥ y).val
      have hsum_eq : ∑ z : Fin n → ZMod (p ^ k), r z * γ ^ (z ⬝ᵥ y).val =
          γ ^ (a ⬝ᵥ y).val * ((q : ℂ)⁻¹ * ∑ t ∈ Finset.range q, ζ ^ t) := by
        have h1 : (∑ z : Fin n → ZMod (p ^ k), r z * γ ^ (z ⬝ᵥ y).val) =
            ∑ z ∈ Finset.univ.image φ, (q : ℂ)⁻¹ * γ ^ (z ⬝ᵥ y).val := by
          have hite : ∀ z : Fin n → ZMod (p ^ k), r z * γ ^ (z ⬝ᵥ y).val =
              if z ∈ Finset.univ.image φ then (q : ℂ)⁻¹ * γ ^ (z ⬝ᵥ y).val else 0 := by
            intro z
            dsimp only [r]
            split_ifs <;> simp
          simp_rw [hite]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1, Finset.sum_image (fun t₁ _ t₂ _ ht ↦ hφ_inj ht), ← Finset.mul_sum]
        have hterm : ∀ t : Fin q, γ ^ (φ t ⬝ᵥ y).val = γ ^ (a ⬝ᵥ y).val * ζ ^ (t : ℕ) := by
          intro t
          have hcast : (((a ⬝ᵥ y).val + (t : ℕ) * (x ⬝ᵥ y).val : ℕ) : ZMod (p ^ k)) =
              φ t ⬝ᵥ y := by
            simp only [φ, add_dotProduct, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ k)), smul_dotProduct,
              smul_eq_mul]
            push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          rw [pow_zmod_val_eq_pow hN_ne hγ.pow_eq_one _ _ hcast, pow_add,
            mul_comm (t : ℕ), pow_mul]
        simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun t ↦ ζ ^ t)]
        ring
      have hq_pos : (0 : ℂ) ≠ (q : ℂ) := by
        have : (q : ℕ) ≠ 0 := pow_ne_zero _ hp.ne_zero
        exact_mod_cast this.symm
      constructor
      · intro hdot0
        refine ⟨⟨(a ⬝ᵥ y).val, ZMod.val_lt _⟩, ?_⟩
        have hζ1 : ζ = 1 := by simp [ζ, hdot0]
        rw [hsum_eq, hζ1]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [inv_mul_cancel₀ hq_pos.symm, mul_one]
      · intro hdot_ne
        have hζ_pow : ζ ^ q = 1 := by
          have hcast : (((x ⬝ᵥ y).val * q : ℕ) : ZMod (p ^ k)) = (0 : ZMod (p ^ k)) := by
            push_cast
            rw [ZMod.natCast_zmod_val, hx_eq, smul_dotProduct, smul_eq_mul]
            have hqk : ((q : ZMod (p ^ k)) * (p ^ j : ZMod (p ^ k))) = 0 := by
              dsimp only [q]
              norm_cast
              rw [← pow_add, Nat.sub_add_cancel hj_lt.le, ZMod.natCast_self]
            calc
              (p ^ j : ZMod (p ^ k)) * (b ⬝ᵥ y) * (q : ZMod (p ^ k))
                = ((q : ZMod (p ^ k)) * (p ^ j : ZMod (p ^ k))) * (b ⬝ᵥ y) := by ring
              _ = 0 := by rw [hqk, zero_mul]
          calc
            ζ ^ q = γ ^ ((x ⬝ᵥ y).val * q) := by rw [← pow_mul]
            _ = γ ^ (0 : ZMod (p ^ k)).val :=
              (pow_zmod_val_eq_pow hN_ne hγ.pow_eq_one ((x ⬝ᵥ y).val * q) 0 hcast).symm
            _ = 1 := by simp
        have hζ_ne : ζ ≠ 1 := by
          intro h1
          have hdvd := (hγ.pow_eq_one_iff_dvd (x ⬝ᵥ y).val).mp h1
          have hval_pos : 0 < (x ⬝ᵥ y).val :=
            Nat.pos_of_ne_zero fun h0 ↦
              hdot_ne (ZMod.val_injective (p ^ k) (h0.trans ZMod.val_zero.symm))
          exact Nat.not_lt_of_ge (Nat.le_of_dvd hval_pos hdvd) (ZMod.val_lt (x ⬝ᵥ y))
        have hgeom : ∑ t ∈ Finset.range q, ζ ^ t = 0 := by
          have hm : (∑ t ∈ Finset.range q, ζ ^ t) * (ζ - 1) = ζ ^ q - 1 := geom_sum_mul ζ q
          rw [hζ_pow, sub_self] at hm
          exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hζ_ne)
        rw [hsum_eq, hgeom, mul_zero, mul_zero]

/-- Prime-power rank lower bound: for any prime `p`, `k : ℕ`, and ambient dimension `1 ≤ n`, every
ring Kakeya set `S ⊆ Fin n → ZMod (p ^ k)` satisfies
`(Matrix.pointHyperplane (ZMod p) (ZMod (p ^ k)) n).rank ≤ S.card`. -/
theorem rank_pointHyperplane_zmod_le_card_of_isRingKakeyaSet
    {p k n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {S : Finset (Fin n → ZMod (p ^ k))} (hS : IsRingKakeyaSet (p ^ k) n S) :
    (Matrix.pointHyperplane (ZMod p) (ZMod (p ^ k)) n).rank ≤ S.card := by
  classical
  have hp : p.Prime := Fact.out
  cases k with
  | zero =>
    obtain ⟨a₀, ha₀⟩ := nonempty_of_isRingKakeyaSet (by norm_num : 1 ≤ p ^ 0) hn hS
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
    have hle1 : (Matrix.pointHyperplane (ZMod p) (ZMod (p ^ 0)) n).rank ≤ 1 := by
      calc
        (Matrix.pointHyperplane (ZMod p) (ZMod (p ^ 0)) n).rank
          ≤ Fintype.card (Fin n → ZMod (p ^ 0)) :=
            Matrix.rank_le_card_of_support_subset _ Finset.univ
              (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
        _ = 1 := by simp [pow_zero]
    exact hle1.trans hcard_pos
  | succ k' =>
    have hk : 1 ≤ k' + 1 := Nat.succ_pos k'
    have hN_ne : p ^ (k' + 1) ≠ 0 := pow_ne_zero (k' + 1) hp.ne_zero
    let _ : NeZero (p ^ (k' + 1)) := ⟨hN_ne⟩
    let γ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((p ^ (k' + 1) : ℕ) : ℂ))
    have hγ : IsPrimitiveRoot γ (p ^ (k' + 1)) := Complex.isPrimitiveRoot_exp (p ^ (k' + 1)) hN_ne
    let F : Matrix (Fin n → ZMod (p ^ (k' + 1))) (Fin n → ZMod (p ^ (k' + 1))) ℂ :=
      Matrix.of fun z y ↦ γ ^ (z ⬝ᵥ y).val
    choose r hr_supp hr_dot using fun x ↦ exists_supported_row_for_primePow hk hn hS γ hγ x
    let Mtilde : Matrix (Fin n → ZMod (p ^ (k' + 1))) (Fin n → ZMod (p ^ (k' + 1))) ℂ :=
      Matrix.of r
    have hprod_entries : ∀ x y : Fin n → ZMod (p ^ (k' + 1)),
        (Mtilde * F) x y = 0 ∨ ∃ t : Fin (p ^ (k' + 1)), (Mtilde * F) x y = γ ^ (t : ℕ) := by
      intro x y
      simp only [Matrix.mul_apply, Mtilde, F, Matrix.of_apply]
      by_cases hdot : x ⬝ᵥ y = 0
      · exact Or.inr ((hr_dot x y).1 hdot)
      · exact Or.inl ((hr_dot x y).2 hdot)
    have hhat_eq :
        (Matrix.of fun x y : Fin n → ZMod (p ^ (k' + 1)) ↦
          if (Mtilde * F) x y = 0 then (0 : ZMod p) else 1) =
          Matrix.pointHyperplane (ZMod p) (ZMod (p ^ (k' + 1))) n := by
      ext x y
      simp only [Matrix.of_apply, Matrix.pointHyperplane_apply, Matrix.mul_apply, Mtilde, F]
      by_cases hdot : x ⬝ᵥ y = 0
      · obtain ⟨t, ht⟩ := (hr_dot x y).1 hdot
        have hne : (∑ z : Fin n → ZMod (p ^ (k' + 1)), r x z * γ ^ (z ⬝ᵥ y).val) ≠ 0 := by
          rw [ht]
          exact pow_ne_zero _ (hγ.ne_zero hN_ne)
        simp [hdot, hne]
      · have h0 : (∑ z : Fin n → ZMod (p ^ (k' + 1)), r x z * γ ^ (z ⬝ᵥ y).val) = 0 :=
          (hr_dot x y).2 hdot
        simp [hdot, h0]
    have hrank_red :
        (Matrix.pointHyperplane (ZMod p) (ZMod (p ^ (k' + 1))) n).rank ≤ (Mtilde * F).rank := by
      rw [← hhat_eq]
      exact rank_zmod_le_rank_complex_of_isPrimitiveRoot hγ (Mtilde * F) hprod_entries
    have hrank_mul : (Mtilde * F).rank ≤ Mtilde.rank := Matrix.rank_mul_le_left Mtilde F
    have hsupp : Function.support Mtilde.transpose.row ⊆
        (S : Set (Fin n → ZMod (p ^ (k' + 1)))) := by
      intro z hz
      rw [Function.mem_support] at hz
      by_contra hzS
      apply hz
      ext x
      exact hr_supp x z (fun hmem ↦ hzS (Finset.mem_coe.mpr hmem))
    have hrank_card : Mtilde.rank ≤ S.card := by
      calc
        Mtilde.rank = Mtilde.transpose.rank := (Matrix.rank_transpose Mtilde).symm
        _ ≤ S.card := Matrix.rank_le_card_of_support_subset _ S hsupp
    exact hrank_red.trans (hrank_mul.trans hrank_card)

/-! ### 3. Matching vector families and rank reduction (`lem:matchingReduction`) -/

/-- A matching vector family of size `m` in `Fin n → ZMod N`: a pair of indexed families `u, v`
satisfying `u i ⬝ᵥ v j = 0 ↔ i = j`. -/
@[ext]
structure MatchingVectorFamily (N n m : ℕ) : Type where
  /-- Left family of `m` vectors in `Fin n → ZMod N`. -/
  u : Fin m → Fin n → ZMod N
  /-- Right family of `m` vectors in `Fin n → ZMod N`. -/
  v : Fin m → Fin n → ZMod N
  /-- Orthogonality matching condition: `u i ⬝ᵥ v j = 0` iff `i = j`. -/
  dot_eq_zero_iff : ∀ i j : Fin m, u i ⬝ᵥ v j = 0 ↔ i = j

/-- The left family `mv.u` of a `MatchingVectorFamily` is injective. -/
theorem MatchingVectorFamily.u_injective {N n m : ℕ} (mv : MatchingVectorFamily N n m) :
    Function.Injective mv.u := by
  intro i j hij
  have h0 : mv.u i ⬝ᵥ mv.v j = 0 := by
    rw [hij]
    exact (mv.dot_eq_zero_iff j j).mpr rfl
  exact (mv.dot_eq_zero_iff i j).mp h0

/-- The right family `mv.v` of a `MatchingVectorFamily` is injective. -/
theorem MatchingVectorFamily.v_injective {N n m : ℕ} (mv : MatchingVectorFamily N n m) :
    Function.Injective mv.v := by
  intro i j hij
  have h0 : mv.u i ⬝ᵥ mv.v j = 0 := by
    rw [← hij]
    exact (mv.dot_eq_zero_iff i i).mpr rfl
  exact (mv.dot_eq_zero_iff i j).mp h0

/-- Matching-vector rank lower bound: if there exists a matching vector family of size `m` in
`Fin n → ZMod N`, then over every field `F` the point--hyperplane incidence matrix
`Matrix.pointHyperplane F (ZMod N) n` has rank at least `m`. -/
theorem rank_pointHyperplane_ge_of_matchingVector
    (F : Type*) [Field F] {N n m : ℕ} [NeZero N] (mv : MatchingVectorFamily N n m) :
    m ≤ (Matrix.pointHyperplane F (ZMod N) n).rank := by
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  let r : Fin m ↪ (Fin n → ZMod N) := ⟨mv.u, mv.u_injective⟩
  let c : Fin m ↪ (Fin n → ZMod N) := ⟨mv.v, mv.v_injective⟩
  refine ⟨r, c, ?_⟩
  have hsub :
      (Matrix.pointHyperplane F (ZMod N) n).submatrix r c =
        (1 : Matrix (Fin m) (Fin m) F) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.pointHyperplane_apply, r, c,
      Function.Embedding.coeFn_mk, mv.dot_eq_zero_iff, Matrix.one_apply]
  rw [hsub, Matrix.det_one]
  exact one_ne_zero

/-! ### 4. Yuan--Guo--Kan matching vector construction and prime-power Kakeya bound -/

private def yuanVecU (N n M : ℕ) (x : Fin (n - 2) → Fin M) : Fin n → ZMod N :=
  fun k ↦
    if k.1 = 0 then 1
    else if k.1 = 1 then ∑ i : Fin (n - 2), ((x i : ℕ) : ZMod N) ^ 2
    else if _hk : 2 ≤ k.1 then ((x ⟨k.1 - 2, by omega⟩ : ℕ) : ZMod N)
    else 0

private def yuanVecV (N n M : ℕ) (y : Fin (n - 2) → Fin M) : Fin n → ZMod N :=
  fun k ↦
    if k.1 = 0 then ∑ i : Fin (n - 2), ((y i : ℕ) : ZMod N) ^ 2
    else if k.1 = 1 then 1
    else if _hk : 2 ≤ k.1 then -2 * ((y ⟨k.1 - 2, by omega⟩ : ℕ) : ZMod N)
    else 0

private lemma yuanVecU_dot_yuanVecV (N n M : ℕ) (hn : 3 ≤ n)
    (x y : Fin (n - 2) → Fin M) :
    yuanVecU N n M x ⬝ᵥ yuanVecV N n M y =
      ((∑ i : Fin (n - 2), ((x i : ℤ) - (y i : ℤ)) ^ 2 : ℤ) : ZMod N) := by
  let eIdx : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + (n - 2) = n))
  have hsum_comp :
      ∑ k : Fin n, yuanVecU N n M x k * yuanVecV N n M y k =
        ∑ z : Fin 2 ⊕ Fin (n - 2), yuanVecU N n M x (eIdx z) * yuanVecV N n M y (eIdx z) :=
    (Fintype.sum_equiv eIdx
      (fun z ↦ yuanVecU N n M x (eIdx z) * yuanVecV N n M y (eIdx z))
      (fun k ↦ yuanVecU N n M x k * yuanVecV N n M y k)
      (fun _ ↦ rfl)).symm
  rw [dotProduct, hsum_comp, Fintype.sum_sum_type, Fin.sum_univ_two]
  have h0 : (eIdx (Sum.inl 0)).1 = 0 := rfl
  have h1 : (eIdx (Sum.inl 1)).1 = 1 := rfl
  have h2 : ∀ i : Fin (n - 2), (eIdx (Sum.inr i)).1 = 2 + i.1 := fun i ↦ rfl
  have ht0 : yuanVecU N n M x (eIdx (Sum.inl 0)) * yuanVecV N n M y (eIdx (Sum.inl 0)) =
      ∑ i : Fin (n - 2), ((y i : ℕ) : ZMod N) ^ 2 := by
    simp [yuanVecU, yuanVecV, h0]
  have ht1 : yuanVecU N n M x (eIdx (Sum.inl 1)) * yuanVecV N n M y (eIdx (Sum.inl 1)) =
      ∑ i : Fin (n - 2), ((x i : ℕ) : ZMod N) ^ 2 := by
    simp [yuanVecU, yuanVecV, h1]
  have hti : ∀ i : Fin (n - 2),
      yuanVecU N n M x (eIdx (Sum.inr i)) * yuanVecV N n M y (eIdx (Sum.inr i)) =
        ((x i : ℕ) : ZMod N) * (-2 * ((y i : ℕ) : ZMod N)) := by
    intro i
    have hge : 2 ≤ (eIdx (Sum.inr i)).1 := by rw [h2 i]; omega
    have hne0 : (eIdx (Sum.inr i)).1 ≠ 0 := by omega
    have hne1 : (eIdx (Sum.inr i)).1 ≠ 1 := by omega
    have hfin : (⟨(eIdx (Sum.inr i)).1 - 2, by omega⟩ : Fin (n - 2)) = i := by
      ext
      dsimp only
      rw [h2 i]
      omega
    simp [yuanVecU, yuanVecV, hne0, hne1, hge, hfin]
  rw [ht0, ht1]
  simp_rw [hti]
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Explicit quadratic matching vector family over `ZMod N` in dimension `n ≥ 3` (`N ≥ 1`), of
size `⌈√(N / (n - 2))⌉ ^ (n - 2)`. -/
noncomputable def yuanGuoKanFamily (N n : ℕ) (hN : 1 ≤ N) (hn : 3 ≤ n) :
    MatchingVectorFamily N n ((Nat.ceil (Real.sqrt ((N : ℝ) / ((n : ℝ) - 2)))) ^ (n - 2)) :=
  let M : ℕ := Nat.ceil (Real.sqrt ((N : ℝ) / ((n : ℝ) - 2)))
  let e : Fin (M ^ (n - 2)) ≃ (Fin (n - 2) → Fin M) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  { u := fun i ↦ yuanVecU N n M (e i)
    v := fun j ↦ yuanVecV N n M (e j)
    dot_eq_zero_iff := fun i j ↦ by
      rw [yuanVecU_dot_yuanVecV N n M hn (e i) (e j)]
      have hd_pos : 0 < n - 2 := by omega
      have hd_real : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        have h2n : 2 ≤ n := by omega
        rw [Nat.cast_sub h2n]
        norm_num
      have hdR_pos : (0 : ℝ) < (n : ℝ) - 2 := by
        rw [← hd_real]
        positivity
      have harg_pos : 0 < (N : ℝ) / ((n : ℝ) - 2) := by positivity
      have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) / ((n : ℝ) - 2)) := Real.sqrt_pos.mpr harg_pos
      have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr hsqrt_pos
      have hM_lt : ((M - 1 : ℕ) : ℝ) < Real.sqrt ((N : ℝ) / ((n : ℝ) - 2)) := by
        have hceil := Nat.ceil_lt_add_one hsqrt_pos.le
        have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub hM_pos, Nat.cast_one]
        linarith
      have hM_sq_lt : ((M - 1 : ℕ) : ℝ) ^ 2 < (N : ℝ) / ((n : ℝ) - 2) := by
        have h0 : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        calc
          ((M - 1 : ℕ) : ℝ) ^ 2 < (Real.sqrt ((N : ℝ) / ((n : ℝ) - 2))) ^ 2 :=
            pow_lt_pow_left₀ hM_lt h0 (by norm_num)
          _ = (N : ℝ) / ((n : ℝ) - 2) := Real.sq_sqrt harg_pos.le
      have hmul_lt_R : (((n - 2 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) ^ 2) < (N : ℝ) := by
        have hlt := (lt_div_iff₀ hdR_pos).mp hM_sq_lt
        rw [← hd_real, mul_comm] at hlt
        exact hlt
      have hmul_lt_Z : ((n - 2 : ℕ) : ℤ) * ((M - 1 : ℕ) : ℤ) ^ 2 < (N : ℤ) := by
        exact_mod_cast hmul_lt_R
      let S_Z : ℤ := ∑ k : Fin (n - 2), ((e i k : ℤ) - (e j k : ℤ)) ^ 2
      have hSZ_nonneg : 0 ≤ S_Z := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
      have hSZ_le : S_Z ≤ ((n - 2 : ℕ) : ℤ) * ((M - 1 : ℕ) : ℤ) ^ 2 := by
        have hterm : ∀ k : Fin (n - 2),
            ((e i k : ℤ) - (e j k : ℤ)) ^ 2 ≤ ((M - 1 : ℕ) : ℤ) ^ 2 := by
          intro k
          have hxi : (e i k : ℤ) ≤ ((M - 1 : ℕ) : ℤ) := by
            have := (e i k).isLt
            omega
          have hyi : (e j k : ℤ) ≤ ((M - 1 : ℕ) : ℤ) := by
            have := (e j k).isLt
            omega
          have hx0 : (0 : ℤ) ≤ (e i k : ℤ) := Int.natCast_nonneg _
          have hy0 : (0 : ℤ) ≤ (e j k : ℤ) := Int.natCast_nonneg _
          nlinarith
        calc
          S_Z ≤ ∑ _k : Fin (n - 2), ((M - 1 : ℕ) : ℤ) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hterm k
          _ = ((n - 2 : ℕ) : ℤ) * ((M - 1 : ℕ) : ℤ) ^ 2 := by
            simp [Finset.sum_const]
      have hSZ_lt : S_Z < (N : ℤ) := lt_of_le_of_lt hSZ_le hmul_lt_Z
      constructor
      · intro hmod0
        have hdvd : (N : ℤ) ∣ S_Z := (ZMod.intCast_zmod_eq_zero_iff_dvd S_Z N).mp hmod0
        have hSZ0 : S_Z = 0 := by
          rcases hdvd with ⟨q, hq⟩
          have hN_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
          have hq0 : q = 0 := by nlinarith
          rw [hq, hq0, mul_zero]
        have hterm0 : ∀ k : Fin (n - 2), ((e i k : ℤ) - (e j k : ℤ)) ^ 2 = 0 :=
          fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hSZ0
            k (Finset.mem_univ k)
        have he_eq : e i = e j := by
          ext k
          have hk0 : ((e i k : ℤ) - (e j k : ℤ)) ^ 2 = 0 := hterm0 k
          have hsub0 : (e i k : ℤ) - (e j k : ℤ) = 0 := sq_eq_zero_iff.mp hk0
          omega
        exact e.injective he_eq
      · rintro rfl
        have hSZ0 : S_Z = 0 := by simp [S_Z]
        change (S_Z : ZMod N) = 0
        rw [hSZ0, Int.cast_zero] }

/-- Yuan--Guo--Kan matching vector bound: for all `n ≥ 3` and `N ≥ 1`, there exists a matching
vector family in `Fin n → ZMod N` of size `m` satisfying
`((N : ℝ) / ((n : ℝ) - 2)) ^ (((n : ℝ) - 2) / 2) ≤ (m : ℝ)`. -/
theorem exists_matchingVectorFamily_ge {n N : ℕ} (hn : 3 ≤ n) (hN : 1 ≤ N) :
    ∃ m : ℕ, ((N : ℝ) / ((n : ℝ) - 2)) ^ (((n : ℝ) - 2) / 2) ≤ (m : ℝ) ∧
      Nonempty (MatchingVectorFamily N n m) := by
  let M : ℕ := Nat.ceil (Real.sqrt ((N : ℝ) / ((n : ℝ) - 2)))
  refine ⟨M ^ (n - 2), ?_, ⟨yuanGuoKanFamily N n hN hn⟩⟩
  have hd_real : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    have h2n : 2 ≤ n := by omega
    rw [Nat.cast_sub h2n]
    norm_num
  have harg_nonneg : 0 ≤ (N : ℝ) / ((n : ℝ) - 2) := by
    rw [← hd_real]
    positivity
  have hle_M : Real.sqrt ((N : ℝ) / ((n : ℝ) - 2)) ≤ (M : ℝ) := Nat.le_ceil _
  have hpow : (Real.sqrt ((N : ℝ) / ((n : ℝ) - 2))) ^ (n - 2) ≤ (M : ℝ) ^ (n - 2) :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_M (n - 2)
  have hrpow :
      (Real.sqrt ((N : ℝ) / ((n : ℝ) - 2))) ^ (n - 2) =
        ((N : ℝ) / ((n : ℝ) - 2)) ^ (((n : ℝ) - 2) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul harg_nonneg, hd_real]
    ring_nf
  rw [← hrpow]
  exact_mod_cast hpow

/-- Combined prime-power Kakeya lower bound: for every prime `p`, `1 ≤ k`, `3 ≤ n`, and every
ring Kakeya set `S ⊆ Fin n → ZMod (p ^ k)`,
`((p : ℝ) ^ k / ((n : ℝ) - 2)) ^ (((n : ℝ) - 2) / 2) ≤ (S.card : ℝ)`. -/
theorem card_ge_of_primePow_isRingKakeyaSet_matchingVector
    {p k n : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hn : 3 ≤ n)
    {S : Finset (Fin n → ZMod (p ^ k))} (hS : IsRingKakeyaSet (p ^ k) n S) :
    ((p : ℝ) ^ k / ((n : ℝ) - 2)) ^ (((n : ℝ) - 2) / 2) ≤ (S.card : ℝ) := by
  have hp : p.Prime := Fact.out
  have hN : 1 ≤ p ^ k := hp.one_le.trans (Nat.le_self_pow (by omega) p)
  obtain ⟨m, hm_ge, ⟨mv⟩⟩ := exists_matchingVectorFamily_ge (N := p ^ k) (n := n) hn hN
  have hm_rank : m ≤ (Matrix.pointHyperplane (ZMod p) (ZMod (p ^ k)) n).rank :=
    rank_pointHyperplane_ge_of_matchingVector (ZMod p) mv
  have hrank_card : (Matrix.pointHyperplane (ZMod p) (ZMod (p ^ k)) n).rank ≤ S.card :=
    rank_pointHyperplane_zmod_le_card_of_isRingKakeyaSet (by omega) hS
  have hm_card : (m : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hm_rank.trans hrank_card
  calc
    ((p : ℝ) ^ k / ((n : ℝ) - 2)) ^ (((n : ℝ) - 2) / 2)
      = (((p ^ k : ℕ) : ℝ) / ((n : ℝ) - 2)) ^ (((n : ℝ) - 2) / 2) := by push_cast; rfl
    _ ≤ (m : ℝ) := hm_ge
    _ ≤ (S.card : ℝ) := hm_card

end

end Papers.arxiv_2011_11225
