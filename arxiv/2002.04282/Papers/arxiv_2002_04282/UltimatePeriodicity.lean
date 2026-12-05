module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Bès, Christian Choffrut, "Theories
   of real addition with and without a predicate for integers", arXiv:2002.04282 (v1),
   https://arxiv.org/abs/2002.04282, DOI: https://doi.org/10.23638/LMCS-17(2:18)2021. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_2002_04282.LocalProperties
public import Papers.arxiv_2002_04282.Periodicity

/-!
# Ultimate Periodicity in $\mathbb{R}$, 1D Dichotomy, and Singular-Point Definability

Periodic and ultimately periodic structure of $\langle \mathbb{R}, +, <, \mathbb{Z}
\rangle$-definable subsets of $\mathbb{R}$, existence of minimal rational ultimate periods, the
one-dimensional base case of Theorem 7.1, and relational-expansion definability of singular points
for Alexis Bès and Christian Choffrut, *"Theories of real addition with and without a predicate for
integers"* (`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `IsRelExpansionDefinable.existsFin`, `IsRelExpansionDefinable.forallFin`,
  `IsRelExpansionDefinable.preimage_ratAffine`, `IsLargeDefinable.preimage_ratAffine`: quantifier
  and rational-affine pullback closure for $\langle \mathbb{R}, +, <, 1, X \rangle$ and
  $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$.
- `IsLargeDefinable.exists_ratTiled_inter_Ici_and_Iic`,
  `IsLargeDefinable.exists_periodic_inter_Ici_and_Iic`,
  `IsLargeDefinable.exists_isRealPeriodic_iff_ratTiledSet`: Proposition 7.2
  (`\label{pr:special-ultimately-periodic-sets}`).
- `IsLargeDefinable.exists_minimal_rat_ultimate_period_of_not_isSmallDefinable`,
  `IsLargeDefinable.exists_minimal_ultimate_period_of_not_isSmallDefinable`: Lemma 7.5
  (`\label{le:minimal-right-period}`).
- `isRelExpansionDefinable_intRealSet_of_dim1`: one-dimensional case ($n = 1$) of Theorem 7.1
  (`\label{th:dim1}`).
- `IsLargeDefinable.isRelExpansionDefinable_singularPoints`,
  `IsLargeDefinable.isLargeDefinable_singularPoints`: definability of `singularPoints X` in
  $\langle \mathbb{R}, +, <, 1, X \rangle$ and $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$.

## Source correspondence

- Section 7.1 & Section 7.2 (`\label{sec:no-intermediate-structure}`): Proposition
  `\label{pr:special-ultimately-periodic-sets}`, Lemma `\label{le:minimal-right-period}`, the
  $n = 1$ base case of Theorem `\label{th:dim1}`, and definability of singular points via
  `\label{eq:I-singular}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2002_04282

open FirstOrder FirstOrder.Language Set

/-! ### Rational Affine Pullbacks and Quantifier Combinators in `relExpansionLang` -/

private lemma isRelExpansionDefinable_biInter_finset {n m : ℕ} {X : Set (Fin n → ℝ)}
    {ι : Type*} {f : ι → Set (Fin m → ℝ)} (s : Finset ι)
    (hf : ∀ i ∈ s, IsRelExpansionDefinable X (f i)) :
    IsRelExpansionDefinable X (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hf a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isRelExpansionDefinable_iInter_of_finite {n m : ℕ} {X : Set (Fin n → ℝ)}
    {ι : Type*} [Finite ι] {f : ι → Set (Fin m → ℝ)}
    (hf : ∀ i, IsRelExpansionDefinable X (f i)) :
    IsRelExpansionDefinable X (⋂ i, f i) := by
  cases nonempty_fintype ι
  simpa using isRelExpansionDefinable_biInter_finset Finset.univ (fun i _ ↦ hf i)

/-- Existential projection of a $\langle \mathbb{R}, +, <, 1, X \rangle$-definable relation along
`Fin.append` preserves $\langle \mathbb{R}, +, <, 1, X \rangle$-definability. -/
theorem IsRelExpansionDefinable.existsFin {n m k : ℕ} {X : Set (Fin n → ℝ)}
    {S : Set (Fin (m + k) → ℝ)} (hS : IsRelExpansionDefinable X S) :
    IsRelExpansionDefinable X {x : Fin m → ℝ | ∃ u : Fin k → ℝ, Fin.append x u ∈ S} := by
  convert hS.image_comp (Fin.castAdd k) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨Fin.append x u, hu, by ext i; simp [Fin.append_left]⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  refine ⟨w ∘ Fin.natAdd m, ?_⟩
  convert hw using 1
  ext j
  exact Fin.addCases (fun i ↦ by simp [Fin.append_left])
    (fun l ↦ by simp [Fin.append_right]) j

/-- Universal quantification of a $\langle \mathbb{R}, +, <, 1, X \rangle$-definable relation along
`Fin.append` preserves $\langle \mathbb{R}, +, <, 1, X \rangle$-definable relations. -/
theorem IsRelExpansionDefinable.forallFin {n m k : ℕ} {X : Set (Fin n → ℝ)}
    {S : Set (Fin (m + k) → ℝ)} (hS : IsRelExpansionDefinable X S) :
    IsRelExpansionDefinable X {x : Fin m → ℝ | ∀ u : Fin k → ℝ, Fin.append x u ∈ S} := by
  convert hS.compl.existsFin.compl using 1
  ext x
  simp

private lemma isSmallDefinable_ratLinearEq {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    IsSmallDefinable {x : Fin n → ℝ | evalRatLinear a x = (b : ℝ)} := by
  have h : {x : Fin n → ℝ | evalRatLinear a x = (b : ℝ)} =
      ratWeakHalfSpace a b ∩ ratWeakHalfSpace (-a) (-b) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_ratWeakHalfSpace_iff, evalRatLinear_neg,
      Rat.cast_neg]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  rw [h]
  exact (isSmallDefinable_ratWeakHalfSpace a b).inter (isSmallDefinable_ratWeakHalfSpace (-a) (-b))

/-- Pullback of a $\langle \mathbb{R}, +, <, 1, X \rangle$-definable relation under a rational
affine map is $\langle \mathbb{R}, +, <, 1, X \rangle$-definable. -/
theorem IsRelExpansionDefinable.preimage_ratAffine {n l m : ℕ} {X : Set (Fin n → ℝ)}
    {Y : Set (Fin l → ℝ)} (hY : IsRelExpansionDefinable X Y)
    (A : Fin l → Fin m → ℚ) (c : Fin l → ℚ) :
    IsRelExpansionDefinable X
      {x : Fin m → ℝ | (fun j ↦ evalRatLinear (A j) x + (c j : ℝ)) ∈ Y} := by
  suffices hself : IsRelExpansionDefinable Y
      {x : Fin m → ℝ | (fun j ↦ evalRatLinear (A j) x + (c j : ℝ)) ∈ Y} from
    hY.trans hself
  let coeff (j : Fin l) : Fin (m + l) → ℚ := Fin.append (A j) (-Pi.single j 1)
  have heval (j : Fin l) (w : Fin (m + l) → ℝ) :
      evalRatLinear (coeff j) w =
        evalRatLinear (A j) (w ∘ Fin.castAdd l) - w (Fin.natAdd m j) := by
    classical
    rw [evalRatLinear_def, Fin.sum_univ_add]
    simp only [coeff, Fin.append_left, Fin.append_right, Pi.neg_apply, Rat.cast_neg, neg_mul,
      Finset.sum_neg_distrib]
    rw [Finset.sum_eq_single j (fun r _ hrj ↦ by simp [Pi.single_eq_of_ne hrj])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp [evalRatLinear_def, sub_eq_add_neg]
  let S : Set (Fin (m + l) → ℝ) :=
    ((fun w : Fin (m + l) → ℝ ↦ w ∘ Fin.natAdd m) ⁻¹' Y) ∩
      ⋂ j : Fin l, {w | evalRatLinear (coeff j) w = ((-c j : ℚ) : ℝ)}
  have hS : IsRelExpansionDefinable Y S :=
    ((isRelExpansionDefinable_self Y).preimage_comp (Fin.natAdd m)).inter
      (isRelExpansionDefinable_iInter_of_finite fun j ↦
        (isSmallDefinable_ratLinearEq (coeff j) (-c j)).isRelExpansionDefinable Y)
  convert hS.existsFin using 1
  ext x
  simp only [Set.mem_ofPred_eq, S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, heval,
    Rat.cast_neg]
  constructor
  · intro hx
    refine ⟨fun j ↦ evalRatLinear (A j) x + (c j : ℝ), ?_, fun j ↦ ?_⟩
    · convert hx using 1; ext j; simp [Fin.append_right]
    · have hleft :
          Fin.append x (fun j ↦ evalRatLinear (A j) x + (c j : ℝ)) ∘ Fin.castAdd l = x := by
        ext i; simp [Fin.append_left]
      rw [hleft, Fin.append_right]; ring
  · rintro ⟨u, huY, hu_eq⟩
    convert huY using 1
    ext j
    have hj := hu_eq j
    have hleft : Fin.append x u ∘ Fin.castAdd l = x := by ext i; simp [Fin.append_left]
    rw [hleft, Fin.append_right] at hj
    simp only [Function.comp_apply, Fin.append_right]
    linarith

/-- Pullback of an $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation under a
rational affine map is $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable. -/
theorem IsLargeDefinable.preimage_ratAffine {m n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) (A : Fin n → Fin m → ℚ) (c : Fin n → ℚ) :
    IsLargeDefinable {x : Fin m → ℝ | (fun j ↦ evalRatLinear (A j) x + (c j : ℝ)) ∈ X} :=
  ((isRelExpansionDefinable_self X).preimage_ratAffine A c).isLargeDefinable hX

private lemma IsLargeDefinable.preimage_neg {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsLargeDefinable A) :
    IsLargeDefinable ((fun x : Fin n → ℝ ↦ -x) ⁻¹' A) := by
  convert hA.preimage_ratAffine (fun j ↦ -Pi.single j 1) 0 using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine iff_of_eq (congr rfl (funext fun j ↦ ?_))
  simp

/-! ### Proposition 7.2: Periodic and Ultimately Periodic Subsets of $\mathbb{R}$ -/

private lemma eq_ratTiledSet_inter_Ico_of_isRealPeriodic {S : Set ℝ} {p : ℚ} (hp : 0 < p)
    (hper : IsRealPeriodic S (p : ℝ)) :
    S = ratTiledSet p (S ∩ Set.Ico 0 (p : ℝ)) := by
  have hp_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hshift (y : ℝ) (z : ℤ) : y ∈ S ↔ y + (p : ℝ) * (z : ℝ) ∈ S := by
    have hmem : z • (p : ℝ) ∈ periodSubgroup S :=
      (periodSubgroup S).zsmul_mem (mem_periodSubgroup_iff.mpr (Or.inr hper)) z
    rw [zsmul_eq_mul, mul_comm] at hmem
    rcases mem_periodSubgroup_iff.mp hmem with h0 | hz_per
    · simp [h0]
    · exact (isRealPeriodic_iff.mp hz_per).2 y
  ext x
  rw [mem_ratTiledSet_iff]
  simp only [Set.mem_inter_iff, Set.mem_Ico]
  refine ⟨fun hx ↦ ?_, fun ⟨z, b, ⟨hbS, _⟩, hx⟩ ↦ ?_⟩
  · let z : ℤ := ⌊x / (p : ℝ)⌋
    let b : ℝ := x - (p : ℝ) * (z : ℝ)
    have hle := mul_le_mul_of_nonneg_left (Int.floor_le (x / (p : ℝ))) (le_of_lt hp_real)
    have hlt := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / (p : ℝ))) hp_real
    rw [mul_div_cancel₀ x (ne_of_gt hp_real)] at hle hlt
    have hb_sum : b + (p : ℝ) * (z : ℝ) = x := sub_add_cancel x _
    have hbS : b ∈ S := (hshift b z).mpr (hb_sum ▸ hx)
    exact ⟨z, b, ⟨hbS, ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩⟩, by dsimp [b]; ring⟩
  · rw [hx, add_comm]
    exact (hshift b z).mp hbS

private lemma nat_mem_iff_add_mul_period {S : Set ℕ} {n₀ p : ℕ}
    (hper : ∀ x ≥ n₀, x ∈ S ↔ x + p ∈ S) (q : ℕ) {x : ℕ} (hx : n₀ ≤ x) :
    x ∈ S ↔ x + q * p ∈ S := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [ih, Nat.succ_mul, ← add_assoc]
    exact hper (x + q * p) (by omega)

private lemma exists_ratTiled_inter_Ici {A : Set (Fin 1 → ℝ)} (hA : IsLargeDefinable A) :
    ∃ (p₁ : ℚ) (B₁ : Set ℝ) (m₁ : ℝ),
      0 < p₁ ∧ B₁ ⊆ Set.Ico 0 (p₁ : ℝ) ∧ IsFiniteUnionRatIntervals B₁ ∧
        {t : ℝ | (fun _ ↦ t) ∈ A} ∩ Set.Ici m₁ = ratTiledSet p₁ B₁ ∩ Set.Ici m₁ := by
  let A₀ : Set ℝ := {t : ℝ | (fun _ ↦ t) ∈ A}
  rcases hA.exists_partition_int_frac_decomp with
    ⟨K, XI, XF, _, _, _, hXI_def, _, hXF_sub, _, hA_eq⟩
  let toVec : ℕ →+ (Fin 1 → ℤ) :=
    { toFun := fun n _ ↦ (n : ℤ)
      map_zero' := rfl
      map_add' := fun _ _ ↦ by ext; simp }
  have hult : ∀ k : Fin K, ∃ n₀ : ℕ, ∃ p > 0,
      ∀ x ≥ n₀, x ∈ toVec ⁻¹' XI k ↔ x + p ∈ toVec ⁻¹' XI k := fun k ↦
    Nat.isSemilinearSet_iff_ultimately_periodic.mp
      ((isIntOrderDefinable_iff_isSemilinearSet.mp (hXI_def k)).preimage toVec)
  choose n_k p_k hp_k hper_k using hult
  let P : ℕ := ∏ k : Fin K, p_k k
  have hP_pos : 0 < P := Finset.prod_pos fun k _ ↦ hp_k k
  have hP_per (k : Fin K) (j : ℕ) {x : ℕ} (hx : n_k k ≤ x) :
      x ∈ toVec ⁻¹' XI k ↔ x + j * P ∈ toVec ⁻¹' XI k := by
    rcases Finset.dvd_prod_of_mem p_k (Finset.mem_univ k) with ⟨c, hc⟩
    have hmul : j * P = (j * c) * p_k k := by dsimp [P]; rw [hc]; ring
    rw [hmul]
    exact nat_mem_iff_add_mul_period (hper_k k) (j * c) hx
  let d₀ : ℕ := (Finset.univ.sup n_k) / P + 1
  let M_nat : ℕ := d₀ * P
  have hM_ge (k : Fin K) : n_k k ≤ M_nat := by
    have hsup : n_k k ≤ Finset.univ.sup n_k := Finset.le_sup (f := n_k) (Finset.mem_univ k)
    have hdiv : Finset.univ.sup n_k < d₀ * P := by
      dsimp [d₀]
      have hmod := Nat.div_add_mod (Finset.univ.sup n_k) P
      have hlt := Nat.mod_lt (Finset.univ.sup n_k) hP_pos
      nlinarith
    exact le_of_lt (lt_of_le_of_lt hsup hdiv)
  have hmemA₀_iff (w : ℝ) :
      w ∈ A₀ ↔ ∃ k : Fin K, (fun _ : Fin 1 ↦ ⌊w⌋) ∈ XI k ∧
        (fun _ : Fin 1 ↦ Int.fract w) ∈ XF k := by
    simp only [A₀, Set.mem_ofPred_eq, hA_eq, Set.mem_iUnion, mem_intRealSum_iff]
    refine ⟨fun ⟨k, z, hz, f, hf, heq⟩ ↦ ?_, fun ⟨k, hz, hf⟩ ↦ ?_⟩
    · rcases eq_floor_and_fract_of_mem_unitHalfOpenCube (hXF_sub k hf) heq with ⟨rfl, rfl⟩
      exact ⟨k, hz, hf⟩
    · refine ⟨k, fun _ ↦ ⌊w⌋, hz, fun _ ↦ Int.fract w, hf, ?_⟩
      ext i; simp [Int.floor_add_fract]
  let p₁ : ℚ := (P : ℚ)
  let m₁ : ℝ := (M_nat : ℝ)
  have hp₁_pos : 0 < p₁ := Nat.cast_pos.mpr hP_pos
  have hp₁_real : (0 : ℝ) < (p₁ : ℝ) := Rat.cast_pos.mpr hp₁_pos
  have htail_shift (y : ℝ) (hy : m₁ ≤ y) (j : ℕ) :
      y ∈ A₀ ↔ y + (j : ℝ) * (p₁ : ℝ) ∈ A₀ := by
    have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg M_nat) hy
    have hfl_ge : (M_nat : ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by simpa [m₁] using hy)
    let ny : ℕ := ⌊y⌋.toNat
    have hny_cast : (ny : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg (by omega)
    have hny_ge : M_nat ≤ ny := by omega
    have hshift_eq : y + (j : ℝ) * (p₁ : ℝ) = y + (((j * P : ℕ) : ℤ) : ℝ) := by
      dsimp [p₁]; push_cast; rfl
    have hfl_shift : ⌊y + (j : ℝ) * (p₁ : ℝ)⌋ = ((ny + j * P : ℕ) : ℤ) := by
      rw [hshift_eq, Int.floor_add_intCast, ← hny_cast]; push_cast; rfl
    have hfr_shift : Int.fract (y + (j : ℝ) * (p₁ : ℝ)) = Int.fract y := by
      rw [hshift_eq, Int.fract_add_intCast]
    rw [hmemA₀_iff y, hmemA₀_iff (y + (j : ℝ) * (p₁ : ℝ)), hfl_shift, hfr_shift, ← hny_cast]
    exact exists_congr fun k ↦ and_congr_left fun _ ↦ hP_per k j (le_trans (hM_ge k) hny_ge)
  let B₁ : Set ℝ := {b : ℝ | (0 ≤ b ∧ b < (p₁ : ℝ)) ∧ b + m₁ ∈ A₀}
  have hB₁_sub : B₁ ⊆ Set.Ico 0 (p₁ : ℝ) := fun _ hb ↦ hb.1
  have hB₁_int : IsFiniteUnionRatIntervals B₁ := by
    have hsmall : IsSmallDefinable {u : Fin 1 → ℝ | u 0 ∈ B₁} := by
      let A_shift : Set (Fin 1 → ℝ) :=
        {u | (fun _ ↦ evalRatLinear (fun _ ↦ 1) u + ((M_nat : ℚ) : ℝ)) ∈ A}
      have hA_shift : IsLargeDefinable A_shift :=
        hA.preimage_ratAffine (fun _ _ ↦ 1) (fun _ ↦ (M_nat : ℚ))
      have hbox : IsSmallDefinable (A_shift ∩ ratClosedBox (fun _ ↦ 0) (fun _ ↦ p₁)) :=
        hA_shift.inter_ratClosedBox_isSmallDefinable _ _
      convert hbox.inter (isSmallDefinable_ratStrictHalfSpace (fun _ ↦ 1) p₁) using 1
      ext u
      simp only [Set.mem_ofPred_eq, B₁, A₀, A_shift, Set.mem_inter_iff, mem_ratClosedBox_iff,
        mem_ratStrictHalfSpace_iff, evalRatLinear_def, Fin.sum_univ_one, Rat.cast_one, one_mul,
        Rat.cast_zero, Rat.cast_natCast, m₁, Unique.forall_iff]
      exact ⟨fun ⟨⟨hu0, hup⟩, huA⟩ ↦ ⟨⟨huA, hu0, le_of_lt hup⟩, hup⟩,
        fun ⟨⟨huA, hu0, _⟩, hup⟩ ↦ ⟨⟨hu0, hup⟩, huA⟩⟩
    simpa using isSmallDefinable_fin1_iff_isFiniteUnionRatIntervals.mp hsmall
  refine ⟨p₁, B₁, m₁, hp₁_pos, hB₁_sub, hB₁_int, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_Ici]
  refine and_congr_left fun hy ↦ ?_
  rw [mem_ratTiledSet_iff]
  constructor
  · intro hyA₀
    let qz : ℤ := ⌊(y - m₁) / (p₁ : ℝ)⌋
    have hqz0 : 0 ≤ qz := Int.floor_nonneg.mpr (div_nonneg (by linarith) (le_of_lt hp₁_real))
    let j : ℕ := qz.toNat
    have hj_cast : (j : ℤ) = qz := Int.toNat_of_nonneg hqz0
    let b : ℝ := (y - m₁) - (p₁ : ℝ) * (qz : ℝ)
    have hle := mul_le_mul_of_nonneg_left (Int.floor_le ((y - m₁) / (p₁ : ℝ))) (le_of_lt hp₁_real)
    have hlt := mul_lt_mul_of_pos_left (Int.lt_floor_add_one ((y - m₁) / (p₁ : ℝ))) hp₁_real
    rw [mul_div_cancel₀ (y - m₁) (ne_of_gt hp₁_real)] at hle hlt
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hbp : b < (p₁ : ℝ) := by dsimp [b]; linarith
    have hjr : (j : ℝ) = (qz : ℝ) := by exact_mod_cast hj_cast
    have hy_eq : (b + m₁) + (j : ℝ) * (p₁ : ℝ) = y := by dsimp [b]; rw [hjr]; ring
    have hbA₀ : b + m₁ ∈ A₀ :=
      (htail_shift (b + m₁) (by linarith) j).mpr (hy_eq.symm ▸ hyA₀)
    refine ⟨((d₀ + j : ℕ) : ℤ), b, ⟨⟨hb0, hbp⟩, hbA₀⟩, ?_⟩
    have hm₁_eq : m₁ = (p₁ : ℝ) * (d₀ : ℝ) := by dsimp [m₁, M_nat, p₁]; push_cast; ring
    dsimp [b]; rw [← hjr, hm₁_eq]; push_cast; ring
  · rintro ⟨z, b, ⟨⟨hb0, hbp⟩, hbA₀⟩, rfl⟩
    have hm₁_eq : m₁ = (p₁ : ℝ) * (d₀ : ℝ) := by dsimp [m₁, M_nat, p₁]; push_cast; ring
    have hz_gt : (d₀ : ℤ) - 1 < z := by
      by_contra hle; push Not at hle
      have hzr : (z : ℝ) ≤ (d₀ : ℝ) - 1 := by
        have h1 : (z : ℝ) ≤ (((d₀ : ℤ) - 1 : ℤ) : ℝ) := Int.cast_le.mpr hle
        simpa using h1
      nlinarith
    have hd_le : (d₀ : ℤ) ≤ z := by omega
    let j : ℕ := (z - (d₀ : ℤ)).toNat
    have hj_eq : z = (d₀ : ℤ) + (j : ℤ) := by omega
    have hy_eq : (p₁ : ℝ) * (z : ℝ) + b = (b + m₁) + (j : ℝ) * (p₁ : ℝ) := by
      rw [hj_eq, hm₁_eq]; push_cast; ring
    rw [hy_eq]
    exact (htail_shift (b + m₁) (by linarith) j).mp hbA₀

/-- Strengthened Proposition 7.2(2) (`\label{pr:special-ultimately-periodic-sets}`): for every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable unary relation $A \subseteq \mathbb{R}^1$,
$A_0 = \{t \in \mathbb{R} \mid (t) \in A\}$ agrees on $[m_1, \infty)$ and $(-\infty, m_2]$ with
rational periodic tilings $p_1 \mathbb{Z} + B_1$ and $p_2 \mathbb{Z} + B_2$. -/
theorem IsLargeDefinable.exists_ratTiled_inter_Ici_and_Iic {A : Set (Fin 1 → ℝ)}
    (hA : IsLargeDefinable A) :
    ∃ (p₁ p₂ : ℚ) (B₁ B₂ : Set ℝ) (m₁ m₂ : ℝ),
      0 < p₁ ∧ 0 < p₂ ∧
      B₁ ⊆ Set.Ico 0 (p₁ : ℝ) ∧ B₂ ⊆ Set.Ico 0 (p₂ : ℝ) ∧
      IsFiniteUnionRatIntervals B₁ ∧ IsFiniteUnionRatIntervals B₂ ∧
      {t : ℝ | (fun _ ↦ t) ∈ A} ∩ Set.Ici m₁ = ratTiledSet p₁ B₁ ∩ Set.Ici m₁ ∧
      {t : ℝ | (fun _ ↦ t) ∈ A} ∩ Set.Iic m₂ = ratTiledSet p₂ B₂ ∩ Set.Iic m₂ := by
  rcases exists_ratTiled_inter_Ici hA with ⟨p₁, B₁, m₁, hp₁, hB₁_sub, hB₁_int, heq₁⟩
  rcases exists_ratTiled_inter_Ici hA.preimage_neg with ⟨p₂, B', m', hp₂, hB'_sub, hB'_int, heq'⟩
  let R₂ : Set ℝ := (fun t : ℝ ↦ -t) ⁻¹' ratTiledSet p₂ B'
  have hp₂_per' : IsRealPeriodic (ratTiledSet p₂ B') (p₂ : ℝ) :=
    isRealPeriodic_ratTiledSet (ne_of_gt hp₂) B'
  have hR₂_per : IsRealPeriodic R₂ (p₂ : ℝ) := isRealPeriodic_preimage_neg_iff.mpr hp₂_per'
  let B₂ : Set ℝ := R₂ ∩ Set.Ico 0 (p₂ : ℝ)
  have hR₂_eq : R₂ = ratTiledSet p₂ B₂ := eq_ratTiledSet_inter_Ico_of_isRealPeriodic hp₂ hR₂_per
  have hB'_mem (y : ℝ) (hy : y ∈ Set.Ico 0 (p₂ : ℝ)) : y ∈ ratTiledSet p₂ B' ↔ y ∈ B' := by
    simpa [Set.mem_inter_iff, hy] using Set.ext_iff.mp (ratTiledSet_inter_Ico_eq hp₂ hB'_sub) y
  have hB₂_int : IsFiniteUnionRatIntervals B₂ := by
    classical
    have hB₂_small : IsSmallDefinable {u : Fin 1 → ℝ | u 0 ∈ B₂} := by
      have hp₂_real : (0 : ℝ) < (p₂ : ℝ) := Rat.cast_pos.mpr hp₂
      have hB'_small : IsSmallDefinable {u : Fin 1 → ℝ | u 0 ∈ B'} :=
        isSmallDefinable_fin1_iff_isFiniteUnionRatIntervals.mpr (by simpa using hB'_int)
      have hzero_piece : IsSmallDefinable
          (if (0 : ℝ) ∈ B' then {u : Fin 1 → ℝ | u 0 = 0} else ∅) := by
        split_ifs
        · convert isSmallDefinable_ratLinearEq (fun _ ↦ 1) 0 using 1
          ext u; simp [evalRatLinear_def]
        · exact isSmallDefinable_empty
      have hrefl_piece : IsSmallDefinable
          ({u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < (p₂ : ℝ)} ∩
            {u : Fin 1 → ℝ | (p₂ : ℝ) - u 0 ∈ B'}) := by
        have hIoo : IsSmallDefinable {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < (p₂ : ℝ)} := by
          convert (isSmallDefinable_ratStrictHalfSpace (fun _ ↦ -1) 0).inter
            (isSmallDefinable_ratStrictHalfSpace (fun _ ↦ 1) p₂) using 1
          ext u; simp [evalRatLinear_def]
        have hsubB : IsSmallDefinable {u : Fin 1 → ℝ | (p₂ : ℝ) - u 0 ∈ B'} := by
          convert hB'_small.preimage_ratAffine (fun _ _ ↦ -1) (fun _ ↦ p₂) using 1
          ext u; simp [evalRatLinear_def, sub_eq_add_neg, add_comm]
        exact hIoo.inter hsubB
      convert hzero_piece.union hrefl_piece using 1
      ext u
      simp only [Set.mem_ofPred_eq, B₂, R₂, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico,
        Set.mem_union]
      rcases lt_trichotomy (u 0) 0 with hneg | h0 | hpos
      · have hfalse1 : ¬ (0 ≤ u 0) := not_le_of_gt hneg
        have hfalse2 : ¬ (0 < u 0) := not_lt_of_gt hneg
        have hne0 : u 0 ≠ 0 := ne_of_lt hneg
        split_ifs <;> simp [hfalse1, hfalse2, hne0]
      · split_ifs with h0B <;> simp [h0, h0B, hp₂_real, hB'_mem 0 ⟨le_rfl, hp₂_real⟩]
      · have hne0 : u 0 ≠ 0 := ne_of_gt hpos
        have hnmem0 : u ∉ (if (0 : ℝ) ∈ B' then {v : Fin 1 → ℝ | v 0 = 0} else ∅) := by
          split_ifs <;> simp [hne0]
        constructor
        · rintro ⟨huR, _, hup⟩
          have hshift := ((isRealPeriodic_iff.mp hp₂_per').2 (-u 0)).mp huR
          rw [show -u 0 + (p₂ : ℝ) = (p₂ : ℝ) - u 0 by ring,
            hB'_mem ((p₂ : ℝ) - u 0) ⟨by linarith, by linarith⟩] at hshift
          exact Or.inr ⟨⟨hpos, hup⟩, hshift⟩
        · rintro (hzero | ⟨⟨_, hup⟩, hsub⟩)
          · exact (hnmem0 hzero).elim
          · refine ⟨((isRealPeriodic_iff.mp hp₂_per').2 (-u 0)).mpr ?_, le_of_lt hpos, hup⟩
            rw [show -u 0 + (p₂ : ℝ) = (p₂ : ℝ) - u 0 by ring,
              hB'_mem ((p₂ : ℝ) - u 0) ⟨by linarith, by linarith⟩]
            exact hsub
    simpa using isSmallDefinable_fin1_iff_isFiniteUnionRatIntervals.mp hB₂_small
  refine ⟨p₁, p₂, B₁, B₂, m₁, -m', hp₁, hp₂, hB₁_sub, Set.inter_subset_right,
    hB₁_int, hB₂_int, heq₁, ?_⟩
  rw [← hR₂_eq]
  ext t
  have h := Set.ext_iff.mp heq' (-t)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_Iic, Set.mem_preimage,
    R₂] at h ⊢
  have hfun : -(fun _ : Fin 1 ↦ -t) = (fun _ : Fin 1 ↦ t) := by ext; simp
  rw [hfun] at h
  exact ⟨fun ⟨htA, htm⟩ ↦ ⟨(h.mp ⟨htA, by linarith⟩).1, htm⟩,
    fun ⟨htR, htm⟩ ↦ ⟨(h.mpr ⟨htR, by linarith⟩).1, htm⟩⟩

/-- Proposition 7.2(2) (`\label{pr:special-ultimately-periodic-sets}`): for every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable set $A \subseteq \mathbb{R}^1$, there exist
periodic sets $A_1, A_2 \subseteq \mathbb{R}$ and $m_1, m_2 \in \mathbb{R}$ agreeing with $A$ on
$[m_1, \infty)$ and $(-\infty, m_2]$. -/
theorem IsLargeDefinable.exists_periodic_inter_Ici_and_Iic {A : Set (Fin 1 → ℝ)}
    (hA : IsLargeDefinable A) :
    ∃ (A₁ A₂ : Set ℝ) (m₁ m₂ : ℝ),
      (∃ q₁ : ℝ, IsRealPeriodic A₁ q₁) ∧ (∃ q₂ : ℝ, IsRealPeriodic A₂ q₂) ∧
      {t : ℝ | (fun _ ↦ t) ∈ A} ∩ Set.Ici m₁ = A₁ ∩ Set.Ici m₁ ∧
      {t : ℝ | (fun _ ↦ t) ∈ A} ∩ Set.Iic m₂ = A₂ ∩ Set.Iic m₂ := by
  rcases hA.exists_ratTiled_inter_Ici_and_Iic with
    ⟨p₁, p₂, B₁, B₂, m₁, m₂, hp₁, hp₂, _, _, _, _, heq₁, heq₂⟩
  exact ⟨ratTiledSet p₁ B₁, ratTiledSet p₂ B₂, m₁, m₂,
    ⟨(p₁ : ℝ), isRealPeriodic_ratTiledSet (ne_of_gt hp₁) B₁⟩,
    ⟨(p₂ : ℝ), isRealPeriodic_ratTiledSet (ne_of_gt hp₂) B₂⟩, heq₁, heq₂⟩

/-- Proposition 7.2(1) (`\label{pr:special-ultimately-periodic-sets}`): an
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable set $A \subseteq \mathbb{R}^1$ is periodic
if and only if $A_0 = \{t \in \mathbb{R} \mid (t) \in A\}$ has the form $p\mathbb{Z} + B$ with
$p \in \mathbb{Q}$, $p > 0$, and $B \subseteq [0, p)$ a finite union of rational intervals. -/
theorem IsLargeDefinable.exists_isRealPeriodic_iff_ratTiledSet {A : Set (Fin 1 → ℝ)}
    (hA : IsLargeDefinable A) :
    (∃ q : ℝ, IsRealPeriodic {t : ℝ | (fun _ ↦ t) ∈ A} q) ↔
      ∃ (p : ℚ) (B : Set ℝ),
        0 < p ∧ B ⊆ Set.Ico 0 (p : ℝ) ∧ IsFiniteUnionRatIntervals B ∧
          {t : ℝ | (fun _ ↦ t) ∈ A} = ratTiledSet p B := by
  let A₀ : Set ℝ := {t : ℝ | (fun _ ↦ t) ∈ A}
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨p, B, hp, _, _, hEq⟩ ↦ ?_⟩
  · rcases exists_ratTiled_inter_Ici hA with ⟨p₁, B₁, m₁, hp₁, _, _, heq₁⟩
    have hp₁_ult : IsUltimatelyRightPeriodic A₀ (p₁ : ℝ) :=
      (isUltimatelyRightPeriodic_iff_isRealPeriodic_of_inter_Ici_eq
        (isRealPeriodic_ratTiledSet (ne_of_gt hp₁) B₁) heq₁ (p₁ : ℝ)).mpr
        (isRealPeriodic_ratTiledSet (ne_of_gt hp₁) B₁)
    have hp₁_per : IsRealPeriodic A₀ (p₁ : ℝ) :=
      (isUltimatelyRightPeriodic_iff_isRealPeriodic_of_inter_Ici_eq
        (m₁ := 0) hq rfl (p₁ : ℝ)).mp hp₁_ult
    let B : Set ℝ := A₀ ∩ Set.Ico 0 (p₁ : ℝ)
    have hB_int : IsFiniteUnionRatIntervals B := by
      have hB_small : IsSmallDefinable {u : Fin 1 → ℝ | u 0 ∈ B} := by
        convert (hA.inter_ratClosedBox_isSmallDefinable (fun _ ↦ 0) (fun _ ↦ p₁)).inter
          (isSmallDefinable_ratStrictHalfSpace (fun _ ↦ 1) p₁) using 1
        ext u
        simp only [Set.mem_ofPred_eq, B, A₀, Set.mem_inter_iff, Set.mem_Ico, mem_ratClosedBox_iff,
          mem_ratStrictHalfSpace_iff, evalRatLinear_def, Fin.sum_univ_one, Rat.cast_one, one_mul,
          Rat.cast_zero, Unique.forall_iff]
        have hu_eq : (fun _ : Fin 1 ↦ u 0) = u := by ext i; rw [Subsingleton.elim i 0]
        rw [hu_eq]
        exact ⟨fun ⟨huA, hu0, hup⟩ ↦ ⟨⟨huA, hu0, le_of_lt hup⟩, hup⟩,
          fun ⟨⟨huA, hu0, _⟩, hup⟩ ↦ ⟨huA, hu0, hup⟩⟩
      simpa using isSmallDefinable_fin1_iff_isFiniteUnionRatIntervals.mp hB_small
    exact ⟨p₁, B, hp₁, Set.inter_subset_right, hB_int,
      eq_ratTiledSet_inter_Ico_of_isRealPeriodic hp₁ hp₁_per⟩
  · exact ⟨(p : ℝ), hEq ▸ isRealPeriodic_ratTiledSet (ne_of_gt hp) B⟩

/-! ### Lemma 7.5: Existence of a Minimal Rational Ultimate Period -/

private lemma exists_minimal_rat_ultimateRightPeriod_of_not_isSmallDefinable_nonneg
    {A : Set (Fin 1 → ℝ)} (hA : IsLargeDefinable A)
    (hnot_pos : ¬ IsSmallDefinable (A ∩ {x | 0 ≤ x 0})) :
    ∃ q₀ : ℚ, 0 < q₀ ∧ HasMinimalUltimateRightPeriod {t : ℝ | (fun _ ↦ t) ∈ A} (q₀ : ℝ) := by
  let A₀ : Set ℝ := {t : ℝ | (fun _ ↦ t) ∈ A}
  rcases exists_ratTiled_inter_Ici hA with ⟨p₁, B₁, m₁, hp₁, hB₁_sub, hB₁_int, heq₁⟩
  have hp₁_real : (0 : ℝ) < (p₁ : ℝ) := Rat.cast_pos.mpr hp₁
  have hB₁_ne : B₁.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rcases exists_rat_gt (max m₁ 0) with ⟨M, hM⟩
    have hm₁_M : m₁ < (M : ℝ) := lt_of_le_of_lt (le_max_left m₁ 0) hM
    have hEq : A ∩ {x | 0 ≤ x 0} = A ∩ ratClosedBox (fun _ ↦ 0) (fun _ ↦ M) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_ratClosedBox_iff, Rat.cast_zero,
        Unique.forall_iff]
      refine ⟨fun ⟨hxA, hx0⟩ ↦ ⟨hxA, hx0, ?_⟩, fun ⟨hxA, hx0, _⟩ ↦ ⟨hxA, hx0⟩⟩
      by_contra hgt; push Not at hgt
      have hxm₁ : m₁ ≤ x 0 := le_of_lt (lt_trans hm₁_M hgt)
      have hx_eq : (fun _ : Fin 1 ↦ x 0) = x := by ext i; rw [Subsingleton.elim i 0]
      have hmem : x 0 ∈ ratTiledSet p₁ B₁ ∩ Set.Ici m₁ := heq₁ ▸ ⟨hx_eq ▸ hxA, hxm₁⟩
      rcases mem_ratTiledSet_iff.mp hmem.1 with ⟨_, _, hb, _⟩
      simp [hemp] at hb
    exact hnot_pos (hEq ▸ hA.inter_ratClosedBox_isSmallDefinable _ _)
  have hB₁_ne_Ico : B₁ ≠ Set.Ico 0 (p₁ : ℝ) := by
    intro hfull
    rcases exists_rat_gt (max m₁ 0) with ⟨M, hM⟩
    have hm₁_M : m₁ < (M : ℝ) := lt_of_le_of_lt (le_max_left m₁ 0) hM
    have h0_M : 0 < (M : ℝ) := lt_of_le_of_lt (le_max_right m₁ 0) hM
    have huniv_tiled : ratTiledSet p₁ (Set.Ico 0 (p₁ : ℝ)) = Set.univ := by
      have hper_univ : IsRealPeriodic (Set.univ : Set ℝ) (p₁ : ℝ) :=
        isRealPeriodic_iff.mpr ⟨ne_of_gt hp₁_real, fun _ ↦ iff_of_true trivial trivial⟩
      simpa using (eq_ratTiledSet_inter_Ico_of_isRealPeriodic hp₁ hper_univ).symm
    have hEq : A ∩ {x | 0 ≤ x 0} =
        (A ∩ ratClosedBox (fun _ ↦ 0) (fun _ ↦ M)) ∪ ratWeakHalfSpace (fun _ ↦ -1) (-M) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, mem_ratClosedBox_iff,
        mem_ratWeakHalfSpace_iff, evalRatLinear_def, Fin.sum_univ_one, Rat.cast_neg, Rat.cast_one,
        neg_mul, one_mul, Rat.cast_zero, Unique.forall_iff]
      have hx_eq : (fun _ : Fin 1 ↦ x 0) = x := by ext i; rw [Subsingleton.elim i 0]
      constructor
      · rintro ⟨hxA, hx0⟩
        rcases le_or_gt (x 0) (M : ℝ) with hle | hgt
        · exact Or.inl ⟨hxA, hx0, hle⟩
        · exact Or.inr (by linarith)
      · rintro (⟨hxA, hx0, _⟩ | hge)
        · exact ⟨hxA, hx0⟩
        · have hxM : (M : ℝ) ≤ x 0 := by linarith
          have hxm₁ : m₁ ≤ x 0 := le_trans (le_of_lt hm₁_M) hxM
          have hx0 : 0 ≤ x 0 := le_trans (le_of_lt h0_M) hxM
          have hmem : x 0 ∈ A₀ ∩ Set.Ici m₁ := by
            rw [heq₁, hfull, huniv_tiled]; exact ⟨trivial, hxm₁⟩
          exact ⟨hx_eq ▸ hmem.1, hx0⟩
    exact hnot_pos (hEq ▸ (hA.inter_ratClosedBox_isSmallDefinable _ _).union
      (isSmallDefinable_ratWeakHalfSpace _ _))
  rcases exists_minimal_rat_period_ratTiledSet hp₁ hB₁_sub hB₁_int hB₁_ne hB₁_ne_Ico with
    ⟨q₀, hq₀_pos, hq₀_per, hq₀_min, _, _⟩
  have htransfer (q : ℝ) : IsUltimatelyRightPeriodic A₀ q ↔ IsRealPeriodic (ratTiledSet p₁ B₁) q :=
    isUltimatelyRightPeriodic_iff_isRealPeriodic_of_inter_Ici_eq
      (isRealPeriodic_ratTiledSet (ne_of_gt hp₁) B₁) heq₁ q
  exact ⟨q₀, hq₀_pos, hasMinimalUltimateRightPeriod_iff.mpr
    ⟨Rat.cast_pos.mpr hq₀_pos, (htransfer (q₀ : ℝ)).mpr hq₀_per,
      fun q hq_pos hq_ult ↦ hq₀_min q hq_pos ((htransfer q).mp hq_ult)⟩⟩

/-- Lemma 7.5 (`\label{le:minimal-right-period}`, with rationality from Lemma 7.4): if
$A \subseteq \mathbb{R}^1$ is $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable and not
$\langle \mathbb{R}, +, <, 1 \rangle$-definable, then $A_0 = \{t \in \mathbb{R} \mid (t) \in A\}$
admits either a minimal positive rational ultimate right period or a minimal positive rational
ultimate left period. -/
theorem IsLargeDefinable.exists_minimal_rat_ultimate_period_of_not_isSmallDefinable
    {A : Set (Fin 1 → ℝ)} (hA : IsLargeDefinable A) (hnot : ¬ IsSmallDefinable A) :
    (∃ q₀ : ℚ, 0 < q₀ ∧ HasMinimalUltimateRightPeriod {t : ℝ | (fun _ ↦ t) ∈ A} (q₀ : ℝ)) ∨
      (∃ q₀ : ℚ, 0 < q₀ ∧ HasMinimalUltimateLeftPeriod {t : ℝ | (fun _ ↦ t) ∈ A} (q₀ : ℝ)) := by
  by_cases hpos : IsSmallDefinable (A ∩ {x | 0 ≤ x 0})
  · right
    have hnot_neg : ¬ IsSmallDefinable ((fun x : Fin 1 → ℝ ↦ -x) ⁻¹' A ∩ {x | 0 ≤ x 0}) := by
      intro hneg_def
      have hA_neg : IsSmallDefinable (A ∩ {x | x 0 ≤ 0}) := by
        convert hneg_def.preimage_ratAffine (fun _ _ ↦ -1) 0 using 1
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, evalRatLinear_def,
          Fin.sum_univ_one, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, Pi.zero_apply,
          Rat.cast_zero, add_zero]
        have hfun : -(fun _ : Fin 1 ↦ -x 0) = x := by ext i; rw [Subsingleton.elim i 0]; simp
        rw [hfun]
        exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hunion : A = (A ∩ {x | 0 ≤ x 0}) ∪ (A ∩ {x | x 0 ≤ 0}) := by
        ext x
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun hx ↦ (le_total 0 (x 0)).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      exact hnot (hunion ▸ hpos.union hA_neg)
    rcases exists_minimal_rat_ultimateRightPeriod_of_not_isSmallDefinable_nonneg
      hA.preimage_neg hnot_neg with ⟨q₀, hq₀_pos, hq₀_min⟩
    have hset : {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ (fun x : Fin 1 → ℝ ↦ -x) ⁻¹' A} =
        (fun t : ℝ ↦ -t) ⁻¹' {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ A} := by
      ext t; rfl
    rw [hset, hasMinimalUltimateRightPeriod_preimage_neg_iff] at hq₀_min
    exact ⟨q₀, hq₀_pos, hq₀_min⟩
  · exact Or.inl (exists_minimal_rat_ultimateRightPeriod_of_not_isSmallDefinable_nonneg hA hpos)

/-- Direct corollary of Lemma 7.5 (`\label{le:minimal-right-period}`): every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable unary relation not definable in
$\langle \mathbb{R}, +, <, 1 \rangle$ has a minimal ultimate right or left period. -/
theorem IsLargeDefinable.exists_minimal_ultimate_period_of_not_isSmallDefinable
    {A : Set (Fin 1 → ℝ)} (hA : IsLargeDefinable A) (hnot : ¬ IsSmallDefinable A) :
    (∃ p : ℝ, HasMinimalUltimateRightPeriod {t : ℝ | (fun _ ↦ t) ∈ A} p) ∨
      (∃ p : ℝ, HasMinimalUltimateLeftPeriod {t : ℝ | (fun _ ↦ t) ∈ A} p) := by
  rcases hA.exists_minimal_rat_ultimate_period_of_not_isSmallDefinable hnot with
    ⟨q₀, _, h⟩ | ⟨q₀, _, h⟩
  · exact Or.inl ⟨(q₀ : ℝ), h⟩
  · exact Or.inr ⟨(q₀ : ℝ), h⟩

/-! ### 1D Case of Theorem 7.1 and Definability of Singular Points -/

private lemma isRelExpansionDefinable_intRealSet_of_hasMinimalUltimateRightPeriod
    {X : Set (Fin 1 → ℝ)} {q₀ : ℚ}
    (hq₀ : HasMinimalUltimateRightPeriod {t : ℝ | (fun _ ↦ t) ∈ X} (q₀ : ℝ)) :
    IsRelExpansionDefinable X intRealSet := by
  let X₀ : Set ℝ := {t : ℝ | (fun _ ↦ t) ∈ X}
  have hq₀_ne : (q₀ : ℝ) ≠ 0 := ne_of_gt (hasMinimalUltimateRightPeriod_iff.mp hq₀).1
  have hS_u0 : IsRelExpansionDefinable X {w : Fin 4 → ℝ | 0 ≤ w 3} := by
    convert (isSmallDefinable_ratWeakHalfSpace (-Pi.single (3 : Fin 4) 1) 0).isRelExpansionDefinable
      X using 1
    ext w; simp
  have hS_yu : IsRelExpansionDefinable X {w : Fin 4 → ℝ | (fun _ : Fin 1 ↦ w 1 + w 3) ∈ X} := by
    convert (isRelExpansionDefinable_self X).preimage_ratAffine
      (fun _ ↦ Pi.single (1 : Fin 4) 1 + Pi.single (3 : Fin 4) 1) 0 using 1
    ext w
    simp [evalRatLinear_add]
  have hS_zu : IsRelExpansionDefinable X {w : Fin 4 → ℝ | (fun _ : Fin 1 ↦ w 2 + w 3) ∈ X} := by
    convert (isRelExpansionDefinable_self X).preimage_ratAffine
      (fun _ ↦ Pi.single (2 : Fin 4) 1 + Pi.single (3 : Fin 4) 1) 0 using 1
    ext w
    simp [evalRatLinear_add]
  let S_body : Set (Fin 4 → ℝ) :=
    {w : Fin 4 → ℝ | 0 ≤ w 3}ᶜ ∪
      (({w | (fun _ : Fin 1 ↦ w 1 + w 3) ∈ X}ᶜ ∪ {w | (fun _ : Fin 1 ↦ w 2 + w 3) ∈ X}) ∩
        ({w | (fun _ : Fin 1 ↦ w 2 + w 3) ∈ X}ᶜ ∪ {w | (fun _ : Fin 1 ↦ w 1 + w 3) ∈ X}))
  have hS_body : IsRelExpansionDefinable X S_body :=
    hS_u0.compl.union ((hS_yu.compl.union hS_zu).inter (hS_zu.compl.union hS_yu))
  have hS_ev : IsRelExpansionDefinable X
      {v : Fin 3 → ℝ | ∀ u : Fin 1 → ℝ, Fin.append v u ∈ S_body} :=
    hS_body.forallFin (m := 3) (k := 1)
  have hS_eq : IsRelExpansionDefinable X {v : Fin 3 → ℝ | v 1 - v 2 = (q₀ : ℝ) * v 0} := by
    convert (isSmallDefinable_ratLinearEq
      (Pi.single (1 : Fin 3) 1 - Pi.single (2 : Fin 3) 1 -
        Pi.single (0 : Fin 3) q₀) 0).isRelExpansionDefinable X using 1
    ext v
    simp only [Set.mem_ofPred_eq, evalRatLinear_sub, evalRatLinear_single, Rat.cast_one, one_mul,
      Rat.cast_zero]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  convert (hS_ev.inter hS_eq).existsFin (m := 1) (k := 2) using 1
  ext x
  simp only [mem_intRealSet_iff, Set.mem_ofPred_eq, Set.mem_inter_iff]
  have happ3 (x : Fin 1 → ℝ) (yz : Fin 2 → ℝ) :
      (Fin.append x yz : Fin 3 → ℝ) 0 = x 0 ∧
        (Fin.append x yz : Fin 3 → ℝ) 1 = yz 0 ∧
        (Fin.append x yz : Fin 3 → ℝ) 2 = yz 1 :=
    ⟨@Fin.append_left 1 2 ℝ x yz 0,
     @Fin.append_right 1 2 ℝ x yz 0,
     @Fin.append_right 1 2 ℝ x yz 1⟩
  have happ4 (v : Fin 3 → ℝ) (u : Fin 1 → ℝ) :
      (Fin.append v u : Fin 4 → ℝ) 1 = v 1 ∧
        (Fin.append v u : Fin 4 → ℝ) 2 = v 2 ∧
        (Fin.append v u : Fin 4 → ℝ) 3 = u 0 :=
    ⟨@Fin.append_left 3 1 ℝ v u 1,
     @Fin.append_left 3 1 ℝ v u 2,
     @Fin.append_right 3 1 ℝ v u 0⟩
  constructor
  · rintro ⟨z, hz⟩
    rcases exists_eventually_add_mem_iff_of_zmultiples hq₀ z with ⟨y₁, y₂, hev, hdiff⟩
    refine ⟨![y₁, y₂], fun u ↦ ?_, ?_⟩
    · rcases happ3 x ![y₁, y₂] with ⟨_, hy, hz'⟩
      rcases happ4 (Fin.append x ![y₁, y₂]) u with ⟨hw1, hw2, hw3⟩
      simp only [S_body, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        hw1, hw2, hw3, hy, hz', vec2_zero, vec2_one]
      by_cases hu0 : 0 ≤ u 0
      · have hiff : (fun _ : Fin 1 ↦ y₁ + u 0) ∈ X ↔ (fun _ : Fin 1 ↦ y₂ + u 0) ∈ X :=
          hev (u 0) hu0
        exact Or.inr ⟨by tauto, by tauto⟩
      · exact Or.inl hu0
    · rcases happ3 x ![y₁, y₂] with ⟨hx0, hy, hz'⟩
      rw [hx0, hy, hz', vec2_zero, vec2_one, hdiff, zsmul_eq_mul, hz, mul_comm]
  · rintro ⟨yz, hall, hlin⟩
    rcases happ3 x yz with ⟨hx0, hy, hz'⟩
    rw [hx0, hy, hz'] at hlin
    have hev : ∀ u : ℝ, 0 ≤ u → (yz 0 + u ∈ X₀ ↔ yz 1 + u ∈ X₀) := by
      intro u hu
      have h := hall (fun _ ↦ u)
      rcases happ4 (Fin.append x yz) (fun _ ↦ u) with ⟨hw1, hw2, hw3⟩
      simp only [S_body, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        hw1, hw2, hw3, hy, hz'] at h
      rcases h with hnot | ⟨h1, h2⟩
      · exact (hnot hu).elim
      · exact ⟨fun ha ↦ h1.resolve_left (not_not.mpr ha),
          fun hb ↦ h2.resolve_left (not_not.mpr hb)⟩
    rcases dvd_sub_of_eventually_add_mem_iff hq₀ hev with ⟨k, hk⟩
    rw [hk, zsmul_eq_mul, mul_comm] at hlin
    exact ⟨k, mul_left_cancel₀ hq₀_ne hlin.symm⟩

/-- One-dimensional case ($n = 1$) of Theorem 7.1 (`\label{th:dim1}`): if $X \subseteq \mathbb{R}^1$
is $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable and not
$\langle \mathbb{R}, +, <, 1 \rangle$-definable, then $\mathbb{Z}$ (`intRealSet`) is definable in
$\langle \mathbb{R}, +, <, 1, X \rangle$. -/
theorem isRelExpansionDefinable_intRealSet_of_dim1 {X : Set (Fin 1 → ℝ)}
    (hX : IsLargeDefinable X) (hnot : ¬ IsSmallDefinable X) :
    IsRelExpansionDefinable X intRealSet := by
  rcases hX.exists_minimal_rat_ultimate_period_of_not_isSmallDefinable hnot with
    ⟨q₀, _, hright⟩ | ⟨q₀, _, hleft⟩
  · exact isRelExpansionDefinable_intRealSet_of_hasMinimalUltimateRightPeriod hright
  · let X' : Set (Fin 1 → ℝ) := (fun x : Fin 1 → ℝ ↦ -x) ⁻¹' X
    have hXX' : IsRelExpansionDefinable X X' := by
      convert (isRelExpansionDefinable_self X).preimage_ratAffine (fun _ _ ↦ -1) 0 using 1
      ext x
      simp only [X', Set.mem_preimage, Set.mem_ofPred_eq, evalRatLinear_def, Fin.sum_univ_one,
        Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, Pi.zero_apply, Rat.cast_zero, add_zero]
      exact iff_of_eq (congr rfl (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl))
    have hright' : HasMinimalUltimateRightPeriod {t : ℝ | (fun _ ↦ t) ∈ X'} (q₀ : ℝ) := by
      have hset : {t : ℝ | (fun _ ↦ t) ∈ X'} =
          (fun t : ℝ ↦ -t) ⁻¹' {t : ℝ | (fun _ ↦ t) ∈ X} := by
        ext t; rfl
      rw [hset]
      exact hasMinimalUltimateRightPeriod_preimage_neg_iff.mpr hleft
    exact hXX'.trans (isRelExpansionDefinable_intRealSet_of_hasMinimalUltimateRightPeriod hright')

private lemma isSmallDefinable_absEvalLtCoord {m : ℕ} (a : Fin m → ℚ) (c : Fin m) :
    IsSmallDefinable {w : Fin m → ℝ | -w c < evalRatLinear a w ∧ evalRatLinear a w < w c} := by
  convert (isSmallDefinable_ratStrictHalfSpace (-a - Pi.single c 1) 0).inter
    (isSmallDefinable_ratStrictHalfSpace (a - Pi.single c 1) 0) using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_ratStrictHalfSpace_iff, evalRatLinear_sub,
    evalRatLinear_neg, evalRatLinear_single, Rat.cast_one, one_mul, Rat.cast_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma isRelExpansionDefinable_isUniformSmallShiftSingular {n : ℕ}
    (X : Set (Fin n → ℝ)) :
    IsRelExpansionDefinable X {x : Fin n → ℝ | IsUniformSmallShiftSingular X x} := by
  let idxX₁ : Fin n → Fin (n + 1) := Fin.castAdd 1
  let idxR₁ : Fin 1 → Fin (n + 1) := Fin.natAdd n
  let idxX₂ : Fin n → Fin ((n + 1) + 1) := Fin.castAdd 1 ∘ idxX₁
  let idxR₂ : Fin 1 → Fin ((n + 1) + 1) := Fin.castAdd 1 ∘ idxR₁
  let idxS₂ : Fin 1 → Fin ((n + 1) + 1) := Fin.natAdd (n + 1)
  let idxX₃ : Fin n → Fin (((n + 1) + 1) + n) := Fin.castAdd n ∘ idxX₂
  let idxR₃ : Fin 1 → Fin (((n + 1) + 1) + n) := Fin.castAdd n ∘ idxR₂
  let idxS₃ : Fin 1 → Fin (((n + 1) + 1) + n) := Fin.castAdd n ∘ idxS₂
  let idxV₃ : Fin n → Fin (((n + 1) + 1) + n) := Fin.natAdd ((n + 1) + 1)
  let idxX₄ : Fin n → Fin ((((n + 1) + 1) + n) + n) := Fin.castAdd n ∘ idxX₃
  let idxR₄ : Fin 1 → Fin ((((n + 1) + 1) + n) + n) := Fin.castAdd n ∘ idxR₃
  let idxV₄ : Fin n → Fin ((((n + 1) + 1) + n) + n) := Fin.castAdd n ∘ idxV₃
  let idxZ₄ : Fin n → Fin ((((n + 1) + 1) + n) + n) := Fin.natAdd (((n + 1) + 1) + n)
  have hballZ : IsRelExpansionDefinable X
      (⋂ i : Fin n, {w | -w (idxR₄ 0) < w (idxZ₄ i) - w (idxX₄ i) ∧
        w (idxZ₄ i) - w (idxX₄ i) < w (idxR₄ 0)}) :=
    isRelExpansionDefinable_iInter_of_finite fun i ↦ by
      convert (isSmallDefinable_absEvalLtCoord
        (Pi.single (idxZ₄ i) 1 - Pi.single (idxX₄ i) 1) (idxR₄ 0)).isRelExpansionDefinable X
        using 1
      ext w; simp
  have hballZV : IsRelExpansionDefinable X
      (⋂ i : Fin n, {w | -w (idxR₄ 0) < w (idxZ₄ i) + w (idxV₄ i) - w (idxX₄ i) ∧
        w (idxZ₄ i) + w (idxV₄ i) - w (idxX₄ i) < w (idxR₄ 0)}) :=
    isRelExpansionDefinable_iInter_of_finite fun i ↦ by
      convert (isSmallDefinable_absEvalLtCoord
        (Pi.single (idxZ₄ i) 1 + Pi.single (idxV₄ i) 1 - Pi.single (idxX₄ i) 1)
        (idxR₄ 0)).isRelExpansionDefinable X using 1
      ext w; simp
  have hZX : IsRelExpansionDefinable X {w | (w ∘ idxZ₄) ∈ X} :=
    (isRelExpansionDefinable_self X).preimage_comp idxZ₄
  have hZVX : IsRelExpansionDefinable X {w | (fun i ↦ w (idxZ₄ i) + w (idxV₄ i)) ∈ X} := by
    convert (isRelExpansionDefinable_self X).preimage_ratAffine
      (fun i ↦ Pi.single (idxZ₄ i) 1 + Pi.single (idxV₄ i) 1) 0 using 1
    ext w; simp [evalRatLinear_add]
  have hS₄ := (hballZ.inter hballZV).inter
    ((hZVX.inter hZX.compl).union (hZVX.compl.inter hZX))
  have hV_zero : IsSmallDefinable (⋂ i : Fin n, {w | w (idxV₃ i) = 0}) :=
    isSmallDefinable_iInter_of_finite fun i ↦ by
      convert isSmallDefinable_ratLinearEq (Pi.single (idxV₃ i) 1) 0 using 1
      ext w; simp
  have hV_norm : IsSmallDefinable
      (⋂ i : Fin n, {w | -w (idxS₃ 0) < w (idxV₃ i) ∧ w (idxV₃ i) < w (idxS₃ 0)}) :=
    isSmallDefinable_iInter_of_finite fun i ↦ by
      convert isSmallDefinable_absEvalLtCoord (Pi.single (idxV₃ i) 1) (idxS₃ 0) using 1
      ext w; simp
  have hS₃ := (((hV_zero.compl.inter hV_norm).compl).isRelExpansionDefinable X).union
    (hS₄.existsFin (m := ((n + 1) + 1) + n) (k := n))
  have hS_pos : IsSmallDefinable {w | 0 < w (idxS₂ 0)} := by
    convert isSmallDefinable_ratStrictHalfSpace (-Pi.single (idxS₂ 0) 1) 0 using 1
    ext w; simp
  have hS₂ := ((hS_pos.isRelExpansionDefinable X).inter
    (hS₃.forallFin (m := (n + 1) + 1) (k := n))).existsFin (m := n + 1) (k := 1)
  have hR_pos : IsSmallDefinable {w | 0 < w (idxR₁ 0)} := by
    convert isSmallDefinable_ratStrictHalfSpace (-Pi.single (idxR₁ 0) 1) 0 using 1
    ext w; simp
  convert ((hR_pos.compl.isRelExpansionDefinable X).union hS₂).forallFin (m := n) (k := 1) using 1
  ext x
  simp only [Set.mem_ofPred_eq, isUniformSmallShiftSingular_iff]
  have hball_iff {r : ℝ} (hr : 0 < r) (u x₀ : Fin n → ℝ) :
      u ∈ Metric.ball x₀ r ↔ ∀ i : Fin n, -r < u i - x₀ i ∧ u i - x₀ i < r := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
    exact forall_congr' fun i ↦ by rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
  have hnorm_iff {s : ℝ} (hs : 0 < s) (v : Fin n → ℝ) :
      ‖v‖ < s ↔ ∀ i : Fin n, -s < v i ∧ v i < s := by
    rw [pi_norm_lt_iff hs]
    exact forall_congr' fun i ↦ by rw [Real.norm_eq_abs, abs_lt]
  have happ₄ (r_v s_v : Fin 1 → ℝ) (v z : Fin n → ℝ) :
      (Fin.append (Fin.append (Fin.append (Fin.append x r_v) s_v) v) z ∘ idxZ₄ = z) ∧
      ((fun i ↦
        (Fin.append (Fin.append (Fin.append (Fin.append x r_v) s_v) v) z) (idxZ₄ i) +
        (Fin.append (Fin.append (Fin.append (Fin.append x r_v) s_v) v) z) (idxV₄ i)) = z + v) := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simp [idxZ₄, Fin.append_right]
    · simp [idxZ₄, idxV₄, idxV₃, Fin.append_left, Fin.append_right]
  constructor
  · intro hsing r_vec
    by_cases hr : 0 < r_vec 0
    · right
      rcases hsing (r_vec 0) hr with ⟨s, hs, hv_all⟩
      refine ⟨fun _ ↦ s, ?_, fun v ↦ ?_⟩
      · simp [idxS₂, Fin.append_right, hs]
      · by_cases hv : (¬ ∀ i : Fin n, v i = 0) ∧ (∀ i : Fin n, -s < v i ∧ v i < s)
        · right
          have hv_ne : v ≠ 0 := fun hv0 ↦ hv.1 fun i ↦ by simp [hv0]
          rcases hv_all v hv_ne ((hnorm_iff hs v).mpr hv.2) with ⟨y, hy, z, hz, rfl, hsep⟩
          refine ⟨z, ⟨⟨?_, ?_⟩, ?_⟩⟩
          · simp only [Set.mem_iInter, Set.mem_ofPred_eq, idxR₄, idxR₃, idxR₂, idxR₁, idxZ₄,
              idxX₄, idxX₃, idxX₂, idxX₁, Function.comp_apply, Fin.append_left, Fin.append_right]
            exact (hball_iff hr z x).mp hz
          · simp only [Set.mem_iInter, Set.mem_ofPred_eq, idxR₄, idxR₃, idxR₂, idxR₁, idxZ₄,
              idxV₄, idxV₃, idxX₄, idxX₃, idxX₂, idxX₁, Function.comp_apply, Fin.append_left,
              Fin.append_right]
            exact (hball_iff hr (z + v) x).mp hy
          · rcases happ₄ r_vec (fun _ ↦ s) v z with ⟨hz_c, hzv_c⟩
            simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
              hz_c, hzv_c]
            by_cases hzX : z ∈ X
            · exact Or.inr ⟨fun hzv ↦ (hsep.mp hzv) hzX, hzX⟩
            · exact Or.inl ⟨hsep.mpr hzX, hzX⟩
        · left
          simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
            idxV₃, idxS₃, idxS₂, Function.comp_apply, Fin.append_left, Fin.append_right]
          exact hv
    · left
      change ¬ (0 < (Fin.append x r_vec) (idxR₁ 0))
      simpa [idxR₁, Fin.append_right] using hr
  · intro hall r hr
    have hr_pos_mem :
        (Fin.append x (fun _ : Fin 1 ↦ r)) ∈ {w : Fin (n + 1) → ℝ | 0 < w (idxR₁ 0)} := by
      change 0 < (Fin.append x (fun _ : Fin 1 ↦ r)) (idxR₁ 0)
      simpa [idxR₁, Fin.append_right] using hr
    rcases (hall (fun _ ↦ r)).resolve_left (not_not.mpr hr_pos_mem) with ⟨s_vec, hs_pos, hv_all⟩
    change 0 < (Fin.append (Fin.append x (fun _ : Fin 1 ↦ r)) s_vec) (idxS₂ 0) at hs_pos
    rw [Fin.append_right] at hs_pos
    refine ⟨s_vec 0, hs_pos, fun v hv_ne hv_lt ↦ ?_⟩
    have hv_mem := hv_all v
    have hv_not0 : ¬ ∀ i : Fin n, v i = 0 := fun h0 ↦ hv_ne (funext h0)
    have hv_cond :
        (Fin.append (Fin.append (Fin.append x (fun _ ↦ r)) s_vec) v) ∈
          (⋂ i : Fin n, {w | w (idxV₃ i) = 0})ᶜ ∩
            ⋂ i : Fin n, {w | -w (idxS₃ 0) < w (idxV₃ i) ∧ w (idxV₃ i) < w (idxS₃ 0)} := by
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        idxV₃, idxS₃, idxS₂, Function.comp_apply, Fin.append_left, Fin.append_right]
      exact ⟨hv_not0, (hnorm_iff hs_pos v).mp hv_lt⟩
    rcases hv_mem.resolve_left (not_not.mpr hv_cond) with ⟨z, ⟨⟨hz_ball, hzv_ball⟩, hsep⟩⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, idxR₄, idxR₃, idxR₂, idxR₁, idxZ₄, idxV₄,
      idxV₃, idxX₄, idxX₃, idxX₂, idxX₁, Function.comp_apply, Fin.append_left,
      Fin.append_right] at hz_ball hzv_ball
    rcases happ₄ (fun _ ↦ r) s_vec v z with ⟨hz_c, hzv_c⟩
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      hz_c, hzv_c] at hsep
    refine ⟨z + v, (hball_iff hr (z + v) x).mpr hzv_ball, z,
      (hball_iff hr z x).mpr hz_ball, rfl, ?_⟩
    rcases hsep with ⟨hzvX, hz_notX⟩ | ⟨hzv_notX, hzX⟩
    · exact ⟨fun _ ↦ hz_notX, fun _ ↦ hzvX⟩
    · exact ⟨fun h ↦ (hzv_notX h).elim, fun h ↦ (h hzX).elim⟩

/-- Section 7.2 (lines 1871–1873, via `\label{eq:I-singular}` / Lemma 4.9): for every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$, the
set `singularPoints X` of $X$-singular points is definable in $\langle \mathbb{R}, +, <, 1, X
\rangle$. -/
theorem IsLargeDefinable.isRelExpansionDefinable_singularPoints {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    IsRelExpansionDefinable X (singularPoints X) := by
  have hEq : singularPoints X = {x : Fin n → ℝ | IsUniformSmallShiftSingular X x} := by
    ext x
    rw [mem_singularPoints_iff]
    exact hX.isSingularPoint_iff_isUniformSmallShiftSingular x
  rw [hEq]
  exact isRelExpansionDefinable_isUniformSmallShiftSingular X

/-- Section 7.2 (lines 1871–1873): for every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$, the
set `singularPoints X` is $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable. -/
theorem IsLargeDefinable.isLargeDefinable_singularPoints {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    IsLargeDefinable (singularPoints X) :=
  (hX.isRelExpansionDefinable_singularPoints).isLargeDefinable hX

end Papers.arxiv_2002_04282
