module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agnishom Chattopadhyay, Filip Mazowiecki,
   Anca Muscholl, Cristian Riveros, "Pumping lemmas for weighted automata", arXiv:2001.06272,
   https://arxiv.org/abs/2001.06272. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_06272.Monoids

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-!
# Pumping Lemma for Recognisable Functions over `ℕ_{+,×}`

This module formalizes Section 3 of `arXiv:2001.06272`
(*Pumping lemmas for weighted automata*):

* `EquivBoolInfMat`, `EquivBoolInfVec`, and **Lemma 3.2** (`equivBoolInf_pos_iff`,
  `lemma:equiv-pos`): `𝔹_∞`-equivalent matrices preserve positivity of bilinear forms `xᵀ M y`.
* **Lemma 3.3** (`nat_idempotent_dichotomy`, `lemma:nat-idempotent`) and **Remark 3.4**
  (`nat_idempotent_dichotomy_invariance`, `remark:pluslemma2`): for any `𝔹_∞`-idempotent finite
  matrix `D` and finite vector `x`, the sequence `i ↦ xᵀ Dⁱ y` is either eventually constant or
  strictly increasing for all `i ≥ |Q|`, and the dichotomy depends only on the `𝔹_∞`-classes
  of `x` and `y`.
* `exists_finite_init_trans_natInf`: normalization eliminating `∞` from initial and transition
  weights.
* **Theorem 3.1** (`pumping_natInf`, `theorem:pumping_refined`): pumping lemma for recognisable
  functions over `ℕ_{+,×}`.
-/

public section

namespace Papers.arxiv_2001_06272

/-! ### Section 3: `𝔹_∞`-Equivalence and Positivity (`lemma:equiv-pos`) -/

section BoolInfEquiv

variable {Q : Type*}

/-- Matrix equivalence modulo `natInfToBoolInf : ℕ_{+,×} →+* 𝔹_∞` (`M ≡_{𝔹_∞} N`). -/
def EquivBoolInfMat (M N : Matrix Q Q ENat) : Prop :=
  ∀ p q, natInfToBoolInf (M p q) = natInfToBoolInf (N p q)

theorem equivBoolInfMat_iff (M N : Matrix Q Q ENat) :
    EquivBoolInfMat M N ↔ ∀ p q, natInfToBoolInf (M p q) = natInfToBoolInf (N p q) := by rfl

theorem equivBoolInfMat_refl (M : Matrix Q Q ENat) : EquivBoolInfMat M M :=
  fun _ _ ↦ rfl

theorem equivBoolInfMat_mapMatrix_iff [Fintype Q] [DecidableEq Q] (M N : Matrix Q Q ENat) :
    EquivBoolInfMat M N ↔ natInfToBoolInf.mapMatrix M = natInfToBoolInf.mapMatrix N := by
  constructor
  · intro h
    ext p q
    exact h p q
  · intro h p q
    exact congrFun (congrFun h p) q

/-- Vector equivalence modulo `natInfToBoolInf : ℕ_{+,×} →+* 𝔹_∞` (`x ≡_{𝔹_∞} y`). -/
def EquivBoolInfVec (x y : Q → ENat) : Prop :=
  ∀ q, natInfToBoolInf (x q) = natInfToBoolInf (y q)

theorem equivBoolInfVec_iff (x y : Q → ENat) :
    EquivBoolInfVec x y ↔ ∀ q, natInfToBoolInf (x q) = natInfToBoolInf (y q) := by rfl

private theorem natInfToBoolInf_dotProduct [Fintype Q] (x y : Q → ENat) :
    natInfToBoolInf (dotProduct x y) =
      dotProduct (fun q ↦ natInfToBoolInf (x q)) (fun q ↦ natInfToBoolInf (y q)) := by
  simp only [dotProduct, map_sum, map_mul]

private theorem natInfToBoolInf_mulVec [Fintype Q] (M : Matrix Q Q ENat) (y : Q → ENat) (p : Q) :
    natInfToBoolInf (M.mulVec y p) =
      ∑ q : Q, natInfToBoolInf (M p q) * natInfToBoolInf (y q) := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem equivBoolInf_bilinear_eq [Fintype Q] {x x' y y' : Q → ENat} {M N : Matrix Q Q ENat}
    (hx : EquivBoolInfVec x x') (hMN : EquivBoolInfMat M N) (hy : EquivBoolInfVec y y') :
    natInfToBoolInf (dotProduct x (M.mulVec y)) =
      natInfToBoolInf (dotProduct x' (N.mulVec y')) := by
  rw [natInfToBoolInf_dotProduct, natInfToBoolInf_dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [hx p, natInfToBoolInf_mulVec, natInfToBoolInf_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hMN p q, hy q]

/-- **Lemma 3.2 (`lemma:equiv-pos`)**: If `M ≡_{𝔹_∞} N`, then `xᵀ M y > 0 ↔ xᵀ N y > 0`
for all `x, y ∈ ℕ_{+,×}^Q`. -/
theorem equivBoolInf_pos_iff [Fintype Q] {M N : Matrix Q Q ENat}
    (hMN : EquivBoolInfMat M N) (x y : Q → ENat) :
    0 < dotProduct x (M.mulVec y) ↔ 0 < dotProduct x (N.mulVec y) := by
  rw [← natInfToBoolInf_pos_iff, ← natInfToBoolInf_pos_iff]
  rw [equivBoolInf_bilinear_eq (fun _ ↦ rfl) hMN (fun _ ↦ rfl)]

theorem equivBoolInf_pos_iff_full [Fintype Q] {x x' y y' : Q → ENat} {M N : Matrix Q Q ENat}
    (hx : EquivBoolInfVec x x') (hMN : EquivBoolInfMat M N) (hy : EquivBoolInfVec y y') :
    0 < dotProduct x (M.mulVec y) ↔ 0 < dotProduct x' (N.mulVec y') := by
  rw [← natInfToBoolInf_pos_iff, ← natInfToBoolInf_pos_iff, equivBoolInf_bilinear_eq hx hMN hy]

theorem equivBoolInf_eq_top_iff_full [Fintype Q] {x x' y y' : Q → ENat} {M N : Matrix Q Q ENat}
    (hx : EquivBoolInfVec x x') (hMN : EquivBoolInfMat M N) (hy : EquivBoolInfVec y y') :
    dotProduct x (M.mulVec y) = ⊤ ↔ dotProduct x' (N.mulVec y') = ⊤ := by
  rw [← natInfToBoolInf_eq_top_iff, ← natInfToBoolInf_eq_top_iff,
    equivBoolInf_bilinear_eq hx hMN hy]

end BoolInfEquiv

/-! ### Section 3: Idempotent Dichotomy (`lemma:nat-idempotent`) and `remark:pluslemma2` -/

section IdempotentDichotomy

variable {Q : Type*} [Fintype Q]

private theorem enat_mul_pos {a b : ENat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  pos_iff_ne_zero.mpr (mul_ne_zero (ne_of_gt ha) (ne_of_gt hb))

private theorem enat_single_le_sum {ι : Type*} {s : Finset ι} (f : ι → ENat) {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j :=
  Finset.single_le_sum (fun _ _ ↦ zero_le) hi

private theorem enat_sum_ne_top {ι : Type*} {s : Finset ι} {f : ι → ENat}
    (h : ∀ i ∈ s, f i ≠ ⊤) : ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    intro htop
    rcases ENat.add_eq_top.mp htop with h1 | h2
    · exact h a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) h2

private theorem enat_mul_ne_top {a b : ENat} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a * b ≠ ⊤ := by
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hb
  rw [← ENat.natCast_mul]
  exact ENat.natCast_ne_top _

private theorem mat_mul_fin {A B : Matrix Q Q ENat}
    (hA : ∀ p q, A p q ≠ ⊤) (hB : ∀ p q, B p q ≠ ⊤) :
    ∀ p q, (A * B) p q ≠ ⊤ := by
  intro p q
  rw [Matrix.mul_apply]
  exact enat_sum_ne_top fun r _ ↦ enat_mul_ne_top (hA p r) (hB r q)

private theorem mulVec_fin {M : Matrix Q Q ENat} {y : Q → ENat}
    (hM : ∀ p q, M p q ≠ ⊤) (hy : ∀ q, y q ≠ ⊤) : ∀ p, M.mulVec y p ≠ ⊤ := by
  intro p
  rw [Matrix.mulVec, dotProduct]
  exact enat_sum_ne_top fun q _ ↦ enat_mul_ne_top (hM p q) (hy q)

private theorem dotProduct_fin {x y : Q → ENat} (hx : ∀ q, x q ≠ ⊤) (hy : ∀ q, y q ≠ ⊤) :
    dotProduct x y ≠ ⊤ :=
  enat_sum_ne_top fun q _ ↦ enat_mul_ne_top (hx q) (hy q)

variable [DecidableEq Q]

private theorem mat_pow_fin {D : Matrix Q Q ENat} (hD : ∀ p q, D p q ≠ ⊤) (i : ℕ) :
    ∀ p q, (D ^ i) p q ≠ ⊤ := by
  induction i with
  | zero =>
    intro p q
    simp only [pow_zero, Matrix.one_apply]
    split_ifs
    · exact ENat.one_ne_top
    · exact ENat.zero_ne_top
  | succ i ih =>
    rw [pow_succ]
    exact mat_mul_fin ih hD

private theorem enat_lt_add_right {a b : ENat} (ha : a ≠ ⊤) (hb : 0 < b) : a < a + b := by
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
  cases b using ENat.recTopCoe with
  | top => simp
  | coe n =>
    have hn : 0 < n := by exact_mod_cast hb
    rw [← ENat.natCast_add]
    exact_mod_cast Nat.lt_add_of_pos_right hn

private theorem enat_sum_lt_sum_of_lt {ι : Type*} {s : Finset ι} {f g : ι → ENat}
    (hf : ∀ i ∈ s, f i ≠ ⊤) (hle : ∀ i ∈ s, f i ≤ g i)
    (hex : ∃ i ∈ s, f i < g i) : ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  classical
  obtain ⟨k, hk, hlt⟩ := hex
  rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ _ hk]
  have hrest_le : ∑ i ∈ s.erase k, f i ≤ ∑ i ∈ s.erase k, g i :=
    Finset.sum_le_sum fun i hi ↦ hle i (Finset.mem_of_mem_erase hi)
  have hrest_fin : ∑ i ∈ s.erase k, f i ≠ ⊤ :=
    enat_sum_ne_top fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (hf k hk)
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hrest_fin
  cases hgk : g k using ENat.recTopCoe with
  | top =>
    rw [← ha, ← hc, top_add, ← ENat.natCast_add]
    exact ENat.natCast_lt_top _
  | coe b =>
    cases hgs : ∑ i ∈ s.erase k, g i using ENat.recTopCoe with
    | top =>
      rw [← ha, ← hc, add_top, ← ENat.natCast_add]
      exact ENat.natCast_lt_top _
    | coe d =>
      rw [← ha, hgk] at hlt
      rw [← hc, hgs] at hrest_le
      have hab : a < b := by exact_mod_cast hlt
      have hcd : c ≤ d := by exact_mod_cast hrest_le
      rw [← ha, ← hc, ← ENat.natCast_add, ← ENat.natCast_add]
      exact_mod_cast add_lt_add_of_lt_of_le hab hcd

private theorem enat_mul_lt_mul_left {c a b : ENat} (hc0 : 0 < c) (hct : c ≠ ⊤) (hab : a < b) :
    c * a < c * b := by
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hct
  have hk : 0 < k := by exact_mod_cast hc0
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hab)
  cases b using ENat.recTopCoe with
  | top =>
    rw [ENat.mul_top (by exact_mod_cast hk.ne'), ← ENat.natCast_mul]
    exact ENat.natCast_lt_top _
  | coe n =>
    have hmn : m < n := by exact_mod_cast hab
    rw [← ENat.natCast_mul, ← ENat.natCast_mul]
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hmn hk

private theorem isIdempotentNatInf_pow_equiv {D : Matrix Q Q ENat}
    (hD : IsIdempotentNatInf D) {i : ℕ} (hi : 1 ≤ i) :
    EquivBoolInfMat (D ^ i) D := by
  rw [equivBoolInfMat_mapMatrix_iff, map_pow]
  exact IsIdempotentElem.pow_eq ((isIdempotentNatInf_iff D).mp hD) hi

private theorem isIdempotentNatInf_trans {D : Matrix Q Q ENat}
    (hD : IsIdempotentNatInf D) {a b c : Q} (hab : 0 < D a b) (hbc : 0 < D b c) :
    0 < D a c := by
  have hmul : 0 < (D * D) a c := by
    rw [Matrix.mul_apply]
    have hterm : 0 < D a b * D b c := enat_mul_pos hab hbc
    exact lt_of_lt_of_le hterm (enat_single_le_sum (fun j ↦ D a j * D j c) (Finset.mem_univ b))
  have heq : natInfToBoolInf ((D * D) a c) = natInfToBoolInf (D a c) := by
    have hmap : natInfToBoolInf.mapMatrix (D * D) = natInfToBoolInf.mapMatrix D := by
      rw [map_mul]
      exact (isIdempotentNatInf_iff D).mp hD
    exact congrFun (congrFun hmap a) c
  rw [← natInfToBoolInf_pos_iff, ← heq, natInfToBoolInf_pos_iff]
  exact hmul

/-- Residual vector `z_p` satisfying `D *ᵥ e_p = e_p + z_p` for a `D`-stable state `p`. -/
private def stableResid (D : Matrix Q Q ENat) (p : Q) : Q → ENat :=
  fun q ↦ if q = p then D p p - 1 else D q p

private theorem mulVec_single_one_eq_add_stableResid {D : Matrix Q Q ENat} {p : Q}
    (hfin : ∀ a b, D a b ≠ ⊤) (hstab : 0 < D p p) :
    D.mulVec (Pi.single p 1) = Pi.single p 1 + stableResid D p := by
  funext q
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, stableResid]
  rw [Finset.sum_eq_single p]
  · simp only [Pi.single_eq_same, mul_one]
    by_cases hqp : q = p
    · subst hqp
      simp only [Pi.single_eq_same, ↓reduceIte]
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hfin q q)
      rw [← hm] at hstab ⊢
      have hmpos : 0 < m := by exact_mod_cast hstab
      have hsub : ((m : ENat) - 1) = ((m - 1 : ℕ) : ENat) := by
        cases m with
        | zero => omega
        | succ k => simp
      rw [hsub]
      norm_cast
      omega
    · simp only [Pi.single_eq_of_ne hqp, hqp, ↓reduceIte, zero_add]
  · intro r _ hr
    simp [Pi.single_eq_of_ne hr]
  · simp

private theorem dotProduct_pow_succ_single_stable {D : Matrix Q Q ENat} (x : Q → ENat) {p : Q}
    (hfin : ∀ a b, D a b ≠ ⊤) (hstab : 0 < D p p) (i : ℕ) :
    dotProduct x ((D ^ (i + 1)).mulVec (Pi.single p 1)) =
      dotProduct x ((D ^ i).mulVec (Pi.single p 1)) +
        dotProduct x ((D ^ i).mulVec (stableResid D p)) := by
  rw [pow_succ, ← Matrix.mulVec_mulVec, mulVec_single_one_eq_add_stableResid hfin hstab,
    Matrix.mulVec_add, dotProduct_add]

/-- The non-stable downward rank `|{q' ∈ Q | D q' q' = 0 ∧ (q' = p ∨ 0 < D q' p)}|`. -/
private def nonStableRank (D : Matrix Q Q ENat) (p : Q) : ℕ :=
  (Finset.univ.filter fun q' : Q ↦ D q' q' = 0 ∧ (q' = p ∨ 0 < D q' p)).card

private theorem nonStableRank_pos {D : Matrix Q Q ENat} {p : Q} (hp : D p p = 0) :
    1 ≤ nonStableRank D p := by
  unfold nonStableRank
  exact Finset.card_pos.mpr ⟨p, by simp [hp]⟩

private theorem nonStableRank_le_card (D : Matrix Q Q ENat) (p : Q) :
    nonStableRank D p ≤ Fintype.card Q :=
  Finset.card_le_univ _

private theorem nonStableRank_lt_of_pos {D : Matrix Q Q ENat} (hD : IsIdempotentNatInf D)
    {q p : Q} (hp : D p p = 0) (hq : D q q = 0) (hqp : 0 < D q p) :
    nonStableRank D q < nonStableRank D p := by
  unfold nonStableRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    refine ⟨hr.1, Or.inr ?_⟩
    rcases hr.2 with rfl | hrq
    · exact hqp
    · exact isIdempotentNatInf_trans hD hrq hqp
  · intro heq
    have hp_mem : p ∈ Finset.univ.filter (fun q' : Q ↦ D q' q' = 0 ∧ (q' = p ∨ 0 < D q' p)) := by
      simp [hp]
    rw [← heq] at hp_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
    rcases hp_mem.2 with rfl | hpq
    · exact absurd hqp (by simp [hp])
    · have hpp : 0 < D p p := isIdempotentNatInf_trans hD hpq hqp
      exact absurd hpp (by simp [hp])

private theorem stable_of_nonStableRank_eq_one {D : Matrix Q Q ENat}
    {p q : Q} (hp : D p p = 0) (hrank : nonStableRank D p = 1) (hqp : 0 < D q p) :
    0 < D q q := by
  by_contra h
  have hqq : D q q = 0 := le_antisymm (not_lt.mp h) zero_le
  have hqp_ne : q ≠ p := by
    rintro rfl
    exact absurd hqp (by simp [hp])
  have hsub : ({q, p} : Finset Q) ⊆
      Finset.univ.filter (fun q' : Q ↦ D q' q' = 0 ∧ (q' = p ∨ 0 < D q' p)) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hr with rfl | rfl
    · exact ⟨hqq, Or.inr hqp⟩
    · exact ⟨hp, Or.inl rfl⟩
  have hcard : 2 ≤ nonStableRank D p := by
    have h2 : ({q, p} : Finset Q).card = 2 := Finset.card_pair hqp_ne
    rw [← h2]
    exact Finset.card_le_card hsub
  omega

private theorem mulVec_single_decomp (D : Matrix Q Q ENat) (p : Q) (i : ℕ) (x : Q → ENat) :
    dotProduct x ((D ^ (i + 1)).mulVec (Pi.single p 1)) =
      ∑ q : Q, D q p * dotProduct x ((D ^ i).mulVec (Pi.single q 1)) := by
  rw [pow_succ, ← Matrix.mulVec_mulVec]
  have hvec : D.mulVec (Pi.single p 1) = ∑ q : Q, D q p • Pi.single q (1 : ENat) := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p, Finset.sum_eq_single r]
    · simp
    · intro q _ hqr; simp [Pi.single_eq_of_ne hqr.symm]
    · simp
    · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
    · simp
  rw [hvec, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Step threshold `N_p` for state `p`: `1` for stable states, `nonStableRank D p` otherwise. -/
private def stateBound (D : Matrix Q Q ENat) (p : Q) : ℕ :=
  if 0 < D p p then 1 else nonStableRank D p

private theorem stateBound_pos (D : Matrix Q Q ENat) (p : Q) : 1 ≤ stateBound D p := by
  unfold stateBound
  split_ifs with h
  · exact le_rfl
  · exact nonStableRank_pos (le_antisymm (not_lt.mp h) zero_le)

private theorem stateBound_le_card (D : Matrix Q Q ENat) (p : Q) :
    stateBound D p ≤ Fintype.card Q := by
  unfold stateBound
  split_ifs
  · exact Fintype.card_pos_iff.mpr ⟨p⟩
  · exact nonStableRank_le_card D p

/-- Core dichotomy and `𝔹_∞`-invariance on standard basis vectors `e_p`. -/
private theorem nat_idempotent_basis_dichotomy {D : Matrix Q Q ENat}
    (hD_fin : ∀ p q, D p q ≠ ⊤) (hD_idem : IsIdempotentNatInf D) :
    ∀ (p : Q) (x : Q → ENat), (∀ q, x q ≠ ⊤) →
      ((∀ i ≥ stateBound D p,
          dotProduct x ((D ^ i).mulVec (Pi.single p 1)) =
            dotProduct x ((D ^ (i + 1)).mulVec (Pi.single p 1))) ∨
       (∀ i ≥ stateBound D p,
          dotProduct x ((D ^ i).mulVec (Pi.single p 1)) <
            dotProduct x ((D ^ (i + 1)).mulVec (Pi.single p 1)))) ∧
      ∀ (x' : Q → ENat), (∀ q, x' q ≠ ⊤) → EquivBoolInfVec x x' →
        ((∀ i ≥ stateBound D p,
            dotProduct x ((D ^ i).mulVec (Pi.single p 1)) <
              dotProduct x ((D ^ (i + 1)).mulVec (Pi.single p 1))) ↔
         (∀ i ≥ stateBound D p,
            dotProduct x' ((D ^ i).mulVec (Pi.single p 1)) <
              dotProduct x' ((D ^ (i + 1)).mulVec (Pi.single p 1)))) := by
  have hstable_case : ∀ (p : Q), 0 < D p p → ∀ (x : Q → ENat), (∀ q, x q ≠ ⊤) →
      ((∀ i ≥ 1, dotProduct x ((D ^ i).mulVec (Pi.single p 1)) =
          dotProduct x ((D ^ (i + 1)).mulVec (Pi.single p 1))) ↔
        dotProduct x (D.mulVec (stableResid D p)) = 0) ∧
      ((∀ i ≥ 1, dotProduct x ((D ^ i).mulVec (Pi.single p 1)) <
          dotProduct x ((D ^ (i + 1)).mulVec (Pi.single p 1))) ↔
        0 < dotProduct x (D.mulVec (stableResid D p))) := by
    intro p hstab x hx_fin
    have hstep : ∀ i ≥ 1,
        (dotProduct x ((D ^ i).mulVec (Pi.single p 1)) =
            dotProduct x ((D ^ (i + 1)).mulVec (Pi.single p 1)) ↔
          dotProduct x (D.mulVec (stableResid D p)) = 0) ∧
        (dotProduct x ((D ^ i).mulVec (Pi.single p 1)) <
            dotProduct x ((D ^ (i + 1)).mulVec (Pi.single p 1)) ↔
          0 < dotProduct x (D.mulVec (stableResid D p))) := by
      intro i hi
      have heq_pos : 0 < dotProduct x ((D ^ i).mulVec (stableResid D p)) ↔
          0 < dotProduct x (D.mulVec (stableResid D p)) :=
        equivBoolInf_pos_iff (isIdempotentNatInf_pow_equiv hD_idem hi) x (stableResid D p)
      have hterm_fin : dotProduct x ((D ^ i).mulVec (Pi.single p 1)) ≠ ⊤ :=
        dotProduct_fin hx_fin (mulVec_fin (mat_pow_fin hD_fin i) (fun q ↦ by
          by_cases h : q = p <;> simp [h]))
      rw [dotProduct_pow_succ_single_stable x hD_fin hstab i]
      constructor
      · constructor
        · intro heq
          by_contra hne
          have hpos : 0 < dotProduct x ((D ^ i).mulVec (stableResid D p)) :=
            heq_pos.mpr (pos_iff_ne_zero.mpr hne)
          exact absurd heq (ne_of_lt (enat_lt_add_right hterm_fin hpos))
        · intro h0
          have h0i : dotProduct x ((D ^ i).mulVec (stableResid D p)) = 0 := by
            by_contra hne
            exact absurd (heq_pos.mp (pos_iff_ne_zero.mpr hne)) (by simp [h0])
          rw [h0i, add_zero]
      · constructor
        · intro hlt
          by_contra hnot
          have h0 : dotProduct x (D.mulVec (stableResid D p)) = 0 :=
            le_antisymm (not_lt.mp hnot) zero_le
          have h0i : dotProduct x ((D ^ i).mulVec (stableResid D p)) = 0 := by
            by_contra hne
            exact absurd (heq_pos.mp (pos_iff_ne_zero.mpr hne)) (by simp [h0])
          rw [h0i, add_zero] at hlt
          exact lt_irrefl _ hlt
        · intro hpos
          exact enat_lt_add_right hterm_fin (heq_pos.mpr hpos)
    constructor
    · constructor
      · intro hall; exact (hstep 1 le_rfl).1.mp (hall 1 le_rfl)
      · intro h0 i hi; exact (hstep i hi).1.mpr h0
    · constructor
      · intro hall; exact (hstep 1 le_rfl).2.mp (hall 1 le_rfl)
      · intro hpos i hi; exact (hstep i hi).2.mpr hpos
  suffices hmain : ∀ (k : ℕ) (p : Q), nonStableRank D p = k →
      ∀ (x : Q → ENat), (∀ q, x q ≠ ⊤) →
        ((∀ i ≥ stateBound D p,
            dotProduct x ((D ^ i).mulVec (Pi.single p 1)) =
              dotProduct x ((D ^ (i + 1)).mulVec (Pi.single p 1))) ∨
         (∀ i ≥ stateBound D p,
            dotProduct x ((D ^ i).mulVec (Pi.single p 1)) <
              dotProduct x ((D ^ (i + 1)).mulVec (Pi.single p 1)))) ∧
        ∀ (x' : Q → ENat), (∀ q, x' q ≠ ⊤) → EquivBoolInfVec x x' →
          ((∀ i ≥ stateBound D p,
              dotProduct x ((D ^ i).mulVec (Pi.single p 1)) <
                dotProduct x ((D ^ (i + 1)).mulVec (Pi.single p 1))) ↔
           (∀ i ≥ stateBound D p,
              dotProduct x' ((D ^ i).mulVec (Pi.single p 1)) <
                dotProduct x' ((D ^ (i + 1)).mulVec (Pi.single p 1)))) by
    intro p x hx_fin
    exact hmain (nonStableRank D p) p rfl x hx_fin
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hrank x hx_fin
    by_cases hstab : 0 < D p p
    · have hsb : stateBound D p = 1 := by simp [stateBound, hstab]
      rw [hsb]
      have hsc := hstable_case p hstab x hx_fin
      refine ⟨?_, ?_⟩
      · by_cases h0 : dotProduct x (D.mulVec (stableResid D p)) = 0
        · exact Or.inl (hsc.1.mpr h0)
        · exact Or.inr (hsc.2.mpr (pos_iff_ne_zero.mpr h0))
      · intro x' hx'_fin hxx'
        rw [hsc.2, (hstable_case p hstab x' hx'_fin).2]
        exact equivBoolInf_pos_iff_full hxx' (equivBoolInfMat_refl D) (fun _ ↦ rfl)
    · have hp0 : D p p = 0 := le_antisymm (not_lt.mp hstab) zero_le
      have hsb : stateBound D p = nonStableRank D p := by simp [stateBound, hstab]
      have hkp : 1 ≤ k := hrank ▸ nonStableRank_pos hp0
      by_cases hk1 : k = 1
      · have hrank1 : nonStableRank D p = 1 := hrank.trans hk1
        have hsb1 : stateBound D p = 1 := hsb.trans hrank1
        rw [hsb1]
        have h_all_stab : ∀ q, 0 < D q p → 0 < D q q :=
          fun q hqp ↦ stable_of_nonStableRank_eq_one hp0 hrank1 hqp
        have h_equiv_cond : ∀ (z : Q → ENat),
            (∃ q, 0 < D q p ∧ 0 < dotProduct z (stableResid D q)) ↔
              (∃ q, 0 < D q p ∧ 0 < dotProduct z (D.mulVec (stableResid D q))) := by
          intro z
          constructor
          · rintro ⟨q, hqp, hpos⟩
            have hex : ∃ r : Q, 0 < z r * stableResid D q r := by
              by_contra hall
              push Not at hall
              have h0 : dotProduct z (stableResid D q) = 0 :=
                Finset.sum_eq_zero fun r _ ↦ le_antisymm (hall r) zero_le
              exact absurd hpos (by simp [h0])
            obtain ⟨r, hr⟩ := hex
            have hzr : 0 < z r := pos_iff_ne_zero.mpr fun h ↦ by simp [h] at hr
            have hres : 0 < stableResid D q r := pos_iff_ne_zero.mpr fun h ↦ by simp [h] at hr
            have hdrq : 0 < D r q := by
              simp only [stableResid] at hres
              split_ifs at hres with hrq
              · subst hrq; exact h_all_stab r hqp
              · exact hres
            have hdrp : 0 < D r p := isIdempotentNatInf_trans hD_idem hdrq hqp
            have hrr : 0 < D r r := h_all_stab r hdrp
            refine ⟨q, hqp, ?_⟩
            have hterm : 0 < z r * (D r r * stableResid D q r) :=
              enat_mul_pos hzr (enat_mul_pos hrr hres)
            have hle1 : D r r * stableResid D q r ≤ D.mulVec (stableResid D q) r :=
              enat_single_le_sum (fun j ↦ D r j * stableResid D q j) (Finset.mem_univ r)
            have hle2 : z r * (D r r * stableResid D q r) ≤
                dotProduct z (D.mulVec (stableResid D q)) :=
              le_trans (mul_le_mul_right hle1 (z r))
                (enat_single_le_sum (fun j ↦ z j * D.mulVec (stableResid D q) j)
                  (Finset.mem_univ r))
            exact lt_of_lt_of_le hterm hle2
          · rintro ⟨q, hqp, hpos⟩
            have hex : ∃ s : Q, 0 < z s * D.mulVec (stableResid D q) s := by
              by_contra hall
              push Not at hall
              have h0 : dotProduct z (D.mulVec (stableResid D q)) = 0 :=
                Finset.sum_eq_zero fun s _ ↦ le_antisymm (hall s) zero_le
              exact absurd hpos (by simp [h0])
            obtain ⟨s, hs⟩ := hex
            have hzs : 0 < z s := pos_iff_ne_zero.mpr fun h ↦ by simp [h] at hs
            have hDs : 0 < D.mulVec (stableResid D q) s :=
              pos_iff_ne_zero.mpr fun h ↦ by simp [h] at hs
            have hexr : ∃ r : Q, 0 < D s r * stableResid D q r := by
              by_contra hall
              push Not at hall
              have h0 : D.mulVec (stableResid D q) s = 0 :=
                Finset.sum_eq_zero fun r _ ↦ le_antisymm (hall r) zero_le
              exact absurd hDs (by simp [h0])
            obtain ⟨r, hr⟩ := hexr
            have hdsr : 0 < D s r := pos_iff_ne_zero.mpr fun h ↦ by simp [h] at hr
            have hres : 0 < stableResid D q r := pos_iff_ne_zero.mpr fun h ↦ by simp [h] at hr
            have hdrq : 0 < D r q := by
              simp only [stableResid] at hres
              split_ifs at hres with hrq
              · subst hrq; exact h_all_stab r hqp
              · exact hres
            have hdrp : 0 < D r p := isIdempotentNatInf_trans hD_idem hdrq hqp
            by_cases hsr : s = r
            · subst hsr
              refine ⟨q, hqp, ?_⟩
              exact lt_of_lt_of_le (enat_mul_pos hzs hres)
                (enat_single_le_sum (fun j ↦ z j * stableResid D q j) (Finset.mem_univ s))
            · refine ⟨r, hdrp, ?_⟩
              have hres_r : stableResid D r s = D s r := by simp [stableResid, hsr]
              have hterm : 0 < z s * stableResid D r s := by
                rw [hres_r]; exact enat_mul_pos hzs hdsr
              exact lt_of_lt_of_le hterm
                (enat_single_le_sum (fun j ↦ z j * stableResid D r j) (Finset.mem_univ s))
        have hstep1 : ∀ (z : Q → ENat), (∀ q, z q ≠ ⊤) →
            ((∀ i ≥ 1, dotProduct z ((D ^ i).mulVec (Pi.single p 1)) =
                dotProduct z ((D ^ (i + 1)).mulVec (Pi.single p 1))) ↔
              ¬ ∃ q, 0 < D q p ∧ 0 < dotProduct z (D.mulVec (stableResid D q))) ∧
            ((∀ i ≥ 1, dotProduct z ((D ^ i).mulVec (Pi.single p 1)) <
                dotProduct z ((D ^ (i + 1)).mulVec (Pi.single p 1))) ↔
              ∃ q, 0 < D q p ∧ 0 < dotProduct z (D.mulVec (stableResid D q))) := by
          intro z hz_fin
          have hdiff : ∀ i ≥ 1,
              dotProduct z ((D ^ (i + 1)).mulVec (Pi.single p 1)) =
                dotProduct z ((D ^ i).mulVec (Pi.single p 1)) +
                  ∑ q : Q, D q p * dotProduct z ((D ^ (i - 1)).mulVec (stableResid D q)) := by
            intro i hi
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
            rw [Nat.add_sub_cancel, mulVec_single_decomp D p (m + 1) z,
              mulVec_single_decomp D p m z, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases hqp : D q p = 0
            · simp [hqp]
            · have hqstab := h_all_stab q (pos_iff_ne_zero.mpr hqp)
              rw [dotProduct_pow_succ_single_stable z hD_fin hqstab m, mul_add]
          have hsum_pos_iff : ∀ i ≥ 1,
              (0 < ∑ q : Q, D q p * dotProduct z ((D ^ (i - 1)).mulVec (stableResid D q))) ↔
                (∃ q, 0 < D q p ∧ 0 < dotProduct z (D.mulVec (stableResid D q))) := by
            intro i hi
            have hex_iff : (0 < ∑ q : Q,
                D q p * dotProduct z ((D ^ (i - 1)).mulVec (stableResid D q))) ↔
                ∃ q, 0 < D q p ∧
                  0 < dotProduct z ((D ^ (i - 1)).mulVec (stableResid D q)) := by
              constructor
              · intro hpos
                by_contra hall
                push Not at hall
                have h0 : (∑ q : Q,
                    D q p * dotProduct z ((D ^ (i - 1)).mulVec (stableResid D q))) = 0 := by
                  refine Finset.sum_eq_zero fun q _ ↦ ?_
                  by_cases hqp : D q p = 0
                  · simp [hqp]
                  · have hle := hall q (pos_iff_ne_zero.mpr hqp)
                    have hq0 : dotProduct z ((D ^ (i - 1)).mulVec (stableResid D q)) = 0 :=
                      le_antisymm hle zero_le
                    simp [hq0]
                exact absurd hpos (by simp [h0])
              · rintro ⟨q, hqp, hqpos⟩
                exact lt_of_lt_of_le (enat_mul_pos hqp hqpos)
                  (enat_single_le_sum
                    (fun r ↦ D r p * dotProduct z ((D ^ (i - 1)).mulVec (stableResid D r)))
                    (Finset.mem_univ q))
            rw [hex_iff]
            rcases eq_or_lt_of_le hi with rfl | hgt
            · simp only [Nat.sub_self, pow_zero, Matrix.one_mulVec]
              exact h_equiv_cond z
            · have him1 : 1 ≤ i - 1 := by omega
              refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
              exact equivBoolInf_pos_iff (isIdempotentNatInf_pow_equiv hD_idem him1)
                z (stableResid D q)
          have hfin_i : ∀ i, dotProduct z ((D ^ i).mulVec (Pi.single p 1)) ≠ ⊤ := fun i ↦
            dotProduct_fin hz_fin (mulVec_fin (mat_pow_fin hD_fin i) (fun q ↦ by
              by_cases h : q = p <;> simp [h]))
          constructor
          · constructor
            · intro hall hex
              have hpos := (hsum_pos_iff 1 le_rfl).mpr hex
              have hlt := enat_lt_add_right (hfin_i 1) hpos
              rw [← hdiff 1 le_rfl] at hlt
              exact absurd (hall 1 le_rfl) (ne_of_lt hlt)
            · intro hno i hi
              have h0 : (∑ q : Q,
                  D q p * dotProduct z ((D ^ (i - 1)).mulVec (stableResid D q))) = 0 := by
                by_contra hne
                exact hno ((hsum_pos_iff i hi).mp (pos_iff_ne_zero.mpr hne))
              rw [hdiff i hi, h0, add_zero]
          · constructor
            · intro hall
              have hlt := hall 1 le_rfl
              rw [hdiff 1 le_rfl] at hlt
              have hpos : 0 < ∑ q : Q,
                  D q p * dotProduct z ((D ^ (1 - 1)).mulVec (stableResid D q)) := by
                by_contra hnot
                have h0 : (∑ q : Q,
                    D q p * dotProduct z ((D ^ (1 - 1)).mulVec (stableResid D q))) = 0 :=
                  le_antisymm (not_lt.mp hnot) zero_le
                rw [h0, add_zero] at hlt
                exact lt_irrefl _ hlt
              exact (hsum_pos_iff 1 le_rfl).mp hpos
            · intro hex i hi
              rw [hdiff i hi]
              exact enat_lt_add_right (hfin_i i) ((hsum_pos_iff i hi).mpr hex)
        have hs1 := hstep1 x hx_fin
        refine ⟨?_, ?_⟩
        · by_cases hex : ∃ q, 0 < D q p ∧ 0 < dotProduct x (D.mulVec (stableResid D q))
          · exact Or.inr (hs1.2.mpr hex)
          · exact Or.inl (hs1.1.mpr hex)
        · intro x' hx'_fin hxx'
          rw [hs1.2, (hstep1 x' hx'_fin).2]
          refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
          exact equivBoolInf_pos_iff_full hxx' (equivBoolInfMat_refl D) (fun _ ↦ rfl)
      · have hk2 : 2 ≤ k := by omega
        have hsb_k : stateBound D p = k := hsb.trans hrank
        rw [hsb_k]
        have hpred_bound : ∀ q : Q, 0 < D q p → stateBound D q < k := by
          intro q hqp
          by_cases hqs : 0 < D q q
          · simp only [stateBound, hqs, ↓reduceIte]; omega
          · have hq0 : D q q = 0 := le_antisymm (not_lt.mp hqs) zero_le
            simp only [stateBound, hqs, ↓reduceIte]
            rw [← hrank]
            exact nonStableRank_lt_of_pos hD_idem hp0 hq0 hqp
        have hpred_dich : ∀ (z : Q → ENat), (∀ q, z q ≠ ⊤) → ∀ q : Q, 0 < D q p →
            (∀ j ≥ stateBound D q,
                dotProduct z ((D ^ j).mulVec (Pi.single q 1)) =
                  dotProduct z ((D ^ (j + 1)).mulVec (Pi.single q 1))) ∨
            (∀ j ≥ stateBound D q,
                dotProduct z ((D ^ j).mulVec (Pi.single q 1)) <
                  dotProduct z ((D ^ (j + 1)).mulVec (Pi.single q 1))) := by
          intro z hz_fin q hqp
          by_cases hqs : 0 < D q q
          · have hsbq : stateBound D q = 1 := by simp [stateBound, hqs]
            rw [hsbq]
            have hsc := hstable_case q hqs z hz_fin
            by_cases h0 : dotProduct z (D.mulVec (stableResid D q)) = 0
            · exact Or.inl (hsc.1.mpr h0)
            · exact Or.inr (hsc.2.mpr (pos_iff_ne_zero.mpr h0))
          · have hq0 : D q q = 0 := le_antisymm (not_lt.mp hqs) zero_le
            have hlt_rank : nonStableRank D q < k :=
              hrank ▸ nonStableRank_lt_of_pos hD_idem hp0 hq0 hqp
            exact (ih (nonStableRank D q) hlt_rank q rfl z hz_fin).1
        have hstep_ge2 : ∀ (z : Q → ENat), (∀ q, z q ≠ ⊤) →
            ((∀ i ≥ k, dotProduct z ((D ^ i).mulVec (Pi.single p 1)) =
                dotProduct z ((D ^ (i + 1)).mulVec (Pi.single p 1))) ↔
              ∀ q : Q, 0 < D q p → ∀ j ≥ stateBound D q,
                dotProduct z ((D ^ j).mulVec (Pi.single q 1)) =
                  dotProduct z ((D ^ (j + 1)).mulVec (Pi.single q 1))) ∧
            ((∀ i ≥ k, dotProduct z ((D ^ i).mulVec (Pi.single p 1)) <
                dotProduct z ((D ^ (i + 1)).mulVec (Pi.single p 1))) ↔
              ∃ q : Q, 0 < D q p ∧ ∀ j ≥ stateBound D q,
                dotProduct z ((D ^ j).mulVec (Pi.single q 1)) <
                  dotProduct z ((D ^ (j + 1)).mulVec (Pi.single q 1))) := by
          intro z hz_fin
          have h_if_all_eq : (∀ q : Q, 0 < D q p → ∀ j ≥ stateBound D q,
              dotProduct z ((D ^ j).mulVec (Pi.single q 1)) =
                dotProduct z ((D ^ (j + 1)).mulVec (Pi.single q 1))) →
              ∀ i ≥ k, dotProduct z ((D ^ i).mulVec (Pi.single p 1)) =
                dotProduct z ((D ^ (i + 1)).mulVec (Pi.single p 1)) := by
            intro hall i hi
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
            rw [mulVec_single_decomp D p (m + 1) z, mulVec_single_decomp D p m z]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases hqp : D q p = 0
            · simp [hqp]
            · have hpos := pos_iff_ne_zero.mpr hqp
              have hbq := hpred_bound q hpos
              rw [hall q hpos m (by omega)]
          have h_if_ex_lt : (∃ q : Q, 0 < D q p ∧ ∀ j ≥ stateBound D q,
              dotProduct z ((D ^ j).mulVec (Pi.single q 1)) <
                dotProduct z ((D ^ (j + 1)).mulVec (Pi.single q 1))) →
              ∀ i ≥ k, dotProduct z ((D ^ i).mulVec (Pi.single p 1)) <
                dotProduct z ((D ^ (i + 1)).mulVec (Pi.single p 1)) := by
            rintro ⟨q₀, hq₀p, hq₀lt⟩ i hi
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
            rw [mulVec_single_decomp D p (m + 1) z, mulVec_single_decomp D p m z]
            refine enat_sum_lt_sum_of_lt ?_ ?_ ?_
            · intro q _
              exact enat_mul_ne_top (hD_fin q p)
                (dotProduct_fin hz_fin (mulVec_fin (mat_pow_fin hD_fin m) (fun r ↦ by
                  by_cases h : r = q <;> simp [h])))
            · intro q _
              by_cases hqp : D q p = 0
              · simp [hqp]
              · have hpos := pos_iff_ne_zero.mpr hqp
                have hbq := hpred_bound q hpos
                rcases hpred_dich z hz_fin q hpos with heq | hlt
                · rw [heq m (by omega)]
                · exact mul_le_mul_right (le_of_lt (hlt m (by omega))) (D q p)
            · refine ⟨q₀, Finset.mem_univ q₀, ?_⟩
              have hbq₀ := hpred_bound q₀ hq₀p
              exact enat_mul_lt_mul_left hq₀p (hD_fin q₀ p) (hq₀lt m (by omega))
          constructor
          · constructor
            · intro hall_eq q hqp
              rcases hpred_dich z hz_fin q hqp with heq | hlt
              · exact heq
              · exfalso
                have hstrict := h_if_ex_lt ⟨q, hqp, hlt⟩ k le_rfl
                exact absurd (hall_eq k le_rfl) (ne_of_lt hstrict)
            · exact h_if_all_eq
          · constructor
            · intro hall_lt
              by_contra hno
              push Not at hno
              have hall_q : ∀ q : Q, 0 < D q p → ∀ j ≥ stateBound D q,
                  dotProduct z ((D ^ j).mulVec (Pi.single q 1)) =
                    dotProduct z ((D ^ (j + 1)).mulVec (Pi.single q 1)) := by
                intro q hqp
                rcases hpred_dich z hz_fin q hqp with heq | hlt
                · exact heq
                · obtain ⟨j, hj, hnotlt⟩ := hno q hqp
                  exact absurd (hlt j hj) (not_lt.mpr hnotlt)
              exact absurd (h_if_all_eq hall_q k le_rfl) (ne_of_lt (hall_lt k le_rfl))
            · exact h_if_ex_lt
        have hs2 := hstep_ge2 x hx_fin
        refine ⟨?_, ?_⟩
        · by_cases hex : ∃ q : Q, 0 < D q p ∧ ∀ j ≥ stateBound D q,
              dotProduct x ((D ^ j).mulVec (Pi.single q 1)) <
                dotProduct x ((D ^ (j + 1)).mulVec (Pi.single q 1))
          · exact Or.inr (hs2.2.mpr hex)
          · apply Or.inl
            apply hs2.1.mpr
            intro q hqp
            rcases hpred_dich x hx_fin q hqp with heq | hlt
            · exact heq
            · exact absurd ⟨q, hqp, hlt⟩ hex
        · intro x' hx'_fin hxx'
          rw [hs2.2, (hstep_ge2 x' hx'_fin).2]
          refine exists_congr fun q ↦ and_congr_right fun hqp ↦ ?_
          by_cases hqs : 0 < D q q
          · have hsbq : stateBound D q = 1 := by simp [stateBound, hqs]
            rw [hsbq, (hstable_case q hqs x hx_fin).2, (hstable_case q hqs x' hx'_fin).2]
            exact equivBoolInf_pos_iff_full hxx' (equivBoolInfMat_refl D) (fun _ ↦ rfl)
          · have hq0 : D q q = 0 := le_antisymm (not_lt.mp hqs) zero_le
            have hlt_rank : nonStableRank D q < k :=
              hrank ▸ nonStableRank_lt_of_pos hD_idem hp0 hq0 hqp
            exact (ih (nonStableRank D q) hlt_rank q rfl x hx_fin).2 x' hx'_fin hxx'

private theorem bilinear_decomp_basis (D : Matrix Q Q ENat) (x y : Q → ENat) (i : ℕ) :
    dotProduct x ((D ^ i).mulVec y) =
      ∑ q : Q, y q * dotProduct x ((D ^ i).mulVec (Pi.single q 1)) := by
  have hy : y = ∑ q : Q, y q • Pi.single q (1 : ENat) := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · simp
    · intro q _ hqr; simp [Pi.single_eq_of_ne hqr.symm]
    · simp
  conv_lhs => rw [hy]
  rw [Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Exact characterization of strict growth for `xᵀ Dⁱ y` (`i ≥ |Q|`) used for both
`lemma:nat-idempotent` and `remark:pluslemma2`. -/
private theorem nat_idempotent_dichotomy_aux {D : Matrix Q Q ENat} {x : Q → ENat}
    (hD_fin : ∀ p q, D p q ≠ ⊤) (hD_idem : IsIdempotentNatInf D)
    (hx_fin : ∀ q, x q ≠ ⊤) (y : Q → ENat) :
    ((∀ i ≥ Fintype.card Q,
        dotProduct x ((D ^ i).mulVec y) = dotProduct x ((D ^ (i + 1)).mulVec y)) ∨
     (∀ i ≥ Fintype.card Q,
        dotProduct x ((D ^ i).mulVec y) < dotProduct x ((D ^ (i + 1)).mulVec y))) ∧
    ((∀ i ≥ Fintype.card Q,
        dotProduct x ((D ^ i).mulVec y) < dotProduct x ((D ^ (i + 1)).mulVec y)) ↔
      (¬ ∃ q : Q, y q = ⊤ ∧ 0 < dotProduct x (D.mulVec (Pi.single q 1))) ∧
      (∃ q : Q, 0 < y q ∧ ∀ j ≥ stateBound D q,
        dotProduct x ((D ^ j).mulVec (Pi.single q 1)) <
          dotProduct x ((D ^ (j + 1)).mulVec (Pi.single q 1)))) := by
  by_cases hQ : IsEmpty Q
  · have hzero : ∀ i, dotProduct x ((D ^ i).mulVec y) = 0 := fun i ↦ by
      simp [dotProduct]
    refine ⟨Or.inl fun i _ ↦ by rw [hzero, hzero], ?_⟩
    constructor
    · intro hlt
      exfalso
      have h0 := hlt (Fintype.card Q) le_rfl
      rw [hzero, hzero] at h0
      exact lt_irrefl _ h0
    · rintro ⟨_, q, _⟩
      exact hQ.elim q
  · have hQpos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hQ)
    by_cases htop : ∃ q : Q, y q = ⊤ ∧ 0 < dotProduct x (D.mulVec (Pi.single q 1))
    · obtain ⟨q₀, hyq₀, hpos⟩ := htop
      have hall_top : ∀ i ≥ 1, dotProduct x ((D ^ i).mulVec y) = ⊤ := by
        intro i hi
        have hpos_i : 0 < dotProduct x ((D ^ i).mulVec (Pi.single q₀ 1)) :=
          (equivBoolInf_pos_iff (isIdempotentNatInf_pow_equiv hD_idem hi) x _).mpr hpos
        rw [bilinear_decomp_basis]
        have hterm : y q₀ * dotProduct x ((D ^ i).mulVec (Pi.single q₀ 1)) = ⊤ := by
          rw [hyq₀, ENat.top_mul (ne_of_gt hpos_i)]
        have hle : ⊤ ≤ ∑ q : Q, y q * dotProduct x ((D ^ i).mulVec (Pi.single q 1)) := by
          rw [← hterm]
          exact enat_single_le_sum
            (fun q ↦ y q * dotProduct x ((D ^ i).mulVec (Pi.single q 1))) (Finset.mem_univ q₀)
        exact top_unique hle
      have heq : ∀ i ≥ Fintype.card Q,
          dotProduct x ((D ^ i).mulVec y) = dotProduct x ((D ^ (i + 1)).mulVec y) := fun i hi ↦ by
        rw [hall_top i (le_trans hQpos hi), hall_top (i + 1) (by omega)]
      refine ⟨Or.inl heq, ?_⟩
      constructor
      · intro hlt
        exact absurd (heq (Fintype.card Q) le_rfl) (ne_of_lt (hlt (Fintype.card Q) le_rfl))
      · rintro ⟨hno, _⟩
        exact absurd ⟨q₀, hyq₀, hpos⟩ hno
    · have hterm_fin : ∀ (i : ℕ), 1 ≤ i → ∀ q : Q,
          y q * dotProduct x ((D ^ i).mulVec (Pi.single q 1)) ≠ ⊤ := by
        intro i hi q
        by_cases hyq : y q = ⊤
        · have h0 : dotProduct x (D.mulVec (Pi.single q 1)) = 0 := by
            by_contra hne
            exact htop ⟨q, hyq, pos_iff_ne_zero.mpr hne⟩
          have h0i : dotProduct x ((D ^ i).mulVec (Pi.single q 1)) = 0 := by
            by_contra hne
            have hp := (equivBoolInf_pos_iff (isIdempotentNatInf_pow_equiv hD_idem hi) x _).mp
              (pos_iff_ne_zero.mpr hne)
            rw [h0] at hp
            exact lt_irrefl _ hp
          rw [h0i, mul_zero]
          exact ENat.zero_ne_top
        · exact enat_mul_ne_top hyq
            (dotProduct_fin hx_fin (mulVec_fin (mat_pow_fin hD_fin i) (fun r ↦ by
              by_cases h : r = q <;> simp [h])))
      have hterm_le : ∀ (i : ℕ), Fintype.card Q ≤ i → ∀ q : Q,
          y q * dotProduct x ((D ^ i).mulVec (Pi.single q 1)) ≤
            y q * dotProduct x ((D ^ (i + 1)).mulVec (Pi.single q 1)) := by
        intro i hi q
        have hbq := stateBound_le_card D q
        rcases (nat_idempotent_basis_dichotomy hD_fin hD_idem q x hx_fin).1 with heq | hlt
        · rw [heq i (le_trans hbq hi)]
        · exact mul_le_mul_right (le_of_lt (hlt i (le_trans hbq hi))) (y q)
      by_cases hex : ∃ q : Q, 0 < y q ∧ ∀ j ≥ stateBound D q,
          dotProduct x ((D ^ j).mulVec (Pi.single q 1)) <
            dotProduct x ((D ^ (j + 1)).mulVec (Pi.single q 1))
      · obtain ⟨q₀, hyq₀, hq₀lt⟩ := hex
        have hyq₀_fin : y q₀ ≠ ⊤ := by
          intro hyt
          have hbq₀ := stateBound_le_card D q₀
          have hlt := hq₀lt (Fintype.card Q) hbq₀
          have hpos_succ : 0 < dotProduct x ((D ^ (Fintype.card Q + 1)).mulVec (Pi.single q₀ 1)) :=
            lt_of_le_of_lt zero_le hlt
          have hpos1 : 0 < dotProduct x (D.mulVec (Pi.single q₀ 1)) :=
            (equivBoolInf_pos_iff (isIdempotentNatInf_pow_equiv hD_idem (by omega)) x _).mp
              hpos_succ
          exact htop ⟨q₀, hyt, hpos1⟩
        have hstrict : ∀ i ≥ Fintype.card Q,
            dotProduct x ((D ^ i).mulVec y) < dotProduct x ((D ^ (i + 1)).mulVec y) := by
          intro i hi
          rw [bilinear_decomp_basis, bilinear_decomp_basis]
          refine enat_sum_lt_sum_of_lt (fun q _ ↦ hterm_fin i (le_trans hQpos hi) q)
            (fun q _ ↦ hterm_le i hi q) ⟨q₀, Finset.mem_univ q₀, ?_⟩
          exact enat_mul_lt_mul_left hyq₀ hyq₀_fin
            (hq₀lt i (le_trans (stateBound_le_card D q₀) hi))
        exact ⟨Or.inr hstrict, ⟨fun _ ↦ ⟨htop, q₀, hyq₀, hq₀lt⟩, fun _ ↦ hstrict⟩⟩
      · have heq : ∀ i ≥ Fintype.card Q,
            dotProduct x ((D ^ i).mulVec y) = dotProduct x ((D ^ (i + 1)).mulVec y) := by
          intro i hi
          rw [bilinear_decomp_basis, bilinear_decomp_basis]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hyq : y q = 0
          · simp [hyq]
          · have hypos := pos_iff_ne_zero.mpr hyq
            rcases (nat_idempotent_basis_dichotomy hD_fin hD_idem q x hx_fin).1 with hqe | hql
            · rw [hqe i (le_trans (stateBound_le_card D q) hi)]
            · exact absurd ⟨q, hypos, hql⟩ hex
        refine ⟨Or.inl heq, ?_⟩
        constructor
        · intro hlt
          exact absurd (heq (Fintype.card Q) le_rfl) (ne_of_lt (hlt (Fintype.card Q) le_rfl))
        · rintro ⟨_, h⟩
          exact absurd h hex

/-- **Lemma 3.3 (`lemma:nat-idempotent`)**: For every `𝔹_∞`-idempotent finite matrix
`D ∈ ℕ_{+,×}^{Q × Q}`, finite vector `x ∈ ℕ_{+,×}^Q`, and arbitrary vector `y ∈ ℕ_{+,×}^Q`,
either `xᵀ Dⁱ y = xᵀ Dⁱ⁺¹ y` for every `i ≥ |Q|`, or `xᵀ Dⁱ y < xᵀ Dⁱ⁺¹ y` for every `i ≥ |Q|`. -/
theorem nat_idempotent_dichotomy {D : Matrix Q Q ENat} {x : Q → ENat}
    (hD_fin : ∀ p q, D p q ≠ ⊤) (hD_idem : IsIdempotentNatInf D)
    (hx_fin : ∀ q, x q ≠ ⊤) (y : Q → ENat) :
    (∀ i ≥ Fintype.card Q,
        dotProduct x ((D ^ i).mulVec y) = dotProduct x ((D ^ (i + 1)).mulVec y)) ∨
    (∀ i ≥ Fintype.card Q,
        dotProduct x ((D ^ i).mulVec y) < dotProduct x ((D ^ (i + 1)).mulVec y)) :=
  (nat_idempotent_dichotomy_aux hD_fin hD_idem hx_fin y).1

/-- **Remark 3.4 (`remark:pluslemma2`)**: Replacing `x` by a `𝔹_∞`-equivalent finite `x'` and `y`
by a `𝔹_∞`-equivalent `y'` preserves which branch of `nat_idempotent_dichotomy` holds. -/
theorem nat_idempotent_dichotomy_invariance {D : Matrix Q Q ENat} {x x' y y' : Q → ENat}
    (hD_fin : ∀ p q, D p q ≠ ⊤) (hD_idem : IsIdempotentNatInf D)
    (hx_fin : ∀ q, x q ≠ ⊤) (hx'_fin : ∀ q, x' q ≠ ⊤)
    (hxx' : EquivBoolInfVec x x') (hyy' : EquivBoolInfVec y y') :
    (∀ i ≥ Fintype.card Q,
        dotProduct x ((D ^ i).mulVec y) < dotProduct x ((D ^ (i + 1)).mulVec y)) ↔
    (∀ i ≥ Fintype.card Q,
        dotProduct x' ((D ^ i).mulVec y') < dotProduct x' ((D ^ (i + 1)).mulVec y')) := by
  rw [(nat_idempotent_dichotomy_aux hD_fin hD_idem hx_fin y).2,
    (nat_idempotent_dichotomy_aux hD_fin hD_idem hx'_fin y').2]
  have hy_top : ∀ q, y q = ⊤ ↔ y' q = ⊤ := fun q ↦ by
    rw [← natInfToBoolInf_eq_top_iff, ← natInfToBoolInf_eq_top_iff, hyy' q]
  have hy_pos : ∀ q, 0 < y q ↔ 0 < y' q := fun q ↦ by
    rw [← natInfToBoolInf_pos_iff, ← natInfToBoolInf_pos_iff, hyy' q]
  refine and_congr ?_ ?_
  · refine not_congr (exists_congr fun q ↦ and_congr (hy_top q) ?_)
    exact equivBoolInf_pos_iff_full hxx' (equivBoolInfMat_refl D) (fun _ ↦ rfl)
  · refine exists_congr fun q ↦ and_congr (hy_pos q) ?_
    exact (nat_idempotent_basis_dichotomy hD_fin hD_idem q x hx_fin).2 x' hx'_fin hxx'

end IdempotentDichotomy

/-! ### Section 3: Normalization of `∞` and Theorem 3.1 (`theorem:pumping_refined`) -/

section PumpingNatInf

variable {α : Type*}

/-- Remove `∞` from initial and transition weights, leaving `∞` only in `final`. -/
private noncomputable def finPartAuto {n : ℕ} (A : WeightedAutomaton (Fin n) α ENat) :
    WeightedAutomaton (Fin n) α ENat where
  trans a p q := by classical exact if A.trans a p q = ⊤ then 0 else A.trans a p q
  init q := by classical exact if A.init q = ⊤ then 0 else A.init q
  final q := A.final q

/-- Companion automaton outputting `∞` iff `A` has an accepting run of weight `∞`, else `0`,
with all initial and transition weights in `{0, 1}`. -/
private noncomputable def infPartAuto {n : ℕ} (A : WeightedAutomaton (Fin n) α ENat) :
    WeightedAutomaton (Fin n × Bool) α ENat where
  trans a s t := by
    classical
    exact match s.2, t.2 with
      | false, false => if A.trans a s.1 t.1 ≠ 0 ∧ A.trans a s.1 t.1 ≠ ⊤ then 1 else 0
      | false, true => if A.trans a s.1 t.1 = ⊤ then 1 else 0
      | true, false => 0
      | true, true => if A.trans a s.1 t.1 ≠ 0 then 1 else 0
  init s := by
    classical
    exact match s.2 with
      | false => if A.init s.1 ≠ 0 ∧ A.init s.1 ≠ ⊤ then 1 else 0
      | true => if A.init s.1 = ⊤ then 1 else 0
  final s := by
    classical
    exact match s.2 with
      | false => if A.final s.1 = ⊤ then ⊤ else 0
      | true => if A.final s.1 ≠ 0 then ⊤ else 0

private theorem enat_prod_eq_top_iff {ι : Type*} {s : Finset ι} {f : ι → ENat}
    (hne : ∀ i ∈ s, f i ≠ 0) :
    ∏ i ∈ s, f i = ⊤ ↔ ∃ i ∈ s, f i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : f a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))
    constructor
    · intro htop
      by_cases hat : f a = ⊤
      · exact ⟨a, Finset.mem_insert_self a s, hat⟩
      · by_cases hst : ∏ i ∈ s, f i = ⊤
        · obtain ⟨i, hi, hit⟩ := (ih (fun j hj ↦ hne j (Finset.mem_insert_of_mem hj))).mp hst
          exact ⟨i, Finset.mem_insert_of_mem hi, hit⟩
        · exact absurd htop (enat_mul_ne_top hat hst)
    · rintro ⟨i, hi, hit⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [hit, ENat.top_mul hs0]
      · have hst : ∏ j ∈ s, f j = ⊤ :=
          (ih (fun j hj ↦ hne j (Finset.mem_insert_of_mem hj))).mpr ⟨i, his, hit⟩
        rw [hst, ENat.mul_top ha0]

/-- **Section 3 (∞-normalization)**: Every weighted automaton over `ℕ_{+,×}` is equivalent to one
whose initial and transition weights are all finite (`≠ ⊤`), confining `∞` to the final vector. -/
theorem exists_finite_init_trans_natInf {n : ℕ}
    (A : WeightedAutomaton (Fin n) α ENat) :
    ∃ (m : ℕ) (B : WeightedAutomaton (Fin m) α ENat),
      (∀ q, B.init q ≠ ⊤) ∧ (∀ a p q, B.trans a p q ≠ ⊤) ∧ ∀ w, B.eval w = A.eval w := by
  classical
  let C := (finPartAuto A).sum (infPartAuto A)
  let e := Fintype.equivFin (Fin n ⊕ Fin n × Bool)
  refine ⟨Fintype.card (Fin n ⊕ Fin n × Bool), C.reindex e, ?_, ?_, ?_⟩
  · intro q
    rw [WeightedAutomaton.reindex_init]
    cases h : e.symm q with
    | inl p =>
      simp only [C, WeightedAutomaton.sum_init_inl, finPartAuto]
      split_ifs with ht
      · exact ENat.zero_ne_top
      · exact ht
    | inr s =>
      simp only [C, WeightedAutomaton.sum_init_inr, infPartAuto]
      cases s.2 <;> dsimp only <;> split_ifs <;> simp
  · intro a p q
    rw [WeightedAutomaton.reindex_trans]
    cases hp : e.symm p with
    | inl p' =>
      cases hq : e.symm q with
      | inl q' =>
        simp only [C, WeightedAutomaton.sum_trans_inl_inl, finPartAuto]
        split_ifs with ht
        · exact ENat.zero_ne_top
        · exact ht
      | inr s' =>
        simp [C]
    | inr s' =>
      cases hq : e.symm q with
      | inl q' =>
        simp [C]
      | inr t' =>
        simp only [C, WeightedAutomaton.sum_trans_inr_inr, infPartAuto]
        cases s'.2 <;> cases t'.2 <;> dsimp only <;> (try split_ifs) <;> simp
  · intro w
    rw [WeightedAutomaton.eval_reindex]
    simp only [C, WeightedAutomaton.eval_sum]
    by_cases htop : A.eval w = ⊤
    · rw [htop]
      have hex_run : ∃ r ∈ A.acceptingRuns w, A.runWeight w r = ⊤ := by
        by_contra hall
        push Not at hall
        have hnt : A.eval w ≠ ⊤ := by
          rw [WeightedAutomaton.eval_eq_sum_acceptingRuns]
          exact enat_sum_ne_top hall
        exact hnt htop
      obtain ⟨r, hr, hr_top⟩ := hex_run
      have hr_acc := (WeightedAutomaton.mem_acceptingRuns A w r).mp hr
      obtain ⟨hI, hP, hF⟩ := (WeightedAutomaton.isAcceptingRun_iff A w r).mp hr_acc
      have hP' := (WeightedAutomaton.isPath_iff A w r).mp hP
      let seen : Fin (w.length + 1) → Bool := fun i ↦
        decide (A.init (r 0) = ⊤ ∨
          ∃ j : Fin w.length, j.1 < i.1 ∧ A.trans (w.get j) (r j.castSucc) (r j.succ) = ⊤)
      let ρ : Fin (w.length + 1) → Fin n × Bool := fun i ↦ (r i, seen i)
      have hρ_init : (infPartAuto A).init (ρ 0) = 1 := by
        simp only [infPartAuto, ρ, seen, Fin.val_zero, Nat.not_lt_zero, false_and, exists_false,
          or_false]
        by_cases hIt : A.init (r 0) = ⊤
        · simp [hIt]
        · simp [hIt, hI]
      have hρ_step : ∀ j : Fin w.length,
          (infPartAuto A).trans (w.get j) (ρ j.castSucc) (ρ j.succ) = 1 := by
        intro j
        have hstep_ne := hP' j
        by_cases hpre : seen j.castSucc = true
        · have hpost : seen j.succ = true := by
            simp only [seen, decide_eq_true_eq] at hpre ⊢
            rcases hpre with h1 | ⟨j', hj', ht'⟩
            · exact Or.inl h1
            · refine Or.inr ⟨j', ?_, ht'⟩
              simp only [Fin.val_castSucc] at hj'
              simp only [Fin.val_succ]
              omega
          simp only [infPartAuto, ρ, hpre, hpost, hstep_ne, ne_eq, not_false_eq_true, ↓reduceIte]
        · have hpre_f : seen j.castSucc = false := Bool.eq_false_iff.mpr hpre
          have hpre_not : ¬ (A.init (r 0) = ⊤ ∨
              ∃ j' : Fin w.length, j'.1 < j.1 ∧
                A.trans (w.get j') (r j'.castSucc) (r j'.succ) = ⊤) := by
            simpa [seen, Fin.val_castSucc] using hpre_f
          by_cases hjt : A.trans (w.get j) (r j.castSucc) (r j.succ) = ⊤
          · have hpost : seen j.succ = true := by
              simp only [seen, decide_eq_true_eq, Fin.val_succ]
              exact Or.inr ⟨j, Nat.lt_succ_self _, hjt⟩
            simp only [infPartAuto, ρ, hpre_f, hpost, hjt, ↓reduceIte]
          · have hpost : seen j.succ = false := by
              simp only [seen, decide_eq_false_iff_not, Fin.val_succ]
              rintro (h1 | ⟨j', hj', ht'⟩)
              · exact hpre_not (Or.inl h1)
              · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hlt | heq
                · exact hpre_not (Or.inr ⟨j', hlt, ht'⟩)
                · have : j' = j := Fin.ext heq
                  subst this
                  exact hjt ht'
            simp only [infPartAuto, ρ, hpre_f, hpost, hstep_ne, hjt, ne_eq, not_false_eq_true,
              and_self, ↓reduceIte]
      have hρ_final : (infPartAuto A).final (ρ (Fin.last w.length)) = ⊤ := by
        by_cases hlast : seen (Fin.last w.length) = true
        · simp only [infPartAuto, ρ, hlast, hF, ne_eq, not_false_eq_true, ↓reduceIte]
        · have hlast_f : seen (Fin.last w.length) = false := Bool.eq_false_iff.mpr hlast
          have hnot_pre : ¬ (A.init (r 0) = ⊤ ∨
              ∃ j : Fin w.length, j.1 < w.length ∧
                A.trans (w.get j) (r j.castSucc) (r j.succ) = ⊤) := by
            simpa [seen, Fin.val_last] using hlast_f
          have hIt : A.init (r 0) ≠ ⊤ := fun h ↦ hnot_pre (Or.inl h)
          have hPt : ∀ j : Fin w.length, A.trans (w.get j) (r j.castSucc) (r j.succ) ≠ ⊤ :=
            fun j h ↦ hnot_pre (Or.inr ⟨j, j.2, h⟩)
          have hFt : A.final (r (Fin.last w.length)) = ⊤ := by
            by_contra hFn
            rw [WeightedAutomaton.runWeight_eq_mul, WeightedAutomaton.pathWeight_eq_prod] at hr_top
            have hprod_fin :
                (∏ j : Fin w.length, A.trans (w.get j) (r j.castSucc) (r j.succ)) ≠ ⊤ := by
              intro hpt
              obtain ⟨j, _, hjt⟩ := (enat_prod_eq_top_iff (fun j _ ↦ hP' j)).mp hpt
              exact hPt j hjt
            exact enat_mul_ne_top (enat_mul_ne_top hIt hprod_fin) hFn hr_top
          simp only [infPartAuto, ρ, hlast_f, hFt, ↓reduceIte]
      have hρ_acc : ρ ∈ (infPartAuto A).acceptingRuns w := by
        rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
          WeightedAutomaton.isPath_iff]
        refine ⟨by rw [hρ_init]; exact one_ne_zero, fun j ↦ by rw [hρ_step j]; exact one_ne_zero,
          by rw [hρ_final]; exact ENat.top_ne_zero⟩
      have hρ_wt : (infPartAuto A).runWeight w ρ = ⊤ := by
        rw [WeightedAutomaton.runWeight_eq_mul, WeightedAutomaton.pathWeight_eq_prod,
          hρ_init, hρ_final, Finset.prod_eq_one (fun j _ ↦ hρ_step j)]
        simp
      have hinf_top : (infPartAuto A).eval w = ⊤ := by
        rw [WeightedAutomaton.eval_eq_sum_acceptingRuns]
        refine top_unique ?_
        rw [← hρ_wt]
        exact enat_single_le_sum ((infPartAuto A).runWeight w) hρ_acc
      rw [hinf_top, add_top]
    · have hno_top_run : ∀ r ∈ A.acceptingRuns w,
          A.init (r 0) ≠ ⊤ ∧
          (∀ j : Fin w.length, A.trans (w.get j) (r j.castSucc) (r j.succ) ≠ ⊤) ∧
          A.final (r (Fin.last w.length)) ≠ ⊤ := by
        intro r hr
        have hwt_nt : A.runWeight w r ≠ ⊤ := by
          intro hrt
          apply htop
          rw [WeightedAutomaton.eval_eq_sum_acceptingRuns]
          exact top_unique (hrt ▸ enat_single_le_sum (A.runWeight w) hr)
        have hr_acc := (WeightedAutomaton.mem_acceptingRuns A w r).mp hr
        obtain ⟨hI, hP, hF⟩ := (WeightedAutomaton.isAcceptingRun_iff A w r).mp hr_acc
        have hP' := (WeightedAutomaton.isPath_iff A w r).mp hP
        have hprod_ne : (∏ j : Fin w.length, A.trans (w.get j) (r j.castSucc) (r j.succ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hP' j)
        rw [WeightedAutomaton.runWeight_eq_mul, WeightedAutomaton.pathWeight_eq_prod] at hwt_nt
        refine ⟨?_, ?_, ?_⟩
        · intro hIt
          apply hwt_nt
          rw [hIt, ENat.top_mul hprod_ne, ENat.top_mul hF]
        · intro j hjt
          apply hwt_nt
          have hpt : (∏ k : Fin w.length, A.trans (w.get k) (r k.castSucc) (r k.succ)) = ⊤ :=
            (enat_prod_eq_top_iff (fun k _ ↦ hP' k)).mpr ⟨j, Finset.mem_univ j, hjt⟩
          rw [hpt, ENat.mul_top hI, ENat.top_mul hF]
        · intro hFt
          apply hwt_nt
          rw [hFt, ENat.mul_top (mul_ne_zero hI hprod_ne)]
      have hinf_zero : (infPartAuto A).eval w = 0 := by
        rw [WeightedAutomaton.eval_eq_sum_acceptingRuns]
        refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
        exfalso
        have hρ_acc := (WeightedAutomaton.mem_acceptingRuns _ w ρ).mp hρ
        obtain ⟨hI, hP, hF⟩ := (WeightedAutomaton.isAcceptingRun_iff _ w ρ).mp hρ_acc
        have hP' := (WeightedAutomaton.isPath_iff _ w ρ).mp hP
        let r : Fin (w.length + 1) → Fin n := fun i ↦ (ρ i).1
        have hr_acc : r ∈ A.acceptingRuns w := by
          rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
            WeightedAutomaton.isPath_iff]
          refine ⟨?_, ?_, ?_⟩
          · simp only [infPartAuto] at hI
            cases h0 : (ρ 0).2 with
            | false =>
              rw [h0] at hI
              simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hI
              exact hI.1.1
            | true =>
              rw [h0] at hI
              simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hI
              rw [hI.1]; exact ENat.top_ne_zero
          · intro j
            have hj := hP' j
            simp only [infPartAuto] at hj
            cases h1 : (ρ j.castSucc).2 <;> cases h2 : (ρ j.succ).2 <;> rw [h1, h2] at hj
            · simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hj; exact hj.1.1
            · simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
              rw [hj.1]; exact ENat.top_ne_zero
            · exact absurd rfl hj
            · simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hj; exact hj.1
          · simp only [infPartAuto] at hF
            cases hl : (ρ (Fin.last w.length)).2 with
            | false =>
              rw [hl] at hF
              simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hF
              rw [hF.1]; exact ENat.top_ne_zero
            | true =>
              rw [hl] at hF
              simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hF
              exact hF.1
        obtain ⟨hI_nt, hP_nt, hF_nt⟩ := hno_top_run r hr_acc
        have hfalse_all : ∀ i : Fin (w.length + 1), (ρ i).2 = false := by
          intro i
          obtain ⟨t, ht⟩ := i
          induction t with
          | zero =>
            cases h0 : (ρ ⟨0, ht⟩).2 with
            | false => rfl
            | true =>
              have h0' : (ρ 0).2 = true := h0
              simp only [infPartAuto, h0', ne_eq, ite_eq_right_iff, Classical.not_imp] at hI
              exact absurd hI.1 hI_nt
          | succ t ih =>
            have hprev : (ρ ⟨t, by omega⟩).2 = false := ih (by omega)
            let j : Fin w.length := ⟨t, by omega⟩
            have hj := hP' j
            have hjc : (ρ j.castSucc).2 = false := hprev
            cases hnext : (ρ ⟨t + 1, ht⟩).2 with
            | false => rfl
            | true =>
              have hjs : (ρ j.succ).2 = true := hnext
              simp only [infPartAuto, hjc, hjs, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
              exact absurd hj.1 (hP_nt j)
        have hlast_f := hfalse_all (Fin.last w.length)
        simp only [infPartAuto, hlast_f, ne_eq, ite_eq_right_iff, Classical.not_imp] at hF
        exact hF_nt hF.1
      have hfin_eq : (finPartAuto A).eval w = A.eval w := by
        rw [WeightedAutomaton.eval_eq_sum_acceptingRuns,
          WeightedAutomaton.eval_eq_sum_acceptingRuns]
        have hruns : (finPartAuto A).acceptingRuns w = A.acceptingRuns w := by
          ext r
          simp only [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
            WeightedAutomaton.isPath_iff]
          constructor
          · rintro ⟨hI, hP, hF⟩
            refine ⟨?_, ?_, hF⟩
            · simp only [finPartAuto] at hI
              split_ifs at hI with ht
              · exact absurd rfl hI
              · exact hI
            · intro j
              have hj := hP j
              simp only [finPartAuto] at hj
              split_ifs at hj with ht
              · exact absurd rfl hj
              · exact hj
          · intro hr
            have hmem : r ∈ A.acceptingRuns w := by
              rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
                WeightedAutomaton.isPath_iff]
              exact hr
            obtain ⟨hI_nt, hP_nt, _⟩ := hno_top_run r hmem
            refine ⟨?_, ?_, hr.2.2⟩
            · simp only [finPartAuto, hI_nt, ↓reduceIte]; exact hr.1
            · intro j
              simp only [finPartAuto, hP_nt j, ↓reduceIte]; exact hr.2.1 j
        rw [hruns]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        obtain ⟨hI_nt, hP_nt, _⟩ := hno_top_run r hr
        rw [WeightedAutomaton.runWeight_eq_mul, WeightedAutomaton.runWeight_eq_mul,
          WeightedAutomaton.pathWeight_eq_prod, WeightedAutomaton.pathWeight_eq_prod]
        have hIeq : (finPartAuto A).init (r 0) = A.init (r 0) := by
          simp only [finPartAuto, hI_nt, ↓reduceIte]
        have hPeq : ∀ j : Fin w.length,
            (finPartAuto A).trans (w.get j) (r j.castSucc) (r j.succ) =
              A.trans (w.get j) (r j.castSucc) (r j.succ) := fun j ↦ by
          simp only [finPartAuto, hP_nt j, ↓reduceIte]
        rw [hIeq, Finset.prod_congr rfl fun j _ ↦ hPeq j]
        rfl
      rw [hfin_eq, hinf_zero, add_zero]

/-- **Theorem 3.1 (`theorem:pumping_refined`)**: Pumping lemma for recognisable functions over
`ℕ_{+,×}`. There exists `N > 0` such that for every word `u · v · w` with `|v| ≥ N`, there is a
refinement `u' · v' · w'` of `u · v̲ · w` where either `f(u' · v'^i · w') = f(u' · v'^(i+1) · w')`
for all `i ≥ N`, or `f(u' · v'^i · w') < f(u' · v'^(i+1) · w')` for all `i ≥ N`. -/
theorem pumping_natInf {f : List α → ENat} (hf : IsRecognisableNatInf f) :
    ∃ N : ℕ, 0 < N ∧ ∀ u v w : List α, N ≤ v.length →
      ∃ u' v' w' : List α, IsRefinement u v w u' v' w' ∧
        ((∀ i ≥ N, f (u' ++ wordPow v' i ++ w') = f (u' ++ wordPow v' (i + 1) ++ w')) ∨
         (∀ i ≥ N, f (u' ++ wordPow v' i ++ w') < f (u' ++ wordPow v' (i + 1) ++ w'))) := by
  obtain ⟨n₀, A₀, hA₀⟩ := (isRecognisableNatInf_iff f).mp hf
  obtain ⟨n, A, hI_fin, hT_fin, hA_eq⟩ := exists_finite_init_trans_natInf A₀
  have hfA : ∀ u, f u = A.eval u := fun u ↦ (hA₀ u).trans (hA_eq u).symm
  obtain ⟨K, hKpos, hIdem⟩ := exists_idempotent_word_factor
    (M := Matrix (Fin n) (Fin n) BoolInf) (fun a ↦ natInfToBoolInf.mapMatrix (A.trans a))
  refine ⟨max n K, lt_of_lt_of_le hKpos (le_max_right n K), fun u v w hv ↦ ?_⟩
  obtain ⟨p, v', s, hpvs, hv'ne, _, hidem⟩ := hIdem v (le_trans (le_max_right n K) hv)
  refine ⟨u ++ p, v', s ++ w,
    (isRefinement_iff u v w (u ++ p) v' (s ++ w)).mpr ⟨hv'ne, p, s, rfl, rfl, hpvs⟩, ?_⟩
  have hD_idem : IsIdempotentNatInf (A.wordMatrix v') := by
    rw [isIdempotentNatInf_iff, mapMatrix_wordMatrix]
    exact hidem
  have hmat_fin : ∀ t : List α, ∀ a b : Fin n, A.wordMatrix t a b ≠ ⊤ := by
    intro t
    induction t with
    | nil =>
      intro a b
      simp only [WeightedAutomaton.wordMatrix_nil, Matrix.one_apply]
      split_ifs
      · exact ENat.one_ne_top
      · exact ENat.zero_ne_top
    | cons c t ih =>
      rw [WeightedAutomaton.wordMatrix_cons]
      exact mat_mul_fin (hT_fin c) ih
  let x : Fin n → ENat := Matrix.vecMul A.init (A.wordMatrix (u ++ p))
  let D : Matrix (Fin n) (Fin n) ENat := A.wordMatrix v'
  let y : Fin n → ENat := (A.wordMatrix (s ++ w)).mulVec A.final
  have hx_fin : ∀ q : Fin n, x q ≠ ⊤ := by
    intro q
    simp only [x, Matrix.vecMul, dotProduct]
    exact enat_sum_ne_top fun r _ ↦ enat_mul_ne_top (hI_fin r) (hmat_fin (u ++ p) r q)
  have heval_i : ∀ i : ℕ, f (u ++ p ++ wordPow v' i ++ (s ++ w)) =
      dotProduct x ((D ^ i).mulVec y) := by
    intro i
    rw [hfA, WeightedAutomaton.eval_eq_dotProduct, WeightedAutomaton.wordMatrix_append,
      WeightedAutomaton.wordMatrix_append, wordMatrix_wordPow]
    simp only [x, D, y]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
  have hdich := nat_idempotent_dichotomy (hmat_fin v') hD_idem hx_fin y
  simp only [Fintype.card_fin] at hdich
  rcases hdich with heq | hlt
  · exact Or.inl fun i hi ↦ by
      rw [heval_i i, heval_i (i + 1)]
      exact heq i (le_trans (le_max_left n K) hi)
  · exact Or.inr fun i hi ↦ by
      rw [heval_i i, heval_i (i + 1)]
      exact hlt i (le_trans (le_max_left n K) hi)

end PumpingNatInf

end Papers.arxiv_2001_06272
