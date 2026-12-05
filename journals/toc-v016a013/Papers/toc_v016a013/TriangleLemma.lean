module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Garg, Mika Göös, Pritish Kamath,
   Dmitry Sokolov, "Monotone Circuit Lower Bounds from Resolution", toc-v016a013, DOI:
   https://doi.org/10.4086/toc.2020.v016a013. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v016a013.Defs
public import Papers.toc_v016a013.RectangleScheme
public import Papers.toc_v016a013.TriangleScheme
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error-Row Potential Bound and the Triangle Lemma (Sections 6.1 and 7.3–7.4)

This module formalizes:

* **Lemma 7.5** (`lemma_7_5`, `paper.md:401-482`): potential-based row error set `X_err` of
  density `≤ 2^(-k)` with width bound `|I_i| ≤ 120 * (k + 2) / log₂ m` outside `X_err`.
* **Lemma 6.1 (Triangle Lemma)** (`lemma_6_1`, `paper.md:273-279`, `paper.md:484-490`):
  disjoint rectangle cover of `T` with `ρ`-structured parts containing `ρ`-structured inner
  rectangles `L^i ⊆ T ∩ R^i`, error sets `X_err`, `Y_err` of density `≤ 2^(-k)`, and query
  alignment.
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib.Communication.Lifting

/-! ### Lemma 7.5: Error rows via elementary telescoping potential -/

/-- Potential weight `√|X| · m ^ (n / 2 - (19 / 40) · |I|)` for a row part `⟨X, I, α⟩`.
Note that `√|X| · m^(n/2 - (19/40)|I|) = |X| · 2^(D(X)/2) · m^(|I|/40)`. -/
private noncomputable def rowPotential {n : ℕ} (m : ℕ) (p : RowPart n m) : ℝ :=
  Real.sqrt (p.rows.card : ℝ) *
    (m : ℝ) ^ (((n : ℝ) / 2) - (19 / 40 : ℝ) * (p.fixed.card : ℝ))

private theorem rowPotential_nonneg {n m : ℕ} (hm : 1 ≤ m) (p : RowPart n m) :
    0 ≤ rowPotential m p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hm0 _).le

/-- One refinement step of `refineRowPart` increases `rowPotential` by at most a factor of `4`
(combining the telescoping tail bound `≤ 2` from Substep 1 and `√a + √b ≤ 2 √(a + b)` from
Substep 2). -/
private theorem sum_rowPotential_refineRowPart_le {n m : ℕ} (hm : 1 ≤ m)
    (aT : (Fin n → Fin m) → ℝ) (p : RowPart n m) :
    ((refineRowPart hm aT p).map (rowPotential m)).sum ≤ 4 * rowPotential m p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set L := rectSchemeRound1 hm p.fixedᶜ p.rows
  let base : ℝ := (m : ℝ) ^ (((n : ℝ) / 2) - (19 / 40 : ℝ) * (p.fixed.card : ℝ))
  have hbase_pos : 0 < base := Real.rpow_pos_of_pos hm0 _
  -- Step 1: Substep 2 (`halfSplit`) multiplies each piece's potential by at most `2`.
  have hsub2 (q : Piece n m) (hq : q ∈ L) :
      ((let I' := p.fixed ∪ q.I
        let α' : Fin n → Fin m := fun i => if i ∈ q.I then q.α i else p.ptr i
        if q.P.card ≤ 1 then [⟨q.P, I', α'⟩]
        else
          let sp := halfSplit aT q.P
          [⟨sp.1, I', α'⟩, ⟨sp.2, I', α'⟩]).map (rowPotential m)).sum ≤
        2 * (Real.sqrt (q.P.card : ℝ) *
          (m : ℝ) ^ (-(19 / 40 : ℝ) * (q.I.card : ℝ))) * base := by
    have hdisj : Disjoint p.fixed q.I :=
      disjoint_compl_right.mono_right (rectSchemeRound1_I_subset hm p.fixedᶜ p.rows hq)
    have hcard_u : ((p.fixed ∪ q.I).card : ℝ) = (p.fixed.card : ℝ) + (q.I.card : ℝ) := by
      rw [card_union_of_disjoint hdisj, Nat.cast_add]
    have hpow_eq : (m : ℝ) ^ (((n : ℝ) / 2) - (19 / 40 : ℝ) * ((p.fixed ∪ q.I).card : ℝ)) =
        (m : ℝ) ^ (-(19 / 40 : ℝ) * (q.I.card : ℝ)) * base := by
      rw [hcard_u, ← Real.rpow_add hm0]
      congr 1; ring
    dsimp only
    split_ifs with h1
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, rowPotential]
      rw [hpow_eq]
      have hnn : 0 ≤ Real.sqrt (q.P.card : ℝ) *
          (m : ℝ) ^ (-(19 / 40 : ℝ) * (q.I.card : ℝ)) * base := by positivity
      linarith
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, rowPotential]
      rw [hpow_eq]
      set a : ℝ := ((halfSplit aT q.P).1.card : ℝ)
      set b : ℝ := ((halfSplit aT q.P).2.card : ℝ)
      have hab : a + b = (q.P.card : ℝ) := by
        have hnat : (halfSplit aT q.P).1.card + (halfSplit aT q.P).2.card = q.P.card := by
          rw [← card_union_of_disjoint (halfSplit_disjoint aT q.P), halfSplit_union]
        change ((halfSplit aT q.P).1.card : ℝ) + ((halfSplit aT q.P).2.card : ℝ) = (q.P.card : ℝ)
        exact_mod_cast hnat
      have hsqrt_le : Real.sqrt a + Real.sqrt b ≤ 2 * Real.sqrt (q.P.card : ℝ) := by
        have ha : 0 ≤ a := Nat.cast_nonneg _
        have hb : 0 ≤ b := Nat.cast_nonneg _
        have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ (2 * Real.sqrt (q.P.card : ℝ)) ^ 2 := by
          have h1' : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
          have h2' : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
          have h3' : (Real.sqrt (q.P.card : ℝ)) ^ 2 = (q.P.card : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg _)
          have ham : 2 * Real.sqrt a * Real.sqrt b ≤ a + b := by
            nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
          nlinarith
        nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg (q.P.card : ℝ)]
      have hfac_pos : 0 < (m : ℝ) ^ (-(19 / 40 : ℝ) * (q.I.card : ℝ)) * base := by positivity
      calc Real.sqrt a * ((m : ℝ) ^ (-(19 / 40 : ℝ) * (q.I.card : ℝ)) * base) +
            Real.sqrt b * ((m : ℝ) ^ (-(19 / 40 : ℝ) * (q.I.card : ℝ)) * base)
          = (Real.sqrt a + Real.sqrt b) *
              ((m : ℝ) ^ (-(19 / 40 : ℝ) * (q.I.card : ℝ)) * base) := by ring
        _ ≤ (2 * Real.sqrt (q.P.card : ℝ)) *
              ((m : ℝ) ^ (-(19 / 40 : ℝ) * (q.I.card : ℝ)) * base) :=
            mul_le_mul_of_nonneg_right hsqrt_le hfac_pos.le
        _ = 2 * (Real.sqrt (q.P.card : ℝ) *
              (m : ℝ) ^ (-(19 / 40 : ℝ) * (q.I.card : ℝ))) * base := by ring
  -- Step 2: Telescoping tail bound for Substep 1 (`∑_i √|q_i| · m^(-(19/40)|I_i|) ≤ 2 √|p.rows|`).
  have hsub1 : (∑ i : Fin L.length,
      Real.sqrt ((L.get i).P.card : ℝ) *
        (m : ℝ) ^ (-(19 / 40 : ℝ) * ((L.get i).I.card : ℝ))) ≤
      2 * Real.sqrt (p.rows.card : ℝ) := by
    let R (j : ℕ) : ℝ := ((rectSchemeTail L j).card : ℝ)
    have hR0 : R 0 = (p.rows.card : ℝ) := by
      have heq : rectSchemeTail L 0 = p.rows := by
        ext x
        simp only [mem_rectSchemeTail_iff, List.drop_zero]
        exact ⟨fun ⟨q, hq, hxq⟩ => rectSchemeRound1_subset hm p.fixedᶜ p.rows hq hxq,
          fun hx => rectSchemeRound1_cover hm p.fixedᶜ p.rows hx⟩
      rw [show R 0 = ((rectSchemeTail L 0).card : ℝ) from rfl, heq]
    have hRend : R L.length = 0 := by
      simp [R, rectSchemeTail_length]
    have hstep_i (i : Fin L.length) :
        Real.sqrt ((L.get i).P.card : ℝ) *
          (m : ℝ) ^ (-(19 / 40 : ℝ) * ((L.get i).I.card : ℝ)) ≤
          2 * (Real.sqrt (R i.val) - Real.sqrt (R (i.val + 1))) := by
      have htail := rectSchemeRound1_tail_le_mul hm p.fixedᶜ p.rows i
      have htail_eq : rectSchemeTail L i.val = (L.get i).P ∪ rectSchemeTail L (i.val + 1) :=
        rectSchemeTail_get_eq_union L i
      have hdisj : Disjoint (L.get i).P (rectSchemeTail L (i.val + 1)) := by
        rw [Finset.disjoint_right]
        intro x hx
        obtain ⟨q, hq, hxq⟩ := (mem_foldr_union Piece.P (L.drop (i.val + 1)) x).mp hx
        obtain ⟨k, hk_lt, hkq⟩ := List.mem_iff_getElem.mp hq
        have hlt_idx : i.val + 1 + k < L.length := by simp at hk_lt; omega
        have hq_eq : L.get ⟨i.val + 1 + k, hlt_idx⟩ = q := by
          simpa [List.get_eq_getElem, List.getElem_drop] using hkq
        have hd := (List.pairwise_iff_get.mp (rectSchemeRound1_pairwise hm p.fixedᶜ p.rows))
          i ⟨i.val + 1 + k, hlt_idx⟩ (by change i.val < i.val + 1 + k; omega)
        rw [hq_eq] at hd
        exact Finset.disjoint_right.mp hd hxq
      have hdiff : ((L.get i).P.card : ℝ) = R i.val - R (i.val + 1) := by
        have hnat : (rectSchemeTail L i.val).card =
            (L.get i).P.card + (rectSchemeTail L (i.val + 1)).card := by
          rw [htail_eq, card_union_of_disjoint hdisj]
        have hcast : R i.val = ((L.get i).P.card : ℝ) + R (i.val + 1) := by
          dsimp only [R]; exact_mod_cast hnat
        linarith
      have hqpos : (0 : ℝ) < ((L.get i).P.card : ℝ) :=
        Nat.cast_pos.mpr (rectSchemeRound1_nonempty hm p.fixedᶜ p.rows (List.get_mem L i)).card_pos
      have hR1_nn : 0 ≤ R (i.val + 1) := Nat.cast_nonneg _
      have hR0_pos : 0 < R i.val := by linarith
      have hR0_ge : R (i.val + 1) ≤ R i.val := by linarith
      -- Square root of `R i ≤ |q_i| * (m^(19/20)) ^ |I_i|`.
      have hpow_sq : ((m : ℝ) ^ (19 / 20 : ℝ)) ^ (L.get i).I.card =
          ((m : ℝ) ^ ((19 / 40 : ℝ) * ((L.get i).I.card : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast ((m : ℝ) ^ (19 / 20 : ℝ)), ← Real.rpow_mul hm0.le,
          ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hm0.le]
        congr 1; ring
      have hsqrt_tail : Real.sqrt (R i.val) ≤
          Real.sqrt ((L.get i).P.card : ℝ) *
            (m : ℝ) ^ ((19 / 40 : ℝ) * ((L.get i).I.card : ℝ)) := by
        have hsq : R i.val ≤ (Real.sqrt ((L.get i).P.card : ℝ) *
            (m : ℝ) ^ ((19 / 40 : ℝ) * ((L.get i).I.card : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hqpos.le, ← hpow_sq]
          exact htail
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hinv : (m : ℝ) ^ (-(19 / 40 : ℝ) * ((L.get i).I.card : ℝ)) =
          ((m : ℝ) ^ ((19 / 40 : ℝ) * ((L.get i).I.card : ℝ)))⁻¹ := by
        rw [← Real.rpow_neg hm0.le]; congr 1; ring
      have hstep_a : Real.sqrt ((L.get i).P.card : ℝ) *
          (m : ℝ) ^ (-(19 / 40 : ℝ) * ((L.get i).I.card : ℝ)) ≤
          ((L.get i).P.card : ℝ) / Real.sqrt (R i.val) := by
        rw [hinv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hR0_pos)]
        calc Real.sqrt ((L.get i).P.card : ℝ) * Real.sqrt (R i.val)
            ≤ Real.sqrt ((L.get i).P.card : ℝ) *
                (Real.sqrt ((L.get i).P.card : ℝ) *
                  (m : ℝ) ^ ((19 / 40 : ℝ) * ((L.get i).I.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hsqrt_tail (Real.sqrt_nonneg _)
          _ = ((L.get i).P.card : ℝ) * (m : ℝ) ^ ((19 / 40 : ℝ) * ((L.get i).I.card : ℝ)) := by
              rw [← mul_assoc, Real.mul_self_sqrt hqpos.le]
      have hstep_b : ((L.get i).P.card : ℝ) / Real.sqrt (R i.val) ≤
          2 * (Real.sqrt (R i.val) - Real.sqrt (R (i.val + 1))) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hR0_pos), hdiff]
        have hsq0 : (Real.sqrt (R i.val)) ^ 2 = R i.val := Real.sq_sqrt hR0_pos.le
        have hsq1 : (Real.sqrt (R (i.val + 1))) ^ 2 = R (i.val + 1) := Real.sq_sqrt hR1_nn
        have hle_s : Real.sqrt (R (i.val + 1)) ≤ Real.sqrt (R i.val) := Real.sqrt_le_sqrt hR0_ge
        nlinarith [Real.sqrt_nonneg (R (i.val + 1))]
      exact hstep_a.trans hstep_b
    calc ∑ i : Fin L.length,
          Real.sqrt ((L.get i).P.card : ℝ) *
            (m : ℝ) ^ (-(19 / 40 : ℝ) * ((L.get i).I.card : ℝ))
        ≤ ∑ i : Fin L.length, 2 * (Real.sqrt (R i.val) - Real.sqrt (R (i.val + 1))) :=
          sum_le_sum fun i _ => hstep_i i
      _ = 2 * ∑ i : Fin L.length, (Real.sqrt (R i.val) - Real.sqrt (R (i.val + 1))) := by
          rw [mul_sum]
      _ = 2 * (Real.sqrt (R 0) - Real.sqrt (R L.length)) := by
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun j => Real.sqrt (R j) - Real.sqrt (R (j + 1)))]
          exact sum_range_sub' (fun j => Real.sqrt (R j)) L.length
      _ = 2 * Real.sqrt (p.rows.card : ℝ) := by rw [hR0, hRend, Real.sqrt_zero, sub_zero]
  -- Combine Step 1 and Step 2!
  have hflat := sum_map_refineRowPart hm aT p (rowPotential m)
  have hsum_list_le :
      (L.map fun q =>
        ((let I' := p.fixed ∪ q.I
          let α' : Fin n → Fin m := fun i => if i ∈ q.I then q.α i else p.ptr i
          if q.P.card ≤ 1 then [⟨q.P, I', α'⟩]
          else
            let sp := halfSplit aT q.P
            [⟨sp.1, I', α'⟩, ⟨sp.2, I', α'⟩]).map (rowPotential m)).sum).sum ≤
      (L.map fun q => 2 * (Real.sqrt (q.P.card : ℝ) *
        (m : ℝ) ^ (-(19 / 40 : ℝ) * (q.I.card : ℝ))) * base).sum :=
    List.sum_le_sum fun q hq => hsub2 q hq
  have hlist_to_fin :
      (L.map fun q => 2 * (Real.sqrt (q.P.card : ℝ) *
        (m : ℝ) ^ (-(19 / 40 : ℝ) * (q.I.card : ℝ))) * base).sum =
      2 * (∑ i : Fin L.length,
        Real.sqrt ((L.get i).P.card : ℝ) *
          (m : ℝ) ^ (-(19 / 40 : ℝ) * ((L.get i).I.card : ℝ))) * base := by
    rw [mul_sum, sum_mul, ← Fin.sum_univ_getElem (l := L.map _)]
    refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => ?_
    simp only [finCongr_apply, List.getElem_map, List.get_eq_getElem, Fin.val_cast]
  calc ((refineRowPart hm aT p).map (rowPotential m)).sum
      = _ := hflat
    _ ≤ 2 * (∑ i : Fin L.length,
          Real.sqrt ((L.get i).P.card : ℝ) *
            (m : ℝ) ^ (-(19 / 40 : ℝ) * ((L.get i).I.card : ℝ))) * base :=
        hsum_list_le.trans hlist_to_fin.le
    _ ≤ 2 * (2 * Real.sqrt (p.rows.card : ℝ)) * base := by gcongr
    _ = 4 * rowPotential m p := by simp only [rowPotential, base]; ring

/-- Total `rowPotential` across `X^r` is at most `4^r · m^n`. -/
private theorem sum_rowPotential_triState_le {n m : ℕ} (hm : 1 ≤ m) (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) (r : ℕ) :
    (((triState hm aT bT r).rowParts).map (rowPotential m)).sum ≤
      (4 : ℝ) ^ r * (m : ℝ) ^ n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum_flatMap : ∀ {α : Type} (M : List α) (g : α → List ℝ),
      (M.flatMap g).sum = (M.map fun a => (g a).sum).sum := by
    intro α M g
    induction M with
    | nil => simp
    | cons a M ih => simp [List.flatMap_cons, List.sum_append, ih]
  induction r with
  | zero =>
    rw [triState_zero_rowParts]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_zero, one_mul, rowPotential, card_univ, Fintype.card_fun, Fintype.card_fin, card_empty,
      Nat.cast_zero, mul_zero, sub_zero, Nat.cast_pow]
    have hsq : Real.sqrt ((m : ℝ) ^ n) = (m : ℝ) ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (m : ℝ) n, ← Real.rpow_mul hm0.le]
      congr 1; ring
    rw [hsq, ← Real.rpow_add hm0, show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring,
      Real.rpow_natCast]
  | succ r ih =>
    rw [triState_succ, triStep_rowParts, List.map_flatMap,
      hsum_flatMap (triState hm aT bT r).rowParts]
    have hstep : (((triState hm aT bT r).rowParts).map fun p =>
        ((if ∃ R ∈ (triState hm aT bT r).alive, R.row = p.rows then refineRowPart hm aT p
          else [p]).map (rowPotential m)).sum).sum ≤
        (((triState hm aT bT r).rowParts).map fun p => 4 * rowPotential m p).sum := by
      refine List.sum_le_sum fun p _ => ?_
      split_ifs
      · exact sum_rowPotential_refineRowPart_le hm aT p
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        linarith [rowPotential_nonneg hm p]
    have h4mul : (((triState hm aT bT r).rowParts).map fun p => 4 * rowPotential m p).sum =
        4 * (((triState hm aT bT r).rowParts).map (rowPotential m)).sum := by
      induction (triState hm aT bT r).rowParts with
      | nil => simp
      | cons p L ihL => simp only [List.map_cons, List.sum_cons, ihL]; ring
    calc _ ≤ 4 * (((triState hm aT bT r).rowParts).map (rowPotential m)).sum :=
          hstep.trans h4mul.le
      _ ≤ 4 * ((4 : ℝ) ^ r * (m : ℝ) ^ n) := by gcongr
      _ = (4 : ℝ) ^ (r + 1) * (m : ℝ) ^ n := by rw [pow_succ]; ring

/-- **Lemma 7.5 (Error rows)** (`paper.md:401-482`): for `m ≥ 2` and any `k ≥ 0`, there is a
subset `X_err ⊆ [m]^n` of density `≤ 2^(-k)` (a union of parts of the final row partition `X^{r*}`)
such that every final part `p ∈ (triState hm aT bT (m^n)).rowParts` with `¬ p.rows ⊆ X_err`
satisfies `Disjoint p.rows X_err` and `|p.fixed| ≤ 120 * (k + 2) / log₂ m`. -/
theorem lemma_7_5 {n m : ℕ} (hm : 2 ≤ m) (aT : (Fin n → Fin m) → ℝ)
    (bT : (Fin n → Fin m → Bool) → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    let hm1 : 1 ≤ m := by omega
    let Xfinal := (triState hm1 aT bT (m ^ n)).rowParts
    ∃ Xerr : Finset (Fin n → Fin m),
      (Xerr.card : ℝ) / (m : ℝ) ^ n ≤ (2 : ℝ) ^ (-k) ∧
      (∀ p ∈ Xfinal, p.rows ⊆ Xerr ∨
        (Disjoint p.rows Xerr ∧ (p.fixed.card : ℝ) ≤ 120 * (k + 2) / Real.logb 2 m)) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlogm_pos : 0 < Real.logb 2 m :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < m))
  obtain ⟨hinv, hpow, hstab, hterm⟩ := lemma_7_4 hm1 aT bT
  let ℓ : ℕ := Nat.floor k + 2
  have hℓ_gt : k + 1 < (ℓ : ℝ) := by
    have h1 : k < (Nat.floor k : ℝ) + 1 := Nat.lt_floor_add_one k
    simp only [ℓ, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hℓ_le : (ℓ : ℝ) ≤ k + 2 := by
    have h1 : (Nat.floor k : ℝ) ≤ k := Nat.floor_le hk
    simp only [ℓ, Nat.cast_add, Nat.cast_ofNat]
    linarith
  let stℓ := triState hm1 aT bT ℓ
  let wideℓ := stℓ.rowParts.filter fun p =>
    decide (120 * (ℓ : ℝ) / Real.logb 2 m < (p.fixed.card : ℝ))
  let Xwide : Finset (Fin n → Fin m) := wideℓ.foldr (fun p acc => p.rows ∪ acc) ∅
  let Xerr : Finset (Fin n → Fin m) := Xwide ∪ aliveRows stℓ
  -- Bound `|Xwide|` via Markov on `rowPotential`.
  have hXwide_le : (Xwide.card : ℝ) ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) * (m : ℝ) ^ n := by
    have hfold_le : (Xwide.card : ℝ) ≤ (wideℓ.map fun p => (p.rows.card : ℝ)).sum := by
      have hfold_nat : ∀ (L : List (RowPart n m)),
          (L.foldr (fun (p : RowPart n m) (acc : Finset (Fin n → Fin m)) => p.rows ∪ acc) ∅).card ≤
            (L.map fun p => p.rows.card).sum := by
        intro L
        induction L with
        | nil => simp
        | cons p L ih =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons]
          exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)
      have h1 : (Xwide.card : ℝ) ≤ ((wideℓ.map fun p => p.rows.card).sum : ℕ) :=
        Nat.cast_le.mpr (hfold_nat wideℓ)
      simpa [List.map_map, Function.comp_def] using h1
    have hterm_le (p : RowPart n m) (hp : p ∈ stℓ.rowParts) :
        (p.rows.card : ℝ) * (m : ℝ) ^ ((1 / 40 : ℝ) * (p.fixed.card : ℝ)) ≤
          rowPotential m p := by
      have hfixed : ∀ x ∈ p.rows, ∀ x' ∈ p.rows, ∀ i ∈ p.fixed, x i = x' i := by
        intro x hx x' hx' i hi
        rw [(hinv ℓ).rowPart_fixed p hp x hx i hi, (hinv ℓ).rowPart_fixed p hp x' hx' i hi]
      have hcard_le : (p.rows.card : ℝ) ≤ (m : ℝ) ^ (n - p.fixed.card) := by
        have hc := card_le_pow_of_fixed hfixed
        rw [card_compl, Fintype.card_fin] at hc
        exact_mod_cast hc
      have hIle : p.fixed.card ≤ n := by simpa using card_le_univ p.fixed
      have hsqrt_le : Real.sqrt (p.rows.card : ℝ) ≤
          (m : ℝ) ^ (((n : ℝ) - (p.fixed.card : ℝ)) / 2) := by
        calc Real.sqrt (p.rows.card : ℝ)
            ≤ Real.sqrt ((m : ℝ) ^ (n - p.fixed.card)) := Real.sqrt_le_sqrt hcard_le
          _ = ((m : ℝ) ^ (n - p.fixed.card)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
          _ = ((m : ℝ) ^ ((n - p.fixed.card : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
                rw [Real.rpow_natCast]
          _ = (m : ℝ) ^ (((n - p.fixed.card : ℕ) : ℝ) * (1 / 2 : ℝ)) :=
                (Real.rpow_mul hm0.le _ _).symm
          _ = (m : ℝ) ^ (((n : ℝ) - (p.fixed.card : ℝ)) / 2) := by
                congr 1; rw [Nat.cast_sub hIle]; ring
      calc (p.rows.card : ℝ) * (m : ℝ) ^ ((1 / 40 : ℝ) * (p.fixed.card : ℝ))
          = Real.sqrt (p.rows.card : ℝ) * Real.sqrt (p.rows.card : ℝ) *
              (m : ℝ) ^ ((1 / 40 : ℝ) * (p.fixed.card : ℝ)) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        _ ≤ Real.sqrt (p.rows.card : ℝ) *
              (m : ℝ) ^ (((n : ℝ) - (p.fixed.card : ℝ)) / 2) *
              (m : ℝ) ^ ((1 / 40 : ℝ) * (p.fixed.card : ℝ)) := by gcongr
        _ = rowPotential m p := by
            rw [rowPotential, mul_assoc, ← Real.rpow_add hm0]
            congr 2; ring
    have hwide_sum : (8 : ℝ) ^ ℓ * (wideℓ.map fun p => (p.rows.card : ℝ)).sum ≤
        (stℓ.rowParts.map (rowPotential m)).sum := by
      have h8 (p : RowPart n m) (hp : p ∈ wideℓ) :
          (8 : ℝ) ^ ℓ * (p.rows.card : ℝ) ≤ rowPotential m p := by
        obtain ⟨hp_mem, hp_w⟩ := List.mem_filter.mp hp
        have hgt : 120 * (ℓ : ℝ) / Real.logb 2 m < (p.fixed.card : ℝ) := of_decide_eq_true hp_w
        have h3ℓ : 3 * (ℓ : ℝ) < (1 / 40 : ℝ) * (p.fixed.card : ℝ) * Real.logb 2 m := by
          rw [div_lt_iff₀ hlogm_pos] at hgt; linarith
        have h8_le : (8 : ℝ) ^ ℓ ≤ (m : ℝ) ^ ((1 / 40 : ℝ) * (p.fixed.card : ℝ)) := by
          have hm_eq : (m : ℝ) = (2 : ℝ) ^ (Real.logb 2 m) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hm0).symm
          have h8_eq : (8 : ℝ) ^ ℓ = (2 : ℝ) ^ (3 * (ℓ : ℝ)) := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_mul,
              ← Real.rpow_natCast (2 : ℝ), Nat.cast_mul, Nat.cast_ofNat]
          rw [h8_eq, hm_eq, ← Real.rpow_mul (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        calc (8 : ℝ) ^ ℓ * (p.rows.card : ℝ)
            ≤ (m : ℝ) ^ ((1 / 40 : ℝ) * (p.fixed.card : ℝ)) * (p.rows.card : ℝ) := by gcongr
          _ = (p.rows.card : ℝ) * (m : ℝ) ^ ((1 / 40 : ℝ) * (p.fixed.card : ℝ)) := mul_comm _ _
          _ ≤ rowPotential m p := hterm_le p hp_mem
      have hfilt : ∀ (L : List (RowPart n m)) (pred : RowPart n m → Bool),
          (∀ p ∈ L, 0 ≤ rowPotential m p) →
          (∀ p ∈ L.filter pred, (8 : ℝ) ^ ℓ * (p.rows.card : ℝ) ≤ rowPotential m p) →
          (8 : ℝ) ^ ℓ * ((L.filter pred).map fun p => (p.rows.card : ℝ)).sum ≤
            (L.map (rowPotential m)).sum := by
        intro L pred hnn hle
        induction L with
        | nil => simp
        | cons p L ih =>
          have hnnL : ∀ q ∈ L, 0 ≤ rowPotential m q := fun q hq => hnn q (List.mem_cons_of_mem _ hq)
          by_cases hp : pred p = true
          · simp only [List.filter_cons_of_pos hp, List.map_cons, List.sum_cons]
            have h1 := hle p (List.mem_filter.mpr ⟨List.mem_cons_self, hp⟩)
            have h2 := ih hnnL fun q hq =>
              hle q (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hq).1,
                (List.mem_filter.mp hq).2⟩)
            linarith
          · simp only [List.filter_cons_of_neg hp, List.map_cons, List.sum_cons]
            have h1 := hnn p List.mem_cons_self
            have h2 := ih hnnL fun q hq =>
              hle q (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hq).1,
                (List.mem_filter.mp hq).2⟩)
            linarith
      exact hfilt stℓ.rowParts _ (fun p _ => rowPotential_nonneg hm1 p) h8
    have hpot := sum_rowPotential_triState_le hm1 aT bT ℓ
    have h8pos : (0 : ℝ) < (8 : ℝ) ^ ℓ := by positivity
    have hratio : (4 : ℝ) ^ ℓ / (8 : ℝ) ^ ℓ = (2 : ℝ) ^ (-(ℓ : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast,
        show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ ℓ := by positivity
      field_simp [h4pos.ne']
    calc (Xwide.card : ℝ)
        ≤ (wideℓ.map fun p => (p.rows.card : ℝ)).sum := hfold_le
      _ ≤ (4 : ℝ) ^ ℓ * (m : ℝ) ^ n / (8 : ℝ) ^ ℓ := by
          rw [le_div_iff₀ h8pos]; linarith [hwide_sum.trans hpot]
      _ = (4 : ℝ) ^ ℓ / (8 : ℝ) ^ ℓ * (m : ℝ) ^ n := by ring
      _ = (2 : ℝ) ^ (-(ℓ : ℝ)) * (m : ℝ) ^ n := by rw [hratio]
  -- Bound `|aliveRows stℓ|` via `(P5)` (`hpow ℓ`).
  have halive_le : ((aliveRows stℓ).card : ℝ) ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) * (m : ℝ) ^ n := by
    have h1 : (2 : ℝ) ^ ℓ * ((aliveRows stℓ).card : ℝ) ≤ (m : ℝ) ^ n := by
      exact_mod_cast hpow ℓ
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith
  -- Combine for total density `≤ 2^(-k)`.
  have hXerr_dens : (Xerr.card : ℝ) / (m : ℝ) ^ n ≤ (2 : ℝ) ^ (-k) := by
    have hu : (Xerr.card : ℝ) ≤ (Xwide.card : ℝ) + ((aliveRows stℓ).card : ℝ) := by
      exact_mod_cast card_union_le Xwide (aliveRows stℓ)
    have h2ℓ : 2 * (2 : ℝ) ^ (-(ℓ : ℝ)) ≤ (2 : ℝ) ^ (-k) := by
      calc 2 * (2 : ℝ) ^ (-(ℓ : ℝ))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + -(ℓ : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (-k) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (Xerr.card : ℝ) / (m : ℝ) ^ n
        ≤ ((2 : ℝ) ^ (-(ℓ : ℝ)) * (m : ℝ) ^ n + (2 : ℝ) ^ (-(ℓ : ℝ)) * (m : ℝ) ^ n) /
            (m : ℝ) ^ n := by gcongr; linarith
      _ = 2 * (2 : ℝ) ^ (-(ℓ : ℝ)) := by
          have hpos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
          field_simp [hpos.ne']; ring
      _ ≤ (2 : ℝ) ^ (-k) := h2ℓ
  -- Verify `Xerr` is a union of parts of `Xfinal` and width bound holds outside `Xerr`.
  refine ⟨Xerr, hXerr_dens, fun p hp => ?_⟩
  -- Compare `ℓ` and `m ^ n`: either `ℓ ≤ m ^ n` or `m ^ n < ℓ`.
  -- Notice `triState (m ^ n)` has `alive = []`, so for ANY `r ≥ m ^ n`, `triState r = triState (m ^
  -- n)`!
  have hfix_after : ∀ d : ℕ,
      (triState hm1 aT bT (m ^ n + d)).rowParts = (triState hm1 aT bT (m ^ n)).rowParts ∧
      (triState hm1 aT bT (m ^ n + d)).alive = [] := by
    intro d
    induction d with
    | zero => exact ⟨rfl, hterm⟩
    | succ d ih =>
      have hst : triState hm1 aT bT (m ^ n + (d + 1)) =
          triStep hm1 aT bT (triState hm1 aT bT (m ^ n + d)) := rfl
      rw [hst]
      have ⟨hrp, hal⟩ := triStep_of_alive_nil hm1 aT bT ih.2
      exact ⟨hrp.trans ih.1, hal⟩
  by_cases hdisj : Disjoint p.rows Xerr
  · right
    refine ⟨hdisj, ?_⟩
    -- Pick `x ∈ p.rows`; then `x ∉ Xerr`, so `x ∉ aliveRows stℓ` and `x ∉ Xwide`.
    obtain ⟨x, hxp⟩ := (hinv (m ^ n)).rowPart_nonempty p hp
    have hx_not_err : x ∉ Xerr := Finset.disjoint_left.mp hdisj hxp
    have hx_not_wide : x ∉ Xwide := fun h => hx_not_err (mem_union_left _ h)
    have hx_not_al : x ∉ aliveRows stℓ := fun h => hx_not_err (mem_union_right _ h)
    obtain ⟨pℓ, hpℓ, hxpℓ⟩ := (hinv ℓ).rowPart_cover x
    -- `pℓ.rows` is disjoint from `aliveRows stℓ` (otherwise some `R ∈ stℓ.alive` has `R.row =
    -- pℓ.rows`,
    -- contradicting `x ∉ aliveRows stℓ`).
    have hpℓ_disj_al : Disjoint pℓ.rows (aliveRows stℓ) := by
      rw [Finset.disjoint_right]
      intro y hy
      obtain ⟨R, hR, hyR⟩ := (mem_foldr_union TriRect.row stℓ.alive y).mp hy
      obtain ⟨pR, hpR, hrow, _, _⟩ := (hinv ℓ).alive_mem_rowParts R hR
      intro hypℓ
      have hp_eq : pℓ = pR := by
        obtain ⟨i1, rfl⟩ := List.mem_iff_get.mp hpℓ
        obtain ⟨i2, rfl⟩ := List.mem_iff_get.mp hpR
        by_contra hneq
        have hni : i1 ≠ i2 := fun e => hneq (congrArg _ e)
        have hd : Disjoint (stℓ.rowParts.get i1).rows (stℓ.rowParts.get i2).rows := by
          rcases lt_or_gt_of_ne hni with hlt | hgt
          · exact (List.pairwise_iff_get.mp (hinv ℓ).rowPart_pairwise) i1 i2 hlt
          · exact ((List.pairwise_iff_get.mp (hinv ℓ).rowPart_pairwise) i2 i1 hgt).symm
        exact Finset.disjoint_left.mp hd hypℓ (hrow ▸ hyR)
      subst hp_eq
      exact hx_not_al ((mem_foldr_union TriRect.row stℓ.alive x).mpr ⟨R, hR, hrow.symm ▸ hxpℓ⟩)
    -- Hence `pℓ ∈ (triState (m ^ n)).rowParts` (whether `ℓ ≤ m ^ n` or `m ^ n < ℓ`)!
    have hpℓ_final : pℓ ∈ (triState hm1 aT bT (m ^ n)).rowParts := by
      rcases le_or_gt ℓ (m ^ n) with hle | hgt
      · exact hstab ℓ (m ^ n) hle pℓ hpℓ hpℓ_disj_al
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
        have := (hfix_after d).1
        rw [← hd] at this
        rwa [← this]
    -- Since both `p` and `pℓ` are in `Xfinal` and share `x`, `p = pℓ`.
    have hp_eq : p = pℓ := by
      obtain ⟨i1, rfl⟩ := List.mem_iff_get.mp hp
      obtain ⟨i2, rfl⟩ := List.mem_iff_get.mp hpℓ_final
      by_contra hneq
      have hni : i1 ≠ i2 := fun e => hneq (congrArg _ e)
      have hd : Disjoint ((triState hm1 aT bT (m ^ n)).rowParts.get i1).rows
          ((triState hm1 aT bT (m ^ n)).rowParts.get i2).rows := by
        rcases lt_or_gt_of_ne hni with hlt | hgt
        · exact (List.pairwise_iff_get.mp (hinv (m ^ n)).rowPart_pairwise) i1 i2 hlt
        · exact ((List.pairwise_iff_get.mp (hinv (m ^ n)).rowPart_pairwise) i2 i1 hgt).symm
      exact Finset.disjoint_left.mp hd hxp hxpℓ
    subst hp_eq
    have hnotwide : ¬ 120 * (ℓ : ℝ) / Real.logb 2 m < (p.fixed.card : ℝ) := fun hw =>
      hx_not_wide ((mem_foldr_union RowPart.rows wideℓ x).mpr
        ⟨p, List.mem_filter.mpr ⟨hpℓ, decide_eq_true hw⟩, hxpℓ⟩)
    have hle1 : (p.fixed.card : ℝ) ≤ 120 * (ℓ : ℝ) / Real.logb 2 m := not_lt.mp hnotwide
    exact hle1.trans (div_le_div_of_nonneg_right (by linarith) hlogm_pos.le)
  · left
    -- `p.rows ∩ Xerr` is nonempty; show `p.rows ⊆ Xerr` since `Xfinal` refines `stℓ.rowParts`.
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨x, hxp, hxerr⟩ := hdisj
    -- First show `∃ pℓ ∈ stℓ.rowParts, p.rows ⊆ pℓ.rows` (refinement from `ℓ` to `m^n`).
    have href_all : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ →
        ∀ q ∈ (triState hm1 aT bT r₂).rowParts,
          ∃ q₀ ∈ (triState hm1 aT bT r₁).rowParts, q.rows ⊆ q₀.rows := by
      intro r₁ r₂ hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction d with
      | zero => intro q hq; exact ⟨q, hq, subset_rfl⟩
      | succ d ih =>
        intro q hq
        obtain ⟨q1, hq1, hsub1, _, _⟩ := (triStep_inv hm1 aT bT (hinv (r₁ + d))).2.1 q hq
        obtain ⟨q0, hq0, hsub0⟩ := ih (Nat.le_add_right r₁ d) q1 hq1
        exact ⟨q0, hq0, hsub1.trans hsub0⟩
    have hp_sub_pℓ : ∃ pℓ ∈ stℓ.rowParts, p.rows ⊆ pℓ.rows := by
      rcases le_or_gt ℓ (m ^ n) with hle | hgt
      · exact href_all ℓ (m ^ n) hle p hp
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
        have heq := (hfix_after d).1
        rw [← hd] at heq
        exact ⟨p, heq.symm ▸ hp, subset_rfl⟩
    obtain ⟨pℓ, hpℓ, hp_sub⟩ := hp_sub_pℓ
    have hxpℓ : x ∈ pℓ.rows := hp_sub hxp
    -- Since `x ∈ Xerr = Xwide ∪ aliveRows stℓ`, either `pℓ ∈ wideℓ` or `pℓ.rows ⊆ aliveRows stℓ`.
    rcases mem_union.mp hxerr with hxw | hxa
    · obtain ⟨q, hq, hxq⟩ := (mem_foldr_union RowPart.rows wideℓ x).mp hxw
      have hq_mem : q ∈ stℓ.rowParts := (List.mem_filter.mp hq).1
      have hpeq : pℓ = q := by
        obtain ⟨i1, rfl⟩ := List.mem_iff_get.mp hpℓ
        obtain ⟨i2, rfl⟩ := List.mem_iff_get.mp hq_mem
        by_contra hneq
        have hni : i1 ≠ i2 := fun e => hneq (congrArg _ e)
        have hd : Disjoint (stℓ.rowParts.get i1).rows (stℓ.rowParts.get i2).rows := by
          rcases lt_or_gt_of_ne hni with hlt | hgt
          · exact (List.pairwise_iff_get.mp (hinv ℓ).rowPart_pairwise) i1 i2 hlt
          · exact ((List.pairwise_iff_get.mp (hinv ℓ).rowPart_pairwise) i2 i1 hgt).symm
        exact Finset.disjoint_left.mp hd hxpℓ hxq
      subst hpeq
      intro y hy
      exact mem_union_left _ ((mem_foldr_union RowPart.rows wideℓ y).mpr ⟨pℓ, hq, hp_sub hy⟩)
    · obtain ⟨R, hR, hxR⟩ := (mem_foldr_union TriRect.row stℓ.alive x).mp hxa
      obtain ⟨pR, hpR, hrow, _, _⟩ := (hinv ℓ).alive_mem_rowParts R hR
      have hpeq : pℓ = pR := by
        obtain ⟨i1, rfl⟩ := List.mem_iff_get.mp hpℓ
        obtain ⟨i2, rfl⟩ := List.mem_iff_get.mp hpR
        by_contra hneq
        have hni : i1 ≠ i2 := fun e => hneq (congrArg _ e)
        have hd : Disjoint (stℓ.rowParts.get i1).rows (stℓ.rowParts.get i2).rows := by
          rcases lt_or_gt_of_ne hni with hlt | hgt
          · exact (List.pairwise_iff_get.mp (hinv ℓ).rowPart_pairwise) i1 i2 hlt
          · exact ((List.pairwise_iff_get.mp (hinv ℓ).rowPart_pairwise) i2 i1 hgt).symm
        exact Finset.disjoint_left.mp hd hxpℓ (hrow ▸ hxR)
      subst hpeq
      intro y hy
      exact mem_union_right _
        ((mem_foldr_union TriRect.row stℓ.alive y).mpr ⟨R, hR, hrow.symm ▸ hp_sub hy⟩)

/-! ### Section 7.4: Proof of Lemma 6.1 (Triangle Lemma) -/

/-- **Lemma 6.1 (Triangle Lemma)** (`paper.md:273-279`, `paper.md:484-490`):
given a triangle `T = {(x, y) | aT x < bT y}` (`1 ≤ n`, `2 ^ 20 ≤ m`, `0 ≤ k`) with
`(2 m)^(2 n) · 2^(-n²) ≤ 2^(-k)`, there exist error sets `X_err`, `Y_err` of density `≤ 2^(-k)`
and a pairwise-disjoint family `parts : List (TriRect n m)` covering `T \ (univ × Y_err)` such that:
1. Every `P ∈ parts` is either covered by `X_err` (`P.row ⊆ X_err`), OR `P.assign.width ≤
   120 * (k + 2) / log₂ m`, `IsRhoStructured P.assign P.row P.col`, and there exists an inner
   `P.assign`-structured rectangle `LinX × LinY ⊆ T ∩ (P.row × P.col)`.
2. **Query alignment**: for every `x ∉ X_err`, there exists `Ix ⊆ [n]` with
   `|Ix| ≤ 120 * (k + 2) / log₂ m` such that every `P ∈ parts` with `x ∈ P.row` has
   `P.assign.fix ⊆ Ix`. -/
theorem lemma_6_1 {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ^ 20 ≤ m) {k : ℝ} (hk : 0 ≤ k)
    (hYbound : (2 * (m : ℝ)) ^ (2 * n) * (2 : ℝ) ^ (-(n ^ 2 : ℝ)) ≤ (2 : ℝ) ^ (-k))
    (aT : (Fin n → Fin m) → ℝ) (bT : (Fin n → Fin m → Bool) → ℝ) :
    ∃ (Xerr : Finset (Fin n → Fin m)) (Yerr : Finset (Fin n → Fin m → Bool))
      (parts : List (TriRect n m)),
      (Xerr.card : ℝ) / (m : ℝ) ^ n ≤ (2 : ℝ) ^ (-k) ∧
      (Yerr.card : ℝ) / (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (-k) ∧
      parts.Pairwise (fun P₁ P₂ => Disjoint (P₁.row ×ˢ P₁.col) (P₂.row ×ˢ P₂.col)) ∧
      (∀ P ∈ parts, Disjoint P.col Yerr) ∧
      (∀ x y, aT x < bT y → y ∉ Yerr → ∃ P ∈ parts, x ∈ P.row ∧ y ∈ P.col) ∧
      (∀ P ∈ parts,
        P.row ⊆ Xerr ∨
        ((P.assign.width : ℝ) ≤ 120 * (k + 2) / Real.logb 2 m ∧
          IsRhoStructured P.assign P.row P.col ∧
          ∃ (LinX : Finset (Fin n → Fin m)) (LinY : Finset (Fin n → Fin m → Bool)),
            (LinX : Set _) ×ˢ (LinY : Set _) ⊆
              triSet aT bT ∩ ((P.row : Set _) ×ˢ (P.col : Set _)) ∧
            IsRhoStructured P.assign LinX LinY)) ∧
      (∀ x : Fin n → Fin m, x ∉ Xerr →
        ∃ Ix : Finset (Fin n), (Ix.card : ℝ) ≤ 120 * (k + 2) / Real.logb 2 m ∧
          ∀ P ∈ parts, x ∈ P.row → P.assign.fix ⊆ Ix) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  let Yerr := columnCleanup aT bT
  obtain ⟨Xerr, hXerr_dens, hXerr_parts⟩ := lemma_7_5 hm2 aT bT hk
  obtain ⟨hinv, _, _, hterm⟩ := lemma_7_4 hm1 aT bT
  let stFinal := triState hm1 aT bT (m ^ n)
  let parts := stFinal.final
  -- Density of `Yerr`.
  have hYerr_dens : (Yerr.card : ℝ) / (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (-k) := by
    have hcard := claim_7_3_card aT bT
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m * n) := by positivity
    have h2n2 : (0 : ℝ) < (2 : ℝ) ^ (n ^ 2) := by positivity
    have hinv2 : ((2 : ℝ) ^ (n ^ 2))⁻¹ = (2 : ℝ) ^ (-(n ^ 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast (2 : ℝ) (n ^ 2)]; push_cast; rfl
    calc (Yerr.card : ℝ) / (2 : ℝ) ^ (m * n)
        ≤ ((2 * (m : ℝ)) ^ (2 * n) * (2 : ℝ) ^ (m * n) / (2 : ℝ) ^ (n ^ 2)) /
            (2 : ℝ) ^ (m * n) := by
          gcongr; rw [le_div_iff₀ h2n2]; exact hcard
      _ = (2 * (m : ℝ)) ^ (2 * n) * ((2 : ℝ) ^ (n ^ 2))⁻¹ := by field_simp [h2pos.ne', h2n2.ne']
      _ = (2 * (m : ℝ)) ^ (2 * n) * (2 : ℝ) ^ (-(n ^ 2 : ℝ)) := by rw [hinv2]
      _ ≤ (2 : ℝ) ^ (-k) := hYbound
  -- `m ^ (9 / 10) ≤ m ^ (19 / 20) / 2` since `m ≥ 2 ^ 20`.
  have hm_half_dense : (m : ℝ) ^ (9 / 10 : ℝ) ≤ (m : ℝ) ^ (19 / 20 : ℝ) / 2 := by
    have hm20 : (2 : ℝ) ≤ (m : ℝ) ^ (1 / 20 : ℝ) := by
      have hm' : (2 : ℝ) ^ (20 : ℕ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 := Real.rpow_le_rpow (by positivity) hm' (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast (2 : ℝ) 20, ← Real.rpow_mul (by norm_num)] at h1
      have h2 : ((20 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 := by norm_num
      rwa [h2, Real.rpow_one] at h1
    have hmul : (m : ℝ) ^ (9 / 10 : ℝ) * (m : ℝ) ^ (1 / 20 : ℝ) = (m : ℝ) ^ (19 / 20 : ℝ) := by
      rw [← Real.rpow_add hm0]; norm_num
    rw [le_div_iff₀ (by norm_num), ← hmul]
    exact mul_le_mul_of_nonneg_left hm20 (by positivity)
  have h2n2_le_n3 : (2 : ℝ) ^ (n ^ 2) ≤ (2 : ℝ) ^ (n ^ 3) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : n ^ 2 * 1 ≤ n ^ 2 * n := Nat.mul_le_mul_left (n ^ 2) hn
    simpa [pow_succ] using this
  refine ⟨Xerr, Yerr, parts, hXerr_dens, hYerr_dens, ?_, ?_, ?_, ?_, ?_⟩
  · have hpw := (hinv (m ^ n)).rects_pairwise
    rwa [hterm, List.nil_append] at hpw
  · intro P hP
    rw [(hinv (m ^ n)).final_props P hP |>.2.2.2.2.1]
    exact sdiff_disjoint
  · intro x y hlt hyerr
    have hcov := (hinv (m ^ n)).rects_cover_tri x y hlt hyerr
    rwa [hterm, List.nil_append] at hcov
  · intro P hP
    by_cases hsub : P.row ⊆ Xerr
    · exact .inl hsub
    · right
      obtain ⟨x₀, hx₀P, hx₀_not⟩ := not_subset.mp hsub
      obtain ⟨p₀, hp₀, hx₀p₀⟩ := (hinv (m ^ n)).rowPart_cover x₀
      obtain ⟨hp₀_sub, hPfix_sub⟩ :=
        (hinv (m ^ n)).final_union_rowParts P hP p₀ hp₀ ⟨x₀, mem_inter.mpr ⟨hx₀p₀, hx₀P⟩⟩
      have hp₀_good : Disjoint p₀.rows Xerr ∧ (p₀.fixed.card : ℝ) ≤ 120 * (k + 2) / Real.logb 2 m :=
        (hXerr_parts p₀ hp₀).resolve_left fun h => hx₀_not (h hx₀p₀)
      have hPwidth : (P.assign.width : ℝ) ≤ 120 * (k + 2) / Real.logb 2 m := by
        rw [TriRect.width_assign]
        have hle : (P.fixed.card : ℝ) ≤ (p₀.fixed.card : ℝ) :=
          Nat.cast_le.mpr (card_le_card hPfix_sub)
        exact hle.trans hp₀_good.2
      obtain ⟨hPne, hPfixed, hPdense95, hPcol_ne, hPcol_eq, hPhalf⟩ :=
        (hinv (m ^ n)).final_props P hP
      -- Construct inner rectangle `LinX × LinY`:
      let LinX := rowProj aT bT P.row P.col
      have hLinX_sub : LinX ⊆ P.row := rowProj_subset aT bT P.row P.col
      have hLinX_ne : LinX.Nonempty := by
        have hpos : 0 < P.row.card := hPne.card_pos
        apply card_pos.mp
        change 0 < (rowProj aT bT P.row P.col).card
        omega
      obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := LinX.exists_max_image aT hLinX_ne
      let LinY := rowSlice aT bT P.col xmax
      have hLinY_sub : LinY ⊆ P.col := rowSlice_subset aT bT P.col xmax
      have hLinY_ne : LinY.Nonempty := by
        obtain ⟨y, hyP, hlt⟩ := ((mem_rowProj aT bT).mp hxmax_mem).2
        exact ⟨y, (mem_rowSlice aT bT).mpr ⟨hyP, hlt⟩⟩
      -- By Claim 7.3, `LinY` is heavy (`≥ 2^(mn - n²)`).
      have hLinY_heavy : (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (n ^ 2) * (LinY.card : ℝ) := by
        have hdich := claim_7_3_empty_or_heavy aT bT P.fixed P.ptr (fun i => P.val i.1) xmax
        dsimp only at hdich
        rw [← hPcol_eq] at hdich
        exact hdich.resolve_left (nonempty_iff_ne_empty.mp hLinY_ne)
      have hLinY_large : (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (n ^ 3) * (LinY.card : ℝ) :=
        hLinY_heavy.trans (mul_le_mul_of_nonneg_right h2n2_le_n3 (Nat.cast_nonneg _))
      have hPcol_large : (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (n ^ 3) * (P.col.card : ℝ) :=
        hLinY_large.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hLinY_sub))
          (by positivity))
      -- Helper: consistency of any subset `X' ⊆ P.row`, `Y' ⊆ P.col`.
      have hcons (X' : Finset (Fin n → Fin m)) (Y' : Finset (Fin n → Fin m → Bool))
          (hX' : X' ⊆ P.row) (hY' : Y' ⊆ P.col) :
          ∀ x ∈ X', ∀ y ∈ Y', ind x y ∈ P.assign.subcube := by
        intro x hx y hy i b hρi
        obtain ⟨hi, rfl⟩ := (TriRect.assign_eq_some_iff P i b).mp hρi
        rw [ind_apply, hPfixed x (hX' hx) i hi]
        have hy' : y ∈ colFiber univ P.fixed P.ptr (fun j => P.val j.1) :=
          (mem_sdiff.mp (hPcol_eq ▸ hY' hy)).1
        exact (mem_colFiber_iff.mp hy').2 ⟨i, hi⟩
      -- `P.row` is `0.9`-dense on `P.assign.free`.
      have hPdense90 : IsDeltaDense (9 / 10 : ℝ) P.assign.free P.row := by
        rw [TriRect.free_assign]
        intro I hI hIne α
        have h1 := hPdense95 I hI hIne α
        have hpow : ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card ≤ ((m : ℝ) ^ (19 / 20 : ℝ)) ^ I.card :=
          pow_le_pow_left₀ (by positivity)
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)) _
        exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans h1
      -- `LinX` is `0.9`-dense on `P.assign.free` via `IsDense.of_subset` (`c = 2`).
      have hLinX_dense90 : IsDeltaDense (9 / 10 : ℝ) P.assign.free LinX := by
        rw [TriRect.free_assign]
        have hcard2 : (P.row.card : ℝ) ≤ 2 * (LinX.card : ℝ) := by exact_mod_cast hPhalf
        have hd2 := hPdense95.of_subset (by positivity) (by norm_num) hLinX_sub hcard2
        intro I hI hIne α
        have h1 := hd2 I hI hIne α
        have hpow : ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card ≤ ((m : ℝ) ^ (19 / 20 : ℝ) / 2) ^ I.card :=
          pow_le_pow_left₀ (by positivity) hm_half_dense _
        exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans h1
      have hPstruct : IsRhoStructured P.assign P.row P.col :=
        ⟨hPne, fun x hx x' hx' i hi => by
          rw [TriRect.fix_assign] at hi; rw [hPfixed x hx i hi, hPfixed x' hx' i hi],
          hcons P.row P.col subset_rfl subset_rfl, hPdense90, hPcol_large⟩
      have hLstruct : IsRhoStructured P.assign LinX LinY :=
        ⟨hLinX_ne, fun x hx x' hx' i hi => by
          rw [TriRect.fix_assign] at hi
          rw [hPfixed x (hLinX_sub hx) i hi, hPfixed x' (hLinX_sub hx') i hi],
          hcons LinX LinY hLinX_sub hLinY_sub, hLinX_dense90, hLinY_large⟩
      have hLsub : (LinX : Set _) ×ˢ (LinY : Set _) ⊆
          triSet aT bT ∩ ((P.row : Set _) ×ˢ (P.col : Set _)) := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        have hx' : x ∈ LinX := hx
        have hy' : y ∈ LinY := hy
        have hlt_max : aT xmax < bT y := ((mem_rowSlice aT bT).mp hy').2
        exact ⟨(hxmax_max x hx').trans_lt hlt_max, hLinX_sub hx', hLinY_sub hy'⟩
      exact ⟨hPwidth, hPstruct, LinX, LinY, hLsub, hLstruct⟩
  · -- Query alignment (`paper.md:490`).
    intro x hxnot
    obtain ⟨p, hp, hxp⟩ := (hinv (m ^ n)).rowPart_cover x
    have hp_good : Disjoint p.rows Xerr ∧ (p.fixed.card : ℝ) ≤ 120 * (k + 2) / Real.logb 2 m :=
      (hXerr_parts p hp).resolve_left fun h => hxnot (h hxp)
    refine ⟨p.fixed, hp_good.2, fun P hP hxP => ?_⟩
    rw [TriRect.fix_assign]
    exact ((hinv (m ^ n)).final_union_rowParts P hP p hp ⟨x, mem_inter.mpr ⟨hxp, hxP⟩⟩).2

end Papers.toc_v016a013
