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

public import Papers.arxiv_2001_06272.RunAbstractions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pumping Lemma for Polynomially-Ambiguous Automata over `ℕ_{min,+}`

This module formalizes **Theorem 5.1** (`pumping_polyAmbiguous_minPlus`, `theorem:polynomial`)
of Section 5 of `arXiv:2001.06272` (*Pumping lemmas for weighted automata*), combining:

* `WeightedAutomaton.exists_trim_equiv` (reduction to a trim PA-WA),
* `exists_idempotent_word_factor` (`lemma:ramsey` in `𝔹^{q × q}`),
* `polymatrix_minPlus_fin` (`lemma:polymatrix`),
* `eval_pumpWordMulti_eq_sum_runAbstractions` and `card_runAbstractions_le_poly`,
* `exists_min_affine_eventually_eq` and `exists_selectionSet_covering`.
-/

public section

namespace Papers.arxiv_2001_06272

section PolyMinPlus

variable {α : Type*}

private theorem minTropical_untrop_prod {ι : Type*} (s : Finset ι) (f : ι → MinTropical ENat) :
    (∏ x ∈ s, f x).untrop = ∑ x ∈ s, (f x).untrop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, MinTropical.untrop_mul, ih]

private theorem minTropical_untrop_finset_sum_eq_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℕ) :
    (∑ x ∈ s, MinTropical.trop (g x : ENat)).untrop = ((s.inf' hs g : ℕ) : ENat) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.sum_cons, MinTropical.untrop_add, ih, Finset.inf'_cons (H := ht),
      MinTropical.untrop_trop]
    rcases le_total (g a) (t.inf' ht g) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
    · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

/-- **Theorem 5.1 (`theorem:polynomial`)**: Pumping lemma for polynomially-ambiguous weighted
automata over `ℕ_{min,+}`. There exist `N > 0` and `φ : ℕ → ℕ` such that every `n`-pumping
representation `r` with all factors `|r.v k| ≥ N` admits a refinement `ref` such that for
every partition `S₁, …, Sₘ` of `Fin n` with `m ≥ φ (maxBlockSize S)`, either some block `S_j`
makes `f(w(S_j, i))` eventually constant, or there is a selection set `T` for `S` making
`f(w(T, i))` eventually strictly increasing. -/
theorem pumping_polyAmbiguous_minPlus {f : List α → ENat}
    (hf : IsPolynomiallyAmbiguousMinPlus f) :
    ∃ (N : ℕ) (φ : ℕ → ℕ), 0 < N ∧
      ∀ {n : ℕ} (r : PumpingRep α n),
        (∀ k : Fin n, N ≤ (r.v k).length) →
        ∃ ref : PumpingRefinement r,
          ∀ {m : ℕ} (S : Fin m → Finset (Fin n)),
            IsPartition n m S → φ (maxBlockSize S) ≤ m →
            (∃ j : Fin m, ∃ i₀ : ℕ, ∀ i ≥ i₀,
                f (ref.pumpWord (S j) i) = f (ref.pumpWord (S j) (i + 1))) ∨
            (∃ T : Finset (Fin n), IsSelectionSet S T ∧ ∃ i₀ : ℕ, ∀ i ≥ i₀,
                f (ref.pumpWord T i) < f (ref.pumpWord T (i + 1))) := by
  classical
  obtain ⟨q₀, A₀, hPA₀, hfA₀⟩ := (isPolynomiallyAmbiguousMinPlus_iff f).mp hf
  obtain ⟨q, A, hTrim, hAeval, hAcard⟩ := A₀.exists_trim_equiv
  have hfA : ∀ w, f w = (A.eval w).untrop := fun w ↦ by rw [hfA₀ w, hAeval w]
  have hPA : A.IsPolynomiallyAmbiguous := by
    obtain ⟨R, hR⟩ := (WeightedAutomaton.isPolynomiallyAmbiguous_iff A₀).mp hPA₀
    rw [WeightedAutomaton.isPolynomiallyAmbiguous_iff]
    exact ⟨R, fun w ↦ by rw [hAcard w]; exact hR w⟩
  obtain ⟨N, hNpos, hRamsey⟩ := exists_idempotent_word_factor
    (M := Matrix (Fin q) (Fin q) BoolSR) (fun a ↦ minPlusToBool.mapMatrix (A.trans a))
  have hPath : ∀ (w : List α) (a b : Fin q), A.wordMatrix w a b ≠ 0 ↔ A.HasPath w a b := by
    intro w a b
    rw [← minPlusToBool_eq_one_iff]
    exact minPlusToBool_wordMatrix_eq_one_iff A w a b
  obtain ⟨P, hP⟩ := card_runAbstractions_le_poly A hPA minPlusToBool minPlusToBool_eq_zero_iff
    hPath N
  obtain ⟨φ₀, hφ₀⟩ := exists_phi_for_poly P
  let φ : ℕ → ℕ := fun L ↦ max (φ₀ L) 1
  refine ⟨N, φ, hNpos, fun {n} r hr ↦ ?_⟩
  have hfac : ∀ k : Fin n, ∃ x y z : List α,
      x ++ y ++ z = r.v k ∧ y ≠ [] ∧ y.length ≤ N ∧
      IsIdempotentElem ((y.map fun a ↦ minPlusToBool.mapMatrix (A.trans a)).prod) :=
    fun k ↦ hRamsey (r.v k) (hr k)
  choose x y z hxyz hyne hylen hidem using hfac
  let ref : PumpingRefinement r := ⟨x, y, z, hyne, hxyz⟩
  let r' : PumpingRep α n := ref.toPumpingRep
  have hr'_idem : ∀ k : Fin n, IsIdempotentMinPlus (A.wordMatrix (r'.v k)) := by
    intro k
    rw [isIdempotentMinPlus_iff, mapMatrix_wordMatrix, PumpingRefinement.toPumpingRep_v]
    exact hidem k
  have hr'_len : ∀ k : Fin n, (r'.v k).length ≤ N := by
    intro k
    rw [PumpingRefinement.toPumpingRep_v]
    exact hylen k
  let U := runAbstractions A r'
  have hUcard : U.card ≤ P.eval n := hP r' hr'_len
  refine ⟨ref, fun {m} S hPart hm_ge ↦ ?_⟩
  have hm_pos : 1 ≤ m := le_trans (le_max_right _ _) hm_ge
  have hPart' := (isPartition_iff n m S).mp hPart
  by_cases hU : U.Nonempty
  · -- Extract affine parameters `(b, c, d)` for every `(β, k)` with `β ∈ U`.
    have hpoly_pair : ∀ (β : Fin n → Fin q × Fin q) (k : Fin n),
        ∃ b c d : ℕ, 1 ≤ b ∧
          (β ∈ U → ∀ t : ℕ,
            ((A.wordMatrix (r'.v k) ^ (b + t)) (β k).1 (β k).2).untrop =
              ((c * t + d : ℕ) : ENat)) := by
      intro β k
      by_cases hβ : β ∈ U
      · have hne : A.wordMatrix (r'.v k) (β k).1 (β k).2 ≠ 0 :=
          ((mem_runAbstractions A r' β).mp hβ).2 k
        obtain ⟨b, c, d, hb, haff, _, _⟩ := polymatrix_minPlus_fin A hTrim hPA (hr'_idem k) hne
        exact ⟨b, c, d, hb, fun _ ↦ haff⟩
      · exact ⟨1, 0, 0, le_rfl, fun h ↦ absurd h hβ⟩
    choose b c d hb haff using hpoly_pair
    let B : ℕ := max 1 ((U ×ˢ (Finset.univ : Finset (Fin n))).sup fun p ↦ b p.1 p.2)
    have hB_pos : 1 ≤ B := le_max_left _ _
    have hB_ge : ∀ β ∈ U, ∀ k : Fin n, b β k ≤ B := fun β hβ k ↦
      le_trans (Finset.le_sup (f := fun p : (Fin n → Fin q × Fin q) × Fin n ↦ b p.1 p.2)
        (b := (β, k)) (Finset.mem_product.mpr ⟨hβ, Finset.mem_univ k⟩)) (le_max_right _ _)
    let cSum : (Fin n → Fin q × Fin q) → Finset (Fin n) → ℕ :=
      fun β T ↦ ∑ k ∈ T, c β k
    let dSum : (Fin n → Fin q × Fin q) → Finset (Fin n) → ℕ :=
      fun β T ↦
        (outerFactorWeight A r' β).untrop.toNat +
          ∑ k : Fin n,
            if k ∈ T then c β k * (B - b β k) + d β k
            else (A.wordMatrix (r'.v k) (β k).1 (β k).2).untrop.toNat
    have heval_formula : ∀ (T : Finset (Fin n)) (t : ℕ),
        f (ref.pumpWord T (B + t)) =
          ((U.inf' hU (fun β ↦ cSum β T * t + dSum β T) : ℕ) : ENat) := by
      intro T t
      rw [hfA, PumpingRefinement.pumpWord_eq, PumpingRep.pumpWord_eq_pumpWordMulti]
      let exp : Fin n → ℕ := fun k ↦ if k ∈ T then B + t else 1
      have hexp_pos : ∀ k, 1 ≤ exp k := fun k ↦ by
        simp only [exp]; split_ifs <;> omega
      rw [eval_pumpWordMulti_eq_sum_runAbstractions A minPlusToBool minPlusToBool_eq_zero_iff
        r' (fun k ↦ (isIdempotentMinPlus_iff _).mp (hr'_idem k)) hexp_pos]
      have hterm_eq : ∀ β ∈ U,
          outerFactorWeight A r' β *
            ∏ k : Fin n, (A.wordMatrix (r'.v k) ^ exp k) (β k).1 (β k).2 =
          MinTropical.trop ((cSum β T * t + dSum β T : ℕ) : ENat) := by
        intro β hβ
        apply MinTropical.untrop_injective
        rw [MinTropical.untrop_mul, minTropical_untrop_prod, MinTropical.untrop_trop]
        obtain ⟨ho_ne, hv_ne⟩ := (mem_runAbstractions A r' β).mp hβ
        have ho_nt : (outerFactorWeight A r' β).untrop ≠ ⊤ :=
          fun h ↦ ho_ne (MinTropical.untrop_injective h)
        rw [← ENat.natCast_toNat_eq_self.mpr ho_nt]
        have hprod_eq : (∑ k : Fin n,
            ((A.wordMatrix (r'.v k) ^ exp k) (β k).1 (β k).2).untrop) =
            ∑ k : Fin n,
              ((if k ∈ T then c β k * t + (c β k * (B - b β k) + d β k)
                else (A.wordMatrix (r'.v k) (β k).1 (β k).2).untrop.toNat : ℕ) : ENat) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkT : k ∈ T
          · simp only [exp, hkT, ↓reduceIte]
            have hble := hB_ge β hβ k
            have hexp_eq : B + t = b β k + ((B - b β k) + t) := by omega
            rw [hexp_eq, haff β k hβ ((B - b β k) + t)]
            congr 1; ring
          · simp only [exp, hkT, ↓reduceIte, pow_one]
            have hvk_nt : (A.wordMatrix (r'.v k) (β k).1 (β k).2).untrop ≠ ⊤ :=
              fun h ↦ hv_ne k (MinTropical.untrop_injective h)
            exact (ENat.natCast_toNat_eq_self.mpr hvk_nt).symm
        rw [hprod_eq, ← Nat.cast_sum, ← ENat.natCast_add]
        congr 1
        simp only [cSum, dSum, Finset.sum_mul]
        have hsplit : (∑ k : Fin n,
            if k ∈ T then c β k * t + (c β k * (B - b β k) + d β k)
            else (A.wordMatrix (r'.v k) (β k).1 (β k).2).untrop.toNat) =
            (∑ k ∈ T, c β k * t) +
            ∑ k : Fin n,
              if k ∈ T then c β k * (B - b β k) + d β k
              else (A.wordMatrix (r'.v k) (β k).1 (β k).2).untrop.toNat := by
          trans (∑ k : Fin n,
              ((if k ∈ T then c β k * t else 0) +
                if k ∈ T then c β k * (B - b β k) + d β k
                else (A.wordMatrix (r'.v k) (β k).1 (β k).2).untrop.toNat))
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hkT : k ∈ T <;> simp [hkT]
          · rw [Finset.sum_add_distrib]
            congr 1
            rw [← Finset.sum_filter]
            simp
        rw [hsplit]
        omega
      rw [Finset.sum_congr rfl hterm_eq]
      exact minTropical_untrop_finset_sum_eq_inf' U hU _
    -- Dichotomy for `T`: eventually constant iff `cstar T = 0`, else strictly increasing.
    have hT_dich : ∀ T : Finset (Fin n),
        let cstar := U.inf' hU (fun β ↦ cSum β T)
        (cstar = 0 → ∃ i₀ : ℕ, ∀ i ≥ i₀,
          f (ref.pumpWord T i) = f (ref.pumpWord T (i + 1))) ∧
        (0 < cstar → ∃ i₀ : ℕ, ∀ i ≥ i₀,
          f (ref.pumpWord T i) < f (ref.pumpWord T (i + 1))) := by
      intro T cstar
      obtain ⟨hsMin, haff_min⟩ :=
        exists_min_affine_eventually_eq U hU (fun β ↦ cSum β T) (fun β ↦ dSum β T)
      let dstar := (U.filter fun β ↦ cSum β T = cstar).inf' hsMin (fun β ↦ dSum β T)
      have hval : ∀ i ≥ B + dstar,
          f (ref.pumpWord T i) = ((cstar * (i - B) + dstar : ℕ) : ENat) := by
        intro i hi
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [show B + dstar + t = B + (dstar + t) by omega, heval_formula T (dstar + t)]
        congr 1
        have hge : (U.filter fun x ↦ cSum x T = U.inf' hU fun β ↦ cSum β T).inf' hsMin
            (fun β ↦ dSum β T) ≤ dstar + t := by
          dsimp only [dstar, cstar]
          omega
        rw [haff_min (dstar + t) hge]
        have hsub : B + (dstar + t) - B = dstar + t := by omega
        rw [hsub]
      refine ⟨fun h0 ↦ ⟨B + dstar, fun i hi ↦ ?_⟩, fun hpos ↦ ⟨B + dstar, fun i hi ↦ ?_⟩⟩
      · rw [hval i hi, hval (i + 1) (by omega), h0]; simp
      · rw [hval i hi, hval (i + 1) (by omega)]
        have hsub : i + 1 - B = (i - B) + 1 := by omega
        rw [hsub]
        norm_cast
        nlinarith
    -- Check whether Bullet 1 holds; otherwise every block `S j` has `cstar (S j) > 0`.
    by_cases hbullet1 : ∃ j : Fin m, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        f (ref.pumpWord (S j) i) = f (ref.pumpWord (S j) (i + 1))
    · exact Or.inl hbullet1
    · right
      let R : Fin n → Finset (Fin n → Fin q × Fin q) :=
        fun k ↦ U.filter (fun β ↦ 0 < c β k)
      have hcov : ∀ j : Fin m, ∀ β ∈ U, ∃ k ∈ S j, β ∈ R k := by
        intro j β hβ
        have hcpos : 0 < U.inf' hU (fun β' ↦ cSum β' (S j)) := by
          by_contra h0
          have heq0 : U.inf' hU (fun β' ↦ cSum β' (S j)) = 0 := by omega
          exact hbullet1 ⟨j, (hT_dich (S j)).1 heq0⟩
        have hsum_pos : 0 < cSum β (S j) :=
          lt_of_lt_of_le hcpos (Finset.inf'_le (fun β' ↦ cSum β' (S j)) hβ)
        obtain ⟨k, hkSj, hkpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
        exact ⟨k, hkSj, Finset.mem_filter.mpr ⟨hβ, Nat.pos_of_ne_zero hkpos⟩⟩
      have hcov_to_strict : ∀ T : Finset (Fin n), (∀ β ∈ U, ∃ k ∈ T, β ∈ R k) →
          ∃ i₀ : ℕ, ∀ i ≥ i₀, f (ref.pumpWord T i) < f (ref.pumpWord T (i + 1)) := by
        intro T hTcov
        apply (hT_dich T).2
        have hpos_all : ∀ β ∈ U, 1 ≤ cSum β T := by
          intro β hβ
          obtain ⟨k, hkT, hkR⟩ := hTcov β hβ
          have hkpos : 0 < c β k := (Finset.mem_filter.mp hkR).2
          have hle : c β k ≤ ∑ k' ∈ T, c β k' :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hkT
          dsimp only [cSum]
          omega
        have h1 : 1 ≤ U.inf' hU (fun β ↦ cSum β T) := Finset.le_inf' hU _ hpos_all
        omega
      let L := maxBlockSize S
      have hL_pos : 1 ≤ L := by
        have h0 : 1 ≤ (S ⟨0, by omega⟩).card := Finset.card_pos.mpr (hPart'.1 ⟨0, by omega⟩)
        have hle : (S ⟨0, by omega⟩).card ≤ L := by
          rw [show L = Finset.univ.sup (fun j ↦ (S j).card) from maxBlockSize_eq S]
          exact Finset.le_sup (f := fun j ↦ (S j).card) (Finset.mem_univ _)
        omega
      by_cases hL2 : 2 ≤ L
      · have hbound : (L - 1) ^ m * P.eval (L * m) < L ^ m :=
          hφ₀ L hL2 m (le_trans (le_max_left _ _) hm_ge)
        obtain ⟨T, hTsel, hTcov⟩ :=
          exists_selectionSet_covering S hPart P U hUcard R hcov hL2 hbound
        exact ⟨T, hTsel, hcov_to_strict T hTcov⟩
      · have hL1 : L = 1 := by omega
        refine ⟨Finset.univ, ?_, ?_⟩
        · rw [isSelectionSet_iff]
          intro j
          rw [Finset.univ_inter]
          have hge : 1 ≤ (S j).card := Finset.card_pos.mpr (hPart'.1 j)
          have hle : (S j).card ≤ L := by
            rw [show L = Finset.univ.sup (fun i ↦ (S i).card) from maxBlockSize_eq S]
            exact Finset.le_sup (f := fun i ↦ (S i).card) (Finset.mem_univ j)
          omega
        · refine hcov_to_strict Finset.univ fun β hβ ↦ ?_
          obtain ⟨k, _, hkR⟩ := hcov ⟨0, by omega⟩ β hβ
          exact ⟨k, Finset.mem_univ k, hkR⟩
  · -- Empty `runAbstractions`: `f (ref.pumpWord T i) = ⊤` for all `T` and `i ≥ 1`.
    have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    have hf_top : ∀ (T : Finset (Fin n)) (i : ℕ), 1 ≤ i → f (ref.pumpWord T i) = ⊤ := by
      intro T i hi
      rw [hfA, PumpingRefinement.pumpWord_eq, PumpingRep.pumpWord_eq_pumpWordMulti]
      rw [eval_pumpWordMulti_eq_sum_runAbstractions A minPlusToBool minPlusToBool_eq_zero_iff
        r' (fun k ↦ (isIdempotentMinPlus_iff _).mp (hr'_idem k))
        (fun k ↦ by split_ifs <;> omega)]
      change MinTropical.untrop (∑ β ∈ U, _) = ⊤
      rw [hUempty, Finset.sum_empty, MinTropical.untrop_zero]
    refine Or.inl ⟨⟨0, by omega⟩, 1, fun i hi ↦ ?_⟩
    rw [hf_top _ i hi, hf_top _ (i + 1) (by omega)]

end PolyMinPlus

end Papers.arxiv_2001_06272
