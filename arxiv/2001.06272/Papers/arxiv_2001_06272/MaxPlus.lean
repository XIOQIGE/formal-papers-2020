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
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pumping Lemmas for the Max-Plus Semiring (`ℕ_{max,+}`)

This module formalizes Section 6 of `arXiv:2001.06272`
(*Pumping lemmas for weighted automata*):

* `maxPlus_linear_refinement_and_decomposable` (**Claims 6.2 & 6.4**, `clm` & `clm2`):
  for any trim PA-WA over `ℕ_{max,+}` computing a total function `f : α* → ℕ` and any
  `𝔹`-idempotent refinement `ref`, `ref` is a linear refinement with slope
  `Δ(T) = max_{β ∈ runAbstractions} ∑_{k ∈ T} c(β, k)`, and `T` is decomposable iff some
  profile `β ∈ runAbstractions` is `k`-dominant for every `k ∈ T`.
* **Theorem 6.1** (`pumping_finAmbiguous_maxPlus`, `thm:fin_max_plus`): pumping lemma for
  finitely-ambiguous weighted automata over `ℕ_{max,+}` (with the sharpened conclusion `j₁ ≠ j₂`
  matching the paper's proof and examples).
* **Theorem 6.3** (`pumping_polyAmbiguous_maxPlus`, `thm:poly_max_plus`): pumping lemma for
  polynomially-ambiguous weighted automata over `ℕ_{max,+}`.
-/

public section

namespace Papers.arxiv_2001_06272

section MaxPlusPumping

variable {α : Type*}

private def maxPlusNatVal (x : MaxPlusNat) : ℕ :=
  match x.untrop with
  | ⊥ => 0
  | (m : ℕ) => m

private theorem maxPlus_untrop_eq_natVal {x : MaxPlusNat} (hx : x ≠ 0) :
    x.untrop = (maxPlusNatVal x : WithBot ℕ) := by
  cases h : x.untrop with
  | bot => exact absurd (MaxPlusNat.untrop_injective (h.trans MaxPlusNat.untrop_zero.symm)) hx
  | coe m => simp only [maxPlusNatVal, h]; rfl

private theorem maxPlus_untrop_finset_sum_eq_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℕ) :
    (∑ x ∈ s, MaxPlusNat.ofNatVal (g x)).untrop = ((s.sup' hs g : ℕ) : WithBot ℕ) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.sum_cons, MaxPlusNat.untrop_add, ih, Finset.sup'_cons (H := ht),
      MaxPlusNat.untrop_ofNatVal]
    exact (WithBot.coe_max _ _).symm

/-- **Claims 6.2 & 6.4 (`clm` and `clm2`)**: For a trim polynomially-ambiguous WA `A` over
`ℕ_{max,+}` computing a total function `f : α* → ℕ` and any refinement `ref` whose factors
`ref.y k` have `𝔹`-idempotent word matrices, `ref` is a linear refinement and there is a slope
function `c : (Fin n → Fin q × Fin q) → Fin n → ℕ` such that for every `T : Finset (Fin n)`:
* `pumpSlope f ref T = U.sup' hU (fun β ↦ ∑ k ∈ T, c β k)`, and
* `IsDecomposable f ref T ↔ ∃ β ∈ U, ∀ k ∈ T, c β k = pumpSlope f ref {k}`. -/
theorem maxPlus_linear_refinement_and_decomposable {q n : ℕ}
    (A : WeightedAutomaton (Fin q) α MaxPlusNat)
    (hTrim : A.IsTrim) (hPA : A.IsPolynomiallyAmbiguous)
    {f : List α → ℕ} (hfA : ∀ w, (f w : WithBot ℕ) = (A.eval w).untrop)
    {r : PumpingRep α n} (ref : PumpingRefinement r)
    (hIdem : ∀ k : Fin n, IsIdempotentMaxPlus (A.wordMatrix (ref.toPumpingRep.v k))) :
    let U := runAbstractions A ref.toPumpingRep
    IsLinearRefinement f ref ∧
    ∃ (hU : U.Nonempty) (c : (Fin n → Fin q × Fin q) → Fin n → ℕ),
      (∀ T : Finset (Fin n), pumpSlope f ref T = U.sup' hU (fun β ↦ ∑ k ∈ T, c β k)) ∧
      (∀ T : Finset (Fin n),
        IsDecomposable f ref T ↔ ∃ β ∈ U, ∀ k ∈ T, c β k = pumpSlope f ref {k}) := by
  classical
  intro U
  let r' := ref.toPumpingRep
  have hU : U.Nonempty := by
    by_contra hemp
    have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have h0 : A.eval r'.word = 0 := by
      have hw : r'.word = r'.pumpWordMulti (fun _ ↦ 1) := by
        rw [← PumpingRep.pumpWord_empty r' 1, PumpingRep.pumpWord_eq_pumpWordMulti]
        simp
      rw [hw, eval_pumpWordMulti_eq_sum_runAbstractions A maxPlusToBool maxPlusToBool_eq_zero_iff
        r' (fun k ↦ (isIdempotentMaxPlus_iff _).mp (hIdem k)) (fun _ ↦ le_rfl)]
      change ∑ β ∈ U, _ = 0
      rw [hUe, Finset.sum_empty]
    have hbot := hfA r'.word
    rw [h0, MaxPlusNat.untrop_zero] at hbot
    exact WithBot.coe_ne_bot hbot
  have hpoly_pair : ∀ (β : Fin n → Fin q × Fin q) (k : Fin n),
      ∃ b c d : ℕ, 1 ≤ b ∧
        (β ∈ U → ∀ t : ℕ,
          ((A.wordMatrix (r'.v k) ^ (b + t)) (β k).1 (β k).2).untrop =
            ((c * t + d : ℕ) : WithBot ℕ)) := by
    intro β k
    by_cases hβ : β ∈ U
    · have hne : A.wordMatrix (r'.v k) (β k).1 (β k).2 ≠ 0 :=
        ((mem_runAbstractions A r' β).mp hβ).2 k
      obtain ⟨b, c, d, hb, haff, _, _⟩ := polymatrix_maxPlus_fin A hTrim hPA (hIdem k) hne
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
      maxPlusNatVal (outerFactorWeight A r' β) +
        ∑ k : Fin n,
          if k ∈ T then c β k * (B - b β k) + d β k
          else maxPlusNatVal (A.wordMatrix (r'.v k) (β k).1 (β k).2)
  have heval_formula : ∀ (T : Finset (Fin n)) (t : ℕ),
      f (ref.pumpWord T (B + t)) = U.sup' hU (fun β ↦ cSum β T * t + dSum β T) := by
    intro T t
    have hcoe : ∀ a b : ℕ, (a : WithBot ℕ) = (b : WithBot ℕ) → a = b :=
      fun _ _ h ↦ WithBot.coe_injective h
    apply hcoe
    rw [hfA, PumpingRefinement.pumpWord_eq, PumpingRep.pumpWord_eq_pumpWordMulti]
    let exp : Fin n → ℕ := fun k ↦ if k ∈ T then B + t else 1
    have hexp_pos : ∀ k, 1 ≤ exp k := fun k ↦ by
      simp only [exp]; split_ifs <;> omega
    rw [eval_pumpWordMulti_eq_sum_runAbstractions A maxPlusToBool maxPlusToBool_eq_zero_iff
      r' (fun k ↦ (isIdempotentMaxPlus_iff _).mp (hIdem k)) hexp_pos]
    have hterm_eq : ∀ β ∈ U,
        outerFactorWeight A r' β *
          ∏ k : Fin n, (A.wordMatrix (r'.v k) ^ exp k) (β k).1 (β k).2 =
        MaxPlusNat.ofNatVal (cSum β T * t + dSum β T) := by
      intro β hβ
      apply MaxPlusNat.untrop_injective
      rw [MaxPlusNat.untrop_mul, MaxPlusNat.untrop_prod, MaxPlusNat.untrop_ofNatVal]
      obtain ⟨ho_ne, hv_ne⟩ := (mem_runAbstractions A r' β).mp hβ
      rw [maxPlus_untrop_eq_natVal ho_ne]
      have hprod_eq : (∑ k : Fin n,
          ((A.wordMatrix (r'.v k) ^ exp k) (β k).1 (β k).2).untrop) =
          ∑ k : Fin n,
            ((if k ∈ T then c β k * t + (c β k * (B - b β k) + d β k)
              else maxPlusNatVal (A.wordMatrix (r'.v k) (β k).1 (β k).2) : ℕ) : WithBot ℕ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkT : k ∈ T
        · simp only [exp, hkT, ↓reduceIte]
          have hble := hB_ge β hβ k
          have hexp_eq : B + t = b β k + ((B - b β k) + t) := by omega
          rw [hexp_eq, haff β k hβ ((B - b β k) + t)]
          congr 1; ring
        · simp only [exp, hkT, ↓reduceIte, pow_one]
          exact maxPlus_untrop_eq_natVal (hv_ne k)
      rw [hprod_eq, ← Nat.cast_sum]
      norm_cast
      simp only [cSum, dSum, Finset.sum_mul]
      have hsplit : (∑ k : Fin n,
          if k ∈ T then c β k * t + (c β k * (B - b β k) + d β k)
          else maxPlusNatVal (A.wordMatrix (r'.v k) (β k).1 (β k).2)) =
          (∑ k ∈ T, c β k * t) +
          ∑ k : Fin n,
            if k ∈ T then c β k * (B - b β k) + d β k
            else maxPlusNatVal (A.wordMatrix (r'.v k) (β k).1 (β k).2) := by
        trans (∑ k : Fin n,
            ((if k ∈ T then c β k * t else 0) +
              if k ∈ T then c β k * (B - b β k) + d β k
              else maxPlusNatVal (A.wordMatrix (r'.v k) (β k).1 (β k).2)))
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkT : k ∈ T <;> simp [hkT]
        · rw [Finset.sum_add_distrib]
          congr 1
          rw [← Finset.sum_filter]
          simp
      rw [hsplit]
      omega
    rw [Finset.sum_congr rfl hterm_eq]
    exact maxPlus_untrop_finset_sum_eq_sup' U hU _
  have hslope : ∀ T : Finset (Fin n),
      HasLinearSlope f ref T (U.sup' hU (fun β ↦ cSum β T)) := by
    intro T
    obtain ⟨hsMax, haff_max⟩ :=
      exists_max_affine_eventually_eq U hU (fun β ↦ cSum β T) (fun β ↦ dSum β T)
    let M := U.sup' hU (fun β ↦ dSum β T)
    let cstar := U.sup' hU (fun β ↦ cSum β T)
    let dstar := (U.filter fun β ↦ cSum β T = cstar).sup' hsMax (fun β ↦ dSum β T)
    rw [hasLinearSlope_iff]
    refine ⟨B + M, fun i hi ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show B + M + t + 1 = B + (M + t + 1) by omega,
      show B + M + t = B + (M + t) by omega,
      heval_formula T (M + t + 1), heval_formula T (M + t),
      haff_max (M + t + 1) (by omega), haff_max (M + t) (by omega)]
    ring
  have hlin : IsLinearRefinement f ref :=
    (isLinearRefinement_iff f ref).mpr fun T ↦ ⟨U.sup' hU (fun β ↦ cSum β T), hslope T⟩
  have hslope_eq : ∀ T : Finset (Fin n), pumpSlope f ref T = U.sup' hU (fun β ↦ cSum β T) :=
    fun T ↦ pumpSlope_eq_of_hasLinearSlope (hslope T)
  have hdecomp : ∀ T : Finset (Fin n),
      IsDecomposable f ref T ↔ ∃ β ∈ U, ∀ k ∈ T, c β k = pumpSlope f ref {k} := by
    intro T
    rw [isDecomposable_iff, hslope_eq T]
    have hsingle : ∀ k : Fin n, pumpSlope f ref {k} = U.sup' hU (fun β ↦ c β k) := fun k ↦ by
      rw [hslope_eq {k}]; simp [cSum]
    constructor
    · intro heq
      obtain ⟨β, hβ, hβ_eq⟩ := Finset.exists_mem_eq_sup' hU (fun β ↦ cSum β T)
      refine ⟨β, hβ, ?_⟩
      have hle_each : ∀ k ∈ T, c β k ≤ pumpSlope f ref {k} := fun k _ ↦ by
        rw [hsingle k]
        exact Finset.le_sup' (fun β' ↦ c β' k) hβ
      have hsum_eq : ∑ k ∈ T, c β k = ∑ k ∈ T, pumpSlope f ref {k} := by
        rw [← heq]; exact hβ_eq.symm
      exact (Finset.sum_eq_sum_iff_of_le hle_each).mp hsum_eq
    · rintro ⟨β, hβ, hdom⟩
      apply le_antisymm
      · refine Finset.sup'_le hU _ fun β' hβ' ↦ ?_
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [hsingle k]
        exact Finset.le_sup' (fun β'' ↦ c β'' k) hβ'
      · have h1 : ∑ k ∈ T, pumpSlope f ref {k} = cSum β T := by
          simp only [cSum]
          exact Finset.sum_congr rfl fun k hk ↦ (hdom k hk).symm
        rw [h1]
        exact Finset.le_sup' (fun β' ↦ cSum β' T) hβ
  exact ⟨hlin, hU, c, hslope_eq, hdecomp⟩

/-- **Theorem 6.1 (`thm:fin_max_plus`)**: Pumping lemma for finitely-ambiguous weighted automata
over `ℕ_{max,+}`. There exists `N > 0` such that every `n`-pumping representation `r` with all
factors `|r.v k| ≥ N` admits a linear refinement `ref` such that for any `k ≥ N` pairwise distinct
non-empty subsets `S₁, …, S_k ⊆ Fin n`, either some `S_j` is not decomposable, or there exist
`j₁ ≠ j₂` such that `{l₁, l₂}` is decomposable for all `l₁ ∈ S_{j₁}` and `l₂ ∈ S_{j₂}`. -/
theorem pumping_finAmbiguous_maxPlus {f : List α → ℕ}
    (hf : IsFinitelyAmbiguousMaxPlus (fun w ↦ (f w : WithBot ℕ))) :
    ∃ N : ℕ, 0 < N ∧ ∀ {n : ℕ} (r : PumpingRep α n),
      (∀ k : Fin n, N ≤ (r.v k).length) →
      ∃ ref : PumpingRefinement r,
        IsLinearRefinement f ref ∧
        ∀ {k : ℕ} (S : Fin k → Finset (Fin n)),
          N ≤ k → (∀ j, (S j).Nonempty) → Function.Injective S →
          (∃ j : Fin k, ¬ IsDecomposable f ref (S j)) ∨
          (∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
            ∀ l₁ ∈ S j₁, ∀ l₂ ∈ S j₂, IsDecomposable f ref {l₁, l₂}) := by
  classical
  obtain ⟨q₀, A₀, hFA₀, hfA₀⟩ := (isFinitelyAmbiguousMaxPlus_iff _).mp hf
  obtain ⟨q, A, hTrim, hAeval, hAcard⟩ := A₀.exists_trim_equiv
  have hfA : ∀ w, (f w : WithBot ℕ) = (A.eval w).untrop := fun w ↦ by rw [hfA₀ w, hAeval w]
  obtain ⟨m, hm⟩ := (WeightedAutomaton.isFinitelyAmbiguous_iff A₀).mp hFA₀
  have hFA : A.IsFinitelyAmbiguous := by
    rw [WeightedAutomaton.isFinitelyAmbiguous_iff]
    exact ⟨m, fun w ↦ by rw [hAcard w]; exact hm w⟩
  have hPA : A.IsPolynomiallyAmbiguous := hFA.isPolynomiallyAmbiguous
  obtain ⟨K, hKpos, hRamsey⟩ := exists_idempotent_word_factor
    (M := Matrix (Fin q) (Fin q) BoolSR) (fun a ↦ maxPlusToBool.mapMatrix (A.trans a))
  have hPath : ∀ (w : List α) (a b : Fin q), A.wordMatrix w a b ≠ 0 ↔ A.HasPath w a b := by
    intro w a b
    rw [← maxPlusToBool_eq_one_iff]
    exact maxPlusToBool_wordMatrix_eq_one_iff A w a b
  let N := max K (m + 1)
  refine ⟨N, by omega, fun {n} r hr ↦ ?_⟩
  have hfac : ∀ k : Fin n, ∃ x y z : List α,
      x ++ y ++ z = r.v k ∧ y ≠ [] ∧
      IsIdempotentElem ((y.map fun a ↦ maxPlusToBool.mapMatrix (A.trans a)).prod) := by
    intro k
    obtain ⟨x, y, z, hxyz, hyne, _, hidem⟩ :=
      hRamsey (r.v k) (le_trans (le_max_left K (m + 1)) (hr k))
    exact ⟨x, y, z, hxyz, hyne, hidem⟩
  choose x y z hxyz hyne hidem using hfac
  let ref : PumpingRefinement r := ⟨x, y, z, hyne, hxyz⟩
  have hr'_idem : ∀ k : Fin n, IsIdempotentMaxPlus (A.wordMatrix (ref.toPumpingRep.v k)) := by
    intro k
    rw [isIdempotentMaxPlus_iff, mapMatrix_wordMatrix, PumpingRefinement.toPumpingRep_v]
    exact hidem k
  obtain ⟨hlin, hU, c, _, hdecomp⟩ :=
    maxPlus_linear_refinement_and_decomposable A hTrim hPA hfA ref hr'_idem
  let U := runAbstractions A ref.toPumpingRep
  have hU_le_m : U.card ≤ m := by
    have hle1 := card_runAbstractions_le_acceptingRuns A hPath ref.toPumpingRep
    have hle2 : (A.acceptingRuns ref.toPumpingRep.word).card ≤ m := by
      rw [hAcard]; exact hm _
    exact le_trans hle1 hle2
  refine ⟨ref, hlin, fun {k} S hk _ _ ↦ ?_⟩
  by_cases hnot : ∃ j : Fin k, ¬ IsDecomposable f ref (S j)
  · exact Or.inl hnot
  · push Not at hnot
    right
    have hex_dom : ∀ j : Fin k, ∃ β : {u // u ∈ U},
        ∀ l ∈ S j, c β.1 l = pumpSlope f ref {l} := by
      intro j
      obtain ⟨β, hβ, hdom⟩ := (hdecomp (S j)).mp (hnot j)
      exact ⟨⟨β, hβ⟩, hdom⟩
    choose pick hpick using hex_dom
    have hcard_lt : Fintype.card {u // u ∈ U} < Fintype.card (Fin k) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      have hmk : m + 1 ≤ k := le_trans (le_max_right K (m + 1)) hk
      omega
    obtain ⟨j₁, j₂, hne, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt pick hcard_lt
    refine ⟨j₁, j₂, hne, fun l₁ hl₁ l₂ hl₂ ↦ ?_⟩
    rw [hdecomp {l₁, l₂}]
    refine ⟨(pick j₁).1, (pick j₁).2, fun l hl ↦ ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · exact hpick j₁ l hl₁
    · rw [Finset.mem_singleton.mp hl', hpeq]
      exact hpick j₂ l₂ hl₂

/-- **Theorem 6.3 (`thm:poly_max_plus`)**: Pumping lemma for polynomially-ambiguous weighted
automata over `ℕ_{max,+}`. There exist `N > 0` and `φ : ℕ → ℕ` such that every `n`-pumping
representation `r` with all factors `|r.v k| ≥ N` admits a linear refinement `ref` such that for
every partition `S₁, …, Sₘ` of `Fin n` with `m ≥ φ (maxBlockSize S)`, either some `S_j` is
decomposable, or there exists a selection set `T` for `S` that is not decomposable. -/
theorem pumping_polyAmbiguous_maxPlus {f : List α → ℕ}
    (hf : IsPolynomiallyAmbiguousMaxPlus (fun w ↦ (f w : WithBot ℕ))) :
    ∃ (N : ℕ) (φ : ℕ → ℕ), 0 < N ∧
      ∀ {n : ℕ} (r : PumpingRep α n),
        (∀ k : Fin n, N ≤ (r.v k).length) →
        ∃ ref : PumpingRefinement r,
          IsLinearRefinement f ref ∧
          ∀ {m : ℕ} (S : Fin m → Finset (Fin n)),
            IsPartition n m S → φ (maxBlockSize S) ≤ m →
            (∃ j : Fin m, IsDecomposable f ref (S j)) ∨
            (∃ T : Finset (Fin n), IsSelectionSet S T ∧ ¬ IsDecomposable f ref T) := by
  classical
  obtain ⟨q₀, A₀, hPA₀, hfA₀⟩ := (isPolynomiallyAmbiguousMaxPlus_iff _).mp hf
  obtain ⟨q, A, hTrim, hAeval, hAcard⟩ := A₀.exists_trim_equiv
  have hfA : ∀ w, (f w : WithBot ℕ) = (A.eval w).untrop := fun w ↦ by rw [hfA₀ w, hAeval w]
  have hPA : A.IsPolynomiallyAmbiguous := by
    obtain ⟨R, hR⟩ := (WeightedAutomaton.isPolynomiallyAmbiguous_iff A₀).mp hPA₀
    rw [WeightedAutomaton.isPolynomiallyAmbiguous_iff]
    exact ⟨R, fun w ↦ by rw [hAcard w]; exact hR w⟩
  obtain ⟨N, hNpos, hRamsey⟩ := exists_idempotent_word_factor
    (M := Matrix (Fin q) (Fin q) BoolSR) (fun a ↦ maxPlusToBool.mapMatrix (A.trans a))
  have hPath : ∀ (w : List α) (a b : Fin q), A.wordMatrix w a b ≠ 0 ↔ A.HasPath w a b := by
    intro w a b
    rw [← maxPlusToBool_eq_one_iff]
    exact maxPlusToBool_wordMatrix_eq_one_iff A w a b
  obtain ⟨P, hP⟩ := card_runAbstractions_le_poly A hPA maxPlusToBool maxPlusToBool_eq_zero_iff
    hPath N
  obtain ⟨φ₀, hφ₀⟩ := exists_phi_for_poly P
  let φ : ℕ → ℕ := fun L ↦ max (φ₀ L) 1
  refine ⟨N, φ, hNpos, fun {n} r hr ↦ ?_⟩
  have hfac : ∀ k : Fin n, ∃ x y z : List α,
      x ++ y ++ z = r.v k ∧ y ≠ [] ∧ y.length ≤ N ∧
      IsIdempotentElem ((y.map fun a ↦ maxPlusToBool.mapMatrix (A.trans a)).prod) :=
    fun k ↦ hRamsey (r.v k) (hr k)
  choose x y z hxyz hyne hylen hidem using hfac
  let ref : PumpingRefinement r := ⟨x, y, z, hyne, hxyz⟩
  have hr'_idem : ∀ k : Fin n, IsIdempotentMaxPlus (A.wordMatrix (ref.toPumpingRep.v k)) := by
    intro k
    rw [isIdempotentMaxPlus_iff, mapMatrix_wordMatrix, PumpingRefinement.toPumpingRep_v]
    exact hidem k
  have hr'_len : ∀ k : Fin n, (ref.toPumpingRep.v k).length ≤ N := by
    intro k; rw [PumpingRefinement.toPumpingRep_v]; exact hylen k
  obtain ⟨hlin, hU, c, _, hdecomp⟩ :=
    maxPlus_linear_refinement_and_decomposable A hTrim hPA hfA ref hr'_idem
  let U := runAbstractions A ref.toPumpingRep
  have hUcard : U.card ≤ P.eval n := hP ref.toPumpingRep hr'_len
  refine ⟨ref, hlin, fun {m} S hPart hm_ge ↦ ?_⟩
  have hm_pos : 1 ≤ m := le_trans (le_max_right _ _) hm_ge
  have hPart' := (isPartition_iff n m S).mp hPart
  by_cases hbullet1 : ∃ j : Fin m, IsDecomposable f ref (S j)
  · exact Or.inl hbullet1
  · push Not at hbullet1
    right
    let R : Fin n → Finset (Fin n → Fin q × Fin q) :=
      fun k ↦ U.filter (fun β ↦ c β k ≠ pumpSlope f ref {k})
    have hcov : ∀ j : Fin m, ∀ β ∈ U, ∃ k ∈ S j, β ∈ R k := by
      intro j β hβ
      have hnd := hbullet1 j
      rw [hdecomp (S j)] at hnd
      push Not at hnd
      obtain ⟨k, hkSj, hknd⟩ := hnd β hβ
      exact ⟨k, hkSj, Finset.mem_filter.mpr ⟨hβ, hknd⟩⟩
    let L := maxBlockSize S
    have hL2 : 2 ≤ L := by
      by_contra hlt
      have h0_ne := hPart'.1 ⟨0, by omega⟩
      have hcard_le : (S ⟨0, by omega⟩).card ≤ L := by
        rw [show L = Finset.univ.sup (fun j ↦ (S j).card) from maxBlockSize_eq S]
        exact Finset.le_sup (f := fun j ↦ (S j).card) (Finset.mem_univ _)
      have hcard_pos : 1 ≤ (S ⟨0, by omega⟩).card := Finset.card_pos.mpr h0_ne
      have hcard1 : (S ⟨0, by omega⟩).card = 1 := by omega
      obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard1
      have hdec := isDecomposable_singleton f ref k₀
      rw [← hk₀] at hdec
      exact hbullet1 ⟨0, by omega⟩ hdec
    have hbound : (L - 1) ^ m * P.eval (L * m) < L ^ m :=
      hφ₀ L hL2 m (le_trans (le_max_left _ _) hm_ge)
    obtain ⟨T, hTsel, hTcov⟩ :=
      exists_selectionSet_covering S hPart P U hUcard R hcov hL2 hbound
    refine ⟨T, hTsel, ?_⟩
    rw [hdecomp T]
    rintro ⟨β, hβ, hdom⟩
    obtain ⟨k, hkT, hkR⟩ := hTcov β hβ
    exact (Finset.mem_filter.mp hkR).2 (hdom k hkT)

end MaxPlusPumping

end Papers.arxiv_2001_06272
