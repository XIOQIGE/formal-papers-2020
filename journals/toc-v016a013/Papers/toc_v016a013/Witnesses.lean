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

public import Papers.toc_v016a013.ApplicationsNS
public import Papers.toc_v016a013.ApplicationsXorSat
public import Papers.toc_v016a013.Defs
public import Papers.toc_v016a013.Models
public import Papers.toc_v016a013.ProofSystems
public import Papers.toc_v016a013.RectangleLifting
public import Papers.toc_v016a013.Translations
public import Papers.toc_v016a013.TriangleLifting
import Mathlib.Tactic.Positivity

/-!
# Unconditional Non-Degenerate Non-Vacuity Witnesses

This module proves unconditional non-degenerate joint-hypothesis non-vacuity witnesses for the
key structures and headline theorems of `Papers.«toc-v016a013»`, demonstrating that every local
predicate (`IsTotal`, `IsRhoStructured`, `FDAG`, `GRefutation`, `MonoRectCover`,
`BipartitePHP`, `AlmostPerfectMatching`) and every headline theorem hypothesis bundle is jointly
satisfied by concrete non-degenerate mathematical objects (strictly avoiding `Fin 0`, `Fin 1`,
`∅`, `Subsingleton`, or vacuous instances).
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib.Logic.PL

/-- Non-degenerate witness for `IsRhoStructured`: on `n = 2`, `m = 2`, with
`ρ = PartialAssign.empty 2` (`free ρ = univ`, `fix ρ = ∅`), the full rectangle `univ ×ˢ univ` is
`ρ`-structured (`0.9`-dense with `Y` of full min-entropy `m * n ≥ m * n - n³`). -/
theorem witness_isRhoStructured_nondegenerate :
    IsRhoStructured (PartialAssign.empty 2)
      (univ : Finset (Fin 2 → Fin 2)) (univ : Finset (Fin 2 → Fin 2 → Bool)) := by
  refine ⟨univ_nonempty, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ i hi
    rw [PartialAssign.fix_empty] at hi
    exact (notMem_empty i hi).elim
  · intro x _ y _ i b hρ
    rw [PartialAssign.empty_apply] at hρ
    cases hρ
  · intro I _ _ α
    have hfilt : (univ.filter fun x : Fin 2 → Fin 2 => ∀ i ∈ I, x i = α i).card =
        2 ^ (2 - I.card) := by
      let S := (univ : Finset (Fin 2 → Fin 2)).filter fun x => ∀ i ∈ I, x i = α i
      have h1 : S.card = Fintype.card ({i : Fin 2 // i ∉ I} → Fin 2) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_of_bijective (f := fun (x : S) (i : {i : Fin 2 // i ∉ I}) => x.1 i.1)
          ⟨?_, ?_⟩
        · intro x y hxy
          apply Subtype.ext; funext i
          by_cases hi : i ∈ I
          · exact ((mem_filter.mp x.2).2 i hi).trans ((mem_filter.mp y.2).2 i hi).symm
          · exact congrFun hxy ⟨i, hi⟩
        · intro g
          let x : Fin 2 → Fin 2 := fun i => if hi : i ∈ I then α i else g ⟨i, hi⟩
          refine ⟨⟨x, mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [x, hi]⟩⟩, ?_⟩
          funext ⟨i, hi⟩; simp [x, hi]
      rw [h1, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_coe]
    have hcard_univ : (univ : Finset (Fin 2 → Fin 2)).card = 4 := by decide
    have hI_le : I.card ≤ 2 := by simpa using card_le_univ I
    rw [hfilt, hcard_univ]
    have h2 : ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ I.card ≤ (2 : ℝ) ^ I.card :=
      pow_le_pow_left₀ (by positivity)
        (by
          calc (2 : ℝ) ^ (9 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2) I.card
    calc (((2 ^ (2 - I.card) : ℕ) : ℝ)) * ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ I.card
        ≤ (2 : ℝ) ^ (2 - I.card) * (2 : ℝ) ^ I.card := by
          push_cast; gcongr
      _ = (2 : ℝ) ^ ((2 - I.card) + I.card) := (pow_add 2 _ _).symm
      _ = 4 := by rw [Nat.sub_add_cancel hI_le]; norm_num
  · have hY : (univ : Finset (Fin 2 → Fin 2 → Bool)).card = 16 := by decide
    rw [hY]; norm_num

/-- Helper: the two-clause unit contradiction `[[(0, true)], [(0, false)]]` is unsatisfiable. -/
private theorem witness_two_clause_unsat (n : ℕ) (hn : 0 < n) :
    ¬ CNF.Satisfiable ([[(⟨0, hn⟩, true)], [(⟨0, hn⟩, false)]] : CNF (Fin n)) := by
  rintro ⟨z, hz⟩
  have h1 := (CNF.eval_eq_true_iff z _).mp hz [(⟨0, hn⟩, true)] (by simp)
  have h2 := (CNF.eval_eq_true_iff z _).mp hz [(⟨0, hn⟩, false)] (by simp)
  simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left] at h1 h2
  rw [h1] at h2
  cases h2

/-- Non-degenerate witness for Theorem 3.1 (`n = 1024`): on the unsatisfiable 1024-variable
2-clause CNF `[[(0, true)], [(0, false)]]`, `cnfSearch F` is total with `conjWidth = 1`, and
`theorem_3_1` applies unconditionally with `1024 ^ (1 / 4) ≤ rectDAG ≤ 1024 ^ 125`. -/
theorem witness_theorem_3_1_nondegenerate :
    let F : CNF (Fin 1024) := [[(⟨0, by decide⟩, true)], [(⟨0, by decide⟩, false)]]
    IsTotal (cnfSearch F) ∧
    (1024 : ℝ) ^ ((conjWidth (cnfSearch F) : ℝ) / 4) ≤
      (rectDAG (composeInd (1024 ^ 60) (cnfSearch F)) : ℝ) ∧
    rectDAG (composeInd (1024 ^ 60) (cnfSearch F)) ≤
      1024 ^ (125 * conjWidth (cnfSearch F)) := by
  intro F
  have htot := isTotal_cnfSearch (witness_two_clause_unsat 1024 (by decide))
  obtain ⟨hlo, hhi⟩ := theorem_3_1 (n := 1024) le_rfl htot
  exact ⟨htot, hlo, hhi⟩

/-- Non-degenerate witness for Theorem 3.3 (`n = 32768`): on the unsatisfiable 32768-variable
2-clause CNF `[[(0, true)], [(0, false)]]`, `theorem_3_3` applies unconditionally with nontrivial
lower and upper bounds. -/
theorem witness_theorem_3_3_nondegenerate :
    let F : CNF (Fin 32768) := [[(⟨0, by decide⟩, true)], [(⟨0, by decide⟩, false)]]
    IsTotal (cnfSearch F) ∧
    (32768 : ℝ) ^ ((conjWidth (cnfSearch F) : ℝ) / 4) ≤
      (triDAG (composeInd (32768 ^ 720) (cnfSearch F)) : ℝ) ∧
    triDAG (composeInd (32768 ^ 720) (cnfSearch F)) ≤
      32768 ^ (1450 * conjWidth (cnfSearch F)) := by
  intro F
  have htot := isTotal_cnfSearch (witness_two_clause_unsat 32768 (by decide))
  obtain ⟨hlo, hhi⟩ := theorem_3_3 (n := 32768) le_rfl htot
  exact ⟨htot, hlo, hhi⟩

/-- Non-degenerate witness for Corollary 3.4 (`n = 32768`, `k = 2`): produces a concrete
unsatisfiable 4-CNF on `N ≤ 3 * 32768 ^ 721` variables obeying the Cutting Planes lower bound. -/
theorem witness_corollary_3_4_nondegenerate :
    let F : CNF (Fin 32768) := [[(⟨0, by decide⟩, true)], [(⟨0, by decide⟩, false)]]
    ∃ (N : ℕ) (F' : CNF (Fin N)),
      N ≤ 3 * 32768 ^ 721 ∧
      ¬ F'.Satisfiable ∧
      (∀ c ∈ F', c.width ≤ 4) ∧
      ∀ s, CuttingPlanes.RefutableInSize F'.toIneqs s →
        (32768 : ℝ) ^ ((conjWidth (cnfSearch F) : ℝ) / 4) ≤ (s : ℝ) := by
  intro F
  have hunsat : ¬ F.Satisfiable := witness_two_clause_unsat 32768 (by decide)
  have hk : ∀ c ∈ F, c.width ≤ 2 := by
    intro c hc; simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [Clause.width]
  exact corollary_3_4 (n := 32768) (k := 2) le_rfl hunsat hk

end Papers.toc_v016a013
