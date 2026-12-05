module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Gwinner, Marcin Briański, Wojciech
   Burkot, Łukasz Czerwiński, Vladyslav Hlembotskyi, "Benchmarking 16-element quantum search
   algorithms on superconducting quantum processors", arXiv:2007.06539,
   https://arxiv.org/abs/2007.06539. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_06539.SearchAlgorithms
public import Papers.arxiv_2007_06539.VigoOracles

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End IBM Q Vigo Compiled 16-Element Search Benchmarks (`arXiv:2007.06539`)

This module constructs and verifies all five end-to-end 5-qubit benchmark circuits compiled for
IBM Q Vigo (`fig:topology`, `Fig:various`, `fig:efficiency`, `main.tex:436, 537, 590, 718, 733,
845-853, 936-946`), using exclusively single-qubit gates and native `CNOT`s on `vigoGraph`:

1. `vigoTwoQubitDiffusorCircuit z`: `12` `CNOT`s, `p_succ = 1 / 4`.
2. `vigoThreeQubitDiffusorCircuit z`: `24` `CNOT`s, `p_succ = 25 / 64`.
3. `vigoTwoStepD2Circuit z`: `26` `CNOT`s, `p_succ = 25 / 64`.
4. `vigoGroverFourQubitCircuit z` (`fig:topology`): `28` `CNOT`s, `p_succ = 121 / 256`.
5. `vigoFullD2Circuit z`: `38` `CNOT`s, `p_succ = 49 / 64`.

It concludes with `vigo_benchmark_summary` (packaging the full `(twoQubitCount, p_succ)` table
for every marked element `z : Fin 4 → Bool`) and `vigo_benchmark_nondegenerate_witness`
(inhabiting all topology, bond-rank, gate-count, and classical-advantage properties jointly at
`z₀ = 1010`).
-/

public section

namespace Papers.arxiv_2007_06539

open Matrix Finset Cslib.Quantum Cslib.Circuits.Frontier

/-! ### 1. Local-diffusion state evaluations for Vigo's `(q_3,q_4)` then `(q_0,q_2)` blocks -/

private theorem sum_fin2_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    ∑ b : Fin 2 → Bool, f b =
      f (fun i ↦ if i = 0 then false else false) +
      f (fun i ↦ if i = 0 then false else true) +
      f (fun i ↦ if i = 0 then true else false) +
      f (fun i ↦ if i = 0 then true else true) := by
  let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun b ↦ (b 0, b 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun b ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv eqv _ (fun p ↦ f (fun i ↦ if i = 0 then p.1 else p.2))
    (fun b ↦ congrArg f (eqv.left_inv b).symm), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  abel

private noncomputable def vigoD2Step1 (z : Fin 4 → Bool) : Qubits 4 :=
  unitaryEquiv (place (wire2 (2 : Fin 4) 3 (by decide)) (diffusionGate 2) * singlePhaseOracle z)
    (uniformState 4)

private noncomputable def vigoD2Step2 (z : Fin 4 → Bool) : Qubits 4 :=
  unitaryEquiv (place (wire2 (0 : Fin 4) 1 (by decide)) (diffusionGate 2) * singlePhaseOracle z)
    (vigoD2Step1 z)

private noncomputable def vigoD2Step3 (z : Fin 4 → Bool) : Qubits 4 :=
  unitaryEquiv (place (wire2 (2 : Fin 4) 3 (by decide)) (diffusionGate 2) * singlePhaseOracle z)
    (vigoD2Step2 z)

private theorem vigoD2Step1_apply (z y : Fin 4 → Bool) :
    (vigoD2Step1 z).ofLp y =
      if y = z then (1 / 2 : ℂ) else if y 0 = z 0 ∧ y 1 = z 1 then 0 else (1 / 4 : ℂ) := by
  rw [vigoD2Step1, singleStepPartialDiffuser_apply]
  have hsqrt : Real.sqrt ((2 ^ 4 : ℕ) : ℝ) = 4 := by
    rw [show ((2 ^ 4 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hoff :
      AgreeOff (wire2 (2 : Fin 4) 3 (by decide)) y z ↔ (y 0 = z 0 ∧ y 1 = z 1) := by
    constructor
    · intro h
      refine ⟨h 0 fun i hi ↦ by fin_cases i <;> simp [wire2_zero, wire2_one] at hi,
        h 1 fun i hi ↦ by fin_cases i <;> simp [wire2_zero, wire2_one] at hi⟩
    · rintro ⟨h0, h1⟩ j hj
      fin_cases j
      · exact h0
      · exact h1
      · exact absurd (wire2_zero (2 : Fin 4) 3 (by decide)) (hj 0)
      · exact absurd (wire2_one (2 : Fin 4) 3 (by decide)) (hj 1)
  rw [hsqrt]
  by_cases hyz : y = z
  · rw [ite_eq_left hyz, ite_eq_left hyz]; norm_num
  · rw [ite_eq_right hyz, ite_eq_right hyz, if_congr hoff rfl rfl]
    split_ifs <;> norm_num

private theorem glue_wire01_eval (b : Fin 2 → Bool) (y : Fin 4 → Bool) :
    glue (wire2 (0 : Fin 4) 1 (by decide)) b y 0 = b 0 ∧
    glue (wire2 (0 : Fin 4) 1 (by decide)) b y 1 = b 1 ∧
    glue (wire2 (0 : Fin 4) 1 (by decide)) b y 2 = y 2 ∧
    glue (wire2 (0 : Fin 4) 1 (by decide)) b y 3 = y 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [wire2_zero] using glue_apply_emb (wire2 (0 : Fin 4) 1 (by decide)) b y 0
  · simpa [wire2_one] using glue_apply_emb (wire2 (0 : Fin 4) 1 (by decide)) b y 1
  · exact glue_of_not _ b y fun i ↦ by fin_cases i <;> simp [wire2_zero, wire2_one]
  · exact glue_of_not _ b y fun i ↦ by fin_cases i <;> simp [wire2_zero, wire2_one]

private theorem glue_wire23_eval (b : Fin 2 → Bool) (y : Fin 4 → Bool) :
    glue (wire2 (2 : Fin 4) 3 (by decide)) b y 0 = y 0 ∧
    glue (wire2 (2 : Fin 4) 3 (by decide)) b y 1 = y 1 ∧
    glue (wire2 (2 : Fin 4) 3 (by decide)) b y 2 = b 0 ∧
    glue (wire2 (2 : Fin 4) 3 (by decide)) b y 3 = b 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact glue_of_not _ b y fun i ↦ by fin_cases i <;> simp [wire2_zero, wire2_one]
  · exact glue_of_not _ b y fun i ↦ by fin_cases i <;> simp [wire2_zero, wire2_one]
  · simpa [wire2_zero] using glue_apply_emb (wire2 (2 : Fin 4) 3 (by decide)) b y 0
  · simpa [wire2_one] using glue_apply_emb (wire2 (2 : Fin 4) 3 (by decide)) b y 1

private theorem fin4_eq_iff (u v : Fin 4 → Bool) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩; funext i; fin_cases i <;> assumption

private theorem vigoD2Step2_apply (z y : Fin 4 → Bool) :
    (vigoD2Step2 z).ofLp y =
      if y 2 = z 2 ∧ y 3 = z 3 then
        if y 0 = z 0 ∧ y 1 = z 1 then (5 / 8 : ℂ) else (-1 / 8 : ℂ)
      else
        if y 0 = z 0 ∧ y 1 = z 1 then (3 / 8 : ℂ) else (1 / 8 : ℂ) := by
  rw [vigoD2Step2, unitaryEquiv_mul, unitaryEquiv_place_diffusionGate_apply]
  simp only [unitaryEquiv_singlePhaseOracle_apply, vigoD2Step1_apply, sum_fin2_bool,
    fin4_eq_iff]
  have hgl (a b : Bool) := glue_wire01_eval (fun i : Fin 2 ↦ if i = 0 then a else b) y
  simp only [(hgl false false).1, (hgl false false).2.1, (hgl false false).2.2.1,
    (hgl false false).2.2.2, (hgl false true).1, (hgl false true).2.1, (hgl false true).2.2.1,
    (hgl false true).2.2.2, (hgl true false).1, (hgl true false).2.1, (hgl true false).2.2.1,
    (hgl true false).2.2.2, (hgl true true).1, (hgl true true).2.1, (hgl true true).2.2.1,
    (hgl true true).2.2.2, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  cases hz0 : z 0 <;> cases hz1 : z 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    by_cases h23 : y 2 = z 2 ∧ y 3 = z 3 <;>
    simp [h23] <;> norm_num

private theorem vigoD2Step3_apply (z y : Fin 4 → Bool) :
    (vigoD2Step3 z).ofLp y =
      if y 0 = z 0 ∧ y 1 = z 1 then
        if y 2 = z 2 ∧ y 3 = z 3 then (7 / 8 : ℂ) else (-1 / 8 : ℂ)
      else
        if y 2 = z 2 ∧ y 3 = z 3 then (1 / 4 : ℂ) else 0 := by
  rw [vigoD2Step3, unitaryEquiv_mul, unitaryEquiv_place_diffusionGate_apply]
  simp only [unitaryEquiv_singlePhaseOracle_apply, vigoD2Step2_apply, sum_fin2_bool,
    fin4_eq_iff]
  have hgl (a b : Bool) := glue_wire23_eval (fun i : Fin 2 ↦ if i = 0 then a else b) y
  simp only [(hgl false false).1, (hgl false false).2.1, (hgl false false).2.2.1,
    (hgl false false).2.2.2, (hgl false true).1, (hgl false true).2.1, (hgl false true).2.2.1,
    (hgl false true).2.2.2, (hgl true false).1, (hgl true false).2.1, (hgl true false).2.2.1,
    (hgl true false).2.2.2, (hgl true true).1, (hgl true true).2.1, (hgl true true).2.2.1,
    (hgl true true).2.2.2, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  cases hz2 : z 2 <;> cases hz3 : z 3 <;> cases hy2 : y 2 <;> cases hy3 : y 3 <;>
    by_cases h01 : y 0 = z 0 ∧ y 1 = z 1 <;>
    simp [h01] <;> norm_num

/-! ### 2. Shared 5-qubit diffusor evaluation helpers -/

private theorem eval_vigoAdjDiff_eq (ψ : Qubits 5) :
    (Circuit.mapWires vigoAdjDiffEmb diffusorAdjCircuit).eval ψ =
      (-1 : ℂ) • unitaryEquiv (place vigoAdjDiffEmb (diffusionGate 2)) ψ := by
  have hdiff_mat :
      (diffusorAdjCircuit.matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
        (-1 : ℂ) • (diffusionGate 2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
    ext a b
    have hx := congrFun (congrArg WithLp.ofLp (diffusorAdjCircuit_eval (ket b))) a
    simpa [Circuit.eval_ket_apply, unitaryEquiv_apply, mulVec, dotProduct, ket_apply,
      PiLp.smul_apply, smul_eq_mul] using hx
  change unitaryEquiv (Circuit.mapWires vigoAdjDiffEmb diffusorAdjCircuit).matrix ψ = _
  rw [circuit_mapWires_matrix]
  ext a
  rw [unitaryEquiv_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul,
    unitaryEquiv_apply, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [place_apply, place_apply, hdiff_mat]
  split_ifs <;> simp

private theorem eval_vigoHadamard_init :
    (Circuit.mapWires vigoDataEmb (hadamardLayer 4)).eval
        (liftVigoZero (ket (fun _ : Fin 4 ↦ false))) =
      liftVigoZero (uniformState 4) := by
  change unitaryEquiv (Circuit.mapWires vigoDataEmb (hadamardLayer 4)).matrix _ = _
  rw [circuit_mapWires_matrix, eval_place_vigoDataEmb_liftVigoZero]
  congr 1; exact hadamardLayer_eval_ket_zero 4

private theorem eval_vigoDiff3_liftVigoZero (φ : Qubits 4) :
    (Circuit.mapWires vigoDiff3Emb diffusor3LineAncillaCircuit).eval (liftVigoZero φ) =
      (-1 : ℂ) • liftVigoZero
        (unitaryEquiv (place (wire3 (0 : Fin 4) 2 3 (by decide) (by decide) (by decide))
          (diffusionGate 3)) φ) := by
  have hmat_col (x : Fin 4 → Bool) (hx1 : x 1 = false) (a : Fin 4 → Bool) :
      (diffusor3LineAncillaCircuit.matrix : Matrix _ _ ℂ) a x =
        (-1 : ℂ) * (place line4DataEmb (diffusionGate 3) : Matrix _ _ ℂ) a x := by
    have hψ : ∀ w : Fin 4 → Bool, w 1 = true → (ket x).ofLp w = 0 := by
      intro w hw1; rw [ket_apply]; have : w ≠ x := fun h ↦ by rw [h, hx1] at hw1; cases hw1
      simp [this]
    have h1 := congrFun (congrArg WithLp.ofLp (diffusor3LineAncillaCircuit_eval (ket x) hψ)) a
    simpa [Circuit.eval_ket_apply, unitaryEquiv_apply, mulVec, dotProduct, ket_apply,
      PiLp.smul_apply, smul_eq_mul] using h1
  change unitaryEquiv (Circuit.mapWires vigoDiff3Emb diffusor3LineAncillaCircuit).matrix _ = _
  rw [circuit_mapWires_matrix]
  ext a
  rw [unitaryEquiv_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul]
  have hoff5 (b : Fin 5 → Bool) :
      (∀ j : Fin 5, (¬ ∃ i, vigoDiff3Emb i = j) → a j = b j) ↔ a 2 = b 2 := by
    constructor
    · intro h
      exact h 2 fun ⟨i, hi⟩ ↦ by
        fin_cases i <;>
          simp [vigoDiff3Emb_zero, vigoDiff3Emb_one, vigoDiff3Emb_two, vigoDiff3Emb_three] at hi
    · intro h j hj
      fin_cases j
      · exact absurd ⟨0, vigoDiff3Emb_zero⟩ hj
      · exact absurd ⟨1, vigoDiff3Emb_one⟩ hj
      · exact h
      · exact absurd ⟨2, vigoDiff3Emb_two⟩ hj
      · exact absurd ⟨3, vigoDiff3Emb_three⟩ hj
  have hterm (b : Fin 5 → Bool) :
      (place vigoDiff3Emb diffusor3LineAncillaCircuit.matrix : Matrix _ _ ℂ) a b *
          (liftVigoZero φ).ofLp b =
        (-1 : ℂ) *
          ((place vigoDataEmb
              (place (wire3 (0 : Fin 4) 2 3 (by decide) (by decide) (by decide))
                (diffusionGate 3)) : Matrix _ _ ℂ) a b * (liftVigoZero φ).ofLp b) := by
    by_cases hb1 : b vigoAncilla = false
    · have hb1' : (b ∘ vigoDiff3Emb) 1 = false := by
        simpa [vigoDiff3Emb_one, vigoAncilla_eq] using hb1
      rw [place_apply, if_congr (hoff5 b) rfl rfl, hmat_col _ hb1', place_apply, place_apply,
        place_apply]
      have hoff_data : (∀ j : Fin 5, (¬ ∃ i, vigoDataEmb i = j) → a j = b j) ↔ a 1 = b 1 := by
        constructor
        · intro h; exact h 1 fun ⟨i, hi⟩ ↦ vigoAncilla_not_mem_range i (by rwa [vigoAncilla_eq])
        · intro h j hj
          fin_cases j
          · exact absurd ⟨0, vigoDataEmb_zero⟩ hj
          · exact h
          · exact absurd ⟨1, vigoDataEmb_one⟩ hj
          · exact absurd ⟨2, vigoDataEmb_two⟩ hj
          · exact absurd ⟨3, vigoDataEmb_three⟩ hj
      have hoff_line :
          (∀ j : Fin 4, (¬ ∃ i, line4DataEmb i = j) →
              (a ∘ vigoDiff3Emb) j = (b ∘ vigoDiff3Emb) j) ↔ a 1 = b 1 := by
        constructor
        · intro h
          simpa [vigoDiff3Emb_one] using
            h 1 fun ⟨i, hi⟩ ↦ by
              fin_cases i <;> simp [line4DataEmb_zero, line4DataEmb_one, line4DataEmb_two] at hi
        · intro h j hj
          fin_cases j
          · exact absurd ⟨0, line4DataEmb_zero⟩ hj
          · simpa [vigoDiff3Emb_one] using h
          · exact absurd ⟨1, line4DataEmb_one⟩ hj
          · exact absurd ⟨2, line4DataEmb_two⟩ hj
      have hoff_w3 :
          (∀ j : Fin 4,
              (¬ ∃ i, wire3 (0 : Fin 4) 2 3 (by decide) (by decide) (by decide) i = j) →
                (a ∘ vigoDataEmb) j = (b ∘ vigoDataEmb) j) ↔ a 2 = b 2 := by
        constructor
        · intro h
          simpa [vigoDataEmb_one] using
            h 1 fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [wire3_zero, wire3_one, wire3_two] at hi
        · intro h j hj
          fin_cases j
          · exact absurd ⟨0, wire3_zero (0 : Fin 4) 2 3 _ _ _⟩ hj
          · simpa [vigoDataEmb_one] using h
          · exact absurd ⟨1, wire3_one (0 : Fin 4) 2 3 _ _ _⟩ hj
          · exact absurd ⟨2, wire3_two (0 : Fin 4) 2 3 _ _ _⟩ hj
      rw [if_congr hoff_line rfl rfl, if_congr hoff_data rfl rfl, if_congr hoff_w3 rfl rfl]
      have hcomp_a :
          (a ∘ vigoDiff3Emb) ∘ line4DataEmb =
            (a ∘ vigoDataEmb) ∘ wire3 (0 : Fin 4) 2 3 (by decide) (by decide) (by decide) := by
        funext i; fin_cases i <;>
          simp [vigoDiff3Emb_zero, vigoDiff3Emb_two, vigoDiff3Emb_three,
            line4DataEmb_zero, line4DataEmb_one, line4DataEmb_two,
            vigoDataEmb_zero, vigoDataEmb_two, vigoDataEmb_three, wire3_zero, wire3_one, wire3_two]
      have hcomp_b :
          (b ∘ vigoDiff3Emb) ∘ line4DataEmb =
            (b ∘ vigoDataEmb) ∘ wire3 (0 : Fin 4) 2 3 (by decide) (by decide) (by decide) := by
        funext i; fin_cases i <;>
          simp [vigoDiff3Emb_zero, vigoDiff3Emb_two, vigoDiff3Emb_three,
            line4DataEmb_zero, line4DataEmb_one, line4DataEmb_two,
            vigoDataEmb_zero, vigoDataEmb_two, vigoDataEmb_three, wire3_zero, wire3_one, wire3_two]
      rw [hcomp_a, hcomp_b]
      by_cases h2 : a 2 = b 2 <;> by_cases h1 : a 1 = b 1 <;> simp [h2, h1]
    · have h0 : (liftVigoZero φ).ofLp b = 0 := by rw [liftVigoZero_apply, ite_eq_right hb1]
      simp [h0]
  change (∑ b : Fin 5 → Bool, _) = _
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hpull := congrFun (congrArg WithLp.ofLp
    (eval_place_vigoDataEmb_liftVigoZero
      (place (wire3 (0 : Fin 4) 2 3 (by decide) (by decide) (by decide)) (diffusionGate 3)) φ)) a
  simpa [unitaryEquiv_apply, mulVec, dotProduct] using hpull

private theorem eval_vigoSepDiff_liftVigoZero (φ : Qubits 4) :
    (Circuit.mapWires vigoMargolusEmb diffusorSeparatedImprovedCircuit).eval (liftVigoZero φ) =
      (-1 : ℂ) • liftVigoZero
        (unitaryEquiv (place (wire2 (0 : Fin 4) 1 (by decide)) (diffusionGate 2)) φ) := by
  have hmat_col (x : Fin 3 → Bool) (hx1 : x 1 = false) (a : Fin 3 → Bool) :
      (diffusorSeparatedImprovedCircuit.matrix : Matrix _ _ ℂ) a x =
        (-1 : ℂ) * (place (wire2 (0 : Fin 3) 2 (by decide)) (diffusionGate 2) : Matrix _ _ ℂ)
          a x := by
    have hψ : ∀ w : Fin 3 → Bool, w 1 = true → (ket x).ofLp w = 0 := by
      intro w hw1; rw [ket_apply]; have : w ≠ x := fun h ↦ by rw [h, hx1] at hw1; cases hw1
      simp [this]
    have h1 := congrFun (congrArg WithLp.ofLp
      (diffusorSeparatedImprovedCircuit_eval (ket x) hψ)) a
    simpa [Circuit.eval_ket_apply, unitaryEquiv_apply, mulVec, dotProduct, ket_apply,
      PiLp.smul_apply, smul_eq_mul] using h1
  change unitaryEquiv
    (Circuit.mapWires vigoMargolusEmb diffusorSeparatedImprovedCircuit).matrix _ = _
  rw [circuit_mapWires_matrix]
  ext a
  rw [unitaryEquiv_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul]
  have hoff5 (b : Fin 5 → Bool) :
      (∀ j : Fin 5, (¬ ∃ i, vigoMargolusEmb i = j) → a j = b j) ↔ (a 3 = b 3 ∧ a 4 = b 4) := by
    constructor
    · intro h
      refine ⟨h 3 fun ⟨i, hi⟩ ↦ by
          fin_cases i <;>
            simp [vigoMargolusEmb_zero, vigoMargolusEmb_one, vigoMargolusEmb_two] at hi,
        h 4 fun ⟨i, hi⟩ ↦ by
          fin_cases i <;>
            simp [vigoMargolusEmb_zero, vigoMargolusEmb_one, vigoMargolusEmb_two] at hi⟩
    · rintro ⟨h3, h4⟩ j hj
      fin_cases j
      · exact absurd ⟨0, vigoMargolusEmb_zero⟩ hj
      · exact absurd ⟨1, vigoMargolusEmb_one⟩ hj
      · exact absurd ⟨2, vigoMargolusEmb_two⟩ hj
      · exact h3
      · exact h4
  have hterm (b : Fin 5 → Bool) :
      (place vigoMargolusEmb diffusorSeparatedImprovedCircuit.matrix : Matrix _ _ ℂ) a b *
          (liftVigoZero φ).ofLp b =
        (-1 : ℂ) *
          ((place vigoDataEmb
              (place (wire2 (0 : Fin 4) 1 (by decide)) (diffusionGate 2)) : Matrix _ _ ℂ) a b *
            (liftVigoZero φ).ofLp b) := by
    by_cases hb1 : b vigoAncilla = false
    · have hb1' : (b ∘ vigoMargolusEmb) 1 = false := by
        simpa [vigoMargolusEmb_one, vigoAncilla_eq] using hb1
      rw [place_apply, if_congr (hoff5 b) rfl rfl, hmat_col _ hb1', place_apply, place_apply,
        place_apply]
      have hoff_data : (∀ j : Fin 5, (¬ ∃ i, vigoDataEmb i = j) → a j = b j) ↔ a 1 = b 1 := by
        constructor
        · intro h; exact h 1 fun ⟨i, hi⟩ ↦ vigoAncilla_not_mem_range i (by rwa [vigoAncilla_eq])
        · intro h j hj
          fin_cases j
          · exact absurd ⟨0, vigoDataEmb_zero⟩ hj
          · exact h
          · exact absurd ⟨1, vigoDataEmb_one⟩ hj
          · exact absurd ⟨2, vigoDataEmb_two⟩ hj
          · exact absurd ⟨3, vigoDataEmb_three⟩ hj
      have hoff_02 :
          (∀ j : Fin 3, (¬ ∃ i, wire2 (0 : Fin 3) 2 (by decide) i = j) →
              (a ∘ vigoMargolusEmb) j = (b ∘ vigoMargolusEmb) j) ↔ a 1 = b 1 := by
        constructor
        · intro h
          simpa [vigoMargolusEmb_one] using
            h 1 fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [wire2_zero, wire2_one] at hi
        · intro h j hj
          fin_cases j
          · exact absurd ⟨0, wire2_zero (0 : Fin 3) 2 _⟩ hj
          · simpa [vigoMargolusEmb_one] using h
          · exact absurd ⟨1, wire2_one (0 : Fin 3) 2 _⟩ hj
      have hoff_01 :
          (∀ j : Fin 4, (¬ ∃ i, wire2 (0 : Fin 4) 1 (by decide) i = j) →
              (a ∘ vigoDataEmb) j = (b ∘ vigoDataEmb) j) ↔ (a 3 = b 3 ∧ a 4 = b 4) := by
        constructor
        · intro h
          have h3 : a 3 = b 3 := by
            simpa [vigoDataEmb_two] using
              h 2 fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [wire2_zero, wire2_one] at hi
          have h4 : a 4 = b 4 := by
            simpa [vigoDataEmb_three] using
              h 3 fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [wire2_zero, wire2_one] at hi
          exact ⟨h3, h4⟩
        · rintro ⟨h3, h4⟩ j hj
          fin_cases j
          · exact absurd ⟨0, wire2_zero (0 : Fin 4) 1 _⟩ hj
          · exact absurd ⟨1, wire2_one (0 : Fin 4) 1 _⟩ hj
          · simpa [vigoDataEmb_two] using h3
          · simpa [vigoDataEmb_three] using h4
      rw [if_congr hoff_02 rfl rfl, if_congr hoff_data rfl rfl, if_congr hoff_01 rfl rfl]
      have hcomp_a :
          (a ∘ vigoMargolusEmb) ∘ wire2 (0 : Fin 3) 2 (by decide) =
            (a ∘ vigoDataEmb) ∘ wire2 (0 : Fin 4) 1 (by decide) := by
        funext i; fin_cases i <;>
          simp [vigoMargolusEmb_zero, vigoMargolusEmb_two, wire2_zero, wire2_one,
            vigoDataEmb_zero, vigoDataEmb_one]
      have hcomp_b :
          (b ∘ vigoMargolusEmb) ∘ wire2 (0 : Fin 3) 2 (by decide) =
            (b ∘ vigoDataEmb) ∘ wire2 (0 : Fin 4) 1 (by decide) := by
        funext i; fin_cases i <;>
          simp [vigoMargolusEmb_zero, vigoMargolusEmb_two, wire2_zero, wire2_one,
            vigoDataEmb_zero, vigoDataEmb_one]
      rw [hcomp_a, hcomp_b]
      by_cases h34 : a 3 = b 3 ∧ a 4 = b 4 <;> by_cases h1 : a 1 = b 1 <;> simp [h34, h1]
    · have h0 : (liftVigoZero φ).ofLp b = 0 := by rw [liftVigoZero_apply, ite_eq_right hb1]
      simp [h0]
  change (∑ b : Fin 5 → Bool, _) = _
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hpull := congrFun (congrArg WithLp.ofLp
    (eval_place_vigoDataEmb_liftVigoZero
      (place (wire2 (0 : Fin 4) 1 (by decide)) (diffusionGate 2)) φ)) a
  simpa [unitaryEquiv_apply, mulVec, dotProduct] using hpull

/-! ### 3. All five end-to-end IBM Q Vigo compiled benchmark circuits -/

/-- **Benchmark 1 (`Fig:various` top-right, `main.tex:537, 733`)**: 1-step search with 2-qubit
diffusor on `(q_3, q_4)` using partial uncompute (`11 + 1 = 12` `CNOT`s). -/
noncomputable def vigoTwoQubitDiffusorCircuit (z : Fin 4 → Bool) : Circuit 5 :=
  Circuit.mapWires vigoDataEmb (hadamardLayer 4) ++
  oraclePartialCircuit z ++
  Circuit.mapWires vigoAdjDiffEmb diffusorAdjCircuit

/-- `vigoTwoQubitDiffusorCircuit z` uses `12` `CNOT`s (`main.tex:537, 733, 846`). -/
theorem vigoTwoQubitDiffusorCircuit_twoQubitCount (z : Fin 4 → Bool) :
    twoQubitCount (vigoTwoQubitDiffusorCircuit z) = 12 := by
  simp [vigoTwoQubitDiffusorCircuit, twoQubitCount_append, twoQubitCount_mapWires,
    twoQubitCount_hadamardLayer, oraclePartialCircuit_twoQubitCount,
    diffusorAdjCircuit_twoQubitCount]

/-- `vigoTwoQubitDiffusorCircuit z` is native-`CNOT` topology-aware for `vigoGraph`. -/
theorem vigoTwoQubitDiffusorCircuit_topologyAware (z : Fin 4 → Bool) :
    IsNativeCnotTopologyAware vigoGraph (vigoTwoQubitDiffusorCircuit z) :=
  ((mapWires_data_1q_topologyAware (hadamardLayer_arity_le_one 4)).append
      (oraclePartialCircuit_topologyAware z)).append
    (diffusorAdjCircuit_topologyAware.mapWires vigoAdjDiffEmb vigoAdjDiff_hom)

/-- **End-to-end correctness of `vigoTwoQubitDiffusorCircuit z`**: exact marginal measurement
distribution on `(q_0, q_2, q_3, q_4)` (`1 / 4` at `z`, `0` on the same `(q_0, q_2)` block,
`1 / 16` elsewhere). -/
theorem vigoTwoQubitDiffusorCircuit_prob (z y : Fin 4 → Bool) :
    marginalProb vigoDataEmb ((vigoTwoQubitDiffusorCircuit z).run (fun _ ↦ false)) y =
      if y = z then 1 / 4 else if y 0 = z 0 ∧ y 1 = z 1 then 0 else 1 / 16 := by
  rw [Circuit.run, ket_zero_eq_liftVigoZero, vigoTwoQubitDiffusorCircuit, Circuit.eval_append,
    Circuit.eval_append, eval_vigoHadamard_init, oraclePartialCircuit_eval, eval_vigoAdjDiff_eq,
    marginalProb_smul_neg_one,
    eval_place_vigoAdjDiff_liftVigoAnc (ancPrefix z) (ancPrefix_eq_of_eq z),
    marginalProb_vigoDataEmb_liftVigoAnc, ← unitaryEquiv_mul]
  change ‖(vigoD2Step1 z).ofLp y‖ ^ 2 = _
  rw [vigoD2Step1_apply]
  split_ifs <;> norm_num

/-- **Benchmark 2 (`Fig:various` bottom-right, `main.tex:718, 853`)**: 1-step search with 3-qubit
diffusor on `(q_0, q_3, q_4)` using ancilla `q_1 = |0⟩` (`14 + 10 = 24` `CNOT`s). -/
noncomputable def vigoThreeQubitDiffusorCircuit (z : Fin 4 → Bool) : Circuit 5 :=
  Circuit.mapWires vigoDataEmb (hadamardLayer 4) ++
  oracleWithAncillaCircuit z ++
  Circuit.mapWires vigoDiff3Emb diffusor3LineAncillaCircuit

/-- `vigoThreeQubitDiffusorCircuit z` uses `24` `CNOT`s (`main.tex:718, 853`). -/
theorem vigoThreeQubitDiffusorCircuit_twoQubitCount (z : Fin 4 → Bool) :
    twoQubitCount (vigoThreeQubitDiffusorCircuit z) = 24 := by
  simp [vigoThreeQubitDiffusorCircuit, twoQubitCount_append, twoQubitCount_mapWires,
    twoQubitCount_hadamardLayer, oracleWithAncillaCircuit_twoQubitCount,
    diffusor3LineAncillaCircuit_twoQubitCount]

/-- `vigoThreeQubitDiffusorCircuit z` is native-`CNOT` topology-aware for `vigoGraph`. -/
theorem vigoThreeQubitDiffusorCircuit_topologyAware (z : Fin 4 → Bool) :
    IsNativeCnotTopologyAware vigoGraph (vigoThreeQubitDiffusorCircuit z) :=
  ((mapWires_data_1q_topologyAware (hadamardLayer_arity_le_one 4)).append
      (oracleWithAncillaCircuit_topologyAware z)).append
    (diffusor3LineAncillaCircuit_topologyAware.mapWires vigoDiff3Emb vigoDiff3_hom)

/-- **End-to-end correctness of `vigoThreeQubitDiffusorCircuit z`**: exact marginal measurement
distribution on `(q_0, q_2, q_3, q_4)` (`25 / 64` at `z`, `1 / 64` when `y 1 = z 1 ∧ y ≠ z`,
`1 / 16` when `y 1 ≠ z 1`). -/
theorem vigoThreeQubitDiffusorCircuit_prob (z y : Fin 4 → Bool) :
    marginalProb vigoDataEmb ((vigoThreeQubitDiffusorCircuit z).run (fun _ ↦ false)) y =
      if y = z then 25 / 64 else if y 1 = z 1 then 1 / 64 else 1 / 16 := by
  rw [Circuit.run, ket_zero_eq_liftVigoZero, vigoThreeQubitDiffusorCircuit, Circuit.eval_append,
    Circuit.eval_append, eval_vigoHadamard_init, oracleWithAncillaCircuit_eval,
    eval_vigoDiff3_liftVigoZero, marginalProb_smul_neg_one, liftVigoZero_eq,
    marginalProb_vigoDataEmb_liftVigoAnc, ← unitaryEquiv_mul, singleStepPartialDiffuser_prob]
  have hoff :
      AgreeOff (wire3 (0 : Fin 4) 2 3 (by decide) (by decide) (by decide)) y z ↔ y 1 = z 1 := by
    constructor
    · intro h; exact h 1 fun i hi ↦ by fin_cases i <;> simp [wire3_zero, wire3_one, wire3_two] at hi
    · intro h j hj
      fin_cases j
      · exact absurd (wire3_zero (0 : Fin 4) 2 3 _ _ _) (hj 0)
      · exact h
      · exact absurd (wire3_one (0 : Fin 4) 2 3 _ _ _) (hj 1)
      · exact absurd (wire3_two (0 : Fin 4) 2 3 _ _ _) (hj 2)
  by_cases hyz : y = z
  · rw [ite_eq_left hyz, ite_eq_left hyz]; norm_num
  · rw [ite_eq_right hyz, ite_eq_right hyz, if_congr hoff rfl rfl]
    split_ifs <;> norm_num

/-- **Benchmark 3 (`Fig:various` top-left, `main.tex:436, 733, 849`)**: 2-step prefix of
`D_2(2, 2)` on IBM Q Vigo using partial uncompute (`11 + 1 + 11 + 3 = 26` `CNOT`s). -/
noncomputable def vigoTwoStepD2Circuit (z : Fin 4 → Bool) : Circuit 5 :=
  vigoTwoQubitDiffusorCircuit z ++
  oracleSecondCallUncomputeCircuit z ++
  Circuit.mapWires vigoMargolusEmb diffusorSeparatedImprovedCircuit

/-- `vigoTwoStepD2Circuit z` uses `26` `CNOT`s (`main.tex:436, 849`). -/
theorem vigoTwoStepD2Circuit_twoQubitCount (z : Fin 4 → Bool) :
    twoQubitCount (vigoTwoStepD2Circuit z) = 26 := by
  simp [vigoTwoStepD2Circuit, twoQubitCount_append, twoQubitCount_mapWires,
    vigoTwoQubitDiffusorCircuit_twoQubitCount, oracleSecondCallUncomputeCircuit_twoQubitCount,
    diffusorSeparatedImprovedCircuit_twoQubitCount]

/-- `vigoTwoStepD2Circuit z` is native-`CNOT` topology-aware for `vigoGraph`. -/
theorem vigoTwoStepD2Circuit_topologyAware (z : Fin 4 → Bool) :
    IsNativeCnotTopologyAware vigoGraph (vigoTwoStepD2Circuit z) :=
  ((vigoTwoQubitDiffusorCircuit_topologyAware z).append
      (oracleSecondCallUncomputeCircuit_topologyAware z)).append
    (diffusorSeparatedImprovedCircuit_topologyAware.mapWires vigoMargolusEmb vigoMargolus_hom)

private theorem vigoTwoStepD2Circuit_run_eq (z : Fin 4 → Bool) :
    (vigoTwoStepD2Circuit z).run (fun _ ↦ false) = liftVigoZero (vigoD2Step2 z) := by
  rw [Circuit.run, ket_zero_eq_liftVigoZero, vigoTwoStepD2Circuit, vigoTwoQubitDiffusorCircuit,
    Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    eval_vigoHadamard_init, oraclePartialCircuit_eval, eval_vigoAdjDiff_eq,
    eval_place_vigoAdjDiff_liftVigoAnc (ancPrefix z) (ancPrefix_eq_of_eq z), ← unitaryEquiv_mul]
  change (Circuit.mapWires vigoMargolusEmb diffusorSeparatedImprovedCircuit).eval
      ((oracleSecondCallUncomputeCircuit z).eval
        ((-1 : ℂ) • liftVigoAnc (ancPrefix z) (vigoD2Step1 z))) = _
  rw [map_smul, oracleSecondCallUncomputeCircuit_eval, map_smul, eval_vigoSepDiff_liftVigoZero,
    smul_smul, ← unitaryEquiv_mul]
  simp [vigoD2Step2]

/-- **End-to-end correctness of `vigoTwoStepD2Circuit z`**: exact marginal measurement distribution
on `(q_0, q_2, q_3, q_4)` (`25 / 64` at `z`, `9 / 64` on the 3 states with `(y 0, y 1) = (z 0,
z 1)` and `y ≠ z`, `1 / 64` on the 12 remaining states). -/
theorem vigoTwoStepD2Circuit_prob (z y : Fin 4 → Bool) :
    marginalProb vigoDataEmb ((vigoTwoStepD2Circuit z).run (fun _ ↦ false)) y =
      if y = z then 25 / 64 else if y 0 = z 0 ∧ y 1 = z 1 then 9 / 64 else 1 / 64 := by
  rw [vigoTwoStepD2Circuit_run_eq, liftVigoZero_eq, marginalProb_vigoDataEmb_liftVigoAnc,
    vigoD2Step2_apply, if_congr (fin4_eq_iff y z) rfl rfl]
  by_cases h01 : y 0 = z 0 ∧ y 1 = z 1 <;> by_cases h23 : y 2 = z 2 ∧ y 3 = z 3 <;>
    simp [h01, h23] <;> norm_num

/-- **Benchmark 4 (`fig:topology`, `Fig:various` bottom-left, `main.tex:590, 733, 936-946`)**:
1-step 4-qubit Grover's algorithm on IBM Q Vigo (`14 + 14 = 28` `CNOT`s). -/
noncomputable def vigoGroverFourQubitCircuit (z : Fin 4 → Bool) : Circuit 5 :=
  Circuit.mapWires vigoDataEmb (hadamardLayer 4) ++
  oracleWithAncillaCircuit z ++
  Circuit.mapWires vigoDataEmb (hadamardLayer 4) ++
  Circuit.mapWires vigoDataEmb (xMaskCircuit fun _ ↦ true) ++
  ccczWithAncillaCircuit ++
  Circuit.mapWires vigoDataEmb (xMaskCircuit fun _ ↦ true) ++
  Circuit.mapWires vigoDataEmb (hadamardLayer 4)

/-- `vigoGroverFourQubitCircuit z` uses `28` `CNOT`s (`main.tex:590, 733, 845`). -/
theorem vigoGroverFourQubitCircuit_twoQubitCount (z : Fin 4 → Bool) :
    twoQubitCount (vigoGroverFourQubitCircuit z) = 28 := by
  simp [vigoGroverFourQubitCircuit, twoQubitCount_append, twoQubitCount_mapWires,
    twoQubitCount_hadamardLayer, twoQubitCount_xMaskCircuit,
    oracleWithAncillaCircuit_twoQubitCount, ccczWithAncillaCircuit_twoQubitCount]

/-- `vigoGroverFourQubitCircuit z` is native-`CNOT` topology-aware for `vigoGraph`. -/
theorem vigoGroverFourQubitCircuit_topologyAware (z : Fin 4 → Bool) :
    IsNativeCnotTopologyAware vigoGraph (vigoGroverFourQubitCircuit z) :=
  ((((((mapWires_data_1q_topologyAware (hadamardLayer_arity_le_one 4)).append
        (oracleWithAncillaCircuit_topologyAware z)).append
        (mapWires_data_1q_topologyAware (hadamardLayer_arity_le_one 4))).append
        (mapWires_data_1q_topologyAware (xMaskCircuit_arity_le_one _))).append
        ccczWithAncillaCircuit_topologyAware).append
        (mapWires_data_1q_topologyAware (xMaskCircuit_arity_le_one _))).append
    (mapWires_data_1q_topologyAware (hadamardLayer_arity_le_one 4))

/-- **End-to-end correctness of `vigoGroverFourQubitCircuit z` (`fig:topology`)**: exact marginal
measurement distribution on `(q_0, q_2, q_3, q_4)` (`121 / 256` at `z`, `9 / 256` elsewhere). -/
theorem vigoGroverFourQubitCircuit_prob (z y : Fin 4 → Bool) :
    marginalProb vigoDataEmb ((vigoGroverFourQubitCircuit z).run (fun _ ↦ false)) y =
      if y = z then 121 / 256 else 9 / 256 := by
  have hcccz_eq : ccczGate = singlePhaseOracle (fun _ : Fin 4 ↦ true) := by
    apply Subtype.ext; ext a b
    rw [ccczGate_apply, singlePhaseOracle_apply]
    have hiff : (b = fun _ : Fin 4 ↦ true) ↔ (b 0 && b 1 && b 2 && b 3) = true := by
      constructor
      · rintro rfl; rfl
      · intro h; simp only [Bool.and_eq_true] at h
        funext i; fin_cases i <;> tauto
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]; exact if_congr hiff.symm rfl rfl
    · simp [hab]
  have hmap_eval (C : Circuit 4) (φ : Qubits 4) :
      (Circuit.mapWires vigoDataEmb C).eval (liftVigoZero φ) =
        liftVigoZero (unitaryEquiv C.matrix φ) := by
    change unitaryEquiv (Circuit.mapWires vigoDataEmb C).matrix _ = _
    rw [circuit_mapWires_matrix, eval_place_vigoDataEmb_liftVigoZero]
  rw [Circuit.run, ket_zero_eq_liftVigoZero, vigoGroverFourQubitCircuit]
  simp only [Circuit.eval_append, oracleWithAncillaCircuit_eval, hmap_eval,
    ccczWithAncillaCircuit_eval, xMaskCircuit_matrix, hcccz_eq]
  have huni :
      unitaryEquiv (hadamardLayer 4).matrix (ket (fun _ : Fin 4 ↦ false)) = uniformState 4 :=
    hadamardLayer_eval_ket_zero 4
  rw [huni, ← unitaryEquiv_mul, ← unitaryEquiv_mul, ← unitaryEquiv_mul, ← unitaryEquiv_mul,
    neg_diffusionGate_eq_hadamard_x_mcz 4]
  have hlift_neg (φ : Qubits 4) : liftVigoZero ((-1 : ℂ) • φ) = (-1 : ℂ) • liftVigoZero φ := by
    ext a; rw [PiLp.smul_apply, smul_eq_mul, liftVigoZero_apply, liftVigoZero_apply]
    split_ifs <;> simp
  rw [hlift_neg, marginalProb_smul_neg_one, liftVigoZero_eq, marginalProb_vigoDataEmb_liftVigoAnc,
    ← unitaryEquiv_mul]
  have hplace_id : place (Function.Embedding.refl (Fin 4)) (diffusionGate 4) = diffusionGate 4 := by
    apply Subtype.ext; ext a b; simp [place_apply, Function.comp_def]
  rw [← hplace_id, singleStepPartialDiffuser_prob]
  have htriv : AgreeOff (Function.Embedding.refl (Fin 4)) y z := fun j hj ↦ absurd rfl (hj j)
  by_cases hyz : y = z
  · rw [ite_eq_left hyz, ite_eq_left hyz]; norm_num
  · rw [ite_eq_right hyz, ite_eq_right hyz, ite_eq_left htriv]; norm_num

/-- **Benchmark 5 (`fig:efficiency`, `main.tex:850`)**: full 3-step `D_2(2, 2)` on IBM Q Vigo
using partial uncompute (`26 + 11 + 1 = 38` `CNOT`s). -/
noncomputable def vigoFullD2Circuit (z : Fin 4 → Bool) : Circuit 5 :=
  vigoTwoStepD2Circuit z ++
  oraclePartialCircuit z ++
  Circuit.mapWires vigoAdjDiffEmb diffusorAdjCircuit

/-- `vigoFullD2Circuit z` uses `38` `CNOT`s (`main.tex:850`). -/
theorem vigoFullD2Circuit_twoQubitCount (z : Fin 4 → Bool) :
    twoQubitCount (vigoFullD2Circuit z) = 38 := by
  simp [vigoFullD2Circuit, twoQubitCount_append, twoQubitCount_mapWires,
    vigoTwoStepD2Circuit_twoQubitCount, oraclePartialCircuit_twoQubitCount,
    diffusorAdjCircuit_twoQubitCount]

/-- `vigoFullD2Circuit z` is native-`CNOT` topology-aware for `vigoGraph`. -/
theorem vigoFullD2Circuit_topologyAware (z : Fin 4 → Bool) :
    IsNativeCnotTopologyAware vigoGraph (vigoFullD2Circuit z) :=
  ((vigoTwoStepD2Circuit_topologyAware z).append
      (oraclePartialCircuit_topologyAware z)).append
    (diffusorAdjCircuit_topologyAware.mapWires vigoAdjDiffEmb vigoAdjDiff_hom)

/-- **End-to-end correctness of `vigoFullD2Circuit z`**: exact marginal measurement distribution on
`(q_0, q_2, q_3, q_4)` (`49 / 64` at `z`, `1 / 64` on the 3 states with `(y 0, y 1) = (z 0, z 1)`
and `y ≠ z`, `1 / 16` on the 3 states with `(y 2, y 3) = (z 2, z 3)` and `y ≠ z`, and `0` on the
remaining 9 states). -/
theorem vigoFullD2Circuit_prob (z y : Fin 4 → Bool) :
    marginalProb vigoDataEmb ((vigoFullD2Circuit z).run (fun _ ↦ false)) y =
      if y 0 = z 0 ∧ y 1 = z 1 then
        if y 2 = z 2 ∧ y 3 = z 3 then 49 / 64 else 1 / 64
      else
        if y 2 = z 2 ∧ y 3 = z 3 then 1 / 16 else 0 := by
  rw [Circuit.run, vigoFullD2Circuit, Circuit.eval_append, Circuit.eval_append]
  have h2 := vigoTwoStepD2Circuit_run_eq z
  rw [Circuit.run] at h2
  rw [h2, oraclePartialCircuit_eval, eval_vigoAdjDiff_eq, marginalProb_smul_neg_one,
    eval_place_vigoAdjDiff_liftVigoAnc (ancPrefix z) (ancPrefix_eq_of_eq z),
    marginalProb_vigoDataEmb_liftVigoAnc, ← unitaryEquiv_mul]
  change ‖(vigoD2Step3 z).ofLp y‖ ^ 2 = _
  rw [vigoD2Step3_apply]
  split_ifs <;> norm_num

/-! ### 4. Master benchmark summary table and non-degenerate joint witness -/

/-- **Master IBM Q Vigo Benchmark Theorem (`Fig:various`, `fig:efficiency`, `fig:topology`)**:
for every marked element `z : Fin 4 → Bool`, all five compiled 5-qubit circuits are native-`CNOT`
topology-aware on `vigoGraph` (hence `IsTopologyAware`, `TwoLocal`, and `AllBondRankTwo`), with
exact `(twoQubitCount, p_succ)` pairs `(12, 1/4)`, `(24, 25/64)`, `(26, 25/64)`, `(28, 121/256)`,
and `(38, 49/64)`. -/
theorem vigo_benchmark_summary (z : Fin 4 → Bool) :
    (IsNativeCnotTopologyAware vigoGraph (vigoTwoQubitDiffusorCircuit z) ∧
      twoQubitCount (vigoTwoQubitDiffusorCircuit z) = 12 ∧
      marginalProb vigoDataEmb ((vigoTwoQubitDiffusorCircuit z).run (fun _ ↦ false)) z = 1 / 4) ∧
    (IsNativeCnotTopologyAware vigoGraph (vigoThreeQubitDiffusorCircuit z) ∧
      twoQubitCount (vigoThreeQubitDiffusorCircuit z) = 24 ∧
      marginalProb vigoDataEmb ((vigoThreeQubitDiffusorCircuit z).run (fun _ ↦ false)) z =
        25 / 64) ∧
    (IsNativeCnotTopologyAware vigoGraph (vigoTwoStepD2Circuit z) ∧
      twoQubitCount (vigoTwoStepD2Circuit z) = 26 ∧
      marginalProb vigoDataEmb ((vigoTwoStepD2Circuit z).run (fun _ ↦ false)) z = 25 / 64) ∧
    (IsNativeCnotTopologyAware vigoGraph (vigoGroverFourQubitCircuit z) ∧
      twoQubitCount (vigoGroverFourQubitCircuit z) = 28 ∧
      marginalProb vigoDataEmb ((vigoGroverFourQubitCircuit z).run (fun _ ↦ false)) z =
        121 / 256) ∧
    (IsNativeCnotTopologyAware vigoGraph (vigoFullD2Circuit z) ∧
      twoQubitCount (vigoFullD2Circuit z) = 38 ∧
      marginalProb vigoDataEmb ((vigoFullD2Circuit z).run (fun _ ↦ false)) z = 49 / 64) := by
  refine ⟨⟨vigoTwoQubitDiffusorCircuit_topologyAware z,
      vigoTwoQubitDiffusorCircuit_twoQubitCount z,
      by simp [vigoTwoQubitDiffusorCircuit_prob]⟩,
    ⟨vigoThreeQubitDiffusorCircuit_topologyAware z,
      vigoThreeQubitDiffusorCircuit_twoQubitCount z,
      by simp [vigoThreeQubitDiffusorCircuit_prob]⟩,
    ⟨vigoTwoStepD2Circuit_topologyAware z,
      vigoTwoStepD2Circuit_twoQubitCount z,
      by simp [vigoTwoStepD2Circuit_prob]⟩,
    ⟨vigoGroverFourQubitCircuit_topologyAware z,
      vigoGroverFourQubitCircuit_twoQubitCount z,
      by simp [vigoGroverFourQubitCircuit_prob]⟩,
    ⟨vigoFullD2Circuit_topologyAware z,
      vigoFullD2Circuit_twoQubitCount z,
      by simp [vigoFullD2Circuit_prob]⟩⟩

/-- **Non-degenerate joint witness**: for the non-trivial marked bitstring `z₀ = 1010`
(`z₀ ≠ 0000`, `z₀ ≠ 1111`), all five IBM Q Vigo circuits simultaneously satisfy
`IsTopologyAware vigoGraph`, `TwoLocal`, and `AllBondRankTwo`, with strictly increasing `CNOT`
counts `12 < 24 < 26 < 28 < 38` and marked success probabilities exceeding classical random
search `1 / 16 < 1 / 4 < 25 / 64 = 25 / 64 < 121 / 256 < 49 / 64`. -/
theorem vigo_benchmark_nondegenerate_witness :
    ∃ z₀ : Fin 4 → Bool, z₀ ≠ (fun _ ↦ false) ∧ z₀ ≠ (fun _ ↦ true) ∧
      IsTopologyAware vigoGraph (vigoTwoQubitDiffusorCircuit z₀) ∧
      TwoLocal (vigoThreeQubitDiffusorCircuit z₀) ∧
      AllBondRankTwo (vigoTwoStepD2Circuit z₀) ∧
      IsTopologyAware vigoGraph (vigoGroverFourQubitCircuit z₀) ∧
      AllBondRankTwo (vigoFullD2Circuit z₀) ∧
      twoQubitCount (vigoTwoQubitDiffusorCircuit z₀) <
        twoQubitCount (vigoThreeQubitDiffusorCircuit z₀) ∧
      twoQubitCount (vigoThreeQubitDiffusorCircuit z₀) <
        twoQubitCount (vigoTwoStepD2Circuit z₀) ∧
      twoQubitCount (vigoTwoStepD2Circuit z₀) <
        twoQubitCount (vigoGroverFourQubitCircuit z₀) ∧
      twoQubitCount (vigoGroverFourQubitCircuit z₀) <
        twoQubitCount (vigoFullD2Circuit z₀) ∧
      classicalRandomProb 4 <
        marginalProb vigoDataEmb ((vigoTwoQubitDiffusorCircuit z₀).run (fun _ ↦ false)) z₀ ∧
      marginalProb vigoDataEmb ((vigoTwoQubitDiffusorCircuit z₀).run (fun _ ↦ false)) z₀ <
        marginalProb vigoDataEmb ((vigoThreeQubitDiffusorCircuit z₀).run (fun _ ↦ false)) z₀ ∧
      marginalProb vigoDataEmb ((vigoThreeQubitDiffusorCircuit z₀).run (fun _ ↦ false)) z₀ =
        marginalProb vigoDataEmb ((vigoTwoStepD2Circuit z₀).run (fun _ ↦ false)) z₀ ∧
      marginalProb vigoDataEmb ((vigoTwoStepD2Circuit z₀).run (fun _ ↦ false)) z₀ <
        marginalProb vigoDataEmb ((vigoGroverFourQubitCircuit z₀).run (fun _ ↦ false)) z₀ ∧
      marginalProb vigoDataEmb ((vigoGroverFourQubitCircuit z₀).run (fun _ ↦ false)) z₀ <
        marginalProb vigoDataEmb ((vigoFullD2Circuit z₀).run (fun _ ↦ false)) z₀ := by
  let z₀ : Fin 4 → Bool := fun i ↦ match i with | 0 => true | 1 => false | 2 => true | 3 => false
  refine ⟨z₀, ?_, ?_,
    (vigoTwoQubitDiffusorCircuit_topologyAware z₀).isTopologyAware,
    (vigoThreeQubitDiffusorCircuit_topologyAware z₀).twoLocal,
    (vigoTwoStepD2Circuit_topologyAware z₀).allBondRankTwo,
    (vigoGroverFourQubitCircuit_topologyAware z₀).isTopologyAware,
    (vigoFullD2Circuit_topologyAware z₀).allBondRankTwo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrFun h 0; simp [z₀] at this
  · intro h; have := congrFun h 1; simp [z₀] at this
  · rw [vigoTwoQubitDiffusorCircuit_twoQubitCount, vigoThreeQubitDiffusorCircuit_twoQubitCount]
    norm_num
  · rw [vigoThreeQubitDiffusorCircuit_twoQubitCount, vigoTwoStepD2Circuit_twoQubitCount]
    norm_num
  · rw [vigoTwoStepD2Circuit_twoQubitCount, vigoGroverFourQubitCircuit_twoQubitCount]
    norm_num
  · rw [vigoGroverFourQubitCircuit_twoQubitCount, vigoFullD2Circuit_twoQubitCount]
    norm_num
  · rw [classicalRandomProb_four, vigoTwoQubitDiffusorCircuit_prob]; norm_num
  · rw [vigoTwoQubitDiffusorCircuit_prob, vigoThreeQubitDiffusorCircuit_prob]; norm_num
  · rw [vigoThreeQubitDiffusorCircuit_prob, vigoTwoStepD2Circuit_prob]; norm_num
  · rw [vigoTwoStepD2Circuit_prob, vigoGroverFourQubitCircuit_prob]; norm_num
  · rw [vigoGroverFourQubitCircuit_prob, vigoFullD2Circuit_prob]; norm_num

end Papers.arxiv_2007_06539
