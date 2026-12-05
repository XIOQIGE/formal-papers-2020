module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelly Garion, Andrew W. Cross, "Synthesis
   of CNOT-Dihedral circuits with optimal number of two qubit gates", arXiv:2006.12042 (v1),
   https://arxiv.org/abs/2006.12042v1, DOI: https://doi.org/10.22331/q-2020-12-07-369. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_12042.TwoQubitCS

/-!
# Two-Qubit 1-CX, 2-CX, and 3-CX Canonical Classes and Optimality

Formalizes Lemmas 7–9 of
`arXiv:2006.12042v1`:
- Canonical parameterizations `cx1Eval`, `cx2Eval`, `cx3Eval` and subsets `classCX1`, `classCX2`,
  `classCX3` of `cnotDihedralGroup 2 m`, together with explicit expansions via
  `localDihedralEval_two_eq`.
- Injectivity of `cx1Eval`, `cx2Eval`, `cx3Eval` (`cx1Eval_injective`, `cx2Eval_injective`,
  `cx3Eval_injective`) and exact cardinalities `8 * m ^ 3 / gcd m 2`, `8 * m ^ 3 / gcd m 2`,
  `4 * m ^ 3 / gcd m 2` (`card_classCX1`, `card_classCX2`, `card_classCX3`).
- Exhaustive normal-form reductions for `fSet 2 m 1`, `fSet 2 m 2`, and `fSet 2 m 3`, and
  exact minimal `CX`-gate counts (`classCX{1,2,3}_hasExactCXCountCS`).

## Source correspondence

Corresponds to `CNOT_Dihedral_CS_general_paper_final.tex`
(`arXiv:2006.12042v1`), Section 1 (Theorem  items 2–4, lines 197–220) and
Section 3 (Lemmas –, lines 496–694).
-/

public section

namespace Papers.arxiv_2006_12042

section LemmasCX1CX2CX3

private lemma fin2_01 : (0 : Fin 2) ≠ 1 := by decide
private lemma fin2_10 : (1 : Fin 2) ≠ 0 := by decide

/-- Canonical parameterization of the two-qubit 1-$CX$ class. -/
noncomputable def cx1Eval (m : ℕ) (dir : Bool) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) : projUnitary 2 :=
  if dir then
    localDihedralEval 2 m k l * pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 m 0 ^ (e : ℕ)
  else
    localDihedralEval 2 m k l * pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pT 2 m 1 ^ (e : ℕ)

lemma cx1Eval_def (m : ℕ) (dir : Bool) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) :
    cx1Eval m dir k l e =
      if dir then
        localDihedralEval 2 m k l * pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 m 0 ^ (e : ℕ)
      else
        localDihedralEval 2 m k l * pCX 2 (by decide : (0 : Fin 2) ≠ 1) *
          pT 2 m 1 ^ (e : ℕ) := by rfl

lemma cx1Eval_eq (m : ℕ) (dir : Bool) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) :
    cx1Eval m dir k l e =
      if dir then
        (if k 0 then pX 2 0 else 1) * (if k 1 then pX 2 1 else 1) *
          pT 2 m 0 ^ (l 0 : ℕ) * pT 2 m 1 ^ (l 1 : ℕ) *
          pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 m 0 ^ (e : ℕ)
      else
        (if k 0 then pX 2 0 else 1) * (if k 1 then pX 2 1 else 1) *
          pT 2 m 0 ^ (l 0 : ℕ) * pT 2 m 1 ^ (l 1 : ℕ) *
          pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pT 2 m 1 ^ (e : ℕ) := by
  cases dir <;> simp [cx1Eval, localDihedralEval_two_eq]

/-- Canonical 1-$CX$ class in `projUnitary 2`. -/
noncomputable def classCX1 (m : ℕ) : Set (projUnitary 2) :=
  Set.range fun p : Bool × (Fin 2 → Bool) × (Fin 2 → Fin m) × Fin (m / Nat.gcd m 2) ↦
    cx1Eval m p.1 p.2.1 p.2.2.1 p.2.2.2

lemma mem_classCX1_iff {m : ℕ} {u : projUnitary 2} :
    u ∈ classCX1 m ↔
      ∃ p : Bool × (Fin 2 → Bool) × (Fin 2 → Fin m) × Fin (m / Nat.gcd m 2),
        cx1Eval m p.1 p.2.1 p.2.2.1 p.2.2.2 = u := by rfl

/-- Canonical parameterization of the two-qubit 2-$CX$ class. -/
noncomputable def cx2Eval (m : ℕ) (dir : Bool) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) : projUnitary 2 :=
  if dir then
    localDihedralEval 2 m k l * pCX 2 (by decide : (1 : Fin 2) ≠ 0) *
      pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pT 2 m 0 ^ (e : ℕ)
  else
    localDihedralEval 2 m k l * pCX 2 (by decide : (0 : Fin 2) ≠ 1) *
      pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 m 1 ^ (e : ℕ)

lemma cx2Eval_def (m : ℕ) (dir : Bool) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) :
    cx2Eval m dir k l e =
      if dir then
        localDihedralEval 2 m k l * pCX 2 (by decide : (1 : Fin 2) ≠ 0) *
          pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pT 2 m 0 ^ (e : ℕ)
      else
        localDihedralEval 2 m k l * pCX 2 (by decide : (0 : Fin 2) ≠ 1) *
          pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 m 1 ^ (e : ℕ) := by rfl

lemma cx2Eval_eq (m : ℕ) (dir : Bool) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) :
    cx2Eval m dir k l e =
      if dir then
        (if k 0 then pX 2 0 else 1) * (if k 1 then pX 2 1 else 1) *
          pT 2 m 0 ^ (l 0 : ℕ) * pT 2 m 1 ^ (l 1 : ℕ) *
          pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pCX 2 (by decide : (0 : Fin 2) ≠ 1) *
          pT 2 m 0 ^ (e : ℕ)
      else
        (if k 0 then pX 2 0 else 1) * (if k 1 then pX 2 1 else 1) *
          pT 2 m 0 ^ (l 0 : ℕ) * pT 2 m 1 ^ (l 1 : ℕ) *
          pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pCX 2 (by decide : (1 : Fin 2) ≠ 0) *
          pT 2 m 1 ^ (e : ℕ) := by
  cases dir <;> simp [cx2Eval, localDihedralEval_two_eq]

/-- Canonical 2-$CX$ class in `projUnitary 2`. -/
noncomputable def classCX2 (m : ℕ) : Set (projUnitary 2) :=
  Set.range fun p : Bool × (Fin 2 → Bool) × (Fin 2 → Fin m) × Fin (m / Nat.gcd m 2) ↦
    cx2Eval m p.1 p.2.1 p.2.2.1 p.2.2.2

lemma mem_classCX2_iff {m : ℕ} {u : projUnitary 2} :
    u ∈ classCX2 m ↔
      ∃ p : Bool × (Fin 2 → Bool) × (Fin 2 → Fin m) × Fin (m / Nat.gcd m 2),
        cx2Eval m p.1 p.2.1 p.2.2.1 p.2.2.2 = u := by rfl

/-- Canonical parameterization of the two-qubit 3-$CX$ class. -/
noncomputable def cx3Eval (m : ℕ) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) : projUnitary 2 :=
  localDihedralEval 2 m k l * pCX 2 (by decide : (0 : Fin 2) ≠ 1) *
    pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 m 1 ^ (e : ℕ) *
    pCX 2 (by decide : (0 : Fin 2) ≠ 1)

lemma cx3Eval_def (m : ℕ) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) :
    cx3Eval m k l e =
      localDihedralEval 2 m k l * pCX 2 (by decide : (0 : Fin 2) ≠ 1) *
        pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 m 1 ^ (e : ℕ) *
        pCX 2 (by decide : (0 : Fin 2) ≠ 1) := by rfl

lemma cx3Eval_eq (m : ℕ) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) :
    cx3Eval m k l e =
      (if k 0 then pX 2 0 else 1) * (if k 1 then pX 2 1 else 1) *
        pT 2 m 0 ^ (l 0 : ℕ) * pT 2 m 1 ^ (l 1 : ℕ) *
        pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pCX 2 (by decide : (1 : Fin 2) ≠ 0) *
        pT 2 m 1 ^ (e : ℕ) * pCX 2 (by decide : (0 : Fin 2) ≠ 1) := by
  rw [cx3Eval, localDihedralEval_two_eq]

/-- Canonical 3-$CX$ class in `projUnitary 2`. -/
noncomputable def classCX3 (m : ℕ) : Set (projUnitary 2) :=
  Set.range fun p : (Fin 2 → Bool) × (Fin 2 → Fin m) × Fin (m / Nat.gcd m 2) ↦
    cx3Eval m p.1 p.2.1 p.2.2

lemma mem_classCX3_iff {m : ℕ} {u : projUnitary 2} :
    u ∈ classCX3 m ↔
      ∃ p : (Fin 2 → Bool) × (Fin 2 → Fin m) × Fin (m / Nat.gcd m 2),
        cx3Eval m p.1 p.2.1 p.2.2 = u := by rfl

lemma cx1Eval_mem_cnotDihedral (m : ℕ) (dir : Bool) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) : cx1Eval m dir k l e ∈ cnotDihedralGroup 2 m := by
  have hw := localDihedralGroup_le_cnotDihedralGroup 2 m
    (localDihedralEval_mem_localDihedralGroup 2 m k l)
  cases dir <;> simp only [cx1Eval, ite_true, ite_false, Bool.false_eq_true]
  · exact mul_mem (mul_mem hw (pCX_mem_cnotDihedralGroup 2 m fin2_01))
      (pow_mem (localDihedralGroup_le_cnotDihedralGroup 2 m (pT_mem_localDihedral 2 m 1)) _)
  · exact mul_mem (mul_mem hw (pCX_mem_cnotDihedralGroup 2 m fin2_10))
      (pow_mem (localDihedralGroup_le_cnotDihedralGroup 2 m (pT_mem_localDihedral 2 m 0)) _)

lemma cx2Eval_mem_cnotDihedral (m : ℕ) (dir : Bool) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) : cx2Eval m dir k l e ∈ cnotDihedralGroup 2 m := by
  have hw := localDihedralGroup_le_cnotDihedralGroup 2 m
    (localDihedralEval_mem_localDihedralGroup 2 m k l)
  cases dir <;> simp only [cx2Eval, ite_true, ite_false, Bool.false_eq_true]
  · exact mul_mem (mul_mem (mul_mem hw (pCX_mem_cnotDihedralGroup 2 m fin2_01))
      (pCX_mem_cnotDihedralGroup 2 m fin2_10))
      (pow_mem (localDihedralGroup_le_cnotDihedralGroup 2 m (pT_mem_localDihedral 2 m 1)) _)
  · exact mul_mem (mul_mem (mul_mem hw (pCX_mem_cnotDihedralGroup 2 m fin2_10))
      (pCX_mem_cnotDihedralGroup 2 m fin2_01))
      (pow_mem (localDihedralGroup_le_cnotDihedralGroup 2 m (pT_mem_localDihedral 2 m 0)) _)

lemma cx3Eval_mem_cnotDihedral (m : ℕ) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) : cx3Eval m k l e ∈ cnotDihedralGroup 2 m := by
  have hw := localDihedralGroup_le_cnotDihedralGroup 2 m
    (localDihedralEval_mem_localDihedralGroup 2 m k l)
  exact mul_mem (mul_mem (mul_mem (mul_mem hw (pCX_mem_cnotDihedralGroup 2 m fin2_01))
    (pCX_mem_cnotDihedralGroup 2 m fin2_10))
    (pow_mem (localDihedralGroup_le_cnotDihedralGroup 2 m (pT_mem_localDihedral 2 m 1)) _))
    (pCX_mem_cnotDihedralGroup 2 m fin2_01)

lemma classCX1_subset_cnotDihedral (m : ℕ) :
    classCX1 m ⊆ (cnotDihedralGroup 2 m : Set (projUnitary 2)) := by
  rintro u ⟨⟨dir, k, l, e⟩, rfl⟩
  exact cx1Eval_mem_cnotDihedral m dir k l e

lemma classCX2_subset_cnotDihedral (m : ℕ) :
    classCX2 m ⊆ (cnotDihedralGroup 2 m : Set (projUnitary 2)) := by
  rintro u ⟨⟨dir, k, l, e⟩, rfl⟩
  exact cx2Eval_mem_cnotDihedral m dir k l e

lemma classCX3_subset_cnotDihedral (m : ℕ) :
    classCX3 m ⊆ (cnotDihedralGroup 2 m : Set (projUnitary 2)) := by
  rintro u ⟨⟨k, l, e⟩, rfl⟩
  exact cx3Eval_mem_cnotDihedral m k l e

private lemma linearPart_local_pCX_pT (m : ℕ) {i j : Fin 2} (hij : i ≠ j)
    (k : Fin 2 → Bool) (l : Fin 2 → Fin m) (e : ℕ)
    (hmem : localDihedralEval 2 m k l * pCX 2 hij * pT 2 m j ^ e ∈ cnotDihedralGroup 2 m) :
    linearPart 2 m ⟨localDihedralEval 2 m k l * pCX 2 hij * pT 2 m j ^ e, hmem⟩ =
      cnotTransvection hij := by
  have hw := linearPart_eq_one_of_mem_localDihedral
    (localDihedralEval_mem_localDihedralGroup 2 m k l)
  have hsub : (⟨localDihedralEval 2 m k l * pCX 2 hij * pT 2 m j ^ e, hmem⟩ :
      cnotDihedralGroup 2 m) =
      ⟨localDihedralEval 2 m k l, localDihedralGroup_le_cnotDihedralGroup 2 m
        (localDihedralEval_mem_localDihedralGroup 2 m k l)⟩ *
        ⟨pCX 2 hij, pCX_mem_cnotDihedralGroup 2 m hij⟩ *
        ⟨pT 2 m j, localDihedralGroup_le_cnotDihedralGroup 2 m (pT_mem_localDihedral 2 m j)⟩ ^
          e := Subtype.ext rfl
  rw [hsub, (linearPart 2 m).map_mul, (linearPart 2 m).map_mul, (linearPart 2 m).map_pow,
    hw, linearPart_pCX, linearPart_pT, one_mul, one_pow, mul_one]

private lemma linearPart_local_pCX_pCX_pT (m : ℕ) {i j : Fin 2} (hij : i ≠ j)
    (k : Fin 2 → Bool) (l : Fin 2 → Fin m) (e : ℕ)
    (hmem : localDihedralEval 2 m k l * pCX 2 hij * pCX 2 hij.symm * pT 2 m j ^ e ∈
      cnotDihedralGroup 2 m) :
    linearPart 2 m
        ⟨localDihedralEval 2 m k l * pCX 2 hij * pCX 2 hij.symm * pT 2 m j ^ e, hmem⟩ =
      cnotTransvection hij * cnotTransvection hij.symm := by
  have hw := linearPart_eq_one_of_mem_localDihedral
    (localDihedralEval_mem_localDihedralGroup 2 m k l)
  have hsub : (⟨localDihedralEval 2 m k l * pCX 2 hij * pCX 2 hij.symm * pT 2 m j ^ e, hmem⟩ :
      cnotDihedralGroup 2 m) =
      ⟨localDihedralEval 2 m k l, localDihedralGroup_le_cnotDihedralGroup 2 m
        (localDihedralEval_mem_localDihedralGroup 2 m k l)⟩ *
        ⟨pCX 2 hij, pCX_mem_cnotDihedralGroup 2 m hij⟩ *
        ⟨pCX 2 hij.symm, pCX_mem_cnotDihedralGroup 2 m hij.symm⟩ *
        ⟨pT 2 m j, localDihedralGroup_le_cnotDihedralGroup 2 m (pT_mem_localDihedral 2 m j)⟩ ^
          e := Subtype.ext rfl
  rw [hsub, (linearPart 2 m).map_mul, (linearPart 2 m).map_mul, (linearPart 2 m).map_mul,
    (linearPart 2 m).map_pow, hw, linearPart_pCX, linearPart_pCX, linearPart_pT,
    one_mul, one_pow, mul_one]

lemma linearPart_cx1Eval (m : ℕ) (dir : Bool) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) :
    linearPart 2 m ⟨cx1Eval m dir k l e, cx1Eval_mem_cnotDihedral m dir k l e⟩ =
      if dir then cnotGL10 else cnotGL01 := by
  cases dir <;> simp only [cx1Eval, ite_true, ite_false, Bool.false_eq_true]
  · exact (linearPart_local_pCX_pT m fin2_01 k l (e : ℕ) _).trans cnotGL01_def.symm
  · exact (linearPart_local_pCX_pT m fin2_10 k l (e : ℕ) _).trans cnotGL10_def.symm

lemma linearPart_cx2Eval (m : ℕ) (dir : Bool) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) :
    linearPart 2 m ⟨cx2Eval m dir k l e, cx2Eval_mem_cnotDihedral m dir k l e⟩ =
      if dir then cnotGL10 * cnotGL01 else cnotGL01 * cnotGL10 := by
  cases dir <;> simp only [cx2Eval, ite_true, ite_false, Bool.false_eq_true]
  · rw [linearPart_local_pCX_pCX_pT m fin2_01 k l (e : ℕ) _, cnotGL01_def, cnotGL10_def]
  · rw [linearPart_local_pCX_pCX_pT m fin2_10 k l (e : ℕ) _, cnotGL01_def, cnotGL10_def]

lemma linearPart_cx3Eval (m : ℕ) (k : Fin 2 → Bool) (l : Fin 2 → Fin m)
    (e : Fin (m / Nat.gcd m 2)) :
    linearPart 2 m ⟨cx3Eval m k l e, cx3Eval_mem_cnotDihedral m k l e⟩ = swapGL := by
  have hw := linearPart_eq_one_of_mem_localDihedral
    (localDihedralEval_mem_localDihedralGroup 2 m k l)
  have hsub : (⟨cx3Eval m k l e, cx3Eval_mem_cnotDihedral m k l e⟩ :
      cnotDihedralGroup 2 m) =
      ⟨localDihedralEval 2 m k l, localDihedralGroup_le_cnotDihedralGroup 2 m
        (localDihedralEval_mem_localDihedralGroup 2 m k l)⟩ *
        ⟨pCX 2 fin2_01, pCX_mem_cnotDihedralGroup 2 m fin2_01⟩ *
        ⟨pCX 2 fin2_10, pCX_mem_cnotDihedralGroup 2 m fin2_10⟩ *
        ⟨pT 2 m 1, localDihedralGroup_le_cnotDihedralGroup 2 m (pT_mem_localDihedral 2 m 1)⟩ ^
          (e : ℕ) *
        ⟨pCX 2 fin2_01, pCX_mem_cnotDihedralGroup 2 m fin2_01⟩ :=
    Subtype.ext rfl
  rw [hsub, (linearPart 2 m).map_mul, (linearPart 2 m).map_mul, (linearPart 2 m).map_mul,
    (linearPart 2 m).map_mul, (linearPart 2 m).map_pow, hw, linearPart_pCX, linearPart_pCX,
    linearPart_pT]
  simp [swapGL_def, cnotGL01_def, cnotGL10_def]

private lemma cnotGL01_ne_cnotGL10 : cnotGL01 ≠ cnotGL10 :=
  (List.Nodup.get_inj_iff gl2_six_distinct).not.mpr
    (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩)

private lemma cnotGL01_10_ne_10_01 : cnotGL01 * cnotGL10 ≠ cnotGL10 * cnotGL01 :=
  (List.Nodup.get_inj_iff gl2_six_distinct).not.mpr
    (by decide : (⟨3, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩)

private lemma cx_tail_exp_eq_of_conj {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    {w₁ w₂ : projUnitary 2} (hw₁ : w₁ ∈ localDihedralGroup 2 m) (hw₂ : w₂ ∈ localDihedralGroup 2 m)
    {e₁ e₂ : Fin (m / Nat.gcd m 2)}
    (hconj : pCX 2 hij * pT 2 m j ^ ((e₂ : ℤ) - (e₁ : ℤ)) * pCX 2 hij = w₂⁻¹ * w₁) :
    e₁ = e₂ := by
  have hmem : pCX 2 hij * pT 2 m j ^ ((e₂ : ℤ) - (e₁ : ℤ)) * pCX 2 hij ∈
      localDihedralGroup 2 m := by
    rw [hconj]
    exact mul_mem (inv_mem hw₂) hw₁
  have hdvd := (pCX_pT_zpow_pCX_mem_localDihedral_iff hm hij _).mp hmem
  exact (fin_eq_of_sub_dvd hdvd).symm

private lemma cx1_tail_eq_imp {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    {w₁ w₂ : projUnitary 2} (hw₁ : w₁ ∈ localDihedralGroup 2 m) (hw₂ : w₂ ∈ localDihedralGroup 2 m)
    {e₁ e₂ : Fin (m / Nat.gcd m 2)}
    (heq : w₁ * pCX 2 hij * pT 2 m j ^ (e₁ : ℕ) =
      w₂ * pCX 2 hij * pT 2 m j ^ (e₂ : ℕ)) :
    e₁ = e₂ ∧ w₁ = w₂ := by
  have hconj : pCX 2 hij * pT 2 m j ^ ((e₂ : ℤ) - (e₁ : ℤ)) * pCX 2 hij = w₂⁻¹ * w₁ := by
    have hstep := congrArg (fun g ↦ w₂⁻¹ * g * ((pT 2 m j ^ (e₁ : ℕ))⁻¹ * pCX 2 hij)) heq
    rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast, zpow_natCast]
    calc pCX 2 hij * (pT 2 m j ^ (e₂ : ℕ) * (pT 2 m j ^ (e₁ : ℕ))⁻¹) * pCX 2 hij
        = w₂⁻¹ * (w₂ * pCX 2 hij * pT 2 m j ^ (e₂ : ℕ)) *
            ((pT 2 m j ^ (e₁ : ℕ))⁻¹ * pCX 2 hij) := by
          simp only [mul_assoc, inv_mul_cancel_left]
      _ = w₂⁻¹ * (w₁ * pCX 2 hij * pT 2 m j ^ (e₁ : ℕ)) *
            ((pT 2 m j ^ (e₁ : ℕ))⁻¹ * pCX 2 hij) := hstep.symm
      _ = w₂⁻¹ * w₁ := by
          simp only [mul_assoc, mul_inv_cancel_left, pCX_mul_self, mul_one]
  have he := cx_tail_exp_eq_of_conj hm hij hw₁ hw₂ hconj
  refine ⟨he, ?_⟩
  subst he
  exact mul_right_cancel (mul_right_cancel heq)

private lemma cx2_tail_eq_imp {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    {w₁ w₂ : projUnitary 2} (hw₁ : w₁ ∈ localDihedralGroup 2 m) (hw₂ : w₂ ∈ localDihedralGroup 2 m)
    {e₁ e₂ : Fin (m / Nat.gcd m 2)}
    (heq : w₁ * pCX 2 hij * pCX 2 hij.symm * pT 2 m j ^ (e₁ : ℕ) =
      w₂ * pCX 2 hij * pCX 2 hij.symm * pT 2 m j ^ (e₂ : ℕ)) :
    e₁ = e₂ ∧ w₁ = w₂ := by
  have hcomm : pCX 2 hij.symm * pT 2 m j ^ ((e₂ : ℤ) - (e₁ : ℤ)) * pCX 2 hij.symm =
      pT 2 m j ^ ((e₂ : ℤ) - (e₁ : ℤ)) := by
    rw [(Commute.zpow_left (pT_fst_comm_pCX 2 m hij.symm) _).eq.symm, mul_assoc,
      pCX_mul_self, mul_one]
  have hconj : pCX 2 hij * pT 2 m j ^ ((e₂ : ℤ) - (e₁ : ℤ)) * pCX 2 hij = w₂⁻¹ * w₁ := by
    have hstep := congrArg (fun g ↦
      w₂⁻¹ * g * ((pT 2 m j ^ (e₁ : ℕ))⁻¹ * pCX 2 hij.symm * pCX 2 hij)) heq
    rw [← hcomm, sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast, zpow_natCast]
    calc pCX 2 hij *
          (pCX 2 hij.symm * (pT 2 m j ^ (e₂ : ℕ) * (pT 2 m j ^ (e₁ : ℕ))⁻¹) * pCX 2 hij.symm) *
          pCX 2 hij
        = w₂⁻¹ * (w₂ * pCX 2 hij * pCX 2 hij.symm * pT 2 m j ^ (e₂ : ℕ)) *
            ((pT 2 m j ^ (e₁ : ℕ))⁻¹ * pCX 2 hij.symm * pCX 2 hij) := by
          simp only [mul_assoc, inv_mul_cancel_left]
      _ = w₂⁻¹ * (w₁ * pCX 2 hij * pCX 2 hij.symm * pT 2 m j ^ (e₁ : ℕ)) *
            ((pT 2 m j ^ (e₁ : ℕ))⁻¹ * pCX 2 hij.symm * pCX 2 hij) := hstep.symm
      _ = w₂⁻¹ * w₁ := by
          simp only [mul_assoc, mul_inv_cancel_left]
          rw [← mul_assoc (pCX 2 hij.symm), pCX_mul_self, one_mul, pCX_mul_self, mul_one]
  have he := cx_tail_exp_eq_of_conj hm hij hw₁ hw₂ hconj
  refine ⟨he, ?_⟩
  subst he
  exact mul_right_cancel (mul_right_cancel (mul_right_cancel heq))

private lemma cx_prod_eq_of_tail {m : ℕ} (hm : 0 < m)
    {k₁ k₂ : Fin 2 → Bool} {l₁ l₂ : Fin 2 → Fin m} {e₁ e₂ : Fin (m / Nat.gcd m 2)}
    (h : e₁ = e₂ ∧ localDihedralEval 2 m k₁ l₁ = localDihedralEval 2 m k₂ l₂) :
    (k₁, l₁, e₁) = (k₂, l₂, e₂) := by
  have hkl : (k₁, l₁) = (k₂, l₂) := localDihedralEval_injective hm h.2
  rcases Prod.ext_iff.mp hkl with ⟨rfl, rfl⟩
  rw [h.1]

lemma cx1Eval_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun p : Bool × (Fin 2 → Bool) × (Fin 2 → Fin m) ×
        Fin (m / Nat.gcd m 2) ↦ cx1Eval m p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨d₁, k₁, l₁, e₁⟩ ⟨d₂, k₂, l₂, e₂⟩ heq
  dsimp only at heq
  have hd : d₁ = d₂ := by
    have hsub : (⟨cx1Eval m d₁ k₁ l₁ e₁, cx1Eval_mem_cnotDihedral m d₁ k₁ l₁ e₁⟩ :
        cnotDihedralGroup 2 m) =
        ⟨cx1Eval m d₂ k₂ l₂ e₂, cx1Eval_mem_cnotDihedral m d₂ k₂ l₂ e₂⟩ := Subtype.ext heq
    have hlin := congrArg (linearPart 2 m) hsub
    rw [linearPart_cx1Eval, linearPart_cx1Eval] at hlin
    cases d₁ <;> cases d₂
    · rfl
    · exact False.elim (cnotGL01_ne_cnotGL10 hlin)
    · exact False.elim (cnotGL01_ne_cnotGL10 hlin.symm)
    · rfl
  subst hd
  cases d₁ <;> simp only [cx1Eval, ite_true, ite_false, Bool.false_eq_true] at heq
  · have ht := cx_prod_eq_of_tail hm (cx1_tail_eq_imp hm fin2_01
      (localDihedralEval_mem_localDihedralGroup 2 m k₁ l₁)
      (localDihedralEval_mem_localDihedralGroup 2 m k₂ l₂) heq)
    simpa using ht
  · have ht := cx_prod_eq_of_tail hm (cx1_tail_eq_imp hm fin2_10
      (localDihedralEval_mem_localDihedralGroup 2 m k₁ l₁)
      (localDihedralEval_mem_localDihedralGroup 2 m k₂ l₂) heq)
    simpa using ht

lemma cx2Eval_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun p : Bool × (Fin 2 → Bool) × (Fin 2 → Fin m) ×
        Fin (m / Nat.gcd m 2) ↦ cx2Eval m p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨d₁, k₁, l₁, e₁⟩ ⟨d₂, k₂, l₂, e₂⟩ heq
  dsimp only at heq
  have hd : d₁ = d₂ := by
    have hsub : (⟨cx2Eval m d₁ k₁ l₁ e₁, cx2Eval_mem_cnotDihedral m d₁ k₁ l₁ e₁⟩ :
        cnotDihedralGroup 2 m) =
        ⟨cx2Eval m d₂ k₂ l₂ e₂, cx2Eval_mem_cnotDihedral m d₂ k₂ l₂ e₂⟩ := Subtype.ext heq
    have hlin := congrArg (linearPart 2 m) hsub
    rw [linearPart_cx2Eval, linearPart_cx2Eval] at hlin
    cases d₁ <;> cases d₂
    · rfl
    · exact False.elim (cnotGL01_10_ne_10_01 hlin)
    · exact False.elim (cnotGL01_10_ne_10_01 hlin.symm)
    · rfl
  subst hd
  cases d₁ <;> simp only [cx2Eval, ite_true, ite_false, Bool.false_eq_true] at heq
  · have ht := cx_prod_eq_of_tail hm (cx2_tail_eq_imp hm fin2_01
      (localDihedralEval_mem_localDihedralGroup 2 m k₁ l₁)
      (localDihedralEval_mem_localDihedralGroup 2 m k₂ l₂) heq)
    simpa using ht
  · have ht := cx_prod_eq_of_tail hm (cx2_tail_eq_imp hm fin2_10
      (localDihedralEval_mem_localDihedralGroup 2 m k₁ l₁)
      (localDihedralEval_mem_localDihedralGroup 2 m k₂ l₂) heq)
    simpa using ht

lemma cx3Eval_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun p : (Fin 2 → Bool) × (Fin 2 → Fin m) × Fin (m / Nat.gcd m 2) ↦
      cx3Eval m p.1 p.2.1 p.2.2) := by
  rintro ⟨k₁, l₁, e₁⟩ ⟨k₂, l₂, e₂⟩ heq
  dsimp only at heq
  have heq2 : cx2Eval m false k₁ l₁ e₁ = cx2Eval m false k₂ l₂ e₂ := by
    have h := congrArg (fun g ↦ g * pCX 2 fin2_01) heq
    simpa only [cx3Eval, cx2Eval, Bool.false_eq_true, ite_false, mul_assoc, pCX_mul_self,
      mul_one] using h
  have hinj := cx2Eval_injective hm (a₁ := (false, k₁, l₁, e₁)) (a₂ := (false, k₂, l₂, e₂)) heq2
  rcases Prod.ext_iff.mp hinj with ⟨_, hrest⟩
  exact hrest

lemma classCX1_mem_of_parts {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    {w : projUnitary 2} (hw : w ∈ localDihedralGroup 2 m)
    {l : ℕ} (hl : l < m / Nat.gcd m 2) :
    w * pCX 2 hij * pT 2 m j ^ l ∈ classCX1 m := by
  obtain ⟨k, lv, rfl⟩ := exists_localDihedralEval_of_mem hm hw
  rcases fin2_cases_ne hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨false, k, lv, ⟨l, hl⟩⟩, rfl⟩
  · exact ⟨⟨true, k, lv, ⟨l, hl⟩⟩, rfl⟩

lemma classCX2_mem_of_parts {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    {w : projUnitary 2} (hw : w ∈ localDihedralGroup 2 m)
    {l : ℕ} (hl : l < m / Nat.gcd m 2) :
    w * pCX 2 hij * pCX 2 hij.symm * pT 2 m j ^ l ∈ classCX2 m := by
  obtain ⟨k, lv, rfl⟩ := exists_localDihedralEval_of_mem hm hw
  rcases fin2_cases_ne hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨false, k, lv, ⟨l, hl⟩⟩, rfl⟩
  · exact ⟨⟨true, k, lv, ⟨l, hl⟩⟩, rfl⟩

lemma classCX3_mem_of_parts {m : ℕ} (hm : 0 < m) {w : projUnitary 2}
    (hw : w ∈ localDihedralGroup 2 m) {l : ℕ} (hl : l < m / Nat.gcd m 2) :
    w * pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pCX 2 (by decide : (1 : Fin 2) ≠ 0) *
        pT 2 m 1 ^ l * pCX 2 (by decide : (0 : Fin 2) ≠ 1) ∈ classCX3 m := by
  obtain ⟨k, lv, rfl⟩ := exists_localDihedralEval_of_mem hm hw
  exact ⟨⟨k, lv, ⟨l, hl⟩⟩, rfl⟩

/-- Exact equality `fSet 2 m 1 = classCX1 m` for `0 < m`. -/
theorem fSet_two_one_eq_classCX1 {m : ℕ} (hm : 0 < m) : fSet 2 m 1 = classCX1 m := by
  ext u
  constructor
  · intro hu
    obtain ⟨i, j, hij, l, _, w, hw, rfl⟩ := fSet_succ_decomposition hm hu
    have hw_loc : w ∈ localDihedralGroup 2 m := (mem_fSet_zero_iff hm w).mp hw
    obtain ⟨w', r, hw', hr, heq⟩ := pCX_mul_localDihedral_canonical hm hij hw_loc
    rw [mul_assoc, heq, ← mul_assoc, ← mul_assoc]
    exact classCX1_mem_of_parts hm hij (mul_mem (pow_mem (pT_mem_localDihedral 2 m j) l) hw') hr
  · rintro ⟨⟨dir, k, l, e⟩, rfl⟩
    have hw := localDihedralEval_mem_localDihedralGroup 2 m k l
    cases dir <;> simp only [cx1Eval, ite_true, ite_false, Bool.false_eq_true]
    · exact fSet_mul_localDihedral hm
        (mul_fSet_of_mem_localDihedral hm hw (pCX_mem_fSet_one fin2_01))
        (pow_mem (pT_mem_localDihedral 2 m 1) _)
    · exact fSet_mul_localDihedral hm
        (mul_fSet_of_mem_localDihedral hm hw (pCX_mem_fSet_one fin2_10))
        (pow_mem (pT_mem_localDihedral 2 m 0) _)

/-- Inclusion `classCX2 m ⊆ fSet 2 m 2` for `0 < m`. -/
theorem classCX2_subset_fSet_two_two {m : ℕ} (hm : 0 < m) : classCX2 m ⊆ fSet 2 m 2 := by
  rintro u ⟨⟨dir, k, l, e⟩, rfl⟩
  have hw := localDihedralEval_mem_localDihedralGroup 2 m k l
  cases dir <;> simp only [cx2Eval, ite_true, ite_false, Bool.false_eq_true]
  · have h1 := fSet_mul_localDihedral hm (pCX_mem_fSet_one fin2_10)
      (pow_mem (pT_mem_localDihedral 2 m 1) (e : ℕ))
    have h2 := mul_fSet_of_mem_localDihedral hm hw (pCX_mul_fSet fin2_01 h1)
    simpa only [mul_assoc] using h2
  · have h1 := fSet_mul_localDihedral hm (pCX_mem_fSet_one fin2_01)
      (pow_mem (pT_mem_localDihedral 2 m 0) (e : ℕ))
    have h2 := mul_fSet_of_mem_localDihedral hm hw (pCX_mul_fSet fin2_10 h1)
    simpa only [mul_assoc] using h2

/-- Inclusion `classCX3 m ⊆ fSet 2 m 3` for `0 < m`. -/
theorem classCX3_subset_fSet_two_three {m : ℕ} (hm : 0 < m) : classCX3 m ⊆ fSet 2 m 3 := by
  rintro u ⟨⟨k, l, e⟩, rfl⟩
  have hw := localDihedralEval_mem_localDihedralGroup 2 m k l
  have h1 := pCX_mul_fSet fin2_10 (mul_fSet_of_mem_localDihedral hm
    (pow_mem (pT_mem_localDihedral 2 m 1) (e : ℕ)) (pCX_mem_fSet_one fin2_01))
  have h2 := mul_fSet_of_mem_localDihedral hm hw (pCX_mul_fSet fin2_01 h1)
  simpa only [cx3Eval, mul_assoc, Nat.reduceAdd] using h2

private lemma pCX_conj_pT_mem_csDihedral {m : ℕ} {i j : Fin 2} (hij : i ≠ j)
    {w' : projUnitary 2} (hw' : w' ∈ localDihedralGroup 2 m) (r e : ℕ) :
    w' * pCX 2 hij * pT 2 m j ^ r * pCX 2 hij * pT 2 m j ^ e ∈ csDihedralGroup 2 m := by
  have hmid : pCX 2 hij * pT 2 m j ^ r * pCX 2 hij =
      pCS 2 m hij ^ (-(r : ℤ)) * pT 2 m i ^ (r : ℤ) * pT 2 m j ^ (r : ℤ) := by
    rw [← zpow_natCast]
    exact pCX_pT_zpow_pCX 2 m hij (r : ℤ)
  have heq : w' * pCX 2 hij * pT 2 m j ^ r * pCX 2 hij * pT 2 m j ^ e =
      w' * (pCS 2 m hij ^ (-(r : ℤ)) * pT 2 m i ^ (r : ℤ) * pT 2 m j ^ (r : ℤ)) *
        pT 2 m j ^ e := by
    simp only [← hmid, mul_assoc]
  rw [heq]
  exact mul_mem (mul_mem (localDihedralGroup_le_csDihedralGroup 2 m hw')
    (mul_mem (mul_mem (zpow_mem (pCS_mem_csDihedralGroup 2 m hij) _)
      (zpow_mem (localDihedralGroup_le_csDihedralGroup 2 m (pT_mem_localDihedral 2 m i)) _))
      (zpow_mem (localDihedralGroup_le_csDihedralGroup 2 m (pT_mem_localDihedral 2 m j)) _)))
    (pow_mem (localDihedralGroup_le_csDihedralGroup 2 m (pT_mem_localDihedral 2 m j)) _)

private lemma pCX_swap_mem_classCX2 {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    {w' : projUnitary 2} (hw' : w' ∈ localDihedralGroup 2 m)
    {r : ℕ} (hr : r < m / Nat.gcd m 2) (e : ℕ) :
    w' * pCX 2 hij.symm * pT 2 m i ^ r * pCX 2 hij * pT 2 m j ^ e ∈ classCX2 m := by
  have hswap : w' * pCX 2 hij.symm * pT 2 m i ^ r * pCX 2 hij * pT 2 m j ^ e =
      (w' * pT 2 m i ^ e) * pCX 2 hij.symm * pCX 2 hij * pT 2 m i ^ r := by
    calc w' * pCX 2 hij.symm * pT 2 m i ^ r * pCX 2 hij * pT 2 m j ^ e
        = w' * pCX 2 hij.symm * (pT 2 m i ^ r * pCX 2 hij) * pT 2 m j ^ e := by
          simp only [mul_assoc]
      _ = w' * pCX 2 hij.symm * (pCX 2 hij * pT 2 m i ^ r) * pT 2 m j ^ e := by
          rw [(Commute.pow_left (pT_fst_comm_pCX 2 m hij) r).eq]
      _ = w' * (pCX 2 hij.symm * pCX 2 hij * pT 2 m j ^ e) * pT 2 m i ^ r := by
          have hcomm : pT 2 m i ^ r * pT 2 m j ^ e = pT 2 m j ^ e * pT 2 m i ^ r :=
            (Commute.pow_pow (pT_comm 2 m i j) r e).eq
          simp only [mul_assoc, hcomm]
      _ = w' * (pT 2 m i ^ e * pCX 2 hij.symm * pCX 2 hij) * pT 2 m i ^ r := by
          rw [pT_snd_pow_mul_pCX_pCX hij.symm e]
      _ = (w' * pT 2 m i ^ e) * pCX 2 hij.symm * pCX 2 hij * pT 2 m i ^ r := by
          simp only [mul_assoc]
  rw [hswap]
  exact classCX2_mem_of_parts hm hij.symm (mul_mem hw' (pow_mem (pT_mem_localDihedral 2 m i) _)) hr

lemma pCX_mul_classCX1_subset {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    {u : projUnitary 2} (hu : u ∈ classCX1 m) :
    pCX 2 hij * u ∈ (csDihedralGroup 2 m : Set (projUnitary 2)) ∪ classCX2 m := by
  rcases hu with ⟨⟨dir, k, l, e⟩, rfl⟩
  have hw := localDihedralEval_mem_localDihedralGroup 2 m k l
  obtain ⟨w', r, hw', hr, heq⟩ := pCX_mul_localDihedral_canonical hm hij hw
  cases dir <;> simp only [cx1Eval, ite_true, ite_false, Bool.false_eq_true] <;>
    rw [← mul_assoc, ← mul_assoc, heq]
  · rcases fin2_cases_ne hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (pCX_conj_pT_mem_csDihedral fin2_01 hw' r (e : ℕ))
    · exact Or.inr (pCX_swap_mem_classCX2 hm fin2_01 hw' hr (e : ℕ))
  · rcases fin2_cases_ne hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (pCX_swap_mem_classCX2 hm fin2_10 hw' hr (e : ℕ))
    · exact Or.inl (pCX_conj_pT_mem_csDihedral fin2_10 hw' r (e : ℕ))

/-- Every element of `fSet 2 m 2` lies in `csDihedralGroup 2 m ∪ classCX2 m` for `0 < m`. -/
theorem fSet_two_two_subset_cs_union_classCX2 {m : ℕ} (hm : 0 < m) :
    fSet 2 m 2 ⊆ (csDihedralGroup 2 m : Set (projUnitary 2)) ∪ classCX2 m := by
  intro u hu
  obtain ⟨i, j, hij, l, _, u₁, hu₁, rfl⟩ := fSet_succ_decomposition hm hu
  rw [fSet_two_one_eq_classCX1 hm] at hu₁
  rcases pCX_mul_classCX1_subset hm hij hu₁ with hcs | hcx2
  · left
    rw [mul_assoc]
    exact mul_mem (localDihedralGroup_le_csDihedralGroup 2 m
      (pow_mem (pT_mem_localDihedral 2 m j) l)) hcs
  · right
    rcases hcx2 with ⟨⟨dir, k, lv, e⟩, heq⟩
    rw [mul_assoc, ← heq]
    have hT : pT 2 m j ^ l ∈ localDihedralGroup 2 m := pow_mem (pT_mem_localDihedral 2 m j) l
    cases dir <;> simp only [cx2Eval, ite_true, ite_false, Bool.false_eq_true]
    · simp only [← mul_assoc]
      exact classCX2_mem_of_parts hm fin2_01
        (mul_mem hT (localDihedralEval_mem_localDihedralGroup 2 m k lv)) e.isLt
    · simp only [← mul_assoc]
      exact classCX2_mem_of_parts hm fin2_10
        (mul_mem hT (localDihedralEval_mem_localDihedralGroup 2 m k lv)) e.isLt

private lemma pCX_mul_cx2_same_mem_classCX1 {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    {w' : projUnitary 2} (hw' : w' ∈ localDihedralGroup 2 m) (r e : ℕ) :
    w' * pCX 2 hij * pT 2 m j ^ r * pCX 2 hij * pCX 2 hij.symm * pT 2 m j ^ e ∈ classCX1 m := by
  rw [← fSet_two_one_eq_classCX1 hm]
  have hmid : pCX 2 hij * pT 2 m j ^ r * pCX 2 hij =
      pCS 2 m hij ^ (-(r : ℤ)) * pT 2 m i ^ (r : ℤ) * pT 2 m j ^ (r : ℤ) := by
    rw [← zpow_natCast]
    exact pCX_pT_zpow_pCX 2 m hij (r : ℤ)
  have hrest : (pT 2 m i ^ (r : ℤ) * pT 2 m j ^ (r : ℤ)) *
      (pCX 2 hij.symm * pT 2 m j ^ e) ∈ fSet 2 m 1 :=
    mul_fSet_of_mem_localDihedral hm
      (mul_mem (zpow_mem (pT_mem_localDihedral 2 m i) _)
        (zpow_mem (pT_mem_localDihedral 2 m j) _))
      (fSet_mul_localDihedral hm (pCX_mem_fSet_one hij.symm)
        (pow_mem (pT_mem_localDihedral 2 m j) _))
  have hcs := pCS_zpow_mul_fSet_one hm hij (-(r : ℤ)) hrest
  have hfull := mul_fSet_of_mem_localDihedral hm hw' hcs
  have heq : w' * pCX 2 hij * pT 2 m j ^ r * pCX 2 hij * pCX 2 hij.symm * pT 2 m j ^ e =
      w' * (pCS 2 m hij ^ (-(r : ℤ)) *
        ((pT 2 m i ^ (r : ℤ) * pT 2 m j ^ (r : ℤ)) * (pCX 2 hij.symm * pT 2 m j ^ e))) := by
    calc w' * pCX 2 hij * pT 2 m j ^ r * pCX 2 hij * pCX 2 hij.symm * pT 2 m j ^ e
        = w' * ((pCX 2 hij * pT 2 m j ^ r * pCX 2 hij) *
            (pCX 2 hij.symm * pT 2 m j ^ e)) := by simp only [mul_assoc]
      _ = w' * (pCS 2 m hij ^ (-(r : ℤ)) *
            ((pT 2 m i ^ (r : ℤ) * pT 2 m j ^ (r : ℤ)) *
              (pCX 2 hij.symm * pT 2 m j ^ e))) := by
          rw [hmid]
          simp only [mul_assoc]
  rw [heq]
  exact hfull

lemma pCX_mul_classCX2_subset {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    {u : projUnitary 2} (hu : u ∈ classCX2 m) :
    pCX 2 hij * u ∈ classCX1 m ∪ classCX3 m := by
  rcases hu with ⟨⟨dir, k, l, e⟩, rfl⟩
  have hw := localDihedralEval_mem_localDihedralGroup 2 m k l
  obtain ⟨w', r, hw', hr, heq⟩ := pCX_mul_localDihedral_canonical hm hij hw
  cases dir <;> simp only [cx2Eval, ite_true, ite_false, Bool.false_eq_true] <;>
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, heq]
  · rcases fin2_cases_ne hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (pCX_mul_cx2_same_mem_classCX1 hm fin2_01 hw' r (e : ℕ))
    · right
      have hswap : w' * pCX 2 fin2_10 * pT 2 m 0 ^ r * pCX 2 fin2_01 * pCX 2 fin2_10 *
            pT 2 m 1 ^ (e : ℕ) =
          (w' * pT 2 m 0 ^ (e : ℕ)) * pCX 2 fin2_01 * pCX 2 fin2_10 * pT 2 m 1 ^ r *
            pCX 2 fin2_01 := by
        calc w' * pCX 2 fin2_10 * pT 2 m 0 ^ r * pCX 2 fin2_01 * pCX 2 fin2_10 *
              pT 2 m 1 ^ (e : ℕ)
            = w' * (pCX 2 fin2_10 * pT 2 m 0 ^ r * pCX 2 fin2_01 * pCX 2 fin2_10 *
                pT 2 m 1 ^ (e : ℕ)) := by simp only [mul_assoc]
          _ = w' * (pT 2 m 0 ^ (e : ℕ) * pCX 2 fin2_01 * pCX 2 fin2_10 * pT 2 m 1 ^ r *
                pCX 2 fin2_01) := by rw [pCX10_pT0_pCX01_pCX10_pT1]
          _ = (w' * pT 2 m 0 ^ (e : ℕ)) * pCX 2 fin2_01 * pCX 2 fin2_10 * pT 2 m 1 ^ r *
                pCX 2 fin2_01 := by simp only [mul_assoc]
      rw [hswap]
      exact classCX3_mem_of_parts hm (mul_mem hw' (pow_mem (pT_mem_localDihedral 2 m 0) _)) hr
  · rcases fin2_cases_ne hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right
      have hswap : w' * pCX 2 fin2_01 * pT 2 m 1 ^ r * pCX 2 fin2_10 * pCX 2 fin2_01 *
            pT 2 m 0 ^ (e : ℕ) =
          (w' * pT 2 m 1 ^ (e : ℕ)) * pCX 2 fin2_01 * pCX 2 fin2_10 * pT 2 m 1 ^ r *
            pCX 2 fin2_01 := by
        calc w' * pCX 2 fin2_01 * pT 2 m 1 ^ r * pCX 2 fin2_10 * pCX 2 fin2_01 *
              pT 2 m 0 ^ (e : ℕ)
            = w' * pCX 2 fin2_01 * (pT 2 m 1 ^ r * pCX 2 fin2_10) * pCX 2 fin2_01 *
                pT 2 m 0 ^ (e : ℕ) := by simp only [mul_assoc]
          _ = w' * pCX 2 fin2_01 * (pCX 2 fin2_10 * pT 2 m 1 ^ r) * pCX 2 fin2_01 *
                pT 2 m 0 ^ (e : ℕ) := by
              rw [(Commute.pow_left (pT_fst_comm_pCX 2 m fin2_10) r).eq]
          _ = w' * pCX 2 fin2_01 * pCX 2 fin2_10 * pT 2 m 1 ^ r *
                (pCX 2 fin2_01 * pT 2 m 0 ^ (e : ℕ)) := by simp only [mul_assoc]
          _ = w' * pCX 2 fin2_01 * pCX 2 fin2_10 * pT 2 m 1 ^ r *
                (pT 2 m 0 ^ (e : ℕ) * pCX 2 fin2_01) := by
              rw [(Commute.pow_left (pT_fst_comm_pCX 2 m fin2_01) (e : ℕ)).eq.symm]
          _ = w' * (pCX 2 fin2_01 * pCX 2 fin2_10 * pT 2 m 0 ^ (e : ℕ)) *
                pT 2 m 1 ^ r * pCX 2 fin2_01 := by
              have hcomm : pT 2 m 1 ^ r * pT 2 m 0 ^ (e : ℕ) =
                  pT 2 m 0 ^ (e : ℕ) * pT 2 m 1 ^ r :=
                (Commute.pow_pow (pT_comm 2 m 1 0) r (e : ℕ)).eq
              calc w' * pCX 2 fin2_01 * pCX 2 fin2_10 * pT 2 m 1 ^ r *
                    (pT 2 m 0 ^ (e : ℕ) * pCX 2 fin2_01)
                  = w' * (pCX 2 fin2_01 * pCX 2 fin2_10) *
                      (pT 2 m 1 ^ r * pT 2 m 0 ^ (e : ℕ)) * pCX 2 fin2_01 := by
                    simp only [mul_assoc]
                _ = w' * (pCX 2 fin2_01 * pCX 2 fin2_10) *
                      (pT 2 m 0 ^ (e : ℕ) * pT 2 m 1 ^ r) * pCX 2 fin2_01 := by
                    rw [hcomm]
                _ = w' * (pCX 2 fin2_01 * pCX 2 fin2_10 * pT 2 m 0 ^ (e : ℕ)) *
                      pT 2 m 1 ^ r * pCX 2 fin2_01 := by
                    simp only [mul_assoc]
          _ = w' * (pT 2 m 1 ^ (e : ℕ) * pCX 2 fin2_01 * pCX 2 fin2_10) *
                pT 2 m 1 ^ r * pCX 2 fin2_01 := by
              rw [pT_snd_pow_mul_pCX_pCX fin2_01 (e : ℕ)]
          _ = (w' * pT 2 m 1 ^ (e : ℕ)) * pCX 2 fin2_01 * pCX 2 fin2_10 * pT 2 m 1 ^ r *
                pCX 2 fin2_01 := by simp only [mul_assoc]
      rw [hswap]
      exact classCX3_mem_of_parts hm (mul_mem hw' (pow_mem (pT_mem_localDihedral 2 m 1) _)) hr
    · exact Or.inl (pCX_mul_cx2_same_mem_classCX1 hm fin2_10 hw' r (e : ℕ))

lemma pCX_mul_csDihedral_mem_classCX1 {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    {u : projUnitary 2} (hu : u ∈ csDihedralGroup 2 m) :
    pCX 2 hij * u ∈ classCX1 m := by
  obtain ⟨e, k, l, rfl⟩ := exists_csCanonicalEval_of_mem_csDihedral hm hu
  rw [csCanonicalEval_def, (pCS_fin2_eq hij m).symm, ← mul_assoc, ← zpow_natCast,
    pCX_mul_pCS_zpow 2 m hij (e : ℤ)]
  have hR : (pT 2 m i ^ (e : ℤ) * pT 2 m j ^ (e : ℤ)) * localDihedralEval 2 m k l ∈
      localDihedralGroup 2 m :=
    mul_mem (mul_mem (zpow_mem (pT_mem_localDihedral 2 m i) _)
      (zpow_mem (pT_mem_localDihedral 2 m j) _)) (localDihedralEval_mem_localDihedralGroup 2 m k l)
  obtain ⟨w', r, hw', hr, heq⟩ := pCX_mul_localDihedral_canonical hm hij hR
  have hT_L : pT 2 m j ^ (-(e : ℤ)) ∈ localDihedralGroup 2 m :=
    zpow_mem (pT_mem_localDihedral 2 m j) _
  have hfin : pT 2 m j ^ (-(e : ℤ)) * pCX 2 hij *
      pT 2 m i ^ (e : ℤ) * pT 2 m j ^ (e : ℤ) * localDihedralEval 2 m k l =
      (pT 2 m j ^ (-(e : ℤ)) * w') * pCX 2 hij * pT 2 m j ^ r := by
    calc pT 2 m j ^ (-(e : ℤ)) * pCX 2 hij *
          pT 2 m i ^ (e : ℤ) * pT 2 m j ^ (e : ℤ) * localDihedralEval 2 m k l
        = pT 2 m j ^ (-(e : ℤ)) * (pCX 2 hij *
            ((pT 2 m i ^ (e : ℤ) * pT 2 m j ^ (e : ℤ)) * localDihedralEval 2 m k l)) := by
          simp only [mul_assoc]
      _ = pT 2 m j ^ (-(e : ℤ)) * (w' * pCX 2 hij * pT 2 m j ^ r) := by rw [heq]
      _ = (pT 2 m j ^ (-(e : ℤ)) * w') * pCX 2 hij * pT 2 m j ^ r := by
          simp only [mul_assoc]
  rw [hfin]
  exact classCX1_mem_of_parts hm hij (mul_mem hT_L hw') hr

/-- Every element of `fSet 2 m 3` lies in `fLeSet 2 m 2 ∪ classCX3 m`. -/
theorem fSet_two_three_subset_fLeSet_two_union_classCX3 {m : ℕ} (hm : 0 < m) :
    fSet 2 m 3 ⊆ fLeSet 2 m 2 ∪ classCX3 m := by
  intro u hu
  obtain ⟨i, j, hij, l, _, u₂, hu₂, rfl⟩ := fSet_succ_decomposition hm hu
  rcases fSet_two_two_subset_cs_union_classCX2 hm hu₂ with hcs | hcx2
  · left
    have h1 : pT 2 m j ^ l * (pCX 2 hij * u₂) ∈ fSet 2 m 1 := by
      have hc := pCX_mul_csDihedral_mem_classCX1 hm hij hcs
      rw [← fSet_two_one_eq_classCX1 hm] at hc
      exact mul_fSet_of_mem_localDihedral hm (pow_mem (pT_mem_localDihedral 2 m j) l) hc
    rw [mul_assoc]
    exact mem_fLeSet_iff.mpr ⟨1, by decide, h1⟩
  · rcases pCX_mul_classCX2_subset hm hij hcx2 with hcx1 | hcx3
    · left
      have h1 : pT 2 m j ^ l * (pCX 2 hij * u₂) ∈ fSet 2 m 1 := by
        rw [← fSet_two_one_eq_classCX1 hm] at hcx1
        exact mul_fSet_of_mem_localDihedral hm (pow_mem (pT_mem_localDihedral 2 m j) l) hcx1
      rw [mul_assoc]
      exact mem_fLeSet_iff.mpr ⟨1, by decide, h1⟩
    · right
      rcases hcx3 with ⟨⟨k, lv, e⟩, heq⟩
      rw [mul_assoc, ← heq]
      simp only [cx3Eval, ← mul_assoc]
      exact classCX3_mem_of_parts hm (mul_mem (pow_mem (pT_mem_localDihedral 2 m j) l)
        (localDihedralEval_mem_localDihedralGroup 2 m k lv)) e.isLt

private lemma two_mul_card_fin2_params (m : ℕ) :
    2 * (4 * m ^ 3 / Nat.gcd m 2) = 8 * m ^ 3 / Nat.gcd m 2 := by
  have hd : Nat.gcd m 2 ∣ 4 * m ^ 3 :=
    (Nat.gcd_dvd_left m 2).trans (dvd_mul_of_dvd_right (dvd_pow_self m (by decide)) 4)
  rw [← Nat.mul_div_assoc 2 hd, show 2 * (4 * m ^ 3) = 8 * m ^ 3 by ring]

private lemma card_fin2_params_rot (m : ℕ) (hm : 0 < m) :
    Fintype.card ((Fin 2 → Bool) × (Fin 2 → Fin m) × Fin (m / Nat.gcd m 2)) =
      4 * m ^ 3 / Nat.gcd m 2 := by
  rw [← card_fin2_params m hm]
  simp only [Fintype.card_prod]
  ring

lemma card_classCX1 {m : ℕ} (hm : 0 < m) :
    (classCX1 m).ncard = 8 * m ^ 3 / Nat.gcd m 2 := by
  rw [classCX1, ← Set.image_univ,
    Set.ncard_image_of_injective _ (cx1Eval_injective hm), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, card_fin2_params_rot m hm,
    two_mul_card_fin2_params m]

lemma card_classCX2 {m : ℕ} (hm : 0 < m) :
    (classCX2 m).ncard = 8 * m ^ 3 / Nat.gcd m 2 := by
  rw [classCX2, ← Set.image_univ,
    Set.ncard_image_of_injective _ (cx2Eval_injective hm), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, card_fin2_params_rot m hm,
    two_mul_card_fin2_params m]

lemma card_classCX3 {m : ℕ} (hm : 0 < m) :
    (classCX3 m).ncard = 4 * m ^ 3 / Nat.gcd m 2 := by
  rw [classCX3, ← Set.image_univ,
    Set.ncard_image_of_injective _ (cx3Eval_injective hm), Set.ncard_univ,
    Nat.card_eq_fintype_card, card_fin2_params_rot m hm]

lemma classCX2_finite (m : ℕ) : (classCX2 m).Finite :=
  Set.finite_range _

lemma classCX3_finite (m : ℕ) : (classCX3 m).Finite :=
  Set.finite_range _

lemma classCX1_hasExactCXCountCS {m : ℕ} (hm : 0 < m) {u : projUnitary 2} (hu : u ∈ classCX1 m) :
    hasExactCXCountCS 2 m 1 u := by
  have hmem := classCX1_subset_cnotDihedral m hu
  have hcirc : ∃ c : List (CircuitGate 2 m), cxCount c = 1 ∧ evalCircuit 2 m c = u := by
    have hf : u ∈ fSet 2 m 1 := by rw [fSet_two_one_eq_classCX1 hm]; exact hu
    obtain ⟨c, _, hcnt, hev⟩ := mem_fSet_iff.mp hf
    exact ⟨c, hcnt, hev⟩
  rcases hu with ⟨⟨dir, k, l, e⟩, rfl⟩
  refine hasExactCXCountCS_one_of_linearPart hmem hcirc ?_
  rw [linearPart_cx1Eval]
  cases dir <;> simp

lemma classCX2_hasExactCXCountCS {m : ℕ} (hm : 0 < m) {u : projUnitary 2} (hu : u ∈ classCX2 m) :
    hasExactCXCountCS 2 m 2 u := by
  have hmem := classCX2_subset_cnotDihedral m hu
  have hcirc : ∃ c : List (CircuitGate 2 m), cxCount c = 2 ∧ evalCircuit 2 m c = u := by
    obtain ⟨c, _, hcnt, hev⟩ := mem_fSet_iff.mp (classCX2_subset_fSet_two_two hm hu)
    exact ⟨c, hcnt, hev⟩
  rcases hu with ⟨⟨dir, k, l, e⟩, rfl⟩
  refine hasExactCXCountCS_two_of_linearPart hmem hcirc ?_
  rw [linearPart_cx2Eval]
  cases dir <;> simp

lemma classCX3_hasExactCXCountCS {m : ℕ} (hm : 0 < m) {u : projUnitary 2} (hu : u ∈ classCX3 m) :
    hasExactCXCountCS 2 m 3 u := by
  have hmem := classCX3_subset_cnotDihedral m hu
  have hcirc : ∃ c : List (CircuitGate 2 m), cxCount c = 3 ∧ evalCircuit 2 m c = u := by
    obtain ⟨c, _, hcnt, hev⟩ := mem_fSet_iff.mp (classCX3_subset_fSet_two_three hm hu)
    exact ⟨c, hcnt, hev⟩
  rcases hu with ⟨⟨k, l, e⟩, rfl⟩
  exact hasExactCXCountCS_three_of_linearPart hmem hcirc (linearPart_cx3Eval m k l e)

end LemmasCX1CX2CX3

end Papers.arxiv_2006_12042
