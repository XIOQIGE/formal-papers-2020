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

public import Papers.arxiv_2006_12042.TwoQubitClasses

/-!
# Two-Qubit CNOT-Dihedral Partition, Exact Order, and Sharpness Remark

Formalizes Theorem 2 and Remark 4 of `arXiv:2006.12042v1`:
- Pairwise disjointness of `csDihedralGroup 2 m`, `classCX1 m`, `classCX2 m`, and `classCX3 m`
  via the `GL (Fin 2) (ZMod 2)` linear-part invariant (`disjoint_*`).
- Partition equality `cnotDihedralGroup 2 m = csDihedralGroup 2 m ∪ classCX1 m ∪ classCX2 m ∪
  classCX3 m` (`cnotDihedralGroup_two_eq_union`), direct group-order proof
  `|cnotDihedralGroup 2 m| = 24 * m ^ 3 / gcd m 2` (`card_cnotDihedralGroup_two`), and full
  minimal `CX`-gate optimality classification (`thm_CSCX_partition`), all proved under standard
  Lean axioms.
- Remark 4: exact sharpness `|F(1)| = (2m / gcd m 2) |F(0)|` for all `0 < m`
  (`rem_fSet_two_one`), and the sharp threshold `|H(1)| = 2 |H(0)| ↔ 3 ≤ m / gcd m 2`
  (`card_hSet_two_one_of_le_two`, `rem_hSet_two_one_iff`).

## Source correspondence

Corresponds to `CNOT_Dihedral_CS_general_paper_final.tex`
(`arXiv:2006.12042v1`), Section 1 (Theorem  at lines 188–221, Remark
 at lines 256–263) and Section 3 (proof of  at lines 698–706).

## Formalization notes

Remark 4 (, lines 259–260) omits cardinality bars and claims `H(1) = 2 * H(0)`
unconditionally at `n = 2`; `card_hSet_two_one_of_le_two` and `rem_hSet_two_one_iff` prove the
exact condition `3 ≤ m / gcd m 2`, and `Papers/arxiv_2006_12042/Errata.lean` disproves the
unconditional equality at `m = 4`.
-/

public section

namespace Papers.arxiv_2006_12042

section TheoremCSCXAndRemark

private lemma fin2_01 : (0 : Fin 2) ≠ 1 := by decide
private lemma fin2_10 : (1 : Fin 2) ≠ 0 := by decide

private lemma gl2_distinct_get {a b : Fin 6} (hab : a ≠ b) :
    ([1, cnotGL01, cnotGL10, cnotGL01 * cnotGL10, cnotGL10 * cnotGL01, swapGL] :
        List (GL (Fin 2) (ZMod 2)))[a] ≠
      ([1, cnotGL01, cnotGL10, cnotGL01 * cnotGL10, cnotGL10 * cnotGL01, swapGL] :
        List (GL (Fin 2) (ZMod 2)))[b] :=
  (List.Nodup.get_inj_iff gl2_six_distinct).not.mpr hab

/-- Disjointness of `csDihedralGroup 2 m` and `classCX1 m`. -/
theorem disjoint_csDihedral_classCX1 (m : ℕ) :
    Disjoint (csDihedralGroup 2 m : Set (projUnitary 2)) (classCX1 m) := by
  rw [Set.disjoint_left]
  intro u hcs hcx
  rcases mem_classCX1_iff.mp hcx with ⟨⟨dir, k, l, e⟩, rfl⟩
  have h1 := linearPart_eq_one_of_mem_csDihedral hcs
  have h2 := linearPart_cx1Eval m dir k l e
  have heq : (1 : GL (Fin 2) (ZMod 2)) = if dir then cnotGL10 else cnotGL01 :=
    h1.symm.trans (by simpa using h2)
  cases dir
  · exact cnotGL01_ne_one heq.symm
  · exact cnotGL10_ne_one heq.symm

/-- Disjointness of `csDihedralGroup 2 m` and `classCX2 m`. -/
theorem disjoint_csDihedral_classCX2 (m : ℕ) :
    Disjoint (csDihedralGroup 2 m : Set (projUnitary 2)) (classCX2 m) := by
  rw [Set.disjoint_left]
  intro u hcs hcx
  rcases mem_classCX2_iff.mp hcx with ⟨⟨dir, k, l, e⟩, rfl⟩
  have h1 := linearPart_eq_one_of_mem_csDihedral hcs
  have h2 := linearPart_cx2Eval m dir k l e
  have heq : (1 : GL (Fin 2) (ZMod 2)) = if dir then cnotGL10 * cnotGL01 else cnotGL01 * cnotGL10 :=
    h1.symm.trans (by simpa using h2)
  cases dir
  · exact gl2_distinct_get (a := ⟨0, by decide⟩) (b := ⟨3, by decide⟩) (by decide) heq
  · exact gl2_distinct_get (a := ⟨0, by decide⟩) (b := ⟨4, by decide⟩) (by decide) heq

/-- Disjointness of `csDihedralGroup 2 m` and `classCX3 m`. -/
theorem disjoint_csDihedral_classCX3 (m : ℕ) :
    Disjoint (csDihedralGroup 2 m : Set (projUnitary 2)) (classCX3 m) := by
  rw [Set.disjoint_left]
  intro u hcs hcx
  rcases mem_classCX3_iff.mp hcx with ⟨⟨k, l, e⟩, rfl⟩
  have h1 := linearPart_eq_one_of_mem_csDihedral hcs
  have h2 := linearPart_cx3Eval m k l e
  have heq : (1 : GL (Fin 2) (ZMod 2)) = swapGL := h1.symm.trans (by simpa using h2)
  exact gl2_distinct_get (a := ⟨0, by decide⟩) (b := ⟨5, by decide⟩) (by decide) heq

/-- Disjointness of `classCX1 m` and `classCX2 m`. -/
theorem disjoint_classCX1_classCX2 (m : ℕ) : Disjoint (classCX1 m) (classCX2 m) := by
  rw [Set.disjoint_left]
  intro u h1 h2
  rcases mem_classCX1_iff.mp h1 with ⟨⟨d₁, k₁, l₁, e₁⟩, rfl⟩
  rcases mem_classCX2_iff.mp h2 with ⟨⟨d₂, k₂, l₂, e₂⟩, heq⟩
  have hsub : (⟨cx1Eval m d₁ k₁ l₁ e₁, cx1Eval_mem_cnotDihedral m d₁ k₁ l₁ e₁⟩ :
      cnotDihedralGroup 2 m) =
      ⟨cx2Eval m d₂ k₂ l₂ e₂, cx2Eval_mem_cnotDihedral m d₂ k₂ l₂ e₂⟩ := Subtype.ext heq.symm
  have hlin := congrArg (linearPart 2 m) hsub
  rw [linearPart_cx1Eval, linearPart_cx2Eval] at hlin
  cases d₁ <;> cases d₂
  · exact gl2_distinct_get (a := ⟨1, by decide⟩) (b := ⟨3, by decide⟩) (by decide) hlin
  · exact gl2_distinct_get (a := ⟨1, by decide⟩) (b := ⟨4, by decide⟩) (by decide) hlin
  · exact gl2_distinct_get (a := ⟨2, by decide⟩) (b := ⟨3, by decide⟩) (by decide) hlin
  · exact gl2_distinct_get (a := ⟨2, by decide⟩) (b := ⟨4, by decide⟩) (by decide) hlin

/-- Disjointness of `classCX1 m` and `classCX3 m`. -/
theorem disjoint_classCX1_classCX3 (m : ℕ) : Disjoint (classCX1 m) (classCX3 m) := by
  rw [Set.disjoint_left]
  intro u h1 h3
  rcases mem_classCX1_iff.mp h1 with ⟨⟨d₁, k₁, l₁, e₁⟩, rfl⟩
  rcases mem_classCX3_iff.mp h3 with ⟨⟨k₂, l₂, e₂⟩, heq⟩
  have hsub : (⟨cx1Eval m d₁ k₁ l₁ e₁, cx1Eval_mem_cnotDihedral m d₁ k₁ l₁ e₁⟩ :
      cnotDihedralGroup 2 m) =
      ⟨cx3Eval m k₂ l₂ e₂, cx3Eval_mem_cnotDihedral m k₂ l₂ e₂⟩ := Subtype.ext heq.symm
  have hlin := congrArg (linearPart 2 m) hsub
  rw [linearPart_cx1Eval, linearPart_cx3Eval] at hlin
  cases d₁
  · exact gl2_distinct_get (a := ⟨1, by decide⟩) (b := ⟨5, by decide⟩) (by decide) hlin
  · exact gl2_distinct_get (a := ⟨2, by decide⟩) (b := ⟨5, by decide⟩) (by decide) hlin

/-- Disjointness of `classCX2 m` and `classCX3 m`. -/
theorem disjoint_classCX2_classCX3 (m : ℕ) : Disjoint (classCX2 m) (classCX3 m) := by
  rw [Set.disjoint_left]
  intro u h2 h3
  rcases mem_classCX2_iff.mp h2 with ⟨⟨d₁, k₁, l₁, e₁⟩, rfl⟩
  rcases mem_classCX3_iff.mp h3 with ⟨⟨k₂, l₂, e₂⟩, heq⟩
  have hsub : (⟨cx2Eval m d₁ k₁ l₁ e₁, cx2Eval_mem_cnotDihedral m d₁ k₁ l₁ e₁⟩ :
      cnotDihedralGroup 2 m) =
      ⟨cx3Eval m k₂ l₂ e₂, cx3Eval_mem_cnotDihedral m k₂ l₂ e₂⟩ := Subtype.ext heq.symm
  have hlin := congrArg (linearPart 2 m) hsub
  rw [linearPart_cx2Eval, linearPart_cx3Eval] at hlin
  cases d₁
  · exact gl2_distinct_get (a := ⟨3, by decide⟩) (b := ⟨5, by decide⟩) (by decide) hlin
  · exact gl2_distinct_get (a := ⟨4, by decide⟩) (b := ⟨5, by decide⟩) (by decide) hlin

private noncomputable def union4 (m : ℕ) : Set (projUnitary 2) :=
  (csDihedralGroup 2 m : Set (projUnitary 2)) ∪ classCX1 m ∪ classCX2 m ∪ classCX3 m

private lemma localDihedral_mul_mem_union4 {m : ℕ} (hm : 0 < m) {w u : projUnitary 2}
    (hw : w ∈ localDihedralGroup 2 m) (hu : u ∈ union4 m) : w * u ∈ union4 m := by
  rcases hu with ((hcs | hcx1) | hcx2) | hcx3
  · left; left; left
    exact mul_mem (localDihedralGroup_le_csDihedralGroup 2 m hw) hcs
  · left; left; right
    rw [← fSet_two_one_eq_classCX1 hm] at hcx1 ⊢
    exact mul_fSet_of_mem_localDihedral hm hw hcx1
  · left; right
    rcases mem_classCX2_iff.mp hcx2 with ⟨⟨dir, k, l, e⟩, rfl⟩
    cases dir <;> simp only [cx2Eval_def, ite_true, ite_false, Bool.false_eq_true, ← mul_assoc]
    · exact classCX2_mem_of_parts hm fin2_01
        (mul_mem hw (localDihedralEval_mem_localDihedralGroup 2 m k l)) e.isLt
    · exact classCX2_mem_of_parts hm fin2_10
        (mul_mem hw (localDihedralEval_mem_localDihedralGroup 2 m k l)) e.isLt
  · right
    rcases mem_classCX3_iff.mp hcx3 with ⟨⟨k, l, e⟩, rfl⟩
    simp only [cx3Eval_def, ← mul_assoc]
    exact classCX3_mem_of_parts hm
      (mul_mem hw (localDihedralEval_mem_localDihedralGroup 2 m k l)) e.isLt

private lemma pCX_mul_classCX3_subset {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    {u : projUnitary 2} (hu : u ∈ classCX3 m) :
    pCX 2 hij * u ∈ (csDihedralGroup 2 m : Set (projUnitary 2)) ∪ classCX2 m := by
  rcases mem_classCX3_iff.mp hu with ⟨⟨k, l, e⟩, rfl⟩
  have hw := localDihedralEval_mem_localDihedralGroup 2 m k l
  obtain ⟨w', r, hw', hr, heq⟩ := pCX_mul_localDihedral_canonical hm hij hw
  rw [cx3Eval_def, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, heq]
  refine fSet_two_two_subset_cs_union_classCX2 hm ?_
  rcases fin2_cases_ne hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hid := evalCX3_left_pCX01 m r (e : ℕ)
    have h2 : pCX 2 fin2_10 * pT 2 m 0 ^ r * pT 2 m 1 ^ (e : ℕ) * pCX 2 fin2_01 ∈ fSet 2 m 2 := by
      have hmid : pT 2 m 0 ^ r * pT 2 m 1 ^ (e : ℕ) * pCX 2 fin2_01 ∈ fSet 2 m 1 :=
        mul_fSet_of_mem_localDihedral hm
          (mul_mem (pow_mem (pT_mem_localDihedral 2 m 0) r)
            (pow_mem (pT_mem_localDihedral 2 m 1) (e : ℕ)))
          (pCX_mem_fSet_one fin2_01)
      simpa only [mul_assoc] using pCX_mul_fSet fin2_10 hmid
    rw [show w' * pCX 2 fin2_01 * pT 2 m 1 ^ r * pCX 2 fin2_01 * pCX 2 fin2_10 *
        pT 2 m 1 ^ (e : ℕ) * pCX 2 fin2_01 =
        w' * (pCX 2 fin2_01 * pT 2 m 1 ^ r * pCX 2 fin2_01 * pCX 2 fin2_10 *
          pT 2 m 1 ^ (e : ℕ) * pCX 2 fin2_01) by simp only [mul_assoc], hid]
    exact mul_fSet_of_mem_localDihedral hm hw' h2
  · have hid := evalCX3_left_pCX10 m r (e : ℕ)
    have h2 : pT 2 m 0 ^ (e : ℕ) * pCX 2 fin2_01 * pT 2 m 1 ^ r * pCX 2 fin2_10 ∈ fSet 2 m 2 := by
      have h1 : pT 2 m 1 ^ r * pCX 2 fin2_10 ∈ fSet 2 m 1 :=
        mul_fSet_of_mem_localDihedral hm (pow_mem (pT_mem_localDihedral 2 m 1) r)
          (pCX_mem_fSet_one fin2_10)
      simpa only [mul_assoc] using
        mul_fSet_of_mem_localDihedral hm (pow_mem (pT_mem_localDihedral 2 m 0) (e : ℕ))
          (pCX_mul_fSet fin2_01 h1)
    rw [show w' * pCX 2 fin2_10 * pT 2 m 0 ^ r * pCX 2 fin2_01 * pCX 2 fin2_10 *
        pT 2 m 1 ^ (e : ℕ) * pCX 2 fin2_01 =
        w' * (pCX 2 fin2_10 * pT 2 m 0 ^ r * pCX 2 fin2_01 * pCX 2 fin2_10 *
          pT 2 m 1 ^ (e : ℕ) * pCX 2 fin2_01) by simp only [mul_assoc], hid]
    exact mul_fSet_of_mem_localDihedral hm hw' h2

private lemma pCX_mul_mem_union4 {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    {u : projUnitary 2} (hu : u ∈ union4 m) : pCX 2 hij * u ∈ union4 m := by
  rcases hu with ((hcs | hcx1) | hcx2) | hcx3
  · left; left; right
    exact pCX_mul_csDihedral_mem_classCX1 hm hij hcs
  · rcases pCX_mul_classCX1_subset hm hij hcx1 with h1 | h2
    · left; left; left; exact h1
    · left; right; exact h2
  · rcases pCX_mul_classCX2_subset hm hij hcx2 with h1 | h3
    · left; left; right; exact h1
    · right; exact h3
  · rcases pCX_mul_classCX3_subset hm hij hcx3 with hcs | h2
    · left; left; left; exact hcs
    · left; right; exact h2

/-- For `0 < m`, `cnotDihedralGroup 2 m` equals the union of `csDihedralGroup 2 m`,
`classCX1 m`, `classCX2 m`, and `classCX3 m`. -/
theorem cnotDihedralGroup_two_eq_union {m : ℕ} (hm : 0 < m) :
    (cnotDihedralGroup 2 m : Set (projUnitary 2)) =
      (csDihedralGroup 2 m : Set (projUnitary 2)) ∪ classCX1 m ∪ classCX2 m ∪ classCX3 m := by
  apply Set.Subset.antisymm
  · have hclosed : ∀ g ∈ cnotDihedralGroup 2 m,
        (∀ x ∈ union4 m, g * x ∈ union4 m) ∧ (∀ x ∈ union4 m, g⁻¹ * x ∈ union4 m) := by
      intro g hg
      rw [cnotDihedralGroup_def] at hg
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
      · rintro s ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩)
        · refine ⟨fun x hx ↦ localDihedral_mul_mem_union4 hm (pX_mem_localDihedral 2 m i) hx,
            fun x hx ↦ ?_⟩
          rw [pX_inv]
          exact localDihedral_mul_mem_union4 hm (pX_mem_localDihedral 2 m i) hx
        · refine ⟨fun x hx ↦ localDihedral_mul_mem_union4 hm (pT_mem_localDihedral 2 m i) hx,
            fun x hx ↦ ?_⟩
          exact localDihedral_mul_mem_union4 hm (inv_mem (pT_mem_localDihedral 2 m i)) hx
        · refine ⟨fun x hx ↦ pCX_mul_mem_union4 hm hij hx, fun x hx ↦ ?_⟩
          rw [pCX_inv]
          exact pCX_mul_mem_union4 hm hij hx
      · exact ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
      · rintro a b _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨fun x hx ↦ by rw [mul_assoc]; exact ha _ (hb _ hx),
          fun x hx ↦ by rw [mul_inv_rev, mul_assoc]; exact hb' _ (ha' _ hx)⟩
      · rintro a _ ⟨ha, ha'⟩
        exact ⟨ha', by simpa using ha⟩
    intro g hg
    have h1 : (1 : projUnitary 2) ∈ union4 m := Or.inl (Or.inl (Or.inl (one_mem _)))
    simpa only [union4, mul_one] using (hclosed g hg).1 1 h1
  · rintro u (((hcs | hcx1) | hcx2) | hcx3)
    · exact csDihedralGroup_le_cnotDihedralGroup 2 m hcs
    · exact classCX1_subset_cnotDihedral m hcx1
    · exact classCX2_subset_cnotDihedral m hcx2
    · exact classCX3_subset_cnotDihedral m hcx3

private lemma finite_csDihedral {m : ℕ} (hm : 0 < m) :
    (csDihedralGroup 2 m : Set (projUnitary 2)).Finite := by
  have : Finite (csDihedralGroup 2 m) := Nat.finite_of_card_ne_zero (by
    rw [card_csDihedralGroup hm]
    have hd : Nat.gcd m 2 ≤ 2 := Nat.gcd_le_right m (by decide)
    have hm3 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m hm
    have hle : Nat.gcd m 2 ≤ 4 * m ^ 3 := by omega
    exact Nat.ne_of_gt (Nat.div_pos hle (Nat.gcd_pos_of_pos_left 2 hm)))
  exact Set.toFinite _

private lemma finite_classCX1 {m : ℕ} (hm : 0 < m) : (classCX1 m).Finite := by
  rw [← fSet_two_one_eq_classCX1 hm]
  exact fSet_finite hm 1

/-- For `0 < m`, the two-qubit CNOT-Dihedral group has order `24 * m ^ 3 / gcd m 2`, proved
directly under standard Lean axioms. -/
theorem card_cnotDihedralGroup_two {m : ℕ} (hm : 0 < m) :
    Nat.card (cnotDihedralGroup 2 m) = 24 * m ^ 3 / Nat.gcd m 2 := by
  have hnc : Nat.card (cnotDihedralGroup 2 m) =
      (cnotDihedralGroup 2 m : Set (projUnitary 2)).ncard := Nat.card_coe_set_eq _
  have hcs_nc : (csDihedralGroup 2 m : Set (projUnitary 2)).ncard =
      Nat.card (csDihedralGroup 2 m) := (Nat.card_coe_set_eq _).symm
  rw [hnc, cnotDihedralGroup_two_eq_union hm]
  have hfin_cs := finite_csDihedral hm
  have hfin_1 := finite_classCX1 hm
  have hfin_2 := classCX2_finite m
  have hfin_3 := classCX3_finite m
  have hdisj12 : Disjoint ((csDihedralGroup 2 m : Set (projUnitary 2)) ∪ classCX1 m)
      (classCX2 m) :=
    Set.disjoint_union_left.mpr ⟨disjoint_csDihedral_classCX2 m, disjoint_classCX1_classCX2 m⟩
  have hdisj123 : Disjoint ((csDihedralGroup 2 m : Set (projUnitary 2)) ∪ classCX1 m ∪ classCX2 m)
      (classCX3 m) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨disjoint_csDihedral_classCX3 m, disjoint_classCX1_classCX3 m⟩,
      disjoint_classCX2_classCX3 m⟩
  rw [Set.ncard_union_eq hdisj123 (hfin_cs.union hfin_1 |>.union hfin_2) hfin_3,
    Set.ncard_union_eq hdisj12 (hfin_cs.union hfin_1) hfin_2,
    Set.ncard_union_eq (disjoint_csDihedral_classCX1 m) hfin_cs hfin_1,
    hcs_nc, card_csDihedralGroup hm, card_classCX1 hm, card_classCX2 hm, card_classCX3 hm]
  have hd : Nat.gcd m 2 ∣ m ^ 3 := (Nat.gcd_dvd_left m 2).trans (dvd_pow_self m (by decide))
  rw [Nat.mul_div_assoc 4 hd, Nat.mul_div_assoc 8 hd, Nat.mul_div_assoc 24 hd]
  ring

private lemma cxCount_eq_zero_of_isXTCSCircuit {n m : ℕ} {c : List (CircuitGate n m)}
    (hc : isXTCSCircuit c) : cxCount c = 0 := by
  induction c with
  | nil => simp
  | cons g c ih =>
    have hcm := (isXTCSCircuit_iff (g :: c)).mp hc
    have hg : gateIsXTCS g = true := hcm g List.mem_cons_self
    have hc' : isXTCSCircuit c := (isXTCSCircuit_iff c).mpr fun g' hg' ↦
      hcm g' (List.mem_cons_of_mem _ hg')
    cases g <;> simp_all

/-- Complete two-qubit classification and `CX`-gate optimality for `0 < m`: every element of
`cnotDihedralGroup 2 m` lies in a unique canonical class among `csDihedralGroup 2 m`
(`minCXCountCS = 0`), `classCX1 m` (`minCXCountCS = 1`), `classCX2 m` (`minCXCountCS = 2`),
and `classCX3 m` (`minCXCountCS = 3`). -/
theorem thm_CSCX_partition {m : ℕ} (hm : 0 < m) {u : projUnitary 2}
    (hu : u ∈ cnotDihedralGroup 2 m) :
    (u ∈ csDihedralGroup 2 m ∧ minCXCountCS 2 m u = 0) ∨
    (u ∈ classCX1 m ∧ minCXCountCS 2 m u = 1) ∨
    (u ∈ classCX2 m ∧ minCXCountCS 2 m u = 2) ∨
    (u ∈ classCX3 m ∧ minCXCountCS 2 m u = 3) := by
  have hu' : u ∈ (csDihedralGroup 2 m : Set (projUnitary 2)) ∪
      classCX1 m ∪ classCX2 m ∪ classCX3 m := by
    rw [← cnotDihedralGroup_two_eq_union hm]
    exact hu
  rcases hu' with ((hcs | hcx1) | hcx2) | hcx3
  · left
    refine ⟨hcs, ?_⟩
    obtain ⟨c, hc, he⟩ := exists_xt_cs_circuit_of_mem_csDihedral hm hcs
    exact minCXCountCS_eq_of_hasExact (hasExactCXCountCS_iff.mpr
      ⟨⟨c, cxCount_eq_zero_of_isXTCSCircuit hc, he⟩, fun _ _ ↦ Nat.zero_le _⟩)
  · right; left; exact ⟨hcx1, minCXCountCS_eq_of_hasExact (classCX1_hasExactCXCountCS hm hcx1)⟩
  · right; right; left
    exact ⟨hcx2, minCXCountCS_eq_of_hasExact (classCX2_hasExactCXCountCS hm hcx2)⟩
  · right; right; right
    exact ⟨hcx3, minCXCountCS_eq_of_hasExact (classCX3_hasExactCXCountCS hm hcx3)⟩

/-- Exact one-step `CX` layer cardinality `|F(1)| = (2m / gcd m 2) * |F(0)|` on two qubits for
all `0 < m`. -/
theorem rem_fSet_two_one {m : ℕ} (hm : 0 < m) :
    (fSet 2 m 1).ncard = (2 * m / Nat.gcd m 2) * (fSet 2 m 0).ncard := by
  rw [fSet_two_one_eq_classCX1 hm, card_classCX1 hm, card_fSet_zero hm]
  have hd1 : Nat.gcd m 2 ∣ m := Nat.gcd_dvd_left m 2
  have hd3 : Nat.gcd m 2 ∣ m ^ 3 := hd1.trans (dvd_pow_self m (by decide))
  rw [Nat.mul_div_assoc 8 hd3, Nat.mul_div_assoc 2 hd1, mul_assoc 2,
    Nat.div_mul_right_comm hd1 ((2 * m) ^ 2)]
  have hpow : m * (2 * m) ^ 2 = 4 * m ^ 3 := by ring
  rw [hpow, Nat.mul_div_assoc 4 hd3]
  ring

private lemma hSet_two_one_eq_union {m : ℕ} (hm : 0 < m) :
    hSet 2 m 1 =
      (fun w ↦ pCS 2 m fin2_01 * w) '' (localDihedralGroup 2 m : Set (projUnitary 2)) ∪
      (fun w ↦ (pCS 2 m fin2_01)⁻¹ * w) '' (localDihedralGroup 2 m : Set (projUnitary 2)) := by
  ext u
  constructor
  · intro hu
    obtain ⟨i, j, hij, e, he, w, hw, rfl⟩ := hSet_succ_decomposition hm hu
    have hw_loc : w ∈ localDihedralGroup 2 m := (mem_hSet_zero_iff hm w).mp hw
    have hij_eq : i = 0 ∧ j = 1 := by constructor <;> ext <;> omega
    rcases hij_eq with ⟨rfl, rfl⟩
    rcases he with rfl | rfl
    · left; exact ⟨w, hw_loc, by simp⟩
    · right; exact ⟨w, hw_loc, by simp⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · obtain ⟨c, hc, rfl⟩ := exists_xt_circuit_of_mem_localDihedral hm hw
      rw [mem_hSet_iff]
      refine ⟨.cs 0 1 fin2_01 :: c, ?_, ?_, by simp⟩
      · rw [isXTCSCircuit_iff]
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · simp
        · exact (isXTCSCircuit_iff c).mp (isXTCircuit_isXTCSCircuit hc) g hg
      · simp [csCount_eq_zero_of_isXTCircuit hc]
    · obtain ⟨c, hc, rfl⟩ := exists_xt_circuit_of_mem_localDihedral hm hw
      rw [mem_hSet_iff]
      refine ⟨.csInv 0 1 fin2_01 :: c, ?_, ?_, by simp⟩
      · rw [isXTCSCircuit_iff]
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · simp
        · exact (isXTCSCircuit_iff c).mp (isXTCircuit_isXTCSCircuit hc) g hg
      · simp [csCount_eq_zero_of_isXTCircuit hc]

/-- When `0 < m` and `m / gcd m 2 ≤ 2` (i.e. `m ∈ {1, 2, 4}`), `CS^2 = 1` so
`|H(1)| = |H(0)|` on two qubits. -/
theorem card_hSet_two_one_of_le_two {m : ℕ} (hm : 0 < m) (hle : m / Nat.gcd m 2 ≤ 2) :
    (hSet 2 m 1).ncard = (hSet 2 m 0).ncard := by
  let A : Set (projUnitary 2) :=
    (fun w ↦ pCS 2 m fin2_01 * w) '' (localDihedralGroup 2 m : Set (projUnitary 2))
  let B : Set (projUnitary 2) :=
    (fun w ↦ (pCS 2 m fin2_01)⁻¹ * w) '' (localDihedralGroup 2 m : Set (projUnitary 2))
  have hq_pos : 0 < m / Nat.gcd m 2 := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m 2))
    (Nat.gcd_pos_of_pos_left 2 hm)
  have hdvd : ((m / Nat.gcd m 2 : ℕ) : ℤ) ∣ 2 := by
    have hcases : m / Nat.gcd m 2 = 1 ∨ m / Nat.gcd m 2 = 2 := by omega
    rcases hcases with h | h <;> rw [h] <;> norm_num
  have hp2 : pCS 2 m fin2_01 ^ (2 : ℤ) = 1 :=
    (pCS_zpow_eq_one_iff hm fin2_01 2).mpr hdvd
  have hinv : (pCS 2 m fin2_01)⁻¹ = pCS 2 m fin2_01 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_two, ← zpow_natCast]
    exact hp2
  have hBA : B = A := by simp only [A, B, hinv]
  have hunion : hSet 2 m 1 = A ∪ B := hSet_two_one_eq_union hm
  have h0 : hSet 2 m 0 = (localDihedralGroup 2 m : Set (projUnitary 2)) :=
    Set.ext (mem_hSet_zero_iff hm)
  rw [hunion, hBA, Set.union_self, h0]
  exact Set.ncard_image_of_injective _ (mul_right_injective _)

/-- On two qubits for `0 < m`, `|H(1)| = 2 * |H(0)|` holds if and only if `3 ≤ m / gcd m 2`
(failing when `m ∈ {1, 2, 4}`). -/
theorem rem_hSet_two_one_iff {m : ℕ} (hm : 0 < m) :
    (hSet 2 m 1).ncard = 2 * (hSet 2 m 0).ncard ↔ 3 ≤ m / Nat.gcd m 2 := by
  let A : Set (projUnitary 2) :=
    (fun w ↦ pCS 2 m fin2_01 * w) '' (localDihedralGroup 2 m : Set (projUnitary 2))
  let B : Set (projUnitary 2) :=
    (fun w ↦ (pCS 2 m fin2_01)⁻¹ * w) '' (localDihedralGroup 2 m : Set (projUnitary 2))
  have h0 : hSet 2 m 0 = (localDihedralGroup 2 m : Set (projUnitary 2)) :=
    Set.ext (mem_hSet_zero_iff hm)
  have hfinL : (localDihedralGroup 2 m : Set (projUnitary 2)).Finite := by
    rw [← h0]
    exact hSet_finite hm 0
  have hfinA : A.Finite := hfinL.image _
  have hfinB : B.Finite := hfinL.image _
  have hcardL : (localDihedralGroup 2 m : Set (projUnitary 2)).ncard = (hSet 2 m 0).ncard := by
    rw [h0]
  have hcardA : A.ncard = (hSet 2 m 0).ncard := by
    rw [← hcardL]
    exact Set.ncard_image_of_injective _ (mul_right_injective _)
  have hcardB : B.ncard = (hSet 2 m 0).ncard := by
    rw [← hcardL]
    exact Set.ncard_image_of_injective _ (mul_right_injective _)
  have hunion : hSet 2 m 1 = A ∪ B := hSet_two_one_eq_union hm
  constructor
  · intro heq
    by_contra hlt
    have hle : m / Nat.gcd m 2 ≤ 2 := by omega
    have h1 := card_hSet_two_one_of_le_two hm hle
    have hpos : 0 < (hSet 2 m 0).ncard := by
      rw [card_hSet_zero hm]
      positivity
    omega
  · intro hge
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro u ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
      dsimp only at heq
      have hp : pCS 2 m fin2_01 ^ (2 : ℤ) = w₂ * w₁⁻¹ := by
        calc pCS 2 m fin2_01 ^ (2 : ℤ)
            = pCS 2 m fin2_01 * (pCS 2 m fin2_01 * w₁ * w₁⁻¹) := by
              rw [zpow_two]; simp [mul_assoc]
          _ = pCS 2 m fin2_01 * ((pCS 2 m fin2_01)⁻¹ * w₂ * w₁⁻¹) := by rw [heq]
          _ = w₂ * w₁⁻¹ := by simp [← mul_assoc]
      have hmem : pCS 2 m fin2_01 ^ (2 : ℤ) ∈ localDihedralGroup 2 m := by
        rw [hp]
        exact mul_mem hw₂ (inv_mem hw₁)
      have hdvd := (pCS_zpow_mem_localDihedral_iff hm fin2_01 2).mp hmem
      have hdvd_nat : m / Nat.gcd m 2 ∣ 2 := Int.natCast_dvd.mp hdvd
      have hle : m / Nat.gcd m 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd_nat
      omega
    rw [hunion, Set.ncard_union_eq hdisj hfinA hfinB, hcardA, hcardB, two_mul]

end TheoremCSCXAndRemark

end Papers.arxiv_2006_12042
