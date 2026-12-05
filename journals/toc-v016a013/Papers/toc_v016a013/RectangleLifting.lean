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
public import Papers.toc_v016a013.RowFullRange
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting for rectangle-DAGs (Section 5 and Theorem 3.1)

This module formalizes:

* **Section 5.1 (Game semantics for DAGs)**: the Explorer–Adversary pebble game (`ExplorerWins`)
  and the Atserias–Dalmau width characterization (`conjWidth_le_of_explorerWins`,
  `explorerWins_of_conjDAG`, `paper.md:210-217`).
* **Deduplication of conjunction-DAGs** (`dedup_conjDAG`) and the **upper bound** of Theorem 3.1
  (`rectDAG_composeInd_le`, `paper.md:91, 101`).
* **Sections 5.2–5.3 (Rectangle-DAG lifting lower bound)**: reverse-topological cumulative error
  accounting via Lemma 4.5 and single-row extraction via Lemma 4.4 (`conjWidth_le_of_rectDAG`,
  `paper.md:221-256`).
* **Theorem 3.1** (`theorem_3_1`, `paper.md:98-102`): for `m = n ^ 60` (`n ≥ 1024`) and any total
  search problem `S ⊆ {0, 1}^n × O`,
  `n ^ (w(S) / 2) ≤ rect-DAG(S ∘ IND_m^n) ≤ n ^ (125 * w(S))`.
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib.Communication.Lifting

/-! ### Section 5.1: Explorer–Adversary game and Atserias–Dalmau characterization -/

/-- Winning positions for Explorer in the width-`w` Explorer–Adversary game on search problem `S`
(`paper.md:210-217`). -/
inductive ExplorerWins {n : ℕ} {O : Type*} (S : SearchProblem (Fin n → Bool) O) (w : ℕ) :
    PartialAssign n → Prop where
  | leaf {ρ : PartialAssign n} (hw : ρ.width ≤ w) (o : O)
      (ho : ρ.subcube ⊆ {z | S z o}) : ExplorerWins S w ρ
  | query {ρ : PartialAssign n} (hw : ρ.width ≤ w) (i : Fin n) (hi : ρ i = none)
      (hw' : (ρ.set i (some false)).width ≤ w)
      (h0 : ExplorerWins S w (ρ.set i (some false)))
      (h1 : ExplorerWins S w (ρ.set i (some true))) : ExplorerWins S w ρ
  | forget {ρ : PartialAssign n} (hw : ρ.width ≤ w) (i : Fin n) (hi : (ρ i).isSome)
      (h : ExplorerWins S w (ρ.set i none)) : ExplorerWins S w ρ

/-- If `ρ₂` extends `ρ₁` (with `ρ₂.width ≤ w`), Explorer can forget the extra fixed coordinates
to move from `ρ₂` to `ρ₁`. -/
theorem ExplorerWins.forget_of_extends {n w : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O} {ρ₁ ρ₂ : PartialAssign n}
    (hw : ρ₂.width ≤ w) (hext : PartialAssign.Extends ρ₁ ρ₂)
    (hwin : ExplorerWins S w ρ₁) : ExplorerWins S w ρ₂ := by
  suffices h : ∀ k (ρ₂ : PartialAssign n), (ρ₂.fix \ ρ₁.fix).card = k →
      ρ₂.width ≤ w → PartialAssign.Extends ρ₁ ρ₂ → ExplorerWins S w ρ₂ from
    h _ ρ₂ rfl hw hext
  intro k
  induction k with
  | zero =>
    intro ρ₂ hk _ hext
    have hsub : ρ₂.fix ⊆ ρ₁.fix := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk)
    have heq : ρ₂ = ρ₁ := by
      funext i
      cases h1 : ρ₁ i with
      | some b => exact hext i b h1
      | none =>
        cases h2 : ρ₂ i with
        | none => rfl
        | some b =>
          have hi2 : i ∈ ρ₂.fix := (PartialAssign.mem_fix ρ₂ i).mpr (by simp [h2])
          have hi1 : i ∈ ρ₁.fix := hsub hi2
          rw [PartialAssign.mem_fix, h1] at hi1
          simp at hi1
    exact heq ▸ hwin
  | succ k ih =>
    intro ρ₂ hk hw₂ hext
    have hne : (ρ₂.fix \ ρ₁.fix).Nonempty := card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨hi2, hi1⟩ := mem_sdiff.mp hi
    have hisome : (ρ₂ i).isSome := (PartialAssign.mem_fix ρ₂ i).mp hi2
    have hnone1 : ρ₁ i = none := by
      cases h1 : ρ₁ i with
      | none => rfl
      | some b => exact absurd ((PartialAssign.mem_fix ρ₁ i).mpr (by simp [h1])) hi1
    refine ExplorerWins.forget hw₂ i hisome (ih (ρ₂.set i none) ?_ ?_ ?_)
    · have hsdiff : (ρ₂.set i none).fix \ ρ₁.fix = (ρ₂.fix \ ρ₁.fix).erase i := by
        rw [PartialAssign.fix_set_none]
        ext j
        by_cases hji : j = i <;> simp [hji]
      rw [hsdiff, card_erase_of_mem hi, hk]
      omega
    · exact (PartialAssign.width_set_none_le ρ₂ i).trans hw₂
    · intro j b hj1
      have hji : j ≠ i := fun h => by subst h; rw [hnone1] at hj1; cases hj1
      rw [PartialAssign.set_ne ρ₂ hji]
      exact hext j b hj1

/-- Explorer can query all free coordinates in a set `J` one by one as long as `|fix ρ ∪ J| ≤ w`. -/
theorem ExplorerWins.query_set {n w : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O} {ρ : PartialAssign n}
    (J : Finset (Fin n)) (hwJ : (ρ.fix ∪ J).card ≤ w)
    (hwin : ∀ z ∈ ρ.subcube, ExplorerWins S w (ρ.extendBy J z)) :
    ExplorerWins S w ρ := by
  suffices h : ∀ k (ρ : PartialAssign n) (J : Finset (Fin n)), (J \ ρ.fix).card = k →
      (ρ.fix ∪ J).card ≤ w →
      (∀ z ∈ ρ.subcube, ExplorerWins S w (ρ.extendBy J z)) →
      ExplorerWins S w ρ from
    h _ ρ J rfl hwJ hwin
  intro k
  induction k with
  | zero =>
    intro ρ J hk _ hwin
    have hJsub : J ⊆ ρ.fix := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk)
    obtain ⟨z₀, hz₀⟩ := ρ.subcube_nonempty
    have heq : ρ.extendBy J z₀ = ρ := by
      funext i
      by_cases hi : i ∈ J
      · have hfix := (PartialAssign.mem_fix ρ i).mp (hJsub hi)
        cases hρi : ρ i with
        | none => simp [hρi] at hfix
        | some b =>
          rw [PartialAssign.extendBy_of_mem ρ hi]
          exact congrArg some (hz₀ i b hρi)
      · exact PartialAssign.extendBy_of_notMem ρ hi
    exact heq ▸ hwin z₀ hz₀
  | succ k ih =>
    intro ρ J hk hwJ hwin
    have hne : (J \ ρ.fix).Nonempty := card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨hiJ, hi_notfix⟩ := mem_sdiff.mp hi
    have hri : ρ i = none := by
      cases h : ρ i with
      | none => rfl
      | some b => exact absurd ((PartialAssign.mem_fix ρ i).mpr (by simp [h])) hi_notfix
    have hw_ρ : ρ.width ≤ w := (card_le_card subset_union_left).trans hwJ
    have hw_set (b : Bool) : ((ρ.set i (some b)).fix ∪ J).card ≤ w := by
      have hsub : (ρ.set i (some b)).fix ∪ J ⊆ ρ.fix ∪ J := by
        intro j hj
        rw [mem_union] at hj ⊢
        rcases hj with hj | hj
        · by_cases hji : j = i
          · exact .inr (hji ▸ hiJ)
          · rw [PartialAssign.mem_fix, PartialAssign.set_ne ρ hji] at hj
            exact .inl ((PartialAssign.mem_fix ρ j).mpr hj)
        · exact .inr hj
      exact (card_le_card hsub).trans hwJ
    have hw_false : (ρ.set i (some false)).width ≤ w :=
      (card_le_card subset_union_left).trans (hw_set false)
    have hcard (b : Bool) : (J \ (ρ.set i (some b)).fix).card = k := by
      have hsdiff : J \ (ρ.set i (some b)).fix = (J \ ρ.fix).erase i := by
        rw [PartialAssign.fix_set_some]
        ext j
        by_cases hji : j = i <;> simp [hji]
      rw [hsdiff, card_erase_of_mem hi, hk]
      omega
    have hbranch (b : Bool) : ExplorerWins S w (ρ.set i (some b)) := by
      refine ih (ρ.set i (some b)) J (hcard b) (hw_set b) fun z hz => ?_
      have hz' : z ∈ ρ.subcube ∧ z i = b := by
        rwa [PartialAssign.subcube_set_some ρ i b hri] at hz
      have hext : (ρ.set i (some b)).extendBy J z = ρ.extendBy J z := by
        funext j
        by_cases hj : j ∈ J
        · rw [PartialAssign.extendBy_of_mem _ hj, PartialAssign.extendBy_of_mem _ hj]
        · have hji : j ≠ i := fun h => hj (h ▸ hiJ)
          rw [PartialAssign.extendBy_of_notMem _ hj, PartialAssign.extendBy_of_notMem _ hj,
            PartialAssign.set_ne ρ hji]
      rw [hext]
      exact hwin z hz'.1
    exact ExplorerWins.query hw_ρ i hri hw_false (hbranch false) (hbranch true)

/-- Any Explorer winning position at width `w` yields a width-`w` conjunction sub-DAG. -/
theorem exists_subFDAG_of_explorerWins {n w : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O} {ρ : PartialAssign n}
    (hwin : ExplorerWins S w ρ) :
    Nonempty (SubFDAG (ConjunctionsOfWidth n w) S ρ.subcube) := by
  induction hwin with
  | @leaf ρ hw o ho =>
    exact ⟨SubFDAG.leaf (.inr ⟨ρ, hw, rfl⟩) o ho⟩
  | @query ρ hw i hi _ _ _ ih0 ih1 =>
    obtain ⟨D0⟩ := ih0
    obtain ⟨D1⟩ := ih1
    exact ⟨SubFDAG.join (.inr ⟨ρ, hw, rfl⟩) (PartialAssign.subcube_subset_set_union ρ i hi) D0 D1⟩
  | @forget ρ hw i _ _ ih =>
    obtain ⟨D⟩ := ih
    have hsub : ρ.subcube ⊆ (ρ.set i none).subcube := by
      rw [PartialAssign.subcube_subset_iff]
      intro j b hj
      by_cases hji : j = i
      · subst hji; rw [PartialAssign.set_self] at hj; cases hj
      · rwa [PartialAssign.set_ne ρ hji] at hj
    exact ⟨SubFDAG.join (.inr ⟨ρ, hw, rfl⟩) (fun z hz => .inl (hsub hz)) D D⟩

/-- **Atserias–Dalmau (soundness direction)** (`paper.md:217`): if Explorer wins from `*ⁿ` at
width `w`, then `w(S) ≤ w`. -/
theorem conjWidth_le_of_explorerWins {n w : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    (hwin : ExplorerWins S w (PartialAssign.empty n)) :
    conjWidth S ≤ w := by
  obtain ⟨D⟩ := exists_subFDAG_of_explorerWins hwin
  rw [PartialAssign.subcube_empty] at D
  exact conjWidth_le_of_dag D.toFDAG

/-- **Atserias–Dalmau (completeness direction)** (`paper.md:217`): a width-`w` conjunction-DAG
solving `S` gives an Explorer winning strategy of width `w + 1`. -/
theorem explorerWins_of_conjDAG {n w : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    (D : FDAG (ConjunctionsOfWidth n w) S) :
    ExplorerWins S (w + 1) (PartialAssign.empty n) := by
  have hnode : ∀ (k : ℕ) (hk : k < D.size) (ρ : PartialAssign n),
      ρ.width ≤ w → D.feasible ⟨k, hk⟩ = ρ.subcube → ExplorerWins S (w + 1) ρ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk ρ hwρ hfeas
      cases hkind : D.kind ⟨k, hk⟩ with
      | leaf o =>
        have hleaf := D.leaf_subset ⟨k, hk⟩ o hkind
        rw [hfeas] at hleaf
        exact ExplorerWins.leaf (hwρ.trans (Nat.le_succ w)) o hleaf
      | internal l r =>
        have hcov := D.internal_subset ⟨k, hk⟩ l r hkind
        rw [hfeas] at hcov
        have hl_mem := D.mem_family ⟨l.val, l.isLt.trans hk⟩
        have hr_mem := D.mem_family ⟨r.val, r.isLt.trans hk⟩
        rcases hl_mem with hl_empty | ⟨ρ₁, hw₁, hl_eq⟩
        · rw [hl_empty, Set.empty_union] at hcov
          rcases hr_mem with hr_empty | ⟨ρ₂, hw₂, hr_eq⟩
          · rw [hr_empty] at hcov
            obtain ⟨z, hz⟩ := ρ.subcube_nonempty
            exact False.elim (hcov hz)
          · rw [hr_eq] at hcov
            have hext : PartialAssign.Extends ρ₂ ρ := PartialAssign.subcube_subset_iff.mp hcov
            exact (ih r.val r.isLt (r.isLt.trans hk) ρ₂ hw₂ hr_eq).forget_of_extends
              (hwρ.trans (Nat.le_succ w)) hext
        · rcases hr_mem with hr_empty | ⟨ρ₂, hw₂, hr_eq⟩
          · rw [hl_eq, hr_empty, Set.union_empty] at hcov
            have hext : PartialAssign.Extends ρ₁ ρ := PartialAssign.subcube_subset_iff.mp hcov
            exact (ih l.val l.isLt (l.isLt.trans hk) ρ₁ hw₁ hl_eq).forget_of_extends
              (hwρ.trans (Nat.le_succ w)) hext
          · rw [hl_eq, hr_eq] at hcov
            have hwin1 := ih l.val l.isLt (l.isLt.trans hk) ρ₁ hw₁ hl_eq
            have hwin2 := ih r.val r.isLt (r.isLt.trans hk) ρ₂ hw₂ hr_eq
            rcases PartialAssign.subcube_subset_union_subcube hcov with h1 | h2 |
                ⟨i, b, hi, hi1, hi2, hall1, hall2⟩
            · exact hwin1.forget_of_extends (hwρ.trans (Nat.le_succ w))
                (PartialAssign.subcube_subset_iff.mp h1)
            · exact hwin2.forget_of_extends (hwρ.trans (Nat.le_succ w))
                (PartialAssign.subcube_subset_iff.mp h2)
            · have hext_b (c : Bool) (ρc : PartialAssign n) (hc : ρc i = some c)
                  (hall : ∀ j d, j ≠ i → ρc j = some d → ρ j = some d) :
                  PartialAssign.Extends ρc (ρ.set i (some c)) := by
                intro j d hj
                by_cases hji : j = i
                · subst hji
                  rw [hc] at hj; cases hj
                  exact PartialAssign.set_self ρ j (some c)
                · rw [PartialAssign.set_ne ρ hji]
                  exact hall j d hji hj
              have hwf : (ρ.set i (some false)).width ≤ w + 1 :=
                (PartialAssign.width_set_some_le ρ i false).trans (Nat.add_le_add_right hwρ 1)
              have hwt : (ρ.set i (some true)).width ≤ w + 1 :=
                (PartialAssign.width_set_some_le ρ i true).trans (Nat.add_le_add_right hwρ 1)
              cases b
              · exact ExplorerWins.query (hwρ.trans (Nat.le_succ w)) i hi hwf
                  (hwin1.forget_of_extends hwf (hext_b false ρ₁ hi1 hall1))
                  (hwin2.forget_of_extends hwt (hext_b true ρ₂ (by simpa using hi2) hall2))
              · exact ExplorerWins.query (hwρ.trans (Nat.le_succ w)) i hi hwf
                  (hwin2.forget_of_extends hwf (hext_b false ρ₂ (by simpa using hi2) hall2))
                  (hwin1.forget_of_extends hwt (hext_b true ρ₁ hi1 hall1))
  exact hnode D.root.val D.root.isLt (PartialAssign.empty n) (by simp)
    (by rw [D.root_eq, PartialAssign.subcube_empty])

/-! ### Sections 5.2–5.3: Rectangle-DAG lifting lower bound -/

/-- Auxiliary builder for the reverse-topological error accumulation of Section 5.3
(`paper.md:239-251`): given a rectangle-DAG `D` and parameter `k`, produces cumulative error sets
`XerrStar`, `YerrStar` and per-node error sets `Xerr`, `Yerr` and cleaned rectangles `X'`, `Y'`. -/
private structure RectErrorTrace {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    (D : FDAG (Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S))
    (hm : 1 ≤ m) (k : ℝ) where
  Xorig : Fin D.size → Finset (Fin n → Fin m)
  Yorig : Fin D.size → Finset (Fin n → Fin m → Bool)
  feas_eq : ∀ v, D.feasible v = (Xorig v : Set _) ×ˢ (Yorig v : Set _)
  XerrStar : Fin (D.size + 1) → Finset (Fin n → Fin m)
  YerrStar : Fin (D.size + 1) → Finset (Fin n → Fin m → Bool)
  XerrNode : Fin D.size → Finset (Fin n → Fin m)
  YerrNode : Fin D.size → Finset (Fin n → Fin m → Bool)
  XerrStar_zero : XerrStar 0 = ∅
  YerrStar_zero : YerrStar 0 = ∅
  XerrStar_succ : ∀ v : Fin D.size, XerrStar v.succ = XerrStar v.castSucc ∪ XerrNode v
  YerrStar_succ : ∀ v : Fin D.size, YerrStar v.succ = YerrStar v.castSucc ∪ YerrNode v
  XerrNode_dens : ∀ v, ((XerrNode v).card : ℝ) / (m : ℝ) ^ n ≤ (2 : ℝ) ^ (-k)
  YerrNode_dens : ∀ v, ((YerrNode v).card : ℝ) / (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (-k)
  part_dichotomy : ∀ v, ∀ P ∈ rectScheme hm univ
      (Xorig v \ XerrStar v.castSucc) (Yorig v \ YerrStar v.castSucc),
      (IsRhoStructured P.assign P.row P.col ∧
        (P.assign.width : ℝ) ≤ 20 * k / Real.logb 2 m) ∨
      ((P.row : Set (Fin n → Fin m)) ×ˢ (P.col : Set (Fin n → Fin m → Bool)) ⊆
        (XerrNode v : Set (Fin n → Fin m)) ×ˢ (Set.univ : Set (Fin n → Fin m → Bool)) ∪
        (Set.univ : Set (Fin n → Fin m)) ×ˢ (YerrNode v : Set (Fin n → Fin m → Bool)))
  query_align : ∀ v, ∀ x, x ∉ XerrNode v →
      ∃ Ix : Finset (Fin n), (Ix.card : ℝ) ≤ 20 * k / Real.logb 2 m ∧
        ∀ P ∈ rectScheme hm univ
          (Xorig v \ XerrStar v.castSucc) (Yorig v \ YerrStar v.castSucc),
          x ∈ P.row → P.assign.fix ⊆ Ix

private theorem RectErrorTrace.XerrStar_mono {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    {D : FDAG (Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S)}
    {hm : 1 ≤ m} {k : ℝ} (T : RectErrorTrace D hm k) :
    ∀ {a b : Fin (D.size + 1)}, a ≤ b → T.XerrStar a ⊆ T.XerrStar b := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; exact subset_rfl
  | succ d ih =>
    have hbpos : 0 < b.val := by omega
    let b' : Fin D.size := ⟨b.val - 1, by omega⟩
    have hb_eq : b = b'.succ := Fin.ext (by simp [b']; omega)
    have h1 : a ≤ b'.castSucc := by change a.val ≤ b.val - 1; omega
    have h2 : b'.castSucc.val = a.val + d := by change b.val - 1 = a.val + d; omega
    rw [hb_eq, T.XerrStar_succ]
    exact (ih h1 h2).trans subset_union_left

private theorem RectErrorTrace.YerrStar_mono {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    {D : FDAG (Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S)}
    {hm : 1 ≤ m} {k : ℝ} (T : RectErrorTrace D hm k) :
    ∀ {a b : Fin (D.size + 1)}, a ≤ b → T.YerrStar a ⊆ T.YerrStar b := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; exact subset_rfl
  | succ d ih =>
    have hbpos : 0 < b.val := by omega
    let b' : Fin D.size := ⟨b.val - 1, by omega⟩
    have hb_eq : b = b'.succ := Fin.ext (by simp [b']; omega)
    have h1 : a ≤ b'.castSucc := by change a.val ≤ b.val - 1; omega
    have h2 : b'.castSucc.val = a.val + d := by change b.val - 1 = a.val + d; omega
    rw [hb_eq, T.YerrStar_succ]
    exact (ih h1 h2).trans subset_union_left

private theorem RectErrorTrace.XerrStar_dens {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    {D : FDAG (Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S)}
    {hm : 1 ≤ m} {k : ℝ} (T : RectErrorTrace D hm k) (t : Fin (D.size + 1)) :
    ((T.XerrStar t).card : ℝ) / (m : ℝ) ^ n ≤ (t.val : ℝ) * (2 : ℝ) ^ (-k) := by
  obtain ⟨j, hj⟩ := t
  induction j with
  | zero =>
    have h0 : (⟨0, hj⟩ : Fin (D.size + 1)) = 0 := rfl
    rw [h0, T.XerrStar_zero]
    simp
  | succ j ih =>
    let v : Fin D.size := ⟨j, by omega⟩
    have hsucc : (⟨j + 1, hj⟩ : Fin (D.size + 1)) = v.succ := rfl
    rw [hsucc, T.XerrStar_succ]
    have hunion : ((T.XerrStar v.castSucc ∪ T.XerrNode v).card : ℝ) ≤
        ((T.XerrStar v.castSucc).card : ℝ) + ((T.XerrNode v).card : ℝ) := by
      exact_mod_cast card_union_le _ _
    have hprev := ih (by omega)
    have hnode := T.XerrNode_dens v
    calc ((T.XerrStar v.castSucc ∪ T.XerrNode v).card : ℝ) / (m : ℝ) ^ n
        ≤ (((T.XerrStar v.castSucc).card : ℝ) + ((T.XerrNode v).card : ℝ)) / (m : ℝ) ^ n := by
          gcongr
      _ = ((T.XerrStar v.castSucc).card : ℝ) / (m : ℝ) ^ n +
            ((T.XerrNode v).card : ℝ) / (m : ℝ) ^ n := add_div _ _ _
      _ ≤ (j : ℝ) * (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-k) := add_le_add hprev hnode
      _ = ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-k) := by push_cast; ring

private theorem RectErrorTrace.YerrStar_dens {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    {D : FDAG (Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S)}
    {hm : 1 ≤ m} {k : ℝ} (T : RectErrorTrace D hm k) (t : Fin (D.size + 1)) :
    ((T.YerrStar t).card : ℝ) / (2 : ℝ) ^ (m * n) ≤ (t.val : ℝ) * (2 : ℝ) ^ (-k) := by
  obtain ⟨j, hj⟩ := t
  induction j with
  | zero =>
    have h0 : (⟨0, hj⟩ : Fin (D.size + 1)) = 0 := rfl
    rw [h0, T.YerrStar_zero]
    simp
  | succ j ih =>
    let v : Fin D.size := ⟨j, by omega⟩
    have hsucc : (⟨j + 1, hj⟩ : Fin (D.size + 1)) = v.succ := rfl
    rw [hsucc, T.YerrStar_succ]
    have hunion : ((T.YerrStar v.castSucc ∪ T.YerrNode v).card : ℝ) ≤
        ((T.YerrStar v.castSucc).card : ℝ) + ((T.YerrNode v).card : ℝ) := by
      exact_mod_cast card_union_le _ _
    have hprev := ih (by omega)
    have hnode := T.YerrNode_dens v
    calc ((T.YerrStar v.castSucc ∪ T.YerrNode v).card : ℝ) / (2 : ℝ) ^ (m * n)
        ≤ (((T.YerrStar v.castSucc).card : ℝ) + ((T.YerrNode v).card : ℝ)) / (2 : ℝ) ^ (m * n) := by
          gcongr
      _ = ((T.YerrStar v.castSucc).card : ℝ) / (2 : ℝ) ^ (m * n) +
            ((T.YerrNode v).card : ℝ) / (2 : ℝ) ^ (m * n) := add_div _ _ _
      _ ≤ (j : ℝ) * (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-k) := add_le_add hprev hnode
      _ = ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-k) := by push_cast; ring

/-- Construct the reverse-topological error trace for any rectangle-DAG `D` via Lemma 4.5. -/
private noncomputable def buildRectErrorTrace {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    (hn : 1 ≤ n) (hm : 2 ^ 20 ≤ m) {k : ℝ} (hk : 0 ≤ k)
    (hYbound : (4 * (m : ℝ)) ^ n * (2 : ℝ) ^ (-(n ^ 2 : ℝ)) ≤ (2 : ℝ) ^ (-k))
    (D : FDAG (Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S)) :
    RectErrorTrace D (by omega : 1 ≤ m) k := by
  classical
  have hm1 : 1 ≤ m := by omega
  -- Extract Finset factors `Xorig v` and `Yorig v` for each node `v`.
  have hrect : ∀ v : Fin D.size,
      ∃ (Xv : Finset (Fin n → Fin m)) (Yv : Finset (Fin n → Fin m → Bool)),
        D.feasible v = (Xv : Set _) ×ˢ (Yv : Set _) := by
    intro v
    obtain ⟨A, B, hAB⟩ := D.mem_family v
    exact ⟨A.toFinset, B.toFinset, by simpa using hAB⟩
  let Xorig : Fin D.size → Finset (Fin n → Fin m) := fun v => (hrect v).choose
  let Yorig : Fin D.size → Finset (Fin n → Fin m → Bool) := fun v => (hrect v).choose_spec.choose
  have hfeas : ∀ v, D.feasible v = (Xorig v : Set _) ×ˢ (Yorig v : Set _) :=
    fun v => (hrect v).choose_spec.choose_spec
  -- Build `(XerrStar t, YerrStar t)` by recursion on `t : ℕ`.
  let step : (t : ℕ) → Finset (Fin n → Fin m) × Finset (Fin n → Fin m → Bool) :=
    Nat.rec (∅, ∅) fun t prev =>
      if ht : t < D.size then
        let v : Fin D.size := ⟨t, ht⟩
        let h45 := lemma_4_5 hn hm hk hYbound (Xorig v \ prev.1) (Yorig v \ prev.2)
        (prev.1 ∪ h45.choose, prev.2 ∪ h45.choose_spec.choose)
      else prev
  let XerrStar : Fin (D.size + 1) → Finset (Fin n → Fin m) := fun t => (step t.val).1
  let YerrStar : Fin (D.size + 1) → Finset (Fin n → Fin m → Bool) := fun t => (step t.val).2
  let h45v (v : Fin D.size) :=
    lemma_4_5 hn hm hk hYbound (Xorig v \ (step v.val).1) (Yorig v \ (step v.val).2)
  let XerrNode : Fin D.size → Finset (Fin n → Fin m) := fun v => (h45v v).choose
  let YerrNode : Fin D.size → Finset (Fin n → Fin m → Bool) := fun v => (h45v v).choose_spec.choose
  refine ⟨Xorig, Yorig, hfeas, XerrStar, YerrStar, XerrNode, YerrNode, rfl, rfl, ?_, ?_,
    fun v => (h45v v).choose_spec.choose_spec.1,
    fun v => (h45v v).choose_spec.choose_spec.2.1,
    fun v => (h45v v).choose_spec.choose_spec.2.2.1,
    fun v => (h45v v).choose_spec.choose_spec.2.2.2⟩
  · intro v; simp [XerrStar, XerrNode, step, v.isLt]
  · intro v; simp [YerrStar, YerrNode, step, v.isLt]

/-- **Rectangle-DAG lifting lower bound (Sections 5.2–5.3)** (`paper.md:206-256`):
if a rectangle-DAG `D` solves `S ∘ IND_m^n` (`n ≥ 2`, `m ≥ n ^ 60`) and `k ≥ 0` satisfies
`(4 m)^n · 2^(-n²) ≤ 2^(-k)` and `D.size · 2^(-k) ≤ 1 / 100`, then
`w(S) ≤ 3 * ⌊20 * k / log₂ m⌋₊`. -/
theorem conjWidth_le_of_rectDAG {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    (hn : 2 ≤ n) (hm : n ^ 60 ≤ m) {k : ℝ} (hk : 0 ≤ k)
    (hYbound : (4 * (m : ℝ)) ^ n * (2 : ℝ) ^ (-(n ^ 2 : ℝ)) ≤ (2 : ℝ) ^ (-k))
    (D : FDAG (Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S))
    (hsize : (D.size : ℝ) * (2 : ℝ) ^ (-k) ≤ 1 / 100) :
    conjWidth S ≤ 3 * Nat.floor (20 * k / Real.logb 2 m) := by
  classical
  have hm20 : 2 ^ 20 ≤ m :=
    (Nat.pow_le_pow_right (by norm_num) (by norm_num : 20 ≤ 60)).trans
      ((Nat.pow_le_pow_left hn 60).trans hm)
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  let w₀ : ℕ := Nat.floor (20 * k / Real.logb 2 m)
  have hlogm_pos : 0 < Real.logb 2 m :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < m))
  have hw₀_ge (d : ℕ) (hd : (d : ℝ) ≤ 20 * k / Real.logb 2 m) : d ≤ w₀ :=
    Nat.le_floor hd
  let T := buildRectErrorTrace (by omega : 1 ≤ n) hm20 hk hYbound D
  -- Main induction on reverse topological index `v.val`:
  -- Any `ρ`-structured rectangle `X' × Y'` inside `D.feasible v` avoiding `XerrStar v, YerrStar v`
  -- with `ρ.width ≤ w₀` gives `ExplorerWins S (3 * w₀) ρ`.
  have hwalk : ∀ (t : ℕ) (ht : t < D.size) (ρ : PartialAssign n)
      (X' : Finset (Fin n → Fin m)) (Y' : Finset (Fin n → Fin m → Bool)),
      IsRhoStructured ρ X' Y' →
      ρ.width ≤ w₀ →
      ((X' : Set _) ×ˢ (Y' : Set _) ⊆ D.feasible ⟨t, ht⟩) →
      Disjoint X' (T.XerrStar ⟨t, Nat.lt_succ_of_lt ht⟩) →
      Disjoint Y' (T.YerrStar ⟨t, Nat.lt_succ_of_lt ht⟩) →
      ExplorerWins S (3 * w₀) ρ := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht ρ X' Y' hstruct hwidth hsub hXdisj hYdisj
      let v : Fin D.size := ⟨t, ht⟩
      cases hkind : D.kind v with
      | leaf o =>
        have hleaf := D.leaf_subset v o hkind
        have hlike := lemma_4_3 hn hm hstruct
        refine ExplorerWins.leaf (by omega) o ?_
        rw [← hlike]
        rintro z ⟨p, hp, rfl⟩
        exact hleaf (hsub hp)
      | internal l r =>
        obtain ⟨xstar, hxstar, hrowlike⟩ := lemma_4_4 hn hm hstruct
        have hcov := D.internal_subset v l r hkind
        let lv : Fin D.size := ⟨l.val, l.isLt.trans ht⟩
        let rv : Fin D.size := ⟨r.val, r.isLt.trans ht⟩
        -- `xstar` avoids `XerrNode lv` and `XerrNode rv`.
        have hl_succ_le : lv.succ ≤ v.castSucc := by
          change l.val + 1 ≤ t; exact l.isLt
        have hr_succ_le : rv.succ ≤ v.castSucc := by
          change r.val + 1 ≤ t; exact r.isLt
        have hx_not_Xl : xstar ∉ T.XerrNode lv := fun h =>
          Finset.disjoint_left.mp hXdisj hxstar
            (T.XerrStar_mono hl_succ_le (by rw [T.XerrStar_succ]; exact mem_union_right _ h))
        have hx_not_Xr : xstar ∉ T.XerrNode rv := fun h =>
          Finset.disjoint_left.mp hXdisj hxstar
            (T.XerrStar_mono hr_succ_le (by rw [T.XerrStar_succ]; exact mem_union_right _ h))
        obtain ⟨Il, hIl_card, hIl_align⟩ := T.query_align lv xstar hx_not_Xl
        obtain ⟨Ir, hIr_card, hIr_align⟩ := T.query_align rv xstar hx_not_Xr
        have hIl_le : Il.card ≤ w₀ := hw₀_ge _ hIl_card
        have hIr_le : Ir.card ≤ w₀ := hw₀_ge _ hIr_card
        let J : Finset (Fin n) := Il ∪ Ir
        have hwJ : (ρ.fix ∪ J).card ≤ 3 * w₀ := by
          calc (ρ.fix ∪ J).card ≤ ρ.fix.card + J.card := card_union_le _ _
            _ ≤ ρ.width + (Il.card + Ir.card) := Nat.add_le_add_left (card_union_le _ _) _
            _ ≤ w₀ + (w₀ + w₀) := by omega
            _ = 3 * w₀ := by omega
        refine ExplorerWins.query_set J hwJ fun z hz => ?_
        -- Pick `ystar ∈ Y'` with `ind xstar ystar = z` using `hrowlike`.
        have hz_im : z ∈ indGadget '' ({xstar} ×ˢ (Y' : Set _)) := by rwa [hrowlike]
        obtain ⟨⟨x1, ystar⟩, ⟨hx1, hystar⟩, hGz⟩ := hz_im
        simp only [Set.mem_singleton_iff] at hx1
        subst x1
        have hxy_cov : (xstar, ystar) ∈ D.feasible lv ∪ D.feasible rv :=
          hcov (hsub ⟨hxstar, hystar⟩)
        -- Helper to step into child `cv ∈ {lv, rv}`.
        have stepChild (cv : Fin D.size) (hcv_lt : cv.val < t)
            (hcv_mem : (xstar, ystar) ∈ D.feasible cv)
            (Icv : Finset (Fin n)) (hIcv_sub : Icv ⊆ J)
            (halign : ∀ P ∈ rectScheme hm1 univ
              (T.Xorig cv \ T.XerrStar cv.castSucc) (T.Yorig cv \ T.YerrStar cv.castSucc),
              xstar ∈ P.row → P.assign.fix ⊆ Icv) :
            ExplorerWins S (3 * w₀) (ρ.extendBy J z) := by
          have hcv_succ_le : cv.succ ≤ v.castSucc := hcv_lt
          have hcv_cast_le : cv.castSucc ≤ v.castSucc := Nat.le_of_lt hcv_lt
          rw [T.feas_eq cv] at hcv_mem
          obtain ⟨hx_orig, hy_orig⟩ := hcv_mem
          have hx_clean : xstar ∈ T.Xorig cv \ T.XerrStar cv.castSucc :=
            mem_sdiff.mpr ⟨hx_orig, fun h =>
              Finset.disjoint_left.mp hXdisj hxstar (T.XerrStar_mono hcv_cast_le h)⟩
          have hy_clean : ystar ∈ T.Yorig cv \ T.YerrStar cv.castSucc :=
            mem_sdiff.mpr ⟨hy_orig, fun h =>
              Finset.disjoint_left.mp hYdisj hystar (T.YerrStar_mono hcv_cast_le h)⟩
          obtain ⟨P, hP_mem, hxP, hyP⟩ := rectScheme_cover hm1 univ
            (T.Xorig cv \ T.XerrStar cv.castSucc) (T.Yorig cv \ T.YerrStar cv.castSucc)
            hx_clean hy_clean
          have hx_not_err : xstar ∉ T.XerrNode cv := fun h =>
            Finset.disjoint_left.mp hXdisj hxstar
              (T.XerrStar_mono hcv_succ_le (by rw [T.XerrStar_succ]; exact mem_union_right _ h))
          have hy_not_err : ystar ∉ T.YerrNode cv := fun h =>
            Finset.disjoint_left.mp hYdisj hystar
              (T.YerrStar_mono hcv_succ_le (by rw [T.YerrStar_succ]; exact mem_union_right _ h))
          rcases T.part_dichotomy cv P hP_mem with ⟨hPstruct, hPwidth⟩ | hPerr
          · have hPsub_clean := rectScheme_subset hm1 univ _ _ hP_mem
            have hPsub_feas : (P.row : Set _) ×ˢ (P.col : Set _) ⊆ D.feasible cv := by
              rw [T.feas_eq cv]
              exact Set.prod_mono
                (Finset.coe_subset.mpr (hPsub_clean.1.trans sdiff_subset))
                (Finset.coe_subset.mpr (hPsub_clean.2.trans sdiff_subset))
            have hP_Xdisj : Disjoint P.row (T.XerrStar cv.castSucc) :=
              disjoint_of_subset_left hPsub_clean.1 sdiff_disjoint
            have hP_Ydisj : Disjoint P.col (T.YerrStar cv.castSucc) :=
              disjoint_of_subset_left hPsub_clean.2 sdiff_disjoint
            have hwinP := ih cv.val hcv_lt cv.isLt P.assign P.row P.col hPstruct
              (hw₀_ge _ hPwidth) hPsub_feas hP_Xdisj hP_Ydisj
            -- `ρ.extendBy J z` extends `P.assign`.
            have hext : PartialAssign.Extends P.assign (ρ.extendBy J z) := by
              intro i b hPi
              have hi_fix : i ∈ P.assign.fix := (PartialAssign.mem_fix _ i).mpr (by simp [hPi])
              have hiJ : i ∈ J := hIcv_sub (halign P hP_mem hxP hi_fix)
              have hzi : z i = b := by
                have := hPstruct.consistent xstar hxP ystar hyP i b hPi
                rwa [← hGz]
              rw [PartialAssign.extendBy_of_mem ρ hiJ, hzi]
            have hwid_ext : (ρ.extendBy J z).width ≤ 3 * w₀ := by
              rw [PartialAssign.width_extendBy]; exact hwJ
            exact hwinP.forget_of_extends hwid_ext hext
          · rcases hPerr (Set.mk_mem_prod hxP hyP) with ⟨hx_err, _⟩ | ⟨_, hy_err⟩
            · exact absurd hx_err hx_not_err
            · exact absurd hy_err hy_not_err
        rcases hxy_cov with hmem_l | hmem_r
        · exact stepChild lv l.isLt hmem_l Il subset_union_left hIl_align
        · exact stepChild rv r.isLt hmem_r Ir subset_union_right hIr_align
  -- Root case: `Xroot × Yroot = (univ \ XerrStar root) × (univ \ YerrStar root)` is
  -- `*ⁿ`-structured.
  let Xroot : Finset (Fin n → Fin m) := univ \ T.XerrStar D.root.castSucc
  let Yroot : Finset (Fin n → Fin m → Bool) := univ \ T.YerrStar D.root.castSucc
  have hXroot_dens : ((T.XerrStar D.root.castSucc).card : ℝ) / (m : ℝ) ^ n ≤ 1 / 100 := by
    have h1 := T.XerrStar_dens D.root.castSucc
    have h2 : (D.root.val : ℝ) ≤ D.size := by exact_mod_cast D.root.isLt.le
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans hsize)
  have hYroot_dens : ((T.YerrStar D.root.castSucc).card : ℝ) / (2 : ℝ) ^ (m * n) ≤ 1 / 100 := by
    have h1 := T.YerrStar_dens D.root.castSucc
    have h2 : (D.root.val : ℝ) ≤ D.size := by exact_mod_cast D.root.isLt.le
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans hsize)
  have hXroot_card : (99 / 100 : ℝ) * (m : ℝ) ^ n ≤ (Xroot.card : ℝ) := by
    have hcard_u : (univ : Finset (Fin n → Fin m)).card = m ^ n := by simp
    have hs : (Xroot.card : ℝ) = (m : ℝ) ^ n - ((T.XerrStar D.root.castSucc).card : ℝ) := by
      rw [card_sdiff_of_subset (subset_univ _), hcard_u, Nat.cast_sub (by
        rw [← hcard_u]; exact card_le_univ _), Nat.cast_pow]
    have hle : ((T.XerrStar D.root.castSucc).card : ℝ) ≤ (1 / 100 : ℝ) * (m : ℝ) ^ n := by
      rwa [div_le_iff₀ (by positivity)] at hXroot_dens
    linarith
  have hYroot_card : (99 / 100 : ℝ) * (2 : ℝ) ^ (m * n) ≤ (Yroot.card : ℝ) := by
    have hcard_u : (univ : Finset (Fin n → Fin m → Bool)).card = 2 ^ (m * n) := by
      simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      rw [← pow_mul, mul_comm]
    have hs : (Yroot.card : ℝ) = (2 : ℝ) ^ (m * n) - ((T.YerrStar D.root.castSucc).card : ℝ) := by
      rw [card_sdiff_of_subset (subset_univ _), hcard_u, Nat.cast_sub (by
        rw [← hcard_u]; exact card_le_univ _), Nat.cast_pow, Nat.cast_ofNat]
    have hle : ((T.YerrStar D.root.castSucc).card : ℝ) ≤ (1 / 100 : ℝ) * (2 : ℝ) ^ (m * n) := by
      rwa [div_le_iff₀ (by positivity)] at hYroot_dens
    linarith
  have hroot_struct : IsRhoStructured (PartialAssign.empty n) Xroot Yroot := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hXroot_card))
    · intro _ _ _ _ i hi; simp at hi
    · intro _ _ _ _ i b h; rw [PartialAssign.empty_apply] at h; cases h
    · -- `Xroot` holds ≥ 99/100 ≥ 1/2 of `univ`, hence is `(m / 2)`-dense, and `m / 2 ≥ m ^ 0.9`.
      have hu_dense : IsDense (m : ℝ) (PartialAssign.empty n).free (univ : Finset (Fin n →
        Fin m)) :=
        isDense_univ (Nat.cast_nonneg m) le_rfl _
      have hcard2 : ((univ : Finset (Fin n → Fin m)).card : ℝ) ≤ 2 * (Xroot.card : ℝ) := by
        have hcard_u : ((univ : Finset (Fin n → Fin m)).card : ℝ) = (m : ℝ) ^ n := by simp
        rw [hcard_u]; linarith
      have hd2 := hu_dense.of_subset (Nat.cast_nonneg m) (by norm_num) (subset_univ _) hcard2
      have hm_rpow : (m : ℝ) ^ (9 / 10 : ℝ) ≤ (m : ℝ) / 2 := by
        have hm10 : (2 : ℝ) ≤ (m : ℝ) ^ (1 / 10 : ℝ) := by
          have hm' : (2 : ℝ) ^ (20 : ℕ) ≤ (m : ℝ) := by exact_mod_cast hm20
          have h1 := Real.rpow_le_rpow (by positivity) hm' (by norm_num : (0 : ℝ) ≤ 1 / 10)
          rw [← Real.rpow_natCast (2 : ℝ) 20, ← Real.rpow_mul (by norm_num)] at h1
          have h2 : ((20 : ℕ) : ℝ) * (1 / 10 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
          rw [h2, Real.rpow_natCast] at h1
          linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num]
        have hmul : (m : ℝ) ^ (9 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ) = (m : ℝ) := by
          rw [← Real.rpow_add hm0]; norm_num
        rw [le_div_iff₀ (by norm_num)]
        calc (m : ℝ) ^ (9 / 10 : ℝ) * 2
            ≤ (m : ℝ) ^ (9 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_left hm10 (by positivity)
          _ = (m : ℝ) := hmul
      intro I hI hIne α
      have h1 := hd2 I hI hIne α
      have hpow : ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card ≤ ((m : ℝ) / 2) ^ I.card :=
        pow_le_pow_left₀ (by positivity) hm_rpow _
      exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans h1
    · have hn3 : 1 ≤ n ^ 3 := one_le_pow₀ (by omega)
      have h2n3 : (2 : ℝ) ≤ (2 : ℝ) ^ (n ^ 3) := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn3
        simpa using this
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (m * n) by positivity]
  have hwin := hwalk D.root.val D.root.isLt (PartialAssign.empty n) Xroot Yroot
    hroot_struct (by simp)
      (by rw [D.root_eq]; exact Set.subset_univ _) sdiff_disjoint sdiff_disjoint
  exact conjWidth_le_of_explorerWins hwin

/-! ### Deduplication and upper bound of Theorem 3.1 -/

/-- The number of partial assignments `ρ : PartialAssign n` of width at most `w` is at most
`(2 * n + 1) ^ w` (and `1` when `w = 0`). -/
theorem card_partialAssign_width_le (n w : ℕ) :
    (univ.filter fun ρ : PartialAssign n => ρ.width ≤ w).card ≤ (2 * n + 1) ^ w := by
  classical
  induction w with
  | zero =>
    have hsub : (univ.filter fun ρ : PartialAssign n => ρ.width ≤ 0) ⊆ {PartialAssign.empty n} := by
      intro ρ hρ
      rw [mem_singleton]
      have hw0 : ρ.fix = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_filter.mp hρ).2)
      funext i
      cases h : ρ i with
      | none => rfl
      | some b =>
        have hi : i ∈ ρ.fix := (PartialAssign.mem_fix ρ i).mpr (by simp [h])
        rw [hw0] at hi
        exact (notMem_empty i hi).elim
    simpa using card_le_card hsub
  | succ w ih =>
    -- Every `ρ` with `width ≤ w + 1` is either already `width ≤ w` or obtained from some
    -- `ρ'` with `width ≤ w` by setting one coordinate `i : Fin n` to `some b`.
    let S_w := univ.filter fun ρ : PartialAssign n => ρ.width ≤ w
    let extSet : Finset (PartialAssign n) :=
      S_w ∪ (S_w ×ˢ (univ : Finset (Fin n × Bool))).image fun p => p.1.set p.2.1 (some p.2.2)
    have hsub : (univ.filter fun ρ : PartialAssign n => ρ.width ≤ w + 1) ⊆ extSet := by
      intro ρ hρ
      have hw := (mem_filter.mp hρ).2
      by_cases hle : ρ.width ≤ w
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hle⟩)
      · have hne : ρ.fix.Nonempty :=
          card_pos.mp (by rw [← PartialAssign.width_eq_card_fix]; omega)
        obtain ⟨i, hi⟩ := hne
        cases hρi : ρ i with
        | none =>
          have := (PartialAssign.mem_fix ρ i).mp hi
          simp [hρi] at this
        | some b =>
          let ρ' := ρ.set i none
          have hfix' : ρ'.fix = ρ.fix.erase i := PartialAssign.fix_set_none ρ i
          have hw' : ρ'.width ≤ w := by
            rw [PartialAssign.width_eq_card_fix, hfix', card_erase_of_mem hi]
            have : ρ.fix.card ≤ w + 1 := hw
            omega
          have hrec : ρ'.set i (some b) = ρ := by
            funext j
            by_cases hji : j = i
            · subst hji; rw [PartialAssign.set_self, hρi]
            · rw [PartialAssign.set_ne ρ' hji]
              exact PartialAssign.set_ne ρ hji none
          refine mem_union_right _ (mem_image.mpr ⟨(ρ', (i, b)),
            mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw'⟩, mem_univ _⟩, hrec⟩)
    calc (univ.filter fun ρ : PartialAssign n => ρ.width ≤ w + 1).card
        ≤ extSet.card := card_le_card hsub
      _ ≤ S_w.card + ((S_w ×ˢ (univ : Finset (Fin n × Bool))).image _).card := card_union_le _ _
      _ ≤ S_w.card + (S_w ×ˢ (univ : Finset (Fin n × Bool))).card :=
          Nat.add_le_add_left card_image_le _
      _ = S_w.card + S_w.card * (2 * n) := by
          rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          ring
      _ = S_w.card * (2 * n + 1) := by ring
      _ ≤ (2 * n + 1) ^ w * (2 * n + 1) := Nat.mul_le_mul_right _ ih
      _ = (2 * n + 1) ^ (w + 1) := (pow_succ _ _).symm

/-- **Deduplication of a conjunction-DAG**: any width-`w` conjunction-DAG solving `S`
can be compressed to one with at most `(2 * n + 1) ^ w` nodes (at most one node per width-`≤ w`
subcube, by rewiring edges to the lowest topological occurrence). -/
theorem exists_dedup_conjDAG {n w : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    (D : FDAG (ConjunctionsOfWidth n w) S) :
    ∃ D' : FDAG (ConjunctionsOfWidth n w) S,
      D'.size ≤ (2 * n + 1) ^ w ∧
      ∀ v : Fin D'.size, ∃ ρ : PartialAssign n, ρ.width ≤ w ∧ D'.feasible v = ρ.subcube := by
  classical
  -- Keep only indices `v : Fin D.size` such that `D.feasible v` is nonempty AND no strictly
  -- earlier index `u < v` has the same feasible set.
  let canon (v : Fin D.size) : Prop :=
    (D.feasible v).Nonempty ∧ ∀ u : Fin D.size, u < v → D.feasible u ≠ D.feasible v
  let kept : List (Fin D.size) := (List.finRange D.size).filter (fun v => decide (canon v))
  have hkept_sorted : kept.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange D.size).filter _
  have hkept_mem (v : Fin D.size) : v ∈ kept ↔ canon v := by
    simp [kept]
  -- Every nonempty `D.feasible v` has a unique canonical representative `rep v ∈ kept` with
  -- `rep v ≤ v` and `D.feasible (rep v) = D.feasible v`.
  have hex_rep (v : Fin D.size) (hne : (D.feasible v).Nonempty) :
      ∃ u ∈ kept, u ≤ v ∧ D.feasible u = D.feasible v := by
    have hex : ∃ k : ℕ, ∃ hk : k < D.size, D.feasible ⟨k, hk⟩ = D.feasible v :=
      ⟨v.val, v.isLt, rfl⟩
    let k₀ := Nat.find hex
    obtain ⟨hk₀, heq₀⟩ := Nat.find_spec hex
    have hk₀_le : k₀ ≤ v.val := Nat.find_min' hex ⟨v.isLt, rfl⟩
    have hcan : canon ⟨k₀, hk₀⟩ := by
      refine ⟨heq₀ ▸ hne, fun u hu hequ => ?_⟩
      have hmin := Nat.find_min' hex ⟨u.isLt, hequ.trans heq₀⟩
      exact absurd hmin (not_le.mpr hu)
    exact ⟨⟨k₀, hk₀⟩, (hkept_mem _).mpr hcan, hk₀_le, heq₀⟩
  -- For `v ∈ kept`, we can locate its index in `Fin kept.length`.
  have hpos_of_mem (u : Fin D.size) (hu : u ∈ kept) : ∃ i : Fin kept.length, kept.get i = u :=
    List.mem_iff_get.mp hu
  have hidx_lt {i j : Fin kept.length} (h : kept.get i < kept.get j) : i < j := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hji
    · exact lt_irrefl _ h
    · exact lt_asymm h ((List.pairwise_iff_get.mp hkept_sorted) j i hji)
  -- Root representative.
  have hroot_ne : (D.feasible D.root).Nonempty := by
    rw [D.root_eq]; exact ⟨fun _ => false, trivial⟩
  obtain ⟨u_root, hu_root_mem, _, hu_root_eq⟩ := hex_rep D.root hroot_ne
  obtain ⟨i_root, hi_root⟩ := hpos_of_mem u_root hu_root_mem
  -- For each `i : Fin kept.length`, define its node kind in the compressed DAG.
  have hkind_ex (i : Fin kept.length) :
      ∃ knd : NodeKind O i.val,
        (∀ l r, knd = .internal l r →
          D.feasible (kept.get i) ⊆
            D.feasible (kept.get ⟨l.val, l.isLt.trans i.isLt⟩) ∪
            D.feasible (kept.get ⟨r.val, r.isLt.trans i.isLt⟩)) ∧
        (∀ o, knd = .leaf o → D.feasible (kept.get i) ⊆ {z | S z o}) := by
    let v := kept.get i
    have hv_can : canon v := (hkept_mem v).mp (List.get_mem kept i)
    cases hk : D.kind v with
    | leaf o =>
      exact ⟨.leaf o, fun _ _ h => (by cases h), fun o' h => by cases h; exact D.leaf_subset v o hk⟩
    | internal l r =>
      have hcov := D.internal_subset v l r hk
      let lv : Fin D.size := ⟨l.val, l.isLt.trans v.isLt⟩
      let rv : Fin D.size := ⟨r.val, r.isLt.trans v.isLt⟩
      by_cases hln : (D.feasible lv).Nonempty
      · obtain ⟨ul, hul_mem, hul_le, hul_eq⟩ := hex_rep lv hln
        obtain ⟨il, hil⟩ := hpos_of_mem ul hul_mem
        have hil_lt : il < i := hidx_lt (by rw [hil]; exact lt_of_le_of_lt hul_le l.isLt)
        by_cases hrn : (D.feasible rv).Nonempty
        · obtain ⟨ur, hur_mem, hur_le, hur_eq⟩ := hex_rep rv hrn
          obtain ⟨ir, hir⟩ := hpos_of_mem ur hur_mem
          have hir_lt : ir < i := hidx_lt (by rw [hir]; exact lt_of_le_of_lt hur_le r.isLt)
          refine ⟨.internal ⟨il.val, hil_lt⟩ ⟨ir.val, hir_lt⟩, ?_, fun _ h => by cases h⟩
          intro l' r' h'
          simp only [NodeKind.internal.injEq] at h'
          rcases h' with ⟨rfl, rfl⟩
          have h1 : kept.get ⟨il.val, Nat.lt_trans hil_lt i.isLt⟩ = ul := hil
          have h2 : kept.get ⟨ir.val, Nat.lt_trans hir_lt i.isLt⟩ = ur := hir
          rw [h1, h2, hul_eq, hur_eq]
          exact hcov
        · rw [Set.not_nonempty_iff_eq_empty] at hrn
          refine ⟨.internal ⟨il.val, hil_lt⟩ ⟨il.val, hil_lt⟩, ?_, fun _ h => by cases h⟩
          intro l' r' h'
          simp only [NodeKind.internal.injEq] at h'
          rcases h' with ⟨rfl, rfl⟩
          have h1 : kept.get ⟨il.val, Nat.lt_trans hil_lt i.isLt⟩ = ul := hil
          rw [h1, hul_eq, Set.union_self]
          rwa [hrn, Set.union_empty] at hcov
      · rw [Set.not_nonempty_iff_eq_empty] at hln
        rw [hln, Set.empty_union] at hcov
        have hrn : (D.feasible rv).Nonempty := hv_can.1.mono hcov
        obtain ⟨ur, hur_mem, hur_le, hur_eq⟩ := hex_rep rv hrn
        obtain ⟨ir, hir⟩ := hpos_of_mem ur hur_mem
        have hir_lt : ir < i := hidx_lt (by rw [hir]; exact lt_of_le_of_lt hur_le r.isLt)
        refine ⟨.internal ⟨ir.val, hir_lt⟩ ⟨ir.val, hir_lt⟩, ?_, fun _ h => by cases h⟩
        intro l' r' h'
        simp only [NodeKind.internal.injEq] at h'
        rcases h' with ⟨rfl, rfl⟩
        have h2 : kept.get ⟨ir.val, Nat.lt_trans hir_lt i.isLt⟩ = ur := hir
        rw [h2, hur_eq, Set.union_self]
        exact hcov
  let D' : FDAG (ConjunctionsOfWidth n w) S := {
    size := kept.length
    root := i_root
    feasible := fun i => D.feasible (kept.get i)
    mem_family := fun i => D.mem_family (kept.get i)
    root_eq := by rw [hi_root, hu_root_eq, D.root_eq]
    kind := fun i => (hkind_ex i).choose
    internal_subset := fun i => (hkind_ex i).choose_spec.1
    leaf_subset := fun i => (hkind_ex i).choose_spec.2
  }
  have hsubcube : ∀ i : Fin D'.size,
      ∃ ρ : PartialAssign n, ρ.width ≤ w ∧ D'.feasible i = ρ.subcube := by
    intro i
    have hne := ((hkept_mem (kept.get i)).mp (List.get_mem kept i)).1
    rcases D.mem_family (kept.get i) with hemp | ⟨ρ, hρ, heq⟩
    · exact absurd (hemp ▸ hne) Set.not_nonempty_empty
    · exact ⟨ρ, hρ, heq⟩
  -- Size bound: `i ↦ ρ_i` is injective into `{ρ | ρ.width ≤ w}`.
  have hsize_le : D'.size ≤ (2 * n + 1) ^ w := by
    let φ : Fin D'.size → PartialAssign n := fun i => (hsubcube i).choose
    have hinj : Function.Injective φ := by
      intro i j h
      by_contra hne
      have hfeq : D.feasible (kept.get i) = D.feasible (kept.get j) := by
        change D'.feasible i = D'.feasible j
        change (hsubcube i).choose = (hsubcube j).choose at h
        rw [(hsubcube i).choose_spec.2, (hsubcube j).choose_spec.2, h]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcan := (hkept_mem (kept.get j)).mp (List.get_mem kept j)
        exact hcan.2 (kept.get i) ((List.pairwise_iff_get.mp hkept_sorted) i j hlt) hfeq
      · have hcan := (hkept_mem (kept.get i)).mp (List.get_mem kept i)
        exact hcan.2 (kept.get j) ((List.pairwise_iff_get.mp hkept_sorted) j i hgt) hfeq.symm
    have hcard : (univ : Finset (Fin D'.size)).card ≤
        (univ.filter fun ρ : PartialAssign n => ρ.width ≤ w).card :=
      Finset.card_le_card_of_injOn φ
        (fun i _ => mem_filter.mpr ⟨mem_univ _, (hsubcube i).choose_spec.1⟩)
        (fun i _ j _ h => hinj h)
    rw [card_univ, Fintype.card_fin] at hcard
    exact hcard.trans (card_partialAssign_width_le n w)
  exact ⟨D', hsize_le, hsubcube⟩

private def nodeKindCastIdx {O : Type*} {a b : ℕ} (h : a = b) : NodeKind O a → NodeKind O b
  | .leaf o => .leaf o
  | .internal l r => .internal ⟨l.val, h ▸ l.isLt⟩ ⟨r.val, h ▸ r.isLt⟩

/-- **Upper bound of Theorem 3.1** (`paper.md:101`): for `0 < m` and any total `S`,
`rect-DAG(S ∘ IND_m^n) ≤ (2 n + 1)^w · m^w · (3 m)` when `w = w(S) ≥ 1`, and `= 1` when
`w(S) = 0`. -/
theorem rectDAG_composeInd_le_raw {n m : ℕ} {O : Type*} (hm : 0 < m)
    {S : SearchProblem (Fin n → Bool) O} (hS : IsTotal S) :
    rectDAG (composeInd m S) ≤
      if conjWidth S = 0 then 1 else (2 * n + 1) ^ (conjWidth S) * m ^ (conjWidth S) * (3 * m) := by
  classical
  set w := conjWidth S
  obtain ⟨D0⟩ := exists_conjDAG_of_conjWidth hS
  obtain ⟨D, hDsize, hDsub⟩ := exists_dedup_conjDAG D0
  by_cases hw0 : w = 0
  · simp only [hw0, ↓reduceIte]
    -- When `w = 0`, `D.size ≤ 1`, so `D.size = 1` and its unique node is a leaf with `Set.univ`.
    have hD1 : D.size = 1 :=
      le_antisymm (by change D.size ≤
        (2 * n + 1) ^ w at hDsize; simpa [hw0] using hDsize) D.size_pos
    have hkind : ∃ o : O, D.kind D.root = .leaf o := by
      cases hk : D.kind D.root with
      | leaf o => exact ⟨o, rfl⟩
      | internal l r =>
        have : D.root.val = 0 := by omega
        have := l.isLt
        omega
    obtain ⟨o, ho⟩ := hkind
    have hall : ∀ z : Fin n → Bool, S z o := by
      intro z
      have hleaf := D.leaf_subset D.root o ho
      rw [D.root_eq] at hleaf
      exact hleaf trivial
    let Drect : FDAG (Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S) := {
      size := 1
      root := ⟨0, Nat.zero_lt_one⟩
      feasible := fun _ => Set.univ
      mem_family := fun _ => ⟨Set.univ, Set.univ, by simp⟩
      root_eq := rfl
      kind := fun _ => .leaf o
      internal_subset := fun _ _ _ hk => by cases hk
      leaf_subset := fun _ o' hk p _ => by cases hk; exact hall (ind p.1 p.2)
    }
    exact rectDAG_le_of_dag Drect
  · simp only [hw0, ↓reduceIte]
    -- Build a rectangle-DAG simulating `D` node-by-node in reverse topological order.
    -- For each `v : Fin D.size`, let `ρ v` be its unique width-`≤ w` partial assignment.
    let ρ : Fin D.size → PartialAssign n := fun v => (hDsub v).choose
    have hρw (v : Fin D.size) : (ρ v).width ≤ w := (hDsub v).choose_spec.1
    have hρeq (v : Fin D.size) : D.feasible v = (ρ v).subcube := (hDsub v).choose_spec.2
    -- Canonical rectangle `rectOf ρ α = {x | x|_{fix ρ} = α} × {y | ∀ i ∈ fix ρ, y i (α i) = ρ i}`.
    let rectOf (τ : PartialAssign n) (α : Fin n → Fin m) :
        Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)) :=
      {x | ∀ i ∈ τ.fix, x i = α i} ×ˢ {y | ∀ i b, τ i = some b → y i (α i) = b}
    have hrect_mem (τ : PartialAssign n) (α : Fin n → Fin m) :
        rectOf τ α ∈ Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool) :=
      ⟨_, _, rfl⟩
    -- Build a list of nodes bottom-up for `v = 0, ..., D.size - 1`.
    -- Actually, we can index nodes directly by a layered construction:
    -- For each `t ≤ D.size`, we build a finite prefix DAG of size `≤ t * m^w * (3 * m)` containing
    -- for every `v < t` and every `α : (ρ v).fix → Fin m` a node whose feasible set is
    -- `rectOf (ρ v) (extend α)`.
    let extPtr {I : Finset (Fin n)} (α : I → Fin m) : Fin n → Fin m :=
      fun i => if hi : i ∈ I then α ⟨i, hi⟩ else ⟨0, hm⟩
    -- A finite partial DAG without root requirement.
    have hlayer : ∀ (t : ℕ) (ht : t ≤ D.size),
        ∃ (sz : ℕ) (feas : Fin sz → Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)))
          (knd : (u : Fin sz) → NodeKind O u.val),
          sz ≤ t * (m ^ w * (3 * m)) ∧
          (∀ u, feas u ∈ Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) ∧
          (∀ u l r, knd u = .internal l r →
            feas u ⊆ feas ⟨l.val, l.isLt.trans u.isLt⟩ ∪ feas ⟨r.val, r.isLt.trans u.isLt⟩) ∧
          (∀ u o, knd u = .leaf o → feas u ⊆ {p | composeInd m S p o}) ∧
          (∀ (v : Fin D.size), v.val < t → ∀ (α : (ρ v).fix → Fin m),
            ∃ u : Fin sz, feas u = rectOf (ρ v) (extPtr α)) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨0, Fin.elim0, fun u => Fin.elim0 u, by simp, fun u => Fin.elim0 u,
          fun u => Fin.elim0 u, fun u => Fin.elim0 u, fun _ hv => absurd hv (Nat.not_lt_zero _)⟩
      | succ t ih =>
        intro ht
        obtain ⟨sz0, f0, k0, hsz0, hmem0, hint0, hleaf0, hhas0⟩ := ih (Nat.le_of_succ_le ht)
        let v : Fin D.size := ⟨t, ht⟩
        -- For a single `α : (ρ v).fix → Fin m`, we need at most `3 * m` new nodes on top of an
        -- existing prefix `(sz, f, k)` (containing all children `< t`) to add `rectOf (ρ v) (extPtr
        -- α)`.
        have hadd_one : ∀ (sz : ℕ) (f : Fin sz → Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)))
            (k : (u : Fin sz) → NodeKind O u.val),
            (∀ u, f u ∈ Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) →
            (∀ u l r, k u = .internal l r →
              f u ⊆ f ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f ⟨r.val, r.isLt.trans u.isLt⟩) →
            (∀ u o, k u = .leaf o → f u ⊆ {p | composeInd m S p o}) →
            (∀ (v' : Fin D.size), v'.val < t → ∀ (α' : (ρ v').fix → Fin m),
              ∃ u : Fin sz, f u = rectOf (ρ v') (extPtr α')) →
            ∀ (α : (ρ v).fix → Fin m),
            ∃ (sz' : ℕ) (f' : Fin sz' → Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)))
              (k' : (u : Fin sz') → NodeKind O u.val) (hle : sz ≤ sz'),
              sz' ≤ sz + 3 * m ∧
              (∀ u : Fin sz, f' ⟨u.val, lt_of_lt_of_le u.isLt hle⟩ = f u) ∧
              (∀ u, f' u ∈ Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) ∧
              (∀ u l r, k' u = .internal l r →
                f' u ⊆ f' ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f' ⟨r.val, r.isLt.trans u.isLt⟩) ∧
              (∀ u o, k' u = .leaf o → f' u ⊆ {p | composeInd m S p o}) ∧
              (∃ u : Fin sz', f' u = rectOf (ρ v) (extPtr α)) := by
          intro sz f k hmem hint hleaf hhas α
          -- Helper to append ONE node at the end of `(sz, f, k)`.
          have appendNode : ∀ {sz₁ : ℕ}
              {f₁ : Fin sz₁ → Set ((Fin n → Fin m) × (Fin n → Fin m → Bool))}
              {k₁ : (u : Fin sz₁) → NodeKind O u.val},
              (∀ u, f₁ u ∈ Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) →
              (∀ u l r, k₁ u = .internal l r →
                f₁ u ⊆ f₁ ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f₁ ⟨r.val, r.isLt.trans u.isLt⟩) →
              (∀ u o, k₁ u = .leaf o → f₁ u ⊆ {p | composeInd m S p o}) →
              ∀ (A : Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)))
                (hA : A ∈ Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool))
                (kn : NodeKind O sz₁)
                (hkn_int : ∀ l r, kn = .internal l r → A ⊆ f₁ l ∪ f₁ r)
                (hkn_leaf : ∀ o, kn = .leaf o → A ⊆ {p | composeInd m S p o}),
              ∃ (f₂ : Fin (sz₁ + 1) → Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)))
                (k₂ : (u : Fin (sz₁ + 1)) → NodeKind O u.val),
                (∀ u : Fin sz₁, f₂ u.castSucc = f₁ u) ∧
                f₂ (Fin.last sz₁) = A ∧
                (∀ u, f₂ u ∈ Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) ∧
                (∀ u l r, k₂ u = .internal l r →
                  f₂ u ⊆ f₂ ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f₂ ⟨r.val, r.isLt.trans u.isLt⟩) ∧
                (∀ u o, k₂ u = .leaf o → f₂ u ⊆ {p | composeInd m S p o}) := by
            intro sz₁ f₁ k₁ hmem₁ hint₁ hleaf₁ A hA kn hkn_int hkn_leaf
            let f₂ : Fin (sz₁ + 1) → Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)) := fun u =>
              if h : u.val < sz₁ then f₁ ⟨u.val, h⟩ else A
            let k₂ : (u : Fin (sz₁ + 1)) → NodeKind O u.val := fun u =>
              if h : u.val < sz₁ then k₁ ⟨u.val, h⟩
              else nodeKindCastIdx (by omega) kn
            refine ⟨f₂, k₂, fun u => by simp [f₂, u.isLt], by simp [f₂], ?_, ?_, ?_⟩
            · intro u
              simp only [f₂]
              split_ifs with h
              · exact hmem₁ _
              · exact hA
            · intro u l r hku
              simp only [k₂] at hku
              split_ifs at hku with h
              · have hl : l.val < sz₁ := l.isLt.trans h
                have hr : r.val < sz₁ := r.isLt.trans h
                simpa [f₂, h, hl, hr] using hint₁ ⟨u.val, h⟩ l r hku
              · cases hkn : kn with
                | leaf o => simp [hkn, nodeKindCastIdx] at hku
                | internal l' r' =>
                  simp only [hkn, nodeKindCastIdx, NodeKind.internal.injEq] at hku
                  rcases hku with ⟨rfl, rfl⟩
                  simpa [f₂, h, l'.isLt, r'.isLt] using hkn_int l' r' hkn
            · intro u o hku
              simp only [k₂] at hku
              split_ifs at hku with h
              · simpa [f₂, h] using hleaf₁ ⟨u.val, h⟩ o hku
              · cases hkn : kn with
                | leaf o' =>
                  simp only [hkn, nodeKindCastIdx, NodeKind.leaf.injEq] at hku
                  subst hku
                  simpa [f₂, h] using hkn_leaf o' hkn
                | internal l' r' => simp [hkn, nodeKindCastIdx] at hku
          -- Now inspect `D.kind v`.
          cases hkv : D.kind v with
          | leaf o =>
            have hleaf_v := D.leaf_subset v o hkv
            rw [hρeq v] at hleaf_v
            have hsub_o : rectOf (ρ v) (extPtr α) ⊆ {p | composeInd m S p o} := by
              rintro ⟨x, y⟩ ⟨hx, hy⟩
              apply hleaf_v
              intro i b hρi
              have hfix : i ∈ (ρ v).fix := (PartialAssign.mem_fix _ i).mpr (by simp [hρi])
              rw [ind_apply, hx i hfix]
              exact hy i b hρi
            obtain ⟨f', k', hpres, hlast, hmem', hint', hleaf'⟩ :=
              appendNode hmem hint hleaf (rectOf (ρ v) (extPtr α)) (hrect_mem _ _) (.leaf o)
                (fun _ _ h => by cases h) (fun _ h => by cases h; exact hsub_o)
            exact ⟨sz + 1, f', k', Nat.le_succ sz, by omega,
              fun u => hpres u, hmem', hint', hleaf', ⟨Fin.last sz, hlast⟩⟩
          | internal l r =>
            let lv : Fin D.size := ⟨l.val, l.isLt.trans v.isLt⟩
            let rv : Fin D.size := ⟨r.val, r.isLt.trans v.isLt⟩
            have hcov := D.internal_subset v l r hkv
            rw [hρeq v, hρeq lv, hρeq rv] at hcov
            -- Helper for weakening case: `ρ v` extends `ρ cv`.
            have hweak (cv : Fin D.size) (hcv : cv.val < t)
                (hsub_c : (ρ v).subcube ⊆ (ρ cv).subcube) :
                ∃ (sz' : ℕ) (f' : Fin sz' → Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)))
                  (k' : (u : Fin sz') → NodeKind O u.val) (hle : sz ≤ sz'),
                  sz' ≤ sz + 3 * m ∧
                  (∀ u : Fin sz, f' ⟨u.val, lt_of_lt_of_le u.isLt hle⟩ = f u) ∧
                  (∀ u, f' u ∈ Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) ∧
                  (∀ u l r, k' u = .internal l r →
                    f' u ⊆ f' ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f' ⟨r.val, r.isLt.trans u.isLt⟩) ∧
                  (∀ u o, k' u = .leaf o → f' u ⊆ {p | composeInd m S p o}) ∧
                  (∃ u : Fin sz', f' u = rectOf (ρ v) (extPtr α)) := by
              have hext : PartialAssign.Extends (ρ cv) (ρ v) :=
                PartialAssign.subcube_subset_iff.mp hsub_c
              have hfix_sub : (ρ cv).fix ⊆ (ρ v).fix := fun i hi => by
                cases hci : ρ cv i with
                | none => rw [PartialAssign.mem_fix, hci] at hi; simp at hi
                | some b => exact (PartialAssign.mem_fix _ i).mpr (by simp [hext i b hci])
              let αc : (ρ cv).fix → Fin m := fun i => α ⟨i.1, hfix_sub i.2⟩
              obtain ⟨uc, huc⟩ := hhas cv hcv αc
              have hrect_sub : rectOf (ρ v) (extPtr α) ⊆ f uc := by
                rw [huc]
                rintro ⟨x, y⟩ ⟨hx, hy⟩
                refine ⟨fun i hi => ?_, fun i b hci => ?_⟩
                · have h1 := hx i (hfix_sub hi)
                  simpa [extPtr, hi, hfix_sub hi, αc] using h1
                · have hvi := hext i b hci
                  have hi : i ∈ (ρ cv).fix := (PartialAssign.mem_fix _ i).mpr (by simp [hci])
                  simpa [extPtr, hi, hfix_sub hi, αc] using hy i b hvi
              obtain ⟨f', k', hpres, hlast, hmem', hint', hleaf'⟩ :=
                appendNode hmem hint hleaf (rectOf (ρ v) (extPtr α)) (hrect_mem _ _)
                  (.internal uc uc) (fun _ _ h => by cases h; exact fun p hp => .inl (hrect_sub hp))
                  (fun _ h => by cases h)
              exact ⟨sz + 1, f', k', Nat.le_succ sz, by omega,
                fun u => hpres u, hmem', hint', hleaf', ⟨Fin.last sz, hlast⟩⟩
            rcases PartialAssign.subcube_subset_union_subcube hcov with h1 | h2 |
                ⟨i, b, hi, hi1, hi2, hall1, hall2⟩
            · exact hweak lv l.isLt h1
            · exact hweak rv r.isLt h2
            · let singleA (a : Fin m) : Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)) :=
                {x | (∀ j ∈ (ρ v).fix, x j = extPtr α j) ∧ x i = a} ×ˢ
                  {y | ∀ j c, ρ v j = some c → y j (extPtr α j) = c}
              have hsingle_cov (a : Fin m) : ∃ (ul ur : Fin sz), singleA a ⊆ f ul ∪ f ur := by
                let α_a : Fin n → Fin m := Function.update (extPtr α) i a
                have hfix_sub1 : (ρ lv).fix ⊆ insert i (ρ v).fix := fun j hj => by
                  by_cases hji : j = i
                  · subst hji; exact mem_insert_self j _
                  · cases hlj : ρ lv j with
                    | none => rw [PartialAssign.mem_fix, hlj] at hj; simp at hj
                    | some c =>
                      exact mem_insert_of_mem
                        ((PartialAssign.mem_fix _ j).mpr (by simp [hall1 j c hji hlj]))
                have hfix_sub2 : (ρ rv).fix ⊆ insert i (ρ v).fix := fun j hj => by
                  by_cases hji : j = i
                  · subst hji; exact mem_insert_self j _
                  · cases hrj : ρ rv j with
                    | none => rw [PartialAssign.mem_fix, hrj] at hj; simp at hj
                    | some c =>
                      exact mem_insert_of_mem
                        ((PartialAssign.mem_fix _ j).mpr (by simp [hall2 j c hji hrj]))
                obtain ⟨ul, hul⟩ := hhas lv l.isLt (fun j => α_a j.1)
                obtain ⟨ur, hur⟩ := hhas rv r.isLt (fun j => α_a j.1)
                refine ⟨ul, ur, ?_⟩
                rintro ⟨x, y⟩ ⟨⟨hx, hxi⟩, hy⟩
                dsimp only at hx hxi hy
                have hx_eq (j : Fin n) (hj : j ∈ insert i (ρ v).fix) : x j = α_a j := by
                  rcases mem_insert.mp hj with rfl | hjv
                  · simp [α_a, hxi]
                  · have hji : j ≠ i := fun h => by
                      subst h; rw [PartialAssign.mem_fix, hi] at hjv; simp at hjv
                    simp [α_a, Function.update_of_ne hji, hx j hjv]
                by_cases hyb : y i a = b
                · left
                  rw [hul]
                  refine ⟨fun j hj => ?_, fun j c hj => ?_⟩
                  · simpa [extPtr, hj] using hx_eq j (hfix_sub1 hj)
                  · have hjf : j ∈ (ρ lv).fix := (PartialAssign.mem_fix _ j).mpr (by simp [hj])
                    simp only [extPtr, hjf, ↓reduceDIte]
                    by_cases hji : j = i
                    · subst hji
                      rw [hi1] at hj; cases hj
                      simpa [α_a] using hyb
                    · rw [show α_a j = extPtr α j by simp [α_a, Function.update_of_ne hji]]
                      exact hy j c (hall1 j c hji hj)
                · right
                  rw [hur]
                  have hyb' : y i a = !b := by revert hyb; cases y i a <;> cases b <;> decide
                  refine ⟨fun j hj => ?_, fun j c hj => ?_⟩
                  · simpa [extPtr, hj] using hx_eq j (hfix_sub2 hj)
                  · have hjf : j ∈ (ρ rv).fix := (PartialAssign.mem_fix _ j).mpr (by simp [hj])
                    simp only [extPtr, hjf, ↓reduceDIte]
                    by_cases hji : j = i
                    · subst hji
                      rw [hi2] at hj; cases hj
                      simpa [α_a] using hyb'
                    · rw [show α_a j = extPtr α j by simp [α_a, Function.update_of_ne hji]]
                      exact hy j c (hall2 j c hji hj)
              -- Build `prefixRect s` for `s = 1, ..., m` by induction on `s`.
              let prefRect (s : ℕ) : Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)) :=
                {x | (∀ j ∈ (ρ v).fix, x j = extPtr α j) ∧ (x i).val < s} ×ˢ
                  {y | ∀ j c, ρ v j = some c → y j (extPtr α j) = c}
              have hpref : ∀ (s : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m),
                  ∃ (sz₁ : ℕ) (f₁ : Fin sz₁ → Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)))
                    (k₁ : (u : Fin sz₁) → NodeKind O u.val) (u_top : Fin sz₁) (hle : sz ≤ sz₁),
                    sz₁ ≤ sz + 2 * s ∧
                    (∀ u : Fin sz, f₁ ⟨u.val, lt_of_lt_of_le u.isLt hle⟩ = f u) ∧
                    f₁ u_top = prefRect s ∧
                    (∀ u, f₁ u ∈ Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) ∧
                    (∀ u l r, k₁ u = .internal l r →
                      f₁ u ⊆ f₁ ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f₁ ⟨r.val, r.isLt.trans u.isLt⟩) ∧
                    (∀ u o, k₁ u = .leaf o → f₁ u ⊆ {p | composeInd m S p o}) := by
                intro s
                induction s with
                | zero => intro hs; omega
                | succ s ihs =>
                  intro _ hsm
                  by_cases hs0 : s = 0
                  · subst hs0
                    obtain ⟨ul, ur, hcov0⟩ := hsingle_cov ⟨0, hm⟩
                    have heq1 : prefRect 1 = singleA ⟨0, hm⟩ := by
                      ext ⟨x, y⟩
                      simp only [prefRect, singleA, Set.mem_prod, Set.mem_ofPred_eq, Nat.lt_one_iff,
                        Fin.ext_iff]
                    obtain ⟨f₁, k₁, hpres, hlast, hmem₁, hint₁, hleaf₁⟩ :=
                      appendNode hmem hint hleaf (prefRect 1) ⟨_, _, rfl⟩ (.internal ul ur)
                        (fun _ _ h => by cases h; exact heq1 ▸ hcov0) (fun _ h => by cases h)
                    exact ⟨sz + 1, f₁, k₁, Fin.last sz, Nat.le_succ sz, by omega,
                      fun u => hpres u, hlast, hmem₁, hint₁, hleaf₁⟩
                  · obtain ⟨sz₁, f₁, k₁, u_prev, hle₁, hsz₁, hpres₁, htop₁, hmem₁, hint₁, hleaf₁⟩ :=
                      ihs (by omega) (by omega)
                    obtain ⟨ul, ur, hcovs⟩ := hsingle_cov ⟨s, hsm⟩
                    let ul₁ : Fin sz₁ := ⟨ul.val, lt_of_lt_of_le ul.isLt hle₁⟩
                    let ur₁ : Fin sz₁ := ⟨ur.val, lt_of_lt_of_le ur.isLt hle₁⟩
                    have hcovs₁ : singleA ⟨s, hsm⟩ ⊆ f₁ ul₁ ∪ f₁ ur₁ := by
                      rw [hpres₁ ul, hpres₁ ur]; exact hcovs
                    obtain ⟨f₂, k₂, hpres₂, hlast₂, hmem₂, hint₂, hleaf₂⟩ :=
                      appendNode hmem₁ hint₁ hleaf₁ (singleA ⟨s, hsm⟩) ⟨_, _, rfl⟩
                        (.internal ul₁ ur₁) (fun _ _ h => by cases h; exact hcovs₁)
                        (fun _ h => by cases h)
                    have hcov_pref : prefRect (s + 1) ⊆
                        f₂ u_prev.castSucc ∪ f₂ (Fin.last sz₁) := by
                      rw [hpres₂ u_prev, htop₁, hlast₂]
                      rintro ⟨x, y⟩ ⟨⟨hx, hlt⟩, hy⟩
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq'
                      · exact .inl ⟨⟨hx, hlt'⟩, hy⟩
                      · exact .inr ⟨⟨hx, Fin.ext heq'⟩, hy⟩
                    obtain ⟨f₃, k₃, hpres₃, hlast₃, hmem₃, hint₃, hleaf₃⟩ :=
                      appendNode hmem₂ hint₂ hleaf₂ (prefRect (s + 1)) ⟨_, _, rfl⟩
                        (.internal u_prev.castSucc (Fin.last sz₁))
                        (fun _ _ h => by cases h; exact hcov_pref) (fun _ h => by cases h)
                    refine ⟨sz₁ + 1 + 1, f₃, k₃, Fin.last (sz₁ + 1), by omega, by omega,
                      fun u => ?_, hlast₃, hmem₃, hint₃, hleaf₃⟩
                    have h1 := hpres₃ ⟨u.val, lt_of_lt_of_le u.isLt (by omega)⟩
                    have h2 := hpres₂ ⟨u.val, lt_of_lt_of_le u.isLt hle₁⟩
                    have h3 := hpres₁ u
                    exact h1.trans (h2.trans h3)
              obtain ⟨sz', f', k', u_top, hle', hsz', hpres', htop', hmem', hint', hleaf'⟩ :=
                hpref m hm le_rfl
              have hpref_m : prefRect m = rectOf (ρ v) (extPtr α) := by
                ext ⟨x, y⟩
                simp only [prefRect, rectOf, Set.mem_prod, Set.mem_ofPred_eq, Fin.is_lt, and_true]
              exact ⟨sz', f', k', hle', by omega, hpres', hmem', hint', hleaf',
                ⟨u_top, htop'.trans hpref_m⟩⟩
        -- Iterate `hadd_one` over all `α : (ρ v).fix → Fin m` (at most `m ^ w` elements!).
        let allα : List ((ρ v).fix → Fin m) := (univ : Finset ((ρ v).fix → Fin m)).toList
        have hallα_len : allα.length ≤ m ^ w := by
          simp only [allα, length_toList, card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe]
          exact Nat.pow_le_pow_right hm (hρw v)
        have hfold : ∀ (L : List ((ρ v).fix → Fin m)),
            ∃ (sz : ℕ) (f : Fin sz → Set ((Fin n → Fin m) × (Fin n → Fin m → Bool)))
              (k : (u : Fin sz) → NodeKind O u.val) (hle : sz0 ≤ sz),
              sz ≤ sz0 + L.length * (3 * m) ∧
              (∀ u : Fin sz0, f ⟨u.val, lt_of_lt_of_le u.isLt hle⟩ = f0 u) ∧
              (∀ u, f u ∈ Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) ∧
              (∀ u l r, k u = .internal l r →
                f u ⊆ f ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f ⟨r.val, r.isLt.trans u.isLt⟩) ∧
              (∀ u o, k u = .leaf o → f u ⊆ {p | composeInd m S p o}) ∧
              (∀ α ∈ L, ∃ u : Fin sz, f u = rectOf (ρ v) (extPtr α)) := by
          intro L
          induction L with
          | nil =>
            exact ⟨sz0, f0, k0, le_rfl, by simp, fun _ => rfl, hmem0, hint0, hleaf0,
              fun _ h => by simp at h⟩
          | cons α L ihL =>
            obtain ⟨sz1, f1, k1, hle1, hsz1, hpres1, hmem1, hint1, hleaf1, hhasL⟩ := ihL
            have hhas1 : ∀ (v' : Fin D.size), v'.val < t → ∀ (α' : (ρ v').fix → Fin m),
                ∃ u : Fin sz1, f1 u = rectOf (ρ v') (extPtr α') := by
              intro v' hv' α'
              obtain ⟨u0, hu0⟩ := hhas0 v' hv' α'
              exact ⟨⟨u0.val, lt_of_lt_of_le u0.isLt hle1⟩, (hpres1 u0).trans hu0⟩
            obtain ⟨sz2, f2, k2, hle2, hsz2, hpres2, hmem2, hint2, hleaf2, ⟨uα, huα⟩⟩ :=
              hadd_one sz1 f1 k1 hmem1 hint1 hleaf1 hhas1 α
            refine ⟨sz2, f2, k2, hle1.trans hle2, ?_, ?_, hmem2, hint2, hleaf2, ?_⟩
            · rw [List.length_cons, Nat.add_mul, one_mul]; omega
            · intro u0
              exact (hpres2 ⟨u0.val, lt_of_lt_of_le u0.isLt hle1⟩).trans (hpres1 u0)
            · intro α' hα'
              rcases List.mem_cons.mp hα' with rfl | hα'L
              · exact ⟨uα, huα⟩
              · obtain ⟨u1, hu1⟩ := hhasL α' hα'L
                exact ⟨⟨u1.val, lt_of_lt_of_le u1.isLt hle2⟩, (hpres2 u1).trans hu1⟩
        obtain ⟨sz, f, k, hle, hsz, hpres, hmem, hint, hleaf, hhas_v⟩ := hfold allα
        refine ⟨sz, f, k, ?_, hmem, hint, hleaf, ?_⟩
        · have hstep : allα.length * (3 * m) ≤ m ^ w * (3 * m) :=
            Nat.mul_le_mul_right _ hallα_len
          rw [Nat.succ_mul]
          omega
        · intro v' hv' α'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with hlt | heq
          · obtain ⟨u0, hu0⟩ := hhas0 v' hlt α'
            exact ⟨⟨u0.val, lt_of_lt_of_le u0.isLt hle⟩, (hpres u0).trans hu0⟩
          · have hv_eq : v' = v := Fin.ext heq
            subst hv_eq
            exact hhas_v α' (mem_toList.mpr (mem_univ α'))
    obtain ⟨sz, f, k, hsz, hmem, hint, hleaf, hhas⟩ := hlayer D.size le_rfl
    -- Extract the root node corresponding to `D.root` (where `ρ D.root = empty n`).
    have hρroot : ρ D.root = PartialAssign.empty n :=
      PartialAssign.subcube_injective (by rw [← hρeq D.root, D.root_eq,
        PartialAssign.subcube_empty])
    obtain ⟨u_root, hu_root⟩ := hhas D.root D.root.isLt (fun i => ⟨0, hm⟩)
    have hroot_univ : f u_root = Set.univ := by
      rw [hu_root, hρroot]
      ext ⟨x, y⟩
      simp [rectOf, PartialAssign.empty_apply]
    let Drect : FDAG (Rectangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S) := {
      size := sz
      root := u_root
      feasible := f
      mem_family := hmem
      root_eq := hroot_univ
      kind := k
      internal_subset := hint
      leaf_subset := hleaf
    }
    refine (rectDAG_le_of_dag Drect).trans (hsz.trans ?_)
    calc D.size * (m ^ w * (3 * m))
        ≤ (2 * n + 1) ^ w * (m ^ w * (3 * m)) := Nat.mul_le_mul_right _ hDsize
      _ = (2 * n + 1) ^ w * m ^ w * (3 * m) := by ring

/-! ### Elementary logarithmic threshold helper and Theorem 3.1 -/

/-- For `n ≥ 1024`, `61 * log₂ n + 2 ≤ n`. -/
theorem sixtyone_mul_logb_add_two_le {n : ℕ} (hn : 1024 ≤ n) :
    61 * Real.logb 2 n + 2 ≤ (n : ℝ) := by
  have hn' : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ht : (1 : ℝ) ≤ (n : ℝ) / 1024 := by linarith
  have hlogt : Real.log ((n : ℝ) / 1024) ≤ (n : ℝ) / 1024 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlogbt : Real.logb 2 ((n : ℝ) / 1024) ≤ 2 * ((n : ℝ) / 1024 - 1) := by
    rw [Real.logb]
    rw [div_le_iff₀ (by positivity)]
    have hnn : 0 ≤ (n : ℝ) / 1024 - 1 := by linarith
    nlinarith
  have hsplit : Real.logb 2 (n : ℝ) = Real.logb 2 ((n : ℝ) / 1024) + 10 := by
    have h1024 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have hmul : (n : ℝ) = ((n : ℝ) / 1024) * 1024 := by ring
    conv_lhs => rw [hmul]
    rw [Real.logb_mul (by positivity) (by norm_num), h1024, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  linarith

/-- **Theorem 3.1** (`paper.md:98-102`): for `m = n ^ 60` (`n ≥ 1024`) and any total search
problem `S ⊆ {0, 1}^n × O`,
`n ^ (w(S) / 4) ≤ rect-DAG(S ∘ IND_m^n) ≤ n ^ (125 * w(S))`,
establishing `rect-DAG(S ∘ IND_m^n) = n ^ Θ(w(S))`. -/
theorem theorem_3_1 {n : ℕ} {O : Type*} (hn : 1024 ≤ n)
    {S : SearchProblem (Fin n → Bool) O} (hS : IsTotal S) :
    (n : ℝ) ^ ((conjWidth S : ℝ) / 4) ≤ (rectDAG (composeInd (n ^ 60) S) : ℝ) ∧
      rectDAG (composeInd (n ^ 60) S) ≤ n ^ (125 * conjWidth S) := by
  have hm_pos : 0 < n ^ 60 := pow_pos (by omega) 60
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have htotal : IsTotal (composeInd (n ^ 60) S) := isTotal_composeInd hS
  have : Nonempty (Fin n → Fin (n ^ 60)) := ⟨fun _ => ⟨0, hm_pos⟩⟩
  have hne_dag : Nonempty (FDAG (Rectangles (Fin n → Fin (n ^ 60)) (Fin n → Fin (n ^ 60) → Bool))
      (composeInd (n ^ 60) S)) := exists_rectDAG_of_isTotal_nonempty htotal
  constructor
  · -- Lower bound: `n ^ (w(S) / 2) ≤ rectDAG (composeInd (n ^ 60) S)`.
    obtain ⟨D, hDsize⟩ := exists_rectDAG_eq hne_dag
    rw [← hDsize]
    by_cases hw0 : conjWidth S = 0
    · rw [hw0]
      simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
      exact_mod_cast D.size_pos
    · have hw1 : 1 ≤ conjWidth S := Nat.pos_of_ne_zero hw0
      have hwn : conjWidth S ≤ n := conjWidth_le_n hS
      -- If `D.size ≥ n ^ (n / 4)`, done immediately.
      by_cases hbig : (n : ℝ) ^ ((n : ℝ) / 4) ≤ (D.size : ℝ)
      · refine (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (by omega : 1 ≤ n)) ?_).trans hbig
        have : (conjWidth S : ℝ) ≤ n := by exact_mod_cast hwn
        linarith
      · push Not at hbig
        -- Choose `k = log₂ (100 * D.size)`.
        have hDpos : (0 : ℝ) < D.size := by exact_mod_cast D.size_pos
        let k : ℝ := Real.logb 2 (100 * (D.size : ℝ))
        have hD1 : (1 : ℝ) ≤ D.size := by exact_mod_cast D.size_pos
        have hk0 : 0 ≤ k := Real.logb_nonneg (by norm_num) (by linarith)
        have h2k : (2 : ℝ) ^ (-k) = (100 * (D.size : ℝ))⁻¹ := by
          rw [Real.rpow_neg (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        have hsize_k : (D.size : ℝ) * (2 : ℝ) ^ (-k) ≤ 1 / 100 := by
          rw [h2k]
          have : (D.size : ℝ) * (100 * (D.size : ℝ))⁻¹ = 1 / 100 := by field_simp [hDpos.ne']
          linarith
        -- Verify `(4 * m)^n * 2^(-n²) ≤ 2^(-k)`.
        have hk_le_nlog : k ≤ (n : ℝ) * Real.logb 2 n := by
          have h100 : (100 : ℝ) * (D.size : ℝ) ≤ (n : ℝ) ^ n := by
            have h100_le : (100 : ℝ) ≤ (n : ℝ) ^ (3 * (n : ℝ) / 4) := by
              have h1 : (100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]; exact_mod_cast (by omega : 100 ≤ n)
              exact h1.trans (Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast (by omega : 1 ≤ n)) (by
                  have : (1024 : ℝ) ≤ n := by exact_mod_cast hn
                  linarith))
            calc (100 : ℝ) * (D.size : ℝ)
                ≤ (n : ℝ) ^ (3 * (n : ℝ) / 4) * (n : ℝ) ^ ((n : ℝ) / 4) :=
                  mul_le_mul h100_le hbig.le (by positivity) (by positivity)
              _ = (n : ℝ) ^ (3 * (n : ℝ) / 4 + (n : ℝ) / 4) := (Real.rpow_add hn0 _ _).symm
              _ = (n : ℝ) ^ n := by
                  rw [show 3 * (n : ℝ) / 4 + (n : ℝ) / 4 = (n : ℝ) by ring, Real.rpow_natCast]
          calc k = Real.logb 2 (100 * (D.size : ℝ)) := rfl
            _ ≤ Real.logb 2 ((n : ℝ) ^ n) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) h100
            _ = (n : ℝ) * Real.logb 2 n := by rw [Real.logb_pow]
        have hYbound :
            (4 * ((n ^ 60 : ℕ) : ℝ)) ^ n * (2 : ℝ) ^ (-(n ^ 2 : ℝ)) ≤ (2 : ℝ) ^ (-k) := by
          have h61 := sixtyone_mul_logb_add_two_le hn
          have hlog4m : Real.logb 2 ((4 * ((n ^ 60 : ℕ) : ℝ)) ^ n) =
              (n : ℝ) * (2 + 60 * Real.logb 2 n) := by
            rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity),
              show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num), Nat.cast_pow, Real.logb_pow]
            ring
          have hbase : (4 * ((n ^ 60 : ℕ) : ℝ)) ^ n =
              (2 : ℝ) ^ ((n : ℝ) * (2 + 60 * Real.logb 2 n)) := by
            rw [← hlog4m, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
          rw [hbase, ← Real.rpow_add (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          nlinarith
        have hwidth := conjWidth_le_of_rectDAG hn2 le_rfl hk0 hYbound D hsize_k
        have hlogm : Real.logb 2 ((n ^ 60 : ℕ) : ℝ) = 60 * Real.logb 2 n := by
          rw [Nat.cast_pow, Real.logb_pow]; ring
        have hfloor_le : (Nat.floor (20 * k / Real.logb 2 ((n ^ 60 : ℕ) : ℝ)) : ℝ) ≤
            20 * k / Real.logb 2 ((n ^ 60 : ℕ) : ℝ) :=
          Nat.floor_le (by rw [hlogm]; positivity)
        have hw_k : (conjWidth S : ℝ) * Real.logb 2 n ≤ k := by
          have hw_r : (conjWidth S : ℝ) ≤ 3 * (20 * k / (60 * Real.logb 2 n)) := by
            have h1 : (conjWidth S : ℝ) ≤
                3 * (Nat.floor (20 * k / Real.logb 2 ((n ^ 60 : ℕ) : ℝ)) : ℝ) := by
              exact_mod_cast hwidth
            rw [hlogm] at h1 hfloor_le
            linarith
          have hsimp : 3 * (20 * k / (60 * Real.logb 2 n)) = k / Real.logb 2 n := by
            field_simp [hlogn_pos.ne']; ring
          rw [hsimp, le_div_iff₀ hlogn_pos] at hw_r
          exact hw_r
        -- Hence `n ^ w ≤ 100 * D.size`, and since `100 ≤ n ^ (3 * w / 4)` for `w ≥ 1, n ≥ 1024`,
        -- `n ^ (w / 4) ≤ D.size`.
        have hnw : (n : ℝ) ^ (conjWidth S : ℝ) ≤ 100 * (D.size : ℝ) := by
          have h1' : (2 : ℝ) ^ (Real.logb 2 n * (conjWidth S : ℝ)) ≤ (2 : ℝ) ^ k := by
            rw [mul_comm]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_k
          have h2 : (2 : ℝ) ^ k = 100 * (D.size : ℝ) :=
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
          rw [Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hn0, h2] at h1'
          exact h1'
        have h100_le : (100 : ℝ) ≤ (n : ℝ) ^ (3 * (conjWidth S : ℝ) / 4) := by
          have hbase : (100 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
            have hn10 : (2 : ℝ) ^ (10 : ℕ) ≤ (n : ℝ) := by
              have : (1024 : ℝ) ≤ n := by exact_mod_cast hn
              linarith [show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num]
            have h1 := Real.rpow_le_rpow (by positivity) hn10 (by norm_num : (0 : ℝ) ≤ 3 / 4)
            have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            have h128 : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ) := by
              rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
            exact h128.trans (h2.trans h1)
          have hw1' : (1 : ℝ) ≤ (conjWidth S : ℝ) := by exact_mod_cast hw1
          exact hbase.trans (Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))
        have hsplit : (n : ℝ) ^ ((conjWidth S : ℝ) / 4) *
            (n : ℝ) ^ (3 * (conjWidth S : ℝ) / 4) = (n : ℝ) ^ (conjWidth S : ℝ) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
        have hprod : (100 : ℝ) * (n : ℝ) ^ ((conjWidth S : ℝ) / 4) ≤ 100 * (D.size : ℝ) := by
          calc (100 : ℝ) * (n : ℝ) ^ ((conjWidth S : ℝ) / 4)
              ≤ (n : ℝ) ^ (3 * (conjWidth S : ℝ) / 4) * (n : ℝ) ^ ((conjWidth S : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right h100_le (by positivity)
            _ = (n : ℝ) ^ (conjWidth S : ℝ) := by rw [mul_comm, hsplit]
            _ ≤ 100 * (D.size : ℝ) := hnw
        linarith
  · -- Upper bound: `rectDAG (composeInd (n ^ 60) S) ≤ n ^ (125 * conjWidth S)`.
    have hraw := rectDAG_composeInd_le_raw hm_pos hS
    by_cases hw0 : conjWidth S = 0
    · simp only [hw0, ↓reduceIte, mul_zero, pow_zero] at hraw ⊢
      exact hraw
    · simp only [hw0, ↓reduceIte] at hraw
      have hw1 : 1 ≤ conjWidth S := Nat.pos_of_ne_zero hw0
      refine hraw.trans ?_
      have h2n1 : 2 * n + 1 ≤ n ^ 2 := by nlinarith
      have h3 : 3 ≤ n := by omega
      calc (2 * n + 1) ^ conjWidth S * (n ^ 60) ^ conjWidth S * (3 * n ^ 60)
          ≤ (n ^ 2) ^ conjWidth S * (n ^ 60) ^ conjWidth S * (n * n ^ 60) := by
            gcongr
        _ = n ^ (2 * conjWidth S + 60 * conjWidth S + (1 + 60)) := by
            simp only [← pow_mul, ← pow_add]; ring
        _ ≤ n ^ (125 * conjWidth S) := by
            apply Nat.pow_le_pow_right (by omega)
            omega

end Papers.toc_v016a013
