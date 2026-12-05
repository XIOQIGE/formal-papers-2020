module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niel de Beaudrap, Aleks Kissinger,
   Konstantinos Meichanetzidis, "Tensor Network Rewriting Strategies for Satisfiability and
   Counting", arXiv:2004.06455, https://arxiv.org/abs/2004.06455, DOI:
   https://doi.org/10.4204/EPTCS.340.3. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_06455.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# ZH-Calculus Derived Generators, Normal Forms, Rewrite Rules, and `NatZH` Transfer

This module formalizes §2.1 (derived generators, ZH normal forms, condensed normal forms), §2.3
(soundness of ZH rewrites and scalar reduction of closed diagrams), §3.3 (faithful embedding of
`NatZH` into `ZH` over `ℂ`, projection to `𝔹`, and `H(2)` disintegration), and Appendix A
(all 11 rewrite rules of Figure 1) of `arXiv:2004.06455`.

## Main results

* `eval_xSpider`, `eval_notGadget`, `eval_xNegSpider`, `eval_phasedXSpider`: exact matrix
  semantics of the derived X-spider and NOT-dot generators in Eq. (1).
* `eval_toZHDiagram`, `eval_nat_eq_iff_toZHDiagram_eval_eq`,
  `eval_boolSemiring_eq_of_toZHDiagram_eval_eq`: faithful transfer of ZH equations to `Mat[ℕ]`
  and `Mat[𝔹]` (§3.3).
* `eval_hBox_two_boolSemiring`, `eval_hBox_one_disintegration`: disintegration of `H(2)`-boxes
  into unary Z-spiders over `BoolSemiring`.
* `eval_zhNormalForm`, `eval_zhCondensedNormalForm`, `eval_natZHNormalForm`: universality of the
  ZH normal form and condensed normal form (Eq. (2)) for all bond-dimension-2 tensors.
* `rule_ZS1`, `rule_ZS2`, `rule_HS1`, `rule_HS2`, `rule_BA1`, `rule_BA2`, `rule_M`, `rule_U`,
  `rule_A`, `rule_I`, `rule_O`: soundness of all 11 rewrite rules of Appendix Figure 1.
* `rule_double_negation`, `rule_negcopy`, `rule_basis_copy`, `rule_hbox_basis_zero`,
  `rule_hbox_basis_one`, `rule_hbox_zero_basis`: derived negation and Eq. (6) tidy-up rules.
-/

public section

namespace Papers.arxiv_2004_06455

/-! ### Helper Lemmas on `QubitMatrix` and `wirePow` -/

/-- Entrywise evaluation of `ZHDiagram.wirePow hadamard k`:
`(H(-1)^⊗k)_{x, y} = ∏ i, (-1)^(x i && y i)`. -/
theorem eval_wirePow_hadamard (k : ℕ) (x y : Fin k → Bool) :
    (ZHDiagram.wirePow ZHDiagram.hadamard k).eval x y =
      ∏ i : Fin k, if x i = true ∧ y i = true then (-1 : ℂ) else 1 := by
  induction k with
  | zero =>
    simp [QubitMatrix.hBoxMat_apply]
  | succ k ih =>
    simp only [ZHDiagram.wirePow_succ, ZHDiagram.eval_tensor, QubitMatrix.tensor_apply, ih,
      ZHDiagram.eval_hadamard, QubitMatrix.hBoxMat_apply, splitLeft_apply, splitRight_apply,
      Fin.prod_univ_castSucc]
    have hsplit : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
    have hcast : ∀ i : Fin k, Fin.castAdd 1 i = i.castSucc := fun _ ↦ rfl
    simp only [hsplit, hcast, Fin.forall_fin_one]

/-- Entrywise evaluation of `ZHDiagram.wirePow idWire k`. -/
theorem eval_wirePow_idWire {R : Type*} [CommSemiring R] (k : ℕ) (x y : Fin k → Bool) :
    (ZHDiagram.wirePow (R := R) ZHDiagram.idWire k).eval x y = if x = y then 1 else 0 := by
  induction k with
  | zero =>
    have hxy : x = y := funext fun i ↦ Fin.elim0 i
    simp [hxy]
  | succ k ih =>
    simp only [ZHDiagram.wirePow_succ, ZHDiagram.eval_tensor, QubitMatrix.tensor_apply, ih,
      ZHDiagram.eval_idWire, QubitMatrix.idWireMat_apply]
    by_cases hlast : splitRight (m := k) (n := 1) x 0 = splitRight (m := k) (n := 1) y 0
    · by_cases hinit : splitLeft (m := k) (n := 1) x = splitLeft (m := k) (n := 1) y
      · have hxy : x = y := by
          rw [← append_splitLeft_splitRight x, ← append_splitLeft_splitRight y, hinit]
          congr 1; funext j; fin_cases j; exact hlast
        simp [hxy]
      · have hxy : x ≠ y := fun h ↦ hinit (by subst h; rfl)
        simp [hinit, hxy]
    · have hxy : x ≠ y := fun h ↦ hlast (by subst h; rfl)
      simp only [splitRight_apply] at hlast
      simp [hlast, hxy]

/-- Sign of a product of `(-1)` factors over a bitstring equals `(-1)` iff `xorSum` is `true`. -/
private theorem prod_neg_one_eq_xorSum (k : ℕ) (x : Fin k → Bool) :
    (∏ i : Fin k, if x i = true then (-1 : ℂ) else 1) =
      if xorSum x then (-1 : ℂ) else 1 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, ih, xorSum_succ]
    cases x 0 <;> cases xorSum (fun i ↦ x i.succ) <;> norm_num

/-- Summing `(-1)^(x · z)` over all `z : Fin k → Bool` gives `2^k` if `x = false` else `0`. -/
private theorem sum_hadamard_const (k : ℕ) (x : Fin k → Bool) (b : Bool) :
    (∑ z : Fin k → Bool,
      (if ∀ i, z i = b then (1 : ℂ) else 0) *
      (∏ i : Fin k, if x i = true ∧ z i = true then (-1 : ℂ) else 1)) =
      if b = true then (if xorSum x then (-1 : ℂ) else 1) else 1 := by
  rw [Finset.sum_eq_single (fun _ ↦ b)]
  · cases b
    · simp
    · simp [prod_neg_one_eq_xorSum]
  · intro z _ hzb
    have hne : ¬ ∀ i, z i = b := fun hall ↦ hzb (funext hall)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Cast-transport lemma for `ZHDiagram.eval` along index equalities. -/
private theorem eval_cast_eq {R : Type*} [CommSemiring R] {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (d : ZHDiagram R m₁ n₁)
    (x : Fin n₂ → Bool) (y : Fin m₂ → Bool) :
    (hm ▸ hn ▸ d : ZHDiagram R m₂ n₂).eval x y =
      d.eval (fun i ↦ x (Fin.cast hn i)) (fun j ↦ y (Fin.cast hm j)) := by
  subst hm; subst hn; rfl

/-! ### Derived Generators: X-Spider and NOT-Dot (§2.1, Eq. (1)) -/

/-- Exact matrix semantics of the derived X-spider (`X-spider-dfn.tikz`, `zh-sat.tex:308–318`):
`⟦xSpider m n⟧_{x, y} = 1` if `xorSum x ⊕ xorSum y = false`, and `0` otherwise. -/
theorem eval_xSpider (m n : ℕ) :
    (ZHDiagram.xSpider m n).eval = QubitMatrix.xSpiderMat ℂ false m n := by
  ext x y
  rw [ZHDiagram.xSpider_eq, eval_cast_eq (Nat.zero_add m) (Nat.zero_add n)]
  simp only [ZHDiagram.eval_tensor, QubitMatrix.tensor_apply, ZHDiagram.eval_hBox,
    QubitMatrix.hBoxMat_apply, ZHDiagram.eval_comp, QubitMatrix.comp_apply,
    ZHDiagram.eval_zSpider, QubitMatrix.zSpiderMat_apply, QubitMatrix.xSpiderMat_apply,
    IsEmpty.forall_iff, and_self, ↓reduceIte]
  have hxR : splitRight (m := 0) (n := n) (fun k ↦ x (Fin.cast (Nat.zero_add n) k)) = x := by
    funext i; simp [splitRight_apply]
  have hyR : splitRight (m := 0) (n := m) (fun k ↦ y (Fin.cast (Nat.zero_add m) k)) = y := by
    funext j; simp [splitRight_apply]
  rw [hxR, hyR]
  have hprod : ∀ z : Fin m → Bool,
      (∑ w : Fin n → Bool,
        (ZHDiagram.wirePow ZHDiagram.hadamard n).eval x w *
        (∑ b : Bool, if (∀ i, w i = b) ∧ (∀ j, z j = b) then (1 : ℂ) else 0)) *
      (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y =
      ∑ b : Bool,
        (if ∀ j, z j = b then (1 : ℂ) else 0) *
        (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y *
        (if b = true then (if xorSum x then (-1 : ℂ) else 1) else 1) := by
    intro z
    have hinner : ∀ b : Bool,
        (∑ w : Fin n → Bool, (ZHDiagram.wirePow ZHDiagram.hadamard n).eval x w *
          if (∀ i, w i = b) ∧ (∀ j, z j = b) then (1 : ℂ) else 0) =
        (if ∀ j, z j = b then (1 : ℂ) else 0) *
          (if b = true then (if xorSum x then (-1 : ℂ) else 1) else 1) := by
      intro b
      by_cases hz : ∀ j, z j = b
      · have heq := sum_hadamard_const n x b
        simp only [hz, implies_true, and_true, ↓reduceIte, one_mul]
        rw [← heq]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [eval_wirePow_hadamard, mul_comm]
      · simp [hz]
    calc
      (∑ w : Fin n → Bool,
          (ZHDiagram.wirePow ZHDiagram.hadamard n).eval x w *
          (∑ b : Bool, if (∀ i, w i = b) ∧ (∀ j, z j = b) then (1 : ℂ) else 0)) *
        (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y
        = (∑ w : Fin n → Bool, ∑ b : Bool,
            (ZHDiagram.wirePow ZHDiagram.hadamard n).eval x w *
            (if (∀ i, w i = b) ∧ (∀ j, z j = b) then (1 : ℂ) else 0)) *
          (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y := by
            simp_rw [Finset.mul_sum]
      _ = (∑ b : Bool, ∑ w : Fin n → Bool,
            (ZHDiagram.wirePow ZHDiagram.hadamard n).eval x w *
            (if (∀ i, w i = b) ∧ (∀ j, z j = b) then (1 : ℂ) else 0)) *
          (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y := by
            rw [Finset.sum_comm]
      _ = (∑ b : Bool,
            (if ∀ j, z j = b then (1 : ℂ) else 0) *
            (if b = true then (if xorSum x then (-1 : ℂ) else 1) else 1)) *
          (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y := by
            simp_rw [hinner]
      _ = ∑ b : Bool,
            (if ∀ j, z j = b then (1 : ℂ) else 0) *
            (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y *
            (if b = true then (if xorSum x then (-1 : ℂ) else 1) else 1) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
  have houter : ∀ b : Bool,
      (∑ z : Fin m → Bool,
        (if ∀ j, z j = b then (1 : ℂ) else 0) *
        (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y *
        (if b = true then (if xorSum x then (-1 : ℂ) else 1) else 1)) =
      (if b = true then (if xorSum y then (-1 : ℂ) else 1) else 1) *
        (if b = true then (if xorSum x then (-1 : ℂ) else 1) else 1) := by
    intro b
    rw [← Finset.sum_mul]
    congr 1
    have heq := sum_hadamard_const m y b
    rw [← heq]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [eval_wirePow_hadamard]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [and_comm]
  have hsum_eq :
      (∑ z : Fin m → Bool,
        (∑ w : Fin n → Bool,
          (ZHDiagram.wirePow ZHDiagram.hadamard n).eval x w *
          (∑ b : Bool, if (∀ i, w i = b) ∧ (∀ j, z j = b) then (1 : ℂ) else 0)) *
        (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y) =
      ∑ b : Bool,
        (if b = true then (if xorSum y then (-1 : ℂ) else 1) else 1) *
        (if b = true then (if xorSum x then (-1 : ℂ) else 1) else 1) := by
    calc
      _ = ∑ z : Fin m → Bool, ∑ b : Bool,
            (if ∀ j, z j = b then (1 : ℂ) else 0) *
            (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y *
            (if b = true then (if xorSum x then (-1 : ℂ) else 1) else 1) :=
        Finset.sum_congr rfl fun z _ ↦ hprod z
      _ = ∑ b : Bool, ∑ z : Fin m → Bool,
            (if ∀ j, z j = b then (1 : ℂ) else 0) *
            (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y *
            (if b = true then (if xorSum x then (-1 : ℂ) else 1) else 1) :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ ↦ houter b
  have hreassoc :
      (∑ w : Fin n → Bool,
        (ZHDiagram.wirePow ZHDiagram.hadamard n).eval x w *
        (∑ z : Fin m → Bool,
          (∑ b : Bool, if (∀ i, w i = b) ∧ (∀ j, z j = b) then (1 : ℂ) else 0) *
          (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y)) =
      ∑ z : Fin m → Bool,
        (∑ w : Fin n → Bool,
          (ZHDiagram.wirePow ZHDiagram.hadamard n).eval x w *
          (∑ b : Bool, if (∀ i, w i = b) ∧ (∀ j, z j = b) then (1 : ℂ) else 0)) *
        (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y := by
    calc
      _ = ∑ w : Fin n → Bool, ∑ z : Fin m → Bool,
            (ZHDiagram.wirePow ZHDiagram.hadamard n).eval x w *
            ((∑ b : Bool, if (∀ i, w i = b) ∧ (∀ j, z j = b) then (1 : ℂ) else 0) *
              (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ z : Fin m → Bool, ∑ w : Fin n → Bool,
            (ZHDiagram.wirePow ZHDiagram.hadamard n).eval x w *
            ((∑ b : Bool, if (∀ i, w i = b) ∧ (∀ j, z j = b) then (1 : ℂ) else 0) *
              (ZHDiagram.wirePow ZHDiagram.hadamard m).eval z y) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hreassoc, hsum_eq, Fintype.sum_bool]
  cases hx : xorSum x <;> cases hy : xorSum y <;> norm_num

/-- Exact matrix semantics of the derived NOT-dot (`negate-dfn.tikz`, `zh-sat.tex:310`):
`⟦notGadget⟧ = |0⟩⟨1| + |1⟩⟨0|`. -/
theorem eval_notGadget :
    ZHDiagram.notGadget.eval = QubitMatrix.notMat ℂ := by
  ext x y
  rw [ZHDiagram.notGadget_eq, eval_cast_eq (Nat.zero_add 1) (Nat.zero_add 1)]
  simp only [ZHDiagram.eval_tensor, QubitMatrix.tensor_apply, ZHDiagram.eval_hBox,
    QubitMatrix.hBoxMat_apply, ZHDiagram.eval_comp, QubitMatrix.comp_apply,
    ZHDiagram.eval_zSpider, QubitMatrix.zSpiderMat_apply, ZHDiagram.eval_hadamard,
    ZHDiagram.eval_idWire, QubitMatrix.idWireMat_apply, QubitMatrix.notMat_apply]
  have h0 : ∀ i : Fin 0,
      splitLeft (m := 0) (n := 1) (fun k ↦ x (Fin.cast (Nat.zero_add 1) k)) i = true :=
    fun i ↦ Fin.elim0 i
  have h0' : ∀ j : Fin 0,
      splitLeft (m := 0) (n := 1) (fun k ↦ y (Fin.cast (Nat.zero_add 1) k)) j = true :=
    fun j ↦ Fin.elim0 j
  simp only [h0, h0', and_self]
  have hxR : splitRight (m := 0) (n := 1) (fun k ↦ x (Fin.cast (Nat.zero_add 1) k)) = x := by
    funext i; fin_cases i; simp [splitRight_apply]
  have hyR : splitRight (m := 0) (n := 1) (fun k ↦ y (Fin.cast (Nat.zero_add 1) k)) = y := by
    funext j; fin_cases j; simp [splitRight_apply]
  rw [hxR, hyR]
  have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ,
      ∑ u : Fin 1 → Bool, f u = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b))
      (fun u ↦ by congr 1; funext i; fin_cases i; rfl), Fintype.sum_bool]
    ring
  have hsum2 : ∀ f : (Fin 2 → Bool) → ℂ,
      ∑ w : Fin 2 → Bool, f w =
        f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    intro f
    rw [Fintype.sum_equiv (splitEquiv 1 1) f
      (fun p ↦ f (Fin.append p.1 p.2))
      (fun w ↦ by simp only [splitEquiv_apply, append_splitLeft_splitRight]),
      Fintype.sum_prod_type]
    simp_rw [hsum1]
    have hff : Fin.append (fun _ : Fin 1 ↦ false) (fun _ : Fin 1 ↦ false) = ![false, false] := by
      funext i; fin_cases i <;> rfl
    have hft : Fin.append (fun _ : Fin 1 ↦ false) (fun _ : Fin 1 ↦ true) = ![false, true] := by
      funext i; fin_cases i <;> rfl
    have htf : Fin.append (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ false) = ![true, false] := by
      funext i; fin_cases i <;> rfl
    have htt : Fin.append (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ true) = ![true, true] := by
      funext i; fin_cases i <;> rfl
    rw [hff, hft, htf, htt]
    ring
  simp_rw [hsum1, hsum2, Fintype.sum_bool, Fin.forall_fin_one, Fin.forall_fin_two]
  cases hx : x 0 <;> cases hy : y 0 <;>
    simp [splitLeft_apply, splitRight_apply] <;> norm_num

/-- Exact matrix semantics of the derived odd-parity X-spider (`zh-sat.tex:319–323`):
`⟦xNegSpider m n⟧_{x, y} = 1` if `xorSum x ⊕ xorSum y = true`, and `0` otherwise. -/
theorem eval_xNegSpider (m n : ℕ) :
    (ZHDiagram.xNegSpider m n).eval = QubitMatrix.xSpiderMat ℂ true m n := by
  ext x y
  rw [ZHDiagram.xNegSpider_eq]
  simp only [ZHDiagram.eval_comp, QubitMatrix.comp_apply, eval_xSpider,
    QubitMatrix.xSpiderMat_apply]
  have hket1 : ∀ w : Fin 1 → Bool,
      (ZHDiagram.comp ZHDiagram.notGadget (ZHDiagram.xSpider 0 1)).eval w (fun i ↦ Fin.elim0 i) =
        if w 0 = true then 1 else 0 := by
    intro w
    simp only [ZHDiagram.eval_comp, QubitMatrix.comp_apply, eval_notGadget, eval_xSpider,
      QubitMatrix.notMat_apply, QubitMatrix.xSpiderMat_apply, xorSum_zero, Bool.xor_false]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun b : Bool ↦ (if w 0 = !b then (1 : ℂ) else 0) * (if b = false then 1 else 0))
      (fun u ↦ by
        have hu : xorSum u = u 0 := by rw [xorSum_succ]; simp
        rw [hu]
        rfl), Fintype.sum_bool]
    cases w 0 <;> norm_num
  have hplug : ∀ z : Fin (m + 1) → Bool,
      ((Nat.add_zero m) ▸ ZHDiagram.tensor (ZHDiagram.wirePow ZHDiagram.idWire m)
        (ZHDiagram.comp ZHDiagram.notGadget (ZHDiagram.xSpider 0 1)) :
        ZHDiagram ℂ m (m + 1)).eval z y =
        if splitLeft (m := m) (n := 1) z = y ∧ splitRight (m := m) (n := 1) z 0 = true
        then 1 else 0 := by
    intro z
    rw [eval_cast_eq (Nat.add_zero m) rfl]
    simp only [ZHDiagram.eval_tensor, QubitMatrix.tensor_apply, eval_wirePow_idWire]
    have hyL : splitLeft (m := m) (n := 0) (fun j ↦ y (Fin.cast (Nat.add_zero m) j)) = y := by
      funext j; simp [splitLeft_apply]
    have hzL : splitLeft (m := m) (n := 1) (fun i ↦ z (Fin.cast rfl i)) =
        splitLeft (m := m) (n := 1) z := rfl
    have hzR : splitRight (m := m) (n := 1) (fun i ↦ z (Fin.cast rfl i)) =
        splitRight (m := m) (n := 1) z := rfl
    have hyR : splitRight (m := m) (n := 0) (fun j ↦ y (Fin.cast (Nat.add_zero m) j)) =
        fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
    rw [hyL, hzL, hzR, hyR, hket1]
    by_cases h1 : splitLeft (m := m) (n := 1) z = y <;>
      by_cases h2 : splitRight (m := m) (n := 1) z 0 = true <;>
      (simp only [splitRight_apply] at h2 ⊢; simp [h1, h2])
  simp_rw [hplug]
  rw [Finset.sum_eq_single (Fin.append y (fun _ : Fin 1 ↦ true))]
  · simp only [splitLeft_append, splitRight_append, and_self, ↓reduceIte, mul_one]
    have hxor : xorSum (Fin.append y (fun _ : Fin 1 ↦ true)) = !(xorSum y) := by
      rw [xorSum_append]
      have h1 : xorSum (fun _ : Fin 1 ↦ true) = true := by rw [xorSum_succ]; simp
      rw [h1, Bool.xor_true]
    rw [hxor]
    cases xorSum x <;> cases xorSum y <;> simp
  · intro z _ hz
    have hne : ¬ (splitLeft (m := m) (n := 1) z = y ∧
        splitRight (m := m) (n := 1) z 0 = true) := by
      rintro ⟨h1, h2⟩
      apply hz
      rw [← append_splitLeft_splitRight z, h1]
      congr 1; funext j; fin_cases j; exact h2
    simp only [splitRight_apply] at hne ⊢
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact matrix semantics of the phased X-spider `X(a)` (`zh-sat.tex:325–328`). -/
theorem eval_phasedXSpider (a : Bool) (m n : ℕ) :
    (ZHDiagram.phasedXSpider a m n).eval = QubitMatrix.xSpiderMat ℂ a m n := by
  cases a
  · simpa only [ZHDiagram.phasedXSpider_false] using eval_xSpider m n
  · simpa only [ZHDiagram.phasedXSpider_true] using eval_xNegSpider m n

/-! ### `NatZH` Commuting Square, Soundness Transfer, and `H(2)` Disintegration (§3.3) -/

/-- Embedding a `NatZH` diagram into `ZHDiagram ℂ` commutes with matrix semantics (§3.3):
`⟦D.toZHDiagram⟧ = E(⟦D⟧_ℕ)`. -/
theorem eval_toZHDiagram {m n : ℕ} (d : NatZHDiagram m n) :
    d.toZHDiagram.eval = (d.eval ℕ).map natToComplex := by
  rw [NatZHDiagram.map_eval natToComplex d]
  induction d with
  | zSpider m n => simp
  | hBox a m n => simp
  | notGate => simp [eval_notGadget]
  | idWire => simp
  | cup => simp
  | cap => simp
  | swap => simp
  | comp d₂ d₁ ih₂ ih₁ =>
    simp only [NatZHDiagram.toZHDiagram_comp, ZHDiagram.eval_comp, NatZHDiagram.eval_comp, ih₂, ih₁]
  | tensor d₁ d₂ ih₁ ih₂ =>
    simp only [NatZHDiagram.toZHDiagram_tensor, ZHDiagram.eval_tensor, NatZHDiagram.eval_tensor,
      ih₁, ih₂]

/-- Faithfulness transfer from `ZH` over `ℂ` to `NatZH` over `ℕ` (§3.3, line 664):
two `NatZH` diagrams agree in `Mat[ℕ]` iff their embeddings agree in `Mat[ℂ]`. -/
theorem eval_nat_eq_iff_toZHDiagram_eval_eq {m n : ℕ} (d₁ d₂ : NatZHDiagram m n) :
    d₁.eval ℕ = d₂.eval ℕ ↔ d₁.toZHDiagram.eval = d₂.toZHDiagram.eval := by
  rw [eval_toZHDiagram d₁, eval_toZHDiagram d₂]
  constructor
  · intro h; rw [h]
  · intro h
    ext x y
    exact natToComplex_injective (congrFun (congrFun h x) y)

/-- Boolean soundness transfer (§3.3, line 670): any equation proved in `ZH` over `ℂ` between
`NatZH` diagrams holds over the Boolean semiring `𝔹`. -/
theorem eval_boolSemiring_eq_of_toZHDiagram_eval_eq {m n : ℕ} (d₁ d₂ : NatZHDiagram m n)
    (h : d₁.toZHDiagram.eval = d₂.toZHDiagram.eval) :
    d₁.eval BoolSemiring = d₂.eval BoolSemiring := by
  have hN : d₁.eval ℕ = d₂.eval ℕ := (eval_nat_eq_iff_toZHDiagram_eval_eq d₁ d₂).mpr h
  rw [← NatZHDiagram.map_eval boolProj d₁, ← NatZHDiagram.map_eval boolProj d₂, hN]

/-- Over `BoolSemiring`, `H(2)` equals `H(1)` for all arities `m, n` (§3.3, line 670). -/
theorem eval_hBox_two_boolSemiring (m n : ℕ) :
    (NatZHDiagram.hBox 2 m n).eval BoolSemiring =
      (NatZHDiagram.hBox 1 m n).eval BoolSemiring := by
  ext x y
  simp

/-- Disintegration of `H(1)` into disconnected unary Z-spiders (`2sat-simp.tikz`,
`zh-sat.tex:887–896`): `⟦H(1)(m, n)⟧_{x, y} = 1` for all `x, y`. -/
theorem eval_hBox_one_disintegration (S : Type*) [CommSemiring S] (m n : ℕ) :
    (NatZHDiagram.hBox 1 m n).eval S =
      Matrix.of fun (_ : Fin n → Bool) (_ : Fin m → Bool) ↦ (1 : S) := by
  ext x y
  simp

/-- Disintegration of `H(2)` over `BoolSemiring` into all-`1`s (unary Z-spiders). -/
theorem eval_hBox_two_disintegration_boolSemiring (m n : ℕ) :
    (NatZHDiagram.hBox 2 m n).eval BoolSemiring =
      Matrix.of fun (_ : Fin n → Bool) (_ : Fin m → Bool) ↦ (1 : BoolSemiring) := by
  rw [eval_hBox_two_boolSemiring, eval_hBox_one_disintegration]

/-! ### ZH Normal Form and Condensed Normal Form (§2.1, Eq. (2)) -/

/-- Matrix of a single ZH normal-form coefficient gadget for bitstring `b` and scalar `a`
(`ZH-nf-picture.tikz`, `zh-sat.tex:355–362`): evaluates to `a` on `x = b` and `1` on `x ≠ b`. -/
def zhCoeffGadgetMat (S : Type*) [CommSemiring S] {n : ℕ} (b : Fin n → Bool) (a : S)
    (x : Fin n → Bool) : S :=
  ∑ w : Fin n → Bool,
    QubitMatrix.hBoxMat S a n 0 (fun i ↦ Fin.elim0 i) w *
      (NatZHDiagram.indexBox b).eval S w x

/-- Exact evaluation of a single coefficient gadget: `a` at `x = b`, and `1` at `x ≠ b`. -/
theorem zhCoeffGadgetMat_apply (S : Type*) [CommSemiring S] {n : ℕ}
    (b : Fin n → Bool) (a : S) (x : Fin n → Bool) :
    zhCoeffGadgetMat S b a x = if x = b then a else 1 := by
  unfold zhCoeffGadgetMat
  simp only [NatZHDiagram.eval_indexBox, QubitMatrix.hBoxMat_apply]
  rw [Finset.sum_eq_single (fun i ↦ (x i == b i))]
  · by_cases hxb : x = b
    · subst hxb; simp
    · have hne : ¬ ∀ j : Fin n, x j = b j := fun h ↦ hxb (funext h)
      simp [hxb, hne]
  · intro w _ hw
    have hne : ¬ ∀ i, w i = (x i == b i) := fun h ↦ hw (funext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Universality of the ZH normal form (§2.1, Eq. (2), `zh-sat.tex:355–362`):
the product of coefficient gadgets over all `b ∈ {0, 1}^n` reproduces any tensor `A`. -/
theorem eval_zhNormalForm (S : Type*) [CommSemiring S] {n : ℕ}
    (A : (Fin n → Bool) → S) (x : Fin n → Bool) :
    (∏ b : Fin n → Bool, zhCoeffGadgetMat S b (A b) x) = A x := by
  simp_rw [zhCoeffGadgetMat_apply]
  rw [Finset.prod_eq_single x]
  · simp
  · intro b _ hbx
    simp [Ne.symm hbx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Universality of the ZH condensed normal form (§2.1, `zh-sat.tex:365`):
omitting any subset of bitstrings `b` with `A b = 1` preserves the represented tensor `A`. -/
theorem eval_zhCondensedNormalForm (S : Type*) [CommSemiring S] {n : ℕ}
    (A : (Fin n → Bool) → S) (T : Finset (Fin n → Bool))
    (hT : ∀ b, A b ≠ 1 → b ∈ T) (x : Fin n → Bool) :
    (∏ b ∈ T, zhCoeffGadgetMat S b (A b) x) = A x := by
  simp_rw [zhCoeffGadgetMat_apply]
  by_cases hx : x ∈ T
  · rw [Finset.prod_eq_single x]
    · simp
    · intro b _ hbx; simp [Ne.symm hbx]
    · intro h; exact absurd hx h
  · have hAx : A x = 1 := by_contra fun hne ↦ hx (hT x hne)
    rw [hAx]
    refine Finset.prod_eq_one fun b hb ↦ ?_
    have hxb : x ≠ b := fun h ↦ hx (h ▸ hb)
    simp [hxb]

/-! ### Soundness of All 11 Appendix Figure 1 ZH Rewrite Rules (`fig:ZH-rules`) -/

/-- Rule `(ZS1)` (`Z-spider-rule.tikz`): two Z-spiders connected by a wire fuse into one. -/
theorem rule_ZS1 (S : Type*) [CommSemiring S] (m n : ℕ) :
    (NatZHDiagram.comp (NatZHDiagram.zSpider 1 m) (NatZHDiagram.zSpider n 1)).eval S =
      (NatZHDiagram.zSpider n m).eval S := by
  ext x y
  simp only [NatZHDiagram.eval_comp, QubitMatrix.comp_apply, NatZHDiagram.eval_zSpider,
    QubitMatrix.zSpiderMat_apply]
  have hfun : ∀ z : Fin 1 → Bool,
      (∑ b : Bool, if (∀ i, x i = b) ∧ (∀ j : Fin 1, z j = b) then (1 : S) else 0) *
      (∑ b : Bool, if (∀ i : Fin 1, z i = b) ∧ (∀ j, y j = b) then (1 : S) else 0) =
      if (∀ i, x i = z 0) ∧ (∀ j, y j = z 0) then 1 else 0 := by
    intro z
    rw [Fintype.sum_bool, Fintype.sum_bool]
    cases hz : z 0
    · simp only [Fin.forall_fin_one, hz]
      by_cases hx : ∀ i, x i = false <;> by_cases hy : ∀ j, y j = false <;> simp [hx, hy]
    · simp only [Fin.forall_fin_one, hz]
      by_cases hx : ∀ i, x i = true <;> by_cases hy : ∀ j, y j = true <;> simp [hx, hy]
  simp_rw [hfun]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
    (fun z : Fin 1 → Bool ↦ if (∀ i, x i = z 0) ∧ (∀ j, y j = z 0) then (1 : S) else 0)
    (fun b : Bool ↦ if (∀ i, x i = b) ∧ (∀ j, y j = b) then (1 : S) else 0)
    (fun _ ↦ rfl)

/-- Rule `(ZS2)` (`Z-special.tikz`, part 1): `Z(1, 1) = idWire`. -/
theorem rule_ZS2_id (S : Type*) [CommSemiring S] :
    (NatZHDiagram.zSpider 1 1).eval S = NatZHDiagram.idWire.eval S := by
  ext x y
  simp only [NatZHDiagram.eval_zSpider, QubitMatrix.zSpiderMat_apply, NatZHDiagram.eval_idWire,
    QubitMatrix.idWireMat_apply, Fin.forall_fin_one, Fintype.sum_bool]
  cases x 0 <;> cases y 0 <;> simp

/-- Rule `(ZS2)` (`Z-special.tikz`, part 2): `Z(2, 1) ∘ Z(1, 2) = idWire` (specialness). -/
theorem rule_ZS2_special (S : Type*) [CommSemiring S] :
    (NatZHDiagram.comp (NatZHDiagram.zSpider 2 1) (NatZHDiagram.zSpider 1 2)).eval S =
      NatZHDiagram.idWire.eval S := by
  ext x y
  simp only [NatZHDiagram.eval_comp, QubitMatrix.comp_apply, NatZHDiagram.eval_zSpider,
    QubitMatrix.zSpiderMat_apply, NatZHDiagram.eval_idWire, QubitMatrix.idWireMat_apply]
  rw [Fintype.sum_equiv (splitEquiv 1 1) _
    (fun p : (Fin 1 → Bool) × (Fin 1 → Bool) ↦
      (∑ b : Bool, if (∀ i : Fin 1, x i = b) ∧ (∀ j : Fin 2, Fin.append p.1 p.2 j = b)
        then (1 : S) else 0) *
      (∑ b : Bool, if (∀ i : Fin 2, Fin.append p.1 p.2 i = b) ∧ (∀ j : Fin 1, y j = b)
        then (1 : S) else 0))
    (fun z ↦ by simp only [splitEquiv_apply, append_splitLeft_splitRight]), Fintype.sum_prod_type]
  have h1 : ∀ f : (Fin 1 → Bool) → S,
      ∑ u : Fin 1 → Bool, f u = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b))
      (fun u ↦ by congr 1; funext i; fin_cases i; rfl), Fintype.sum_bool]
    rw [add_comm]
  simp_rw [h1, Fintype.sum_bool, Fin.forall_fin_one, Fin.forall_fin_two]
  cases x 0 <;> cases y 0 <;> simp [Fin.append, Fin.addCases]

/-- Rule `(HS1)` (`H-spider-rule.tikz`):
`H(-1)(1, m) ∘ H(-1)(1, 1) ∘ H(a)(n, 1) = H(2)(0, 0) ⊗ H(a)(n, m)`. -/
theorem rule_HS1 (a : ℂ) (m n : ℕ) :
    (ZHDiagram.comp (ZHDiagram.hBox (-1) 1 m)
      (ZHDiagram.comp ZHDiagram.hadamard (ZHDiagram.hBox a n 1))).eval =
      ((Nat.zero_add n) ▸ (Nat.zero_add m) ▸
        ZHDiagram.tensor (ZHDiagram.hBox 2 0 0) (ZHDiagram.hBox a n m) : ZHDiagram ℂ n m).eval := by
  ext x y
  rw [eval_cast_eq (Nat.zero_add n) (Nat.zero_add m)]
  simp only [ZHDiagram.eval_comp, QubitMatrix.comp_apply, ZHDiagram.eval_hBox,
    QubitMatrix.hBoxMat_apply, ZHDiagram.eval_hadamard, ZHDiagram.eval_tensor,
    QubitMatrix.tensor_apply]
  have h0x : ∀ i : Fin 0,
      splitLeft (m := 0) (n := m) (fun k ↦ x (Fin.cast (Nat.zero_add m) k)) i = true :=
    fun i ↦ Fin.elim0 i
  have h0y : ∀ j : Fin 0,
      splitLeft (m := 0) (n := n) (fun k ↦ y (Fin.cast (Nat.zero_add n) k)) j = true :=
    fun j ↦ Fin.elim0 j
  have hxR : splitRight (m := 0) (n := m) (fun k ↦ x (Fin.cast (Nat.zero_add m) k)) = x := by
    funext i; simp [splitRight_apply]
  have hyR : splitRight (m := 0) (n := n) (fun k ↦ y (Fin.cast (Nat.zero_add n) k)) = y := by
    funext j; simp [splitRight_apply]
  simp only [h0x, h0y, and_self, hxR, hyR]
  have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ,
      ∑ u : Fin 1 → Bool, f u = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b))
      (fun u ↦ by congr 1; funext i; fin_cases i; rfl), Fintype.sum_bool]
    ring
  simp_rw [hsum1, Fin.forall_fin_one]
  by_cases hx : ∀ i, x i = true <;> by_cases hy : ∀ j, y j = true <;>
    simp [hx, hy] <;> ring

/-- Rule `(HS2)` (`H-identity.tikz`): `H(-1) ∘ H(-1) = H(2)(0, 0) ⊗ idWire`. -/
theorem rule_HS2 :
    (ZHDiagram.comp ZHDiagram.hadamard ZHDiagram.hadamard).eval =
      ((Nat.zero_add 1) ▸ (Nat.zero_add 1) ▸
        ZHDiagram.tensor (ZHDiagram.hBox 2 0 0) ZHDiagram.idWire : ZHDiagram ℂ 1 1).eval := by
  ext x y
  rw [eval_cast_eq (Nat.zero_add 1) (Nat.zero_add 1)]
  simp only [ZHDiagram.eval_comp, QubitMatrix.comp_apply, ZHDiagram.eval_hadamard,
    ZHDiagram.eval_hBox, QubitMatrix.hBoxMat_apply, ZHDiagram.eval_tensor,
    QubitMatrix.tensor_apply, ZHDiagram.eval_idWire, QubitMatrix.idWireMat_apply]
  have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ,
      ∑ u : Fin 1 → Bool, f u = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b))
      (fun u ↦ by congr 1; funext i; fin_cases i; rfl), Fintype.sum_bool]
    ring
  rw [hsum1]
  simp only [Fin.forall_fin_one, splitLeft_apply, splitRight_apply, IsEmpty.forall_iff, and_self,
    ↓reduceIte]
  have h1 : Fin.cast (Nat.zero_add 1) (0 : Fin (0 + 1)) = 0 := Fin.ext rfl
  have h2 : Fin.natAdd 0 (0 : Fin 1) = 0 := Fin.ext (by simp)
  rw [h1, h2]
  cases x 0 <;> cases y 0 <;> norm_num

/-- Rule `(BA1)` (`ZX-bialgebra.tikz`): bialgebra law between Z-spiders and X-spiders for all
`m, n ≥ 0`: `Z(1, m) ∘ X(n, 1)` equals the complete bipartite `K_{n, m}` tensor of `n` Z-spiders
and `m` X-spiders. -/
theorem rule_BA1 (S : Type*) [CommSemiring S] (m n : ℕ) (x : Fin m → Bool) (y : Fin n → Bool) :
    QubitMatrix.comp (QubitMatrix.zSpiderMat S 1 m) (QubitMatrix.xSpiderMat S false n 1) x y =
      ∏ i : Fin m, (if x i = xorSum y then (1 : S) else 0) := by
  simp only [QubitMatrix.comp_apply, QubitMatrix.zSpiderMat_apply, QubitMatrix.xSpiderMat_apply]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
    (fun b : Bool ↦
      (∑ c : Bool, if (∀ i, x i = c) ∧ b = c then (1 : S) else 0) *
      (if xor b (xorSum y) = false then 1 else 0))
    (fun z ↦ by
      have hz : xorSum z = z 0 := by rw [xorSum_succ]; simp
      simp [hz, Fin.forall_fin_one])]
  rw [Fintype.sum_bool]
  have hsplit : ∀ c : Bool,
      ((∑ d : Bool, if (∀ i, x i = d) ∧ c = d then (1 : S) else 0) *
        if xor c (xorSum y) = false then 1 else 0) =
      if (∀ i, x i = c) ∧ c = xorSum y then 1 else 0 := by
    intro c
    rw [Fintype.sum_bool]
    cases c <;> cases xorSum y <;> by_cases hx : ∀ i, x i = false <;>
      by_cases hx' : ∀ i, x i = true <;> simp [hx, hx']
  rw [hsplit false, hsplit true]
  by_cases hxy : ∀ i : Fin m, x i = xorSum y
  · have hprod : (∏ i : Fin m, if x i = xorSum y then (1 : S) else 0) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [hxy i]
    rw [hprod]
    cases hy : xorSum y
    · simp only [hy] at hxy; simp [hxy]
    · simp only [hy] at hxy; simp [hxy]
  · obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ xorSum y := by simpa using hxy
    have hprod : (∏ i : Fin m, if x i = xorSum y then (1 : S) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod]
    cases hy : xorSum y
    · simp only [hy] at hxy; simp [hxy]
    · simp only [hy] at hxy; simp [hxy]

/-- Rule `(BA2)` (`ZH-bialgebra.tikz`): bialgebra law between X-spiders and `H(-1)`-boxes for
all `m, n ≥ 0`: `X(1, m) ∘ H(-1)(n, 1)` equals the complete bipartite `K_{n, m}` tensor of `n`
Z-spiders and `m` `H(-1)`-boxes. -/
theorem rule_BA2 (m n : ℕ) (x : Fin m → Bool) (y : Fin n → Bool) :
    QubitMatrix.comp (QubitMatrix.xSpiderMat ℂ false 1 m) (QubitMatrix.hBoxMat ℂ (-1) n 1) x y =
      ∏ i : Fin m, QubitMatrix.hBoxMat ℂ (-1) n 1 (fun _ ↦ x i) y := by
  simp only [QubitMatrix.comp_apply, QubitMatrix.xSpiderMat_apply, QubitMatrix.hBoxMat_apply,
    Fin.forall_fin_one]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
    (fun b : Bool ↦
      (if xor (xorSum x) b = false then (1 : ℂ) else 0) *
      (if b = true ∧ ∀ j, y j = true then (-1 : ℂ) else 1))
    (fun z ↦ by
      have hz : xorSum z = z 0 := by rw [xorSum_succ]; simp
      simp [hz])]
  rw [Fintype.sum_bool]
  have hprod : (∏ i : Fin m, if x i = true ∧ ∀ j, y j = true then (-1 : ℂ) else 1) =
      if ∀ j, y j = true then (if xorSum x then (-1 : ℂ) else 1) else 1 := by
    by_cases hy : ∀ j, y j = true
    · simp only [hy]
      simpa using prod_neg_one_eq_xorSum m x
    · simp [hy]
  rw [hprod]
  cases hx : xorSum x <;> by_cases hy : ∀ j, y j = true <;> simp [hy]

/-- Rule `(M)` (`multiply-rule.tikz`): `Z(2, 1) ∘ (H(a)(0, 1) ⊗ H(b)(0, 1)) = H(ab)(0, 1)`. -/
theorem rule_M (S : Type*) [CommSemiring S] (a b : S) :
    QubitMatrix.comp (QubitMatrix.zSpiderMat S 2 1)
      (QubitMatrix.tensor (QubitMatrix.hBoxMat S a 0 1) (QubitMatrix.hBoxMat S b 0 1)) =
      QubitMatrix.hBoxMat S (a * b) 0 1 := by
  ext x y
  simp only [QubitMatrix.comp_apply, QubitMatrix.zSpiderMat_apply, QubitMatrix.tensor_apply,
    QubitMatrix.hBoxMat_apply]
  rw [Fintype.sum_equiv (splitEquiv 1 1) _
    (fun p : (Fin 1 → Bool) × (Fin 1 → Bool) ↦
      (∑ c : Bool, if (∀ i : Fin 1, x i = c) ∧ ∀ j : Fin 2, Fin.append p.1 p.2 j = c
        then (1 : S) else 0) *
      ((if (∀ i : Fin 1, p.1 i = true) ∧ ∀ j : Fin 0, Fin.elim0 j = true then a else 1) *
       (if (∀ i : Fin 1, p.2 i = true) ∧ ∀ j : Fin 0, Fin.elim0 j = true then b else 1)))
    (fun z ↦ by
      simp only [splitEquiv_apply, append_splitLeft_splitRight, IsEmpty.forall_iff]),
    Fintype.sum_prod_type]
  have h1 : ∀ f : (Fin 1 → Bool) → S,
      ∑ u : Fin 1 → Bool, f u = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun c ↦ f (fun _ ↦ c))
      (fun u ↦ by congr 1; funext i; fin_cases i; rfl), Fintype.sum_bool]
    rw [add_comm]
  simp_rw [h1, Fintype.sum_bool, Fin.forall_fin_one, Fin.forall_fin_two]
  cases x 0 <;> simp [Fin.append, Fin.addCases]

/-- Rule `(U)` (`unit-rule.tikz`): `H(1)(0, 1) = Z(0, 1)`. -/
theorem rule_U (S : Type*) [CommSemiring S] :
    (NatZHDiagram.hBox 1 0 1).eval S = (NatZHDiagram.zSpider 0 1).eval S := by
  ext x y
  simp only [NatZHDiagram.eval_hBox, QubitMatrix.hBoxMat_apply, Nat.cast_one,
    NatZHDiagram.eval_zSpider, QubitMatrix.zSpiderMat_apply, Fintype.sum_bool, Fin.forall_fin_one]
  cases x 0 <;> simp

/-- Rule `(A)` (`average-rule.tikz`):
connecting `H(2a)(0, 2)` and `H(2b)(0, 2)` by a `Z`-spider on top and a `NOT`-dot on the bottom
evaluates to `H(2)(0, 0) ⊗ H(a + b)(0, 1)`. -/
theorem rule_A (S : Type*) [CommSemiring S] (a b : S) (x : Fin 1 → Bool) :
    (∑ u : Bool,
      QubitMatrix.hBoxMat S (2 * a) 0 2 ![x 0, u] (fun i ↦ Fin.elim0 i) *
      QubitMatrix.hBoxMat S (2 * b) 0 2 ![x 0, !u] (fun i ↦ Fin.elim0 i)) =
      2 * QubitMatrix.hBoxMat S (a + b) 0 1 x (fun i ↦ Fin.elim0 i) := by
  rw [Fintype.sum_bool]
  simp only [QubitMatrix.hBoxMat_apply, Fin.forall_fin_two, Fin.forall_fin_one,
    IsEmpty.forall_iff, and_true]
  cases x 0 <;> simp <;> ring

/-- Rule `(I)` (`intro-rule.tikz`):
`H(a)(0, 1) ⊗ Z(1, 0) = (H(a)(1, 1) on (x, ¬y)) * (H(a)(1, 1) on (x, y))`. -/
theorem rule_I (S : Type*) [CommSemiring S] (a : S) (x y : Fin 1 → Bool) :
    QubitMatrix.hBoxMat S a 0 1 x (fun i ↦ Fin.elim0 i) *
      QubitMatrix.zSpiderMat S 1 0 (fun i ↦ Fin.elim0 i) y =
      QubitMatrix.hBoxMat S a 1 1 x (fun _ ↦ !y 0) * QubitMatrix.hBoxMat S a 1 1 x y := by
  simp only [QubitMatrix.hBoxMat_apply, QubitMatrix.zSpiderMat_apply, Fin.forall_fin_one,
    IsEmpty.forall_iff, true_and, and_true, Fintype.sum_bool]
  cases x 0 <;> cases y 0 <;> simp

/-- Rule `(O)` (`ortho-rule.tikz`): orthogonality identity for `H(-1)` and `NOT`. -/
theorem rule_O (z x y : Bool) :
    (2 : ℂ) * (∑ u : Bool,
      QubitMatrix.hBoxMat ℂ (-1) 0 3 ![!z, u, x] (fun i ↦ Fin.elim0 i) *
      QubitMatrix.hBoxMat ℂ (-1) 0 3 ![z, u, y] (fun i ↦ Fin.elim0 i)) =
      (∑ u₁ : Bool, QubitMatrix.hBoxMat ℂ (-1) 0 3 ![!z, u₁, x] (fun i ↦ Fin.elim0 i)) *
      (∑ u₂ : Bool, QubitMatrix.hBoxMat ℂ (-1) 0 3 ![z, u₂, y] (fun i ↦ Fin.elim0 i)) := by
  simp only [Fintype.sum_bool, QubitMatrix.hBoxMat_apply, Fin.forall_fin_succ,
    IsEmpty.forall_iff, and_true]
  cases z <;> cases x <;> cases y <;> norm_num

/-! ### Derived Negation Rules (§4.1) and Eq. (6) Tidy-Up Rules (§4.2) -/

/-- Double negation elimination (`double-negation.tikz`, `zh-sat.tex:731`): `NOT ∘ NOT = idWire`. -/
theorem rule_double_negation (S : Type*) [CommSemiring S] :
    (NatZHDiagram.comp NatZHDiagram.notGate NatZHDiagram.notGate).eval S =
      NatZHDiagram.idWire.eval S := by
  ext x y
  simp only [NatZHDiagram.eval_comp, QubitMatrix.comp_apply, NatZHDiagram.eval_notGate,
    QubitMatrix.notMat_apply, NatZHDiagram.eval_idWire, QubitMatrix.idWireMat_apply]
  have h : (∑ z : Fin 1 → Bool,
      (if x 0 = !z 0 then (1 : S) else 0) * (if z 0 = !y 0 then 1 else 0)) =
      ∑ b : Bool, (if x 0 = !b then (1 : S) else 0) * (if b = !y 0 then 1 else 0) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
      (fun z ↦ (if x 0 = !z 0 then (1 : S) else 0) * (if z 0 = !y 0 then 1 else 0))
      (fun b ↦ (if x 0 = !b then (1 : S) else 0) * (if b = !y 0 then 1 else 0))
      (fun _ ↦ rfl)
  rw [h, Fintype.sum_bool]
  cases x 0 <;> cases y 0 <;> simp

/-- NOT-copying rule (`negcopy-rule-short-nodeco.tikz`, `zh-sat.tex:732`):
`Z(1, n) ∘ NOT = NOT^⊗n ∘ Z(1, n)` for all `n ≥ 0`. -/
theorem rule_negcopy (S : Type*) [CommSemiring S] (n : ℕ) :
    (NatZHDiagram.comp (NatZHDiagram.zSpider 1 n) NatZHDiagram.notGate).eval S =
      (NatZHDiagram.comp (NatZHDiagram.notWires n) (NatZHDiagram.zSpider 1 n)).eval S := by
  ext x y
  simp only [NatZHDiagram.eval_comp, QubitMatrix.comp_apply, NatZHDiagram.eval_zSpider,
    QubitMatrix.zSpiderMat_apply, NatZHDiagram.eval_notGate, QubitMatrix.notMat_apply,
    NatZHDiagram.eval_notWires]
  rw [Finset.sum_eq_single (fun _ ↦ !y 0)]
  · rw [Finset.sum_eq_single (fun i ↦ !x i)]
    · have h1 : (if (!y 0) = !y 0 then (1 : S) else 0) = 1 := by simp
      have h2 : (if ∀ i : Fin n, x i = !(!x i) then (1 : S) else 0) = 1 := by simp
      rw [h1, h2, mul_one, one_mul, Fintype.sum_bool, Fintype.sum_bool]
      simp only [Fin.forall_fin_one]
      cases hy : y 0 <;> simp
    · intro z _ hz
      have hne : ¬ ∀ i, x i = !z i := by
        intro h; apply hz; funext i; have := h i; cases z i <;> cases x i <;> simp_all
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    have hne : z 0 ≠ !y 0 := fun h ↦ hz (funext fun i ↦ by fin_cases i; exact h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Eq. (6a) (`basis-copy.tikz`, `zh-sat.tex:813`): `Z(1, n)` copies any basis ket `|a⟩`. -/
theorem rule_basis_copy (S : Type*) [CommSemiring S] (a : Bool) (n : ℕ) (x : Fin n → Bool) :
    QubitMatrix.comp (QubitMatrix.zSpiderMat S 1 n) (QubitMatrix.basisKetMat S a) x
      (fun i ↦ Fin.elim0 i) =
      ∏ i : Fin n, QubitMatrix.basisKetMat S a (fun _ ↦ x i) (fun j ↦ Fin.elim0 j) := by
  simp only [QubitMatrix.comp_apply, QubitMatrix.zSpiderMat_apply, QubitMatrix.basisKetMat_apply]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
    (fun b : Bool ↦
      (∑ c : Bool, if (∀ i, x i = c) ∧ b = c then (1 : S) else 0) *
      (if b = a then 1 else 0))
    (fun _ ↦ by simp [Fin.forall_fin_one])]
  rw [Fintype.sum_bool]
  by_cases hx : ∀ i, x i = a
  · have hprod : (∏ i : Fin n, if x i = a then (1 : S) else 0) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [hx i]
    rw [hprod]
    cases a
    · simp only [Fintype.sum_bool, hx]; simp
    · simp only [Fintype.sum_bool, hx]; simp
  · obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ a := by simpa using hx
    have hprod : (∏ i : Fin n, if x i = a then (1 : S) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod]
    cases a
    · simp only [Fintype.sum_bool, hx]; simp
    · simp only [Fintype.sum_bool, hx]; simp

/-- Eq. (6b) (`hbox-basis-0.tikz`, `zh-sat.tex:815`): plugging `|0⟩` into an `H(α)`-box turns it
into disconnected unary white dots (all-`1`s tensor). -/
theorem rule_hbox_basis_zero (S : Type*) [CommSemiring S] (α : S) (n : ℕ) (x : Fin n → Bool) :
    QubitMatrix.comp (QubitMatrix.hBoxMat S α 1 n) (QubitMatrix.basisKetMat S false) x
      (fun i ↦ Fin.elim0 i) = 1 := by
  simp only [QubitMatrix.comp_apply, QubitMatrix.hBoxMat_apply, QubitMatrix.basisKetMat_apply]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
    (fun b : Bool ↦
      (if (∀ i, x i = true) ∧ b = true then α else 1) * (if b = false then 1 else 0))
    (fun _ ↦ by simp [Fin.forall_fin_one]), Fintype.sum_bool]
  simp

/-- Eq. (6c) (`hbox-basis-1.tikz`, `zh-sat.tex:817`): plugging `|1⟩` into an `(1, n)` `H(α)`-box
reduces it to a `(0, n)` `H(α)`-box. -/
theorem rule_hbox_basis_one (S : Type*) [CommSemiring S] (α : S) (n : ℕ) (x : Fin n → Bool) :
    QubitMatrix.comp (QubitMatrix.hBoxMat S α 1 n) (QubitMatrix.basisKetMat S true) x
      (fun i ↦ Fin.elim0 i) =
      QubitMatrix.hBoxMat S α 0 n x (fun i ↦ Fin.elim0 i) := by
  simp only [QubitMatrix.comp_apply, QubitMatrix.hBoxMat_apply, QubitMatrix.basisKetMat_apply]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
    (fun b : Bool ↦
      (if (∀ i, x i = true) ∧ b = true then α else 1) * (if b = true then 1 else 0))
    (fun _ ↦ by simp [Fin.forall_fin_one]), Fintype.sum_bool]
  simp

/-- Eq. (6d) (`hbox-zero-basis.tikz`, `zh-sat.tex:819`): a 1-legged `H(0)`-box is the ket `|0⟩`. -/
theorem rule_hbox_zero_basis (S : Type*) [CommSemiring S] :
    (NatZHDiagram.hBox 0 0 1).eval S = QubitMatrix.basisKetMat S false := by
  ext x y
  simp only [NatZHDiagram.eval_hBox, QubitMatrix.hBoxMat_apply, Nat.cast_zero,
    QubitMatrix.basisKetMat_apply, Fin.forall_fin_one, IsEmpty.forall_iff, and_true]
  cases x 0 <;> simp

/-- Closed-diagram scalar normal form (§2.3, line 511): any closed `ZHDiagram ℂ 0 0` has the
same semantics as a single arity-0 H-box carrying its scalar value. -/
theorem closed_zhDiagram_eq_scalar (d : ZHDiagram ℂ 0 0) :
    d.eval = (ZHDiagram.hBox (d.eval (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)) 0 0).eval := by
  ext x y
  have hx : x = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
  have hy : y = fun j ↦ Fin.elim0 j := funext fun j ↦ Fin.elim0 j
  subst hx; subst hy
  simp

end Papers.arxiv_2004_06455
