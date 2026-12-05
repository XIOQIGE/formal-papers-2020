module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Sum, "A note on the action of the
   primitive Milnor operations on the Dickson invariants", arXiv:2001.02138 (v5),
   https://arxiv.org/abs/2001.02138. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Sum.Order
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Data.Finset.Max
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Polynomial Grading, Milnor Multi-Indices, and Milnor's Dual Hopf Coalgebra $\mathcal{A}(p)_*$

This module establishes the foundational grading and dual Hopf coalgebra infrastructure for the
mod-$p$ Steenrod algebra $\mathcal{A}(p)$ for an arbitrary prime $p$ under standard Lean axioms:
1. Polynomial variable grading (`polyVarDeg p`: $1$ for $p = 2$, $2$ for $p \neq 2$) and
   finitely supported Milnor multi-index sequences (`MilnorSeq`, `milnorSeqOfList`, `deltaSeq`,
   `milnorSeqDeg`).
2. A concrete exterior algebra carrier `ExtAlg R α` over a commutative ring $R$ and linearly ordered
   generator set $\alpha$, with its universal anticommutative lift `ExtAlg.liftRingHom`, generator
   extensionality `ExtAlg.ringHom_ext`, and augmentation `ExtAlg.augRingHom`.
3. Milnor's dual Hopf coalgebra
   $\mathcal{A}(p)_* = \Lambda(\tau_0, \tau_1, \dots) \otimes \mathbb{F}_p[\xi_1, \xi_2, \dots]$
   (`DualSteenrodCoalg p`), Milnor's coproduct $\psi$ (`milnorCoprod p`) and counit $\varepsilon$
   (`milnorCounit p`), and complete proofs of coassociativity (`milnorCoprod_coassoc`) and left and
   right counitality (`milnorCoprod_counit_left`, `milnorCoprod_counit_right`).

## Main declarations

* `Papers.arxiv_2001_02138.polyVarDeg`, `Papers.arxiv_2001_02138.MilnorSeq`,
  `Papers.arxiv_2001_02138.milnorSeqOfList`, `Papers.arxiv_2001_02138.deltaSeq`,
  `Papers.arxiv_2001_02138.milnorSeqDeg`: polynomial variable degree ($\dim x_j = 1$ for $p = 2$,
  $\dim x_j = 2$ for $p \neq 2$) and Milnor multi-index sequences.
* `Papers.arxiv_2001_02138.ExtAlg`, `Papers.arxiv_2001_02138.ExtAlg.liftRingHom`,
  `Papers.arxiv_2001_02138.ExtAlg.ringHom_ext`, `Papers.arxiv_2001_02138.ExtAlg.augRingHom`:
  exterior algebra over a commutative ring and linearly ordered generator set.
* `Papers.arxiv_2001_02138.DualSteenrodCoalg`, `Papers.arxiv_2001_02138.DualSteenrodTensor2`,
  `Papers.arxiv_2001_02138.DualSteenrodTensor3`, `Papers.arxiv_2001_02138.xiPoly`,
  `Papers.arxiv_2001_02138.tauCoalg`, `Papers.arxiv_2001_02138.milnorCoprodPoly`,
  `Papers.arxiv_2001_02138.milnorCoprod`, `Papers.arxiv_2001_02138.milnorCounit`,
  `Papers.arxiv_2001_02138.milnorCoprod_coassoc`,
  `Papers.arxiv_2001_02138.milnorCoprod_counit_left`,
  `Papers.arxiv_2001_02138.milnorCoprod_counit_right`: Milnor's dual Hopf coalgebra
  $\mathcal{A}(p)_*$ and coassociativity/counitality of $\psi$.

## Source correspondence

* `main.tex` (`arXiv:2001.02138v5`), Section 1 (lines 46–51):
  polynomial grading ($\dim x_j = 1$ for $p = 2$ and $\dim x_j = 2$ for $p > 2$), Milnor
  multi-indices, and the dual coalgebra structure underlying the mod-$p$ Steenrod algebra
  $\mathcal{A}(p)$.
-/

@[expose] public section

namespace Papers.arxiv_2001_02138

/-! ### 1. Polynomial Grading and Milnor Multi-Indices -/

/-- Topological degree assigned to each polynomial generator $x_j \in P_n$: $1$ when $p = 2$ and
$2$ when $p \neq 2$. -/
def polyVarDeg (p : ℕ) : ℕ := if p = 2 then 1 else 2

/-- Explicit unfolding of `polyVarDeg`. -/
theorem polyVarDeg_def (p : ℕ) : polyVarDeg p = if p = 2 then 1 else 2 := by rfl

@[simp, grind =] theorem polyVarDeg_two : polyVarDeg 2 = 1 := by rfl

@[simp, grind =]
theorem polyVarDeg_of_ne_two {p : ℕ} (hp : p ≠ 2) : polyVarDeg p = 2 := by
  rw [polyVarDeg_def, ite_eq_right hp]

theorem polyVarDeg_pos (p : ℕ) : 0 < polyVarDeg p := by rw [polyVarDeg_def]; split_ifs <;> omega

theorem polyVarDeg_ne_zero (p : ℕ) : polyVarDeg p ≠ 0 := (polyVarDeg_pos p).ne'

/-- Each coordinate variable $X_j \in \mathbb{F}_p[X_0, \dots, X_{n-1}]$ is weighted homogeneous of
degree `polyVarDeg p`. -/
theorem isWeightedHomogeneous_polyVarDeg_X (p n : ℕ) (j : Fin n) :
    MvPolynomial.IsWeightedHomogeneous (fun _ : Fin n ↦ polyVarDeg p)
      (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) (polyVarDeg p) :=
  MvPolynomial.isWeightedHomogeneous_X (ZMod p) (fun _ : Fin n ↦ polyVarDeg p) j

/-- Finite sequences $R = (r_1, r_2, \dots)$ of non-negative integers indexed by $\mathbb{N}_+$. -/
abbrev MilnorSeq : Type := ℕ+ →₀ ℕ

/-- Finite-tuple constructor mapping $[r_1, \dots, r_m]$ to the finitely supported Milnor sequence
with entry $r_k$ at positive index $k$. -/
noncomputable def milnorSeqOfList (L : List ℕ) : MilnorSeq :=
  ∑ idx ∈ Finset.range L.length,
    Finsupp.single (α := ℕ+) ⟨idx + 1, Nat.succ_pos idx⟩ (L.getD idx 0)

/-- Explicit unfolding of `milnorSeqOfList`. -/
theorem milnorSeqOfList_def (L : List ℕ) :
    milnorSeqOfList L =
      ∑ idx ∈ Finset.range L.length,
        Finsupp.single (α := ℕ+) ⟨idx + 1, Nat.succ_pos idx⟩ (L.getD idx 0) := by rfl

@[simp, grind =]
theorem milnorSeqOfList_apply (L : List ℕ) (m : ℕ+) :
    milnorSeqOfList L m = L.getD ((m : ℕ) - 1) 0 := by
  rw [milnorSeqOfList_def]
  change (Finsupp.lapply (α := ℕ+) (M := ℕ) (R := ℕ) m) _ = _
  rw [map_sum]
  have hm_pos : 0 < (m : ℕ) := m.2
  by_cases hlt : (m : ℕ) - 1 < L.length
  · rw [Finset.sum_eq_single ((m : ℕ) - 1)]
    · have hm : (⟨(m : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = m :=
        Subtype.ext (Nat.sub_add_cancel hm_pos)
      simp [hm]
    · intro idx _ hne
      rw [Finsupp.lapply_apply]
      exact Finsupp.single_eq_of_ne' fun heq ↦
        hne (by have h := congrArg (fun x : ℕ+ ↦ (x : ℕ)) heq; dsimp at h; omega)
    · exact fun h ↦ False.elim (h (Finset.mem_range.mpr hlt))
  · rw [Finset.sum_eq_zero]
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by omega), Option.getD_none]
    · intro idx hidx
      rw [Finset.mem_range] at hidx
      rw [Finsupp.lapply_apply]
      exact Finsupp.single_eq_of_ne' fun heq ↦ by
        have h := congrArg (fun x : ℕ+ ↦ (x : ℕ)) heq; dsimp at h; omega

/-- The $i$-th primitive Milnor sequence $\Delta_i = (0, \dots, 0, 1)$ with $1$ in position $i$ for
$i \ge 1$ (and $0$ for $i = 0$). -/
noncomputable def deltaSeq (i : ℕ) : MilnorSeq :=
  if hi : 0 < i then Finsupp.single (⟨i, hi⟩ : ℕ+) 1 else 0

/-- Explicit unfolding of `deltaSeq`. -/
theorem deltaSeq_def (i : ℕ) :
    deltaSeq i = if hi : 0 < i then Finsupp.single (⟨i, hi⟩ : ℕ+) 1 else 0 := by rfl

@[simp, grind =] theorem deltaSeq_zero : deltaSeq 0 = 0 := by rfl

theorem deltaSeq_of_pos {i : ℕ} (hi : 0 < i) :
    deltaSeq i = Finsupp.single (⟨i, hi⟩ : ℕ+) 1 := by rw [deltaSeq_def, dite_eq_left hi]

@[simp, grind =] theorem deltaSeq_one : deltaSeq 1 = Finsupp.single 1 1 := by rfl

@[simp, grind =]
theorem milnorSeqOfList_nil : milnorSeqOfList [] = 0 := by ext; simp

@[simp, grind =]
theorem milnorSeqOfList_singleton (k : ℕ) : milnorSeqOfList [k] = Finsupp.single 1 k := by
  ext m
  rw [milnorSeqOfList_apply]
  by_cases hm : m = 1
  · subst hm; simp
  · have hm2 : 2 ≤ (m : ℕ) := by
      have hp : 0 < (m : ℕ) := m.2
      have hne : (m : ℕ) ≠ 1 := fun h ↦ hm (Subtype.ext h)
      omega
    rw [Finsupp.single_eq_of_ne' (Ne.symm hm)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]

@[simp, grind =]
theorem milnorSeqOfList_replicate_append_singleton (k : ℕ) :
    milnorSeqOfList (List.replicate k 0 ++ [1]) = deltaSeq (k + 1) := by
  ext m
  rw [milnorSeqOfList_apply, deltaSeq_of_pos (Nat.succ_pos k)]
  let idx : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  change _ = (Finsupp.single idx 1) m
  have hm_pos : 0 < (m : ℕ) := m.2
  by_cases hm : (m : ℕ) = k + 1
  · have hidx : idx = m := Subtype.ext hm.symm
    rw [hidx, Finsupp.single_eq_same]
    simp [hm, List.getD_eq_getElem?_getD]
  · have hidx : idx ≠ m := fun h ↦ hm (congrArg Subtype.val h).symm
    rw [Finsupp.single_eq_of_ne' hidx]
    simp only [List.getD_eq_getElem?_getD]
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have hlt' : (m : ℕ) - 1 < k := by omega
      rw [List.getElem?_append_left (by simp [hlt']), List.getElem?_replicate,
        ite_eq_left hlt', Option.getD_some]
    · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]

/-- For $1 \le i$, the finite tuple $(0, \dots, 0, 1)$ of length $i$ represents `deltaSeq i`. -/
theorem milnorSeqOfList_eq_deltaSeq {i : ℕ} (hi : 1 ≤ i) :
    milnorSeqOfList (List.replicate (i - 1) 0 ++ [1]) = deltaSeq i := by
  rw [milnorSeqOfList_replicate_append_singleton, Nat.sub_add_cancel hi]

/-- Topological degree $\sum_{i \ge 1} r_i \cdot \mathrm{polyVarDeg}(p) \cdot (p^i - 1)$ of a
Milnor multi-index $R$. -/
def milnorSeqDeg (p : ℕ) (R : MilnorSeq) : ℕ :=
  R.sum fun i r ↦ r * (polyVarDeg p * (p ^ (i : ℕ) - 1))

/-- Explicit unfolding of `milnorSeqDeg`. -/
theorem milnorSeqDeg_def (p : ℕ) (R : MilnorSeq) :
    milnorSeqDeg p R = R.sum fun i r ↦ r * (polyVarDeg p * (p ^ (i : ℕ) - 1)) := by rfl

theorem milnorSeqDeg_eq_weight (p : ℕ) (R : MilnorSeq) :
    milnorSeqDeg p R = Finsupp.weight (fun i : ℕ+ ↦ polyVarDeg p * (p ^ (i : ℕ) - 1)) R := by rfl

@[simp, grind =]
theorem milnorSeqDeg_zero (p : ℕ) : milnorSeqDeg p 0 = 0 := by simp [milnorSeqDeg_eq_weight]

theorem milnorSeqDeg_add (p : ℕ) (R₁ R₂ : MilnorSeq) :
    milnorSeqDeg p (R₁ + R₂) = milnorSeqDeg p R₁ + milnorSeqDeg p R₂ :=
  map_add (Finsupp.weight _) R₁ R₂

@[simp, grind =]
theorem milnorSeqDeg_single (p : ℕ) (i : ℕ+) (r : ℕ) :
    milnorSeqDeg p (Finsupp.single i r) = r * (polyVarDeg p * (p ^ (i : ℕ) - 1)) := by
  rw [milnorSeqDeg_eq_weight, Finsupp.weight_single, smul_eq_mul]

/-! ### 2. Exterior Algebra over a Linearly Ordered Generator Set -/

/-- Exterior algebra $\Lambda_R(\alpha)$ over a commutative ring $R$ and generator set $\alpha$,
modeled as a one-field wrapper around finitely supported functions `Finset α →₀ R`. -/
@[ext]
structure ExtAlg (R α : Type*) [CommRing R] where
  /-- Underlying `Finsupp` coordinates on finite subsets of $\alpha$. -/
  coeff : Finset α →₀ R

namespace ExtAlg
section Structure
variable {R : Type*} [CommRing R] {α : Type*}

/-- Equivalence between `ExtAlg R α` and `Finset α →₀ R`. -/
def coeffEquiv : ExtAlg R α ≃ (Finset α →₀ R) where
  toFun := coeff
  invFun := mk
  left_inv := by intro _; rfl
  right_inv := by intro _; rfl

noncomputable instance instAddCommGroup : AddCommGroup (ExtAlg R α) := coeffEquiv.addCommGroup

/-- Additive equivalence between `ExtAlg R α` and `Finset α →₀ R`. -/
noncomputable def coeffAddEquiv : ExtAlg R α ≃+ (Finset α →₀ R) := coeffEquiv.addEquiv

noncomputable instance instModule : Module R (ExtAlg R α) := coeffAddEquiv.module R

@[simp] theorem coeff_zero : (0 : ExtAlg R α).coeff = 0 := rfl
@[simp] theorem mk_zero : (mk 0 : ExtAlg R α) = 0 := rfl
@[simp] theorem coeff_add (x y : ExtAlg R α) : (x + y).coeff = x.coeff + y.coeff := rfl
@[simp] theorem mk_add (x y : Finset α →₀ R) : mk (x + y) = mk x + mk y := rfl
@[simp] theorem coeff_smul (r : R) (x : ExtAlg R α) : (r • x).coeff = r • x.coeff := rfl
@[simp] theorem mk_smul (r : R) (x : Finset α →₀ R) : mk (r • x) = r • mk x := rfl

@[simp]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → ExtAlg R α) :
    (∑ i ∈ s, f i).coeff = ∑ i ∈ s, (f i).coeff :=
  map_sum coeffAddEquiv f s

/-- Single basis term $r \cdot e_S \in \Lambda_R(\alpha)$. -/
noncomputable def single (S : Finset α) (r : R) : ExtAlg R α := ⟨Finsupp.single S r⟩

@[simp] theorem coeff_single (S : Finset α) (r : R) : (single S r).coeff = Finsupp.single S r := rfl
@[simp] theorem single_zero (S : Finset α) : (single S (0 : R) : ExtAlg R α) = 0 := by ext; simp
@[simp] theorem single_add (S : Finset α) (r s : R) :
    single S (r + s) = single S r + single S s := by ext; simp [Finsupp.single_add]
@[simp] theorem smul_single (c : R) (S : Finset α) (r : R) :
    c • single S r = single S (c * r) := by ext; simp

variable (R) in
/-- Basis element $e_S \in \Lambda_R(\alpha)$ indexed by $S : \mathrm{Finset}\,\alpha$. -/
noncomputable def basis (S : Finset α) : ExtAlg R α :=
  single S 1

variable (R) in
/-- Degree-$1$ exterior generator $e_{\{a\}} \in \Lambda_R(\alpha)$ for $a : \alpha$. -/
noncomputable def gen (a : α) : ExtAlg R α :=
  single {a} 1

theorem gen_def (a : α) : gen R a = single {a} 1 := rfl

private def invCount [LinearOrder α] (S T : Finset α) : ℕ :=
  ((S ×ˢ T).filter fun x ↦ x.2 < x.1).card

private lemma invCount_empty_left [LinearOrder α] (T : Finset α) : invCount ∅ T = 0 := by
  simp [invCount]

private lemma invCount_empty_right [LinearOrder α] (S : Finset α) : invCount S ∅ = 0 := by
  simp [invCount]

private lemma invCount_union_left [LinearOrder α] {S T : Finset α} (h : Disjoint S T)
    (U : Finset α) : invCount (S ∪ T) U = invCount S U + invCount T U := by
  unfold invCount
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.disjoint_product.mpr (Or.inl h))

private lemma invCount_union_right [LinearOrder α] (S : Finset α) {T U : Finset α}
    (h : Disjoint T U) : invCount S (T ∪ U) = invCount S T + invCount S U := by
  unfold invCount
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.disjoint_product.mpr (Or.inr h))

private noncomputable def mulBasis [LinearOrder α] (S T : Finset α) : ExtAlg R α :=
  if Disjoint S T then single (S ∪ T) ((-1 : R) ^ invCount S T) else 0

private noncomputable def coeffLinearMap : ExtAlg R α →ₗ[R] (Finset α →₀ R) :=
  (coeffAddEquiv.linearEquiv R).toLinearMap

private noncomputable def mulLinear [LinearOrder α] :
    ExtAlg R α →ₗ[R] ExtAlg R α →ₗ[R] ExtAlg R α :=
  (Finsupp.lsum R (R := R) (M := R) (N := ExtAlg R α →ₗ[R] ExtAlg R α) fun S ↦
    (LinearMap.ringLmapEquivSelf R R (ExtAlg R α →ₗ[R] ExtAlg R α)).symm
      ((Finsupp.lsum R (R := R) (M := R) (N := ExtAlg R α) fun T ↦
        (LinearMap.ringLmapEquivSelf R R (ExtAlg R α)).symm (mulBasis S T)).comp
        coeffLinearMap)).comp
    coeffLinearMap

private lemma mulLinear_single_single [LinearOrder α] (S T : Finset α) (r s : R) :
    mulLinear (single S r) (single T s) = (r * s) • mulBasis S T := by
  change (Finsupp.lsum R (R := R) (M := R) (N := ExtAlg R α →ₗ[R] ExtAlg R α) _
    (Finsupp.single S r)) (single T s) = _
  rw [Finsupp.lsum_single, LinearMap.ringLmapEquivSelf_symm_apply]
  simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  change r • (Finsupp.lsum R (R := R) (M := R) (N := ExtAlg R α) _ (Finsupp.single T s)) = _
  rw [Finsupp.lsum_single]
  simp [smul_smul]

private lemma mul_raw_eq_linear [LinearOrder α] (x y : ExtAlg R α) :
    (x.coeff.sum fun S r ↦ y.coeff.sum fun T s ↦
      if Disjoint S T then
        single (S ∪ T) ((-1 : R) ^ ((S ×ˢ T).filter fun p ↦ p.2 < p.1).card * (r * s))
      else (0 : ExtAlg R α)) = mulLinear x y := by
  rcases x with ⟨xc⟩; rcases y with ⟨yc⟩
  induction xc using Finsupp.induction_linear with
  | zero => simp [Finsupp.sum_zero_index, show mk 0 = 0 from rfl]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun S r₁ r₂ ↦ by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun T s ↦ by
          split_ifs
          · rw [add_mul, mul_add, single_add]
          · simp),
      ih₁, ih₂, mk_add, map_add, LinearMap.add_apply]
  | single S r =>
    have h0 : ∀ z : Finset α →₀ R, (z.sum fun T s ↦
        if Disjoint S T then
          single (S ∪ T) ((-1 : R) ^ ((S ×ˢ T).filter fun p ↦ p.2 < p.1).card * ((0 : R) * s))
        else (0 : ExtAlg R α)) = 0 := fun z ↦ by
      rw [Finsupp.sum]
      exact Finset.sum_eq_zero fun T _ ↦ by split_ifs <;> simp
    rw [Finsupp.sum_single_index (h0 yc)]
    induction yc using Finsupp.induction_linear with
    | zero => simp [Finsupp.sum_zero_index, show mk 0 = 0 from rfl]
    | add y₁ y₂ ihy₁ ihy₂ =>
      rw [Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp)
        (fun T s₁ s₂ ↦ by
          split_ifs
          · rw [mul_add, mul_add, single_add]
          · simp),
        ihy₁, ihy₂, mk_add, map_add]
    | single T s =>
      rw [Finsupp.sum_single_index (by split_ifs <;> simp)]
      change _ = mulLinear (single S r) (single T s)
      rw [mulLinear_single_single]
      unfold mulBasis invCount
      split_ifs
      · rw [smul_single, mul_comm (r * s)]
      · simp

private lemma mulLinear_assoc [LinearOrder α] (x y z : ExtAlg R α) :
    mulLinear (mulLinear x y) z = mulLinear x (mulLinear y z) := by
  rcases x with ⟨xc⟩; rcases y with ⟨yc⟩; rcases z with ⟨zc⟩
  induction xc using Finsupp.induction_linear with
  | zero => simp [show mk 0 = 0 from rfl]
  | add x₁ x₂ ih₁ ih₂ => simp [mk_add, map_add, ih₁, ih₂]
  | single S r =>
    induction yc using Finsupp.induction_linear with
    | zero => simp [show mk 0 = 0 from rfl]
    | add y₁ y₂ ih₁ ih₂ => simp [mk_add, map_add, ih₁, ih₂]
    | single T s =>
      induction zc using Finsupp.induction_linear with
      | zero => simp [show mk 0 = 0 from rfl]
      | add z₁ z₂ ih₁ ih₂ => simp [mk_add, map_add, ih₁, ih₂]
      | single U t =>
        change mulLinear (mulLinear (single S r) (single T s)) (single U t) =
          mulLinear (single S r) (mulLinear (single T s) (single U t))
        rw [mulLinear_single_single, mulLinear_single_single, map_smul, LinearMap.smul_apply,
          map_smul]
        unfold mulBasis
        by_cases hST : Disjoint S T
        · rw [ite_eq_left hST]
          by_cases hTU : Disjoint T U
          · rw [ite_eq_left hTU, mulLinear_single_single, mulLinear_single_single]
            unfold mulBasis
            by_cases hSU : Disjoint S U
            · have hSTU : Disjoint (S ∪ T) U := Finset.disjoint_union_left.mpr ⟨hSU, hTU⟩
              have hS_TU : Disjoint S (T ∪ U) := Finset.disjoint_union_right.mpr ⟨hST, hSU⟩
              rw [ite_eq_left hSTU, ite_eq_left hS_TU, Finset.union_assoc,
                smul_smul, smul_smul, smul_single, smul_single]
              congr 1
              have hpow : (-1 : R) ^ invCount S T * (-1 : R) ^ invCount (S ∪ T) U =
                  (-1 : R) ^ invCount T U * (-1 : R) ^ invCount S (T ∪ U) := by
                rw [← pow_add, ← pow_add, invCount_union_left hST U, invCount_union_right S hTU]
                ac_rfl
              calc r * s * ((-1 : R) ^ invCount S T * t) * (-1 : R) ^ invCount (S ∪ T) U
                  = r * s * t * ((-1 : R) ^ invCount S T * (-1 : R) ^ invCount (S ∪ T) U) := by ring
                _ = r * s * t * ((-1 : R) ^ invCount T U * (-1 : R) ^ invCount S (T ∪ U)) := by
                  rw [hpow]
                _ = s * t * (r * (-1 : R) ^ invCount T U) * (-1 : R) ^ invCount S (T ∪ U) := by ring
            · rw [ite_eq_right (fun h ↦ hSU (Finset.disjoint_union_left.mp h).1),
                ite_eq_right (fun h ↦ hSU (Finset.disjoint_union_right.mp h).2)]; simp
          · rw [ite_eq_right hTU, map_zero, smul_zero, mulLinear_single_single]
            unfold mulBasis
            rw [ite_eq_right (fun h ↦ hTU (Finset.disjoint_union_left.mp h).2)]; simp
        · rw [ite_eq_right hST, map_zero, LinearMap.zero_apply, smul_zero]
          by_cases hTU : Disjoint T U
          · rw [ite_eq_left hTU, mulLinear_single_single]
            unfold mulBasis
            rw [ite_eq_right (fun h ↦ hST (Finset.disjoint_union_right.mp h).1)]; simp
          · rw [ite_eq_right hTU, map_zero, smul_zero]

private lemma mulLinear_one_left [LinearOrder α] (x : ExtAlg R α) :
    mulLinear (single ∅ 1) x = x := by
  rcases x with ⟨xc⟩
  induction xc using Finsupp.induction_linear with
  | zero => simp [show mk 0 = 0 from rfl]
  | add u v ihu ihv => simp [mk_add, map_add, ihu, ihv]
  | single S r =>
    change mulLinear (single ∅ 1) (single S r) = single S r
    rw [mulLinear_single_single, one_mul]
    simp [mulBasis, invCount_empty_left]

private lemma mulLinear_one_right [LinearOrder α] (x : ExtAlg R α) :
    mulLinear x (single ∅ 1) = x := by
  rcases x with ⟨xc⟩
  induction xc using Finsupp.induction_linear with
  | zero => simp [show mk 0 = 0 from rfl]
  | add u v ihu ihv => simp [mk_add, map_add, ihu, ihv]
  | single S r =>
    change mulLinear (single S r) (single ∅ 1) = single S r
    rw [mulLinear_single_single, mul_one]
    simp [mulBasis, invCount_empty_right]

noncomputable instance instOne : One (ExtAlg R α) := ⟨single ∅ 1⟩

noncomputable instance instMul [LinearOrder α] : Mul (ExtAlg R α) where
  mul x y := x.coeff.sum fun S r ↦ y.coeff.sum fun T s ↦
    if Disjoint S T then
      single (S ∪ T) ((-1 : R) ^ ((S ×ˢ T).filter fun p ↦ p.2 < p.1).card * (r * s))
    else 0

private lemma mul_eq_mulLinear [LinearOrder α] (x y : ExtAlg R α) : x * y = mulLinear x y :=
  mul_raw_eq_linear x y

@[simp] theorem coeff_one : (1 : ExtAlg R α).coeff = Finsupp.single ∅ 1 := rfl

noncomputable instance instNatCast : NatCast (ExtAlg R α) :=
  ⟨fun n ↦ single ∅ (n : R)⟩

noncomputable instance instIntCast : IntCast (ExtAlg R α) :=
  ⟨fun z ↦ single ∅ (z : R)⟩

/-- Associative ring structure on $\Lambda_R(\alpha)$. -/
noncomputable instance instRing [LinearOrder α] : Ring (ExtAlg R α) :=
  { instAddCommGroup, instOne, instMul, instNatCast, instIntCast with
    one_mul := by intro x; rw [mul_eq_mulLinear]; exact mulLinear_one_left x
    mul_one := by intro x; rw [mul_eq_mulLinear]; exact mulLinear_one_right x
    mul_assoc := by intro x y z; simp only [mul_eq_mulLinear]; exact mulLinear_assoc x y z
    zero_mul := by intro y; rw [mul_eq_mulLinear]; simp
    mul_zero := by intro x; rw [mul_eq_mulLinear]; simp
    left_distrib := by intro x y z; simp only [mul_eq_mulLinear, map_add]
    right_distrib := by intro x y z; simp only [mul_eq_mulLinear, map_add, LinearMap.add_apply]
    natCast_zero := by change single ∅ ((0 : ℕ) : R) = 0; simp
    natCast_succ := by
      intro n; change single ∅ (((n + 1 : ℕ) : R)) = single ∅ (n : R) + single ∅ 1
      rw [Nat.cast_succ, single_add]
    intCast_ofNat := by
      intro n; change single ∅ (((n : ℕ) : ℤ) : R) = single ∅ (n : R)
      rw [Int.cast_natCast]
    intCast_negSucc := by
      intro n; ext S
      change (Finsupp.single ∅ ((Int.negSucc n : ℤ) : R)) S =
        -(Finsupp.single ∅ (((n + 1 : ℕ) : R))) S
      rw [Int.cast_negSucc, Finsupp.single_neg, Finsupp.coe_neg, Pi.neg_apply] }

/-- $R$-algebra structure on $\Lambda_R(\alpha)$. -/
noncomputable instance instAlgebra [LinearOrder α] : Algebra R (ExtAlg R α) :=
  Algebra.ofModule'
    (by
      intro r x
      rw [mul_eq_mulLinear, map_smul, LinearMap.smul_apply]
      exact congrArg (r • ·) (mulLinear_one_left x))
    (by
      intro r x
      rw [mul_eq_mulLinear, map_smul]
      exact congrArg (r • ·) (mulLinear_one_right x))

theorem algebraMap_apply [LinearOrder α] (r : R) :
    algebraMap R (ExtAlg R α) r = single ∅ r := by
  rw [Algebra.algebraMap_eq_smul_one]; change r • single ∅ 1 = single ∅ r; simp

theorem gen_mul_self [LinearOrder α] (a : α) : gen R a * gen R a = 0 := by
  rw [mul_eq_mulLinear]; unfold gen; rw [mulLinear_single_single]; simp [mulBasis]

private lemma gen_anticomm_lt [LinearOrder α] {a b : α} (hab : a < b) :
    gen R a * gen R b + gen R b * gen R a = 0 := by
  rw [mul_eq_mulLinear, mul_eq_mulLinear]; unfold gen
  rw [mulLinear_single_single, mulLinear_single_single, one_mul, one_smul, one_smul]
  have hdisj : Disjoint ({a} : Finset α) {b} := by simp [hab.ne]
  have hinv1 : invCount ({a} : Finset α) {b} = 0 := by
    unfold invCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx; rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_singleton] at hx
    exact (hx.1 ▸ hx.2 ▸ hab).not_gt
  have hinv2 : invCount ({b} : Finset α) {a} = 1 := by
    unfold invCount
    have hflt : (({b} : Finset α) ×ˢ {a}).filter (fun x ↦ x.2 < x.1) = {(b, a)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1 ▸ h.2 ▸ hab⟩⟩
    rw [hflt, Finset.card_singleton]
  unfold mulBasis
  rw [ite_eq_left hdisj, ite_eq_left hdisj.symm, hinv1, hinv2, pow_zero, pow_one,
    Finset.union_comm {b} {a}, ← single_add, add_neg_cancel, single_zero]

theorem gen_anticomm [LinearOrder α] (a b : α) : gen R a * gen R b + gen R b * gen R a = 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact gen_anticomm_lt hab
  · rw [gen_mul_self, add_zero]
  · rw [add_comm]; exact gen_anticomm_lt hba

variable (R α) in
/-- The $R$-submodule of $\Lambda_R(\alpha)$ spanned by the degree-$1$ generators `gen R a`. -/
noncomputable def oddSubmodule [LinearOrder α] : Submodule R (ExtAlg R α) :=
  Submodule.span R (Set.range (gen R (α := α)))

theorem mem_oddSubmodule_gen [LinearOrder α] (a : α) : gen R a ∈ oddSubmodule R α :=
  Submodule.subset_span ⟨a, rfl⟩

theorem odd_anticomm [LinearOrder α] {x y : ExtAlg R α}
    (hx : x ∈ oddSubmodule R α) (hy : y ∈ oddSubmodule R α) : x * y + y * x = 0 := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨a, rfl⟩
    induction hy using Submodule.span_induction with
    | mem v hv => rcases hv with ⟨b, rfl⟩; exact gen_anticomm a b
    | zero => simp
    | add v₁ v₂ _ _ ih₁ ih₂ =>
      have hl : gen R a * (v₁ + v₂) + (v₁ + v₂) * gen R a =
          (gen R a * v₁ + v₁ * gen R a) + (gen R a * v₂ + v₂ * gen R a) := by
        simp only [mul_add, add_mul]; abel
      rw [hl, ih₁, ih₂, add_zero]
    | smul c v _ ih => rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ih, smul_zero]
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    have hl : (u₁ + u₂) * y + y * (u₁ + u₂) = (u₁ * y + y * u₁) + (u₂ * y + y * u₂) := by
      simp only [mul_add, add_mul]; abel
    rw [hl, ih₁, ih₂, add_zero]
  | smul c u _ ih => rw [smul_mul_assoc, mul_smul_comm, ← smul_add, ih, smul_zero]

theorem odd_mul_self [LinearOrder α] {x : ExtAlg R α} (hx : x ∈ oddSubmodule R α) :
    x * x = 0 := by
  induction hx using Submodule.span_induction with
  | mem u hu => rcases hu with ⟨a, rfl⟩; exact gen_mul_self a
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
    have hl : (u₁ + u₂) * (u₁ + u₂) = u₁ * u₁ + (u₁ * u₂ + u₂ * u₁) + u₂ * u₂ := by
      simp only [mul_add, add_mul]; abel
    rw [hl, ih₁, odd_anticomm hu₁ hu₂, ih₂, add_zero, add_zero]
  | smul c u _ ih => rw [smul_mul_assoc, mul_smul_comm, ih, smul_zero, smul_zero]

/-- Ordered product $\prod_{a \in E} f(a)$ in ascending order of `E : Finset α`. -/
noncomputable def prodSort {A : Type*} [Ring A] [LinearOrder α] (f : α → A)
    (E : Finset α) : A :=
  ((E.sort (· ≤ ·)).map f).prod

theorem prodSort_empty {A : Type*} [Ring A] [LinearOrder α] (f : α → A) :
    prodSort f ∅ = 1 := by simp [prodSort]

theorem prodSort_insert_of_lt {A : Type*} [Ring A] [LinearOrder α] (f : α → A) {a : α}
    {E : Finset α} (ha : ∀ b ∈ E, a < b) :
    prodSort f (insert a E) = f a * prodSort f E := by
  unfold prodSort
  rw [Finset.sort_insert (· ≤ ·) (fun b hb ↦ (ha b hb).le) (fun h ↦ (ha a h).false),
    List.map_cons, List.prod_cons]

private lemma mul_prodSort_singleton {A : Type*} [Ring A] [LinearOrder α] (f : α → A)
    (hf_sq : ∀ a, f a * f a = 0) (hf_anti : ∀ a b, f a * f b + f b * f a = 0)
    (a : α) (F : Finset α) :
    f a * prodSort f F =
      if a ∈ F then 0 else (-1 : A) ^ (F.filter (· < a)).card * prodSort f (insert a F) := by
  induction F using Finset.induction_on_min with
  | empty =>
    rw [prodSort_empty, mul_one, ite_eq_right (Finset.notMem_empty a), Finset.filter_empty,
      Finset.card_empty, pow_zero, one_mul, prodSort_insert_of_lt f (by simp), prodSort_empty,
      mul_one]
  | insert b F hb ih =>
    rw [prodSort_insert_of_lt f hb]
    rcases lt_trichotomy a b with hab | rfl | hba
    · have ha_not : a ∉ insert b F := by
        rw [Finset.mem_insert, not_or]; exact ⟨hab.ne, fun hF ↦ (hab.trans (hb a hF)).false⟩
      have ha_lt : ∀ y ∈ insert b F, a < y := fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hyF
        · exact hab
        · exact hab.trans (hb y hyF)
      rw [ite_eq_right ha_not, Finset.filter_eq_empty_iff.mpr (fun y hy ↦ (ha_lt y hy).not_gt),
        Finset.card_empty, pow_zero, one_mul, prodSort_insert_of_lt f ha_lt,
        prodSort_insert_of_lt f hb]
    · rw [ite_eq_left (Finset.mem_insert_self a F), ← mul_assoc, hf_sq, zero_mul]
    · have hmem : (a ∈ insert b F) ↔ a ∈ F := by simp [hba.ne']
      rw [← mul_assoc, eq_neg_of_add_eq_zero_left (hf_anti a b), neg_mul, mul_assoc, ih]
      by_cases haF : a ∈ F
      · rw [ite_eq_left haF, ite_eq_left (hmem.mpr haF), mul_zero, neg_zero]
      · rw [ite_eq_right (mt hmem.mp haF), ite_eq_right haF]
        have hb_lt : ∀ y ∈ insert a F, b < y := fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hyF
          · exact hba
          · exact hb y hyF
        have hb_not : b ∉ F := fun h ↦ (hb b h).false
        have hcard : ((insert b F).filter (· < a)).card = (F.filter (· < a)).card + 1 := by
          rw [Finset.filter_insert, ite_eq_left hba, Finset.card_insert_of_notMem]
          simp [hb_not]
        rw [← mul_assoc, ((Commute.neg_one_right (f b)).pow_right _).eq, mul_assoc,
          Finset.insert_comm a b F, prodSort_insert_of_lt f hb_lt, hcard, pow_succ',
          neg_one_mul, neg_mul]

private lemma prodSort_mul_prodSort {A : Type*} [Ring A] [LinearOrder α] (f : α → A)
    (hf_sq : ∀ a, f a * f a = 0) (hf_anti : ∀ a b, f a * f b + f b * f a = 0)
    (E F : Finset α) :
    prodSort f E * prodSort f F =
      if Disjoint E F then (-1 : A) ^ invCount E F * prodSort f (E ∪ F) else 0 := by
  induction E using Finset.induction_on_min with
  | empty => simp [prodSort_empty, invCount_empty_left]
  | insert a E ha ih =>
    rw [prodSort_insert_of_lt f ha, mul_assoc, ih]
    by_cases hEF : Disjoint E F
    · rw [ite_eq_left hEF, ← mul_assoc, ((Commute.neg_one_right (f a)).pow_right _).eq,
        mul_assoc, mul_prodSort_singleton f hf_sq hf_anti a (E ∪ F)]
      have haE : a ∉ E := fun h ↦ (ha a h).false
      by_cases haF : a ∈ F
      · rw [ite_eq_left (Finset.mem_union_right E haF), ite_eq_right (by simp [haF]), mul_zero]
      · rw [ite_eq_right (by simp [haE, haF]),
          ite_eq_left (Finset.disjoint_insert_left.mpr ⟨haF, hEF⟩), Finset.insert_union]
        have hcardEUF : ((E ∪ F).filter (· < a)).card = invCount {a} F := by
          rw [Finset.filter_union, Finset.filter_eq_empty_iff.mpr (fun x hx ↦ (ha x hx).not_gt),
            Finset.empty_union]
          unfold invCount
          refine Finset.card_nbij' (fun y ↦ (a, y)) Prod.snd ?_ ?_ (fun _ _ ↦ rfl) fun x hx ↦ ?_
          · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
            exact ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self a, hy.1⟩, hy.2⟩
          · intro x hx; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨hx.1.2, (Finset.mem_singleton.mp hx.1.1) ▸ hx.2⟩
          · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
            exact Prod.ext (Finset.mem_singleton.mp hx.1.1).symm rfl
        have hinv : invCount (insert a E) F = invCount E F + invCount {a} F := by
          rw [← Finset.singleton_union, invCount_union_left (by simp [haE]) F, add_comm]
        rw [hcardEUF, ← mul_assoc, ← pow_add, hinv]
    · rw [ite_eq_right hEF, ite_eq_right (fun h ↦ hEF (Finset.disjoint_insert_left.mp h).2),
        mul_zero]

/-- Universal ring homomorphism out of $\Lambda_R(\alpha)$ induced by $\varphi : R \to+* S$ into a
central base ring of $A$ and an odd anticommuting square-zero map $f : \alpha \to A$. -/
noncomputable def liftRingHom {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    [LinearOrder α] (φ : R →+* S) (f : α → A)
    (hf_sq : ∀ a, f a * f a = 0) (hf_anti : ∀ a b, f a * f b + f b * f a = 0) :
    ExtAlg R α →+* A where
  toFun x := x.coeff.sum fun E r ↦ algebraMap S A (φ r) * prodSort f E
  map_zero' := by simp [Finsupp.sum_zero_index]
  map_one' := by
    change (Finsupp.single ∅ (1 : R)).sum _ = 1
    rw [Finsupp.sum_single_index (by simp), map_one, map_one, prodSort_empty, one_mul]
  map_add' x y := Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul])
  map_mul' := by
    intro x y
    let g : ExtAlg R α →+ A :=
      { toFun := fun z ↦ z.coeff.sum fun E r ↦ algebraMap S A (φ r) * prodSort f E
        map_zero' := by simp [Finsupp.sum_zero_index]
        map_add' := fun u v ↦ Finsupp.sum_add_index' (fun _ ↦ by simp)
          (fun _ _ _ ↦ by simp [map_add, add_mul]) }
    change g (x * y) = g x * g y
    rw [mul_eq_mulLinear]
    rcases x with ⟨xc⟩; rcases y with ⟨yc⟩
    induction xc using Finsupp.induction_linear with
    | zero => simp [mk_zero]
    | add x₁ x₂ ih₁ ih₂ =>
      rw [mk_add, map_add, LinearMap.add_apply, map_add, map_add, ih₁, ih₂, add_mul]
    | single E r =>
      induction yc using Finsupp.induction_linear with
      | zero => simp [mk_zero]
      | add y₁ y₂ ih₁ ih₂ => rw [mk_add, map_add, map_add, map_add, ih₁, ih₂, mul_add]
      | single F s =>
        have hgs : ∀ (U : Finset α) (c : R),
            g (single U c) = algebraMap S A (φ c) * prodSort f U := fun U c ↦ by
          change (Finsupp.single U c).sum (fun E r ↦ algebraMap S A (φ r) * prodSort f E) = _
          exact Finsupp.sum_single_index (by simp)
        change g (mulLinear (single E r) (single F s)) = g (single E r) * g (single F s)
        rw [mulLinear_single_single, hgs, hgs, mul_assoc, ← mul_assoc (prodSort f E),
          (Algebra.commutes (φ s) (prodSort f E)).symm, mul_assoc, ← mul_assoc,
          ← map_mul, ← map_mul, prodSort_mul_prodSort f hf_sq hf_anti E F]
        unfold mulBasis
        by_cases hEF : Disjoint E F
        · rw [ite_eq_left hEF, ite_eq_left hEF, smul_single, hgs]
          simp [map_mul, map_pow, map_neg, mul_assoc]
        · rw [ite_eq_right hEF, ite_eq_right hEF, smul_zero, map_zero, mul_zero]

@[simp]
theorem liftRingHom_algebraMap {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    [LinearOrder α] (φ : R →+* S) (f : α → A) (hf_sq) (hf_anti) (r : R) :
    liftRingHom φ f hf_sq hf_anti (algebraMap R (ExtAlg R α) r) = algebraMap S A (φ r) := by
  rw [algebraMap_apply]
  change (Finsupp.single (∅ : Finset α) r).sum
    (fun E c ↦ algebraMap S A (φ c) * prodSort f E) = _
  rw [Finsupp.sum_single_index (by simp), prodSort_empty, mul_one]

@[simp]
theorem liftRingHom_gen {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    [LinearOrder α] (φ : R →+* S) (f : α → A) (hf_sq) (hf_anti) (a : α) :
    liftRingHom φ f hf_sq hf_anti (gen R a) = f a := by
  change (Finsupp.single ({a} : Finset α) (1 : R)).sum
    (fun E c ↦ algebraMap S A (φ c) * prodSort f E) = f a
  rw [Finsupp.sum_single_index (by simp), map_one, map_one, one_mul, ← Finset.insert_empty,
    prodSort_insert_of_lt f (by simp), prodSort_empty, mul_one]

private lemma basis_eq_prodSort [LinearOrder α] (E : Finset α) :
    basis R E = prodSort (gen R) E := by
  induction E using Finset.induction_on_min with
  | empty => rw [prodSort_empty]; rfl
  | insert a E ha ih =>
    rw [prodSort_insert_of_lt (gen R) ha, ← ih, mul_eq_mulLinear]
    change single (insert a E) 1 = mulLinear (single {a} 1) (single E 1)
    rw [mulLinear_single_single, one_mul, one_smul]
    have haE : a ∉ E := fun h ↦ (ha a h).false
    have hinv : invCount ({a} : Finset α) E = 0 := by
      unfold invCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx; rw [Finset.mem_product, Finset.mem_singleton] at hx
      exact (hx.1 ▸ ha x.2 hx.2).not_gt
    unfold mulBasis
    rw [ite_eq_left (by simp [haE]), hinv, pow_zero, Finset.singleton_union]

theorem ringHom_prodSort {B : Type*} [Ring B] [LinearOrder α] (g : ExtAlg R α →+* B)
    (E : Finset α) : g (basis R E) = prodSort (fun a ↦ g (gen R a)) E := by
  rw [basis_eq_prodSort]; unfold prodSort; rw [map_list_prod, List.map_map]; rfl

/-- Two ring homomorphisms out of `ExtAlg R α` are equal if and only if they agree on scalars from
`R` and on all exterior generators `ExtAlg.gen R a`. -/
theorem ringHom_ext {B : Type*} [Ring B] [LinearOrder α] {g₁ g₂ : ExtAlg R α →+* B}
    (hR : ∀ r : R, g₁ (algebraMap R (ExtAlg R α) r) = g₂ (algebraMap R (ExtAlg R α) r))
    (hgen : ∀ a : α, g₁ (gen R a) = g₂ (gen R a)) : g₁ = g₂ := by
  ext ⟨xc⟩
  induction xc using Finsupp.induction_linear with
  | zero => simp [mk_zero]
  | add u v ihu ihv => simp [mk_add, ihu, ihv]
  | single E r =>
    have hdecomp : (mk (Finsupp.single E r) : ExtAlg R α) =
        algebraMap R (ExtAlg R α) r * basis R E := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      unfold basis
      rw [smul_single, mul_one]; rfl
    rw [hdecomp, map_mul, map_mul, hR r, ringHom_prodSort, ringHom_prodSort]
    simp_rw [hgen]

/-- Augmentation ring homomorphism `ExtAlg R α →+* B` sending exterior generators to `0` and
applying `ε : R →+* B` to the degree-$0$ (`∅`) component. -/
noncomputable def augRingHom {B : Type*} [CommRing B] [LinearOrder α] (ε : R →+* B) :
    ExtAlg R α →+* B :=
  liftRingHom (S := B) (A := B) ε (fun _ ↦ 0) (fun _ ↦ mul_zero 0) (fun _ _ ↦ by simp)

@[simp]
theorem augRingHom_apply {B : Type*} [CommRing B] [LinearOrder α] (ε : R →+* B)
    (x : ExtAlg R α) : augRingHom ε x = ε (x.coeff ∅) := by
  change (x.coeff.sum fun E r ↦ algebraMap B B (ε r) * prodSort (fun _ : α ↦ (0 : B)) E) =
    ε (x.coeff ∅)
  have hvan : ∀ {E : Finset α}, E ≠ ∅ → prodSort (fun _ : α ↦ (0 : B)) E = 0 := fun {E} hne ↦ by
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨a, ha⟩
    obtain ⟨m, hm⟩ := Finset.exists_min_image E id ⟨a, ha⟩
    have hm_lt : ∀ b ∈ E.erase m, m < b := fun b hb ↦
      lt_of_le_of_ne (hm.2 b (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb).symm
    rw [← Finset.insert_erase hm.1, prodSort_insert_of_lt _ hm_lt, zero_mul]
  by_cases hmem : (∅ : Finset α) ∈ x.coeff.support
  · rw [Finsupp.sum, Finset.sum_eq_single ∅]
    · simp [prodSort_empty]
    · intro E _ hne; rw [hvan hne, mul_zero]
    · exact fun hnot ↦ False.elim (hnot hmem)
  · rw [Finsupp.notMem_support_iff.mp hmem, map_zero, Finsupp.sum, Finset.sum_eq_zero]
    intro E hE; rw [hvan (fun h ↦ hmem (h ▸ hE)), mul_zero]

/-- Multiplication of ordered exterior basis elements $e_S \cdot e_T = e_{S \cup T}$ when every
element of $S$ is strictly less than every element of $T$. -/
theorem single_mul_of_lt [LinearOrder α] {S T : Finset α} (hlt : ∀ a ∈ S, ∀ b ∈ T, a < b)
    (r s : R) :
    (single S r : ExtAlg R α) * single T s = single (S ∪ T) (r * s) := by
  rw [mul_eq_mulLinear, mulLinear_single_single]
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun a ha hb ↦ (hlt a ha a hb).false
  have hinv : invCount S T = 0 := by
    unfold invCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx; rw [Finset.mem_product] at hx; exact (hlt x.1 hx.1 x.2 hx.2).not_gt
  unfold mulBasis
  rw [ite_eq_left hdisj, hinv, pow_zero, smul_single, mul_one]

theorem prodSort_strictMono_gen [LinearOrder α] {β : Type*} [LinearOrder β] {emb : α ↪ β}
    (hmono : StrictMono emb) (E : Finset α) :
    prodSort (fun a ↦ gen R (emb a)) E = single (E.map emb) 1 := by
  induction E using Finset.induction_on_min with
  | empty => rw [prodSort_empty, Finset.map_empty]; rfl
  | insert a E ha ih =>
    rw [prodSort_insert_of_lt _ ha, ih, Finset.map_insert]
    unfold gen
    rw [single_mul_of_lt _ 1 1, mul_one, Finset.singleton_union]
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx]
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hmono (ha b hb)

/-- Evaluation of `ExtAlg.liftRingHom` on a single basis element `ExtAlg.single E r`. -/
theorem liftRingHom_single {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    [LinearOrder α] (φ : R →+* S) (f : α → A) (hf_sq) (hf_anti) (E : Finset α) (r : R) :
    liftRingHom φ f hf_sq hf_anti (single E r) = algebraMap S A (φ r) * prodSort f E := by
  change (Finsupp.single E r).sum (fun U c ↦ algebraMap S A (φ c) * prodSort f U) = _
  exact Finsupp.sum_single_index (by simp)

/-- Basis expansion of any element of `ExtAlg R α`. -/
theorem eq_sum_single (x : ExtAlg R α) :
    x = ∑ E ∈ x.coeff.support, single E (x.coeff E) := by
  ext U
  rw [coeff_sum, Finset.sum_apply']
  by_cases hU : U ∈ x.coeff.support
  · rw [Finset.sum_eq_single U]
    · simp
    · intro V _ hne; exact Finsupp.single_eq_of_ne' hne
    · exact fun h ↦ False.elim (h hU)
  · rw [Finsupp.notMem_support_iff.mp hU, Finset.sum_eq_zero]
    intro V hV; exact Finsupp.single_eq_of_ne' (fun e ↦ hU (e ▸ hV))

end Structure
end ExtAlg

/-! ### 3. Milnor's Dual Hopf Coalgebra $\mathcal{A}(p)_*$ -/

/-- Milnor's dual Hopf coalgebra $\mathcal{A}(p)_* = \Lambda(\tau_0, \tau_1, \dots) \otimes
\mathbb{F}_p[\xi_1, \xi_2, \dots]$ modeled as `ExtAlg (MvPolynomial ℕ+ (ZMod p)) ℕ`. -/
abbrev DualSteenrodCoalg (p : ℕ) : Type := ExtAlg (MvPolynomial ℕ+ (ZMod p)) ℕ

/-- Graded tensor square $\mathcal{A}(p)_* \mathbin{\hat{\otimes}} \mathcal{A}(p)_*$. -/
abbrev DualSteenrodTensor2 (p : ℕ) : Type := ExtAlg (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (ℕ ⊕ₗ ℕ)

/-- Graded tensor cube $(\mathcal{A}(p)_* \mathbin{\hat{\otimes}} \mathcal{A}(p)_*)
\mathbin{\hat{\otimes}} \mathcal{A}(p)_*$. -/
abbrev DualSteenrodTensor3 (p : ℕ) : Type :=
  ExtAlg (MvPolynomial ((ℕ+ ⊕ ℕ+) ⊕ ℕ+) (ZMod p)) ((ℕ ⊕ₗ ℕ) ⊕ₗ ℕ)

/-- Polynomial generator $\xi_k \in \mathbb{F}_p[\xi_1, \xi_2, \dots]$ with $\xi_0 = 1$. -/
noncomputable def xiPoly (p k : ℕ) : MvPolynomial ℕ+ (ZMod p) :=
  if hk : 0 < k then MvPolynomial.X (⟨k, hk⟩ : ℕ+) else 1

/-- Explicit unfolding of `xiPoly`. -/
theorem xiPoly_def (p k : ℕ) :
    xiPoly p k = if hk : 0 < k then MvPolynomial.X (⟨k, hk⟩ : ℕ+) else 1 := by rfl

@[simp] theorem xiPoly_zero (p : ℕ) : xiPoly p 0 = 1 := by rfl

theorem xiPoly_of_pos (p : ℕ) {k : ℕ} (hk : 0 < k) :
    xiPoly p k = MvPolynomial.X (⟨k, hk⟩ : ℕ+) := by
  rw [xiPoly_def]; exact dite_eq_left hk

@[simp]
theorem xiPoly_coe_pnat (p : ℕ) (i : ℕ+) : xiPoly p (i : ℕ) = MvPolynomial.X i :=
  xiPoly_of_pos p i.2

/-- Exterior generator $\tau_k \in \mathcal{A}(p)_*$ for $k \in \mathbb{N}$. -/
noncomputable def tauCoalg (p k : ℕ) : DualSteenrodCoalg p :=
  ExtAlg.gen (MvPolynomial ℕ+ (ZMod p)) k

/-- Explicit unfolding of `tauCoalg`. -/
theorem tauCoalg_def (p k : ℕ) :
    tauCoalg p k = ExtAlg.gen (MvPolynomial ℕ+ (ZMod p)) k := by rfl

/-- Milnor's polynomial coproduct $\psi_\xi : \mathbb{F}_p[\xi_1, \xi_2, \dots] \to
\mathbb{F}_p[\xi_1, \dots] \otimes \mathbb{F}_p[\xi_1, \dots]$. -/
noncomputable def milnorCoprodPoly (p : ℕ) :
    MvPolynomial ℕ+ (ZMod p) →ₐ[ZMod p] MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p) :=
  MvPolynomial.aeval fun i : ℕ+ ↦
    ∑ j ∈ Finset.range ((i : ℕ) + 1),
      MvPolynomial.rename (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p ((i : ℕ) - j)) ^ (p ^ j) *
        MvPolynomial.rename (Sum.inr : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p j)

/-- Explicit unfolding of `milnorCoprodPoly`. -/
theorem milnorCoprodPoly_def (p : ℕ) :
    milnorCoprodPoly p =
      MvPolynomial.aeval fun i : ℕ+ ↦
        ∑ j ∈ Finset.range ((i : ℕ) + 1),
          MvPolynomial.rename (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p ((i : ℕ) - j)) ^ (p ^ j) *
            MvPolynomial.rename (Sum.inr : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p j) := by rfl

theorem milnorCoprodPoly_xiPoly (p k : ℕ) :
    milnorCoprodPoly p (xiPoly p k) =
      ∑ j ∈ Finset.range (k + 1),
        MvPolynomial.rename (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p (k - j)) ^ (p ^ j) *
          MvPolynomial.rename (Sum.inr : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p j) := by
  by_cases hk : 0 < k
  · rw [xiPoly_of_pos p hk]
    let idx : ℕ+ := ⟨k, hk⟩
    change milnorCoprodPoly p (MvPolynomial.X idx) = _
    rw [milnorCoprodPoly_def, MvPolynomial.aeval_X]; rfl
  · obtain rfl : k = 0 := by omega
    simp [milnorCoprodPoly_def]

/-- Target of $\tau_k$ under Milnor's coproduct $\psi$. -/
noncomputable def tauCoprodTarget (p k : ℕ) : DualSteenrodTensor2 p :=
  ExtAlg.gen (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (toLex (Sum.inl k : ℕ ⊕ ℕ)) +
    ∑ j ∈ Finset.range (k + 1),
      MvPolynomial.rename (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p (k - j)) ^ (p ^ j) •
        ExtAlg.gen (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (toLex (Sum.inr j : ℕ ⊕ ℕ))

/-- Explicit unfolding of `tauCoprodTarget`. -/
theorem tauCoprodTarget_def (p k : ℕ) :
    tauCoprodTarget p k =
      ExtAlg.gen (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (toLex (Sum.inl k : ℕ ⊕ ℕ)) +
        ∑ j ∈ Finset.range (k + 1),
          MvPolynomial.rename (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p (k - j)) ^ (p ^ j) •
            ExtAlg.gen (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (toLex (Sum.inr j : ℕ ⊕ ℕ)) := by rfl

private lemma tauCoprodTarget_mem_odd (p k : ℕ) :
    tauCoprodTarget p k ∈ ExtAlg.oddSubmodule (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (ℕ ⊕ₗ ℕ) :=
  Submodule.add_mem _ (ExtAlg.mem_oddSubmodule_gen _)
    (Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (ExtAlg.mem_oddSubmodule_gen _))

/-- Milnor's dual coalgebra coproduct $\psi : \mathcal{A}(p)_* \to \mathcal{A}(p)_*
\mathbin{\hat{\otimes}} \mathcal{A}(p)_*$. -/
noncomputable def milnorCoprod (p : ℕ) : DualSteenrodCoalg p →+* DualSteenrodTensor2 p :=
  ExtAlg.liftRingHom (milnorCoprodPoly p).toRingHom (tauCoprodTarget p)
    (by intro k; exact ExtAlg.odd_mul_self (tauCoprodTarget_mem_odd p k))
    (by
      intro k l
      exact ExtAlg.odd_anticomm (tauCoprodTarget_mem_odd p k) (tauCoprodTarget_mem_odd p l))

@[simp]
theorem milnorCoprod_algebraMap (p : ℕ) (f : MvPolynomial ℕ+ (ZMod p)) :
    milnorCoprod p (algebraMap (MvPolynomial ℕ+ (ZMod p)) (DualSteenrodCoalg p) f) =
      algebraMap (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (DualSteenrodTensor2 p)
        (milnorCoprodPoly p f) :=
  ExtAlg.liftRingHom_algebraMap _ _ _ _ f

@[simp]
theorem milnorCoprod_tauCoalg (p k : ℕ) :
    milnorCoprod p (tauCoalg p k) =
      ExtAlg.gen (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (toLex (Sum.inl k : ℕ ⊕ ℕ)) +
        ∑ j ∈ Finset.range (k + 1),
          MvPolynomial.rename (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p (k - j)) ^ (p ^ j) •
            ExtAlg.gen (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (toLex (Sum.inr j : ℕ ⊕ ℕ)) :=
  ExtAlg.liftRingHom_gen _ _ _ _ k

theorem milnorCoprod_single (p : ℕ) (E : Finset ℕ) (f : MvPolynomial ℕ+ (ZMod p)) :
    milnorCoprod p (ExtAlg.single E f) =
      algebraMap (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (DualSteenrodTensor2 p)
        (milnorCoprodPoly p f) * ExtAlg.prodSort (tauCoprodTarget p) E :=
  ExtAlg.liftRingHom_single _ _ _ _ E f

/-- Counit $\varepsilon : \mathcal{A}(p)_* \to \mathbb{F}_p$. -/
noncomputable def milnorCounit (p : ℕ) : DualSteenrodCoalg p →+* ZMod p :=
  ExtAlg.augRingHom (MvPolynomial.constantCoeff : MvPolynomial ℕ+ (ZMod p) →+* ZMod p)

@[simp]
theorem milnorCounit_apply (p : ℕ) (x : DualSteenrodCoalg p) :
    milnorCounit p x = MvPolynomial.constantCoeff (x.coeff ∅) :=
  ExtAlg.augRingHom_apply _ x

/-- Left polynomial coproduct $(\psi_\xi \otimes \mathrm{id})$. -/
noncomputable def polyCoprodLeft (p : ℕ) :
    MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p) →ₐ[ZMod p] MvPolynomial ((ℕ+ ⊕ ℕ+) ⊕ ℕ+) (ZMod p) :=
  MvPolynomial.aeval <| Sum.elim
    (fun i : ℕ+ ↦ MvPolynomial.rename (Sum.inl : ℕ+ ⊕ ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
      (milnorCoprodPoly p (MvPolynomial.X i)))
    (fun i : ℕ+ ↦ MvPolynomial.X (Sum.inr i : (ℕ+ ⊕ ℕ+) ⊕ ℕ+))

/-- Explicit unfolding of `polyCoprodLeft`. -/
theorem polyCoprodLeft_def (p : ℕ) :
    polyCoprodLeft p =
      MvPolynomial.aeval (Sum.elim
        (fun i : ℕ+ ↦ MvPolynomial.rename (Sum.inl : ℕ+ ⊕ ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
          (milnorCoprodPoly p (MvPolynomial.X i)))
        (fun i : ℕ+ ↦ MvPolynomial.X (Sum.inr i : (ℕ+ ⊕ ℕ+) ⊕ ℕ+))) := by rfl

/-- Right polynomial coproduct $(\mathrm{id} \otimes \psi_\xi)$. -/
noncomputable def polyCoprodRight (p : ℕ) :
    MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p) →ₐ[ZMod p] MvPolynomial ((ℕ+ ⊕ ℕ+) ⊕ ℕ+) (ZMod p) :=
  MvPolynomial.aeval <| Sum.elim
    (fun i : ℕ+ ↦ MvPolynomial.X (Sum.inl (Sum.inl i) : (ℕ+ ⊕ ℕ+) ⊕ ℕ+))
    (fun i : ℕ+ ↦ MvPolynomial.rename
      (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : ℕ+ ⊕ ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
      (milnorCoprodPoly p (MvPolynomial.X i)))

/-- Explicit unfolding of `polyCoprodRight`. -/
theorem polyCoprodRight_def (p : ℕ) :
    polyCoprodRight p =
      MvPolynomial.aeval (Sum.elim
        (fun i : ℕ+ ↦ MvPolynomial.X (Sum.inl (Sum.inl i) : (ℕ+ ⊕ ℕ+) ⊕ ℕ+))
        (fun i : ℕ+ ↦ MvPolynomial.rename
          (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : ℕ+ ⊕ ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
          (milnorCoprodPoly p (MvPolynomial.X i)))) := by rfl

/-- Left exterior generator target under $(\psi \otimes \mathrm{id})$. -/
noncomputable def tauCoprodLeftGen (p : ℕ) : ℕ ⊕ₗ ℕ → DualSteenrodTensor3 p := fun s ↦
  match ofLex s with
  | Sum.inl k =>
    ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inl k : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) +
      ∑ j ∈ Finset.range (k + 1),
        MvPolynomial.rename (Sum.inl ∘ Sum.inl : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
            (xiPoly p (k - j)) ^ (p ^ j) •
          ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inr j : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ))
  | Sum.inr k =>
    ExtAlg.gen _ (toLex (Sum.inr k : (ℕ ⊕ₗ ℕ) ⊕ ℕ))

@[simp]
theorem tauCoprodLeftGen_inl (p k : ℕ) :
    tauCoprodLeftGen p (toLex (Sum.inl k : ℕ ⊕ ℕ)) =
      ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inl k : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) +
        ∑ j ∈ Finset.range (k + 1),
          MvPolynomial.rename (Sum.inl ∘ Sum.inl : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
              (xiPoly p (k - j)) ^ (p ^ j) •
            ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inr j : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) := by rfl

@[simp]
theorem tauCoprodLeftGen_inr (p k : ℕ) :
    tauCoprodLeftGen p (toLex (Sum.inr k : ℕ ⊕ ℕ)) =
      ExtAlg.gen _ (toLex (Sum.inr k : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) := by rfl

/-- Right exterior generator target under $(\mathrm{id} \otimes \psi)$. -/
noncomputable def tauCoprodRightGen (p : ℕ) : ℕ ⊕ₗ ℕ → DualSteenrodTensor3 p := fun s ↦
  match ofLex s with
  | Sum.inl k =>
    ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inl k : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ))
  | Sum.inr k =>
    ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inr k : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) +
      ∑ j ∈ Finset.range (k + 1),
        MvPolynomial.rename (Sum.inl ∘ Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
            (xiPoly p (k - j)) ^ (p ^ j) •
          ExtAlg.gen _ (toLex (Sum.inr j : (ℕ ⊕ₗ ℕ) ⊕ ℕ))

@[simp]
theorem tauCoprodRightGen_inl (p k : ℕ) :
    tauCoprodRightGen p (toLex (Sum.inl k : ℕ ⊕ ℕ)) =
      ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inl k : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) := by rfl

@[simp]
theorem tauCoprodRightGen_inr (p k : ℕ) :
    tauCoprodRightGen p (toLex (Sum.inr k : ℕ ⊕ ℕ)) =
      ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inr k : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) +
        ∑ j ∈ Finset.range (k + 1),
          MvPolynomial.rename (Sum.inl ∘ Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
              (xiPoly p (k - j)) ^ (p ^ j) •
            ExtAlg.gen _ (toLex (Sum.inr j : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) := by rfl

private lemma tauCoprodLeftGen_mem_odd (p : ℕ) (s : ℕ ⊕ₗ ℕ) :
    tauCoprodLeftGen p s ∈
      ExtAlg.oddSubmodule (MvPolynomial ((ℕ+ ⊕ ℕ+) ⊕ ℕ+) (ZMod p)) ((ℕ ⊕ₗ ℕ) ⊕ₗ ℕ) := by
  unfold tauCoprodLeftGen; cases ofLex s
  · exact Submodule.add_mem _ (ExtAlg.mem_oddSubmodule_gen _)
      (Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (ExtAlg.mem_oddSubmodule_gen _))
  · exact ExtAlg.mem_oddSubmodule_gen _

private lemma tauCoprodRightGen_mem_odd (p : ℕ) (s : ℕ ⊕ₗ ℕ) :
    tauCoprodRightGen p s ∈
      ExtAlg.oddSubmodule (MvPolynomial ((ℕ+ ⊕ ℕ+) ⊕ ℕ+) (ZMod p)) ((ℕ ⊕ₗ ℕ) ⊕ₗ ℕ) := by
  unfold tauCoprodRightGen; cases ofLex s
  · exact ExtAlg.mem_oddSubmodule_gen _
  · exact Submodule.add_mem _ (ExtAlg.mem_oddSubmodule_gen _)
      (Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (ExtAlg.mem_oddSubmodule_gen _))

/-- Left coproduct $(\psi \otimes \mathrm{id})$ on $\mathcal{A}(p)_* \mathbin{\hat{\otimes}}
\mathcal{A}(p)_*$. -/
noncomputable def milnorCoprodLeft (p : ℕ) : DualSteenrodTensor2 p →+* DualSteenrodTensor3 p :=
  ExtAlg.liftRingHom (polyCoprodLeft p).toRingHom (tauCoprodLeftGen p)
    (by intro s; exact ExtAlg.odd_mul_self (tauCoprodLeftGen_mem_odd p s))
    (by
      intro s t
      exact ExtAlg.odd_anticomm (tauCoprodLeftGen_mem_odd p s) (tauCoprodLeftGen_mem_odd p t))

@[simp]
theorem milnorCoprodLeft_algebraMap (p : ℕ) (f : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) :
    milnorCoprodLeft p (algebraMap _ (DualSteenrodTensor2 p) f) =
      algebraMap _ (DualSteenrodTensor3 p) (polyCoprodLeft p f) :=
  ExtAlg.liftRingHom_algebraMap _ _ _ _ f

@[simp]
theorem milnorCoprodLeft_gen (p : ℕ) (s : ℕ ⊕ₗ ℕ) :
    milnorCoprodLeft p (ExtAlg.gen _ s) = tauCoprodLeftGen p s :=
  ExtAlg.liftRingHom_gen _ _ _ _ s

/-- Right coproduct $(\mathrm{id} \otimes \psi)$ on $\mathcal{A}(p)_* \mathbin{\hat{\otimes}}
\mathcal{A}(p)_*$. -/
noncomputable def milnorCoprodRight (p : ℕ) : DualSteenrodTensor2 p →+* DualSteenrodTensor3 p :=
  ExtAlg.liftRingHom (polyCoprodRight p).toRingHom (tauCoprodRightGen p)
    (by intro s; exact ExtAlg.odd_mul_self (tauCoprodRightGen_mem_odd p s))
    (by
      intro s t
      exact ExtAlg.odd_anticomm (tauCoprodRightGen_mem_odd p s) (tauCoprodRightGen_mem_odd p t))

@[simp]
theorem milnorCoprodRight_algebraMap (p : ℕ) (f : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) :
    milnorCoprodRight p (algebraMap _ (DualSteenrodTensor2 p) f) =
      algebraMap _ (DualSteenrodTensor3 p) (polyCoprodRight p f) :=
  ExtAlg.liftRingHom_algebraMap _ _ _ _ f

@[simp]
theorem milnorCoprodRight_gen (p : ℕ) (s : ℕ ⊕ₗ ℕ) :
    milnorCoprodRight p (ExtAlg.gen _ s) = tauCoprodRightGen p s :=
  ExtAlg.liftRingHom_gen _ _ _ _ s

private lemma sum_range_triangle {M : Type*} [AddCommMonoid M] (k : ℕ) (F : ℕ → ℕ → M) :
    (∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - j + 1), F i j) =
      ∑ m ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (m + 1), F (m - j) j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2 + x.1, x.1⟩) (fun y ↦ ⟨y.2, y.1 - y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
  · rintro ⟨m, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
  · rintro ⟨j, i⟩ _; exact Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel i j))
  · rintro ⟨m, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
    exact Sigma.ext (Nat.sub_add_cancel (Nat.le_of_lt_succ h.2)) (heq_of_eq rfl)
  · rintro ⟨j, i⟩ _; dsimp; rw [Nat.add_sub_cancel]

/-- Freshmann's Dream $( \sum_{i \in s} g_i )^{p^j} = \sum_{i \in s} g_i^{p^j}$ in any commutative
$\mathbb{F}_p$-algebra. -/
theorem sum_pow_prime_pow_zmodAlgebra {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) A] {ι : Type*} (s : Finset ι) (g : ι → A) (j : ℕ) :
    (∑ i ∈ s, g i) ^ (p ^ j) = ∑ i ∈ s, g i ^ (p ^ j) := by
  have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
  rw [← hcard, ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply (ZMod p) A j, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, hcard]

private lemma polyCoprodLeft_rename_inl_xiPoly (p k : ℕ) :
    polyCoprodLeft p (MvPolynomial.rename (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p k)) =
      ∑ i ∈ Finset.range (k + 1),
        MvPolynomial.rename (Sum.inl ∘ Sum.inl : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
            (xiPoly p (k - i)) ^ (p ^ i) *
          MvPolynomial.rename (Sum.inl ∘ Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+) (xiPoly p i) := by
  by_cases hk : 0 < k
  · rw [xiPoly_of_pos p hk]; let idx : ℕ+ := ⟨k, hk⟩
    change polyCoprodLeft p (MvPolynomial.rename Sum.inl (MvPolynomial.X idx)) = _
    rw [MvPolynomial.rename_X]
    simp only [polyCoprodLeft, MvPolynomial.aeval_X, milnorCoprodPoly,
      map_sum, map_mul, map_pow, MvPolynomial.rename_rename, idx]; rfl
  · obtain rfl : k = 0 := by omega
    simp

private lemma polyCoprodLeft_rename_inr_xiPoly (p j : ℕ) :
    polyCoprodLeft p (MvPolynomial.rename (Sum.inr : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p j)) =
      MvPolynomial.rename (Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+) (xiPoly p j) := by
  by_cases hj : 0 < j
  · rw [xiPoly_of_pos p hj]; let idx : ℕ+ := ⟨j, hj⟩
    change polyCoprodLeft p (MvPolynomial.rename _ (MvPolynomial.X idx)) =
      MvPolynomial.rename _ (MvPolynomial.X idx); simp [polyCoprodLeft]
  · obtain rfl : j = 0 := by omega
    simp

private lemma polyCoprodRight_rename_inl_xiPoly (p j : ℕ) :
    polyCoprodRight p (MvPolynomial.rename (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p j)) =
      MvPolynomial.rename (Sum.inl ∘ Sum.inl : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+) (xiPoly p j) := by
  by_cases hj : 0 < j
  · rw [xiPoly_of_pos p hj]; let idx : ℕ+ := ⟨j, hj⟩
    change polyCoprodRight p (MvPolynomial.rename _ (MvPolynomial.X idx)) =
      MvPolynomial.rename _ (MvPolynomial.X idx); simp [polyCoprodRight]
  · obtain rfl : j = 0 := by omega
    simp

private lemma polyCoprodRight_rename_inr_xiPoly (p k : ℕ) :
    polyCoprodRight p (MvPolynomial.rename (Sum.inr : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p k)) =
      ∑ j ∈ Finset.range (k + 1),
        MvPolynomial.rename (Sum.inl ∘ Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
            (xiPoly p (k - j)) ^ (p ^ j) *
          MvPolynomial.rename (Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+) (xiPoly p j) := by
  by_cases hk : 0 < k
  · rw [xiPoly_of_pos p hk]; let idx : ℕ+ := ⟨k, hk⟩
    change polyCoprodRight p (MvPolynomial.rename Sum.inr (MvPolynomial.X idx)) = _
    rw [MvPolynomial.rename_X]
    simp only [polyCoprodRight, MvPolynomial.aeval_X, milnorCoprodPoly,
      map_sum, map_mul, map_pow, MvPolynomial.rename_rename, idx]; rfl
  · obtain rfl : k = 0 := by omega
    simp

private lemma milnorCoprodPoly_coassoc (p : ℕ) [Fact p.Prime] :
    (polyCoprodLeft p).comp (milnorCoprodPoly p) =
      (polyCoprodRight p).comp (milnorCoprodPoly p) := by
  apply MvPolynomial.algHom_ext; intro k
  simp only [AlgHom.comp_apply, ← xiPoly_coe_pnat p k, milnorCoprodPoly_xiPoly,
    map_sum, map_mul, map_pow]
  have hlhs : (∑ j ∈ Finset.range ((k : ℕ) + 1),
        polyCoprodLeft p (MvPolynomial.rename Sum.inl (xiPoly p ((k : ℕ) - j))) ^ (p ^ j) *
          polyCoprodLeft p (MvPolynomial.rename Sum.inr (xiPoly p j))) =
      ∑ j ∈ Finset.range ((k : ℕ) + 1), ∑ i ∈ Finset.range ((k : ℕ) - j + 1),
        MvPolynomial.rename (Sum.inl ∘ Sum.inl : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
            (xiPoly p ((k : ℕ) - j - i)) ^ (p ^ (i + j)) *
          MvPolynomial.rename (Sum.inl ∘ Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+) (xiPoly p i) ^ (p ^ j) *
          MvPolynomial.rename (Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+) (xiPoly p j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [polyCoprodLeft_rename_inl_xiPoly, polyCoprodLeft_rename_inr_xiPoly,
        sum_pow_prime_pow_zmodAlgebra, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, ← pow_mul, ← pow_add]
  rw [hlhs, sum_range_triangle]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [polyCoprodRight_rename_inl_xiPoly, polyCoprodRight_rename_inr_xiPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [show (k : ℕ) - j - (m - j) = (k : ℕ) - m by omega, show m - j + j = m by omega, mul_assoc]

/-- **Coassociativity of Milnor's dual coalgebra coproduct**
$(\psi \otimes \mathrm{id}) \circ \psi = (\mathrm{id} \otimes \psi) \circ \psi$ for every prime
$p$. -/
theorem milnorCoprod_coassoc (p : ℕ) [Fact p.Prime] :
    (milnorCoprodLeft p).comp (milnorCoprod p) =
      (milnorCoprodRight p).comp (milnorCoprod p) := by
  refine ExtAlg.ringHom_ext (fun f ↦ ?_) (fun k ↦ ?_)
  · simp only [RingHom.comp_apply, milnorCoprod_algebraMap, milnorCoprodLeft_algebraMap,
      milnorCoprodRight_algebraMap]
    exact congrArg (algebraMap _ _) (DFunLike.congr_fun (milnorCoprodPoly_coassoc p) f)
  · change milnorCoprodLeft p (milnorCoprod p (tauCoalg p k)) =
      milnorCoprodRight p (milnorCoprod p (tauCoalg p k))
    rw [milnorCoprod_tauCoalg, map_add, map_add, map_sum, map_sum]
    have hgen_l : milnorCoprodLeft p
        (ExtAlg.gen (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (toLex (Sum.inl k : ℕ ⊕ ℕ))) =
        ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inl k : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) +
          ∑ m ∈ Finset.range (k + 1),
            algebraMap _ _ (MvPolynomial.rename (Sum.inl ∘ Sum.inl : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
              (xiPoly p (k - m)) ^ (p ^ m)) *
              ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inr m : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) := by
      simp [Algebra.smul_def]
    have hgen_r : milnorCoprodRight p
        (ExtAlg.gen (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (toLex (Sum.inl k : ℕ ⊕ ℕ))) =
        ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inl k : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) := by
      simp
    rw [hgen_l, hgen_r, add_assoc]; congr 1
    have hlhs : (∑ j ∈ Finset.range (k + 1),
          milnorCoprodLeft p
            (MvPolynomial.rename (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p (k - j)) ^ (p ^ j) •
              ExtAlg.gen _ (toLex (Sum.inr j : ℕ ⊕ ℕ)))) =
        ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - j + 1),
          algebraMap _ _
            (MvPolynomial.rename (Sum.inl ∘ Sum.inl : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
                (xiPoly p (k - j - i)) ^ (p ^ (i + j)) *
              MvPolynomial.rename (Sum.inl ∘ Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
                (xiPoly p i) ^ (p ^ j)) *
            ExtAlg.gen _ (toLex (Sum.inr j : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Algebra.smul_def, map_pow, map_mul, map_pow, milnorCoprodLeft_algebraMap,
          milnorCoprodLeft_gen]
        change algebraMap _ _ (polyCoprodLeft p _) ^ (p ^ j) * tauCoprodLeftGen p _ = _
        rw [← map_pow, polyCoprodLeft_rename_inl_xiPoly, sum_pow_prime_pow_zmodAlgebra, map_sum,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, ← pow_mul, ← pow_add]; rfl
    rw [hlhs, sum_range_triangle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [Algebra.smul_def, map_mul, milnorCoprodRight_algebraMap, milnorCoprodRight_gen,
      _root_.map_pow (polyCoprodRight p), polyCoprodRight_rename_inl_xiPoly]
    dsimp only [DualSteenrodTensor3]
    rw [map_pow]
    have hr2 : tauCoprodRightGen p (toLex (Sum.inr m : ℕ ⊕ ℕ)) =
        ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inr m : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) +
          ∑ j ∈ Finset.range (m + 1),
            algebraMap _ _ (MvPolynomial.rename (Sum.inl ∘ Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)
              (xiPoly p (m - j)) ^ (p ^ j)) *
              ExtAlg.gen _ (toLex (Sum.inr j : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) := by
      simp [Algebra.smul_def]
    rw [hr2, mul_add, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show k - j - (m - j) = k - m by omega, show m - j + j = m by omega, map_mul, mul_assoc,
      map_pow]

/-- Left counit $(\varepsilon \otimes \mathrm{id}) : \mathcal{A}(p)_* \mathbin{\hat{\otimes}}
\mathcal{A}(p)_* \to \mathcal{A}(p)_*$. -/
noncomputable def milnorCounitLeft (p : ℕ) : DualSteenrodTensor2 p →+* DualSteenrodCoalg p :=
  ExtAlg.liftRingHom
    ((MvPolynomial.aeval (R := ZMod p)
      (Sum.elim (0 : ℕ+ → MvPolynomial ℕ+ (ZMod p)) MvPolynomial.X)).toRingHom)
    (fun s ↦ match ofLex s with | Sum.inl _ => 0 | Sum.inr k => tauCoalg p k)
    (by intro s; cases ofLex s <;> simp [tauCoalg, ExtAlg.gen_mul_self])
    (by intro s t; cases ofLex s <;> cases ofLex t <;> simp [tauCoalg, ExtAlg.gen_anticomm])

@[simp]
theorem milnorCounitLeft_algebraMap (p : ℕ) (f : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) :
    milnorCounitLeft p (algebraMap _ (DualSteenrodTensor2 p) f) =
      algebraMap _ (DualSteenrodCoalg p)
        (MvPolynomial.aeval (Sum.elim (0 : ℕ+ → MvPolynomial ℕ+ (ZMod p)) MvPolynomial.X) f) :=
  ExtAlg.liftRingHom_algebraMap _ _ _ _ f

@[simp]
theorem milnorCounitLeft_gen_inl (p k : ℕ) :
    milnorCounitLeft p (ExtAlg.gen _ (toLex (Sum.inl k : ℕ ⊕ ℕ))) = 0 :=
  ExtAlg.liftRingHom_gen _ _ _ _ _

@[simp]
theorem milnorCounitLeft_gen_inr (p k : ℕ) :
    milnorCounitLeft p (ExtAlg.gen _ (toLex (Sum.inr k : ℕ ⊕ ℕ))) = tauCoalg p k :=
  ExtAlg.liftRingHom_gen _ _ _ _ _

/-- Right counit $(\mathrm{id} \otimes \varepsilon) : \mathcal{A}(p)_* \mathbin{\hat{\otimes}}
\mathcal{A}(p)_* \to \mathcal{A}(p)_*$. -/
noncomputable def milnorCounitRight (p : ℕ) : DualSteenrodTensor2 p →+* DualSteenrodCoalg p :=
  ExtAlg.liftRingHom
    ((MvPolynomial.aeval (R := ZMod p)
      (Sum.elim MvPolynomial.X (0 : ℕ+ → MvPolynomial ℕ+ (ZMod p)))).toRingHom)
    (fun s ↦ match ofLex s with | Sum.inl k => tauCoalg p k | Sum.inr _ => 0)
    (by intro s; cases ofLex s <;> simp [tauCoalg, ExtAlg.gen_mul_self])
    (by intro s t; cases ofLex s <;> cases ofLex t <;> simp [tauCoalg, ExtAlg.gen_anticomm])

@[simp]
theorem milnorCounitRight_algebraMap (p : ℕ) (f : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) :
    milnorCounitRight p (algebraMap _ (DualSteenrodTensor2 p) f) =
      algebraMap _ (DualSteenrodCoalg p)
        (MvPolynomial.aeval (Sum.elim MvPolynomial.X (0 : ℕ+ → MvPolynomial ℕ+ (ZMod p))) f) :=
  ExtAlg.liftRingHom_algebraMap _ _ _ _ f

@[simp]
theorem milnorCounitRight_gen_inl (p k : ℕ) :
    milnorCounitRight p (ExtAlg.gen _ (toLex (Sum.inl k : ℕ ⊕ ℕ))) = tauCoalg p k :=
  ExtAlg.liftRingHom_gen _ _ _ _ _

@[simp]
theorem milnorCounitRight_gen_inr (p k : ℕ) :
    milnorCounitRight p (ExtAlg.gen _ (toLex (Sum.inr k : ℕ ⊕ ℕ))) = 0 :=
  ExtAlg.liftRingHom_gen _ _ _ _ _

/-- **Left counitality of Milnor's coproduct**: $(\varepsilon \otimes \mathrm{id}) \circ \psi =
\mathrm{id}$. -/
theorem milnorCoprod_counit_left (p : ℕ) [Fact p.Prime] :
    (milnorCounitLeft p).comp (milnorCoprod p) = RingHom.id (DualSteenrodCoalg p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  refine ExtAlg.ringHom_ext (fun f ↦ ?_) (fun k ↦ ?_)
  · rw [RingHom.comp_apply, RingHom.id_apply, milnorCoprod_algebraMap, milnorCounitLeft_algebraMap]
    congr 1
    let evL : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p) →ₐ[ZMod p] MvPolynomial ℕ+ (ZMod p) :=
      MvPolynomial.aeval (Sum.elim 0 MvPolynomial.X)
    change (evL.comp (milnorCoprodPoly p)) f = AlgHom.id (ZMod p) _ f
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) f
    simp only [AlgHom.comp_apply, AlgHom.id_apply, evL, milnorCoprodPoly,
      MvPolynomial.aeval_X, map_sum, map_mul, map_pow]
    rw [Finset.sum_eq_single (i : ℕ)]
    · rw [Nat.sub_self, xiPoly_zero, map_one, map_one, one_pow, one_mul, xiPoly_coe_pnat]; simp
    · intro j hj hne; rw [Finset.mem_range] at hj
      have hpos : 0 < (i : ℕ) - j := by omega
      rw [xiPoly_of_pos p hpos]; let idx : ℕ+ := ⟨(i : ℕ) - j, hpos⟩
      change (MvPolynomial.aeval _ (MvPolynomial.rename _ (MvPolynomial.X idx))) ^ (p ^ j) * _ = 0
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, Sum.elim_inl, Pi.zero_apply,
        zero_pow (pow_ne_zero j hp_pos.ne'), zero_mul]
    · simp
  · change milnorCounitLeft p (milnorCoprod p (tauCoalg p k)) = tauCoalg p k
    rw [milnorCoprod_tauCoalg, map_add, map_sum, milnorCounitLeft_gen_inl, zero_add,
      Finset.sum_eq_single k]
    · rw [Nat.sub_self, xiPoly_zero, map_one, one_pow, one_smul, milnorCounitLeft_gen_inr]
    · intro j hj hne; rw [Finset.mem_range] at hj
      have hpos : 0 < k - j := by omega
      rw [Algebra.smul_def, map_pow, map_mul, map_pow, milnorCounitLeft_algebraMap,
        xiPoly_of_pos p hpos]
      let idx : ℕ+ := ⟨k - j, hpos⟩
      change algebraMap _ _ (MvPolynomial.aeval _
        (MvPolynomial.rename _ (MvPolynomial.X idx))) ^ (p ^ j) * _ = 0
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, Sum.elim_inl, Pi.zero_apply, map_zero,
        zero_pow (pow_ne_zero j hp_pos.ne'), zero_mul]
    · simp

/-- **Right counitality of Milnor's coproduct**: $(\mathrm{id} \otimes \varepsilon) \circ \psi =
\mathrm{id}$. -/
theorem milnorCoprod_counit_right (p : ℕ) :
    (milnorCounitRight p).comp (milnorCoprod p) = RingHom.id (DualSteenrodCoalg p) := by
  refine ExtAlg.ringHom_ext (fun f ↦ ?_) (fun k ↦ ?_)
  · rw [RingHom.comp_apply, RingHom.id_apply, milnorCoprod_algebraMap,
      milnorCounitRight_algebraMap]
    congr 1
    let evR : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p) →ₐ[ZMod p] MvPolynomial ℕ+ (ZMod p) :=
      MvPolynomial.aeval (Sum.elim MvPolynomial.X 0)
    change (evR.comp (milnorCoprodPoly p)) f = AlgHom.id (ZMod p) _ f
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) f
    simp only [AlgHom.comp_apply, AlgHom.id_apply, evR, milnorCoprodPoly,
      MvPolynomial.aeval_X, map_sum, map_mul, map_pow]
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, pow_zero, pow_one, xiPoly_zero, map_one, map_one, mul_one,
        xiPoly_coe_pnat]; simp
    · intro j _ hne; have hpos := Nat.pos_of_ne_zero hne
      rw [xiPoly_of_pos p hpos]; let idx : ℕ+ := ⟨j, hpos⟩
      change _ * (MvPolynomial.aeval _ (MvPolynomial.rename _ (MvPolynomial.X idx))) = 0
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, Sum.elim_inr, Pi.zero_apply, mul_zero]
    · simp
  · change milnorCounitRight p (milnorCoprod p (tauCoalg p k)) = tauCoalg p k
    rw [milnorCoprod_tauCoalg, map_add, map_sum, milnorCounitRight_gen_inl,
      Finset.sum_eq_zero, add_zero]
    intro j _; rw [Algebra.smul_def, map_mul, milnorCounitRight_gen_inr, mul_zero]

end Papers.arxiv_2001_02138
end
