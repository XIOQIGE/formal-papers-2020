module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasadini Mahapatra, Arpit Chandan Swain,
   Divya Singh, "Wavelet Sets and Generalized Scaling Sets on Vilenkin Group", arXiv:2008.06185,
   https://arxiv.org/abs/2008.06185. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_06185.CompactVilenkin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Locally Compact Vilenkin Group $G$, Subgroups $U_l, U, H$, Dilations, and Radix Enumeration

This module formalizes the algebraic and radix structure of the locally compact Vilenkin group $G$
(and its dual group $G^*$) from Section 2.1 ("The Vilenkin Group", `main.tex:137-220`) of
Mahapatra, Swain, and Singh, *Wavelet Sets and Generalized Scaling Sets on Vilenkin Group*
(`arXiv:2008.06185v1`).

## Main declarations

- `Papers.arxiv_2008_06185.LcVilenkinGroup`: the locally compact Vilenkin group $G$ (and dual
  group $G^*$) of left-bounded $\mathbb{Z}$-indexed sequences over $\mathrm{ZMod}\, p$.
- `Papers.arxiv_2008_06185.nhdSubgroup`, `Papers.arxiv_2008_06185.unitSubgroup`,
  `Papers.arxiv_2008_06185.discreteSubgroup`: the subgroup filtration
  $U_l = \{x \in G : x_j = 0 \text{ for } j \le l\}$, compact open unit subgroup $U = U_0$, and
  discrete subgroup $H = \{x \in G : x_j = 0 \text{ for } j > 0\}$ (also representing $U_l^*$,
  $U^*$, and $H^\perp$ on $G^*$).
- `Papers.arxiv_2008_06185.projU`, `Papers.arxiv_2008_06185.projH`,
  `Papers.arxiv_2008_06185.toVilenkinGroup`, `Papers.arxiv_2008_06185.ofVilenkinGroup`:
  direct-sum projections onto $U$ and $H$ ($\rho : G^* \to U^*$ and $l : G^* \to H^\perp$) and
  canonical bridge between $U$ and `Vilenkin.Group (constBase p)`.
- `Papers.arxiv_2008_06185.shiftAut`, `Papers.arxiv_2008_06185.dilate`: the shift automorphism
  $(Ax)_j = x_{j+1}$ (and $B$ on $G^*$) and its integer powers $A^n, B^n$.
- `Papers.arxiv_2008_06185.hElem`, `Papers.arxiv_2008_06185.deltaElem`,
  `Papers.arxiv_2008_06185.natLambda`, `Papers.arxiv_2008_06185.vilenkinLambda`,
  `Papers.arxiv_2008_06185.cylinderCoset`, `Papers.arxiv_2008_06185.decompEquiv`:
  enumeration $h_{[\alpha]} \in H$ (and $\omega_{[\alpha]} \in H^\perp$) for
  $\alpha \in \mathbb{N}$, evaluation map $\lambda : G \to \mathbb{R}$, cosets
  $U_{n,\alpha} = A^{-n}(h_{[\alpha]}) \oplus A^{-n}(U)$, and direct-sum decomposition
  `ℕ × Vilenkin.Group (constBase p) ≃ LcVilenkinGroup p`.
-/

public section

namespace Papers.arxiv_2008_06185

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. The Locally Compact Vilenkin Group $G$ and Subgroups $U_l, U, H$ -/

/-- The locally compact Vilenkin group $G$ (and dual group $G^*$) associated with base $p$:
two-sided sequences $x = (x_j)_{j \in \mathbb{Z}}$ with $x_j \in \mathrm{ZMod}\, p$ and $x_j = 0$
for all $j < k(x)$ (`main.tex:145-153`, `170-174`). -/
@[ext]
structure LcVilenkinGroup (p : ℕ) where
  /-- Coordinate sequence $j \mapsto x_j \in \mathrm{ZMod}\, p$. -/
  toFun : ℤ → ZMod p
  /-- Left-bounded support condition: $\exists k \in \mathbb{Z}, \forall j < k, x_j = 0$. -/
  exists_lower_bound' : ∃ k : ℤ, ∀ j < k, toFun j = 0

instance (p : ℕ) : CoeFun (LcVilenkinGroup p) (fun _ ↦ ℤ → ZMod p) where
  coe := LcVilenkinGroup.toFun

theorem LcVilenkinGroup.exists_lower_bound {p : ℕ} (x : LcVilenkinGroup p) :
    ∃ k : ℤ, ∀ j < k, x j = 0 :=
  x.exists_lower_bound'

instance (p : ℕ) : AddCommGroup (LcVilenkinGroup p) where
  zero := ⟨0, 0, fun _ _ ↦ rfl⟩
  add x y :=
    ⟨x.toFun + y.toFun, by
      rcases x.exists_lower_bound with ⟨kx, hkx⟩
      rcases y.exists_lower_bound with ⟨ky, hky⟩
      refine ⟨min kx ky, fun j hj ↦ ?_⟩
      change x j + y j = 0
      rw [hkx j (lt_of_lt_of_le hj (min_le_left _ _)),
        hky j (lt_of_lt_of_le hj (min_le_right _ _)), add_zero]⟩
  neg x :=
    ⟨-x.toFun, by
      rcases x.exists_lower_bound with ⟨kx, hkx⟩
      refine ⟨kx, fun j hj ↦ ?_⟩
      change -x j = 0
      rw [hkx j hj, neg_zero]⟩
  sub x y :=
    ⟨x.toFun - y.toFun, by
      rcases x.exists_lower_bound with ⟨kx, hkx⟩
      rcases y.exists_lower_bound with ⟨ky, hky⟩
      refine ⟨min kx ky, fun j hj ↦ ?_⟩
      change x j - y j = 0
      rw [hkx j (lt_of_lt_of_le hj (min_le_left _ _)),
        hky j (lt_of_lt_of_le hj (min_le_right _ _)), sub_zero]⟩
  nsmul n x :=
    ⟨n • x.toFun, by
      rcases x.exists_lower_bound with ⟨kx, hkx⟩
      refine ⟨kx, fun j hj ↦ ?_⟩
      change n • x j = 0
      rw [hkx j hj, nsmul_zero]⟩
  zsmul n x :=
    ⟨n • x.toFun, by
      rcases x.exists_lower_bound with ⟨kx, hkx⟩
      refine ⟨kx, fun j hj ↦ ?_⟩
      change n • x j = 0
      rw [hkx j hj, zsmul_zero]⟩
  add_assoc a b c := by ext j; exact add_assoc (a j) (b j) (c j)
  zero_add a := by ext j; exact zero_add (a j)
  add_zero a := by ext j; exact add_zero (a j)
  add_comm a b := by ext j; exact add_comm (a j) (b j)
  neg_add_cancel a := by ext j; exact neg_add_cancel (a j)
  sub_eq_add_neg a b := by ext j; exact sub_eq_add_neg (a j) (b j)
  nsmul_zero a := by ext j; exact zero_nsmul (a j)
  nsmul_succ n a := by ext j; exact succ_nsmul (a j) n
  zsmul_zero' a := by ext j; exact zero_zsmul (a j)
  zsmul_succ' n a := by ext j; exact SubNegMonoid.zsmul_succ' n (a j)
  zsmul_neg' n a := by ext j; exact SubNegMonoid.zsmul_neg' n (a j)

@[simp, grind =]
theorem LcVilenkinGroup.zero_apply (p : ℕ) (j : ℤ) : (0 : LcVilenkinGroup p) j = 0 := by rfl

@[simp, grind =]
theorem LcVilenkinGroup.add_apply {p : ℕ} (x y : LcVilenkinGroup p) (j : ℤ) :
    (x + y) j = x j + y j := by rfl

@[simp, grind =]
theorem LcVilenkinGroup.neg_apply {p : ℕ} (x : LcVilenkinGroup p) (j : ℤ) :
    (-x) j = -x j := by rfl

@[simp, grind =]
theorem LcVilenkinGroup.sub_apply {p : ℕ} (x y : LcVilenkinGroup p) (j : ℤ) :
    (x - y) j = x j - y j := by rfl

@[simp, grind =]
theorem LcVilenkinGroup.sum_apply {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → LcVilenkinGroup p)
    (j : ℤ) : (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-- The subgroup $U_l = \{(x_j) \in G : x_j = 0 \text{ for } j \le l\}$ (`main.tex:156`). -/
def nhdSubgroup (p : ℕ) (l : ℤ) : AddSubgroup (LcVilenkinGroup p) where
  carrier := {x : LcVilenkinGroup p | ∀ j ≤ l, x j = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy j hj := by simp [hx j hj, hy j hj]
  neg_mem' {x} hx j hj := by simp [hx j hj]

@[simp, grind =]
theorem mem_nhdSubgroup_iff {p : ℕ} {l : ℤ} {x : LcVilenkinGroup p} :
    x ∈ nhdSubgroup p l ↔ ∀ j ≤ l, x j = 0 := by
  rfl

theorem nhdSubgroup_antitone (p : ℕ) : Antitone (nhdSubgroup p) :=
  fun _ _ h₁₂ _ hx j hj ↦ hx j (hj.trans h₁₂)

/-- The compact open unit subgroup $U = U_0 = \{(x_j) \in G : x_j = 0 \text{ for } j \le 0\}$
(and $U^*$ on $G^*$, `main.tex:165`). -/
def unitSubgroup (p : ℕ) : AddSubgroup (LcVilenkinGroup p) :=
  nhdSubgroup p 0

theorem unitSubgroup_def (p : ℕ) : unitSubgroup p = nhdSubgroup p 0 := by rfl

@[simp, grind =]
theorem mem_unitSubgroup_iff {p : ℕ} {x : LcVilenkinGroup p} :
    x ∈ unitSubgroup p ↔ ∀ j ≤ 0, x j = 0 := by
  rfl

/-- The discrete subgroup $H = \{(x_j) \in G : x_j = 0 \text{ for } j > 0\}$ (and $H^\perp$ on
$G^*$, `main.tex:183`). -/
def discreteSubgroup (p : ℕ) : AddSubgroup (LcVilenkinGroup p) where
  carrier := {x : LcVilenkinGroup p | ∀ j > 0, x j = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy j hj := by simp [hx j hj, hy j hj]
  neg_mem' {x} hx j hj := by simp [hx j hj]

@[simp, grind =]
theorem mem_discreteSubgroup_iff {p : ℕ} {x : LcVilenkinGroup p} :
    x ∈ discreteSubgroup p ↔ ∀ j > 0, x j = 0 := by
  rfl

theorem disjoint_discreteSubgroup_unitSubgroup (p : ℕ) :
    Disjoint (discreteSubgroup p) (unitSubgroup p) := by
  rw [AddSubgroup.disjoint_def]
  intro x hxH hxU
  ext j
  rcases le_or_gt j 0 with hj | hj
  · exact mem_unitSubgroup_iff.mp hxU j hj
  · exact mem_discreteSubgroup_iff.mp hxH j hj

/-! ### 2. Direct-Sum Projections $\rho : G^* \to U^*$ and $l : G^* \to H^\perp$ -/

/-- Projection onto $U = U_0$ (which is also the map $\rho : G^* \to U^*$ in Section 4,
`main.tex:557`), setting coordinates $j \le 0$ to $0$. -/
def projU (p : ℕ) : LcVilenkinGroup p →+ LcVilenkinGroup p where
  toFun x :=
    ⟨fun j ↦ if j ≤ 0 then 0 else x j,
      ⟨1, fun j hj ↦ by
        have hle : j ≤ 0 := by omega
        simp [hle]⟩⟩
  map_zero' := by ext j; simp
  map_add' x y := by ext j; by_cases hj : j ≤ 0 <;> simp [hj]

@[simp, grind =]
theorem projU_apply {p : ℕ} (x : LcVilenkinGroup p) (j : ℤ) :
    projU p x j = if j ≤ 0 then 0 else x j := by rfl

theorem projU_mem_unitSubgroup {p : ℕ} (x : LcVilenkinGroup p) :
    projU p x ∈ unitSubgroup p := by
  rw [mem_unitSubgroup_iff]
  intro j hj
  simp [hj]

/-- Projection onto $H$ (which is also the map $l : G^* \to H^\perp$ in Section 4,
`main.tex:557`), setting coordinates $j > 0$ to $0$. -/
def projH (p : ℕ) : LcVilenkinGroup p →+ LcVilenkinGroup p where
  toFun x :=
    ⟨fun j ↦ if j ≤ 0 then x j else 0, by
      rcases x.exists_lower_bound with ⟨k, hk⟩
      refine ⟨k, fun j hj ↦ ?_⟩
      by_cases hle : j ≤ 0
      · simp [hle, hk j hj]
      · simp [hle]⟩
  map_zero' := by ext j; simp
  map_add' x y := by ext j; by_cases hj : j ≤ 0 <;> simp [hj]

@[simp, grind =]
theorem projH_apply {p : ℕ} (x : LcVilenkinGroup p) (j : ℤ) :
    projH p x j = if j ≤ 0 then x j else 0 := by rfl

theorem projH_mem_discreteSubgroup {p : ℕ} (x : LcVilenkinGroup p) :
    projH p x ∈ discreteSubgroup p := by
  rw [mem_discreteSubgroup_iff]
  intro j hj
  simp [not_le.mpr hj]

@[simp]
theorem projU_add_projH {p : ℕ} (x : LcVilenkinGroup p) :
    projU p x + projH p x = x := by
  ext j
  by_cases hj : j ≤ 0 <;> simp [hj]

@[simp]
theorem projH_add_projU {p : ℕ} (x : LcVilenkinGroup p) :
    projH p x + projU p x = x := by
  rw [add_comm, projU_add_projH]

@[simp]
theorem projU_eq_self_of_mem {p : ℕ} {x : LcVilenkinGroup p} (hx : x ∈ unitSubgroup p) :
    projU p x = x := by
  ext j
  by_cases hj : j ≤ 0
  · simp [hj, mem_unitSubgroup_iff.mp hx j hj]
  · simp [hj]

@[simp]
theorem projH_eq_zero_of_mem {p : ℕ} {x : LcVilenkinGroup p} (hx : x ∈ unitSubgroup p) :
    projH p x = 0 := by
  ext j
  by_cases hj : j ≤ 0
  · simp [hj, mem_unitSubgroup_iff.mp hx j hj]
  · simp [hj]

@[simp]
theorem projH_eq_self_of_mem {p : ℕ} {x : LcVilenkinGroup p} (hx : x ∈ discreteSubgroup p) :
    projH p x = x := by
  ext j
  by_cases hj : j ≤ 0
  · simp [hj]
  · simp [hj, mem_discreteSubgroup_iff.mp hx j (not_le.mp hj)]

@[simp]
theorem projU_eq_zero_of_mem {p : ℕ} {x : LcVilenkinGroup p} (hx : x ∈ discreteSubgroup p) :
    projU p x = 0 := by
  ext j
  by_cases hj : j ≤ 0
  · simp [hj]
  · simp [hj, mem_discreteSubgroup_iff.mp hx j (not_le.mp hj)]

@[simp]
theorem projU_idem {p : ℕ} (x : LcVilenkinGroup p) :
    projU p (projU p x) = projU p x :=
  projU_eq_self_of_mem (projU_mem_unitSubgroup x)

@[simp]
theorem projH_idem {p : ℕ} (x : LcVilenkinGroup p) :
    projH p (projH p x) = projH p x :=
  projH_eq_self_of_mem (projH_mem_discreteSubgroup x)

theorem projU_add_of_mem_discreteSubgroup {p : ℕ} (x : LcVilenkinGroup p)
    {h : LcVilenkinGroup p} (hh : h ∈ discreteSubgroup p) :
    projU p (x + h) = projU p x := by
  rw [map_add, projU_eq_zero_of_mem hh, add_zero]

theorem projU_sub_of_mem_discreteSubgroup {p : ℕ} (x : LcVilenkinGroup p)
    {h : LcVilenkinGroup p} (hh : h ∈ discreteSubgroup p) :
    projU p (x - h) = projU p x := by
  rw [map_sub, projU_eq_zero_of_mem hh, sub_zero]

theorem sub_projU_mem_discreteSubgroup {p : ℕ} (x : LcVilenkinGroup p) :
    x - projU p x ∈ discreteSubgroup p := by
  have h : x - projU p x = projH p x := by
    rw [sub_eq_iff_eq_add, projH_add_projU]
  rw [h]
  exact projH_mem_discreteSubgroup x

theorem projU_eq_iff_sub_mem_discreteSubgroup {p : ℕ} (x y : LcVilenkinGroup p) :
    projU p x = projU p y ↔ x - y ∈ discreteSubgroup p := by
  constructor
  · intro h
    have hsub : x - y = projH p x - projH p y := by
      calc
        x - y = (projU p x + projH p x) - (projU p y + projH p y) := by
          rw [projU_add_projH, projU_add_projH]
        _ = projH p x - projH p y := by rw [h]; abel
    rw [hsub]
    exact (discreteSubgroup p).sub_mem (projH_mem_discreteSubgroup x) (projH_mem_discreteSubgroup y)
  · intro h
    have h0 : projU p (x - y) = 0 := projU_eq_zero_of_mem h
    rwa [map_sub, sub_eq_zero] at h0

/-! ### 3. Bridge Between $U$ and `Vilenkin.Group (fun _ ↦ p)` -/

/-- Constant base sequence $k \mapsto p$ for `Vilenkin.Group`. -/
abbrev constBase (p : ℕ) : ℕ → ℕ := fun _ ↦ p

@[simp]
theorem radix_constBase (p k : ℕ) : Vilenkin.radix (constBase p) k = p ^ k := by
  induction k with
  | zero => simp [Vilenkin.radix_zero]
  | succ k ih => simp [Vilenkin.radix_succ, ih, pow_succ']

/-- Map from `LcVilenkinGroup p` to `Vilenkin.Group (constBase p)` extracting coordinates
$j \ge 1$ via $k \mapsto x_{k+1}$. -/
def toVilenkinGroup (p : ℕ) : LcVilenkinGroup p →+ Vilenkin.Group (constBase p) where
  toFun x k := x (k + 1 : ℤ)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem toVilenkinGroup_apply {p : ℕ} (x : LcVilenkinGroup p) (k : ℕ) :
    toVilenkinGroup p x k = x (k + 1 : ℤ) := by rfl

/-- Embedding of `Vilenkin.Group (constBase p)` into `LcVilenkinGroup p` as the subgroup
$U = U_0$. -/
def ofVilenkinGroup (p : ℕ) : Vilenkin.Group (constBase p) →+ LcVilenkinGroup p where
  toFun g :=
    ⟨fun j ↦ if 1 ≤ j then g (j - 1).toNat else 0,
      ⟨1, fun j hj ↦ by simp [not_le.mpr hj]⟩⟩
  map_zero' := by ext j; simp
  map_add' g₁ g₂ := by
    ext j
    by_cases hj : 1 ≤ j <;> simp [hj]

@[simp, grind =]
theorem ofVilenkinGroup_apply {p : ℕ} (g : Vilenkin.Group (constBase p)) (j : ℤ) :
    ofVilenkinGroup p g j = if 1 ≤ j then g (j - 1).toNat else 0 := by rfl

@[grind =]
theorem ofVilenkinGroup_apply_nat_succ {p : ℕ} (g : Vilenkin.Group (constBase p)) (k : ℕ) :
    ofVilenkinGroup p g (k + 1 : ℤ) = g k := by
  have hk : (1 : ℤ) ≤ (k + 1 : ℤ) := by omega
  rw [ofVilenkinGroup_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  congr 1
  omega

theorem ofVilenkinGroup_mem_unitSubgroup {p : ℕ} (g : Vilenkin.Group (constBase p)) :
    ofVilenkinGroup p g ∈ unitSubgroup p := by
  rw [mem_unitSubgroup_iff]
  intro j hj
  rw [ofVilenkinGroup_apply]
  have hnot : ¬ (1 : ℤ) ≤ j := by omega
  simp [hnot]

@[simp]
theorem toVilenkinGroup_ofVilenkinGroup {p : ℕ} (g : Vilenkin.Group (constBase p)) :
    toVilenkinGroup p (ofVilenkinGroup p g) = g := by
  ext k
  rw [toVilenkinGroup_apply, ofVilenkinGroup_apply_nat_succ]

@[simp]
theorem ofVilenkinGroup_toVilenkinGroup {p : ℕ} (x : LcVilenkinGroup p) :
    ofVilenkinGroup p (toVilenkinGroup p x) = projU p x := by
  ext j
  rw [ofVilenkinGroup_apply, projU_apply]
  by_cases hj : j ≤ 0
  · have hnot : ¬ (1 : ℤ) ≤ j := by omega
    simp [hj, hnot]
  · have hle : (1 : ℤ) ≤ j := by omega
    have hnat : ((j - 1).toNat : ℤ) + 1 = j := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
      toVilenkinGroup_apply, hnat]

theorem ofVilenkinGroup_toVilenkinGroup_of_mem {p : ℕ} {x : LcVilenkinGroup p}
    (hx : x ∈ unitSubgroup p) :
    ofVilenkinGroup p (toVilenkinGroup p x) = x := by
  rw [ofVilenkinGroup_toVilenkinGroup, projU_eq_self_of_mem hx]

@[simp]
theorem toVilenkinGroup_projU {p : ℕ} (x : LcVilenkinGroup p) :
    toVilenkinGroup p (projU p x) = toVilenkinGroup p x := by
  ext k
  have hk : ¬ ((k : ℤ) + 1 ≤ 0) := by omega
  simp [hk]

@[simp]
theorem toVilenkinGroup_projH {p : ℕ} (x : LcVilenkinGroup p) :
    toVilenkinGroup p (projH p x) = 0 := by
  ext k
  have hk : ¬ ((k : ℤ) + 1 ≤ 0) := by omega
  simp [hk]

/-! ### 4. Shift Automorphism $A$ ($B$ on $G^*$) and Dilation Powers $A^n, B^n$ -/

/-- The dilation automorphism $(A^n x)_j = x_{j+n}$ on `LcVilenkinGroup p` (representing both $A^n$
on $G$ and $B^n$ on $G^*$, `main.tex:183`, `192`). -/
def dilate (p : ℕ) (n : ℤ) : LcVilenkinGroup p ≃+ LcVilenkinGroup p where
  toFun x :=
    ⟨fun j ↦ x (j + n), by
      rcases x.exists_lower_bound with ⟨k, hk⟩
      exact ⟨k - n, fun j hj ↦ hk (j + n) (by omega)⟩⟩
  invFun x :=
    ⟨fun j ↦ x (j - n), by
      rcases x.exists_lower_bound with ⟨k, hk⟩
      exact ⟨k + n, fun j hj ↦ hk (j - n) (by omega)⟩⟩
  left_inv x := by ext j; change x (j - n + n) = x j; rw [sub_add_cancel]
  right_inv x := by ext j; change x (j + n - n) = x j; rw [add_sub_cancel_right]
  map_add' _ _ := rfl

/-- The single-step dilation automorphism $A$ ($(Ax)_j = x_{j+1}$, and $B$ on $G^*$,
`main.tex:183`). -/
def shiftAut (p : ℕ) : LcVilenkinGroup p ≃+ LcVilenkinGroup p :=
  dilate p 1

@[simp, grind =]
theorem dilate_apply {p : ℕ} (n : ℤ) (x : LcVilenkinGroup p) (j : ℤ) :
    dilate p n x j = x (j + n) := by rfl

@[simp, grind =]
theorem dilate_symm (p : ℕ) (n : ℤ) :
    (dilate p n).symm = dilate p (-n) := by
  ext x j
  change x (j - n) = x (j + -n)
  rw [sub_eq_add_neg]

@[simp, grind =]
theorem shiftAut_apply {p : ℕ} (x : LcVilenkinGroup p) (j : ℤ) :
    shiftAut p x j = x (j + 1) := by rfl

@[simp, grind =]
theorem shiftAut_symm_apply {p : ℕ} (x : LcVilenkinGroup p) (j : ℤ) :
    (shiftAut p).symm x j = x (j - 1) := by rfl

@[simp]
theorem dilate_zero (p : ℕ) (x : LcVilenkinGroup p) :
    dilate p 0 x = x := by
  ext j; simp

theorem dilate_add (p : ℕ) (m n : ℤ) (x : LcVilenkinGroup p) :
    dilate p (m + n) x = dilate p m (dilate p n x) := by
  ext j
  simp [add_assoc, add_comm m n]

@[simp]
theorem dilate_neg_apply_dilate (p : ℕ) (n : ℤ) (x : LcVilenkinGroup p) :
    dilate p (-n) (dilate p n x) = x := by
  rw [← dilate_add, neg_add_cancel, dilate_zero]

@[simp]
theorem dilate_apply_dilate_neg (p : ℕ) (n : ℤ) (x : LcVilenkinGroup p) :
    dilate p n (dilate p (-n) x) = x := by
  rw [← dilate_add, add_neg_cancel, dilate_zero]

theorem mem_nhdSubgroup_dilate_iff {p : ℕ} (n l : ℤ) (x : LcVilenkinGroup p) :
    dilate p n x ∈ nhdSubgroup p l ↔ x ∈ nhdSubgroup p (l + n) := by
  simp only [mem_nhdSubgroup_iff, dilate_apply]
  constructor
  · intro h j hj
    have := h (j - n) (by omega)
    rwa [sub_add_cancel] at this
  · intro h j hj
    exact h (j + n) (by omega)

theorem image_dilate_nhdSubgroup (p : ℕ) (n l : ℤ) :
    dilate p n '' (nhdSubgroup p l : Set (LcVilenkinGroup p)) =
      (nhdSubgroup p (l - n) : Set (LcVilenkinGroup p)) := by
  ext x
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_nhdSubgroup_dilate_iff, sub_add_cancel]
    exact hy
  · intro hx
    refine ⟨dilate p (-n) x, ?_, dilate_apply_dilate_neg p n x⟩
    rwa [mem_nhdSubgroup_dilate_iff]

theorem preimage_dilate_nhdSubgroup (p : ℕ) (n l : ℤ) :
    dilate p n ⁻¹' (nhdSubgroup p l : Set (LcVilenkinGroup p)) =
      (nhdSubgroup p (l + n) : Set (LcVilenkinGroup p)) := by
  ext x
  exact mem_nhdSubgroup_dilate_iff n l x

/-! ### 5. Elements $h_{[\alpha]}$, Evaluation $\lambda$, and Cylinders $U_{n,\alpha}$ -/

/-- The element $h_{[\alpha]} \in H$ (and $\omega_{[\alpha]} \in H^\perp$ on $G^*$) corresponding to
$\alpha \in \mathbb{N}$ (`main.tex:192`). -/
def hElem (p : ℕ) (α : ℕ) : LcVilenkinGroup p where
  toFun j :=
    if j ≤ 0 ∧ (-j).toNat ≤ α then
      (Vilenkin.digit (constBase p) α (-j).toNat : ZMod p)
    else 0
  exists_lower_bound' := ⟨-(α : ℤ), fun j hj ↦ by
    refine ite_eq_right_iff.mpr ?_
    rintro ⟨_, h2⟩
    omega⟩

theorem hElem_mem_discreteSubgroup (p : ℕ) (α : ℕ) :
    hElem p α ∈ discreteSubgroup p := by
  rw [mem_discreteSubgroup_iff]
  intro j hj
  change (if j ≤ 0 ∧ (-j).toNat ≤ α then _ else 0) = 0
  refine ite_eq_right_iff.mpr ?_
  rintro ⟨h1, _⟩
  omega

theorem hElem_apply_of_pos (p : ℕ) (α : ℕ) {j : ℤ} (hj : 0 < j) :
    hElem p α j = 0 :=
  mem_discreteSubgroup_iff.mp (hElem_mem_discreteSubgroup p α) j hj

theorem hElem_apply_of_nonpos {p : ℕ} (hp : 2 ≤ p) (α : ℕ) {j : ℤ} (hj : j ≤ 0) :
    hElem p α j = (Vilenkin.digit (constBase p) α (-j).toNat : ZMod p) := by
  change (if j ≤ 0 ∧ (-j).toNat ≤ α then _ else 0) = _
  by_cases hle : (-j).toNat ≤ α
  · simp [hj, hle]
  · simp only [hj, hle, and_false, ↓reduceIte]
    have hlt2 : α < 2 ^ (-j).toNat :=
      lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    have hlt : α < Vilenkin.radix (constBase p) (-j).toNat :=
      lt_of_lt_of_le hlt2 (Vilenkin.two_pow_le_radix (fun _ ↦ hp) _)
    rw [Vilenkin.digit_eq_zero_of_lt hlt, Nat.cast_zero]

@[simp, grind =]
theorem hElem_zero (p : ℕ) : hElem p 0 = 0 := by
  ext j
  change (if j ≤ 0 ∧ (-j).toNat ≤ 0 then _ else 0) = 0
  split_ifs with h
  · simp [Vilenkin.digit_zero]
  · rfl

/-- The coordinate element $\delta_l = B^{-1}\omega_{[l]} \in U^*$ having $1$-st coordinate $l$ and
all other coordinates $0$ (`main.tex:355`, `563`). -/
def deltaElem (p : ℕ) (l : ZMod p) : LcVilenkinGroup p where
  toFun j := if j = 1 then l else 0
  exists_lower_bound' := ⟨1, fun j hj ↦ by
    have hne : j ≠ 1 := by omega
    simp [hne]⟩

@[simp, grind =]
theorem deltaElem_apply (p : ℕ) (l : ZMod p) (j : ℤ) :
    deltaElem p l j = if j = 1 then l else 0 := by rfl

@[simp]
theorem deltaElem_zero (p : ℕ) : deltaElem p 0 = 0 := by
  ext j; simp

theorem deltaElem_add (p : ℕ) (l₁ l₂ : ZMod p) :
    deltaElem p (l₁ + l₂) = deltaElem p l₁ + deltaElem p l₂ := by
  ext j
  by_cases hj : j = 1 <;> simp [hj]

theorem deltaElem_neg (p : ℕ) (l : ZMod p) :
    deltaElem p (-l) = -deltaElem p l := by
  ext j
  by_cases hj : j = 1 <;> simp [hj]

theorem deltaElem_mem_unitSubgroup (p : ℕ) (l : ZMod p) :
    deltaElem p l ∈ unitSubgroup p := by
  rw [mem_unitSubgroup_iff]
  intro j hj
  rw [deltaElem_apply]
  have hne : j ≠ 1 := by omega
  simp [hne]

theorem dilate_neg_one_hElem_of_lt {p : ℕ} (hp : 2 ≤ p) {l : ℕ} (hl : l < p) :
    dilate p (-1) (hElem p l) = deltaElem p (l : ZMod p) := by
  ext j
  rw [dilate_apply, deltaElem_apply]
  by_cases hj : j = 1
  · subst hj
    simp only [↓reduceIte, show (1 + -1 : ℤ) = 0 by ring, hElem_apply_of_nonpos hp l le_rfl]
    simp [Vilenkin.digit_def, Nat.mod_eq_of_lt hl]
  · simp only [hj, ↓reduceIte]
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hle : j + -1 ≤ 0 := by omega
      have hpos : 0 < (-(j + -1)).toNat := by omega
      rw [hElem_apply_of_nonpos hp l hle]
      have hlt_rad : l < Vilenkin.radix (constBase p) (-(j + -1)).toNat := by
        rw [radix_constBase]
        exact lt_of_lt_of_le hl (Nat.le_self_pow hpos.ne' p)
      rw [Vilenkin.digit_eq_zero_of_lt hlt_rad, Nat.cast_zero]
    · exact hElem_apply_of_pos p l (by omega)

/-- Integer base-$p$ evaluation $\sum_{m=0}^\infty (x_{-m}).\mathrm{val} \cdot p^m \in \mathbb{N}$
of the $H$-part of $x \in G$. -/
noncomputable def natLambda (p : ℕ) (x : LcVilenkinGroup p) : ℕ :=
  ∑' m : ℕ, (x (-(m : ℤ))).val * p ^ m

theorem hasFiniteSupport_natLambda_term {p : ℕ} (x : LcVilenkinGroup p) :
    (Function.support fun m : ℕ ↦ (x (-(m : ℤ))).val * p ^ m).Finite := by
  rcases x.exists_lower_bound with ⟨k, hk⟩
  refine (Set.finite_le_nat (-k).toNat).subset fun m hm ↦ ?_
  by_contra hnot
  apply hm
  have hlt : -(m : ℤ) < k := by
    have : (-k).toNat < m := not_le.mp hnot
    omega
  simp [hk (-(m : ℤ)) hlt]

theorem natLambda_eq_sum_range {p : ℕ} (x : LcVilenkinGroup p) (N : ℕ)
    (hN : ∀ j ≤ -(N : ℤ), x j = 0) :
    natLambda p x = ∑ m ∈ Finset.range N, (x (-(m : ℤ))).val * p ^ m := by
  rw [natLambda, tsum_eq_sum]
  intro m hm
  rw [Finset.mem_range, not_lt] at hm
  have hle : -(m : ℤ) ≤ -(N : ℤ) := by omega
  simp [hN (-(m : ℤ)) hle]

@[simp]
theorem natLambda_zero (p : ℕ) : natLambda p 0 = 0 := by
  simp [natLambda]

@[simp]
theorem natLambda_projH {p : ℕ} (x : LcVilenkinGroup p) :
    natLambda p (projH p x) = natLambda p x := by
  dsimp [natLambda]
  congr 1
  ext m
  have hm : -(m : ℤ) ≤ 0 := by omega
  simp [hm]

@[simp]
theorem natLambda_hElem {p : ℕ} (hp : 2 ≤ p) (α : ℕ) :
    natLambda p (hElem p α) = α := by
  have : Fact (1 < p) := ⟨lt_of_lt_of_le (by norm_num) hp⟩
  have hpos : ∀ k, 0 < constBase p k := fun _ ↦ lt_of_lt_of_le (by omega) hp
  set N := Nat.log 2 α + 1
  have hlt2 : α < 2 ^ N := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) α
  have hlt : α < Vilenkin.radix (constBase p) N :=
    lt_of_lt_of_le hlt2 (Vilenkin.two_pow_le_radix (fun _ ↦ hp) N)
  rw [natLambda_eq_sum_range (hElem p α) N]
  · conv_rhs => rw [← Vilenkin.sum_digit_mul_radix_eq hpos hlt]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : -(m : ℤ) ≤ 0 := by omega
    rw [hElem_apply_of_nonpos hp α hm, Int.neg_neg]
    have htoNat : (m : ℤ).toNat = m := Int.toNat_natCast m
    rw [htoNat, radix_constBase]
    have hdig : Vilenkin.digit (constBase p) α m < p :=
      Vilenkin.digit_lt (m := constBase p) (k := m) (hpos m) α
    rw [ZMod.val_natCast_of_lt hdig]
  · intro j hj
    have hle : j ≤ 0 := by omega
    rw [hElem_apply_of_nonpos hp α hle]
    have hge : N ≤ (-j).toNat := by omega
    have hlt' : α < Vilenkin.radix (constBase p) (-j).toNat :=
      lt_of_lt_of_le hlt (Vilenkin.radix_le_radix hpos hge)
    rw [Vilenkin.digit_eq_zero_of_lt hlt', Nat.cast_zero]

@[simp]
theorem hElem_natLambda {p : ℕ} (hp : 2 ≤ p) (x : LcVilenkinGroup p) :
    hElem p (natLambda p x) = projH p x := by
  have : NeZero p := ⟨by omega⟩
  have hpos : ∀ k, 0 < constBase p k := fun _ ↦ lt_of_lt_of_le (by omega) hp
  rcases x.exists_lower_bound with ⟨k, hk⟩
  set N := (-k).toNat + 1
  have hN : ∀ j ≤ -(N : ℤ), x j = 0 := fun j hj ↦ hk j (by omega)
  have hsum :
      natLambda p x =
        ∑ m ∈ Finset.range N, (x (-(m : ℤ))).val * Vilenkin.radix (constBase p) m := by
    rw [natLambda_eq_sum_range x N hN]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [radix_constBase]
  have hval_lt : ∀ i : ℕ, (x (-(i : ℤ))).val < constBase p i := fun i ↦ ZMod.val_lt _
  have hbound : ∀ r : ℕ,
      ∑ s ∈ Finset.range r, (x (-(s : ℤ))).val * Vilenkin.radix (constBase p) s <
        Vilenkin.radix (constBase p) r := by
    intro r
    induction r with
    | zero => simp [Vilenkin.radix_zero]
    | succ r ih =>
      rw [Finset.sum_range_succ, Vilenkin.radix_succ]
      have h1 := hval_lt r
      calc
        (∑ s ∈ Finset.range r, (x (-(s : ℤ))).val * Vilenkin.radix (constBase p) s) +
            (x (-(r : ℤ))).val * Vilenkin.radix (constBase p) r
          < Vilenkin.radix (constBase p) r +
              (x (-(r : ℤ))).val * Vilenkin.radix (constBase p) r :=
            Nat.add_lt_add_right ih _
        _ = ((x (-(r : ℤ))).val + 1) * Vilenkin.radix (constBase p) r := by ring
        _ ≤ constBase p r * Vilenkin.radix (constBase p) r :=
            Nat.mul_le_mul_right _ h1
  ext j
  by_cases hj : j ≤ 0
  · rw [projH_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj h, hElem_apply_of_nonpos hp _ hj]
    set m := (-j).toNat
    have hmj : -(m : ℤ) = j := by omega
    have hdig : ∀ r : ℕ, r ≤ N →
        ∀ i < r, Vilenkin.digit (constBase p)
          (∑ s ∈ Finset.range r, (x (-(s : ℤ))).val * Vilenkin.radix (constBase p) s) i =
            (x (-(i : ℤ))).val := by
      intro r
      induction r with
      | zero => intro _ i hi; simp at hi
      | succ r ihr =>
        intro hr i hi
        rw [Finset.sum_range_succ]
        have hbr := hbound r
        have hvr := hval_lt r
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [Vilenkin.digit_add_mul_radix_of_lt hpos hbr hvr hlt]
          exact ihr (Nat.le_of_succ_le hr) i hlt
        · exact Vilenkin.digit_add_mul_radix_self hpos hbr hvr
    by_cases hmN : m < N
    · rw [hsum, hdig N le_rfl m hmN, hmj, ZMod.natCast_zmod_val]
    · have hle : j ≤ -(N : ℤ) := by omega
      have hlt_N : natLambda p x < Vilenkin.radix (constBase p) N := by
        rw [hsum]
        exact hbound N
      have hlt_m : natLambda p x < Vilenkin.radix (constBase p) m :=
        lt_of_lt_of_le hlt_N (Vilenkin.radix_le_radix hpos (not_lt.mp hmN))
      rw [Vilenkin.digit_eq_zero_of_lt hlt_m, Nat.cast_zero, hN j hle]
  · rw [projH_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
      hElem_apply_of_pos p _ (not_le.mp hj)]

theorem hElem_natLambda_of_mem {p : ℕ} (hp : 2 ≤ p) {h : LcVilenkinGroup p}
    (hh : h ∈ discreteSubgroup p) :
    hElem p (natLambda p h) = h := by
  rw [hElem_natLambda hp, projH_eq_self_of_mem hh]

/-- Canonical bijection between $\mathbb{N}$ and the discrete subgroup $H$ (or $H^\perp$) via
$\alpha \mapsto h_{[\alpha]}$ (`main.tex:192`). -/
noncomputable def hElemEquiv (p : ℕ) (hp : 2 ≤ p) : ℕ ≃ discreteSubgroup p where
  toFun α := ⟨hElem p α, hElem_mem_discreteSubgroup p α⟩
  invFun h := natLambda p h.1
  left_inv α := natLambda_hElem hp α
  right_inv h := Subtype.ext (hElem_natLambda_of_mem hp h.2)

@[simp]
theorem hElemEquiv_apply (p : ℕ) (hp : 2 ≤ p) (α : ℕ) :
    (hElemEquiv p hp α : LcVilenkinGroup p) = hElem p α := by rfl

@[simp]
theorem hElemEquiv_symm_apply (p : ℕ) (hp : 2 ≤ p) (h : discreteSubgroup p) :
    (hElemEquiv p hp).symm h = natLambda p h.1 := by rfl

/-- The real evaluation map $\lambda : G \to \mathbb{R}$ defined by
$\lambda(x) = \sum_{j \in \mathbb{Z}} x_j p^{-j}$ (`main.tex:188-191`). -/
noncomputable def vilenkinLambda (p : ℕ) (x : LcVilenkinGroup p) : ℝ :=
  (natLambda p x : ℝ) + ∑' k : ℕ, ((x (k + 1 : ℤ)).val : ℝ) * ((p : ℝ) ^ (-(k + 1 : ℤ)))

theorem vilenkinLambda_nonneg (p : ℕ) (x : LcVilenkinGroup p) :
    0 ≤ vilenkinLambda p x :=
  add_nonneg (Nat.cast_nonneg _)
    (tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity))

@[simp]
theorem vilenkinLambda_of_mem_discreteSubgroup {p : ℕ} {h : LcVilenkinGroup p}
    (hh : h ∈ discreteSubgroup p) :
    vilenkinLambda p h = (natLambda p h : ℝ) := by
  have hzero : ∀ k : ℕ, ((h (k + 1 : ℤ)).val : ℝ) * ((p : ℝ) ^ (-(k + 1 : ℤ))) = 0 := by
    intro k
    have hk : h (k + 1 : ℤ) = 0 := mem_discreteSubgroup_iff.mp hh (k + 1 : ℤ) (by omega)
    simp [hk]
  rw [vilenkinLambda]
  simp_rw [hzero]
  simp

@[simp]
theorem vilenkinLambda_hElem {p : ℕ} (hp : 2 ≤ p) (α : ℕ) :
    vilenkinLambda p (hElem p α) = (α : ℝ) := by
  rw [vilenkinLambda_of_mem_discreteSubgroup (hElem_mem_discreteSubgroup p α), natLambda_hElem hp]

/-- The image of $H$ under $\lambda$ is the set of non-negative integers $\mathbb{Z}_+$
(`main.tex:192`). -/
theorem image_vilenkinLambda_discreteSubgroup {p : ℕ} (hp : 2 ≤ p) :
    vilenkinLambda p '' (discreteSubgroup p : Set (LcVilenkinGroup p)) =
      Set.range (Nat.cast : ℕ → ℝ) := by
  ext r
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_range]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨natLambda p h, (vilenkinLambda_of_mem_discreteSubgroup hh).symm⟩
  · rintro ⟨α, rfl⟩
    exact ⟨hElem p α, hElem_mem_discreteSubgroup p α, vilenkinLambda_hElem hp α⟩

/-- The cylinder coset $U_{n,\alpha} = A^{-n}(h_{[\alpha]}) \oplus A^{-n}(U)$ (`main.tex:218`). -/
def cylinderCoset (p : ℕ) (n α : ℕ) : Set (LcVilenkinGroup p) :=
  (fun x ↦ dilate p (-(n : ℤ)) (hElem p α) + x) ''
    (nhdSubgroup p n : Set (LcVilenkinGroup p))

theorem mem_cylinderCoset_iff {p : ℕ} (n α : ℕ) (x : LcVilenkinGroup p) :
    x ∈ cylinderCoset p n α ↔
      dilate p (n : ℤ) x - hElem p α ∈ unitSubgroup p := by
  simp only [cylinderCoset, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [map_add, dilate_apply_dilate_neg, add_sub_cancel_left, unitSubgroup_def,
      mem_nhdSubgroup_dilate_iff, zero_add]
    exact hu
  · intro hx
    refine ⟨x - dilate p (-(n : ℤ)) (hElem p α), ?_, add_sub_cancel _ _⟩
    rw [unitSubgroup_def] at hx
    have h1 : dilate p (n : ℤ) (x - dilate p (-(n : ℤ)) (hElem p α)) ∈ nhdSubgroup p 0 := by
      rwa [map_sub, dilate_apply_dilate_neg]
    rwa [mem_nhdSubgroup_dilate_iff, zero_add] at h1

@[simp]
theorem cylinderCoset_zero_right (p : ℕ) (n : ℕ) :
    cylinderCoset p n 0 = (nhdSubgroup p n : Set (LcVilenkinGroup p)) := by
  simp [cylinderCoset, map_zero]

/-- Canonical decomposition equivalence `ℕ × Vilenkin.Group (constBase p) ≃ LcVilenkinGroup p`
sending $(\alpha, g) \mapsto h_{[\alpha]} \oplus \iota_U(g)$. -/
noncomputable def decompEquiv (p : ℕ) (hp : 2 ≤ p) :
    ℕ × Vilenkin.Group (constBase p) ≃ LcVilenkinGroup p where
  toFun pair := hElem p pair.1 + ofVilenkinGroup p pair.2
  invFun x := (natLambda p x, toVilenkinGroup p x)
  left_inv := by
    rintro ⟨α, g⟩
    ext
    · dsimp
      have hproj : projH p (hElem p α + ofVilenkinGroup p g) = hElem p α := by
        rw [(projH p).map_add, projH_eq_self_of_mem (hElem_mem_discreteSubgroup p α),
          projH_eq_zero_of_mem (ofVilenkinGroup_mem_unitSubgroup g), add_zero]
      rw [← natLambda_projH, hproj, natLambda_hElem hp]
    · dsimp
      rw [(toVilenkinGroup p).map_add, toVilenkinGroup_ofVilenkinGroup]
      have hzero : toVilenkinGroup p (hElem p α) = 0 := by
        rw [← projH_eq_self_of_mem (hElem_mem_discreteSubgroup p α), toVilenkinGroup_projH]
      rw [hzero]
      simp
  right_inv x := by
    dsimp
    rw [hElem_natLambda hp, ofVilenkinGroup_toVilenkinGroup, projH_add_projU]

@[simp]
theorem decompEquiv_apply (p : ℕ) (hp : 2 ≤ p) (α : ℕ) (g : Vilenkin.Group (constBase p)) :
    decompEquiv p hp (α, g) = hElem p α + ofVilenkinGroup p g := by rfl

@[simp]
theorem decompEquiv_symm_apply (p : ℕ) (hp : 2 ≤ p) (x : LcVilenkinGroup p) :
    (decompEquiv p hp).symm x = (natLambda p x, toVilenkinGroup p x) := by rfl

end Papers.arxiv_2008_06185
