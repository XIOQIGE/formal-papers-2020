module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasadini Mahapatra, Arpit Chandan Swain,
   Divya Singh, "Wavelet Sets and Generalized Scaling Sets on Vilenkin Group", arXiv:2008.06185,
   https://arxiv.org/abs/2008.06185. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_06185.Plancherel

/-!
# Refinable Functions and Blocked Sets on Vilenkin Groups

This module formalizes the first half of Section 2.2 ("Wavelets on Vilenkin group",
`main.tex:216-287`) of Mahapatra, Swain, and Singh, *Wavelet Sets and Generalized Scaling Sets on
Vilenkin Group* (`arXiv:2008.06185v1`), including:

- **Definition 2.1 (`main.tex:239-248`)**: the refinement equation
  $\phi(x) = p \sum_{\alpha=0}^{p^n-1} a_\alpha \phi(Ax \ominus h_{[\alpha]})$, compactly supported
  refinable functions in $L^2_c(G)$, and the generalized Walsh polynomial refinement mask
  $m(\omega) = \sum_{\alpha=0}^{p^n-1} a_\alpha \overline{W_\alpha^*(\omega)}$.
- **Theorem 2.2 (`main.tex:260-272`, Farkov)**: the Fourier refinement identity
  $\widehat{\phi}(B\omega) = m(\omega)\widehat{\phi}(\omega)$, coefficient normalization
  $\sum_{\alpha=0}^{p^n-1} a_\alpha = 1$, support inclusion $\mathrm{supp}\,\phi \subset U_{1-n}$,
  infinite-product representation $\widehat{\phi}(\omega) = \prod_{j=1}^\infty m(B^{-j}\omega)$,
  modified Strang-Fix condition $\widehat{\phi}(h^*) = 0$ for $h^* \in H^\perp \setminus \{0\}$,
  and partition of unity $\sum_{h \in H} \phi(x \oplus h) = 1$ almost everywhere.
- **Definition 2.3 (`main.tex:278-287`, Farkov) and Printed-Operator Separation Witness**: the
  transition operator $T_p$ and blocked sets $M \subset U^*$ (both Farkov's canonical definition
  with $\delta_l = B^{-1}\omega_{[l]}$ and the printed formula with $B^{-l}\omega_{[l]}$),
  together with a concrete witness at $p = 3, n = 2$ separating the two operators.
-/

public section

namespace Papers.arxiv_2008_06185

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-! ### 1. Subgroup Annihilators, Cylinder Cosets $U_{n, \alpha}$, and Radix Dilations -/

/-- Character orthogonality $(U_L)^\perp = U_{-L}^*$: $\chi(x, \omega) = 1$ for $x \in U_L$ and
$\omega \in U_{-L}^*$. -/
theorem vilenkinPairing_eq_one_of_mem_nhdSubgroup {p : ℕ} {L : ℤ} {x ω : LcVilenkinGroup p}
    (hx : x ∈ nhdSubgroup p L) (hω : ω ∈ nhdSubgroup p (-L)) :
    vilenkinPairing p x ω = 1 := by
  have hx0 : dilate p L x ∈ unitSubgroup p := by
    rwa [unitSubgroup_def, mem_nhdSubgroup_dilate_iff, zero_add]
  have hω0 : dilate p (-L) ω ∈ unitSubgroup p := by
    rwa [unitSubgroup_def, mem_nhdSubgroup_dilate_iff, zero_add]
  conv_lhs => rw [← dilate_neg_apply_dilate p L x, vilenkinPairing_dilate]
  exact vilenkinPairing_eq_one_of_mem_unitSubgroup hx0 hω0

theorem toVilenkinGroup_mem_zeroCylinder_of_mem_nhdSubgroup {p : ℕ} {n : ℕ}
    {z : LcVilenkinGroup p} (hz : z ∈ nhdSubgroup p (n : ℤ)) :
    toVilenkinGroup p z ∈ Vilenkin.zeroCylinder (constBase p) n := by
  rw [Vilenkin.mem_zeroCylinder_iff]
  intro k hk; rw [toVilenkinGroup_apply]
  exact mem_nhdSubgroup_iff.mp hz ((k : ℤ) + 1) (by omega)

/-- For $\alpha < p^n$ and $z \in U_n^*$, $W_\alpha^*(z) = 1$. -/
theorem walshDual_eq_one_of_mem_nhdSubgroup {p : ℕ} (hp : 2 ≤ p) {n α : ℕ} (hα : α < p ^ n)
    {z : LcVilenkinGroup p} (hz : z ∈ nhdSubgroup p (n : ℤ)) :
    walshDual p α z = 1 := by
  rw [walshDual_eq_vilenkinFun hp]
  exact Vilenkin.vilenkinFun_eq_one_of_mem_zeroCylinder (fun _ ↦ hp) (by rwa [radix_constBase])
    (toVilenkinGroup_mem_zeroCylinder_of_mem_nhdSubgroup hz)

/-- For $\alpha < p^n$ and $z \in U_n^*$, $W_\alpha^*(\omega + z) = W_\alpha^*(\omega)$. -/
theorem walshDual_add_of_mem_nhdSubgroup {p : ℕ} (hp : 2 ≤ p) {n α : ℕ} (hα : α < p ^ n)
    (ω : LcVilenkinGroup p) {z : LcVilenkinGroup p} (hz : z ∈ nhdSubgroup p (n : ℤ)) :
    walshDual p α (ω + z) = walshDual p α ω := by
  have : NeZero p := ⟨by omega⟩
  rw [walshDual_def, vilenkinPairing_add_right, ← walshDual_def, ← walshDual_def,
    walshDual_eq_one_of_mem_nhdSubgroup hp hα hz, mul_one]

/-- Forward dilation of $h_{[\beta]}$ by $A$ ($B$ on $G^*$): $A h_{[\beta]} = h_{[p \beta]}$. -/
theorem dilate_one_hElem {p : ℕ} (hp : 2 ≤ p) (β : ℕ) :
    dilate p 1 (hElem p β) = hElem p (p * β) := by
  have hp0 : 0 < p := by omega
  ext j; rw [dilate_apply]
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [hElem_apply_of_nonpos hp β (by omega), hElem_apply_of_nonpos hp (p * β) (by omega)]
    set m := (-(j + 1)).toNat
    have hm : (-j).toNat = m + 1 := by omega
    rw [hm, Vilenkin.digit_def, Vilenkin.digit_def, Vilenkin.radix_succ]
    change (((β / Vilenkin.radix (constBase p) m) % p : ℕ) : ZMod p) =
      (((p * β / (p * Vilenkin.radix (constBase p) m)) % p : ℕ) : ZMod p)
    rw [Nat.mul_div_mul_left _ _ hp0]
  · rw [zero_add, hElem_apply_of_pos p β zero_lt_one, hElem_apply_of_nonpos hp (p * β) le_rfl]
    change (0 : ZMod p) = ((Vilenkin.digit (constBase p) (p * β) 0 : ℕ) : ZMod p)
    rw [Vilenkin.digit_def, Vilenkin.radix_zero, Nat.div_one, Nat.mul_mod_right, Nat.cast_zero]
  · rw [hElem_apply_of_pos p β (by omega), hElem_apply_of_pos p (p * β) hj]

/-- Iterated forward dilation of $h_{[\beta]}$: $A^k h_{[\beta]} = h_{[p^k \beta]}$. -/
theorem dilate_nat_hElem {p : ℕ} (hp : 2 ≤ p) (k β : ℕ) :
    dilate p (k : ℤ) (hElem p β) = hElem p (p ^ k * β) := by
  induction k generalizing β with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_comm (k : ℤ) 1, dilate_add, ih, dilate_one_hElem hp,
      pow_succ', mul_assoc]

/-- One-step inverse dilation of $h_{[\alpha]}$:
$B^{-1}\omega_{[\alpha]} = \delta_{\alpha \bmod p} + \omega_{[\alpha / p]}$. -/
theorem dilate_neg_one_hElem {p : ℕ} (hp : 2 ≤ p) (α : ℕ) :
    dilate p (-1) (hElem p α) = deltaElem p (α : ZMod p) + hElem p (α / p) := by
  have h1 := dilate_neg_one_ofVilenkinGroup_add_hElem hp 0 (α / p) (α % p) (Nat.mod_lt α (by omega))
  rw [map_zero, zero_add, Nat.mod_add_div] at h1
  rw [h1]; congr 1; ext j; rw [ofVilenkinGroup_apply, deltaElem_apply]
  by_cases hj1 : j = 1
  · subst hj1; simp [ZMod.natCast_mod]
  · rw [ite_eq_right hj1]
    by_cases hj : 1 ≤ j
    · rw [ite_eq_left hj]
      have hk : (j - 1).toNat = (j - 2).toNat + 1 := by omega
      rw [hk, consVilenkin_succ]; rfl
    · exact ite_eq_right hj

/-- Formula for the $U^*$-projection after inverse dilation $B^{-1}$:
$\rho(B^{-1}\omega) = \delta_{(\mathrm{projH}\,\omega)_0} + B^{-1}(\rho(\omega))$. -/
theorem projU_dilate_neg_one {p : ℕ} (hp : 2 ≤ p) (ω : LcVilenkinGroup p) :
    projU p (dilate p (-1) ω) =
      deltaElem p ((natLambda p ω : ℕ) : ZMod p) + dilate p (-1) (projU p ω) := by
  conv_lhs => rw [← projU_add_projH ω, ← hElem_natLambda hp ω]
  have harg : dilate p (-1) (projU p ω + hElem p (natLambda p ω)) =
      (deltaElem p ((natLambda p ω : ℕ) : ZMod p) + dilate p (-1) (projU p ω)) +
        hElem p (natLambda p ω / p) := by
    rw [map_add, dilate_neg_one_hElem hp]; abel
  rw [harg, projU_add_of_mem_discreteSubgroup _ (hElem_mem_discreteSubgroup p _)]
  refine projU_eq_self_of_mem ((unitSubgroup p).add_mem (deltaElem_mem_unitSubgroup p _) ?_)
  rw [unitSubgroup_def, mem_nhdSubgroup_dilate_iff, zero_add]
  exact nhdSubgroup_antitone p (by omega : (-1 : ℤ) ≤ 0)
    (by rw [← unitSubgroup_def]; exact projU_mem_unitSubgroup ω)

theorem natLambda_mod_eq_eval_zero {p : ℕ} (hp : 2 ≤ p) (ω : LcVilenkinGroup p) :
    natLambda p ω % p = (ω 0).val := by
  have h := congr_arg (fun x : LcVilenkinGroup p ↦ (x 0).val) (hElem_natLambda hp ω)
  rw [hElem_apply_of_nonpos hp _ le_rfl, show (-0 : ℤ).toNat = 0 by rfl,
    Vilenkin.digit_def, Vilenkin.radix_zero, Nat.div_one, projH_apply,
    ite_eq_left (le_refl 0), ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at h
  exact h

/-- Characterization of $U_{-k}$ ($k \in \mathbb{N}$) via `natLambda`:
$x \in U_{-k} \iff \mathrm{natLambda}\,p\,x < p^k$. -/
theorem mem_nhdSubgroup_neg_nat_iff_natLambda_lt {p : ℕ} (hp : 2 ≤ p) (k : ℕ)
    (x : LcVilenkinGroup p) :
    x ∈ nhdSubgroup p (-(k : ℤ)) ↔ natLambda p x < p ^ k := by
  constructor
  · intro hx
    rw [natLambda_eq_sum_range x k (fun j hj ↦ mem_nhdSubgroup_iff.mp hx j hj)]
    clear hx; induction k with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have hlt : (x (-(r : ℤ))).val < p := @ZMod.val_lt p ⟨by omega⟩ (x (-(r : ℤ)))
      calc (∑ m ∈ Finset.range r, (x (-(m : ℤ))).val * p ^ m) + (x (-(r : ℤ))).val * p ^ r
          < p ^ r + (x (-(r : ℤ))).val * p ^ r := Nat.add_lt_add_right ih _
        _ = ((x (-(r : ℤ))).val + 1) * p ^ r := by ring
        _ ≤ p * p ^ r := Nat.mul_le_mul_right _ hlt
  · intro hlt
    rw [mem_nhdSubgroup_iff]; intro j hj
    have hle0 : j ≤ 0 := by omega
    have hproj : x j = hElem p (natLambda p x) j := by
      rw [hElem_natLambda hp, projH_apply, ite_eq_left hle0]
    rw [hproj, hElem_apply_of_nonpos hp _ hle0]
    have hrad : natLambda p x < Vilenkin.radix (constBase p) (-j).toNat := by
      rw [radix_constBase]
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Vilenkin.digit_eq_zero_of_lt hrad, Nat.cast_zero]

/-- Characterization of `cylinderCoset p n α` via `natLambda` and `dilate`:
$x \in U_{n, \alpha} \iff \mathrm{natLambda}\,p\,(A^n x) = \alpha$. -/
theorem mem_cylinderCoset_iff_natLambda_dilate {p : ℕ} (hp : 2 ≤ p) (n α : ℕ)
    (x : LcVilenkinGroup p) :
    x ∈ cylinderCoset p n α ↔ natLambda p (dilate p (n : ℤ) x) = α := by
  rw [mem_cylinderCoset_iff, ← mem_cosetSet_iff_sub_mem_unitSubgroup hp, mem_cosetSet_iff]

theorem cylinderCoset_eq_preimage_dilate_cosetSet {p : ℕ} (hp : 2 ≤ p) (n α : ℕ) :
    cylinderCoset p n α = dilate p (n : ℤ) ⁻¹' cosetSet p α := by
  ext x; rw [Set.mem_preimage, mem_cosetSet_iff, mem_cylinderCoset_iff_natLambda_dilate hp]

theorem measurableSet_cylinderCoset {p : ℕ} (hp : 2 ≤ p) (n α : ℕ) :
    MeasurableSet (cylinderCoset p n α) := by
  rw [cylinderCoset_eq_preimage_dilate_cosetSet hp]
  exact (measurableSet_cosetSet hp α).preimage (measurable_dilate p (n : ℤ))

theorem disjoint_cylinderCoset {p : ℕ} (hp : 2 ≤ p) (n : ℕ) {α₁ α₂ : ℕ} (hne : α₁ ≠ α₂) :
    Disjoint (cylinderCoset p n α₁) (cylinderCoset p n α₂) := by
  rw [cylinderCoset_eq_preimage_dilate_cosetSet hp, cylinderCoset_eq_preimage_dilate_cosetSet hp]
  exact (disjoint_cosetSet hne).preimage _

theorem dilate_neg_hElem_mem_cylinderCoset (p n α : ℕ) :
    dilate p (-(n : ℤ)) (hElem p α) ∈ cylinderCoset p n α := by
  rw [mem_cylinderCoset_iff, dilate_apply_dilate_neg, sub_self]; exact (unitSubgroup p).zero_mem

theorem cylinderCoset_nonempty (p n α : ℕ) : (cylinderCoset p n α).Nonempty :=
  ⟨dilate p (-(n : ℤ)) (hElem p α), dilate_neg_hElem_mem_cylinderCoset p n α⟩

@[simp]
theorem lcVilenkinHaar_cylinderCoset {p : ℕ} (hp : 2 ≤ p) (n α : ℕ) :
    lcVilenkinHaar p hp (cylinderCoset p n α) = (p : ℝ≥0∞) ^ (-(n : ℤ)) := by
  rw [cylinderCoset_eq_preimage_dilate_cosetSet hp,
    lcVilenkinHaar_preimage_dilate hp (n : ℤ) (measurableSet_cosetSet hp α),
    lcVilenkinHaar_cosetSet hp α, mul_one]

theorem cylinderCoset_subset_unitSubgroup {p : ℕ} (hp : 2 ≤ p) {n α : ℕ} (hα : α < p ^ n) :
    cylinderCoset p n α ⊆ (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  intro x hx
  rw [mem_cylinderCoset_iff_natLambda_dilate hp] at hx
  rw [SetLike.mem_coe, unitSubgroup_def]
  have hdil : dilate p (n : ℤ) x ∈ nhdSubgroup p (-(n : ℤ)) := by
    rwa [mem_nhdSubgroup_neg_nat_iff_natLambda_lt hp n, hx]
  rwa [mem_nhdSubgroup_dilate_iff, neg_add_cancel] at hdil

/-- Partition of $U^*$ into the $p^n$ cylinder cosets $U_{n, \alpha}^*$ for $0 \le \alpha < p^n$. -/
theorem biUnion_cylinderCoset_range {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (⋃ α ∈ Finset.range (p ^ n), cylinderCoset p n α) =
      (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, mem_cylinderCoset_iff_natLambda_dilate hp,
    SetLike.mem_coe, unitSubgroup_def]
  have hiff : x ∈ nhdSubgroup p 0 ↔ natLambda p (dilate p (n : ℤ) x) < p ^ n := by
    rw [← mem_nhdSubgroup_neg_nat_iff_natLambda_lt hp n, mem_nhdSubgroup_dilate_iff,
      neg_add_cancel]
  rw [hiff]; exact ⟨fun ⟨α, hlt, hEq⟩ ↦ hEq.symm ▸ hlt, fun hlt ↦ ⟨_, hlt, rfl⟩⟩

theorem sub_mem_nhdSubgroup_of_mem_cylinderCoset {p : ℕ} {n α : ℕ}
    {x y : LcVilenkinGroup p} (hx : x ∈ cylinderCoset p n α) (hy : y ∈ cylinderCoset p n α) :
    x - y ∈ nhdSubgroup p (n : ℤ) := by
  rw [mem_cylinderCoset_iff, unitSubgroup_def] at hx hy
  have hsub := (nhdSubgroup p 0).sub_mem hx hy
  have hEq : (dilate p (n : ℤ) x - hElem p α) - (dilate p (n : ℤ) y - hElem p α) =
      dilate p (n : ℤ) (x - y) := by rw [map_sub]; abel
  rwa [hEq, mem_nhdSubgroup_dilate_iff, zero_add] at hsub

/-! ### 2. Definition 2.1: Refinement Mask and Compactly Supported Refinable Functions -/

/-- The refinement mask
$m(\omega) = \sum_{\alpha = 0}^{p^n - 1} a_\alpha \overline{W_\alpha^*(\omega)}$
of a refinement equation of order $n$ (`main.tex:245`, Definition 2.1). -/
noncomputable def refinementMask (p n : ℕ) (a : ℕ → ℂ) (ω : LcVilenkinGroup p) : ℂ :=
  ∑ α ∈ Finset.range (p ^ n), a α * star (walshDual p α ω)

theorem refinementMask_def (p n : ℕ) (a : ℕ → ℂ) (ω : LcVilenkinGroup p) :
    refinementMask p n a ω =
      ∑ α ∈ Finset.range (p ^ n), a α * star (walshDual p α ω) := by rfl

theorem measurable_refinementMask {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (a : ℕ → ℂ) :
    Measurable (refinementMask p n a) :=
  Finset.measurable_sum _ fun α _ ↦
    measurable_const.mul (continuous_star.measurable.comp (measurable_walshDual hp α))

@[simp]
theorem refinementMask_zero (p n : ℕ) (a : ℕ → ℂ) :
    refinementMask p n a 0 = ∑ α ∈ Finset.range (p ^ n), a α := by
  simp [refinementMask_def]

/-- $H^\perp$-periodicity of the refinement mask $m$: $m(\omega + h) = m(\omega)$ for
$h \in H^\perp$. -/
theorem refinementMask_add_of_mem_discreteSubgroup {p : ℕ} [NeZero p] (n : ℕ) (a : ℕ → ℂ)
    (ω : LcVilenkinGroup p) {h : LcVilenkinGroup p} (hh : h ∈ discreteSubgroup p) :
    refinementMask p n a (ω + h) = refinementMask p n a ω := by
  simp only [refinementMask_def]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [walshDual_add_of_mem_discreteSubgroup α ω hh]

@[simp]
theorem refinementMask_projU {p : ℕ} [NeZero p] (n : ℕ) (a : ℕ → ℂ) (ω : LcVilenkinGroup p) :
    refinementMask p n a (projU p ω) = refinementMask p n a ω := by
  conv_rhs => rw [← projU_add_projH ω]
  exact (refinementMask_add_of_mem_discreteSubgroup n a (projU p ω)
    (projH_mem_discreteSubgroup ω)).symm

/-- Step-function constancy of $m$ on cosets of $U_n^*$: for $z \in U_n^*$,
$m(\omega + z) = m(\omega)$. -/
theorem refinementMask_add_of_mem_nhdSubgroup {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (a : ℕ → ℂ)
    (ω : LcVilenkinGroup p) {z : LcVilenkinGroup p} (hz : z ∈ nhdSubgroup p (n : ℤ)) :
    refinementMask p n a (ω + z) = refinementMask p n a ω := by
  simp only [refinementMask_def]
  exact Finset.sum_congr rfl fun α hα ↦ by
    rw [walshDual_add_of_mem_nhdSubgroup hp (Finset.mem_range.mp hα) ω hz]

theorem refinementMask_eq_zero_eval_of_mem_nhdSubgroup {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (a : ℕ → ℂ)
    {z : LcVilenkinGroup p} (hz : z ∈ nhdSubgroup p (n : ℤ)) :
    refinementMask p n a z = refinementMask p n a 0 := by
  simpa using refinementMask_add_of_mem_nhdSubgroup hp n a 0 hz

/-- On each cylinder coset $U_{n, \alpha}^*$, the refinement mask $m$ is constant. -/
theorem refinementMask_const_on_cylinderCoset {p : ℕ} (hp : 2 ≤ p) (n α : ℕ) (a : ℕ → ℂ)
    {ω₁ ω₂ : LcVilenkinGroup p} (h₁ : ω₁ ∈ cylinderCoset p n α) (h₂ : ω₂ ∈ cylinderCoset p n α) :
    refinementMask p n a ω₁ = refinementMask p n a ω₂ := by
  have h := refinementMask_add_of_mem_nhdSubgroup hp n a ω₂
    (sub_mem_nhdSubgroup_of_mem_cylinderCoset h₁ h₂)
  rwa [add_sub_cancel] at h

/-- Because `refinementMask p n a` is $H^\perp$-periodic and constant on the $p^n$ cylinder cosets
$U_{n, \alpha}^*$ ($0 \le \alpha < p^n$), it takes at most $p^n$ values on $G^*$, so its nonzero
values are bounded below in norm by a uniform positive constant $c > 0$. -/
theorem exists_pos_le_norm_refinementMask {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (a : ℕ → ℂ) :
    ∃ c > (0 : ℝ), ∀ ω : LcVilenkinGroup p,
      refinementMask p n a ω ≠ 0 → c ≤ ‖refinementMask p n a ω‖ := by
  have : NeZero p := ⟨by omega⟩
  let S : Finset ℝ :=
    ((Finset.range (p ^ n)).image
      (fun α ↦ ‖refinementMask p n a (dilate p (-(n : ℤ)) (hElem p α))‖)).filter (0 < ·)
  have hmem_S : ∀ ω : LcVilenkinGroup p,
      refinementMask p n a ω ≠ 0 → ‖refinementMask p n a ω‖ ∈ S := fun ω hne ↦ by
    set α := natLambda p (dilate p (n : ℤ) (projU p ω))
    have hα_lt : α < p ^ n := by
      rw [← mem_nhdSubgroup_neg_nat_iff_natLambda_lt hp n, mem_nhdSubgroup_dilate_iff,
        neg_add_cancel, ← unitSubgroup_def]
      exact projU_mem_unitSubgroup ω
    have hEq : refinementMask p n a ω =
        refinementMask p n a (dilate p (-(n : ℤ)) (hElem p α)) := by
      rw [← refinementMask_projU n a ω]
      exact refinementMask_const_on_cylinderCoset hp n α a
        ((mem_cylinderCoset_iff_natLambda_dilate hp n α (projU p ω)).mpr rfl)
        (dilate_neg_hElem_mem_cylinderCoset p n α)
    rw [hEq] at hne ⊢
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨α, Finset.mem_range.mpr hα_lt, rfl⟩, norm_pos_iff.mpr hne⟩
  by_cases hS : S.Nonempty
  · exact ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2,
      fun ω hne ↦ Finset.min'_le S _ (hmem_S ω hne)⟩
  · exact ⟨1, zero_lt_one, fun ω hne ↦ absurd ⟨_, hmem_S ω hne⟩ hS⟩

/-- The pointwise refinement equation
$\phi(x) = p \sum_{\alpha = 0}^{p^n - 1} a_\alpha \phi(Ax \ominus h_{[\alpha]})$ (`main.tex:241`,
Definition 2.1). -/
def IsRefinableFun (p n : ℕ) (a : ℕ → ℂ) (φ : LcVilenkinGroup p → ℂ) : Prop :=
  ∀ x : LcVilenkinGroup p,
    φ x = (p : ℂ) * ∑ α ∈ Finset.range (p ^ n), a α * φ (dilate p 1 x - hElem p α)

/-- A compactly supported refinable function $\phi \in L^2_c(G)$ satisfying the refinement equation
of order $n$ with coefficients $a$ (`main.tex:239-242`, Definition 2.1). -/
def IsCompactlySupportedRefinable (p : ℕ) (hp : 2 ≤ p) (n : ℕ) (a : ℕ → ℂ)
    (φ : LcVilenkinGroup p → ℂ) : Prop :=
  MemLp φ 2 (lcVilenkinHaar p hp) ∧
    (∃ L : ℤ, ∀ x ∉ (nhdSubgroup p L : Set (LcVilenkinGroup p)), φ x = 0) ∧
    IsRefinableFun p n a φ

theorem isCompactlySupportedRefinable_iff {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (a : ℕ → ℂ)
    (φ : LcVilenkinGroup p → ℂ) :
    IsCompactlySupportedRefinable p hp n a φ ↔
      MemLp φ 2 (lcVilenkinHaar p hp) ∧
        (∃ L : ℤ, ∀ x ∉ (nhdSubgroup p L : Set (LcVilenkinGroup p)), φ x = 0) ∧
        IsRefinableFun p n a φ :=
  Iff.rfl

theorem IsCompactlySupportedRefinable.memLp {p : ℕ} {hp : 2 ≤ p} {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ) :
    MemLp φ 2 (lcVilenkinHaar p hp) :=
  hφ.1

theorem IsCompactlySupportedRefinable.refinable_eq {p : ℕ} {hp : 2 ≤ p} {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (x : LcVilenkinGroup p) :
    φ x = (p : ℂ) * ∑ α ∈ Finset.range (p ^ n), a α * φ (dilate p 1 x - hElem p α) :=
  hφ.2.2 x

/-- The $L^2(G)$ refinement equation
$\phi = \sum_{\alpha = 0}^{p^n - 1} p^{1/2} a_\alpha D_1 T_{h_{[\alpha]}} \phi$. -/
def IsRefinableL2 (p : ℕ) (hp : 2 ≤ p) (n : ℕ) (a : ℕ → ℂ)
    (φ : Lp ℂ 2 (lcVilenkinHaar p hp)) : Prop :=
  φ = ∑ α ∈ Finset.range (p ^ n),
    ((p : ℂ) * (dilateScale p 1)⁻¹ * a α) •
      dilateL2 p hp 1 (translateL2 p hp (hElem p α) φ)

theorem isRefinableL2_iff {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (a : ℕ → ℂ)
    (φ : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    IsRefinableL2 p hp n a φ ↔
      φ = ∑ α ∈ Finset.range (p ^ n),
        ((p : ℂ) * (dilateScale p 1)⁻¹ * a α) •
          dilateL2 p hp 1 (translateL2 p hp (hElem p α) φ) :=
  Iff.rfl

/-- Any $L^2(G)$ function vanishing outside a compact open subgroup $U_L$ belongs to $L^1(G)$. -/
theorem integrable_of_memLp_of_support_nhdSubgroup {p : ℕ} (hp : 2 ≤ p)
    {φ : LcVilenkinGroup p → ℂ} (hφ : MemLp φ 2 (lcVilenkinHaar p hp))
    {L : ℤ} (hsupp : ∀ x ∉ (nhdSubgroup p L : Set (LcVilenkinGroup p)), φ x = 0) :
    Integrable φ (lcVilenkinHaar p hp) := by
  have : Fact (lcVilenkinHaar p hp (nhdSubgroup p L : Set (LcVilenkinGroup p)) < ∞) :=
    ⟨by
      rw [lcVilenkinHaar_nhdSubgroup hp L]
      exact (ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top p) (-L)).lt_top⟩
  have hind : ((nhdSubgroup p L : Set (LcVilenkinGroup p)).indicator φ) = φ := by
    ext x
    by_cases hx : x ∈ (nhdSubgroup p L : Set (LcVilenkinGroup p))
    · exact Set.indicator_of_mem hx φ
    · rw [Set.indicator_of_notMem hx, hsupp x hx]
  rw [← hind, integrable_indicator_iff (measurableSet_nhdSubgroup p L)]
  exact (hφ.restrict (nhdSubgroup p L : Set (LcVilenkinGroup p))).integrable one_le_two

theorem integrable_of_isCompactlySupportedRefinable {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ) :
    Integrable φ (lcVilenkinHaar p hp) := by
  rcases hφ.2.1 with ⟨L, hL⟩; exact integrable_of_memLp_of_support_nhdSubgroup hp hφ.1 hL

/-- If $\phi$ vanishes outside $U_L$, then its integral Fourier transform $\widehat{\phi}$ is
constant on cosets of $U_{-L}^*$: $\widehat{\phi}(\omega + z) = \widehat{\phi}(\omega)$ for all
$z \in U_{-L}^*$. -/
theorem vilenkinFourier_add_of_support_nhdSubgroup {p : ℕ} (hp : 2 ≤ p) {L : ℤ}
    {φ : LcVilenkinGroup p → ℂ}
    (hsupp : ∀ x ∉ (nhdSubgroup p L : Set (LcVilenkinGroup p)), φ x = 0)
    (ω : LcVilenkinGroup p) {z : LcVilenkinGroup p} (hz : z ∈ nhdSubgroup p (-L)) :
    vilenkinFourier p hp φ (ω + z) = vilenkinFourier p hp φ ω := by
  have : NeZero p := ⟨by omega⟩
  rw [vilenkinFourier_def, vilenkinFourier_def]; congr 1; ext x
  by_cases hx : x ∈ nhdSubgroup p L
  · rw [vilenkinPairing_add_right, vilenkinPairing_eq_one_of_mem_nhdSubgroup hx hz, mul_one]
  · rw [hsupp x hx, zero_mul, zero_mul]

/-! ### 3. Theorem 2.2: Fourier Refinement Equation, Support, Infinite Product, Strang-Fix, and
Partition of Unity -/

private theorem vilenkinFourier_dilate_one_comp {p : ℕ} (hp : 2 ≤ p)
    {F : LcVilenkinGroup p → ℂ} (hF : Integrable F (lcVilenkinHaar p hp))
    (ω : LcVilenkinGroup p) :
    ∫ x, (p : ℂ) * F (dilate p 1 x) * star (vilenkinPairing p x (dilate p 1 ω))
        ∂lcVilenkinHaar p hp =
      vilenkinFourier p hp F ω := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpair : ∀ x : LcVilenkinGroup p,
      (p : ℂ) * F (dilate p 1 x) * star (vilenkinPairing p x (dilate p 1 ω)) =
        (p : ℂ) * (F (dilate p 1 x) * star (vilenkinPairing p (dilate p 1 x) ω)) := by
    intro x
    rw [← vilenkinPairing_dilate p 1 x ω, mul_assoc]
  simp_rw [hpair]
  rw [integral_const_mul]
  have hmeas_g : AEStronglyMeasurable
      (fun y : LcVilenkinGroup p ↦ F y * star (vilenkinPairing p y ω))
      (Measure.map (dilate p 1) (lcVilenkinHaar p hp)) := by
    rw [lcVilenkinHaar_map_dilate hp 1]
    exact (hF.aestronglyMeasurable.mul (continuous_star.measurable.comp
      (measurable_vilenkinPairing_left hp ω)).aestronglyMeasurable).smul_measure _
  rw [← integral_map (measurable_dilate p 1).aemeasurable hmeas_g,
    lcVilenkinHaar_map_dilate hp 1, integral_smul_measure,
    zpow_neg_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← mul_assoc, mul_inv_cancel₀ hp0, one_mul, ← vilenkinFourier_def]

/-- Fourier-domain refinement identity $\widehat{\phi}(B\omega) = m(\omega) \widehat{\phi}(\omega)$
for any compactly supported refinable function $\phi \in L^2_c(G)$ (`main.tex:267`, Theorem 2.2). -/
theorem vilenkinFourier_dilate_one_eq_refinementMask_mul {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    {a : ℕ → ℂ} {φ : LcVilenkinGroup p → ℂ}
    (hφ : IsCompactlySupportedRefinable p hp n a φ) (ω : LcVilenkinGroup p) :
    vilenkinFourier p hp φ (dilate p 1 ω) =
      refinementMask p n a ω * vilenkinFourier p hp φ ω := by
  have hint_φ : Integrable φ (lcVilenkinHaar p hp) :=
    integrable_of_isCompactlySupportedRefinable hp hφ
  have hint_tr : ∀ α : ℕ, Integrable (fun y ↦ φ (y - hElem p α)) (lcVilenkinHaar p hp) := fun α ↦ by
    simpa [sub_eq_add_neg] using hint_φ.comp_add_right (-hElem p α)
  have hint_term : ∀ α ∈ Finset.range (p ^ n),
      Integrable (fun x ↦ a α * ((p : ℂ) * φ (dilate p 1 x - hElem p α) *
        star (vilenkinPairing p x (dilate p 1 ω)))) (lcVilenkinHaar p hp) := by
    intro α _
    have hptop : (p : ℝ≥0∞) ^ (-1 : ℤ) ≠ ∞ :=
      ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top p) (-1)
    have hmp : MeasurePreserving (dilate p 1) (lcVilenkinHaar p hp)
        (((p : ℝ≥0∞) ^ (-1 : ℤ)) • lcVilenkinHaar p hp) :=
      ⟨measurable_dilate p 1, lcVilenkinHaar_map_dilate hp 1⟩
    have hcomp : Integrable (fun x ↦ φ (dilate p 1 x - hElem p α)) (lcVilenkinHaar p hp) :=
      memLp_one_iff_integrable.mp
        (((memLp_one_iff_integrable.mpr (hint_tr α)).smul_measure hptop).comp_measurePreserving hmp)
    refine ((hcomp.const_mul (p : ℂ)).mul_bdd (c := 1)
      (continuous_star.measurable.comp
        (measurable_vilenkinPairing_left hp (dilate p 1 ω))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)).const_mul (a α)
    change ‖star (vilenkinPairing p x (dilate p 1 ω))‖ ≤ 1
    rw [norm_star, norm_vilenkinPairing]
  have hpoint : (fun x ↦ φ x * star (vilenkinPairing p x (dilate p 1 ω))) =
      fun x ↦ ∑ α ∈ Finset.range (p ^ n), a α * ((p : ℂ) * φ (dilate p 1 x - hElem p α) *
        star (vilenkinPairing p x (dilate p 1 ω))) := by
    ext x; conv_lhs => rw [hφ.2.2 x]
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [vilenkinFourier_def, hpoint, integral_finsetSum _ hint_term]
  have hterm : ∀ α ∈ Finset.range (p ^ n),
      ∫ x, a α * ((p : ℂ) * φ (dilate p 1 x - hElem p α) *
          star (vilenkinPairing p x (dilate p 1 ω))) ∂lcVilenkinHaar p hp =
        a α * star (walshDual p α ω) * vilenkinFourier p hp φ ω := fun α _ ↦ by
    rw [integral_const_mul, vilenkinFourier_dilate_one_comp hp (hint_tr α) ω,
      vilenkinFourier_translate hp (hElem p α) φ ω, ← walshDual_def, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← refinementMask_def]

/-- Theorem 2.2, part 1 (`main.tex:263`): if $\phi \in L^2_c(G)$ is refinable and
$\widehat{\phi}(0) = 1$, then $\sum_{\alpha = 0}^{p^n - 1} a_\alpha = 1$. -/
theorem refinable_sum_coeff_eq_one {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (h0 : vilenkinFourier p hp φ 0 = 1) :
    ∑ α ∈ Finset.range (p ^ n), a α = 1 := by
  have h := vilenkinFourier_dilate_one_eq_refinementMask_mul hp hφ 0
  rw [map_zero, h0, mul_one, refinementMask_zero] at h; exact h.symm

theorem refinable_refinementMask_zero {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (h0 : vilenkinFourier p hp φ 0 = 1) :
    refinementMask p n a 0 = 1 := by
  rw [refinementMask_zero]; exact refinable_sum_coeff_eq_one hp hφ h0

/-- Theorem 2.2, part 2 (`main.tex:263`): any compactly supported solution $\phi \in L^2_c(G)$ of
the refinement equation of order $n$ satisfies $\mathrm{supp}\,\phi \subset U_{1-n}$, i.e.,
$\phi(x) = 0$ for all $x \notin U_{1-n}$. -/
theorem refinable_support_subset {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ) :
    ∀ x ∉ (nhdSubgroup p (1 - (n : ℤ)) : Set (LcVilenkinGroup p)), φ x = 0 := by
  rcases hφ.2.1 with ⟨L, hL⟩
  have hstep : ∀ (k : ℕ) (y : LcVilenkinGroup p) (j : ℤ),
      j ≤ L + (k : ℤ) → j ≤ 1 - (n : ℤ) → y j ≠ 0 → φ y = 0 := by
    intro k; induction k with
    | zero =>
      intro y j hjL _ hyj
      exact hL y fun hy ↦ hyj (mem_nhdSubgroup_iff.mp hy j (by omega))
    | succ k ih =>
      intro y j hjL hjn hyj; rw [hφ.2.2 y]
      suffices hsum : ∑ α ∈ Finset.range (p ^ n), a α * φ (dilate p 1 y - hElem p α) = 0 by
        rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hrad : α < Vilenkin.radix (constBase p) (-(j - 1)).toNat := by
        rw [radix_constBase]
        exact lt_of_lt_of_le (Finset.mem_range.mp hα) (Nat.pow_le_pow_right (by omega) (by omega))
      have hh0 : hElem p α (j - 1) = 0 := by
        rw [hElem_apply_of_nonpos hp α (by omega), Vilenkin.digit_eq_zero_of_lt hrad, Nat.cast_zero]
      have hcoord : (dilate p 1 y - hElem p α) (j - 1) ≠ 0 := by
        rwa [LcVilenkinGroup.sub_apply, dilate_apply, sub_add_cancel, hh0, sub_zero]
      rw [ih (dilate p 1 y - hElem p α) (j - 1) (by omega) (by omega) hcoord, mul_zero]
  intro x hx
  rw [SetLike.mem_coe, mem_nhdSubgroup_iff, not_forall] at hx
  rcases hx with ⟨j, hx⟩; rw [not_imp] at hx
  exact hstep (1 - (n : ℤ) - L).toNat x j (by omega) hx.1 hx.2

/-- If $\phi \in L^2_c(G)$ is refinable of order $n$, then $\phi(x) = 0$ for every $x \in G$ with
$\mathrm{natLambda}\,p\,x \ge p^n$. -/
theorem refinable_eq_zero_of_le_natLambda {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    {x : LcVilenkinGroup p} (hx : p ^ n ≤ natLambda p x) :
    φ x = 0 :=
  refinable_support_subset hp hφ x fun hmem ↦
    not_lt.mpr hx ((mem_nhdSubgroup_neg_nat_iff_natLambda_lt hp n x).mp
      (nhdSubgroup_antitone p (by omega : -(n : ℤ) ≤ 1 - (n : ℤ)) hmem))

/-- For any compactly supported refinable function $\phi \in L^2_c(G)$ of order $n$, its Fourier
transform $\widehat{\phi}$ is constant on cosets of $U_{n-1}^*$:
$\widehat{\phi}(\omega + z) = \widehat{\phi}(\omega)$ for all $z \in U_{n-1}^*$. -/
theorem refinable_vilenkinFourier_add_of_mem_nhdSubgroup {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    {a : ℕ → ℂ} {φ : LcVilenkinGroup p → ℂ}
    (hφ : IsCompactlySupportedRefinable p hp n a φ) (ω : LcVilenkinGroup p)
    {z : LcVilenkinGroup p} (hz : z ∈ nhdSubgroup p ((n : ℤ) - 1)) :
    vilenkinFourier p hp φ (ω + z) = vilenkinFourier p hp φ ω :=
  vilenkinFourier_add_of_support_nhdSubgroup hp (refinable_support_subset hp hφ) ω
    (by rwa [show -(1 - (n : ℤ)) = (n : ℤ) - 1 by ring])

theorem refinable_vilenkinFourier_eq_one_of_mem_nhdSubgroup {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    {a : ℕ → ℂ} {φ : LcVilenkinGroup p → ℂ}
    (hφ : IsCompactlySupportedRefinable p hp n a φ) (h0 : vilenkinFourier p hp φ 0 = 1)
    {z : LcVilenkinGroup p} (hz : z ∈ nhdSubgroup p ((n : ℤ) - 1)) :
    vilenkinFourier p hp φ z = 1 := by
  simpa [h0] using refinable_vilenkinFourier_add_of_mem_nhdSubgroup hp hφ 0 hz

/-- Finite-product telescoping identity for $\widehat{\phi}(\omega)$:
$\widehat{\phi}(\omega) = (\prod_{j=0}^{K-1} m(B^{-(j+1)}\omega)) \widehat{\phi}(B^{-K}\omega)$. -/
theorem refinable_fourier_eq_prod_mul {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (K : ℕ) (ω : LcVilenkinGroup p) :
    vilenkinFourier p hp φ ω =
      (∏ j ∈ Finset.range K, refinementMask p n a (dilate p (-((j : ℤ) + 1)) ω)) *
        vilenkinFourier p hp φ (dilate p (-(K : ℤ)) ω) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, Finset.prod_range_succ]
    have hstep :=
      vilenkinFourier_dilate_one_eq_refinementMask_mul hp hφ (dilate p (-((K : ℤ) + 1)) ω)
    have hdil : dilate p 1 (dilate p (-((K : ℤ) + 1)) ω) = dilate p (-(K : ℤ)) ω := by
      rw [← dilate_add]; congr 2; omega
    rw [hdil] at hstep; rw [hstep, Nat.cast_succ]; ring

/-- Eventually-constant finite-product formula for $\widehat{\phi}(\omega)$ (`main.tex:267`,
Theorem 2.2): for every $\omega \in G^*$, there exists $K_0 \in \mathbb{N}$ such that for all
$K \ge K_0$, $\widehat{\phi}(\omega) = \prod_{j=0}^{K-1} m(B^{-(j+1)}\omega)$ and
$m(B^{-(K+1)}\omega) = 1$. -/
theorem refinable_fourier_eq_prod {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (h0 : vilenkinFourier p hp φ 0 = 1) (ω : LcVilenkinGroup p) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀,
      vilenkinFourier p hp φ ω =
        (∏ j ∈ Finset.range K, refinementMask p n a (dilate p (-((j : ℤ) + 1)) ω)) ∧
      refinementMask p n a (dilate p (-((K : ℤ) + 1)) ω) = 1 := by
  rcases ω.exists_lower_bound with ⟨kω, hkω⟩
  refine ⟨((n : ℤ) - kω).toNat, fun K hK ↦ ?_⟩
  have hmem_K : dilate p (-(K : ℤ)) ω ∈ nhdSubgroup p ((n : ℤ) - 1) :=
    mem_nhdSubgroup_iff.mpr fun j hj ↦ by rw [dilate_apply]; exact hkω (j + -(K : ℤ)) (by omega)
  have hmem_K1 : dilate p (-((K : ℤ) + 1)) ω ∈ nhdSubgroup p (n : ℤ) :=
    mem_nhdSubgroup_iff.mpr fun j hj ↦ by
      rw [dilate_apply]; exact hkω (j + -((K : ℤ) + 1)) (by omega)
  exact ⟨by rw [refinable_fourier_eq_prod_mul hp hφ K ω,
      refinable_vilenkinFourier_eq_one_of_mem_nhdSubgroup hp hφ h0 hmem_K, mul_one],
    by rw [refinementMask_eq_zero_eval_of_mem_nhdSubgroup hp n a hmem_K1,
      refinable_refinementMask_zero hp hφ h0]⟩

/-- Infinite-product convergence `HasProd` for
$\widehat{\phi}(\omega) = \prod_{j=1}^\infty m(B^{-j}\omega)$ (`main.tex:267`, Theorem 2.2). -/
theorem refinable_hasProd_fourier {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (h0 : vilenkinFourier p hp φ 0 = 1) (ω : LcVilenkinGroup p) :
    HasProd (fun j : ℕ ↦ refinementMask p n a (dilate p (-((j : ℤ) + 1)) ω))
      (vilenkinFourier p hp φ ω) := by
  rcases refinable_fourier_eq_prod hp hφ h0 ω with ⟨K₀, hK₀⟩
  rw [(hK₀ K₀ le_rfl).1]
  refine hasProd_prod_of_ne_finset_one fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj; exact (hK₀ j hj).2

/-- Theorem 2.2, part 3 (`main.tex:267`): infinite product representation
$\prod_{j=1}^\infty m(B^{-j}\omega) = \widehat{\phi}(\omega)$. -/
theorem refinable_fourier_eq_tprod {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (h0 : vilenkinFourier p hp φ 0 = 1) (ω : LcVilenkinGroup p) :
    (∏' j : ℕ, refinementMask p n a (dilate p (-((j : ℤ) + 1)) ω)) =
      vilenkinFourier p hp φ ω :=
  (refinable_hasProd_fourier hp hφ h0 ω).tprod_eq

private noncomputable def periodizedRefinableOnU (p n : ℕ) (φ : LcVilenkinGroup p → ℂ)
    (ω : LcVilenkinGroup p) (g : Vilenkin.Group (constBase p)) : ℂ :=
  ∑ α ∈ Finset.range (p ^ n),
    φ (cosetEmbed p α g) * star (vilenkinPairing p (cosetEmbed p α g) ω)

private theorem memLp_periodizedRefinableOnU {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (ω : LcVilenkinGroup p) :
    MemLp (periodizedRefinableOnU p n φ ω) 2
      (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) := by
  classical
  have hφ_ω : MemLp (fun x ↦ φ x * star (vilenkinPairing p x ω)) 2 (lcVilenkinHaar p hp) :=
    hφ.1.mono (hφ.1.aestronglyMeasurable.mul
      (continuous_star.measurable.comp
        (measurable_vilenkinPairing_left hp ω)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by rw [norm_mul, norm_star, norm_vilenkinPairing, mul_one])
  have hrec : ∀ s : Finset ℕ,
      MemLp (fun g ↦ ∑ α ∈ s,
        φ (cosetEmbed p α g) * star (vilenkinPairing p (cosetEmbed p α g) ω)) 2
        (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      simp_rw [Finset.sum_insert hα]
      exact ((hφ_ω.restrict (cosetSet p α)).comp_measurePreserving
        (measurePreserving_cosetEmbed hp α)).add ih
  exact hrec (Finset.range (p ^ n))

private theorem inner_vilenkinL2_periodizedRefinableOnU {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    {a : ℕ → ℂ} {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (ω : LcVilenkinGroup p) (β : ℕ) :
    ⟪Vilenkin.vilenkinL2 (constBase p) (fun _ ↦ hp) β,
      (memLp_periodizedRefinableOnU hp hφ ω).toLp (periodizedRefinableOnU p n φ ω)⟫_ℂ =
        vilenkinFourier p hp φ (ω + hElem p β) := by
  have : NeZero p := ⟨by omega⟩
  have hint_φ : Integrable φ (lcVilenkinHaar p hp) :=
    integrable_of_isCompactlySupportedRefinable hp hφ
  have hint_prod : Integrable (fun x ↦ φ x * star (vilenkinPairing p x (ω + hElem p β)))
      (lcVilenkinHaar p hp) :=
    hint_φ.mul_bdd (c := 1)
      (continuous_star.measurable.comp
        (measurable_vilenkinPairing_left hp (ω + hElem p β))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        change ‖star (vilenkinPairing p x (ω + hElem p β))‖ ≤ 1
        rw [norm_star, norm_vilenkinPairing])
  rw [L2.inner_def]
  have hae : (fun g ↦ ⟪(Vilenkin.vilenkinL2 (constBase p) (fun _ ↦ hp) β g : ℂ),
        (((memLp_periodizedRefinableOnU hp hφ ω).toLp
          (periodizedRefinableOnU p n φ ω) : Lp ℂ 2 _) g : ℂ)⟫_ℂ)
        =ᵐ[Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)]
      fun g ↦ ∑ α ∈ Finset.range (p ^ n),
        φ (cosetEmbed p α g) * star (vilenkinPairing p (cosetEmbed p α g) ω) *
          star (Vilenkin.vilenkinFun (constBase p) β g) := by
    filter_upwards [Vilenkin.coeFn_vilenkinL2 (constBase p) (fun _ ↦ hp) β,
      (memLp_periodizedRefinableOnU hp hφ ω).coeFn_toLp] with g hg₁ hg₂
    have hg₁' : (Vilenkin.vilenkinL2 (constBase p) (fun _ ↦ hp) β g : ℂ) =
        Vilenkin.vilenkinFun (constBase p) β g := hg₁
    have hg₂' : (((memLp_periodizedRefinableOnU hp hφ ω).toLp
        (periodizedRefinableOnU p n φ ω) : Lp ℂ 2 _) g : ℂ) =
        periodizedRefinableOnU p n φ ω g := hg₂
    rw [hg₁', hg₂', RCLike.inner_apply, periodizedRefinableOnU, Finset.sum_mul, ← Complex.star_def]
  rw [integral_congr_ae hae, integral_finsetSum]
  · have hterm : ∀ α ∈ Finset.range (p ^ n),
        (∫ g, φ (cosetEmbed p α g) * star (vilenkinPairing p (cosetEmbed p α g) ω) *
            star (Vilenkin.vilenkinFun (constBase p) β g)
          ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) =
        ∫ x, (cosetSet p α).indicator
          (fun x ↦ φ x * star (vilenkinPairing p x (ω + hElem p β))) x ∂lcVilenkinHaar p hp := by
      intro α _
      rw [integral_indicator (measurableSet_cosetSet hp α), ← map_cosetEmbed_haarMeasure hp α]
      have hmeas : AEStronglyMeasurable
          (fun x : LcVilenkinGroup p ↦ φ x * star (vilenkinPairing p x (ω + hElem p β)))
          (Measure.map (cosetEmbed p α) (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp))) := by
        rw [map_cosetEmbed_haarMeasure hp α]; exact hint_prod.aestronglyMeasurable.restrict
      rw [integral_map (measurable_cosetEmbed p α).aemeasurable hmeas]; congr 1; ext g
      rw [vilenkinPairing_add_right, star_mul', ← walshG_def, walshG_cosetEmbed hp, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum (Finset.range (p ^ n))
      (fun α _ ↦ hint_prod.indicator (measurableSet_cosetSet hp α)), vilenkinFourier_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp
    by_cases hx : natLambda p x < p ^ n
    · rw [Finset.sum_eq_single (natLambda p x)]
      · exact Set.indicator_of_mem (by rw [mem_cosetSet_iff]) _
      · exact fun α _ hne ↦ Set.indicator_of_notMem (by rw [mem_cosetSet_iff]; exact hne.symm) _
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hx) hnot
    · rw [refinable_eq_zero_of_le_natLambda hp hφ (not_lt.mp hx), zero_mul]
      refine Finset.sum_eq_zero fun α hα ↦ Set.indicator_of_notMem ?_ _
      rw [mem_cosetSet_iff]; have := Finset.mem_range.mp hα; omega
  · intro α _
    have : IsProbabilityMeasure (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) :=
      Vilenkin.isProbabilityMeasure_haarMeasure (constBase p) (fun _ ↦ hp)
    have hmem : MemLp (fun g ↦ φ (cosetEmbed p α g)) 2
        (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) :=
      (hφ.1.restrict (cosetSet p α)).comp_measurePreserving (measurePreserving_cosetEmbed hp α)
    exact ((hmem.integrable one_le_two).mul_bdd (c := 1)
      ((continuous_star.measurable.comp (measurable_vilenkinPairing_left hp ω)).comp
        (measurable_cosetEmbed p α)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        change ‖star (vilenkinPairing p (cosetEmbed p α g) ω)‖ ≤ 1
        rw [norm_star, norm_vilenkinPairing])).mul_bdd (c := 1)
      (continuous_star.measurable.comp
        (Vilenkin.measurable_vilenkinFun (constBase p) β)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        change ‖star (Vilenkin.vilenkinFun (constBase p) β g)‖ ≤ 1
        rw [norm_star, Vilenkin.norm_vilenkinFun])

theorem summable_norm_vilenkinFourier_add_hElem_sq {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (ω : LcVilenkinGroup p) :
    Summable (fun β : ℕ ↦ ‖vilenkinFourier p hp φ (ω + hElem p β)‖ ^ 2) := by
  let Φ : Lp ℂ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) :=
    (memLp_periodizedRefinableOnU hp hφ ω).toLp (periodizedRefinableOnU p n φ ω)
  let b := Vilenkin.vilenkinHilbertBasis (constBase p) (fun _ ↦ hp)
  refine ((b.summable_inner_mul_inner Φ Φ).norm).congr fun β ↦ ?_
  dsimp [b]
  rw [Vilenkin.coe_vilenkinHilbertBasis, ← inner_conj_symm Φ,
    inner_vilenkinL2_periodizedRefinableOnU hp hφ ω β, ← Complex.star_def,
    norm_mul, norm_star, ← sq]

/-- Theorem 2.2, Property 1 (`main.tex:270`, modified Strang-Fix condition): for any compactly
supported refinable function $\phi \in L^2_c(G)$ with $\widehat{\phi}(0) = 1$,
$\widehat{\phi}(h^*) = 0$ for all $h^* \in H^\perp \setminus \{0\}$. -/
theorem refinable_strang_fix {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (h0 : vilenkinFourier p hp φ 0 = 1) {h : LcVilenkinGroup p}
    (hh : h ∈ discreteSubgroup p) (hne : h ≠ 0) :
    vilenkinFourier p hp φ h = 0 := by
  have : NeZero p := ⟨by omega⟩
  set β := natLambda p h
  have hβ_eq : hElem p β = h := hElem_natLambda_of_mem hp hh
  have hβ_pos : 0 < β := by
    by_contra hle; apply hne; rw [← hβ_eq, show β = 0 by omega, hElem_zero]
  have hscale : ∀ k : ℕ,
      vilenkinFourier p hp φ (hElem p (p ^ k * β)) = vilenkinFourier p hp φ (hElem p β) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show p ^ (k + 1) * β = p * (p ^ k * β) by rw [pow_succ']; ring,
        ← dilate_one_hElem hp (p ^ k * β), vilenkinFourier_dilate_one_eq_refinementMask_mul hp hφ]
      have h1 := refinementMask_add_of_mem_discreteSubgroup n a 0
        (hElem_mem_discreteSubgroup p (p ^ k * β))
      rw [zero_add, refinable_refinementMask_zero hp hφ h0] at h1
      rw [h1, one_mul, ih]
  have hinj : Function.Injective (fun k : ℕ ↦ p ^ k * β) := by
    refine StrictMono.injective (strictMono_nat_of_lt_succ fun k ↦ ?_)
    have hpow_pos : 0 < p ^ k * β := Nat.mul_pos (Nat.pow_pos (by omega)) hβ_pos
    calc p ^ k * β < 2 * (p ^ k * β) := by omega
      _ ≤ p * (p ^ k * β) := Nat.mul_le_mul_right _ hp
      _ = p ^ (k + 1) * β := by rw [pow_succ']; ring
  have hsum := (summable_norm_vilenkinFourier_add_hElem_sq hp hφ 0).comp_injective hinj
  have hterm : ((fun i : ℕ ↦ ‖vilenkinFourier p hp φ (0 + hElem p i)‖ ^ 2) ∘
      fun k : ℕ ↦ p ^ k * β) = fun _ : ℕ ↦ ‖vilenkinFourier p hp φ (hElem p β)‖ ^ 2 := by
    ext k; dsimp; rw [zero_add, hscale k]
  rw [hterm] at hsum
  rw [← hβ_eq]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_const_nhds_iff.mp
    hsum.tendsto_atTop_zero))

/-- Theorem 2.2, Property 2 (`main.tex:271`, partition of unity): for any compactly supported
refinable function $\phi \in L^2_c(G)$ with $\widehat{\phi}(0) = 1$,
$\sum_{\alpha \in \mathbb{N}} \phi(x + h_{[\alpha]}) = 1$ for almost every $x \in G$. -/
theorem refinable_partition_of_unity {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (h0 : vilenkinFourier p hp φ 0 = 1) :
    ∀ᵐ x ∂lcVilenkinHaar p hp, (∑' α : ℕ, φ (x + hElem p α)) = 1 := by
  let Φ : Lp ℂ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) :=
    (memLp_periodizedRefinableOnU hp hφ 0).toLp (periodizedRefinableOnU p n φ 0)
  let b := Vilenkin.vilenkinHilbertBasis (constBase p) (fun _ ↦ hp)
  have hΦ_eq : Φ = b 0 := by
    refine b.repr.injective (by
      ext β; rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]; dsimp [b]
      rw [Vilenkin.coe_vilenkinHilbertBasis, inner_vilenkinL2_periodizedRefinableOnU hp hφ 0,
        zero_add, Vilenkin.inner_vilenkinL2]
      by_cases hβ : β = 0
      · subst hβ; rw [hElem_zero, h0, ite_eq_left rfl]
      · have hne : hElem p β ≠ 0 := fun hEq ↦ hβ (by
          have := congr_arg (natLambda p) hEq; rwa [natLambda_hElem hp, natLambda_zero] at this)
        rw [refinable_strang_fix hp hφ h0 (hElem_mem_discreteSubgroup p β) hne, ite_eq_right hβ])
  have hae_U : ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
      periodizedRefinableOnU p n φ 0 g = 1 := by
    have hcoeΦ : (Φ : Vilenkin.Group (constBase p) → ℂ)
        =ᵐ[Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)] fun _ ↦ 1 := by
      rw [hΦ_eq]; dsimp [b]; rw [Vilenkin.coe_vilenkinHilbertBasis]
      filter_upwards [Vilenkin.coeFn_vilenkinL2 (constBase p) (fun _ ↦ hp) 0] with g hg
      rw [hg, Vilenkin.vilenkinFun_zero]
    filter_upwards [(memLp_periodizedRefinableOnU hp hφ 0).coeFn_toLp, hcoeΦ] with g hg₁ hg₂
    exact hg₁.symm.trans hg₂
  have hsum_coset : ∀ (γ : ℕ) (g : Vilenkin.Group (constBase p)),
      (∑' α : ℕ, φ (cosetEmbed p γ g + hElem p α)) = periodizedRefinableOnU p n φ 0 g := by
    intro γ g
    let eH : ℕ ≃ ℕ :=
      { toFun := fun α ↦ natLambda p (hElem p γ + hElem p α)
        invFun := fun β ↦ natLambda p (-hElem p γ + hElem p β)
        left_inv := fun α ↦ by
          dsimp; rw [hElem_natLambda_of_mem hp ((discreteSubgroup p).add_mem
            (hElem_mem_discreteSubgroup p γ) (hElem_mem_discreteSubgroup p α)),
            neg_add_cancel_left, natLambda_hElem hp]
        right_inv := fun β ↦ by
          dsimp; rw [hElem_natLambda_of_mem hp ((discreteSubgroup p).add_mem
            ((discreteSubgroup p).neg_mem (hElem_mem_discreteSubgroup p γ))
            (hElem_mem_discreteSubgroup p β)), add_neg_cancel_left, natLambda_hElem hp] }
    have hterm : ∀ α : ℕ, cosetEmbed p γ g + hElem p α = cosetEmbed p (eH α) g := fun α ↦ by
      rw [cosetEmbed_apply, cosetEmbed_apply]
      change hElem p γ + ofVilenkinGroup p g + hElem p α =
        hElem p (natLambda p (hElem p γ + hElem p α)) + ofVilenkinGroup p g
      rw [hElem_natLambda_of_mem hp ((discreteSubgroup p).add_mem
        (hElem_mem_discreteSubgroup p γ) (hElem_mem_discreteSubgroup p α))]; abel
    simp_rw [hterm]
    refine (Equiv.tsum_eq eH (fun β ↦ φ (cosetEmbed p β g))).trans ?_
    rw [tsum_eq_sum (s := Finset.range (p ^ n))]
    · simp [periodizedRefinableOnU]
    · intro β hβ; rw [Finset.mem_range, not_lt] at hβ
      exact refinable_eq_zero_of_le_natLambda hp hφ (by rwa [natLambda_cosetEmbed hp])
  rcases hφ.1.aestronglyMeasurable.aemeasurable with ⟨φ₀, hφ₀_meas, hφ₀_ae⟩
  have hφ₀_all : ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
      ∀ γ : ℕ, φ₀ (cosetEmbed p γ g) = φ (cosetEmbed p γ g) :=
    ae_all_iff.mpr fun γ ↦ (measurePreserving_cosetEmbed hp γ).quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae hφ₀_ae.symm)
  have hmeas_sum : Measurable (fun x : LcVilenkinGroup p ↦ ∑' α : ℕ, φ₀ (x + hElem p α)) :=
    Measurable.tsum fun α ↦ hφ₀_meas.comp (measurable_id.add measurable_const)
  have hae_φ₀ : ∀ᵐ x ∂lcVilenkinHaar p hp, (∑' α : ℕ, φ₀ (x + hElem p α)) = 1 := by
    refine (ae_lcVilenkinHaar_iff hp (hmeas_sum (measurableSet_singleton 1))).mpr fun γ ↦ ?_
    filter_upwards [hae_U, hφ₀_all] with g hg₁ hg₂
    have hEq : (∑' α : ℕ, φ₀ (cosetEmbed p γ g + hElem p α)) =
        ∑' α : ℕ, φ (cosetEmbed p γ g + hElem p α) := by
      congr 1; ext α
      have hcomm : cosetEmbed p γ g + hElem p α =
          cosetEmbed p (natLambda p (hElem p γ + hElem p α)) g := by
        rw [cosetEmbed_apply, cosetEmbed_apply, hElem_natLambda_of_mem hp
          ((discreteSubgroup p).add_mem (hElem_mem_discreteSubgroup p γ)
            (hElem_mem_discreteSubgroup p α))]; abel
      rw [hcomm, hg₂]
    exact hEq.trans ((hsum_coset γ g).trans hg₁)
  have hae_tr : ∀ α : ℕ,
      ∀ᵐ x ∂lcVilenkinHaar p hp, φ (x + hElem p α) = φ₀ (x + hElem p α) := fun α ↦
    (measurePreserving_add_right (lcVilenkinHaar p hp)
      (hElem p α)).quasiMeasurePreserving.ae_eq_comp hφ₀_ae
  filter_upwards [ae_all_iff.mpr hae_tr, hae_φ₀] with x hx₁ hx₂
  simp_rw [hx₁]; exact hx₂

/-- The indicator function $\mathbf{1}_U : G \to \mathbb{C}$ of the compact open unit subgroup
$U = U_0 \subseteq G$. -/
noncomputable def unitIndicatorFun (p : ℕ) (x : LcVilenkinGroup p) : ℂ :=
  (unitSubgroup p : Set (LcVilenkinGroup p)).indicator (fun _ ↦ (1 : ℂ)) x

theorem unitIndicatorFun_def (p : ℕ) (x : LcVilenkinGroup p) :
    unitIndicatorFun p x =
      (unitSubgroup p : Set (LcVilenkinGroup p)).indicator (fun _ ↦ (1 : ℂ)) x := by rfl

/-- Concrete witness for Definition 2.1 and Theorem 2.2: the unit-subgroup indicator
$\phi = \mathbf{1}_U = \mathrm{unitIndicatorFun}\, p$ is a compactly supported refinable
function of order $n = 1$ with constant coefficients $a_\alpha = p^{-1}$. -/
theorem isCompactlySupportedRefinable_unitIndicatorFun {p : ℕ} (hp : 2 ≤ p) :
    IsCompactlySupportedRefinable p hp 1 (fun _ ↦ (p : ℂ)⁻¹) (unitIndicatorFun p) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfin : lcVilenkinHaar p hp (unitSubgroup p : Set (LcVilenkinGroup p)) ≠ ∞ := by
    rw [lcVilenkinHaar_unitSubgroup]; exact ENNReal.one_ne_top
  refine ⟨memLp_indicator_const 2 (measurableSet_unitSubgroup p).nullMeasurableSet (1 : ℂ)
      (Or.inr hfin),
    ⟨0, fun x hx ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [unitIndicatorFun_def, Set.indicator_of_notMem]
    rwa [SetLike.mem_coe, unitSubgroup_def, ← SetLike.mem_coe]
  · simp_rw [unitIndicatorFun_def, pow_one, ← Finset.mul_sum, ← mul_assoc,
      mul_inv_cancel₀ hp0, one_mul]
    have hmem_iff : ∀ α : ℕ,
        dilate p 1 x - hElem p α ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) ↔
          x ∈ cylinderCoset p 1 α := fun α ↦ by
      rw [mem_cylinderCoset_iff, Nat.cast_one, SetLike.mem_coe]
    by_cases hx : x ∈ (unitSubgroup p : Set (LcVilenkinGroup p))
    · rw [Set.indicator_of_mem hx]
      have hx' := hx
      rw [← biUnion_cylinderCoset_range hp 1, pow_one, Set.mem_iUnion₂] at hx'
      rcases hx' with ⟨α₀, hα₀, hxα₀⟩
      rw [Finset.sum_eq_single α₀]
      · rw [Set.indicator_of_mem ((hmem_iff α₀).mpr hxα₀)]
      · intro α _ hne
        refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
        exact Set.disjoint_left.mp (disjoint_cylinderCoset hp 1 hne) ((hmem_iff α).mp hmem) hxα₀
      · exact fun hnot ↦ absurd hα₀ hnot
    · rw [Set.indicator_of_notMem hx, eq_comm]
      refine Finset.sum_eq_zero fun α hα ↦ Set.indicator_of_notMem (fun hmem ↦ hx ?_) _
      exact cylinderCoset_subset_unitSubgroup hp (by simpa using Finset.mem_range.mp hα)
        ((hmem_iff α).mp hmem)

@[simp]
theorem vilenkinFourier_unitIndicatorFun_zero {p : ℕ} (hp : 2 ≤ p) :
    vilenkinFourier p hp (unitIndicatorFun p) 0 = 1 := by
  rw [vilenkinFourier_def]
  simp_rw [vilenkinPairing_zero_right, star_one, mul_one, unitIndicatorFun_def]
  rw [integral_indicator_const (1 : ℂ) (measurableSet_unitSubgroup p),
    Measure.real, lcVilenkinHaar_unitSubgroup, ENNReal.toReal_one, one_smul]

/-! ### 4. Definition 2.3 — Blocked Sets and Printed-Operator Separation Witness for $T_p M$ -/

/-- The transition operator
$T_p M = \bigcup_{l=0}^{p-1} \{\delta_l + B^{-1}\omega : \omega \in M\}$
where $\delta_l = B^{-1}\omega_{[l]}$ (`main.tex:285`, Farkov [9, Definition 2]). -/
def tpOperator (p : ℕ) (M : Set (LcVilenkinGroup p)) : Set (LcVilenkinGroup p) :=
  ⋃ l ∈ Finset.range p, (fun ω ↦ deltaElem p (l : ZMod p) + dilate p (-1) ω) '' M

theorem tpOperator_def (p : ℕ) (M : Set (LcVilenkinGroup p)) :
    tpOperator p M =
      ⋃ l ∈ Finset.range p, (fun ω ↦ deltaElem p (l : ZMod p) + dilate p (-1) ω) '' M := by rfl

@[simp]
theorem mem_tpOperator_iff {p : ℕ} {M : Set (LcVilenkinGroup p)} {ξ : LcVilenkinGroup p} :
    ξ ∈ tpOperator p M ↔
      ∃ l < p, ∃ ω ∈ M, deltaElem p (l : ZMod p) + dilate p (-1) ω = ξ := by
  simp [tpOperator]

/-- The literally printed operator
$T_p^{\mathrm{printed}} M =
\bigcup_{l=0}^{p-1} \{B^{-l}\omega_{[l]} + B^{-1}\omega : \omega \in M\}$
from `main.tex:285` (with exponent $-l$ instead of $-1$). -/
def tpOperatorPrinted (p : ℕ) (M : Set (LcVilenkinGroup p)) : Set (LcVilenkinGroup p) :=
  ⋃ l ∈ Finset.range p, (fun ω ↦ dilate p (-(l : ℤ)) (hElem p l) + dilate p (-1) ω) '' M

theorem tpOperatorPrinted_def (p : ℕ) (M : Set (LcVilenkinGroup p)) :
    tpOperatorPrinted p M =
      ⋃ l ∈ Finset.range p, (fun ω ↦ dilate p (-(l : ℤ)) (hElem p l) + dilate p (-1) ω) '' M := by
  rfl

@[simp]
theorem mem_tpOperatorPrinted_iff {p : ℕ} {M : Set (LcVilenkinGroup p)} {ξ : LcVilenkinGroup p} :
    ξ ∈ tpOperatorPrinted p M ↔
      ∃ l < p, ∃ ω ∈ M, dilate p (-(l : ℤ)) (hElem p l) + dilate p (-1) ω = ξ := by
  simp [tpOperatorPrinted]

/-- Definition 2.3 (`main.tex:278-287`, Farkov [9, Definition 2]): A set $M \subset U^*$ is blocked
for the refinement mask $m$ of order $n$ if $M$ is a nonempty union of dual cylinder cosets
$U^*_{n-1, s}$ ($1 \le s \le p^{n-1} - 1$) not containing $U^*_{n-1, 0}$ and satisfies
$T_p M \subseteq M \cup \{\omega \in U^* : m(\omega) = 0\}$. -/
def IsBlockedSet (p n : ℕ) (a : ℕ → ℂ) (M : Set (LcVilenkinGroup p)) : Prop :=
  (∃ S ⊆ Finset.range (p ^ (n - 1)),
    S.Nonempty ∧ 0 ∉ S ∧ M = ⋃ s ∈ S, cylinderCoset p (n - 1) s) ∧
  tpOperator p M ⊆
    M ∪ {ω ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) | refinementMask p n a ω = 0}

theorem isBlockedSet_iff (p n : ℕ) (a : ℕ → ℂ) (M : Set (LcVilenkinGroup p)) :
    IsBlockedSet p n a M ↔
      (∃ S ⊆ Finset.range (p ^ (n - 1)),
        S.Nonempty ∧ 0 ∉ S ∧ M = ⋃ s ∈ S, cylinderCoset p (n - 1) s) ∧
      tpOperator p M ⊆
        M ∪ {ω ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) | refinementMask p n a ω = 0} :=
  Iff.rfl

theorem neZero_constBase {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : NeZero (constBase p k) :=
  ⟨by change p ≠ 0; omega⟩

/-- The literally printed variant of Definition 2.3 using `tpOperatorPrinted` (`main.tex:285`). -/
def IsBlockedSetPrinted (p n : ℕ) (a : ℕ → ℂ) (M : Set (LcVilenkinGroup p)) : Prop :=
  (∃ S ⊆ Finset.range (p ^ (n - 1)),
    S.Nonempty ∧ 0 ∉ S ∧ M = ⋃ s ∈ S, cylinderCoset p (n - 1) s) ∧
  tpOperatorPrinted p M ⊆
    M ∪ {ω ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) | refinementMask p n a ω = 0}

theorem IsBlockedSet.subset_unitSubgroup {p n : ℕ} (hp : 2 ≤ p) {a : ℕ → ℂ}
    {M : Set (LcVilenkinGroup p)} (hM : IsBlockedSet p n a M) :
    M ⊆ (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  rcases hM.1 with ⟨S, hS_sub, _, _, rfl⟩
  intro ω hω; rw [Set.mem_iUnion₂] at hω; rcases hω with ⟨s, hs, hωs⟩
  exact cylinderCoset_subset_unitSubgroup hp (Finset.mem_range.mp (hS_sub hs)) hωs

theorem IsBlockedSet.disjoint_cylinderCoset_zero {p n : ℕ} (hp : 2 ≤ p) {a : ℕ → ℂ}
    {M : Set (LcVilenkinGroup p)} (hM : IsBlockedSet p n a M) :
    Disjoint M (cylinderCoset p (n - 1) 0) := by
  rcases hM.1 with ⟨S, _, _, h0_not, rfl⟩
  rw [Set.disjoint_iUnion₂_left]; intro s hs
  exact disjoint_cylinderCoset hp (n - 1) (fun hEq ↦ h0_not (hEq ▸ hs))

theorem zero_mem_cylinderCoset_zero (p k : ℕ) :
    (0 : LcVilenkinGroup p) ∈ cylinderCoset p k 0 := by
  have h := dilate_neg_hElem_mem_cylinderCoset p k 0; rwa [hElem_zero, map_zero] at h

theorem IsBlockedSet.zero_notMem {p n : ℕ} (hp : 2 ≤ p) {a : ℕ → ℂ}
    {M : Set (LcVilenkinGroup p)} (hM : IsBlockedSet p n a M) :
    (0 : LcVilenkinGroup p) ∉ M := fun h0 ↦
  Set.disjoint_left.mp (hM.disjoint_cylinderCoset_zero hp) h0 (zero_mem_cylinderCoset_zero p _)

/-- In $G^*$ for $p = 3$, $\omega_{[2]} + \omega_{[1]} = 0$ because coordinatewise addition in
$H^\perp$ is in $\mathrm{ZMod}\, 3$ without carry. -/
theorem hElem_three_two_add_one :
    hElem 3 2 + hElem 3 1 = (0 : LcVilenkinGroup 3) := by
  have hp : 2 ≤ 3 := by decide
  have hpos : ∀ k, 0 < constBase 3 k := fun _ ↦ Nat.zero_lt_succ 2
  ext j; change hElem 3 2 j + hElem 3 1 j = 0
  rcases le_or_gt j 0 with hj | hj
  · rw [hElem_apply_of_nonpos hp 2 hj, hElem_apply_of_nonpos hp 1 hj]
    rcases eq_or_lt_of_le hj with rfl | hlt
    · change (Vilenkin.digit (constBase 3) 2 0 : ZMod 3) +
        (Vilenkin.digit (constBase 3) 1 0 : ZMod 3) = 0
      rw [Vilenkin.digit_def, Vilenkin.digit_def, Vilenkin.radix_zero]; decide
    · have hrad : 3 ≤ Vilenkin.radix (constBase 3) (-j).toNat := by
        calc 3 = Vilenkin.radix (constBase 3) 1 := by
              rw [Vilenkin.radix_succ, Vilenkin.radix_zero]; rfl
          _ ≤ Vilenkin.radix (constBase 3) (-j).toNat :=
              Vilenkin.radix_le_radix hpos (by omega)
      rw [Vilenkin.digit_eq_zero_of_lt (by omega), Vilenkin.digit_eq_zero_of_lt (by omega)]; rfl
  · rw [hElem_apply_of_pos 3 2 hj, hElem_apply_of_pos 3 1 hj, add_zero]

/-- Separation witness for Definition 2.3 (`main.tex:285`): for $p = 3$, the printed operator
$T_3^{\mathrm{printed}}$ maps $U^*_{1, 1} = \mathrm{cylinderCoset}\, 3\, 1\, 1$ to a set containing
$0 \in U^*_{1, 0}$, because at $l = 2$ and $\omega = B^{-1}\omega_{[1]} \in U^*_{1, 1}$,
$B^{-2}\omega_{[2]} + B^{-1}(B^{-1}\omega_{[1]}) = B^{-2}(\omega_{[2]} + \omega_{[1]}) = 0$. -/
theorem zero_mem_tpOperatorPrinted_cylinderCoset :
    (0 : LcVilenkinGroup 3) ∈ tpOperatorPrinted 3 (cylinderCoset 3 1 1) := by
  rw [mem_tpOperatorPrinted_iff]
  refine ⟨2, by decide, dilate 3 (-1) (hElem 3 1), dilate_neg_hElem_mem_cylinderCoset 3 1 1, ?_⟩
  have hcomp : dilate 3 (-1) (dilate 3 (-1) (hElem 3 1)) = dilate 3 (-2) (hElem 3 1) := by
    have h := dilate_add 3 (-1) (-1) (hElem 3 1); norm_num at h; exact h.symm
  change dilate 3 (-2) (hElem 3 2) + dilate 3 (-1) (dilate 3 (-1) (hElem 3 1)) = 0
  rw [hcomp, ← map_add, hElem_three_two_add_one, map_zero]

/-- For $p = 3$ and $n = 2$, the singleton cylinder coset $M = U^*_{1, 1}$ is never blocked under
the literally printed operator `tpOperatorPrinted` whenever $m(0) \ne 0$. -/
theorem not_isBlockedSetPrinted_cylinderCoset_of_mask_zero_ne_zero {a : ℕ → ℂ}
    (h0 : refinementMask 3 2 a 0 ≠ 0) :
    ¬ IsBlockedSetPrinted 3 2 a (cylinderCoset 3 1 1) := by
  intro hblk
  rcases hblk.2 zero_mem_tpOperatorPrinted_cylinderCoset with hM | hZ
  · have hdisj := disjoint_cylinderCoset (p := 3) (by decide : 2 ≤ 3) 1 (by decide : 1 ≠ 0)
    exact Set.disjoint_left.mp hdisj hM (zero_mem_cylinderCoset_zero 3 1)
  · exact h0 hZ.2

theorem walshDual_three_one_deltaElem_ne_one :
    walshDual 3 1 (deltaElem 3 1) ≠ 1 := by
  have hp : 2 ≤ 3 := by decide
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  rw [walshDual_eq_walshG, walshG_eq_vilenkinFun hp,
    show (1 : ℕ) = Vilenkin.radix (constBase 3) 0 by rw [Vilenkin.radix_zero],
    Vilenkin.vilenkinFun_radix (fun _ ↦ hp) 0,
    Vilenkin.rademacher_eq_stdAddChar (constBase 3) 0]
  have hcoord : toVilenkinGroup 3 (deltaElem 3 1) 0 = (1 : ZMod 3) := by
    rw [toVilenkinGroup_apply, Nat.cast_zero, zero_add, deltaElem_apply, ite_eq_left rfl]
  rw [hcoord]; intro h1
  refine ZMod.isPrimitive_stdAddChar 3 (by decide : (1 : ZMod 3) ≠ 0) ?_
  ext x; rw [AddChar.mulShift_apply, one_mul, one_apply, ← ZMod.natCast_zmod_val x,
    ← nsmul_one x.val, AddChar.map_nsmul_eq_pow, h1, one_pow]

/-- Explicit mask coefficients $a : \mathbb{N} \to \mathbb{C}$ for $p = 3, n = 2$ satisfying
$m(0) = 1$ for which $M = U^*_{1, 1} = \mathrm{cylinderCoset}\, 3\, 1\, 1$ is blocked under the
true operator `tpOperator` (`IsBlockedSet`) but NOT under the printed operator
`tpOperatorPrinted` (`IsBlockedSetPrinted`). -/
noncomputable def printedOpCounterexampleCoeff (α : ℕ) : ℂ :=
  if α = 0 then (1 - walshDual 3 1 (deltaElem 3 1))⁻¹
  else if α = 3 then -walshDual 3 1 (deltaElem 3 1) * (1 - walshDual 3 1 (deltaElem 3 1))⁻¹
  else 0

theorem refinementMask_printedOpCounterexample (ω : LcVilenkinGroup 3) :
    refinementMask 3 2 printedOpCounterexampleCoeff ω =
      (1 - walshDual 3 1 (deltaElem 3 1) * star (walshDual 3 3 ω)) *
        (1 - walshDual 3 1 (deltaElem 3 1))⁻¹ := by
  rw [refinementMask_def]
  have hsum :
      ∑ α ∈ Finset.range (3 ^ 2), printedOpCounterexampleCoeff α * star (walshDual 3 α ω) =
      printedOpCounterexampleCoeff 0 * star (walshDual 3 0 ω) +
        printedOpCounterexampleCoeff 3 * star (walshDual 3 3 ω) := by
    rw [← Finset.sum_subset (s₁ := {0, 3}) (by decide)]
    · rw [Finset.sum_pair (by decide)]
    · intro α _ hnot
      have hne0 : α ≠ 0 := fun h ↦ hnot (by simp [h])
      have hne3 : α ≠ 3 := fun h ↦ hnot (by simp [h])
      simp [printedOpCounterexampleCoeff, hne0, hne3]
  rw [hsum, walshDual_zero_index, star_one, mul_one]; dsimp [printedOpCounterexampleCoeff]; ring

theorem refinementMask_printedOpCounterexample_zero :
    refinementMask 3 2 printedOpCounterexampleCoeff 0 = 1 := by
  rw [refinementMask_printedOpCounterexample, walshDual_zero_arg, star_one, mul_one]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr walshDual_three_one_deltaElem_ne_one.symm)

theorem isBlockedSet_printedOpCounterexample :
    IsBlockedSet 3 2 printedOpCounterexampleCoeff (cylinderCoset 3 1 1) := by
  have hp : 2 ≤ 3 := by decide
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  refine ⟨⟨{1}, by decide, Finset.singleton_nonempty 1, by decide, by simp⟩, ?_⟩
  intro ξ hξ; rw [mem_tpOperator_iff] at hξ; rcases hξ with ⟨l, hl, ω, hω, rfl⟩
  right
  have hU_ω : dilate 3 (-1) ω ∈ unitSubgroup 3 := by
    have h1 : ω ∈ nhdSubgroup 3 0 := by
      rw [← unitSubgroup_def]; exact cylinderCoset_subset_unitSubgroup hp (by decide) hω
    have h2 : dilate 3 (-1) ω ∈ nhdSubgroup 3 1 := by
      rw [mem_nhdSubgroup_dilate_iff]; simpa using h1
    rw [unitSubgroup_def]; exact nhdSubgroup_antitone 3 (by omega : (0 : ℤ) ≤ 1) h2
  refine ⟨(unitSubgroup 3).add_mem (deltaElem_mem_unitSubgroup 3 (l : ZMod 3)) hU_ω, ?_⟩
  rw [refinementMask_printedOpCounterexample]
  have hW3 : walshDual 3 3 (deltaElem 3 (l : ZMod 3) + dilate 3 (-1) ω) =
      walshDual 3 1 (deltaElem 3 1) := by
    rw [walshDual_def, ← dilate_one_hElem hp 1, vilenkinPairing_dilate,
      map_add, ← dilate_neg_one_hElem_of_lt hp hl,
      dilate_apply_dilate_neg, dilate_apply_dilate_neg, ← walshDual_def,
      add_comm, walshDual_add_of_mem_discreteSubgroup 1 ω (hElem_mem_discreteSubgroup 3 _)]
    have hsub : ω - dilate 3 (-1) (hElem 3 1) ∈ nhdSubgroup 3 1 :=
      sub_mem_nhdSubgroup_of_mem_cylinderCoset hω (dilate_neg_hElem_mem_cylinderCoset 3 1 1)
    have hEq := walshDual_add_of_mem_nhdSubgroup hp (n := 1) (α := 1) (by decide)
      (dilate 3 (-1) (hElem 3 1)) hsub
    rw [add_sub_cancel] at hEq; rw [hEq, dilate_neg_one_hElem_of_lt hp (by decide)]; rfl
  have hnorm : ‖walshDual 3 1 (deltaElem 3 1)‖ = 1 := by
    rw [walshDual_def]; exact norm_vilenkinPairing 3 _ _
  rw [hW3, Complex.star_def, Complex.mul_conj', hnorm]; norm_num

theorem not_isBlockedSetPrinted_printedOpCounterexample :
    ¬ IsBlockedSetPrinted 3 2 printedOpCounterexampleCoeff (cylinderCoset 3 1 1) :=
  not_isBlockedSetPrinted_cylinderCoset_of_mask_zero_ne_zero (by
    rw [refinementMask_printedOpCounterexample_zero]; exact one_ne_zero)

/-- Summary theorem for the Definition 2.3 formalization note (`main.tex:285`): there exist a
refinement mask $a$ of order $n = 2$ for $p = 3$ with $m(0) = 1$ and a cylinder coset
$M \subset U^*$ such that $M$ is blocked under Farkov's operator `tpOperator`
($\delta_l = B^{-1}\omega_{[l]}$) but not blocked under the literally printed operator
`tpOperatorPrinted` ($B^{-l}\omega_{[l]}$). -/
theorem exists_isBlockedSet_and_not_isBlockedSetPrinted :
    ∃ (a : ℕ → ℂ) (M : Set (LcVilenkinGroup 3)),
      refinementMask 3 2 a 0 = 1 ∧ IsBlockedSet 3 2 a M ∧ ¬ IsBlockedSetPrinted 3 2 a M :=
  ⟨printedOpCounterexampleCoeff, cylinderCoset 3 1 1, refinementMask_printedOpCounterexample_zero,
    isBlockedSet_printedOpCounterexample, not_isBlockedSetPrinted_printedOpCounterexample⟩

end Papers.arxiv_2008_06185
