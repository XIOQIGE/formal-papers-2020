module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Vladimir Belavin, Gleb
   Koshevoy, "Periods of the multiple Berglund–Hübsch–Krawitz mirrors", arXiv:2012.03320
   (arXiv:2012.03320v2), https://arxiv.org/abs/2012.03320, DOI:
   https://doi.org/10.1007/s11005-021-01439-5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03320.ChiralRing
public import Papers.arxiv_2012_03320.TableData

/-!
# Section 4 Weight Conjecture, Integral Lattice Spans, and Row 4 Errata Witnesses

Proof of the Section 4 conjecture $k_{n-1} = 1$ for every loop--chain pair sharing coprime weights
in $n \ge 2$ variables, universal $\mathbb{Z}$-span theorems showing that the loop and chain
chiral exponents generate the weight-kernel lattice, the degree-divisible lattice, and the full
Krawitz dual symmetry subgroup $J_M^{\mathsf{T}} = \mathrm{SL}(M^{\mathsf{T}})$ for all $n \ge 4$,
and genuine-carrier Row 4 counterexamples refuting the literal containment claims in the source
text, formalized from `arXiv:2012.03320v2` (`revised_version.tex`,
Sections 2--4 and Appendix Table 1) under standard Lean axioms.

## Main declarations

- **Section 4 Conjecture ($n \ge 2$)**:
  - `k_last_eq_one_of_loop_chain_same_weights`.
- **Integral lattice basis and universal $\mathbb{Z}$-span theorems ($n \ge 4$)**:
  - `latticeBasisVec`, `latticeBasisVec_def`, `latticeBasisVec_apply`, `latticeBasisVec_self`,
    `latticeBasisVec_last`, `latticeBasisVec_of_ne`, `weightKernelLattice`,
    `mem_weightKernelLattice_iff`, `weightDivLattice`, `mem_weightDivLattice_iff`,
    `weightKernelLattice_le_weightDivLattice`, `latticeBasisVec_mem_weightKernelLattice`,
    `linearIndependent_latticeBasisVec`, `span_latticeBasisVec_eq_weightKernelLattice`,
    `weightKernelLatticeBasis`, `coe_weightKernelLatticeBasis_apply`,
    `span_chainChiralExponents_sub_one`, `span_chainChiralExponents`,
    `span_loopChiralExponents_sub_one`, `span_loopChiralExponents`,
    `closure_eq_krawitzDualSubgroup_jSymmetrySubgroup_of_span_eq`,
    `closure_loopChiralExponents_eq_krawitzDual`, `closure_chainChiralExponents_eq_krawitzDual`.
- **Row 4 errata counterexamples**:
  - `row4_V0_shift_eq_latticeBasisVec_add_one`, `row4_V0_shift_notMem_loopChiralExponents`,
    `row4_V2_shift_eq_latticeBasisVec_add_one`, `row4_V2_shift_notMem_chainChiralExponents`,
    `row4_fundamentalMonomial_notMem_chainChiralExponents`,
    `row4_fundamentalMonomial_eq_zero_milnor`.

## Source correspondence

Specification file: `revised_version.tex`, Sections 2--4 and
Appendix Table 1.

- Section 4 conjecture (L587--L591): `k_last_eq_one_of_loop_chain_same_weights`.
- Sections 3--4 lattice basis and dual symmetry group generation (L498--L510, L592--L605):
  `latticeBasisVec`, `weightKernelLattice`, `weightDivLattice`, `weightKernelLatticeBasis`,
  `span_chainChiralExponents_sub_one`, `span_chainChiralExponents`,
  `span_loopChiralExponents_sub_one`, `span_loopChiralExponents`,
  `closure_loopChiralExponents_eq_krawitzDual`, `closure_chainChiralExponents_eq_krawitzDual`.
- Errata witnesses on Appendix Table 1 Row 4 (Section 2 `\label{eq:eh}`, Section 3 L501,
  Section 4 L593): `row4_V0_shift_notMem_loopChiralExponents`,
  `row4_V2_shift_notMem_chainChiralExponents`,
  `row4_fundamentalMonomial_notMem_chainChiralExponents`,
  `row4_fundamentalMonomial_eq_zero_milnor`.
-/

public section

namespace Papers.arxiv_2012_03320

open Matrix MvPolynomial

section Section4Conjecture

private lemma sum_chainExponentMatrix_mul_last {n : ℕ} (hn : 1 ≤ n) (a k : Fin n → ℕ) :
    ∑ j : Fin n, chainExponentMatrix a ⟨n - 1, by omega⟩ j * k j =
      a ⟨n - 1, by omega⟩ * k ⟨n - 1, by omega⟩ := by
  rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · simp [chainExponentMatrix_apply]
  · intro j _ hj
    have h1 : (⟨n - 1, by omega⟩ : Fin n) ≠ j := hj.symm
    have h2 : n - 1 + 1 ≠ j.1 := by have := j.2; omega
    simp [chainExponentMatrix_apply, h1, h2]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma sum_chainExponentMatrix_mul_succ {n : ℕ} (a k : Fin n → ℕ) {t : ℕ}
    (ht : t + 1 < n) :
    ∑ j : Fin n, chainExponentMatrix a ⟨t, by omega⟩ j * k j =
      a ⟨t, by omega⟩ * k ⟨t, by omega⟩ + k ⟨t + 1, ht⟩ := by
  simp_rw [chainExponentMatrix_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n, (if (⟨t, by omega⟩ : Fin n) = j then a ⟨t, by omega⟩ else 0) * k j =
      a ⟨t, by omega⟩ * k ⟨t, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨t, by omega⟩]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have h2 : ∑ j : Fin n, (if t + 1 = j.1 then (1 : ℕ) else 0) * k j = k ⟨t + 1, ht⟩ := by
    rw [Finset.sum_eq_single ⟨t + 1, ht⟩]
    · simp
    · intro j _ hj
      have hne : t + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [h1, h2]

private lemma sum_loopExponentMatrix_mul_last {n : ℕ} (hn : 2 ≤ n) (a k : Fin n → ℕ) :
    ∑ j : Fin n, loopExponentMatrix a ⟨n - 1, by omega⟩ j * k j =
      a ⟨n - 1, by omega⟩ * k ⟨n - 1, by omega⟩ + k ⟨0, by omega⟩ := by
  simp_rw [loopExponentMatrix_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n,
      (if (⟨n - 1, by omega⟩ : Fin n) = j then a ⟨n - 1, by omega⟩ else 0) * k j =
      a ⟨n - 1, by omega⟩ * k ⟨n - 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hmod : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
  have h2 : ∑ j : Fin n, (if (n - 1 + 1) % n = j.1 then (1 : ℕ) else 0) * k j =
      k ⟨0, by omega⟩ := by
    rw [hmod, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj
      have hne : (0 : ℕ) ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [h1, h2]

private lemma sum_loopExponentMatrix_mul_succ {n : ℕ} (a k : Fin n → ℕ) {t : ℕ} (ht : t + 1 < n) :
    ∑ j : Fin n, loopExponentMatrix a ⟨t, by omega⟩ j * k j =
      a ⟨t, by omega⟩ * k ⟨t, by omega⟩ + k ⟨t + 1, ht⟩ := by
  simp_rw [loopExponentMatrix_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n, (if (⟨t, by omega⟩ : Fin n) = j then a ⟨t, by omega⟩ else 0) * k j =
      a ⟨t, by omega⟩ * k ⟨t, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨t, by omega⟩]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hmod : (t + 1) % n = t + 1 := Nat.mod_eq_of_lt ht
  have h2 : ∑ j : Fin n, (if (t + 1) % n = j.1 then (1 : ℕ) else 0) * k j = k ⟨t + 1, ht⟩ := by
    rw [hmod, Finset.sum_eq_single ⟨t + 1, ht⟩]
    · simp
    · intro j _ hj
      have hne : t + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [h1, h2]

/-- If a loop polynomial $W_{L(a^L)}$ and a chain polynomial $W_{C(a^C)}$ in $n \ge 2$ variables
are both quasi-homogeneous of degree $d$ in the same weighted projective space
$\mathbb{P}(k_0, \dots, k_{n-1})$ with coprime weights $\gcd(k_0, \dots, k_{n-1}) = 1$, then the
last weight necessarily equals $1$: $k_{n-1} = 1$. -/
theorem k_last_eq_one_of_loop_chain_same_weights {n : ℕ} (hn : 2 ≤ n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_gcd : Finset.gcd Finset.univ k = 1)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d) :
    k ⟨n - 1, by omega⟩ = 1 := by
  let kn := k ⟨n - 1, by omega⟩
  have hdvd_d : kn ∣ d := by
    have hcl := hC ⟨n - 1, by omega⟩
    rw [sum_chainExponentMatrix_mul_last (by omega)] at hcl
    exact ⟨aC ⟨n - 1, by omega⟩, by rw [mul_comm, hcl]⟩
  have hdvd_0 : kn ∣ k ⟨0, by omega⟩ := by
    have hll := hL ⟨n - 1, by omega⟩
    rw [sum_loopExponentMatrix_mul_last hn] at hll
    exact (Nat.dvd_add_right (dvd_mul_left kn _)).mp (hll.symm ▸ hdvd_d)
  have hdvd_all : ∀ (t : ℕ) (ht : t < n), kn ∣ k ⟨t, ht⟩ := by
    intro t
    induction t with
    | zero => intro _; exact hdvd_0
    | succ t ih =>
      intro ht
      have hct := hC ⟨t, by omega⟩
      rw [sum_chainExponentMatrix_mul_succ aC k ht] at hct
      have hmul : kn ∣ aC ⟨t, by omega⟩ * k ⟨t, by omega⟩ :=
        dvd_mul_of_dvd_right (ih (by omega)) _
      exact (Nat.dvd_add_right hmul).mp (hct.symm ▸ hdvd_d)
  have hdvd_gcd : kn ∣ Finset.gcd Finset.univ k :=
    Finset.dvd_gcd fun i _ ↦ hdvd_all i.1 i.2
  rw [hk_gcd] at hdvd_gcd
  exact Nat.dvd_one.mp hdvd_gcd

end Section4Conjecture

section LatticeBasisAndUniversalSpans

/-- The $a$-th integral lattice basis vector $\vec{V}_a \in \mathbb{Z}^n$ for
$a \in \mathrm{Fin}(n - 1)$, having $-1$ in coordinate $a$, $k_a$ in the last coordinate $n - 1$,
and $0$ elsewhere. -/
def latticeBasisVec {n : ℕ} (k : Fin n → ℕ) (a : Fin (n - 1)) : Fin n → ℤ :=
  fun j ↦
    if j.1 = a.1 then -1
    else if j.1 = n - 1 then (k ⟨a.1, by omega⟩ : ℤ)
    else 0

theorem latticeBasisVec_def {n : ℕ} (k : Fin n → ℕ) (a : Fin (n - 1)) :
    latticeBasisVec k a = fun j ↦
      if j.1 = a.1 then -1
      else if j.1 = n - 1 then (k ⟨a.1, by omega⟩ : ℤ)
      else 0 := by
  rfl

@[simp, grind =]
theorem latticeBasisVec_apply {n : ℕ} (k : Fin n → ℕ) (a : Fin (n - 1)) (j : Fin n) :
    latticeBasisVec k a j =
      if j.1 = a.1 then -1
      else if j.1 = n - 1 then (k ⟨a.1, by omega⟩ : ℤ)
      else 0 := by
  rfl

theorem latticeBasisVec_self {n : ℕ} (k : Fin n → ℕ) (a : Fin (n - 1)) :
    latticeBasisVec k a ⟨a.1, by omega⟩ = -1 := by
  simp [latticeBasisVec_apply]

theorem latticeBasisVec_last {n : ℕ} (k : Fin n → ℕ) (a : Fin (n - 1)) :
    latticeBasisVec k a ⟨n - 1, by have := a.2; omega⟩ = (k ⟨a.1, by omega⟩ : ℤ) := by
  have hne : n - 1 ≠ a.1 := by omega
  simp [latticeBasisVec_apply, hne]

theorem latticeBasisVec_of_ne {n : ℕ} (k : Fin n → ℕ) (a : Fin (n - 1)) {j : Fin n}
    (hja : j.1 ≠ a.1) (hjl : j.1 ≠ n - 1) :
    latticeBasisVec k a j = 0 := by
  simp [latticeBasisVec_apply, hja, hjl]

/-- The weight-kernel sublattice $\{ v \in \mathbb{Z}^n \mid \sum_{i = 0}^{n - 1} k_i v_i = 0 \}$.
-/
def weightKernelLattice {n : ℕ} (k : Fin n → ℕ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {v | ∑ i : Fin n, (k i : ℤ) * v i = 0}
  add_mem' {u v} hu hv := by
    change ∑ i : Fin n, (k i : ℤ) * (u i + v i) = 0
    change ∑ i : Fin n, (k i : ℤ) * u i = 0 at hu
    change ∑ i : Fin n, (k i : ℤ) * v i = 0 at hv
    simp only [mul_add, Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change ∑ i : Fin n, (k i : ℤ) * (c * v i) = 0
    change ∑ i : Fin n, (k i : ℤ) * v i = 0 at hv
    have hmul : ∑ i : Fin n, (k i : ℤ) * (c * v i) = c * ∑ i : Fin n, (k i : ℤ) * v i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, hv, mul_zero]

@[simp, grind =]
theorem mem_weightKernelLattice_iff {n : ℕ} (k : Fin n → ℕ) (v : Fin n → ℤ) :
    v ∈ weightKernelLattice k ↔ ∑ i : Fin n, (k i : ℤ) * v i = 0 :=
  Iff.rfl

/-- The degree-divisible sublattice
$\{ v \in \mathbb{Z}^n \mid d \mid \sum_{i = 0}^{n - 1} k_i v_i \}$. -/
def weightDivLattice {n : ℕ} (k : Fin n → ℕ) (d : ℕ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {v | (d : ℤ) ∣ ∑ i : Fin n, (k i : ℤ) * v i}
  add_mem' {u v} hu hv := by
    change (d : ℤ) ∣ ∑ i : Fin n, (k i : ℤ) * (u i + v i)
    change (d : ℤ) ∣ ∑ i : Fin n, (k i : ℤ) * u i at hu
    change (d : ℤ) ∣ ∑ i : Fin n, (k i : ℤ) * v i at hv
    simpa only [mul_add, Finset.sum_add_distrib] using dvd_add hu hv
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change (d : ℤ) ∣ ∑ i : Fin n, (k i : ℤ) * (c * v i)
    change (d : ℤ) ∣ ∑ i : Fin n, (k i : ℤ) * v i at hv
    have hmul : ∑ i : Fin n, (k i : ℤ) * (c * v i) = c * ∑ i : Fin n, (k i : ℤ) * v i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul]
    exact dvd_mul_of_dvd_right hv c

@[simp, grind =]
theorem mem_weightDivLattice_iff {n : ℕ} (k : Fin n → ℕ) (d : ℕ) (v : Fin n → ℤ) :
    v ∈ weightDivLattice k d ↔ (d : ℤ) ∣ ∑ i : Fin n, (k i : ℤ) * v i :=
  Iff.rfl

theorem weightKernelLattice_le_weightDivLattice {n : ℕ} (k : Fin n → ℕ) (d : ℕ) :
    weightKernelLattice k ≤ weightDivLattice k d := fun v hv ↦ by
  rw [mem_weightDivLattice_iff, (mem_weightKernelLattice_iff k v).mp hv]
  exact dvd_zero _

/-- When $k_{n - 1} = 1$, every basis vector $\vec{V}_a$ lies in `weightKernelLattice k`. -/
theorem latticeBasisVec_mem_weightKernelLattice {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ}
    (hk_last : k ⟨n - 1, by omega⟩ = 1) (a : Fin (n - 1)) :
    latticeBasisVec k a ∈ weightKernelLattice k := by
  rw [mem_weightKernelLattice_iff]
  let ia : Fin n := ⟨a.1, by omega⟩
  let il : Fin n := ⟨n - 1, by omega⟩
  have hne : ia ≠ il := fun h ↦ by have := congrArg Fin.val h; dsimp [ia, il] at this; omega
  rw [Finset.sum_eq_add ia il hne]
  · dsimp only [ia, il]
    rw [latticeBasisVec_self, latticeBasisVec_last, hk_last]
    push_cast; ring
  · intro j _ ⟨hja, hjl⟩
    have h1 : j.1 ≠ a.1 := fun h ↦ hja (Fin.ext h)
    have h2 : j.1 ≠ n - 1 := fun h ↦ hjl (Fin.ext h)
    rw [latticeBasisVec_of_ne k a h1 h2, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ ia))
  · intro h; exact False.elim (h (Finset.mem_univ il))

/-- The vectors $\vec{V}_a$ ($a \in \mathrm{Fin}(n - 1)$) are $\mathbb{Z}$-linearly
independent. -/
theorem linearIndependent_latticeBasisVec {n : ℕ} (k : Fin n → ℕ) :
    LinearIndependent ℤ (latticeBasisVec k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have hjb := congrFun hc ⟨b.1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hjb
  rw [Finset.sum_eq_single b] at hjb
  · rw [latticeBasisVec_self] at hjb; omega
  · intro a _ hab
    have h1 : b.1 ≠ a.1 := fun h ↦ hab (Fin.ext h.symm)
    have h2 : b.1 ≠ n - 1 := by omega
    rw [latticeBasisVec_of_ne k a h1 h2, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ b))

/-- When $k_{n - 1} = 1$, the vectors $\vec{V}_a$ span `weightKernelLattice k` over
$\mathbb{Z}$. -/
theorem span_latticeBasisVec_eq_weightKernelLattice {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ}
    (hk_last : k ⟨n - 1, by omega⟩ = 1) :
    Submodule.span ℤ (Set.range (latticeBasisVec k)) = weightKernelLattice k := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact latticeBasisVec_mem_weightKernelLattice hn hk_last a
  · intro v hv
    let w : Fin n → ℤ := ∑ a : Fin (n - 1), (-v ⟨a.1, by omega⟩) • latticeBasisVec k a
    have hw_span : w ∈ Submodule.span ℤ (Set.range (latticeBasisVec k)) :=
      Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hw_ker : w ∈ weightKernelLattice k :=
      Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (latticeBasisVec_mem_weightKernelLattice hn hk_last a)
    have hvw_init : ∀ j : Fin n, j.1 < n - 1 → w j = v j := by
      intro j hj
      let b : Fin (n - 1) := ⟨j.1, hj⟩
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · have hself : latticeBasisVec k b j = -1 := latticeBasisVec_self k b
        rw [hself]; ring
      · intro a _ hab
        have h1 : j.1 ≠ a.1 := fun h ↦ hab (Fin.ext h.symm)
        have h2 : j.1 ≠ n - 1 := by omega
        rw [latticeBasisVec_of_ne k a h1 h2, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ b))
    have hv_eq_w : v = w := by
      ext j
      by_cases hj : j.1 < n - 1
      · exact (hvw_init j hj).symm
      · have hjl : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.1 = n - 1 by have := j.2; omega)
        rw [hjl]
        have hsub : v - w ∈ weightKernelLattice k := Submodule.sub_mem _ hv hw_ker
        rw [mem_weightKernelLattice_iff] at hsub
        rw [Finset.sum_eq_single ⟨n - 1, by omega⟩] at hsub
        · rw [hk_last, Pi.sub_apply] at hsub
          push_cast at hsub; omega
        · intro i _ hi
          have hilt : i.1 < n - 1 := by
            have := i.2
            have hne : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h)
            omega
          rw [Pi.sub_apply, hvw_init i hilt, sub_self, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    rwa [hv_eq_w]

/-- Explicit $\mathbb{Z}$-basis of `weightKernelLattice k` formed by the $n - 1$ vectors
$\vec{V}_a$ when $k_{n - 1} = 1$. -/
noncomputable def weightKernelLatticeBasis {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ}
    (hk_last : k ⟨n - 1, by omega⟩ = 1) :
    Module.Basis (Fin (n - 1)) ℤ (weightKernelLattice k) :=
  Module.Basis.mk
    (v := fun a ↦ ⟨latticeBasisVec k a, latticeBasisVec_mem_weightKernelLattice hn hk_last a⟩)
    (LinearIndependent.of_comp (weightKernelLattice k).subtype
      (linearIndependent_latticeBasisVec k))
    (by
      intro x _
      have hx : x.1 ∈ Submodule.span ℤ (Set.range (latticeBasisVec k)) := by
        rw [span_latticeBasisVec_eq_weightKernelLattice hn hk_last]
        exact x.2
      have hmap : x.1 ∈ Submodule.map (weightKernelLattice k).subtype
          (Submodule.span ℤ (Set.range fun a : Fin (n - 1) ↦
            (⟨latticeBasisVec k a,
              latticeBasisVec_mem_weightKernelLattice hn hk_last a⟩ :
                weightKernelLattice k))) := by
        rw [Submodule.map_span, ← Set.range_comp]
        exact hx
      obtain ⟨y, hy, hyx⟩ := hmap
      have : y = x := Subtype.ext hyx
      exact this ▸ hy)

@[simp]
theorem coe_weightKernelLatticeBasis_apply {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ}
    (hk_last : k ⟨n - 1, by omega⟩ = 1) (a : Fin (n - 1)) :
    (weightKernelLatticeBasis hn hk_last a : Fin n → ℤ) = latticeBasisVec k a := by
  simp [weightKernelLatticeBasis]

private lemma isChainMilnorExponent_of_zero_lt :
    ∀ {n : ℕ} (hn : 2 ≤ n) {a μ : Fin n → ℕ},
      (∀ i, μ i < a i) → μ ⟨0, by omega⟩ + 1 < a ⟨0, by omega⟩ → IsChainMilnorExponent a μ
  | 0, hn, _, _, _, _ => by omega
  | 1, hn, _, _, _, _ => by omega
  | _ + 2, _, a, μ, hμ, h0 => (isChainMilnorExponent_add_two a μ).mpr ⟨hμ, Or.inl h0⟩

private lemma isChainMilnorExponent_of_one_zero_two_lt :
    ∀ {n : ℕ} (hn : 4 ≤ n) {a μ : Fin n → ℕ},
      (∀ i, μ i < a i) → μ ⟨1, by omega⟩ = 0 → μ ⟨2, by omega⟩ + 1 < a ⟨2, by omega⟩ →
      IsChainMilnorExponent a μ
  | 0, hn, _, _, _, _, _ => by omega
  | 1, hn, _, _, _, _, _ => by omega
  | 2, hn, _, _, _, _, _ => by omega
  | 3, hn, _, _, _, _, _ => by omega
  | _ + 4, _, a, μ, hμ, h1, h2 => by
    rw [isChainMilnorExponent_add_two]
    refine ⟨hμ, ?_⟩
    by_cases h0 : μ 0 + 1 < a 0
    · exact Or.inl h0
    · refine Or.inr ⟨by have := hμ 0; omega, h1, ?_⟩
      rw [isChainMilnorExponent_add_two]
      exact ⟨fun i ↦ hμ i.succ.succ, Or.inl h2⟩

private lemma sum_four_le_sum_univ {n : ℕ} (k : Fin n → ℕ) {i₀ i₁ i₂ i₃ : Fin n}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    k i₀ + k i₁ + k i₂ + k i₃ ≤ ∑ i : Fin n, k i := by
  have hle : ∑ i ∈ ({i₀, i₁, i₂, i₃} : Finset (Fin n)), k i ≤ ∑ i : Fin n, k i :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hcard : ∑ i ∈ ({i₀, i₁, i₂, i₃} : Finset (Fin n)), k i = k i₀ + k i₁ + k i₂ + k i₃ := by
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    omega
  omega

private lemma sum_base_four_le {n : ℕ} (hn : 4 ≤ n) (k : Fin n → ℕ) :
    k ⟨0, by omega⟩ + k ⟨1, by omega⟩ + k ⟨2, by omega⟩ + k ⟨n - 1, by omega⟩ ≤
      ∑ i : Fin n, k i :=
  sum_four_le_sum_univ k
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))

private lemma sub_mem_span_of_mem_finset {n : ℕ} (S : Finset (Fin n → ℕ)) {u w : Fin n → ℕ}
    (hu : u ∈ S) (hw : w ∈ S) :
    ((fun i ↦ (u i : ℤ)) - (fun i ↦ (w i : ℤ))) ∈
      Submodule.span ℤ ((fun s : Fin n → ℕ ↦ fun i ↦ (s i : ℤ) - 1) '' (S : Set (Fin n → ℕ))) ∧
    ((fun i ↦ (u i : ℤ)) - (fun i ↦ (w i : ℤ))) ∈
      Submodule.span ℤ ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) '' (S : Set (Fin n → ℕ))) := by
  have h1 : (fun i ↦ (u i : ℤ)) - (fun i ↦ (w i : ℤ)) =
      (fun i ↦ (u i : ℤ) - 1) - (fun i ↦ (w i : ℤ) - 1) := by
    ext i; simp
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨u, hu, rfl⟩)
      (Submodule.subset_span ⟨w, hw, rfl⟩)
  · exact Submodule.sub_mem _ (Submodule.subset_span ⟨u, hu, rfl⟩)
      (Submodule.subset_span ⟨w, hw, rfl⟩)

private lemma chainChiralExponents_two_point_mem {n : ℕ} (hn : 4 ≤ n)
    {aC k : Fin n → ℕ} {d : ℕ}
    (hk_last : k ⟨n - 1, by omega⟩ = 1) (haC : ∀ i : Fin n, 2 ≤ aC i)
    (haC_last : aC ⟨n - 1, by omega⟩ = d)
    {ib : Fin n} (h0b : (⟨0, by omega⟩ : Fin n) ≠ ib)
    (hbl : ib ≠ ⟨n - 1, by omega⟩) (hkb_pos : 1 ≤ k ib) (hkb_le : k ib ≤ d) :
    (fun j ↦ if j = ib then 1 else if j = ⟨n - 1, by omega⟩ then d - k ib else 0) ∈
      chainChiralExponents aC k d := by
  let i0 : Fin n := ⟨0, by omega⟩
  let il : Fin n := ⟨n - 1, by omega⟩
  have h0l : i0 ≠ il := Fin.ne_of_val_ne (by dsimp [i0, il]; omega)
  rw [mem_chainChiralExponents_iff]
  refine ⟨isChainMilnorExponent_of_zero_lt (by omega) (fun j ↦ ?_) ?_, ?_⟩
  · split_ifs with h1 h2
    · have := haC j; omega
    · subst h2; rw [haC_last]; omega
    · have := haC j; omega
  · have hu0 : (if i0 = ib then 1 else if i0 = il then d - k ib else 0) = 0 := by
      simp [i0, h0b, h0l]
    have := haC i0
    change (if i0 = ib then 1 else if i0 = il then d - k ib else 0) + 1 < aC i0
    omega
  · rw [Finset.sum_eq_add ib il hbl]
    · simp only [↓reduceIte, mul_one, hbl.symm, il, hk_last, one_mul]
      omega
    · intro j _ ⟨hjb, hjl⟩
      simp [hjb, hjl, il]
    · intro h; exact False.elim (h (Finset.mem_univ ib))
    · intro h; exact False.elim (h (Finset.mem_univ il))

private lemma chainChiralExponents_latticeBasisVec_mem {n : ℕ} (hn : 4 ≤ n)
    {aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (a : Fin (n - 1)) :
    latticeBasisVec k a ∈
      Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ fun i ↦ (s i : ℤ) - 1) ''
          (chainChiralExponents aC k d : Set (Fin n → ℕ))) ∧
    latticeBasisVec k a ∈
      Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
          (chainChiralExponents aC k d : Set (Fin n → ℕ))) := by
  have haC_last : aC ⟨n - 1, by omega⟩ = d := by
    have hcl := hC ⟨n - 1, by omega⟩
    rw [sum_chainExponentMatrix_mul_last (by omega), hk_last, mul_one] at hcl
    exact hcl
  have hnonzero : ∀ (a' : Fin (n - 1)), a'.1 ≠ 0 →
      latticeBasisVec k a' ∈
        Submodule.span ℤ
          ((fun s : Fin n → ℕ ↦ fun i ↦ (s i : ℤ) - 1) ''
            (chainChiralExponents aC k d : Set (Fin n → ℕ))) ∧
      latticeBasisVec k a' ∈
        Submodule.span ℤ
          ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
            (chainChiralExponents aC k d : Set (Fin n → ℕ))) := by
    intro a' ha'0
    let i0 : Fin n := ⟨0, by omega⟩
    let ia : Fin n := ⟨a'.1, by omega⟩
    let ib : Fin n := if a'.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    let il : Fin n := ⟨n - 1, by omega⟩
    have hib_val : ib.1 = if a'.1 = 1 then 2 else 1 := by
      by_cases h1 : a'.1 = 1 <;> simp [ib, h1]
    have h0a : i0 ≠ ia := Fin.ne_of_val_ne (by dsimp [i0, ia]; omega)
    have h0b : i0 ≠ ib :=
      Fin.ne_of_val_ne (by by_cases h1 : a'.1 = 1 <;> simp [i0, ib, h1])
    have h0l : i0 ≠ il := Fin.ne_of_val_ne (by dsimp [i0, il]; omega)
    have hab : ia ≠ ib :=
      Fin.ne_of_val_ne (by by_cases h1 : a'.1 = 1 <;> simp [ia, ib, h1])
    have hal : ia ≠ il := Fin.ne_of_val_ne (by dsimp [ia, il]; omega)
    have hbl : ib ≠ il := Fin.ne_of_val_ne (by dsimp [il]; rw [hib_val]; split_ifs <;> omega)
    have hsum4 : k i0 + k ia + k ib + k il ≤ d := by
      rw [hd]; exact sum_four_le_sum_univ k h0a h0b h0l hab hal hbl
    have hkb : 1 ≤ k ib := hk_pos ib
    have hka : 1 ≤ k ia := hk_pos ia
    have hkil : k il = 1 := hk_last
    have hkia : k ⟨a'.1, by omega⟩ = k ia := rfl
    let u : Fin n → ℕ := fun j ↦ if j = ib then 1 else if j = il then d - k ib else 0
    let w : Fin n → ℕ :=
      fun j ↦ if j = ia then 1 else if j = ib then 1 else if j = il then d - k ia - k ib else 0
    have hu_mem : u ∈ chainChiralExponents aC k d :=
      chainChiralExponents_two_point_mem hn hk_last haC haC_last h0b hbl hkb (by omega)
    have hw_mem : w ∈ chainChiralExponents aC k d := by
      rw [mem_chainChiralExponents_iff]
      refine ⟨isChainMilnorExponent_of_zero_lt (by omega) (fun j ↦ ?_) ?_, ?_⟩
      · dsimp [w]
        split_ifs with h1 h2 h3
        · have := haC j; omega
        · have := haC j; omega
        · subst h3; rw [haC_last]; omega
        · have := haC j; omega
      · have hw0 : w i0 = 0 := by simp [w, h0a, h0b, h0l]
        have := haC i0
        change w i0 + 1 < aC i0; omega
      · have hsub : ∑ j : Fin n, k j * w j =
            ∑ j ∈ ({ia, ib, il} : Finset (Fin n)), k j * w j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [w, hj.1, hj.2.1, hj.2.2]
        rw [hsub, Finset.sum_insert (by simp [hab, hal]), Finset.sum_insert (by simp [hbl]),
          Finset.sum_singleton]
        simp [w, hab.symm, hal.symm, hbl.symm, hkil]
        omega
    have hdiff : ((fun j ↦ (u j : ℤ)) - (fun j ↦ (w j : ℤ))) = latticeBasisVec k a' := by
      ext j
      simp only [Pi.sub_apply, latticeBasisVec_apply]
      by_cases hja : j = ia
      · subst hja; simp [u, w, hab, hal, ia]
      · by_cases hjb : j = ib
        · subst hjb
          have h1 : ib.1 ≠ a'.1 := fun h ↦ hab (Fin.ext h.symm)
          have h2 : ib.1 ≠ n - 1 := fun h ↦ hbl (Fin.ext h)
          simp [u, w, h1, h2]
        · by_cases hjl : j = il
          · subst hjl
            have h1 : n - 1 ≠ a'.1 := by omega
            simp only [u, w, hal.symm, hbl.symm, ↓reduceIte, il, h1, hkia]
            omega
          · have h1 : j.1 ≠ a'.1 := fun h ↦ hja (Fin.ext h)
            have h2 : j.1 ≠ n - 1 := fun h ↦ hjl (Fin.ext h)
            simp [u, w, hja, hjb, hjl, h1, h2]
    rw [← hdiff]
    exact sub_mem_span_of_mem_finset (chainChiralExponents aC k d) hu_mem hw_mem
  by_cases ha0 : a.1 = 0
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let il : Fin n := ⟨n - 1, by omega⟩
    have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
    have h02 : i0 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i0, i2]; omega)
    have h0l : i0 ≠ il := Fin.ne_of_val_ne (by dsimp [i0, il]; omega)
    have h1l : i1 ≠ il := Fin.ne_of_val_ne (by dsimp [i1, il]; omega)
    have h2l : i2 ≠ il := Fin.ne_of_val_ne (by dsimp [i2, il]; omega)
    have hsum4 : k i0 + k i1 + k i2 + k il ≤ d := by
      rw [hd]; exact sum_base_four_le hn k
    have hk0 := hk_pos i0; have hk1 := hk_pos i1
    have hkil : k il = 1 := hk_last
    have hki0 : k ⟨0, by omega⟩ = k i0 := rfl
    have hki1 : k ⟨1, by omega⟩ = k i1 := rfl
    let u : Fin n → ℕ := fun j ↦ if j = i1 then 1 else if j = il then d - k i1 else 0
    let w : Fin n → ℕ := fun j ↦ if j = i0 then 1 else if j = il then d - k i0 else 0
    have hu_mem : u ∈ chainChiralExponents aC k d :=
      chainChiralExponents_two_point_mem hn hk_last haC haC_last h01 h1l hk1 (by omega)
    have hw_mem : w ∈ chainChiralExponents aC k d := by
      rw [mem_chainChiralExponents_iff]
      refine ⟨isChainMilnorExponent_of_one_zero_two_lt hn (fun j ↦ ?_) ?_ ?_, ?_⟩
      · dsimp [w]; split_ifs with h1 h2
        · have := haC j; omega
        · subst h2; rw [haC_last]; omega
        · have := haC j; omega
      · change w i1 = 0; simp [w, h01.symm, h1l]
      · have hw2 : w i2 = 0 := by simp [w, h02.symm, h2l]
        have := haC i2; change w i2 + 1 < aC i2; omega
      · rw [Finset.sum_eq_add i0 il h0l]
        · simp [w, h0l.symm, hkil]; omega
        · intro j _ ⟨hj0, hjl⟩; simp [w, hj0, hjl]
        · intro h; exact False.elim (h (Finset.mem_univ i0))
        · intro h; exact False.elim (h (Finset.mem_univ il))
    let a1 : Fin (n - 1) := ⟨1, by omega⟩
    have h0l' : (0 : ℕ) ≠ n - 1 := by omega
    have h1l' : (1 : ℕ) ≠ n - 1 := by omega
    have hdiff : ((fun j ↦ (u j : ℤ)) - (fun j ↦ (w j : ℤ))) =
        latticeBasisVec k a - latticeBasisVec k a1 := by
      ext j
      simp only [Pi.sub_apply, latticeBasisVec_apply, ha0]
      by_cases hj0 : j = i0
      · subst hj0; simp [u, w, h01, h0l, i0, a1, h0l']
      · by_cases hj1 : j = i1
        · subst hj1; simp [u, w, h01.symm, h1l, i1, a1, h1l']
        · by_cases hjl : j = il
          · subst hjl
            simp only [u, w, h0l.symm, h1l.symm, ↓reduceIte, il, a1, h0l'.symm, h1l'.symm,
              hki0, hki1]
            omega
          · have h1 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have h2 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
            have h3 : j.1 ≠ n - 1 := fun h ↦ hjl (Fin.ext h)
            simp [u, w, hj0, hj1, hjl, a1, h1, h2, h3]
    have hsub := sub_mem_span_of_mem_finset (chainChiralExponents aC k d) hu_mem hw_mem
    have ha1_mem := hnonzero a1 (by change (1 : ℕ) ≠ 0; omega)
    rw [hdiff] at hsub
    refine ⟨?_, ?_⟩
    · simpa using Submodule.add_mem _ hsub.1 ha1_mem.1
    · simpa using Submodule.add_mem _ hsub.2 ha1_mem.2
  · exact hnonzero a ha0

/-- **Universal shifted chain $\mathbb{Z}$-span theorem** ($n \ge 4$): the shifted chain chiral
exponents $\{ s - \mathbf{1} \mid s \in S(2) \}$ span the entire $(n - 1)$-dimensional kernel
lattice `weightKernelLattice k` over $\mathbb{Z}$. -/
theorem span_chainChiralExponents_sub_one {n : ℕ} (hn : 4 ≤ n)
    {aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d) :
    Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ fun i ↦ (s i : ℤ) - 1) ''
          (chainChiralExponents aC k d : Set (Fin n → ℕ))) =
      weightKernelLattice k := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, mem_weightKernelLattice_iff]
    rw [Finset.mem_coe, mem_chainChiralExponents_iff] at hs
    have hsum : ∑ i : Fin n, (k i : ℤ) * ((s i : ℤ) - 1) =
        ((∑ i : Fin n, k i * s i : ℕ) : ℤ) - ((∑ i : Fin n, k i : ℕ) : ℤ) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_mul]
    rw [hsum, hs.2, ← hd, sub_self]
  · rw [← span_latticeBasisVec_eq_weightKernelLattice (by omega) hk_last, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact (chainChiralExponents_latticeBasisVec_mem hn hk_pos hk_last hd haC hC a).1

/-- **Universal chain $\mathbb{Z}$-span theorem** ($n \ge 4$): the chain chiral exponents
$S(2)$ span the entire degree-divisible lattice `weightDivLattice k d` over $\mathbb{Z}$. -/
theorem span_chainChiralExponents {n : ℕ} (hn : 4 ≤ n)
    {aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d) :
    Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
          (chainChiralExponents aC k d : Set (Fin n → ℕ))) =
      weightDivLattice k d := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, mem_weightDivLattice_iff]
    rw [Finset.mem_coe, mem_chainChiralExponents_iff] at hs
    have hsum : ∑ i : Fin n, (k i : ℤ) * ((Int.ofNat ∘ s) i) = (d : ℤ) := by
      simpa only [Function.comp_apply, Int.ofNat_eq_natCast, ← Nat.cast_mul, ← Nat.cast_sum] using
        congrArg (Nat.cast : ℕ → ℤ) hs.2
    rw [hsum]
  · have hker_le : weightKernelLattice k ≤
        Submodule.span ℤ ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
          (chainChiralExponents aC k d : Set (Fin n → ℕ))) := by
      rw [← span_latticeBasisVec_eq_weightKernelLattice (by omega) hk_last, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact (chainChiralExponents_latticeBasisVec_mem hn hk_pos hk_last hd haC hC a).2
    have haC_last : aC ⟨n - 1, by omega⟩ = d := by
      have hcl := hC ⟨n - 1, by omega⟩
      rw [sum_chainExponentMatrix_mul_last (by omega), hk_last, mul_one] at hcl
      exact hcl
    have hsum4 :
        k ⟨0, by omega⟩ + k ⟨1, by omega⟩ + k ⟨2, by omega⟩ + k ⟨n - 1, by omega⟩ ≤ d := by
      rw [hd]; exact sum_base_four_le hn k
    let u : Fin n → ℕ :=
      fun j ↦ if j = ⟨1, by omega⟩ then 1 else if j = ⟨n - 1, by omega⟩ then d - k ⟨1, by omega⟩
        else 0
    have hu_mem : u ∈ chainChiralExponents aC k d :=
      chainChiralExponents_two_point_mem hn hk_last haC haC_last
        (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
        (hk_pos ⟨1, by omega⟩) (by omega)
    have hu_span : (Int.ofNat ∘ u) ∈
        Submodule.span ℤ ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
          (chainChiralExponents aC k d : Set (Fin n → ℕ))) :=
      Submodule.subset_span ⟨u, hu_mem, rfl⟩
    intro v hv
    obtain ⟨m, hm⟩ := (mem_weightDivLattice_iff k d v).mp hv
    have hv_sub : v - m • (Int.ofNat ∘ u) ∈ weightKernelLattice k := by
      rw [mem_weightKernelLattice_iff]
      have hu_sum : ∑ i : Fin n, (k i : ℤ) * ((Int.ofNat ∘ u) i) = (d : ℤ) := by
        simpa only [Function.comp_apply, Int.ofNat_eq_natCast, ← Nat.cast_mul,
          ← Nat.cast_sum] using
          congrArg (Nat.cast : ℕ → ℤ) ((mem_chainChiralExponents_iff aC k d u).mp hu_mem).2
      have hcalc : ∑ i : Fin n, (k i : ℤ) * (v i - m * ((Int.ofNat ∘ u) i)) =
          (∑ i : Fin n, (k i : ℤ) * v i) - m * ∑ i : Fin n, (k i : ℤ) * ((Int.ofNat ∘ u) i) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hcalc, hm, hu_sum]; ring
    have hadd := Submodule.add_mem _ (hker_le hv_sub) (Submodule.smul_mem _ m hu_span)
    simpa using hadd

private lemma loopChiralExponents_latticeBasisVec_mem {n : ℕ} (hn : 4 ≤ n)
    {aL k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (a : Fin (n - 1)) :
    latticeBasisVec k a ∈
      Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ fun i ↦ (s i : ℤ) - 1) ''
          (loopChiralExponents aL k d : Set (Fin n → ℕ))) ∧
    latticeBasisVec k a ∈
      Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
          (loopChiralExponents aL k d : Set (Fin n → ℕ))) := by
  have haL_last : aL ⟨n - 1, by omega⟩ + k ⟨0, by omega⟩ = d := by
    have hll := hL ⟨n - 1, by omega⟩
    rw [sum_loopExponentMatrix_mul_last (by omega), hk_last, mul_one] at hll
    exact hll
  have hone_mem : (1 : Fin n → ℕ) ∈ loopChiralExponents aL k d := by
    rw [mem_loopChiralExponents_iff]
    exact ⟨fun i ↦ by have := haL i; simp; omega, by simpa using hd.symm⟩
  have hnonzero : ∀ (a' : Fin (n - 1)), a'.1 ≠ 0 →
      latticeBasisVec k a' ∈
        Submodule.span ℤ
          ((fun s : Fin n → ℕ ↦ fun i ↦ (s i : ℤ) - 1) ''
            (loopChiralExponents aL k d : Set (Fin n → ℕ))) ∧
      latticeBasisVec k a' ∈
        Submodule.span ℤ
          ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
            (loopChiralExponents aL k d : Set (Fin n → ℕ))) := by
    intro a' ha'0
    let i0 : Fin n := ⟨0, by omega⟩
    let ia : Fin n := ⟨a'.1, by omega⟩
    let ib : Fin n := if a'.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    let il : Fin n := ⟨n - 1, by omega⟩
    have hib_val : ib.1 = if a'.1 = 1 then 2 else 1 := by
      by_cases h1 : a'.1 = 1 <;> simp [ib, h1]
    have h0a : i0 ≠ ia := Fin.ne_of_val_ne (by dsimp [i0, ia]; omega)
    have h0b : i0 ≠ ib :=
      Fin.ne_of_val_ne (by by_cases h1 : a'.1 = 1 <;> simp [i0, ib, h1])
    have h0l : i0 ≠ il := Fin.ne_of_val_ne (by dsimp [i0, il]; omega)
    have hab : ia ≠ ib :=
      Fin.ne_of_val_ne (by by_cases h1 : a'.1 = 1 <;> simp [ia, ib, h1])
    have hal : ia ≠ il := Fin.ne_of_val_ne (by dsimp [ia, il]; omega)
    have hbl : ib ≠ il := Fin.ne_of_val_ne (by dsimp [il]; rw [hib_val]; split_ifs <;> omega)
    have hsum4 : k i0 + k ia + k ib + k il ≤ d := by
      rw [hd]; exact sum_four_le_sum_univ k h0a h0b h0l hab hal hbl
    have hkb := hk_pos ib; have hka := hk_pos ia
    have hkil : k il = 1 := hk_last
    have haL_il : aL il + k i0 = d := haL_last
    have hkia : k ⟨a'.1, by omega⟩ = k ia := rfl
    let w : Fin n → ℕ :=
      fun j ↦ if j = i0 then 1 else if j = ib then 1 else if j = il then d - k i0 - k ib else 0
    let w' : Fin n → ℕ := fun j ↦
      if j = i0 then 1 else if j = ia then 1 else if j = ib then 1
      else if j = il then d - k i0 - k ia - k ib else 0
    have hw_mem : w ∈ loopChiralExponents aL k d := by
      rw [mem_loopChiralExponents_iff]
      refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp [w]; split_ifs with h1 h2 h3
        · have := haL j; omega
        · have := haL j; omega
        · subst h3; omega
        · have := haL j; omega
      · have hsub : ∑ j : Fin n, k j * w j =
            ∑ j ∈ ({i0, ib, il} : Finset (Fin n)), k j * w j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [w, hj.1, hj.2.1, hj.2.2]
        rw [hsub, Finset.sum_insert (by simp [h0b, h0l]), Finset.sum_insert (by simp [hbl]),
          Finset.sum_singleton]
        simp [w, h0b.symm, h0l.symm, hbl.symm, hkil]
        omega
    have hw'_mem : w' ∈ loopChiralExponents aL k d := by
      rw [mem_loopChiralExponents_iff]
      refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp [w']; split_ifs with h1 h2 h3 h4
        · have := haL j; omega
        · have := haL j; omega
        · have := haL j; omega
        · subst h4; omega
        · have := haL j; omega
      · have hsub : ∑ j : Fin n, k j * w' j =
            ∑ j ∈ ({i0, ia, ib, il} : Finset (Fin n)), k j * w' j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [w', hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
        rw [hsub, Finset.sum_insert (by simp [h0a, h0b, h0l]),
          Finset.sum_insert (by simp [hab, hal]), Finset.sum_insert (by simp [hbl]),
          Finset.sum_singleton]
        simp [w', h0a.symm, h0b.symm, h0l.symm, hab.symm, hal.symm, hbl.symm, hkil]
        omega
    have hdiff : ((fun j ↦ (w j : ℤ)) - (fun j ↦ (w' j : ℤ))) = latticeBasisVec k a' := by
      ext j
      simp only [Pi.sub_apply, latticeBasisVec_apply]
      by_cases hj0 : j = i0
      · subst hj0
        have h1 : (0 : ℕ) ≠ a'.1 := ha'0.symm
        have h2 : (0 : ℕ) ≠ n - 1 := by omega
        simp [w, w', i0, h1, h2]
      · by_cases hja : j = ia
        · subst hja; simp [w, w', h0a.symm, hab, hal, ia]
        · by_cases hjb : j = ib
          · subst hjb
            have h1 : ib.1 ≠ a'.1 := fun h ↦ hab (Fin.ext h.symm)
            have h2 : ib.1 ≠ n - 1 := fun h ↦ hbl (Fin.ext h)
            simp [w, w', h0b.symm, hab.symm, h1, h2]
          · by_cases hjl : j = il
            · subst hjl
              have h1 : n - 1 ≠ a'.1 := by omega
              simp only [w, w', h0l.symm, hal.symm, hbl.symm, ↓reduceIte, il, h1, hkia]
              omega
            · have h1 : j.1 ≠ a'.1 := fun h ↦ hja (Fin.ext h)
              have h2 : j.1 ≠ n - 1 := fun h ↦ hjl (Fin.ext h)
              simp [w, w', hj0, hja, hjb, hjl, h1, h2]
    rw [← hdiff]
    exact sub_mem_span_of_mem_finset (loopChiralExponents aL k d) hw_mem hw'_mem
  by_cases ha0 : a.1 = 0
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let il : Fin n := ⟨n - 1, by omega⟩
    have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
    have h0l : i0 ≠ il := Fin.ne_of_val_ne (by dsimp [i0, il]; omega)
    have h1l : i1 ≠ il := Fin.ne_of_val_ne (by dsimp [i1, il]; omega)
    have hsum4 : k i0 + k i1 + k i2 + k il ≤ d := by
      rw [hd]; exact sum_base_four_le hn k
    have hkil : k il = 1 := hk_last
    have haL_il : aL il + k i0 = d := haL_last
    have hki0 : k ⟨0, by omega⟩ = k i0 := rfl
    have hki1 : k ⟨1, by omega⟩ = k i1 := rfl
    by_cases hlt : k i0 + 1 < d - k i0
    · let z : Fin n → ℕ := fun j ↦ if j = i0 then 0 else if j = il then k i0 + 1 else 1
      have hz_mem : z ∈ loopChiralExponents aL k d := by
        rw [mem_loopChiralExponents_iff]
        refine ⟨fun j ↦ ?_, ?_⟩
        · dsimp [z]; split_ifs with h1 h2
          · have := haL j; omega
          · subst h2; omega
          · have := haL j; omega
        · have hsplit : ∑ j : Fin n, k j * z j + k i0 + k il =
              (∑ j : Fin n, k j) + (k i0 + 1) := by
            have h1 : ∀ j : Fin n, k j * z j + (if j = i0 then k i0 else 0) +
                (if j = il then k il else 0) = k j + (if j = il then k i0 + 1 else 0) := by
              intro j
              by_cases hj0 : j = i0
              · subst hj0; simp [z, h0l]
              · by_cases hjl : j = il
                · subst hjl; simp [z, h0l.symm, hkil]; omega
                · simp [z, hj0, hjl]
            have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
              fun j _ ↦ h1 j
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              at hsum_eq
            exact hsum_eq
          omega
      have hdiff : ((fun j ↦ (z j : ℤ)) - (fun j ↦ ((1 : Fin n → ℕ) j : ℤ))) =
          latticeBasisVec k a := by
        ext j
        simp only [Pi.sub_apply, Pi.one_apply, Nat.cast_one, latticeBasisVec_apply, ha0]
        by_cases hj0 : j = i0
        · subst hj0; simp [z, i0]
        · by_cases hjl : j = il
          · subst hjl
            have h1 : n - 1 ≠ 0 := by omega
            simp [z, h0l.symm, il, h1, hki0]
          · have h1 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have h2 : j.1 ≠ n - 1 := fun h ↦ hjl (Fin.ext h)
            simp [z, hj0, hjl, h1, h2]
      rw [← hdiff]
      exact sub_mem_span_of_mem_finset (loopChiralExponents aL k d) hz_mem hone_mem
    · have hL0 : aL i0 * k i0 + k i1 = d := by
        have h := hL i0
        rw [sum_loopExponentMatrix_mul_succ aL k (t := 0) (by omega)] at h
        exact h
      have hL1 : aL i1 * k i1 + k i2 = d := by
        have h := hL i1
        rw [sum_loopExponentMatrix_mul_succ aL k (t := 1) (by omega)] at h
        exact h
      have haL0 : 2 ≤ aL i0 := haL i0
      have hk0 := hk_pos i0; have hk1 := hk_pos i1; have hk2 := hk_pos i2
      have h2k0 : 2 * k i0 ≤ aL i0 * k i0 := Nat.mul_le_mul_right (k i0) haL0
      have hd_eq : d = 2 * k i0 + 1 := by omega
      have hk1_eq : k i1 = 1 := by omega
      have haL1_ge : 3 ≤ aL i1 := by
        rw [hk1_eq, mul_one] at hL1
        omega
      let z : Fin n → ℕ :=
        fun j ↦ if j = i0 then 0 else if j = i1 then 2 else if j = il then k i0 else 1
      have hz_mem : z ∈ loopChiralExponents aL k d := by
        rw [mem_loopChiralExponents_iff]
        refine ⟨fun j ↦ ?_, ?_⟩
        · dsimp [z]; split_ifs with h1 h2 h3
          · have := haL j; omega
          · subst h2; omega
          · subst h3; omega
          · have := haL j; omega
        · have h1 : ∀ j : Fin n, k j * z j + (if j = i0 then k i0 else 0) +
              (if j = il then k il else 0) =
              k j + (if j = i1 then k i1 else 0) + (if j = il then k i0 else 0) := by
            intro j
            by_cases hj0 : j = i0
            · subst hj0; simp [z, h01, h0l]
            · by_cases hj1 : j = i1
              · subst hj1; simp [z, h01.symm, h1l]; ring
              · by_cases hjl : j = il
                · subst hjl; simp [z, h0l.symm, h1l.symm, hkil]; omega
                · simp [z, hj0, hj1, hjl]
          have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
            fun j _ ↦ h1 j
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            at hsum_eq
          omega
      let a1 : Fin (n - 1) := ⟨1, by omega⟩
      have h0l' : (0 : ℕ) ≠ n - 1 := by omega
      have h1l' : (1 : ℕ) ≠ n - 1 := by omega
      have hdiff : ((fun j ↦ (z j : ℤ)) - (fun j ↦ ((1 : Fin n → ℕ) j : ℤ))) =
          latticeBasisVec k a - latticeBasisVec k a1 := by
        ext j
        simp only [Pi.sub_apply, Pi.one_apply, Nat.cast_one, latticeBasisVec_apply, ha0]
        by_cases hj0 : j = i0
        · subst hj0; simp [z, i0, a1, h0l']
        · by_cases hj1 : j = i1
          · subst hj1; simp [z, h01.symm, i1, a1, h1l']
          · by_cases hjl : j = il
            · subst hjl
              simp only [z, h0l.symm, h1l.symm, ↓reduceIte, il, a1, h0l'.symm, h1l'.symm,
                hki0, hki1, hk1_eq]
              push_cast; ring
            · have h1 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
              have h2 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
              have h3 : j.1 ≠ n - 1 := fun h ↦ hjl (Fin.ext h)
              simp [z, hj0, hj1, hjl, a1, h1, h2, h3]
      have hsub := sub_mem_span_of_mem_finset (loopChiralExponents aL k d) hz_mem hone_mem
      have ha1_mem := hnonzero a1 (by change (1 : ℕ) ≠ 0; omega)
      rw [hdiff] at hsub
      refine ⟨?_, ?_⟩
      · simpa using Submodule.add_mem _ hsub.1 ha1_mem.1
      · simpa using Submodule.add_mem _ hsub.2 ha1_mem.2
  · exact hnonzero a ha0

/-- **Universal shifted loop $\mathbb{Z}$-span theorem** ($n \ge 4$): the shifted loop chiral
exponents $\{ s - \mathbf{1} \mid s \in S(1) \}$ span the entire $(n - 1)$-dimensional kernel
lattice `weightKernelLattice k` over $\mathbb{Z}$. -/
theorem span_loopChiralExponents_sub_one {n : ℕ} (hn : 4 ≤ n)
    {aL k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d) :
    Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ fun i ↦ (s i : ℤ) - 1) ''
          (loopChiralExponents aL k d : Set (Fin n → ℕ))) =
      weightKernelLattice k := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, mem_weightKernelLattice_iff]
    rw [Finset.mem_coe, mem_loopChiralExponents_iff] at hs
    have hsum : ∑ i : Fin n, (k i : ℤ) * ((s i : ℤ) - 1) =
        ((∑ i : Fin n, k i * s i : ℕ) : ℤ) - ((∑ i : Fin n, k i : ℕ) : ℤ) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_mul]
    rw [hsum, hs.2, ← hd, sub_self]
  · rw [← span_latticeBasisVec_eq_weightKernelLattice (by omega) hk_last, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact (loopChiralExponents_latticeBasisVec_mem hn hk_pos hk_last hd haL hL a).1

/-- **Universal loop $\mathbb{Z}$-span theorem** ($n \ge 4$): the loop chiral exponents
$S(1)$ span the entire degree-divisible lattice `weightDivLattice k d` over $\mathbb{Z}$. -/
theorem span_loopChiralExponents {n : ℕ} (hn : 4 ≤ n)
    {aL k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d) :
    Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
          (loopChiralExponents aL k d : Set (Fin n → ℕ))) =
      weightDivLattice k d := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, mem_weightDivLattice_iff]
    rw [Finset.mem_coe, mem_loopChiralExponents_iff] at hs
    have hsum : ∑ i : Fin n, (k i : ℤ) * ((Int.ofNat ∘ s) i) = (d : ℤ) := by
      simpa only [Function.comp_apply, Int.ofNat_eq_natCast, ← Nat.cast_mul, ← Nat.cast_sum] using
        congrArg (Nat.cast : ℕ → ℤ) hs.2
    rw [hsum]
  · have hker_le : weightKernelLattice k ≤
        Submodule.span ℤ ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
          (loopChiralExponents aL k d : Set (Fin n → ℕ))) := by
      rw [← span_latticeBasisVec_eq_weightKernelLattice (by omega) hk_last, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact (loopChiralExponents_latticeBasisVec_mem hn hk_pos hk_last hd haL hL a).2
    have hone_mem : (1 : Fin n → ℕ) ∈ loopChiralExponents aL k d := by
      rw [mem_loopChiralExponents_iff]
      exact ⟨fun i ↦ by have := haL i; simp; omega, by simpa using hd.symm⟩
    have hone_span : (Int.ofNat ∘ (1 : Fin n → ℕ)) ∈
        Submodule.span ℤ ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
          (loopChiralExponents aL k d : Set (Fin n → ℕ))) :=
      Submodule.subset_span ⟨1, hone_mem, rfl⟩
    intro v hv
    obtain ⟨m, hm⟩ := (mem_weightDivLattice_iff k d v).mp hv
    have hv_sub : v - m • (Int.ofNat ∘ (1 : Fin n → ℕ)) ∈ weightKernelLattice k := by
      rw [mem_weightKernelLattice_iff]
      have hone_sum : ∑ i : Fin n, (k i : ℤ) * ((Int.ofNat ∘ (1 : Fin n → ℕ)) i) = (d : ℤ) := by
        simp only [Function.comp_apply, Pi.one_apply, Int.ofNat_eq_natCast, Nat.cast_one, mul_one,
          ← Nat.cast_sum, ← hd]
      have hcalc : ∑ i : Fin n, (k i : ℤ) * (v i - m * ((Int.ofNat ∘ (1 : Fin n → ℕ)) i)) =
          (∑ i : Fin n, (k i : ℤ) * v i) -
            m * ∑ i : Fin n, (k i : ℤ) * ((Int.ofNat ∘ (1 : Fin n → ℕ)) i) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hcalc, hm, hone_sum]; ring
    have hadd := Submodule.add_mem _ (hker_le hv_sub) (Submodule.smul_mem _ m hone_span)
    simpa using hadd

/-- Generic bridge from a $\mathbb{Z}$-span equal to
`weightDivLattice M.clearedWeight M.clearedWeightDegree` to equality of the generated dual
symmetry subgroup with `krawitzDualSubgroup M (jSymmetrySubgroup M) = slSymmetrySubgroup Mᵀ`. -/
theorem closure_eq_krawitzDualSubgroup_jSymmetrySubgroup_of_span_eq {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M.HasPositiveRationalWeights)
    (S : Finset (Fin n → ℕ))
    (hspan : Submodule.span ℤ ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) '' (S : Set (Fin n → ℕ))) =
      weightDivLattice M.clearedWeight M.clearedWeightDegree) :
    AddSubgroup.closure
        (Set.range fun s : S ↦ (Mᵀ).expSymmetryMk (Int.ofNat ∘ s.1)) =
      krawitzDualSubgroup M (jSymmetrySubgroup M) := by
  rw [krawitzDualSubgroup_jSymmetrySubgroup]
  refine le_antisymm ?_ ?_
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, mem_slSymmetrySubgroup_transpose_mk_iff_dvd hM]
    have hs : (Int.ofNat ∘ s.1) ∈ weightDivLattice M.clearedWeight M.clearedWeightDegree := by
      rw [← hspan]; exact Submodule.subset_span ⟨s.1, s.2, rfl⟩
    exact (mem_weightDivLattice_iff _ _ _).mp hs
  · intro γ hγ
    obtain ⟨v, rfl⟩ := expSymmetryMk_surjective Mᵀ γ
    have hv : v ∈ Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) '' (S : Set (Fin n → ℕ))) := by
      rw [hspan, mem_weightDivLattice_iff]
      exact (mem_slSymmetrySubgroup_transpose_mk_iff_dvd hM v).mp hγ
    clear hγ
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, rfl⟩
      exact AddSubgroup.subset_closure ⟨⟨s, hs⟩, rfl⟩
    | zero =>
      rw [map_zero]; exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    | smul c x _ hx =>
      rw [LinearMap.map_smul]; exact AddSubgroup.zsmul_mem _ hx c

private lemma gcd_eq_one_of_last_eq_one {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ}
    (hk_last : k ⟨n - 1, by omega⟩ = 1) :
    (Finset.univ : Finset (Fin n)).gcd k = 1 := by
  have hdvd : (Finset.univ : Finset (Fin n)).gcd k ∣ k ⟨n - 1, by omega⟩ :=
    Finset.gcd_dvd (Finset.mem_univ _)
  rw [hk_last] at hdvd
  exact Nat.dvd_one.mp hdvd

/-- **Krawitz dual group generation by loop chiral exponents** ($n \ge 4$): the dual phase
symmetries $\rho_s^{\mathsf{T}}$ for $s \in S(1)$ generate the full Krawitz dual subgroup
$J_{L(a^L)}^{\mathsf{T}} = \mathrm{SL}(L(a^L)^{\mathsf{T}})$. -/
theorem closure_loopChiralExponents_eq_krawitzDual {n : ℕ} (hn : 4 ≤ n)
    {aL k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d) :
    AddSubgroup.closure
        (Set.range fun s : loopChiralExponents aL k d ↦
          (loopExponentMatrix aL)ᵀ.expSymmetryMk (Int.ofNat ∘ s.1)) =
      krawitzDualSubgroup (loopExponentMatrix aL)
        (jSymmetrySubgroup (loopExponentMatrix aL)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hns := isNonsingularExponent_loopExponentMatrix (by omega) haL
  obtain ⟨hpos, hcw, hdeg, _⟩ := clearedWeight_eq_of_sum_mul_eq_of_gcd_eq_one hns hk_pos
    (gcd_eq_one_of_last_eq_one (by omega) hk_last) hL
  refine closure_eq_krawitzDualSubgroup_jSymmetrySubgroup_of_span_eq hpos _ ?_
  rw [hcw, hdeg]
  exact span_loopChiralExponents hn hk_pos hk_last hd haL hL

/-- **Krawitz dual group generation by chain chiral exponents** ($n \ge 4$): the dual phase
symmetries $\rho_s^{\mathsf{T}}$ for $s \in S(2)$ generate the full Krawitz dual subgroup
$J_{C(a^C)}^{\mathsf{T}} = \mathrm{SL}(C(a^C)^{\mathsf{T}})$. -/
theorem closure_chainChiralExponents_eq_krawitzDual {n : ℕ} (hn : 4 ≤ n)
    {aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d) :
    AddSubgroup.closure
        (Set.range fun s : chainChiralExponents aC k d ↦
          (chainExponentMatrix aC)ᵀ.expSymmetryMk (Int.ofNat ∘ s.1)) =
      krawitzDualSubgroup (chainExponentMatrix aC)
        (jSymmetrySubgroup (chainExponentMatrix aC)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hns := (isNonsingularExponent_chainExponentMatrix_iff aC).mpr fun i ↦ by
    have := haC i; omega
  obtain ⟨hpos, hcw, hdeg, _⟩ := clearedWeight_eq_of_sum_mul_eq_of_gcd_eq_one hns hk_pos
    (gcd_eq_one_of_last_eq_one (by omega) hk_last) hC
  refine closure_eq_krawitzDualSubgroup_jSymmetrySubgroup_of_span_eq hpos _ ?_
  rw [hcw, hdeg]
  exact span_chainChiralExponents hn hk_pos hk_last hd haC hC

end LatticeBasisAndUniversalSpans

section Row4ErrataWitnesses

/-- On Row 4 (`table1Rows 3`), the integer vector `vec5 0 1 1 1 4` equals the
shifted lattice basis vector $\vec{V}_0 + \mathbf{1}$. -/
theorem row4_V0_shift_eq_latticeBasisVec_add_one :
    (fun i : Fin 5 ↦ (vec5 0 1 1 1 4 i : ℤ)) =
      latticeBasisVec (table1Rows 3).kShared 0 + 1 := by
  rw [table1Rows_three]
  ext i
  fin_cases i <;> decide

/-- Row 4 loop erratum witness refuting literal containment of $\vec{V}_0 + \mathbf{1}$ in
$S(1)$: on Row 4 (`k = (3, 1, 1, 1, 1)`, `d = 7`, `A^L = (2, 6, 6, 6, 4)`), the shifted vector
`(0, 1, 1, 1, 4) = V_0 + 1` violates the loop upper bound $\mu_4 < A_4^L = 4$. -/
theorem row4_V0_shift_notMem_loopChiralExponents :
    vec5 0 1 1 1 4 ∉ loopChiralExponents (table1Rows 3).aLoop (table1Rows 3).kShared 7 := by
  rw [mem_loopChiralExponents_iff, table1Rows_three]
  intro h
  have h4 := h.1 4
  simp only [vec5_four] at h4
  omega

/-- On Row 4 (`table1Rows 3`), the integer vector `vec5 1 1 0 1 2` equals the
shifted lattice basis vector $\vec{V}_2 + \mathbf{1}$. -/
theorem row4_V2_shift_eq_latticeBasisVec_add_one :
    (fun i : Fin 5 ↦ (vec5 1 1 0 1 2 i : ℤ)) =
      latticeBasisVec (table1Rows 3).kShared 2 + 1 := by
  rw [table1Rows_three]
  ext i
  fin_cases i <;> decide

/-- Row 4 chain erratum witness refuting literal containment of $\vec{V}_2 + \mathbf{1}$ in
$S(2)$: on Row 4 (`A^C = (2, 6, 6, 6, 7)`), the shifted vector `(1, 1, 0, 1, 2) = V_2 + 1` fails
`IsChainMilnorExponent` because $\mu_0 = 1 = A_0^C - 1$ and $\mu_1 = 1 \ne 0$. -/
theorem row4_V2_shift_notMem_chainChiralExponents :
    vec5 1 1 0 1 2 ∉ chainChiralExponents (table1Rows 3).aChain (table1Rows 3).kShared 7 := by
  rw [mem_chainChiralExponents_iff, table1Rows_three]
  intro h
  have hc := (isChainMilnorExponent_add_two _ _).mp h.1
  rcases hc.2 with hlt | ⟨_, h1, _⟩
  · simp only [vec5_zero] at hlt; omega
  · simp only [vec5_one] at h1; omega

/-- Row 4 fundamental monomial chain-basis erratum witness: on Row 4 (`A^C = (2, 6, 6, 6, 7)`),
the fundamental exponent $\mathbf{1} = (1, 1, 1, 1, 1)$ does not belong to
`chainChiralExponents`. -/
theorem row4_fundamentalMonomial_notMem_chainChiralExponents :
    (1 : Fin 5 → ℕ) ∉ chainChiralExponents (table1Rows 3).aChain (table1Rows 3).kShared 7 := by
  rw [mem_chainChiralExponents_iff, table1Rows_three]
  intro h
  have hc := (isChainMilnorExponent_add_two _ _).mp h.1
  rcases hc.2 with hlt | ⟨_, h1, _⟩
  · simp only [Pi.one_apply, vec5_zero] at hlt; omega
  · simp only [Pi.one_apply] at h1; omega

/-- Row 4 fundamental monomial vanishing in the Milnor algebra: on Row 4, the fundamental
monomial $e_h = \prod_{i = 0}^4 X_i$ vanishes in the Milnor algebra of the chain polynomial
$W_{C(A^C)}^0$ because $X_0 X_1 \in J(W_{C(A^C)}^0)$. -/
theorem row4_fundamentalMonomial_eq_zero_milnor :
    mkMilnor (invertiblePoly ℂ (chainExponentMatrix (table1Rows 3).aChain))
      (fundamentalMonomial ℂ (Fin 5)) = 0 := by
  rw [RingTheory.mkMilnor_eq_zero_iff]
  have ha0 : (((table1Rows 3).aChain 0 : ℕ) : ℂ) ≠ 0 := by
    rw [table1Rows_three]; simp
  have hmem := X_zero_pow_pred_mul_X_one_mem_jacobianIdeal_chain (K := ℂ)
    (a := (table1Rows 3).aChain) ha0
  have ha0_eq : (table1Rows 3).aChain 0 = 2 := by rw [table1Rows_three]; rfl
  rw [ha0_eq, show 2 - 1 = 1 by decide, pow_one] at hmem
  have hfac : fundamentalMonomial ℂ (Fin 5) =
      ((X 0 : MvPolynomial (Fin 5) ℂ) * X 1) * (X 2 * X 3 * X 4) := by
    rw [fundamentalMonomial_def, Fin.prod_univ_five]
    ring
  rw [hfac]
  exact Ideal.mul_mem_right _ _ hmem

end Row4ErrataWitnesses

end Papers.arxiv_2012_03320
