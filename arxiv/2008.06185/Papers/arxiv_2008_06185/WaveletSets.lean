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
# Wavelet Sets and Multiwavelet Sets on the Locally Compact Vilenkin Group $G$

This module formalizes Section 3 ("Wavelet sets", `main.tex:378-473`) of Mahapatra, Swain, and
Singh, *Wavelet Sets and Generalized Scaling Sets on Vilenkin Group* (`arXiv:2008.06185v1`),
including wavelet atoms, orthonormal wavelets and multiwavelets in $L^2(G)$, wavelet sets and
multiwavelet sets in $G^*$, almost-everywhere $H^\perp$-translation congruence and dilation tiling,
Theorem 3.2 (measure-one characterization of a.e.-disjoint $H^\perp$-translates), the $L^1(U^*)$
Fourier uniqueness and $H^\perp$-periodization Parseval theorem, Theorem 3.3 (characterization of
single wavelet sets), Theorem 3.4 (characterization of multiwavelet sets), and the concrete coset
multiwavelet set construction.

## Main declarations

- `Papers.arxiv_2008_06185.waveletAtom`, `Papers.arxiv_2008_06185.IsVilenkinWavelet`,
  `Papers.arxiv_2008_06185.IsWaveletSet`, `Papers.arxiv_2008_06185.IsVilenkinMultiwavelet`,
  `Papers.arxiv_2008_06185.IsMultiwaveletSet`: wavelet atoms $\psi_{j,\alpha}$ (Definition 3.1),
  wavelets, multiwavelets, wavelet sets, and multiwavelet sets.
- `Papers.arxiv_2008_06185.pairwise_aeDisjoint_and_iUnion_ae_eq_iff_tsum_indicator`,
  `Papers.arxiv_2008_06185.pairwise_aeDisjoint_and_iUnion_ae_eq_univ_iff_tsum_indicator_eq_one`:
  indicator-series characterizations of countable a.e. partitions and tilings.
- `Papers.arxiv_2008_06185.IsAeTranslationCongruent`,
  `Papers.arxiv_2008_06185.TilesByDilationAe`,
  `Papers.arxiv_2008_06185.MultiTilesByDilationAe`: a.e. $H^\perp$-translation congruence and
  a.e. dilation tiling of $G^*$.
- `Papers.arxiv_2008_06185.ae_disjoint_translates_iff_measure_eq_one`: Theorem 3.2, proving that
  for a measurable set $S \subseteq G^*$ whose $H^\perp$-translates cover $G^*$ a.e., pairwise a.e.
  disjointness of $\{S \oplus h\}_{h \in H^\perp}$ is equivalent to $\mu^*(S) = 1$.
- `Papers.arxiv_2008_06185.orthonormal_translateL2_hElem_iff_tsum`: $H^\perp$-periodization
  characterization of orthonormal $H$-translates in $L^2(G)$.
- `Papers.arxiv_2008_06185.isWaveletSet_iff`,
  `Papers.arxiv_2008_06185.isMultiwaveletSet_iff`: Theorems 3.3 and 3.4, characterizing wavelet
  sets and multiwavelet sets via a.e. dilation tiling and a.e. $H^\perp$-translation congruence to
  $U^*$.
- `Papers.arxiv_2008_06185.isMultiwaveletSet_coset`: concrete multiwavelet set construction
  proving that the coset family $\Omega_i = U^* \oplus \omega_{[i+1]}$ ($1 \le i \le p-1$) forms a
  multiwavelet set in $G^*$ (`main.tex:468-472`).
-/

public section

namespace Papers.arxiv_2008_06185

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-! ### 1. Wavelet Atoms, Wavelets, Wavelet Sets, and Multiwavelet Sets -/

/-- Wavelet atom $\psi_{j,\alpha}(x) = p^{j/2}\psi(A^j x \ominus h_{[\alpha]}) =
D_j(T_{h_{[\alpha]}}\psi)(x)$ in $L^2(G)$ (`main.tex:364`, `392`). -/
noncomputable def waveletAtom (p : ℕ) (hp : 2 ≤ p) (ψ : Lp ℂ 2 (lcVilenkinHaar p hp))
    (j : ℤ) (α : ℕ) : Lp ℂ 2 (lcVilenkinHaar p hp) :=
  dilateL2 p hp j (translateL2 p hp (hElem p α) ψ)

theorem waveletAtom_def (p : ℕ) (hp : 2 ≤ p) (ψ : Lp ℂ 2 (lcVilenkinHaar p hp))
    (j : ℤ) (α : ℕ) :
    waveletAtom p hp ψ j α = dilateL2 p hp j (translateL2 p hp (hElem p α) ψ) := by rfl

theorem orthonormal_waveletAtom_iff {p : ℕ} (hp : 2 ≤ p)
    (ψ : Lp ℂ 2 (lcVilenkinHaar p hp)) (j : ℤ) :
    Orthonormal ℂ (fun α : ℕ ↦ waveletAtom p hp ψ j α) ↔
      Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) ψ) :=
  (dilateL2 p hp j).toLinearIsometry.orthonormal_comp_iff

theorem plancherelEquiv_waveletAtom {p : ℕ} (hp : 2 ≤ p)
    (ψ : Lp ℂ 2 (lcVilenkinHaar p hp)) (j : ℤ) (α : ℕ) :
    plancherelEquiv p hp (waveletAtom p hp ψ j α) =
      dilateL2 p hp (-j) (modulateL2 p hp (hElem p α) (plancherelEquiv p hp ψ)) := by
  rw [waveletAtom_def, plancherelEquiv_dilateL2, plancherelEquiv_translateL2]

/-- A function $\psi \in L^2(G)$ is an orthonormal wavelet on the Vilenkin group $G$ if the family
$\{\psi_{j,\alpha}\}_{(j,\alpha) \in \mathbb{Z} \times \mathbb{N}}$ is an orthonormal basis of
$L^2(G)$ (`main.tex:364`, `392`). -/
def IsVilenkinWavelet (p : ℕ) (hp : 2 ≤ p) (ψ : Lp ℂ 2 (lcVilenkinHaar p hp)) : Prop :=
  Orthonormal ℂ (fun idx : ℤ × ℕ ↦ waveletAtom p hp ψ idx.1 idx.2) ∧
    (Submodule.span ℂ (Set.range (fun idx : ℤ × ℕ ↦ waveletAtom p hp ψ idx.1 idx.2)))ᗮ = ⊥

/-- Definition 3.1 (`main.tex:391-393`): A measurable subset $\Omega \subseteq G^*$ is called a
wavelet set if $\psi = \check{\mathbf{1}}_\Omega$ is a wavelet in $L^2(G)$. -/
def IsWaveletSet (p : ℕ) (hp : 2 ≤ p) (Ω : Set (LcVilenkinGroup p)) : Prop :=
  ∃ (hΩ : MeasurableSet Ω) (hfin : lcVilenkinHaar p hp Ω ≠ ∞),
    IsVilenkinWavelet p hp ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ hfin (1 : ℂ)))

/-- A tuple $\psi = (\psi_1, \dots, \psi_{p-1})$ in $L^2(G)$ is an orthonormal multiwavelet on $G$
if $\{\psi_{i,j,\alpha}\}_{(i,j,\alpha) \in \mathrm{Fin}(p-1) \times \mathbb{Z} \times \mathbb{N}}$
forms an orthonormal basis of $L^2(G)$ (`main.tex:362-366`, `468-472`). -/
def IsVilenkinMultiwavelet (p : ℕ) (hp : 2 ≤ p)
    (ψ : Fin (p - 1) → Lp ℂ 2 (lcVilenkinHaar p hp)) : Prop :=
  Orthonormal ℂ (fun idx : Fin (p - 1) × ℤ × ℕ ↦ waveletAtom p hp (ψ idx.1) idx.2.1 idx.2.2) ∧
    (Submodule.span ℂ
      (Set.range (fun idx : Fin (p - 1) × ℤ × ℕ ↦ waveletAtom p hp (ψ idx.1) idx.2.1 idx.2.2)))ᗮ = ⊥

/-- A family $\Omega : \mathrm{Fin}(p-1) \to \mathrm{Set}(G^*)$ of measurable subsets of $G^*$
forms a multiwavelet set if $(\check{\mathbf{1}}_{\Omega_1}, \dots,
\check{\mathbf{1}}_{\Omega_{p-1}})$ is an orthonormal multiwavelet in $L^2(G)$
(`main.tex:468-472`). -/
def IsMultiwaveletSet (p : ℕ) (hp : 2 ≤ p)
    (Ω : Fin (p - 1) → Set (LcVilenkinGroup p)) : Prop :=
  ∃ (hΩ : ∀ i, MeasurableSet (Ω i)) (hfin : ∀ i, lcVilenkinHaar p hp (Ω i) ≠ ∞),
    IsVilenkinMultiwavelet p hp
      (fun i ↦ (plancherelEquiv p hp).symm (indicatorConstLp 2 (hΩ i) (hfin i) (1 : ℂ)))

/-! ### 2. Countable A.e. Partitions and Indicator Series -/

/-- For any countable family of sets $C : \iota \to \mathrm{Set}\, \alpha$, the pointwise sum of
`ℝ≥0∞`-valued indicators vanishes iff the point lies outside $\bigcup_i C_i$. -/
theorem tsum_indicator_one_eq_zero_iff {α ι : Type*} (C : ι → Set α) (x : α) :
    (∑' i : ι, (C i).indicator (1 : α → ℝ≥0∞) x) = 0 ↔ x ∉ ⋃ i, C i := by
  rw [tsum_eq_zero_iff, Set.mem_iUnion, not_exists]
  refine forall_congr' fun i ↦ ?_
  by_cases hx : x ∈ C i <;> simp [hx]

/-- For any family of sets $C : \iota \to \mathrm{Set}\, \alpha$, the pointwise sum of
`ℝ≥0∞`-valued indicators is at least $1$ iff the point belongs to $\bigcup_i C_i$. -/
theorem one_le_tsum_indicator_one_iff {α ι : Type*} (C : ι → Set α) (x : α) :
    1 ≤ (∑' i : ι, (C i).indicator (1 : α → ℝ≥0∞) x) ↔ x ∈ ⋃ i, C i := by
  constructor
  · intro hle
    by_contra hnot
    rw [(tsum_indicator_one_eq_zero_iff C x).mpr hnot] at hle
    exact absurd hle (by norm_num)
  · rintro ⟨_, ⟨i, rfl⟩, hxi⟩
    calc (1 : ℝ≥0∞) = (C i).indicator (1 : α → ℝ≥0∞) x := by simp [hxi]
      _ ≤ ∑' j : ι, (C j).indicator (1 : α → ℝ≥0∞) x :=
        le_tsum (fun j : ι ↦ (C j).indicator (1 : α → ℝ≥0∞) x) i

/-- For any family of sets $C : \iota \to \mathrm{Set}\, \alpha$, the pointwise sum of
`ℝ≥0∞`-valued indicators is at most $1$ iff $x$ belongs to at most one $C_i$. -/
theorem tsum_indicator_one_le_one_iff {α ι : Type*} (C : ι → Set α) (x : α) :
    (∑' i : ι, (C i).indicator (1 : α → ℝ≥0∞) x) ≤ 1 ↔
      ∀ i₁ i₂ : ι, i₁ ≠ i₂ → x ∉ C i₁ ∩ C i₂ := by
  classical
  constructor
  · intro hle i₁ i₂ hne ⟨h1, h2⟩
    have h2le : (2 : ℝ≥0∞) ≤ ∑' i : ι, (C i).indicator (1 : α → ℝ≥0∞) x := by
      calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ = ∑ i ∈ ({i₁, i₂} : Finset ι), (C i).indicator (1 : α → ℝ≥0∞) x := by
          rw [Finset.sum_pair hne, Set.indicator_of_mem h1, Set.indicator_of_mem h2]; rfl
        _ ≤ ∑' i : ι, (C i).indicator (1 : α → ℝ≥0∞) x := sum_le_tsum ({i₁, i₂} : Finset ι)
    exact absurd (h2le.trans hle) (by norm_num)
  · intro hdisj
    by_cases hx : ∃ i, x ∈ C i
    · rcases hx with ⟨i₀, hi₀⟩
      rw [tsum_eq_single i₀]
      · simp [hi₀]
      · intro j hj
        have hnot : x ∉ C j := fun hjx ↦ hdisj i₀ j hj.symm ⟨hi₀, hjx⟩
        simp [hnot]
    · push Not at hx
      have h0 : (∑' i : ι, (C i).indicator (1 : α → ℝ≥0∞) x) = 0 := by
        rw [tsum_eq_zero_iff]; intro i; simp [hx i]
      rw [h0]; exact zero_le_one

/-- Pointwise identity: for any family of sets $C : \iota \to \mathrm{Set}\, \alpha$ and target set
$T \subseteq \alpha$, the sum of indicators equals $\mathbf{1}_T(x)$ iff $(x \in \bigcup_i C_i
\leftrightarrow x \in T)$ and $x$ lies in at most one $C_i$. -/
theorem tsum_indicator_one_eq_indicator_iff {α ι : Type*} (C : ι → Set α) (T : Set α) (x : α) :
    (∑' i : ι, (C i).indicator (1 : α → ℝ≥0∞) x) = T.indicator (1 : α → ℝ≥0∞) x ↔
      (x ∈ ⋃ i, C i ↔ x ∈ T) ∧ ∀ i₁ i₂ : ι, i₁ ≠ i₂ → x ∉ C i₁ ∩ C i₂ := by
  by_cases hxT : x ∈ T
  · rw [Set.indicator_of_mem hxT, Pi.one_apply, le_antisymm_iff,
      tsum_indicator_one_le_one_iff, one_le_tsum_indicator_one_iff]
    tauto
  · rw [Set.indicator_of_notMem hxT]
    constructor
    · intro h0
      have hnot : x ∉ ⋃ i, C i := (tsum_indicator_one_eq_zero_iff C x).mp h0
      exact ⟨⟨fun h ↦ absurd h hnot, fun h ↦ absurd h hxT⟩,
        (tsum_indicator_one_le_one_iff C x).mp (h0 ▸ zero_le_one)⟩
    · rintro ⟨hiff, _⟩
      exact (tsum_indicator_one_eq_zero_iff C x).mpr (mt hiff.mp hxT)

/-- Measure-theoretic characterization of countable a.e. partitions: a countable family $C_i$ is
pairwise a.e.-disjoint and covers $T$ up to measure zero iff $\sum'_i \mathbf{1}_{C_i} =
\mathbf{1}_T$ almost everywhere. -/
theorem pairwise_aeDisjoint_and_iUnion_ae_eq_iff_tsum_indicator
    {α ι : Type*} [MeasurableSpace α] [Countable ι] (μ : Measure α)
    (C : ι → Set α) (T : Set α) :
    (Pairwise (fun i₁ i₂ ↦ AEDisjoint μ (C i₁) (C i₂)) ∧ (⋃ i, C i) =ᵐ[μ] T) ↔
      ∀ᵐ x ∂μ, (∑' i : ι, (C i).indicator (1 : α → ℝ≥0∞) x) = T.indicator (1 : α → ℝ≥0∞) x := by
  have hdisj_iff :
      Pairwise (fun i₁ i₂ ↦ AEDisjoint μ (C i₁) (C i₂)) ↔
        ∀ᵐ x ∂μ, ∀ i₁ i₂ : ι, i₁ ≠ i₂ → x ∉ C i₁ ∩ C i₂ := by
    constructor
    · intro hpair
      rw [ae_all_iff]; intro i₁; rw [ae_all_iff]; intro i₂
      by_cases hne : i₁ = i₂
      · exact ae_of_all _ fun _ h ↦ absurd hne h
      · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hpair hne)] with x hx _
        exact hx
    · intro hae i₁ i₂ hne
      rw [AEDisjoint, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with x hx using hx i₁ i₂ hne
  rw [hdisj_iff, eventuallyEqSet_iff, ← eventually_and]
  exact eventually_congr (ae_of_all _ fun x ↦
    (and_comm.trans (tsum_indicator_one_eq_indicator_iff C T x).symm))

/-- Measure-theoretic characterization of countable a.e. tilings of the whole space: a countable
family $C_i$ is pairwise a.e.-disjoint and covers `Set.univ` up to measure zero iff
$\sum'_i \mathbf{1}_{C_i} = 1$ almost everywhere. -/
theorem pairwise_aeDisjoint_and_iUnion_ae_eq_univ_iff_tsum_indicator_eq_one
    {α ι : Type*} [MeasurableSpace α] [Countable ι] (μ : Measure α)
    (C : ι → Set α) :
    (Pairwise (fun i₁ i₂ ↦ AEDisjoint μ (C i₁) (C i₂)) ∧ (⋃ i, C i) =ᵐ[μ] (Set.univ : Set α)) ↔
      ∀ᵐ x ∂μ, (∑' i : ι, (C i).indicator (1 : α → ℝ≥0∞) x) = 1 := by
  simpa using pairwise_aeDisjoint_and_iUnion_ae_eq_iff_tsum_indicator μ C Set.univ

/-! ### 3. A.e. $H^\perp$-Translation Congruence, Dilation Tiling, and Theorem 3.2 -/

/-- Almost-everywhere $H$-translation congruence of measurable sets (`main.tex:398`, `456`, `471`):
a measurable subset $E$ is $H$-translation congruent to $F$ up to sets of measure zero if there
exists a countable measurable family $\{A_\alpha\}_{\alpha \in \mathbb{N}}$ partitioning $E$ up to
null sets such that $\{A_\alpha \oplus h_{[\alpha]}\}_{\alpha \in \mathbb{N}}$ partitions $F$ up to
null sets. -/
def IsAeTranslationCongruent (p : ℕ) (hp : 2 ≤ p) (E F : Set (LcVilenkinGroup p)) : Prop :=
  MeasurableSet E ∧ MeasurableSet F ∧
    ∃ A : ℕ → Set (LcVilenkinGroup p),
      (∀ α, MeasurableSet (A α)) ∧
      Pairwise (fun α₁ α₂ ↦ AEDisjoint (lcVilenkinHaar p hp) (A α₁) (A α₂)) ∧
      (⋃ α, A α) =ᵐ[lcVilenkinHaar p hp] E ∧
      Pairwise (fun α₁ α₂ ↦
        AEDisjoint (lcVilenkinHaar p hp)
          ((fun x ↦ x + hElem p α₁) '' A α₁) ((fun x ↦ x + hElem p α₂) '' A α₂)) ∧
      (⋃ α, (fun x ↦ x + hElem p α) '' A α) =ᵐ[lcVilenkinHaar p hp] F

/-- Equivalence of `ℕ` induced by subtracting $h_{[\alpha]}$ in $H^\perp$. -/
noncomputable def hElemSubEquiv (p : ℕ) (hp : 2 ≤ p) (α : ℕ) : ℕ ≃ ℕ where
  toFun γ := natLambda p (hElem p γ - hElem p α)
  invFun δ := natLambda p (hElem p δ + hElem p α)
  left_inv γ := by
    dsimp
    rw [hElem_natLambda_of_mem hp
      ((discreteSubgroup p).sub_mem (hElem_mem_discreteSubgroup p γ)
        (hElem_mem_discreteSubgroup p α)), sub_add_cancel, natLambda_hElem hp]
  right_inv δ := by
    dsimp
    rw [hElem_natLambda_of_mem hp
      ((discreteSubgroup p).add_mem (hElem_mem_discreteSubgroup p δ)
        (hElem_mem_discreteSubgroup p α)), add_sub_cancel_right, natLambda_hElem hp]

@[simp]
theorem hElem_hElemSubEquiv {p : ℕ} (hp : 2 ≤ p) (α γ : ℕ) :
    hElem p (hElemSubEquiv p hp α γ) = hElem p γ - hElem p α :=
  hElem_natLambda_of_mem hp
    ((discreteSubgroup p).sub_mem (hElem_mem_discreteSubgroup p γ)
      (hElem_mem_discreteSubgroup p α))

/-- Equivalence of `ℕ` induced by negating $h_{[\alpha]}$ in $H^\perp$. -/
noncomputable def hElemNegEquiv (p : ℕ) (hp : 2 ≤ p) : ℕ ≃ ℕ where
  toFun α := natLambda p (-hElem p α)
  invFun α := natLambda p (-hElem p α)
  left_inv α := by
    dsimp
    rw [hElem_natLambda_of_mem hp ((discreteSubgroup p).neg_mem (hElem_mem_discreteSubgroup p α)),
      neg_neg, natLambda_hElem hp]
  right_inv α := by
    dsimp
    rw [hElem_natLambda_of_mem hp ((discreteSubgroup p).neg_mem (hElem_mem_discreteSubgroup p α)),
      neg_neg, natLambda_hElem hp]

@[simp]
theorem hElem_hElemNegEquiv {p : ℕ} (hp : 2 ≤ p) (α : ℕ) :
    hElem p (hElemNegEquiv p hp α) = -hElem p α :=
  hElem_natLambda_of_mem hp ((discreteSubgroup p).neg_mem (hElem_mem_discreteSubgroup p α))

/-- Pointwise translation invariance of the $H^\perp$-periodization of any set $C \subseteq G^*$. -/
theorem tsum_indicator_image_add_hElem {p : ℕ} (hp : 2 ≤ p) (C : Set (LcVilenkinGroup p))
    (α : ℕ) (ω : LcVilenkinGroup p) :
    (∑' γ : ℕ, ((fun x ↦ x + hElem p α) '' C).indicator (1 : LcVilenkinGroup p → ℝ≥0∞)
      (ω + hElem p γ)) =
    ∑' δ : ℕ, C.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p δ) := by
  conv_rhs => rw [← (hElemSubEquiv p hp α).tsum_eq]
  congr 1; ext γ
  have hmem : ω + hElem p γ ∈ (fun x ↦ x + hElem p α) '' C ↔
      ω + hElem p (hElemSubEquiv p hp α γ) ∈ C := by
    rw [hElem_hElemSubEquiv hp, ← add_sub_assoc]
    simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hEq⟩ ↦ by rwa [← hEq, add_sub_cancel_right],
      fun hx ↦ ⟨ω + hElem p γ - hElem p α, hx, sub_add_cancel _ _⟩⟩
  by_cases h : ω + hElem p (hElemSubEquiv p hp α γ) ∈ C
  · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]; rfl
  · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]

/-- The $H^\perp$-periodization of $\mathbf{1}_S$ satisfies
$\sum'_\gamma \mathbf{1}_S(\omega - h_{[\gamma]}) =
\sum'_\gamma \mathbf{1}_S(\omega + h_{[\gamma]})$. -/
theorem tsum_indicator_sub_hElem_eq_add {p : ℕ} (hp : 2 ≤ p) (S : Set (LcVilenkinGroup p))
    (ω : LcVilenkinGroup p) :
    (∑' γ : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω - hElem p γ)) =
      ∑' γ : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ) := by
  conv_rhs => rw [← (hElemNegEquiv p hp).tsum_eq]
  congr 1; ext γ
  rw [hElem_hElemNegEquiv hp, sub_eq_add_neg]

/-- For every $\omega \in G^*$, the $H^\perp$-translates of $\mathbf{1}_{U^*}$ sum to $1$. -/
theorem tsum_indicator_unitSubgroup_add_hElem {p : ℕ} (hp : 2 ≤ p) (ω : LcVilenkinGroup p) :
    (∑' γ : ℕ, (unitSubgroup p : Set (LcVilenkinGroup p)).indicator
      (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ)) = 1 := by
  set γ₀ := natLambda p (-projH p ω)
  have hγ₀ : hElem p γ₀ = -projH p ω :=
    hElem_natLambda_of_mem hp ((discreteSubgroup p).neg_mem (projH_mem_discreteSubgroup ω))
  rw [tsum_eq_single γ₀]
  · have hmem : ω + hElem p γ₀ ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) := by
      have hEq : ω + hElem p γ₀ = projU p ω := by
        rw [hγ₀, ← sub_eq_add_neg, sub_eq_iff_eq_add, projU_add_projH]
      rw [hEq]; exact projU_mem_unitSubgroup ω
    simp [hmem]
  · intro γ hne
    have hnot : ω + hElem p γ ∉ (unitSubgroup p : Set (LcVilenkinGroup p)) := by
      intro hmem; apply hne
      have hH : projH p (ω + hElem p γ) = 0 := projH_eq_zero_of_mem hmem
      rw [map_add, projH_eq_self_of_mem (hElem_mem_discreteSubgroup p γ)] at hH
      rw [← natLambda_hElem hp γ, eq_neg_of_add_eq_zero_right hH]
    simp [hnot]

private theorem ae_tsum_indicator_add_hElem_eq_iff {p : ℕ} (hp : 2 ≤ p)
    {S : Set (LcVilenkinGroup p)} (hS : MeasurableSet S) (c : ℝ≥0∞) :
    (∀ᵐ ω ∂lcVilenkinHaar p hp,
      (∑' α : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α)) = c) ↔
      ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
        (∑' α : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞)
          (ofVilenkinGroup p g + hElem p α)) = c := by
  let F : LcVilenkinGroup p → ℝ≥0∞ := fun ω ↦
    ∑' α : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α)
  have hF_meas : Measurable F := Measurable.tsum fun α ↦
    (measurable_const.indicator hS).comp (measurable_id.add measurable_const)
  have hF_per : ∀ (β : ℕ) (g : Vilenkin.Group (constBase p)),
      F (cosetEmbed p β g) = F (ofVilenkinGroup p g) := fun β g ↦ by
    dsimp [F]; rw [← (hElemSubEquiv p hp β).tsum_eq]; congr 1; ext α
    rw [show cosetEmbed p β g + hElem p (hElemSubEquiv p hp β α) =
        ofVilenkinGroup p g + hElem p α by
      rw [cosetEmbed_apply, hElem_hElemSubEquiv hp]; abel]
  rw [ae_lcVilenkinHaar_iff hp (P := fun ω ↦ F ω = c) (hF_meas (measurableSet_singleton c))]
  exact ⟨fun h ↦ (h 0).mono fun g hg ↦ by rwa [hF_per 0 g] at hg,
    fun h β ↦ h.mono fun g hg ↦ by rwa [hF_per β g]⟩

/-- Theorem 3.2 (`main.tex:404-430`): Suppose $S \subseteq G^*$ is a measurable set such that
$\bigcup_{h \in H^\perp} (S \oplus h) = G^*$ a.e. Then $S \cap (S \oplus h) = \emptyset$ a.e. for
every nonzero $h \in H^\perp$ if and only if $\mu^*(S) = 1$. -/
theorem ae_disjoint_translates_iff_measure_eq_one {p : ℕ} (hp : 2 ≤ p)
    {S : Set (LcVilenkinGroup p)} (hS : MeasurableSet S)
    (hcov : (⋃ α : ℕ, (fun ω ↦ ω + hElem p α) '' S) =ᵐ[lcVilenkinHaar p hp] Set.univ) :
    (∀ α ≠ 0, AEDisjoint (lcVilenkinHaar p hp) S ((fun ω ↦ ω + hElem p α) '' S)) ↔
      lcVilenkinHaar p hp S = 1 := by
  have : IsProbabilityMeasure (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) :=
    Vilenkin.isProbabilityMeasure_haarMeasure (constBase p) (fun _ ↦ hp)
  let C : ℕ → Set (LcVilenkinGroup p) := fun α ↦ (fun ω ↦ ω + hElem p α) '' S
  have hC_ind : ∀ (α : ℕ) (ω : LcVilenkinGroup p),
      (C α).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) ω =
        S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω - hElem p α) := fun α ω ↦ by
    have hmem : ω ∈ C α ↔ ω - hElem p α ∈ S := by
      simp only [C, Set.mem_image]
      exact ⟨fun ⟨x, hx, hEq⟩ ↦ by rwa [← hEq, add_sub_cancel_right],
        fun hx ↦ ⟨ω - hElem p α, hx, sub_add_cancel _ _⟩⟩
    by_cases h : ω - hElem p α ∈ S
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
  have hpair_iff : (∀ α ≠ 0, AEDisjoint (lcVilenkinHaar p hp) S (C α)) ↔
      Pairwise (fun α₁ α₂ ↦ AEDisjoint (lcVilenkinHaar p hp) (C α₁) (C α₂)) := by
    constructor
    · intro hdisj α₁ α₂ hne
      set γ := hElemSubEquiv p hp α₁ α₂
      have hγ_ne : γ ≠ 0 := fun h0 ↦ hne (by
        have hEq := hElem_hElemSubEquiv hp α₁ α₂
        change hElem p γ = hElem p α₂ - hElem p α₁ at hEq
        rw [h0, hElem_zero, eq_comm, sub_eq_zero] at hEq
        rw [← natLambda_hElem hp α₁, ← natLambda_hElem hp α₂, hEq])
      have himg : C α₁ ∩ C α₂ = (fun ω ↦ ω + hElem p α₁) '' (S ∩ C γ) := by
        ext ω; simp only [C, Set.mem_inter_iff, Set.mem_image]
        constructor
        · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hEq⟩⟩
          refine ⟨x₁, ⟨hx₁, x₂, hx₂, ?_⟩, rfl⟩
          dsimp [γ]; rw [hElem_hElemSubEquiv hp]
          calc x₂ + (hElem p α₂ - hElem p α₁) = (x₂ + hElem p α₂) - hElem p α₁ := by abel
            _ = (x₁ + hElem p α₁) - hElem p α₁ := by rw [hEq]
            _ = x₁ := add_sub_cancel_right _ _
        · rintro ⟨x₁, ⟨hx₁, ⟨x₂, hx₂, hEq⟩⟩, rfl⟩
          refine ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, ?_⟩⟩
          rw [← hEq]; dsimp [γ]; rw [hElem_hElemSubEquiv hp]; abel
      have hpre_eq : ∀ (β : ℕ) (T : Set (LcVilenkinGroup p)),
          (fun ω ↦ ω + hElem p β) '' T = (fun ω ↦ -hElem p β + ω) ⁻¹' T := fun β T ↦ by
        ext ω; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, h⟩ ↦ by rwa [← h, show -hElem p β + (x + hElem p β) = x by abel],
          fun hx ↦ ⟨-hElem p β + ω, hx, by abel⟩⟩
      have hmeas_Cγ : MeasurableSet (C γ) := by
        dsimp [C]; rw [hpre_eq γ S]; exact hS.preimage (measurable_const_add _)
      rw [AEDisjoint, himg, hpre_eq α₁ (S ∩ C γ),
        ← Measure.map_apply (measurable_const_add _) (hS.inter hmeas_Cγ), map_add_left_eq_self]
      exact hdisj γ hγ_ne
    · intro hpair α hne
      have hC0 : C 0 = S := by ext ω; simp [C]
      rw [← hC0]; exact hpair hne.symm
  rw [hpair_iff]
  constructor
  · intro hpair
    have hae1 := (pairwise_aeDisjoint_and_iUnion_ae_eq_univ_iff_tsum_indicator_eq_one
      (lcVilenkinHaar p hp) C).mp ⟨hpair, hcov⟩
    simp_rw [hC_ind, tsum_indicator_sub_hElem_eq_add hp S] at hae1
    rw [lcVilenkinHaar_eq_lintegral_tsum hp hS,
      lintegral_congr_ae ((ae_tsum_indicator_add_hElem_eq_iff hp hS 1).mp hae1),
      lintegral_const, measure_univ, mul_one]
  · intro hμS
    have hae_ge1 : ∀ᵐ ω ∂lcVilenkinHaar p hp,
        1 ≤ ∑' α : ℕ, (C α).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) ω := by
      filter_upwards [eventuallyEqSet_iff.mp hcov] with ω hω
      rw [one_le_tsum_indicator_one_iff]; exact hω.mpr trivial
    simp_rw [hC_ind, tsum_indicator_sub_hElem_eq_add hp S] at hae_ge1
    let F : LcVilenkinGroup p → ℝ≥0∞ := fun ω ↦
      ∑' α : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α)
    have hF_meas : Measurable F := Measurable.tsum fun α ↦
      (measurable_const.indicator hS).comp (measurable_id.add measurable_const)
    have hae_U_ge1 : ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
        1 ≤ F (ofVilenkinGroup p g) := by
      filter_upwards [((ae_lcVilenkinHaar_iff hp
        (P := fun ω ↦ 1 ≤ F ω) (hF_meas measurableSet_Ici)).mp hae_ge1) 0] with g hg
      simpa [F, cosetEmbed_apply] using hg
    have hae_U_eq1 : (fun g : Vilenkin.Group (constBase p) ↦ F (ofVilenkinGroup p g))
        =ᵐ[Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)] fun _ ↦ (1 : ℝ≥0∞) := by
      symm
      refine ae_eq_of_ae_le_of_lintegral_le hae_U_ge1
        (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.one_ne_top)
        ((hF_meas.comp (measurable_ofVilenkinGroup p)).aemeasurable) ?_
      rw [← lcVilenkinHaar_eq_lintegral_tsum hp hS, hμS, lintegral_const, measure_univ, mul_one]
    have hae_C_eq1 : ∀ᵐ ω ∂lcVilenkinHaar p hp,
        (∑' α : ℕ, (C α).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) ω) = 1 := by
      simp_rw [hC_ind, tsum_indicator_sub_hElem_eq_add hp S]
      exact (ae_tsum_indicator_add_hElem_eq_iff hp hS 1).mpr hae_U_eq1
    exact ((pairwise_aeDisjoint_and_iUnion_ae_eq_univ_iff_tsum_indicator_eq_one
      (lcVilenkinHaar p hp) C).mpr hae_C_eq1).1

/-- If $E$ and $F$ are a.e. $H^\perp$-translation congruent, their $H^\perp$-periodizations agree
almost everywhere. -/
theorem IsAeTranslationCongruent.tsum_indicator_ae_eq {p : ℕ} (hp : 2 ≤ p)
    {E F : Set (LcVilenkinGroup p)} (h : IsAeTranslationCongruent p hp E F) :
    ∀ᵐ ω ∂lcVilenkinHaar p hp,
      (∑' γ : ℕ, E.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ)) =
        ∑' γ : ℕ, F.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ) := by
  rcases h with ⟨_, _, A, _, hA_disj, hA_union, hB_disj, hB_union⟩
  let B : ℕ → Set (LcVilenkinGroup p) := fun α ↦ (fun x ↦ x + hElem p α) '' A α
  have haeA := (pairwise_aeDisjoint_and_iUnion_ae_eq_iff_tsum_indicator
    (lcVilenkinHaar p hp) A E).mp ⟨hA_disj, hA_union⟩
  have haeB := (pairwise_aeDisjoint_and_iUnion_ae_eq_iff_tsum_indicator
    (lcVilenkinHaar p hp) B F).mp ⟨hB_disj, hB_union⟩
  have haeA_all : ∀ᵐ ω ∂lcVilenkinHaar p hp, ∀ γ : ℕ,
      (∑' α : ℕ, (A α).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ)) =
        E.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ) :=
    ae_all_iff.mpr fun γ ↦ (measurePreserving_add_right (lcVilenkinHaar p hp)
      (hElem p γ)).quasiMeasurePreserving.ae_eq_comp haeA
  have haeB_all : ∀ᵐ ω ∂lcVilenkinHaar p hp, ∀ γ : ℕ,
      (∑' α : ℕ, (B α).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ)) =
        F.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ) :=
    ae_all_iff.mpr fun γ ↦ (measurePreserving_add_right (lcVilenkinHaar p hp)
      (hElem p γ)).quasiMeasurePreserving.ae_eq_comp haeB
  filter_upwards [haeA_all, haeB_all] with ω hωA hωB
  calc (∑' γ : ℕ, E.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ))
      = ∑' γ : ℕ, ∑' α : ℕ, (A α).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ) := by
        congr 1; ext γ; exact (hωA γ).symm
    _ = ∑' α : ℕ, ∑' γ : ℕ, (A α).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ) :=
        tsum_comm
    _ = ∑' α : ℕ, ∑' γ : ℕ, (B α).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ) := by
        congr 1; ext α; exact (tsum_indicator_image_add_hElem hp (A α) α ω).symm
    _ = ∑' γ : ℕ, ∑' α : ℕ, (B α).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ) :=
        tsum_comm
    _ = ∑' γ : ℕ, F.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ) := by
        congr 1; ext γ; exact hωB γ

/-- Almost-everywhere $H^\perp$-translation congruence preserves Haar measure. -/
theorem IsAeTranslationCongruent.measure_eq {p : ℕ} (hp : 2 ≤ p)
    {E F : Set (LcVilenkinGroup p)} (h : IsAeTranslationCongruent p hp E F) :
    lcVilenkinHaar p hp E = lcVilenkinHaar p hp F := by
  let FE : LcVilenkinGroup p → ℝ≥0∞ := fun ω ↦
    ∑' α : ℕ, E.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α)
  let FF : LcVilenkinGroup p → ℝ≥0∞ := fun ω ↦
    ∑' α : ℕ, F.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α)
  have hFE : Measurable FE := Measurable.tsum fun α ↦
    (measurable_const.indicator h.1).comp (measurable_id.add measurable_const)
  have hFF : Measurable FF := Measurable.tsum fun α ↦
    (measurable_const.indicator h.2.1).comp (measurable_id.add measurable_const)
  have hae_U := ((ae_lcVilenkinHaar_iff hp (measurableSet_eq_fun hFE hFF)).mp
    h.tsum_indicator_ae_eq) 0
  rw [lcVilenkinHaar_eq_lintegral_tsum hp h.1, lcVilenkinHaar_eq_lintegral_tsum hp h.2.1]
  refine lintegral_congr_ae (hae_U.mono fun g hg ↦ by simpa [FE, FF, cosetEmbed_apply] using hg)

/-- Characterization of a.e. $H^\perp$-translation congruence to $U^*$ in terms of the
$H^\perp$-periodization $\sum'_{\alpha \in \mathbb{N}} \mathbf{1}_S(\omega + h_{[\alpha]}) = 1$. -/
theorem isAeTranslationCongruent_unitSubgroup_iff_tsum_indicator_eq_one {p : ℕ} (hp : 2 ≤ p)
    (S : Set (LcVilenkinGroup p)) :
    IsAeTranslationCongruent p hp S (unitSubgroup p : Set (LcVilenkinGroup p)) ↔
      MeasurableSet S ∧
        ∀ᵐ ω ∂lcVilenkinHaar p hp,
          (∑' α : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α)) = 1 := by
  constructor
  · intro h
    exact ⟨h.1, h.tsum_indicator_ae_eq.mono fun ω hω ↦ by
      rw [hω, tsum_indicator_unitSubgroup_add_hElem hp]⟩
  · rintro ⟨hS, hae⟩
    refine ⟨hS, measurableSet_unitSubgroup p, ?_⟩
    let β : ℕ → ℕ := hElemNegEquiv p hp
    let A : ℕ → Set (LcVilenkinGroup p) := fun α ↦ S ∩ cosetSet p (β α)
    let B : ℕ → Set (LcVilenkinGroup p) := fun α ↦ (fun x ↦ x + hElem p α) '' A α
    have hA_disj : Pairwise (fun α₁ α₂ ↦ Disjoint (A α₁) (A α₂)) := fun α₁ α₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ((hElemNegEquiv p hp).injective
        (((mem_cosetSet_iff (β α₁) ω).mp h1.2).symm.trans ((mem_cosetSet_iff (β α₂) ω).mp h2.2)))
    have hA_union : (⋃ α, A α) = S := by
      ext ω; simp only [Set.mem_iUnion, A, Set.mem_inter_iff, mem_cosetSet_iff]
      exact ⟨fun ⟨_, hω, _⟩ ↦ hω, fun hω ↦ ⟨(hElemNegEquiv p hp).symm (natLambda p ω), hω,
        ((hElemNegEquiv p hp).apply_symm_apply _).symm⟩⟩
    have hB_ind : ∀ (α : ℕ) (ω : LcVilenkinGroup p),
        (B α).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) ω =
          (unitSubgroup p : Set (LcVilenkinGroup p)).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) ω *
            S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p (β α)) := fun α ω ↦ by
      have hmemB : ω ∈ B α ↔ ω ∈ unitSubgroup p ∧ ω + hElem p (β α) ∈ S := by
        simp only [B, A, Set.mem_image, Set.mem_inter_iff, mem_cosetSet_iff]
        constructor
        · rintro ⟨x, ⟨hxS, hxC⟩, rfl⟩
          have hH : projH p x = -hElem p α := by
            rw [← hElem_natLambda hp x, hxC]; exact hElem_hElemNegEquiv hp α
          have hU : x + hElem p α = projU p x := by
            calc x + hElem p α = (projU p x + projH p x) + hElem p α := by rw [projU_add_projH]
              _ = projU p x := by rw [hH, neg_add_cancel_right]
          refine ⟨hU ▸ projU_mem_unitSubgroup x, ?_⟩
          rwa [show x + hElem p α + hElem p (β α) = x by
            dsimp [β]; rw [hElem_hElemNegEquiv hp, add_neg_cancel_right]]
        · rintro ⟨hωU, hωS⟩
          refine ⟨ω + hElem p (β α), ⟨hωS, ?_⟩, ?_⟩
          · rw [← natLambda_projH, map_add, projH_eq_zero_of_mem hωU, zero_add,
              projH_eq_self_of_mem (hElem_mem_discreteSubgroup p (β α)), natLambda_hElem hp]
          · dsimp [β]; rw [hElem_hElemNegEquiv hp, neg_add_cancel_right]
      by_cases hU : ω ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) <;>
        by_cases hS' : ω + hElem p (β α) ∈ S
      · rw [Set.indicator_of_mem (hmemB.mpr ⟨hU, hS'⟩), Set.indicator_of_mem hU,
          Set.indicator_of_mem hS', Pi.one_apply, one_mul]; rfl
      · rw [Set.indicator_of_notMem (fun h ↦ hS' (hmemB.mp h).2), Set.indicator_of_notMem hS',
          mul_zero]
      · rw [Set.indicator_of_notMem (fun h ↦ hU (hmemB.mp h).1), Set.indicator_of_notMem hU,
          zero_mul]
      · rw [Set.indicator_of_notMem (fun h ↦ hU (hmemB.mp h).1), Set.indicator_of_notMem hU,
          zero_mul]
    have hae_B : ∀ᵐ ω ∂lcVilenkinHaar p hp,
        (∑' α : ℕ, (B α).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) ω) =
          (unitSubgroup p : Set (LcVilenkinGroup p)).indicator
            (1 : LcVilenkinGroup p → ℝ≥0∞) ω := by
      filter_upwards [hae] with ω hω
      simp_rw [hB_ind, ENNReal.tsum_mul_left]
      rw [(hElemNegEquiv p hp).tsum_eq
        (fun γ ↦ S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p γ)), hω, mul_one]
    obtain ⟨hB_disj, hB_union⟩ :=
      (pairwise_aeDisjoint_and_iUnion_ae_eq_iff_tsum_indicator
        (lcVilenkinHaar p hp) B (unitSubgroup p : Set (LcVilenkinGroup p))).mpr hae_B
    exact ⟨A, fun α ↦ hS.inter (measurableSet_cosetSet hp (β α)),
      fun _ _ hne ↦ (hA_disj hne).aedisjoint, by rw [hA_union], hB_disj, hB_union⟩

/-- Every set a.e. $H^\perp$-translation congruent to $U^*$ has Haar measure $1$. -/
theorem IsAeTranslationCongruent.measure_eq_one_of_unitSubgroup {p : ℕ} (hp : 2 ≤ p)
    {S : Set (LcVilenkinGroup p)}
    (h : IsAeTranslationCongruent p hp S (unitSubgroup p : Set (LcVilenkinGroup p))) :
    lcVilenkinHaar p hp S = 1 := by
  rw [h.measure_eq, lcVilenkinHaar_unitSubgroup]

/-- Exact $H^\perp$-translation congruence to $U^*$ implies a.e. $H^\perp$-translation congruence
to $U^*$. -/
theorem IsTranslationCongruent.isAeTranslationCongruent_unitSubgroup {p : ℕ} (hp : 2 ≤ p)
    {S : Set (LcVilenkinGroup p)}
    (h : IsTranslationCongruent p S (unitSubgroup p : Set (LcVilenkinGroup p))) :
    IsAeTranslationCongruent p hp S (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  obtain ⟨hS, hbij⟩ := (isTranslationCongruent_unitSubgroup_iff_bijOn_projU hp S).mp h
  rw [isAeTranslationCongruent_unitSubgroup_iff_tsum_indicator_eq_one]
  refine ⟨hS, ae_of_all _ fun ω ↦ ?_⟩
  rcases hbij.surjOn (projU_mem_unitSubgroup ω) with ⟨x, hxS, hxU⟩
  set α₀ := natLambda p (x - ω)
  have hα₀ : hElem p α₀ = x - ω :=
    hElem_natLambda_of_mem hp ((projU_eq_iff_sub_mem_discreteSubgroup x ω).mp hxU)
  rw [tsum_eq_single α₀]
  · simp [show ω + hElem p α₀ ∈ S by rw [hα₀, add_sub_cancel]; exact hxS]
  · intro α hne
    have hnot : ω + hElem p α ∉ S := fun hmem ↦ hne (by
      have hproj : projU p (ω + hElem p α) = projU p x := by
        rw [projU_add_of_mem_discreteSubgroup ω (hElem_mem_discreteSubgroup p α), hxU]
      rw [← natLambda_hElem hp α, eq_sub_of_add_eq' (hbij.injOn hmem hxS hproj)])
    simp [hnot]

/-- Every coset `cosetSet p α` is $H^\perp$-translation congruent to $U^*$. -/
theorem isTranslationCongruent_cosetSet {p : ℕ} (hp : 2 ≤ p) (α : ℕ) :
    IsTranslationCongruent p (cosetSet p α) (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  rw [isTranslationCongruent_unitSubgroup_iff_bijOn_projU hp]
  refine ⟨measurableSet_cosetSet hp α, fun ω _ ↦ projU_mem_unitSubgroup ω,
    fun ω₁ hω₁ ω₂ hω₂ hU ↦ ?_, fun u hu ↦ ⟨u + hElem p α, ?_, ?_⟩⟩
  · calc ω₁ = projU p ω₁ + projH p ω₁ := (projU_add_projH ω₁).symm
      _ = projU p ω₂ + projH p ω₂ := by
        rw [hU, (mem_cosetSet_iff_projH_eq hp α ω₁).mp hω₁,
          (mem_cosetSet_iff_projH_eq hp α ω₂).mp hω₂]
      _ = ω₂ := projU_add_projH ω₂
  · rw [mem_cosetSet_iff_sub_mem_unitSubgroup hp, add_sub_cancel_right]; exact hu
  · rw [projU_add_of_mem_discreteSubgroup u (hElem_mem_discreteSubgroup p α),
      projU_eq_self_of_mem hu]

/-- Single dilation tiling of $G^*$ up to sets of measure zero (`main.tex:455`): a measurable set
$\Omega \subseteq G^*$ tiles $G^*$ under $\{B^n\}_{n \in \mathbb{Z}}$ up to null sets. -/
def TilesByDilationAe (p : ℕ) (hp : 2 ≤ p) (Ω : Set (LcVilenkinGroup p)) : Prop :=
  MeasurableSet Ω ∧
    Pairwise (fun j₁ j₂ : ℤ ↦
      AEDisjoint (lcVilenkinHaar p hp) (dilate p j₁ '' Ω) (dilate p j₂ '' Ω)) ∧
    (⋃ j : ℤ, dilate p j '' Ω) =ᵐ[lcVilenkinHaar p hp] Set.univ

/-- Multi-set dilation tiling of $G^*$ up to sets of measure zero (`main.tex:470`): a family
$\Omega : \mathrm{Fin}(p-1) \to \mathrm{Set}(G^*)$ of measurable sets tiles $G^*$ under
$\{B^n \Omega_i\}_{(i,n) \in \mathrm{Fin}(p-1) \times \mathbb{Z}}$ up to null sets. -/
def MultiTilesByDilationAe (p : ℕ) (hp : 2 ≤ p)
    (Ω : Fin (p - 1) → Set (LcVilenkinGroup p)) : Prop :=
  (∀ i, MeasurableSet (Ω i)) ∧
    Pairwise (fun q₁ q₂ : Fin (p - 1) × ℤ ↦
      AEDisjoint (lcVilenkinHaar p hp)
        (dilate p q₁.2 '' Ω q₁.1) (dilate p q₂.2 '' Ω q₂.1)) ∧
    (⋃ q : Fin (p - 1) × ℤ, dilate p q.2 '' Ω q.1) =ᵐ[lcVilenkinHaar p hp] Set.univ

theorem mem_image_dilate_iff {p : ℕ} (j : ℤ) (Ω : Set (LcVilenkinGroup p))
    (ω : LcVilenkinGroup p) :
    ω ∈ dilate p j '' Ω ↔ dilate p (-j) ω ∈ Ω := by
  simp only [Set.mem_image]
  exact ⟨fun ⟨x, hx, hEq⟩ ↦ by rwa [← hEq, dilate_neg_apply_dilate],
    fun hx ↦ ⟨dilate p (-j) ω, hx, dilate_apply_dilate_neg p j ω⟩⟩

theorem indicator_image_dilate {p : ℕ} {α : Type*} [Zero α] (j : ℤ)
    (Ω : Set (LcVilenkinGroup p)) (f : LcVilenkinGroup p → α) (ω : LcVilenkinGroup p) :
    (dilate p j '' Ω).indicator f ω = Ω.indicator (fun x ↦ f (dilate p j x)) (dilate p (-j) ω) := by
  by_cases h : dilate p (-j) ω ∈ Ω
  · rw [Set.indicator_of_mem ((mem_image_dilate_iff j Ω ω).mpr h), Set.indicator_of_mem h,
      dilate_apply_dilate_neg]
  · rw [Set.indicator_of_notMem (mt (mem_image_dilate_iff j Ω ω).mp h), Set.indicator_of_notMem h]

theorem tilesByDilationAe_iff_tsum_indicator_eq_one {p : ℕ} (hp : 2 ≤ p)
    (Ω : Set (LcVilenkinGroup p)) :
    TilesByDilationAe p hp Ω ↔
      MeasurableSet Ω ∧
        ∀ᵐ ω ∂lcVilenkinHaar p hp,
          (∑' j : ℤ, Ω.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (dilate p j ω)) = 1 := by
  rw [TilesByDilationAe,
    pairwise_aeDisjoint_and_iUnion_ae_eq_univ_iff_tsum_indicator_eq_one
      (lcVilenkinHaar p hp) (fun j : ℤ ↦ dilate p j '' Ω)]
  refine and_congr_right fun _ ↦ eventually_congr (ae_of_all _ fun ω ↦ ?_)
  have hEq :
      (∑' j : ℤ, (dilate p j '' Ω).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) ω) =
        ∑' j : ℤ, Ω.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (dilate p j ω) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    congr 1; ext j
    change (dilate p (-j) '' Ω).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) ω =
      Ω.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (dilate p j ω)
    rw [indicator_image_dilate, neg_neg]; rfl
  rw [hEq]

/-! ### 4. $L^1(U^*)$ Fourier Uniqueness and $H^\perp$-Periodization Parseval Theorem -/

/-- Uniqueness theorem for `Vilenkin.fourierCoeff` on $L^1(U^*)$: an integrable function on
`Vilenkin.Group (constBase p)` whose Vilenkin--Fourier coefficients all vanish is zero a.e. -/
theorem ae_eq_zero_of_forall_fourierCoeff_eq_zero {p : ℕ} (hp : 2 ≤ p)
    {f : Vilenkin.Group (constBase p) → ℂ}
    (hf : Integrable f (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)))
    (hcoeff : ∀ k : ℕ, Vilenkin.fourierCoeff (constBase p) (fun _ ↦ hp) f k = 0) :
    f =ᵐ[Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)] 0 := by
  have hm : ∀ k, 2 ≤ constBase p k := fun _ ↦ hp
  have hmpos : ∀ k, 0 < constBase p k := fun _ ↦ lt_of_lt_of_le (by omega) hp
  let _ : ∀ k, NeZero (constBase p k) := fun k ↦ ⟨(hmpos k).ne'⟩
  have hcyl : ∀ (N : ℕ) (x : Vilenkin.Group (constBase p)),
      ∫ y in Vilenkin.cylinder (constBase p) N x, f y
        ∂Vilenkin.haarMeasure (constBase p) hm = 0 := by
    intro N x
    have h0 : Vilenkin.partialSum (constBase p) hm (Vilenkin.radix (constBase p) N) f x = 0 :=
      Vilenkin.partialSum_eq_zero_of_forall_fourierCoeff_eq_zero hm (fun k _ ↦ hcoeff k) x
    rw [Vilenkin.partialSum_radix_eq_setAverage hm N hf x] at h0
    exact (mul_eq_zero.mp h0).resolve_left
      (Nat.cast_ne_zero.mpr (Vilenkin.radix_ne_zero hmpos N))
  have hall : ∀ (s : Set (Vilenkin.Group (constBase p))), MeasurableSet s →
      ∫ y in s, f y ∂Vilenkin.haarMeasure (constBase p) hm = 0 := by
    intro s hs
    refine MeasurableSpace.induction_on_inter
      (C := fun t _ ↦ ∫ y in t, f y ∂Vilenkin.haarMeasure (constBase p) hm = 0)
      MeasureTheory.generateFrom_measurableCylinders.symm
      MeasureTheory.isPiSystem_measurableCylinders (by simp) ?_ ?_ ?_ s hs
    · intro t ht
      obtain ⟨F, S, _, rfl⟩ := (MeasureTheory.mem_measurableCylinders t).mp ht
      classical
      set N := F.sup id + 1
      let embed : (∀ k : Finset.range N, ZMod (constBase p k)) → Vilenkin.Group (constBase p) :=
        fun z ↦ Function.updateFinset (0 : Vilenkin.Group (constBase p)) (Finset.range N) z
      let u : Finset (∀ k : Finset.range N, ZMod (constBase p k)) :=
        Finset.univ.filter (fun z ↦ embed z ∈ MeasureTheory.cylinder F S)
      have hu_eq : MeasureTheory.cylinder F S =
          ⋃ z ∈ u, Vilenkin.cylinder (constBase p) N (embed z) := by
        ext x
        simp only [u, Set.mem_iUnion, Vilenkin.mem_cylinder_iff, exists_prop]
        refine ⟨fun hx ↦ ⟨(Finset.range N).restrict x,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun k hk ↦ ?_⟩, ?_⟩
        · have hres : F.restrict (embed ((Finset.range N).restrict x)) = F.restrict x := by
            ext ⟨i, hi⟩
            have hiN : i ∈ Finset.range N :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
            simp [embed, Function.updateFinset, hiN]
          simpa [MeasureTheory.mem_cylinder, hres] using hx
        · simp [embed, Function.updateFinset, Finset.mem_range.mpr hk]
        · rintro ⟨z, hz, hxz⟩
          have hres : F.restrict x = F.restrict (embed z) := by
            ext ⟨i, hi⟩
            exact hxz i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
          simpa [MeasureTheory.mem_cylinder, hres] using (Finset.mem_filter.mp hz).2
      rw [hu_eq, integral_biUnion_finset u
        (fun _ _ ↦ Vilenkin.measurableSet_cylinder (constBase p) N _)]
      · exact Finset.sum_eq_zero fun z _ ↦ hcyl N (embed z)
      · intro z₁ _ z₂ _ hne
        rcases Vilenkin.cylinder_eq_cylinder_or_disjoint (constBase p) N (embed z₁) (embed z₂) with
          heq | hdisj
        · exfalso; apply hne; ext k
          have hk := Vilenkin.mem_cylinder_iff.mp
            (heq ▸ Vilenkin.mem_cylinder_self (constBase p) N (embed z₁))
            k.1 (Finset.mem_range.mp k.2)
          simpa [embed, Function.updateFinset, k.2] using hk
        · exact hdisj
      · exact fun _ _ ↦ hf.integrableOn
    · intro t htm ht0
      have hadd := integral_add_compl htm hf
      have huniv : ∫ y, f y ∂Vilenkin.haarMeasure (constBase p) hm = 0 := by
        simpa using hcyl 0 0
      rw [ht0, zero_add, huniv] at hadd
      exact hadd
    · intro g hdisj hgm hgi
      rw [integral_iUnion hgm hdisj hf.integrableOn]; simp [hgi]
  exact hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hall s hs

/-- Two $L^1(U^*)$ functions with identical Vilenkin--Fourier coefficients agree a.e. -/
theorem ae_eq_of_forall_fourierCoeff_eq {p : ℕ} (hp : 2 ≤ p)
    {f g : Vilenkin.Group (constBase p) → ℂ}
    (hf : Integrable f (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)))
    (hg : Integrable g (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)))
    (hcoeff : ∀ k : ℕ,
      Vilenkin.fourierCoeff (constBase p) (fun _ ↦ hp) f k =
        Vilenkin.fourierCoeff (constBase p) (fun _ ↦ hp) g k) :
    f =ᵐ[Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)] g := by
  have hsub : (f - g) =ᵐ[Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)] 0 := by
    refine ae_eq_zero_of_forall_fourierCoeff_eq_zero hp (hf.sub hg) fun k ↦ ?_
    rw [Vilenkin.fourierCoeff_sub (fun _ ↦ hp) hf hg k, hcoeff k, sub_self]
  filter_upwards [hsub] with x hx using sub_eq_zero.mp hx

private theorem integrable_and_summable_cosetEmbed {p : ℕ} (hp : 2 ≤ p)
    {E : Type*} [NormedAddCommGroup E] {Φ : LcVilenkinGroup p → E}
    (hΦ : Integrable Φ (lcVilenkinHaar p hp)) :
    (∀ β : ℕ, Integrable (fun g ↦ Φ (cosetEmbed p β g))
      (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp))) ∧
      Summable (fun β : ℕ ↦ ∫ g, ‖Φ (cosetEmbed p β g)‖
        ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) := by
  have hΦc_int : ∀ β : ℕ, Integrable (fun g ↦ Φ (cosetEmbed p β g))
      (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) := fun β ↦ by
    have h1 : Integrable Φ ((lcVilenkinHaar p hp).restrict (cosetSet p β)) := hΦ.restrict
    rw [← map_cosetEmbed_haarMeasure hp β] at h1
    exact (integrable_map_measure h1.1 (measurable_cosetEmbed p β).aemeasurable).mp h1
  have hΦc_norm : ∀ β : ℕ, ∫ g, ‖Φ (cosetEmbed p β g)‖
      ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp) =
        ∫ ω in cosetSet p β, ‖Φ ω‖ ∂lcVilenkinHaar p hp := fun β ↦ by
    have hm : AEStronglyMeasurable (fun ω ↦ ‖Φ ω‖)
        ((lcVilenkinHaar p hp).restrict (cosetSet p β)) := hΦ.1.restrict.norm
    rw [← map_cosetEmbed_haarMeasure hp β] at hm ⊢
    exact (integral_map (measurable_cosetEmbed p β).aemeasurable hm).symm
  refine ⟨hΦc_int, ?_⟩
  simp_rw [hΦc_norm]
  exact (hasSum_integral_iUnion (fun β ↦ measurableSet_cosetSet hp β)
    (fun _ _ hne ↦ disjoint_cosetSet hne) hΦ.norm.integrableOn).summable

/-- $H^\perp$-periodization formula for the Walsh--Fourier transform of an $L^1(G^*)$ function:
$\int_{G^*} \Phi(\omega) \overline{W_\gamma^*(\omega)}\, d\mu(\omega) =
\mathrm{fourierCoeff}(\sum'_\beta \Phi_\beta, \gamma)$. -/
theorem integral_mul_star_walshDual_eq_fourierCoeff_tsum {p : ℕ} (hp : 2 ≤ p)
    {Φ : LcVilenkinGroup p → ℂ} (hΦ : Integrable Φ (lcVilenkinHaar p hp)) (γ : ℕ) :
    ∫ ω, Φ ω * star (walshDual p γ ω) ∂lcVilenkinHaar p hp =
      Vilenkin.fourierCoeff (constBase p) (fun _ ↦ hp)
        (fun g ↦ ∑' β : ℕ, Φ (cosetEmbed p β g)) γ := by
  obtain ⟨hΦc_int, hΦc_sum⟩ := integrable_and_summable_cosetEmbed hp hΦ
  rw [Vilenkin.fourierCoeff_tsum (fun _ ↦ hp) hΦc_int hΦc_sum γ]
  let Ψ : LcVilenkinGroup p → ℂ := fun ω ↦ Φ ω * star (walshDual p γ ω)
  have hΨ_int : Integrable Ψ (lcVilenkinHaar p hp) :=
    hΦ.mul_bdd (continuous_star.measurable.comp (measurable_walshDual hp γ)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [norm_star, walshDual_def, norm_vilenkinPairing])
  have hhas_Ψ := hasSum_integral_iUnion (fun β ↦ measurableSet_cosetSet hp β)
    (fun _ _ hne ↦ disjoint_cosetSet hne) hΨ_int.integrableOn
  rw [iUnion_cosetSet, Measure.restrict_univ] at hhas_Ψ
  rw [← hhas_Ψ.tsum_eq]
  congr 1; ext β
  have hmeas_Ψ : AEStronglyMeasurable Ψ ((lcVilenkinHaar p hp).restrict (cosetSet p β)) :=
    hΨ_int.1.restrict
  rw [← map_cosetEmbed_haarMeasure hp β] at hmeas_Ψ ⊢
  rw [integral_map (measurable_cosetEmbed p β).aemeasurable hmeas_Ψ, Vilenkin.fourierCoeff_def]
  congr 1; ext g; dsimp [Ψ]; rw [walshDual_cosetEmbed hp]

/-- $H^\perp$-periodization Parseval theorem (`main.tex:410`, `453-472`): the $H$-translates
$\{T_{h_{[\alpha]}} f\}_{\alpha \in \mathbb{N}}$ of $f \in L^2(G)$ are orthonormal in $L^2(G)$
if and only if $\sum'_{\beta \in \mathbb{N}} \|\mathcal{F} f(\omega_{[\beta]} \oplus g)\|^2 = 1$
for $\mu_U$-a.e. $g \in U^*$. -/
theorem orthonormal_translateL2_hElem_iff_tsum {p : ℕ} (hp : 2 ≤ p)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) f) ↔
      ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
        (∑' β : ℕ, ENNReal.ofReal
          (‖(plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) (cosetEmbed p β g)‖ ^ 2)) = 1 := by
  let hm : ∀ k, 2 ≤ constBase p k := fun _ ↦ hp
  let μU := Vilenkin.haarMeasure (constBase p) hm
  have : IsProbabilityMeasure μU := Vilenkin.isProbabilityMeasure_haarMeasure (constBase p) hm
  set Fhat : Lp ℂ 2 (lcVilenkinHaar p hp) := plancherelEquiv p hp f
  let φ : LcVilenkinGroup p → ℝ := fun ω ↦ ‖(Fhat : LcVilenkinGroup p → ℂ) ω‖ ^ 2
  have hφ_int : Integrable φ (lcVilenkinHaar p hp) := by
    simpa [φ] using (Lp.memLp Fhat).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top
  let φc : ℕ → Vilenkin.Group (constBase p) → ℝ := fun β g ↦ φ (cosetEmbed p β g)
  have hφc_nn : ∀ β g, 0 ≤ φc β g := fun _ _ ↦ sq_nonneg _
  have hφc_int : ∀ β : ℕ, Integrable (φc β) μU :=
    (integrable_and_summable_cosetEmbed hp hφ_int).1
  have hφc_sum : Summable fun β : ℕ ↦ ∫ g, ‖φc β g‖ ∂μU :=
    (integrable_and_summable_cosetEmbed hp hφ_int).2
  have hlint_lt : ∫⁻ g, (∑' β : ℕ, ENNReal.ofReal (φc β g)) ∂μU < ∞ := by
    rw [lintegral_tsum fun β ↦ (hφc_int β).1.aemeasurable.ennreal_ofReal]
    have hterm : ∀ β : ℕ,
        ∫⁻ g, ENNReal.ofReal (φc β g) ∂μU = ENNReal.ofReal (∫ g, ‖φc β g‖ ∂μU) := fun β ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hφc_int β) (ae_of_all _ (hφc_nn β))]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun g ↦ (Real.norm_of_nonneg (hφc_nn β g)).symm)
    simp_rw [hterm]
    exact hφc_sum.tsum_ofReal_lt_top
  have hae_lt_top : ∀ᵐ g ∂μU, (∑' β : ℕ, ENNReal.ofReal (φc β g)) < ∞ :=
    ae_lt_top' (AEMeasurable.tsum fun β ↦ (hφc_int β).1.aemeasurable.ennreal_ofReal) hlint_lt.ne
  have hae_summ : ∀ᵐ g ∂μU, Summable fun β : ℕ ↦ φc β g := by
    filter_upwards [hae_lt_top] with g hg
    exact ENNReal.summable_toReal hg.ne |>.congr fun β ↦ ENNReal.toReal_ofReal (hφc_nn β g)
  have hsum_real_int : Integrable (fun g ↦ ∑' β : ℕ, φc β g) μU := by
    refine ⟨AEMeasurable.aestronglyMeasurable ?_, ?_⟩
    · have hmeas_enn : AEMeasurable (fun g ↦ (∑' β : ℕ, ENNReal.ofReal (φc β g)).toReal) μU :=
        (AEMeasurable.tsum fun β ↦ (hφc_int β).1.aemeasurable.ennreal_ofReal).ennreal_toReal
      refine hmeas_enn.congr ?_
      filter_upwards [hae_lt_top] with g hg
      rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
      congr 1; ext β; exact ENNReal.toReal_ofReal (hφc_nn β g)
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g ↦ tsum_nonneg fun β ↦ hφc_nn β g)]
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlint_lt
      filter_upwards [hae_summ] with g hg
      rw [ENNReal.ofReal_tsum_of_nonneg (fun β ↦ hφc_nn β g) hg]
  let Φ : LcVilenkinGroup p → ℂ := fun ω ↦ (φ ω : ℂ)
  have hΦ_int : Integrable Φ (lcVilenkinHaar p hp) := hφ_int.ofReal
  let Φc : ℕ → Vilenkin.Group (constBase p) → ℂ := fun β g ↦ Φ (cosetEmbed p β g)
  have hsum_int : Integrable (fun g ↦ ∑' β : ℕ, Φc β g) μU := by
    have hfun : (fun g ↦ ∑' β : ℕ, Φc β g) = fun g ↦ ((∑' β : ℕ, φc β g : ℝ) : ℂ) := by
      ext g; exact (Complex.ofReal_tsum _).symm
    rw [hfun]; exact hsum_real_int.ofReal
  have h1_int : Integrable (fun _ : Vilenkin.Group (constBase p) ↦ (1 : ℂ)) μU :=
    integrable_const (1 : ℂ)
  have h1_coeff : ∀ γ : ℕ,
      Vilenkin.fourierCoeff (constBase p) hm (fun _ ↦ (1 : ℂ)) γ =
        if γ = 0 then 1 else 0 := fun γ ↦ by
    have h := Vilenkin.fourierCoeff_vilenkinFun (constBase p) hm 0 γ
    have hv0 : Vilenkin.vilenkinFun (constBase p) 0 = fun _ ↦ (1 : ℂ) := by
      ext g; exact Vilenkin.vilenkinFun_zero (constBase p) g
    rw [hv0] at h; simpa [eq_comm] using h
  rw [orthonormal_translateL2_hElem_iff_integral hp f]
  change (∀ γ : ℕ, ∫ ω, Φ ω * star (walshDual p γ ω) ∂lcVilenkinHaar p hp =
      if γ = 0 then 1 else 0) ↔ _
  simp_rw [integral_mul_star_walshDual_eq_fourierCoeff_tsum hp hΦ_int, ← h1_coeff]
  have hbridge :
      ((fun g ↦ ∑' β : ℕ, Φc β g) =ᵐ[μU] fun _ ↦ (1 : ℂ)) ↔
        ∀ᵐ g ∂μU, (∑' β : ℕ, ENNReal.ofReal (φc β g)) = 1 := by
    constructor
    · intro hae
      filter_upwards [hae, hae_summ] with g hg hsum_g
      dsimp [Φc, Φ] at hg; rw [← Complex.ofReal_tsum] at hg
      have hreal : (∑' β : ℕ, φc β g) = 1 :=
        Complex.ofReal_injective (hg.trans Complex.ofReal_one.symm)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun β ↦ hφc_nn β g) hsum_g, hreal, ENNReal.ofReal_one]
    · intro hae
      filter_upwards [hae, hae_summ] with g hg hsum_g
      dsimp [Φc, Φ]; rw [← Complex.ofReal_tsum]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun β ↦ hφc_nn β g) hsum_g] at hg
      have hreal : (∑' β : ℕ, φc β g) = 1 := by
        have h := congr_arg ENNReal.toReal hg
        rwa [ENNReal.toReal_ofReal (tsum_nonneg fun β ↦ hφc_nn β g), ENNReal.toReal_one] at h
      rw [hreal, Complex.ofReal_one]
  rw [← hbridge]
  exact ⟨ae_eq_of_forall_fourierCoeff_eq hp hsum_int h1_int,
    fun hae γ ↦ Vilenkin.fourierCoeff_congr_ae hm hae γ⟩

/-! ### 5. Characterization of Wavelet Sets (Theorem 3.3), Multiwavelet Sets (Theorem 3.4), and
Example 3.6 -/

/-- For a finite-measure measurable set $\Omega \subseteq G^*$, the $H$-translates of
$\check{\mathbf{1}}_\Omega$ are orthonormal in $L^2(G)$ if and only if $\Omega$ is a.e.
$H^\perp$-translation congruent to $U^*$. -/
theorem orthonormal_translateL2_hElem_indicator_iff_isAeTranslationCongruent
    {p : ℕ} (hp : 2 ≤ p) {Ω : Set (LcVilenkinGroup p)}
    (hΩ : MeasurableSet Ω) (hfin : lcVilenkinHaar p hp Ω ≠ ∞) :
    Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α)
      ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ hfin (1 : ℂ)))) ↔
      IsAeTranslationCongruent p hp Ω (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  set ψ := (plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ hfin (1 : ℂ))
  rw [orthonormal_translateL2_hElem_iff_tsum hp ψ,
    isAeTranslationCongruent_unitSubgroup_iff_tsum_indicator_eq_one hp Ω, and_iff_right hΩ,
    ae_tsum_indicator_add_hElem_eq_iff hp hΩ 1]
  have hcoe : ((plancherelEquiv p hp ψ : Lp ℂ 2 _) : LcVilenkinGroup p → ℂ)
      =ᵐ[lcVilenkinHaar p hp] Ω.indicator (fun _ ↦ (1 : ℂ)) := by
    dsimp [ψ]; rw [LinearIsometryEquiv.apply_symm_apply]; exact indicatorConstLp_coeFn
  have hcoset_ae : ∀ β : ℕ, ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
      ENNReal.ofReal (‖(plancherelEquiv p hp ψ : LcVilenkinGroup p → ℂ) (cosetEmbed p β g)‖ ^ 2) =
        Ω.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ofVilenkinGroup p g + hElem p β) := fun β ↦ by
    filter_upwards [(measurePreserving_cosetEmbed hp β).quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae hcoe)] with g hg
    dsimp at hg; rw [hg, cosetEmbed_apply, add_comm (hElem p β)]
    by_cases hmem : ofVilenkinGroup p g + hElem p β ∈ Ω <;> simp [hmem]
  refine eventually_congr ?_
  filter_upwards [ae_all_iff.mpr hcoset_ae] with g hg
  rw [show (∑' β : ℕ, ENNReal.ofReal
      (‖(plancherelEquiv p hp ψ : LcVilenkinGroup p → ℂ) (cosetEmbed p β g)‖ ^ 2)) =
    ∑' β : ℕ, Ω.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ofVilenkinGroup p g + hElem p β) by
    congr 1; ext β; exact hg β]

/-- The image of a measurable set under `dilate p n` is measurable. -/
theorem measurableSet_image_dilate {p : ℕ} (n : ℤ) {s : Set (LcVilenkinGroup p)}
    (hs : MeasurableSet s) : MeasurableSet (dilate p n '' s) := by
  have hEq : dilate p n '' s = dilate p (-n) ⁻¹' s := by
    ext ω; exact mem_image_dilate_iff n s ω
  rw [hEq]; exact hs.preimage (measurable_dilate p (-n))

/-- Frequency-domain formula for a wavelet atom associated with an indicator function
$\mathcal{F}\psi = \mathbf{1}_\Omega$. -/
theorem coeFn_plancherelEquiv_waveletAtom_indicator {p : ℕ} (hp : 2 ≤ p)
    {Ω : Set (LcVilenkinGroup p)} (hΩ : MeasurableSet Ω) (hfin : lcVilenkinHaar p hp Ω ≠ ∞)
    (j : ℤ) (α : ℕ) :
    (plancherelEquiv p hp (waveletAtom p hp
      ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ hfin (1 : ℂ))) j α) :
      LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp]
      fun ω ↦ dilateScale p (-j) * (star (walshDual p α (dilate p (-j) ω)) *
        (dilate p j '' Ω).indicator (fun _ ↦ (1 : ℂ)) ω) := by
  rw [plancherelEquiv_waveletAtom, LinearIsometryEquiv.apply_symm_apply]
  have hmp := quasiMeasurePreserving_dilate hp (-j)
  filter_upwards [coeFn_dilateL2 hp (-j)
      (modulateL2 p hp (hElem p α) (indicatorConstLp 2 hΩ hfin (1 : ℂ))),
    hmp.ae_eq_comp (coeFn_modulateL2 hp (hElem p α) (indicatorConstLp 2 hΩ hfin (1 : ℂ))),
    hmp.ae_eq_comp (indicatorConstLp_coeFn (s := Ω) (hs := hΩ) (hμs := hfin)
      (c := (1 : ℂ)) (p := 2))] with ω h1 h2 h3
  dsimp at h2 h3; rw [h1, h2, h3, ← walshDual_def]; congr 2
  by_cases hmem : dilate p (-j) ω ∈ Ω
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ((mem_image_dilate_iff j Ω ω).mpr hmem)]
  · rw [Set.indicator_of_notMem hmem,
      Set.indicator_of_notMem (mt (mem_image_dilate_iff j Ω ω).mp hmem)]

/-- Inner product of two indicator-based wavelet atoms at $\alpha = 0$ equals
$p^{-(j_1+j_2)/2} \mu(B^{j_1}\Omega_1 \cap B^{j_2}\Omega_2)$. -/
theorem inner_waveletAtom_indicator_zero {p : ℕ} (hp : 2 ≤ p)
    {Ω₁ Ω₂ : Set (LcVilenkinGroup p)}
    (hΩ₁ : MeasurableSet Ω₁) (hfin₁ : lcVilenkinHaar p hp Ω₁ ≠ ∞)
    (hΩ₂ : MeasurableSet Ω₂) (hfin₂ : lcVilenkinHaar p hp Ω₂ ≠ ∞) (j₁ j₂ : ℤ) :
    ⟪waveletAtom p hp ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ₁ hfin₁ (1 : ℂ))) j₁ 0,
      waveletAtom p hp ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ₂ hfin₂ (1 : ℂ))) j₂ 0⟫_ℂ
      = dilateScale p (-j₁) * dilateScale p (-j₂) *
        (((lcVilenkinHaar p hp ((dilate p j₁ '' Ω₁) ∩ (dilate p j₂ '' Ω₂))).toReal : ℝ) : ℂ) := by
  rw [← (plancherelEquiv p hp).inner_map_map, L2.inner_def]
  have hae : (fun ω ↦
      ⟪(plancherelEquiv p hp (waveletAtom p hp
          ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ₁ hfin₁ (1 : ℂ))) j₁ 0) ω : ℂ),
        (plancherelEquiv p hp (waveletAtom p hp
          ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ₂ hfin₂ (1 : ℂ))) j₂ 0) ω : ℂ)⟫_ℂ)
      =ᵐ[lcVilenkinHaar p hp]
      ((dilate p j₁ '' Ω₁) ∩ (dilate p j₂ '' Ω₂)).indicator
        (fun _ ↦ dilateScale p (-j₁) * dilateScale p (-j₂)) := by
    filter_upwards [coeFn_plancherelEquiv_waveletAtom_indicator hp hΩ₁ hfin₁ j₁ 0,
      coeFn_plancherelEquiv_waveletAtom_indicator hp hΩ₂ hfin₂ j₂ 0] with ω h1 h2
    rw [h1, h2, walshDual_zero_index, walshDual_zero_index, star_one, one_mul, one_mul,
      RCLike.inner_apply, map_mul, ← Complex.star_def, star_dilateScale]
    by_cases hm₁ : ω ∈ dilate p j₁ '' Ω₁ <;> by_cases hm₂ : ω ∈ dilate p j₂ '' Ω₂
    · have hmem : ω ∈ (dilate p j₁ '' Ω₁) ∩ (dilate p j₂ '' Ω₂) := ⟨hm₁, hm₂⟩
      rw [Set.indicator_of_mem hm₁, Set.indicator_of_mem hm₂, Set.indicator_of_mem hmem]
      simp [mul_comm]
    · have hnot : ω ∉ (dilate p j₁ '' Ω₁) ∩ (dilate p j₂ '' Ω₂) := fun h ↦ hm₂ h.2
      rw [Set.indicator_of_mem hm₁, Set.indicator_of_notMem hm₂, Set.indicator_of_notMem hnot]; simp
    · have hnot : ω ∉ (dilate p j₁ '' Ω₁) ∩ (dilate p j₂ '' Ω₂) := fun h ↦ hm₁ h.1
      rw [Set.indicator_of_notMem hm₁, Set.indicator_of_mem hm₂, Set.indicator_of_notMem hnot]; simp
    · have hnot : ω ∉ (dilate p j₁ '' Ω₁) ∩ (dilate p j₂ '' Ω₂) := fun h ↦ hm₁ h.1
      rw [Set.indicator_of_notMem hm₁, Set.indicator_of_notMem hm₂, Set.indicator_of_notMem hnot]
      simp
  have hmeas_inter : MeasurableSet ((dilate p j₁ '' Ω₁) ∩ (dilate p j₂ '' Ω₂)) :=
    (measurableSet_image_dilate j₁ hΩ₁).inter (measurableSet_image_dilate j₂ hΩ₂)
  rw [integral_congr_ae hae, integral_indicator_const _ hmeas_inter,
    Measure.real, Complex.real_smul, mul_comm]

theorem dilateScale_ne_zero {p : ℕ} (hp : 2 ≤ p) (n : ℤ) : dilateScale p n ≠ 0 :=
  left_ne_zero_of_mul_eq_one (dilateScale_mul_neg hp n)

/-- If $B^{j_1}\Omega_1$ and $B^{j_2}\Omega_2$ are a.e.-disjoint, then all wavelet atoms of
$\check{\mathbf{1}}_{\Omega_1}$ at scale $j_1$ are orthogonal to all wavelet atoms of
$\check{\mathbf{1}}_{\Omega_2}$ at scale $j_2$. -/
theorem inner_waveletAtom_indicator_eq_zero_of_aeDisjoint {p : ℕ} (hp : 2 ≤ p)
    {Ω₁ Ω₂ : Set (LcVilenkinGroup p)}
    (hΩ₁ : MeasurableSet Ω₁) (hfin₁ : lcVilenkinHaar p hp Ω₁ ≠ ∞)
    (hΩ₂ : MeasurableSet Ω₂) (hfin₂ : lcVilenkinHaar p hp Ω₂ ≠ ∞) {j₁ j₂ : ℤ}
    (hdisj : AEDisjoint (lcVilenkinHaar p hp) (dilate p j₁ '' Ω₁) (dilate p j₂ '' Ω₂))
    (α₁ α₂ : ℕ) :
    ⟪waveletAtom p hp ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ₁ hfin₁ (1 : ℂ))) j₁ α₁,
      waveletAtom p hp
        ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ₂ hfin₂ (1 : ℂ))) j₂ α₂⟫_ℂ = 0 := by
  rw [← (plancherelEquiv p hp).inner_map_map, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_plancherelEquiv_waveletAtom_indicator hp hΩ₁ hfin₁ j₁ α₁,
    coeFn_plancherelEquiv_waveletAtom_indicator hp hΩ₂ hfin₂ j₂ α₂,
    measure_eq_zero_iff_ae_notMem.mp hdisj] with ω h1 h2 hnot
  rw [h1, h2]
  by_cases hm₁ : ω ∈ dilate p j₁ '' Ω₁
  · simp [Set.indicator_of_notMem (fun h ↦ hnot ⟨hm₁, h⟩)]
  · simp [Set.indicator_of_notMem hm₁]

/-- If $\Omega$ is a.e. $H^\perp$-translation congruent to $U^*$, then an $L^2(G^*)$ function $f$ is
orthogonal to all scale-$j$ wavelet atoms of $\check{\mathbf{1}}_\Omega$ if and only if $f$ vanishes
a.e. on $B^j\Omega$. -/
theorem forall_inner_waveletAtom_indicator_eq_zero_iff_ae_eq_zero_on {p : ℕ} (hp : 2 ≤ p)
    {Ω : Set (LcVilenkinGroup p)} (hΩ : MeasurableSet Ω) (hfin : lcVilenkinHaar p hp Ω ≠ ∞)
    (hcong : IsAeTranslationCongruent p hp Ω (unitSubgroup p : Set (LcVilenkinGroup p)))
    (j : ℤ) (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    (∀ α : ℕ, ⟪plancherelEquiv p hp (waveletAtom p hp
      ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ hfin (1 : ℂ))) j α), f⟫_ℂ = 0) ↔
      ∀ᵐ ω ∂lcVilenkinHaar p hp,
        ω ∈ dilate p j '' Ω → (f : LcVilenkinGroup p → ℂ) ω = 0 := by
  set ψ := (plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ hfin (1 : ℂ))
  set fj := dilateL2 p hp j f
  let Φ : LcVilenkinGroup p → ℂ :=
    fun ω ↦ Ω.indicator (fun ω ↦ star ((fj : LcVilenkinGroup p → ℂ) ω)) ω
  have hΦ_int : Integrable Φ (lcVilenkinHaar p hp) := by
    dsimp [Φ]; rw [integrable_indicator_iff hΩ]
    have : IsFiniteMeasure ((lcVilenkinHaar p hp).restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (((Lp.memLp fj).restrict Ω).integrable one_le_two)
  have hshift_inner : ∀ α : ℕ,
      (⟪plancherelEquiv p hp (waveletAtom p hp ψ j α), f⟫_ℂ = 0) ↔
        ∫ ω, Φ ω * star (walshDual p α ω) ∂lcVilenkinHaar p hp = 0 := fun α ↦ by
    rw [plancherelEquiv_waveletAtom,
      show plancherelEquiv p hp ψ = indicatorConstLp 2 hΩ hfin (1 : ℂ) from
        LinearIsometryEquiv.apply_symm_apply _ _,
      ← (dilateL2 p hp j).inner_map_map, ← dilateL2_symm p hp j,
      LinearIsometryEquiv.apply_symm_apply, ← inner_eq_zero_symm, L2.inner_def]
    have hae : (fun ω ↦ ⟪(fj ω : ℂ),
        (modulateL2 p hp (hElem p α) (indicatorConstLp 2 hΩ hfin (1 : ℂ)) ω : ℂ)⟫_ℂ)
        =ᵐ[lcVilenkinHaar p hp] fun ω ↦ Φ ω * star (walshDual p α ω) := by
      filter_upwards [coeFn_modulateL2 hp (hElem p α) (indicatorConstLp 2 hΩ hfin (1 : ℂ)),
        indicatorConstLp_coeFn (s := Ω) (hs := hΩ) (hμs := hfin) (c := (1 : ℂ)) (p := 2)] with
        ω h1 h2
      rw [h1, h2, RCLike.inner_apply, ← walshDual_def, ← Complex.star_def]; dsimp [Φ]
      by_cases hmem : ω ∈ Ω
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_one, mul_comm]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero, zero_mul,
          zero_mul]
    rw [integral_congr_ae hae]
  simp_rw [hshift_inner, integral_mul_star_walshDual_eq_fourierCoeff_tsum hp hΦ_int]
  let hm : ∀ k, 2 ≤ constBase p k := fun _ ↦ hp
  let μU := Vilenkin.haarMeasure (constBase p) hm
  let Φc : ℕ → Vilenkin.Group (constBase p) → ℂ := fun β g ↦ Φ (cosetEmbed p β g)
  have hΦc_int : ∀ β : ℕ, Integrable (Φc β) μU :=
    (integrable_and_summable_cosetEmbed hp hΦ_int).1
  have hΦc_sum : Summable fun β : ℕ ↦ ∫ g, ‖Φc β g‖ ∂μU :=
    (integrable_and_summable_cosetEmbed hp hΦ_int).2
  have hae_U_one := (ae_tsum_indicator_add_hElem_eq_iff hp hΩ 1).mp
    ((isAeTranslationCongruent_unitSubgroup_iff_tsum_indicator_eq_one hp Ω).mp hcong).2
  have hae_disj_U : ∀ᵐ g ∂μU, ∀ β₁ β₂ : ℕ, β₁ ≠ β₂ →
      ¬ (cosetEmbed p β₁ g ∈ Ω ∧ cosetEmbed p β₂ g ∈ Ω) := by
    filter_upwards [hae_U_one] with g hg β₁ β₂ hne ⟨h1, h2⟩
    rw [cosetEmbed_apply] at h1 h2
    have hle1 := (tsum_indicator_one_le_one_iff
      (fun β : ℕ ↦ {x : Vilenkin.Group (constBase p) | hElem p β + ofVilenkinGroup p x ∈ Ω}) g).mp
      (by
        have hEq : (∑' β : ℕ, ({x : Vilenkin.Group (constBase p) |
            hElem p β + ofVilenkinGroup p x ∈ Ω}).indicator
              (1 : Vilenkin.Group (constBase p) → ℝ≥0∞) g) =
          ∑' β : ℕ, Ω.indicator (1 : LcVilenkinGroup p → ℝ≥0∞)
            (ofVilenkinGroup p g + hElem p β) := by
          congr 1; ext β
          by_cases hm : ofVilenkinGroup p g + hElem p β ∈ Ω <;> simp [hm, add_comm (hElem p β)]
        rw [hEq, hg])
    exact hle1 β₁ β₂ hne ⟨h1, h2⟩
  have hsum_int : Integrable (fun g ↦ ∑' β : ℕ, Φc β g) μU := by
    refine ⟨AEStronglyMeasurable.tsum fun β ↦ (hΦc_int β).1, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hlint_norm : ∫⁻ g, (∑' β : ℕ, ‖Φc β g‖ₑ) ∂μU < ∞ := by
      rw [lintegral_tsum fun β ↦ (hΦc_int β).1.eNorm]
      have hterm : ∀ β : ℕ,
          ∫⁻ g, ‖Φc β g‖ₑ ∂μU = ENNReal.ofReal (∫ g, ‖Φc β g‖ ∂μU) := fun β ↦
        (ofReal_integral_norm_eq_lintegral_eNorm (hΦc_int β)).symm
      simp_rw [hterm]
      exact hΦc_sum.tsum_ofReal_lt_top
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlint_norm
    filter_upwards [hae_disj_U] with g hdisj
    by_cases hex : ∃ β, cosetEmbed p β g ∈ Ω
    · rcases hex with ⟨β₀, hβ₀⟩
      have hsingle : ∀ β ≠ β₀, Φc β g = 0 := fun β hne ↦
        Set.indicator_of_notMem (fun h ↦ hdisj β β₀ hne ⟨h, hβ₀⟩) _
      rw [tsum_eq_single β₀ hsingle,
        tsum_eq_single β₀ fun β hne ↦ by rw [hsingle β hne, eNorm_zero]]
    · push Not at hex
      have hall0 : ∀ β, Φc β g = 0 := fun β ↦ Set.indicator_of_notMem (hex β) _
      simp [hall0]
  have hzero_iff :
      (∀ α : ℕ, Vilenkin.fourierCoeff (constBase p) hm (fun g ↦ ∑' β : ℕ, Φc β g) α = 0) ↔
        ((fun g ↦ ∑' β : ℕ, Φc β g) =ᵐ[μU] 0) :=
    ⟨ae_eq_zero_of_forall_fourierCoeff_eq_zero hp hsum_int,
      fun hae α ↦ (Vilenkin.fourierCoeff_congr_ae hm hae α).trans (by
        simp [Vilenkin.fourierCoeff_def])⟩
  rw [hzero_iff]
  have htsum_zero_iff :
      ((fun g ↦ ∑' β : ℕ, Φc β g) =ᵐ[μU] 0) ↔
        ∀ᵐ ω ∂lcVilenkinHaar p hp, ω ∈ Ω → (fj : LcVilenkinGroup p → ℂ) ω = 0 := by
    rcases (Lp.aestronglyMeasurable fj).aemeasurable with ⟨fj₀, hfj₀_meas, hfj₀_ae⟩
    rw [eventually_congr (hfj₀_ae.mono fun ω hω ↦ by rw [hω])]
    have hP_meas : MeasurableSet {ω : LcVilenkinGroup p | ω ∈ Ω → fj₀ ω = 0} := by
      have : {ω : LcVilenkinGroup p | ω ∈ Ω → fj₀ ω = 0} = Ωᶜ ∪ fj₀ ⁻¹' {0} := by
        ext ω; simp [imp_iff_not_or]
      rw [this]; exact hΩ.compl.union (hfj₀_meas (measurableSet_singleton 0))
    rw [ae_lcVilenkinHaar_iff hp hP_meas, ← ae_all_iff]
    have hcoset_fj : ∀ᵐ g ∂μU, ∀ β : ℕ,
        (fj : LcVilenkinGroup p → ℂ) (cosetEmbed p β g) = fj₀ (cosetEmbed p β g) :=
      ae_all_iff.mpr fun β ↦
        (measurePreserving_cosetEmbed hp β).quasiMeasurePreserving.ae_eq_comp
          (ae_restrict_of_ae hfj₀_ae)
    constructor
    · intro hae0
      filter_upwards [hae0, hae_disj_U, hcoset_fj] with g hg0 hdisj hfj_g β hmem
      have hsingle : ∀ β' ≠ β, Φc β' g = 0 := fun β' hne ↦
        Set.indicator_of_notMem (fun h ↦ hdisj β' β hne ⟨h, hmem⟩) _
      dsimp at hg0; rw [tsum_eq_single β hsingle] at hg0; dsimp [Φc, Φ] at hg0
      rwa [Set.indicator_of_mem hmem, map_eq_zero, hfj_g β] at hg0
    · intro hae_all
      filter_upwards [hae_all, hcoset_fj] with g hg hfj_g
      have hall : ∀ β, Φc β g = 0 := fun β ↦ by
        dsimp [Φc, Φ]
        by_cases hmem : cosetEmbed p β g ∈ Ω
        · rw [Set.indicator_of_mem hmem, map_eq_zero, hfj_g β, hg β hmem]
        · exact Set.indicator_of_notMem hmem _
      simp [hall]
  rw [htsum_zero_iff]
  have hmp_j := quasiMeasurePreserving_dilate hp j
  have hmp_neg := quasiMeasurePreserving_dilate hp (-j)
  constructor
  · intro hfj0
    have hfj0_eq : Ω.indicator (fun ω ↦ (fj : LcVilenkinGroup p → ℂ) ω)
        =ᵐ[lcVilenkinHaar p hp] 0 := by
      filter_upwards [hfj0] with ω hω
      by_cases hm : ω ∈ Ω <;> simp [hm, hω]
    have hinv_fj : dilateL2 p hp (-j) fj = f := by
      dsimp [fj]; rw [← dilateL2_symm p hp j, LinearIsometryEquiv.symm_apply_apply]
    filter_upwards [hinv_fj ▸ coeFn_dilateL2 hp (-j) fj,
      hmp_neg.ae_eq_comp hfj0_eq] with ω h1 h2 hmem
    dsimp at h2; rw [mem_image_dilate_iff] at hmem
    rw [Set.indicator_of_mem hmem] at h2; rw [h1, h2, mul_zero]
  · intro hf0
    have hf0_eq : (dilate p j '' Ω).indicator (fun ω ↦ (f : LcVilenkinGroup p → ℂ) ω)
        =ᵐ[lcVilenkinHaar p hp] 0 := by
      filter_upwards [hf0] with ω hω
      by_cases hm : ω ∈ dilate p j '' Ω <;> simp [hm, hω]
    filter_upwards [coeFn_dilateL2 hp j f, hmp_j.ae_eq_comp hf0_eq] with ω h1 h2 hmem
    dsimp [fj]; dsimp at h2
    rw [Set.indicator_of_mem (show dilate p j ω ∈ dilate p j '' Ω from ⟨ω, hmem, rfl⟩)] at h2
    rw [h1, h2, mul_zero]

/-- Unified characterization theorem for countable families of indicator-based wavelets:
for any countable index type $\kappa$ and family $\Omega : \kappa \to \mathrm{Set}(G^*)$, the
wavelet atoms $\{\psi_{i,j,\alpha}\}_{(i,j,\alpha) \in \kappa \times \mathbb{Z} \times \mathbb{N}}$
of $\psi_i = \check{\mathbf{1}}_{\Omega_i}$ form an orthonormal basis of $L^2(G)$ if and only if
$\{B^n \Omega_i\}_{(i,n) \in \kappa \times \mathbb{Z}}$ tiles $G^*$ up to null sets and each
$\Omega_i$ is a.e. $H^\perp$-translation congruent to $U^*$. -/
theorem isOrthonormalBasis_waveletAtom_indicator_iff {p : ℕ} (hp : 2 ≤ p)
    {κ : Type*} [Countable κ]
    (Ω : κ → Set (LcVilenkinGroup p)) (hΩ : ∀ i, MeasurableSet (Ω i)) :
    (∃ hfin : ∀ i, lcVilenkinHaar p hp (Ω i) ≠ ∞,
      Orthonormal ℂ (fun idx : κ × ℤ × ℕ ↦ waveletAtom p hp
        ((plancherelEquiv p hp).symm (indicatorConstLp 2 (hΩ idx.1) (hfin idx.1) (1 : ℂ)))
        idx.2.1 idx.2.2) ∧
      (Submodule.span ℂ (Set.range fun idx : κ × ℤ × ℕ ↦ waveletAtom p hp
        ((plancherelEquiv p hp).symm (indicatorConstLp 2 (hΩ idx.1) (hfin idx.1) (1 : ℂ)))
        idx.2.1 idx.2.2))ᗮ = ⊥) ↔
      (Pairwise (fun q₁ q₂ : κ × ℤ ↦
        AEDisjoint (lcVilenkinHaar p hp)
          (dilate p q₁.2 '' Ω q₁.1) (dilate p q₂.2 '' Ω q₂.1)) ∧
        (⋃ q : κ × ℤ, dilate p q.2 '' Ω q.1) =ᵐ[lcVilenkinHaar p hp] Set.univ) ∧
      ∀ i : κ, IsAeTranslationCongruent p hp (Ω i) (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  classical
  constructor
  · rintro ⟨hfin, horth, hspan⟩
    set ψ : κ → Lp ℂ 2 (lcVilenkinHaar p hp) := fun i ↦
      (plancherelEquiv p hp).symm (indicatorConstLp 2 (hΩ i) (hfin i) (1 : ℂ))
    have hcong : ∀ i : κ,
        IsAeTranslationCongruent p hp (Ω i) (unitSubgroup p : Set (LcVilenkinGroup p)) := fun i ↦ by
      rw [← orthonormal_translateL2_hElem_indicator_iff_isAeTranslationCongruent hp (hΩ i) (hfin i),
        ← orthonormal_waveletAtom_iff hp (ψ i) 0, orthonormal_iff_ite (𝕜 := ℂ)]
      intro α₁ α₂
      simpa using (orthonormal_iff_ite (𝕜 := ℂ)).mp horth (i, 0, α₁) (i, 0, α₂)
    have hdisj : Pairwise (fun q₁ q₂ : κ × ℤ ↦
        AEDisjoint (lcVilenkinHaar p hp)
          (dilate p q₁.2 '' Ω q₁.1) (dilate p q₂.2 '' Ω q₂.1)) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
      have hidx_ne : ((i₁, j₁, (0 : ℕ)) : κ × ℤ × ℕ) ≠ (i₂, j₂, 0) := fun hEq ↦
        hne (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).1)
      have hinner0 : ⟪waveletAtom p hp (ψ i₁) j₁ 0, waveletAtom p hp (ψ i₂) j₂ 0⟫_ℂ = 0 := by
        have h := (orthonormal_iff_ite (𝕜 := ℂ)).mp horth (i₁, j₁, 0) (i₂, j₂, 0)
        rwa [ite_eq_right hidx_ne] at h
      rw [inner_waveletAtom_indicator_zero hp (hΩ i₁) (hfin i₁) (hΩ i₂) (hfin i₂) j₁ j₂] at hinner0
      have hprod_ne : dilateScale p (-j₁) * dilateScale p (-j₂) ≠ 0 :=
        mul_ne_zero (dilateScale_ne_zero hp (-j₁)) (dilateScale_ne_zero hp (-j₂))
      have htoReal0 :
          (lcVilenkinHaar p hp ((dilate p j₁ '' Ω i₁) ∩ (dilate p j₂ '' Ω i₂))).toReal = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hinner0).resolve_left hprod_ne)
      have hfin_inter :
          lcVilenkinHaar p hp ((dilate p j₁ '' Ω i₁) ∩ (dilate p j₂ '' Ω i₂)) ≠ ∞ := by
        refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_left)
        rw [lcVilenkinHaar_image_dilate hp j₁ (hΩ i₁)]
        exact ENNReal.mul_ne_top
          (ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top p) j₁)
          (hfin i₁)
      exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right hfin_inter
    have hcov : (⋃ q : κ × ℤ, dilate p q.2 '' Ω q.1) =ᵐ[lcVilenkinHaar p hp] Set.univ := by
      let U := ⋃ q : κ × ℤ, dilate p q.2 '' Ω q.1
      have hU_meas : MeasurableSet U :=
        MeasurableSet.iUnion fun q ↦ measurableSet_image_dilate q.2 (hΩ q.1)
      suffices hcompl0 : lcVilenkinHaar p hp Uᶜ = 0 by
        rw [eventuallyEqSet_iff]
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcompl0] with ω hω
        exact ⟨fun _ ↦ trivial, fun _ ↦ not_not.mp hω⟩
      by_contra hne0
      rcases Measure.exists_subset_measure_lt_top hU_meas.compl (pos_iff_ne_zero.mpr hne0) with
        ⟨K, hK_meas, hKU, hK_pos, hK_lt⟩
      let f : Lp ℂ 2 (lcVilenkinHaar p hp) :=
        (plancherelEquiv p hp).symm (indicatorConstLp 2 hK_meas hK_lt.ne (1 : ℂ))
      have hf_orth : f ∈ (Submodule.span ℂ
          (Set.range fun idx : κ × ℤ × ℕ ↦ waveletAtom p hp (ψ idx.1) idx.2.1 idx.2.2))ᗮ := by
        rw [Submodule.mem_orthogonal]; intro u hu
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
        rintro _ ⟨⟨i, j, α⟩, rfl⟩
        rw [← (plancherelEquiv p hp).inner_map_map,
          show plancherelEquiv p hp f = indicatorConstLp 2 hK_meas hK_lt.ne (1 : ℂ) from
            LinearIsometryEquiv.apply_symm_apply _ _]
        refine (forall_inner_waveletAtom_indicator_eq_zero_iff_ae_eq_zero_on hp
          (hΩ i) (hfin i) (hcong i) j
          (indicatorConstLp 2 hK_meas hK_lt.ne (1 : ℂ))).mpr ?_ α
        filter_upwards [indicatorConstLp_coeFn (s := K) (hs := hK_meas) (hμs := hK_lt.ne)
          (c := (1 : ℂ)) (p := 2)] with ω hω hmem
        rw [hω]
        exact Set.indicator_of_notMem (fun hωK ↦ hKU hωK (Set.mem_iUnion.mpr ⟨(i, j), hmem⟩)) _
      rw [hspan] at hf_orth
      have hf0 : plancherelEquiv p hp f = 0 := by
        rw [(Submodule.mem_bot ℂ).mp hf_orth, map_zero]
      have hnorm : ‖indicatorConstLp 2 hK_meas hK_lt.ne (1 : ℂ)‖ = 0 := by
        rw [← show plancherelEquiv p hp f = indicatorConstLp 2 hK_meas hK_lt.ne (1 : ℂ) from
          LinearIsometryEquiv.apply_symm_apply _ _, hf0, norm_zero]
      rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, norm_one, one_mul,
        ENNReal.toReal_ofNat, Measure.real,
        Real.rpow_eq_zero ENNReal.toReal_nonneg (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hnorm
      exact hK_pos.ne' ((ENNReal.toReal_eq_zero_iff _).mp hnorm |>.resolve_right hK_lt.ne)
    exact ⟨⟨hdisj, hcov⟩, hcong⟩
  · rintro ⟨⟨hdisj, hcov⟩, hcong⟩
    have hfin : ∀ i : κ, lcVilenkinHaar p hp (Ω i) ≠ ∞ := fun i ↦ by
      rw [(hcong i).measure_eq_one_of_unitSubgroup]; exact ENNReal.one_ne_top
    refine ⟨hfin, ?_, ?_⟩
    · set ψ : κ → Lp ℂ 2 (lcVilenkinHaar p hp) := fun i ↦
        (plancherelEquiv p hp).symm (indicatorConstLp 2 (hΩ i) (hfin i) (1 : ℂ))
      rw [orthonormal_iff_ite (𝕜 := ℂ)]
      rintro ⟨i₁, j₁, α₁⟩ ⟨i₂, j₂, α₂⟩
      by_cases hqj : (i₁, j₁) = (i₂, j₂)
      · rcases Prod.mk.inj hqj with ⟨rfl, rfl⟩
        have horth_i : Orthonormal ℂ (fun α : ℕ ↦ waveletAtom p hp (ψ i₁) j₁ α) := by
          rw [orthonormal_waveletAtom_iff,
            orthonormal_translateL2_hElem_indicator_iff_isAeTranslationCongruent hp
              (hΩ i₁) (hfin i₁)]
          exact hcong i₁
        simpa only [Prod.mk.injEq, true_and] using
          (orthonormal_iff_ite (𝕜 := ℂ)).mp horth_i α₁ α₂
      · have hidx_ne : ((i₁, j₁, α₁) : κ × ℤ × ℕ) ≠ (i₂, j₂, α₂) := fun hEq ↦
          hqj (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).1)
        rw [ite_eq_right hidx_ne]
        exact inner_waveletAtom_indicator_eq_zero_of_aeDisjoint hp
          (hΩ i₁) (hfin i₁) (hΩ i₂) (hfin i₂) (hdisj hqj) α₁ α₂
    · set ψ : κ → Lp ℂ 2 (lcVilenkinHaar p hp) := fun i ↦
        (plancherelEquiv p hp).symm (indicatorConstLp 2 (hΩ i) (hfin i) (1 : ℂ))
      rw [Submodule.eq_bot_iff]; intro f hf
      have horth : ∀ (i : κ) (j : ℤ) (α : ℕ),
          ⟪plancherelEquiv p hp (waveletAtom p hp (ψ i) j α),
            plancherelEquiv p hp f⟫_ℂ = 0 := fun i j α ↦ by
        rw [LinearIsometryEquiv.inner_map_map]
        exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨(i, j, α), rfl⟩)
      have hae_on_all : ∀ q : κ × ℤ, ∀ᵐ ω ∂lcVilenkinHaar p hp,
          ω ∈ dilate p q.2 '' Ω q.1 →
            (plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ω = 0 := fun ⟨i, j⟩ ↦
        (forall_inner_waveletAtom_indicator_eq_zero_iff_ae_eq_zero_on hp
          (hΩ i) (hfin i) (hcong i) j (plancherelEquiv p hp f)).mp (horth i j)
      have hae_zero :
          (plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp] 0 := by
        filter_upwards [ae_all_iff.mpr hae_on_all, eventuallyEqSet_iff.mp hcov] with ω hω hcov_ω
        rcases Set.mem_iUnion.mp (hcov_ω.mpr trivial) with ⟨q, hq⟩
        exact hω q hq
      have hfhat0 : plancherelEquiv p hp f = 0 :=
        Lp.ext (hae_zero.trans (Lp.coeFn_zero ℂ 2 _).symm)
      exact (plancherelEquiv p hp).injective (hfhat0.trans (map_zero _).symm)

/-- Theorem 3.3 (`main.tex:453-457`): Let $\Omega \subseteq G^*$ be a measurable set. Then $\Omega$
is a wavelet set if and only if $\{B^n \Omega : n \in \mathbb{Z}\}$ tiles $G^*$ up to sets of
measure zero and $\Omega$ is $H^\perp$-translation congruent to $U^*$ up to sets of measure zero. -/
theorem isWaveletSet_iff {p : ℕ} (hp : 2 ≤ p) {Ω : Set (LcVilenkinGroup p)}
    (hΩ : MeasurableSet Ω) :
    IsWaveletSet p hp Ω ↔
      TilesByDilationAe p hp Ω ∧
        IsAeTranslationCongruent p hp Ω (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  have h1 := isOrthonormalBasis_waveletAtom_indicator_iff hp (fun _ : Unit ↦ Ω) (fun _ ↦ hΩ)
  let e : (Unit × ℤ × ℕ) ≃ (ℤ × ℕ) := Equiv.punitProd (ℤ × ℕ)
  have hrange : ∀ hfin : lcVilenkinHaar p hp Ω ≠ ∞,
      (Set.range fun idx : Unit × ℤ × ℕ ↦ waveletAtom p hp
        ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ hfin (1 : ℂ))) idx.2.1 idx.2.2) =
      Set.range fun idx : ℤ × ℕ ↦ waveletAtom p hp
        ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ hfin (1 : ℂ))) idx.1 idx.2 := by
    intro hfin; ext u; simp only [Set.mem_range, Prod.exists, Unique.exists_iff]
  have hiUnion : (⋃ q : Unit × ℤ, dilate p q.2 '' Ω) = ⋃ j : ℤ, dilate p j '' Ω := by
    ext ω; simp
  constructor
  · rintro ⟨_, hfin, horth, hspan⟩
    obtain ⟨⟨hdisj, hcov⟩, hcong⟩ := h1.mp
      ⟨fun _ ↦ hfin, horth.comp e e.injective, by rw [hrange hfin, hspan]⟩
    refine ⟨⟨hΩ, fun j₁ j₂ hne ↦ @hdisj ((), j₁) ((), j₂)
      (fun hEq ↦ hne (congr_arg Prod.snd hEq)), ?_⟩, hcong ()⟩
    rwa [← hiUnion]
  · rintro ⟨⟨_, hdisj, hcov⟩, hcong⟩
    rcases h1.mpr ⟨⟨fun q₁ q₂ hne ↦ @hdisj q₁.2 q₂.2
        (fun hEq ↦ hne (Prod.ext (Subsingleton.elim _ _) hEq)),
      by rwa [hiUnion]⟩, fun _ ↦ hcong⟩ with ⟨hfin, horth, hspan⟩
    refine ⟨hΩ, hfin (), horth.comp e.symm e.symm.injective, ?_⟩
    have hfun : (fun idx : Unit × ℤ × ℕ ↦ waveletAtom p hp
        ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ (hfin idx.1) (1 : ℂ))) idx.2.1 idx.2.2)
      = fun idx : Unit × ℤ × ℕ ↦ waveletAtom p hp
        ((plancherelEquiv p hp).symm (indicatorConstLp 2 hΩ (hfin ()) (1 : ℂ))) idx.2.1 idx.2.2 :=
      rfl
    rw [← hrange (hfin ()), ← hfun, hspan]

/-- Theorem 3.4 (`main.tex:468-472`): Let $\Omega_1, \dots, \Omega_{p-1} \subseteq G^*$ be
measurable subsets. Then $\{\Omega_1, \dots, \Omega_{p-1}\}$ forms a multiwavelet set if and only if
$\{B^n \Omega_i : n \in \mathbb{Z}, 1 \le i \le p-1\}$ tiles $G^*$ up to sets of measure zero and
each $\Omega_i$ is $H^\perp$-translation congruent to $U^*$ up to sets of measure zero. -/
theorem isMultiwaveletSet_iff {p : ℕ} (hp : 2 ≤ p)
    {Ω : Fin (p - 1) → Set (LcVilenkinGroup p)} (hΩ : ∀ i, MeasurableSet (Ω i)) :
    IsMultiwaveletSet p hp Ω ↔
      MultiTilesByDilationAe p hp Ω ∧
        ∀ i : Fin (p - 1),
          IsAeTranslationCongruent p hp (Ω i) (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  have h1 := isOrthonormalBasis_waveletAtom_indicator_iff hp Ω hΩ
  rw [IsMultiwaveletSet, MultiTilesByDilationAe]
  exact ⟨fun ⟨_, hfin, horth, hspan⟩ ↦
      let ⟨⟨hdisj, hcov⟩, hcong⟩ := h1.mp ⟨hfin, horth, hspan⟩
      ⟨⟨hΩ, hdisj, hcov⟩, hcong⟩,
    fun ⟨⟨_, hdisj, hcov⟩, hcong⟩ ↦
      let ⟨hfin, horth, hspan⟩ := h1.mpr ⟨⟨hdisj, hcov⟩, hcong⟩
      ⟨hΩ, hfin, horth, hspan⟩⟩

/-- The singleton $\{0\} \subseteq G^*$ has Haar measure zero (`lcVilenkinHaar p hp {0} = 0`). -/
@[simp]
theorem lcVilenkinHaar_singleton_zero {p : ℕ} (hp : 2 ≤ p) :
    lcVilenkinHaar p hp ({(0 : LcVilenkinGroup p)} : Set (LcVilenkinGroup p)) = 0 := by
  refine ENNReal.eq_zero_of_le_mul_pow (ε := 1) (r := (p : ℝ≥0∞)⁻¹)
    (ENNReal.inv_lt_one.mpr (Nat.one_lt_cast.mpr (lt_of_lt_of_le (by norm_num) hp))) fun n ↦ ?_
  rw [ENNReal.coe_one, one_mul, ← ENNReal.inv_pow, ← zpow_natCast, ← ENNReal.zpow_neg,
    ← lcVilenkinHaar_nhdSubgroup hp (n : ℤ)]
  exact measure_mono fun x hx ↦ Set.mem_singleton_iff.mp hx ▸ (nhdSubgroup p (n : ℤ)).zero_mem

/-- Coordinate characterization of `cosetSet p r` for $1 \le r < p$: an element $\omega \in G^*$
belongs to `cosetSet p r` iff $\omega_j = 0$ for all $j < 0$ and $(\omega_0).\mathrm{val} = r$. -/
theorem mem_cosetSet_of_lt_iff {p : ℕ} (hp : 2 ≤ p) {r : ℕ} (hr : r < p)
    (ω : LcVilenkinGroup p) :
    ω ∈ cosetSet p r ↔ (∀ j < 0, ω j = 0) ∧ (ω 0).val = r := by
  have : NeZero p := ⟨by omega⟩
  rw [mem_cosetSet_iff_projH_eq hp]
  have hr_zero : ∀ j < (0 : ℤ), hElem p r j = 0 := fun j hj ↦ by
    rw [hElem_apply_of_nonpos hp r hj.le]
    have hpos : 0 < (-j).toNat := by omega
    have hlt : r < Vilenkin.radix (constBase p) (-j).toNat := by
      rw [radix_constBase]; exact lt_of_lt_of_le hr (Nat.le_self_pow hpos.ne' p)
    rw [Vilenkin.digit_eq_zero_of_lt hlt, Nat.cast_zero]
  have hr_at0 : hElem p r 0 = (r : ZMod p) := by
    rw [hElem_apply_of_nonpos hp r le_rfl, show (-0 : ℤ).toNat = 0 by rfl,
      Vilenkin.digit_def, Vilenkin.radix_zero, Nat.div_one, Nat.mod_eq_of_lt hr]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hj_eq := congr_arg (fun x : LcVilenkinGroup p ↦ x j) h
      rwa [projH_apply, ite_eq_left hj.le, hr_zero j hj] at hj_eq
    · have h0_eq := congr_arg (fun x : LcVilenkinGroup p ↦ x 0) h
      rw [projH_apply, ite_eq_left le_rfl, hr_at0] at h0_eq
      rw [h0_eq, ZMod.val_natCast_of_lt hr]
  · rintro ⟨hneg, h0⟩
    ext j; rw [projH_apply]
    split_ifs with hj
    · rcases lt_or_eq_of_le hj with hlt | rfl
      · rw [hneg j hlt, hr_zero j hlt]
      · rw [hr_at0, ← h0, ZMod.natCast_zmod_val]
    · exact (hElem_apply_of_pos p r (not_le.mp hj)).symm

/-- Coordinate characterization of $B^n(\mathrm{cosetSet}\, p\, r)$ for $1 \le r < p$:
$\omega \in B^n(\mathrm{cosetSet}\, p\, r)$ iff $\omega_k = 0$ for all $k < -n$ and
$(\omega_{-n}).\mathrm{val} = r$. -/
theorem mem_image_dilate_cosetSet_of_lt_iff {p : ℕ} (hp : 2 ≤ p) {r : ℕ} (hr : r < p)
    (n : ℤ) (ω : LcVilenkinGroup p) :
    ω ∈ dilate p n '' cosetSet p r ↔ (∀ k < -n, ω k = 0) ∧ (ω (-n)).val = r := by
  rw [mem_image_dilate_iff, mem_cosetSet_of_lt_iff hp hr]
  simp only [dilate_apply, zero_add]
  refine and_congr ⟨fun h k hk ↦ ?_, fun h j hj ↦ h (j + -n) (by omega)⟩ Iff.rfl
  have := h (k + n) (by omega)
  rwa [add_neg_cancel_right] at this

/-- Concrete multiwavelet set witness for Theorem 3.4 (`main.tex:468-472`): for every integer base
$p \ge 2$, the family of cosets $\Omega_i = U^* \oplus \omega_{[i+1]} =
\mathrm{cosetSet}\, p\, (i.1 + 1)$ ($i \in \mathrm{Fin}(p - 1)$) forms a multiwavelet set in
$G^*$. -/
theorem isMultiwaveletSet_coset {p : ℕ} (hp : 2 ≤ p) :
    IsMultiwaveletSet p hp (fun i : Fin (p - 1) ↦ cosetSet p (i.1 + 1)) := by
  have : NeZero p := ⟨by omega⟩
  rw [isMultiwaveletSet_iff hp (fun i ↦ measurableSet_cosetSet hp (i.1 + 1))]
  refine ⟨⟨fun i ↦ measurableSet_cosetSet hp (i.1 + 1), ?_, ?_⟩,
    fun i ↦ (isTranslationCongruent_cosetSet hp (i.1 + 1)).isAeTranslationCongruent_unitSubgroup hp⟩
  · rintro ⟨i₁, n₁⟩ ⟨i₂, n₂⟩ hne
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_)
    have h1' := (mem_image_dilate_cosetSet_of_lt_iff hp (by omega) n₁ ω).mp h1
    have h2' := (mem_image_dilate_cosetSet_of_lt_iff hp (by omega) n₂ ω).mp h2
    have hn : n₁ = n₂ := by
      rcases lt_trichotomy (-n₁) (-n₂) with hlt | hEq | hgt
      · have hval : i₁.1 + 1 = 0 := by rw [← h1'.2, h2'.1 (-n₁) hlt, ZMod.val_zero]
        omega
      · omega
      · have hval : i₂.1 + 1 = 0 := by rw [← h2'.2, h1'.1 (-n₂) hgt, ZMod.val_zero]
        omega
    subst hn
    have hEq_val : i₁.1 + 1 = i₂.1 + 1 := h1'.2.symm.trans h2'.2
    have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hi; rfl
  · have hunion : (⋃ q : Fin (p - 1) × ℤ, dilate p q.2 '' cosetSet p (q.1.1 + 1)) =
        Set.univ \ {(0 : LcVilenkinGroup p)} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨⟨i, n⟩, hω⟩ h0
        have hω' := (mem_image_dilate_cosetSet_of_lt_iff hp (by omega) n ω).mp hω
        have hval : i.1 + 1 = 0 := by
          rw [← hω'.2, h0, LcVilenkinGroup.zero_apply, ZMod.val_zero]
        omega
      · intro hne0
        rcases ω.exists_lower_bound with ⟨k₀, hk₀⟩
        have hex : ∃ m : ℕ, ω (k₀ + (m : ℤ)) ≠ 0 := by
          by_contra hnot; push Not at hnot; apply hne0; ext j
          rcases lt_or_ge j k₀ with hlt | hge
          · exact hk₀ j hlt
          · rw [← show k₀ + ((j - k₀).toNat : ℤ) = j by omega]; exact hnot (j - k₀).toNat
        classical
        set m₀ := Nat.find hex
        have hm₀_ne : ω (k₀ + (m₀ : ℤ)) ≠ 0 := Nat.find_spec hex
        have hm₀_min : ∀ m < m₀, ω (k₀ + (m : ℤ)) = 0 := fun m hm ↦
          not_not.mp (Nat.find_min hex hm)
        set j₀ := k₀ + (m₀ : ℤ)
        have hval_pos : 0 < (ω j₀).val :=
          Nat.pos_of_ne_zero fun h0 ↦ hm₀_ne ((ZMod.val_eq_zero (ω j₀)).mp h0)
        have hval_lt : (ω j₀).val < p := ZMod.val_lt (ω j₀)
        let i₀ : Fin (p - 1) := ⟨(ω j₀).val - 1, by omega⟩
        have hi₀ : i₀.1 + 1 = (ω j₀).val := by dsimp [i₀]; omega
        refine ⟨(i₀, -j₀), ?_⟩
        rw [mem_image_dilate_cosetSet_of_lt_iff hp (by omega), neg_neg, hi₀]
        refine ⟨fun k hk ↦ ?_, rfl⟩
        rcases lt_or_ge k k₀ with hlt | hge
        · exact hk₀ k hlt
        · rw [← show k₀ + ((k - k₀).toNat : ℤ) = k by omega]
          exact hm₀_min (k - k₀).toNat (by omega)
    rw [hunion, eventuallyEqSet_iff]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (lcVilenkinHaar_singleton_zero hp)] with ω hω
    simp [hω]

end Papers.arxiv_2008_06185
