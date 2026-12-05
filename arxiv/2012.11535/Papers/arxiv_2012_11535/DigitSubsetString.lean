module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel L. Lapidus, Hùng Lũ', Machiel van
   Frankenhuijsen, "$p$-adic fractal strings of arbitrary rational dimensions and Cantor
   strings", arXiv:2012.11535 (v1), https://arxiv.org/abs/2012.11535v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Denumerable
public import Mathlib.Logic.Encodable.Pi
public import Papers.arxiv_2012_11535.DigitSubsetCompact

import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Complementary $m$-Digit Subset $p$-Adic Fractal Strings, Diagonal Strings, and Cantor Sets

This module constructs the complementary $m$-digit subset $p$-adic fractal string
`digitSubsetString` from any nonempty proper subset $S \subsetneq \mathrm{Fin}(p^m)$, establishes
its complement relation to `digitSubsetCompact p m S` and its self-similar union decomposition into
first-generation balls $c + p^m \mathbb{Z}_p$ ($c \notin S$) and iterated function system images
$\varphi_s(\mathcal{L}_{p,m,S})$ ($s \in S$), computes its full normalized Haar measure $1$ and
Minkowski--Bouligand dimension $\frac{\log |S|}{m \log p}$, and proves its self-similarity
criterion $2 \le |S|$. It also defines the closed-form meromorphic geometric zeta function
`digitSubsetZeta`, the diagonal dimension-$1/2$ string `diagonalHalfString` (together with concrete
$3$-adic counterexamples to indexing the iterated function system over $\notin S$), and the
$p$-adic Cantor set `padicCantorSet` and Cantor string `cantorString`.

## Main declarations

* `Papers.arxiv_2012_11535.DigitSubsetIndex`, `Papers.arxiv_2012_11535.digitSubsetCenterZ`,
  `Papers.arxiv_2012_11535.digitSubsetIndexEquiv`,
  `Papers.arxiv_2012_11535.digitSubsetString`: tree indexing, complementary centers in
  $\mathbb{Z}_p$, and the $m$-digit subset $p$-adic fractal string $\mathcal{L}_{p,m,S}$.
* `Papers.arxiv_2012_11535.isFractalString_digitSubsetString`,
  `Papers.arxiv_2012_11535.preimage_coe_support_digitSubsetString`,
  `Papers.arxiv_2012_11535.preimage_coe_support_digitSubsetString_eq_union`,
  `Papers.arxiv_2012_11535.toReal_localAddHaar_support_digitSubsetString`,
  `Papers.arxiv_2012_11535.minkowskiDim_digitSubsetString`,
  `Papers.arxiv_2012_11535.isSelfSimilar_digitSubsetString_iff`: fractal-string structure,
  complement and self-similar union equations, full Haar measure $1$, dimension
  $\frac{\log |S|}{m \log p}$, and self-similarity iff $2 \le |S|$.
* `Papers.arxiv_2012_11535.digitSubsetZeta`, `Papers.arxiv_2012_11535.diagonalDigitSet`,
  `Papers.arxiv_2012_11535.diagonalHalfString`,
  `Papers.arxiv_2012_11535.upperBoxDim_digitSubsetCompact_compl_diagonalDigitSet_three_ne`,
  `Papers.arxiv_2012_11535.iUnion_image_compl_diagonalDigitSet_three_support_ne`: closed-form
  zeta expression, diagonal dimension-$1/2$ string, and $\notin S$ discrepancy counterexamples.
* `Papers.arxiv_2012_11535.cantorDigitSet`, `Papers.arxiv_2012_11535.cantorString`,
  `Papers.arxiv_2012_11535.padicCantorSet`, `Papers.arxiv_2012_11535.attractor_padicCantorSet`:
  even-digit $p$-adic Cantor string $\mathcal{CS}_p$ and $p$-adic Cantor set $\mathcal{C}_p$.

## Source correspondence

* `arXiv:2012.11535v1`, Section 3 (, Corollary 3.2, ,
  lines 285--420) and Section 4--Section 4.2 (even-digit $p$-adic Cantor strings $\mathcal{CS}_p$
  and $p$-adic Cantor sets $\mathcal{C}_p$, lines 522--735).

## Formalization Notes

* In `arXiv:2012.11535v1`, Section 3, pp. 5--6 (lines 298, 403, and 461), the similarity
  contraction mappings forming the iterated function system are written with indices $\notin S$.
  As demonstrated for $p = 3$ and the diagonal subset $S = \{0, 4, 8\}$ by
  `upperBoxDim_digitSubsetCompact_compl_diagonalDigitSet_three_ne` and
  `iUnion_image_compl_diagonalDigitSet_three_support_ne`, indexing the contractions over
  $S^{\mathrm{c}}$ neither yields dimension $1 / 2$ nor preserves the string support; the retained
  digit blocks $\in S$ form the iterated function system branches (as in Section 4, Lemma 4.6,
  line 703), while the omitted blocks $\notin S$ form the first-generation balls in
  `preimage_coe_support_digitSubsetString_eq_union`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_11535

/-! ### Combinatorial Tree Indexing for Complementary Digit-Block Balls -/

section CombinatorialIndex

variable (p m : ℕ)

/-- Tree index type $(n : \mathbb{N}) \times (\mathrm{Fin}\,n \to S) \times
\{c \in \mathrm{Fin}(p^m) \mid c \notin S\}$ enumerating the complementary balls of
`digitSubsetCompact p m S`. -/
abbrev DigitSubsetIndex (S : Finset (Fin (p ^ m))) : Type :=
  Σ n : ℕ, (Fin n → S) × {c : Fin (p ^ m) // c ∉ S}

/-- Strict positivity of block length $m$ whenever $S \subsetneq \mathrm{Fin}(p^m)$ is nonempty and
proper. -/
theorem pos_of_nonempty_of_card_lt {S : Finset (Fin (p ^ m))}
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) : 0 < m := by
  by_contra hm0
  have hm_eq : m = 0 := by omega
  subst hm_eq
  have h1 : 1 ≤ S.card := hS_ne.card_pos
  have hlt1 : S.card < 1 := by simpa using hS_lt
  omega

private lemma nonempty_compl_block {S : Finset (Fin (p ^ m))} (hS_lt : S.card < p ^ m) :
    Nonempty {c : Fin (p ^ m) // c ∉ S} := by
  have hne : (Sᶜ : Finset (Fin (p ^ m))).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  exact ⟨⟨hne.choose, Finset.mem_compl.mp hne.choose_spec⟩⟩

/-- Existence of a digit block outside a proper subset $S \subsetneq \mathrm{Fin}(p^m)$. -/
theorem nonempty_compl_digitBlock {S : Finset (Fin (p ^ m))} (hS_lt : S.card < p ^ m) :
    Nonempty {c : Fin (p ^ m) // c ∉ S} :=
  nonempty_compl_block p m hS_lt

/-- Canonical bijection between $\mathbb{N}$ and `DigitSubsetIndex p m S` when $S$ is a nonempty
proper subset of $\mathrm{Fin}(p^m)$. -/
noncomputable def digitSubsetIndexEquiv (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty)
    (hS_lt : S.card < p ^ m) : ℕ ≃ DigitSubsetIndex p m S :=
  let s₀ : S := ⟨hS_ne.choose, hS_ne.choose_spec⟩
  let c₀ : {c : Fin (p ^ m) // c ∉ S} := (nonempty_compl_digitBlock p m hS_lt).some
  have hinf : Infinite (DigitSubsetIndex p m S) :=
    Infinite.of_injective (fun n : ℕ ↦ ⟨n, (fun _ ↦ s₀, c₀)⟩) fun _ _ h ↦ congrArg Sigma.fst h
  (@Denumerable.eqv (DigitSubsetIndex p m S)
    (@Denumerable.ofEncodableOfInfinite (DigitSubsetIndex p m S) inferInstance hinf)).symm

private lemma card_compl_subtype {S : Finset (Fin (p ^ m))} :
    Fintype.card {c : Fin (p ^ m) // c ∉ S} = p ^ m - S.card := by
  rw [show Fintype.card {c : Fin (p ^ m) // c ∉ S} = Fintype.card (Sᶜ : Finset (Fin (p ^ m))) from
    Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl },
    Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

end CombinatorialIndex

/-! ### Complementary $m$-Digit Subset $p$-Adic Fractal Strings -/

section DigitSubsetString

variable (p m : ℕ) [hp : Fact p.Prime]

private lemma prime_one_lt_real' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
private lemma prime_pos_real' : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans (prime_one_lt_real' p)

/-- Recursive center in $\mathbb{Z}_p$ of the complementary ball indexed by generation $n$, word
$w : \mathrm{Fin}\,n \to S$, and terminal omitted digit $c \in \mathrm{Fin}(p^m)$. -/
noncomputable def digitSubsetCenterZ (S : Finset (Fin (p ^ m))) :
    (n : ℕ) → (Fin n → S) → Fin (p ^ m) → ℤ_[p]
  | 0, _, c => (c.1 : ℤ_[p])
  | n + 1, w, c => digitSubsetIFS p m S (w 0) (digitSubsetCenterZ S n (w ∘ Fin.succ) c)

/-- The $m$-digit subset $p$-adic fractal string $\mathcal{L}_{p,m,S}$ in $\mathbb{Z}_p$ associated
with a nonempty proper subset $S \subsetneq \mathrm{Fin}(p^m)$. -/
noncomputable def digitSubsetString (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty)
    (hS_lt : S.card < p ^ m) : BallFamily p where
  center i :=
    let t := digitSubsetIndexEquiv p m S hS_ne hS_lt i
    (digitSubsetCenterZ p m S t.1 t.2.1 t.2.2.1 : ℚ_[p])
  level i := (((digitSubsetIndexEquiv p m S hS_ne hS_lt i).1 + 1) * m : ℕ)

theorem digitSubsetString_def (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty)
    (hS_lt : S.card < p ^ m) :
    digitSubsetString p m S hS_ne hS_lt =
      { center := fun i ↦
          let t := digitSubsetIndexEquiv p m S hS_ne hS_lt i
          (digitSubsetCenterZ p m S t.1 t.2.1 t.2.2.1 : ℚ_[p])
        level := fun i ↦ (((digitSubsetIndexEquiv p m S hS_ne hS_lt i).1 + 1) * m : ℕ) } := rfl

private lemma dist_digitSubsetCenterZ_le_iff (hm : 0 < m) (S : Finset (Fin (p ^ m))) :
    ∀ (n : ℕ) (w : Fin n → S) (c : Fin (p ^ m)) (x : ℤ_[p]),
      dist x (digitSubsetCenterZ p m S n w c) ≤ (p : ℝ) ^ (-(((n + 1) * m : ℕ) : ℤ)) ↔
        (∀ k : Fin n, blockDigit p m x k = (w k).1) ∧ blockDigit p m x n = c
  | 0, _, c, x => by
    simp only [IsEmpty.forall_iff, true_and, digitSubsetCenterZ, zero_add, one_mul, dist_eq_norm,
      ← PadicInt.appr_eq_iff_norm_sub_le x c.2, ← val_blockDigit_zero p m x, Fin.ext_iff]
  | n + 1, w, c, x => by
    set y := (PadicInt.digitShift (p := p))^[m] x
    have hx_eq : x = ((blockDigit p m x 0).1 : ℤ_[p]) + (p : ℤ_[p]) ^ m * y :=
      eq_blockDigit_zero_add_pow_mul_shift p m x
    by_cases h0 : blockDigit p m x 0 = (w 0).1
    · have hx_ifs : x = digitSubsetIFS p m S (w 0) y := by
        rw [digitSubsetIFS_apply, ← h0, ← hx_eq]
      have hsim := isContractingSimilarity_digitSubsetIFS p m hm S (w 0)
      have hexp : (p : ℝ) ^ (-(((n + 2) * m : ℕ) : ℤ)) =
          (p : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ (-(((n + 1) * m : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (prime_pos_real' p).ne']; congr 1; push_cast; ring
      change dist x (digitSubsetIFS p m S (w 0) _) ≤ _ ↔ _
      rw [hx_ifs, hsim.dist_eq, hexp, mul_le_mul_iff_right₀ hsim.pos,
        dist_digitSubsetCenterZ_le_iff hm S n (w ∘ Fin.succ) c y]
      have hshift (k : ℕ) : blockDigit p m y k = blockDigit p m x (k + 1) :=
        blockDigit_iterate_shift p m x k
      constructor
      · rintro ⟨hk, hn⟩; refine ⟨fun k ↦ ?_, ?_⟩
        · refine Fin.cases ?_ (fun j ↦ ?_) k
          · change blockDigit p m (digitSubsetIFS p m S (w 0) y) 0 = (w 0).1
            rw [digitSubsetIFS_apply, blockDigit_add_pow_mul_zero]
          · change blockDigit p m (digitSubsetIFS p m S (w 0) y) (j + 1) = (w j.succ).1
            rw [digitSubsetIFS_apply, blockDigit_add_pow_mul_succ]
            exact hk j
        · rw [digitSubsetIFS_apply, blockDigit_add_pow_mul_succ]
          exact hn
      · rintro ⟨hk, hn⟩; refine ⟨fun j ↦ ?_, ?_⟩
        · have hk' := hk j.succ
          rw [← hx_ifs] at hk'
          rw [hshift]; exact hk'
        · rw [← hx_ifs] at hn
          rw [hshift]; exact hn
    · refine iff_of_false ?_ (fun ⟨hk, _⟩ ↦ h0 (hk 0))
      intro hle
      have hle_m : dist x (digitSubsetCenterZ p m S (n + 1) w c) ≤ (p : ℝ) ^ (-(m : ℤ)) :=
        hle.trans (zpow_le_zpow_right₀ (prime_one_lt_real' p).le (by push_cast; nlinarith))
      rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
        RingHom.mem_ker, map_sub, sub_eq_zero] at hle_m
      have happr : x.appr m = (digitSubsetCenterZ p m S (n + 1) w c).appr m := by
        rw [← PadicInt.val_toZModPow_eq_appr, ← PadicInt.val_toZModPow_eq_appr, hle_m]
      have hc_bd : blockDigit p m (digitSubsetCenterZ p m S (n + 1) w c) 0 = (w 0).1 := by
        change blockDigit p m (digitSubsetIFS p m S (w 0) _) 0 = (w 0).1
        rw [digitSubsetIFS_apply]; exact blockDigit_add_pow_mul_zero p m (w 0).1 _
      apply h0; ext
      rw [val_blockDigit_zero, happr, ← val_blockDigit_zero, hc_bd]

private lemma digitSubsetString_ball_subset_unit {S : Finset (Fin (p ^ m))}
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) (i : ℕ) :
    (digitSubsetString p m S hS_ne hS_lt).ball i ⊆ Metric.closedBall (0 : ℚ_[p]) 1 := by
  let L := digitSubsetString p m S hS_ne hS_lt
  intro z hz; rw [BallFamily.mem_ball_iff] at hz
  have hscale_le : L.scale i ≤ 1 := by
    rw [BallFamily.scale_def]
    exact zpow_le_one_of_nonpos₀ (prime_one_lt_real' p).le
      (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _))
  rw [Metric.mem_closedBall, dist_zero_right]
  have htri := IsUltrametricDist.dist_triangle_max z (L.center i) 0
  rw [dist_zero_right, dist_zero_right] at htri
  exact htri.trans (max_le (hz.trans hscale_le) (PadicInt.norm_le_one _))

/-- `digitSubsetString p m S hS_ne hS_lt` is supported inside
$\overline{B}(0, 1) = \mathbb{Z}_p$. -/
theorem support_digitSubsetString_subset_unitBall (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (digitSubsetString p m S hS_ne hS_lt).support ⊆ Metric.closedBall 0 1 :=
  iUnion_subset (digitSubsetString_ball_subset_unit p m hS_ne hS_lt)

/-- `digitSubsetString p m S hS_ne hS_lt` is a $p$-adic fractal string. -/
theorem isFractalString_digitSubsetString (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (digitSubsetString p m S hS_ne hS_lt).IsFractalString := by
  have hm : 0 < m := pos_of_nonempty_of_card_lt p m hS_ne hS_lt
  refine ⟨fun i j hij ↦ ?_,
    Metric.isBounded_closedBall.subset
      (support_digitSubsetString_subset_unitBall p m S hS_ne hS_lt)⟩
  dsimp only
  rw [Set.disjoint_left]; intro z hzi hzj
  have hz1 : ‖z‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      digitSubsetString_ball_subset_unit p m hS_ne hS_lt i hzi
  let x : ℤ_[p] := ⟨z, hz1⟩
  let ti := digitSubsetIndexEquiv p m S hS_ne hS_lt i
  let tj := digitSubsetIndexEquiv p m S hS_ne hS_lt j
  have hxi := (dist_digitSubsetCenterZ_le_iff p m hm S ti.1 ti.2.1 ti.2.2.1 x).mp hzi
  have hxj := (dist_digitSubsetCenterZ_le_iff p m hm S tj.1 tj.2.1 tj.2.2.1 x).mp hzj
  have hn_eq : ti.1 = tj.1 := by
    rcases lt_trichotomy ti.1 tj.1 with hlt | heq | hgt
    · exact False.elim (ti.2.2.2 (hxi.2 ▸ hxj.1 ⟨ti.1, hlt⟩ ▸ (tj.2.1 ⟨ti.1, hlt⟩).2))
    · exact heq
    · exact False.elim (tj.2.2.2 (hxj.2 ▸ hxi.1 ⟨tj.1, hgt⟩ ▸ (ti.2.1 ⟨tj.1, hgt⟩).2))
  have ht_eq : ti = tj := by
    rcases ti with ⟨ni, wi, ci⟩; rcases tj with ⟨nj, wj, cj⟩
    dsimp at hn_eq; subst hn_eq; congr 1
    exact Prod.ext (funext fun k ↦ Subtype.ext ((hxi.1 k).symm.trans (hxj.1 k)))
      (Subtype.ext (hxi.2.symm.trans hxj.2))
  exact hij ((digitSubsetIndexEquiv p m S hS_ne hS_lt).injective ht_eq)

/-- Pulling back the support of `digitSubsetString p m S hS_ne hS_lt` to $\mathbb{Z}_p$ yields the
set-theoretic complement of `digitSubsetCompact p m S`. -/
theorem preimage_coe_support_digitSubsetString (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    ((↑) : ℤ_[p] → ℚ_[p]) ⁻¹' (digitSubsetString p m S hS_ne hS_lt).support =
      (digitSubsetCompact p m S)ᶜ := by
  classical
  have hm : 0 < m := pos_of_nonempty_of_card_lt p m hS_ne hS_lt
  ext x
  change ((x : ℚ_[p]) ∈ (digitSubsetString p m S hS_ne hS_lt).support) ↔
    ¬ (x ∈ digitSubsetCompact p m S)
  rw [BallFamily.mem_support_iff]
  change (∃ i, (x : ℚ_[p]) ∈ (digitSubsetString p m S hS_ne hS_lt).ball i) ↔
    ¬ (∀ n, blockDigit p m x n ∈ S)
  rw [not_forall]
  refine ⟨fun ⟨i, hxi⟩ ↦ ?_, fun hex ↦ ?_⟩
  · let t := digitSubsetIndexEquiv p m S hS_ne hS_lt i
    exact ⟨t.1, ((dist_digitSubsetCenterZ_le_iff p m hm S t.1 t.2.1 t.2.2.1 x).mp hxi).2 ▸ t.2.2.2⟩
  · let n : ℕ := Nat.find hex
    let w : Fin n → S := fun k ↦
      ⟨blockDigit p m x k.1, by by_contra hnot; exact Nat.find_min hex k.2 hnot⟩
    let c : {c : Fin (p ^ m) // c ∉ S} := ⟨blockDigit p m x n, Nat.find_spec hex⟩
    refine ⟨(digitSubsetIndexEquiv p m S hS_ne hS_lt).symm ⟨n, (w, c)⟩, ?_⟩
    rw [BallFamily.mem_ball_iff]
    change dist (x : ℚ_[p]) (digitSubsetCenterZ p m S
      (digitSubsetIndexEquiv p m S hS_ne hS_lt
        ((digitSubsetIndexEquiv p m S hS_ne hS_lt).symm ⟨n, (w, c)⟩)).1
      (digitSubsetIndexEquiv p m S hS_ne hS_lt
        ((digitSubsetIndexEquiv p m S hS_ne hS_lt).symm ⟨n, (w, c)⟩)).2.1
      (digitSubsetIndexEquiv p m S hS_ne hS_lt
        ((digitSubsetIndexEquiv p m S hS_ne hS_lt).symm ⟨n, (w, c)⟩)).2.2.1 : ℚ_[p]) ≤
      (p : ℝ) ^ (-(((digitSubsetIndexEquiv p m S hS_ne hS_lt
        ((digitSubsetIndexEquiv p m S hS_ne hS_lt).symm ⟨n, (w, c)⟩)).1 + 1) * m : ℕ) : ℤ)
    rw [Equiv.apply_symm_apply]
    exact (dist_digitSubsetCenterZ_le_iff p m hm S n w c x).mpr ⟨fun _ ↦ rfl, rfl⟩

/-- Self-similar decomposition of the pullback support of `digitSubsetString p m S hS_ne hS_lt`
in $\mathbb{Z}_p$ into the first-generation balls $c + p^m \mathbb{Z}_p$ ($c \notin S$) and the
iterated function system images under `digitSubsetIFS p m S` ($s \in S$). -/
theorem preimage_coe_support_digitSubsetString_eq_union (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    ((↑) : ℤ_[p] → ℚ_[p]) ⁻¹' (digitSubsetString p m S hS_ne hS_lt).support =
      (⋃ c : {c : Fin (p ^ m) // c ∉ S},
        Metric.closedBall (c.1.1 : ℤ_[p]) ((p : ℝ) ^ (-(m : ℤ)))) ∪
      (⋃ s : S, digitSubsetIFS p m S s ''
        (((↑) : ℤ_[p] → ℚ_[p]) ⁻¹' (digitSubsetString p m S hS_ne hS_lt).support)) := by
  have hpre :
      (((↑) : ℤ_[p] → ℚ_[p]) ⁻¹' (digitSubsetString p m S hS_ne hS_lt).support : Set ℤ_[p]) =
        (digitSubsetCompact p m S)ᶜ :=
    preimage_coe_support_digitSubsetString p m S hS_ne hS_lt
  rw [preimage_coe_support_digitSubsetString p m S hS_ne hS_lt]
  simp_rw [hpre]
  have hball (c : Fin (p ^ m)) (x : ℤ_[p]) :
      x ∈ Metric.closedBall (c.1 : ℤ_[p]) ((p : ℝ) ^ (-(m : ℤ))) ↔ blockDigit p m x 0 = c := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← PadicInt.appr_eq_iff_norm_sub_le x c.2,
      ← val_blockDigit_zero p m x, Fin.ext_iff]
  ext x
  simp only [Set.mem_compl_iff, mem_digitSubsetCompact_iff, Set.mem_union, Set.mem_iUnion,
    Set.mem_image, hball]
  constructor
  · intro hx
    by_cases h0 : blockDigit p m x 0 ∈ S
    · right
      refine ⟨⟨blockDigit p m x 0, h0⟩, (PadicInt.digitShift (p := p))^[m] x, ?_,
        (eq_blockDigit_zero_add_pow_mul_shift p m x).symm⟩
      intro hy; apply hx; intro n; cases n with
      | zero => exact h0
      | succ k => rw [← blockDigit_iterate_shift p m x k]; exact hy k
    · exact Or.inl ⟨⟨blockDigit p m x 0, h0⟩, rfl⟩
  · rintro (⟨c, hc⟩ | ⟨s, y, hy, rfl⟩) hx
    · exact c.2 (hc ▸ hx 0)
    · refine hy fun k ↦ ?_
      have hxk := hx (k + 1)
      rwa [digitSubsetIFS_apply, blockDigit_add_pow_mul_succ] at hxk

private lemma ballVolume_digitSubsetString_symm (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) (t : DigitSubsetIndex p m S) :
    (digitSubsetString p m S hS_ne hS_lt).ballVolume
      ((digitSubsetIndexEquiv p m S hS_ne hS_lt).symm t) =
      ((p : ℝ) ^ (-(m : ℤ))) ^ (t.1 + 1) := by
  simp only [BallFamily.ballVolume_eq_scale, BallFamily.scale_def, digitSubsetString,
    Equiv.apply_symm_apply]
  rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring

/-- Level-by-level decomposition of any summable series over the ball volumes of
`digitSubsetString p m S hS_ne hS_lt`. -/
theorem tsum_digitSubsetString_of_level {E : Type*} [NormedAddCommGroup E]
    (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) (f : ℝ → E)
    (hsum : Summable (fun i : ℕ ↦ f ((digitSubsetString p m S hS_ne hS_lt).ballVolume i))) :
    (∑' i : ℕ, f ((digitSubsetString p m S hS_ne hS_lt).ballVolume i)) =
      ∑' n : ℕ, (S.card ^ n * (p ^ m - S.card)) •
        f (((p : ℝ) ^ (-(m : ℤ))) ^ (n + 1)) := by
  let e := digitSubsetIndexEquiv p m S hS_ne hS_lt
  rw [← (e.symm).tsum_eq (fun i ↦ f ((digitSubsetString p m S hS_ne hS_lt).ballVolume i))]
  have hsum_idx : Summable (fun t : DigitSubsetIndex p m S ↦
      f ((digitSubsetString p m S hS_ne hS_lt).ballVolume (e.symm t))) :=
    (e.symm).summable_iff.mpr hsum
  have hsum_sigma : Summable (fun t : Σ n : ℕ, (Fin n → S) × {c : Fin (p ^ m) // c ∉ S} ↦
      f ((digitSubsetString p m S hS_ne hS_lt).ballVolume (e.symm t))) := hsum_idx
  rw [hsum_sigma.tsum_sigma']
  · congr 1; ext n
    simp_rw [show ∀ x : (Fin n → S) × {c : Fin (p ^ m) // c ∉ S},
      f ((digitSubsetString p m S hS_ne hS_lt).ballVolume (e.symm ⟨n, x⟩)) =
        f (((p : ℝ) ^ (-(m : ℤ))) ^ (n + 1)) from
      fun x ↦ congrArg f (ballVolume_digitSubsetString_symm p m S hS_ne hS_lt ⟨n, x⟩)]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin, card_compl_subtype p m]
  · intro n; exact (hasSum_fintype _).summable

/-- Exact summability threshold for $\sum_i \mu_p(B_i)^\sigma$ on
`digitSubsetString p m S hS_ne hS_lt`. -/
theorem summable_digitSubsetString_rpow_iff (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) (σ : ℝ) :
    Summable (fun i : ℕ ↦ (digitSubsetString p m S hS_ne hS_lt).ballVolume i ^ σ) ↔
      (S.card : ℝ) * ((p : ℝ) ^ (-(m : ℤ))) ^ σ < 1 := by
  let e := digitSubsetIndexEquiv p m S hS_ne hS_lt
  let r : ℝ := (p : ℝ) ^ (-(m : ℤ))
  have hr0 : 0 < r := zpow_pos (prime_pos_real' p) _
  rw [← (e.symm).summable_iff]
  have hterm :
      (fun t : DigitSubsetIndex p m S ↦
        (digitSubsetString p m S hS_ne hS_lt).ballVolume (e.symm t) ^ σ) =
      fun t ↦ (r ^ σ) ^ (t.1 + 1) := funext fun t ↦ by
    rw [ballVolume_digitSubsetString_symm, ← Real.rpow_natCast r (t.1 + 1),
      ← Real.rpow_mul hr0.le, mul_comm ((t.1 + 1 : ℕ) : ℝ) σ, Real.rpow_mul hr0.le,
      Real.rpow_natCast]
  change Summable (fun t : DigitSubsetIndex p m S ↦
    (digitSubsetString p m S hS_ne hS_lt).ballVolume (e.symm t) ^ σ) ↔ _
  rw [hterm, summable_sigma_of_nonneg (fun _ ↦ pow_nonneg (Real.rpow_nonneg hr0.le _) _)]
  have hfin (n : ℕ) : Summable (fun _ : (Fin n → S) × {c : Fin (p ^ m) // c ∉ S} ↦
      (r ^ σ) ^ (n + 1)) := (hasSum_fintype _).summable
  simp only [hfin, implies_true, true_and, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    card_compl_subtype p m, nsmul_eq_mul]
  let c_pre : ℝ := ((p ^ m - S.card : ℕ) : ℝ) * r ^ σ
  have hc_pos : 0 < c_pre := mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS_lt))
    (Real.rpow_pos_of_pos hr0 σ)
  have hlevel :
      (fun n : ℕ ↦ ((S.card ^ n * (p ^ m - S.card) : ℕ) : ℝ) * (r ^ σ) ^ (n + 1)) =
        fun n : ℕ ↦ c_pre * ((S.card : ℝ) * r ^ σ) ^ n := by
    ext n; dsimp [c_pre]; push_cast; rw [pow_succ', mul_pow]; ring
  rw [hlevel, summable_mul_left_iff hc_pos.ne', summable_geometric_iff_norm_lt_one,
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hr0.le _))]

/-- The support of `digitSubsetString p m S hS_ne hS_lt` has full normalized Haar measure $1$ in
$\mathbb{Z}_p$. -/
theorem toReal_localAddHaar_support_digitSubsetString (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (TauCeti.localAddHaar ℚ_[p] (digitSubsetString p m S hS_ne hS_lt).support).toReal = 1 := by
  have hfs := isFractalString_digitSubsetString p m S hS_ne hS_lt
  rw [hfs.toReal_localAddHaar_support]
  change (∑' i : ℕ, id ((digitSubsetString p m S hS_ne hS_lt).ballVolume i)) = 1
  rw [tsum_digitSubsetString_of_level p m S hS_ne hS_lt id hfs.summable_ballVolume]
  let r : ℝ := (p : ℝ) ^ (-(m : ℤ))
  have hr0 : 0 < r := zpow_pos (prime_pos_real' p) _
  have hpm_r : ((p : ℝ) ^ m) * r = 1 := by
    dsimp [r]; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_pos (prime_pos_real' p) m).ne']
  have hlevel :
      (fun n : ℕ ↦ (S.card ^ n * (p ^ m - S.card)) • id (r ^ (n + 1))) =
        fun n : ℕ ↦ (1 - (S.card : ℝ) * r) * ((S.card : ℝ) * r) ^ n := by
    ext n
    simp only [id_eq, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hS_lt.le, pow_succ',
      mul_pow]
    linear_combination ((S.card : ℝ) ^ n * r ^ n) * hpm_r
  have hq1 : (S.card : ℝ) * r < 1 := by
    have hlt : (S.card : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hS_lt
    exact (mul_lt_mul_of_pos_right hlt hr0).trans_eq hpm_r
  rw [hlevel, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq1,
    mul_inv_cancel₀ (by linarith)]

/-- Exact Minkowski--Bouligand dimension of `digitSubsetString p m S hS_ne hS_lt`:
$D = \frac{\log |S|}{m \log p}$. -/
theorem minkowskiDim_digitSubsetString (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (digitSubsetString p m S hS_ne hS_lt).minkowskiDim =
      Real.log (S.card : ℝ) / ((m : ℝ) * Real.log (p : ℝ)) := by
  have hm : 0 < m := pos_of_nonempty_of_card_lt p m hS_ne hS_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (prime_one_lt_real' p)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hv_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  refine BallFamily.minkowskiDim_eq_of_summable_iff
    (div_nonneg (Real.log_nonneg (by exact_mod_cast hS_ne.card_pos)) (by positivity)) fun σ _ ↦ ?_
  rw [summable_digitSubsetString_rpow_iff]
  have hrpow : ((p : ℝ) ^ (-(m : ℤ))) ^ σ = ((p : ℝ) ^ ((m : ℝ) * σ))⁻¹ := by
    rw [zpow_neg, zpow_natCast, Real.inv_rpow (pow_pos (prime_pos_real' p) m).le,
      ← Real.rpow_natCast, ← Real.rpow_mul (prime_pos_real' p).le]
  rw [hrpow, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (prime_pos_real' p) _), one_mul,
    ← Real.log_lt_log_iff hv_pos (Real.rpow_pos_of_pos (prime_pos_real' p) _),
    Real.log_rpow (prime_pos_real' p), div_lt_iff₀ (by positivity)]
  ring_nf

/-- `digitSubsetString p m S hS_ne hS_lt` is self-similar if and only if $2 \le |S|$. -/
theorem isSelfSimilar_digitSubsetString_iff (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (digitSubsetString p m S hS_ne hS_lt).IsSelfSimilar ↔ 2 ≤ S.card := by
  have hm : 0 < m := pos_of_nonempty_of_card_lt p m hS_ne hS_lt
  refine ⟨fun hss ↦ ?_, fun hcard2 ↦ ?_⟩
  · have hpos := hss.minkowskiDim_pos_and_lt_one.1
    rw [minkowskiDim_digitSubsetString] at hpos
    by_contra! hlt2
    have h1 : S.card = 1 := by have := hS_ne.card_pos; omega
    simp [h1] at hpos
  · refine ⟨isFractalString_digitSubsetString p m S hS_ne hS_lt,
      support_digitSubsetString_subset_unitBall p m S hS_ne hS_lt, ?_⟩
    let eS : Fin S.card ≃ S :=
      (Fin.castOrderIso (Fintype.card_coe S).symm).toEquiv.trans (Fintype.equivFin S).symm
    let r : Fin S.card → ℝ := fun _ ↦ (p : ℝ) ^ (-(m : ℤ))
    let φ : Fin S.card → ℤ_[p] → ℤ_[p] := fun j ↦ digitSubsetIFS p m S (eS j)
    have hsim (j : Fin S.card) : Dynamics.IsContractingSimilarity (r j) (φ j) :=
      isContractingSimilarity_digitSubsetIFS p m hm S (eS j)
    have : Nonempty (Fin S.card) := ⟨⟨0, by omega⟩⟩
    refine ⟨S.card, hcard2, r, φ, hsim, ?_, ?_, ?_, fun σ _ ↦ ?_⟩
    · intro j₁ j₂ hj; rw [Set.disjoint_left]; rintro _ ⟨x₁, rfl⟩ ⟨x₂, heq⟩
      have hbd := congrArg (fun z ↦ blockDigit p m z 0) heq
      simp only [φ, digitSubsetIFS_apply, blockDigit_add_pow_mul_zero] at hbd
      exact hj (eS.injective (Subtype.ext hbd.symm))
    · obtain ⟨c₀, hc₀⟩ := (nonempty_compl_digitBlock p m hS_lt).some
      refine ⟨(c₀.1 : ℤ_[p]), mem_univ _, ?_⟩
      rintro ⟨_, ⟨j, rfl⟩, x, heq⟩
      have hbd := congrArg (fun z ↦ blockDigit p m z 0) heq
      simp only [φ, digitSubsetIFS_apply, blockDigit_add_pow_mul_zero] at hbd
      have hc0_bd : blockDigit p m (c₀.1 : ℤ_[p]) 0 = c₀ := by
        simpa using blockDigit_add_pow_mul_zero p m c₀ 0
      rw [hc0_bd] at hbd
      exact hc₀ (hbd ▸ (eS j).2)
    · ext x
      have hpre := congrArg (fun s : Set ℤ_[p] ↦ x ∈ s)
        (preimage_coe_support_digitSubsetString p m S hS_ne hS_lt)
      change (x ∈ (((↑) : ℤ_[p] → ℚ_[p]) ⁻¹'
          (digitSubsetString p m S hS_ne hS_lt).support)ᶜ) ↔
        x ∈ ((Dynamics.isHyperbolicIFS_of_isContractingSimilarity hsim).attractor : Set ℤ_[p])
      rw [Set.mem_compl_iff, Set.mem_preimage]
      erw [hpre]
      change (¬ ¬ x ∈ digitSubsetCompact p m S) ↔ _
      rw [not_not]
      have hunion :
          (⋃ j : Fin S.card, φ j '' digitSubsetCompact p m S) = digitSubsetCompact p m S := by
        rw [show (⋃ j : Fin S.card, φ j '' digitSubsetCompact p m S) =
          ⋃ s : S, digitSubsetIFS p m S s '' digitSubsetCompact p m S from
            eS.surjective.iUnion_comp (fun s : S ↦
              digitSubsetIFS p m S s '' digitSubsetCompact p m S)]
        exact iUnion_image_digitSubsetIFS p m S
      let B : TopologicalSpace.NonemptyCompacts ℤ_[p] :=
        ⟨⟨digitSubsetCompact p m S, (isClosed_digitSubsetCompact p m S).isCompact⟩,
          nonempty_digitSubsetCompact p m hm hS_ne⟩
      have hattr := Dynamics.eq_attractor_of_iUnion_image_eq
        (Dynamics.isHyperbolicIFS_of_isContractingSimilarity hsim) hunion (B := B)
      rw [← hattr]
      rfl
    · rw [summable_digitSubsetString_rpow_iff]; simp [r]

end DigitSubsetString

/-! ### Closed-Form Zeta Expression and Diagonal Dimension-$1/2$ String -/

/-- Closed-form meromorphic geometric zeta function
$\zeta_{p,m,v}(s) = \frac{p^m - v}{p^{ms} - v}$ of an $m$-digit subset $p$-adic fractal string with
$|S| = v$. -/
noncomputable def digitSubsetZeta (p m v : ℕ) (s : ℂ) : ℂ :=
  ((p ^ m : ℂ) - (v : ℂ)) / ((p : ℂ) ^ ((m : ℂ) * s) - (v : ℂ))

theorem digitSubsetZeta_def (p m v : ℕ) (s : ℂ) :
    digitSubsetZeta p m v s =
      ((p ^ m : ℂ) - (v : ℂ)) / ((p : ℂ) ^ ((m : ℂ) * s) - (v : ℂ)) := rfl

section DiagonalHalfString

/-- The diagonal two-digit block subset
$\{a + a p \mid a \in \mathrm{Fin}\,p\} \subseteq \mathrm{Fin}(p^2)$ of cardinality $p$. -/
def diagonalDigitSet (p : ℕ) : Finset (Fin (p ^ 2)) :=
  Finset.univ.map
    { toFun := fun a : Fin p ↦ ⟨a.1 + a.1 * p, by nlinarith [a.2]⟩
      inj' := fun a b hab ↦ Fin.ext (by
        have hval : a.1 + a.1 * p = b.1 + b.1 * p := congrArg Fin.val hab
        nlinarith) }

@[simp, grind =] theorem mem_diagonalDigitSet_iff {p : ℕ} {c : Fin (p ^ 2)} :
    c ∈ diagonalDigitSet p ↔ ∃ a : Fin p, (c : ℕ) = (a : ℕ) + (a : ℕ) * p := by
  simp only [diagonalDigitSet, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩

/-- For every $p \in \mathbb{N}$, `diagonalDigitSet p` has cardinality $p$. -/
@[simp, grind =] theorem card_diagonalDigitSet (p : ℕ) : (diagonalDigitSet p).card = p := by
  simp [diagonalDigitSet]

/-- For every prime $p$, `diagonalDigitSet p` is nonempty. -/
theorem nonempty_diagonalDigitSet (p : ℕ) [hp : Fact p.Prime] :
    (diagonalDigitSet p).Nonempty :=
  Finset.card_pos.mp (by rw [card_diagonalDigitSet]; exact hp.out.pos)

/-- For every prime $p$, `diagonalDigitSet p` is a proper subset of $\mathrm{Fin}(p^2)$. -/
theorem card_diagonalDigitSet_lt (p : ℕ) [hp : Fact p.Prime] :
    (diagonalDigitSet p).card < p ^ 2 := by
  rw [card_diagonalDigitSet, sq]
  exact lt_mul_of_one_lt_right hp.out.pos hp.out.one_lt

/-- The self-similar diagonal $p$-adic fractal string $\mathcal{L}_p$ of Minkowski--Bouligand
dimension $1 / 2$ associated with `diagonalDigitSet p`. -/
noncomputable def diagonalHalfString (p : ℕ) [Fact p.Prime] : BallFamily p :=
  digitSubsetString p 2 (diagonalDigitSet p)
    (nonempty_diagonalDigitSet p) (card_diagonalDigitSet_lt p)

theorem diagonalHalfString_def (p : ℕ) [Fact p.Prime] :
    diagonalHalfString p = digitSubsetString p 2 (diagonalDigitSet p)
      (nonempty_diagonalDigitSet p) (card_diagonalDigitSet_lt p) := rfl

/-- Using the omitted digit blocks `(diagonalDigitSet 3)ᶜ` as the iterated function system
alphabet in $\mathbb{Z}_3$ yields a compact attractor whose upper box-counting dimension is
$\frac{\log 6}{2 \log 3} \ne \frac{1}{2}$. -/
theorem upperBoxDim_digitSubsetCompact_compl_diagonalDigitSet_three_ne :
    Metric.upperBoxDim (digitSubsetCompact 3 2 (diagonalDigitSet 3)ᶜ) ≠
      ENNReal.ofReal (1 / 2) := by
  have hcard : ((diagonalDigitSet 3)ᶜ : Finset (Fin (3 ^ 2))).card = 6 := by
    rw [Finset.card_compl, Fintype.card_fin, card_diagonalDigitSet]; norm_num
  have hne : ((diagonalDigitSet 3)ᶜ : Finset (Fin (3 ^ 2))).Nonempty :=
    Finset.card_pos.mp (by omega)
  rw [upperBoxDim_digitSubsetCompact 3 2 (by decide) (diagonalDigitSet 3)ᶜ hne, hcard]
  intro heq
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog6_nn : 0 ≤ Real.log ((6 : ℕ) : ℝ) / ((2 : ℝ) * Real.log (3 : ℝ)) :=
    div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  have hreal : Real.log (6 : ℝ) / ((2 : ℝ) * Real.log (3 : ℝ)) = 1 / 2 := by
    simpa using (ENNReal.ofReal_eq_ofReal_iff hlog6_nn (by positivity)).mp heq
  have hlog_eq : Real.log (6 : ℝ) = Real.log (3 : ℝ) := by
    rw [div_eq_iff (by positivity : (2 : ℝ) * Real.log (3 : ℝ) ≠ 0)] at hreal; linarith
  have h63 : (6 : ℝ) = (3 : ℝ) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 6), hlog_eq,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num at h63

/-- Applying the omitted-block contractions `digitSubsetIFS 3 2 (diagonalDigitSet 3)ᶜ` to the
support of `diagonalHalfString 3` in $\mathbb{Z}_3$ does not reproduce that support (for instance,
$13 = 4 + 9 \cdot 1 \in \mathbb{Z}_3$ lies in the support via retained zeroth block $4$ and omitted
first block $1$, so it is outside every omitted-block branch image). -/
theorem iUnion_image_compl_diagonalDigitSet_three_support_ne :
    (⋃ c : ((diagonalDigitSet 3)ᶜ : Finset (Fin (3 ^ 2))),
      digitSubsetIFS 3 2 (diagonalDigitSet 3)ᶜ c ''
        (((↑) : ℤ_[3] → ℚ_[3]) ⁻¹' (diagonalHalfString 3).support)) ≠
    ((↑) : ℤ_[3] → ℚ_[3]) ⁻¹' (diagonalHalfString 3).support := by
  intro heq
  have hpre :
      (((↑) : ℤ_[3] → ℚ_[3]) ⁻¹' (diagonalHalfString 3).support : Set ℤ_[3]) =
        (digitSubsetCompact 3 2 (diagonalDigitSet 3))ᶜ :=
    preimage_coe_support_digitSubsetString 3 2 _ _ _
  let s₄ : Fin (3 ^ 2) := ⟨4, by decide⟩
  let c₁ : Fin (3 ^ 2) := ⟨1, by decide⟩
  let x : ℤ_[3] := (s₄.1 : ℤ_[3]) + ((3 : ℕ) : ℤ_[3]) ^ 2 * ((c₁.1 : ℤ_[3]) + 0)
  have hx0 : blockDigit 3 2 x 0 = s₄ := blockDigit_add_pow_mul_zero 3 2 s₄ _
  have hx1 : blockDigit 3 2 x 1 = c₁ :=
    (blockDigit_add_pow_mul_succ 3 2 s₄ _ 0).trans
      (by simpa using blockDigit_add_pow_mul_zero 3 2 c₁ 0)
  have hs₄ : s₄ ∈ diagonalDigitSet 3 := mem_diagonalDigitSet_iff.mpr ⟨⟨1, by decide⟩, by decide⟩
  have hc₁ : c₁ ∉ diagonalDigitSet 3 := by
    rw [mem_diagonalDigitSet_iff]; rintro ⟨⟨a, ha⟩, h⟩; dsimp [c₁] at h; omega
  have hx_mem : x ∈ (digitSubsetCompact 3 2 (diagonalDigitSet 3))ᶜ := fun hall ↦ hc₁ (hx1 ▸ hall 1)
  obtain ⟨c, y, -, hyx⟩ := Set.mem_iUnion.mp ((heq.trans hpre).symm ▸ hx_mem)
  have hbd := congrArg (fun z ↦ blockDigit 3 2 z 0) hyx
  rw [digitSubsetIFS_apply, blockDigit_add_pow_mul_zero, hx0] at hbd
  exact (Finset.mem_compl.mp c.2) (hbd ▸ hs₄)

end DiagonalHalfString

/-! ### Even-Digit $p$-Adic Cantor Sets and $p$-Adic Cantor Strings -/

/-- The even-digit block subset $\{c \in \mathrm{Fin}(p^1) \mid c \equiv 0 \pmod 2\}$ defining the
$p$-adic Cantor set $\mathcal{C}_p$ and $p$-adic Cantor string $\mathcal{CS}_p$. -/
def cantorDigitSet (p : ℕ) : Finset (Fin (p ^ 1)) :=
  Finset.univ.filter fun c : Fin (p ^ 1) ↦ Even (c : ℕ)

theorem cantorDigitSet_def (p : ℕ) :
    cantorDigitSet p = Finset.univ.filter fun c : Fin (p ^ 1) ↦ Even (c : ℕ) := rfl

@[simp, grind =] theorem mem_cantorDigitSet_iff {p : ℕ} {c : Fin (p ^ 1)} :
    c ∈ cantorDigitSet p ↔ Even (c : ℕ) := by
  simp [cantorDigitSet_def]

/-- For $p = 2$, `cantorDigitSet 2` has cardinality $1$ (containing only $0$). -/
theorem card_cantorDigitSet_two : (cantorDigitSet 2).card = 1 := by
  decide

section PadicCantor

variable (p : ℕ) [hp : Fact p.Prime]

/-- Zero lies in `cantorDigitSet p` for every prime $p$. -/
theorem zero_mem_cantorDigitSet :
    (⟨0, by simp [hp.out.pos]⟩ : Fin (p ^ 1)) ∈ cantorDigitSet p := by
  simp

/-- `cantorDigitSet p` is nonempty for every prime $p$. -/
theorem nonempty_cantorDigitSet : (cantorDigitSet p).Nonempty :=
  ⟨⟨0, by simp [hp.out.pos]⟩, zero_mem_cantorDigitSet p⟩

/-- The digit $1$ does not belong to `cantorDigitSet p` for any prime $p$. -/
theorem one_not_mem_cantorDigitSet :
    (⟨1, by simpa using hp.out.one_lt⟩ : Fin (p ^ 1)) ∉ cantorDigitSet p := by
  simp

/-- `cantorDigitSet p` is a proper subset of $\mathrm{Fin}(p^1)$ for every prime $p$. -/
theorem card_cantorDigitSet_lt : (cantorDigitSet p).card < p ^ 1 := by
  calc (cantorDigitSet p).card
      < (Finset.univ : Finset (Fin (p ^ 1))).card := by
        refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩)
        have hmem : (⟨1, by simpa using hp.out.one_lt⟩ : Fin (p ^ 1)) ∈ cantorDigitSet p := by
          rw [h]; exact Finset.mem_univ _
        exact one_not_mem_cantorDigitSet p hmem
    _ = p ^ 1 := Finset.card_fin (p ^ 1)

private lemma odd_prime_eq_two_mul_add_one (hp2 : 2 < p) :
    ∃ k : ℕ, p = 2 * k + 1 := by
  have hodd : p % 2 = 1 := by
    have hndvd : ¬ 2 ∣ p := by
      intro hdvd
      rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | h2 <;> omega
    omega
  exact ⟨p / 2, by omega⟩

/-- For any odd prime $p > 2$, `cantorDigitSet p` has cardinality $(p + 1) / 2$. -/
theorem card_cantorDigitSet_of_two_lt (hp2 : 2 < p) :
    (cantorDigitSet p).card = (p + 1) / 2 := by
  obtain ⟨k, hk⟩ := odd_prime_eq_two_mul_add_one p hp2
  have hbij : (cantorDigitSet p).card = (Finset.range (k + 1)).card := by
    refine Finset.card_bij (fun c _ ↦ (c : ℕ) / 2) ?_ ?_ ?_
    · intro c hc
      rw [mem_cantorDigitSet_iff] at hc
      rw [Finset.mem_range]
      have hlt : (c : ℕ) < 2 * k + 1 := by simpa [hk] using c.2
      omega
    · intro c₁ hc₁ c₂ hc₂ heq
      rw [mem_cantorDigitSet_iff] at hc₁ hc₂
      rcases hc₁ with ⟨t₁, ht₁⟩; rcases hc₂ with ⟨t₂, ht₂⟩
      apply Fin.ext; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have hlt : 2 * j < p ^ 1 := by rw [pow_one]; omega
      refine ⟨⟨2 * j, hlt⟩, ?_, ?_⟩
      · rw [mem_cantorDigitSet_iff]; exact ⟨j, by dsimp; ring⟩
      · exact Nat.mul_div_right j two_pos
  rw [hbij, Finset.card_range]; omega

/-- The $p$-adic Cantor string $\mathcal{CS}_p$ in $\mathbb{Z}_p$. -/
noncomputable def cantorString : BallFamily p :=
  digitSubsetString p 1 (cantorDigitSet p) (nonempty_cantorDigitSet p) (card_cantorDigitSet_lt p)

theorem cantorString_def :
    cantorString p = digitSubsetString p 1 (cantorDigitSet p)
      (nonempty_cantorDigitSet p) (card_cantorDigitSet_lt p) := rfl

/-- The $p$-adic Cantor set $\mathcal{C}_p \subseteq \mathbb{Z}_p$ consisting of all $p$-adic
integers whose canonical base-$p$ digits (`blockDigit p 1 x n`) are all even. -/
def padicCantorSet : Set ℤ_[p] :=
  digitSubsetCompact p 1 (cantorDigitSet p)

theorem padicCantorSet_def :
    padicCantorSet p = digitSubsetCompact p 1 (cantorDigitSet p) := rfl

@[simp, grind =] theorem mem_padicCantorSet_iff {x : ℤ_[p]} :
    x ∈ padicCantorSet p ↔ ∀ n : ℕ, blockDigit p 1 x n ∈ cantorDigitSet p := Iff.rfl

/-- Characterization of `padicCantorSet p` directly via canonical `appr` quotients: every base-$p$
digit $(x.\mathrm{appr}(n + 1) - x.\mathrm{appr}(n)) / p^n$ is even. -/
theorem mem_padicCantorSet_iff_even_digit {x : ℤ_[p]} :
    x ∈ padicCantorSet p ↔
      ∀ n : ℕ, Even ((x.appr (n + 1) - x.appr n) / p ^ n) := by
  rw [padicCantorSet_def, mem_digitSubsetCompact_iff]
  refine forall_congr' fun n ↦ ?_
  rw [mem_cantorDigitSet_iff, val_blockDigit]
  simp [mul_one]

/-- The $p$-adic Cantor set $\mathcal{C}_p$ is the pullback complement of $\mathcal{CS}_p$ in
$\mathbb{Z}_p$. -/
theorem preimage_coe_support_cantorString :
    ((↑) : ℤ_[p] → ℚ_[p]) ⁻¹' (cantorString p).support = (padicCantorSet p)ᶜ :=
  preimage_coe_support_digitSubsetString p 1 (cantorDigitSet p)
    (nonempty_cantorDigitSet p) (card_cantorDigitSet_lt p)

/-- For every prime $p$, the $p$-adic Cantor set $\mathcal{C}_p$ is the Hutchinson attractor of the
even-digit iterated function system on $\mathbb{Z}_p$. -/
theorem attractor_padicCantorSet :
    have : Nonempty (cantorDigitSet p) := (nonempty_cantorDigitSet p).to_subtype
    ((Dynamics.isHyperbolicIFS_of_isContractingSimilarity
        (isContractingSimilarity_digitSubsetIFS p 1 Nat.one_pos
          (cantorDigitSet p))).attractor : Set ℤ_[p]) =
      padicCantorSet p :=
  attractor_digitSubsetIFS p 1 Nat.one_pos (cantorDigitSet p) (nonempty_cantorDigitSet p)

end PadicCantor

end Papers.arxiv_2012_11535
