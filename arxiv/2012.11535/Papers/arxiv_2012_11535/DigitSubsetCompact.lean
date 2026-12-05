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

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Papers.arxiv_2012_11535.ComplexDimensions

import TauCeti.NumberTheory.Padics.RingHoms

/-!
# $m$-Digit Subset Iterated Function Systems and Compact Attractors in $\mathbb{Z}_p$

This module constructs the canonical base-$p^m$ block digits `blockDigit`, the $m$-digit subset
iterated function system `digitSubsetIFS`, and its compact attractor `digitSubsetCompact` inside
$\mathbb{Z}_p$. It proves that `digitSubsetCompact p m S` is the unique Hutchinson attractor of
`digitSubsetIFS p m S`, establishes that its upper and lower box-counting dimensions both equal
$\frac{\log |S|}{m \log p}$, and deduces as the full-alphabet case $m = 1$, $S = \mathrm{Fin}(p)$
that the ring of $p$-adic integers $\mathbb{Z}_p$ has upper and lower box-counting dimension $1$.

## Main declarations

* `Papers.arxiv_2012_11535.blockDigit`, `Papers.arxiv_2012_11535.digitSubsetIFS`,
  `Papers.arxiv_2012_11535.digitSubsetCompact`,
  `Papers.arxiv_2012_11535.mem_digitSubsetCompact_iff_appr`: base-$p^m$ block digits and
  Cantor-type subsets of $\mathbb{Z}_p$.
* `Papers.arxiv_2012_11535.isContractingSimilarity_digitSubsetIFS`,
  `Papers.arxiv_2012_11535.attractor_digitSubsetIFS`: contracting similarity ratios $p^{-m}$ and
  exact Hutchinson attractor identification.
* `Papers.arxiv_2012_11535.upperBoxDim_digitSubsetCompact`,
  `Papers.arxiv_2012_11535.lowerBoxDim_digitSubsetCompact`: exact upper and lower box-counting
  dimensions $\frac{\log |S|}{m \log p}$ in $\mathbb{Z}_p$.
* `Papers.arxiv_2012_11535.univ_padicInt_eq_digitSubsetCompact`,
  `Papers.arxiv_2012_11535.upperBoxDim_padicInt_univ`,
  `Papers.arxiv_2012_11535.lowerBoxDim_padicInt_univ`: metric box-counting dimension $1$ of
  $\mathbb{Z}_p$.

## Source correspondence

* `arXiv:2012.11535v1`, Section 3 (, , lines 436--445) and
  Section 4.1--Section 4.2 (digit-block contractions and compact Cantor-type attractors on
  $\mathbb{Z}_p$).

## Formalization Notes

* In `arXiv:2012.11535v1`, Section 3, pp. 5--6 (lines 298, 403, and 461), the similarity
  contraction mappings forming the iterated function system are written with indices $\notin S$;
  as in Section 4, Lemma 4.6 (line 703), the iterated function system branches that fix the
  compact Cantor-type complement correspond to the retained digit blocks $\in S$, while the
  omitted blocks $\notin S$ generate the first-generation balls of the fractal string.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_11535

section DigitSubsetCompact

variable (p m : ℕ) [hp : Fact p.Prime]

private lemma blockDigit_lt_aux (x : ℤ_[p]) (n : ℕ) :
    (x.appr ((n + 1) * m) - x.appr (n * m)) / p ^ (n * m) < p ^ m := by
  have hdvd :=
    PadicInt.dvd_appr_sub_appr x (n * m) ((n + 1) * m) (Nat.mul_le_mul_right m (Nat.le_succ n))
  refine Nat.lt_of_mul_lt_mul_right (a := p ^ (n * m)) ?_
  calc ((x.appr ((n + 1) * m) - x.appr (n * m)) / p ^ (n * m)) * p ^ (n * m)
      = x.appr ((n + 1) * m) - x.appr (n * m) := Nat.div_mul_cancel hdvd
    _ ≤ x.appr ((n + 1) * m) := Nat.sub_le _ _
    _ < p ^ ((n + 1) * m) := x.appr_lt _
    _ = p ^ m * p ^ (n * m) := by rw [add_mul, one_mul, pow_add, mul_comm]

/-- Canonical base-$p^m$ block digits of any $x \in \mathbb{Z}_p$ are strictly less than $p^m$. -/
theorem blockDigit_lt (x : ℤ_[p]) (n : ℕ) :
    (x.appr ((n + 1) * m) - x.appr (n * m)) / p ^ (n * m) < p ^ m :=
  blockDigit_lt_aux p m x n

/-- The $n$-th canonical base-$p^m$ block digit
$(s_{(n+1)m}(x) - s_{nm}(x)) / p^{nm} \in \mathrm{Fin}(p^m)$ of $x \in \mathbb{Z}_p$. -/
noncomputable def blockDigit (x : ℤ_[p]) (n : ℕ) : Fin (p ^ m) :=
  ⟨(x.appr ((n + 1) * m) - x.appr (n * m)) / p ^ (n * m), blockDigit_lt p m x n⟩

theorem blockDigit_def (x : ℤ_[p]) (n : ℕ) :
    blockDigit p m x n =
      ⟨(x.appr ((n + 1) * m) - x.appr (n * m)) / p ^ (n * m), blockDigit_lt p m x n⟩ := rfl

@[simp, grind =] theorem val_blockDigit (x : ℤ_[p]) (n : ℕ) :
    (blockDigit p m x n : ℕ) = (x.appr ((n + 1) * m) - x.appr (n * m)) / p ^ (n * m) := rfl

/-- The zeroth canonical base-$p^m$ block digit of $x \in \mathbb{Z}_p$ equals
$x.\mathrm{appr}(m)$. -/
theorem val_blockDigit_zero (x : ℤ_[p]) : (blockDigit p m x 0 : ℕ) = x.appr m := by
  simp [blockDigit_def]

private lemma appr_add_pow_mul (c : Fin (p ^ m)) (y : ℤ_[p]) (k : ℕ) :
    ((c.1 : ℤ_[p]) + (p : ℤ_[p]) ^ m * y).appr ((k + 1) * m) = c.1 + p ^ m * y.appr (k * m) := by
  have hA_lt : c.1 + p ^ m * y.appr (k * m) < p ^ ((k + 1) * m) := calc
    c.1 + p ^ m * y.appr (k * m) < p ^ m + p ^ m * y.appr (k * m) := Nat.add_lt_add_right c.2 _
    _ = p ^ m * (y.appr (k * m) + 1) := by ring
    _ ≤ p ^ m * p ^ (k * m) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (y.appr_lt (k * m)))
    _ = p ^ ((k + 1) * m) := by rw [add_comm k 1, add_mul, one_mul, pow_add]
  rw [PadicInt.appr_eq_iff_norm_sub_le _ hA_lt]
  have hdiff : ((c.1 : ℤ_[p]) + (p : ℤ_[p]) ^ m * y) -
      ((c.1 + p ^ m * y.appr (k * m) : ℕ) : ℤ_[p]) =
      (p : ℤ_[p]) ^ m * (y - (y.appr (k * m) : ℤ_[p])) := by push_cast; ring
  rw [hdiff, norm_mul, norm_pow, PadicInt.norm_p, inv_pow,
    show ((p : ℝ) ^ m)⁻¹ = (p : ℝ) ^ (-(m : ℤ)) by rw [zpow_neg, zpow_natCast]]
  refine (mul_le_mul_of_nonneg_left (PadicInt.norm_sub_appr_le y (k * m))
    (by positivity)).trans_eq ?_
  rw [← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]; congr 1; push_cast; ring

/-- The zeroth base-$p^m$ block digit of $c + p^m y$ equals $c$. -/
theorem blockDigit_add_pow_mul_zero (c : Fin (p ^ m)) (y : ℤ_[p]) :
    blockDigit p m ((c.1 : ℤ_[p]) + (p : ℤ_[p]) ^ m * y) 0 = c := by
  ext
  have h := appr_add_pow_mul p m c y 0
  rw [zero_mul, PadicInt.appr_zero_right, mul_zero, add_zero] at h
  rw [val_blockDigit_zero]; simpa using h

/-- Higher base-$p^m$ block digits of $c + p^m y$ shift those of $y$. -/
theorem blockDigit_add_pow_mul_succ (c : Fin (p ^ m)) (y : ℤ_[p]) (n : ℕ) :
    blockDigit p m ((c.1 : ℤ_[p]) + (p : ℤ_[p]) ^ m * y) (n + 1) = blockDigit p m y n := by
  ext
  rw [val_blockDigit, val_blockDigit, appr_add_pow_mul p m c y (n + 1),
    appr_add_pow_mul p m c y n, Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib,
    show (n + 1) * m = m + n * m by ring, pow_add,
    Nat.mul_div_mul_left _ _ (pow_pos hp.out.pos m)]

/-- Decomposition $x = b_0(x) + p^m \sigma^m(x)$ in base $p^m$. -/
theorem eq_blockDigit_zero_add_pow_mul_shift (x : ℤ_[p]) :
    x = ((blockDigit p m x 0).1 : ℤ_[p]) +
      (p : ℤ_[p]) ^ m * (PadicInt.digitShift (p := p))^[m] x := by
  simpa using PadicInt.eq_appr_add_pow_mul_iterate_digitShift x m

/-- Action of the $m$-fold digit shift on canonical base-$p^m$ block digits. -/
theorem blockDigit_iterate_shift (x : ℤ_[p]) (n : ℕ) :
    blockDigit p m ((PadicInt.digitShift (p := p))^[m] x) n = blockDigit p m x (n + 1) := by
  have hx := eq_blockDigit_zero_add_pow_mul_shift p m x
  conv_rhs => rw [hx]
  exact (blockDigit_add_pow_mul_succ p m (blockDigit p m x 0) _ n).symm

/-- The $m$-digit subset iterated function system on $\mathbb{Z}_p$ associated with
$S \subseteq \mathrm{Fin}(p^m)$, with branches $\varphi_s(x) = s + p^m x$ ($s \in S$). -/
noncomputable def digitSubsetIFS (S : Finset (Fin (p ^ m))) (s : S) (x : ℤ_[p]) : ℤ_[p] :=
  (s.1.1 : ℤ_[p]) + (p : ℤ_[p]) ^ m * x

theorem digitSubsetIFS_def (S : Finset (Fin (p ^ m))) (s : S) (x : ℤ_[p]) :
    digitSubsetIFS p m S s x = (s.1.1 : ℤ_[p]) + (p : ℤ_[p]) ^ m * x := rfl

@[simp, grind =] theorem digitSubsetIFS_apply (S : Finset (Fin (p ^ m))) (s : S) (x : ℤ_[p]) :
    digitSubsetIFS p m S s x = (s.1.1 : ℤ_[p]) + (p : ℤ_[p]) ^ m * x := rfl

/-- The compact subset of $\mathbb{Z}_p$ consisting of all $p$-adic integers whose base-$p^m$
block digits `(x.appr ((n + 1) * m) - x.appr (n * m)) / p ^ (n * m)` all belong to $S$. -/
def digitSubsetCompact (S : Finset (Fin (p ^ m))) : Set ℤ_[p] :=
  {x : ℤ_[p] | ∀ n : ℕ, blockDigit p m x n ∈ S}

theorem digitSubsetCompact_def (S : Finset (Fin (p ^ m))) :
    digitSubsetCompact p m S = {x : ℤ_[p] | ∀ n : ℕ, blockDigit p m x n ∈ S} := rfl

@[simp, grind =] theorem mem_digitSubsetCompact_iff {S : Finset (Fin (p ^ m))} {x : ℤ_[p]} :
    x ∈ digitSubsetCompact p m S ↔ ∀ n : ℕ, blockDigit p m x n ∈ S := Iff.rfl

@[simp, grind =] theorem digitSubsetCompact_univ :
    digitSubsetCompact p m Finset.univ = (Set.univ : Set ℤ_[p]) := by
  ext x; simp

/-- Characterization of `digitSubsetCompact` directly via canonical `appr` quotients. -/
theorem mem_digitSubsetCompact_iff_appr {S : Finset (Fin (p ^ m))} {x : ℤ_[p]} :
    x ∈ digitSubsetCompact p m S ↔
      ∀ n : ℕ, ∃ s ∈ S, (s : ℕ) = (x.appr ((n + 1) * m) - x.appr (n * m)) / p ^ (n * m) := by
  simp only [mem_digitSubsetCompact_iff]
  refine forall_congr' fun n ↦ ⟨fun h ↦ ⟨blockDigit p m x n, h, rfl⟩, ?_⟩
  rintro ⟨s, hs, heq⟩; rwa [← (Fin.ext heq : s = blockDigit p m x n)]

/-- For $m > 0$, each branch of `digitSubsetIFS p m S` is a contracting similarity on $\mathbb{Z}_p$
with contraction ratio $p^{-m}$. -/
theorem isContractingSimilarity_digitSubsetIFS (hm : 0 < m) (S : Finset (Fin (p ^ m))) (s : S) :
    Dynamics.IsContractingSimilarity ((p : ℝ) ^ (-(m : ℤ))) (digitSubsetIFS p m S s) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  refine ⟨zpow_pos (zero_lt_one.trans hp1) _, zpow_lt_one_of_neg₀ hp1 (by omega), fun x y ↦ ?_⟩
  rw [digitSubsetIFS_apply, digitSubsetIFS_apply, dist_eq_norm, add_sub_add_left_eq_sub,
    ← mul_sub, norm_mul, norm_pow, PadicInt.norm_p, inv_pow, zpow_neg, zpow_natCast, dist_eq_norm]

/-- `digitSubsetCompact p m S` is closed in $\mathbb{Z}_p$. -/
theorem isClosed_digitSubsetCompact (S : Finset (Fin (p ^ m))) :
    IsClosed (digitSubsetCompact p m S) := by
  rw [show digitSubsetCompact p m S =
    ⋂ n : ℕ, (fun x : ℤ_[p] ↦ blockDigit p m x n) ⁻¹' (S : Set (Fin (p ^ m))) from by ext x; simp]
  refine isClosed_iInter fun n ↦ IsClosed.preimage ?_ S.finite_toSet.isClosed
  let f : ℤ_[p] → Fin (p ^ m) := fun x ↦ blockDigit p m x n
  let g : ℕ × ℕ → ℕ := fun ab ↦ (ab.1 - ab.2) / p ^ (n * m)
  have hval : Continuous (fun x : ℤ_[p] ↦ (f x : ℕ)) :=
    continuous_of_discreteTopology (f := g).comp
      ((PadicInt.continuous_appr ((n + 1) * m)).prodMk (PadicInt.continuous_appr (n * m)))
  rw [continuous_iff_continuousAt]
  intro x
  have hpre : {y : ℤ_[p] | f y = f x} ∈ 𝓝 x := by
    have hpre_eq : {y : ℤ_[p] | f y = f x} = (fun y ↦ (f y : ℕ)) ⁻¹' {(f x : ℕ)} := by
      ext y; simp [Fin.ext_iff]
    rw [hpre_eq]
    exact (isOpen_discrete _).preimage hval |>.mem_nhds rfl
  exact ContinuousAt.congr (f := fun _ ↦ f x) continuousAt_const
    (Filter.eventually_of_mem hpre fun _ hy ↦ hy.symm)

/-- `digitSubsetCompact p m S` is nonempty whenever $m > 0$ and $S$ is nonempty. -/
theorem nonempty_digitSubsetCompact (hm : 0 < m) {S : Finset (Fin (p ^ m))}
    (hS_ne : S.Nonempty) : (digitSubsetCompact p m S).Nonempty := by
  let s₀ : S := ⟨hS_ne.choose, hS_ne.choose_spec⟩
  have hcon := (isContractingSimilarity_digitSubsetIFS p m hm S s₀).contractingWith
  let x₀ : ℤ_[p] := ContractingWith.fixedPoint (digitSubsetIFS p m S s₀) hcon
  have hfix : digitSubsetIFS p m S s₀ x₀ = x₀ := ContractingWith.fixedPoint_isFixedPt hcon
  refine ⟨x₀, fun n ↦ ?_⟩
  have hbd : ∀ k : ℕ, blockDigit p m x₀ k = s₀.1 := by
    intro k; induction k with
    | zero => rw [← hfix, digitSubsetIFS_apply]; exact blockDigit_add_pow_mul_zero p m s₀.1 x₀
    | succ k ih =>
      rw [← hfix, digitSubsetIFS_apply, blockDigit_add_pow_mul_succ p m s₀.1 x₀ k, ih]
  rw [hbd n]; exact s₀.2

/-- Self-similarity equation for `digitSubsetCompact p m S` under `digitSubsetIFS p m S`. -/
theorem iUnion_image_digitSubsetIFS (S : Finset (Fin (p ^ m))) :
    (⋃ s : S, digitSubsetIFS p m S s '' digitSubsetCompact p m S) = digitSubsetCompact p m S := by
  ext x; simp only [Set.mem_iUnion, Set.mem_image, mem_digitSubsetCompact_iff]
  constructor
  · rintro ⟨s, y, hy, rfl⟩ n; cases n with
    | zero => rw [digitSubsetIFS_apply, blockDigit_add_pow_mul_zero]; exact s.2
    | succ n => rw [digitSubsetIFS_apply, blockDigit_add_pow_mul_succ]; exact hy n
  · intro hx
    refine ⟨⟨blockDigit p m x 0, hx 0⟩, (PadicInt.digitShift (p := p))^[m] x, fun n ↦ ?_,
      (eq_blockDigit_zero_add_pow_mul_shift p m x).symm⟩
    rw [blockDigit_iterate_shift]; exact hx (n + 1)

/-- The Hutchinson attractor of `digitSubsetIFS p m S` equals `digitSubsetCompact p m S`. -/
theorem attractor_digitSubsetIFS (hm : 0 < m) (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty) :
    have : Nonempty S := hS_ne.to_subtype
    ((Dynamics.isHyperbolicIFS_of_isContractingSimilarity
        (isContractingSimilarity_digitSubsetIFS p m hm S)).attractor : Set ℤ_[p]) =
      digitSubsetCompact p m S := by
  let _ : Nonempty S := hS_ne.to_subtype
  let B : TopologicalSpace.NonemptyCompacts ℤ_[p] :=
    ⟨⟨digitSubsetCompact p m S, (isClosed_digitSubsetCompact p m S).isCompact⟩,
      nonempty_digitSubsetCompact p m hm hS_ne⟩
  have heq := Dynamics.eq_attractor_of_iUnion_image_eq
    (Dynamics.isHyperbolicIFS_of_isContractingSimilarity
      (isContractingSimilarity_digitSubsetIFS p m hm S))
    (iUnion_image_digitSubsetIFS p m S) (B := B)
  exact congrArg SetLike.coe heq.symm

private noncomputable def digitSubsetWordPt (S : Finset (Fin (p ^ m))) (x₀ : ℤ_[p]) :
    (n : ℕ) → (Fin n → S) → ℤ_[p]
  | 0, _ => x₀
  | n + 1, w => digitSubsetIFS p m S (w 0) (digitSubsetWordPt S x₀ n (w ∘ Fin.succ))

private lemma digitSubsetWordPt_mem {S : Finset (Fin (p ^ m))} {x₀ : ℤ_[p]}
    (hx₀ : x₀ ∈ digitSubsetCompact p m S) :
    ∀ (n : ℕ) (w : Fin n → S), digitSubsetWordPt p m S x₀ n w ∈ digitSubsetCompact p m S
  | 0, _ => hx₀
  | n + 1, w => by
    rw [← iUnion_image_digitSubsetIFS]
    exact Set.mem_iUnion.mpr ⟨w 0, digitSubsetWordPt p m S x₀ n _,
      digitSubsetWordPt_mem hx₀ n _, rfl⟩

private lemma exists_dist_digitSubsetWordPt_le (hm : 0 < m)
    {S : Finset (Fin (p ^ m))} {x₀ : ℤ_[p]} :
    ∀ (n : ℕ) {x : ℤ_[p]}, x ∈ digitSubsetCompact p m S →
      ∃ w : Fin n → S, dist x (digitSubsetWordPt p m S x₀ n w) ≤ ((p : ℝ) ^ (-(m : ℤ))) ^ n
  | 0, _, _ => ⟨fun i ↦ Fin.elim0 i, by rw [pow_zero, dist_eq_norm]; exact PadicInt.norm_le_one _⟩
  | n + 1, _, hx => by
    rw [← iUnion_image_digitSubsetIFS] at hx
    obtain ⟨s, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨w', hw'⟩ := exists_dist_digitSubsetWordPt_le hm n hy
    refine ⟨Fin.cons s w', ?_⟩
    have hsim := isContractingSimilarity_digitSubsetIFS p m hm S s
    have htail : (Fin.cons s w' : Fin (n + 1) → S) ∘ Fin.succ = w' :=
      funext fun i ↦ Fin.cons_succ (α := fun _ : Fin (n + 1) ↦ S) s w' i
    rw [digitSubsetWordPt, Fin.cons_zero, htail, hsim.dist_eq, pow_succ']
    exact mul_le_mul_of_nonneg_left hw' hsim.pos.le

private lemma dist_digitSubsetWordPt_gt (hm : 0 < m) {S : Finset (Fin (p ^ m))} {x₀ : ℤ_[p]} :
    ∀ (n : ℕ) {w₁ w₂ : Fin n → S}, w₁ ≠ w₂ →
      ((p : ℝ) ^ (-(m : ℤ))) ^ n <
        dist (digitSubsetWordPt p m S x₀ n w₁) (digitSubsetWordPt p m S x₀ n w₂)
  | 0, w₁, w₂, hne => (hne (Subsingleton.elim w₁ w₂)).elim
  | n + 1, w₁, w₂, hne => by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hr0 : 0 < (p : ℝ) ^ (-(m : ℤ)) := zpow_pos (zero_lt_one.trans hp1) _
    have hr1 : (p : ℝ) ^ (-(m : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp1 (by omega)
    rcases eq_or_ne (w₁ 0) (w₂ 0) with h0 | h0
    · have htail : w₁ ∘ Fin.succ ≠ w₂ ∘ Fin.succ := fun ht ↦ hne <| funext fun i ↦
        Fin.cases h0 (fun j ↦ congrFun ht j) i
      change _ < dist (digitSubsetIFS p m S (w₁ 0) _) (digitSubsetIFS p m S (w₂ 0) _)
      rw [← h0, (isContractingSimilarity_digitSubsetIFS p m hm S (w₁ 0)).dist_eq, pow_succ']
      exact mul_lt_mul_of_pos_left (dist_digitSubsetWordPt_gt hm n htail) hr0
    · set z₁ := digitSubsetWordPt p m S x₀ (n + 1) w₁
      set z₂ := digitSubsetWordPt p m S x₀ (n + 1) w₂
      have happr_ne : z₁.appr m ≠ z₂.appr m := by
        intro heq
        apply h0; apply Subtype.ext; apply Fin.ext
        have h1 : (w₁ 0).1.1 = z₁.appr m := by
          dsimp [z₁, digitSubsetWordPt, digitSubsetIFS]
          rw [← val_blockDigit_zero p m, blockDigit_add_pow_mul_zero]
        have h2 : (w₂ 0).1.1 = z₂.appr m := by
          dsimp [z₂, digitSubsetWordPt, digitSubsetIFS]
          rw [← val_blockDigit_zero p m, blockDigit_add_pow_mul_zero]
        rw [h1, h2, heq]
      have hgt_r : (p : ℝ) ^ (-(m : ℤ)) < dist z₁ z₂ := by
        by_contra! hle
        rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
          RingHom.mem_ker, map_sub, sub_eq_zero] at hle
        exact happr_ne (by
          rw [← PadicInt.val_toZModPow_eq_appr, ← PadicInt.val_toZModPow_eq_appr, hle])
      exact (pow_le_of_le_one hr0.le hr1.le (Nat.succ_ne_zero n)).trans_lt hgt_r

private lemma exists_pow_bracket_unit {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) : ∃ n : ℕ, r ^ (n + 1) ≤ ε ∧ ε ≤ r ^ n := by
  rcases eq_or_lt_of_le hε1 with rfl | hlt1
  · exact ⟨0, by simpa using hr1.le, by simp⟩
  · have hlog_neg : Real.log r < 0 := Real.log_neg hr0 hr1
    let n : ℕ := ⌊Real.log ε / Real.log r⌋₊
    refine ⟨n, ?_, ?_⟩
    · rw [← Real.exp_log (pow_pos hr0 (n + 1)), ← Real.exp_log hε0, Real.log_pow]; push_cast
      exact Real.exp_le_exp.mpr ((div_lt_iff_of_neg hlog_neg).mp (Nat.lt_floor_add_one _)).le
    · rw [← Real.exp_log hε0, ← Real.exp_log (pow_pos hr0 n), Real.log_pow]
      exact Real.exp_le_exp.mpr ((le_div_iff_of_neg hlog_neg).mp
        (Nat.floor_le (div_nonneg_of_nonpos (Real.log_neg hε0 hlt1).le hlog_neg.le)))

private lemma hasBoxScaling_digitSubsetCompact (hm : 0 < m) (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) :
    Metric.HasBoxScaling (S.card : ℝ≥0)
      (Real.toNNReal (Real.log (S.card : ℝ) / ((m : ℝ) * Real.log (p : ℝ))))
      (digitSubsetCompact p m S) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hv_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  let D : ℝ := Real.log (S.card : ℝ) / ((m : ℝ) * Real.log (p : ℝ))
  have hD_nn : 0 ≤ D :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hS_ne.card_pos)) (by positivity)
  let r : ℝ := (p : ℝ) ^ (-(m : ℤ))
  have hr0 : 0 < r := zpow_pos (zero_lt_one.trans hp1) _
  have hr1 : r < 1 := zpow_lt_one_of_neg₀ hp1 (by omega)
  have hr_inv_D : r⁻¹ ^ D = (S.card : ℝ) := by
    rw [show r⁻¹ = (p : ℝ) ^ (m : ℝ) by
        dsimp [r]; rw [← zpow_neg, neg_neg, zpow_natCast, Real.rpow_natCast],
      ← Real.rpow_mul (zero_lt_one.trans hp1).le,
      show (m : ℝ) * D = Real.log (S.card : ℝ) / Real.log (p : ℝ) by
        dsimp [D]; field_simp [hm_pos.ne', hlogp.ne'],
      Real.rpow_def_of_pos (zero_lt_one.trans hp1), mul_div_cancel₀ _ hlogp.ne',
      Real.exp_log hv_pos]
  obtain ⟨x₀, hx₀⟩ := nonempty_digitSubsetCompact p m hm hS_ne
  refine ⟨(isClosed_digitSubsetCompact p m S).isCompact.isBounded, fun ε hε0 hε1 ↦ ?_⟩
  obtain ⟨n, hrn1_le, hε_le_rn⟩ :=
    exists_pow_bracket_unit hr0 hr1 (NNReal.coe_pos.mpr hε0) (NNReal.coe_le_coe.mpr hε1)
  let Cset : Set ℤ_[p] := Set.range (digitSubsetWordPt p m S x₀ (n + 1))
  have hC_cov : Metric.IsCover ε (digitSubsetCompact p m S) Cset := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]; intro x hx
    obtain ⟨w, hw⟩ := exists_dist_digitSubsetWordPt_le p m hm (x₀ := x₀) (n + 1) hx
    exact Set.mem_iUnion₂.mpr ⟨digitSubsetWordPt p m S x₀ (n + 1) w, ⟨w, rfl⟩,
      Metric.mem_closedBall.mpr (hw.trans hrn1_le)⟩
  have hcard : Cset.encard ≤ (S.card ^ (n + 1) : ℕ) := by
    dsimp [Cset]
    calc (Set.range (digitSubsetWordPt p m S x₀ (n + 1))).encard
        = (digitSubsetWordPt p m S x₀ (n + 1) '' Set.univ).encard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin (n + 1) → S)).encard := Set.encard_image_le _ _
      _ = (S.card ^ (n + 1) : ℕ) := by
          rw [Set.encard_univ, ENat.card_eq_coe_fintype_card (α := Fin (n + 1) → S),
            Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hcov_le : ((Metric.coveringNumber ε (digitSubsetCompact p m S) : ℕ∞) : ℝ≥0∞) ≤
      (((S.card ^ (n + 1) : ℕ) : ℕ∞) : ℝ≥0∞) :=
    ENat.toENNReal_mono ((hC_cov.coveringNumber_le_encard (fun _ hx ↦ by
      rcases hx with ⟨w, rfl⟩
      exact digitSubsetWordPt_mem p m hx₀ (n + 1) w)).trans hcard)
  refine hcov_le.trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal D hD_nn, pow_succ', ← hr_inv_D]
  calc r⁻¹ ^ D * (r⁻¹ ^ D) ^ n
      = r⁻¹ ^ D * (r⁻¹ ^ n) ^ D := by
        congr 1
        rw [← Real.rpow_natCast (r⁻¹ ^ D) n, ← Real.rpow_mul (inv_nonneg.mpr hr0.le),
          mul_comm D (n : ℝ), Real.rpow_mul (inv_nonneg.mpr hr0.le), Real.rpow_natCast]
    _ ≤ r⁻¹ ^ D * (ε : ℝ)⁻¹ ^ D := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (inv_nonneg.mpr hr0.le) _)
        rw [inv_pow]
        exact Real.rpow_le_rpow (inv_nonneg.mpr (pow_pos hr0 n).le)
          ((inv_le_inv₀ (pow_pos hr0 n) (NNReal.coe_pos.mpr hε0)).mpr hε_le_rn) hD_nn

private lemma ofReal_le_lowerBoxDim_digitSubsetCompact (hm : 0 < m) (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) :
    ENNReal.ofReal (Real.log (S.card : ℝ) / ((m : ℝ) * Real.log (p : ℝ))) ≤
      Metric.lowerBoxDim (digitSubsetCompact p m S) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let D : ℝ := Real.log (S.card : ℝ) / ((m : ℝ) * Real.log (p : ℝ))
  have hD_nn : 0 ≤ D :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hS_ne.card_pos)) (by positivity)
  rcases lt_or_ge S.card 2 with hcard1 | hcard2
  · have h1 : S.card = 1 := by have := hS_ne.card_pos; omega
    simp [h1]
  · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg s)]
    by_contra! hs_lt
    let r : ℝ := (p : ℝ) ^ (-(m : ℤ))
    have hr0 : 0 < r := zpow_pos (zero_lt_one.trans hp1) _
    have hr1 : r < 1 := zpow_lt_one_of_neg₀ hp1 (by omega)
    have hr_inv_D : r⁻¹ ^ D = (S.card : ℝ) := by
      rw [show r⁻¹ = (p : ℝ) ^ (m : ℝ) by
          dsimp [r]; rw [← zpow_neg, neg_neg, zpow_natCast, Real.rpow_natCast],
        ← Real.rpow_mul (zero_lt_one.trans hp1).le,
        show (m : ℝ) * D = Real.log (S.card : ℝ) / Real.log (p : ℝ) by
          dsimp [D]; field_simp [hm_pos.ne', hlogp.ne'],
        Real.rpow_def_of_pos (zero_lt_one.trans hp1), mul_div_cancel₀ _ hlogp.ne',
        Real.exp_log (Nat.cast_pos.mpr hS_ne.card_pos)]
    let Kconst : ℝ := (C : ℝ) * (3 * r⁻¹) ^ (s : ℝ)
    have htend_top : Tendsto (fun n : ℕ ↦ (r⁻¹ ^ (D - (s : ℝ))) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt
        (Real.one_lt_rpow (one_lt_inv₀ hr0 |>.mpr hr1) (by linarith))
    obtain ⟨N, hN⟩ := (htend_top.eventually (eventually_gt_atTop Kconst)).exists_forall_of_atTop
    obtain ⟨ε, hε0, hεδ, hcov⟩ := hC.2 (Real.toNNReal_pos.mpr (by positivity) :
      0 < Real.toNNReal (r ^ (N + 1) / 3))
    have h3ε_le_rN1 : 3 * (ε : ℝ) ≤ r ^ (N + 1) := by
      have hle := NNReal.coe_le_coe.mpr hεδ
      rw [Real.coe_toNNReal _ (by positivity)] at hle; linarith
    have h3ε_le1 : 3 * (ε : ℝ) ≤ 1 := h3ε_le_rN1.trans (pow_le_one₀ hr0.le hr1.le)
    obtain ⟨n, hrn1_le, h3ε_le_rn⟩ := exists_pow_bracket_unit hr0 hr1
      (by positivity [NNReal.coe_pos.mpr hε0]) h3ε_le1
    have hN_le_n : N ≤ n := by
      by_contra! hlt
      have h1 : r ^ N ≤ r ^ (n + 1) := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
      have h2 : r ^ (N + 1) < r ^ N := by
        rw [pow_succ']; exact mul_lt_of_lt_one_left (pow_pos hr0 N) hr1
      linarith
    obtain ⟨x₀, hx₀⟩ := nonempty_digitSubsetCompact p m hm hS_ne
    let G : Set ℤ_[p] := Set.range (digitSubsetWordPt p m S x₀ n)
    have hpt_inj : Function.Injective (digitSubsetWordPt p m S x₀ n) := fun w₁ w₂ hw ↦ by
      by_contra hne
      have hgt := dist_digitSubsetWordPt_gt p m hm (x₀ := x₀) n hne
      rw [hw, dist_self] at hgt; exact (pow_pos hr0 n).not_gt hgt
    have hG_sep : Metric.IsSeparated (2 * ε) G := by
      rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne
      have hw : w₁ ≠ w₂ := fun h ↦ hne (congrArg _ h)
      have h2ε_lt : ((2 * ε : ℝ≥0) : ℝ) <
          dist (digitSubsetWordPt p m S x₀ n w₁) (digitSubsetWordPt p m S x₀ n w₂) := by
        have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε0
        have hlt3 : ((2 * ε : ℝ≥0) : ℝ) < 3 * (ε : ℝ) := by push_cast; linarith
        exact lt_trans (lt_of_lt_of_le hlt3 h3ε_le_rn) (dist_digitSubsetWordPt_gt p m hm n hw)
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr h2ε_lt |>.trans_eq'
        (by simp)
    have hG_card : G.encard = (S.card ^ n : ℕ) := by
      dsimp [G]
      rw [hpt_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_fin]
    have hG_sub : G ⊆ digitSubsetCompact p m S := by
      rintro _ ⟨w, rfl⟩; exact digitSubsetWordPt_mem p m hx₀ n w
    have hpack_le : ((S.card ^ n : ℕ) : ℕ∞) ≤
        Metric.coveringNumber ε (digitSubsetCompact p m S) :=
      hG_card.symm.trans_le <| (hG_sep.encard_le_packingNumber hG_sub).trans <|
        (Metric.packingNumber_two_mul_le_externalCoveringNumber ε _).trans
          (Metric.externalCoveringNumber_le_coveringNumber ε _)
    have hcomb : (((S.card ^ n : ℕ) : ℝ≥0∞)) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) := by
      simpa using (ENat.toENNReal_mono hpack_le).trans hcov
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
    push_cast at hcomb
    have hε_inv_le : (ε : ℝ)⁻¹ ≤ (3 * r⁻¹) * (r⁻¹) ^ n := by
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε0
      have h1 : (3 * (ε : ℝ))⁻¹ ≤ (r ^ (n + 1))⁻¹ :=
        inv_anti₀ (pow_pos hr0 (n + 1)) hrn1_le
      have h2 : (ε : ℝ)⁻¹ = 3 * (3 * (ε : ℝ))⁻¹ := by field_simp [hε_pos.ne']
      have h3 : (r ^ (n + 1))⁻¹ = r⁻¹ * (r⁻¹) ^ n := by
        rw [pow_succ', mul_inv_rev, inv_pow, mul_comm]
      linarith
    have hbound : ((S.card : ℝ) ^ n) ≤ Kconst * ((r⁻¹) ^ (s : ℝ)) ^ n := calc
      ((S.card : ℝ) ^ n) ≤ (C : ℝ) * ((ε : ℝ)⁻¹) ^ (s : ℝ) := by simpa using hcomb
      _ ≤ (C : ℝ) * ((3 * r⁻¹) * (r⁻¹) ^ n) ^ (s : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hε_inv_le s.coe_nonneg) C.coe_nonneg
      _ = Kconst * ((r⁻¹) ^ (s : ℝ)) ^ n := by
          dsimp [Kconst]
          rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc,
            ← Real.rpow_natCast (r⁻¹) n, ← Real.rpow_mul (by positivity),
            mul_comm (n : ℝ) (s : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
    have hmul := mul_lt_mul_of_pos_right (hN n hN_le_n)
      (pow_pos (Real.rpow_pos_of_pos (inv_pos.mpr hr0) (s : ℝ)) n)
    rw [← mul_pow, ← Real.rpow_add (inv_pos.mpr hr0), sub_add_cancel, hr_inv_D] at hmul
    linarith

private lemma upperBoxDim_le_ofReal_digitSubsetCompact (hm : 0 < m) (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) :
    Metric.upperBoxDim (digitSubsetCompact p m S) ≤
      ENNReal.ofReal (Real.log (S.card : ℝ) / ((m : ℝ) * Real.log (p : ℝ))) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hD_nn : 0 ≤ Real.log (S.card : ℝ) / ((m : ℝ) * Real.log (p : ℝ)) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hS_ne.card_pos)) (by positivity)
  have hle := Metric.upperBoxDim_le_of_hasBoxScaling
    (hasBoxScaling_digitSubsetCompact p m hm S hS_ne)
  rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hD_nn] at hle

/-- Exact upper box-counting dimension of `digitSubsetCompact p m S`:
$\overline{\dim}_{\mathrm{B}}(K_{p,m,S}) = \frac{\log |S|}{m \log p}$. -/
theorem upperBoxDim_digitSubsetCompact (hm : 0 < m) (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) :
    Metric.upperBoxDim (digitSubsetCompact p m S) =
      ENNReal.ofReal (Real.log (S.card : ℝ) / ((m : ℝ) * Real.log (p : ℝ))) :=
  le_antisymm (upperBoxDim_le_ofReal_digitSubsetCompact p m hm S hS_ne)
    ((ofReal_le_lowerBoxDim_digitSubsetCompact p m hm S hS_ne).trans
      (Metric.lowerBoxDim_le_upperBoxDim _))

/-- Exact lower box-counting dimension of `digitSubsetCompact p m S`:
$\underline{\dim}_{\mathrm{B}}(K_{p,m,S}) = \frac{\log |S|}{m \log p}$. -/
theorem lowerBoxDim_digitSubsetCompact (hm : 0 < m) (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) :
    Metric.lowerBoxDim (digitSubsetCompact p m S) =
      ENNReal.ofReal (Real.log (S.card : ℝ) / ((m : ℝ) * Real.log (p : ℝ))) :=
  le_antisymm
    ((Metric.lowerBoxDim_le_upperBoxDim _).trans
      (upperBoxDim_le_ofReal_digitSubsetCompact p m hm S hS_ne))
    (ofReal_le_lowerBoxDim_digitSubsetCompact p m hm S hS_ne)

end DigitSubsetCompact

section PadicIntBoxDim

/-- The entire ring of $p$-adic integers $\mathbb{Z}_p$ coincides with the full base-$p$ digit
attractor `digitSubsetCompact p 1 Finset.univ`. -/
theorem univ_padicInt_eq_digitSubsetCompact (p : ℕ) [Fact p.Prime] :
    (Set.univ : Set ℤ_[p]) = digitSubsetCompact p 1 Finset.univ :=
  (digitSubsetCompact_univ p 1).symm

/-- The ring of $p$-adic integers $\mathbb{Z}_p$ has upper box-counting dimension $1$. -/
theorem upperBoxDim_padicInt_univ (p : ℕ) [hp : Fact p.Prime] :
    Metric.upperBoxDim (Set.univ : Set ℤ_[p]) = 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
  have hne : (Finset.univ : Finset (Fin (p ^ 1))).Nonempty :=
    ⟨⟨0, by simp [hp.out.pos]⟩, Finset.mem_univ _⟩
  rw [univ_padicInt_eq_digitSubsetCompact p,
    upperBoxDim_digitSubsetCompact p 1 Nat.one_pos Finset.univ hne]
  simp only [Finset.card_univ, Fintype.card_fin, pow_one, Nat.cast_one, one_mul, div_self hlogp,
    ENNReal.ofReal_one]

/-- The ring of $p$-adic integers $\mathbb{Z}_p$ has lower box-counting dimension $1$. -/
theorem lowerBoxDim_padicInt_univ (p : ℕ) [hp : Fact p.Prime] :
    Metric.lowerBoxDim (Set.univ : Set ℤ_[p]) = 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
  have hne : (Finset.univ : Finset (Fin (p ^ 1))).Nonempty :=
    ⟨⟨0, by simp [hp.out.pos]⟩, Finset.mem_univ _⟩
  rw [univ_padicInt_eq_digitSubsetCompact p,
    lowerBoxDim_digitSubsetCompact p 1 Nat.one_pos Finset.univ hne]
  simp only [Finset.card_univ, Fintype.card_fin, pow_one, Nat.cast_one, one_mul, div_self hlogp,
    ENNReal.ofReal_one]

end PadicIntBoxDim

end Papers.arxiv_2012_11535
