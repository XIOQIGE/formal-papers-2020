module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "Large Parts of Random
   Plane Partitions: a Poisson Limit Theorem", arXiv:2003.11577,
   https://arxiv.org/abs/2003.11577. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import PaperLib.Combinatorics.PlanePartition.Trace
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Core Definitions for `arxiv-2003.11577`

Definitions of plane-partition statistics (conjugate trace, trace, row-conjugation aspect,
largest part, number of rows, level-filtered part counts $Y_{k,n}$, and large conjugate-trace
part counts $X_{m,n}$), linear-partition large-part counts $\xi_{m,n}$, uniform probabilities
on $\Omega(n)$ and $\Lambda(n)$, and the scaling thresholds of Mutafchiev (`arXiv:2003.11577v1`).
-/

namespace Papers.arxiv_2003_11577

public section

open scoped BigOperators

/-! ### Plane partition statistics (Definitions 1–2 and Section 2) -/

/-- **Definition 1** (`main.tex:202-206`): the **conjugate trace** of a plane partition `π`,
defined as the number of parts `π i j` satisfying `π i j ≥ i + 1` (in 1-indexed notation,
$\omega_{h,j} \ge h$). -/
noncomputable def conjugateTrace (π : PlanePartition) : ℕ :=
  (π.support.filter fun p ↦ p.1 + 1 ≤ π p.1 p.2).card

/-- Definitional expansion of `conjugateTrace`. -/
theorem conjugateTrace_def (π : PlanePartition) :
    conjugateTrace π = (π.support.filter fun p ↦ p.1 + 1 ≤ π p.1 p.2).card := by rfl

/-- **Definition 2** (`main.tex:215-218`): the **trace** of a plane partition `π`, defined as the
diagonal sum $\sum_{h \ge 1} \omega_{h,h}$, reusing the canonical `PlanePartition.trace`. -/
noncomputable abbrev trace (π : PlanePartition) : ℕ := π.trace

/-- Range-sum formula for `trace`: $\sum_{i \le |\pi|} \pi(i, i)$. -/
theorem trace_def (π : PlanePartition) :
    trace π = ∑ i ∈ Finset.range (π.volume + 1), π i i := by
  refine PlanePartition.trace_eq_sum_range_of_forall_eq_zero fun i hi ↦ ?_
  have hbox :=
    (PlanePartition.fitsInBox_iff.mp (PlanePartition.fitsInBox_of_volume_le (π := π) le_rfl)).2
  exact hbox i i (Or.inl (by omega))

/-- **Stanley's row-conjugation aspect** (`main.tex:242-248`): the plane partition obtained from
`π` by conjugating each row viewed as a linear partition, i.e., entry `(i, k)` counts the columns
`j` in row `i` with `k < π i j`. -/
noncomputable def rowConjugate (π : PlanePartition) : PlanePartition where
  entry i k := ((Finset.range (π.volume + 1)).filter fun j ↦ k < π i j).card
  antitone := by
    intro i₁ i₂ k₁ k₂ hi hk
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_le_of_lt hk (lt_of_lt_of_le hj.2 (π.antitone hi le_rfl))⟩
  finite_support := by
    refine ((Finset.range (π.volume + 1) ×ˢ Finset.range (π.volume + 1)).finite_toSet).subset ?_
    rintro ⟨i, k⟩ h
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h ⊢
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    rw [Finset.mem_filter] at hj
    have hbox :=
      PlanePartition.fitsInBox_iff.mp (PlanePartition.fitsInBox_of_volume_le (π := π) le_rfl)
    constructor
    · by_contra hi'
      have h0 := hbox.2 i j (Or.inl (by omega))
      omega
    · have hle := hbox.1 i j
      omega

/-- Pointwise evaluation of `rowConjugate`. -/
theorem rowConjugate_apply (π : PlanePartition) (i k : ℕ) :
    rowConjugate π i k = ((Finset.range (π.volume + 1)).filter fun j ↦ k < π i j).card := by
  simp [rowConjugate]

/-- Largest part size $L_n(\pi) = \pi(0, 0)$ of a plane partition `π` (`main.tex:360`). -/
def largestPart (π : PlanePartition) : ℕ := π 0 0

/-- Definitional expansion of `largestPart`. -/
@[simp] theorem largestPart_def (π : PlanePartition) : largestPart π = π 0 0 := by rfl

/-- Number of nonzero rows $R_n(\pi)$ of a plane partition `π` (`main.tex:361`). -/
noncomputable def numRows (π : PlanePartition) : ℕ :=
  ((Finset.range (π.volume + 1)).filter fun i ↦ 0 < π i 0).card

/-- Definitional expansion of `numRows`. -/
theorem numRows_def (π : PlanePartition) :
    numRows π = ((Finset.range (π.volume + 1)).filter fun i ↦ 0 < π i 0).card := by rfl

/-- Total number of nonzero parts of a plane partition `π` (`main.tex:130`). -/
noncomputable def numParts (π : PlanePartition) : ℕ := π.support.card

/-- Definitional expansion of `numParts`. -/
theorem numParts_def (π : PlanePartition) : numParts π = π.support.card := by rfl

/-- Level-filtered part count $Y_{k,n}(\pi) = |\{(h,j) : \omega_{h,j} = k \ge h\}|$
(`main.tex:365`), for 1-indexed part size `k : ℕ`. -/
noncomputable def partCountAtLevel (k : ℕ) (π : PlanePartition) : ℕ :=
  (π.support.filter fun p ↦ π p.1 p.2 = k ∧ p.1 + 1 ≤ k).card

/-- Definitional expansion of `partCountAtLevel`. -/
theorem partCountAtLevel_def (k : ℕ) (π : PlanePartition) :
    partCountAtLevel k π = (π.support.filter fun p ↦ π p.1 p.2 = k ∧ p.1 + 1 ≤ k).card := by rfl

/-- Large conjugate-trace part count $X_{m,n}(\pi) = |\{(h,j) : \omega_{h,j} \ge h \text{ and }
\omega_{h,j} > m\}|$ (`main.tex:312-314`). -/
noncomputable def largeConjugateTraceParts (m : ℝ) (π : PlanePartition) : ℕ :=
  (π.support.filter fun p ↦ p.1 + 1 ≤ π p.1 p.2 ∧ m < (π p.1 p.2 : ℝ)).card

/-- Definitional expansion of `largeConjugateTraceParts`. -/
theorem largeConjugateTraceParts_def (m : ℝ) (π : PlanePartition) :
    largeConjugateTraceParts m π =
      (π.support.filter fun p ↦ p.1 + 1 ≤ π p.1 p.2 ∧ m < (π p.1 p.2 : ℝ)).card := by rfl

/-! ### Plane-partition spaces, counts, and uniform probability (`main.tex:162, 220, 263-268`) -/

/-- The finite type $\Omega(n)$ of all plane partitions of volume `n`. -/
abbrev PlanePartitionOf (n : ℕ) : Type := {π : PlanePartition // π.volume = n}

/-- Total number $q(n) = |\Omega(n)|$ of plane partitions of `n` (`main.tex:162`). -/
noncomputable def planePartitionCount (n : ℕ) : ℕ := Nat.card (PlanePartitionOf n)

/-- Definitional expansion of `planePartitionCount`. -/
theorem planePartitionCount_def (n : ℕ) :
    planePartitionCount n = Nat.card (PlanePartitionOf n) := by rfl

/-- $T^*_{l,t}(n)$: number of plane partitions of `n` with at most `l` rows and conjugate trace
`t` (`main.tex:220-221`). -/
noncomputable def countConjugateTraceBoundedRows (l t n : ℕ) : ℕ :=
  Nat.card {π : PlanePartitionOf n // numRows π.1 ≤ l ∧ conjugateTrace π.1 = t}

/-- Definitional expansion of `countConjugateTraceBoundedRows`. -/
theorem countConjugateTraceBoundedRows_def (l t n : ℕ) :
    countConjugateTraceBoundedRows l t n =
      Nat.card {π : PlanePartitionOf n // numRows π.1 ≤ l ∧ conjugateTrace π.1 = t} := by rfl

/-- $T_{l,t}(n)$: number of plane partitions of `n` with at most `l` rows and trace `t`
(`main.tex:220-221`). -/
noncomputable def countTraceBoundedRows (l t n : ℕ) : ℕ :=
  Nat.card {π : PlanePartitionOf n // numRows π.1 ≤ l ∧ trace π.1 = t}

/-- Definitional expansion of `countTraceBoundedRows`. -/
theorem countTraceBoundedRows_def (l t n : ℕ) :
    countTraceBoundedRows l t n =
      Nat.card {π : PlanePartitionOf n // numRows π.1 ≤ l ∧ trace π.1 = t} := by rfl

/-- Uniform probability $\mathbb{P}(E)$ on $\Omega(n)$ (`main.tex:265-268`). -/
noncomputable def planeProb (n : ℕ) (P : PlanePartition → Prop) : ℝ :=
  (Nat.card {π : PlanePartitionOf n // P π.1} : ℝ) / (planePartitionCount n : ℝ)

/-- Definitional expansion of `planeProb`. -/
theorem planeProb_def (n : ℕ) (P : PlanePartition → Prop) :
    planeProb n P =
      (Nat.card {π : PlanePartitionOf n // P π.1} : ℝ) / (planePartitionCount n : ℝ) := by rfl

/-! ### Linear integer partition statistics (`main.tex:264, 288-297`) -/

/-- Number $\xi_{m,n}(\lambda)$ of parts strictly greater than `m` in a linear integer partition
`λ : Nat.Partition n` (`main.tex:288-289`). -/
noncomputable def linearLargeParts {n : ℕ} (m : ℝ) (p : n.Partition) : ℕ :=
  by classical exact (p.parts.filter fun k : ℕ ↦ m < (k : ℝ)).card

/-- Definitional expansion of `linearLargeParts`. -/
theorem linearLargeParts_def {n : ℕ} (m : ℝ) (p : n.Partition) :
    linearLargeParts m p =
      by classical exact (p.parts.filter fun k : ℕ ↦ m < (k : ℝ)).card := by rfl

/-- Uniform probability $\mathcal{P}(E)$ on $\Lambda(n) = \mathrm{Nat.Partition}\, n$
(`main.tex:265-268`). -/
noncomputable def linearProb (n : ℕ) (P : n.Partition → Prop) : ℝ :=
  by classical exact
    ((Finset.univ.filter P).card : ℝ) / (Fintype.card n.Partition : ℝ)

/-- Definitional expansion of `linearProb`. -/
theorem linearProb_def (n : ℕ) (P : n.Partition → Prop) :
    linearProb n P =
      by classical exact
        ((Finset.univ.filter P).card : ℝ) / (Fintype.card n.Partition : ℝ) := by rfl

/-! ### Scaling thresholds and Poisson PMF (`main.tex:295-296, 324-326`) -/

/-- Fristedt's threshold $m(n) = \frac{\sqrt{6n}}{\pi}(\log \frac{\sqrt{6n}}{\pi} + c)$ from
Theorem 1 (`main.tex:294-296`, eq. `\ref{mpf}`). -/
noncomputable def fristedtThreshold (c : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (6 * (n : ℝ)) / Real.pi) *
    (Real.log (Real.sqrt (6 * (n : ℝ)) / Real.pi) + c)

/-- Definitional expansion of `fristedtThreshold`. -/
theorem fristedtThreshold_def (c : ℝ) (n : ℕ) :
    fristedtThreshold c n =
      (Real.sqrt (6 * (n : ℝ)) / Real.pi) *
        (Real.log (Real.sqrt (6 * (n : ℝ)) / Real.pi) + c) := by rfl

/-- The paper's threshold
$m(n) = \left(\frac{n}{2\zeta(3)}\right)^{1/3}
\left(\log\left(\frac{n}{2\zeta(3)}\right)^{2/3} + \log\log n + c\right)$
from Theorem 2 (`main.tex:323-326`, eq. `\ref{mp}`). -/
noncomputable def mutafchievThreshold (c : ℝ) (n : ℕ) : ℝ :=
  (((n : ℝ) / (2 * (riemannZeta 3).re)) ^ (1 / 3 : ℝ)) *
    (Real.log ((((n : ℝ) / (2 * (riemannZeta 3).re)) ^ (2 / 3 : ℝ))) +
      Real.log (Real.log (n : ℝ)) + c)

/-- Definitional expansion of `mutafchievThreshold`. -/
theorem mutafchievThreshold_def (c : ℝ) (n : ℕ) :
    mutafchievThreshold c n =
      (((n : ℝ) / (2 * (riemannZeta 3).re)) ^ (1 / 3 : ℝ)) *
        (Real.log ((((n : ℝ) / (2 * (riemannZeta 3).re)) ^ (2 / 3 : ℝ))) +
          Real.log (Real.log (n : ℝ)) + c) := by rfl

/-- Standard Poisson point mass $e^{-\lambda} \lambda^k / k!$. -/
noncomputable def poissonPMFReal (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

/-- Definitional expansion of `poissonPMFReal`. -/
theorem poissonPMFReal_def (lam : ℝ) (k : ℕ) :
    poissonPMFReal lam k = Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) := by rfl

/-! ### Running example plane partition (`main.tex:133-141`) -/

/-- The running example plane partition $\tilde{\omega}$ of $n = 20$ from eq. `(\ref{ep})`:
row 0: $(5, 4, 1, 1)$, row 1: $(3, 2, 1)$, row 2: $(2, 1)$. -/
def examplePlanePartition : PlanePartition where
  entry i j :=
    if i = 0 then
      if j = 0 then 5 else if j = 1 then 4 else if j ≤ 3 then 1 else 0
    else if i = 1 then
      if j = 0 then 3 else if j = 1 then 2 else if j = 2 then 1 else 0
    else if i = 2 then
      if j = 0 then 2 else if j = 1 then 1 else 0
    else 0
  antitone := by
    intro i₁ i₂ j₁ j₂ hi hj
    split_ifs <;> omega
  finite_support := by
    refine ((Finset.range 3 ×ˢ Finset.range 4).finite_toSet).subset ?_
    rintro ⟨i, j⟩ h
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h ⊢
    split_ifs at h <;> omega

/-- Pointwise evaluation of `examplePlanePartition`. -/
theorem examplePlanePartition_apply (i j : ℕ) :
    examplePlanePartition i j =
      if i = 0 then
        if j = 0 then 5 else if j = 1 then 4 else if j ≤ 3 then 1 else 0
      else if i = 1 then
        if j = 0 then 3 else if j = 1 then 2 else if j = 2 then 1 else 0
      else if i = 2 then
        if j = 0 then 2 else if j = 1 then 1 else 0
      else 0 := by simp [examplePlanePartition]

end

end Papers.arxiv_2003_11577
