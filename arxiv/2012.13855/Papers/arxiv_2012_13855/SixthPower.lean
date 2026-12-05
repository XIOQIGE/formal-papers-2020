module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh Barai, Anuradha S. Garge, "Trace and
   discriminant criteria for a matrix to be a sum of sixth and eighth powers of matrices",
   arXiv:2012.13855, https://arxiv.org/abs/2012.13855. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13855.Defs

/-!
# Section 3: Trace Criterion for Sums of Sixth Powers (`arXiv:2012.13855`)

This module formalizes Section 3 of Rakesh Barai and Anuradha S. Garge, *Trace and discriminant
criteria for a matrix to be a sum of sixth and eighth powers of matrices*, `arXiv:2012.13855`,
establishing the modulo-$6R$ subgroup structure of the sixth-power trace residue set
$S = \{x_0^6 - 2x_1^3 + 3x_2^2 \pmod{6R} : x_0, x_1, x_2 \in R\}$, the exact trace criterion for
sums of sixth powers in $M_2(R)$, and the sufficient trace criterion for sums of sixth powers in
$M_n(R)$ ($n \ge 2$).

## Main declarations

* `Papers.arxiv_2012_13855.trace_pow_six_fin_two`: explicit trace formula for the sixth power
  of a $2 \times 2$ matrix in terms of its trace and determinant.
* `Papers.arxiv_2012_13855.exists_trace_eq_sixth_poly_of_eq_pow_six` and
  `Papers.arxiv_2012_13855.exists_trace_pow_six_eq_trace_iff`: the forward implication and exact
  trace equivalence for the opening unlabelled lemma of Section 3.
* `Papers.arxiv_2012_13855.sixthTraceModSubgroup`: the additive subgroup $S \le R / 6R$, with
  closure lemmas `sixthTraceModSet_zero_mem`, `sixthTraceModSet_add_mem`,
  `sixthTraceModSet_neg_mem`, and `trace_pow_six_mem_sixthTraceModSet`.
* `Papers.arxiv_2012_13855.mem_powerSumAddSubmonoid_six_fin_two_iff`: exact trace criterion for
  sums of sixth powers in $M_2(R)$.
* `Papers.arxiv_2012_13855.mem_powerSumAddSubmonoid_six_of_mem_sixthTraceModSet`: sufficient
  trace criterion for sums of sixth powers in $M_n(R)$ ($n \ge 2$).

## Source correspondence

From `main.tex`:

* Section 3, unlabelled Lemma (`main.tex:220-232`): `exists_trace_eq_sixth_poly_of_eq_pow_six`
  and `exists_trace_pow_six_eq_trace_iff`.
* Section 3, Lemma  (`main.tex:237-267`): `sixthTraceModSet_zero_mem`,
  `sixthTraceModSet_add_mem`, `sixthTraceModSet_neg_mem`, `sixthTraceModSubgroup`,
  `mem_sixthTraceModSubgroup_iff`.
* Section 3, Theorem  (`main.tex:269-304`):
  `mem_powerSumAddSubmonoid_six_fin_two_iff`.
* Section 3, Corollary  (`main.tex:307-317`):
  `mem_powerSumAddSubmonoid_six_of_mem_sixthTraceModSet`.

## Formalization Notes

* The unlabelled Lemma at the start of Section 3 (`main.tex:220-232`) states that $M = B^6$ for
  some $B \in M_2(R)$ iff $\mathrm{Tr}\,M = t^6 - 6t^4\delta + 9t^2\delta^2 - 2\delta^3$ for some
  $t, \delta \in R$. Its converse proof only establishes $\mathrm{Tr}\,M = \mathrm{Tr}\,B^6$, and
  the stronger converse $M = B^6$ is false in general; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2012_13855

open BigOperators Finset Matrix

/-- Explicit trace formula for the sixth power of a `2 × 2` matrix over a commutative ring `R`:
`(B ^ 6).trace = t ^ 6 - 6 * t ^ 4 * δ + 9 * t ^ 2 * δ ^ 2 - 2 * δ ^ 3`, where `t = B.trace` and
`δ = B.det`. -/
theorem trace_pow_six_fin_two {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R) :
    (B ^ 6).trace =
      B.trace ^ 6 - 6 * B.trace ^ 4 * B.det + 9 * B.trace ^ 2 * B.det ^ 2 - 2 * B.det ^ 3 := by
  have h := trace_pow_fin_two B (by omega : 1 ≤ 6)
  rw [h]
  norm_num [Finset.sum_Icc_succ_top]
  ring

/-- Forward direction of the opening lemma of Section 3: if `M = B ^ 6` in `M₂(R)`, then
`M.trace = t ^ 6 - 6 * t ^ 4 * δ + 9 * t ^ 2 * δ ^ 2 - 2 * δ ^ 3` for some `t, δ : R`. -/
theorem exists_trace_eq_sixth_poly_of_eq_pow_six {R : Type*} [CommRing R]
    {M B : Matrix (Fin 2) (Fin 2) R} (h : M = B ^ 6) :
    ∃ t δ : R, M.trace = t ^ 6 - 6 * t ^ 4 * δ + 9 * t ^ 2 * δ ^ 2 - 2 * δ ^ 3 := by
  refine ⟨B.trace, B.det, ?_⟩
  rw [h, trace_pow_six_fin_two]

/-- Trace characterization proved in the opening lemma of Section 3: a `2 × 2` matrix `M` has the
same trace as a sixth power `B ^ 6` in `M₂(R)` if and only if
`M.trace = t ^ 6 - 6 * t ^ 4 * δ + 9 * t ^ 2 * δ ^ 2 - 2 * δ ^ 3` for some `t, δ : R`. -/
theorem exists_trace_pow_six_eq_trace_iff {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    (∃ B : Matrix (Fin 2) (Fin 2) R, (B ^ 6).trace = M.trace) ↔
      ∃ t δ : R, M.trace = t ^ 6 - 6 * t ^ 4 * δ + 9 * t ^ 2 * δ ^ 2 - 2 * δ ^ 3 := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B.trace, B.det, ?_⟩
    rw [← hB, trace_pow_six_fin_two]
  · rintro ⟨t, δ, htr⟩
    refine ⟨Matrix.companionFinTwo t δ, ?_⟩
    rw [trace_pow_six_fin_two, Matrix.companionFinTwo_trace, Matrix.companionFinTwo_det, htr]

/-- Congruence identity `(i)` from the subgroup lemma for `S`:
`-2 * (x + y) ^ 3 ≡ -2 * x ^ 3 - 2 * y ^ 3 (mod 6R)`. -/
private lemma neg_two_mul_add_cube_mod_six {R : Type*} [CommRing R] (x y : R) :
    Ideal.Quotient.mk (Ideal.span {(6 : R)}) (-2 * (x + y) ^ 3) =
      Ideal.Quotient.mk (Ideal.span {(6 : R)}) (-2 * x ^ 3 - 2 * y ^ 3) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨-(x ^ 2 * y) - x * y ^ 2, by ring⟩

/-- Congruence identity `(ii)` from the subgroup lemma for `S`:
`3 * (z + w) ^ 2 ≡ 3 * z ^ 2 + 3 * w ^ 2 (mod 6R)`. -/
private lemma three_mul_add_sq_mod_six {R : Type*} [CommRing R] (z w : R) :
    Ideal.Quotient.mk (Ideal.span {(6 : R)}) (3 * (z + w) ^ 2) =
      Ideal.Quotient.mk (Ideal.span {(6 : R)}) (3 * z ^ 2 + 3 * w ^ 2) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨z * w, by ring⟩

/-- Congruence identity `(iii)` from the subgroup lemma for `S`:
`(s + t) ^ 6 ≡ s ^ 6 + t ^ 6 + 3 * (s * t ^ 2 + s ^ 2 * t) ^ 2 + 2 * s ^ 3 * t ^ 3 (mod 6R)`. -/
private lemma add_pow_six_mod_six {R : Type*} [CommRing R] (s t : R) :
    Ideal.Quotient.mk (Ideal.span {(6 : R)}) ((s + t) ^ 6) =
      Ideal.Quotient.mk (Ideal.span {(6 : R)})
        (s ^ 6 + t ^ 6 + 3 * (s * t ^ 2 + s ^ 2 * t) ^ 2 + 2 * s ^ 3 * t ^ 3) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨s ^ 5 * t + 2 * s ^ 4 * t ^ 2 + 2 * s ^ 3 * t ^ 3 + 2 * s ^ 2 * t ^ 4 + s * t ^ 5,
    by ring⟩

/-- Zero belongs to `sixthTraceModSet R`. -/
theorem sixthTraceModSet_zero_mem (R : Type*) [CommRing R] :
    (0 : R ⧸ Ideal.span {(6 : R)}) ∈ sixthTraceModSet R := by
  rw [mem_sixthTraceModSet_iff]
  refine ⟨0, 0, 0, ?_⟩
  simp

/-- Additive closure of `sixthTraceModSet R`. -/
theorem sixthTraceModSet_add_mem {R : Type*} [CommRing R]
    {α β : R ⧸ Ideal.span {(6 : R)}}
    (hα : α ∈ sixthTraceModSet R) (hβ : β ∈ sixthTraceModSet R) :
    α + β ∈ sixthTraceModSet R := by
  rw [mem_sixthTraceModSet_iff] at hα hβ ⊢
  obtain ⟨x₀, x₁, x₂, rfl⟩ := hα
  obtain ⟨y₀, y₁, y₂, rfl⟩ := hβ
  refine ⟨x₀ + y₀, x₀ * y₀ + x₁ + y₁, x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2 + x₂ + y₂, ?_⟩
  let π := Ideal.Quotient.mk (Ideal.span {(6 : R)})
  have h1 := neg_two_mul_add_cube_mod_six (x₀ * y₀) (x₁ + y₁)
  have h2 := neg_two_mul_add_cube_mod_six x₁ y₁
  have h3 := three_mul_add_sq_mod_six (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2) (x₂ + y₂)
  have h4 := three_mul_add_sq_mod_six x₂ y₂
  have h5 := add_pow_six_mod_six x₀ y₀
  change π (x₀ ^ 6 - 2 * x₁ ^ 3 + 3 * x₂ ^ 2) + π (y₀ ^ 6 - 2 * y₁ ^ 3 + 3 * y₂ ^ 2) =
    π ((x₀ + y₀) ^ 6 - 2 * (x₀ * y₀ + x₁ + y₁) ^ 3 +
      3 * (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2 + x₂ + y₂) ^ 2)
  have h6 : Ideal.Quotient.mk (Ideal.span {(6 : R)})
      (6 * (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2) ^ 2) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨(x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2) ^ 2, rfl⟩
  have h1' : π (-2 * (x₀ * y₀ + x₁ + y₁) ^ 3) =
      π (-2 * (x₀ * y₀) ^ 3) + π (-2 * x₁ ^ 3 - 2 * y₁ ^ 3) := by
    calc
      π (-2 * (x₀ * y₀ + x₁ + y₁) ^ 3)
          = π (-2 * (x₀ * y₀ + (x₁ + y₁)) ^ 3) := by ring_nf
      _ = π (-2 * (x₀ * y₀) ^ 3 - 2 * (x₁ + y₁) ^ 3) := h1
      _ = π (-2 * (x₀ * y₀) ^ 3) + π (-2 * (x₁ + y₁) ^ 3) := by
            rw [← map_add]; congr 1; ring
      _ = π (-2 * (x₀ * y₀) ^ 3) + π (-2 * x₁ ^ 3 - 2 * y₁ ^ 3) := by rw [h2]
  have h3' : π (3 * (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2 + x₂ + y₂) ^ 2) =
      π (3 * (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2) ^ 2) + π (3 * x₂ ^ 2 + 3 * y₂ ^ 2) := by
    calc
      π (3 * (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2 + x₂ + y₂) ^ 2)
          = π (3 * ((x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2) + (x₂ + y₂)) ^ 2) := by ring_nf
      _ = π (3 * (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2) ^ 2 + 3 * (x₂ + y₂) ^ 2) := h3
      _ = π (3 * (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2) ^ 2) + π (3 * (x₂ + y₂) ^ 2) := map_add π _ _
      _ = π (3 * (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2) ^ 2) + π (3 * x₂ ^ 2 + 3 * y₂ ^ 2) := by rw [h4]
  have hrhs :
      π ((x₀ + y₀) ^ 6 - 2 * (x₀ * y₀ + x₁ + y₁) ^ 3 +
        3 * (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2 + x₂ + y₂) ^ 2) =
      π ((x₀ + y₀) ^ 6) + π (-2 * (x₀ * y₀ + x₁ + y₁) ^ 3) +
        π (3 * (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2 + x₂ + y₂) ^ 2) := by
    rw [← map_add, ← map_add]
    congr 1
    ring
  rw [hrhs, h5, h1', h3']
  dsimp only [π]
  simp only [← map_add]
  have hsplit :
      (x₀ ^ 6 + y₀ ^ 6 + 3 * (x₀ * y₀ ^ 2 + x₀ ^ 2 * y₀) ^ 2 + 2 * x₀ ^ 3 * y₀ ^ 3 +
        (-2 * (x₀ * y₀) ^ 3 + (-2 * x₁ ^ 3 - 2 * y₁ ^ 3)) +
        (3 * (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2) ^ 2 + (3 * x₂ ^ 2 + 3 * y₂ ^ 2))) =
      ((x₀ ^ 6 - 2 * x₁ ^ 3 + 3 * x₂ ^ 2) + (y₀ ^ 6 - 2 * y₁ ^ 3 + 3 * y₂ ^ 2)) +
        6 * (x₀ ^ 2 * y₀ + x₀ * y₀ ^ 2) ^ 2 := by ring
  rw [hsplit]
  simp only [map_add, h6, add_zero]

/-- Closure of `sixthTraceModSet R` under additive inverses: since `6 * α = 0` in `R / 6R`,
`-α = 5 * α ∈ sixthTraceModSet R`. -/
theorem sixthTraceModSet_neg_mem {R : Type*} [CommRing R]
    {α : R ⧸ Ideal.span {(6 : R)}} (hα : α ∈ sixthTraceModSet R) :
    -α ∈ sixthTraceModSet R := by
  have h2 : α + α ∈ sixthTraceModSet R := sixthTraceModSet_add_mem hα hα
  have h4 : (α + α) + (α + α) ∈ sixthTraceModSet R := sixthTraceModSet_add_mem h2 h2
  have h5 : (α + α) + (α + α) + α ∈ sixthTraceModSet R := sixthTraceModSet_add_mem h4 hα
  have hsix : (6 : R ⧸ Ideal.span {(6 : R)}) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {(6 : R)}) 6 = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hneg : -α = (α + α) + (α + α) + α := by
    apply eq_of_sub_eq_zero
    have hsum : -α - ((α + α) + (α + α) + α) = -(6 * α) := by ring
    rw [hsum, hsix, zero_mul, neg_zero]
  rw [hneg]
  exact h5

/-- The sixth-power trace residue set `S` as an additive subgroup of `R / 6R`. -/
def sixthTraceModSubgroup (R : Type*) [CommRing R] :
    AddSubgroup (R ⧸ Ideal.span {(6 : R)}) where
  carrier := sixthTraceModSet R
  add_mem' := sixthTraceModSet_add_mem
  zero_mem' := sixthTraceModSet_zero_mem R
  neg_mem' := sixthTraceModSet_neg_mem

/-- Underlying carrier of `sixthTraceModSubgroup R`. -/
theorem sixthTraceModSubgroup_coe (R : Type*) [CommRing R] :
    (sixthTraceModSubgroup R : Set (R ⧸ Ideal.span {(6 : R)})) = sixthTraceModSet R := by
  rfl

/-- Membership characterization for `sixthTraceModSubgroup R`. -/
@[simp]
theorem mem_sixthTraceModSubgroup_iff {R : Type*} [CommRing R]
    (y : R ⧸ Ideal.span {(6 : R)}) :
    y ∈ sixthTraceModSubgroup R ↔ y ∈ sixthTraceModSet R := by
  rfl

/-- The trace of the sixth power of any `2 × 2` matrix modulo `6R` lies in `sixthTraceModSet R`. -/
theorem trace_pow_six_mem_sixthTraceModSet {R : Type*} [CommRing R]
    (B : Matrix (Fin 2) (Fin 2) R) :
    Ideal.Quotient.mk (Ideal.span {(6 : R)}) (B ^ 6).trace ∈ sixthTraceModSet R := by
  rw [mk_mem_sixthTraceModSet_iff]
  refine ⟨B.trace, B.det, B.trace * B.det, -(B.trace ^ 4 * B.det) + B.trace ^ 2 * B.det ^ 2, ?_⟩
  rw [trace_pow_six_fin_two]
  ring

/-- Helper: trace of the sixth power of the explicit matrix `![![x, 0], ![0, 0]]`. -/
private lemma trace_pow_six_diag_single {R : Type*} [CommRing R] (x : R) :
    ((Matrix.of ![![x, (0 : R)], ![(0 : R), (0 : R)]]) ^ 6).trace = x ^ 6 := by
  rw [trace_pow_six_fin_two]
  have htr : (Matrix.of ![![x, (0 : R)], ![(0 : R), (0 : R)]]).trace = x := by
    simp [Matrix.trace, Matrix.diag]
  have hdet : (Matrix.of ![![x, (0 : R)], ![(0 : R), (0 : R)]]).det = 0 := by
    simp [Matrix.det_fin_two]
  rw [htr, hdet]
  ring

/-- Helper: trace of the sixth power of the explicit matrix `![![-1, b ^ 2 - 1], ![1, 0]]`. -/
private lemma trace_pow_six_aux_mat {R : Type*} [CommRing R] (b : R) :
    ((Matrix.of ![![(-1 : R), b ^ 2 - 1], ![(1 : R), (0 : R)]]) ^ 6).trace =
      2 * b ^ 6 + 3 * b ^ 4 - 6 * b ^ 2 + 2 := by
  rw [trace_pow_six_fin_two]
  have htr : (Matrix.of ![![(-1 : R), b ^ 2 - 1], ![(1 : R), (0 : R)]]).trace = -1 := by
    simp [Matrix.trace, Matrix.diag]
  have hdet : (Matrix.of ![![(-1 : R), b ^ 2 - 1], ![(1 : R), (0 : R)]]).det = 1 - b ^ 2 := by
    simp [Matrix.det_fin_two]
  rw [htr, hdet]
  ring

/-- Helper: trace of the sixth power of `Matrix.companionFinTwo t δ`. -/
private lemma trace_pow_six_companion {R : Type*} [CommRing R] (t δ : R) :
    (Matrix.companionFinTwo t δ ^ 6).trace =
      t ^ 6 - 6 * t ^ 4 * δ + 9 * t ^ 2 * δ ^ 2 - 2 * δ ^ 3 := by
  rw [trace_pow_six_fin_two, Matrix.companionFinTwo_trace, Matrix.companionFinTwo_det]

/-- Every multiple `6 * b` in `R` is a sum of traces of sixth powers of `2 × 2` matrices over `R`,
expressed via the explicit 7-family decomposition (13 sixth powers total) from the proof of the
trace criterion for sixth powers. -/
private lemma six_mul_mem_tracePowerSumAddSubmonoid_six_fin_two {R : Type*} [CommRing R] (b : R) :
    6 * b ∈ Matrix.tracePowerSumAddSubmonoid (Fin 2) R 6 := by
  let A₁ : Matrix (Fin 2) (Fin 2) R := Matrix.companionFinTwo 1 (-b)
  let A₂ : Matrix (Fin 2) (Fin 2) R := Matrix.companionFinTwo 0 b
  let A₃ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![(-1 : R), b ^ 2 - 1], ![(1 : R), (0 : R)]]
  let A₄ : Matrix (Fin 2) (Fin 2) R := Matrix.companionFinTwo (-b) (b ^ 2 - 1)
  let A₅ : Matrix (Fin 2) (Fin 2) R := Matrix.companionFinTwo 0 (b ^ 2)
  let A₆ : Matrix (Fin 2) (Fin 2) R := Matrix.companionFinTwo 0 1
  let A₇ : Matrix (Fin 2) (Fin 2) R := Matrix.companionFinTwo 1 0
  have hid :
      6 * b =
        (A₁ ^ 6).trace + (A₂ ^ 6).trace + 2 • (A₃ ^ 6).trace + (A₄ ^ 6).trace +
          3 • (A₅ ^ 6).trace + 4 • (A₆ ^ 6).trace + (A₇ ^ 6).trace := by
    dsimp [A₁, A₂, A₃, A₄, A₅, A₆, A₇]
    simp only [trace_pow_six_companion, trace_pow_six_aux_mat, nsmul_eq_mul]
    ring
  rw [hid]
  have hmem : ∀ A : Matrix (Fin 2) (Fin 2) R,
      (A ^ 6).trace ∈ Matrix.tracePowerSumAddSubmonoid (Fin 2) R 6 :=
    fun A ↦ Matrix.trace_pow_mem_tracePowerSumAddSubmonoid 6 A
  exact add_mem
    (add_mem
      (add_mem
        (add_mem
          (add_mem
            (add_mem (hmem A₁) (hmem A₂))
            (nsmul_mem (hmem A₃) 2))
          (hmem A₄))
        (nsmul_mem (hmem A₅) 3))
      (nsmul_mem (hmem A₆) 4))
    (hmem A₇)

/-- If `r (mod 6R)` belongs to `sixthTraceModSet R`, then `r` is a sum of traces of sixth powers
of `2 × 2` matrices over `R`. -/
private lemma mem_tracePowerSumAddSubmonoid_six_fin_two_of_mem_sixthTraceModSet
    {R : Type*} [CommRing R] {r : R}
    (hr : Ideal.Quotient.mk (Ideal.span {(6 : R)}) r ∈ sixthTraceModSet R) :
    r ∈ Matrix.tracePowerSumAddSubmonoid (Fin 2) R 6 := by
  rw [mk_mem_sixthTraceModSet_iff] at hr
  obtain ⟨x, y, z, b', hr_eq⟩ := hr
  let B₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![x, (0 : R)], ![(0 : R), (0 : R)]]
  let B₂ : Matrix (Fin 2) (Fin 2) R := Matrix.companionFinTwo 0 y
  let B₃ : Matrix (Fin 2) (Fin 2) R := Matrix.companionFinTwo 1 (-z + 1)
  let B₄ : Matrix (Fin 2) (Fin 2) R := Matrix.companionFinTwo 0 z
  let B₅ : Matrix (Fin 2) (Fin 2) R := Matrix.companionFinTwo 0 1
  have hid :
      r = (B₁ ^ 6).trace + (B₂ ^ 6).trace + (B₃ ^ 6).trace + (B₄ ^ 6).trace + (B₅ ^ 6).trace +
        6 * (z + b') := by
    rw [hr_eq]
    dsimp [B₁, B₂, B₃, B₄, B₅]
    rw [trace_pow_six_diag_single, trace_pow_six_companion, trace_pow_six_companion,
      trace_pow_six_companion, trace_pow_six_companion]
    ring
  rw [hid]
  have hmem : ∀ A : Matrix (Fin 2) (Fin 2) R,
      (A ^ 6).trace ∈ Matrix.tracePowerSumAddSubmonoid (Fin 2) R 6 :=
    fun A ↦ Matrix.trace_pow_mem_tracePowerSumAddSubmonoid 6 A
  exact add_mem
    (add_mem
      (add_mem
        (add_mem
          (add_mem (hmem B₁) (hmem B₂))
          (hmem B₃))
        (hmem B₄))
      (hmem B₅))
    (six_mul_mem_tracePowerSumAddSubmonoid_six_fin_two (z + b'))

/-- **Trace criterion for sums of sixth powers in `M₂(R)`**: over any commutative ring `R`, a
`2 × 2` matrix `M` is a sum of sixth powers in `M₂(R)` if and only if
`M.trace (mod 6R) ∈ sixthTraceModSet R`. -/
theorem mem_powerSumAddSubmonoid_six_fin_two_iff {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M ∈ Matrix.powerSumAddSubmonoid (Fin 2) R 6 ↔
      Ideal.Quotient.mk (Ideal.span {(6 : R)}) M.trace ∈ sixthTraceModSet R := by
  constructor
  · intro hM
    rw [Matrix.mem_powerSumAddSubmonoid_iff] at hM
    obtain ⟨l, rfl⟩ := hM
    have htr :
        Ideal.Quotient.mk (Ideal.span {(6 : R)}) ((l.map (· ^ 6)).sum).trace =
          (l.map fun A ↦ Ideal.Quotient.mk (Ideal.span {(6 : R)}) (A ^ 6).trace).sum := by
      induction l with
      | nil => simp
      | cons A l ih => simp only [List.map_cons, List.sum_cons, Matrix.trace_add, map_add, ih]
    rw [htr, ← mem_sixthTraceModSubgroup_iff]
    refine list_sum_mem ?_
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨A, _, rfl⟩ := hy
    exact trace_pow_six_mem_sixthTraceModSet A
  · intro hM
    rw [Matrix.mem_powerSumAddSubmonoid_iff_trace_mem (by omega : 2 ≤ 2) (by omega : 2 ≤ 6) M]
    exact mem_tracePowerSumAddSubmonoid_six_fin_two_of_mem_sixthTraceModSet hM

/-- **Sufficient trace criterion for sums of sixth powers in `Mₙ(R)` (`n ≥ 2`)**: if
`M.trace (mod 6R) ∈ sixthTraceModSet R`, then `M` is a sum of sixth powers in `Mₙ(R)`. -/
theorem mem_powerSumAddSubmonoid_six_of_mem_sixthTraceModSet {R : Type*} [CommRing R]
    {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) R)
    (hM : Ideal.Quotient.mk (Ideal.span {(6 : R)}) M.trace ∈ sixthTraceModSet R) :
    M ∈ Matrix.powerSumAddSubmonoid (Fin n) R 6 := by
  have htr2 : M.trace ∈ Matrix.tracePowerSumAddSubmonoid (Fin 2) R 6 :=
    mem_tracePowerSumAddSubmonoid_six_fin_two_of_mem_sixthTraceModSet hM
  rw [Matrix.mem_tracePowerSumAddSubmonoid_iff] at htr2
  obtain ⟨l, hl⟩ := htr2
  have htrn : M.trace ∈ Matrix.tracePowerSumAddSubmonoid (Fin n) R 6 := by
    rw [Matrix.mem_tracePowerSumAddSubmonoid_iff]
    refine ⟨l.map (Matrix.embedBlock hn), ?_⟩
    rw [hl, List.map_map]
    congr 1
    refine List.map_congr_left fun A _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Matrix.embedBlock_pow hn A (by omega : 1 ≤ 6), Matrix.embedBlock_trace]
  exact (Matrix.mem_powerSumAddSubmonoid_iff_trace_mem hn (by omega : 2 ≤ 6) M).mpr htrn

end Papers.arxiv_2012_13855
