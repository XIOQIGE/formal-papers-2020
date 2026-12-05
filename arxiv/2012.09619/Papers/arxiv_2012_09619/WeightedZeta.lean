module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Komatsu, Norio Konno, Iwao Sato, "A
   Characteristic Polynomial for The Transition Probability Matrix of A Correlated Random Walk
   on A Graph", arXiv:2012.09619, https://arxiv.org/abs/2012.09619v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GroverWalk
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Ihara Zeta Functions and Generalized Weighted Zeta Functions of Graphs

Formalizes the graph zeta-function preliminaries from Section 2 of Komatsu, Konno, and Sato
(`arXiv:2012.09619`):
1. Dart walks, closed walks, inverse walks, backtracking-free walks, reduced cycles, prime cycles,
   cyclic equivalence classes, and partial Ihara zeta products (`DartWalk`, `IsBacktrackFree`,
   `IsReducedCycle`, `IsPrimeCycle`, `cycleSetoid`, `PrimeReducedCycleClass`,
   `iharaZetaReciprocalPartial`, `iharaZetaPartial`).
2. Edge adjacency matrix `edgeAdjMatrix`, Hashimoto edge matrix `edgeMatrix` (`B - J₀`, proved
   equal to `edgeAdjMatrix G - G.dartReversal.map (algebraMap ℝ R)`), degree matrix `degMatrix`,
   and canonical edge-symmetric products `edgeSymmProd` over `G.edgeSet`.
3. Generalized weighted zeta kernel `weightedZetaKernel`, matrix `weightedZetaMatrix` (`M(θ)`),
   vertex-indexed weighted adjacency and degree matrices `weightedZetaAdjMatrix` (`A_G(θ)`) and
   `weightedZetaDegMatrix` (`D_G(θ)`), cleared-denominator polynomial counterparts, and the
   Ide–Ishikawa–Morita–Sato–Segawa determinant formula (`thm_weightedZeta_det` and
   `thm_weightedZeta_det_cleared`).
4. The Hashimoto–Bass determinant formula (`thm_ihara_bass_det` and `thm_ihara_bass_det_cleared`)
   obtained as the uniform-weight specialization `τ = 1, μ = 1`.

## Main declarations

- `Papers.arxiv_2012_09619.DartWalk`, `Papers.arxiv_2012_09619.IsBacktrackFree`,
  `Papers.arxiv_2012_09619.IsReducedCycle`, `Papers.arxiv_2012_09619.IsPrimeCycle`,
  `Papers.arxiv_2012_09619.cycleSetoid`, `Papers.arxiv_2012_09619.CycleClass`,
  `Papers.arxiv_2012_09619.PrimeReducedCycleClass`,
  `Papers.arxiv_2012_09619.iharaZetaReciprocalPartial`,
  `Papers.arxiv_2012_09619.iharaZetaPartial`.
- `Papers.arxiv_2012_09619.edgeAdjMatrix`, `Papers.arxiv_2012_09619.edgeMatrix`,
  `Papers.arxiv_2012_09619.edgeMatrix_eq_sub_dartReversal`,
  `Papers.arxiv_2012_09619.degMatrix`, `Papers.arxiv_2012_09619.edgeSymmProd`,
  `Papers.arxiv_2012_09619.edgeSymmProd_eq_prod_orientation`.
- `Papers.arxiv_2012_09619.weightedZetaKernel`, `Papers.arxiv_2012_09619.weightedZetaMatrix`,
  `Papers.arxiv_2012_09619.weightedZetaAdjMatrix`,
  `Papers.arxiv_2012_09619.weightedZetaDegMatrix`,
  `Papers.arxiv_2012_09619.weightedZetaAdjMatrixCleared`,
  `Papers.arxiv_2012_09619.weightedZetaDegMatrixCleared`,
  `Papers.arxiv_2012_09619.thm_weightedZeta_det`,
  `Papers.arxiv_2012_09619.thm_weightedZeta_det_cleared`.
- `Papers.arxiv_2012_09619.thm_ihara_bass_det_cleared`,
  `Papers.arxiv_2012_09619.thm_ihara_bass_det`.

## Source correspondence

Corresponds to Section 2 (`\section{Preliminaries}`, lines 119–273) of
`main.tex` (`arXiv:2012.09619`):
- Section 2.1 (`\subsection{Zeta functions of graphs}`): `DartWalk`, `IsBacktrackFree`,
  `IsReducedCycle`, `IsPrimeCycle`, `iharaZetaPartial`, `edgeAdjMatrix`, `edgeMatrix`,
  `degMatrix`, and Theorem 1 (`thm_ihara_bass_det`, `thm_ihara_bass_det_cleared`).
- Section 2.2 (`\subsection{The generalized weighted zeta functions of a graph}`):
  `weightedZetaKernel`, `weightedZetaMatrix`, `weightedZetaAdjMatrix`, `weightedZetaDegMatrix`,
  `edgeSymmProd`, and Theorem 2 (`thm_weightedZeta_det`, `thm_weightedZeta_det_cleared`).

## Formalization Notes

None.
-/

public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2012_09619

/-! ### 1. Dart Walks, Cycles, Primitivity, and Partial Ihara Zeta Product -/

section Cycles

variable {V : Type*} {G : SimpleGraph V}

/-- A nonempty coherent sequence of darts `P = (e₁, ..., eₙ)` in a simple graph `G`, satisfying
`eᵢ.snd = eᵢ₊₁.fst` for every consecutive pair of darts. -/
structure DartWalk (G : SimpleGraph V) where
  /-- The underlying nonempty list of darts. -/
  arcs : List G.Dart
  /-- A dart walk has positive length (`arcs ≠ []`). -/
  nonempty : arcs ≠ []
  /-- Consecutive darts meet head-to-tail: `t(eᵢ) = o(eᵢ₊₁)`. -/
  coherent : ∀ (i : ℕ) (hi : i + 1 < arcs.length), arcs[i].snd = arcs[i + 1].fst

@[ext]
theorem DartWalk.ext {P Q : DartWalk G} (h : P.arcs = Q.arcs) : P = Q := by
  cases P
  cases Q
  subst h
  rfl

/-- The length `|P|` of a dart walk, equal to the number of darts in `P.arcs`. -/
def DartWalk.length (P : DartWalk G) : ℕ := P.arcs.length

/-- Definitional expansion of `DartWalk.length`. -/
theorem DartWalk.length_def (P : DartWalk G) : P.length = P.arcs.length := by rfl

/-- The length of every dart walk is positive. -/
theorem DartWalk.length_pos (P : DartWalk G) : 0 < P.length :=
  List.length_pos_iff_ne_nil.mpr P.nonempty

/-- The origin vertex `o(P) = o(e₁)` of a dart walk. -/
def DartWalk.origin (P : DartWalk G) : V := (P.arcs.head P.nonempty).fst

/-- Definitional expansion of `DartWalk.origin`. -/
theorem DartWalk.origin_def (P : DartWalk G) : P.origin = (P.arcs.head P.nonempty).fst := by rfl

/-- The terminus vertex `t(P) = t(eₙ)` of a dart walk. -/
def DartWalk.terminus (P : DartWalk G) : V := (P.arcs.getLast P.nonempty).snd

/-- Definitional expansion of `DartWalk.terminus`. -/
theorem DartWalk.terminus_def (P : DartWalk G) : P.terminus = (P.arcs.getLast P.nonempty).snd := by
  rfl

/-- A dart walk is closed (a cycle / closed path) if its origin equals its terminus. -/
def DartWalk.IsClosed (P : DartWalk G) : Prop := P.origin = P.terminus

/-- Definitional expansion of `DartWalk.IsClosed`. -/
theorem DartWalk.isClosed_def (P : DartWalk G) : P.IsClosed ↔ P.origin = P.terminus := Iff.rfl

/-- The inverse walk `P⁻¹ = (eₙ⁻¹, ..., e₁⁻¹)` obtained by reversing `P.arcs` and inverting each
dart. -/
def DartWalk.reverse (P : DartWalk G) : DartWalk G where
  arcs := P.arcs.reverse.map Dart.symm
  nonempty := by simp [P.nonempty]
  coherent i hi := by
    simp only [List.length_map, List.length_reverse] at hi
    simp only [List.getElem_map, List.getElem_reverse, Dart.fst_symm]
    have hj : P.arcs.length - 1 - (i + 1) + 1 < P.arcs.length := by omega
    have hcoh := P.coherent (P.arcs.length - 1 - (i + 1)) hj
    have hget : P.arcs[P.arcs.length - 1 - (i + 1) + 1] = P.arcs[P.arcs.length - 1 - i] := by
      congr 1
      omega
    exact (congrArg (fun d : G.Dart ↦ d.fst) hget.symm).trans hcoh.symm

@[simp]
theorem DartWalk.arcs_reverse (P : DartWalk G) :
    P.reverse.arcs = P.arcs.reverse.map Dart.symm := by rfl

@[simp]
theorem DartWalk.length_reverse (P : DartWalk G) : P.reverse.length = P.length := by
  simp [DartWalk.length_def]

/-- Concatenation of two dart walks `P` and `Q` when `P.terminus = Q.origin`. -/
def DartWalk.append (P Q : DartWalk G) (h : P.terminus = Q.origin) : DartWalk G where
  arcs := P.arcs ++ Q.arcs
  nonempty := List.append_ne_nil_of_left_ne_nil P.nonempty Q.arcs
  coherent i hi := by
    rw [List.length_append] at hi
    by_cases h1 : i + 1 < P.arcs.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact P.coherent i h1
    · by_cases h2 : i < P.arcs.length
      · have heq : i + 1 = P.arcs.length := by omega
        have hi_eq : i = P.arcs.length - 1 := by omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        have hlast : P.arcs[i] = P.arcs.getLast P.nonempty := by
          simp [List.getLast_eq_getElem, hi_eq]
        have hhead : Q.arcs[i + 1 - P.arcs.length] = Q.arcs.head Q.nonempty := by
          simp [List.head_eq_getElem, heq]
        rw [hlast, hhead]
        exact h
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hj : i - P.arcs.length + 1 < Q.arcs.length := by omega
        have hcoh := Q.coherent (i - P.arcs.length) hj
        have hget : Q.arcs[i - P.arcs.length + 1] = Q.arcs[i + 1 - P.arcs.length] := by
          congr 1
          omega
        exact hcoh.trans (congrArg (fun d : G.Dart ↦ d.fst) hget)

@[simp]
theorem DartWalk.arcs_append (P Q : DartWalk G) (h : P.terminus = Q.origin) :
    (P.append Q h).arcs = P.arcs ++ Q.arcs := by rfl

@[simp]
theorem DartWalk.origin_append (P Q : DartWalk G) (h : P.terminus = Q.origin) :
    (P.append Q h).origin = P.origin := by
  simp [DartWalk.origin, DartWalk.append, List.head_append_of_ne_nil P.nonempty]

@[simp]
theorem DartWalk.terminus_append (P Q : DartWalk G) (h : P.terminus = Q.origin) :
    (P.append Q h).terminus = Q.terminus := by
  simp [DartWalk.terminus, DartWalk.append, List.getLast_append_of_ne_nil _ Q.nonempty]

private def DartWalk.powSuccAux (C : DartWalk G) (hclosed : C.IsClosed) :
    ℕ → { P : DartWalk G // P.origin = C.origin ∧ P.terminus = C.terminus }
  | 0 => ⟨C, rfl, rfl⟩
  | k + 1 =>
    let prev := DartWalk.powSuccAux C hclosed k
    ⟨prev.1.append C (prev.2.2.trans (Eq.symm hclosed)), by simp [prev.2.1], by simp⟩

private theorem DartWalk.arcs_powSuccAux (C : DartWalk G) (hclosed : C.IsClosed) (k : ℕ) :
    (DartWalk.powSuccAux C hclosed k).1.arcs = (List.replicate (k + 1) C.arcs).flatten := by
  induction k with
  | zero => simp [DartWalk.powSuccAux]
  | succ k ih =>
    simp only [DartWalk.powSuccAux, DartWalk.arcs_append, ih]
    have hrep (m : ℕ) : (List.replicate m C.arcs).flatten ++ C.arcs =
        (List.replicate (m + 1) C.arcs).flatten := by
      induction m with
      | zero => simp
      | succ m ihm => simp [List.replicate_succ, List.append_assoc, ihm]
    exact hrep (k + 1)

/-- The `r`-fold repetition `Cʳ` (`0 < r`) of a closed dart walk `C`. -/
def DartWalk.pow (C : DartWalk G) (hclosed : C.IsClosed) (r : ℕ) (_hr : 0 < r) : DartWalk G :=
  (DartWalk.powSuccAux C hclosed (r - 1)).1

@[simp]
theorem DartWalk.arcs_pow (C : DartWalk G) (hclosed : C.IsClosed) (r : ℕ) (hr : 0 < r) :
    (C.pow hclosed r hr).arcs = (List.replicate r C.arcs).flatten := by
  rw [DartWalk.pow, DartWalk.arcs_powSuccAux, Nat.sub_add_cancel hr]

@[simp]
theorem DartWalk.length_pow (C : DartWalk G) (hclosed : C.IsClosed) (r : ℕ) (hr : 0 < r) :
    (C.pow hclosed r hr).length = r * C.length := by
  simp [DartWalk.length_def, List.length_flatten, List.map_replicate, List.sum_replicate]

@[simp]
theorem DartWalk.origin_pow (C : DartWalk G) (hclosed : C.IsClosed) (r : ℕ) (hr : 0 < r) :
    (C.pow hclosed r hr).origin = C.origin :=
  (DartWalk.powSuccAux C hclosed (r - 1)).2.1

@[simp]
theorem DartWalk.terminus_pow (C : DartWalk G) (hclosed : C.IsClosed) (r : ℕ) (hr : 0 < r) :
    (C.pow hclosed r hr).terminus = C.terminus :=
  (DartWalk.powSuccAux C hclosed (r - 1)).2.2

/-- The square `C²` of a closed dart walk `C`. -/
def DartWalk.sq (C : DartWalk G) (hclosed : C.IsClosed) : DartWalk G :=
  C.append C (Eq.symm hclosed)

/-- Definitional expansion of `DartWalk.sq`. -/
theorem DartWalk.sq_def (C : DartWalk G) (hclosed : C.IsClosed) :
    C.sq hclosed = C.append C (Eq.symm (C.isClosed_def.mp hclosed)) := by rfl

@[simp]
theorem DartWalk.arcs_sq (C : DartWalk G) (hclosed : C.IsClosed) :
    (C.sq hclosed).arcs = C.arcs ++ C.arcs := by rfl

/-- A dart walk `P = (e₁, ..., eₙ)` is backtracking-free if `eᵢ₊₁ ≠ eᵢ⁻¹` for all
`1 ≤ i ≤ n - 1`. -/
def IsBacktrackFree (P : DartWalk G) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < P.arcs.length), P.arcs[i + 1] ≠ P.arcs[i].symm

/-- Definitional expansion of `IsBacktrackFree`. -/
theorem isBacktrackFree_def (P : DartWalk G) :
    IsBacktrackFree P ↔
      ∀ (i : ℕ) (hi : i + 1 < P.arcs.length), P.arcs[i + 1] ≠ P.arcs[i].symm :=
  Iff.rfl

/-- A dart walk `C` is a reduced cycle if `C` is closed and both `C` and `C²` are
backtracking-free. -/
def IsReducedCycle (C : DartWalk G) : Prop :=
  ∃ h : C.IsClosed, IsBacktrackFree C ∧ IsBacktrackFree (C.sq h)

/-- A closed dart walk `C` is reduced iff `C` has no internal backtracking and its first dart is
not the inverse of its last dart. -/
theorem isReducedCycle_iff (C : DartWalk G) :
    IsReducedCycle C ↔
      C.IsClosed ∧ IsBacktrackFree C ∧
        C.arcs.head C.nonempty ≠ (C.arcs.getLast C.nonempty).symm := by
  constructor
  · rintro ⟨hclosed, hbf, hsq⟩
    refine ⟨hclosed, hbf, ?_⟩
    have hlen : 0 < C.arcs.length := C.length_pos
    have hi : (C.arcs.length - 1) + 1 < (C.sq hclosed).arcs.length := by
      simp only [DartWalk.arcs_sq, List.length_append]
      omega
    have hstep := hsq (C.arcs.length - 1) hi
    have h1 : (C.sq hclosed).arcs[C.arcs.length - 1] = C.arcs.getLast C.nonempty := by
      simp only [DartWalk.arcs_sq]
      rw [List.getElem_append_left (by omega : C.arcs.length - 1 < C.arcs.length),
        List.getLast_eq_getElem]
    have h2 : (C.sq hclosed).arcs[(C.arcs.length - 1) + 1] = C.arcs.head C.nonempty := by
      have heq : (C.arcs.length - 1) + 1 = C.arcs.length := by omega
      simp only [DartWalk.arcs_sq]
      rw [List.getElem_append_right (by omega : C.arcs.length ≤ (C.arcs.length - 1) + 1)]
      simp [heq, List.head_eq_getElem]
    rwa [h1, h2] at hstep
  · rintro ⟨hclosed, hbf, hwrap⟩
    refine ⟨hclosed, hbf, fun i hi ↦ ?_⟩
    simp only [DartWalk.arcs_sq, List.length_append] at hi ⊢
    by_cases h1 : i + 1 < C.arcs.length
    · rw [List.getElem_append_left h1, List.getElem_append_left (by omega : i < C.arcs.length)]
      exact hbf i h1
    · by_cases h2 : i < C.arcs.length
      · have heq : i + 1 = C.arcs.length := by omega
        have hi_eq : i = C.arcs.length - 1 := by omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        have hlast : C.arcs[i] = C.arcs.getLast C.nonempty := by
          simp [List.getLast_eq_getElem, hi_eq]
        have hhead : C.arcs[i + 1 - C.arcs.length] = C.arcs.head C.nonempty := by
          simp [List.head_eq_getElem, heq]
        rw [hlast, hhead]
        exact hwrap
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hj : i - C.arcs.length + 1 < C.arcs.length := by omega
        have hstep := hbf (i - C.arcs.length) hj
        have hget : C.arcs[i - C.arcs.length + 1] = C.arcs[i + 1 - C.arcs.length] := by
          congr 1
          omega
        exact fun h ↦ hstep (hget.trans h)

/-- A dart walk `C` is a prime cycle if `C` is closed and is not a nontrivial power `Bʳ` (`2 ≤ r`)
of any closed dart walk `B`. -/
def IsPrimeCycle (C : DartWalk G) : Prop :=
  C.IsClosed ∧
    ∀ (B : DartWalk G) (hB : B.IsClosed) (r : ℕ) (hr : 2 ≤ r),
      C ≠ B.pow hB r (by omega)

/-- Definitional characterization of `IsPrimeCycle`. -/
theorem isPrimeCycle_iff (C : DartWalk G) :
    IsPrimeCycle C ↔
      C.IsClosed ∧
        ∀ (B : DartWalk G) (hB : B.IsClosed) (r : ℕ) (hr : 2 ≤ r),
          C ≠ B.pow hB r (by omega) :=
  Iff.rfl

/-- Cyclic shift equivalence on dart walks: `C₁ ~ C₂` iff `C₂.arcs` is a cyclic rotation of
`C₁.arcs`. -/
def cycleSetoid (G : SimpleGraph V) : Setoid (DartWalk G) where
  r C₁ C₂ := List.IsRotated C₁.arcs C₂.arcs
  iseqv := ⟨fun C ↦ List.IsRotated.refl C.arcs,
            fun h ↦ h.symm,
            fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Definitional expansion of `(cycleSetoid G).r`. -/
theorem cycleSetoid_r (C₁ C₂ : DartWalk G) :
    (cycleSetoid G).r C₁ C₂ ↔ List.IsRotated C₁.arcs C₂.arcs :=
  Iff.rfl

/-- Cyclic equivalence classes of dart walks in `G`. -/
abbrev CycleClass (G : SimpleGraph V) : Type _ := Quotient (cycleSetoid G)

/-- The well-defined length `|[C]|` of a cyclic equivalence class of dart walks. -/
def CycleClass.length (q : CycleClass G) : ℕ :=
  Quotient.lift DartWalk.length (fun _ _ h ↦ by
    rcases h with ⟨k, hk⟩
    simpa [DartWalk.length_def] using congrArg List.length hk) q

@[simp]
theorem CycleClass.length_mk (C : DartWalk G) :
    CycleClass.length (Quotient.mk (cycleSetoid G) C) = C.length := by rfl

/-- Cyclic equivalence classes represented by prime, reduced cycles of `G`. -/
abbrev PrimeReducedCycleClass (G : SimpleGraph V) : Type _ :=
  { q : CycleClass G //
      ∃ C : DartWalk G, Quotient.mk (cycleSetoid G) C = q ∧ IsReducedCycle C ∧ IsPrimeCycle C }

/-- Finite partial product for the reciprocal Ihara zeta polynomial `∏_{[C] ∈ S} (1 - u^{|C|})`
over a finite set `S` of prime, reduced cycle equivalence classes. -/
def iharaZetaReciprocalPartial (G : SimpleGraph V) {R : Type*} [CommRing R]
    (S : Finset (PrimeReducedCycleClass G)) (u : R) : R :=
  ∏ c ∈ S, (1 - u ^ c.1.length)

/-- Definitional expansion of `iharaZetaReciprocalPartial`. -/
theorem iharaZetaReciprocalPartial_def (G : SimpleGraph V) {R : Type*} [CommRing R]
    (S : Finset (PrimeReducedCycleClass G)) (u : R) :
    iharaZetaReciprocalPartial G S u = ∏ c ∈ S, (1 - u ^ c.1.length) := by rfl

/-- Finite partial product `∏_{[C] ∈ S} (1 - u^{|C|})⁻¹` for the Ihara zeta function over a field
`K`. -/
noncomputable def iharaZetaPartial (G : SimpleGraph V) {K : Type*} [Field K]
    (S : Finset (PrimeReducedCycleClass G)) (u : K) : K :=
  ∏ c ∈ S, (1 - u ^ c.1.length)⁻¹

/-- Definitional expansion of `iharaZetaPartial`. -/
theorem iharaZetaPartial_def (G : SimpleGraph V) {K : Type*} [Field K]
    (S : Finset (PrimeReducedCycleClass G)) (u : K) :
    iharaZetaPartial G S u = ∏ c ∈ S, (1 - u ^ c.1.length)⁻¹ := by rfl

end Cycles

/-! ### 2. Edge Adjacency, Edge Matrix, Degree Matrix, and Edge-Symmetric Product -/

section EdgeMatrices

variable {V : Type*} (G : SimpleGraph V)

/-- The directed edge (dart) adjacency matrix `B(G)` indexed by `G.Dart`, with entry `1` at
`(e, f)` when `e.snd = f.fst` (`t(e) = o(f)`) and `0` otherwise. -/
def edgeAdjMatrix [DecidableEq V] {R : Type*} [Zero R] [One R] : Matrix G.Dart G.Dart R :=
  Matrix.of fun e f ↦ if e.snd = f.fst then 1 else 0

/-- Definitional expansion of `edgeAdjMatrix`. -/
theorem edgeAdjMatrix_def [DecidableEq V] {R : Type*} [Zero R] [One R] :
    edgeAdjMatrix G = (Matrix.of fun e f ↦ if e.snd = f.fst then (1 : R) else 0) := by
  rfl

/-- Entrywise formula for `edgeAdjMatrix`. -/
@[simp, grind =]
theorem edgeAdjMatrix_apply [DecidableEq V] {R : Type*} [Zero R] [One R] (e f : G.Dart) :
    edgeAdjMatrix G e f = if e.snd = f.fst then (1 : R) else 0 := by
  rfl

/-- The Hashimoto edge matrix `B(G) - J₀(G)` indexed by `G.Dart`, with entry `(e, f)` equal to
`[e.snd = f.fst] - [f = e.symm]`. -/
def edgeMatrix [DecidableEq V] {R : Type*} [Ring R] : Matrix G.Dart G.Dart R :=
  edgeAdjMatrix G - Matrix.of fun e f ↦ if f = e.symm then 1 else 0

/-- Definitional expansion of `edgeMatrix`. -/
theorem edgeMatrix_def [DecidableEq V] {R : Type*} [Ring R] :
    edgeMatrix G =
      edgeAdjMatrix G - (Matrix.of fun e f ↦ if f = e.symm then (1 : R) else 0) := by
  rfl

/-- Entrywise formula for `edgeMatrix`. -/
@[simp, grind =]
theorem edgeMatrix_apply [DecidableEq V] {R : Type*} [Ring R] (e f : G.Dart) :
    edgeMatrix G e f = (if e.snd = f.fst then (1 : R) else 0) - (if f = e.symm then 1 else 0) := by
  rfl

/-- `edgeMatrix G` equals `edgeAdjMatrix G - G.dartReversal.map (algebraMap ℝ R)`. -/
theorem edgeMatrix_eq_sub_dartReversal [DecidableEq V] {R : Type*} [Ring R] [Algebra ℝ R] :
    edgeMatrix G = edgeAdjMatrix G - G.dartReversal.map (algebraMap ℝ R) := by
  ext e f
  have hiff : f = e.symm ↔ e = f.symm :=
    ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  simp only [edgeMatrix_apply, Matrix.sub_apply, Matrix.map_apply, G.dartReversal_apply, hiff]
  by_cases h1 : e.snd = f.fst <;> by_cases h2 : e = f.symm <;> simp [h1, h2]

/-- The diagonal vertex degree matrix `D_G` with `(v, v)` entry `(G.degree v : R)`. -/
def degMatrix [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    Matrix V V R :=
  Matrix.diagonal fun v ↦ (G.degree v : R)

/-- Definitional expansion of `degMatrix`. -/
theorem degMatrix_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    degMatrix G R = Matrix.diagonal fun v ↦ (G.degree v : R) := by rfl

/-- Entrywise formula for `degMatrix`. -/
@[simp, grind =]
theorem degMatrix_apply [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (R : Type*) [Semiring R]
    (u v : V) :
    degMatrix G R u v = if u = v then (G.degree u : R) else 0 := by
  rw [degMatrix_def, Matrix.diagonal_apply]

/-- Canonical lift of a dart-reversal symmetric function `f : G.Dart → R` to `Sym2 V` via
`Sym2.lift`. -/
def edgeLiftVal {R : Type*} [One R] [DecidableRel G.Adj]
    (f : G.Dart → R) (hf : ∀ d : G.Dart, f d = f d.symm) (s : Sym2 V) : R :=
  Sym2.lift
    ⟨fun u v ↦ if h : G.Adj u v then f ⟨(u, v), h⟩ else 1, fun u v ↦ by
      by_cases h : G.Adj u v
      · simp only [h, h.symm, ↓reduceDIte]
        exact hf ⟨(u, v), h⟩
      · have h' : ¬ G.Adj v u := fun hvu ↦ h hvu.symm
        simp [h, h']⟩
    s

/-- Evaluation of `edgeLiftVal` on the undirected edge `d.edge` of a dart `d`. -/
theorem edgeLiftVal_dart_edge {R : Type*} [One R] [DecidableRel G.Adj]
    (f : G.Dart → R) (hf : ∀ d : G.Dart, f d = f d.symm) (d : G.Dart) :
    edgeLiftVal G f hf d.edge = f d := by
  have hmk : d.edge = s(d.fst, d.snd) := rfl
  rw [hmk, edgeLiftVal, Sym2.lift_mk]
  simp only [d.adj, ↓reduceDIte]

/-- Evaluation of `edgeLiftVal` on an unordered pair `s(u, v)`. -/
theorem edgeLiftVal_mk {R : Type*} [One R] [DecidableRel G.Adj]
    (f : G.Dart → R) (hf : ∀ d : G.Dart, f d = f d.symm) (u v : V) :
    edgeLiftVal G f hf s(u, v) = if h : G.Adj u v then f ⟨(u, v), h⟩ else 1 := by
  rw [edgeLiftVal, Sym2.lift_mk]

/-- Canonical edge-symmetric product `∏_{e ∈ E(G)} f(e)` over `G.edgeSet` via `Sym2.lift` when
`f : G.Dart → R` is invariant under dart reversal (`∀ d, f d = f d.symm`), and `1` otherwise. -/
noncomputable def edgeSymmProd [Fintype V] [DecidableRel G.Adj] {R : Type*} [CommMonoid R]
    (f : G.Dart → R) : R := by
  classical
  exact if hf : ∀ d : G.Dart, f d = f d.symm then
    ∏ e : G.edgeSet, edgeLiftVal G f hf e.1
  else 1

/-- Definitional expansion of `edgeSymmProd` when `f` is invariant under `Dart.symm`. -/
theorem edgeSymmProd_def [Fintype V] [DecidableRel G.Adj] {R : Type*} [CommMonoid R]
    (f : G.Dart → R) (hf : ∀ d : G.Dart, f d = f d.symm) :
    edgeSymmProd G f = ∏ e : G.edgeSet, edgeLiftVal G f hf e.1 := by
  classical
  simp only [edgeSymmProd]
  exact dite_eq_left hf

/-- `edgeSymmProd G f` equals `∏ e : G.edgeSet, f (o e)` for any orientation section
`o : G.edgeSet → G.Dart` satisfying `∀ e, s((o e).fst, (o e).snd) = e.1`. -/
theorem edgeSymmProd_eq_prod_orientation [Fintype V] [DecidableRel G.Adj] {R : Type*}
    [CommMonoid R] (f : G.Dart → R) (hf : ∀ d : G.Dart, f d = f d.symm)
    (o : G.edgeSet → G.Dart) (ho : ∀ e : G.edgeSet, s((o e).fst, (o e).snd) = e.1) :
    edgeSymmProd G f = ∏ e : G.edgeSet, f (o e) := by
  rw [edgeSymmProd_def G f hf]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have he : (o e).edge = e.1 := ho e
  rw [← he, edgeLiftVal_dart_edge]

/-- Every simple graph admits an orientation section `o : G.edgeSet → G.Dart` choosing one dart
from each undirected edge. -/
theorem exists_orientation_section :
    ∃ o : G.edgeSet → G.Dart, ∀ e : G.edgeSet, s((o e).fst, (o e).snd) = e.1 := by
  have hex : ∀ e : G.edgeSet, ∃ d : G.Dart, s(d.fst, d.snd) = e.1 := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      exact ⟨⟨(u, v), hs⟩, rfl⟩
  exact ⟨fun e ↦ (hex e).choose, fun e ↦ (hex e).choose_spec⟩

/-- `edgeSymmProd` of a constant function `c` equals `c ^ G.edgeFinset.card`. -/
theorem edgeSymmProd_const [Fintype V] [DecidableRel G.Adj] {R : Type*} [CommMonoid R] (c : R) :
    edgeSymmProd G (fun _ : G.Dart ↦ c) = c ^ G.edgeFinset.card := by
  obtain ⟨o, ho⟩ := exists_orientation_section G
  rw [edgeSymmProd_eq_prod_orientation G (fun _ ↦ c) (fun _ ↦ rfl) o ho,
    Finset.prod_const, Finset.card_univ, SimpleGraph.card_edgeSet]

/-- Compatibility of `edgeSymmProd` with monoid homomorphisms. -/
theorem edgeSymmProd_map [Fintype V] [DecidableRel G.Adj] {R S : Type*} [CommMonoid R]
    [CommMonoid S] (φ : R →* S) (f : G.Dart → R) (hf : ∀ d : G.Dart, f d = f d.symm) :
    φ (edgeSymmProd G f) = edgeSymmProd G (φ ∘ f) := by
  obtain ⟨o, ho⟩ := exists_orientation_section G
  have hφf : ∀ d : G.Dart, (φ ∘ f) d = (φ ∘ f) d.symm := fun d ↦ congrArg φ (hf d)
  rw [edgeSymmProd_eq_prod_orientation G f hf o ho,
    edgeSymmProd_eq_prod_orientation G (φ ∘ f) hφf o ho, map_prod]
  rfl

/-- Over an integral domain, `edgeSymmProd G f ≠ 0` whenever `f` is dart-reversal symmetric and
nowhere zero on `G.Dart`. -/
theorem edgeSymmProd_ne_zero [Fintype V] [DecidableRel G.Adj] {R : Type*} [CommRing R]
    [NoZeroDivisors R] [Nontrivial R] (f : G.Dart → R) (hf : ∀ d : G.Dart, f d = f d.symm)
    (hne : ∀ d : G.Dart, f d ≠ 0) :
    edgeSymmProd G f ≠ 0 := by
  obtain ⟨o, ho⟩ := exists_orientation_section G
  rw [edgeSymmProd_eq_prod_orientation G f hf o ho]
  exact Finset.prod_ne_zero_iff.mpr fun e _ ↦ hne (o e)

end EdgeMatrices

/-! ### 3. Generalized Weighted Zeta Matrices and Determinant Formula (Theorem 2) -/

section WeightedZeta

variable {V : Type*} (G : SimpleGraph V)

/-- The generalized weighted zeta kernel `θ(e, f) = τ(f) δ_{t(e), o(f)} - μ(f) δ_{e⁻¹, f}` on
darts `e, f : G.Dart`. -/
def weightedZetaKernel [DecidableEq V] {G : SimpleGraph V} {R : Type*} [Ring R] (τ μ : G.Dart → R)
    (e f : G.Dart) : R :=
  (if e.snd = f.fst then τ f else 0) - (if f = e.symm then μ f else 0)

/-- Definitional expansion of `weightedZetaKernel`. -/
theorem weightedZetaKernel_def [DecidableEq V] {G : SimpleGraph V} {R : Type*} [Ring R]
    (τ μ : G.Dart → R) :
    weightedZetaKernel τ μ =
      fun e f ↦ (if e.snd = f.fst then τ f else 0) - (if f = e.symm then μ f else 0) := by rfl

/-- Entrywise formula for `weightedZetaKernel`. -/
@[simp, grind =]
theorem weightedZetaKernel_apply [DecidableEq V] {G : SimpleGraph V} {R : Type*} [Ring R]
    (τ μ : G.Dart → R) (e f : G.Dart) :
    weightedZetaKernel τ μ e f =
      (if e.snd = f.fst then τ f else 0) - (if f = e.symm then μ f else 0) := by rfl

/-- The generalized weighted zeta transition matrix `M(θ) = (θ(e, f))_{e, f ∈ D(G)}`. -/
def weightedZetaMatrix [DecidableEq V] {R : Type*} [Ring R] (τ μ : G.Dart → R) :
    Matrix G.Dart G.Dart R :=
  Matrix.of (weightedZetaKernel τ μ)

/-- Definitional expansion of `weightedZetaMatrix`. -/
theorem weightedZetaMatrix_def [DecidableEq V] {R : Type*} [Ring R] (τ μ : G.Dart → R) :
    weightedZetaMatrix G τ μ = Matrix.of (weightedZetaKernel τ μ) := by rfl

/-- Entrywise formula for `weightedZetaMatrix`. -/
@[simp, grind =]
theorem weightedZetaMatrix_apply [DecidableEq V] {R : Type*} [Ring R] (τ μ : G.Dart → R)
    (e f : G.Dart) :
    weightedZetaMatrix G τ μ e f =
      (if e.snd = f.fst then τ f else 0) - (if f = e.symm then μ f else 0) := by rfl

/-- At uniform weights `τ = 1` and `μ = 1`, `weightedZetaMatrix G 1 1` coincides with the
Hashimoto edge matrix `edgeMatrix G`. -/
theorem weightedZetaMatrix_one_one [DecidableEq V] {R : Type*} [Ring R] :
    weightedZetaMatrix G (fun _ : G.Dart ↦ (1 : R)) (fun _ : G.Dart ↦ (1 : R)) = edgeMatrix G := by
  ext e f
  simp

/-- The vertex-indexed weighted adjacency matrix `A_G(θ)` with `(v, w)` entry
`τ(e) / (1 - u² μ(e) μ(e⁻¹))` when `e = (v, w) ∈ D(G)` and `0` otherwise. -/
noncomputable def weightedZetaAdjMatrix [DecidableRel G.Adj] {K : Type*} [Field K]
    (τ μ : G.Dart → K) (u : K) : Matrix V V K :=
  Matrix.of fun v w ↦
    if hadj : G.Adj v w then
      let e : G.Dart := ⟨(v, w), hadj⟩
      τ e / (1 - u ^ 2 * μ e * μ e.symm)
    else 0

/-- Definitional expansion of `weightedZetaAdjMatrix`. -/
theorem weightedZetaAdjMatrix_def [DecidableRel G.Adj] {K : Type*} [Field K]
    (τ μ : G.Dart → K) (u : K) :
    weightedZetaAdjMatrix G τ μ u =
      Matrix.of fun v w ↦
        if hadj : G.Adj v w then
          let e : G.Dart := ⟨(v, w), hadj⟩
          τ e / (1 - u ^ 2 * μ e * μ e.symm)
        else 0 := by rfl

/-- Entrywise formula for `weightedZetaAdjMatrix`. -/
@[simp, grind =]
theorem weightedZetaAdjMatrix_apply [DecidableRel G.Adj] {K : Type*} [Field K]
    (τ μ : G.Dart → K) (u : K) (v w : V) :
    weightedZetaAdjMatrix G τ μ u v w =
      if hadj : G.Adj v w then
        let e : G.Dart := ⟨(v, w), hadj⟩
        τ e / (1 - u ^ 2 * μ e * μ e.symm)
      else 0 := by rfl

/-- The diagonal vertex-indexed weighted degree matrix `D_G(θ)` with `(v, v)` entry
`∑_{o(e) = v} τ(e) μ(e⁻¹) / (1 - u² μ(e) μ(e⁻¹))`. -/
noncomputable def weightedZetaDegMatrix [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {K : Type*} [Field K] (τ μ : G.Dart → K) (u : K) : Matrix V V K :=
  Matrix.diagonal fun v ↦
    ∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.fst = v),
      τ e * μ e.symm / (1 - u ^ 2 * μ e * μ e.symm)

/-- Definitional expansion of `weightedZetaDegMatrix`. -/
theorem weightedZetaDegMatrix_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {K : Type*} [Field K] (τ μ : G.Dart → K) (u : K) :
    weightedZetaDegMatrix G τ μ u =
      Matrix.diagonal fun v ↦
        ∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.fst = v),
          τ e * μ e.symm / (1 - u ^ 2 * μ e * μ e.symm) := by rfl

/-- Entrywise formula for `weightedZetaDegMatrix`. -/
@[simp, grind =]
theorem weightedZetaDegMatrix_apply [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {K : Type*} [Field K] (τ μ : G.Dart → K) (u : K) (v w : V) :
    weightedZetaDegMatrix G τ μ u v w =
      if v = w then
        ∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.fst = v),
          τ e * μ e.symm / (1 - u ^ 2 * μ e * μ e.symm)
      else 0 := by
  rw [weightedZetaDegMatrix_def, Matrix.diagonal_apply]

/-- Dart-reversal symmetry of the edge factor `1 - u² μ(d) μ(d⁻¹)`. -/
theorem edgeWeight_symm {R : Type*} [CommRing R] (μ : G.Dart → R) (u : R) (d : G.Dart) :
    1 - u ^ 2 * μ d * μ d.symm = 1 - u ^ 2 * μ d.symm * μ d.symm.symm := by
  simp only [Dart.symm_symm]
  ring

/-- Product of `1 - u² μ(s) μ(s⁻¹)` over all undirected edges `s ∈ E(G)` distinct from `e.edge`. -/
noncomputable def edgeCofactorProd [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {R : Type*}
    [CommRing R] (μ : G.Dart → R) (u : R) (e : G.Dart) : R :=
  ∏ s ∈ Finset.univ.erase (⟨e.edge, e.edge_mem⟩ : G.edgeSet),
    edgeLiftVal G (fun d ↦ 1 - u ^ 2 * μ d * μ d.symm) (edgeWeight_symm G μ u) s.1

/-- Definitional expansion of `edgeCofactorProd`. -/
theorem edgeCofactorProd_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {R : Type*}
    [CommRing R] (μ : G.Dart → R) (u : R) (e : G.Dart) :
    edgeCofactorProd G μ u e =
      ∏ s ∈ Finset.univ.erase (⟨e.edge, e.edge_mem⟩ : G.edgeSet),
        edgeLiftVal G (fun d ↦ 1 - u ^ 2 * μ d * μ d.symm) (edgeWeight_symm G μ u) s.1 := by rfl

private theorem mul_edgeCofactorProd [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {R : Type*}
    [CommRing R] (μ : G.Dart → R) (u : R) (e : G.Dart) :
    (1 - u ^ 2 * μ e * μ e.symm) * edgeCofactorProd G μ u e =
      edgeSymmProd G (fun d ↦ 1 - u ^ 2 * μ d * μ d.symm) := by
  rw [edgeSymmProd_def G _ (edgeWeight_symm G μ u), edgeCofactorProd,
    ← edgeLiftVal_dart_edge G _ (edgeWeight_symm G μ u) e]
  exact Finset.mul_prod_erase Finset.univ
    (fun s : G.edgeSet ↦
      edgeLiftVal G (fun d ↦ 1 - u ^ 2 * μ d * μ d.symm) (edgeWeight_symm G μ u) s.1)
    (Finset.mem_univ (⟨e.edge, e.edge_mem⟩ : G.edgeSet))

/-- Denominator-cleared weighted adjacency matrix over an arbitrary commutative ring `R`, equal
to `(edgeSymmProd G (fun e ↦ 1 - u² μ(e) μ(e⁻¹))) • weightedZetaAdjMatrix G τ μ u` over a field. -/
noncomputable def weightedZetaAdjMatrixCleared [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (τ μ : G.Dart → R) (u : R) : Matrix V V R :=
  Matrix.of fun v w ↦
    if hadj : G.Adj v w then
      let e : G.Dart := ⟨(v, w), hadj⟩
      τ e * edgeCofactorProd G μ u e
    else 0

/-- Definitional expansion of `weightedZetaAdjMatrixCleared`. -/
theorem weightedZetaAdjMatrixCleared_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (τ μ : G.Dart → R) (u : R) :
    weightedZetaAdjMatrixCleared G τ μ u =
      Matrix.of fun v w ↦
        if hadj : G.Adj v w then
          let e : G.Dart := ⟨(v, w), hadj⟩
          τ e * edgeCofactorProd G μ u e
        else 0 := by rfl

/-- Entrywise formula for `weightedZetaAdjMatrixCleared`. -/
@[simp, grind =]
theorem weightedZetaAdjMatrixCleared_apply [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (τ μ : G.Dart → R) (u : R) (v w : V) :
    weightedZetaAdjMatrixCleared G τ μ u v w =
      if hadj : G.Adj v w then
        let e : G.Dart := ⟨(v, w), hadj⟩
        τ e * edgeCofactorProd G μ u e
      else 0 := by rfl

/-- Denominator-cleared weighted degree matrix over an arbitrary commutative ring `R`, equal
to `(edgeSymmProd G (fun e ↦ 1 - u² μ(e) μ(e⁻¹))) • weightedZetaDegMatrix G τ μ u` over a field. -/
noncomputable def weightedZetaDegMatrixCleared [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (τ μ : G.Dart → R) (u : R) : Matrix V V R :=
  Matrix.diagonal fun v ↦
    ∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.fst = v),
      τ e * μ e.symm * edgeCofactorProd G μ u e

/-- Definitional expansion of `weightedZetaDegMatrixCleared`. -/
theorem weightedZetaDegMatrixCleared_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (τ μ : G.Dart → R) (u : R) :
    weightedZetaDegMatrixCleared G τ μ u =
      Matrix.diagonal fun v ↦
        ∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.fst = v),
          τ e * μ e.symm * edgeCofactorProd G μ u e := by rfl

/-- Entrywise formula for `weightedZetaDegMatrixCleared`. -/
@[simp, grind =]
theorem weightedZetaDegMatrixCleared_apply [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (τ μ : G.Dart → R) (u : R) (v w : V) :
    weightedZetaDegMatrixCleared G τ μ u v w =
      if v = w then
        ∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.fst = v),
          τ e * μ e.symm * edgeCofactorProd G μ u e
      else 0 := by
  rw [weightedZetaDegMatrixCleared_def, Matrix.diagonal_apply]

private def weightedZetaOutMatrix [DecidableEq V] (R : Type*) [Zero R] [One R] :
    Matrix G.Dart V R :=
  Matrix.of fun e v ↦ if e.snd = v then 1 else 0

private def weightedZetaInMatrix [DecidableEq V] {R : Type*} [Zero R] (τ : G.Dart → R) :
    Matrix G.Dart V R :=
  Matrix.of fun f v ↦ if f.fst = v then τ f else 0

private def weightedZetaRevMatrix [DecidableEq V] {R : Type*} [Zero R] (μ : G.Dart → R) :
    Matrix G.Dart G.Dart R :=
  Matrix.of fun e f ↦ if f = e.symm then μ f else 0

private theorem weightedZetaMatrix_eq_sub [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]
    (τ μ : G.Dart → R) :
    weightedZetaMatrix G τ μ =
      weightedZetaOutMatrix G R * (weightedZetaInMatrix G τ)ᵀ - weightedZetaRevMatrix G μ := by
  ext e f
  simp only [weightedZetaMatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    weightedZetaOutMatrix, weightedZetaInMatrix, weightedZetaRevMatrix, Matrix.of_apply]
  have hsum :
      (∑ v : V, (if e.snd = v then (1 : R) else 0) * (if f.fst = v then τ f else 0)) =
        (if e.snd = e.snd then (1 : R) else 0) * (if f.fst = e.snd then τ f else 0) :=
    Finset.sum_eq_single e.snd
      (fun v _ hv ↦ by simp [Ne.symm hv])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsum]
  simp only [↓reduceIte, one_mul, eq_comm]

private theorem one_add_smul_rev_mul_one_sub_smul_rev [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {R : Type*} [CommRing R] (μ : G.Dart → R) (u : R) :
    (1 + u • weightedZetaRevMatrix G μ) * (1 - u • weightedZetaRevMatrix G μ) =
      Matrix.diagonal fun e : G.Dart ↦ 1 - u ^ 2 * μ e * μ e.symm := by
  ext e f
  rw [Matrix.mul_apply]
  have hsum :
      (∑ g : G.Dart,
        (1 + u • weightedZetaRevMatrix G μ) e g * (1 - u • weightedZetaRevMatrix G μ) g f) =
        (1 + u • weightedZetaRevMatrix G μ) e e * (1 - u • weightedZetaRevMatrix G μ) e f +
          (1 + u • weightedZetaRevMatrix G μ) e e.symm *
            (1 - u • weightedZetaRevMatrix G μ) e.symm f := by
    refine Finset.sum_eq_add e e.symm (Dart.symm_ne e).symm (fun g _ ⟨hne1, hne2⟩ ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)
    simp [weightedZetaRevMatrix, Matrix.one_apply, hne1.symm, hne2]
  rw [hsum]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    weightedZetaRevMatrix, Matrix.of_apply, smul_eq_mul, (Dart.symm_ne e).symm,
    ↓reduceIte, zero_add]
  by_cases hfe : f = e
  · subst hfe
    simp [Dart.symm_ne f, (Dart.symm_ne f).symm]
    ring
  · by_cases hfes : f = e.symm
    · subst hfes
      simp [Dart.symm_ne e, (Dart.symm_ne e).symm]
    · simp [hfe, hfes, Ne.symm hfe, Ne.symm hfes]

private theorem one_sub_smul_rev_mul_one_add_smul_rev [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {R : Type*} [CommRing R] (μ : G.Dart → R) (u : R) :
    (1 - u • weightedZetaRevMatrix G μ) * (1 + u • weightedZetaRevMatrix G μ) =
      Matrix.diagonal fun e : G.Dart ↦ 1 - u ^ 2 * μ e * μ e.symm := by
  have h := one_add_smul_rev_mul_one_sub_smul_rev G μ (-u)
  simpa [sub_eq_add_neg, neg_smul, neg_sq] using h

private def equivDartSum [DecidableEq V] (o : G.edgeSet → G.Dart)
    (ho : ∀ e : G.edgeSet, s((o e).fst, (o e).snd) = e.1) :
    G.edgeSet ⊕ G.edgeSet ≃ G.Dart where
  toFun
    | Sum.inl e => o e
    | Sum.inr e => (o e).symm
  invFun d :=
    if d = o ⟨d.edge, d.edge_mem⟩ then Sum.inl ⟨d.edge, d.edge_mem⟩
    else Sum.inr ⟨d.edge, d.edge_mem⟩
  left_inv x := by
    cases x with
    | inl e =>
      have he : (⟨(o e).edge, (o e).edge_mem⟩ : G.edgeSet) = e := Subtype.ext (ho e)
      simp [he]
    | inr e =>
      have he : (⟨(o e).symm.edge, (o e).symm.edge_mem⟩ : G.edgeSet) = e :=
        Subtype.ext ((Dart.edge_symm (o e)).trans (ho e))
      simp only [he, Dart.symm_ne (o e), ↓reduceIte]
  right_inv d := by
    dsimp only
    split_ifs with hd
    · exact hd.symm
    · have hedge : d.edge = (o ⟨d.edge, d.edge_mem⟩).edge := (ho ⟨d.edge, d.edge_mem⟩).symm
      rcases (SimpleGraph.dart_edge_eq_iff d (o ⟨d.edge, d.edge_mem⟩)).mp hedge with h1 | h2
      · exact absurd h1 hd
      · exact h2.symm

private theorem det_one_add_smul_rev [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (μ : G.Dart → R) (u : R) :
    (1 + u • weightedZetaRevMatrix G μ).det =
      edgeSymmProd G (fun e ↦ 1 - u ^ 2 * μ e * μ e.symm) := by
  obtain ⟨o, ho⟩ := exists_orientation_section G
  let eEquiv := equivDartSum G o ho
  have hre : (1 + u • weightedZetaRevMatrix G μ).det =
      ((1 + u • weightedZetaRevMatrix G μ).submatrix eEquiv eEquiv).det :=
    (Matrix.det_submatrix_equiv_self eEquiv _).symm
  let D₁ : Matrix G.edgeSet G.edgeSet R := Matrix.diagonal fun e ↦ u * μ (o e).symm
  let D₂ : Matrix G.edgeSet G.edgeSet R := Matrix.diagonal fun e ↦ u * μ (o e)
  have hne_symm (a b : G.edgeSet) : o a ≠ (o b).symm := by
    intro h
    have hab : a = b := Subtype.ext ((ho a).symm.trans ((congrArg Dart.edge h).trans
      ((Dart.edge_symm (o b)).trans (ho b))))
    subst hab
    exact (Dart.symm_ne (o a)).symm h
  have hblocks : (1 + u • weightedZetaRevMatrix G μ).submatrix eEquiv eEquiv =
      Matrix.fromBlocks 1 D₁ D₂ 1 := by
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hinj : o a = o b ↔ a = b := ⟨fun h ↦ Sum.inl.inj (eEquiv.injective h),
          fun h ↦ congrArg o h⟩
        simp [eEquiv, equivDartSum, D₁, D₂, Matrix.one_apply, weightedZetaRevMatrix, hinj,
          hne_symm b a]
      | inr b =>
        have hinj : (o b).symm = (o a).symm ↔ a = b :=
          ⟨fun h ↦ Sum.inr.inj (eEquiv.injective h.symm), fun h ↦ by rw [h]⟩
        by_cases hab : a = b
        · subst hab
          simp [eEquiv, equivDartSum, D₁, weightedZetaRevMatrix, (Dart.symm_ne (o a)).symm]
        · simp [eEquiv, equivDartSum, D₁, weightedZetaRevMatrix, hne_symm a b, hinj, hab]
    | inr a =>
      cases y with
      | inl b =>
        have hinj : o b = o a ↔ a = b :=
          ⟨fun h ↦ Sum.inl.inj (eEquiv.injective h.symm), fun h ↦ by rw [h]⟩
        by_cases hab : a = b
        · subst hab
          simp [eEquiv, equivDartSum, D₂, weightedZetaRevMatrix, Dart.symm_ne (o a)]
        · simp [eEquiv, equivDartSum, D₂, weightedZetaRevMatrix, (hne_symm b a).symm, hinj, hab]
      | inr b =>
        have hinj : (o a).symm = (o b).symm ↔ a = b :=
          ⟨fun h ↦ Sum.inr.inj (eEquiv.injective h), fun h ↦ congrArg (Dart.symm ∘ o) h⟩
        simp [eEquiv, equivDartSum, D₁, D₂, Matrix.one_apply, weightedZetaRevMatrix, hinj,
          (hne_symm a b).symm]
  rw [hre, hblocks, Matrix.det_fromBlocks_one₁₁]
  have hdiag : (1 : Matrix G.edgeSet G.edgeSet R) - D₂ * D₁ =
      Matrix.diagonal fun e : G.edgeSet ↦ 1 - u ^ 2 * μ (o e) * μ (o e).symm := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [D₁, D₂]
      ring
    · simp [D₁, D₂, hab]
  rw [hdiag, Matrix.det_diagonal,
    edgeSymmProd_eq_prod_orientation G _ (edgeWeight_symm G μ u) o ho]

private theorem middle_schur_identity [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {K : Type*} [Field K] (τ μ : G.Dart → K) (u : K) :
    (weightedZetaInMatrix G τ)ᵀ * (1 - u • weightedZetaRevMatrix G μ) *
        (Matrix.diagonal fun e : G.Dart ↦ (1 - u ^ 2 * μ e * μ e.symm)⁻¹) *
        (u • weightedZetaOutMatrix G K) =
      u • weightedZetaAdjMatrix G τ μ u - u ^ 2 • weightedZetaDegMatrix G τ μ u := by
  ext v w
  let δ : G.Dart → K := fun e ↦ 1 - u ^ 2 * μ e * μ e.symm
  let Q : Matrix G.Dart G.Dart K := 1 - u • weightedZetaRevMatrix G μ
  let Dinv : Matrix G.Dart G.Dart K := Matrix.diagonal fun d : G.Dart ↦ (δ d)⁻¹
  let B : Matrix G.Dart V K := u • weightedZetaOutMatrix G K
  change ((weightedZetaInMatrix G τ)ᵀ * Q * Dinv * B) v w = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
  have hinner (e : G.Dart) :
      (Q * (Dinv * B)) e w =
        (δ e)⁻¹ * (u * (if e.snd = w then 1 else 0)) -
          u * μ e.symm * (δ e)⁻¹ * (u * (if e.fst = w then 1 else 0)) := by
    rw [Matrix.mul_apply]
    have hsum :
        (∑ f : G.Dart, Q e f * (Dinv * B) f w) =
          Q e e * (Dinv * B) e w + Q e e.symm * (Dinv * B) e.symm w := by
      refine Finset.sum_eq_add e e.symm (Dart.symm_ne e).symm (fun f _ ⟨hne1, hne2⟩ ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)
      simp [Q, weightedZetaRevMatrix, hne1.symm, hne2]
    rw [hsum]
    have hδsymm : δ e.symm = δ e := by
      simp only [δ, Dart.symm_symm]
      ring
    have hsymm_snd : e.symm.snd = e.fst := rfl
    simp only [Q, Dinv, B, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      weightedZetaRevMatrix, Matrix.of_apply, smul_eq_mul, Matrix.diagonal_mul,
      weightedZetaOutMatrix, hsymm_snd, (Dart.symm_ne e).symm, ↓reduceIte,
      mul_zero, sub_zero, zero_sub, hδsymm]
    ring
  simp_rw [Matrix.transpose_apply, weightedZetaInMatrix, Matrix.of_apply, hinner]
  have hsplit :
      (∑ e : G.Dart,
        (if e.fst = v then τ e else 0) *
          ((δ e)⁻¹ * (u * (if e.snd = w then 1 else 0)) -
            u * μ e.symm * (δ e)⁻¹ * (u * (if e.fst = w then 1 else 0)))) =
        (∑ e : G.Dart,
          if e.fst = v ∧ e.snd = w then u * (τ e / δ e) else 0) -
        (∑ e : G.Dart,
          if e.fst = v ∧ v = w then u ^ 2 * (τ e * μ e.symm / δ e) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h3 : v = w
    · subst h3
      by_cases h1 : e.fst = v <;> by_cases h2 : e.snd = v <;>
        simp [h1, h2, div_eq_mul_inv] <;> ring
    · by_cases h1 : e.fst = v <;> by_cases h2 : e.snd = w <;>
        simp [h1, h2, h3, div_eq_mul_inv]; ring
  rw [hsplit, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  · rw [weightedZetaAdjMatrix_apply]
    by_cases hadj : G.Adj v w
    · let e₀ : G.Dart := ⟨(v, w), hadj⟩
      rw [Finset.sum_eq_single e₀
        (fun e _ hne ↦ by
          by_cases h1 : e.fst = v
          · have h2 : e.snd ≠ w := fun h2 ↦ hne (Dart.ext _ _ (Prod.ext h1 h2))
            simp [h1, h2]
          · simp [h1])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [e₀, hadj, δ]
    · simp only [hadj, ↓reduceDIte, mul_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases h1 : e.fst = v
      · have h2 : e.snd ≠ w := fun h2 ↦ hadj (h1 ▸ h2 ▸ e.adj)
        simp [h1, h2]
      · simp [h1]
  · rw [weightedZetaDegMatrix_apply]
    by_cases hvw : v = w
    · subst hvw
      simp only [↓reduceIte, and_true, Finset.mul_sum, ← Finset.sum_filter, δ]
    · simp [hvw]

/-- **Ide–Ishikawa–Morita–Sato–Segawa Determinant Formula (Theorem 2)**:
For a finite simple graph `G`, dart weights `τ, μ : G.Dart → K` over a field `K`, and `u : K`
such that `1 - u² μ(e) μ(e⁻¹) ≠ 0` for every dart `e : G.Dart`,
`det (1 - u • M(θ)) = (∏_{e ∈ E(G)} (1 - u² μ(e) μ(e⁻¹))) * det (1 - u • A_G(θ) + u² • D_G(θ))`. -/
theorem thm_weightedZeta_det [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {K : Type*} [Field K] (τ μ : G.Dart → K) (u : K)
    (hu : ∀ e : G.Dart, 1 - u ^ 2 * μ e * μ e.symm ≠ 0) :
    (1 - u • weightedZetaMatrix G τ μ).det =
      edgeSymmProd G (fun e ↦ 1 - u ^ 2 * μ e * μ e.symm) *
        (1 - u • weightedZetaAdjMatrix G τ μ u + u ^ 2 • weightedZetaDegMatrix G τ μ u).det := by
  let δ : G.Dart → K := fun e ↦ 1 - u ^ 2 * μ e * μ e.symm
  let P : Matrix G.Dart G.Dart K := 1 + u • weightedZetaRevMatrix G μ
  let Q : Matrix G.Dart G.Dart K := 1 - u • weightedZetaRevMatrix G μ
  let Δ : Matrix G.Dart G.Dart K := Matrix.diagonal δ
  let Δinv : Matrix G.Dart G.Dart K := Matrix.diagonal fun e ↦ (δ e)⁻¹
  have hPQ : P * Q = Δ := one_add_smul_rev_mul_one_sub_smul_rev G μ u
  have hQP : Q * P = Δ := one_sub_smul_rev_mul_one_add_smul_rev G μ u
  have hΔ_inv : Δ * Δinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with e
    exact mul_inv_cancel₀ (hu e)
  have hΔ_inv' : Δinv * Δ = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with e
    exact inv_mul_cancel₀ (hu e)
  have hQinv_P : Q * Δinv * P = 1 := by
    have hcomm : Δinv * P = P * Δinv := by
      have h1 : Δ * (Δinv * P) = Δ * (P * Δinv) := by
        calc Δ * (Δinv * P) = (Δ * Δinv) * P := (Matrix.mul_assoc _ _ _).symm
          _ = P := by rw [hΔ_inv, Matrix.one_mul]
          _ = P * (Δ * Δinv) := by rw [hΔ_inv, Matrix.mul_one]
          _ = (P * Δ) * Δinv := (Matrix.mul_assoc _ _ _).symm
          _ = (P * (Q * P)) * Δinv := by rw [← hQP]
          _ = ((P * Q) * P) * Δinv := by rw [← Matrix.mul_assoc P Q P]
          _ = (Δ * P) * Δinv := by rw [hPQ]
          _ = Δ * (P * Δinv) := Matrix.mul_assoc _ _ _
      calc Δinv * P = (Δinv * Δ) * (Δinv * P) := by rw [hΔ_inv', Matrix.one_mul]
        _ = Δinv * (Δ * (Δinv * P)) := Matrix.mul_assoc _ _ _
        _ = Δinv * (Δ * (P * Δinv)) := by rw [h1]
        _ = (Δinv * Δ) * (P * Δinv) := (Matrix.mul_assoc _ _ _).symm
        _ = P * Δinv := by rw [hΔ_inv', Matrix.one_mul]
    calc Q * Δinv * P = Q * (Δinv * P) := Matrix.mul_assoc Q Δinv P
      _ = Q * (P * Δinv) := by rw [hcomm]
      _ = (Q * P) * Δinv := (Matrix.mul_assoc _ _ _).symm
      _ = Δ * Δinv := by rw [hQP]
      _ = 1 := hΔ_inv
  have hfactor :
      Q * Δinv * (1 - u • weightedZetaMatrix G τ μ) =
        1 - (Q * Δinv * (u • weightedZetaOutMatrix G K)) * (weightedZetaInMatrix G τ)ᵀ := by
    have hM : 1 - u • weightedZetaMatrix G τ μ =
        P - (u • weightedZetaOutMatrix G K) * (weightedZetaInMatrix G τ)ᵀ := by
      rw [weightedZetaMatrix_eq_sub, smul_sub, sub_sub_eq_add_sub, Matrix.smul_mul]
    rw [hM, Matrix.mul_sub, hQinv_P, ← Matrix.mul_assoc (Q * Δinv)]
  have hdet_QΔ : (Q * Δinv).det * P.det = 1 := by
    rw [← Matrix.det_mul, hQinv_P, Matrix.det_one]
  have hdet1 :
      (Q * Δinv).det * (1 - u • weightedZetaMatrix G τ μ).det =
        (1 - (weightedZetaInMatrix G τ)ᵀ * (Q * Δinv * (u • weightedZetaOutMatrix G K))).det := by
    rw [← Matrix.det_mul, hfactor, Matrix.det_one_sub_mul_comm]
  have hdet2 :
      (1 - u • weightedZetaMatrix G τ μ).det =
        P.det *
          (1 - (weightedZetaInMatrix G τ)ᵀ * (Q * Δinv * (u • weightedZetaOutMatrix G K))).det := by
    rw [← hdet1, ← mul_assoc, mul_comm P.det, hdet_QΔ, one_mul]
  have hschur :
      (weightedZetaInMatrix G τ)ᵀ * (Q * Δinv * (u • weightedZetaOutMatrix G K)) =
        u • weightedZetaAdjMatrix G τ μ u - u ^ 2 • weightedZetaDegMatrix G τ μ u := by
    simpa [Q, Δinv, δ, Matrix.mul_assoc] using middle_schur_identity G τ μ u
  rw [hdet2, det_one_add_smul_rev G μ u, hschur, sub_sub_eq_add_sub, add_sub_right_comm]

private theorem thm_weightedZeta_det_cleared_of_field [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {K : Type*} [Field K] (τ μ : G.Dart → K) (u : K)
    (hu : ∀ e : G.Dart, 1 - u ^ 2 * μ e * μ e.symm ≠ 0) :
    (edgeSymmProd G fun e ↦ 1 - u ^ 2 * μ e * μ e.symm) ^ Fintype.card V *
      (1 - u • weightedZetaMatrix G τ μ).det =
    (edgeSymmProd G fun e ↦ 1 - u ^ 2 * μ e * μ e.symm) *
      ((edgeSymmProd G fun e ↦ 1 - u ^ 2 * μ e * μ e.symm) • (1 : Matrix V V K) -
        u • weightedZetaAdjMatrixCleared G τ μ u +
        u ^ 2 • weightedZetaDegMatrixCleared G τ μ u).det := by
  let P := edgeSymmProd G fun e ↦ 1 - u ^ 2 * μ e * μ e.symm
  have hA : weightedZetaAdjMatrixCleared G τ μ u = P • weightedZetaAdjMatrix G τ μ u := by
    ext v w
    simp only [weightedZetaAdjMatrixCleared_apply, weightedZetaAdjMatrix_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hadj : G.Adj v w
    · simp only [hadj, ↓reduceDIte]
      let e : G.Dart := ⟨(v, w), hadj⟩
      have hP : (1 - u ^ 2 * μ e * μ e.symm) * edgeCofactorProd G μ u e = P :=
        mul_edgeCofactorProd G μ u e
      change τ e * edgeCofactorProd G μ u e = P * (τ e / (1 - u ^ 2 * μ e * μ e.symm))
      rw [← hP]
      have hne := hu e
      field_simp [hne]
    · simp [hadj]
  have hD : weightedZetaDegMatrixCleared G τ μ u = P • weightedZetaDegMatrix G τ μ u := by
    ext v w
    by_cases hvw : v = w
    · subst hvw
      simp only [weightedZetaDegMatrixCleared_apply, weightedZetaDegMatrix_apply,
        Matrix.smul_apply, smul_eq_mul, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hP : (1 - u ^ 2 * μ e * μ e.symm) * edgeCofactorProd G μ u e = P :=
        mul_edgeCofactorProd G μ u e
      have hne : 1 - u ^ 2 * μ e * μ e.symm ≠ 0 := hu e
      rw [← hP, mul_div_assoc', eq_div_iff hne]
      ring
    · simp [weightedZetaDegMatrixCleared_apply, weightedZetaDegMatrix_apply, hvw]
  have hmat :
      P • (1 : Matrix V V K) - u • weightedZetaAdjMatrixCleared G τ μ u +
        u ^ 2 • weightedZetaDegMatrixCleared G τ μ u =
        P • (1 - u • weightedZetaAdjMatrix G τ μ u + u ^ 2 • weightedZetaDegMatrix G τ μ u) := by
    rw [hA, hD, smul_add, smul_sub, smul_smul, smul_smul, mul_comm u P,
      mul_comm (u ^ 2) P, ← smul_smul, ← smul_smul]
  rw [thm_weightedZeta_det G τ μ u hu, hmat, Matrix.det_smul]
  dsimp only [P]
  ring

private inductive ZetaVar (G : SimpleGraph V)
  | u : ZetaVar G
  | tau : G.Dart → ZetaVar G
  | mu : G.Dart → ZetaVar G

private theorem ringHom_map_det {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [CommRing S] (φ : R →+* S) (M : Matrix n n R) :
    φ M.det = (M.map φ).det := by
  rw [← RingHom.mapMatrix_apply, RingHom.map_det]

private theorem map_edgeCofactorProd [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (μ : G.Dart → R) (u : R) (e : G.Dart) :
    φ (edgeCofactorProd G μ u e) = edgeCofactorProd G (φ ∘ μ) (φ u) e := by
  obtain ⟨o, ho⟩ := exists_orientation_section G
  simp only [edgeCofactorProd, map_prod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hs : (o s).edge = s.1 := ho s
  rw [← hs, edgeLiftVal_dart_edge G _ (edgeWeight_symm G μ u) (o s),
    edgeLiftVal_dart_edge G _ (edgeWeight_symm G (φ ∘ μ) (φ u)) (o s)]
  simp only [Function.comp_apply, map_sub, map_one, map_mul, map_pow]

private theorem map_weightedZetaAdjMatrixCleared [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (τ μ : G.Dart → R) (u : R) :
    (weightedZetaAdjMatrixCleared G τ μ u).map φ =
      weightedZetaAdjMatrixCleared G (φ ∘ τ) (φ ∘ μ) (φ u) := by
  ext v w
  simp only [Matrix.map_apply, weightedZetaAdjMatrixCleared_apply]
  by_cases hadj : G.Adj v w
  · simp only [hadj, ↓reduceDIte, map_mul, Function.comp_apply]
    rw [map_edgeCofactorProd]
  · simp [hadj]

private theorem map_weightedZetaDegMatrixCleared [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (τ μ : G.Dart → R) (u : R) :
    (weightedZetaDegMatrixCleared G τ μ u).map φ =
      weightedZetaDegMatrixCleared G (φ ∘ τ) (φ ∘ μ) (φ u) := by
  ext v w
  by_cases hvw : v = w
  · subst hvw
    simp only [Matrix.map_apply, weightedZetaDegMatrixCleared_apply, ↓reduceIte,
      map_sum, map_mul, Function.comp_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_edgeCofactorProd]
  · simp [weightedZetaDegMatrixCleared_apply, hvw]

private theorem map_weightedZetaMatrix [DecidableEq V] {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (τ μ : G.Dart → R) :
    (weightedZetaMatrix G τ μ).map φ = weightedZetaMatrix G (φ ∘ τ) (φ ∘ μ) := by
  ext e f
  simp only [Matrix.map_apply, weightedZetaMatrix_apply, Function.comp_apply, map_sub,
    apply_ite φ, map_zero]

private theorem map_edgeSymmProd_weight [Fintype V] [DecidableRel G.Adj] {R S : Type*}
    [CommRing R] [CommRing S] (φ : R →+* S) (μ : G.Dart → R) (u : R) :
    φ (edgeSymmProd G fun e ↦ 1 - u ^ 2 * μ e * μ e.symm) =
      edgeSymmProd G fun e ↦ 1 - (φ u) ^ 2 * (φ ∘ μ) e * (φ ∘ μ) e.symm := by
  change φ.toMonoidHom (edgeSymmProd G fun e ↦ 1 - u ^ 2 * μ e * μ e.symm) = _
  rw [edgeSymmProd_map G φ.toMonoidHom _ (edgeWeight_symm G μ u)]
  congr 1
  funext e
  simp [map_sub, map_one, map_mul, map_pow]

private theorem map_one_sub_smul_weightedZetaMatrix [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (τ μ : G.Dart → R) (u : R) :
    φ (1 - u • weightedZetaMatrix G τ μ).det =
      (1 - φ u • weightedZetaMatrix G (φ ∘ τ) (φ ∘ μ)).det := by
  rw [ringHom_map_det]
  congr 1
  ext e f
  have hmap := congrFun (congrFun (map_weightedZetaMatrix G φ τ μ) e) f
  simp only [Matrix.map_apply] at hmap
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_mul, apply_ite φ, map_one, map_zero, hmap]

private theorem map_cleared_vertexMatrix_det [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (τ μ : G.Dart → R) (u : R) :
    φ ((edgeSymmProd G fun e ↦ 1 - u ^ 2 * μ e * μ e.symm) • (1 : Matrix V V R) -
        u • weightedZetaAdjMatrixCleared G τ μ u +
        u ^ 2 • weightedZetaDegMatrixCleared G τ μ u).det =
      ((edgeSymmProd G fun e ↦ 1 - (φ u) ^ 2 * (φ ∘ μ) e * (φ ∘ μ) e.symm) •
          (1 : Matrix V V S) -
        φ u • weightedZetaAdjMatrixCleared G (φ ∘ τ) (φ ∘ μ) (φ u) +
        (φ u) ^ 2 • weightedZetaDegMatrixCleared G (φ ∘ τ) (φ ∘ μ) (φ u)).det := by
  rw [ringHom_map_det]
  congr 1
  ext v w
  have h1 := congrFun (congrFun (map_weightedZetaAdjMatrixCleared G φ τ μ u) v) w
  have h2 := congrFun (congrFun (map_weightedZetaDegMatrixCleared G φ τ μ u) v) w
  simp only [Matrix.map_apply] at h1 h2
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, map_add, map_sub, map_mul, map_pow, apply_ite φ,
    map_one, map_zero, h1, h2, map_edgeSymmProd_weight G φ μ u]

/-- **Denominator-Cleared Polynomial Form of Theorem 2**:
Over an arbitrary commutative ring `R` and for all `τ, μ : G.Dart → R` and `u : R`,
`(∏_{e ∈ E(G)} (1 - u² μ(e) μ(e⁻¹)))^{|V|} * det (1 - u • M(θ))` equals
`(∏_{e ∈ E(G)} (1 - u² μ(e) μ(e⁻¹))) * det (P • I - u • A_G^{cl}(θ) + u² • D_G^{cl}(θ))`. -/
theorem thm_weightedZeta_det_cleared [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (τ μ : G.Dart → R) (u : R) :
    (edgeSymmProd G fun e ↦ 1 - u ^ 2 * μ e * μ e.symm) ^ Fintype.card V *
      (1 - u • weightedZetaMatrix G τ μ).det =
    (edgeSymmProd G fun e ↦ 1 - u ^ 2 * μ e * μ e.symm) *
      ((edgeSymmProd G fun e ↦ 1 - u ^ 2 * μ e * μ e.symm) • (1 : Matrix V V R) -
        u • weightedZetaAdjMatrixCleared G τ μ u +
        u ^ 2 • weightedZetaDegMatrixCleared G τ μ u).det := by
  let R₀ := MvPolynomial (ZetaVar G) ℤ
  let K₀ := FractionRing R₀
  let ι : R₀ →+* K₀ := algebraMap R₀ K₀
  let u₀ : R₀ := MvPolynomial.X ZetaVar.u
  let τ₀ : G.Dart → R₀ := fun e ↦ MvPolynomial.X (ZetaVar.tau e)
  let μ₀ : G.Dart → R₀ := fun e ↦ MvPolynomial.X (ZetaVar.mu e)
  have hu₀_ne : ∀ e : G.Dart, 1 - u₀ ^ 2 * μ₀ e * μ₀ e.symm ≠ 0 := by
    intro e h0
    have hev := congrArg (MvPolynomial.eval fun _ : ZetaVar G ↦ (0 : ℤ)) h0
    simp only [u₀, μ₀, map_sub, map_one, map_mul, map_pow, map_zero, MvPolynomial.eval_X,
      zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at hev
    exact one_ne_zero hev
  have hK₀_ne : ∀ e : G.Dart, 1 - (ι u₀) ^ 2 * (ι ∘ μ₀) e * (ι ∘ μ₀) e.symm ≠ 0 := by
    intro e h0
    apply hu₀_ne e
    apply IsFractionRing.injective R₀ K₀
    simpa [ι, map_sub, map_one, map_mul, map_pow] using h0
  have hK₀ := thm_weightedZeta_det_cleared_of_field G (ι ∘ τ₀) (ι ∘ μ₀) (ι u₀) hK₀_ne
  have hR₀ :
      (edgeSymmProd G fun e ↦ 1 - u₀ ^ 2 * μ₀ e * μ₀ e.symm) ^ Fintype.card V *
        (1 - u₀ • weightedZetaMatrix G τ₀ μ₀).det =
      (edgeSymmProd G fun e ↦ 1 - u₀ ^ 2 * μ₀ e * μ₀ e.symm) *
        ((edgeSymmProd G fun e ↦ 1 - u₀ ^ 2 * μ₀ e * μ₀ e.symm) • (1 : Matrix V V R₀) -
          u₀ • weightedZetaAdjMatrixCleared G τ₀ μ₀ u₀ +
          u₀ ^ 2 • weightedZetaDegMatrixCleared G τ₀ μ₀ u₀).det := by
    apply IsFractionRing.injective R₀ K₀
    change ι _ = ι _
    simp only [map_mul, map_pow, map_edgeSymmProd_weight G ι μ₀ u₀,
      map_one_sub_smul_weightedZetaMatrix G ι τ₀ μ₀ u₀,
      map_cleared_vertexMatrix_det G ι τ₀ μ₀ u₀]
    exact hK₀
  let ev : R₀ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun
    | ZetaVar.u => u
    | ZetaVar.tau e => τ e
    | ZetaVar.mu e => μ e
  have hev_u : ev u₀ = u := MvPolynomial.eval₂_X _ _ _
  have hev_τ : ev ∘ τ₀ = τ := funext fun e ↦ MvPolynomial.eval₂_X _ _ _
  have hev_μ : ev ∘ μ₀ = μ := funext fun e ↦ MvPolynomial.eval₂_X _ _ _
  have hres := congrArg ev hR₀
  simp only [map_mul, map_pow, map_edgeSymmProd_weight G ev μ₀ u₀,
    map_one_sub_smul_weightedZetaMatrix G ev τ₀ μ₀ u₀,
    map_cleared_vertexMatrix_det G ev τ₀ μ₀ u₀, hev_u, hev_τ, hev_μ] at hres
  exact hres

end WeightedZeta

/-! ### 4. Hashimoto–Bass Determinant Formula (Theorem 1) -/

section HashimotoBass

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

private theorem card_darts_fst_eq [Fintype V] [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun e : G.Dart ↦ e.fst = v).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun a _ ↦ a.snd) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
    (fun w hw ↦ ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩, by simp, rfl⟩)
  · rw [Finset.mem_filter] at ha
    rw [G.mem_neighborFinset, ← ha.2]
    exact a.adj
  · rw [Finset.mem_filter] at ha₁ ha₂
    exact Dart.ext _ _ (Prod.ext (ha₁.2.trans ha₂.2.symm) h)

private theorem eval_poly_det_edgeMatrix [Fintype V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (u : R) :
    Polynomial.eval₂RingHom (Int.castRingHom R) u
        ((1 : Matrix G.Dart G.Dart (Polynomial ℤ)) -
          (Polynomial.X : Polynomial ℤ) • edgeMatrix G).det =
      ((1 : Matrix G.Dart G.Dart R) - u • edgeMatrix G).det := by
  let ev := Polynomial.eval₂RingHom (Int.castRingHom R) u
  have hevX : ev Polynomial.X = u := Polynomial.eval₂_X _ _
  change ev _ = _
  rw [ringHom_map_det]
  congr 1
  refine Matrix.ext fun e f ↦ ?_
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, edgeMatrix_apply, map_sub, map_mul, apply_ite ev, map_one, map_zero, hevX]

private theorem eval_poly_det_vertexMatrix [Fintype V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (u : R) :
    Polynomial.eval₂RingHom (Int.castRingHom R) u
        ((1 : Matrix V V (Polynomial ℤ)) -
          (Polynomial.X : Polynomial ℤ) • G.adjMatrix (Polynomial ℤ) +
          (Polynomial.X : Polynomial ℤ) ^ 2 • (degMatrix G (Polynomial ℤ) - 1)).det =
      ((1 : Matrix V V R) - u • G.adjMatrix R + u ^ 2 • (degMatrix G R - 1)).det := by
  let ev := Polynomial.eval₂RingHom (Int.castRingHom R) u
  have hevX : ev Polynomial.X = u := Polynomial.eval₂_X _ _
  have hevNat (n : ℕ) : ev (n : Polynomial ℤ) = (n : R) := map_natCast ev n
  change ev _ = _
  rw [ringHom_map_det]
  congr 1
  refine Matrix.ext fun v w ↦ ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, adjMatrix_apply, degMatrix_apply, map_add, map_sub,
    map_mul, map_pow, apply_ite ev, hevX, hevNat, map_one, map_zero]

/-- **Denominator-Cleared Hashimoto–Bass Determinant Formula**:
Over any commutative ring `R` and for any finite simple graph `G`,
`(1 - u²) ^ |V| * det (1 - u • (B - J₀))` equals
`(1 - u²) ^ |E(G)| * det (1 - u • A(G) + u² • (D_G - 1))`. -/
theorem thm_ihara_bass_det_cleared [Fintype V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (u : R) :
    (1 - u ^ 2) ^ Fintype.card V * ((1 : Matrix G.Dart G.Dart R) - u • edgeMatrix G).det =
      (1 - u ^ 2) ^ G.edgeFinset.card *
        ((1 : Matrix V V R) - u • G.adjMatrix R + u ^ 2 • (degMatrix G R - 1)).det := by
  suffices hpoly :
      (1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ Fintype.card V *
          ((1 : Matrix G.Dart G.Dart (Polynomial ℤ)) -
            (Polynomial.X : Polynomial ℤ) • edgeMatrix G).det =
        (1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ G.edgeFinset.card *
          ((1 : Matrix V V (Polynomial ℤ)) -
            (Polynomial.X : Polynomial ℤ) • G.adjMatrix (Polynomial ℤ) +
            (Polynomial.X : Polynomial ℤ) ^ 2 • (degMatrix G (Polynomial ℤ) - 1)).det by
    let ev := Polynomial.eval₂RingHom (Int.castRingHom R) u
    have hevX : ev Polynomial.X = u := Polynomial.eval₂_X _ _
    have hev := congrArg ev hpoly
    change ev _ = ev _ at hev
    simp only [map_mul, map_pow, map_sub, map_one, hevX] at hev
    rw [eval_poly_det_edgeMatrix G u, eval_poly_det_vertexMatrix G u] at hev
    exact hev
  let X : Polynomial ℤ := Polynomial.X
  have hspec := thm_weightedZeta_det_cleared G (fun _ : G.Dart ↦ (1 : Polynomial ℤ))
    (fun _ : G.Dart ↦ (1 : Polynomial ℤ)) X
  have hP : edgeSymmProd G (fun _ : G.Dart ↦ 1 - X ^ 2 * 1 * 1) =
      (1 - X ^ 2) ^ G.edgeFinset.card := by
    simpa [mul_one] using edgeSymmProd_const G (1 - X ^ 2)
  rw [weightedZetaMatrix_one_one, hP] at hspec
  by_cases hempty : G.edgeFinset = ∅
  · have hm : G.edgeFinset.card = 0 := Finset.card_eq_zero.mpr hempty
    have hno_adj : ∀ v w : V, ¬ G.Adj v w := by
      intro v w hadj
      have hmem : s(v, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    have hno_dart : IsEmpty G.Dart := ⟨fun d ↦ hno_adj d.fst d.snd d.adj⟩
    have hdet_dart : ((1 : Matrix G.Dart G.Dart (Polynomial ℤ)) - X • edgeMatrix G).det = 1 :=
      Matrix.det_eq_one_of_card_eq_zero Fintype.card_eq_zero
    have hmat_vert :
        (1 : Matrix V V (Polynomial ℤ)) - X • G.adjMatrix (Polynomial ℤ) +
          X ^ 2 • (degMatrix G (Polynomial ℤ) - 1) =
            (1 - X ^ 2) • (1 : Matrix V V (Polynomial ℤ)) := by
      refine Matrix.ext fun v w ↦ ?_
      have hdeg0 : G.degree v = 0 := by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero]
        ext z
        simp [G.mem_neighborFinset, hno_adj v z]
      by_cases hvw : v = w
      · subst hvw
        simp [adjMatrix_apply, degMatrix_apply, hdeg0]
        ring
      · simp [adjMatrix_apply, degMatrix_apply, hno_adj v w, hvw]
    rw [hm, hdet_dart, hmat_vert, Matrix.det_smul, pow_zero, mul_one, one_mul, Matrix.det_one,
      mul_one]
  · have hm_pos : 1 ≤ G.edgeFinset.card :=
      Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
    have hcof (e : G.Dart) : edgeCofactorProd G (fun _ : G.Dart ↦ (1 : Polynomial ℤ)) X e =
        (1 - X ^ 2) ^ (G.edgeFinset.card - 1) := by
      obtain ⟨o, ho⟩ := exists_orientation_section G
      simp only [edgeCofactorProd]
      have hterm (s : G.edgeSet) :
          edgeLiftVal G (fun _ : G.Dart ↦ 1 - X ^ 2 * 1 * 1)
            (edgeWeight_symm G (fun _ ↦ 1) X) s.1 = 1 - X ^ 2 := by
        have hs : (o s).edge = s.1 := ho s
        rw [← hs, edgeLiftVal_dart_edge]
        ring
      simp_rw [hterm, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, SimpleGraph.card_edgeSet]
    have hAcl : weightedZetaAdjMatrixCleared G (fun _ : G.Dart ↦ (1 : Polynomial ℤ))
        (fun _ : G.Dart ↦ (1 : Polynomial ℤ)) X =
        (1 - X ^ 2) ^ (G.edgeFinset.card - 1) • G.adjMatrix (Polynomial ℤ) := by
      refine Matrix.ext fun v w ↦ ?_
      simp only [weightedZetaAdjMatrixCleared_apply, hcof, one_mul, Matrix.smul_apply,
        adjMatrix_apply, smul_eq_mul]
      by_cases hadj : G.Adj v w <;> simp [hadj, mul_comm]
    have hDcl : weightedZetaDegMatrixCleared G (fun _ : G.Dart ↦ (1 : Polynomial ℤ))
        (fun _ : G.Dart ↦ (1 : Polynomial ℤ)) X =
        (1 - X ^ 2) ^ (G.edgeFinset.card - 1) • degMatrix G (Polynomial ℤ) := by
      refine Matrix.ext fun v w ↦ ?_
      by_cases hvw : v = w
      · subst hvw
        simp only [weightedZetaDegMatrixCleared_apply, ↓reduceIte, one_mul, hcof,
          Finset.sum_const, card_darts_fst_eq, nsmul_eq_mul, Matrix.smul_apply, degMatrix_apply,
          smul_eq_mul]
        ring
      · simp [weightedZetaDegMatrixCleared_apply, degMatrix_apply, hvw]
    have hP_split : (1 - X ^ 2) ^ G.edgeFinset.card =
        (1 - X ^ 2) ^ (G.edgeFinset.card - 1) * (1 - X ^ 2) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hmat_factor :
        ((1 - X ^ 2) ^ G.edgeFinset.card) • (1 : Matrix V V (Polynomial ℤ)) -
          X • weightedZetaAdjMatrixCleared G (fun _ ↦ 1) (fun _ ↦ 1) X +
          X ^ 2 • weightedZetaDegMatrixCleared G (fun _ ↦ 1) (fun _ ↦ 1) X =
          ((1 - X ^ 2) ^ (G.edgeFinset.card - 1)) •
            (1 - X • G.adjMatrix (Polynomial ℤ) + X ^ 2 • (degMatrix G (Polynomial ℤ) - 1)) := by
      rw [hAcl, hDcl, hP_split]
      refine Matrix.ext fun v w ↦ ?_
      by_cases hvw : v = w
      · subst hvw
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, mul_one, smul_eq_mul]
        ring
      · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hvw,
          ↓reduceIte, mul_zero, smul_eq_mul]
        ring
    rw [hmat_factor, Matrix.det_smul] at hspec
    have hpow_lhs : ((1 - X ^ 2) ^ G.edgeFinset.card) ^ Fintype.card V =
        ((1 - X ^ 2) ^ (G.edgeFinset.card - 1)) ^ Fintype.card V *
          (1 - X ^ 2) ^ Fintype.card V := by
      rw [← mul_pow, ← hP_split]
    rw [hpow_lhs, mul_assoc, mul_left_comm ((1 - X ^ 2) ^ G.edgeFinset.card)] at hspec
    have hne_poly : ((1 - X ^ 2) ^ (G.edgeFinset.card - 1)) ^ Fintype.card V ≠ 0 := by
      apply pow_ne_zero
      apply pow_ne_zero
      intro h0
      have h1 := congrArg (Polynomial.eval 0) h0
      simp [X] at h1
    exact mul_left_cancel₀ hne_poly hspec

/-- **Hashimoto–Bass Determinant Formula (Theorem 1)**:
Over any commutative ring `R`, for any finite simple graph `G` with
`Fintype.card V ≤ G.edgeFinset.card`,
`det (1 - u • (B - J₀)) = (1 - u²) ^ (|E(G)| - |V|) * det (1 - u • A(G) + u² • (D_G - 1))`. -/
theorem thm_ihara_bass_det [Fintype V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (u : R) (hcard : Fintype.card V ≤ G.edgeFinset.card) :
    ((1 : Matrix G.Dart G.Dart R) - u • edgeMatrix G).det =
      (1 - u ^ 2) ^ (G.edgeFinset.card - Fintype.card V) *
        ((1 : Matrix V V R) - u • G.adjMatrix R + u ^ 2 • (degMatrix G R - 1)).det := by
  suffices hpoly :
      ((1 : Matrix G.Dart G.Dart (Polynomial ℤ)) -
          (Polynomial.X : Polynomial ℤ) • edgeMatrix G).det =
        (1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ (G.edgeFinset.card - Fintype.card V) *
          ((1 : Matrix V V (Polynomial ℤ)) -
            (Polynomial.X : Polynomial ℤ) • G.adjMatrix (Polynomial ℤ) +
            (Polynomial.X : Polynomial ℤ) ^ 2 • (degMatrix G (Polynomial ℤ) - 1)).det by
    let ev := Polynomial.eval₂RingHom (Int.castRingHom R) u
    have hevX : ev Polynomial.X = u := Polynomial.eval₂_X _ _
    have hev := congrArg ev hpoly
    change ev _ = ev _ at hev
    simp only [map_mul, map_pow, map_sub, map_one, hevX] at hev
    rw [eval_poly_det_edgeMatrix G u, eval_poly_det_vertexMatrix G u] at hev
    exact hev
  let X : Polynomial ℤ := Polynomial.X
  have hcl := thm_ihara_bass_det_cleared G X
  have hpow : (1 - X ^ 2) ^ G.edgeFinset.card =
      (1 - X ^ 2) ^ Fintype.card V * (1 - X ^ 2) ^ (G.edgeFinset.card - Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_of_le hcard]
  rw [hpow, mul_assoc] at hcl
  have hne : (1 - X ^ 2) ^ Fintype.card V ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have h1 := congrArg (Polynomial.eval 0) h0
    simp [X] at h1
  exact mul_left_cancel₀ hne hcl

/-- Sanity-check specialization of `thm_ihara_bass_det` to the complete graph `K₃` on `Fin 3`,
where `|V| = |E| = 3` and `deg(v) = 2` for every vertex. -/
theorem ihara_bass_det_top_fin_three {R : Type*} [CommRing R] (u : R) :
    ((1 : Matrix (⊤ : SimpleGraph (Fin 3)).Dart (⊤ : SimpleGraph (Fin 3)).Dart R) -
        u • edgeMatrix (⊤ : SimpleGraph (Fin 3))).det =
      ((1 : Matrix (Fin 3) (Fin 3) R) - u • (⊤ : SimpleGraph (Fin 3)).adjMatrix R +
        u ^ 2 • (degMatrix (⊤ : SimpleGraph (Fin 3)) R - 1)).det := by
  have hcard : Fintype.card (Fin 3) ≤ (⊤ : SimpleGraph (Fin 3)).edgeFinset.card := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  have hsub : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card - Fintype.card (Fin 3) = 0 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  rw [thm_ihara_bass_det (⊤ : SimpleGraph (Fin 3)) u hcard, hsub, pow_zero, one_mul]

end HashimotoBass

end Papers.arxiv_2012_09619
