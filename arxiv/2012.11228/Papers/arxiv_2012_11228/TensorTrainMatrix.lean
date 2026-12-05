module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Menzen, Manon Kok, Kim Batselier,
   "Alternating Linear Scheme in a Bayesian Framework for Low-Rank Tensor Approximation",
   arXiv:2012.11228, https://arxiv.org/abs/2012.11228, DOI: https://doi.org/10.1137/20m1386414.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_11228.TensorPreliminaries

/-!
# Tensor-Train Matrix Operations, Gram Contractions, and Fast Trace/Frobenius Extraction

Formalization of Definition 2.11 (`def:TTm`) and the TT-matrix outer-product and vector-contraction
diagrams (`fig:TTm`, `fig:ttmops`) of Section 2 (`2_Preliminaries.tex`, lines 179–198), the TTm
Gram and family-sum primitives used in Section 5 (`5_UT.tex`), and the fast TTm diagonal, trace,
and Frobenius-norm extractors of Sections 6.2–6.3 (`6_NumExp.tex`) of Clara Menzen, Manon Kok, and
Kim Batselier, *Alternating Linear Scheme in a Bayesian Framework for Low-Rank Tensor
Approximation* (`arXiv:2012.11228`).

## Main declarations

* **TTm algebraic & diagram operations (`def:TTm`, `fig:ttmops`)**:
  `TTMatrix.singleColDim`, `TTMatrix.singleColIdx`, `TTMatrix.singleColEquiv`,
  `TTMatrix.ofTTVecOuterVec`, `TTMatrix.evalMatrix_ofTTVecOuterVec`, `TTMatrix.ofTTVecOuterTTVec`,
  `TTMatrix.evalMatrix_ofTTVecOuterTTVec`, `TTMatrix.contractFirstCol`,
  `TTMatrix.eval_contractFirstCol`, `TTMatrix.toTTDecomposition`, `TTMatrix.smul`,
  `TTMatrix.evalMatrix_smul`, `TTMatrix.add`, `TTMatrix.evalMatrix_add`, `TTMatrix.gramFirstCol`,
  `TTMatrix.evalMatrix_gramFirstCol`.
* **Fast TTm diagonal, trace, and Frobenius extraction (`6_NumExp.tex` Sections 6.2–6.3)**:
  `TTMatrix.diagTT`, `TTMatrix.eval_diagTT`, `TTMatrix.tracePrefix`, `TTMatrix.traceFast`,
  `TTMatrix.traceFast_eq_trace_evalMatrix`, `TTMatrix.frobeniusNormFast`,
  `TTMatrix.sq_frobeniusNormFast`, plus `Fin 2` TTm witnesses.

## Source correspondence

* `2_Preliminaries.tex` (`arXiv:2012.11228`):
  , , .
* `5_UT.tex` (`arXiv:2012.11228`): .
* `6_NumExp.tex` (`arXiv:2012.11228`): Sections 6.2–6.3.

## Formalization Notes

None.
-/

public section

open Matrix TensorTrain
open scoped Kronecker Matrix

namespace Papers.arxiv_2012_11228

namespace TTMatrix
section Operations
variable {d : ℕ} {I J : Fin d → ℕ} {R : Type*}

/-- Column profile placing unsplit dimension `M` on mode `0` and dimension `1` on modes `p ≠ 0`. -/
@[expose] def singleColDim (d M : ℕ) (p : Fin d) : ℕ := if p.1 = 0 then M else 1

@[simp, grind =] theorem singleColDim_zero (d M : ℕ) (hd : 0 < d) :
    singleColDim d M ⟨0, hd⟩ = M := by simp [singleColDim]

@[simp, grind =] theorem singleColDim_ne_zero (d M : ℕ) {p : Fin d} (hp : p.1 ≠ 0) :
    singleColDim d M p = 1 := by simp [singleColDim, hp]

/-- Canonical multi-column index on `singleColDim d M` with mode-`0` coordinate `m : Fin M`. -/
@[expose] def singleColIdx {d M : ℕ} (m : Fin M) (p : Fin d) : Fin (singleColDim d M p) :=
  if h : p.1 = 0 then Fin.cast (by simp [singleColDim, h]) m
  else Fin.cast (by simp [singleColDim, h]) (0 : Fin 1)

theorem singleColIdx_def {d M : ℕ} (m : Fin M) (p : Fin d) :
    singleColIdx m p = if h : p.1 = 0 then Fin.cast (by simp [singleColDim, h]) m
      else Fin.cast (by simp [singleColDim, h]) (0 : Fin 1) := by rfl

@[simp, grind =] theorem singleColIdx_zero {d M : ℕ} (hd : 0 < d) (m : Fin M) :
    Fin.cast (singleColDim_zero d M hd) (singleColIdx m ⟨0, hd⟩) = m := by ext; simp [singleColIdx]

/-- Equivalence identifying multi-column indices on `singleColDim d M` with `Fin M` for `0 < d`. -/
@[expose] def singleColEquiv {d M : ℕ} (hd : 0 < d) :
    ((p : Fin d) → Fin (singleColDim d M p)) ≃ Fin M where
  toFun j := Fin.cast (singleColDim_zero d M hd) (j ⟨0, hd⟩)
  invFun := singleColIdx
  left_inv j := funext fun p ↦ by
    by_cases hp : p.1 = 0
    · have hp0 : p = ⟨0, hd⟩ := Fin.ext hp; subst hp0; ext; simp [singleColIdx]
    · ext; have h1 : (j p).1 < 1 := by simpa [singleColDim, hp] using (j p).2
      simp [singleColIdx, hp]; omega
  right_inv m := singleColIdx_zero hd m

/-- Outer product of a TT vector `A` and a vector `b : Fin M → R` coupled at mode `0`
(`fig:ttmops` top). -/
def ofTTVecOuterVec [Mul R] {r : Fin (d + 1) → ℕ} {M : ℕ}
    (A : TTDecomposition d I r R) (b : Fin M → R) : TTMatrix d I (singleColDim d M) r R where
  cores p α ip jp β :=
    if h : p.1 = 0 then A.cores p α ip β * b (Fin.cast (by simp [singleColDim, h]) jp)
    else A.cores p α ip β

@[simp, grind =] theorem ofTTVecOuterVec_cores [Mul R] {r : Fin (d + 1) → ℕ} {M : ℕ}
    (A : TTDecomposition d I r R) (b : Fin M → R) (p : Fin d)
    (α : Fin (r p.castSucc)) (ip : Fin (I p)) (jp : Fin (singleColDim d M p))
    (β : Fin (r p.succ)) :
    (ofTTVecOuterVec A b).cores p α ip jp β =
      if h : p.1 = 0 then A.cores p α ip β * b (Fin.cast (by simp [singleColDim, h]) jp)
      else A.cores p α ip β := by rfl

/-- Outer product of two TT vectors `A` and `B`, with bond-rank profile `fun k ↦ rA k * rB k`
(`fig:ttmops` middle). -/
def ofTTVecOuterTTVec [Mul R] {rA rB : Fin (d + 1) → ℕ}
    (A : TTDecomposition d I rA R) (B : TTDecomposition d J rB R) :
    TTMatrix d I J (fun k ↦ rA k * rB k) R where
  cores p α ip jp β :=
    A.cores p (finProdFinEquiv.symm α).1 ip (finProdFinEquiv.symm β).1 *
    B.cores p (finProdFinEquiv.symm α).2 jp (finProdFinEquiv.symm β).2

@[simp, grind =] theorem ofTTVecOuterTTVec_cores [Mul R] {rA rB : Fin (d + 1) → ℕ}
    (A : TTDecomposition d I rA R) (B : TTDecomposition d J rB R) (p : Fin d)
    (α : Fin (rA p.castSucc * rB p.castSucc)) (ip : Fin (I p)) (jp : Fin (J p))
    (β : Fin (rA p.succ * rB p.succ)) :
    (ofTTVecOuterTTVec A B).cores p α ip jp β =
      A.cores p (finProdFinEquiv.symm α).1 ip (finProdFinEquiv.symm β).1 *
      B.cores p (finProdFinEquiv.symm α).2 jp (finProdFinEquiv.symm β).2 := by rfl

/-- Contract a TTm `C` (column profile `singleColDim d M`) against `b : Fin M → R` at mode `0`
(`fig:ttmops` bottom). -/
def contractFirstCol [Semiring R] {r : Fin (d + 1) → ℕ} {M : ℕ}
    (C : TTMatrix d I (singleColDim d M) r R) (b : Fin M → R) : TTDecomposition d I r R where
  cores p α ip β :=
    if h : p.1 = 0 then
      ∑ m : Fin M, b m * C.cores p α ip (Fin.cast (by simp [singleColDim, h]) m) β
    else C.cores p α ip (Fin.cast (by simp [singleColDim, h]) (0 : Fin 1)) β

@[simp, grind =] theorem contractFirstCol_cores [Semiring R] {r : Fin (d + 1) → ℕ} {M : ℕ}
    (C : TTMatrix d I (singleColDim d M) r R) (b : Fin M → R) (p : Fin d)
    (α : Fin (r p.castSucc)) (ip : Fin (I p)) (β : Fin (r p.succ)) :
    (C.contractFirstCol b).cores p α ip β =
      if h : p.1 = 0 then
        ∑ m : Fin M, b m * C.cores p α ip (Fin.cast (by simp [singleColDim, h]) m) β
      else C.cores p α ip (Fin.cast (by simp [singleColDim, h]) (0 : Fin 1)) β := by rfl

/-- Flatten a `TTMatrix d I J r R` into a `TTDecomposition d (fun p ↦ I p * J p) r R` by pairing
row and column indices via `finProdFinEquiv`. -/
def toTTDecomposition {r : Fin (d + 1) → ℕ} (A : TTMatrix d I J r R) :
    TTDecomposition d (fun p ↦ I p * J p) r R where
  cores p α s β := A.cores p α (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 β

@[simp, grind =] theorem toTTDecomposition_cores {r : Fin (d + 1) → ℕ} (A : TTMatrix d I J r R)
    (p : Fin d) (α : Fin (r p.castSucc)) (s : Fin (I p * J p)) (β : Fin (r p.succ)) :
    A.toTTDecomposition.cores p α s β =
      A.cores p α (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 β := by rfl

/-- Scalar multiplication of a TTm by scaling core `0`, delegating to `TTDecomposition.smul`. -/
def smul [Mul R] {r : Fin (d + 1) → ℕ} (c : R) (A : TTMatrix d I J r R) : TTMatrix d I J r R where
  cores p α ip jp β := (A.toTTDecomposition.smul c).cores p α (finProdFinEquiv (ip, jp)) β

@[simp, grind =] theorem smul_cores [Mul R] {r : Fin (d + 1) → ℕ} (c : R) (A : TTMatrix d I J r R)
    (p : Fin d) (α : Fin (r p.castSucc)) (ip : Fin (I p)) (jp : Fin (J p)) (β : Fin (r p.succ)) :
    (A.smul c).cores p α ip jp β =
      (A.toTTDecomposition.smul c).cores p α (finProdFinEquiv (ip, jp)) β := by rfl

/-- Direct sum of two TT matrices with unit boundary ranks, delegating to `TTDecomposition.add` on
paired `(I p, J p)` modes via `finProdFinEquiv`. -/
def add [AddZeroClass R] {r₁ r₂ : Fin (d + 1) → ℕ}
    (A₁ : TTMatrix d I J r₁ R) (A₂ : TTMatrix d I J r₂ R)
    (hr10 : r₁ 0 = 1) (hr1d : r₁ (Fin.last d) = 1)
    (hr20 : r₂ 0 = 1) (hr2d : r₂ (Fin.last d) = 1) :
    TTMatrix d I J (sumRank r₁ r₂) R where
  cores p α ip jp β :=
    (A₁.toTTDecomposition.add A₂.toTTDecomposition hr10 hr1d hr20 hr2d).cores p α
      (finProdFinEquiv (ip, jp)) β

@[simp, grind =] theorem add_cores [AddZeroClass R] {r₁ r₂ : Fin (d + 1) → ℕ}
    (A₁ : TTMatrix d I J r₁ R) (A₂ : TTMatrix d I J r₂ R)
    (hr10 : r₁ 0 = 1) (hr1d : r₁ (Fin.last d) = 1)
    (hr20 : r₂ 0 = 1) (hr2d : r₂ (Fin.last d) = 1)
    (p : Fin d) (α : Fin ((sumRank r₁ r₂) p.castSucc)) (ip : Fin (I p)) (jp : Fin (J p))
    (β : Fin ((sumRank r₁ r₂) p.succ)) :
    (A₁.add A₂ hr10 hr1d hr20 hr2d).cores p α ip jp β =
      (A₁.toTTDecomposition.add A₂.toTTDecomposition hr10 hr1d hr20 hr2d).cores p α
        (finProdFinEquiv (ip, jp)) β := by rfl

/-- Weighted Gram contraction of a TTm `C` (column profile `singleColDim d M`) against itself
across `w • 1_M` at mode `0`, returning a TTm `d I I (fun k ↦ r k * r k) R` (`fig:UT_op`). -/
def gramFirstCol [Semiring R] {r : Fin (d + 1) → ℕ} {M : ℕ}
    (w : R) (C : TTMatrix d I (singleColDim d M) r R) : TTMatrix d I I (fun k ↦ r k * r k) R where
  cores p α ip₁ ip₂ β :=
    if h : p.1 = 0 then
      w * ∑ m : Fin M,
        C.cores p (finProdFinEquiv.symm α).1 ip₁ (Fin.cast (by simp [singleColDim, h]) m)
          (finProdFinEquiv.symm β).1 *
        C.cores p (finProdFinEquiv.symm α).2 ip₂ (Fin.cast (by simp [singleColDim, h]) m)
          (finProdFinEquiv.symm β).2
    else
      C.cores p (finProdFinEquiv.symm α).1 ip₁
        (Fin.cast (by simp [singleColDim, h]) (0 : Fin 1)) (finProdFinEquiv.symm β).1 *
      C.cores p (finProdFinEquiv.symm α).2 ip₂
        (Fin.cast (by simp [singleColDim, h]) (0 : Fin 1)) (finProdFinEquiv.symm β).2

@[simp, grind =] theorem gramFirstCol_cores_zero [Semiring R] {r : Fin (d + 1) → ℕ} {M : ℕ}
    (w : R) (C : TTMatrix d I (singleColDim d M) r R) {p : Fin d} (hp : p.1 = 0)
    (α : Fin (r p.castSucc * r p.castSucc)) (ip₁ ip₂ : Fin (I p))
    (β : Fin (r p.succ * r p.succ)) :
    (C.gramFirstCol w).cores p α ip₁ ip₂ β =
      w * ∑ m : Fin M,
        C.cores p (finProdFinEquiv.symm α).1 ip₁ (Fin.cast (by simp [singleColDim, hp]) m)
          (finProdFinEquiv.symm β).1 *
        C.cores p (finProdFinEquiv.symm α).2 ip₂ (Fin.cast (by simp [singleColDim, hp]) m)
          (finProdFinEquiv.symm β).2 := by simp [gramFirstCol, hp]

@[simp, grind =] theorem gramFirstCol_cores_ne_zero [Semiring R] {r : Fin (d + 1) → ℕ} {M : ℕ}
    (w : R) (C : TTMatrix d I (singleColDim d M) r R) {p : Fin d} (hp : p.1 ≠ 0)
    (α : Fin (r p.castSucc * r p.castSucc)) (ip₁ ip₂ : Fin (I p))
    (β : Fin (r p.succ * r p.succ)) :
    (C.gramFirstCol w).cores p α ip₁ ip₂ β =
      C.cores p (finProdFinEquiv.symm α).1 ip₁
        (Fin.cast (by simp [singleColDim, hp]) (0 : Fin 1)) (finProdFinEquiv.symm β).1 *
      C.cores p (finProdFinEquiv.symm α).2 ip₂
        (Fin.cast (by simp [singleColDim, hp]) (0 : Fin 1)) (finProdFinEquiv.symm β).2 := by
  simp [gramFirstCol, hp]

/-- Extract the diagonal of a square `TTMatrix d I I r R` directly as a `TTDecomposition d I r R`
without forming `evalMatrix` (`6_NumExp.tex` Section 6.3). -/
def diagTT {r : Fin (d + 1) → ℕ} (C : TTMatrix d I I r R) : TTDecomposition d I r R where
  cores p α ip β := C.cores p α ip ip β

theorem diagTT_def {r : Fin (d + 1) → ℕ} (C : TTMatrix d I I r R) :
    C.diagTT = ⟨fun p α ip β ↦ C.cores p α ip ip β⟩ := by rfl

@[simp, grind =] theorem diagTT_cores {r : Fin (d + 1) → ℕ} (C : TTMatrix d I I r R) (p : Fin d)
    (α : Fin (r p.castSucc)) (ip : Fin (I p)) (β : Fin (r p.succ)) :
    C.diagTT.cores p α ip β = C.cores p α ip ip β := by rfl

/-- Prefix matrix chain of mode-trace-contracted cores `∑ ip, C.slice p ip ip`. -/
def tracePrefix [Semiring R] {r : Fin (d + 1) → ℕ} (C : TTMatrix d I I r R) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _ => 1
  | k + 1, hk =>
      C.tracePrefix k (Nat.le_of_succ_le hk) * ∑ s : Fin (I ⟨k, hk⟩), C.slice ⟨k, hk⟩ s s

@[simp, grind =] theorem tracePrefix_zero [Semiring R] {r : Fin (d + 1) → ℕ}
    (C : TTMatrix d I I r R) (h₀ : 0 ≤ d) : C.tracePrefix 0 h₀ = 1 := by rfl

@[simp, grind =] theorem tracePrefix_succ [Semiring R] {r : Fin (d + 1) → ℕ}
    (C : TTMatrix d I I r R) (k : ℕ) (hk : k + 1 ≤ d) :
    C.tracePrefix (k + 1) hk =
      C.tracePrefix k (Nat.le_of_succ_le hk) * ∑ s : Fin (I ⟨k, hk⟩), C.slice ⟨k, hk⟩ s s := by
  rfl

/-- Fast `O(d I R^2)` matrix trace of a square `TTMatrix` extracted from `tracePrefix d`
(`6_NumExp.tex` Section 6.2 `fig:P`). -/
def traceFast [Semiring R] {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (C : TTMatrix d I I r R) : R :=
  C.tracePrefix d le_rfl ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩

theorem traceFast_def [Semiring R] {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (C : TTMatrix d I I r R) :
    C.traceFast =
      C.tracePrefix d le_rfl ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl

/-- Fast `O(d I J R^4)` Frobenius norm `√(∑ i, ∑ j, (C.evalMatrix i j)^2)` of a `TTMatrix`
extracted directly from TTm cores without forming `C.evalMatrix` (`6_NumExp.tex` Section 6.2). -/
noncomputable def frobeniusNormFast {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (C : TTMatrix d I J r ℝ) : ℝ :=
  Real.sqrt (ofTTVecOuterTTVec C.toTTDecomposition C.toTTDecomposition).traceFast

theorem frobeniusNormFast_def {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (C : TTMatrix d I J r ℝ) :
    C.frobeniusNormFast =
      Real.sqrt (ofTTVecOuterTTVec C.toTTDecomposition C.toTTDecomposition).traceFast := by rfl

end Operations

section OperationsProps
variable {d : ℕ} {I J : Fin d → ℕ} {R : Type*}

/-- Evaluating `TTMatrix.ofTTVecOuterVec A b` at column `j` equals `b (j_0) * A.eval i`
(`fig:ttmops` top). -/
theorem evalMatrix_ofTTVecOuterVec [CommSemiring R] {r : Fin (d + 1) → ℕ} {M : ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (A : TTDecomposition d I r R) (b : Fin M → R)
    (hd : 0 < d) (i : (p : Fin d) → Fin (I p)) (j : (p : Fin d) → Fin (singleColDim d M p)) :
    (ofTTVecOuterVec A b).evalMatrix i j =
      b (Fin.cast (singleColDim_zero d M hd) (j ⟨0, hd⟩)) * A.eval i := by
  let c : R := b (Fin.cast (singleColDim_zero d M hd) (j ⟨0, hd⟩))
  have hpref : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ d),
      (ofTTVecOuterVec A b).prefixMat k hk i j = c • A.prefixMat k hk i := by
    intro k hk1 hk; induction k with
    | zero => omega
    | succ k ih =>
      rw [TTMatrix.prefixMat_succ, TTDecomposition.prefixMat_succ]
      by_cases hk0 : k = 0
      · subst hk0
        have hs : (ofTTVecOuterVec A b).slice ⟨0, hk⟩ (i ⟨0, hk⟩) (j ⟨0, hk⟩) =
            c • A.slice ⟨0, hk⟩ (i ⟨0, hk⟩) := by
          ext α β; simp only [TTMatrix.slice_apply, ofTTVecOuterVec_cores, ↓reduceDIte,
            Matrix.smul_apply, TTDecomposition.slice_apply, smul_eq_mul, mul_comm, c]
        rw [TTMatrix.prefixMat_zero, TTDecomposition.prefixMat_zero, hs, Matrix.mul_smul]
      · have hs : (ofTTVecOuterVec A b).slice ⟨k, hk⟩ (i ⟨k, hk⟩) (j ⟨k, hk⟩) =
            A.slice ⟨k, hk⟩ (i ⟨k, hk⟩) := by ext α β; simp [ofTTVecOuterVec_cores, hk0]
        rw [ih (Nat.pos_of_ne_zero hk0) (Nat.le_of_succ_le hk), hs, Matrix.smul_mul]
  rw [evalMatrix_apply, hpref d hd le_rfl, Matrix.smul_apply, smul_eq_mul, TTDecomposition.eval_def]

private lemma finProdFinEquiv_symm_zero_fst {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : 0 < a * b) :
    (finProdFinEquiv.symm (⟨0, h⟩ : Fin (a * b))).1 = ⟨0, ha⟩ := by
  have heq : finProdFinEquiv.symm (⟨0, h⟩ : Fin (a * b)) = (⟨0, ha⟩, ⟨0, hb⟩) := by
    apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [finProdFinEquiv]
  exact congrArg Prod.fst heq

private lemma finProdFinEquiv_symm_zero_snd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : 0 < a * b) :
    (finProdFinEquiv.symm (⟨0, h⟩ : Fin (a * b))).2 = ⟨0, hb⟩ := by
  have heq : finProdFinEquiv.symm (⟨0, h⟩ : Fin (a * b)) = (⟨0, ha⟩, ⟨0, hb⟩) := by
    apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [finProdFinEquiv]
  exact congrArg Prod.snd heq

/-- Evaluating `TTMatrix.ofTTVecOuterTTVec A B` yields `Matrix.vecMulVec A.eval B.eval`
(`fig:ttmops` middle). -/
theorem evalMatrix_ofTTVecOuterTTVec [CommSemiring R] {rA rB : Fin (d + 1) → ℕ}
    [NeZero (rA 0)] [NeZero (rA (Fin.last d))] [NeZero (rB 0)] [NeZero (rB (Fin.last d))]
    (A : TTDecomposition d I rA R) (B : TTDecomposition d J rB R) :
    (ofTTVecOuterTTVec A B).evalMatrix = Matrix.vecMulVec A.eval B.eval := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ d)
      (i : (p : Fin d) → Fin (I p)) (j : (p : Fin d) → Fin (J p))
      (α : Fin (rA ⟨0, Nat.zero_lt_succ d⟩ * rB ⟨0, Nat.zero_lt_succ d⟩))
      (β : Fin (rA ⟨k, Nat.lt_succ_of_le hk⟩ * rB ⟨k, Nat.lt_succ_of_le hk⟩)),
      (ofTTVecOuterTTVec A B).prefixMat k hk i j α β =
        A.prefixMat k hk i (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm β).1 *
        B.prefixMat k hk j (finProdFinEquiv.symm α).2 (finProdFinEquiv.symm β).2 := by
    intro k hk i j; induction k with
    | zero =>
      intro α β
      simp only [TTMatrix.prefixMat_zero, TTDecomposition.prefixMat_zero, Matrix.one_apply]
      by_cases h : α = β
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, mul_one]
      · have hne : (finProdFinEquiv.symm α).1 ≠ (finProdFinEquiv.symm β).1 ∨
            (finProdFinEquiv.symm α).2 ≠ (finProdFinEquiv.symm β).2 := by
          by_contra hboth; push Not at hboth
          exact h (finProdFinEquiv.symm.injective (Prod.ext hboth.1 hboth.2))
        rcases hne with h1 | h2
        · rw [ite_eq_right h, ite_eq_right h1, zero_mul]
        · rw [ite_eq_right h, ite_eq_right h2, mul_zero]
    | succ k ih =>
      intro α β
      rw [TTMatrix.prefixMat_succ, Matrix.mul_apply, TTDecomposition.prefixMat_succ,
        TTDecomposition.prefixMat_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum,
        ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun γA _ ↦ Finset.sum_congr rfl fun γB _ ↦ ?_
      rw [ih (Nat.le_of_succ_le hk) α (finProdFinEquiv (γA, γB)), TTMatrix.slice_apply,
        ofTTVecOuterTTVec_cores]
      simp only [Equiv.symm_apply_apply, TTDecomposition.slice_apply]; ring
  ext i j
  rw [evalMatrix_apply, hpref d le_rfl i j, Matrix.vecMulVec_apply, TTDecomposition.eval_def,
    TTDecomposition.eval_def]
  exact congrArg₂ (· * ·)
    (congrArg₂ (A.prefixMat d le_rfl i)
      (finProdFinEquiv_symm_zero_fst (NeZero.pos (rA 0)) (NeZero.pos (rB 0)) _)
      (finProdFinEquiv_symm_zero_fst (NeZero.pos (rA (Fin.last d)))
        (NeZero.pos (rB (Fin.last d))) _))
    (congrArg₂ (B.prefixMat d le_rfl j)
      (finProdFinEquiv_symm_zero_snd (NeZero.pos (rA 0)) (NeZero.pos (rB 0)) _)
      (finProdFinEquiv_symm_zero_snd (NeZero.pos (rA (Fin.last d)))
        (NeZero.pos (rB (Fin.last d))) _))

/-- Evaluating `C.contractFirstCol b` yields the `b`-weighted sum of the columns of `C`
(`fig:ttmops` bottom). -/
theorem eval_contractFirstCol [CommSemiring R] {r : Fin (d + 1) → ℕ} {M : ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (C : TTMatrix d I (singleColDim d M) r R) (b : Fin M → R) (hd : 0 < d) :
    (C.contractFirstCol b).eval =
      ∑ m : Fin M, b m • (fun i ↦ C.evalMatrix i (singleColIdx m)) := by
  have hpref : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ d) (i : (p : Fin d) → Fin (I p)),
      (C.contractFirstCol b).prefixMat k hk i =
        ∑ m : Fin M, b m • C.prefixMat k hk i (singleColIdx m) := by
    intro k hk1 hk i; induction k with
    | zero => omega
    | succ k ih =>
      rw [TTDecomposition.prefixMat_succ]
      by_cases hk0 : k = 0
      · subst hk0
        rw [TTDecomposition.prefixMat_zero, Matrix.one_mul]; ext α β
        simp only [TTDecomposition.slice_apply, contractFirstCol_cores, ↓reduceDIte,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, TTMatrix.prefixMat_succ,
          TTMatrix.prefixMat_zero, Matrix.one_mul, TTMatrix.slice_apply, singleColIdx_def]
      · rw [ih (Nat.pos_of_ne_zero hk0) (Nat.le_of_succ_le hk), Matrix.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [TTMatrix.prefixMat_succ, Matrix.smul_mul]
        have hs : (C.contractFirstCol b).slice ⟨k, hk⟩ (i ⟨k, hk⟩) =
            C.slice ⟨k, hk⟩ (i ⟨k, hk⟩) (singleColIdx m ⟨k, hk⟩) := by
          ext α β
          rw [TTDecomposition.slice_apply, contractFirstCol_cores, TTMatrix.slice_apply,
            singleColIdx_def]; simp [hk0]
        rw [hs]
  ext i
  rw [TTDecomposition.eval_def, hpref d hd le_rfl i, Matrix.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.smul_apply, Pi.smul_apply, evalMatrix_apply]

theorem prefixMat_eq_toTTDecomposition [Semiring R] {r : Fin (d + 1) → ℕ}
    (A : TTMatrix d I J r R) (k : ℕ) (hk : k ≤ d)
    (i : (p : Fin d) → Fin (I p)) (j : (p : Fin d) → Fin (J p)) :
    A.prefixMat k hk i j =
      A.toTTDecomposition.prefixMat k hk (fun p ↦ finProdFinEquiv (i p, j p)) := by
  induction k with
  | zero => rw [TTMatrix.prefixMat_zero, TTDecomposition.prefixMat_zero]
  | succ k ih =>
    rw [TTMatrix.prefixMat_succ, TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hk)]
    congr 1; ext α β; rw [TTMatrix.slice_apply, TTDecomposition.slice_apply,
      toTTDecomposition_cores, Equiv.symm_apply_apply]

/-- Evaluating `A.smul c` yields `c • A.evalMatrix` when `0 < d`. -/
theorem evalMatrix_smul [CommSemiring R] {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (c : R) (A : TTMatrix d I J r R) (hd : 0 < d) :
    (A.smul c).evalMatrix = c • A.evalMatrix := by
  have hto : (A.smul c).toTTDecomposition = A.toTTDecomposition.smul c := by
    ext p α s β
    rw [toTTDecomposition_cores, smul_cores, Equiv.apply_symm_apply]
  ext i j
  rw [Matrix.smul_apply, evalMatrix_apply, evalMatrix_apply, prefixMat_eq_toTTDecomposition,
    prefixMat_eq_toTTDecomposition, hto, ← TTDecomposition.eval_def, ← TTDecomposition.eval_def]
  exact congr_fun (A.toTTDecomposition.eval_smul c hd) (fun p ↦ finProdFinEquiv (i p, j p))

/-- Evaluating the TTm direct sum `A₁.add A₂` yields `A₁.evalMatrix + A₂.evalMatrix` for `0 < d`.
-/
theorem evalMatrix_add [Semiring R] {r₁ r₂ : Fin (d + 1) → ℕ}
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    (A₁ : TTMatrix d I J r₁ R) (A₂ : TTMatrix d I J r₂ R)
    (hr10 : r₁ 0 = 1) (hr1d : r₁ (Fin.last d) = 1)
    (hr20 : r₂ 0 = 1) (hr2d : r₂ (Fin.last d) = 1) (hd : 0 < d) :
    (A₁.add A₂ hr10 hr1d hr20 hr2d).evalMatrix = A₁.evalMatrix + A₂.evalMatrix := by
  have hto : (A₁.add A₂ hr10 hr1d hr20 hr2d).toTTDecomposition =
      A₁.toTTDecomposition.add A₂.toTTDecomposition hr10 hr1d hr20 hr2d := by
    ext p α s β
    rw [toTTDecomposition_cores, add_cores, Equiv.apply_symm_apply]
  ext i j
  rw [Matrix.add_apply, evalMatrix_apply, evalMatrix_apply, evalMatrix_apply,
    prefixMat_eq_toTTDecomposition, prefixMat_eq_toTTDecomposition, prefixMat_eq_toTTDecomposition,
    hto, ← TTDecomposition.eval_def, ← TTDecomposition.eval_def, ← TTDecomposition.eval_def]
  exact congr_fun (A₁.toTTDecomposition.eval_add A₂.toTTDecomposition hr10 hr1d hr20 hr2d hd)
    (fun p ↦ finProdFinEquiv (i p, j p))

/-- Evaluating `C.gramFirstCol w` recovers the weighted sum of column outer products for `0 < d`. -/
theorem evalMatrix_gramFirstCol [CommSemiring R] {r : Fin (d + 1) → ℕ} {M : ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (w : R) (C : TTMatrix d I (singleColDim d M) r R) (hd : 0 < d) :
    (C.gramFirstCol w).evalMatrix =
      ∑ m : Fin M, w • Matrix.vecMulVec (fun i ↦ C.evalMatrix i (singleColIdx m))
          (fun i ↦ C.evalMatrix i (singleColIdx m)) := by
  have hpref : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ d) (i₁ i₂ : (p : Fin d) → Fin (I p))
      (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩ * r ⟨0, Nat.zero_lt_succ d⟩))
      (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩ * r ⟨k, Nat.lt_succ_of_le hk⟩)),
      (C.gramFirstCol w).prefixMat k hk i₁ i₂ α β =
        w * ∑ m : Fin M,
          C.prefixMat k hk i₁ (singleColIdx m)
            (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm β).1 *
          C.prefixMat k hk i₂ (singleColIdx m)
            (finProdFinEquiv.symm α).2 (finProdFinEquiv.symm β).2 := by
    intro k hk1 hk i₁ i₂; induction k with
    | zero => omega
    | succ k ih =>
      intro α β; by_cases hk0 : k = 0
      · subst hk0
        rw [TTMatrix.prefixMat_succ, TTMatrix.prefixMat_zero, Matrix.one_mul,
          TTMatrix.slice_apply, gramFirstCol_cores_zero w C rfl]; congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [TTMatrix.prefixMat_succ, TTMatrix.prefixMat_zero, Matrix.one_mul,
          TTMatrix.prefixMat_succ, TTMatrix.prefixMat_zero, Matrix.one_mul,
          TTMatrix.slice_apply, TTMatrix.slice_apply, singleColIdx_def]; simp
      · rw [TTMatrix.prefixMat_succ, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
          Fintype.sum_prod_type]
        let f : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) →
            Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) → Fin M → R :=
          fun γ₁ γ₂ m ↦
            (C.prefixMat k (Nat.le_of_succ_le hk) i₁ (singleColIdx m)
                (finProdFinEquiv.symm α).1 γ₁ *
              C.slice ⟨k, hk⟩ (i₁ ⟨k, hk⟩) (singleColIdx m ⟨k, hk⟩)
                γ₁ (finProdFinEquiv.symm β).1) *
            (C.prefixMat k (Nat.le_of_succ_le hk) i₂ (singleColIdx m)
                (finProdFinEquiv.symm α).2 γ₂ *
              C.slice ⟨k, hk⟩ (i₂ ⟨k, hk⟩) (singleColIdx m ⟨k, hk⟩)
                γ₂ (finProdFinEquiv.symm β).2)
        have hstep : ∀ γ₁ γ₂, (C.gramFirstCol w).prefixMat k (Nat.le_of_succ_le hk) i₁ i₂ α
              (finProdFinEquiv (γ₁, γ₂)) * (C.gramFirstCol w).slice ⟨k, hk⟩ (i₁ ⟨k, hk⟩)
              (i₂ ⟨k, hk⟩) (finProdFinEquiv (γ₁, γ₂)) β = w * ∑ m, f γ₁ γ₂ m := fun γ₁ γ₂ ↦ by
          rw [ih (Nat.pos_of_ne_zero hk0) (Nat.le_of_succ_le hk), TTMatrix.slice_apply,
            gramFirstCol_cores_ne_zero w C hk0, Equiv.symm_apply_apply, mul_assoc, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [f]
          rw [TTMatrix.slice_apply, TTMatrix.slice_apply, singleColIdx_def, dite_eq_right hk0]; ring
        simp_rw [hstep, ← Finset.mul_sum]; congr 1
        have hswap : ∑ γ₁, ∑ γ₂, ∑ m, f γ₁ γ₂ m = ∑ m, ∑ γ₁, ∑ γ₂, f γ₁ γ₂ m := by
          calc _ = ∑ γ₁, ∑ m, ∑ γ₂, f γ₁ γ₂ m := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hswap]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [TTMatrix.prefixMat_succ, TTMatrix.prefixMat_succ, Matrix.mul_apply, Matrix.mul_apply,
          Finset.sum_mul_sum]
  ext i₁ i₂; rw [evalMatrix_apply, hpref d hd le_rfl i₁ i₂, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, evalMatrix_apply, evalMatrix_apply]
  exact congrArg (w * ·) (congrArg₂ (· * ·)
    (congrArg₂ (C.prefixMat d le_rfl i₁ (singleColIdx m))
      (finProdFinEquiv_symm_zero_fst (NeZero.pos (r 0)) (NeZero.pos (r 0)) _)
      (finProdFinEquiv_symm_zero_fst (NeZero.pos (r (Fin.last d)))
        (NeZero.pos (r (Fin.last d))) _))
    (congrArg₂ (C.prefixMat d le_rfl i₂ (singleColIdx m))
      (finProdFinEquiv_symm_zero_snd (NeZero.pos (r 0)) (NeZero.pos (r 0)) _)
      (finProdFinEquiv_symm_zero_snd (NeZero.pos (r (Fin.last d)))
        (NeZero.pos (r (Fin.last d))) _)))

/-- Evaluating `C.diagTT` at `idx` recovers the `(idx, idx)` diagonal entry of `C.evalMatrix`. -/
theorem eval_diagTT [Semiring R] {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (C : TTMatrix d I I r R) (idx : (p : Fin d) → Fin (I p)) :
    C.diagTT.eval idx = C.evalMatrix idx idx := by
  have hpref (k : ℕ) (hk : k ≤ d) : C.diagTT.prefixMat k hk idx = C.prefixMat k hk idx idx := by
    induction k with
    | zero => rw [TTDecomposition.prefixMat_zero, TTMatrix.prefixMat_zero]
    | succ k ih =>
      rw [TTDecomposition.prefixMat_succ, TTMatrix.prefixMat_succ, ih (Nat.le_of_succ_le hk)]
      congr 1; ext α β; simp
  rw [TTDecomposition.eval_def, TTMatrix.evalMatrix_apply, hpref d le_rfl]

private def tracePrefixSplitEquiv (I : Fin d → ℕ) (k : ℕ) (hk : k + 1 ≤ d) :
    ((q : {q : Fin d // q.1 < k + 1}) → Fin (I q.1)) ≃
      (((q : {q : Fin d // q.1 < k}) → Fin (I q.1)) × Fin (I ⟨k, hk⟩)) where
  toFun u := (fun q ↦ u ⟨q.1, Nat.lt_succ_of_lt q.2⟩, u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
  invFun p q :=
    if hlt : q.1 < k then p.1 ⟨q.1, hlt⟩
    else Fin.cast (congrArg I (Fin.ext (by have hq : q.1.1 < k + 1 := q.2; dsimp; omega))) p.2
  left_inv u := funext fun ⟨q, hq⟩ ↦ by
    by_cases hlt : q.1 < k
    · simp [hlt]
    · have hqk : q = ⟨k, hk⟩ := Fin.ext (by have hq' : q.1 < k + 1 := hq; dsimp; omega)
      subst hqk; simp
  right_inv := fun ⟨lo, s⟩ ↦ Prod.ext (funext fun ⟨q, hq⟩ ↦ by simp [hq]) (by simp)

/-- `TTMatrix.traceFast` equals `Matrix.trace C.evalMatrix` (`6_NumExp.tex` Section 6.2 `fig:P`). -/
theorem traceFast_eq_trace_evalMatrix [CommSemiring R] {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (C : TTMatrix d I I r R) : C.traceFast = Matrix.trace C.evalMatrix := by
  have hpref (k : ℕ) (hk : k ≤ d) (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
      C.tracePrefix k hk ⟨0, NeZero.pos (r 0)⟩ β =
        ∑ u : ((q : {q : Fin d // q.1 < k}) → Fin (I q.1)),
          ttPrefixEnvMat C.diagTT k hk u β := by
    induction k with
    | zero =>
      have huniq : Unique ((q : {q : Fin d // q.1 < 0}) → Fin (I q.1)) :=
        ⟨⟨fun q ↦ absurd q.2 (Nat.not_lt_zero _)⟩, fun _ ↦ funext fun q ↦ absurd q.2 (by omega)⟩
      rw [Fintype.sum_unique]
      simp only [tracePrefix_zero, ttPrefixEnvMat_zero, Matrix.one_apply, Fin.ext_iff, eq_comm]
    | succ k ih =>
      rw [tracePrefix_succ, Matrix.mul_apply, ← (tracePrefixSplitEquiv I k hk).symm.sum_comp,
        Fintype.sum_prod_type]
      simp_rw [Matrix.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      calc ∑ s : Fin (I ⟨k, hk⟩), ∑ γ,
              C.tracePrefix k (Nat.le_of_succ_le hk) ⟨0, NeZero.pos (r 0)⟩ γ *
                C.slice ⟨k, hk⟩ s s γ β
          = ∑ s : Fin (I ⟨k, hk⟩), ∑ lo : ((q : {q : Fin d // q.1 < k}) → Fin (I q.1)),
              ttPrefixEnvMat C.diagTT (k + 1) hk
                ((tracePrefixSplitEquiv I k hk).symm (lo, s)) β := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have hexp (γ) : C.tracePrefix k (Nat.le_of_succ_le hk) ⟨0, NeZero.pos (r 0)⟩ γ *
                C.slice ⟨k, hk⟩ s s γ β = ∑ lo : ((q : {q : Fin d // q.1 < k}) → Fin (I q.1)),
                  ttPrefixEnvMat C.diagTT k (Nat.le_of_succ_le hk) lo γ *
                    C.slice ⟨k, hk⟩ s s γ β :=
              by rw [ih (Nat.le_of_succ_le hk) γ, Finset.sum_mul]
            simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lo _ ↦ ?_
            rw [ttPrefixEnvMat_succ]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
            have hlo : (fun q : {q : Fin d // q.1 < k} ↦
                (tracePrefixSplitEquiv I k hk).symm (lo, s) ⟨q.1, Nat.lt_succ_of_lt q.2⟩) = lo := by
              ext ⟨q, hq⟩; simp [tracePrefixSplitEquiv, hq]
            have hs : (tracePrefixSplitEquiv I k hk).symm (lo, s)
                ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩ = s := by
              simp [tracePrefixSplitEquiv]
            rw [hlo, hs, diagTT_cores, TTMatrix.slice_apply]
        _ = _ := Finset.sum_comm
  let eFull : ((p : Fin d) → Fin (I p)) ≃ ((q : {q : Fin d // q.1 < d}) → Fin (I q.1)) :=
    ⟨fun i q ↦ i q.1, fun u p ↦ u ⟨p, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [traceFast_def, hpref d le_rfl, Matrix.trace, ← eFull.sum_comp]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  change ttPrefixEnvMat C.diagTT d le_rfl (fun q ↦ idx q.1) _ = C.evalMatrix idx idx
  rw [ttPrefixEnvMat_eq_prefixMat, ← TTDecomposition.eval_def, C.eval_diagTT idx]

/-- `C.frobeniusNormFast ^ 2` equals the exact sum of squared entries of `C.evalMatrix`. -/
theorem sq_frobeniusNormFast {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (C : TTMatrix d I J r ℝ) :
    C.frobeniusNormFast ^ 2 =
      ∑ i : (p : Fin d) → Fin (I p), ∑ j : (p : Fin d) → Fin (J p), (C.evalMatrix i j) ^ 2 := by
  let e : (((p : Fin d) → Fin (I p)) × ((p : Fin d) → Fin (J p))) ≃
      ((p : Fin d) → Fin (I p * J p)) :=
    { toFun := fun ij p ↦ finProdFinEquiv (ij.1 p, ij.2 p)
      invFun := fun s ↦ (fun p ↦ (finProdFinEquiv.symm (s p)).1,
        fun p ↦ (finProdFinEquiv.symm (s p)).2)
      left_inv := fun ⟨i, j⟩ ↦ Prod.ext
        (funext fun p ↦ congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i p, j p)))
        (funext fun p ↦ congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i p, j p)))
      right_inv := fun s ↦ funext fun p ↦ finProdFinEquiv.apply_symm_apply (s p) }
  have htr : (ofTTVecOuterTTVec C.toTTDecomposition C.toTTDecomposition).traceFast =
      ∑ i : (p : Fin d) → Fin (I p), ∑ j : (p : Fin d) → Fin (J p), (C.evalMatrix i j) ^ 2 := by
    rw [traceFast_eq_trace_evalMatrix, evalMatrix_ofTTVecOuterTTVec, Matrix.trace, ← e.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : C.toTTDecomposition.eval (e (i, j)) = C.evalMatrix i j := by
      rw [TTDecomposition.eval_def, TTMatrix.evalMatrix_apply, prefixMat_eq_toTTDecomposition]; rfl
    rw [Matrix.diag_apply, Matrix.vecMulVec_apply, hev, sq]
  rw [frobeniusNormFast_def, htr]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end OperationsProps
end TTMatrix

section TTMWitnesses

/-- Positive TTm witness: `ofTTVecOuterTTVec` on two nontrivial rank-1 `2 × 2` TT vectors recovers
their nonzero outer product `Matrix.vecMulVec`. -/
theorem exists_ttMatrix_evalMatrix_eq_vecMulVec_fin_two :
    ∃ (A B : TTDecomposition 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ),
      (TTMatrix.ofTTVecOuterTTVec A B).evalMatrix = Matrix.vecMulVec A.eval B.eval ∧
      (TTMatrix.ofTTVecOuterTTVec A B).evalMatrix ≠ 0 := by
  let A := TTDecomposition.ofOuterProd (fun (_ : Fin 2) (i : Fin 2) ↦ (i.1 + 1 : ℝ))
  refine ⟨A, A, TTMatrix.evalMatrix_ofTTVecOuterTTVec A A, fun h0 ↦ ?_⟩
  have hval := congr_fun (congr_fun h0 (fun _ ↦ 0)) (fun _ ↦ 0)
  rw [TTMatrix.evalMatrix_ofTTVecOuterTTVec] at hval
  simp [A, TTDecomposition.eval_ofOuterProd, Matrix.vecMulVec_apply] at hval

/-- Negative TTm witness: a nonzero `2 × 2` TTm does not equal the zero matrix. -/
theorem exists_ttMatrix_evalMatrix_ne_zero_fin_two :
    ∃ M : TTMatrix 2 (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 1) ℝ, M.evalMatrix ≠ 0 :=
  ⟨⟨fun _ _ _ _ _ ↦ 1⟩, fun h ↦ by
    have h00 := congr_fun (congr_fun h (fun _ ↦ 0)) (fun _ ↦ 0)
    simp [TTMatrix.evalMatrix_apply, TTMatrix.prefixMat_succ, TTMatrix.prefixMat_zero,
      Matrix.mul_apply] at h00⟩

end TTMWitnesses

end Papers.arxiv_2012_11228
