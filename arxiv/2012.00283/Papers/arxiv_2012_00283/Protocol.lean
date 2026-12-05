module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chris Monico and Ayan Mahalanobis, "A remark on MAKE -- a Matrix Action Key Exchange",
arXiv:2012.00283 (v1), https://arxiv.org/abs/2012.00283. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# MAKE Protocol: Bilateral Semidirect Product and Key Exchange Agreement

This module formalizes Section 2 (*Description of MAKE*) of Chris Monico and Ayan Mahalanobis,
"A remark on MAKE -- a Matrix Action Key Exchange" (`arXiv:2012.00283v1`).

Given an additive semigroup $\mathcal{G}$ and a multiplicative semigroup $\mathcal{H}$ in a
semiring $\alpha$ (specifically $k \times k$ matrices over $\mathbb{F}_p$), the Matrix Action Key
Exchange (MAKE) protocol equips pairs $(G, H) \in \mathcal{G} \times \mathcal{H}$ with the
bilateral action product
$$(G_1, H_1) \cdot (G_2, H_2) = (H_2 G_1 H_2 + G_2, H_1 H_2).$$
Taking powers of $(M, H)$ yields $(M, H)^m = (A, H^m)$ and $(M, H)^n = (B, H^n)$, where
$$A = \sum_{i=0}^{m-1} H^i M H^i, \qquad B = \sum_{i=0}^{n-1} H^i M H^i.$$
Upon exchanging $A$ and $B$, Alice computes the first component of $(B, Q) \cdot (A, H^m)$, which is
$H^m B H^m + A$ (independent of $Q$), and Bob computes the first component of
$(A, Q) \cdot (B, H^n)$, which is $H^n A H^n + B$ (independent of $Q$). Both expressions equal the
common shared key
$$K = \sum_{i=0}^{m+n-1} H^i M H^i.$$

## Main declarations

* `Papers.arxiv_2012_00283.MAKEPair`: The carrier pair $(G, H)$ equipped with the MAKE bilateral
  action product.
* `Papers.arxiv_2012_00283.MAKEPair.mul_assoc_of_commute`: Associativity of the MAKE bilateral
  product when the second components commute.
* `Papers.arxiv_2012_00283.makeSum`: The geometric sandwich sum $\sum_{i=0}^{m-1} H^i M H^i$.
* `Papers.arxiv_2012_00283.MAKEPair.pow_eq`: The power formula
  $(M, H)^m = (\mathrm{makeSum}(M, H, m), H^m)$.
* `Papers.arxiv_2012_00283.makeAliceKey`, `Papers.arxiv_2012_00283.makeBobKey`,
  `Papers.arxiv_2012_00283.makeSharedKey`: Alice's derived key $H^m B H^m + A$, Bob's derived key
  $H^n A H^n + B$, and the shared key $K = \sum_{i=0}^{m+n-1} H^i M H^i$.
* `Papers.arxiv_2012_00283.makeAlice_semidirect_eq`,
  `Papers.arxiv_2012_00283.makeBob_semidirect_eq`: Protocol steps (v) and (vi) showing
  $(B, Q) \cdot (M, H)^m = (H^m B H^m + A, Q H^m)$ and
  $(A, Q) \cdot (M, H)^n = (H^n A H^n + B, Q H^n)$ with first components independent of $Q$.
* `Papers.arxiv_2012_00283.makeAliceKey_eq_makeSharedKey`,
  `Papers.arxiv_2012_00283.makeBobKey_eq_makeSharedKey`,
  `Papers.arxiv_2012_00283.makeAliceKey_eq_makeBobKey`,
  `Papers.arxiv_2012_00283.make_key_exchange_agreement`,
  `Papers.arxiv_2012_00283.make_matrix_key_exchange_agreement`: Key exchange agreement
  $H^m B H^m + A = H^n A H^n + B = K$.

## Source correspondence

* Section 2, semidirect product definition (lines 26–33): `MAKEPair`, `MAKEPair.instMul`,
  `MAKEPair.mul_def`.
* Section 2, steps (i)–(iv) and power expansion (lines 39–48, 61–62): `makeSum`,
  `MAKEPair.pow_eq`.
* Section 2, step (v) (lines 49–53): `makeAliceKey`, `makeAlice_semidirect_eq`,
  `makeAlice_semidirect_fst`.
* Section 2, step (vi) (lines 54–57): `makeBobKey`, `makeBob_semidirect_eq`,
  `makeBob_semidirect_fst`.
* Section 2, key agreement identity (lines 59–65): `makeSharedKey`,
  `makeAliceKey_eq_makeSharedKey`, `makeBobKey_eq_makeSharedKey`, `makeAliceKey_eq_makeBobKey`,
  `make_key_exchange_agreement`, `make_matrix_key_exchange_agreement`.
-/

public section

namespace Papers.arxiv_2012_00283

/-- A pair $(G, H) \in \mathcal{G} \ltimes \mathcal{H}$ in the Matrix Action Key Exchange (MAKE)
bilateral action product, where `fst` is the additive component and `snd` is the multiplicative
component. -/
@[ext]
structure MAKEPair (α : Type*) where
  /-- The additive component $G \in \mathcal{G}$. -/
  fst : α
  /-- The multiplicative component $H \in \mathcal{H}$. -/
  snd : α
  deriving DecidableEq

namespace MAKEPair

variable {α : Type*}

/-- Canonical equivalence between `MAKEPair α` and `α × α`. -/
def equivProd (α : Type*) : MAKEPair α ≃ α × α where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivProd_apply (p : MAKEPair α) : equivProd α p = (p.fst, p.snd) := by
  rfl

@[simp, grind =]
theorem equivProd_symm_apply (p : α × α) : (equivProd α).symm p = ⟨p.1, p.2⟩ := by
  rfl

section One

variable [Zero α] [One α]

/-- The identity element $(0, 1)$ of `MAKEPair α`. -/
instance instOne : One (MAKEPair α) where
  one := ⟨0, 1⟩

/-- Unfolding lemma for `(1 : MAKEPair α)`. -/
@[grind =]
theorem one_def : (1 : MAKEPair α) = ⟨0, 1⟩ := by
  rfl

@[simp, grind =]
theorem one_fst : (1 : MAKEPair α).fst = 0 := by
  rfl

@[simp, grind =]
theorem one_snd : (1 : MAKEPair α).snd = 1 := by
  rfl

end One

section Mul

variable [Add α] [Mul α]

/-- The bilateral semidirect action product
$(G_1, H_1) \cdot (G_2, H_2) = (H_2 G_1 H_2 + G_2, H_1 H_2)$ of the MAKE protocol. -/
instance instMul : Mul (MAKEPair α) where
  mul p q := ⟨q.snd * p.fst * q.snd + q.fst, p.snd * q.snd⟩

/-- Unfolding lemma for multiplication in `MAKEPair α`. -/
@[grind =]
theorem mul_def (p q : MAKEPair α) :
    p * q = ⟨q.snd * p.fst * q.snd + q.fst, p.snd * q.snd⟩ := by
  rfl

@[simp, grind =]
theorem mul_fst (p q : MAKEPair α) :
    (p * q).fst = q.snd * p.fst * q.snd + q.fst := by
  rfl

@[simp, grind =]
theorem mul_snd (p q : MAKEPair α) :
    (p * q).snd = p.snd * q.snd := by
  rfl

@[simp, grind =]
theorem mk_mul_mk (G₁ H₁ G₂ H₂ : α) :
    (⟨G₁, H₁⟩ : MAKEPair α) * ⟨G₂, H₂⟩ = ⟨H₂ * G₁ * H₂ + G₂, H₁ * H₂⟩ := by
  rfl

end Mul

section Semiring

variable [Semiring α]

@[simp, grind =]
theorem one_mul (p : MAKEPair α) : 1 * p = p := by
  ext <;> simp

@[simp, grind =]
theorem mul_one (p : MAKEPair α) : p * 1 = p := by
  ext <;> simp

/-- The MAKE bilateral product is associative on triples whose second two multiplicative components
commute. -/
theorem mul_assoc_of_commute (p q r : MAKEPair α) (h : Commute q.snd r.snd) :
    p * q * r = p * (q * r) := by
  ext
  · simp only [mul_fst, mul_snd, mul_add, add_mul, add_assoc]
    congr 1
    calc
      r.snd * (q.snd * p.fst * q.snd) * r.snd
        = (r.snd * q.snd) * p.fst * (q.snd * r.snd) := by simp only [mul_assoc]
      _ = (q.snd * r.snd) * p.fst * (q.snd * r.snd) := by rw [h.symm.eq]
  · simp [mul_assoc]

end Semiring

end MAKEPair

section MakeSum

variable {α : Type*} [Semiring α]

/-- The geometric sandwich sum $\sum_{i=0}^{m-1} H^i M H^i$ appearing as the first component of
$(M, H)^m$ in the MAKE protocol. -/
def makeSum (M H : α) (m : ℕ) : α :=
  ∑ i ∈ Finset.range m, H ^ i * M * H ^ i

/-- Unfolding lemma for `makeSum`. -/
@[grind =]
theorem makeSum_def (M H : α) (m : ℕ) :
    makeSum M H m = ∑ i ∈ Finset.range m, H ^ i * M * H ^ i := by
  rfl

@[simp, grind =]
theorem makeSum_zero (M H : α) : makeSum M H 0 = 0 := by
  simp [makeSum]

@[simp, grind =]
theorem makeSum_one (M H : α) : makeSum M H 1 = M := by
  simp [makeSum]

/-- Extending `makeSum` by one term at the top index $m$. -/
theorem makeSum_succ (M H : α) (m : ℕ) :
    makeSum M H (m + 1) = makeSum M H m + H ^ m * M * H ^ m := by
  exact Finset.sum_range_succ _ m

/-- Extending `makeSum` by conjugating by $H$ and adding the base term $M$. -/
theorem makeSum_succ' (M H : α) (m : ℕ) :
    makeSum M H (m + 1) = H * makeSum M H m * H + M := by
  rw [makeSum_def, Finset.sum_range_succ', pow_zero, one_mul, mul_one, makeSum_def,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    H ^ (i + 1) * M * H ^ (i + 1)
      = (H * H ^ i) * M * (H ^ i * H) := by rw [← pow_succ' H i, ← pow_succ H i]
    _ = H * (H ^ i * M * H ^ i) * H := by simp only [mul_assoc]

/-- Decomposition of `makeSum M H (m + n)` by splitting off the lower $n$ terms and conjugating the
remaining $m$ terms by $H^n$. -/
theorem makeSum_add (M H : α) (m n : ℕ) :
    makeSum M H (m + n) = H ^ n * makeSum M H m * H ^ n + makeSum M H n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, makeSum_succ', ih, makeSum_succ']
    simp only [mul_add, add_mul, add_assoc]
    congr 1
    calc
      H * (H ^ n * makeSum M H m * H ^ n) * H
        = (H * H ^ n) * makeSum M H m * (H ^ n * H) := by simp only [mul_assoc]
      _ = H ^ (n + 1) * makeSum M H m * H ^ (n + 1) := by
        rw [← pow_succ' H n, ← pow_succ H n]

/-- Symmetric decomposition of `makeSum M H (m + n)` by splitting off the lower $m$ terms and
conjugating the remaining $n$ terms by $H^m$. -/
theorem makeSum_add' (M H : α) (m n : ℕ) :
    makeSum M H (m + n) = H ^ m * makeSum M H n * H ^ m + makeSum M H m := by
  rw [add_comm m n, makeSum_add]

end MakeSum

namespace MAKEPair

variable {α : Type*} [Semiring α]

/-- Natural number powers in `MAKEPair α` defined recursively by $p^0 = 1$ and
$p^{m+1} = p^m \cdot p$. -/
instance instPowNat : Pow (MAKEPair α) ℕ where
  pow p m := Nat.rec 1 (fun _ acc ↦ acc * p) m

@[simp, grind =]
theorem pow_zero (p : MAKEPair α) : p ^ 0 = 1 := by
  rfl

/-- Recursive step $p^{m+1} = p^m \cdot p$ for natural powers in `MAKEPair α`. -/
@[grind =]
theorem pow_succ (p : MAKEPair α) (m : ℕ) : p ^ (m + 1) = p ^ m * p := by
  rfl

@[simp, grind =]
theorem pow_one (p : MAKEPair α) : p ^ 1 = p :=
  one_mul p

/-- Explicit formula $(M, H)^m = (\mathrm{makeSum}(M, H, m), H^m)$ for powers in the MAKE
semidirect product. -/
theorem pow_eq (M H : α) (m : ℕ) :
    (⟨M, H⟩ : MAKEPair α) ^ m = ⟨makeSum M H m, H ^ m⟩ := by
  induction m with
  | zero =>
    ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih, mk_mul_mk, ← makeSum_succ', ← _root_.pow_succ]

@[simp, grind =]
theorem pow_fst (p : MAKEPair α) (m : ℕ) :
    (p ^ m).fst = makeSum p.fst p.snd m := by
  cases p
  rw [pow_eq]

@[simp, grind =]
theorem pow_snd (p : MAKEPair α) (m : ℕ) :
    (p ^ m).snd = p.snd ^ m := by
  cases p
  rw [pow_eq]

/-- Addition law $p^{m+n} = p^m \cdot p^n$ for powers of a single pair $p \in \mathcal{G} \ltimes
\mathcal{H}$. -/
theorem pow_add (p : MAKEPair α) (m n : ℕ) :
    p ^ (m + n) = p ^ m * p ^ n := by
  cases p with
  | mk M H =>
    rw [pow_eq, pow_eq, pow_eq, mk_mul_mk, makeSum_add, _root_.pow_add]

/-- A pair $p \in \mathcal{G} \ltimes \mathcal{H}$ commutes with all of its natural powers. -/
theorem mul_pow_comm (p : MAKEPair α) (m : ℕ) :
    p ^ m * p = p * p ^ m := by
  calc
    p ^ m * p = p ^ m * p ^ 1 := by rw [pow_one]
    _ = p ^ (m + 1) := (pow_add p m 1).symm
    _ = p ^ (1 + m) := by rw [add_comm]
    _ = p ^ 1 * p ^ m := pow_add p 1 m
    _ = p * p ^ m := by rw [pow_one]

end MAKEPair

section Protocol

variable {α : Type*} [Semiring α]

/-- Alice's key computation $H^m B H^m + A$ in step (v) of the MAKE protocol, where
$A = \mathrm{makeSum}(M, H, m)$ and $B$ is the public matrix received from Bob. -/
def makeAliceKey (M H : α) (m : ℕ) (B : α) : α :=
  H ^ m * B * H ^ m + makeSum M H m

/-- Unfolding lemma for `makeAliceKey`. -/
@[grind =]
theorem makeAliceKey_def (M H : α) (m : ℕ) (B : α) :
    makeAliceKey M H m B = H ^ m * B * H ^ m + makeSum M H m := by
  rfl

/-- Bob's key computation $H^n A H^n + B$ in step (vi) of the MAKE protocol, where
$B = \mathrm{makeSum}(M, H, n)$ and $A$ is the public matrix received from Alice. -/
def makeBobKey (M H : α) (n : ℕ) (A : α) : α :=
  H ^ n * A * H ^ n + makeSum M H n

/-- Unfolding lemma for `makeBobKey`. -/
@[grind =]
theorem makeBobKey_def (M H : α) (n : ℕ) (A : α) :
    makeBobKey M H n A = H ^ n * A * H ^ n + makeSum M H n := by
  rfl

/-- The common shared secret key $K = \sum_{i=0}^{m+n-1} H^i M H^i$ established by Alice and Bob in
the MAKE protocol. -/
def makeSharedKey (M H : α) (m n : ℕ) : α :=
  makeSum M H (m + n)

/-- Unfolding lemma for `makeSharedKey`. -/
@[grind =]
theorem makeSharedKey_def (M H : α) (m n : ℕ) :
    makeSharedKey M H m n = makeSum M H (m + n) := by
  rfl

/-- Symmetry of the MAKE shared secret key with respect to the private exponents $m$ and $n$. -/
theorem makeSharedKey_comm (M H : α) (m n : ℕ) :
    makeSharedKey M H m n = makeSharedKey M H n m := by
  simp only [makeSharedKey, add_comm]

/-- Step (v) of the MAKE protocol: multiplying $(B, Q)$ on the right by Alice's full state
$(M, H)^m = (A, H^m)$ yields $(H^m B H^m + A, Q H^m)$. -/
theorem makeAlice_semidirect_eq (M H B Q : α) (m : ℕ) :
    (⟨B, Q⟩ : MAKEPair α) * ((⟨M, H⟩ : MAKEPair α) ^ m) =
      ⟨makeAliceKey M H m B, Q * H ^ m⟩ := by
  rw [MAKEPair.pow_eq, MAKEPair.mk_mul_mk, makeAliceKey_def]

/-- In step (v) of the MAKE protocol, the first component of $(B, Q) \cdot (M, H)^m$ equals
`makeAliceKey M H m B`, independently of the unknown matrix $Q$. -/
@[grind =]
theorem makeAlice_semidirect_fst (M H B Q : α) (m : ℕ) :
    ((⟨B, Q⟩ : MAKEPair α) * ((⟨M, H⟩ : MAKEPair α) ^ m)).fst = makeAliceKey M H m B := by
  rw [makeAlice_semidirect_eq]

/-- Step (vi) of the MAKE protocol: multiplying $(A, Q)$ on the right by Bob's full state
$(M, H)^n = (B, H^n)$ yields $(H^n A H^n + B, Q H^n)$. -/
theorem makeBob_semidirect_eq (M H A Q : α) (n : ℕ) :
    (⟨A, Q⟩ : MAKEPair α) * ((⟨M, H⟩ : MAKEPair α) ^ n) =
      ⟨makeBobKey M H n A, Q * H ^ n⟩ := by
  rw [MAKEPair.pow_eq, MAKEPair.mk_mul_mk, makeBobKey_def]

/-- In step (vi) of the MAKE protocol, the first component of $(A, Q) \cdot (M, H)^n$ equals
`makeBobKey M H n A`, independently of the unknown matrix $Q$. -/
@[grind =]
theorem makeBob_semidirect_fst (M H A Q : α) (n : ℕ) :
    ((⟨A, Q⟩ : MAKEPair α) * ((⟨M, H⟩ : MAKEPair α) ^ n)).fst = makeBobKey M H n A := by
  rw [makeBob_semidirect_eq]

/-- Alice's key computation on Bob's public matrix $B = \mathrm{makeSum}(M, H, n)$ produces the
shared key $K = \mathrm{makeSharedKey}(M, H, m, n)$. -/
theorem makeAliceKey_eq_makeSharedKey (M H : α) (m n : ℕ) :
    makeAliceKey M H m (makeSum M H n) = makeSharedKey M H m n := by
  rw [makeAliceKey_def, makeSharedKey_def, makeSum_add']

/-- Bob's key computation on Alice's public matrix $A = \mathrm{makeSum}(M, H, m)$ produces the
shared key $K = \mathrm{makeSharedKey}(M, H, m, n)$. -/
theorem makeBobKey_eq_makeSharedKey (M H : α) (m n : ℕ) :
    makeBobKey M H n (makeSum M H m) = makeSharedKey M H m n := by
  rw [makeBobKey_def, makeSharedKey_def, makeSum_add]

/-- Alice and Bob derive the same key in the MAKE protocol. -/
theorem makeAliceKey_eq_makeBobKey (M H : α) (m n : ℕ) :
    makeAliceKey M H m (makeSum M H n) = makeBobKey M H n (makeSum M H m) := by
  rw [makeAliceKey_eq_makeSharedKey, makeBobKey_eq_makeSharedKey]

/-- The fundamental MAKE key-agreement identity
$H^m B H^m + A = H^n A H^n + B$ for $A = \sum_{i=0}^{m-1} H^i M H^i$ and
$B = \sum_{i=0}^{n-1} H^i M H^i$. -/
theorem make_key_exchange_agreement (M H : α) (m n : ℕ) :
    H ^ m * makeSum M H n * H ^ m + makeSum M H m =
      H ^ n * makeSum M H m * H ^ n + makeSum M H n :=
  makeAliceKey_eq_makeBobKey M H m n

/-- Key-agreement identity $H^m B H^m + A = H^n A H^n + B$ specialized to $k \times k$ matrices
over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem make_matrix_key_exchange_agreement {k p : ℕ}
    (M H : Matrix (Fin k) (Fin k) (ZMod p)) (m n : ℕ) :
    H ^ m * makeSum M H n * H ^ m + makeSum M H m =
      H ^ n * makeSum M H m * H ^ n + makeSum M H n :=
  make_key_exchange_agreement M H m n

end Protocol

end Papers.arxiv_2012_00283
