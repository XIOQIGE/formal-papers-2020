module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. P. McCarthy, "The Ergodic Theorem for
   Random Walks on Finite Quantum Groups", arXiv:2004.01234 (v2),
   https://arxiv.org/abs/2004.01234, DOI: https://doi.org/10.1080/00927872.2021.1908551.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The Kac--Paljutkin Algebra $F(\mathfrak{G}_0) = \mathbb{C}^4 \oplus M_2(\mathbb{C})$

This module constructs the 8-dimensional complex $*$-algebra
$F(\mathfrak{G}_0) = \mathbb{C}^4 \oplus M_2(\mathbb{C})$, the Klein-4 Pauli automorphisms, and
the Bell coproduct projections appearing in Section 3.1.2 (*Pal's Idempotents*, `main.tex:383-392`)
and Section 5.1 (*Pure States on Kac--Paljutkin and Sekine Quantum Groups*, `main.tex:735-752`)
of J. P. McCarthy, *"The Ergodic Theorem for Random Walks on Finite Quantum Groups"*,
`arXiv:2004.01234v2` (Comm. Algebra 49:9, 2021, 3850--3871), under standard Lean axioms. The Hopf
coalgebra maps and `CStarHopfAlgebra` instance are built in
`Papers.arxiv_2004_01234.KacPaljutkinHopf`.

## Main declarations

- `Papers.arxiv_2004_01234.KacPaljutkinAlg`: the 8-dimensional complex $*$-algebra
  $\mathbb{C}^4 \oplus M_2(\mathbb{C})$.
- `Papers.arxiv_2004_01234.kacPaljutkinDiag`, `Papers.arxiv_2004_01234.kacPaljutkinEta`,
  `Papers.arxiv_2004_01234.kacPaljutkinMatUnit`: canonical basis elements
  $\eta = e_1, e_2, e_3, e_4$ and $E_{ij}$ ($1 \le i, j \le 2$).
- `Papers.arxiv_2004_01234.kpV4Mul`, `Papers.arxiv_2004_01234.kpPauli`,
  `Papers.arxiv_2004_01234.kpAut`, `Papers.arxiv_2004_01234.kpMatMap`,
  `Papers.arxiv_2004_01234.kpBell`: Klein-4 group law, Pauli conjugation automorphisms,
  matrix-block $*$-embedding, and Bell coproduct projections with their orthogonality,
  self-adjointness, and completeness identities.

## Source correspondence

- `main.tex` (`arXiv:2004.01234v2`):
  - §3.1.2 (`main.tex:383-392`): $F(\mathfrak{G}_0) = \mathbb{C} \oplus \mathbb{C} \oplus
    \mathbb{C} \oplus \mathbb{C} \oplus M_2(\mathbb{C})$ with basis $\eta, e_2, e_3, e_4, E_{ij}$.
  - §5.1 (`main.tex:741-747`, Eq. (13)): Kac--Paljutkin algebra and Bell projections used in the
    coproduct $\Delta : F(\mathfrak{G}_0) \to F(\mathfrak{G}_0) \otimes F(\mathfrak{G}_0)$.
-/

public section
noncomputable section

namespace Papers.arxiv_2004_01234

open Coalgebra HopfAlgebra
open scoped CStarAlgebra ComplexOrder TensorProduct

/-! ### The 8-Dimensional Kac--Paljutkin $C^*$-Algebra $\mathbb{C}^4 \oplus M_2(\mathbb{C})$ -/

section KacPaljutkinAlgebra

/-- Function algebra $F(\mathfrak{G}_0) = \mathbb{C}^4 \oplus M_2(\mathbb{C})$ of the
8-dimensional Kac--Paljutkin quantum group $\mathfrak{G}_0$. -/
@[ext]
structure KacPaljutkinAlg where
  /-- Diagonal $\mathbb{C}^4$ summand $(\eta, e_2, e_3, e_4)$. -/
  diag : Fin 4 → ℂ
  /-- Non-commutative $M_2(\mathbb{C})$ block. -/
  mat : Matrix (Fin 2) (Fin 2) ℂ

instance : Zero KacPaljutkinAlg := ⟨⟨0, 0⟩⟩
instance : One KacPaljutkinAlg := ⟨⟨1, 1⟩⟩
instance : Add KacPaljutkinAlg := ⟨fun x y ↦ ⟨x.diag + y.diag, x.mat + y.mat⟩⟩
instance : Neg KacPaljutkinAlg := ⟨fun x ↦ ⟨-x.diag, -x.mat⟩⟩
instance : Sub KacPaljutkinAlg := ⟨fun x y ↦ ⟨x.diag - y.diag, x.mat - y.mat⟩⟩
instance : Mul KacPaljutkinAlg := ⟨fun x y ↦ ⟨x.diag * y.diag, x.mat * y.mat⟩⟩
instance : SMul ℕ KacPaljutkinAlg := ⟨fun n x ↦ ⟨n • x.diag, n • x.mat⟩⟩
instance : SMul ℤ KacPaljutkinAlg := ⟨fun n x ↦ ⟨n • x.diag, n • x.mat⟩⟩
instance : SMul ℂ KacPaljutkinAlg := ⟨fun c x ↦ ⟨c • x.diag, c • x.mat⟩⟩
instance : Star KacPaljutkinAlg := ⟨fun x ↦ ⟨star x.diag, star x.mat⟩⟩
instance : NatCast KacPaljutkinAlg := ⟨fun n ↦ ⟨n, n⟩⟩
instance : IntCast KacPaljutkinAlg := ⟨fun n ↦ ⟨n, n⟩⟩

@[simp] theorem KacPaljutkinAlg.zero_diag : (0 : KacPaljutkinAlg).diag = 0 := rfl
@[simp] theorem KacPaljutkinAlg.zero_mat : (0 : KacPaljutkinAlg).mat = 0 := rfl
@[simp] theorem KacPaljutkinAlg.one_diag : (1 : KacPaljutkinAlg).diag = 1 := rfl
@[simp] theorem KacPaljutkinAlg.one_mat : (1 : KacPaljutkinAlg).mat = 1 := rfl
@[simp] theorem KacPaljutkinAlg.add_diag (x y : KacPaljutkinAlg) :
    (x + y).diag = x.diag + y.diag := rfl
@[simp] theorem KacPaljutkinAlg.add_mat (x y : KacPaljutkinAlg) :
    (x + y).mat = x.mat + y.mat := rfl
@[simp] theorem KacPaljutkinAlg.neg_diag (x : KacPaljutkinAlg) : (-x).diag = -x.diag := rfl
@[simp] theorem KacPaljutkinAlg.neg_mat (x : KacPaljutkinAlg) : (-x).mat = -x.mat := rfl
@[simp] theorem KacPaljutkinAlg.sub_diag (x y : KacPaljutkinAlg) :
    (x - y).diag = x.diag - y.diag := rfl
@[simp] theorem KacPaljutkinAlg.sub_mat (x y : KacPaljutkinAlg) :
    (x - y).mat = x.mat - y.mat := rfl
@[simp] theorem KacPaljutkinAlg.mul_diag (x y : KacPaljutkinAlg) :
    (x * y).diag = x.diag * y.diag := rfl
@[simp] theorem KacPaljutkinAlg.mul_mat (x y : KacPaljutkinAlg) :
    (x * y).mat = x.mat * y.mat := rfl
@[simp] theorem KacPaljutkinAlg.nsmul_diag (n : ℕ) (x : KacPaljutkinAlg) :
    (n • x).diag = n • x.diag := rfl
@[simp] theorem KacPaljutkinAlg.nsmul_mat (n : ℕ) (x : KacPaljutkinAlg) :
    (n • x).mat = n • x.mat := rfl
@[simp] theorem KacPaljutkinAlg.zsmul_diag (n : ℤ) (x : KacPaljutkinAlg) :
    (n • x).diag = n • x.diag := rfl
@[simp] theorem KacPaljutkinAlg.zsmul_mat (n : ℤ) (x : KacPaljutkinAlg) :
    (n • x).mat = n • x.mat := rfl
@[simp] theorem KacPaljutkinAlg.smul_diag (c : ℂ) (x : KacPaljutkinAlg) :
    (c • x).diag = c • x.diag := rfl
@[simp] theorem KacPaljutkinAlg.smul_mat (c : ℂ) (x : KacPaljutkinAlg) :
    (c • x).mat = c • x.mat := rfl
@[simp] theorem KacPaljutkinAlg.star_diag (x : KacPaljutkinAlg) :
    (star x).diag = star x.diag := rfl
@[simp] theorem KacPaljutkinAlg.star_mat (x : KacPaljutkinAlg) :
    (star x).mat = star x.mat := rfl
@[simp] theorem KacPaljutkinAlg.natCast_diag (n : ℕ) : (n : KacPaljutkinAlg).diag = n := rfl
@[simp] theorem KacPaljutkinAlg.natCast_mat (n : ℕ) : (n : KacPaljutkinAlg).mat = n := rfl
@[simp] theorem KacPaljutkinAlg.intCast_diag (n : ℤ) : (n : KacPaljutkinAlg).diag = n := rfl
@[simp] theorem KacPaljutkinAlg.intCast_mat (n : ℤ) : (n : KacPaljutkinAlg).mat = n := rfl

instance instRingKacPaljutkinAlg : Ring KacPaljutkinAlg where
  add_assoc _ _ _ := KacPaljutkinAlg.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := KacPaljutkinAlg.ext (zero_add _) (zero_add _)
  add_zero _ := KacPaljutkinAlg.ext (add_zero _) (add_zero _)
  add_comm _ _ := KacPaljutkinAlg.ext (add_comm _ _) (add_comm _ _)
  nsmul := (· • ·)
  nsmul_zero _ := KacPaljutkinAlg.ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ _ _ := KacPaljutkinAlg.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := KacPaljutkinAlg.ext (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' _ _ :=
    KacPaljutkinAlg.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ :=
    KacPaljutkinAlg.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := KacPaljutkinAlg.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := KacPaljutkinAlg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := KacPaljutkinAlg.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul _ := KacPaljutkinAlg.ext (one_mul _) (one_mul _)
  mul_one _ := KacPaljutkinAlg.ext (mul_one _) (mul_one _)
  zero_mul _ := KacPaljutkinAlg.ext (zero_mul _) (zero_mul _)
  mul_zero _ := KacPaljutkinAlg.ext (mul_zero _) (mul_zero _)
  left_distrib _ _ _ := KacPaljutkinAlg.ext (mul_add _ _ _) (mul_add _ _ _)
  right_distrib _ _ _ := KacPaljutkinAlg.ext (add_mul _ _ _) (add_mul _ _ _)
  natCast_zero := KacPaljutkinAlg.ext Nat.cast_zero Nat.cast_zero
  natCast_succ _ := KacPaljutkinAlg.ext (Nat.cast_succ _) (Nat.cast_succ _)
  intCast_ofNat _ := KacPaljutkinAlg.ext (Int.cast_natCast _) (Int.cast_natCast _)
  intCast_negSucc _ := KacPaljutkinAlg.ext (Int.cast_negSucc _) (Int.cast_negSucc _)

instance instAlgebraKacPaljutkinAlg : Algebra ℂ KacPaljutkinAlg where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap ℂ (Fin 4 → ℂ) c, algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c⟩
      map_one' := KacPaljutkinAlg.ext (map_one _) (map_one _)
      map_mul' _ _ := KacPaljutkinAlg.ext (map_mul _ _ _) (map_mul _ _ _)
      map_zero' := KacPaljutkinAlg.ext (map_zero _) (map_zero _)
      map_add' _ _ := KacPaljutkinAlg.ext (map_add _ _ _) (map_add _ _ _) }
  commutes' _ _ := KacPaljutkinAlg.ext (Algebra.commutes _ _) (Algebra.commutes _ _)
  smul_def' _ _ := KacPaljutkinAlg.ext (Algebra.smul_def _ _) (Algebra.smul_def _ _)

@[simp] theorem KacPaljutkinAlg.algebraMap_diag (c : ℂ) :
    (algebraMap ℂ KacPaljutkinAlg c).diag = algebraMap ℂ (Fin 4 → ℂ) c := rfl

@[simp] theorem KacPaljutkinAlg.algebraMap_mat (c : ℂ) :
    (algebraMap ℂ KacPaljutkinAlg c).mat = algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c := rfl

@[simp] theorem KacPaljutkinAlg.sum_diag {ι : Type*} (s : Finset ι) (f : ι → KacPaljutkinAlg) :
    (∑ i ∈ s, f i).diag = ∑ i ∈ s, (f i).diag := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem KacPaljutkinAlg.sum_mat {ι : Type*} (s : Finset ι) (f : ι → KacPaljutkinAlg) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance instStarRingKacPaljutkinAlg : StarRing KacPaljutkinAlg where
  star_involutive _ := KacPaljutkinAlg.ext (star_star _) (star_star _)
  star_mul _ _ := KacPaljutkinAlg.ext (star_mul _ _) (star_mul _ _)
  star_add _ _ := KacPaljutkinAlg.ext (star_add _ _) (star_add _ _)

instance instStarModuleKacPaljutkinAlg : StarModule ℂ KacPaljutkinAlg where
  star_smul _ _ := KacPaljutkinAlg.ext (star_smul _ _) (star_smul _ _)

/-! ### Basis Elements, Klein-4 Action, and Bell Projections -/

/-- Diagonal basis projections $e_0 = \eta, e_1 = e_2, e_2 = e_3, e_3 = e_4$ in
$F(\mathfrak{G}_0)$. -/
def kacPaljutkinDiag (k : Fin 4) : KacPaljutkinAlg :=
  ⟨Pi.single k 1, 0⟩

theorem kacPaljutkinDiag_def (k : Fin 4) :
    kacPaljutkinDiag k = ⟨Pi.single k 1, 0⟩ := by rfl

@[simp] theorem kacPaljutkinDiag_diag (k : Fin 4) :
    (kacPaljutkinDiag k).diag = Pi.single k 1 := by rfl

@[simp] theorem kacPaljutkinDiag_mat (k : Fin 4) :
    (kacPaljutkinDiag k).mat = 0 := by rfl

/-- The Haar projection $\eta = e_1 \in F(\mathfrak{G}_0)$ (`kacPaljutkinDiag 0`). -/
def kacPaljutkinEta : KacPaljutkinAlg :=
  kacPaljutkinDiag 0

@[simp] theorem kacPaljutkinEta_def : kacPaljutkinEta = kacPaljutkinDiag 0 := by rfl

/-- Matrix unit basis elements $E_{ij}$ ($i, j \in \mathrm{Fin}\ 2$) in $F(\mathfrak{G}_0)$. -/
def kacPaljutkinMatUnit (i j : Fin 2) : KacPaljutkinAlg :=
  ⟨0, Matrix.single i j 1⟩

theorem kacPaljutkinMatUnit_def (i j : Fin 2) :
    kacPaljutkinMatUnit i j = ⟨0, Matrix.single i j 1⟩ := by rfl

@[simp] theorem kacPaljutkinMatUnit_diag (i j : Fin 2) :
    (kacPaljutkinMatUnit i j).diag = 0 := by rfl

@[simp] theorem kacPaljutkinMatUnit_mat (i j : Fin 2) :
    (kacPaljutkinMatUnit i j).mat = Matrix.single i j 1 := by rfl

/-- Klein four-group multiplication on $\mathrm{Fin}\ 4$ via bitwise XOR of binary indices. -/
def kpV4Mul (a b : Fin 4) : Fin 4 :=
  ⟨a.val ^^^ b.val, by
    fin_cases a <;> fin_cases b <;> decide⟩

theorem kpV4Mul_zero_left (b : Fin 4) : kpV4Mul 0 b = b := by
  fin_cases b <;> decide

theorem kpV4Mul_zero_right (a : Fin 4) : kpV4Mul a 0 = a := by
  fin_cases a <;> decide

theorem kpV4Mul_comm (a b : Fin 4) : kpV4Mul a b = kpV4Mul b a := by
  fin_cases a <;> fin_cases b <;> decide

theorem kpV4Mul_assoc (a b c : Fin 4) :
    kpV4Mul (kpV4Mul a b) c = kpV4Mul a (kpV4Mul b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem kpV4Mul_self (a : Fin 4) : kpV4Mul a a = 0 := by
  fin_cases a <;> decide

theorem kpV4Mul_cancel_left (a b c : Fin 4) :
    kpV4Mul a b = kpV4Mul a c ↔ b = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem kpV4Mul_diag_cancel (a b k : Fin 4) :
    kpV4Mul (kpV4Mul b a) (kpV4Mul b k) = kpV4Mul a k := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;> decide

theorem kpV4Mul_equiv_left (a : Fin 4) : Function.Bijective (kpV4Mul a) := by
  refine ⟨fun b c h ↦ (kpV4Mul_cancel_left a b c).mp h, fun y ↦ ⟨kpV4Mul a y, ?_⟩⟩
  rw [← kpV4Mul_assoc, kpV4Mul_self, kpV4Mul_zero_left]

theorem kpV4Mul_equiv_right (a : Fin 4) : Function.Bijective (fun x ↦ kpV4Mul x a) := by
  simpa only [kpV4Mul_comm] using kpV4Mul_equiv_left a

theorem kpV4Mul_three (a : Fin 4) :
    kpV4Mul a 3 = match a with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 := by
  fin_cases a <;> decide

theorem kacPaljutkinDiag_mul (a b : Fin 4) :
    kacPaljutkinDiag a * kacPaljutkinDiag b = if a = b then kacPaljutkinDiag a else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    ext k
    · by_cases hk : k = a <;> simp [kacPaljutkinDiag, hk]
    · simp [kacPaljutkinDiag]
  · simp only [hab, ↓reduceIte]
    ext k
    · by_cases hk : k = a
      · subst hk; simp [kacPaljutkinDiag, Pi.single_eq_of_ne hab]
      · simp [kacPaljutkinDiag, Pi.single_eq_of_ne hk]
    · simp [kacPaljutkinDiag]

theorem kacPaljutkinDiag_star (a : Fin 4) :
    star (kacPaljutkinDiag a) = kacPaljutkinDiag a := by
  ext k
  · by_cases hk : k = a <;> simp [kacPaljutkinDiag, hk]
  · simp [kacPaljutkinDiag]

theorem kacPaljutkinDiag_mul_matUnit (a : Fin 4) (i j : Fin 2) :
    kacPaljutkinDiag a * kacPaljutkinMatUnit i j = 0 := by
  ext <;> simp [kacPaljutkinDiag, kacPaljutkinMatUnit]

theorem kacPaljutkinMatUnit_mul_diag (i j : Fin 2) (a : Fin 4) :
    kacPaljutkinMatUnit i j * kacPaljutkinDiag a = 0 := by
  ext <;> simp [kacPaljutkinDiag, kacPaljutkinMatUnit]

theorem kacPaljutkinMatUnit_mul (i j k l : Fin 2) :
    kacPaljutkinMatUnit i j * kacPaljutkinMatUnit k l =
      if j = k then kacPaljutkinMatUnit i l else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> dsimp only
  all_goals
    apply KacPaljutkinAlg.ext
    · ext; simp [kacPaljutkinMatUnit]
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [kacPaljutkinMatUnit, Matrix.mul_apply, Matrix.single]

theorem kacPaljutkinMatUnit_star (i j : Fin 2) :
    star (kacPaljutkinMatUnit i j) = kacPaljutkinMatUnit j i := by
  apply KacPaljutkinAlg.ext
  · ext; simp [kacPaljutkinMatUnit]
  · ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [kacPaljutkinMatUnit, Matrix.single]

theorem sum_kacPaljutkinDiag_add_matUnit :
    (∑ k : Fin 4, kacPaljutkinDiag k) + kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1 = 1 := by
  apply KacPaljutkinAlg.ext
  · ext a
    fin_cases a <;> simp [kacPaljutkinDiag, kacPaljutkinMatUnit, Fin.sum_univ_four]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [kacPaljutkinDiag, kacPaljutkinMatUnit, Matrix.single]

theorem kacPaljutkinAlg_eq_sum (x : KacPaljutkinAlg) :
    x = (∑ k : Fin 4, x.diag k • kacPaljutkinDiag k) +
      ∑ i : Fin 2, ∑ j : Fin 2, x.mat i j • kacPaljutkinMatUnit i j := by
  apply KacPaljutkinAlg.ext
  · ext a
    fin_cases a <;>
      simp [kacPaljutkinDiag, kacPaljutkinMatUnit, Fin.sum_univ_four, Pi.single]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [kacPaljutkinDiag, kacPaljutkinMatUnit, Fin.sum_univ_two, Matrix.single]

/-- Index permutation on $\mathrm{Fin}\ 4$ swapping $1 \leftrightarrow 2$ and fixing $0, 3$. -/
def kpSwap12 (a : Fin 4) : Fin 4 :=
  match a with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 3

@[simp] theorem kpSwap12_zero : kpSwap12 0 = 0 := by rfl
@[simp] theorem kpSwap12_one : kpSwap12 1 = 2 := by rfl
@[simp] theorem kpSwap12_two : kpSwap12 2 = 1 := by rfl
@[simp] theorem kpSwap12_three : kpSwap12 3 = 3 := by rfl

theorem kpSwap12_involutive (a : Fin 4) : kpSwap12 (kpSwap12 a) = a := by
  fin_cases a <;> rfl

theorem kpSwap12_bijective : Function.Bijective kpSwap12 :=
  ⟨fun a b h ↦ by simpa [kpSwap12_involutive] using congrArg kpSwap12 h,
   fun b ↦ ⟨kpSwap12 b, kpSwap12_involutive b⟩⟩

theorem kpSwap12_kpV4Mul (a b : Fin 4) :
    kpSwap12 (kpV4Mul a b) = kpV4Mul (kpSwap12 a) (kpSwap12 b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Pauli matrices $\sigma_0 = I_2$, $\sigma_1 = \sigma_z$, $\sigma_2 = \sigma_y$,
$\sigma_3 = \sigma_x$. -/
def kpPauli (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![1, 0; 0, -1]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![0, 1; 1, 0]

theorem kpPauli_conjTranspose (a : Fin 4) : (kpPauli a).conjTranspose = kpPauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [kpPauli]

theorem kpPauli_transpose (a : Fin 4) :
    (kpPauli a).transpose = if a = 2 then -kpPauli 2 else kpPauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [kpPauli]

theorem kpPauli_mul_self (a : Fin 4) : kpPauli a * kpPauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [kpPauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem kpPauli_anti_comm_one_two :
    kpPauli 1 * kpPauli 2 + kpPauli 2 * kpPauli 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kpPauli]

private def kpReflMat (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![1, Complex.I; -Complex.I, -1]
  | 2 => !![1, -Complex.I; Complex.I, -1]
  | 3 => !![0, 1; 1, 0]

private def kpReflScale (a : Fin 4) : ℂ :=
  if a = 1 ∨ a = 2 then 1 / 2 else 1

private lemma kpReflScale_star (a : Fin 4) : star (kpReflScale a) = kpReflScale a := by
  fin_cases a <;> simp [kpReflScale]

private lemma kpReflMat_conjTranspose (a : Fin 4) :
    (kpReflMat a).conjTranspose = kpReflMat a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [kpReflMat]

private lemma kpReflMat_mul_self (a : Fin 4) :
    kpReflScale a • (kpReflMat a * kpReflMat a) = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [kpReflMat, kpReflScale] <;> norm_num

/-- Kac--Paljutkin Klein-4 conjugation $*$-automorphisms $\alpha_a$ of $M_2(\mathbb{C})$ swapping
$\sigma_z \leftrightarrow \sigma_y$ on $a = 1, 2$ via $W_0 = I_2$,
$W_{1,2} = \frac{1}{\sqrt{2}}(\sigma_z \mp \sigma_y)$, $W_3 = \sigma_x$. -/
def kpAut (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun M := kpReflScale a • (kpReflMat a * M * kpReflMat a)
  map_one' := by rw [mul_one, kpReflMat_mul_self]
  map_mul' M N := by
    have hsq : kpReflScale a • (kpReflMat a * kpReflMat a) = 1 := kpReflMat_mul_self a
    calc kpReflScale a • (kpReflMat a * (M * N) * kpReflMat a)
        = kpReflScale a • (kpReflMat a * M * 1 * N * kpReflMat a) := by
            rw [mul_one, mul_assoc (kpReflMat a) M N]
      _ = kpReflScale a • (kpReflMat a * M *
            (kpReflScale a • (kpReflMat a * kpReflMat a)) * N * kpReflMat a) := by
            rw [hsq]
      _ = (kpReflScale a • (kpReflMat a * M * kpReflMat a)) *
            (kpReflScale a • (kpReflMat a * N * kpReflMat a)) := by
            simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul, smul_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
      smul_smul, mul_comm (kpReflScale a) c, ← smul_smul, kpReflMat_mul_self]
  map_star' M := by
    have hst : star (kpReflMat a) = kpReflMat a := by
      rw [Matrix.star_eq_conjTranspose, kpReflMat_conjTranspose]
    rw [star_smul, kpReflScale_star, star_mul, star_mul, hst, mul_assoc]

@[simp] theorem kpAut_zero (M : Matrix (Fin 2) (Fin 2) ℂ) : kpAut 0 M = M := by
  have hp : kpReflMat 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kpReflMat]
  change kpReflScale 0 • (kpReflMat 0 * M * kpReflMat 0) = M
  rw [hp, one_mul, mul_one]
  simp [kpReflScale]

theorem kpAut_kpPauli (a m : Fin 4) :
    kpAut a (kpPauli m) = match a, m with
      | 0, _ => kpPauli m
      | 1, 0 => kpPauli 0
      | 1, 1 => -kpPauli 2
      | 1, 2 => -kpPauli 1
      | 1, 3 => -kpPauli 3
      | 2, 0 => kpPauli 0
      | 2, 1 => kpPauli 2
      | 2, 2 => kpPauli 1
      | 2, 3 => -kpPauli 3
      | 3, 0 => kpPauli 0
      | 3, 1 => -kpPauli 1
      | 3, 2 => -kpPauli 2
      | 3, 3 => kpPauli 3 := by
  fin_cases a <;> fin_cases m <;> dsimp only
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kpAut, kpReflMat, kpReflScale, kpPauli] <;> ring

theorem kpAut_comp (a b : Fin 4) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kpAut a (kpAut b M) = kpAut (kpV4Mul a b) M := by
  have hspan (N : Matrix (Fin 2) (Fin 2) ℂ) :
      N = ((N 0 0 + N 1 1) / 2) • kpPauli 0 + ((N 0 0 - N 1 1) / 2) • kpPauli 1 +
        ((Complex.I * (N 0 1 - N 1 0)) / 2) • kpPauli 2 + ((N 0 1 + N 1 0) / 2) • kpPauli 3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kpPauli] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  conv_lhs => rw [hspan M]
  conv_rhs => rw [hspan M]
  simp only [map_add, map_smul]
  have hp (m : Fin 4) : kpAut a (kpAut b (kpPauli m)) = kpAut (kpV4Mul a b) (kpPauli m) := by
    fin_cases a <;> fin_cases b <;> fin_cases m <;>
      simp [kpV4Mul, kpAut_kpPauli]
  simp_rw [hp]

/-- Non-unital $*$-algebra embedding $M_2(\mathbb{C}) \hookrightarrow F(\mathfrak{G}_0)$. -/
def kpMatMap : Matrix (Fin 2) (Fin 2) ℂ →⋆ₙₐ[ℂ] KacPaljutkinAlg where
  toFun M := ⟨0, M⟩
  map_zero' := rfl
  map_mul' _ _ := KacPaljutkinAlg.ext (zero_mul 0).symm rfl
  map_add' _ _ := KacPaljutkinAlg.ext (zero_add 0).symm rfl
  map_smul' _ _ := KacPaljutkinAlg.ext (smul_zero _).symm rfl
  map_star' _ := KacPaljutkinAlg.ext (star_zero _).symm rfl

theorem kpMatMap_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kpMatMap M = ⟨0, M⟩ := by rfl

@[simp] theorem kpMatMap_diag (M : Matrix (Fin 2) (Fin 2) ℂ) : (kpMatMap M).diag = 0 := by rfl

@[simp] theorem kpMatMap_mat (M : Matrix (Fin 2) (Fin 2) ℂ) : (kpMatMap M).mat = M := by rfl

theorem kpMatMap_single (i j : Fin 2) :
    kpMatMap (Matrix.single i j 1) = kacPaljutkinMatUnit i j := by rfl

theorem kpSingle_eq_pauli (i j : Fin 2) :
    Matrix.single i j (1 : ℂ) = match i, j with
      | 0, 0 => (1 / 2 : ℂ) • (kpPauli 0 + kpPauli 1)
      | 0, 1 => (1 / 2 : ℂ) • (kpPauli 3 + Complex.I • kpPauli 2)
      | 1, 0 => (1 / 2 : ℂ) • (kpPauli 3 - Complex.I • kpPauli 2)
      | 1, 1 => (1 / 2 : ℂ) • (kpPauli 0 - kpPauli 1) := by
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    ext p q <;> fin_cases p <;> fin_cases q <;>
    simp [Matrix.single, kpPauli] <;> norm_num

private lemma kpV4Mul_table (a b : Fin 4) :
    kpV4Mul a b = match a, b with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
      | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
      | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | _, _ => 0 := by
  fin_cases a <;> fin_cases b <;> decide

theorem kpMatMap_kpAut_single (a : Fin 4) (i j : Fin 2) :
    kpMatMap (kpAut a (Matrix.single i j 1)) =
      match a, i, j with
      | 0, 0, 0 => kacPaljutkinMatUnit 0 0
      | 0, 0, 1 => kacPaljutkinMatUnit 0 1
      | 0, 1, 0 => kacPaljutkinMatUnit 1 0
      | 0, 1, 1 => kacPaljutkinMatUnit 1 1
      | 1, 0, 0 => (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 +
          Complex.I • kacPaljutkinMatUnit 0 1 - Complex.I • kacPaljutkinMatUnit 1 0 +
          kacPaljutkinMatUnit 1 1)
      | 1, 0, 1 => (1 / 2 : ℂ) • (-Complex.I • kacPaljutkinMatUnit 0 0 -
          kacPaljutkinMatUnit 0 1 - kacPaljutkinMatUnit 1 0 +
          Complex.I • kacPaljutkinMatUnit 1 1)
      | 1, 1, 0 => (1 / 2 : ℂ) • (Complex.I • kacPaljutkinMatUnit 0 0 -
          kacPaljutkinMatUnit 0 1 - kacPaljutkinMatUnit 1 0 -
          Complex.I • kacPaljutkinMatUnit 1 1)
      | 1, 1, 1 => (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 -
          Complex.I • kacPaljutkinMatUnit 0 1 + Complex.I • kacPaljutkinMatUnit 1 0 +
          kacPaljutkinMatUnit 1 1)
      | 2, 0, 0 => (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 -
          Complex.I • kacPaljutkinMatUnit 0 1 + Complex.I • kacPaljutkinMatUnit 1 0 +
          kacPaljutkinMatUnit 1 1)
      | 2, 0, 1 => (1 / 2 : ℂ) • (Complex.I • kacPaljutkinMatUnit 0 0 -
          kacPaljutkinMatUnit 0 1 - kacPaljutkinMatUnit 1 0 -
          Complex.I • kacPaljutkinMatUnit 1 1)
      | 2, 1, 0 => (1 / 2 : ℂ) • (-Complex.I • kacPaljutkinMatUnit 0 0 -
          kacPaljutkinMatUnit 0 1 - kacPaljutkinMatUnit 1 0 +
          Complex.I • kacPaljutkinMatUnit 1 1)
      | 2, 1, 1 => (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 +
          Complex.I • kacPaljutkinMatUnit 0 1 - Complex.I • kacPaljutkinMatUnit 1 0 +
          kacPaljutkinMatUnit 1 1)
      | 3, 0, 0 => kacPaljutkinMatUnit 1 1
      | 3, 0, 1 => kacPaljutkinMatUnit 1 0
      | 3, 1, 0 => kacPaljutkinMatUnit 0 1
      | 3, 1, 1 => kacPaljutkinMatUnit 0 0 := by
  rw [kpSingle_eq_pauli]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp only [map_smul, map_add, map_sub, kpAut_kpPauli, map_neg] <;>
    apply KacPaljutkinAlg.ext
  all_goals
    first
    | (ext k; simp [kpMatMap_mat, kpMatMap_diag, kacPaljutkinMatUnit]; done)
    | (ext p q; fin_cases p <;> fin_cases q <;>
        first
        | (simp [kpMatMap_mat, kpPauli, kacPaljutkinMatUnit]; done)
        | (simp [kpMatMap_mat, kpPauli, kacPaljutkinMatUnit]; ring))

/-- Maximally entangled Bell projections $P_k \in M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$
appearing in the Kac--Paljutkin coproduct $\Delta(e_k)$. -/
def kpBell (k : Fin 4) : KacPaljutkinAlg ⊗[ℂ] KacPaljutkinAlg :=
  (1 / 2 : ℂ) • ∑ i : Fin 2, ∑ j : Fin 2,
    kacPaljutkinMatUnit i j ⊗ₜ[ℂ] kpMatMap (kpAut k (Matrix.single i j 1))

theorem kpBell_def (k : Fin 4) :
    kpBell k = (1 / 2 : ℂ) • ∑ i : Fin 2, ∑ j : Fin 2,
      kacPaljutkinMatUnit i j ⊗ₜ[ℂ] kpMatMap (kpAut k (Matrix.single i j 1)) := by rfl

private lemma kpBell_pauli (k : Fin 4) :
    kpBell k = (1 / 4 : ℂ) •
      (kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpAut k (kpPauli 0)) +
       kpMatMap (kpPauli 1) ⊗ₜ[ℂ] kpMatMap (kpAut k (kpPauli 1)) -
       kpMatMap (kpPauli 2) ⊗ₜ[ℂ] kpMatMap (kpAut k (kpPauli 2)) +
       kpMatMap (kpPauli 3) ⊗ₜ[ℂ] kpMatMap (kpAut k (kpPauli 3))) := by
  rw [kpBell, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, ← kpMatMap_single, kpSingle_eq_pauli, map_smul, map_add, map_sub,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
  have hhalf : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
  simp only [hhalf]
  let A := kpMatMap (kpPauli 0)
  let B := kpMatMap (kpPauli 1)
  let C := kpMatMap (kpPauli 2)
  let D := kpMatMap (kpPauli 3)
  let A' := kpMatMap (kpAut k (kpPauli 0))
  let B' := kpMatMap (kpAut k (kpPauli 1))
  let C' := kpMatMap (kpAut k (kpPauli 2))
  let D' := kpMatMap (kpAut k (kpPauli 3))
  have h1 : (1 / 4 : ℂ) • ((A + B) ⊗ₜ[ℂ] (A' + B')) +
      (1 / 4 : ℂ) • ((A - B) ⊗ₜ[ℂ] (A' - B')) =
      (1 / 2 : ℂ) • (A ⊗ₜ[ℂ] A' + B ⊗ₜ[ℂ] B') := by
    rw [← smul_add]
    have hsum : (A + B) ⊗ₜ[ℂ] (A' + B') + (A - B) ⊗ₜ[ℂ] (A' - B') =
        (2 : ℂ) • (A ⊗ₜ[ℂ] A' + B ⊗ₜ[ℂ] B') := by
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub, two_smul]
      abel
    rw [hsum, smul_smul, (by norm_num : (1 / 4 : ℂ) * 2 = 1 / 2)]
  have h2 : (1 / 4 : ℂ) • ((D + Complex.I • C) ⊗ₜ[ℂ] (D' + Complex.I • C')) +
      (1 / 4 : ℂ) • ((D - Complex.I • C) ⊗ₜ[ℂ] (D' - Complex.I • C')) =
      (1 / 2 : ℂ) • (D ⊗ₜ[ℂ] D' - C ⊗ₜ[ℂ] C') := by
    rw [← smul_add]
    have hsum : (D + Complex.I • C) ⊗ₜ[ℂ] (D' + Complex.I • C') +
        (D - Complex.I • C) ⊗ₜ[ℂ] (D' - Complex.I • C') =
        (2 : ℂ) • (D ⊗ₜ[ℂ] D' - C ⊗ₜ[ℂ] C') := by
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add,
        smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, two_smul]
      abel
    rw [hsum, smul_smul, (by norm_num : (1 / 4 : ℂ) * 2 = 1 / 2)]
  calc (1 / 2 : ℂ) •
      (((1 / 4 : ℂ) • ((A + B) ⊗ₜ[ℂ] (A' + B')) +
        (1 / 4 : ℂ) • ((D + Complex.I • C) ⊗ₜ[ℂ] (D' + Complex.I • C'))) +
       ((1 / 4 : ℂ) • ((D - Complex.I • C) ⊗ₜ[ℂ] (D' - Complex.I • C')) +
        (1 / 4 : ℂ) • ((A - B) ⊗ₜ[ℂ] (A' - B'))))
      = (1 / 2 : ℂ) •
          (((1 / 4 : ℂ) • ((A + B) ⊗ₜ[ℂ] (A' + B')) +
            (1 / 4 : ℂ) • ((A - B) ⊗ₜ[ℂ] (A' - B'))) +
           ((1 / 4 : ℂ) • ((D + Complex.I • C) ⊗ₜ[ℂ] (D' + Complex.I • C')) +
            (1 / 4 : ℂ) • ((D - Complex.I • C) ⊗ₜ[ℂ] (D' - Complex.I • C')))) := by
          congr 1; abel
    _ = (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (A ⊗ₜ[ℂ] A' + B ⊗ₜ[ℂ] B') +
          (1 / 2 : ℂ) • (D ⊗ₜ[ℂ] D' - C ⊗ₜ[ℂ] C')) := by rw [h1, h2]
    _ = (1 / 4 : ℂ) • (A ⊗ₜ[ℂ] A' + B ⊗ₜ[ℂ] B' - C ⊗ₜ[ℂ] C' + D ⊗ₜ[ℂ] D') := by
          rw [← smul_add, smul_smul, hhalf]; congr 1; abel

/-- Pauli-basis expansion of the Bell coproduct projection `kpBell k`. -/
theorem kpBell_pauli_val (k : Fin 4) :
    kpBell k = (1 / 4 : ℂ) • match k with
      | 0 =>
          kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) +
          kpMatMap (kpPauli 1) ⊗ₜ[ℂ] kpMatMap (kpPauli 1) -
          kpMatMap (kpPauli 2) ⊗ₜ[ℂ] kpMatMap (kpPauli 2) +
          kpMatMap (kpPauli 3) ⊗ₜ[ℂ] kpMatMap (kpPauli 3)
      | 1 =>
          kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) -
          kpMatMap (kpPauli 1) ⊗ₜ[ℂ] kpMatMap (kpPauli 2) +
          kpMatMap (kpPauli 2) ⊗ₜ[ℂ] kpMatMap (kpPauli 1) -
          kpMatMap (kpPauli 3) ⊗ₜ[ℂ] kpMatMap (kpPauli 3)
      | 2 =>
          kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) +
          kpMatMap (kpPauli 1) ⊗ₜ[ℂ] kpMatMap (kpPauli 2) -
          kpMatMap (kpPauli 2) ⊗ₜ[ℂ] kpMatMap (kpPauli 1) -
          kpMatMap (kpPauli 3) ⊗ₜ[ℂ] kpMatMap (kpPauli 3)
      | 3 =>
          kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) -
          kpMatMap (kpPauli 1) ⊗ₜ[ℂ] kpMatMap (kpPauli 1) +
          kpMatMap (kpPauli 2) ⊗ₜ[ℂ] kpMatMap (kpPauli 2) +
          kpMatMap (kpPauli 3) ⊗ₜ[ℂ] kpMatMap (kpPauli 3) := by
  rw [kpBell_pauli]
  fin_cases k <;> dsimp only <;>
    simp only [kpAut_kpPauli, map_neg, TensorProduct.tmul_neg, sub_neg_eq_add] <;>
    congr 1

theorem kpBell_eq_zero : kpBell 0 = (1 / 2 : ℂ) •
    (kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0 +
     kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 +
     kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 +
     kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1) := by
  simp only [kpBell, Fin.sum_univ_two, kpMatMap_kpAut_single, add_assoc]

theorem kpBell_eq_one : kpBell 1 = (1 / 4 : ℂ) •
    ((kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0 -
      kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 -
      kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 +
      kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1) +
     Complex.I • (kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 -
      kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 -
      kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0 +
      kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1 +
      kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0 -
      kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1 -
      kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 +
      kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0) +
     (kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1 -
      kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 -
      kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 +
      kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0)) := by
  rw [kpBell, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, kpMatMap_kpAut_single, TensorProduct.tmul_smul]
  rw [← smul_add, ← smul_add, ← smul_add, smul_smul, (by norm_num : (1 / 2 : ℂ) * (1 / 2) = 1 / 4)]
  congr 1
  simp only [TensorProduct.tmul_add, TensorProduct.tmul_neg, TensorProduct.tmul_smul, smul_add,
    smul_neg, neg_smul, sub_eq_add_neg, add_assoc]
  abel

theorem kpBell_eq_two : kpBell 2 = (1 / 4 : ℂ) •
    ((kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0 -
      kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 -
      kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 +
      kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1) -
     Complex.I • (kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 -
      kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 -
      kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0 +
      kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1 +
      kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0 -
      kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1 -
      kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 +
      kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0) +
     (kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1 -
      kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 -
      kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 +
      kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0)) := by
  rw [kpBell, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, kpMatMap_kpAut_single, TensorProduct.tmul_smul]
  rw [← smul_add, ← smul_add, ← smul_add, smul_smul, (by norm_num : (1 / 2 : ℂ) * (1 / 2) = 1 / 4)]
  congr 1
  simp only [TensorProduct.tmul_add, TensorProduct.tmul_neg, TensorProduct.tmul_smul, smul_add,
    smul_neg, neg_smul, sub_eq_add_neg, add_assoc]
  abel

theorem kpBell_eq_three : kpBell 3 = (1 / 2 : ℂ) •
    (kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1 +
     kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 +
     kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 +
     kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0) := by
  simp only [kpBell, Fin.sum_univ_two, kpMatMap_kpAut_single, add_assoc]

/-- Left-tensor linear lift of the Pauli Klein-4 automorphism `kpAut a` to `KacPaljutkinAlg`
(annihilating the diagonal $\mathbb{C}^4$ summand). -/
def kpAutLiftLin (a : Fin 4) : KacPaljutkinAlg →ₗ[ℂ] KacPaljutkinAlg where
  toFun x := ⟨0, kpAut a x.mat⟩
  map_add' x y := by ext <;> simp [map_add]
  map_smul' c x := by ext <;> simp [map_smul]

theorem kpAutLiftLin_apply_mat (a : Fin 4) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kpAutLiftLin a (kpMatMap M) = kpMatMap (kpAut a M) := by
  simp [kpAutLiftLin, kpMatMap]

private def kpAutLiftAlgHom (a : Fin 4) : KacPaljutkinAlg →⋆ₐ[ℂ] KacPaljutkinAlg where
  toFun x := ⟨x.diag, kpAut a x.mat⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [map_mul]
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp [map_add]
  commutes' c := by
    apply KacPaljutkinAlg.ext
    · ext; simp
    · exact (kpAut a).commutes c
  map_star' _ := by ext <;> simp [map_star]

private lemma kpAutLiftAlgHom_apply_mat (a : Fin 4) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kpAutLiftAlgHom a (kpMatMap M) = kpMatMap (kpAut a M) := rfl

theorem kpAutLiftLin_rTensor_kpBell (b k : Fin 4) :
    LinearMap.rTensor KacPaljutkinAlg (kpAutLiftLin b) (kpBell k) =
      kpBell (kpV4Mul (kpSwap12 b) k) := by
  have htbl :
      (kpV4Mul (kpSwap12 0) 0 = 0 ∧ kpV4Mul (kpSwap12 0) 1 = 1 ∧
       kpV4Mul (kpSwap12 0) 2 = 2 ∧ kpV4Mul (kpSwap12 0) 3 = 3) ∧
      (kpV4Mul (kpSwap12 1) 0 = 2 ∧ kpV4Mul (kpSwap12 1) 1 = 3 ∧
       kpV4Mul (kpSwap12 1) 2 = 0 ∧ kpV4Mul (kpSwap12 1) 3 = 1) ∧
      (kpV4Mul (kpSwap12 2) 0 = 1 ∧ kpV4Mul (kpSwap12 2) 1 = 0 ∧
       kpV4Mul (kpSwap12 2) 2 = 3 ∧ kpV4Mul (kpSwap12 2) 3 = 2) ∧
      (kpV4Mul (kpSwap12 3) 0 = 3 ∧ kpV4Mul (kpSwap12 3) 1 = 2 ∧
       kpV4Mul (kpSwap12 3) 2 = 1 ∧ kpV4Mul (kpSwap12 3) 3 = 0) := by decide
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> simp
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hb with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl
  all_goals
    simp only [htbl, kpBell_pauli_val, map_smul, map_add, LinearMap.rTensor_tmul,
      kpAutLiftLin_apply_mat, kpAut_kpPauli, map_neg, TensorProduct.neg_tmul,
      sub_eq_add_neg]
    first | done | (congr 1; first | done | abel)

private lemma kpAutLiftAlgHom_lTensor_kpBell (b k : Fin 4) :
    (Algebra.TensorProduct.map (StarAlgHom.id ℂ KacPaljutkinAlg).toAlgHom
        (kpAutLiftAlgHom b).toAlgHom) (kpBell k) =
      kpBell (kpV4Mul b k) := by
  rw [kpBell_pauli, kpBell_pauli]
  simp only [map_smul, map_add, map_sub, Algebra.TensorProduct.map_tmul,
    StarAlgHom.coe_toAlgHom, StarAlgHom.coe_id, id_eq, kpAutLiftAlgHom_apply_mat, kpAut_comp]

theorem kpBell_star (k : Fin 4) : star (kpBell k) = kpBell k := by
  have hhalf : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by
    rw [Complex.star_def, map_div₀, map_one, Complex.conj_ofNat]
  have hp_star : ∀ m : Fin 4, star (kpMatMap (kpPauli m)) = kpMatMap (kpPauli m) := fun m ↦ by
    rw [← map_star, Matrix.star_eq_conjTranspose, kpPauli_conjTranspose]
  rw [kpBell_pauli]
  fin_cases k <;>
    simp only [kpAut_kpPauli, map_neg, star_smul, hhalf, star_add, star_sub, star_neg,
      TensorProduct.star_tmul, hp_star]

private lemma kpMatMap_kpPauli_mul (a b : Fin 4) :
    kpMatMap (kpPauli a) * kpMatMap (kpPauli b) = match a, b with
      | 0, _ => kpMatMap (kpPauli b)
      | _, 0 => kpMatMap (kpPauli a)
      | 1, 1 => kpMatMap (kpPauli 0)
      | 2, 2 => kpMatMap (kpPauli 0)
      | 3, 3 => kpMatMap (kpPauli 0)
      | 1, 2 => (-Complex.I) • kpMatMap (kpPauli 3)
      | 2, 1 => Complex.I • kpMatMap (kpPauli 3)
      | 2, 3 => (-Complex.I) • kpMatMap (kpPauli 1)
      | 3, 2 => Complex.I • kpMatMap (kpPauli 1)
      | 3, 1 => (-Complex.I) • kpMatMap (kpPauli 2)
      | 1, 3 => Complex.I • kpMatMap (kpPauli 2)
      | _, _ => kpMatMap (kpPauli 0) := by
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    apply KacPaljutkinAlg.ext
  all_goals
    first
    | (ext; simp [kpMatMap]; done)
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [kpMatMap, kpPauli, Matrix.mul_apply, Fin.sum_univ_two])

private lemma kpBell_zero_mul (k : Fin 4) :
    kpBell 0 * kpBell k = if k = 0 then kpBell 0 else 0 := by
  have h116 : (1 / 4 : ℂ) * (1 / 4 : ℂ) = 1 / 16 := by norm_num
  have hq : (1 / 16 : ℂ) * 4 = 1 / 4 := by norm_num
  have hst : ∀ (c : ℂ) (a b : KacPaljutkinAlg), (c • a) ⊗ₜ[ℂ] b = c • (a ⊗ₜ[ℂ] b) :=
    fun _ _ _ ↦ TensorProduct.smul_tmul' _ _ _
  have hts : ∀ (c : ℂ) (a b : KacPaljutkinAlg), a ⊗ₜ[ℂ] (c • b) = c • (a ⊗ₜ[ℂ] b) :=
    fun _ _ _ ↦ TensorProduct.tmul_smul _ _ _
  have hi_p : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
  have hi_n : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  have hneg1 : ∀ x : KacPaljutkinAlg ⊗[ℂ] KacPaljutkinAlg, (-1 : ℂ) • x = -x :=
    fun x ↦ neg_one_smul ℂ x
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    rw [kpBell_pauli_val, smul_mul_assoc, mul_smul_comm, smul_smul, h116]
    dsimp only
    simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
      kpMatMap_kpPauli_mul, hst, hts, smul_smul]
    simp only [hi_p, hi_n, hneg1]
    let s :=
      kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) +
      kpMatMap (kpPauli 1) ⊗ₜ[ℂ] kpMatMap (kpPauli 1) -
      kpMatMap (kpPauli 2) ⊗ₜ[ℂ] kpMatMap (kpPauli 2) +
      kpMatMap (kpPauli 3) ⊗ₜ[ℂ] kpMatMap (kpPauli 3)
    have h4 : s + s + s + s = (4 : ℂ) • s := by
      have hsum4 : (4 : ℂ) = 1 + 1 + 1 + 1 := by norm_num
      rw [hsum4, add_smul, add_smul, add_smul, one_smul]
    have hs4 : (1 / 16 : ℂ) • ((4 : ℂ) • s) = (1 / 4 : ℂ) • s := by
      rw [smul_smul, hq]
    rw [← hs4]
    refine congrArg ((1 / 16 : ℂ) • ·) ?_
    rw [← h4]
    dsimp only [s]
    abel
  · simp only [hk, ↓reduceIte]
    have hi_pn : Complex.I * (-Complex.I) = (1 : ℂ) := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    have hi_np : (-Complex.I) * Complex.I = (1 : ℂ) := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    have hcneg : ∀ x : KacPaljutkinAlg ⊗[ℂ] KacPaljutkinAlg,
        (-Complex.I) • x = -(Complex.I • x) := fun x ↦ neg_smul Complex.I x
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk' with rfl | rfl | rfl | rfl
    · exact False.elim (hk rfl)
    · rw [kpBell_pauli_val, kpBell_pauli_val, smul_mul_assoc, mul_smul_comm, smul_smul, h116]
      dsimp only
      simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        kpMatMap_kpPauli_mul, hst, hts, smul_smul]
      simp only [hi_p, hi_n, hi_pn, hi_np, hcneg, hneg1, one_smul]
      rw [smul_eq_zero_iff_right (by norm_num : (1 / 16 : ℂ) ≠ 0)]
      abel
    · rw [kpBell_pauli_val, kpBell_pauli_val, smul_mul_assoc, mul_smul_comm, smul_smul, h116]
      dsimp only
      simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        kpMatMap_kpPauli_mul, hst, hts, smul_smul]
      simp only [hi_p, hi_n, hi_pn, hi_np, hcneg, hneg1, one_smul]
      rw [smul_eq_zero_iff_right (by norm_num : (1 / 16 : ℂ) ≠ 0)]
      abel
    · rw [kpBell_pauli_val, kpBell_pauli_val, smul_mul_assoc, mul_smul_comm, smul_smul, h116]
      dsimp only
      simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        kpMatMap_kpPauli_mul, hst, hts, smul_smul]
      simp only [hi_p, hi_n, hneg1]
      rw [smul_eq_zero_iff_right (by norm_num : (1 / 16 : ℂ) ≠ 0)]
      abel

theorem kpBell_mul_kpBell (j k : Fin 4) :
    kpBell j * kpBell k = if j = k then kpBell j else 0 := by
  have hjk : kpBell j * kpBell k =
      (Algebra.TensorProduct.map (StarAlgHom.id ℂ KacPaljutkinAlg).toAlgHom
        (kpAutLiftAlgHom j).toAlgHom) (kpBell 0 * kpBell (kpV4Mul j k)) := by
    rw [map_mul, kpAutLiftAlgHom_lTensor_kpBell, kpAutLiftAlgHom_lTensor_kpBell,
      kpV4Mul_zero_right, ← kpV4Mul_assoc, kpV4Mul_self, kpV4Mul_zero_left]
  rw [hjk, kpBell_zero_mul]
  by_cases h : j = k
  · subst h
    simp [kpV4Mul_self, kpAutLiftAlgHom_lTensor_kpBell, kpV4Mul_zero_right]
  · have hne : kpV4Mul j k ≠ 0 := fun h0 ↦ h <| by
      have h' := congrArg (kpV4Mul j) h0
      rw [← kpV4Mul_assoc, kpV4Mul_self, kpV4Mul_zero_left, kpV4Mul_zero_right] at h'
      exact h'.symm
    simp [h, hne]

theorem sum_kpBell_eq_matOne :
    (∑ k : Fin 4, kpBell k) =
      (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1) ⊗ₜ[ℂ]
        (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1) := by
  have hp0 : kpMatMap (kpPauli 0) = kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1 := by
    apply KacPaljutkinAlg.ext
    · ext; simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [kpPauli, Matrix.single]
  rw [Fin.sum_univ_four, kpBell_pauli_val, kpBell_pauli_val, kpBell_pauli_val, kpBell_pauli_val,
    ← smul_add, ← smul_add, ← smul_add]
  have hsum :
      (kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) +
        kpMatMap (kpPauli 1) ⊗ₜ[ℂ] kpMatMap (kpPauli 1) -
        kpMatMap (kpPauli 2) ⊗ₜ[ℂ] kpMatMap (kpPauli 2) +
        kpMatMap (kpPauli 3) ⊗ₜ[ℂ] kpMatMap (kpPauli 3)) +
      (kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) -
        kpMatMap (kpPauli 1) ⊗ₜ[ℂ] kpMatMap (kpPauli 2) +
        kpMatMap (kpPauli 2) ⊗ₜ[ℂ] kpMatMap (kpPauli 1) -
        kpMatMap (kpPauli 3) ⊗ₜ[ℂ] kpMatMap (kpPauli 3)) +
      (kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) +
        kpMatMap (kpPauli 1) ⊗ₜ[ℂ] kpMatMap (kpPauli 2) -
        kpMatMap (kpPauli 2) ⊗ₜ[ℂ] kpMatMap (kpPauli 1) -
        kpMatMap (kpPauli 3) ⊗ₜ[ℂ] kpMatMap (kpPauli 3)) +
      (kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) -
        kpMatMap (kpPauli 1) ⊗ₜ[ℂ] kpMatMap (kpPauli 1) +
        kpMatMap (kpPauli 2) ⊗ₜ[ℂ] kpMatMap (kpPauli 2) +
        kpMatMap (kpPauli 3) ⊗ₜ[ℂ] kpMatMap (kpPauli 3)) =
      (4 : ℂ) • (kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0)) := by
    have h4 : (4 : ℂ) • (kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0)) =
        kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) +
        kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) +
        kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) +
        kpMatMap (kpPauli 0) ⊗ₜ[ℂ] kpMatMap (kpPauli 0) := by
      have : (4 : ℂ) = 1 + 1 + 1 + 1 := by norm_num
      rw [this, add_smul, add_smul, add_smul, one_smul]
    rw [h4]; abel
  rw [hsum, smul_smul, (by norm_num : (1 / 4 : ℂ) * 4 = 1), one_smul, hp0]

end KacPaljutkinAlgebra

end Papers.arxiv_2004_01234
