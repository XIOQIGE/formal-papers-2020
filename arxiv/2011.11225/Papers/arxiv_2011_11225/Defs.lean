module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, Zeev Dvir, "Proof of the Kakeya
   set conjecture over rings of integers modulo square-free $N$", arXiv:2011.11225,
   https://arxiv.org/abs/2011.11225, DOI: https://doi.org/10.5070/c61055361. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.FiniteFieldKakeya
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Tactic

/-!
# Projective Directions, Ring Kakeya Sets, Line Matrices, and Tensor Amplification over `ZMod N`

This module sets up the core definitions and structural lemmas for Kakeya sets over the finite
rings `ZMod N` (`arXiv:2011.11225`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `isRingDirectionVec`, `RingDirection`, `RingDirection.mk`, `RingDirection.rep`: projective
  directions in `(Fin n → ZMod N)` as vectors nonzero modulo every prime divisor of `N`, modulo
  scaling by `(ZMod N)ˣ`.
* `ringDirectionPrimeEquiv`: equivalence `RingDirection p n ≃ ℙ (ZMod p) (Fin n → ZMod p)` for
  prime `p`, preserving affine lines.
* `chineseRemainderVec`, `ringDirectionProdEquiv`: Chinese remainder decomposition of
  `Fin n → ZMod (m₁ * m₂)` and `RingDirection (m₁ * m₂) n` when `m₁.Coprime m₂`, together with
  affine line compatibility.
* `isRingDirectionVec_primePow_iff`, `crtIdempotent`: unit-coordinate characterization over prime
  powers `ZMod (p ^ k)` and orthogonal CRT idempotents for square-free `N`.
* `IsRingKakeyaSet`, `KakeyaConjectureZMod`, `SquarefreeKakeyaConjecture`,
  `prodChineseRemainderSet`, `isRingKakeyaSet_prod_chineseRemainder`: Kakeya sets over `ZMod N`,
  the ring Kakeya conjectures, and closure under CRT products.
* `chosenLine`, `chosenLineLeft`, `chosenLineRight`, `lineMatrix`,
  `card_biUnion_lines_le_mul_rank`, `card_ge_rank_lineMatrix`, `nonzeroLineCols`,
  `card_nonzeroCols_le_mul_rank`, `div_le_rank_lineMatrix`: line matrices and the rank-size
  relation (`|S| ≥ rank(M_S)` and `|S'| ≤ N * rank(M_S)`).
* `powSet`, `card_powSet`, `isRingKakeyaSet_powSet`: Cartesian power amplification of Kakeya sets
  for square-free `N`.

## Source correspondence

* Section 1: projective space `ℙ (Z/NZ)^{n-1}`, Definition 1.1 (Kakeya set), Footnote 1
  (`Z/p^kZ` directions), Conjecture 1.3.
* Section 2: Definition 2.1 and Lemma 2.2.
* Section 3: Lemma 3.4.
-/

namespace Papers.arxiv_2011_11225

open scoped LinearAlgebra.Projectivization

public section

/-! ### 1. Projective directions over `ZMod N` -/

/-- A vector `b : Fin n → ZMod N` is a valid direction representative over `ZMod N` if its
reduction modulo every prime factor `p ∈ N.primeFactors` is nonzero. -/
def isRingDirectionVec (N n : ℕ) (b : Fin n → ZMod N) : Prop :=
  ∀ p, ∀ (hp : p ∈ N.primeFactors),
    (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) (b i)) ≠ 0

/-- Definitional unfolding of `isRingDirectionVec`. -/
theorem isRingDirectionVec_def (N n : ℕ) (b : Fin n → ZMod N) :
    isRingDirectionVec N n b =
      (∀ p, ∀ (hp : p ∈ N.primeFactors),
        (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) (b i)) ≠ 0) := by rfl

/-- Logical equivalence unfolding `isRingDirectionVec`. -/
@[simp]
theorem isRingDirectionVec_iff (N n : ℕ) (b : Fin n → ZMod N) :
    isRingDirectionVec N n b ↔
      ∀ p, ∀ (hp : p ∈ N.primeFactors),
        (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) (b i)) ≠ 0 := by rfl

/-- Equivalence relation on valid direction vectors in `Fin n → ZMod N` identifying unit scalar
multiples `u • b₁ = b₂` for `u : (ZMod N)ˣ`. -/
@[expose, instance_reducible]
def dirVecSetoid (N n : ℕ) : Setoid { b : Fin n → ZMod N // isRingDirectionVec N n b } where
  r b₁ b₂ := ∃ u : (ZMod N)ˣ, u • b₁.1 = b₂.1
  iseqv :=
    { refl b := ⟨1, one_smul _ _⟩
      symm := by
        rintro b₁ b₂ ⟨u, hu⟩
        exact ⟨u⁻¹, by rw [← hu, inv_smul_smul]⟩
      trans := by
        rintro b₁ b₂ b₃ ⟨u, hu⟩ ⟨v, hv⟩
        exact ⟨v * u, by rw [mul_smul, hu, hv]⟩ }

/-- Equivalence characterization for `dirVecSetoid`. -/
theorem dirVecSetoid_iff {N n : ℕ}
    (b₁ b₂ : { b : Fin n → ZMod N // isRingDirectionVec N n b }) :
    dirVecSetoid N n b₁ b₂ ↔ ∃ u : (ZMod N)ˣ, u • b₁.1 = b₂.1 := by rfl

/-- Projective directions in `Fin n → ZMod N`: valid direction vectors modulo scaling by units
`(ZMod N)ˣ`. -/
@[expose]
def RingDirection (N n : ℕ) : Type :=
  Quotient (dirVecSetoid N n)

/-- Construct a projective direction in `RingDirection N n` from a valid direction vector. -/
def RingDirection.mk {N n : ℕ} (b : Fin n → ZMod N) (hb : isRingDirectionVec N n b) :
    RingDirection N n :=
  Quotient.mk (dirVecSetoid N n) ⟨b, hb⟩

/-- Definitional unfolding of `RingDirection.mk`. -/
theorem RingDirection.mk_def {N n : ℕ} (b : Fin n → ZMod N) (hb : isRingDirectionVec N n b) :
    RingDirection.mk b hb = Quotient.mk (dirVecSetoid N n) ⟨b, hb⟩ := by rfl

/-- Choose a representative vector in `Fin n → ZMod N` for a projective direction
`d : RingDirection N n`. -/
noncomputable def RingDirection.rep {N n : ℕ} (d : RingDirection N n) : Fin n → ZMod N :=
  (Quotient.out d).1

/-- Definitional unfolding of `RingDirection.rep`. -/
theorem RingDirection.rep_def {N n : ℕ} (d : RingDirection N n) :
    d.rep = (Quotient.out d).1 := by rfl

/-- The chosen representative `d.rep` satisfies `isRingDirectionVec N n`. -/
theorem RingDirection.isRingDirectionVec_rep {N n : ℕ} (d : RingDirection N n) :
    isRingDirectionVec N n d.rep :=
  (Quotient.out d).2

/-- Reconstructing a `RingDirection` from its chosen representative returns the same direction. -/
@[simp]
theorem RingDirection.mk_rep {N n : ℕ} (d : RingDirection N n) :
    RingDirection.mk d.rep d.isRingDirectionVec_rep = d := by
  change Quotient.mk (dirVecSetoid N n) (Quotient.out d) = d
  exact Quotient.out_eq d

/-- Two direction vectors represent the same element of `RingDirection N n` if and only if they
differ by scaling by a unit `u : (ZMod N)ˣ`. -/
theorem RingDirection.mk_eq_mk_iff {N n : ℕ} (b₁ b₂ : Fin n → ZMod N)
    (hb₁ : isRingDirectionVec N n b₁) (hb₂ : isRingDirectionVec N n b₂) :
    RingDirection.mk b₁ hb₁ = RingDirection.mk b₂ hb₂ ↔ ∃ u : (ZMod N)ˣ, u • b₁ = b₂ := by
  rw [RingDirection.mk_def, RingDirection.mk_def]
  exact Quotient.eq (r := dirVecSetoid N n)

/-- Every direction vector `b` scales by a unit `u : (ZMod N)ˣ` to the chosen representative
`(RingDirection.mk b hb).rep`. -/
theorem RingDirection.exists_smul_eq_rep {N n : ℕ} (b : Fin n → ZMod N)
    (hb : isRingDirectionVec N n b) :
    ∃ u : (ZMod N)ˣ, u • b = (RingDirection.mk b hb).rep :=
  (RingDirection.mk_eq_mk_iff b (RingDirection.mk b hb).rep hb
    (RingDirection.isRingDirectionVec_rep _)).mp (RingDirection.mk_rep _).symm

/-- Induction principle for `RingDirection N n`. -/
@[cases_eliminator, induction_eliminator]
theorem RingDirection.ind {N n : ℕ} {P : RingDirection N n → Prop}
    (h : ∀ (b : Fin n → ZMod N) (hb : isRingDirectionVec N n b), P (RingDirection.mk b hb)) :
    ∀ d, P d :=
  Quotient.ind fun b ↦ h b.1 b.2

/-- Fintype instance on `RingDirection N n` when `[NeZero N]`. -/
noncomputable scoped instance instFintypeRingDirection (N n : ℕ) [NeZero N] :
    Fintype (RingDirection N n) :=
  let _ : Finite (RingDirection N n) := Quotient.finite (dirVecSetoid N n)
  Fintype.ofFinite (RingDirection N n)

/-- If `Quotient.mk (dirVecSetoid N n) b = d`, then the affine line along `d.rep` equals the
affine line along `b.1`. -/
theorem RingDirection.affineLine_rep_eq_of_mk {N n : ℕ}
    {b : { v : Fin n → ZMod N // isRingDirectionVec N n v }} {d : RingDirection N n}
    (h : Quotient.mk (dirVecSetoid N n) b = d) (a : Fin n → ZMod N) :
    Kakeya.affineLine a d.rep = Kakeya.affineLine a b.1 := by
  have heq : Quotient.mk (dirVecSetoid N n) b = Quotient.mk (dirVecSetoid N n) (Quotient.out d) :=
    h.trans (Quotient.out_eq d).symm
  obtain ⟨u, hu⟩ := (Quotient.eq (r := dirVecSetoid N n)).mp heq
  rw [RingDirection.rep_def, ← hu, Units.smul_def, Kakeya.affineLine_smul_unit]

/-- The affine line along `(RingDirection.mk b hb).rep` equals the affine line along `b`. -/
theorem RingDirection.affineLine_rep_mk {N n : ℕ} (a b : Fin n → ZMod N)
    (hb : isRingDirectionVec N n b) :
    Kakeya.affineLine a (RingDirection.mk b hb).rep = Kakeya.affineLine a b :=
  RingDirection.affineLine_rep_eq_of_mk rfl a

/-- If `RingDirection.mk b hb = d`, then the affine line along `d.rep` equals the affine line
along `b`. -/
theorem RingDirection.affineLine_rep_eq_of_mk' {N n : ℕ} {b : Fin n → ZMod N}
    {hb : isRingDirectionVec N n b} {d : RingDirection N n}
    (h : RingDirection.mk b hb = d) (a : Fin n → ZMod N) :
    Kakeya.affineLine a d.rep = Kakeya.affineLine a b :=
  RingDirection.affineLine_rep_eq_of_mk h a

/-! ### 2. Prime-field equivalence and prime-power characterization -/

private lemma zmod_castHom_self_eq_id (p : ℕ) :
    ZMod.castHom (dvd_refl p) (ZMod p) = RingHom.id (ZMod p) :=
  Subsingleton.elim _ _

/-- Over a prime modulus `p`, `isRingDirectionVec p n b` holds if and only if `b ≠ 0`. -/
theorem isRingDirectionVec_prime_iff {p n : ℕ} [Fact p.Prime] (b : Fin n → ZMod p) :
    isRingDirectionVec p n b ↔ b ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [isRingDirectionVec_iff]
  constructor
  · intro h
    have hmem : p ∈ p.primeFactors := hp.primeFactors ▸ Finset.mem_singleton_self p
    simpa [zmod_castHom_self_eq_id] using h p hmem
  · intro hb q hq
    have hq' : q = p := Finset.mem_singleton.mp (hp.primeFactors ▸ hq)
    subst hq'
    simpa [zmod_castHom_self_eq_id] using hb

/-- A valid direction vector over a prime `p` is nonzero. -/
theorem RingDirection.ne_zero_of_isRingDirectionVec {p n : ℕ} [Fact p.Prime]
    {b : Fin n → ZMod p} (hb : isRingDirectionVec p n b) : b ≠ 0 :=
  (isRingDirectionVec_prime_iff b).mp hb

/-- Any nonzero vector over a prime `p` is a valid direction vector. -/
theorem isRingDirectionVec_of_ne_zero {p n : ℕ} [Fact p.Prime]
    {b : Fin n → ZMod p} (hb : b ≠ 0) : isRingDirectionVec p n b :=
  (isRingDirectionVec_prime_iff b).mpr hb

/-- The chosen representative `d.rep` of a direction `d : RingDirection p n` over a prime `p` is
nonzero. -/
theorem RingDirection.rep_ne_zero_of_prime {p n : ℕ} [Fact p.Prime] (d : RingDirection p n) :
    d.rep ≠ 0 :=
  RingDirection.ne_zero_of_isRingDirectionVec d.isRingDirectionVec_rep

/-- Canonical equivalence between `RingDirection p n` and Mathlib's `ℙ (ZMod p) (Fin n → ZMod p)`
when `p` is prime. -/
noncomputable def ringDirectionPrimeEquiv (p n : ℕ) [Fact p.Prime] :
    RingDirection p n ≃ ℙ (ZMod p) (Fin n → ZMod p) where
  toFun :=
    Quotient.lift
      (fun b ↦ Projectivization.mk (ZMod p) b.1 (RingDirection.ne_zero_of_isRingDirectionVec b.2))
      (by
        rintro b₁ b₂ ⟨u, hu⟩
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨u⁻¹, ?_⟩
        rw [← hu, inv_smul_smul])
  invFun :=
    Projectivization.lift
      (fun b ↦ RingDirection.mk b.1 (isRingDirectionVec_of_ne_zero b.2))
      (by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ t hab
        have hab' : a = t • b := hab
        change RingDirection.mk a _ = RingDirection.mk b _
        rw [RingDirection.mk_eq_mk_iff]
        have ht : t ≠ 0 := by
          rintro rfl
          apply ha
          simpa using hab'
        refine ⟨(Units.mk0 t ht)⁻¹, ?_⟩
        rw [hab', show t • b = (Units.mk0 t ht) • b from rfl, inv_smul_smul])
  left_inv d := by
    induction d with | h b hb =>
    change Projectivization.lift _ _ (Projectivization.mk (ZMod p) b _) = RingDirection.mk b hb
    rw [Projectivization.lift_mk]
  right_inv v := by
    induction v using Projectivization.ind with | h v hv =>
    change Quotient.lift _ _ (RingDirection.mk v _) = Projectivization.mk (ZMod p) v hv
    rw [RingDirection.mk_def, Quotient.lift_mk]

/-- Forward application of `ringDirectionPrimeEquiv` on `RingDirection.mk b hb`. -/
@[simp]
theorem ringDirectionPrimeEquiv_apply {p n : ℕ} [Fact p.Prime] (b : Fin n → ZMod p)
    (hb : isRingDirectionVec p n b) :
    ringDirectionPrimeEquiv p n (RingDirection.mk b hb) =
      Projectivization.mk (ZMod p) b (RingDirection.ne_zero_of_isRingDirectionVec hb) := by rfl

/-- Inverse application of `ringDirectionPrimeEquiv` on `Projectivization.mk (ZMod p) v hv`. -/
@[simp]
theorem ringDirectionPrimeEquiv_symm_apply {p n : ℕ} [Fact p.Prime] (v : Fin n → ZMod p)
    (hv : v ≠ 0) :
    (ringDirectionPrimeEquiv p n).symm (Projectivization.mk (ZMod p) v hv) =
      RingDirection.mk v (isRingDirectionVec_of_ne_zero hv) := by rfl

/-- Evaluating `ringDirectionPrimeEquiv` on any `d` in terms of `d.rep`. -/
theorem ringDirectionPrimeEquiv_eq_mk_rep {p n : ℕ} [Fact p.Prime] (d : RingDirection p n) :
    ringDirectionPrimeEquiv p n d =
      Projectivization.mk (ZMod p) d.rep (RingDirection.rep_ne_zero_of_prime d) := by
  conv_lhs => rw [← d.mk_rep]
  rfl

/-- Representatives of `d` and `ringDirectionPrimeEquiv p n d` differ by a unit scalar in
`(ZMod p)ˣ`. -/
theorem ringDirectionPrimeEquiv_smul_rep {p n : ℕ} [Fact p.Prime] (d : RingDirection p n) :
    ∃ u : (ZMod p)ˣ, u • d.rep = (ringDirectionPrimeEquiv p n d).rep := by
  rw [ringDirectionPrimeEquiv_eq_mk_rep]
  exact Projectivization.exists_smul_eq_mk_rep (ZMod p) d.rep
    (RingDirection.rep_ne_zero_of_prime d)

/-- Affine lines along `(ringDirectionPrimeEquiv p n d).rep` and `d.rep` coincide. -/
theorem affineLine_ringDirectionPrimeEquiv_rep {p n : ℕ} [Fact p.Prime]
    (a : Fin n → ZMod p) (d : RingDirection p n) :
    Kakeya.affineLine a (ringDirectionPrimeEquiv p n d).rep = Kakeya.affineLine a d.rep := by
  obtain ⟨u, hu⟩ := ringDirectionPrimeEquiv_smul_rep d
  rw [← hu, Units.smul_def, Kakeya.affineLine_smul_unit]

/-- Over a prime power `p ^ k` (`p.Prime`, `1 ≤ k`), a vector `b : Fin n → ZMod (p ^ k)` is a
valid direction vector if and only if at least one coordinate is a unit. -/
theorem isRingDirectionVec_primePow_iff {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (b : Fin n → ZMod (p ^ k)) :
    isRingDirectionVec (p ^ k) n b ↔ ∃ i, IsUnit (b i) := by
  have hk0 : k ≠ 0 := by omega
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow hk0 hp
  have hmem : p ∈ (p ^ k).primeFactors := hpf ▸ Finset.mem_singleton_self p
  have hcast_iff : ∀ x : ZMod (p ^ k),
      ZMod.castHom (dvd_pow_self p hk0) (ZMod p) x ≠ 0 ↔ IsUnit x := by
    intro x
    have hx : x = (x.val : ZMod (p ^ k)) := (ZMod.natCast_zmod_val x).symm
    have hcast_eq : ZMod.castHom (dvd_pow_self p hk0) (ZMod p) x = (x.val : ZMod p) := by
      conv_lhs => rw [hx]
      simp
    rw [hcast_eq, ne_eq, ZMod.natCast_eq_zero_iff, ← hp.coprime_iff_not_dvd]
    constructor
    · intro hcop
      rw [hx]
      exact ⟨ZMod.unitOfCoprime x.val (Nat.Coprime.pow_left k hcop).symm, rfl⟩
    · rintro ⟨u, hu⟩
      have hcopk : (ZMod.val (u : ZMod (p ^ k))).Coprime (p ^ k) :=
        ZMod.val_coe_unit_coprime u
      have huval : ZMod.val (u : ZMod (p ^ k)) = x.val := congrArg ZMod.val hu
      rw [huval] at hcopk
      exact hcopk.symm.of_dvd_left (dvd_pow_self p hk0)
  rw [isRingDirectionVec_iff]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h p hmem)
    exact ⟨i, (hcast_iff (b i)).mp hi⟩
  · rintro ⟨i, hi⟩ q hq
    have hqp : q = p := Finset.mem_singleton.mp (hpf ▸ hq)
    subst hqp
    exact Function.ne_iff.mpr ⟨i, (hcast_iff (b i)).mpr hi⟩

/-! ### 3. Chinese remainder decomposition and orthogonal idempotents -/

/-- Coordinatewise Chinese remainder ring isomorphism
`(Fin n → ZMod (m₁ * m₂)) ≃+* (Fin n → ZMod m₁) × (Fin n → ZMod m₂)` for coprime `m₁, m₂`. -/
def chineseRemainderVec {m₁ m₂ : ℕ} (n : ℕ) (hcop : m₁.Coprime m₂) :
    (Fin n → ZMod (m₁ * m₂)) ≃+* (Fin n → ZMod m₁) × (Fin n → ZMod m₂) where
  toFun x :=
    (fun i ↦ (ZMod.chineseRemainder hcop (x i)).1,
      fun i ↦ (ZMod.chineseRemainder hcop (x i)).2)
  invFun y i := (ZMod.chineseRemainder hcop).symm (y.1 i, y.2 i)
  left_inv x := by ext i; simp
  right_inv y := by ext i <;> simp
  map_mul' x y := by ext i <;> simp [map_mul]
  map_add' x y := by ext i <;> simp [map_add]

/-- Forward application of `chineseRemainderVec`. -/
@[simp, grind =]
theorem chineseRemainderVec_apply {m₁ m₂ n : ℕ} (hcop : m₁.Coprime m₂)
    (x : Fin n → ZMod (m₁ * m₂)) :
    chineseRemainderVec n hcop x =
      (fun i ↦ (ZMod.chineseRemainder hcop (x i)).1,
        fun i ↦ (ZMod.chineseRemainder hcop (x i)).2) := by rfl

/-- Inverse application of `chineseRemainderVec`. -/
@[simp, grind =]
theorem chineseRemainderVec_symm_apply {m₁ m₂ n : ℕ} (hcop : m₁.Coprime m₂)
    (y : (Fin n → ZMod m₁) × (Fin n → ZMod m₂)) :
    (chineseRemainderVec n hcop).symm y =
      fun i ↦ (ZMod.chineseRemainder hcop).symm (y.1 i, y.2 i) := by rfl

private lemma chineseRemainder_fst_eq_castHom {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    (x : ZMod (m₁ * m₂)) :
    (ZMod.chineseRemainder hcop x).1 = ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) x := by
  have hhom :
      (RingHom.fst (ZMod m₁) (ZMod m₂)).comp (ZMod.chineseRemainder hcop).toRingHom =
        ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) :=
    Subsingleton.elim _ _
  exact congrArg (fun f : ZMod (m₁ * m₂) →+* ZMod m₁ ↦ f x) hhom

private lemma chineseRemainder_snd_eq_castHom {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    (x : ZMod (m₁ * m₂)) :
    (ZMod.chineseRemainder hcop x).2 = ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) x := by
  have hhom :
      (RingHom.snd (ZMod m₁) (ZMod m₂)).comp (ZMod.chineseRemainder hcop).toRingHom =
        ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) :=
    Subsingleton.elim _ _
  exact congrArg (fun f : ZMod (m₁ * m₂) →+* ZMod m₂ ↦ f x) hhom

private lemma castHom_comp_castHom {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (x : ZMod c) :
    ZMod.castHom hab (ZMod a) (ZMod.castHom hbc (ZMod b) x) =
      ZMod.castHom (hab.trans hbc) (ZMod a) x := by
  have hhom :
      (ZMod.castHom hab (ZMod a)).comp (ZMod.castHom hbc (ZMod b)) =
        ZMod.castHom (hab.trans hbc) (ZMod a) :=
    Subsingleton.elim _ _
  exact congrArg (fun f : ZMod c →+* ZMod a ↦ f x) hhom

/-- Characterization of `isRingDirectionVec (m₁ * m₂) n b` in terms of its Chinese remainder
components when `m₁ ≠ 0`, `m₂ ≠ 0`, and `m₁.Coprime m₂`. -/
theorem isRingDirectionVec_mul_iff {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (b : Fin n → ZMod (m₁ * m₂)) :
    isRingDirectionVec (m₁ * m₂) n b ↔
      isRingDirectionVec m₁ n (chineseRemainderVec n hcop b).1 ∧
        isRingDirectionVec m₂ n (chineseRemainderVec n hcop b).2 := by
  have hpf : (m₁ * m₂).primeFactors = m₁.primeFactors ∪ m₂.primeFactors :=
    Nat.primeFactors_mul hm₁ hm₂
  rw [isRingDirectionVec_iff, isRingDirectionVec_iff, isRingDirectionVec_iff]
  have hf₁ : ∀ (p : ℕ) (hp : p ∈ m₁.primeFactors),
      (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
        ((chineseRemainderVec n hcop b).1 i)) =
        fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors (hpf ▸ Finset.mem_union_left _ hp))
          (ZMod p) (b i) := by
    intro p hp; ext i
    simp only [chineseRemainderVec_apply, chineseRemainder_fst_eq_castHom, castHom_comp_castHom]
  have hf₂ : ∀ (p : ℕ) (hp : p ∈ m₂.primeFactors),
      (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
        ((chineseRemainderVec n hcop b).2 i)) =
        fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors (hpf ▸ Finset.mem_union_right _ hp))
          (ZMod p) (b i) := by
    intro p hp; ext i
    simp only [chineseRemainderVec_apply, chineseRemainder_snd_eq_castHom, castHom_comp_castHom]
  constructor
  · intro h
    exact ⟨fun p hp ↦ by rw [hf₁ p hp]; exact h p (hpf ▸ Finset.mem_union_left _ hp),
      fun p hp ↦ by rw [hf₂ p hp]; exact h p (hpf ▸ Finset.mem_union_right _ hp)⟩
  · rintro ⟨h₁, h₂⟩ p hp
    rcases Finset.mem_union.mp (hpf ▸ hp) with hp₁ | hp₂
    · simpa only [hf₁ p hp₁] using h₁ p hp₁
    · simpa only [hf₂ p hp₂] using h₂ p hp₂

private def chineseRemainderUnitsEquiv {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) :
    (ZMod (m₁ * m₂))ˣ ≃* (ZMod m₁)ˣ × (ZMod m₂)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits

private lemma chineseRemainderUnitsEquiv_fst {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    (u : (ZMod (m₁ * m₂))ˣ) :
    ((chineseRemainderUnitsEquiv hcop u).1 : ZMod m₁) =
      (ZMod.chineseRemainder hcop (u : ZMod (m₁ * m₂))).1 := rfl

private lemma chineseRemainderUnitsEquiv_snd {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    (u : (ZMod (m₁ * m₂))ˣ) :
    ((chineseRemainderUnitsEquiv hcop u).2 : ZMod m₂) =
      (ZMod.chineseRemainder hcop (u : ZMod (m₁ * m₂))).2 := rfl

private lemma chineseRemainderUnitsEquiv_symm_fst {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    (u₁ : (ZMod m₁)ˣ) (u₂ : (ZMod m₂)ˣ) :
    (ZMod.chineseRemainder hcop
      (((chineseRemainderUnitsEquiv hcop).symm (u₁, u₂) : (ZMod (m₁ * m₂))ˣ) :
        ZMod (m₁ * m₂))).1 = (u₁ : ZMod m₁) := by
  have h := congrArg (fun q : (ZMod m₁)ˣ × (ZMod m₂)ˣ ↦ (q.1 : ZMod m₁))
    ((chineseRemainderUnitsEquiv hcop).apply_symm_apply (u₁, u₂))
  simpa only [chineseRemainderUnitsEquiv_fst] using h

private lemma chineseRemainderUnitsEquiv_symm_snd {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    (u₁ : (ZMod m₁)ˣ) (u₂ : (ZMod m₂)ˣ) :
    (ZMod.chineseRemainder hcop
      (((chineseRemainderUnitsEquiv hcop).symm (u₁, u₂) : (ZMod (m₁ * m₂))ˣ) :
        ZMod (m₁ * m₂))).2 = (u₂ : ZMod m₂) := by
  have h := congrArg (fun q : (ZMod m₁)ˣ × (ZMod m₂)ˣ ↦ (q.2 : ZMod m₂))
    ((chineseRemainderUnitsEquiv hcop).apply_symm_apply (u₁, u₂))
  simpa only [chineseRemainderUnitsEquiv_snd] using h

/-- Product decomposition `RingDirection (m₁ * m₂) n ≃ RingDirection m₁ n × RingDirection m₂ n`
induced by the Chinese remainder theorem when `m₁ ≠ 0`, `m₂ ≠ 0`, and `m₁.Coprime m₂`. -/
noncomputable def ringDirectionProdEquiv {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) :
    RingDirection (m₁ * m₂) n ≃ RingDirection m₁ n × RingDirection m₂ n where
  toFun :=
    Quotient.lift
      (fun b ↦
        let hb := (isRingDirectionVec_mul_iff hm₁ hm₂ hcop b.1).mp b.2
        (RingDirection.mk (chineseRemainderVec n hcop b.1).1 hb.1,
          RingDirection.mk (chineseRemainderVec n hcop b.1).2 hb.2))
      (by
        rintro b₁ b₂ ⟨u, hu⟩
        dsimp only
        let hu12 := chineseRemainderUnitsEquiv hcop u
        have h1 : hu12.1 • (chineseRemainderVec n hcop b₁.1).1 =
            (chineseRemainderVec n hcop b₂.1).1 := by
          ext i
          have hi := congrArg (fun v ↦ (chineseRemainderVec n hcop v).1 i) hu
          change ((chineseRemainderUnitsEquiv hcop u).1 : ZMod m₁) *
            (ZMod.chineseRemainder hcop (b₁.1 i)).1 = (ZMod.chineseRemainder hcop (b₂.1 i)).1
          rw [chineseRemainderUnitsEquiv_fst]
          simpa [Units.smul_def, smul_eq_mul, map_mul] using hi
        have h2 : hu12.2 • (chineseRemainderVec n hcop b₁.1).2 =
            (chineseRemainderVec n hcop b₂.1).2 := by
          ext i
          have hi := congrArg (fun v ↦ (chineseRemainderVec n hcop v).2 i) hu
          change ((chineseRemainderUnitsEquiv hcop u).2 : ZMod m₂) *
            (ZMod.chineseRemainder hcop (b₁.1 i)).2 = (ZMod.chineseRemainder hcop (b₂.1 i)).2
          rw [chineseRemainderUnitsEquiv_snd]
          simpa [Units.smul_def, smul_eq_mul, map_mul] using hi
        ext
        · exact (RingDirection.mk_eq_mk_iff _ _ _ _).mpr ⟨hu12.1, h1⟩
        · exact (RingDirection.mk_eq_mk_iff _ _ _ _).mpr ⟨hu12.2, h2⟩)
  invFun p :=
    Quotient.liftOn₂ p.1 p.2
      (fun b₁ b₂ ↦
        RingDirection.mk ((chineseRemainderVec n hcop).symm (b₁.1, b₂.1))
          ((isRingDirectionVec_mul_iff hm₁ hm₂ hcop _).mpr (by
            rw [RingEquiv.apply_symm_apply]
            exact ⟨b₁.2, b₂.2⟩)))
      (by
        rintro b₁ b₂ c₁ c₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
        rw [RingDirection.mk_eq_mk_iff]
        let u : (ZMod (m₁ * m₂))ˣ := (chineseRemainderUnitsEquiv hcop).symm (u₁, u₂)
        refine ⟨u, ?_⟩
        apply (chineseRemainderVec n hcop).injective
        rw [RingEquiv.apply_symm_apply]
        have hu_fst := chineseRemainderUnitsEquiv_symm_fst hcop u₁ u₂
        have hu_snd := chineseRemainderUnitsEquiv_symm_snd hcop u₁ u₂
        ext i
        · change (ZMod.chineseRemainder hcop
            ((u : ZMod (m₁ * m₂)) * (ZMod.chineseRemainder hcop).symm (b₁.1 i, b₂.1 i))).1 =
              c₁.1 i
          rw [map_mul, Prod.fst_mul, RingEquiv.apply_symm_apply, hu_fst]
          exact congrFun hu₁ i
        · change (ZMod.chineseRemainder hcop
            ((u : ZMod (m₁ * m₂)) * (ZMod.chineseRemainder hcop).symm (b₁.1 i, b₂.1 i))).2 =
              c₂.1 i
          rw [map_mul, Prod.snd_mul, RingEquiv.apply_symm_apply, hu_snd]
          exact congrFun hu₂ i)
  left_inv d := by
    induction d with | h b hb =>
    dsimp only
    rw [RingDirection.mk_def, Quotient.lift_mk, RingDirection.mk_def, RingDirection.mk_def,
      Quotient.liftOn₂_mk]
    change RingDirection.mk _ _ = RingDirection.mk b hb
    rw [RingDirection.mk_eq_mk_iff]
    exact ⟨1, by rw [one_smul, RingEquiv.symm_apply_apply]⟩
  right_inv p := by
    rcases p with ⟨d₁, d₂⟩
    induction d₁ with | h b₁ hb₁ =>
    induction d₂ with | h b₂ hb₂ =>
    dsimp only
    rw [RingDirection.mk_def, RingDirection.mk_def, Quotient.liftOn₂_mk,
      RingDirection.mk_def, Quotient.lift_mk]
    ext1 <;> change RingDirection.mk _ _ = RingDirection.mk _ _ <;>
      rw [RingDirection.mk_eq_mk_iff] <;> exact ⟨1, by rw [one_smul, RingEquiv.apply_symm_apply]⟩

/-- Forward application of `ringDirectionProdEquiv` on `RingDirection.mk b hb`. -/
@[simp]
theorem ringDirectionProdEquiv_apply {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (b : Fin n → ZMod (m₁ * m₂))
    (hb : isRingDirectionVec (m₁ * m₂) n b) :
    ringDirectionProdEquiv hm₁ hm₂ hcop (RingDirection.mk b hb) =
      (RingDirection.mk (chineseRemainderVec n hcop b).1
          ((isRingDirectionVec_mul_iff hm₁ hm₂ hcop b).mp hb).1,
        RingDirection.mk (chineseRemainderVec n hcop b).2
          ((isRingDirectionVec_mul_iff hm₁ hm₂ hcop b).mp hb).2) := by rfl

/-- Inverse application of `ringDirectionProdEquiv` on a pair of directions. -/
@[simp]
theorem ringDirectionProdEquiv_symm_apply {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (b₁ : Fin n → ZMod m₁) (hb₁ : isRingDirectionVec m₁ n b₁)
    (b₂ : Fin n → ZMod m₂) (hb₂ : isRingDirectionVec m₂ n b₂) :
    (ringDirectionProdEquiv hm₁ hm₂ hcop).symm
        (RingDirection.mk b₁ hb₁, RingDirection.mk b₂ hb₂) =
      RingDirection.mk ((chineseRemainderVec n hcop).symm (b₁, b₂))
        ((isRingDirectionVec_mul_iff hm₁ hm₂ hcop _).mpr (by
          rw [RingEquiv.apply_symm_apply]
          exact ⟨hb₁, hb₂⟩)) := by rfl

/-- Membership in an affine line in `Fin n → ZMod (m₁ * m₂)` splits via `chineseRemainderVec`
into membership in the projected affine lines. -/
theorem mem_affineLine_iff_chineseRemainderVec {m₁ m₂ n : ℕ} (hcop : m₁.Coprime m₂)
    (a b x : Fin n → ZMod (m₁ * m₂)) :
    x ∈ Kakeya.affineLine a b ↔
      (chineseRemainderVec n hcop x).1 ∈
          Kakeya.affineLine (chineseRemainderVec n hcop a).1 (chineseRemainderVec n hcop b).1 ∧
        (chineseRemainderVec n hcop x).2 ∈
          Kakeya.affineLine (chineseRemainderVec n hcop a).2
            (chineseRemainderVec n hcop b).2 := by
  simp only [Kakeya.mem_affineLine_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨(ZMod.chineseRemainder hcop t).1, ?_⟩, ⟨(ZMod.chineseRemainder hcop t).2, ?_⟩⟩
    · ext i; simp [map_add, map_mul]
    · ext i; simp [map_add, map_mul]
  · rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    refine ⟨(ZMod.chineseRemainder hcop).symm (t₁, t₂), ?_⟩
    apply (chineseRemainderVec n hcop).injective
    ext i
    · have hi := congrFun ht₁ i; simpa [map_add, map_mul] using hi
    · have hi := congrFun ht₂ i; simpa [map_add, map_mul] using hi

/-- Image of an affine line under `chineseRemainderVec` is the Cartesian product of the projected
affine lines. -/
theorem image_chineseRemainderVec_affineLine {m₁ m₂ n : ℕ} (hcop : m₁.Coprime m₂)
    (a b : Fin n → ZMod (m₁ * m₂)) :
    chineseRemainderVec n hcop '' Kakeya.affineLine a b =
      Kakeya.affineLine (chineseRemainderVec n hcop a).1 (chineseRemainderVec n hcop b).1 ×ˢ
        Kakeya.affineLine (chineseRemainderVec n hcop a).2
          (chineseRemainderVec n hcop b).2 := by
  ext y
  rw [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_affineLine_iff_chineseRemainderVec hcop a b x).mp hx
  · intro hy
    refine ⟨(chineseRemainderVec n hcop).symm y, ?_,
      (chineseRemainderVec n hcop).apply_symm_apply y⟩
    rw [mem_affineLine_iff_chineseRemainderVec, RingEquiv.apply_symm_apply]
    exact hy

private lemma ringDirectionProdEquiv_rep_pair {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (d : RingDirection (m₁ * m₂) n) :
    ringDirectionProdEquiv hm₁ hm₂ hcop d =
      (RingDirection.mk (chineseRemainderVec n hcop d.rep).1
          ((isRingDirectionVec_mul_iff hm₁ hm₂ hcop d.rep).mp d.isRingDirectionVec_rep).1,
        RingDirection.mk (chineseRemainderVec n hcop d.rep).2
          ((isRingDirectionVec_mul_iff hm₁ hm₂ hcop d.rep).mp d.isRingDirectionVec_rep).2) := by
  conv_lhs => rw [← d.mk_rep]
  rw [ringDirectionProdEquiv_apply]

/-- The first CRT coordinate of `d.rep` generates the same affine lines as
`(ringDirectionProdEquiv hm₁ hm₂ hcop d).1.rep`. -/
theorem affineLine_chineseRemainderVec_fst_rep {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (a₁ : Fin n → ZMod m₁) (d : RingDirection (m₁ * m₂) n) :
    Kakeya.affineLine a₁ (chineseRemainderVec n hcop d.rep).1 =
      Kakeya.affineLine a₁ (ringDirectionProdEquiv hm₁ hm₂ hcop d).1.rep := by
  rw [ringDirectionProdEquiv_rep_pair hm₁ hm₂ hcop d]
  exact (RingDirection.affineLine_rep_mk a₁ _ _).symm

/-- The second CRT coordinate of `d.rep` generates the same affine lines as
`(ringDirectionProdEquiv hm₁ hm₂ hcop d).2.rep`. -/
theorem affineLine_chineseRemainderVec_snd_rep {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (a₂ : Fin n → ZMod m₂) (d : RingDirection (m₁ * m₂) n) :
    Kakeya.affineLine a₂ (chineseRemainderVec n hcop d.rep).2 =
      Kakeya.affineLine a₂ (ringDirectionProdEquiv hm₁ hm₂ hcop d).2.rep := by
  rw [ringDirectionProdEquiv_rep_pair hm₁ hm₂ hcop d]
  exact (RingDirection.affineLine_rep_mk a₂ _ _).symm

/-- Membership in `Kakeya.affineLine a d.rep` decomposed along `ringDirectionProdEquiv`. -/
theorem mem_affineLine_rep_iff_chineseRemainderVec {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (a : Fin n → ZMod (m₁ * m₂)) (d : RingDirection (m₁ * m₂) n)
    (x : Fin n → ZMod (m₁ * m₂)) :
    x ∈ Kakeya.affineLine a d.rep ↔
      (chineseRemainderVec n hcop x).1 ∈
          Kakeya.affineLine (chineseRemainderVec n hcop a).1
            (ringDirectionProdEquiv hm₁ hm₂ hcop d).1.rep ∧
        (chineseRemainderVec n hcop x).2 ∈
          Kakeya.affineLine (chineseRemainderVec n hcop a).2
            (ringDirectionProdEquiv hm₁ hm₂ hcop d).2.rep := by
  rw [mem_affineLine_iff_chineseRemainderVec,
    affineLine_chineseRemainderVec_fst_rep hm₁ hm₂ hcop,
    affineLine_chineseRemainderVec_snd_rep hm₁ hm₂ hcop]

/-- Image of `Kakeya.affineLine a d.rep` under `chineseRemainderVec` is the Cartesian product of
the corresponding affine lines along `ringDirectionProdEquiv`. -/
theorem image_chineseRemainderVec_affineLine_rep {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (a : Fin n → ZMod (m₁ * m₂)) (d : RingDirection (m₁ * m₂) n) :
    chineseRemainderVec n hcop '' Kakeya.affineLine a d.rep =
      Kakeya.affineLine (chineseRemainderVec n hcop a).1
          (ringDirectionProdEquiv hm₁ hm₂ hcop d).1.rep ×ˢ
        Kakeya.affineLine (chineseRemainderVec n hcop a).2
          (ringDirectionProdEquiv hm₁ hm₂ hcop d).2.rep := by
  rw [image_chineseRemainderVec_affineLine,
    affineLine_chineseRemainderVec_fst_rep hm₁ hm₂ hcop,
    affineLine_chineseRemainderVec_snd_rep hm₁ hm₂ hcop]

private lemma coprime_div_of_squarefree {N p : ℕ} (hN : Squarefree N)
    (hp : p ∈ N.primeFactors) : p.Coprime (N / p) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  refine hp_prime.coprime_iff_not_dvd.mpr fun hpdvd ↦ ?_
  have hpp : p * p ∣ N := by
    rcases hpdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc
      N = p * (N / p) := (Nat.mul_div_cancel' hp_dvd).symm
      _ = p * (p * k) := by rw [hk]
      _ = p * p * k := by ring
  exact hp_prime.ne_one (Nat.isUnit_iff.mp (hN p hpp))

/-- Orthogonal Chinese remainder idempotent in `ZMod N` for a prime factor `p ∈ N.primeFactors`
of a square-free integer `N`: it reduces to `1` modulo `p` and to `0` modulo all other prime
factors `q ≠ p`. -/
noncomputable def crtIdempotent {N : ℕ} (hN : Squarefree N) (p : ℕ)
    (hp : p ∈ N.primeFactors) : ZMod N :=
  let hcop := coprime_div_of_squarefree hN hp
  let hdvd := Nat.dvd_of_mem_primeFactors hp
  ZMod.ringEquivCongr (Nat.mul_div_cancel' hdvd) ((ZMod.chineseRemainder hcop).symm (1, 0))

/-- Reducing `crtIdempotent hN p hp` modulo `p` yields `1`. -/
theorem castHom_crtIdempotent_self {N : ℕ} (hN : Squarefree N) (p : ℕ)
    (hp : p ∈ N.primeFactors) :
    ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) (crtIdempotent hN p hp) = 1 := by
  let hcop := coprime_div_of_squarefree hN hp
  let hdvd := Nat.dvd_of_mem_primeFactors hp
  have hcast :
      (ZMod.castHom hdvd (ZMod p)).comp
          (ZMod.ringEquivCongr (Nat.mul_div_cancel' hdvd)).toRingHom =
        (RingHom.fst (ZMod p) (ZMod (N / p))).comp (ZMod.chineseRemainder hcop).toRingHom :=
    Subsingleton.elim _ _
  have hpt := congrArg (fun f : ZMod (p * (N / p)) →+* ZMod p ↦
    f ((ZMod.chineseRemainder hcop).symm (1, 0))) hcast
  simpa [crtIdempotent] using hpt

/-- Reducing `crtIdempotent hN p hp` modulo another prime factor `q ≠ p` yields `0`. -/
theorem castHom_crtIdempotent_of_ne {N : ℕ} (hN : Squarefree N) {p q : ℕ}
    (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors) (hqp : q ≠ p) :
    ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q) (crtIdempotent hN p hp) = 0 := by
  let hcop := coprime_div_of_squarefree hN hp
  let hdvd := Nat.dvd_of_mem_primeFactors hp
  have hq_dvd_mul : q ∣ p * (N / p) := by
    rw [Nat.mul_div_cancel' hdvd]
    exact Nat.dvd_of_mem_primeFactors hq
  have hq_dvd_div : q ∣ N / p :=
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hp)).mpr hqp).dvd_of_dvd_mul_left hq_dvd_mul
  have hcast :
      (ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q)).comp
          (ZMod.ringEquivCongr (Nat.mul_div_cancel' hdvd)).toRingHom =
        (ZMod.castHom hq_dvd_div (ZMod q)).comp
          ((RingHom.snd (ZMod p) (ZMod (N / p))).comp (ZMod.chineseRemainder hcop).toRingHom) :=
    Subsingleton.elim _ _
  have hpt := congrArg (fun f : ZMod (p * (N / p)) →+* ZMod q ↦
    f ((ZMod.chineseRemainder hcop).symm (1, 0))) hcast
  simpa [crtIdempotent] using hpt

private lemma castHom_sum_crtIdempotent_mul {N : ℕ} (hN : Squarefree N)
    (f : { p : ℕ // p ∈ N.primeFactors } → ZMod N) {q : ℕ} (hq : q ∈ N.primeFactors) :
    ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q)
        (∑ p ∈ N.primeFactors.attach, crtIdempotent hN p.1 p.2 * f p) =
      ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q) (f ⟨q, hq⟩) := by
  rw [map_sum]
  have hsum :
      (∑ p ∈ N.primeFactors.attach,
        ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q)
          (crtIdempotent hN p.1 p.2 * f p)) =
      ∑ p ∈ N.primeFactors.attach,
        if p = ⟨q, hq⟩ then
          ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q) (f ⟨q, hq⟩)
        else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hpq
    · subst hpq
      rw [map_mul, castHom_crtIdempotent_self, one_mul]
    · have hne : q ≠ p.1 := fun heq ↦ hpq (Subtype.ext heq.symm)
      rw [map_mul, castHom_crtIdempotent_of_ne hN p.2 hq hne, zero_mul]
  rw [hsum, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact False.elim (hmem (Finset.mem_attach _ _))

private lemma prod_dvd_of_pairwise_coprime {s : Finset ℕ} {m : ℕ}
    (hcop : Set.Pairwise (s : Set ℕ) Nat.Coprime) (hdvd : ∀ p ∈ s, p ∣ m) :
    (∏ p ∈ s, p) ∣ m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha_cop : a.Coprime (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp ↦
      hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp)) (fun heq ↦ has (heq ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp))

/-- Two elements of `ZMod N` (`Squarefree N`) are equal iff their reductions modulo
every prime factor `p ∈ N.primeFactors` agree. -/
theorem zmod_eq_iff_forall_primeFactors {N : ℕ} (hN : Squarefree N) (x y : ZMod N) :
    x = y ↔ ∀ p, ∀ (hp : p ∈ N.primeFactors),
      ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) x =
        ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) y := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    let _ : NeZero N := ⟨hN.ne_zero⟩
    have hdvd_all : ∀ p ∈ N.primeFactors, p ∣ (x - y).val := by
      intro p hp
      have hsub : ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) (x - y) = 0 := by
        rw [map_sub, h p hp, sub_self]
      have hcast :
          ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) (x - y) =
            ((x - y).val : ZMod p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
        simp
      rw [hcast, ZMod.natCast_eq_zero_iff] at hsub
      exact hsub
    have hdvd_prod : (∏ p ∈ N.primeFactors, p) ∣ (x - y).val :=
      prod_dvd_of_pairwise_coprime (fun p hp q hq hpq ↦
        (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq) hdvd_all
    rw [Nat.prod_primeFactors_of_squarefree hN] at hdvd_prod
    have hxy0 : x - y = 0 := by
      rw [← ZMod.natCast_zmod_val (x - y), ZMod.natCast_eq_zero_iff]
      exact hdvd_prod
    exact sub_eq_zero.mp hxy0

/-- For square-free `N`, the CRT idempotents sum to `1` in `ZMod N`. -/
theorem sum_crtIdempotent_eq_one {N : ℕ} (hN : Squarefree N) :
    ∑ p ∈ N.primeFactors.attach, crtIdempotent hN p.1 p.2 = 1 := by
  rw [zmod_eq_iff_forall_primeFactors hN]
  intro q hq
  have h1 := castHom_sum_crtIdempotent_mul hN (fun _ ↦ (1 : ZMod N)) hq
  simp only [mul_one] at h1
  exact h1

/-- Any `x : ZMod N` (`Squarefree N`) decomposes as `∑ p, (crtIdempotent hN p hp) * x`. -/
theorem eq_sum_crtIdempotent_mul {N : ℕ} (hN : Squarefree N) (x : ZMod N) :
    x = ∑ p ∈ N.primeFactors.attach, crtIdempotent hN p.1 p.2 * x := by
  calc
    x = 1 * x := (one_mul x).symm
    _ = (∑ p ∈ N.primeFactors.attach, crtIdempotent hN p.1 p.2) * x := by
        rw [sum_crtIdempotent_eq_one hN]
    _ = ∑ p ∈ N.primeFactors.attach, crtIdempotent hN p.1 p.2 * x := Finset.sum_mul _ _ _

/-! ### 4. Ring Kakeya sets and conjectures -/

/-- A finite subset `S ⊆ (Fin n → ZMod N)` is a ring Kakeya set if for every projective direction
`d : RingDirection N n`, `S` contains an affine line `Kakeya.affineLine a d.rep`. -/
def IsRingKakeyaSet (N n : ℕ) (S : Finset (Fin n → ZMod N)) : Prop :=
  ∀ d : RingDirection N n,
    ∃ a : Fin n → ZMod N, Kakeya.affineLine a d.rep ⊆ (S : Set (Fin n → ZMod N))

/-- Definitional unfolding of `IsRingKakeyaSet`. -/
theorem isRingKakeyaSet_def (N n : ℕ) (S : Finset (Fin n → ZMod N)) :
    IsRingKakeyaSet N n S =
      (∀ d : RingDirection N n,
        ∃ a : Fin n → ZMod N, Kakeya.affineLine a d.rep ⊆ (S : Set (Fin n → ZMod N))) := by rfl

/-- Logical equivalence unfolding `IsRingKakeyaSet`. -/
@[simp, grind =]
theorem isRingKakeyaSet_iff (N n : ℕ) (S : Finset (Fin n → ZMod N)) :
    IsRingKakeyaSet N n S ↔
      ∀ d : RingDirection N n,
        ∃ a : Fin n → ZMod N, Kakeya.affineLine a d.rep ⊆ (S : Set (Fin n → ZMod N)) := by rfl

/-- Any superset of a ring Kakeya set is again a ring Kakeya set. -/
theorem isRingKakeyaSet_mono {N n : ℕ} {S T : Finset (Fin n → ZMod N)} (hST : S ⊆ T)
    (hS : IsRingKakeyaSet N n S) : IsRingKakeyaSet N n T := by
  intro d
  obtain ⟨a, ha⟩ := hS d
  exact ⟨a, ha.trans (Finset.coe_subset.mpr hST)⟩

/-- Over a prime modulus `p`, `IsRingKakeyaSet p n S` is equivalent to `Kakeya.IsKakeyaSet` on
`(S : Set (Fin n → ZMod p))`. -/
theorem isRingKakeyaSet_iff_prime {p n : ℕ} [Fact p.Prime] (S : Finset (Fin n → ZMod p)) :
    IsRingKakeyaSet p n S ↔ Kakeya.IsKakeyaSet (S : Set (Fin n → ZMod p)) := by
  rw [Kakeya.isKakeyaSet_iff_projectivization, isRingKakeyaSet_iff]
  constructor
  · intro h b
    obtain ⟨a, ha⟩ := h ((ringDirectionPrimeEquiv p n).symm b)
    refine ⟨a, ?_⟩
    have hrep : Kakeya.affineLine a b.rep =
        Kakeya.affineLine a ((ringDirectionPrimeEquiv p n).symm b).rep := by
      conv_lhs => rw [← (ringDirectionPrimeEquiv p n).apply_symm_apply b]
      exact affineLine_ringDirectionPrimeEquiv_rep a _
    rwa [hrep]
  · intro h d
    obtain ⟨a, ha⟩ := h (ringDirectionPrimeEquiv p n d)
    refine ⟨a, ?_⟩
    rwa [← affineLine_ringDirectionPrimeEquiv_rep a d]

/-- Any ring Kakeya set in positive dimension `1 ≤ n` over `ZMod N` (`1 ≤ N`) is nonempty. -/
theorem nonempty_of_isRingKakeyaSet {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {S : Finset (Fin n → ZMod N)} (hS : IsRingKakeyaSet N n S) : S.Nonempty := by
  let _ : NeZero N := ⟨by omega⟩
  let e₀ : Fin n → ZMod N := Pi.single ⟨0, hn⟩ 1
  have he₀ : isRingDirectionVec N n e₀ := by
    intro p hp
    let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    refine Function.ne_iff.mpr ⟨⟨0, hn⟩, ?_⟩
    dsimp only [e₀]
    rw [Pi.single_eq_same, map_one]
    exact one_ne_zero
  obtain ⟨a, ha⟩ := hS (RingDirection.mk e₀ he₀)
  exact ⟨a, Finset.mem_coe.mp (ha (Kakeya.self_mem_affineLine a _))⟩

/-- Chinese remainder product of two finsets `S₁ ⊆ (Fin n → ZMod m₁)` and
`S₂ ⊆ (Fin n → ZMod m₂)` inside `(Fin n → ZMod (m₁ * m₂))`. -/
def prodChineseRemainderSet {m₁ m₂ n : ℕ} (hcop : m₁.Coprime m₂)
    (S₁ : Finset (Fin n → ZMod m₁)) (S₂ : Finset (Fin n → ZMod m₂)) :
    Finset (Fin n → ZMod (m₁ * m₂)) :=
  (S₁ ×ˢ S₂).map (chineseRemainderVec n hcop).symm.toEquiv.toEmbedding

/-- Definitional unfolding of `prodChineseRemainderSet`. -/
theorem prodChineseRemainderSet_def {m₁ m₂ n : ℕ} (hcop : m₁.Coprime m₂)
    (S₁ : Finset (Fin n → ZMod m₁)) (S₂ : Finset (Fin n → ZMod m₂)) :
    prodChineseRemainderSet hcop S₁ S₂ =
      (S₁ ×ˢ S₂).map (chineseRemainderVec n hcop).symm.toEquiv.toEmbedding := by rfl

/-- Membership characterization for `prodChineseRemainderSet`. -/
@[simp, grind =]
theorem mem_prodChineseRemainderSet_iff {m₁ m₂ n : ℕ} (hcop : m₁.Coprime m₂)
    (S₁ : Finset (Fin n → ZMod m₁)) (S₂ : Finset (Fin n → ZMod m₂))
    (x : Fin n → ZMod (m₁ * m₂)) :
    x ∈ prodChineseRemainderSet hcop S₁ S₂ ↔
      (chineseRemainderVec n hcop x).1 ∈ S₁ ∧ (chineseRemainderVec n hcop x).2 ∈ S₂ := by
  rw [prodChineseRemainderSet_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨y₁, y₂⟩, hy, rfl⟩
    rw [Finset.mem_product] at hy
    simpa [RingEquiv.apply_symm_apply] using hy
  · rintro ⟨hx₁, hx₂⟩
    refine ⟨chineseRemainderVec n hcop x, Finset.mem_product.mpr ⟨hx₁, hx₂⟩, ?_⟩
    exact (chineseRemainderVec n hcop).symm_apply_apply x

/-- Cardinality of `prodChineseRemainderSet` is the product `S₁.card * S₂.card`. -/
theorem card_prodChineseRemainderSet {m₁ m₂ n : ℕ} (hcop : m₁.Coprime m₂)
    (S₁ : Finset (Fin n → ZMod m₁)) (S₂ : Finset (Fin n → ZMod m₂)) :
    (prodChineseRemainderSet hcop S₁ S₂).card = S₁.card * S₂.card := by
  rw [prodChineseRemainderSet_def, Finset.card_map, Finset.card_product]

/-- The Chinese remainder product of two ring Kakeya sets for coprime moduli `m₁, m₂ ≠ 0` is a
ring Kakeya set over `ZMod (m₁ * m₂)`. -/
theorem isRingKakeyaSet_prod_chineseRemainder {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) {S₁ : Finset (Fin n → ZMod m₁)} {S₂ : Finset (Fin n → ZMod m₂)}
    (hS₁ : IsRingKakeyaSet m₁ n S₁) (hS₂ : IsRingKakeyaSet m₂ n S₂) :
    IsRingKakeyaSet (m₁ * m₂) n (prodChineseRemainderSet hcop S₁ S₂) := by
  intro d
  obtain ⟨a₁, ha₁⟩ := hS₁ (ringDirectionProdEquiv hm₁ hm₂ hcop d).1
  obtain ⟨a₂, ha₂⟩ := hS₂ (ringDirectionProdEquiv hm₁ hm₂ hcop d).2
  refine ⟨(chineseRemainderVec n hcop).symm (a₁, a₂), fun x hx ↦ ?_⟩
  rw [mem_affineLine_rep_iff_chineseRemainderVec hm₁ hm₂ hcop, RingEquiv.apply_symm_apply] at hx
  exact Finset.mem_coe.mpr ((mem_prodChineseRemainderSet_iff hcop S₁ S₂ x).mpr
    ⟨Finset.mem_coe.mp (ha₁ hx.1), Finset.mem_coe.mp (ha₂ hx.2)⟩)

/-- The Kakeya set conjecture over rings `ZMod N`: for all `ε > 0` and `1 ≤ n`, there exists
`C > 0` such that every Kakeya set `S ⊆ (Fin n → ZMod N)` (`1 ≤ N`) satisfies
`C * N ^ (n - ε) ≤ |S|`. -/
def KakeyaConjectureZMod : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ S : Finset (Fin n → ZMod N), IsRingKakeyaSet N n S →
        C * (N : ℝ) ^ ((n : ℝ) - ε) ≤ (S.card : ℝ)

/-- Definitional unfolding of `KakeyaConjectureZMod`. -/
theorem kakeyaConjectureZMod_def :
    KakeyaConjectureZMod =
      (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
          ∀ S : Finset (Fin n → ZMod N), IsRingKakeyaSet N n S →
            C * (N : ℝ) ^ ((n : ℝ) - ε) ≤ (S.card : ℝ)) := by rfl

/-- Logical equivalence unfolding `KakeyaConjectureZMod`. -/
theorem kakeyaConjectureZMod_iff :
    KakeyaConjectureZMod ↔
      ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
          ∀ S : Finset (Fin n → ZMod N), IsRingKakeyaSet N n S →
            C * (N : ℝ) ^ ((n : ℝ) - ε) ≤ (S.card : ℝ) := by rfl

/-- The Kakeya set conjecture over `ZMod N` restricted to square-free moduli `N`. -/
def SquarefreeKakeyaConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, Squarefree N →
      ∀ S : Finset (Fin n → ZMod N), IsRingKakeyaSet N n S →
        C * (N : ℝ) ^ ((n : ℝ) - ε) ≤ (S.card : ℝ)

/-- Definitional unfolding of `SquarefreeKakeyaConjecture`. -/
theorem squarefreeKakeyaConjecture_def :
    SquarefreeKakeyaConjecture =
      (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, Squarefree N →
          ∀ S : Finset (Fin n → ZMod N), IsRingKakeyaSet N n S →
            C * (N : ℝ) ^ ((n : ℝ) - ε) ≤ (S.card : ℝ)) := by rfl

/-- Logical equivalence unfolding `SquarefreeKakeyaConjecture`. -/
theorem squarefreeKakeyaConjecture_iff :
    SquarefreeKakeyaConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, Squarefree N →
          ∀ S : Finset (Fin n → ZMod N), IsRingKakeyaSet N n S →
            C * (N : ℝ) ^ ((n : ℝ) - ε) ≤ (S.card : ℝ) := by rfl

/-! ### 5. Chosen lines, CRT factors, and the line matrix -/

/-- Chosen basepoint inside `S` witnessing a line in direction `d`. -/
noncomputable def chosenBasepoint {N n : ℕ} (S : Finset (Fin n → ZMod N))
    (hS : IsRingKakeyaSet N n S) (d : RingDirection N n) : Fin n → ZMod N :=
  Classical.choose (hS d)

/-- The affine line through `chosenBasepoint S hS d` in direction `d.rep` is contained in `S`. -/
theorem affineLine_chosenBasepoint_subset {N n : ℕ} (S : Finset (Fin n → ZMod N))
    (hS : IsRingKakeyaSet N n S) (d : RingDirection N n) :
    Kakeya.affineLine (chosenBasepoint S hS d) d.rep ⊆ (S : Set (Fin n → ZMod N)) :=
  Classical.choose_spec (hS d)

/-- Chosen affine line inside `S` in direction `d`, represented as a `Finset`. -/
noncomputable def chosenLine {N n : ℕ} [NeZero N] (S : Finset (Fin n → ZMod N))
    (hS : IsRingKakeyaSet N n S) (d : RingDirection N n) : Finset (Fin n → ZMod N) :=
  Finset.univ.image fun t : ZMod N ↦ chosenBasepoint S hS d + t • d.rep

/-- Membership in `chosenLine S hS d` matches membership in the affine line through
`chosenBasepoint S hS d` in direction `d.rep`. -/
@[simp, grind =]
theorem mem_chosenLine_iff {N n : ℕ} [NeZero N] (S : Finset (Fin n → ZMod N))
    (hS : IsRingKakeyaSet N n S) (d : RingDirection N n) (x : Fin n → ZMod N) :
    x ∈ chosenLine S hS d ↔ x ∈ Kakeya.affineLine (chosenBasepoint S hS d) d.rep := by
  simp [chosenLine, Kakeya.mem_affineLine_iff]

/-- As a set, `chosenLine S hS d` is `Kakeya.affineLine (chosenBasepoint S hS d) d.rep`. -/
theorem chosenLine_eq_affineLine_chosenBasepoint {N n : ℕ} [NeZero N]
    (S : Finset (Fin n → ZMod N)) (hS : IsRingKakeyaSet N n S) (d : RingDirection N n) :
    (chosenLine S hS d : Set (Fin n → ZMod N)) =
      Kakeya.affineLine (chosenBasepoint S hS d) d.rep := by
  ext x
  exact mem_chosenLine_iff S hS d x

/-- There exists a basepoint `a` with
`(chosenLine S hS d : Set _) = Kakeya.affineLine a d.rep`. -/
theorem chosenLine_eq_affineLine {N n : ℕ} [NeZero N] (S : Finset (Fin n → ZMod N))
    (hS : IsRingKakeyaSet N n S) (d : RingDirection N n) :
    ∃ a : Fin n → ZMod N,
      (chosenLine S hS d : Set (Fin n → ZMod N)) = Kakeya.affineLine a d.rep :=
  ⟨chosenBasepoint S hS d, chosenLine_eq_affineLine_chosenBasepoint S hS d⟩

/-- Every chosen line is a subset of `S`. -/
theorem chosenLine_subset {N n : ℕ} [NeZero N] (S : Finset (Fin n → ZMod N))
    (hS : IsRingKakeyaSet N n S) (d : RingDirection N n) :
    chosenLine S hS d ⊆ S := by
  intro x hx
  rw [mem_chosenLine_iff] at hx
  exact Finset.mem_coe.mp (affineLine_chosenBasepoint_subset S hS d hx)

/-- Every chosen line has cardinality at most `N`. -/
theorem card_chosenLine_le {N n : ℕ} [NeZero N] (S : Finset (Fin n → ZMod N))
    (hS : IsRingKakeyaSet N n S) (d : RingDirection N n) :
    (chosenLine S hS d).card ≤ N := by
  calc
    (chosenLine S hS d).card ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_image_le
    _ = N := by rw [Finset.card_univ, ZMod.card]

/-- Left CRT factor line in `Fin n → ZMod m₁` of `chosenLine S hS d` when `N = m₁ * m₂` with
`m₁ ≠ 0`, `m₂ ≠ 0`, `m₁.Coprime m₂`. -/
noncomputable def chosenLineLeft {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (S : Finset (Fin n → ZMod (m₁ * m₂)))
    (hS : IsRingKakeyaSet (m₁ * m₂) n S) (d : RingDirection (m₁ * m₂) n) :
    Finset (Fin n → ZMod m₁) :=
  let _ : NeZero m₁ := ⟨hm₁⟩
  let a₁ := (chineseRemainderVec n hcop (chosenBasepoint S hS d)).1
  let d₁ := (ringDirectionProdEquiv hm₁ hm₂ hcop d).1
  Finset.univ.image fun t : ZMod m₁ ↦ a₁ + t • d₁.rep

/-- Right CRT factor line in `Fin n → ZMod m₂` of `chosenLine S hS d` when `N = m₁ * m₂` with
`m₁ ≠ 0`, `m₂ ≠ 0`, `m₁.Coprime m₂`. -/
noncomputable def chosenLineRight {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (S : Finset (Fin n → ZMod (m₁ * m₂)))
    (hS : IsRingKakeyaSet (m₁ * m₂) n S) (d : RingDirection (m₁ * m₂) n) :
    Finset (Fin n → ZMod m₂) :=
  let _ : NeZero m₂ := ⟨hm₂⟩
  let a₂ := (chineseRemainderVec n hcop (chosenBasepoint S hS d)).2
  let d₂ := (ringDirectionProdEquiv hm₁ hm₂ hcop d).2
  Finset.univ.image fun t : ZMod m₂ ↦ a₂ + t • d₂.rep

/-- Membership characterization for `chosenLineLeft`. -/
@[simp, grind =]
theorem mem_chosenLineLeft_iff {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (S : Finset (Fin n → ZMod (m₁ * m₂)))
    (hS : IsRingKakeyaSet (m₁ * m₂) n S) (d : RingDirection (m₁ * m₂) n)
    (y : Fin n → ZMod m₁) :
    y ∈ chosenLineLeft hm₁ hm₂ hcop S hS d ↔
      y ∈ Kakeya.affineLine (chineseRemainderVec n hcop (chosenBasepoint S hS d)).1
        (ringDirectionProdEquiv hm₁ hm₂ hcop d).1.rep := by
  simp [chosenLineLeft, Kakeya.mem_affineLine_iff]

/-- Membership characterization for `chosenLineRight`. -/
@[simp, grind =]
theorem mem_chosenLineRight_iff {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (S : Finset (Fin n → ZMod (m₁ * m₂)))
    (hS : IsRingKakeyaSet (m₁ * m₂) n S) (d : RingDirection (m₁ * m₂) n)
    (y : Fin n → ZMod m₂) :
    y ∈ chosenLineRight hm₁ hm₂ hcop S hS d ↔
      y ∈ Kakeya.affineLine (chineseRemainderVec n hcop (chosenBasepoint S hS d)).2
        (ringDirectionProdEquiv hm₁ hm₂ hcop d).2.rep := by
  simp [chosenLineRight, Kakeya.mem_affineLine_iff]

/-- `chosenLineLeft` is an affine line in direction
`(ringDirectionProdEquiv hm₁ hm₂ hcop d).1.rep`. -/
theorem chosenLineLeft_eq_affineLine {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (S : Finset (Fin n → ZMod (m₁ * m₂)))
    (hS : IsRingKakeyaSet (m₁ * m₂) n S) (d : RingDirection (m₁ * m₂) n) :
    ∃ a₁ : Fin n → ZMod m₁,
      (chosenLineLeft hm₁ hm₂ hcop S hS d : Set (Fin n → ZMod m₁)) =
        Kakeya.affineLine a₁ (ringDirectionProdEquiv hm₁ hm₂ hcop d).1.rep :=
  ⟨(chineseRemainderVec n hcop (chosenBasepoint S hS d)).1,
    Set.ext (mem_chosenLineLeft_iff hm₁ hm₂ hcop S hS d)⟩

/-- `chosenLineRight` is an affine line in direction
`(ringDirectionProdEquiv hm₁ hm₂ hcop d).2.rep`. -/
theorem chosenLineRight_eq_affineLine {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (S : Finset (Fin n → ZMod (m₁ * m₂)))
    (hS : IsRingKakeyaSet (m₁ * m₂) n S) (d : RingDirection (m₁ * m₂) n) :
    ∃ a₂ : Fin n → ZMod m₂,
      (chosenLineRight hm₁ hm₂ hcop S hS d : Set (Fin n → ZMod m₂)) =
        Kakeya.affineLine a₂ (ringDirectionProdEquiv hm₁ hm₂ hcop d).2.rep :=
  ⟨(chineseRemainderVec n hcop (chosenBasepoint S hS d)).2,
    Set.ext (mem_chosenLineRight_iff hm₁ hm₂ hcop S hS d)⟩

/-- Membership in `chosenLine S hS d` factors via `chineseRemainderVec` into membership in
`chosenLineLeft` and `chosenLineRight`. -/
theorem chosenLine_mem_iff_chineseRemainder {m₁ m₂ n : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hcop : m₁.Coprime m₂) (S : Finset (Fin n → ZMod (m₁ * m₂)))
    (hS : IsRingKakeyaSet (m₁ * m₂) n S) (d : RingDirection (m₁ * m₂) n)
    (x : Fin n → ZMod (m₁ * m₂)) :
    x ∈ @chosenLine (m₁ * m₂) n ⟨mul_ne_zero hm₁ hm₂⟩ S hS d ↔
      (chineseRemainderVec n hcop x).1 ∈ chosenLineLeft hm₁ hm₂ hcop S hS d ∧
        (chineseRemainderVec n hcop x).2 ∈ chosenLineRight hm₁ hm₂ hcop S hS d := by
  let _ : NeZero (m₁ * m₂) := ⟨mul_ne_zero hm₁ hm₂⟩
  rw [mem_chosenLine_iff, mem_affineLine_rep_iff_chineseRemainderVec hm₁ hm₂ hcop,
    ← mem_chosenLineLeft_iff hm₁ hm₂ hcop S hS d, ← mem_chosenLineRight_iff hm₁ hm₂ hcop S hS d]

/-- The `{0, 1}` indicator of `chosenLine S hS d` factors as the product of indicators of
`chosenLineLeft` and `chosenLineRight` under `chineseRemainderVec`. -/
theorem chosenLine_indicator_chineseRemainder (F : Type*) [Semiring F] {m₁ m₂ n : ℕ}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hcop : m₁.Coprime m₂)
    (S : Finset (Fin n → ZMod (m₁ * m₂))) (hS : IsRingKakeyaSet (m₁ * m₂) n S)
    (d : RingDirection (m₁ * m₂) n) (x : Fin n → ZMod (m₁ * m₂)) :
    (if x ∈ @chosenLine (m₁ * m₂) n ⟨mul_ne_zero hm₁ hm₂⟩ S hS d then (1 : F) else 0) =
      (if (chineseRemainderVec n hcop x).1 ∈ chosenLineLeft hm₁ hm₂ hcop S hS d
        then (1 : F) else 0) *
      (if (chineseRemainderVec n hcop x).2 ∈ chosenLineRight hm₁ hm₂ hcop S hS d
        then (1 : F) else 0) := by
  simp only [chosenLine_mem_iff_chineseRemainder hm₁ hm₂ hcop S hS d x]
  by_cases h₁ : (chineseRemainderVec n hcop x).1 ∈ chosenLineLeft hm₁ hm₂ hcop S hS d
  · by_cases h₂ : (chineseRemainderVec n hcop x).2 ∈ chosenLineRight hm₁ hm₂ hcop S hS d
    · simp only [h₁, h₂, and_self, ite_true, mul_one]
    · simp only [h₁, h₂, and_false, ite_true, ite_false, mul_zero]
  · simp only [h₁, false_and, ite_false, zero_mul]

/-- The line matrix `M_S` over a semiring `F`: its row indexed by `d : RingDirection N n` is the
indicator vector of `chosenLine S hS d`. -/
noncomputable def lineMatrix (F : Type*) [Semiring F] {N n : ℕ} [NeZero N]
    (S : Finset (Fin n → ZMod N)) (hS : IsRingKakeyaSet N n S) :
    Matrix (RingDirection N n) (Fin n → ZMod N) F :=
  Matrix.of fun d x ↦ if x ∈ chosenLine S hS d then (1 : F) else 0

/-- Definitional unfolding of `lineMatrix`. -/
theorem lineMatrix_def (F : Type*) [Semiring F] {N n : ℕ} [NeZero N]
    (S : Finset (Fin n → ZMod N)) (hS : IsRingKakeyaSet N n S) :
    lineMatrix F S hS = Matrix.of fun d x ↦ if x ∈ chosenLine S hS d then (1 : F) else 0 := by
  rfl

/-- Entry formula for `lineMatrix`. -/
@[simp, grind =]
theorem lineMatrix_apply (F : Type*) [Semiring F] {N n : ℕ} [NeZero N]
    (S : Finset (Fin n → ZMod N)) (hS : IsRingKakeyaSet N n S)
    (d : RingDirection N n) (x : Fin n → ZMod N) :
    lineMatrix F S hS d x = if x ∈ chosenLine S hS d then 1 else 0 := by rfl

/-! ### 6. Rank-size relation -/

/-- The union of any family `L` of lines covering every projective direction is a ring Kakeya
set. -/
theorem isRingKakeyaSet_biUnion_lines {N n : ℕ} [NeZero N]
    (L : RingDirection N n → Finset (Fin n → ZMod N))
    (hL : ∀ d, ∃ a, (L d : Set (Fin n → ZMod N)) = Kakeya.affineLine a d.rep) :
    IsRingKakeyaSet N n (Finset.univ.biUnion L) := by
  intro d
  obtain ⟨a, ha⟩ := hL d
  refine ⟨a, ?_⟩
  rw [← ha]
  exact Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem L (Finset.mem_univ d))

private lemma card_line_le_of_eq_affineLine {N n : ℕ} [NeZero N]
    {L : Finset (Fin n → ZMod N)} {d : RingDirection N n}
    (hL : ∃ a, (L : Set (Fin n → ZMod N)) = Kakeya.affineLine a d.rep) :
    L.card ≤ N := by
  obtain ⟨a, ha⟩ := hL
  have hsub : L ⊆ Finset.univ.image (fun t : ZMod N ↦ a + t • d.rep) := by
    intro x hx
    have hx' : x ∈ Kakeya.affineLine a d.rep := ha ▸ Finset.mem_coe.mpr hx
    obtain ⟨t, rfl⟩ := (Kakeya.mem_affineLine_iff a d.rep x).mp hx'
    exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
  calc
    L.card ≤ (Finset.univ.image (fun t : ZMod N ↦ a + t • d.rep)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_image_le
    _ = N := by rw [Finset.card_univ, ZMod.card]

private lemma exists_greedy_lines {N n : ℕ} [NeZero N]
    (L : RingDirection N n → Finset (Fin n → ZMod N))
    (hL : ∀ d, ∃ a, (L d : Set (Fin n → ZMod N)) = Kakeya.affineLine a d.rep)
    {r : ℕ} (hlt : N * r < (Finset.univ.biUnion L).card) :
    ∀ k : ℕ, k ≤ r + 1 →
      ∃ seq : Fin k → RingDirection N n,
        ∀ j : Fin k, ∃ x ∈ L (seq j),
          ∀ i : Fin k, i < j → x ∉ L (seq i) := by
  intro k hk
  induction k with
  | zero => exact ⟨Fin.elim0, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨seq, hseq⟩ := ih (Nat.le_of_succ_le hk)
    let U : Finset (Fin n → ZMod N) := Finset.univ.biUnion fun i : Fin k ↦ L (seq i)
    have hU_card : U.card ≤ k * N := by
      calc
        U.card ≤ ∑ i : Fin k, (L (seq i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, N :=
            Finset.sum_le_sum fun i _ ↦ card_line_le_of_eq_affineLine (hL (seq i))
        _ = k * N := by simp
    have hU_lt : U.card < (Finset.univ.biUnion L).card := by
      have hkn : k * N ≤ N * r := by
        rw [mul_comm k N]
        exact Nat.mul_le_mul_left N (Nat.lt_succ_iff.mp hk)
      exact lt_of_le_of_lt (hU_card.trans hkn) hlt
    have hnot_sub : ¬ Finset.univ.biUnion L ⊆ U := fun hsub ↦
      Nat.not_lt_of_ge (Finset.card_le_card hsub) hU_lt
    obtain ⟨xnew, hxnew_in, hxnew_not⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨dnew, -, hxnew_L⟩ := Finset.mem_biUnion.mp hxnew_in
    refine ⟨Fin.snoc seq dnew, fun j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · refine ⟨xnew, ?_, fun i hi ↦ ?_⟩
      · simpa using hxnew_L
      · obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
        have hiU : L (seq i₀) ⊆ U :=
          Finset.subset_biUnion_of_mem (fun m : Fin k ↦ L (seq m)) (Finset.mem_univ i₀)
        simpa using fun hmem ↦ hxnew_not (hiU hmem)
    · obtain ⟨x, hxL, hxnot⟩ := hseq j₀
      refine ⟨x, ?_, fun i hi ↦ ?_⟩
      · simpa using hxL
      · have hin : i.1 < k := lt_trans hi j₀.2
        have hi_eq : i = Fin.castSucc ⟨i.1, hin⟩ := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc]
        exact hxnot ⟨i.1, hin⟩ hi

/-- General rank-size relation (`lem:rankSizeLine` upper bound on `|S'|`): for any family of lines
`L d` (`d : RingDirection N n`), the cardinality of their union is at most `N` times the rank of
the incidence matrix `Matrix.of fun d x ↦ if x ∈ L d then (1 : F) else 0` over any field `F`. -/
theorem card_biUnion_lines_le_mul_rank {F : Type*} [Field F] {N n : ℕ} [NeZero N]
    (L : RingDirection N n → Finset (Fin n → ZMod N))
    (hL : ∀ d, ∃ a, (L d : Set (Fin n → ZMod N)) = Kakeya.affineLine a d.rep) :
    (Finset.univ.biUnion L).card ≤
      N * (Matrix.of fun d x ↦ if x ∈ L d then (1 : F) else 0).rank := by
  classical
  let M : Matrix (RingDirection N n) (Fin n → ZMod N) F :=
    Matrix.of fun d x ↦ if x ∈ L d then (1 : F) else 0
  by_contra! hlt
  obtain ⟨seq, hseq⟩ := exists_greedy_lines L hL hlt (M.rank + 1) le_rfl
  choose pts hpts_in hpts_not using hseq
  have hli : LinearIndependent F (fun j : Fin (M.rank + 1) ↦ M.row (seq j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdown : ∀ m : ℕ, ∀ j : Fin (M.rank + 1), M.rank - j.1 = m → c j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro j hj
        have hcol := congrFun hc (pts j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.row_apply] at hcol
        have hterms : ∀ i : Fin (M.rank + 1),
            c i * M (seq i) (pts j) = if i = j then c j else 0 := by
          intro i
          rcases lt_trichotomy i j with hij | hij | hji
          · have hnot : pts j ∉ L (seq i) := hpts_not j i hij
            simp [M, hnot, hij.ne]
          · subst hij
            simp [M, hpts_in i]
          · have hm_lt : M.rank - i.1 < m := by omega
            have hci0 : c i = 0 := ih (M.rank - i.1) hm_lt i rfl
            simp [hci0, hji.ne']
        simp_rw [hterms, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hcol
        exact hcol
    exact fun j ↦ hdown (M.rank - j.1) j rfl
  have hsub : Submodule.span F (Set.range (fun j : Fin (M.rank + 1) ↦ M.row (seq j))) ≤
      Submodule.span F (Set.range M.row) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨seq j, rfl⟩
  have hle : M.rank + 1 ≤ M.rank := by
    calc
      M.rank + 1 = Fintype.card (Fin (M.rank + 1)) := (Fintype.card_fin _).symm
      _ = Module.finrank F
            (Submodule.span F (Set.range (fun j : Fin (M.rank + 1) ↦ M.row (seq j)))) :=
          (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank F (Submodule.span F (Set.range M.row)) := Submodule.finrank_mono hsub
      _ = M.rank := (Matrix.rank_eq_finrank_span_row M).symm
  omega

/-- Lower bound of the rank-size relation: `rank_F(M_S) ≤ |S|`. -/
theorem card_ge_rank_lineMatrix {F : Type*} [Field F] {N n : ℕ} [NeZero N]
    (S : Finset (Fin n → ZMod N)) (hS : IsRingKakeyaSet N n S) :
    (lineMatrix F S hS).rank ≤ S.card := by
  have hsup : Function.support (Matrix.row (lineMatrix F S hS).transpose) ⊆
      (S : Set (Fin n → ZMod N)) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxS
    apply hx
    ext d
    have hnot : x ∉ chosenLine S hS d := fun hxd ↦ hxS (chosenLine_subset S hS d hxd)
    simp [Matrix.row_apply, lineMatrix_apply, hnot]
  calc
    (lineMatrix F S hS).rank = (lineMatrix F S hS).transpose.rank :=
      (Matrix.rank_transpose _).symm
    _ ≤ S.card := Matrix.rank_le_card_of_support_subset _ S hsup

/-- The union `S'` of all chosen lines forming the rows of `lineMatrix`, i.e., the set of
nonzero columns of `lineMatrix`. -/
noncomputable def nonzeroLineCols {N n : ℕ} [NeZero N] (S : Finset (Fin n → ZMod N))
    (hS : IsRingKakeyaSet N n S) : Finset (Fin n → ZMod N) :=
  Finset.univ.biUnion (chosenLine S hS)

/-- Definitional unfolding of `nonzeroLineCols`. -/
theorem nonzeroLineCols_def {N n : ℕ} [NeZero N] (S : Finset (Fin n → ZMod N))
    (hS : IsRingKakeyaSet N n S) :
    nonzeroLineCols S hS = Finset.univ.biUnion (chosenLine S hS) := by rfl

/-- Membership characterization for `nonzeroLineCols`. -/
@[simp, grind =]
theorem mem_nonzeroLineCols_iff {N n : ℕ} [NeZero N] (S : Finset (Fin n → ZMod N))
    (hS : IsRingKakeyaSet N n S) (x : Fin n → ZMod N) :
    x ∈ nonzeroLineCols S hS ↔ ∃ d : RingDirection N n, x ∈ chosenLine S hS d := by
  simp [nonzeroLineCols]

/-- `nonzeroLineCols S hS` is itself a ring Kakeya set. -/
theorem isRingKakeyaSet_nonzeroCols {N n : ℕ} [NeZero N] (S : Finset (Fin n → ZMod N))
    (hS : IsRingKakeyaSet N n S) :
    IsRingKakeyaSet N n (nonzeroLineCols S hS) :=
  isRingKakeyaSet_biUnion_lines (chosenLine S hS) (chosenLine_eq_affineLine S hS)

/-- `nonzeroLineCols S hS` is a subset of `S`. -/
theorem nonzeroLineCols_subset {N n : ℕ} [NeZero N] (S : Finset (Fin n → ZMod N))
    (hS : IsRingKakeyaSet N n S) :
    nonzeroLineCols S hS ⊆ S := by
  intro x hx
  rw [mem_nonzeroLineCols_iff] at hx
  obtain ⟨d, hd⟩ := hx
  exact chosenLine_subset S hS d hd

/-- Cardinality of `nonzeroLineCols S hS` is at most `N * (lineMatrix F S hS).rank`. -/
theorem card_nonzeroCols_le_mul_rank {F : Type*} [Field F] {N n : ℕ} [NeZero N]
    (S : Finset (Fin n → ZMod N)) (hS : IsRingKakeyaSet N n S) :
    (nonzeroLineCols S hS).card ≤ N * (lineMatrix F S hS).rank := by
  rw [nonzeroLineCols_def, lineMatrix_def]
  exact card_biUnion_lines_le_mul_rank (chosenLine S hS) (chosenLine_eq_affineLine S hS)

/-- Second inequality of the rank-size relation: `|S'| / N ≤ rank_F(M_S)`. -/
theorem div_le_rank_lineMatrix {F : Type*} [Field F] {N n : ℕ} [NeZero N] (hN : 1 ≤ N)
    (S : Finset (Fin n → ZMod N)) (hS : IsRingKakeyaSet N n S) :
    ((nonzeroLineCols S hS).card : ℝ) / (N : ℝ) ≤ ((lineMatrix F S hS).rank : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN_pos, mul_comm]
  exact_mod_cast card_nonzeroCols_le_mul_rank (F := F) S hS

/-! ### 7. Product Kakeya amplification (`lem:productkakeya`) -/

/-- Canonical equivalence identifying `Fin t → (Fin n → R)` with `Fin (t * n) → R`. -/
def prodFunEquiv (t n : ℕ) (R : Type*) : (Fin t → (Fin n → R)) ≃ (Fin (t * n) → R) where
  toFun f k := f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun g j i := g (finProdFinEquiv (j, i))
  left_inv f := by ext j i; simp
  right_inv g := by
    ext k
    change g (finProdFinEquiv (finProdFinEquiv.symm k)) = g k
    rw [finProdFinEquiv.apply_symm_apply]

/-- Forward application of `prodFunEquiv`. -/
@[simp]
theorem prodFunEquiv_apply (t n : ℕ) (R : Type*) (f : Fin t → (Fin n → R)) (k : Fin (t * n)) :
    prodFunEquiv t n R f k = f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Inverse application of `prodFunEquiv`. -/
@[simp]
theorem prodFunEquiv_symm_apply (t n : ℕ) (R : Type*) (g : Fin (t * n) → R)
    (j : Fin t) (i : Fin n) :
    (prodFunEquiv t n R).symm g j i = g (finProdFinEquiv (j, i)) := by rfl

/-- The `t`-fold Cartesian power `S^t ⊆ (Fin (t * n) → ZMod N)` of a finite subset
`S ⊆ (Fin n → ZMod N)`. -/
def powSet {N n t : ℕ} (S : Finset (Fin n → ZMod N)) : Finset (Fin (t * n) → ZMod N) :=
  (Fintype.piFinset fun _ : Fin t ↦ S).map (prodFunEquiv t n (ZMod N)).toEmbedding

/-- Definitional unfolding of `powSet`. -/
theorem powSet_def {N n t : ℕ} (S : Finset (Fin n → ZMod N)) :
    powSet (t := t) S =
      (Fintype.piFinset fun _ : Fin t ↦ S).map (prodFunEquiv t n (ZMod N)).toEmbedding := by rfl

/-- Membership characterization for `powSet`. -/
@[simp, grind =]
theorem mem_powSet_iff {N n t : ℕ} (S : Finset (Fin n → ZMod N))
    (x : Fin (t * n) → ZMod N) :
    x ∈ powSet (t := t) S ↔ ∀ j : Fin t, (fun i : Fin n ↦ x (finProdFinEquiv (j, i))) ∈ S := by
  rw [powSet_def, Finset.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩ j
    rw [Fintype.mem_piFinset] at hf
    simpa [prodFunEquiv_apply] using hf j
  · intro hx
    refine ⟨(prodFunEquiv t n (ZMod N)).symm x, Fintype.mem_piFinset.mpr hx, ?_⟩
    exact (prodFunEquiv t n (ZMod N)).apply_symm_apply x

/-- Cardinality of `powSet (t := t) S` is `S.card ^ t`. -/
theorem card_powSet {N n t : ℕ} (S : Finset (Fin n → ZMod N)) :
    (powSet (t := t) S).card = S.card ^ t := by
  rw [powSet_def, Finset.card_map, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- For square-free `N`, the `t`-fold Cartesian power `powSet (t := t) S` of any ring Kakeya set
`S ⊆ (Fin n → ZMod N)` is a ring Kakeya set in `(Fin (t * n) → ZMod N)`. -/
theorem isRingKakeyaSet_powSet {N n t : ℕ} (hN : Squarefree N) (hn : 1 ≤ n)
    {S : Finset (Fin n → ZMod N)} (hS : IsRingKakeyaSet N n S) :
    IsRingKakeyaSet N (t * n) (powSet (t := t) S) := by
  classical
  let _ : NeZero N := ⟨hN.ne_zero⟩
  intro d
  let b : Fin (t * n) → ZMod N := d.rep
  let bBlock : Fin t → Fin n → ZMod N := fun j i ↦ b (finProdFinEquiv (j, i))
  let e₀ : Fin n → ZMod N := Pi.single ⟨0, hn⟩ 1
  let cBlock : Fin t → Fin n → ZMod N := fun j ↦
    ∑ p ∈ N.primeFactors.attach,
      crtIdempotent hN p.1 p.2 •
        (if (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) (bBlock j i)) = 0
         then e₀ else bBlock j)
  have hcast_cBlock : ∀ (j : Fin t) (q : ℕ) (hq : q ∈ N.primeFactors),
      (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q) (cBlock j i)) =
        if (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q) (bBlock j i)) = 0
        then (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q) (e₀ i))
        else (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q) (bBlock j i)) := by
    intro j q hq
    ext i
    simp only [cBlock, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [castHom_sum_crtIdempotent_mul hN _ hq]
    dsimp only
    split_ifs <;> rfl
  have hcBlock : ∀ j : Fin t, isRingDirectionVec N n (cBlock j) := by
    intro j q hq
    rw [hcast_cBlock j q hq]
    split_ifs with hbz
    · let _ : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      refine Function.ne_iff.mpr ⟨⟨0, hn⟩, ?_⟩
      dsimp only [e₀]
      rw [Pi.single_eq_same, map_one]
      exact one_ne_zero
    · exact hbz
  choose aBlock haBlock using fun j : Fin t ↦ hS (RingDirection.mk (cBlock j) (hcBlock j))
  refine ⟨prodFunEquiv t n (ZMod N) aBlock, fun x hx ↦ ?_⟩
  obtain ⟨s, rfl⟩ := (Kakeya.mem_affineLine_iff _ _ x).mp hx
  refine Finset.mem_coe.mpr ((mem_powSet_iff S _).mpr fun j ↦ ?_)
  let sj : ZMod N :=
    ∑ p ∈ N.primeFactors.attach, crtIdempotent hN p.1 p.2 *
      (if (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) (bBlock j i)) = 0
       then 0 else s)
  have hcast_sj : ∀ (q : ℕ) (hq : q ∈ N.primeFactors),
      ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q) sj =
        if (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q) (bBlock j i)) = 0
        then 0 else ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q) s := by
    intro q hq
    rw [castHom_sum_crtIdempotent_mul hN _ hq]
    dsimp only
    split_ifs
    · exact map_zero _
    · rfl
  have hsmul_eq : sj • cBlock j = s • bBlock j := by
    ext i
    rw [zmod_eq_iff_forall_primeFactors hN]
    intro q hq
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [map_mul, map_mul, hcast_sj q hq, congrFun (hcast_cBlock j q hq) i]
    split_ifs with hbz
    · have hbi : ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q) (bBlock j i) = 0 :=
        congrFun hbz i
      rw [zero_mul, hbi, mul_zero]
    · rfl
  have hmem_line :
      (fun i : Fin n ↦
          (prodFunEquiv t n (ZMod N) aBlock + s • b) (finProdFinEquiv (j, i))) ∈
        Kakeya.affineLine (aBlock j) (RingDirection.mk (cBlock j) (hcBlock j)).rep := by
    rw [RingDirection.affineLine_rep_mk, Kakeya.mem_affineLine_iff]
    refine ⟨sj, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, prodFunEquiv_apply,
      finProdFinEquiv.symm_apply_apply]
    have hsi := congrFun hsmul_eq i
    simp only [Pi.smul_apply, smul_eq_mul] at hsi
    rw [hsi]
  exact Finset.mem_coe.mp (haBlock j hmem_line)

end

end Papers.arxiv_2011_11225
