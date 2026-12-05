module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Ma, Jinquan Luo, "MDS Symbol-Pair
   Codes from Repeated-Root Cyclic Codes", arXiv:2012.05050 (v1),
   https://arxiv.org/abs/2012.05050. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05050.DistanceTen
public import Papers.arxiv_2012_05050.DistanceTwelve

/-!
# Section 3 Remark 1 and Example 1 (`p = 7`, Length `21`)

This module formalizes Remark 1 and Example 1 (parts (1) and (2)) from Section 3 of Junru Ma and
Jinquan Luo, *MDS Symbol-Pair Codes from Repeated-Root Cyclic Codes* (`arXiv:2012.05050v1`),
proved under standard Lean axioms:

* **Remark 1** (`remark1_amds3p10p`): replacing `(X - ω)^2` by `(X - ω)^3` in `genPolyMDS3p10 ω`
  yields the repeated-root cyclic `[3p, 3p - 9, 5]_p` code `codeAMDS3p10 p ω` with minimum
  symbol-pair distance `10`, which is an AMDS `(3p, 10)_p` symbol-pair code.
* **Example 1(1)** (`example1_1_code`): over `ZMod 7` with `ω = 2`, the length-`21` repeated-root
  cyclic `[21, 13, 5]_7` code `codeMDS3p10 7 2` is an MDS `(21, 10)_7` symbol-pair code.
* **Example 1(2)** (`example1_2_code`): over `ZMod 7` with `ω = 2`, the length-`21` repeated-root
  cyclic `[21, 11, 6]_7` code `codeMDS3p12 7 2` is an MDS `(21, 12)_7` symbol-pair code.

## Main declarations

* `Papers.«arxiv-2012.05050».genPolyAMDS3p10`, `Papers.«arxiv-2012.05050».codeAMDS3p10`,
  `Papers.«arxiv-2012.05050».finrank_codeAMDS3p10`,
  `Papers.«arxiv-2012.05050».hammingMinDist_codeAMDS3p10`,
  `Papers.«arxiv-2012.05050».eight_le_symbolPairMinDist_codeAMDS3p10`,
  `Papers.«arxiv-2012.05050».symbolPairMinDist_codeAMDS3p10`,
  `Papers.«arxiv-2012.05050».isAMDSSymbolPairCode_codeAMDS3p10`,
  `Papers.«arxiv-2012.05050».remark1_amds3p10p`.
* `Papers.«arxiv-2012.05050».example1_1_code`,
  `Papers.«arxiv-2012.05050».isCyclicCode_example1_1_code`,
  `Papers.«arxiv-2012.05050».isRepeatedRootConstacyclicCode_example1_1_code`,
  `Papers.«arxiv-2012.05050».finrank_example1_1_code`,
  `Papers.«arxiv-2012.05050».hammingMinDist_example1_1_code`,
  `Papers.«arxiv-2012.05050».symbolPairMinDist_example1_1_code`,
  `Papers.«arxiv-2012.05050».isMDSSymbolPairCode_example1_1_code`.
* `Papers.«arxiv-2012.05050».example1_2_code`,
  `Papers.«arxiv-2012.05050».isCyclicCode_example1_2_code`,
  `Papers.«arxiv-2012.05050».isRepeatedRootConstacyclicCode_example1_2_code`,
  `Papers.«arxiv-2012.05050».finrank_example1_2_code`,
  `Papers.«arxiv-2012.05050».hammingMinDist_example1_2_code`,
  `Papers.«arxiv-2012.05050».symbolPairMinDist_example1_2_code`,
  `Papers.«arxiv-2012.05050».isMDSSymbolPairCode_example1_2_code`.

## Source correspondence

* Section 3, Remark 1 (`main.tex`, lines 895–906):
  `genPolyAMDS3p10`, `codeAMDS3p10`, `remark1_amds3p10p`.
* Section 3, Example 1(1) (`main.tex`, lines 913–918):
  `example1_1_code` and its parameter and MDS theorems.
* Section 3, Example 1(2) (`main.tex`, lines 920–925):
  `example1_2_code` and its parameter and MDS theorems.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2012_05050

/-! ### Section 3: Remark 1 — AMDS `(3p, 10)_p` symbol-pair code `codeAMDS3p10` -/

section Remark1AMDS3p10

/-- The degree-`9` generator polynomial
`g(X) = (X - 1)^4 (X - ω)^3 (X - ω^2)^2` for the length-`3p` AMDS `(3p, 10)_p` symbol-pair code. -/
noncomputable def genPolyAMDS3p10 {F : Type*} [Field F] (ω : F) : F[X] :=
  (X - 1) ^ 4 * (X - C ω) ^ 3 * (X - C (ω ^ 2)) ^ 2

/-- Definitional expansion of `genPolyAMDS3p10`. -/
theorem genPolyAMDS3p10_def {F : Type*} [Field F] (ω : F) :
    genPolyAMDS3p10 ω = (X - 1) ^ 4 * (X - C ω) ^ 3 * (X - C (ω ^ 2)) ^ 2 := by rfl

/-- `genPolyAMDS3p10 ω` is monic. -/
theorem monic_genPolyAMDS3p10 {F : Type*} [Field F] (ω : F) :
    (genPolyAMDS3p10 ω).Monic := by
  have hm1 : (X - 1 : F[X]).Monic := by simpa only [C_1] using monic_X_sub_C (1 : F)
  rw [genPolyAMDS3p10_def]
  exact ((hm1.pow 4).mul ((monic_X_sub_C ω).pow 3)).mul ((monic_X_sub_C (ω ^ 2)).pow 2)

/-- The degree of `genPolyAMDS3p10 ω` is `9`. -/
@[simp] theorem natDegree_genPolyAMDS3p10 {F : Type*} [Field F] (ω : F) :
    (genPolyAMDS3p10 ω).natDegree = 9 := by
  have hm1 : (X - 1 : F[X]).Monic := by simpa only [C_1] using monic_X_sub_C (1 : F)
  have hmω : (X - C ω).Monic := monic_X_sub_C ω
  have hmω2 : (X - C (ω ^ 2)).Monic := monic_X_sub_C (ω ^ 2)
  have hd1 : (X - 1 : F[X]).natDegree = 1 := by simpa only [C_1] using natDegree_X_sub_C (1 : F)
  rw [genPolyAMDS3p10_def, ((hm1.pow 4).mul (hmω.pow 3)).natDegree_mul (hmω2.pow 2),
    (hm1.pow 4).natDegree_mul (hmω.pow 3), hm1.natDegree_pow, hmω.natDegree_pow,
    hmω2.natDegree_pow, hd1, natDegree_X_sub_C, natDegree_X_sub_C]

/-- `genPolyMDS3p10 ω` divides `genPolyAMDS3p10 ω`. -/
theorem genPolyMDS3p10_dvd_genPolyAMDS3p10 {F : Type*} [Field F] (ω : F) :
    genPolyMDS3p10 ω ∣ genPolyAMDS3p10 ω :=
  ⟨X - C ω, by rw [genPolyAMDS3p10_def, genPolyMDS3p10_def]; ring⟩

/-- When `ω ^ 2 + ω + 1 = 0`, `genPolyAMDS3p10 ω` divides `(X ^ 3 - 1) ^ 4`. -/
theorem genPolyAMDS3p10_dvd_X_cubed_sub_one_pow_four {F : Type*} [Field F] {ω : F}
    (hω_cyc : ω ^ 2 + ω + 1 = 0) : genPolyAMDS3p10 ω ∣ (X ^ 3 - 1) ^ 4 := by
  refine ⟨(X - C ω) * (X - C (ω ^ 2)) ^ 2, ?_⟩
  rw [X_cubed_sub_one_eq_mul_linear hω_cyc, genPolyAMDS3p10_def]; ring

/-- In prime characteristic `p ≥ 4`, when `ω ^ 2 + ω + 1 = 0`, `genPolyAMDS3p10 ω` divides
`X ^ (3 * p) - 1`. -/
theorem genPolyAMDS3p10_dvd_X_pow_three_mul_sub_one {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] (hp : 4 ≤ p) {ω : F} (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    genPolyAMDS3p10 ω ∣ X ^ (3 * p) - 1 := by
  have hpow : (X ^ 3 - 1 : F[X]) ^ p = X ^ (3 * p) - 1 := by
    rw [sub_pow_char, one_pow, ← pow_mul]
  rw [← hpow]
  exact (genPolyAMDS3p10_dvd_X_cubed_sub_one_pow_four hω_cyc).trans (pow_dvd_pow (X ^ 3 - 1) hp)

/-- The repeated-root cyclic code of length `3p` generated by `genPolyAMDS3p10 ω`. -/
noncomputable def codeAMDS3p10 (p : ℕ) {F : Type*} [Field F] (ω : F) :
    TauCeti.LinearCode F (Fin (3 * p)) :=
  TauCeti.cyclicCodeOfGenPoly (3 * p) (genPolyAMDS3p10 ω)

/-- Definitional expansion of `codeAMDS3p10`. -/
theorem codeAMDS3p10_def (p : ℕ) {F : Type*} [Field F] (ω : F) :
    codeAMDS3p10 p ω = TauCeti.cyclicCodeOfGenPoly (3 * p) (genPolyAMDS3p10 ω) := by rfl

/-- `codeAMDS3p10 p ω` is a subcode of `codeMDS3p10 p ω`. -/
theorem codeAMDS3p10_le_codeMDS3p10 (p : ℕ) {F : Type*} [Field F] (ω : F) :
    codeAMDS3p10 p ω ≤ codeMDS3p10 p ω := fun _ hc ↦ by
  rw [codeAMDS3p10_def] at hc
  rw [codeMDS3p10_def]
  exact TauCeti.mem_cyclicCodeOfGenPoly.mpr
    ((genPolyMDS3p10_dvd_genPolyAMDS3p10 ω).trans (TauCeti.mem_cyclicCodeOfGenPoly.mp hc))

/-- `codeAMDS3p10 p ω` is a cyclic code for `4 ≤ p` and `ω ^ 2 + ω + 1 = 0`. -/
theorem isCyclicCode_codeAMDS3p10 {F : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    (hp : 4 ≤ p) {ω : F} (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    TauCeti.IsCyclicCode (codeAMDS3p10 p ω) := by
  have : NeZero (3 * p) := ⟨by omega⟩
  rw [codeAMDS3p10_def]
  exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly
    (genPolyAMDS3p10_dvd_X_pow_three_mul_sub_one hp hω_cyc)

/-- `codeAMDS3p10 p ω` is a repeated-root cyclic code of length `3p` in characteristic `p`. -/
theorem isRepeatedRootConstacyclicCode_codeAMDS3p10 {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] (hp : 4 ≤ p) {ω : F} (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    IsRepeatedRootConstacyclicCode p 1 (codeAMDS3p10 p ω) := by
  rw [isRepeatedRootConstacyclicCode_iff, TauCeti.isConstacyclicCode_one_iff_isCyclicCode]
  exact ⟨isCyclicCode_codeAMDS3p10 hp hω_cyc, dvd_mul_left p 3⟩

/-- For `4 ≤ p` and `ω ^ 2 + ω + 1 = 0`, `dim_F(codeAMDS3p10 p ω) = 3 * p - 9`. -/
theorem finrank_codeAMDS3p10 {F : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    (hp : 4 ≤ p) {ω : F} (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    Module.finrank F (codeAMDS3p10 p ω) = 3 * p - 9 := by
  have : NeZero (3 * p) := ⟨by omega⟩
  rw [codeAMDS3p10_def,
    TauCeti.finrank_cyclicCodeOfGenPoly (genPolyAMDS3p10_dvd_X_pow_three_mul_sub_one hp hω_cyc),
    natDegree_genPolyAMDS3p10]

/-- The minimum Hamming distance of `codeAMDS3p10 p ω` (`4 < p`, `ω ^ 2 + ω + 1 = 0`) is `5`. -/
theorem hammingMinDist_codeAMDS3p10 {F : Type*} [Field F] [DecidableEq F] {p : ℕ}
    [CharP F p] [Fact p.Prime] (hp : 4 < p) {ω : F} (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    (codeAMDS3p10 p ω : Set (Fin (3 * p) → F)).hammingMinDist = 5 := by
  let c₀ := TauCeti.polyToCodeword (3 * p) ((X ^ 3 - 1 : F[X]) ^ 4)
  have hc₀_norm : hammingNorm c₀ = 5 :=
    (hammingNorm_and_symbolPairWeight_polyToCodeword_X_cubed_sub_one_pow_four (F := F) hp).1
  have hc₀_mem : c₀ ∈ codeAMDS3p10 p ω := by
    rw [codeAMDS3p10_def]
    exact TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
      (degree_X_cubed_sub_one_pow_four_lt hp)
      (genPolyAMDS3p10_dvd_X_cubed_sub_one_pow_four hω_cyc)
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [h0, hammingNorm_zero] at hc₀_norm; omega
  have hnt : (codeAMDS3p10 p ω : Set (Fin (3 * p) → F)).Nontrivial :=
    ⟨c₀, hc₀_mem, 0, (codeAMDS3p10 p ω).zero_mem, hc₀_ne⟩
  refine le_antisymm ?_ ?_
  · calc
      (codeAMDS3p10 p ω : Set (Fin (3 * p) → F)).hammingMinDist ≤ hammingDist c₀ 0 :=
        Set.hammingMinDist_le hc₀_mem (codeAMDS3p10 p ω).zero_mem hc₀_ne
      _ = 5 := by rw [hammingDist_zero_right, hc₀_norm]
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
    have hsub : hammingNorm (x - y) = hammingDist x y := by
      simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]
    rw [← hdist, ← hsub]
    exact five_le_hammingNorm_of_mem_codeMDS3p10 hp hω_cyc
      (codeAMDS3p10_le_codeMDS3p10 p ω ((codeAMDS3p10 p ω).sub_mem hx hy))
      (sub_ne_zero.mpr hxy)

/-- Lemma 5 gives `8 ≤ symbolPairMinDist (codeAMDS3p10 p ω)` for `4 < p` and
`ω ^ 2 + ω + 1 = 0`. -/
theorem eight_le_symbolPairMinDist_codeAMDS3p10 {F : Type*} [Field F] [DecidableEq F] {p : ℕ}
    [CharP F p] [hp : Fact p.Prime] (hp4 : 4 < p) {ω : F} (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    8 ≤ symbolPairMinDist (codeAMDS3p10 p ω : Set (Fin (3 * p) → F)) := by
  have hcop : Nat.Coprime 3 p :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr fun hdvd ↦ by
      have heq := (Nat.Prime.dvd_iff_eq hp.out (by decide)).mp hdvd
      omega
  have hg : genPolyAMDS3p10 ω ∣ X ^ (3 * p ^ 1) - 1 := by
    rw [pow_one]
    exact genPolyAMDS3p10_dvd_X_pow_three_mul_sub_one (by omega) hω_cyc
  have hd_eq :
      (TauCeti.cyclicCodeOfGenPoly (3 * p ^ 1) (genPolyAMDS3p10 ω) :
        Set (Fin (3 * p ^ 1) → F)).hammingMinDist = 5 := by
    rw [pow_one, ← codeAMDS3p10_def]
    exact hammingMinDist_codeAMDS3p10 hp4 hω_cyc
  have hfin :
      Module.finrank F (TauCeti.cyclicCodeOfGenPoly (3 * p ^ 1) (genPolyAMDS3p10 ω)) =
        3 * p ^ 1 - 9 := by
    rw [pow_one, ← codeAMDS3p10_def]
    exact finrank_codeAMDS3p10 (by omega) hω_cyc
  have hle := repeatedRootCyclicCode_bSymbolMinDist_two_ge_add_three p (l := 3) (e := 1)
    (by decide) hcop hg
    (by rw [hd_eq]; exact Nat.prime_five)
    (by rw [hd_eq]; decide)
    (by rw [hd_eq, hfin, pow_one]; omega)
    (Or.inr ((X_cubed_sub_one_dvd_genPolyMDS3p10 hω_cyc).trans
      (genPolyMDS3p10_dvd_genPolyAMDS3p10 ω)))
  rw [hd_eq] at hle
  rw [symbolPairMinDist_def, codeAMDS3p10_def, ← pow_one p]
  exact hle

/-- The minimum symbol-pair distance of `codeAMDS3p10 p ω` (`4 < p`, `ω ^ 2 + ω + 1 = 0`) is `10`.
-/
theorem symbolPairMinDist_codeAMDS3p10 {F : Type*} [Field F] [DecidableEq F] {p : ℕ}
    [CharP F p] [Fact p.Prime] (hp : 4 < p) {ω : F} (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    symbolPairMinDist (codeAMDS3p10 p ω : Set (Fin (3 * p) → F)) = 10 := by
  have hfin := finrank_codeAMDS3p10 (by omega) hω_cyc
  have hne_bot : codeAMDS3p10 p ω ≠ ⊥ := by
    intro hbot
    have h0 := Submodule.finrank_eq_zero.mpr hbot
    omega
  refine le_antisymm ?_ ?_
  · have hup := symbolPairMinDist_le_two_mul_hammingMinDist
      (codeAMDS3p10 p ω : Set (Fin (3 * p) → F))
    rw [hammingMinDist_codeAMDS3p10 hp hω_cyc] at hup
    exact hup
  · rw [le_symbolPairMinDist_iff_symbolPairWeight hne_bot]
    intro c hc hc0
    exact ten_le_symbolPairWeight_of_mem_codeMDS3p10 hp hω_cyc
      (codeAMDS3p10_le_codeMDS3p10 p ω hc) hc0

/-- `codeAMDS3p10 p ω` (`4 < p`, `ω ^ 2 + ω + 1 = 0`) is an AMDS symbol-pair code. -/
theorem isAMDSSymbolPairCode_codeAMDS3p10 {F : Type*} [Field F] [DecidableEq F] {p : ℕ}
    [CharP F p] [Fact p.Prime] (hp : 4 < p) {ω : F} (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    IsAMDSSymbolPairCode (codeAMDS3p10 p ω) := by
  rw [isAMDSSymbolPairCode_iff]
  have hdist := symbolPairMinDist_codeAMDS3p10 hp hω_cyc
  have hfin := finrank_codeAMDS3p10 (by omega) hω_cyc
  have hne_bot : codeAMDS3p10 p ω ≠ ⊥ := by
    intro hbot
    have h0 := Submodule.finrank_eq_zero.mpr hbot
    omega
  exact ⟨hne_bot, by omega⟩

/-- **Remark 1**: for every odd prime `p` with `3 ∣ p - 1`, there exists a repeated-root cyclic
`[3p, 3p - 9, 5]_p` code over `ZMod p` of minimum symbol-pair distance `10` which is an AMDS
`(3p, 10)_p` symbol-pair code. -/
theorem remark1_amds3p10p {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) (hdvd : 3 ∣ p - 1) :
    ∃ C : TauCeti.LinearCode (ZMod p) (Fin (3 * p)),
      TauCeti.IsCyclicCode C ∧
        IsRepeatedRootConstacyclicCode p 1 C ∧
        Module.finrank (ZMod p) C = 3 * p - 9 ∧
        (C : Set (Fin (3 * p) → ZMod p)).hammingMinDist = 5 ∧
        symbolPairMinDist (C : Set (Fin (3 * p) → ZMod p)) = 10 ∧
        IsAMDSSymbolPairCode C := by
  have hp7 : 7 ≤ p := seven_le_of_prime_of_odd_of_three_dvd_sub_one hp.out hodd hdvd
  obtain ⟨ω, _, hω_cyc⟩ := exists_primThirdRoot_zmod hodd hdvd
  exact ⟨codeAMDS3p10 p ω,
    isCyclicCode_codeAMDS3p10 (by omega) hω_cyc,
    isRepeatedRootConstacyclicCode_codeAMDS3p10 (by omega) hω_cyc,
    finrank_codeAMDS3p10 (by omega) hω_cyc,
    hammingMinDist_codeAMDS3p10 (by omega) hω_cyc,
    symbolPairMinDist_codeAMDS3p10 (by omega) hω_cyc,
    isAMDSSymbolPairCode_codeAMDS3p10 (by omega) hω_cyc⟩

end Remark1AMDS3p10

/-! ### Section 3: Example 1 (lines 913–925) — Length-`21` MDS symbol-pair codes over `ZMod 7` -/

section Example1CodesOverZMod7

private lemma two_ne_one_zmod_seven : (2 : ZMod 7) ≠ 1 := by decide

private lemma two_sq_add_two_add_one_zmod_seven :
    (2 : ZMod 7) ^ 2 + (2 : ZMod 7) + 1 = 0 := by decide

/-- The repeated-root cyclic code of length `21 = 3 * 7` over `ZMod 7` generated by
`g(X) = (X - 1)^4 (X - 2)^2 (X - 2^2)^2` (Example 1(1)). -/
noncomputable def example1_1_code : TauCeti.LinearCode (ZMod 7) (Fin 21) :=
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  codeMDS3p10 7 (2 : ZMod 7)

/-- Definitional expansion of `example1_1_code`. -/
theorem example1_1_code_def :
    example1_1_code =
      TauCeti.cyclicCodeOfGenPoly 21
        ((X - 1 : (ZMod 7)[X]) ^ 4 * (X - C 2) ^ 2 * (X - C (2 ^ 2)) ^ 2) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [example1_1_code, codeMDS3p10_def, genPolyMDS3p10_def]

/-- `example1_1_code` is a cyclic code of length `21` over `ZMod 7`. -/
theorem isCyclicCode_example1_1_code : TauCeti.IsCyclicCode example1_1_code := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change TauCeti.IsCyclicCode (codeMDS3p10 7 (2 : ZMod 7))
  exact isCyclicCode_codeMDS3p10 (p := 7) (by decide) two_sq_add_two_add_one_zmod_seven

/-- `example1_1_code` is a repeated-root cyclic code of length `21` in characteristic `7`. -/
theorem isRepeatedRootConstacyclicCode_example1_1_code :
    IsRepeatedRootConstacyclicCode 7 1 example1_1_code := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change IsRepeatedRootConstacyclicCode 7 1 (codeMDS3p10 7 (2 : ZMod 7))
  exact isRepeatedRootConstacyclicCode_codeMDS3p10 (p := 7) (by decide)
    two_sq_add_two_add_one_zmod_seven

/-- `example1_1_code` has dimension `13` over `ZMod 7`. -/
theorem finrank_example1_1_code : Module.finrank (ZMod 7) example1_1_code = 13 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change Module.finrank (ZMod 7) (codeMDS3p10 7 (2 : ZMod 7)) = 13
  exact finrank_codeMDS3p10 (p := 7) (by decide) two_sq_add_two_add_one_zmod_seven

/-- `example1_1_code` has minimum Hamming distance `5`. -/
theorem hammingMinDist_example1_1_code :
    (example1_1_code : Set (Fin 21 → ZMod 7)).hammingMinDist = 5 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change (codeMDS3p10 7 (2 : ZMod 7) : Set (Fin 21 → ZMod 7)).hammingMinDist = 5
  exact hammingMinDist_codeMDS3p10 (p := 7) (by decide) two_sq_add_two_add_one_zmod_seven

/-- `example1_1_code` has minimum symbol-pair distance `10`. -/
theorem symbolPairMinDist_example1_1_code :
    symbolPairMinDist (example1_1_code : Set (Fin 21 → ZMod 7)) = 10 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change symbolPairMinDist (codeMDS3p10 7 (2 : ZMod 7) : Set (Fin 21 → ZMod 7)) = 10
  exact symbolPairMinDist_codeMDS3p10 (p := 7) (by decide) two_sq_add_two_add_one_zmod_seven

/-- `example1_1_code` is an MDS `(21, 10)_7` symbol-pair code. -/
theorem isMDSSymbolPairCode_example1_1_code :
    IsMDSSymbolPairCode (example1_1_code : Set (Fin 21 → ZMod 7)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change IsMDSSymbolPairCode (codeMDS3p10 7 (2 : ZMod 7) : Set (Fin 21 → ZMod 7))
  exact isMDSSymbolPairCode_codeMDS3p10 (p := 7) (by decide) two_sq_add_two_add_one_zmod_seven

/-- The repeated-root cyclic code of length `21 = 3 * 7` over `ZMod 7` generated by
`g(X) = (X - 1)^5 (X - 2)^3 (X - 2^2)^2` (Example 1(2)). -/
noncomputable def example1_2_code : TauCeti.LinearCode (ZMod 7) (Fin 21) :=
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  codeMDS3p12 7 (2 : ZMod 7)

/-- Definitional expansion of `example1_2_code`. -/
theorem example1_2_code_def :
    example1_2_code =
      TauCeti.cyclicCodeOfGenPoly 21
        ((X - 1 : (ZMod 7)[X]) ^ 5 * (X - C 2) ^ 3 * (X - C (2 ^ 2)) ^ 2) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [example1_2_code, codeMDS3p12_def, genPolyMDS3p12_def]

/-- `example1_2_code` is a cyclic code of length `21` over `ZMod 7`. -/
theorem isCyclicCode_example1_2_code : TauCeti.IsCyclicCode example1_2_code := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change TauCeti.IsCyclicCode (codeMDS3p12 7 (2 : ZMod 7))
  exact isCyclicCode_codeMDS3p12 (p := 7) (by decide) two_sq_add_two_add_one_zmod_seven

/-- `example1_2_code` is a repeated-root cyclic code of length `21` in characteristic `7`. -/
theorem isRepeatedRootConstacyclicCode_example1_2_code :
    IsRepeatedRootConstacyclicCode 7 1 example1_2_code := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change IsRepeatedRootConstacyclicCode 7 1 (codeMDS3p12 7 (2 : ZMod 7))
  exact isRepeatedRootConstacyclicCode_codeMDS3p12 (p := 7) (by decide)
    two_sq_add_two_add_one_zmod_seven

/-- `example1_2_code` has dimension `11` over `ZMod 7`. -/
theorem finrank_example1_2_code : Module.finrank (ZMod 7) example1_2_code = 11 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change Module.finrank (ZMod 7) (codeMDS3p12 7 (2 : ZMod 7)) = 11
  exact finrank_codeMDS3p12 (p := 7) (by decide) two_sq_add_two_add_one_zmod_seven

/-- `example1_2_code` has minimum Hamming distance `6`. -/
theorem hammingMinDist_example1_2_code :
    (example1_2_code : Set (Fin 21 → ZMod 7)).hammingMinDist = 6 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change (codeMDS3p12 7 (2 : ZMod 7) : Set (Fin 21 → ZMod 7)).hammingMinDist = 6
  exact hammingMinDist_codeMDS3p12 (p := 7) (by decide) two_sq_add_two_add_one_zmod_seven

/-- `example1_2_code` has minimum symbol-pair distance `12`. -/
theorem symbolPairMinDist_example1_2_code :
    symbolPairMinDist (example1_2_code : Set (Fin 21 → ZMod 7)) = 12 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change symbolPairMinDist (codeMDS3p12 7 (2 : ZMod 7) : Set (Fin 21 → ZMod 7)) = 12
  exact symbolPairMinDist_codeMDS3p12 (p := 7) (by decide)
    two_ne_one_zmod_seven two_sq_add_two_add_one_zmod_seven

/-- `example1_2_code` is an MDS `(21, 12)_7` symbol-pair code. -/
theorem isMDSSymbolPairCode_example1_2_code :
    IsMDSSymbolPairCode (example1_2_code : Set (Fin 21 → ZMod 7)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change IsMDSSymbolPairCode (codeMDS3p12 7 (2 : ZMod 7) : Set (Fin 21 → ZMod 7))
  exact isMDSSymbolPairCode_codeMDS3p12 (p := 7) (by decide)
    two_ne_one_zmod_seven two_sq_add_two_add_one_zmod_seven

end Example1CodesOverZMod7

end Papers.arxiv_2012_05050
