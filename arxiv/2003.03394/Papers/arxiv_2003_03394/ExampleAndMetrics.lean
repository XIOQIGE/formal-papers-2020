module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ikram Ullah, Umar Hayat, Miguel D.
   Bustamante, "Image Encryption Using Elliptic Curves and Rossby/Drift Wave Triads",
   arXiv:2003.03394 (v1), https://arxiv.org/abs/2003.03394v1, DOI:
   https://doi.org/10.3390/e22040454. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2003_03394.Cryptosystem
public import Papers.arxiv_2003_03394.MordellSBox

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Scheme Wiring, Worked Subimage Walkthrough, and Security Metric Properties

End-to-end wiring of the Rossby/drift wave-triad and Mordell elliptic-curve image cryptosystem,
verification of the $4 \times 4$ Lena subimage encryption/decryption walkthrough (`Tables 2–6`,
leading $E_{293}$ S-box entries, and round-trip decryption), and mathematical properties of the
statistical, differential, and key-space security metrics for `arXiv:2003.03394v1` (*Image
Encryption Using Elliptic Curves and Rossby/Drift Wave Triads* by Ikram Ullah, Umar Hayat, and
Miguel D. Bustamante).

## Main declarations

- `Papers.arxiv_2003_03394.mordellTriadEncrypt`, `mordellTriadDecrypt`,
  `mordellTriadDecrypt_mordellTriadEncrypt`, `endToEndMordellTriadSteps_le_six_mul_max`:
  end-to-end Mordell–triad encryption/decryption, invertibility, and concrete operation bound.
- `Papers.arxiv_2003_03394.examplePlainImage`, `exampleTriadsList`,
  `exampleTriadsList_waveTriads`, `alg2GenerateTriads_exampleGrids_eq_exampleTriadsList`,
  `examplePRNGPrinted_head_ne_188`, `examplePRNGSumAbs_eq_table5`, `exampleDiffusedImage_eq_table6`,
  `mordellSBoxPerm_293_leading_entries`,
  `mordellTriadDecrypt_mordellTriadEncrypt_examplePlainImage`: $4 \times 4$ Lena subimage
  walkthrough, $16$ quasi-resonant triads, pseudo-random sequence, diffused matrix, leading
  $E_{293}$ S-box entries, and joint intended-domain non-vacuity.
- `Papers.arxiv_2003_03394.shannonEntropyBits_eq_sum`, `shannonEntropyBits_nonneg`,
  `shannonEntropyBits_le_logb_card`, `shannonEntropyBits_eq_logb_card_iff`,
  `shannonEntropyBits_uniform_byte`: base-$2$ Shannon entropy bounds and $8$-bit uniform maximum.
- `Papers.arxiv_2003_03394.pearsonCorr_mem_Icc_and_eq`, `imageNPCR_nonneg`, `imageNPCR_le_one`,
  `imageNPCR_eq_zero_iff`, `imageUACI_nonneg`, `imageUACI_le_one`, `expectedByteNPCR_eq`,
  `expectedByteUACI_eq`, `card_tenParamKeySpace`, `two_pow_128_lt_card_tenParamKeySpace`: Pearson
  correlation bounds, NPCR/UACI range and uniform $8$-bit expectations ($255 / 256$ and
  $257 / 768$), and the $2^{280} > 2^{128}$ key-space bound.

## Source correspondence

- End-to-end encryption, decryption, and combined complexity (, ,
  , `entropy-750414-english.tex:398-430, 550-556`).
- Worked $4 \times 4$ Lena subimage walkthrough (`Example 1`, , ,
  , , ,
  `entropy-750414-english.tex:432-527, 550-556, 598-601`).
- Base-$2$ Shannon entropy (`entropy-750414-english.tex:711-715`), pixel correlation
  (`entropy-750414-english.tex:716-720`), differential metrics NPCR and UACI
  (, `entropy-750414-english.tex:799-805`), and key space
  (`entropy-750414-english.tex:859`).

## Formalization Notes

- In  (`entropy-750414-english.tex:406`), evaluating $|r k_{j1}| + |l_{j1}| + |k_{j2}|$
  at the first triad with $S_P = 2589, t = 2$ gives $174 \neq 188$
  (`examplePRNGPrinted_head_ne_188`), whereas $|r k_{j1} + l_{j1} + k_{j2}|$ reproduces all $16$
  entries of  and  (`examplePRNGSumAbs_eq_table5`,
  `exampleDiffusedImage_eq_table6`); see `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2003_03394

open scoped BigOperators ProbabilityTheory

/-! ### End-to-End Mordell–Triad Image Encryption, Decryption, and Step Bound -/

/-- The pseudo-random byte list `prngSequence` has the same length as the input triad list. -/
@[simp] theorem prngSequence_length (traceFn : ℤ → WaveTriad → ℕ) (T : List ParameterizedTriad)
    (t : ℤ) (S_P : ℕ) : (prngSequence traceFn T t S_P).length = T.length := by
  rw [prngSequence_def, List.length_map]

/-- End-to-end Mordell–triad encryption of an $m \times n$ $8$-bit grayscale image $P$, combining
the plain-image pixel sum $S_P$, the triad-derived pseudo-random byte vector, and the dynamic
Mordell curve S-box permutation $\zeta_{E_p}(p, t, S_P)$. -/
def mordellTriadEncrypt {m n : ℕ} (traceFn : ℤ → WaveTriad → ℕ) (T : List ParameterizedTriad)
    (hT : T.length = m * n) (p : ℕ) [Fact p.Prime] (hp257 : 257 ≤ p) (hp3 : p % 3 = 2) (t : ℤ)
    (P : Matrix (Fin m) (Fin n) (ZMod 256)) : Matrix (Fin m) (Fin n) (ZMod 256) :=
  let S_P := imagePixelSum P
  encryptImage (fun i ↦ (prngSequence traceFn T t S_P)[i.val]'(by
      rw [prngSequence_length, hT]; exact i.isLt))
    (mordellSBoxPerm p hp257 hp3 t S_P) P

lemma mordellTriadEncrypt_def {m n : ℕ} (traceFn : ℤ → WaveTriad → ℕ)
    (T : List ParameterizedTriad) (hT : T.length = m * n) (p : ℕ) [Fact p.Prime]
    (hp257 : 257 ≤ p) (hp3 : p % 3 = 2) (t : ℤ) (P : Matrix (Fin m) (Fin n) (ZMod 256)) :
    mordellTriadEncrypt traceFn T hT p hp257 hp3 t P =
      encryptImage (fun i ↦ (prngSequence traceFn T t (imagePixelSum P))[i.val]'(by
          rw [prngSequence_length, hT]; exact i.isLt))
        (mordellSBoxPerm p hp257 hp3 t (imagePixelSum P)) P := by rfl

@[simp] lemma mordellTriadEncrypt_apply {m n : ℕ} (traceFn : ℤ → WaveTriad → ℕ)
    (T : List ParameterizedTriad) (hT : T.length = m * n) (p : ℕ) [Fact p.Prime]
    (hp257 : 257 ≤ p) (hp3 : p % 3 = 2) (t : ℤ) (P : Matrix (Fin m) (Fin n) (ZMod 256))
    (row : Fin m) (col : Fin n) :
    mordellTriadEncrypt traceFn T hT p hp257 hp3 t P row col =
      mordellSBoxPerm p hp257 hp3 t (imagePixelSum P)
        ((prngSequence traceFn T t (imagePixelSum P))[((colMajorEquiv m n).symm (row, col)).val]'(by
            rw [prngSequence_length, hT]; exact ((colMajorEquiv m n).symm (row, col)).isLt) +
          P row col) := by
  rw [mordellTriadEncrypt_def, encryptImage_apply]

/-- End-to-end Mordell–triad decryption of an $m \times n$ $8$-bit cipher image $C$ using the
transmitted pixel sum $S_P$, inverse Mordell S-box $\zeta_{E_p}^{-1}(p, t, S_P)$, and triad-derived
pseudo-random byte vector. -/
def mordellTriadDecrypt {m n : ℕ} (traceFn : ℤ → WaveTriad → ℕ) (T : List ParameterizedTriad)
    (hT : T.length = m * n) (p : ℕ) [Fact p.Prime] (hp257 : 257 ≤ p) (hp3 : p % 3 = 2) (t : ℤ)
    (S_P : ℕ) (C : Matrix (Fin m) (Fin n) (ZMod 256)) : Matrix (Fin m) (Fin n) (ZMod 256) :=
  decryptImage (fun i ↦ (prngSequence traceFn T t S_P)[i.val]'(by
      rw [prngSequence_length, hT]; exact i.isLt))
    (mordellSBoxPerm p hp257 hp3 t S_P) C

lemma mordellTriadDecrypt_def {m n : ℕ} (traceFn : ℤ → WaveTriad → ℕ)
    (T : List ParameterizedTriad) (hT : T.length = m * n) (p : ℕ) [Fact p.Prime]
    (hp257 : 257 ≤ p) (hp3 : p % 3 = 2) (t : ℤ) (S_P : ℕ)
    (C : Matrix (Fin m) (Fin n) (ZMod 256)) :
    mordellTriadDecrypt traceFn T hT p hp257 hp3 t S_P C =
      decryptImage (fun i ↦ (prngSequence traceFn T t S_P)[i.val]'(by
          rw [prngSequence_length, hT]; exact i.isLt))
        (mordellSBoxPerm p hp257 hp3 t S_P) C := by rfl

@[simp] lemma mordellTriadDecrypt_apply {m n : ℕ} (traceFn : ℤ → WaveTriad → ℕ)
    (T : List ParameterizedTriad) (hT : T.length = m * n) (p : ℕ) [Fact p.Prime]
    (hp257 : 257 ≤ p) (hp3 : p % 3 = 2) (t : ℤ) (S_P : ℕ)
    (C : Matrix (Fin m) (Fin n) (ZMod 256)) (row : Fin m) (col : Fin n) :
    mordellTriadDecrypt traceFn T hT p hp257 hp3 t S_P C row col =
      (mordellSBoxPerm p hp257 hp3 t S_P).symm (C row col) -
        (prngSequence traceFn T t S_P)[((colMajorEquiv m n).symm (row, col)).val]'(by
          rw [prngSequence_length, hT]; exact ((colMajorEquiv m n).symm (row, col)).isLt) := by
  rw [mordellTriadDecrypt_def, decryptImage_apply]

/-- End-to-end decryption with $S_P = \mathrm{imagePixelSum}\ P$ recovers every $m \times n$ plain
image $P$ encrypted by `mordellTriadEncrypt`. -/
theorem mordellTriadDecrypt_mordellTriadEncrypt {m n : ℕ} (traceFn : ℤ → WaveTriad → ℕ)
    (T : List ParameterizedTriad) (hT : T.length = m * n) (p : ℕ) [Fact p.Prime]
    (hp257 : 257 ≤ p) (hp3 : p % 3 = 2) (t : ℤ) (P : Matrix (Fin m) (Fin n) (ZMod 256)) :
    mordellTriadDecrypt traceFn T hT p hp257 hp3 t (imagePixelSum P)
      (mordellTriadEncrypt traceFn T hT p hp257 hp3 t P) = P := by
  rw [mordellTriadEncrypt_def, mordellTriadDecrypt_def]
  exact decryptImage_encryptImage _ _ P

/-- Combined concrete operation bound for candidate triad generation, the three $m \times n$ image
passes, and half-interval Mordell S-box construction: at most $6 \max\{n_1 n_2 n_3, p^2\}$ steps
whenever $m n \le n_1 n_2 n_3$, $1 \le n_3$, and $1 \le p$. -/
theorem endToEndMordellTriadSteps_le_six_mul_max {A₁ A₂ : List ℚ} {A₃ : List ℤ}
    (δ : ℕ) (L : ℤ) (m n p : ℕ) (c : ZMod p) (hmn : m * n ≤ A₁.length * A₂.length * A₃.length)
    (hA₃ : 1 ≤ A₃.length) (hp : 1 ≤ p) :
    (alg2GenerateTriads A₁ A₂ A₃ δ L (m * n)).2 + 3 * (m * n) + (alg1Run p c).2.2 ≤
      6 * max (A₁.length * A₂.length * A₃.length) (p ^ 2) :=
  actualSchemeSteps_le_six_mul_max δ L m n p (alg1Run p c).2.2 hmn hA₃ hp
    (by rw [alg1SBoxStepBound_def]; exact alg1Run_steps_le p c)

/-! ### Worked $4 \times 4$ Subimage Walkthrough and Joint Intended-Domain Non-Vacuity -/

/-- The $4 \times 4$ $8$-bit grayscale subimage formed by the upper-left $4 \times 4$ block of the
$256 \times 256$ Lena test image. -/
def examplePlainImage : Matrix (Fin 4) (Fin 4) (ZMod 256) :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 162 | 0, 1 => 162 | 0, 2 => 162 | 0, _ => 163
    | 1, 0 => 162 | 1, 1 => 162 | 1, 2 => 162 | 1, _ => 163
    | 2, 0 => 162 | 2, 1 => 162 | 2, 2 => 162 | 2, _ => 163
    | _, 0 => 160 | _, 1 => 163 | _, 2 => 160 | _, _ => 159

/-- The canonical pixel sum of `examplePlainImage` equals $2589$. -/
theorem imagePixelSum_examplePlainImage : imagePixelSum examplePlainImage = 2589 := by
  rw [imagePixelSum_def, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, examplePlainImage, Matrix.of_apply]; rfl

/-- Nearest-integer rounding of $2589 / 2$ yields $r = 1295$. -/
theorem roundNearestRat_exampleRatio : roundNearestRat ((2589 : ℚ) / 2) = 1295 := by
  rw [roundNearestRat_def]; norm_num

/-- Modulo $p = 293$, the curve parameter $S_P + t = 2589 + 2$ reduces to $247$. -/
theorem exampleCurveConst_eq_247 : ((2589 + 2 : ℤ) : ZMod 293) = 247 := by norm_num; rfl

/-- The Mordell curve $E_{293} : y^2 = x^3 + 247$ over $\mathrm{ZMod}\ 293$ is nonsingular. -/
theorem mordellCurve_293_247_isElliptic : (mordellCurve 293 247).IsElliptic := by
  refine mordellCurve_isElliptic (p := 293) (by norm_num) (by norm_num) fun h ↦ ?_
  have hv := congrArg ZMod.val h; change 247 = 0 at hv; omega

/-- List of $16$ parameterized quasi-resonant triads generated at the initial parameter pair
$(a_0, b_0) = (-10541 / 10000, -10541 / 10000)$ across $k_3 = 401 + 5 j$ ($0 \le j < 16$). -/
def exampleTriadsList : List ParameterizedTriad :=
  (arithProgInt 401 5 16).map (mkParameterizedTriad (-10541 / 10000) (-10541 / 10000))

lemma exampleTriadsList_def : exampleTriadsList =
    (arithProgInt 401 5 16).map (mkParameterizedTriad (-10541 / 10000) (-10541 / 10000)) := by rfl

/-- `exampleTriadsList` contains exactly $4 \times 4 = 16$ parameterized triads. -/
@[simp] theorem exampleTriadsList_length : exampleTriadsList.length = 4 * 4 := by
  rw [exampleTriadsList_def, arithProgInt_def]; simp

private abbrev exR₁ : ℚ := -4617641187025084355547241 / 1642038007879747992492759
private abbrev exR₂ : ℚ := 32399183683217761 / 7136859825202239
private abbrev exR₃ : ℚ := 760182128900348903232496775576879 / 264553145753405324674876275576879

private lemma hayatRatios_examplePoint :
    hayatRatios (-10541 / 10000 : ℚ) (-10541 / 10000 : ℚ) = (exR₁, exR₂, exR₃) := by
  rw [hayatRatios_def]
  simp only [hayatBaseQuad_apply, hayatDen₁_apply, hayatDen₂_apply, hayatDen₃_apply,
    hayatNumL₃_apply, hayatSextic_apply]; norm_num

private lemma roundNearestRat_of_nonneg_bounds {q : ℚ} {n : ℤ} (hq : 0 ≤ q)
    (hlo : (n : ℚ) ≤ q + 1 / 2) (hhi : q + 1 / 2 < (n : ℚ) + 1) : roundNearestRat q = n := by
  rw [roundNearestRat_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hq)]
  exact Int.floor_eq_iff.mpr ⟨hlo, hhi⟩

private lemma roundNearestRat_of_neg_bounds {q : ℚ} {n : ℤ} (hq : q < 0)
    (hlo : ((-n : ℤ) : ℚ) ≤ -q + 1 / 2) (hhi : -q + 1 / 2 < ((-n : ℤ) : ℚ) + 1) :
    roundNearestRat q = n := by
  rw [roundNearestRat_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq),
    Int.floor_eq_iff.mpr ⟨hlo, hhi⟩, neg_neg]

private lemma exTriadEq (k₃ k₁ l₁ k₂ l₂ l₃ : ℤ) (hq₁ : exR₁ * k₃ < 0 := by norm_num)
    (hk₁a : ((-k₁ : ℤ) : ℚ) ≤ -(exR₁ * k₃) + 1 / 2 := by norm_num)
    (hk₁b : -(exR₁ * k₃) + 1 / 2 < ((-k₁ : ℤ) : ℚ) + 1 := by norm_num)
    (hq₃ : 0 ≤ exR₂ * k₃ := by norm_num) (hl₃a : (l₃ : ℚ) ≤ exR₂ * k₃ + 1 / 2 := by norm_num)
    (hl₃b : exR₂ * k₃ + 1 / 2 < (l₃ : ℚ) + 1 := by norm_num)
    (hq₂ : 0 ≤ exR₃ * k₃ := by norm_num) (hl₁a : (l₁ : ℚ) ≤ exR₃ * k₃ + 1 / 2 := by norm_num)
    (hl₁b : exR₃ * k₃ + 1 / 2 < (l₁ : ℚ) + 1 := by norm_num)
    (hk₂ : k₃ - k₁ = k₂ := by norm_num) (hl₂ : l₃ - l₁ = l₂ := by norm_num) :
    waveTriadOfParams (-10541 / 10000) (-10541 / 10000) k₃ = ⟨k₁, l₁, k₂, l₂, k₃, l₃⟩ := by
  rw [waveTriadOfParams_def, hayatRatios_examplePoint]; dsimp only
  rw [roundNearestRat_of_neg_bounds hq₁ hk₁a hk₁b, roundNearestRat_of_nonneg_bounds hq₃ hl₃a hl₃b,
    roundNearestRat_of_nonneg_bounds hq₂ hl₁a hl₁b, hk₂, hl₂]

/-- Underlying integer wavevector triads of `exampleTriadsList`, reproducing all $16$ six-tuples
$(k_1, l_1, k_2, l_2, k_3, l_3)$ from $(-1128, 1152, 1529, 668, 401, 1820)$ through
$(-1339, 1368, 1815, 793, 476, 2161)$. -/
theorem exampleTriadsList_waveTriads :
    exampleTriadsList.map ParameterizedTriad.triad =
      [⟨-1128, 1152, 1529, 668, 401, 1820⟩, ⟨-1142, 1167, 1548, 676, 406, 1843⟩,
       ⟨-1156, 1181, 1567, 685, 411, 1866⟩, ⟨-1170, 1195, 1586, 694, 416, 1889⟩,
       ⟨-1184, 1210, 1605, 701, 421, 1911⟩, ⟨-1198, 1224, 1624, 710, 426, 1934⟩,
       ⟨-1212, 1238, 1643, 719, 431, 1957⟩, ⟨-1226, 1253, 1662, 726, 436, 1979⟩,
       ⟨-1240, 1267, 1681, 735, 441, 2002⟩, ⟨-1254, 1282, 1700, 743, 446, 2025⟩,
       ⟨-1268, 1296, 1719, 751, 451, 2047⟩, ⟨-1282, 1310, 1738, 760, 456, 2070⟩,
       ⟨-1296, 1325, 1757, 768, 461, 2093⟩, ⟨-1310, 1339, 1776, 776, 466, 2115⟩,
       ⟨-1325, 1353, 1796, 785, 471, 2138⟩, ⟨-1339, 1368, 1815, 793, 476, 2161⟩] := by
  have hprog : arithProgInt 401 5 16 =
      [401, 406, 411, 416, 421, 426, 431, 436, 441, 446, 451, 456, 461, 466, 471, 476] := by
    rw [arithProgInt_def]; rfl
  rw [exampleTriadsList_def, hprog, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, mkParameterizedTriad_triad]
  exact congrArg₂ List.cons (exTriadEq 401 (-1128) 1152 1529 668 1820) <|
    congrArg₂ List.cons (exTriadEq 406 (-1142) 1167 1548 676 1843) <|
    congrArg₂ List.cons (exTriadEq 411 (-1156) 1181 1567 685 1866) <|
    congrArg₂ List.cons (exTriadEq 416 (-1170) 1195 1586 694 1889) <|
    congrArg₂ List.cons (exTriadEq 421 (-1184) 1210 1605 701 1911) <|
    congrArg₂ List.cons (exTriadEq 426 (-1198) 1224 1624 710 1934) <|
    congrArg₂ List.cons (exTriadEq 431 (-1212) 1238 1643 719 1957) <|
    congrArg₂ List.cons (exTriadEq 436 (-1226) 1253 1662 726 1979) <|
    congrArg₂ List.cons (exTriadEq 441 (-1240) 1267 1681 735 2002) <|
    congrArg₂ List.cons (exTriadEq 446 (-1254) 1282 1700 743 2025) <|
    congrArg₂ List.cons (exTriadEq 451 (-1268) 1296 1719 751 2047) <|
    congrArg₂ List.cons (exTriadEq 456 (-1282) 1310 1738 760 2070) <|
    congrArg₂ List.cons (exTriadEq 461 (-1296) 1325 1757 768 2093) <|
    congrArg₂ List.cons (exTriadEq 466 (-1310) 1339 1776 776 2115) <|
    congrArg₂ List.cons (exTriadEq 471 (-1325) 1353 1796 785 2138) <|
    congrArg₂ List.cons (exTriadEq 476 (-1339) 1368 1815 793 2161) rfl

/-- Every triad in `exampleTriadsList` lies strictly inside $(-90000, 90000)^6 \setminus \{0\}$, has
strict detuning $|\omega_1 + \omega_2 - \omega_3| < 1000^{-1}$, and satisfies
`IsQuasiResonant 1000`. -/
theorem mem_exampleTriadsList_admissible_and_quasiResonant {Δ : ParameterizedTriad}
    (hΔ : Δ ∈ exampleTriadsList) :
    Δ.triad.InStrictBox 90000 ∧ |Δ.triad.detuningMismatch| < (1000 : ℚ)⁻¹ ∧
      Δ.triad.IsQuasiResonant 1000 := by
  have hmem : Δ.triad ∈ exampleTriadsList.map ParameterizedTriad.triad := List.mem_map_of_mem hΔ
  rw [exampleTriadsList_waveTriads] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [h, WaveTriad.inStrictBox_iff, WaveTriad.isQuasiResonant_iff, WaveTriad.isNonzeroModes_iff,
      WaveTriad.isWavevectorSum_iff, WaveTriad.detuningMismatch_def, triadDispersionRat_def,
      triadDispersionRat_def, triadDispersionRat_def]; norm_num)

private lemma list_range_split (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append]; simp [Nat.add_comm]

private lemma arithProgRat_eq_map (A step : ℚ) (n : ℕ) :
    arithProgRat A step n = (List.range n).map fun i : ℕ ↦ A + (i : ℚ) * step := by
  rw [arithProgRat_def]
  induction n with | zero => simp | succ k ih => simpa [List.range_succ] using ih

private lemma arithProgInt_eq_map (A : ℤ) (step n : ℕ) :
    arithProgInt A step n = (List.range n).map fun i : ℕ ↦ A + (i : ℤ) * (step : ℤ) := by
  rw [arithProgInt_def]
  induction n with | zero => simp | succ k ih => simpa [List.range_succ] using ih

private lemma takeAdmissibleWithSteps_prefix_all (δ : ℕ) (L : ℤ) :
    ∀ (pref rest : List (ℚ × ℚ × ℤ)),
      (∀ x ∈ pref, isAdmissibleTriad δ L (mkParameterizedTriad x.1 x.2.1 x.2.2).triad = true) →
      (takeAdmissibleWithSteps δ L pref.length (pref ++ rest)).1 =
        pref.map fun x ↦ mkParameterizedTriad x.1 x.2.1 x.2.2
  | [], _, _ => by simp
  | x :: ps, rest, hadm => by
    simp only [List.length_cons, List.cons_append, takeAdmissibleWithSteps_cons,
      hadm x List.mem_cons_self, ↓reduceIte, List.map_cons]
    exact congrArg _ (takeAdmissibleWithSteps_prefix_all δ L ps rest
      fun y hy ↦ hadm y (List.mem_cons_of_mem x hy))

/-- Executing `alg2GenerateTriads` on the experimental parameter grids
$\mathcal{A}_1, \mathcal{A}_2, \mathcal{A}_3$ with $\delta = 1000$, $L = 90000$, and
`targetCount = 16` outputs `exampleTriadsList` after evaluating only the first $16$ candidates. -/
theorem alg2GenerateTriads_exampleGrids_eq_exampleTriadsList :
    let A₁ := arithProgRat (-10541 / 10000) (2 / 1000) 102
    let A₂ := arithProgRat (-10541 / 10000) (19 / 1000) 11
    let A₃ := arithProgInt 401 5 59
    (alg2GenerateTriads A₁ A₂ A₃ 1000 90000 16).1 = exampleTriadsList := by
  intro A₁ A₂ A₃
  have hsort := alg2GenerateTriads_fst_eq_takeAdmissible_of_arithProg
    (a₀ := -10541 / 10000) (α₁ := 2 / 1000) (b₀ := -10541 / 10000) (α₂ := 19 / 1000)
    (k₀ := 401) (a₃ := 5) (n₁ := 102) (n₂ := 11) (n₃ := 59)
    (by norm_num) (by norm_num) (by norm_num) 1000 90000 16
  dsimp only at hsort; rw [hsort]
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, A₁ = (-10541 / 10000 : ℚ) :: t₁ := ⟨_, by
    dsimp only [A₁]; rw [arithProgRat_eq_map, show (102 : ℕ) = 1 + 101 by norm_num,
      list_range_split 1 101, List.map_append]; simp; rfl⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t₂, A₂ = (-10541 / 10000 : ℚ) :: t₂ := ⟨_, by
    dsimp only [A₂]; rw [arithProgRat_eq_map, show (11 : ℕ) = 1 + 10 by norm_num,
      list_range_split 1 10, List.map_append]; simp; rfl⟩
  obtain ⟨t₃, ht₃⟩ : ∃ t₃, A₃ = arithProgInt 401 5 16 ++ t₃ := ⟨_, by
    dsimp only [A₃]; rw [arithProgInt_eq_map, arithProgInt_eq_map,
      show (59 : ℕ) = 16 + 43 by norm_num, list_range_split 16 43, List.map_append]⟩
  let a₀ : ℚ := -10541 / 10000
  let pref : List (ℚ × ℚ × ℤ) := (arithProgInt 401 5 16).map fun k₃ ↦ (a₀, a₀, k₃)
  have hlen : pref.length = 16 := by simp [pref, arithProgInt_def]
  obtain ⟨rest, hrest⟩ : ∃ rest,
      (A₁.flatMap fun a ↦ A₂.flatMap fun b ↦ A₃.map fun k₃ ↦ (a, b, k₃)) = pref ++ rest := by
    rw [ht₁, ht₂, ht₃]; simp only [List.flatMap_cons, List.map_append, List.append_assoc]
    exact ⟨_, rfl⟩
  rw [hrest, ← hlen, takeAdmissibleWithSteps_prefix_all 1000 90000 pref rest ?_]
  · simp [pref, a₀, exampleTriadsList_def, List.map_map]
  · intro x hx; rcases List.mem_map.mp hx with ⟨k₃, hk₃, rfl⟩
    have hmem : mkParameterizedTriad a₀ a₀ k₃ ∈ exampleTriadsList := by
      rw [exampleTriadsList_def]; exact List.mem_map_of_mem hk₃
    obtain ⟨hbox, hdet, _⟩ := mem_exampleTriadsList_admissible_and_quasiResonant hmem
    exact (isAdmissibleTriad_eq_true_iff 1000 90000 _).mpr ⟨hbox, hdet⟩

/-- Discrepancy witness for the three-term absolute trace $|r k_{j1}| + |l_{j1}| + |k_{j2}|$: at
$t = 2$ and $S_P = 2589$, the initial byte is $174$ rather than $188$. -/
theorem examplePRNGPrinted_head_ne_188 :
    (prngSequence triadTracePrinted exampleTriadsList 2 2589)[0]? = some 174 ∧
      (prngSequence triadTracePrinted exampleTriadsList 2 2589)[0]? ≠ some 188 := by
  have hr : roundNearestRat (((2589 : ℕ) : ℚ) / ((2 : ℤ) : ℚ)) = 1295 := by
    simpa using roundNearestRat_exampleRatio
  have h0 : (prngSequence triadTracePrinted exampleTriadsList 2 2589)[0]? = some 174 := by
    rw [prngSequence_def, hr]
    have hmap : (exampleTriadsList.map fun Δ ↦
          ((triadTracePrinted 1295 Δ.triad + 2589 : ℕ) : ZMod 256)) =
        (exampleTriadsList.map ParameterizedTriad.triad).map fun w ↦
          ((triadTracePrinted 1295 w + 2589 : ℕ) : ZMod 256) := by rw [List.map_map]; rfl
    rw [hmap, exampleTriadsList_waveTriads]
    simp only [List.map_cons, List.getElem?_cons_zero, triadTracePrinted_def]; norm_num; rfl
  refine ⟨h0, ?_⟩
  rw [h0]; intro hEq
  have hv := congrArg ZMod.val (Option.some.inj hEq); change 174 = 188 at hv; omega

/-- Using the single-absolute-value trace $|r k_{j1} + l_{j1} + k_{j2}|$, `prngSequence` at $t = 2$
and $S_P = 2589$ reproduces all $16$ pseudo-random bytes $(188, 108, \dots, 35)$. -/
theorem examplePRNGSumAbs_eq_table5 :
    prngSequence triadTraceSumAbs exampleTriadsList 2 2589 =
      [188, 108, 29, 206, 126, 47, 224, 144, 65, 241, 162, 83, 3, 180, 115, 35] := by
  have hr : roundNearestRat (((2589 : ℕ) : ℚ) / ((2 : ℤ) : ℚ)) = 1295 := by
    simpa using roundNearestRat_exampleRatio
  rw [prngSequence_def, hr]
  have hmap : (exampleTriadsList.map fun Δ ↦
        ((triadTraceSumAbs 1295 Δ.triad + 2589 : ℕ) : ZMod 256)) =
      (exampleTriadsList.map ParameterizedTriad.triad).map fun w ↦
        ((triadTraceSumAbs 1295 w + 2589 : ℕ) : ZMod 256) := by rw [List.map_map]; rfl
  rw [hmap, exampleTriadsList_waveTriads]
  simp only [List.map_cons, List.map_nil, triadTraceSumAbs_def]; rfl

/-- Indexed $16$-byte pseudo-random vector for `examplePlainImage` under `triadTraceSumAbs`. -/
def examplePRNGVec (i : Fin (4 * 4)) : ZMod 256 :=
  (prngSequence triadTraceSumAbs exampleTriadsList 2 2589)[i.val]'(by
    rw [prngSequence_length, exampleTriadsList_length]; exact i.isLt)

/-- Expected $4 \times 4$ diffused matrix obtained by column-major modular addition on
`examplePlainImage`. -/
def exampleDiffusedExpected : Matrix (Fin 4) (Fin 4) (ZMod 256) :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 94  | 0, 1 => 32  | 0, 2 => 227 | 0, _ => 166
    | 1, 0 => 14  | 1, 1 => 209 | 1, 2 => 147 | 1, _ => 87
    | 2, 0 => 191 | 2, 1 => 130 | 2, 2 => 68  | 2, _ => 22
    | _, 0 => 110 | _, 1 => 51  | _, 2 => 243 | _, _ => 194

/-- Modular column-major diffusion of `examplePlainImage` by `examplePRNGVec` equals
`exampleDiffusedExpected` entry-for-entry across all $16$ pixels. -/
theorem exampleDiffusedImage_eq_table6 :
    diffuseImage examplePRNGVec examplePlainImage = exampleDiffusedExpected := by
  have hget : ∀ (k : ℕ) (hk : k < 16),
      (prngSequence triadTraceSumAbs exampleTriadsList 2 2589)[k]'(by
        rw [prngSequence_length, exampleTriadsList_length]; exact hk) =
      ([188, 108, 29, 206, 126, 47, 224, 144, 65, 241, 162, 83, 3, 180, 115, 35] :
        List (ZMod 256))[k]'(by simpa using hk) := fun k _ ↦
    Option.some.inj <| (List.getElem?_eq_getElem _).symm.trans <|
      (congrArg (·[k]?) examplePRNGSumAbs_eq_table5).trans (List.getElem?_eq_getElem _)
  ext row col; rw [diffuseImage_apply, examplePRNGVec]
  have hidx := colMajorEquiv_symm_val row col
  have hlt : col.val * 4 + row.val < 16 := by omega
  have hbeta :
      (prngSequence triadTraceSumAbs exampleTriadsList 2 2589)[
        ((colMajorEquiv 4 4).symm (row, col)).val]'(by
          rw [prngSequence_length, exampleTriadsList_length]
          exact ((colMajorEquiv 4 4).symm (row, col)).isLt) =
      ([188, 108, 29, 206, 126, 47, 224, 144, 65, 241, 162, 83, 3, 180, 115, 35] :
        List (ZMod 256))[col.val * 4 + row.val]'(by simpa using hlt) := by
    simpa only [hidx] using hget ((colMajorEquiv 4 4).symm (row, col)).val
      ((colMajorEquiv 4 4).symm (row, col)).isLt
  rw [hbeta]
  fin_cases row <;> fin_cases col <;>
    (simp only [examplePlainImage, exampleDiffusedExpected, Matrix.of_apply]; rfl)

/-- Leading three S-box outputs $(80, 213, 29)$ of $\zeta_{E_{293}}(293, 2, 2589)$ at inputs
$0, 1, 2$, computed from the fibers at $x = 0, 1, 2$ on $y^2 \equiv x^3 + 247 \pmod{293}$. -/
theorem mordellSBoxPerm_293_leading_entries :
    mordellSBoxPerm 293 (by norm_num) (by norm_num) 2 2589 0 = 80 ∧
      mordellSBoxPerm 293 (by norm_num) (by norm_num) 2 2589 1 = 213 ∧
      mordellSBoxPerm 293 (by norm_num) (by norm_num) 2 2589 2 = 29 := by
  have hf0 : naturalSBoxFiber 293 247 0 = [80, 213] := by
    rw [naturalSBoxFiber_of_pos_sq (p := 293) (y := 80) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num; rfl)]; norm_num
  have hf1 : naturalSBoxFiber 293 247 1 = [] := by
    refine naturalSBoxFiber_of_forall_sq_ne (p := 293) (by norm_num) fun z hz ↦ ?_
    have h248 : ((1 : ℕ) : ZMod 293) ^ 3 + 247 = 248 := rfl
    rw [h248] at hz
    have hz0 : z ≠ 0 := by
      rintro rfl; rw [zero_pow (by norm_num)] at hz
      have hv := congrArg ZMod.val hz; change 0 = 248 at hv; omega
    have h1 : z ^ 292 = 1 := ZMod.pow_card_sub_one_eq_one hz0
    have hpow : ((248 : ZMod 293) ^ 2) ^ 73 = -1 := by
      have s1 : (248 : ZMod 293) ^ 2 = 267 := rfl; have s2 : (267 : ZMod 293) ^ 9 = 64 := rfl
      rw [s1, show (73 : ℕ) = 9 * 8 + 1 by norm_num, pow_add, pow_one, pow_mul, s2]; rfl
    rw [show (292 : ℕ) = 2 * (2 * 73) by norm_num, pow_mul, hz, pow_mul, hpow] at h1
    have hv := congrArg ZMod.val h1; change 292 = 1 at hv; omega
  have hf2 : naturalSBoxFiber 293 247 2 = [29] := by
    rw [naturalSBoxFiber_of_pos_sq (p := 293) (y := 29) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num; rfl)]; norm_num
  have hbytes : naturalSBoxBytes 293 ((2589 + 2 : ℤ) : ZMod 293) =
      80 :: 213 :: 29 :: ((List.range 290).map (· + 3)).flatMap (naturalSBoxFiber 293 247) := by
    rw [exampleCurveConst_eq_247, naturalSBoxBytes_eq_flatMap,
      show List.range 293 = [0, 1, 2] ++ (List.range 290).map (· + 3) from list_range_split 3 290,
      List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, hf0, hf1, hf2]; rfl
  refine ⟨?_, ?_, ?_⟩ <;> (apply mordellSBoxPerm_eq_of_naturalSBoxBytes_getElem?; rw [hbytes]; rfl)

/-- End-to-end round-trip decryption (under both `triadTraceSumAbs` and `triadTracePrinted`) and
joint intended-domain non-vacuity witness on `examplePlainImage`, `exampleTriadsList`, $p = 293$,
and $t = 2$. -/
theorem mordellTriadDecrypt_mordellTriadEncrypt_examplePlainImage :
    (mordellCurve 293 247).IsElliptic ∧
      (∀ Δ ∈ exampleTriadsList, Δ.triad.IsQuasiResonant 1000) ∧
      mordellTriadDecrypt triadTraceSumAbs exampleTriadsList exampleTriadsList_length
        293 (by norm_num) (by norm_num) 2 2589
        (mordellTriadEncrypt triadTraceSumAbs exampleTriadsList exampleTriadsList_length
          293 (by norm_num) (by norm_num) 2 examplePlainImage) = examplePlainImage ∧
      mordellTriadDecrypt triadTracePrinted exampleTriadsList exampleTriadsList_length
        293 (by norm_num) (by norm_num) 2 2589
        (mordellTriadEncrypt triadTracePrinted exampleTriadsList exampleTriadsList_length
          293 (by norm_num) (by norm_num) 2 examplePlainImage) = examplePlainImage := by
  refine ⟨mordellCurve_293_247_isElliptic,
    fun Δ hΔ ↦ (mem_exampleTriadsList_admissible_and_quasiResonant hΔ).2.2, ?_, ?_⟩ <;>
    (rw [← imagePixelSum_examplePlainImage]
     exact mordellTriadDecrypt_mordellTriadEncrypt _ exampleTriadsList exampleTriadsList_length
       293 (by norm_num) (by norm_num) 2 examplePlainImage)

/-! ### Statistical, Differential, and Key-Space Security Metrics -/

/-- Base-$2$ Shannon entropy expands as $\sum_x -p(x) \log_2 p(x)$. -/
theorem shannonEntropyBits_eq_sum {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropyBits p = ∑ x : α, -(p x).toReal * Real.logb 2 (p x).toReal := by
  rw [shannonEntropyBits_def, InformationTheory.pmfShannonEntropyReal_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog, Real.logb]; ring

/-- Base-$2$ Shannon entropy of a probability mass function on a finite type is nonnegative. -/
theorem shannonEntropyBits_nonneg {α : Type*} [Fintype α] (p : PMF α) :
    0 ≤ shannonEntropyBits p := by
  rw [shannonEntropyBits_def]
  exact div_nonneg (InformationTheory.pmfShannonEntropyReal_nonneg p) (Real.log_pos one_lt_two).le

/-- Base-$2$ Shannon entropy on a finite alphabet $\alpha$ is at most $\log_2 |\alpha|$. -/
theorem shannonEntropyBits_le_logb_card {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropyBits p ≤ Real.logb 2 (Fintype.card α) := by
  rw [shannonEntropyBits_def, Real.logb]
  exact div_le_div_of_nonneg_right (InformationTheory.pmfShannonEntropyReal_le_log_card p)
    (Real.log_pos one_lt_two).le

/-- Base-$2$ Shannon entropy attains $\log_2 |\alpha|$ on a nonempty finite alphabet $\alpha$ if and
only if $p$ is the uniform distribution `PMF.uniformFintype α`. -/
theorem shannonEntropyBits_eq_logb_card_iff {α : Type*} [Fintype α] [Nonempty α] (p : PMF α) :
    shannonEntropyBits p = Real.logb 2 (Fintype.card α) ↔ p = PMF.uniformFintype α := by
  rw [shannonEntropyBits_def, Real.logb, div_left_inj₀ (Real.log_pos one_lt_two).ne',
    InformationTheory.pmfShannonEntropyReal_eq_log_card_iff]

/-- The uniform distribution over $256$ gray levels `ZMod 256` has base-$2$ Shannon entropy equal
to $8$ bits. -/
theorem shannonEntropyBits_uniform_byte :
    shannonEntropyBits (PMF.uniformFintype (ZMod 256)) = 8 := by
  rw [(shannonEntropyBits_eq_logb_card_iff (PMF.uniformFintype (ZMod 256))).mpr rfl,
    ZMod.card, show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num

/-- For square-integrable real random variables under a finite measure, the Pearson correlation
coefficient lies in $[-1, 1]$ and equals $\mathrm{cov}(X, Y) / (\sqrt{\mathrm{Var}(X)}
\sqrt{\mathrm{Var}(Y)})$. -/
theorem pearsonCorr_mem_Icc_and_eq {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : MeasureTheory.MemLp X 2 μ) (hY : MeasureTheory.MemLp Y 2 μ) :
    ProbabilityTheory.pearsonCorr X Y μ ∈ Set.Icc (-1) 1 ∧
      ProbabilityTheory.pearsonCorr X Y μ = cov[X, Y; μ] / (√Var[X; μ] * √Var[Y; μ]) :=
  ⟨ProbabilityTheory.pearsonCorr_mem_Icc hX hY, ProbabilityTheory.pearsonCorr_def X Y μ⟩

/-- Number of Pixels Change Rate `imageNPCR` is nonnegative for all $m \times n$ images. -/
theorem imageNPCR_nonneg {m n : ℕ} (C₁ C₂ : Matrix (Fin m) (Fin n) (ZMod 256)) :
    0 ≤ imageNPCR C₁ C₂ := by
  rw [imageNPCR_def]
  refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_) (by positivity)
  split_ifs <;> norm_num

/-- Number of Pixels Change Rate `imageNPCR` is at most $1$ for all $m \times n$ images. -/
theorem imageNPCR_le_one {m n : ℕ} (C₁ C₂ : Matrix (Fin m) (Fin n) (ZMod 256)) :
    imageNPCR C₁ C₂ ≤ 1 := by
  rw [imageNPCR_def]; refine div_le_one_of_le₀ ?_ (by positivity)
  calc (∑ u : Fin m, ∑ v : Fin n, if C₁ u v = C₂ u v then (0 : ℝ) else 1)
      ≤ ∑ _u : Fin m, ∑ _v : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = (m : ℝ) * (n : ℝ) := by simp

/-- `imageNPCR C₁ C₂ = 0` holds if and only if the two images $C_1$ and $C_2$ are identical. -/
theorem imageNPCR_eq_zero_iff {m n : ℕ} (C₁ C₂ : Matrix (Fin m) (Fin n) (ZMod 256)) :
    imageNPCR C₁ C₂ = 0 ↔ C₁ = C₂ := by
  rw [imageNPCR_def]; refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext u v
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by have := u.isLt; omega)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := v.isLt; omega)
  have hsum : (∑ i : Fin m, ∑ j : Fin n, if C₁ i j = C₂ i j then (0 : ℝ) else 1) = 0 :=
    (div_eq_zero_iff.mp h).resolve_right (mul_pos hm hn).ne'
  have hrow : (∑ j : Fin n, if C₁ u j = C₂ u j then (0 : ℝ) else 1) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> norm_num).mp hsum u (Finset.mem_univ u)
  have hcell : (if C₁ u v = C₂ u v then (0 : ℝ) else 1) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by split_ifs <;> norm_num).mp hrow v
      (Finset.mem_univ v)
  split_ifs at hcell with hEq; · exact hEq
  norm_num at hcell

/-- Unified Average Changing Intensity `imageUACI` is nonnegative for all $m \times n$ images. -/
theorem imageUACI_nonneg {m n : ℕ} (C₁ C₂ : Matrix (Fin m) (Fin n) (ZMod 256)) :
    0 ≤ imageUACI C₁ C₂ := by
  rw [imageUACI_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (by positivity)

/-- Unified Average Changing Intensity `imageUACI` is at most $1$ for all $m \times n$ images. -/
theorem imageUACI_le_one {m n : ℕ} (C₁ C₂ : Matrix (Fin m) (Fin n) (ZMod 256)) :
    imageUACI C₁ C₂ ≤ 1 := by
  rw [imageUACI_def]; refine div_le_one_of_le₀ ?_ (by positivity)
  have hcell : ∀ a b : ZMod 256, |(a.val : ℝ) - (b.val : ℝ)| ≤ 255 := fun a b ↦ by
    have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
    have ha1 : (a.val : ℝ) ≤ 255 := by exact_mod_cast Nat.le_sub_one_of_lt (ZMod.val_lt a)
    have hb1 : (b.val : ℝ) ≤ 255 := by exact_mod_cast Nat.le_sub_one_of_lt (ZMod.val_lt b)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc (∑ u : Fin m, ∑ v : Fin n, |((C₁ u v).val : ℝ) - ((C₂ u v).val : ℝ)|)
      ≤ ∑ _u : Fin m, ∑ _v : Fin n, (255 : ℝ) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hcell (C₁ u v) (C₂ u v)
    _ = 255 * (m : ℝ) * (n : ℝ) := by simp [mul_comm, mul_left_comm]

/-- Expected single-pixel indicator change rate over independent uniform draws on `Fin N`. -/
def uniformPixelExpectedNPCR (N : ℕ) : ℚ :=
  (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℚ) else 1) / ((N : ℚ) * (N : ℚ))

lemma uniformPixelExpectedNPCR_def (N : ℕ) : uniformPixelExpectedNPCR N =
    (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℚ) else 1) / ((N : ℚ) * (N : ℚ)) := by rfl

/-- Number of off-diagonal pairs in `Fin N × Fin N` equals $N (N - 1)$ in $\mathbb{Q}$. -/
theorem sum_fin_ite_ne_eq (N : ℕ) :
    (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℚ) else 1) = (N : ℚ) * ((N : ℚ) - 1) := by
  have hrow : ∀ i : Fin N, (∑ j : Fin N, if i = j then (0 : ℚ) else 1) = (N : ℚ) - 1 := fun i ↦ by
    have hsplit : ∀ j : Fin N,
        (if i = j then (0 : ℚ) else 1) = 1 - (if i = j then (1 : ℚ) else 0) := fun j ↦ by
      split_ifs <;> ring
    simp_rw [hsplit]; rw [Finset.sum_sub_distrib]; simp
  simp_rw [hrow]; simp; ring

/-- Closed-form uniform single-pixel expected NPCR $(N - 1) / N$ for $N \ge 1$. -/
theorem uniformPixelExpectedNPCR_eq {N : ℕ} (hN : 1 ≤ N) :
    uniformPixelExpectedNPCR N = ((N : ℚ) - 1) / (N : ℚ) := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [uniformPixelExpectedNPCR_def, sum_fin_ite_ne_eq, mul_div_mul_left _ _ hN0]

private def zmodEquivFin (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun a := ⟨a.val, ZMod.val_lt a⟩
  invFun i := (i.val : ZMod N)
  left_inv a := ZMod.natCast_zmod_val a
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

/-- Exact uniform $8$-bit expected NPCR $255 / 256$ over `ZMod 256` and $10^{-6}$ proximity to
$0.996094$. -/
theorem expectedByteNPCR_eq :
    (∑ a : ZMod 256, ∑ b : ZMod 256, if a = b then (0 : ℚ) else 1) / (256 * 256) = 255 / 256 ∧
      |(255 / 256 : ℚ) - 996094 / 1000000| < 1 / 10 ^ 6 := by
  have hsum : (∑ a : ZMod 256, ∑ b : ZMod 256, if a = b then (0 : ℚ) else 1) =
      ∑ i : Fin 256, ∑ j : Fin 256, if i = j then (0 : ℚ) else 1 := by
    rw [← (zmodEquivFin 256).sum_comp]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← (zmodEquivFin 256).sum_comp]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [(zmodEquivFin 256).injective.eq_iff]
  rw [hsum, sum_fin_ite_ne_eq]; norm_num

/-- Expected single-pixel normalized intensity change over independent uniform draws on `Fin N`. -/
def uniformPixelExpectedUACI (N : ℕ) : ℚ :=
  (∑ i : Fin N, ∑ j : Fin N, |(i.val : ℚ) - (j.val : ℚ)|) / (((N : ℚ) - 1) * (N : ℚ) * (N : ℚ))

lemma uniformPixelExpectedUACI_def (N : ℕ) : uniformPixelExpectedUACI N =
    (∑ i : Fin N, ∑ j : Fin N, |(i.val : ℚ) - (j.val : ℚ)|) /
      (((N : ℚ) - 1) * (N : ℚ) * (N : ℚ)) := by rfl

private lemma two_mul_sum_range_sub (N : ℕ) :
    2 * (∑ i ∈ Finset.range N, ((N : ℤ) - (i : ℤ))) = (N : ℤ) * ((N : ℤ) + 1) := by
  have hlin : ∀ M : ℕ, 2 * (∑ i ∈ Finset.range M, (i : ℤ)) = (M : ℤ) * ((M : ℤ) - 1) := fun M ↦ by
    induction M with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, hlin N]
  ring

/-- Exact closed form $3 \sum_{i, j < N} |i - j| = N(N^2 - 1)$ over $\mathbb{Z}$. -/
theorem three_mul_sum_range_abs_sub_eq (N : ℕ) :
    3 * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, |(i : ℤ) - (j : ℤ)|) =
      (N : ℤ) * ((N : ℤ) ^ 2 - 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hb₁ : (∑ i ∈ Finset.range k, |(i : ℤ) - (k : ℤ)|) =
        ∑ i ∈ Finset.range k, ((k : ℤ) - (i : ℤ)) := Finset.sum_congr rfl fun i hi ↦ by
      have hik : (i : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr (Nat.le_of_lt (Finset.mem_range.mp hi))
      rw [abs_of_nonpos (by linarith)]; ring
    have hb₂ : (∑ j ∈ Finset.range k, |(k : ℤ) - (j : ℤ)|) =
        ∑ j ∈ Finset.range k, ((k : ℤ) - (j : ℤ)) := Finset.sum_congr rfl fun j hj ↦ by
      have hjk : (j : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr (Nat.le_of_lt (Finset.mem_range.mp hj))
      exact abs_of_nonneg (by linarith)
    have hexpand :
        (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), |(i : ℤ) - (j : ℤ)|) =
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, |(i : ℤ) - (j : ℤ)|) +
            2 * (∑ i ∈ Finset.range k, ((k : ℤ) - (i : ℤ))) := by
      rw [Finset.sum_range_succ]; simp_rw [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib, hb₁, hb₂, sub_self, abs_zero, add_zero]; ring
    rw [hexpand, mul_add, ih, two_mul_sum_range_sub k, Nat.cast_add, Nat.cast_one]; ring

private lemma three_mul_sum_fin_abs_sub_rat (N : ℕ) :
    3 * (∑ i : Fin N, ∑ j : Fin N, |(i.val : ℚ) - (j.val : ℚ)|) =
      (N : ℚ) * ((N : ℚ) ^ 2 - 1) := by
  have hcast : (∑ i : Fin N, ∑ j : Fin N, |(i.val : ℚ) - (j.val : ℚ)|) =
      ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, |(i : ℤ) - (j : ℤ)| : ℤ) : ℚ) := by
    rw [Fin.sum_univ_eq_sum_range fun i ↦ ∑ j : Fin N, |(i : ℚ) - (j.val : ℚ)|, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range fun j ↦ |(i : ℚ) - (j : ℚ)|, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rw [hcast, ← Int.cast_ofNat 3, ← Int.cast_mul, three_mul_sum_range_abs_sub_eq]
  push_cast; rfl

/-- Closed-form uniform single-pixel expected UACI $(N + 1) / (3 N)$ for $N \ge 2$. -/
theorem uniformPixelExpectedUACI_eq {N : ℕ} (hN : 2 ≤ N) :
    uniformPixelExpectedUACI N = ((N : ℚ) + 1) / (3 * (N : ℚ)) := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show N ≠ 1 by omega))
  have hsum := three_mul_sum_fin_abs_sub_rat N
  rw [uniformPixelExpectedUACI_def, div_eq_div_iff (mul_ne_zero (mul_ne_zero hN1 hN0) hN0)
    (mul_ne_zero (by norm_num) hN0)]
  linear_combination ((N : ℚ) * hsum)

/-- Exact uniform $8$-bit expected UACI $257 / 768$ over `ZMod 256` and $10^{-6}$ proximity to
$0.334635$. -/
theorem expectedByteUACI_eq :
    (∑ a : ZMod 256, ∑ b : ZMod 256, |(a.val : ℚ) - (b.val : ℚ)|) / (255 * 256 * 256) =
        257 / 768 ∧
      |(257 / 768 : ℚ) - 334635 / 1000000| < 1 / 10 ^ 6 := by
  have hsum : (∑ a : ZMod 256, ∑ b : ZMod 256, |(a.val : ℚ) - (b.val : ℚ)|) =
      ∑ i : Fin 256, ∑ j : Fin 256, |(i.val : ℚ) - (j.val : ℚ)| := by
    rw [← (zmodEquivFin 256).sum_comp]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← (zmodEquivFin 256).sum_comp]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have h3 := three_mul_sum_fin_abs_sub_rat 256; norm_num at h3
  rw [hsum]
  exact ⟨by rw [div_eq_iff (by norm_num)]; linarith, by norm_num⟩

/-- Ten $28$-bit secret key parameters form a key space `Fin 10 → Fin (2 ^ 28)` of exact
cardinality $2^{280}$. -/
theorem card_tenParamKeySpace : Fintype.card (Fin 10 → Fin (2 ^ 28)) = 2 ^ 280 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]

/-- The ten-parameter $28$-bit key space `Fin 10 → Fin (2 ^ 28)` strictly exceeds the $2^{128}$
brute-force security threshold. -/
theorem two_pow_128_lt_card_tenParamKeySpace :
    2 ^ 128 < Fintype.card (Fin 10 → Fin (2 ^ 28)) := by
  rw [card_tenParamKeySpace, Nat.pow_lt_pow_iff_right Nat.one_lt_two]; omega

end Papers.arxiv_2003_03394
