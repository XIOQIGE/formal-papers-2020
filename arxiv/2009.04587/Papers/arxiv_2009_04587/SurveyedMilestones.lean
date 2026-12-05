/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadesh Neupane, "A brief history on
   Homomorphic learning: A privacy-focused approach to machine learning", arXiv:2009.04587,
   https://arxiv.org/abs/2009.04587. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

import CslibFrontier.Crypto.Computational.GGM.Security
import CslibFrontier.Crypto.Computational.GoldwasserMicali
import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Bootstrapping
import CslibFrontier.Crypto.Computational.Homomorphic.GSW.FullyHomomorphic
import CslibFrontier.Crypto.Computational.Homomorphic.Refresh
import CslibFrontier.Crypto.Computational.RSATrapdoor
import CslibFrontier.Privacy.DifferentialPrivacy.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

/-!
# Surveyed Cryptographic Milestones (`arXiv:2009.04587`)

Formalizes the multiplicative homomorphism property of RSA (`main.tex:L285`) on canonical
`Cslib.Crypto.RSADesc` / `Cslib.Crypto.rsaEval` carriers, and provides 1:1 references in
`namespace Papers.arxiv_2009_04587` to the canonical upstream `CslibFrontier` formalizations
of the historical milestones surveyed in Aadesh Neupane, *"A brief history on Homomorphic
learning: A privacy-focused approach to machine learning"* (`arXiv:2009.04587`):

* **RSA multiplicative homomorphism** (`main.tex:L285`, Rivest–Shamir–Adleman 1978):
  `rsaEval_mul_eq`, `rsaEval_mul_modEq`, `rsaEval_list_prod_modEq`, `rsaInvert_mul_rsaEval`,
  `rsaInvert_prod_rsaEval`, and `rsa_multiplicative_homomorphism_witness`.
* **Goldwasser–Micali probabilistic encryption & multi-bit IND-CPA** (`main.tex:L171`,
  Goldwasser–Micali 1984): `goldwasserMicali_decrypt_encrypt`,
  `goldwasserMicali_decrypt_mulCiphertexts`, `goldwasserMicali_multibit_indcpa`.
* **Goldreich–Goldwasser–Micali PRG-to-PRF transformation** (`main.tex:L176`,
  Goldreich–Goldwasser–Micali 1986): `ggm_prg_to_prf`, `ggm_exists_prf`.
* **Gentry's bootstrapping theorem (bootstrappable SHE → FHE) & LWE-based FHE**
  (`main.tex:L289-L291`, Gentry 2009): `gentry_decrypt_refresh`, `gentry_decrypt_refreshNand`,
  `gentry_bootstrapping_fhe`, `gsw_fhe_from_decisionLWE`.
* **Differential privacy & post-processing** (`main.tex:L341`, Dwork–Roth 2014):
  `DifferentiallyPrivate`, `differentiallyPrivate_postprocessing`.
-/

namespace Papers.arxiv_2009_04587

open Cslib Cslib.Crypto Cslib.Crypto.Homomorphic Cslib.Privacy
open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-! ### RSA multiplicative homomorphism (`main.tex:L285`) -/

/-- **RSA multiplicative homomorphism (exact modular equality, `main.tex:L285`)**:
multiplying two RSA ciphertexts modulo `N` equals the RSA encryption of the product
of their plaintexts. -/
theorem rsaEval_mul_eq (N e x y : ℕ) :
    (rsaEval N e x * rsaEval N e y) % N = rsaEval N e (x * y) := by
  simp only [rsaEval, Nat.mul_mod, Nat.mod_mod, mul_pow]

/-- **RSA multiplicative homomorphism (congruence form, `main.tex:L285`)**:
`rsaEval N e x * rsaEval N e y ≡ rsaEval N e (x * y) [MOD N]`. -/
theorem rsaEval_mul_modEq (N e x y : ℕ) :
    rsaEval N e x * rsaEval N e y ≡ rsaEval N e (x * y) [MOD N] := by
  rw [Nat.ModEq, rsaEval_mul_eq, rsaEval, Nat.mod_mod]

/-- **RSA finite-product homomorphism (`main.tex:L285`)**:
the product of any finite list of RSA ciphertexts is congruent modulo `N` to the RSA
encryption of the product of the underlying plaintexts. -/
theorem rsaEval_list_prod_modEq (N e : ℕ) (xs : List ℕ) :
    (xs.map (rsaEval N e)).prod ≡ rsaEval N e xs.prod [MOD N] := by
  induction xs with
  | nil =>
    simp [rsaEval, Nat.ModEq]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (Nat.ModEq.mul_left (rsaEval N e x) ih).trans (rsaEval_mul_modEq N e x xs.prod)

/-- **RSA decryption of a ciphertext product (`main.tex:L285`)**:
for any valid RSA key `desc` and plaintexts `x, y` with `x * y < desc.modulus`,
decrypting the modular product of their RSA ciphertexts recovers `x * y`. -/
theorem rsaInvert_mul_rsaEval (desc : RSADesc) {x y : ℕ} (hxy : x * y < desc.modulus) :
    rsaInvert desc.modulus desc.d
      ((rsaEval desc.modulus desc.e x * rsaEval desc.modulus desc.e y) % desc.modulus) =
      x * y := by
  rw [rsaEval_mul_eq]
  exact rsaInvert_rsaEval desc hxy

/-- **RSA decryption of an arbitrary finite ciphertext product (`main.tex:L285`)**:
for any valid RSA key `desc` and finite list `xs` of plaintexts with `xs.prod < desc.modulus`,
decrypting the modular product of their RSA ciphertexts recovers `xs.prod`. -/
theorem rsaInvert_prod_rsaEval (desc : RSADesc) {xs : List ℕ} (hxs : xs.prod < desc.modulus) :
    rsaInvert desc.modulus desc.d
      ((xs.map (rsaEval desc.modulus desc.e)).prod % desc.modulus) = xs.prod := by
  have hmod : (xs.map (rsaEval desc.modulus desc.e)).prod % desc.modulus =
      rsaEval desc.modulus desc.e xs.prod := by
    have h := rsaEval_list_prod_modEq desc.modulus desc.e xs
    rw [Nat.ModEq, rsaEval, Nat.mod_mod] at h
    exact h
  rw [hmod]
  exact rsaInvert_rsaEval desc hxs

/-- Concrete non-degenerate witness of RSA multiplicative homomorphism (`p = 5`, `q = 11`,
`N = 55`, `e = 3`, `d = 27`, plaintexts `[2, 3, 7]` with product `42 < 55`). -/
theorem rsa_multiplicative_homomorphism_witness :
    ∃ desc : RSADesc,
      desc.modulus = 55 ∧
      rsaInvert desc.modulus desc.d
        (([2, 3, 7].map (rsaEval desc.modulus desc.e)).prod % desc.modulus) = 42 := by
  let desc : RSADesc :=
    { p := 5
      q := 11
      e := 3
      d := 27
      hp := by decide
      hq := by decide
      hpq := by decide
      he := by decide
      hed := by decide }
  refine ⟨desc, by decide, ?_⟩
  simpa using rsaInvert_prod_rsaEval desc (xs := [2, 3, 7]) (by decide)

/-! ### Goldwasser–Micali probabilistic encryption (`main.tex:L171`) -/

/-- Perfect correctness of Goldwasser–Micali probabilistic bit encryption (`main.tex:L171`),
referencing `Cslib.Crypto.GoldwasserMicali.decrypt_encrypt`. -/
theorem goldwasserMicali_decrypt_encrypt {gen : ℕ → ProbComp GoldwasserMicali.KeyDesc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (GoldwasserMicali.keyGen gen n)).support)
    (m : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (GoldwasserMicali.encrypt n keys.1 m)).support) :
    GoldwasserMicali.decrypt keys.2 ct = m :=
  GoldwasserMicali.decrypt_encrypt hkeys m hct

/-- Homomorphic XOR of Goldwasser–Micali ciphertexts under modular multiplication
(`main.tex:L171`), referencing `Cslib.Crypto.GoldwasserMicali.decrypt_mulCiphertexts`. -/
theorem goldwasserMicali_decrypt_mulCiphertexts {gen : ℕ → ProbComp GoldwasserMicali.KeyDesc}
    {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (GoldwasserMicali.keyGen gen n)).support)
    {b₁ b₂ : Bool} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (GoldwasserMicali.encrypt n keys.1 b₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (GoldwasserMicali.encrypt n keys.1 b₂)).support) :
    GoldwasserMicali.decrypt keys.2 (GoldwasserMicali.mulCiphertexts keys.1 ct₁ ct₂) =
      (b₁ ^^ b₂) :=
  GoldwasserMicali.decrypt_mulCiphertexts hkeys hct₁ hct₂

/-- Multi-bit IND-CPA security of independent bit-by-bit Goldwasser–Micali encryption
under the quadratic residuosity assumption (`main.tex:L171`), referencing
`Cslib.Crypto.GoldwasserMicali.indistinguishable_publicKeyWordGame`. -/
theorem goldwasserMicali_multibit_indcpa {maxLen : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    {setup : ℕ → PMF ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard setup) :
    Game.Indistinguishable
      (fun adversary n =>
        GoldwasserMicali.publicKeyWordGame maxLen (GoldwasserMicali.publicKeyLaw setup n)
          adversary false n)
      (fun adversary n =>
        GoldwasserMicali.publicKeyWordGame maxLen (GoldwasserMicali.publicKeyLaw setup n)
          adversary true n)
      Encryption.WordAdversary.IsPPT :=
  GoldwasserMicali.indistinguishable_publicKeyWordGame hmax hsize hQR

/-! ### Goldreich–Goldwasser–Micali PRG-to-PRF construction (`main.tex:L176`) -/

/-- GGM construction of a pseudorandom function from a length-doubling pseudorandom generator
(`main.tex:L176`), referencing `Cslib.Crypto.PseudorandomGenerator.ggm`. -/
theorem ggm_prg_to_prf {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n) :
    PseudorandomFunction (GGM.eval generator) :=
  PseudorandomGenerator.ggm hgenerator hdouble

/-- Existence of a uniform pseudorandom function from any uniform pseudorandom generator
(`main.tex:L176`), referencing `Cslib.Crypto.PseudorandomGenerator.exists_pseudorandomFunction`. -/
theorem ggm_exists_prf {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) :
    ∃ family : List Bool → List Bool → List Bool, PseudorandomFunction family :=
  PseudorandomGenerator.exists_pseudorandomFunction hgenerator

/-! ### Gentry's bootstrapping theorem & FHE (`main.tex:L289-L291`, `gentry2009fully`) -/

/-- Correctness of Gentry's ciphertext refresh (`Recrypt`, `main.tex:L291`), referencing
`Cslib.Crypto.Homomorphic.Scheme.decrypt_refresh`. -/
theorem gentry_decrypt_refresh {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hD : Scheme.Bootstrappable D)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support)
    (sk ciphertext : List Bool) (hsk : sk.length = secretWidth n)
    (hc : ciphertext.length = ciphertextWidth n) (encryptedKey : List (List Bool))
    (hek : E.FreshInputs n keys.1 sk encryptedKey) (result : List Bool)
    (hresult : result ∈ (ProbComp.eval
      (Scheme.refresh D n keys.1 encryptedKey ciphertext)).support) :
    E.decrypt n keys.2 result = E.decrypt n sk ciphertext :=
  Scheme.decrypt_refresh D hE hD n keys hkeys sk ciphertext hsk hc encryptedKey hek result hresult

/-- Correctness of Gentry's refreshed NAND gate (`main.tex:L291`), referencing
`Cslib.Crypto.Homomorphic.Scheme.decrypt_refreshNand`. -/
theorem gentry_decrypt_refreshNand {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hD : Scheme.Bootstrappable D)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support)
    (sk first second : List Bool) (hsk : sk.length = secretWidth n)
    (hfirst : first.length = ciphertextWidth n) (hsecond : second.length = ciphertextWidth n)
    (encryptedKey : List (List Bool)) (hek : E.FreshInputs n keys.1 sk encryptedKey)
    (result : List Bool)
    (hresult : result ∈ (ProbComp.eval
      (Scheme.refreshNand D n keys.1 encryptedKey first second)).support) :
    E.decrypt n keys.2 result = !(E.decrypt n sk first && E.decrypt n sk second) :=
  Scheme.decrypt_refreshNand D hE hD n keys hkeys sk first second hsk hfirst hsecond
    encryptedKey hek result hresult

/-- **Gentry's bootstrapping theorem (`main.tex:L289-L291`, `gentry2009fully`)**:
a correct, fixed-width, bootstrappable, IND-CPA, circular-secure somewhat homomorphic
encryption scheme yields a compact, efficient, IND-CPA fully homomorphic encryption scheme
for all finite Boolean circuits (`Cslib.Crypto.Homomorphic.FixedKey.fullyHomomorphic`). -/
theorem gentry_bootstrapping_fhe {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hboot : Scheme.Bootstrappable D)
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hcircular : Encryption.CircularSecure E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    (hevaluate : IsPPTOn
      (encPair encUnary (encPair encBits (encPair (Boolean.encCircuit 1) (encList encBits))))
      encBits (fun (n, pk, C, cts) => E.evaluate n pk C cts))
    (hD : ComputableInPolyTime
      (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
      encUnary (Boolean.encCircuit 1)) :
    let F := FixedKey.scheme D
    F.Correct ∧
      (∀ n c, F.permitted n c) ∧
      F.FixedWidth secretWidth ciphertextWidth ∧
      PolynomiallyBounded secretWidth ∧ PolynomiallyBounded ciphertextWidth ∧
      PolynomiallyBounded (fun n => ((FixedKey.decryptionCircuits D).circuit n).size) ∧
      IsPPTOn encUnary (encPair encBits encBits) F.keyGen ∧
      IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
        (fun (n, pk, bit) => F.encrypt n pk bit) ∧
      ComputableInPolyTime
        (fun ((n, sk, c) : ℕ × List Bool × List Bool) => F.decrypt n sk c)
        (encPair encUnary (encPair encBits encBits)) encBool ∧
      IsPPTOn
        (encPair encUnary (encPair encBits (encPair (Boolean.encCircuit 1) (encList encBits))))
        encBits (fun (n, pk, C, cts) => F.evaluate n pk C cts) ∧
      Encryption.INDCPA F.keyGen F.encrypt :=
  FixedKey.fullyHomomorphic D hE hwidth hboot hsecure hcircular hkeyGen hencrypt hevaluate hD

/-- Concrete lattice-based FHE instantiation (GSW under Decision LWE and circular security,
`main.tex:L289-L291`, `L325`), referencing
`Cslib.Crypto.Homomorphic.GSW.DepthParameters.fullyHomomorphic_of_decisionLWE_of_circularSecure`. -/
theorem gsw_fhe_from_decisionLWE
    (hLWE : DecisionLWE GSW.Parameters.dimension GSW.DepthParameters.samples
      GSW.DepthParameters.width
      (fun k => LWE.noiseLaw (GSW.DepthParameters.width k) (GSW.Parameters.noise k)))
    (hcircular : Encryption.CircularSecure GSW.DepthParameters.scheme.keyGen
      GSW.DepthParameters.scheme.encrypt) :
    (FixedKey.scheme GSW.DepthParameters.decryptionCircuits).Correct ∧
      (∀ k c, (FixedKey.scheme GSW.DepthParameters.decryptionCircuits).permitted k c) ∧
      (FixedKey.scheme GSW.DepthParameters.decryptionCircuits).FixedWidth
        GSW.DepthParameters.secretWidth GSW.DepthParameters.ciphertextWidth ∧
      PolynomiallyBounded GSW.DepthParameters.secretWidth ∧
      PolynomiallyBounded GSW.DepthParameters.ciphertextWidth ∧
      PolynomiallyBounded
        (fun k =>
          ((FixedKey.decryptionCircuits GSW.DepthParameters.decryptionCircuits).circuit k).size) ∧
      IsPPTOn encUnary (encPair encBits encBits)
        (FixedKey.scheme GSW.DepthParameters.decryptionCircuits).keyGen ∧
      IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
        (fun (n, pk, bit) =>
          (FixedKey.scheme GSW.DepthParameters.decryptionCircuits).encrypt n pk bit) ∧
      ComputableInPolyTime
        (fun ((n, sk, c) : ℕ × List Bool × List Bool) =>
          (FixedKey.scheme GSW.DepthParameters.decryptionCircuits).decrypt n sk c)
        (encPair encUnary (encPair encBits encBits)) encBool ∧
      IsPPTOn
        (encPair encUnary (encPair encBits
          (encPair (Boolean.encCircuit 1) (encList encBits))))
        encBits
        (fun (n, pk, C, cts) =>
          (FixedKey.scheme GSW.DepthParameters.decryptionCircuits).evaluate n pk C cts) ∧
      Encryption.INDCPA
        (FixedKey.scheme GSW.DepthParameters.decryptionCircuits).keyGen
        (FixedKey.scheme GSW.DepthParameters.decryptionCircuits).encrypt :=
  GSW.DepthParameters.fullyHomomorphic_of_decisionLWE_of_circularSecure hLWE hcircular

/-! ### Differential privacy (`main.tex:L341`, `dwork2014algorithmic`) -/

/-- `(ε, δ)`-differential privacy for randomized mechanisms (`main.tex:L341`), aliasing
`Cslib.Privacy.DifferentiallyPrivate`. -/
abbrev DifferentiallyPrivate := @Cslib.Privacy.DifferentiallyPrivate

/-- Post-processing invariance of `(ε, δ)`-differential privacy (`main.tex:L341`,
Dwork–Roth 2014, Proposition 2.1), referencing `Cslib.Privacy.DifferentiallyPrivate.bind`. -/
theorem differentiallyPrivate_postprocessing {D R R' : Type*} {Adj : D → D → Prop}
    {M : D → PMF R} {ε : ℝ} {δ : ENNReal}
    (h : DifferentiallyPrivate Adj M ε δ) (K : R → PMF R') :
    DifferentiallyPrivate Adj (fun x => (M x).bind K) ε δ :=
  Cslib.Privacy.DifferentiallyPrivate.bind h K

end Papers.arxiv_2009_04587
