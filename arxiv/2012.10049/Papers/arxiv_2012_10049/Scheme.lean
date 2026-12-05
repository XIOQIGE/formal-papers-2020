module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puneet Bakshi, Sukumar Nandi, "Privacy
   Enhanced DigiLocker using Ciphertext-Policy Attribute-Based Encryption", arXiv:2012.10049,
   https://arxiv.org/abs/2012.10049. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Crypto.Computational.Pairing
public import Papers.arxiv_2012_10049.AccessTree
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.BilinearMap

/-!
# DigiLocker CP-ABE Scheme, Decryption Correctness, and §5 Formalization Notes (`arXiv:2012.10049`)

This module formalizes Section 4.1 (`main.tex:89-95`) and Section 5 (`main.tex:123-289`) of Puneet
Bakshi and Sukumar Nandi, *Privacy Enhanced DigiLocker using Ciphertext-Policy Attribute-Based
Encryption* (`arXiv:2012.10049`):

* Symmetric prime-order bilinear pairing groups (`SymmetricPairing`), bridged directly from
  `Cslib.Crypto.PairingGroupFamily` when `P.G₁ = P.G₀.self` (`ofPairingGroupFamily`) and inhabited
  concretely for every prime `p` (`zmodSymmetricPairing`).
* `Setup`, `Token Generation` (independent subscriber and issuer partial tokens combined into
  `CTtok_{iv}`), `Encryption` (token re-randomization with `r_{ie}` and hybrid encryption with any
  `Cslib.Crypto.Cipher`), `Key Generation`, and recursive `Decryption` (`DecryptNode` and symmetric
  key / document recovery).
* Full correctness proofs under standard Lean axioms (`decryptLeaf_correct`,
  `decryptSubtree_correct`, `decryptKey_correct`, `decryptHybrid_correct`, and key-redundancy
  `decryptKey_key_redundancy` from `main.tex:251`).
* Compiling counterexamples under standard Lean axioms for two compiled-source discrepancies in
  Section 5:
  1. The missing `r_{ie}` exponent in `C4_y = H(attr(y))^{q_y(0)}` (`main.tex:234, 260-261`),
     which breaks leaf decryption whenever `r_{ie} ≠ 1` (`literal_leaf_decryption_counterexample`).
  2. Combining the independent subscriber secret `r_s` and issuer secret `r_i` into `r_s + r_i`
     via an OR-gate root (`fig:AP`, `main.tex:159`) or 2-of-2 Shamir interpolation at `{1, 2}`
     (`main.tex:265-275`), both of which fail (`or_root_decryption_counterexample`,
     `shamir_and_root_decryption_counterexample`) and are repaired by the additive-AND root
     combiner `A = A_S + A_I`.

## Main definitions

* `Papers.arxiv_2012_10049.SymmetricPairing`,
  `Papers.arxiv_2012_10049.SymmetricPairing.ofPairingGroupFamily`,
  `Papers.arxiv_2012_10049.zmodSymmetricPairing`: symmetric prime-order pairing groups.
* `Papers.arxiv_2012_10049.PublicKey`, `Papers.arxiv_2012_10049.MasterSecretKey`,
  `Papers.arxiv_2012_10049.setupDet`: key generation for AAM (`APK`, `ASK`).
* `Papers.arxiv_2012_10049.PartialToken`, `Papers.arxiv_2012_10049.genPartialToken`,
  `Papers.arxiv_2012_10049.CombinedToken`, `Papers.arxiv_2012_10049.combineTokens`:
  two-party precomputed encryption tokens (`main.tex:187-223`).
* `Papers.arxiv_2012_10049.Ciphertext`, `Papers.arxiv_2012_10049.encryptFromToken`,
  `Papers.arxiv_2012_10049.encryptLiteralFromToken`, `Papers.arxiv_2012_10049.encryptDirect`,
  `Papers.arxiv_2012_10049.HybridCiphertext`, `Papers.arxiv_2012_10049.encryptHybrid`:
  repaired and literal CP-ABE and hybrid ciphertexts (`main.tex:225-237`).
* `Papers.arxiv_2012_10049.AttrPrivateKey`, `Papers.arxiv_2012_10049.keyGenDet`:
  attribute-based private keys (`main.tex:239-251`).
* `Papers.arxiv_2012_10049.decryptLeaf`, `Papers.arxiv_2012_10049.decryptSubtree`,
  `Papers.arxiv_2012_10049.decryptKey`, `Papers.arxiv_2012_10049.decryptHybrid`:
  decryption algorithms (`main.tex:254-289`).

## Main results

* `Papers.arxiv_2012_10049.decryptLeaf_correct`,
  `Papers.arxiv_2012_10049.decryptSubtree_correct`,
  `Papers.arxiv_2012_10049.decryptKey_correct`,
  `Papers.arxiv_2012_10049.decryptHybrid_correct`,
  `Papers.arxiv_2012_10049.decryptKey_key_redundancy`: full decryption correctness and
  key-redundancy monotonicity.
* `Papers.arxiv_2012_10049.literal_leaf_decryption_exact_error`,
  `Papers.arxiv_2012_10049.literal_leaf_decryption_counterexample`,
  `Papers.arxiv_2012_10049.or_root_decryption_counterexample`,
  `Papers.arxiv_2012_10049.shamir_and_root_decryption_counterexample`: compiled-source
  counterexamples for Section 5.
-/

public section

namespace Papers.arxiv_2012_10049

open Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing

/-! ### 1. Symmetric prime-order bilinear pairings (`main.tex:89-95, 127`) -/

/-- A symmetric prime-order bilinear pairing `(G, GT, p, g, gT, e)` (`main.tex:89-95, 127`),
written additively to match `Cslib.Crypto.PairingGroupFamily`: `a • g` represents `g^a`,
`x + y` represents group multiplication `x · y`, and `0` represents the identity `1`. -/
structure SymmetricPairing where
  /-- Prime group order `p`. -/
  order : ℕ
  /-- Primality of `order`. -/
  prime_order : order.Prime
  /-- Source cyclic group `G` of prime order `order`, written additively. -/
  G : Type
  /-- Target cyclic group `GT` of prime order `order`, written additively. -/
  GT : Type
  /-- Additive commutative group structure on `G`. -/
  [addCommGroupG : AddCommGroup G]
  /-- `ZMod order`-module structure on `G`. -/
  [moduleG : Module (ZMod order) G]
  /-- Additive commutative group structure on `GT`. -/
  [addCommGroupGT : AddCommGroup GT]
  /-- `ZMod order`-module structure on `GT`. -/
  [moduleGT : Module (ZMod order) GT]
  /-- Generator `g` of `G`. -/
  gen : G
  /-- Generator `gT = e(g, g)` of `GT`. -/
  genT : GT
  /-- `gen` generates `G` under `ZMod order`-scalar multiplication. -/
  smul_gen_surjective : Function.Surjective fun a : ZMod order => a • gen
  /-- `genT` generates `GT` under `ZMod order`-scalar multiplication (`main.tex:98`). -/
  smul_genT_surjective : Function.Surjective fun a : ZMod order => a • genT
  /-- `gen` is nonzero. -/
  gen_ne_zero : gen ≠ 0
  /-- Non-degeneracy: `gT ≠ 0`. -/
  genT_ne_zero : genT ≠ 0
  /-- Bilinear pairing map `e : G × G → GT`. -/
  pair : G →ₗ[ZMod order] G →ₗ[ZMod order] GT
  /-- Normalization `e(g, g) = gT`. -/
  pair_gen : pair gen gen = genT

namespace SymmetricPairing

variable (E : SymmetricPairing)

/-- Additive commutative group instance on `E.G`. -/
instance instAddCommGroupG : AddCommGroup E.G :=
  E.addCommGroupG

/-- `ZMod E.order`-module instance on `E.G`. -/
instance instModuleG : Module (ZMod E.order) E.G :=
  E.moduleG

/-- Additive commutative group instance on `E.GT`. -/
instance instAddCommGroupGT : AddCommGroup E.GT :=
  E.addCommGroupGT

/-- `ZMod E.order`-module instance on `E.GT`. -/
instance instModuleGT : Module (ZMod E.order) E.GT :=
  E.moduleGT

/-- `E.order` is positive (since it is prime). -/
theorem order_pos : 0 < E.order :=
  E.prime_order.pos

/-- `NeZero E.order` derived from primality. -/
instance instNeZeroOrder : NeZero E.order :=
  ⟨E.prime_order.ne_zero⟩

/-- Bilinearity on scalar multiples: `e(a • u, b • v) = (a * b) • e(u, v)` (`main.tex:92`). -/
theorem pair_smul_smul (a b : ZMod E.order) (u v : E.G) :
    E.pair (a • u) (b • v) = (a * b) • E.pair u v := by
  rw [LinearMap.map_smul₂, map_smul, smul_smul]

/-- Pairing of generator multiples: `e(a • g, b • g) = (a * b) • gT`. -/
theorem pair_smul_gen_smul_gen (a b : ZMod E.order) :
    E.pair (a • E.gen) (b • E.gen) = (a * b) • E.genT := by
  rw [pair_smul_smul, E.pair_gen]

/-- Every bilinear map on a cyclic prime-order group is automatically symmetric:
`e(u, v) = e(v, u)`. -/
theorem pair_comm (u v : E.G) : E.pair u v = E.pair v u := by
  obtain ⟨a, rfl⟩ := E.smul_gen_surjective u
  obtain ⟨b, rfl⟩ := E.smul_gen_surjective v
  rw [E.pair_smul_gen_smul_gen, E.pair_smul_gen_smul_gen, mul_comm]

/-- Scalar multiplication on `E.gen` is injective (since `E.order` is prime and `E.gen ≠ 0`). -/
theorem smul_gen_injective : Function.Injective fun a : ZMod E.order => a • E.gen := by
  have : Fact E.order.Prime := ⟨E.prime_order⟩
  intro a b hab
  dsimp only at hab
  by_contra hne
  have hsub : (a - b) • E.gen = 0 := by rw [sub_smul, hab, sub_self]
  have h0 : E.gen = 0 := by
    calc
      E.gen = (1 : ZMod E.order) • E.gen := (one_smul _ _).symm
      _ = ((a - b)⁻¹ * (a - b)) • E.gen := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
      _ = (a - b)⁻¹ • ((a - b) • E.gen) := mul_smul _ _ _
      _ = 0 := by rw [hsub, smul_zero]
  exact E.gen_ne_zero h0

/-- Scalar multiplication on `E.gen` is bijective (`ZMod E.order ≃ E.G`). -/
theorem smul_gen_bijective : Function.Bijective fun a : ZMod E.order => a • E.gen :=
  ⟨E.smul_gen_injective, E.smul_gen_surjective⟩

/-- Scalar multiplication on `E.genT` is injective (non-degeneracy + prime order). -/
theorem smul_genT_injective : Function.Injective fun a : ZMod E.order => a • E.genT := by
  have : Fact E.order.Prime := ⟨E.prime_order⟩
  intro a b hab
  dsimp only at hab
  by_contra hne
  have hsub : (a - b) • E.genT = 0 := by rw [sub_smul, hab, sub_self]
  have h0 : E.genT = 0 := by
    calc
      E.genT = (1 : ZMod E.order) • E.genT := (one_smul _ _).symm
      _ = ((a - b)⁻¹ * (a - b)) • E.genT := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
      _ = (a - b)⁻¹ • ((a - b) • E.genT) := mul_smul _ _ _
      _ = 0 := by rw [hsub, smul_zero]
  exact E.genT_ne_zero h0

/-- Extract a `SymmetricPairing` from any symmetric `Cslib.Crypto.PairingGroupFamily`
(`P.G₁ = P.G₀.self`) at public parameters `d : P.G₀.Desc`. -/
@[expose] def ofPairingGroupFamily (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    (d : P.G₀.Desc) : SymmetricPairing := by
  cases P with
  | mk G₀ G₁ GT pair pair_gen pairEnc pairEnc_eq pairPPT =>
    dsimp only at hsym
    subst hsym
    exact {
      order := G₀.order d
      prime_order := G₀.prime_order d
      G := G₀.Carrier d
      GT := GT.Carrier d
      addCommGroupG := G₀.addCommGroup d
      moduleG := G₀.module d
      addCommGroupGT := GT.addCommGroup d
      moduleGT := GT.module d
      gen := G₀.generator d
      genT := GT.generator d
      smul_gen_surjective := G₀.smul_generator_surjective d
      smul_genT_surjective := GT.toFamily.smul_generator_surjective d
      gen_ne_zero := G₀.generator_ne_zero d
      genT_ne_zero := GT.generator_ne_zero d
      pair := pair d
      pair_gen := pair_gen d
    }

/-- For a symmetric `PairingGroupFamily`, `ofPairingGroupFamily` uses `P.G₀.Carrier d` as `G`
and `P.GT.Carrier d` as `GT`. -/
theorem ofPairingGroupFamily_order (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    (d : P.G₀.Desc) :
    (ofPairingGroupFamily P hsym d).order = P.G₀.order d := by
  cases P
  dsimp only at hsym
  subst hsym
  rfl

end SymmetricPairing

/-- Concrete non-degenerate symmetric pairing on `(ZMod p, ZMod p)` with multiplication pairing
`e(a, b) = a * b` for any prime `p`. -/
@[expose] def zmodSymmetricPairing (p : ℕ) (hp : p.Prime) : SymmetricPairing where
  order := p
  prime_order := hp
  G := ZMod p
  GT := ZMod p
  gen := 1
  genT := 1
  smul_gen_surjective := fun a => ⟨a, by simp⟩
  smul_genT_surjective := fun a => ⟨a, by simp⟩
  gen_ne_zero := by
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero
  genT_ne_zero := by
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero
  pair := LinearMap.mul (ZMod p) (ZMod p)
  pair_gen := by simp

/-! ### 2. CP-ABE keys, tokens, encryption, and decryption (`main.tex:127-289`) -/

/-- AAM public key `APK = {g^β, e(g, g)^α, G₀, g}` (`main.tex:131`). -/
@[ext] structure PublicKey (E : SymmetricPairing) where
  /-- Public group element `g^β` (`β • g`). -/
  gBeta : E.G
  /-- Public target-group element `e(g, g)^α` (`α • gT`). -/
  eggAlpha : E.GT

/-- AAM master secret key `ASK = {β, g^α}` (`main.tex:130`), with `β ∈ (ZMod p)ˣ` nonzero so that
`1 / β` is well-defined in `KeyGen` (`main.tex:244`). -/
@[ext] structure MasterSecretKey (E : SymmetricPairing) where
  /-- Master secret exponent `β ∈ (ZMod p)ˣ`. -/
  beta : (ZMod E.order)ˣ
  /-- Master secret group element `g^α` (`α • g`). -/
  gAlpha : E.G

/-- Deterministic `Setup` given random `(α, β)` (`main.tex:127-133`). -/
def setupDet (E : SymmetricPairing) (α : ZMod E.order) (β : (ZMod E.order)ˣ) :
    PublicKey E × MasterSecretKey E :=
  (⟨(β : ZMod E.order) • E.gen, α • E.genT⟩, ⟨β, α • E.gen⟩)

/-- `g^β` component of `(setupDet E α β).1`. -/
@[simp] theorem setupDet_pk_gBeta (E : SymmetricPairing) (α : ZMod E.order)
    (β : (ZMod E.order)ˣ) :
    (setupDet E α β).1.gBeta = (β : ZMod E.order) • E.gen := by
  unfold setupDet; rfl

/-- `e(g, g)^α` component of `(setupDet E α β).1`. -/
@[simp] theorem setupDet_pk_eggAlpha (E : SymmetricPairing) (α : ZMod E.order)
    (β : (ZMod E.order)ˣ) :
    (setupDet E α β).1.eggAlpha = α • E.genT := by
  unfold setupDet; rfl

/-- `β` component of `(setupDet E α β).2`. -/
@[simp] theorem setupDet_msk_beta (E : SymmetricPairing) (α : ZMod E.order)
    (β : (ZMod E.order)ˣ) :
    (setupDet E α β).2.beta = β := by
  unfold setupDet; rfl

/-- `g^α` component of `(setupDet E α β).2`. -/
@[simp] theorem setupDet_msk_gAlpha (E : SymmetricPairing) (α : ZMod E.order)
    (β : (ZMod E.order)ˣ) :
    (setupDet E α β).2.gAlpha = α • E.gen := by
  unfold setupDet; rfl

/-- A partial encryption token `CTtok_{I_{iv}}` or `CTtok_{S_{iv}}` (`main.tex:189-208`). -/
structure PartialToken (E : SymmetricPairing) {Attr : Type*} (T : AccessTree Attr) where
  /-- Component `C1 = e(g, g)^{α r}`. -/
  c1 : E.GT
  /-- Component `C2 = g^{β r}`. -/
  c2 : E.G
  /-- Leaf components `(C3_y, C4_y) = (g^{q_y(0)}, H(attr(y))^{q_y(0)})` for all `y ∈ Y`. -/
  leafPairs : LeafShares (E.G × E.G) T

/-- Generate a partial token for access subtree `T` from `APK`, hash `H`, root secret `r`, and
`encPartial` tail randomness `coins` (`main.tex:187-208`). Uses only public parameters `pk`. -/
noncomputable def genPartialToken (E : SymmetricPairing) {Attr : Type*}
    (pk : PublicKey E) (H : Attr → E.G) (T : AccessTree Attr)
    (r : ZMod E.order) (coins : EncPartialCoins (ZMod E.order) T) :
    PartialToken E T :=
  have : Fact E.order.Prime := ⟨E.prime_order⟩
  { c1 := r • pk.eggAlpha
    c2 := r • pk.gBeta
    leafPairs := LeafShares.mapWithAttr (fun a q => (q • E.gen, q • H a))
      (encPartialShares T r coins) }

/-- `c1` component of `genPartialToken`. -/
@[simp] theorem genPartialToken_c1 (E : SymmetricPairing) {Attr : Type*}
    (pk : PublicKey E) (H : Attr → E.G) (T : AccessTree Attr)
    (r : ZMod E.order) (coins : EncPartialCoins (ZMod E.order) T) :
    (genPartialToken E pk H T r coins).c1 = r • pk.eggAlpha := by
  unfold genPartialToken; rfl

/-- `c2` component of `genPartialToken`. -/
@[simp] theorem genPartialToken_c2 (E : SymmetricPairing) {Attr : Type*}
    (pk : PublicKey E) (H : Attr → E.G) (T : AccessTree Attr)
    (r : ZMod E.order) (coins : EncPartialCoins (ZMod E.order) T) :
    (genPartialToken E pk H T r coins).c2 = r • pk.gBeta := by
  unfold genPartialToken; rfl

/-- Leaf shares produced by `genPartialToken`. -/
theorem genPartialToken_leafPairs (E : SymmetricPairing) [Fact E.order.Prime] {Attr : Type*}
    (pk : PublicKey E) (H : Attr → E.G) (T : AccessTree Attr)
    (r : ZMod E.order) (coins : EncPartialCoins (ZMod E.order) T) :
    (genPartialToken E pk H T r coins).leafPairs =
      LeafShares.mapWithAttr (fun a q => (q • E.gen, q • H a))
        (encPartialShares T r coins) := by
  unfold genPartialToken
  rfl

/-- Combined reusable token `CTtok_{iv}` (`main.tex:212-223`) for policy `T = (T_S, T_I)`. -/
structure CombinedToken (E : SymmetricPairing) {Attr : Type*} (T : PolicyTree Attr) where
  /-- Combined component `C1 = C1_S · C1_I`. -/
  c1 : E.GT
  /-- Combined component `C2 = C2_S · C2_I`. -/
  c2 : E.G
  /-- Leaf pairs `(C3_y, C4_y)` for subscriber subtree leaves `y ∈ Y_S`. -/
  subLeaves : LeafShares (E.G × E.G) T.subscriberTree
  /-- Leaf pairs `(C3_y, C4_y)` for issuer subtree leaves `y ∈ Y_I`. -/
  issLeaves : LeafShares (E.G × E.G) T.issuerTree

/-- Combine subscriber and issuer partial tokens into `CTtok_{iv}` (`main.tex:210-223`). -/
def combineTokens {E : SymmetricPairing} {Attr : Type*} {T : PolicyTree Attr}
    (tokS : PartialToken E T.subscriberTree) (tokI : PartialToken E T.issuerTree) :
    CombinedToken E T where
  c1 := tokS.c1 + tokI.c1
  c2 := tokS.c2 + tokI.c2
  subLeaves := tokS.leafPairs
  issLeaves := tokI.leafPairs

/-- Combined reusable token built deterministically from `(α, β)`, `H`, subscriber randomness
`(rS, coinsS)`, and issuer randomness `(rI, coinsI)` (`main.tex:187-223`). -/
noncomputable abbrev combineTokensDet (E : SymmetricPairing) {Attr : Type*}
    (H : Attr → E.G) (T : PolicyTree Attr) (α : ZMod E.order) (β : (ZMod E.order)ˣ)
    (rS rI : ZMod E.order)
    (coinsS : EncPartialCoins (ZMod E.order) T.subscriberTree)
    (coinsI : EncPartialCoins (ZMod E.order) T.issuerTree) : CombinedToken E T :=
  combineTokens
    (genPartialToken E (setupDet E α β).1 H T.subscriberTree rS coinsS)
    (genPartialToken E (setupDet E α β).1 H T.issuerTree rI coinsI)

/-- Subscriber leaf pairs of `combineTokens`. -/
@[simp] theorem combineTokens_subLeaves {E : SymmetricPairing} {Attr : Type*} {T : PolicyTree Attr}
    (tokS : PartialToken E T.subscriberTree) (tokI : PartialToken E T.issuerTree) :
    (combineTokens tokS tokI).subLeaves = tokS.leafPairs := by
  unfold combineTokens; rfl

/-- Issuer leaf pairs of `combineTokens`. -/
@[simp] theorem combineTokens_issLeaves {E : SymmetricPairing} {Attr : Type*} {T : PolicyTree Attr}
    (tokS : PartialToken E T.subscriberTree) (tokI : PartialToken E T.issuerTree) :
    (combineTokens tokS tokI).issLeaves = tokI.leafPairs := by
  unfold combineTokens; rfl

/-- Algebraic identity `main.tex:214-215`: the combined token's `C1` equals
`(α * (r_s + r_i)) • gT`. -/
theorem combineTokens_c1 (E : SymmetricPairing) {Attr : Type*} (H : Attr → E.G)
    (T : PolicyTree Attr) (α : ZMod E.order) (β : (ZMod E.order)ˣ)
    (rS rI : ZMod E.order)
    (coinsS : EncPartialCoins (ZMod E.order) T.subscriberTree)
    (coinsI : EncPartialCoins (ZMod E.order) T.issuerTree) :
    (combineTokens
      (genPartialToken E (setupDet E α β).1 H T.subscriberTree rS coinsS)
      (genPartialToken E (setupDet E α β).1 H T.issuerTree rI coinsI)).c1 =
      (α * (rS + rI)) • E.genT := by
  simp only [combineTokens, genPartialToken, setupDet, smul_smul, ← add_smul]
  congr 1
  ring

/-- Algebraic identity `main.tex:216`: the combined token's `C2` equals
`(β * (r_s + r_i)) • g`. -/
theorem combineTokens_c2 (E : SymmetricPairing) {Attr : Type*} (H : Attr → E.G)
    (T : PolicyTree Attr) (α : ZMod E.order) (β : (ZMod E.order)ˣ)
    (rS rI : ZMod E.order)
    (coinsS : EncPartialCoins (ZMod E.order) T.subscriberTree)
    (coinsI : EncPartialCoins (ZMod E.order) T.issuerTree) :
    (combineTokens
      (genPartialToken E (setupDet E α β).1 H T.subscriberTree rS coinsS)
      (genPartialToken E (setupDet E α β).1 H T.issuerTree rI coinsI)).c2 =
      ((β : ZMod E.order) * (rS + rI)) • E.gen := by
  simp only [combineTokens, genPartialToken, setupDet, smul_smul, ← add_smul]
  congr 1
  ring

/-- CP-ABE ciphertext `CT_{ivw}` encrypting a symmetric key `SK_{ivw} ∈ GT` under policy `T`
(`main.tex:228-237`). -/
@[ext] structure Ciphertext (E : SymmetricPairing) {Attr : Type*} (T : PolicyTree Attr) where
  /-- Masked symmetric key `C1 = e(g, g)^{α r_{ie} (r_s + r_i)} · SK_{ivw}`. -/
  c1 : E.GT
  /-- Re-randomized header `C2 = g^{β r_{ie} (r_s + r_i)}`. -/
  c2 : E.G
  /-- Leaf pairs `(C3_y, C4_y)` for subscriber subtree leaves `y ∈ Y_S`. -/
  subLeaves : LeafShares (E.G × E.G) T.subscriberTree
  /-- Leaf pairs `(C3_y, C4_y)` for issuer subtree leaves `y ∈ Y_I`. -/
  issLeaves : LeafShares (E.G × E.G) T.issuerTree

/-- Repaired CP-ABE encryption from a precomputed combined token `CTtok_{iv}` (`main.tex:225-237`
with the sharp repair `C4_y = r_{ie} • C4_y^{tok} = (r_{ie} * q_y(0)) • H(attr(y))`). -/
def encryptFromToken {E : SymmetricPairing} {Attr : Type*} {T : PolicyTree Attr}
    (tok : CombinedToken E T) (rIe : ZMod E.order) (sk : E.GT) : Ciphertext E T where
  c1 := rIe • tok.c1 + sk
  c2 := rIe • tok.c2
  subLeaves := LeafShares.map (fun p => (rIe • p.1, rIe • p.2)) tok.subLeaves
  issLeaves := LeafShares.map (fun p => (rIe • p.1, rIe • p.2)) tok.issLeaves

/-- `c1` component of `encryptFromToken`. -/
@[simp] theorem encryptFromToken_c1 {E : SymmetricPairing} {Attr : Type*} {T : PolicyTree Attr}
    (tok : CombinedToken E T) (rIe : ZMod E.order) (sk : E.GT) :
    (encryptFromToken tok rIe sk).c1 = rIe • tok.c1 + sk := by
  unfold encryptFromToken; rfl

/-- `c2` component of `encryptFromToken`. -/
@[simp] theorem encryptFromToken_c2 {E : SymmetricPairing} {Attr : Type*} {T : PolicyTree Attr}
    (tok : CombinedToken E T) (rIe : ZMod E.order) (sk : E.GT) :
    (encryptFromToken tok rIe sk).c2 = rIe • tok.c2 := by
  unfold encryptFromToken; rfl

/-- Subscriber leaf pairs of `encryptFromToken`. -/
@[simp] theorem encryptFromToken_subLeaves {E : SymmetricPairing} {Attr : Type*}
    {T : PolicyTree Attr} (tok : CombinedToken E T) (rIe : ZMod E.order) (sk : E.GT) :
    (encryptFromToken tok rIe sk).subLeaves =
      LeafShares.map (fun p => (rIe • p.1, rIe • p.2)) tok.subLeaves := by
  unfold encryptFromToken; rfl

/-- Issuer leaf pairs of `encryptFromToken`. -/
@[simp] theorem encryptFromToken_issLeaves {E : SymmetricPairing} {Attr : Type*}
    {T : PolicyTree Attr} (tok : CombinedToken E T) (rIe : ZMod E.order) (sk : E.GT) :
    (encryptFromToken tok rIe sk).issLeaves =
      LeafShares.map (fun p => (rIe • p.1, rIe • p.2)) tok.issLeaves := by
  unfold encryptFromToken; rfl

/-- Literal CP-ABE encryption matching `main.tex:233-234` verbatim, where `C3_y` is scaled by
`r_{ie}` while `C4_y` omits `r_{ie}`. Retained solely to prove the compiled-source discrepancy
counterexample (`literal_leaf_decryption_counterexample`). -/
def encryptLiteralFromToken {E : SymmetricPairing} {Attr : Type*} {T : PolicyTree Attr}
    (tok : CombinedToken E T) (rIe : ZMod E.order) (sk : E.GT) : Ciphertext E T where
  c1 := rIe • tok.c1 + sk
  c2 := rIe • tok.c2
  subLeaves := LeafShares.map (fun p => (rIe • p.1, p.2)) tok.subLeaves
  issLeaves := LeafShares.map (fun p => (rIe • p.1, p.2)) tok.issLeaves

/-- `c1` component of `encryptLiteralFromToken`. -/
@[simp] theorem encryptLiteralFromToken_c1 {E : SymmetricPairing} {Attr : Type*}
    {T : PolicyTree Attr} (tok : CombinedToken E T) (rIe : ZMod E.order) (sk : E.GT) :
    (encryptLiteralFromToken tok rIe sk).c1 = rIe • tok.c1 + sk := by
  unfold encryptLiteralFromToken; rfl

/-- `c2` component of `encryptLiteralFromToken`. -/
@[simp] theorem encryptLiteralFromToken_c2 {E : SymmetricPairing} {Attr : Type*}
    {T : PolicyTree Attr} (tok : CombinedToken E T) (rIe : ZMod E.order) (sk : E.GT) :
    (encryptLiteralFromToken tok rIe sk).c2 = rIe • tok.c2 := by
  unfold encryptLiteralFromToken; rfl

/-- Subscriber leaf pairs of `encryptLiteralFromToken`. -/
@[simp] theorem encryptLiteralFromToken_subLeaves {E : SymmetricPairing} {Attr : Type*}
    {T : PolicyTree Attr} (tok : CombinedToken E T) (rIe : ZMod E.order) (sk : E.GT) :
    (encryptLiteralFromToken tok rIe sk).subLeaves =
      LeafShares.map (fun p => (rIe • p.1, p.2)) tok.subLeaves := by
  unfold encryptLiteralFromToken; rfl

/-- Issuer leaf pairs of `encryptLiteralFromToken`. -/
@[simp] theorem encryptLiteralFromToken_issLeaves {E : SymmetricPairing} {Attr : Type*}
    {T : PolicyTree Attr} (tok : CombinedToken E T) (rIe : ZMod E.order) (sk : E.GT) :
    (encryptLiteralFromToken tok rIe sk).issLeaves =
      LeafShares.map (fun p => (rIe • p.1, p.2)) tok.issLeaves := by
  unfold encryptLiteralFromToken; rfl

/-- Direct CP-ABE encryption with `r_{ie} = 1` (`main.tex:338`): combines fresh partial tokens for
`r_s` and `r_i` and masks `sk`. -/
noncomputable def encryptDirect (E : SymmetricPairing) {Attr : Type*}
    (pk : PublicKey E) (H : Attr → E.G) (T : PolicyTree Attr)
    (rS rI : ZMod E.order)
    (coinsS : EncPartialCoins (ZMod E.order) T.subscriberTree)
    (coinsI : EncPartialCoins (ZMod E.order) T.issuerTree)
    (sk : E.GT) : Ciphertext E T :=
  encryptFromToken
    (combineTokens
      (genPartialToken E pk H T.subscriberTree rS coinsS)
      (genPartialToken E pk H T.issuerTree rI coinsI))
    1 sk

/-- `encryptDirect` equals `encryptFromToken` with `r_{ie} = 1`. -/
theorem encryptDirect_eq_encryptFromToken (E : SymmetricPairing) {Attr : Type*}
    (pk : PublicKey E) (H : Attr → E.G) (T : PolicyTree Attr)
    (rS rI : ZMod E.order)
    (coinsS : EncPartialCoins (ZMod E.order) T.subscriberTree)
    (coinsI : EncPartialCoins (ZMod E.order) T.issuerTree)
    (sk : E.GT) :
    encryptDirect E pk H T rS rI coinsS coinsI sk =
      encryptFromToken
        (combineTokens
          (genPartialToken E pk H T.subscriberTree rS coinsS)
          (genPartialToken E pk H T.issuerTree rI coinsI))
        1 sk := by
  unfold encryptDirect; rfl

private theorem leafPairs_smul_eq (E : SymmetricPairing) [Fact E.order.Prime] {Attr : Type*}
    (H : Attr → E.G) (T : AccessTree Attr) (rIe r : ZMod E.order)
    (coins : EncPartialCoins (ZMod E.order) T) :
    LeafShares.map (fun p : E.G × E.G => (rIe • p.1, rIe • p.2))
      (LeafShares.mapWithAttr (fun a q => (q • E.gen, q • H a))
        (encPartialShares T r coins)) =
      LeafShares.mapWithAttr (fun a q => (q • E.gen, q • H a))
        (encPartialShares T (rIe * r) (smulEncPartialCoins rIe coins)) := by
  rw [encPartialShares_smul, LeafShares.map_mapWithAttr, LeafShares.mapWithAttr_map]
  refine LeafShares.mapWithAttr_congr (fun a q => ?_) _
  simp only [smul_smul]

/-- Re-randomizing a precomputed combined token by `r_{ie}` under repaired encryption produces the
exact same ciphertext as direct encryption with scaled secrets `(r_{ie} r_s, r_{ie} r_i)` and
scaled tail randomness (`main.tex:226-235`). -/
theorem encryptFromToken_eq_encryptDirect_smul (E : SymmetricPairing) {Attr : Type*}
    (pk : PublicKey E) (H : Attr → E.G) (T : PolicyTree Attr)
    (rS rI rIe : ZMod E.order)
    (coinsS : EncPartialCoins (ZMod E.order) T.subscriberTree)
    (coinsI : EncPartialCoins (ZMod E.order) T.issuerTree)
    (sk : E.GT) :
    encryptFromToken
      (combineTokens
        (genPartialToken E pk H T.subscriberTree rS coinsS)
        (genPartialToken E pk H T.issuerTree rI coinsI))
      rIe sk =
    encryptDirect E pk H T (rIe * rS) (rIe * rI)
      (smulEncPartialCoins rIe coinsS) (smulEncPartialCoins rIe coinsI) sk := by
  have : Fact E.order.Prime := ⟨E.prime_order⟩
  unfold encryptDirect encryptFromToken combineTokens genPartialToken
  have h1 : ∀ {X : AccessTree Attr} (xs : LeafShares (E.G × E.G) X),
      LeafShares.map (fun p : E.G × E.G => (p.1, p.2)) xs = xs := by
    intro X xs
    calc
      LeafShares.map (fun p : E.G × E.G => (p.1, p.2)) xs
        = LeafShares.map id xs :=
          LeafShares.map_congr (fun p => rfl) xs
      _ = xs := LeafShares.map_id xs
  simp only [one_smul, smul_add, smul_smul, one_mul]
  congr 1
  · exact (leafPairs_smul_eq E H T.subscriberTree rIe rS coinsS).trans (h1 _).symm
  · exact (leafPairs_smul_eq E H T.issuerTree rIe rI coinsI).trans (h1 _).symm

/-- Hybrid DigiLocker e-document ciphertext enclosing both the CP-ABE encrypted symmetric key and
the symmetrically encrypted e-document `C5 = {m}_{SK_{ivw}}` (`main.tex:228-237`). -/
structure HybridCiphertext (E : SymmetricPairing) {Attr : Type*}
    (T : PolicyTree Attr) (C : Type) where
  /-- CP-ABE ciphertext encrypting the symmetric key `SK_{ivw}`. -/
  keyCt : Ciphertext E T
  /-- Symmetrically encrypted document `C5 = {m}_{SK_{ivw}}`. -/
  docCt : C

/-- Hybrid DigiLocker encryption using a precomputed token and a symmetric cipher
`sym : Cslib.Crypto.Cipher E.GT M C` (`main.tex:226-237`). -/
def encryptHybrid {E : SymmetricPairing} {Attr : Type*} {T : PolicyTree Attr} {M C : Type}
    (sym : Cipher E.GT M C) (tok : CombinedToken E T) (rIe : ZMod E.order)
    (sk : E.GT) (m : M) : Cslib.ProbComp (HybridCiphertext E T C) := do
  let c5 ← sym.encrypt sk m
  return ⟨encryptFromToken tok rIe sk, c5⟩

/-- Attribute-based private key `ASK_{ID_i, IS_j}` (`main.tex:243-249`). -/
structure AttrPrivateKey (E : SymmetricPairing) (Attr : Type*) where
  /-- Master component `D = g^{(α + r)/β}`. -/
  d : E.G
  /-- Attribute set `S_{ij}` covered by this key. -/
  attrs : Set Attr
  /-- Per-attribute components `(D_j, D'_j) = (g^r · H(j)^{r_j}, g^{r_j})` for `j ∈ attrs`. -/
  comp : Attr → E.G × E.G

/-- Deterministic `KeyGen` (`main.tex:239-249`) given master secrets `(α, β)`, attribute hash `H`,
attribute set `S`, key randomness `r`, and per-attribute randomness `rAttr`. -/
def keyGenDet (E : SymmetricPairing) {Attr : Type*}
    (α : ZMod E.order) (β : (ZMod E.order)ˣ) (H : Attr → E.G)
    (S : Set Attr) (r : ZMod E.order) (rAttr : Attr → ZMod E.order) :
    AttrPrivateKey E Attr where
  d := ((α + r) * ((β⁻¹ : (ZMod E.order)ˣ) : ZMod E.order)) • E.gen
  attrs := S
  comp := fun j => (r • E.gen + rAttr j • H j, rAttr j • E.gen)

/-- `D` component of `keyGenDet`. -/
@[simp] theorem keyGenDet_d (E : SymmetricPairing) {Attr : Type*}
    (α : ZMod E.order) (β : (ZMod E.order)ˣ) (H : Attr → E.G)
    (S : Set Attr) (r : ZMod E.order) (rAttr : Attr → ZMod E.order) :
    (keyGenDet E α β H S r rAttr).d =
      ((α + r) * ((β⁻¹ : (ZMod E.order)ˣ) : ZMod E.order)) • E.gen := by
  unfold keyGenDet; rfl

/-- Attribute set of `keyGenDet`. -/
@[simp] theorem keyGenDet_attrs (E : SymmetricPairing) {Attr : Type*}
    (α : ZMod E.order) (β : (ZMod E.order)ˣ) (H : Attr → E.G)
    (S : Set Attr) (r : ZMod E.order) (rAttr : Attr → ZMod E.order) :
    (keyGenDet E α β H S r rAttr).attrs = S := by
  unfold keyGenDet; rfl

/-- Per-attribute component `(D_j, D'_j)` of `keyGenDet`. -/
@[simp] theorem keyGenDet_comp (E : SymmetricPairing) {Attr : Type*}
    (α : ZMod E.order) (β : (ZMod E.order)ˣ) (H : Attr → E.G)
    (S : Set Attr) (r : ZMod E.order) (rAttr : Attr → ZMod E.order) (j : Attr) :
    (keyGenDet E α β H S r rAttr).comp j = (r • E.gen + rAttr j • H j, rAttr j • E.gen) := by
  unfold keyGenDet; rfl

/-- Leaf decryption pairing ratio `e(D_x, C3_x) / e(D'_x, C4_x)` written additively
(`main.tex:258-261`). -/
def decryptLeaf (E : SymmetricPairing) (keyComp : E.G × E.G) (ctLeaf : E.G × E.G) : E.GT :=
  E.pair keyComp.1 ctLeaf.1 - E.pair keyComp.2 ctLeaf.2

/-- Leaf decryption when the second key component `D'_x = 0` depends only on `C3_x`. -/
theorem decryptLeaf_snd_zero (E : SymmetricPairing) (d1 c3 c4 : E.G) :
    decryptLeaf E (d1, 0) (c3, c4) = E.pair d1 c3 := by
  unfold decryptLeaf
  rw [map_zero, LinearMap.zero_apply, sub_zero]

/-- Recursive subtree decryption `DecryptNode` (`main.tex:255-274`): evaluates `decryptLeaf` at
every leaf with `attr(x) ∈ sk.attrs` (returning `none` otherwise), and applies Lagrange
interpolation at `0` at every internal threshold gate via `reconstructTree`. -/
noncomputable def decryptSubtree (E : SymmetricPairing) {Attr : Type*}
    (sk : AttrPrivateKey E Attr) (T : AccessTree Attr)
    (leaves : LeafShares (E.G × E.G) T) : Option E.GT :=
  have : Fact E.order.Prime := ⟨E.prime_order⟩
  reconstructTree (ZMod E.order) T <|
    LeafShares.mapWithAttr
      (fun a p =>
        have : Decidable (a ∈ sk.attrs) := Classical.propDecidable _
        if a ∈ sk.attrs then some (decryptLeaf E (sk.comp a) p) else none)
      leaves

/-- Semantic characterization of `decryptSubtree` in terms of `reconstructTree`. -/
theorem decryptSubtree_eq_reconstructTree (E : SymmetricPairing) [Fact E.order.Prime]
    {Attr : Type*} (sk : AttrPrivateKey E Attr) (T : AccessTree Attr)
    (leaves : LeafShares (E.G × E.G) T) :
    decryptSubtree E sk T leaves =
      reconstructTree (ZMod E.order) T
        (LeafShares.mapWithAttr
          (fun a p =>
            have : Decidable (a ∈ sk.attrs) := Classical.propDecidable _
            if a ∈ sk.attrs then some (decryptLeaf E (sk.comp a) p) else none)
          leaves) := by
  unfold decryptSubtree
  congr!

/-- Full CP-ABE symmetric-key decryption `Decrypt(CT_{ivw}, ASK)` (`main.tex:275-281`) with
additive-AND root combination `A = A_S + A_I`. -/
noncomputable def decryptKey (E : SymmetricPairing) {Attr : Type*} {T : PolicyTree Attr}
    (sk : AttrPrivateKey E Attr) (ct : Ciphertext E T) : Option E.GT := do
  let aS ← decryptSubtree E sk T.subscriberTree ct.subLeaves
  let aI ← decryptSubtree E sk T.issuerTree ct.issLeaves
  let a := aS + aI
  some (ct.c1 - (E.pair ct.c2 sk.d - a))

/-- Semantic evaluation of `decryptKey` when both subtrees decrypt to `some aS` and `some aI`. -/
theorem decryptKey_eq_some_of_subtrees (E : SymmetricPairing) {Attr : Type*} {T : PolicyTree Attr}
    (sk : AttrPrivateKey E Attr) (ct : Ciphertext E T) {aS aI : E.GT}
    (hS : decryptSubtree E sk T.subscriberTree ct.subLeaves = some aS)
    (hI : decryptSubtree E sk T.issuerTree ct.issLeaves = some aI) :
    decryptKey E sk ct = some (ct.c1 - (E.pair ct.c2 sk.d - (aS + aI))) := by
  unfold decryptKey
  simp only [Option.bind_eq_bind, hS, hI, Option.bind_some]

/-- Full hybrid e-document decryption (`main.tex:283-289`): recovers `SK_{ivw}` via `decryptKey`
and decrypts `C5` with the symmetric cipher `sym`. -/
noncomputable def decryptHybrid (E : SymmetricPairing) {Attr : Type*} {T : PolicyTree Attr}
    {M C : Type} (sym : Cipher E.GT M C) (sk : AttrPrivateKey E Attr)
    (ct : HybridCiphertext E T C) : Option M := do
  let symKey ← decryptKey E sk ct.keyCt
  sym.decrypt symKey ct.docCt

/-! ### 3. Decryption correctness proofs (`main.tex:257-289`) -/

/-- **Leaf decryption correctness** (repaired `main.tex:258-261`): with `C3_x = (r_{ie} q) • g`
and repaired `C4_x = (r_{ie} q) • H(a)`, `decryptLeaf` equals `(r * r_{ie} * q) • gT`. -/
theorem decryptLeaf_correct (E : SymmetricPairing) {Attr : Type*} (H : Attr → E.G)
    (a : Attr) (r rAttr rIe q : ZMod E.order) :
    decryptLeaf E (r • E.gen + rAttr • H a, rAttr • E.gen)
      ((rIe * q) • E.gen, (rIe * q) • H a) =
      (r * rIe * q) • E.genT := by
  unfold decryptLeaf
  rw [map_add, LinearMap.add_apply, E.pair_smul_gen_smul_gen, E.pair_smul_smul,
    E.pair_smul_smul, E.pair_comm (H a) E.gen, add_sub_cancel_right, mul_assoc]

private theorem decryptSubtree_leaves_eq (E : SymmetricPairing) {Attr : Type*}
    (H : Attr → E.G) (S : Set Attr) (r rIe : ZMod E.order) (rAttr : Attr → ZMod E.order)
    (T : AccessTree Attr) (sh : LeafShares (ZMod E.order) T) :
    LeafShares.mapWithAttr
      (fun a p =>
        have : Decidable (a ∈ S) := Classical.propDecidable _
        if a ∈ S then some (decryptLeaf E (r • E.gen + rAttr a • H a, rAttr a • E.gen) p)
        else none)
      (LeafShares.map (fun p : E.G × E.G => (rIe • p.1, rIe • p.2))
        (LeafShares.mapWithAttr (fun a q => (q • E.gen, q • H a)) sh)) =
    maskScaledShares S ((r * rIe) • E.genT) sh := by
  rw [LeafShares.mapWithAttr_map, LeafShares.mapWithAttr_mapWithAttr]
  refine mapWithAttr_if_eq_maskScaledShares S ((r * rIe) • E.genT)
    (fun a q => decryptLeaf E (r • E.gen + rAttr a • H a, rAttr a • E.gen)
      (rIe • (q • E.gen), rIe • (q • H a))) ?_ sh
  intro a q _
  rw [smul_smul, smul_smul, decryptLeaf_correct, smul_smul]
  congr 1
  ring

/-- **Subtree decryption correctness** (`main.tex:265-274`): for any well-formed access subtree
`T` fitting `E.order`, if `sk.attrs` satisfies `T` then `decryptSubtree` recovers
`some ((r * r_{ie} * r_root) • gT)`. -/
theorem decryptSubtree_correct (E : SymmetricPairing) {Attr : Type*}
    (pk : PublicKey E) (H : Attr → E.G) (T : AccessTree Attr)
    (hwf : T.WellFormed) (hfit : T.FitsOrder E.order)
    (α : ZMod E.order) (β : (ZMod E.order)ˣ) (S : Set Attr) (hsat : T.satisfies S)
    (r : ZMod E.order) (rAttr : Attr → ZMod E.order)
    (rRoot rIe : ZMod E.order) (coins : EncPartialCoins (ZMod E.order) T) :
    decryptSubtree E (keyGenDet E α β H S r rAttr) T
      (LeafShares.map (fun p => (rIe • p.1, rIe • p.2))
        (genPartialToken E pk H T rRoot coins).leafPairs) =
      some ((r * rIe * rRoot) • E.genT) := by
  have : Fact E.order.Prime := ⟨E.prime_order⟩
  unfold decryptSubtree genPartialToken keyGenDet
  rw [decryptSubtree_leaves_eq, reconstructTree_eq_some_of_satisfies T hwf hfit S hsat rRoot coins
    ((r * rIe) • E.genT), smul_smul]
  congr 2
  ring

/-- Converse of `decryptSubtree_correct`: if `sk.attrs` does not satisfy `T`, then
`decryptSubtree` returns `none` (`main.tex:265`). -/
theorem decryptSubtree_none_of_not_satisfies (E : SymmetricPairing) {Attr : Type*}
    (pk : PublicKey E) (H : Attr → E.G) (T : AccessTree Attr)
    (hwf : T.WellFormed) (hfit : T.FitsOrder E.order)
    (α : ZMod E.order) (β : (ZMod E.order)ˣ) (S : Set Attr) (hnot : ¬ T.satisfies S)
    (r : ZMod E.order) (rAttr : Attr → ZMod E.order)
    (rRoot rIe : ZMod E.order) (coins : EncPartialCoins (ZMod E.order) T) :
    decryptSubtree E (keyGenDet E α β H S r rAttr) T
      (LeafShares.map (fun p => (rIe • p.1, rIe • p.2))
        (genPartialToken E pk H T rRoot coins).leafPairs) = none := by
  have : Fact E.order.Prime := ⟨E.prime_order⟩
  unfold decryptSubtree genPartialToken keyGenDet
  rw [decryptSubtree_leaves_eq]
  exact reconstructTree_eq_none_of_not_satisfies T hwf hfit S hnot rRoot coins ((r * rIe) • E.genT)

/-- **Full CP-ABE symmetric-key decryption correctness** (`main.tex:275-281`, with repaired `C4_y`
and additive-AND root combiner): any authorized attribute key recovers `some sk`. -/
theorem decryptKey_correct (E : SymmetricPairing) {Attr : Type*}
    (H : Attr → E.G) (T : PolicyTree Attr)
    (hwf : T.WellFormed) (hfit : T.FitsOrder E.order)
    (α : ZMod E.order) (β : (ZMod E.order)ˣ) (S : Set Attr) (hsat : T.satisfies S)
    (r : ZMod E.order) (rAttr : Attr → ZMod E.order)
    (rS rI rIe : ZMod E.order)
    (coinsS : EncPartialCoins (ZMod E.order) T.subscriberTree)
    (coinsI : EncPartialCoins (ZMod E.order) T.issuerTree)
    (sk : E.GT) :
    decryptKey E (keyGenDet E α β H S r rAttr)
      (encryptFromToken (combineTokensDet E H T α β rS rI coinsS coinsI) rIe sk) =
      some sk := by
  let pk := (setupDet E α β).1
  let tok := combineTokensDet E H T α β rS rI coinsS coinsI
  let ct := encryptFromToken tok rIe sk
  let ask := keyGenDet E α β H S r rAttr
  change decryptKey E ask ct = some sk
  rw [PolicyTree.wellFormed_iff] at hwf
  rw [PolicyTree.fitsOrder_iff] at hfit
  rw [PolicyTree.satisfies_iff] at hsat
  unfold decryptKey
  have hsub : decryptSubtree E ask T.subscriberTree ct.subLeaves =
      some ((r * rIe * rS) • E.genT) :=
    decryptSubtree_correct E pk H T.subscriberTree hwf.1 hfit.1 α β S hsat.1 r rAttr rS rIe coinsS
  have hiss : decryptSubtree E ask T.issuerTree ct.issLeaves =
      some ((r * rIe * rI) • E.genT) :=
    decryptSubtree_correct E pk H T.issuerTree hwf.2 hfit.2 α β S hsat.2 r rAttr rI rIe coinsI
  simp only [Option.bind_eq_bind, hsub, hiss, Option.bind_some, Option.some.injEq]
  have hc1 : ct.c1 = (α * rIe * (rS + rI)) • E.genT + sk := by
    change rIe • tok.c1 + sk = _
    rw [combineTokens_c1, smul_smul]
    congr 2
    ring
  have hc2 : ct.c2 = ((β : ZMod E.order) * rIe * (rS + rI)) • E.gen := by
    change rIe • tok.c2 = _
    rw [combineTokens_c2, smul_smul]
    congr 1
    ring
  have hpair :
      E.pair ct.c2 ask.d = (rIe * (rS + rI) * (α + r)) • E.genT := by
    rw [hc2]
    change E.pair (((β : ZMod E.order) * rIe * (rS + rI)) • E.gen)
      (((α + r) * ((β⁻¹ : (ZMod E.order)ˣ) : ZMod E.order)) • E.gen) = _
    rw [E.pair_smul_gen_smul_gen]
    congr 1
    calc
      (β : ZMod E.order) * rIe * (rS + rI) * ((α + r) * ((β⁻¹ : (ZMod E.order)ˣ) : ZMod E.order))
        = ((β : ZMod E.order) * ((β⁻¹ : (ZMod E.order)ˣ) : ZMod E.order)) *
            (rIe * (rS + rI) * (α + r)) := by ring
      _ = rIe * (rS + rI) * (α + r) := by rw [Units.mul_inv, one_mul]
  rw [hc1, hpair, ← add_smul, ← sub_smul]
  have hexp :
      rIe * (rS + rI) * (α + r) - (r * rIe * rS + r * rIe * rI) =
      α * rIe * (rS + rI) := by ring
  rw [hexp, add_sub_cancel_left]

/-- If `sk.attrs` does not satisfy `T`, `decryptKey` returns `none`. -/
theorem decryptKey_none_of_not_satisfies (E : SymmetricPairing) {Attr : Type*}
    (H : Attr → E.G) (T : PolicyTree Attr)
    (hwf : T.WellFormed) (hfit : T.FitsOrder E.order)
    (α : ZMod E.order) (β : (ZMod E.order)ˣ) (S : Set Attr) (hnot : ¬ T.satisfies S)
    (r : ZMod E.order) (rAttr : Attr → ZMod E.order)
    (rS rI rIe : ZMod E.order)
    (coinsS : EncPartialCoins (ZMod E.order) T.subscriberTree)
    (coinsI : EncPartialCoins (ZMod E.order) T.issuerTree)
    (sk : E.GT) :
    decryptKey E (keyGenDet E α β H S r rAttr)
      (encryptFromToken (combineTokensDet E H T α β rS rI coinsS coinsI) rIe sk) =
      none := by
  let pk := (setupDet E α β).1
  let tok := combineTokensDet E H T α β rS rI coinsS coinsI
  let ct := encryptFromToken tok rIe sk
  let ask := keyGenDet E α β H S r rAttr
  change decryptKey E ask ct = none
  rw [PolicyTree.wellFormed_iff] at hwf
  rw [PolicyTree.fitsOrder_iff] at hfit
  rw [PolicyTree.satisfies_iff] at hnot
  unfold decryptKey
  by_cases hS : T.subscriberTree.satisfies S
  · have hI : ¬ T.issuerTree.satisfies S := fun hi => hnot ⟨hS, hi⟩
    have hsub : decryptSubtree E ask T.subscriberTree ct.subLeaves =
        some ((r * rIe * rS) • E.genT) :=
      decryptSubtree_correct E pk H T.subscriberTree hwf.1 hfit.1 α β S hS r rAttr rS rIe coinsS
    have hiss : decryptSubtree E ask T.issuerTree ct.issLeaves = none :=
      decryptSubtree_none_of_not_satisfies E pk H T.issuerTree hwf.2 hfit.2 α β S hI r rAttr
        rI rIe coinsI
    simp only [Option.bind_eq_bind, hsub, hiss, Option.bind_some, Option.bind_none]
  · have hsub : decryptSubtree E ask T.subscriberTree ct.subLeaves = none :=
      decryptSubtree_none_of_not_satisfies E pk H T.subscriberTree hwf.1 hfit.1 α β S hS r rAttr
        rS rIe coinsS
    simp only [Option.bind_eq_bind, hsub, Option.bind_none]

/-- **Hybrid DigiLocker document decryption correctness** (`main.tex:283-289`): when the
underlying symmetric cipher `sym` satisfies `Cslib.Crypto.Cipher.Correct`, decrypting any hybrid
e-document ciphertext in the support of `encryptHybrid` with an authorized attribute key recovers
`some m`. -/
theorem decryptHybrid_correct (E : SymmetricPairing) {Attr : Type*} {M C : Type}
    (sym : Cipher E.GT M C) (hsym : sym.Correct)
    (H : Attr → E.G) (T : PolicyTree Attr)
    (hwf : T.WellFormed) (hfit : T.FitsOrder E.order)
    (α : ZMod E.order) (β : (ZMod E.order)ˣ) (S : Set Attr) (hsat : T.satisfies S)
    (r : ZMod E.order) (rAttr : Attr → ZMod E.order)
    (rS rI rIe : ZMod E.order)
    (coinsS : EncPartialCoins (ZMod E.order) T.subscriberTree)
    (coinsI : EncPartialCoins (ZMod E.order) T.issuerTree)
    (sk : E.GT) (m : M) :
    ∀ ct ∈ (Cslib.ProbComp.eval
        (encryptHybrid sym (combineTokensDet E H T α β rS rI coinsS coinsI) rIe sk m)).support,
      decryptHybrid E sym (keyGenDet E α β H S r rAttr) ct = some m := by
  intro ct hct
  have hkey := decryptKey_correct E H T hwf hfit α β S hsat r rAttr rS rI rIe coinsS coinsI sk
  simp only [encryptHybrid, Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  obtain ⟨c5, hc5, rfl⟩ := hct
  simp only [decryptHybrid, Option.bind_eq_bind, hkey, Option.bind_some]
  exact hsym sk m c5 hc5

/-- **Key redundancy remark** (`main.tex:251`): if attribute set `S₁` is a subset of `S₂` (as when
issuer set `IS_i ⊂ IS_j`), any ciphertext decryptable with a key for `S₁` is also decryptable with
any key generated for `S₂`. -/
theorem decryptKey_key_redundancy (E : SymmetricPairing) {Attr : Type*}
    (H : Attr → E.G) (T : PolicyTree Attr)
    (hwf : T.WellFormed) (hfit : T.FitsOrder E.order)
    (α : ZMod E.order) (β : (ZMod E.order)ˣ)
    {S₁ S₂ : Set Attr} (hsub : S₁ ⊆ S₂) (hsat₁ : T.satisfies S₁)
    (r₁ r₂ : ZMod E.order) (rAttr₁ rAttr₂ : Attr → ZMod E.order)
    (rS rI rIe : ZMod E.order)
    (coinsS : EncPartialCoins (ZMod E.order) T.subscriberTree)
    (coinsI : EncPartialCoins (ZMod E.order) T.issuerTree)
    (sk : E.GT) :
    let ct := encryptFromToken (combineTokensDet E H T α β rS rI coinsS coinsI) rIe sk
    decryptKey E (keyGenDet E α β H S₂ r₂ rAttr₂) ct =
      decryptKey E (keyGenDet E α β H S₁ r₁ rAttr₁) ct := by
  intro ct
  rw [decryptKey_correct E H T hwf hfit α β S₂ (PolicyTree.satisfies_mono hsub hsat₁) r₂ rAttr₂
    rS rI rIe coinsS coinsI sk,
    decryptKey_correct E H T hwf hfit α β S₁ hsat₁ r₁ rAttr₁ rS rI rIe coinsS coinsI sk]

/-! ### 4. Section 5 compiled-source discrepancy counterexamples (`main.tex:159, 234, 260-275`) -/

/-- Exact discrepancy formula for the literal leaf decryption equation (`main.tex:234, 260-261`)
where `C4_y = q • H(a)` omits `r_{ie}`: the pairing ratio yields an extraneous error term
`(r_j * (r_{ie} - 1) * q) • e(g, H(a))`. -/
theorem literal_leaf_decryption_exact_error (E : SymmetricPairing) {Attr : Type*}
    (H : Attr → E.G) (a : Attr) (r rAttr rIe q : ZMod E.order) :
    decryptLeaf E (r • E.gen + rAttr • H a, rAttr • E.gen)
      ((rIe * q) • E.gen, q • H a) =
      (r * rIe * q) • E.genT + (rAttr * (rIe - 1) * q) • E.pair E.gen (H a) := by
  unfold decryptLeaf
  rw [map_add, LinearMap.add_apply, E.pair_smul_gen_smul_gen, E.pair_smul_smul,
    E.pair_smul_smul, E.pair_comm (H a) E.gen, add_sub_assoc, ← sub_smul]
  congr 1
  · rw [mul_assoc]
  · congr 1
    ring

/-- **Counterexample to literal leaf decryption (`main.tex:234, 260-261`)**: over any symmetric
pairing of prime order `p`, when `C4_y` omits `r_{ie}`, leaf decryption fails to equal
`(r * r_{ie} * q) • gT` (witnessed by `r_{ie} = 2`, `r_j = 1`, `q = 1`, `H(a) = g`). -/
theorem literal_leaf_decryption_counterexample (E : SymmetricPairing)
    (r : ZMod E.order) :
    decryptLeaf E (r • E.gen + (1 : ZMod E.order) • E.gen, (1 : ZMod E.order) • E.gen)
      (((2 : ZMod E.order) * 1) • E.gen, (1 : ZMod E.order) • E.gen) ≠
      (r * (2 : ZMod E.order) * 1) • E.genT := by
  have h := literal_leaf_decryption_exact_error E (fun (_ : Unit) => E.gen) () r 1 2 1
  rw [h, E.pair_gen]
  have h1 : (1 : ZMod E.order) * (2 - 1) * 1 = 1 := by ring
  rw [h1, one_smul]
  intro heq
  have hzero : E.genT = 0 := by
    have := congrArg (fun x => x - (r * 2 * 1) • E.genT) heq
    simpa only [add_sub_cancel_left, sub_self] using this
  exact E.genT_ne_zero hzero

/-- **Counterexample to Figure 1 OR-gate root combination (`main.tex:159, 275`)**: if the combined
root `R` of `T_{iv}` is an OR gate (`k_R = 1`) and a requester satisfies only the subscriber
subtree `T_S`, `DecryptNode` returns `F_{R_S} = (r * r_{ie} * r_s) • gT`, which differs from the
target `(r * r_{ie} * (r_s + r_i)) • gT` whenever `r * r_{ie} * r_i ≠ 0`. -/
theorem or_root_decryption_counterexample (E : SymmetricPairing)
    {r rIe rS rI : ZMod E.order} (hne : r * rIe * rI ≠ 0) :
    (r * rIe * rS) • E.genT ≠ (r * rIe * (rS + rI)) • E.genT := by
  intro heq
  have hsc := E.smul_genT_injective heq
  apply hne
  have := congrArg (fun x => x - r * rIe * rS) hsc
  ring_nf at this
  exact this.symm

/-- **Counterexample to 2-of-2 Shamir Lagrange root combination (`main.tex:265-275`)**: applying
standard Shamir interpolation at 1-based child indices `{1, 2}` to independent subtree roots
`(r_s, r_i)` yields Lagrange weights `Δ_{1,{1,2}}(0) = 2` and `Δ_{2,{1,2}}(0) = -1`, giving
`(r * r_{ie} * (2 r_s - r_i)) • gT ≠ (r * r_{ie} * (r_s + r_i)) • gT` whenever
`r * r_{ie} * (r_s - 2 r_i) ≠ 0` (e.g., `r = r_{ie} = r_s = 1, r_i = 0` for any prime `p ≥ 3`). -/
theorem shamir_and_root_decryption_counterexample (E : SymmetricPairing) [Fact E.order.Prime]
    {r rIe rS rI : ZMod E.order} (hne : r * rIe * (rS - 2 * rI) ≠ 0) :
    let pts : Fin 2 → ZMod E.order := fun i => ((i.1 + 1 : ℕ) : ZMod E.order)
    let fz : Fin 2 → E.GT := ![((r * rIe * rS) • E.genT), ((r * rIe * rI) • E.genT)]
    (∑ i : Fin 2, Shamir.Polynomial.lagrangeWeightAtZero pts i • fz i) ≠
      (r * rIe * (rS + rI)) • E.genT := by
  intro pts fz
  have hsum :
      (∑ i : Fin 2, Shamir.Polynomial.lagrangeWeightAtZero pts i • fz i) =
        (r * rIe * (2 * rS - rI)) • E.genT := by
    have hq : ∀ i : Fin 2,
        (Shamir.Polynomial.sharingPolynomial (2 * rS - rI)
          (Polynomial.C (rI - rS))).eval (pts i) =
        ![rS, rI] i := by
      intro i
      fin_cases i
      · simp [pts, Shamir.Polynomial.sharingPolynomial]
        ring
      · simp [pts, Shamir.Polynomial.sharingPolynomial]
        ring
    have hpts_inj : Function.Injective pts := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [pts, Fin.zero_eta, Fin.mk_one, Fin.val_zero,
        Fin.val_one, Nat.cast_one, Nat.cast_add] at hij ⊢
      · exfalso
        have : (1 : ZMod E.order) = 0 := by
          have := congrArg (fun x => x - 1) hij
          simp at this
        exact one_ne_zero this
      · exfalso
        have : (1 : ZMod E.order) = 0 := by
          have := congrArg (fun x => x - 1) hij
          simp at this
        exact one_ne_zero this
    have hdeg :
        (Shamir.Polynomial.sharingPolynomial (2 * rS - rI)
          (Polynomial.C (rI - rS))).degree < Fintype.card (Fin 2) := by
      rw [Fintype.card_fin, Shamir.Polynomial.sharingPolynomial]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
      rw [max_lt_iff]
      refine ⟨lt_of_le_of_lt Polynomial.degree_C_le (by decide), ?_⟩
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have hX : (Polynomial.X : Polynomial (ZMod E.order)).degree = 1 := Polynomial.degree_X
      rw [hX]
      exact lt_of_le_of_lt (add_le_add_right Polynomial.degree_C_le 1) (by decide)
    have hlag := sum_lagrangeWeightAtZero_smul_eval_smul hpts_inj hdeg ((r * rIe) • E.genT)
    have hcongr :
        (∑ i : Fin 2, Shamir.Polynomial.lagrangeWeightAtZero pts i • fz i) =
        ∑ i : Fin 2, Shamir.Polynomial.lagrangeWeightAtZero pts i •
          ((Shamir.Polynomial.sharingPolynomial (2 * rS - rI)
            (Polynomial.C (rI - rS))).eval (pts i) • ((r * rIe) • E.genT)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hq i]
      fin_cases i
      · change Shamir.Polynomial.lagrangeWeightAtZero pts 0 • ((r * rIe * rS) • E.genT) =
          Shamir.Polynomial.lagrangeWeightAtZero pts 0 • (rS • ((r * rIe) • E.genT))
        simp only [smul_smul]
        congr 1
        ring
      · change Shamir.Polynomial.lagrangeWeightAtZero pts 1 • ((r * rIe * rI) • E.genT) =
          Shamir.Polynomial.lagrangeWeightAtZero pts 1 • (rI • ((r * rIe) • E.genT))
        simp only [smul_smul]
        congr 1
        ring
    rw [hcongr, hlag, smul_smul, mul_comm]
  rw [hsum]
  intro heq
  have hsc := E.smul_genT_injective heq
  apply hne
  have := congrArg (fun x => x - r * rIe * (rS + rI)) hsc
  ring_nf at this ⊢
  exact this

end Papers.arxiv_2012_10049
