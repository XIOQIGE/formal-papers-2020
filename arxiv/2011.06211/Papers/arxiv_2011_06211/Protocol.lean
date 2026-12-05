module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lewis Nkenyereye, S. M. Riazul Islam,
   Mahmud Hossain, M. Abdullah-Al-Wadud, Atif Alamri, "Fog based Secure Framework for Personal
   Health Records Systems", arXiv:2011.06211, https://arxiv.org/abs/2011.06211. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import Papers.arxiv_2011_06211.AccessTree
public import Papers.arxiv_2011_06211.BilinearPairing

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Fog-Assisted CP-ABE Protocol for PHR Systems (Algorithms 1–4)

This module formalizes the four protocol phases of Section 4 of Nkenyereye et al.,
*Fog based Secure Framework for Personal Health Records Systems* (`arXiv:2011.06211`,
`paper.md:114-236`), together with the message-size expressions of Section 5.2 (`paper.md:250-252`):

* **Phase 1 — System Initialization (Algorithm 1, `paper.md:122-135`)**: `SetupSecrets`,
  `PublicKey`, `MasterKey`, repaired `setup` (`h₂ = g₁^{β₂}`), and literal `setupLiteral`
  (`h₂ = g₁^{β₁}` as printed in Eq. (1)).
* **Phase 2 — Private Key Generation (Algorithm 2, `paper.md:143-155`)**: `SecretKey`, repaired
  BSW `keyGen` (`D = (g₁^α · g₁^r)^{1/β₁}`), and literal `keyGenLiteral`
  (`D = g₁^α · g₁^{r/β₁}` as printed in Algorithm 2 and Eq. (6)).
* **Phase 3 — PHR Encryption (Algorithm 3, `paper.md:160-177`)**: top-down Shamir `ShareTree`,
  `CiphertextTree`, `CiphertextBody`, `SignedCiphertext`, `encryptBody`, and `symmetricKey`.
* **Phase 4 — PHR Decryption (Algorithm 4, `paper.md:180-236`)**: `computeFvk` (Eq. (5)),
  recursive Lagrange-interpolation `decryptNode`, `combineRootAndVK` (line 209), `recoverKey`
  (Eq. (6)), and full end-to-end `decrypt` using `Cslib.Crypto.Signature.Scheme`.

## Main definitions

* `Papers.arxiv_2011_06211.SetupSecrets`, `PublicKey`, `MasterKey`, `setup`, `setupLiteral`
* `Papers.arxiv_2011_06211.SecretKey`, `keyGen`, `keyGenLiteral`
* `Papers.arxiv_2011_06211.ShareTree`, `ShareTree.Valid`, `CiphertextTree`, `CiphertextBody`,
  `SignedCiphertext`, `encryptTree`, `encryptBody`, `symmetricKey`
* `Papers.arxiv_2011_06211.computeFvk`, `decryptNode`, `combineRootAndVK`, `recoverKey`,
  `decrypt`
* `Papers.arxiv_2011_06211.setupMessageSize`, `secretKeyMessageSize`, `ciphertextMessageSize`
-/

public section

namespace Papers.arxiv_2011_06211

open Polynomial

section SetupAndKeys

variable {p : ℕ} {G₁ G₂ Attr VK Time : Type*}

/-- Secret exponents chosen in Algorithm 1 step 2 (`paper.md:126`): `α, β₁, β₂ ∈ ZMod p` with
`β₁ ≠ 0`, `β₂ ≠ 0`, and `β₁ ≠ β₂`. -/
@[ext]
structure SetupSecrets (p : ℕ) where
  /-- Master secret exponent `α ∈ ZMod p`. -/
  α : ZMod p
  /-- First blinding exponent `β₁ ∈ ZMod p`. -/
  β₁ : ZMod p
  /-- Second blinding exponent `β₂ ∈ ZMod p`. -/
  β₂ : ZMod p
  /-- Non-vanishing constraint `β₁ ≠ 0`. -/
  β₁_ne_zero : β₁ ≠ 0
  /-- Non-vanishing constraint `β₂ ≠ 0`. -/
  β₂_ne_zero : β₂ ≠ 0
  /-- Distinctness constraint `β₁ ≠ β₂`. -/
  β₁_ne_β₂ : β₁ ≠ β₂

/-- Public parameters `PK` generated in Algorithm 1 (`paper.md:131`), omitting redundant copies of
the ambient pairing parameters `(G₁, G₂, g₁, p)` carried by `BilinearPairing`. -/
@[ext]
structure PublicKey (G₁ G₂ Attr VK : Type*) where
  /-- First public group element `h₁ = g₁^{β₁}`. -/
  h₁ : G₁
  /-- Second public group element `h₂` (`g₁^{β₂}` in Eq. (5); printed `g₁^{β₁}` in Eq. (1)). -/
  h₂ : G₁
  /-- Pairing target constant `e(g₁, g₁)^α`. -/
  eAlpha : G₂
  /-- Hash function `H : Attr → G₁` evaluated on attributes (Algorithms 2–3, `paper.md:152,173`). -/
  hashAttr : Attr → G₁
  /-- Hash function `H : VK → G₁` evaluated on verification keys (`paper.md:174,191,219`). -/
  hashVK : VK → G₁

/-- Master secret key `MK = (β₁, β₂, g₁^α)` produced by Algorithm 1 step 5 (`paper.md:134`). -/
@[ext]
structure MasterKey (p : ℕ) (G₁ : Type*) where
  /-- Secret exponent `β₁`. -/
  β₁ : ZMod p
  /-- Secret exponent `β₂`. -/
  β₂ : ZMod p
  /-- Secret group element `g₁^α`. -/
  gAlpha : G₁

/-- User private key `SK = (D, E, {D_j, D_j'}_{j ∈ S})` with valid time cover set `𝕋` generated
by Algorithm 2 (`paper.md:143-155`). -/
@[ext]
structure SecretKey (G₁ Attr Time : Type*) where
  /-- Master decryption component `D`. -/
  D : G₁
  /-- Verification-key decryption component `E = g₁^{r / β₂}`. -/
  E : G₁
  /-- Attribute set `S` assigned to this PHR user. -/
  attrs : Finset Attr
  /-- Per-attribute component `D_j = g₁^r · H(j)^{r_j}` for `j ∈ S`. -/
  D_attr : Attr → G₁
  /-- Per-attribute blinding component `D_j' = g₁^{r_j}` for `j ∈ S`. -/
  D_attr' : Attr → G₁
  /-- Minimum cover set `𝕋` of valid access time slots (`paper.md:143`). -/
  validTimes : Finset Time

variable [Fact p.Prime] [CommGroup G₁] [CommGroup G₂]

/-- Repaired Algorithm 1 (`paper.md:124-135`, matching Eq. (5) line 222 with `h₂ = g₁^{β₂}`):
produces `(PK, MK)`. -/
def setup (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    PublicKey G₁ G₂ Attr VK × MasterKey p G₁ :=
  ( { h₁ := gpow p bp.gen sec.β₁
      h₂ := gpow p bp.gen sec.β₂
      eAlpha := gpow p (bp.pair bp.gen bp.gen) sec.α
      hashAttr := hashAttr
      hashVK := hashVK },
    { β₁ := sec.β₁
      β₂ := sec.β₂
      gAlpha := gpow p bp.gen sec.α } )

/-- Literal Eq. (1) variant of Algorithm 1 (`paper.md:131`), setting `h₂ = g₁^{β₁}` as printed. -/
def setupLiteral (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    PublicKey G₁ G₂ Attr VK × MasterKey p G₁ :=
  ( { h₁ := gpow p bp.gen sec.β₁
      h₂ := gpow p bp.gen sec.β₁
      eAlpha := gpow p (bp.pair bp.gen bp.gen) sec.α
      hashAttr := hashAttr
      hashVK := hashVK },
    { β₁ := sec.β₁
      β₂ := sec.β₂
      gAlpha := gpow p bp.gen sec.α } )

/-- Repaired BSW Algorithm 2 (`paper.md:145-155`), setting `D = (g₁^α · g₁^r)^{1/β₁}` so that
`e(h₁^s, D) / e(g₁, g₁)^{rs} = e(g₁, g₁)^{αs}` in Eq. (6). -/
def keyGen (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (mk : MasterKey p G₁) (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p) : SecretKey G₁ Attr Time where
  D := gpow p (mk.gAlpha * gpow p bp.gen r) mk.β₁⁻¹
  E := gpow p bp.gen (r / mk.β₂)
  attrs := attrs
  D_attr j := gpow p bp.gen r * gpow p (pk.hashAttr j) (rAttr j)
  D_attr' j := gpow p bp.gen (rAttr j)
  validTimes := validTimes

/-- Literal Algorithm 2 (`paper.md:154`), setting `D = g₁^α · g₁^{r/β₁} = g₁^{α + r/β₁}` as
printed in `paper.md:154,229`. -/
def keyGenLiteral (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (mk : MasterKey p G₁) (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p) : SecretKey G₁ Attr Time where
  D := mk.gAlpha * gpow p bp.gen (r / mk.β₁)
  E := gpow p bp.gen (r / mk.β₂)
  attrs := attrs
  D_attr j := gpow p bp.gen r * gpow p (pk.hashAttr j) (rAttr j)
  D_attr' j := gpow p bp.gen (rAttr j)
  validTimes := validTimes

/-- Field projections of `setup`. -/
@[simp]
theorem setup_fst_h₁ (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    (setup bp sec hashAttr hashVK).1.h₁ = gpow p bp.gen sec.β₁ := by
  rfl

/-- `h₂` component of repaired `setup`. -/
@[simp]
theorem setup_fst_h₂ (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    (setup bp sec hashAttr hashVK).1.h₂ = gpow p bp.gen sec.β₂ := by
  rfl

/-- `eAlpha` component of repaired `setup`. -/
@[simp]
theorem setup_fst_eAlpha (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    (setup bp sec hashAttr hashVK).1.eAlpha = gpow p (bp.pair bp.gen bp.gen) sec.α := by
  rfl

/-- `hashAttr` component of repaired `setup`. -/
@[simp]
theorem setup_fst_hashAttr (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    (setup bp sec hashAttr hashVK).1.hashAttr = hashAttr := by
  rfl

/-- `hashVK` component of repaired `setup`. -/
@[simp]
theorem setup_fst_hashVK (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    (setup bp sec hashAttr hashVK).1.hashVK = hashVK := by
  rfl

/-- `β₁` component of `setup`'s master key. -/
@[simp]
theorem setup_snd_β₁ (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    (setup bp sec hashAttr hashVK).2.β₁ = sec.β₁ := by
  rfl

/-- `β₂` component of `setup`'s master key. -/
@[simp]
theorem setup_snd_β₂ (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    (setup bp sec hashAttr hashVK).2.β₂ = sec.β₂ := by
  rfl

/-- `gAlpha` component of `setup`'s master key. -/
@[simp]
theorem setup_snd_gAlpha (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    (setup bp sec hashAttr hashVK).2.gAlpha = gpow p bp.gen sec.α := by
  rfl

/-- `h₂` component of literal `setupLiteral` (`paper.md:131`). -/
@[simp]
theorem setupLiteral_fst_h₂ (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    (setupLiteral bp sec hashAttr hashVK).1.h₂ = gpow p bp.gen sec.β₁ := by
  rfl

/-- `hashVK` component of literal `setupLiteral`. -/
@[simp]
theorem setupLiteral_fst_hashVK (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    (setupLiteral bp sec hashAttr hashVK).1.hashVK = hashVK := by
  rfl

/-- `β₂` component of literal `setupLiteral`'s master key. -/
@[simp]
theorem setupLiteral_snd_β₂ (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) :
    (setupLiteral bp sec hashAttr hashVK).2.β₂ = sec.β₂ := by
  rfl

/-- `D` component of repaired `keyGen`. -/
@[simp]
theorem keyGen_D (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (mk : MasterKey p G₁) (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p) :
    (keyGen bp pk mk attrs validTimes r rAttr).D =
      gpow p (mk.gAlpha * gpow p bp.gen r) mk.β₁⁻¹ := by
  rfl

/-- `E` component of repaired `keyGen`. -/
@[simp]
theorem keyGen_E (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (mk : MasterKey p G₁) (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p) :
    (keyGen bp pk mk attrs validTimes r rAttr).E = gpow p bp.gen (r / mk.β₂) := by
  rfl

/-- `attrs` component of repaired `keyGen`. -/
@[simp]
theorem keyGen_attrs (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (mk : MasterKey p G₁) (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p) :
    (keyGen bp pk mk attrs validTimes r rAttr).attrs = attrs := by
  rfl

/-- `D_attr` component of repaired `keyGen`. -/
@[simp]
theorem keyGen_D_attr (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (mk : MasterKey p G₁) (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p) (j : Attr) :
    (keyGen bp pk mk attrs validTimes r rAttr).D_attr j =
      gpow p bp.gen r * gpow p (pk.hashAttr j) (rAttr j) := by
  rfl

/-- `D_attr'` component of repaired `keyGen`. -/
@[simp]
theorem keyGen_D_attr' (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (mk : MasterKey p G₁) (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p) (j : Attr) :
    (keyGen bp pk mk attrs validTimes r rAttr).D_attr' j = gpow p bp.gen (rAttr j) := by
  rfl

/-- `validTimes` component of repaired `keyGen`. -/
@[simp]
theorem keyGen_validTimes (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (mk : MasterKey p G₁) (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p) :
    (keyGen bp pk mk attrs validTimes r rAttr).validTimes = validTimes := by
  rfl

/-- `D` component of literal `keyGenLiteral` (`paper.md:154`). -/
@[simp]
theorem keyGenLiteral_D (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (mk : MasterKey p G₁) (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p) :
    (keyGenLiteral bp pk mk attrs validTimes r rAttr).D =
      mk.gAlpha * gpow p bp.gen (r / mk.β₁) := by
  rfl

/-- The repaired `D` component equals `g₁^{(α + r) / β₁}`. -/
theorem keyGen_D_eq_gpow (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time) (r : ZMod p) (rAttr : Attr → ZMod p) :
    (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
        attrs validTimes r rAttr).D =
      gpow p bp.gen ((sec.α + r) / sec.β₁) := by
  simp only [keyGen_D, setup_snd_gAlpha, setup_snd_β₁]
  rw [← gpow_add (bp.pow_prime_eq_one_G₁ _), ← gpow_mul (bp.pow_prime_eq_one_G₁ _),
    div_eq_mul_inv]

/-- The literal `D` component equals `g₁^{α + r / β₁}`. -/
theorem keyGenLiteral_D_eq_gpow (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time) (r : ZMod p) (rAttr : Attr → ZMod p) :
    (keyGenLiteral bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
        attrs validTimes r rAttr).D =
      gpow p bp.gen (sec.α + r / sec.β₁) := by
  simp only [keyGenLiteral_D, setup_snd_gAlpha, setup_snd_β₁]
  rw [← gpow_add (bp.pow_prime_eq_one_G₁ _)]

end SetupAndKeys

section ShareAndCiphertext

private theorem list_map_attach {α β : Type*} (l : List α) (f : α → β) :
    l.attach.map (fun x => f x.1) = l.map f :=
  List.attach_map_val

private theorem list_filterMap_attach {α β : Type*} (l : List α) (f : α → Option β) :
    l.attach.filterMap (fun x => f x.1) = l.filterMap f := by
  have h : (fun x : { x // x ∈ l } => f x.1) = f ∘ Subtype.val := rfl
  rw [h, ← List.filterMap_map]
  have hval : l.attach.map Subtype.val = l := by simp
  rw [hval]

/-- A threshold access tree annotated with top-down Shamir polynomials `q_x ∈ (ZMod p)[X]` chosen
in Algorithm 3 (`paper.md:164-169`). -/
inductive ShareTree (p : ℕ) (Attr : Type*) where
  /-- Leaf node with attribute `attr` and constant polynomial `poly`. -/
  | leaf (attr : Attr) (poly : (ZMod p)[X])
  /-- Internal threshold gate with threshold `threshold`, polynomial `poly`, and indexed
  subtrees `children`. -/
  | gate (threshold : ℕ) (poly : (ZMod p)[X]) (children : List (ZMod p × ShareTree p Attr))

namespace ShareTree

variable {p : ℕ} {Attr : Type*}

private theorem sizeOf_snd_lt_gate {k : ℕ} {poly : (ZMod p)[X]}
    {children : List (ZMod p × ShareTree p Attr)} {c : ZMod p × ShareTree p Attr}
    (hc : c ∈ children) : sizeOf c.2 < sizeOf (ShareTree.gate k poly children) := by
  have h1 : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hc
  have h2 : sizeOf c.2 < sizeOf c := by cases c; simp
  simp only [ShareTree.gate.sizeOf_spec]
  omega

/-- Root polynomial `q_R` of a `ShareTree`. -/
def rootPoly : ShareTree p Attr → (ZMod p)[X]
  | .leaf _ poly => poly
  | .gate _ poly _ => poly

/-- Root secret `q_R(0)` of a `ShareTree`. -/
def rootSecret (st : ShareTree p Attr) : ZMod p :=
  st.rootPoly.eval 0

/-- Forget the secret polynomials to obtain the underlying `AccessTree`. -/
def toAccessTree : ShareTree p Attr → AccessTree Attr (ZMod p)
  | .leaf a _ => .leaf a
  | .gate k _ children =>
      .gate k (children.attach.map fun ⟨(idx, c), _⟩ => (idx, toAccessTree c))
termination_by st => sizeOf st
decreasing_by exact sizeOf_snd_lt_gate ‹_›

/-- Validity of a top-down Shamir sharing tree (`paper.md:164-169`):
* every leaf has polynomial degree `< 1` (`d_x = k_x - 1 = 0`),
* every gate has `1 ≤ k_x ≤ num_x`, distinct sibling indices, polynomial degree `< k_x`,
  and each child `z` is valid with `q_z(0) = q_x(index(z))`. -/
def Valid : ShareTree p Attr → Prop
  | .leaf _ poly => poly.degree < 1
  | .gate k poly children =>
      1 ≤ k ∧ k ≤ children.length ∧ (children.map Prod.fst).Nodup ∧
        poly.degree < k ∧
        ∀ c ∈ children, Valid c.2 ∧ c.2.rootSecret = poly.eval c.1
termination_by st => sizeOf st
decreasing_by exact sizeOf_snd_lt_gate ‹_›

/-- `rootSecret` at a leaf equals `poly.eval 0`. -/
@[simp]
theorem rootSecret_leaf (a : Attr) (poly : (ZMod p)[X]) :
    (ShareTree.leaf a poly).rootSecret = poly.eval 0 := by
  rfl

/-- `rootSecret` at a gate equals `poly.eval 0`. -/
@[simp]
theorem rootSecret_gate (k : ℕ) (poly : (ZMod p)[X])
    (children : List (ZMod p × ShareTree p Attr)) :
    (ShareTree.gate k poly children).rootSecret = poly.eval 0 := by
  rfl

/-- `toAccessTree` on a leaf. -/
@[simp]
theorem toAccessTree_leaf (a : Attr) (poly : (ZMod p)[X]) :
    (ShareTree.leaf a poly).toAccessTree = AccessTree.leaf a := by
  rw [toAccessTree]

/-- `toAccessTree` on a gate. -/
theorem toAccessTree_gate (k : ℕ) (poly : (ZMod p)[X])
    (children : List (ZMod p × ShareTree p Attr)) :
    (ShareTree.gate k poly children).toAccessTree =
      AccessTree.gate k (children.map fun c => (c.1, c.2.toAccessTree)) := by
  rw [toAccessTree]
  congr 1
  exact list_map_attach children (fun c => (c.1, c.2.toAccessTree))

/-- Validity at a leaf. -/
@[simp]
theorem valid_leaf_iff (a : Attr) (poly : (ZMod p)[X]) :
    (ShareTree.leaf a poly).Valid ↔ poly.degree < 1 := by
  rw [Valid]

/-- Validity at a gate. -/
theorem valid_gate_iff (k : ℕ) (poly : (ZMod p)[X])
    (children : List (ZMod p × ShareTree p Attr)) :
    (ShareTree.gate k poly children).Valid ↔
      1 ≤ k ∧ k ≤ children.length ∧ (children.map Prod.fst).Nodup ∧
        poly.degree < k ∧
        ∀ c ∈ children, c.2.Valid ∧ c.2.rootSecret = poly.eval c.1 := by
  rw [Valid]

/-- Every valid `ShareTree` projects to a `WellFormed` `AccessTree`. -/
theorem wellFormed_toAccessTree :
    ∀ {st : ShareTree p Attr}, st.Valid → st.toAccessTree.WellFormed
  | .leaf a poly, _ => by
      simp
  | .gate k poly children, hval => by
      rw [valid_gate_iff] at hval
      rw [toAccessTree_gate, AccessTree.wellFormed_gate_iff]
      refine ⟨hval.1, by simpa using hval.2.1, ?_, ?_⟩
      · simpa [Function.comp_def] using hval.2.2.1
      · intro c hc
        rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
        exact wellFormed_toAccessTree (hval.2.2.2.2 c' hc').1
termination_by st => sizeOf st
decreasing_by exact sizeOf_snd_lt_gate hc'

/-- Constructive existence of a valid `ShareTree` for any well-formed `AccessTree` and any root
secret `s ∈ ZMod p` (using constant polynomials `Polynomial.C s` when no random tail is needed). -/
noncomputable def ofAccessTreeConst (s : ZMod p) : AccessTree Attr (ZMod p) → ShareTree p Attr
  | .leaf a => .leaf a (Polynomial.C s)
  | .gate k children =>
      .gate k (Polynomial.C s)
        (children.attach.map fun ⟨(idx, c), _⟩ => (idx, ofAccessTreeConst s c))
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf (idx, c) < sizeOf children := List.sizeOf_lt_of_mem ‹_›
  have h2 : sizeOf c < sizeOf (idx, c) := by simp
  simp only [AccessTree.gate.sizeOf_spec]
  omega

/-- `ofAccessTreeConst` preserves the root secret `s`. -/
theorem rootSecret_ofAccessTreeConst (s : ZMod p) (t : AccessTree Attr (ZMod p)) :
    (ofAccessTreeConst s t).rootSecret = s := by
  cases t with
  | leaf a => rw [ofAccessTreeConst]; simp
  | gate k children => rw [ofAccessTreeConst]; simp

/-- `ofAccessTreeConst` recovers the original `AccessTree`. -/
theorem toAccessTree_ofAccessTreeConst (s : ZMod p) :
    ∀ t : AccessTree Attr (ZMod p), (ofAccessTreeConst s t).toAccessTree = t
  | .leaf a => by rw [ofAccessTreeConst]; simp
  | .gate k children => by
      rw [ofAccessTreeConst, toAccessTree_gate]
      congr 1
      have hmap :
          List.map (fun c => (c.1, c.2.toAccessTree))
            (children.attach.map fun ⟨(idx, c), _⟩ => (idx, ofAccessTreeConst s c)) =
          children.attach.map fun ⟨(idx, c), _⟩ => (idx, (ofAccessTreeConst s c).toAccessTree) := by
        simp [List.map_map]
      rw [hmap]
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp only [List.getElem_map, List.getElem_attach]
      exact Prod.ext rfl (toAccessTree_ofAccessTreeConst s children[i].2)
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf children[i] < sizeOf children := List.sizeOf_lt_of_mem (List.getElem_mem hi₂)
  have h2 : sizeOf children[i].2 < sizeOf children[i] := by cases children[i]; simp
  simp only [AccessTree.gate.sizeOf_spec]
  omega

/-- `ofAccessTreeConst` produces a `Valid` `ShareTree` whenever the input `AccessTree` is
`WellFormed`. -/
theorem valid_ofAccessTreeConst (s : ZMod p) :
    ∀ {t : AccessTree Attr (ZMod p)}, t.WellFormed → (ofAccessTreeConst s t).Valid
  | .leaf a, _ => by
      rw [ofAccessTreeConst, valid_leaf_iff]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  | .gate k children, hwf => by
      rw [AccessTree.wellFormed_gate_iff] at hwf
      rw [ofAccessTreeConst, valid_gate_iff]
      refine ⟨hwf.1, by simpa using hwf.2.1, ?_, ?_, ?_⟩
      · have hfst : (children.attach.map fun ⟨(idx, c), _⟩ =>
            (idx, ofAccessTreeConst s c)).map Prod.fst = children.map Prod.fst := by
          rw [List.map_map]
          exact list_map_attach children Prod.fst
        rw [hfst]
        exact hwf.2.2.1
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hwf.1)
      · intro c hc
        rcases List.mem_map.mp hc with ⟨⟨⟨idx, child⟩, hmem⟩, _, rfl⟩
        exact ⟨valid_ofAccessTreeConst s (hwf.2.2.2 _ hmem), by
          simp [rootSecret_ofAccessTreeConst]⟩
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf (idx, child) < sizeOf children := List.sizeOf_lt_of_mem hmem
  have h2 : sizeOf child < sizeOf (idx, child) := by simp
  simp only [AccessTree.gate.sizeOf_spec]
  omega

end ShareTree

/-- Public ciphertext tree produced by Algorithm 3 (`paper.md:172-174`): replaces every leaf
secret share `q_y(0)` by the group pair `(C_y = g₁^{q_y(0)}, C_y' = H(att(y))^{q_y(0)})` without
exposing any polynomials. -/
inductive CiphertextTree (G₁ Attr Idx : Type*) where
  /-- Encrypted leaf node with attribute `attr` and ciphertext pair `(C_y, C_y')`. -/
  | leaf (attr : Attr) (C C' : G₁)
  /-- Internal threshold gate carrying threshold `threshold` and indexed encrypted children. -/
  | gate (threshold : ℕ) (children : List (Idx × CiphertextTree G₁ Attr Idx))

namespace CiphertextTree

private theorem sizeOf_snd_lt_gate {G₁ Attr Idx : Type*} {k : ℕ}
    {children : List (Idx × CiphertextTree G₁ Attr Idx)} {c : Idx × CiphertextTree G₁ Attr Idx}
    (hc : c ∈ children) : sizeOf c.2 < sizeOf (CiphertextTree.gate k children) := by
  have h1 : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hc
  have h2 : sizeOf c.2 < sizeOf c := by cases c; simp
  simp only [CiphertextTree.gate.sizeOf_spec]
  omega

/-- Forget the leaf group elements to obtain the policy `AccessTree`. -/
def toAccessTree {G₁ Attr Idx : Type*} : CiphertextTree G₁ Attr Idx → AccessTree Attr Idx
  | .leaf a _ _ => .leaf a
  | .gate k children =>
      .gate k (children.attach.map fun ⟨(idx, c), _⟩ => (idx, toAccessTree c))
termination_by ct => sizeOf ct
decreasing_by exact sizeOf_snd_lt_gate ‹_›

end CiphertextTree

/-- Encrypt a `ShareTree` into a `CiphertextTree` (`paper.md:172-173`):
`C_y = g₁^{q_y(0)}` and `C_y' = H(att(y))^{q_y(0)}`. -/
def encryptTree {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime] [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK) :
    ShareTree p Attr → CiphertextTree G₁ Attr (ZMod p)
  | .leaf a poly =>
      .leaf a (gpow p bp.gen (poly.eval 0)) (gpow p (pk.hashAttr a) (poly.eval 0))
  | .gate k _ children =>
      .gate k (children.attach.map fun ⟨(idx, c), _⟩ => (idx, encryptTree bp pk c))
termination_by st => sizeOf st
decreasing_by exact ShareTree.sizeOf_snd_lt_gate ‹_›

/-- Equation lemma for `encryptTree` at a leaf. -/
@[simp]
theorem encryptTree_leaf {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime]
    [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (a : Attr) (poly : (ZMod p)[X]) :
    encryptTree bp pk (.leaf a poly) =
      .leaf a (gpow p bp.gen (poly.eval 0)) (gpow p (pk.hashAttr a) (poly.eval 0)) := by
  rw [encryptTree]

/-- Equation lemma for `encryptTree` at a gate. -/
theorem encryptTree_gate {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime]
    [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (k : ℕ) (poly : (ZMod p)[X]) (children : List (ZMod p × ShareTree p Attr)) :
    encryptTree bp pk (.gate k poly children) =
      .gate k (children.map fun c => (c.1, encryptTree bp pk c.2)) := by
  rw [encryptTree]
  congr 1
  exact list_map_attach children (fun c => (c.1, encryptTree bp pk c.2))

/-- Unsigned ciphertext body `CT` produced in Algorithm 3 (`paper.md:172-174`). -/
@[ext]
structure CiphertextBody (p : ℕ) (G₁ Attr : Type*) where
  /-- Encrypted threshold access tree `T` with leaf components `(C_y, C_y')`. -/
  tree : CiphertextTree G₁ Attr (ZMod p)
  /-- Root blinding component `C₁ = h₁^s`. -/
  C₁ : G₁
  /-- Verification-key component `C_{v_k} = h₂^{q_{v_k}(0)}`. -/
  C_vk : G₁
  /-- Verification-key hash component `C'_{v_k} = H(v_k)^{q_{v_k}(0)}`. -/
  C_vk' : G₁
  /-- Top-level interpolation index of the access-tree root `R` (Algorithm 4 line 209). -/
  idxRoot : ZMod p
  /-- Top-level interpolation index of the verification-key branch `v_k` (Algorithm 4 line 209). -/
  idxVK : ZMod p

/-- Signed ciphertext `C = (CT, σ)` with verification key `v_k` (`paper.md:175-176`). -/
@[ext]
structure SignedCiphertext (p : ℕ) (G₁ Attr VK Sig : Type*) where
  /-- Unsigned CP-ABE ciphertext body `CT`. -/
  body : CiphertextBody p G₁ Attr
  /-- Verification key `v_k` of the signer. -/
  vk : VK
  /-- Digital signature `σ = Sign_{s_k}(CT)`. -/
  sig : Sig

/-- Symmetric session key `K = (e(g₁, g₁)^α)^s = e(g₁, g₁)^{αs}` (`paper.md:131,234`). -/
def symmetricKey {p : ℕ} {G₁ G₂ Attr VK : Type*} [CommGroup G₂]
    (pk : PublicKey G₁ G₂ Attr VK) (s : ZMod p) : G₂ :=
  gpow p pk.eAlpha s

/-- Under `setup`, `symmetricKey pk s` equals `e(g₁, g₁)^{α s}`. -/
theorem symmetricKey_setup {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime]
    [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁) (s : ZMod p) :
    symmetricKey (setup bp sec hashAttr hashVK).1 s =
      gpow p (bp.pair bp.gen bp.gen) (sec.α * s) := by
  simp only [symmetricKey, setup_fst_eAlpha]
  rw [← gpow_mul (bp.pow_prime_eq_one_G₂ _)]

/-- Construct the unsigned ciphertext body `CT` from Algorithm 3 (`paper.md:172-174`) given
top-level secret `s`, share tree `st`, verification-key share `qVK0`, and top-level indices
`(idxRoot, idxVK)`. -/
def encryptBody {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime] [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (vk : VK) (s qVK0 idxRoot idxVK : ZMod p) (st : ShareTree p Attr) :
    CiphertextBody p G₁ Attr where
  tree := encryptTree bp pk st
  C₁ := gpow p pk.h₁ s
  C_vk := gpow p pk.h₂ qVK0
  C_vk' := gpow p (pk.hashVK vk) qVK0
  idxRoot := idxRoot
  idxVK := idxVK

/-- `tree` projection of `encryptBody`. -/
@[simp]
theorem encryptBody_tree {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime]
    [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (vk : VK) (s qVK0 idxRoot idxVK : ZMod p) (st : ShareTree p Attr) :
    (encryptBody bp pk vk s qVK0 idxRoot idxVK st).tree = encryptTree bp pk st := by
  rfl

/-- `C₁` projection of `encryptBody`. -/
@[simp]
theorem encryptBody_C₁ {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime]
    [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (vk : VK) (s qVK0 idxRoot idxVK : ZMod p) (st : ShareTree p Attr) :
    (encryptBody bp pk vk s qVK0 idxRoot idxVK st).C₁ = gpow p pk.h₁ s := by
  rfl

/-- `C_vk` projection of `encryptBody`. -/
@[simp]
theorem encryptBody_C_vk {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime]
    [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (vk : VK) (s qVK0 idxRoot idxVK : ZMod p) (st : ShareTree p Attr) :
    (encryptBody bp pk vk s qVK0 idxRoot idxVK st).C_vk = gpow p pk.h₂ qVK0 := by
  rfl

/-- `C_vk'` projection of `encryptBody`. -/
@[simp]
theorem encryptBody_C_vk' {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime]
    [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (vk : VK) (s qVK0 idxRoot idxVK : ZMod p) (st : ShareTree p Attr) :
    (encryptBody bp pk vk s qVK0 idxRoot idxVK st).C_vk' = gpow p (pk.hashVK vk) qVK0 := by
  rfl

/-- `idxRoot` projection of `encryptBody`. -/
@[simp]
theorem encryptBody_idxRoot {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime]
    [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (vk : VK) (s qVK0 idxRoot idxVK : ZMod p) (st : ShareTree p Attr) :
    (encryptBody bp pk vk s qVK0 idxRoot idxVK st).idxRoot = idxRoot := by
  rfl

/-- `idxVK` projection of `encryptBody`. -/
@[simp]
theorem encryptBody_idxVK {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime]
    [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (vk : VK) (s qVK0 idxRoot idxVK : ZMod p) (st : ShareTree p Attr) :
    (encryptBody bp pk vk s qVK0 idxRoot idxVK st).idxVK = idxVK := by
  rfl

end ShareAndCiphertext

section Decryption

/-- Compute the verification-key pairing term `F_{v_k} = e(C_{v_k}, H(v_k) · E) / e(C'_{v_k}, h₂)`
from Algorithm 4 line 191 and Equation (5) (`paper.md:218-224`). -/
def computeFvk {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime] [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (E C_vk C_vk' : G₁) (vk : VK) : G₂ :=
  bp.pair C_vk (pk.hashVK vk * E) / bp.pair C_vk' pk.h₂

/-- Pairing-quotient formula for `computeFvk` (`paper.md:191,219`). -/
theorem computeFvk_eq_div {p : ℕ} {G₁ G₂ Attr VK : Type*} [Fact p.Prime]
    [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (pk : PublicKey G₁ G₂ Attr VK)
    (E C_vk C_vk' : G₁) (vk : VK) :
    computeFvk bp pk E C_vk C_vk' vk = bp.pair C_vk (pk.hashVK vk * E) / bp.pair C_vk' pk.h₂ := by
  rfl

/-- Combine the first `k` decrypted child shares `(index(z), F_z)` in `results` in the exponent
using `lagrangeWeightAtZero`, returning `none` (`⊥`) if fewer than `k` children succeeded
(Algorithm 4 lines 202–205, `paper.md:202-205`). -/
noncomputable def lagrangeCombineShares {p : ℕ} {G₂ : Type*} [Fact p.Prime] [CommGroup G₂]
    (k : ℕ) (results : List (ZMod p × G₂)) : Option G₂ :=
  if k ≤ results.length then
    let chosen := results.take k
    let idxFn : Fin chosen.length → ZMod p := fun i => (chosen.get i).1
    some (∏ i : Fin chosen.length,
      gpow p (chosen.get i).2
        (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero idxFn i))
  else
    none

/-- `lagrangeCombineShares` returns `none` when fewer than `k` child shares are available. -/
theorem lagrangeCombineShares_eq_none {p : ℕ} {G₂ : Type*} [Fact p.Prime] [CommGroup G₂]
    {k : ℕ} {results : List (ZMod p × G₂)} (hlt : results.length < k) :
    lagrangeCombineShares k results = none := by
  simp [lagrangeCombineShares, not_le.mpr hlt]

/-- `lagrangeCombineShares` reconstructs `h ^ poly(0)` whenever at least `k` shares with distinct
indices evaluate `h ^ poly(idx)` for a polynomial `poly` of degree `< k`. -/
theorem lagrangeCombineShares_reconstruct {p : ℕ} {G₂ : Type*} [Fact p.Prime] [CommGroup G₂]
    {k : ℕ} {results : List (ZMod p × G₂)} {poly : (ZMod p)[X]} {h : G₂}
    (hh : h ^ p = 1) (hlen : k ≤ results.length) (hdeg : poly.degree < k)
    (hnodup : (results.map Prod.fst).Nodup)
    (hvals : ∀ r ∈ results, r.2 = gpow p h (poly.eval r.1)) :
    lagrangeCombineShares k results = some (gpow p h (poly.eval 0)) := by
  simp only [lagrangeCombineShares, hlen, ↓reduceIte]
  congr 1
  set chosen := results.take k
  have hclen : chosen.length = k := List.length_take_of_le hlen
  have hcnodup : (chosen.map Prod.fst).Nodup :=
    hnodup.sublist ((List.take_sublist k results).map Prod.fst)
  have hinj : Function.Injective (fun i : Fin chosen.length => (chosen.get i).1) := by
    intro i j hij
    have hget : (chosen.map Prod.fst)[i.1] = (chosen.map Prod.fst)[j.1] := by
      simpa using hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hcnodup).mp hget)
  have hdeg' : poly.degree < Fintype.card (Fin chosen.length) := by
    simpa [Fintype.card_fin, hclen] using hdeg
  have hcongr :
      ∏ i : Fin chosen.length,
        gpow p (chosen.get i).2
          (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero
            (fun j : Fin chosen.length => (chosen.get j).1) i) =
      ∏ i : Fin chosen.length,
        gpow p (gpow p h (poly.eval (chosen.get i).1))
          (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero
            (fun j : Fin chosen.length => (chosen.get j).1) i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmem : chosen.get i ∈ results :=
      List.mem_of_mem_take (List.get_mem chosen i)
    rw [hvals _ hmem]
  rw [hcongr]
  exact lagrangeWeightAtZero_gpow_reconstruct hinj hdeg' hh

/-- Recursive `DecryptNode(CT, SK, x)` of Algorithm 4 (`paper.md:195-205`):
* At a leaf `attr`, if `attr ∈ sk.attrs` returns `e(D_attr, C_y) / e(D_attr', C_y')`, else `none`.
* At a gate `gate k children`, decrypts each child, selects the first `k` decrypted children if
  at least `k` succeed, and combines them in the exponent using
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero`; otherwise
  returns `none` (`⊥`). -/
noncomputable def decryptNode {p : ℕ} {G₁ G₂ Attr Time : Type*}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq Attr]
    (bp : BilinearPairing p G₁ G₂) (sk : SecretKey G₁ Attr Time) :
    CiphertextTree G₁ Attr (ZMod p) → Option G₂
  | .leaf attr C C' =>
      if attr ∈ sk.attrs then
        some (bp.pair (sk.D_attr attr) C / bp.pair (sk.D_attr' attr) C')
      else
        none
  | .gate k children =>
      lagrangeCombineShares k
        (children.attach.filterMap fun ⟨(idx, child), _⟩ =>
          (decryptNode bp sk child).map fun val => (idx, val))
termination_by ct => sizeOf ct
decreasing_by exact CiphertextTree.sizeOf_snd_lt_gate ‹_›

/-- Leaf equation for `decryptNode`. -/
theorem decryptNode_leaf {p : ℕ} {G₁ G₂ Attr Time : Type*}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq Attr]
    (bp : BilinearPairing p G₁ G₂) (sk : SecretKey G₁ Attr Time)
    (attr : Attr) (C C' : G₁) :
    decryptNode bp sk (.leaf attr C C') =
      if attr ∈ sk.attrs then
        some (bp.pair (sk.D_attr attr) C / bp.pair (sk.D_attr' attr) C')
      else
        none := by
  rw [decryptNode]

/-- Gate equation for `decryptNode`. -/
theorem decryptNode_gate {p : ℕ} {G₁ G₂ Attr Time : Type*}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq Attr]
    (bp : BilinearPairing p G₁ G₂) (sk : SecretKey G₁ Attr Time)
    (k : ℕ) (children : List (ZMod p × CiphertextTree G₁ Attr (ZMod p))) :
    decryptNode bp sk (.gate k children) =
      lagrangeCombineShares k
        (children.filterMap fun c => (decryptNode bp sk c.2).map fun val => (c.1, val)) := by
  rw [decryptNode]
  exact congrArg (lagrangeCombineShares k)
    (list_filterMap_attach children fun c => (decryptNode bp sk c.2).map fun val => (c.1, val))

/-- Combine the root pairing share `F_R` and the verification-key pairing share `F_{v_k}` at
top-level indices `idxRoot, idxVK` via Lagrange interpolation at `0` (Algorithm 4 line 209). -/
noncomputable def combineRootAndVK {p : ℕ} {G₂ : Type*} [Fact p.Prime] [CommGroup G₂]
    (idxRoot idxVK : ZMod p) (F_R F_vk : G₂) : G₂ :=
  let idxFn : Fin 2 → ZMod p := ![idxRoot, idxVK]
  let vals : Fin 2 → G₂ := ![F_R, F_vk]
  ∏ i : Fin 2, gpow p (vals i)
    (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero idxFn i)

/-- Exact Lagrange reconstruction for `combineRootAndVK` (Algorithm 4 line 209): given distinct
indices `idxRoot ≠ idxVK` and a degree-`≤ 1` polynomial `qTop`, combining
`F_R = h ^ qTop(idxRoot)` and `F_vk = h ^ qTop(idxVK)` yields `h ^ qTop(0)`. -/
theorem combineRootAndVK_reconstruct {p : ℕ} {G₂ : Type*} [Fact p.Prime] [CommGroup G₂]
    {idxRoot idxVK : ZMod p} (hne : idxRoot ≠ idxVK) {qTop : (ZMod p)[X]}
    (hdeg : qTop.degree < 2) {h : G₂} (hh : h ^ p = 1) :
    combineRootAndVK idxRoot idxVK (gpow p h (qTop.eval idxRoot)) (gpow p h (qTop.eval idxVK)) =
      gpow p h (qTop.eval 0) := by
  unfold combineRootAndVK
  have hinj : Function.Injective (![idxRoot, idxVK] : Fin 2 → ZMod p) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl
  have hdeg' : qTop.degree < Fintype.card (Fin 2) := by
    simpa [Fintype.card_fin] using hdeg
  have hcongr :
      ∏ i : Fin 2,
        gpow p ((![gpow p h (qTop.eval idxRoot), gpow p h (qTop.eval idxVK)] : Fin 2 → G₂) i)
          (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero
            (![idxRoot, idxVK] : Fin 2 → ZMod p) i) =
      ∏ i : Fin 2,
        gpow p (gpow p h (qTop.eval ((![idxRoot, idxVK] : Fin 2 → ZMod p) i)))
          (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero
            (![idxRoot, idxVK] : Fin 2 → ZMod p) i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    fin_cases i <;> rfl
  rw [hcongr]
  exact lagrangeWeightAtZero_gpow_reconstruct hinj hdeg' hh

/-- Final symmetric-key recovery step `K' = e(C₁, D) / A` of Algorithm 4 line 212 and
Equation (6) (`paper.md:229-235`). -/
def recoverKey {p : ℕ} {G₁ G₂ : Type*} [Fact p.Prime] [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (C₁ D : G₁) (A : G₂) : G₂ :=
  bp.pair C₁ D / A

/-- Quotient formula for `recoverKey` (`paper.md:212,229`). -/
theorem recoverKey_eq_div {p : ℕ} {G₁ G₂ : Type*} [Fact p.Prime] [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (C₁ D : G₁) (A : G₂) :
    recoverKey bp C₁ D A = bp.pair C₁ D / A := by
  rfl

/-- Full end-to-end Algorithm 4 decryption (`paper.md:182-213`):
1. Verify digital signature `σ` on `CT` under `v_k` using
   `sigScheme : Cslib.Crypto.Signature.Scheme`.
2. Check that `currentTime` belongs to the user's valid time cover set `sk.validTimes`.
3. Compute `F_{v_k}` (Eq. (5)) and run `decryptNode` on `CT.tree`.
4. Combine `F_R` and `F_{v_k}` to obtain `A` and return `recoverKey bp CT.C₁ sk.D A` (Eq. (6)). -/
noncomputable def decrypt {p : ℕ} {G₁ G₂ Attr VK SignSK Sig Time : Type}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq Attr] [DecidableEq Time]
    (bp : BilinearPairing p G₁ G₂)
    (sigScheme : Cslib.Crypto.Signature.Scheme VK SignSK (CiphertextBody p G₁ Attr) Sig)
    (pk : PublicKey G₁ G₂ Attr VK) (sk : SecretKey G₁ Attr Time)
    (ct : SignedCiphertext p G₁ Attr VK Sig) (currentTime : Time) : Option G₂ :=
  if sigScheme.verify ct.vk ct.body ct.sig && decide (currentTime ∈ sk.validTimes) then
    let F_vk := computeFvk bp pk sk.E ct.body.C_vk ct.body.C_vk' ct.vk
    match decryptNode bp sk ct.body.tree with
    | none => none
    | some F_R =>
        let A := combineRootAndVK ct.body.idxRoot ct.body.idxVK F_R F_vk
        some (recoverKey bp ct.body.C₁ sk.D A)
  else
    none

/-- Decryption aborts (`none`) whenever signature verification fails (`paper.md:187,246`). -/
theorem decrypt_eq_none_of_verify_false {p : ℕ} {G₁ G₂ Attr VK SignSK Sig Time : Type}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq Attr] [DecidableEq Time]
    (bp : BilinearPairing p G₁ G₂)
    (sigScheme : Cslib.Crypto.Signature.Scheme VK SignSK (CiphertextBody p G₁ Attr) Sig)
    (pk : PublicKey G₁ G₂ Attr VK) (sk : SecretKey G₁ Attr Time)
    (ct : SignedCiphertext p G₁ Attr VK Sig) (currentTime : Time)
    (hbad : sigScheme.verify ct.vk ct.body ct.sig = false) :
    decrypt bp sigScheme pk sk ct currentTime = none := by
  simp [decrypt, hbad]

/-- Decryption aborts (`none`) whenever `currentTime ∉ sk.validTimes` (`paper.md:184`). -/
theorem decrypt_eq_none_of_not_mem_validTimes {p : ℕ} {G₁ G₂ Attr VK SignSK Sig Time : Type}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq Attr] [DecidableEq Time]
    (bp : BilinearPairing p G₁ G₂)
    (sigScheme : Cslib.Crypto.Signature.Scheme VK SignSK (CiphertextBody p G₁ Attr) Sig)
    (pk : PublicKey G₁ G₂ Attr VK) (sk : SecretKey G₁ Attr Time)
    (ct : SignedCiphertext p G₁ Attr VK Sig) (currentTime : Time)
    (hexp : currentTime ∉ sk.validTimes) :
    decrypt bp sigScheme pk sk ct currentTime = none := by
  simp [decrypt, hexp]

/-- Decryption aborts (`none`) whenever `decryptNode` outputs `none` (`⊥`, `paper.md:248`). -/
theorem decrypt_eq_none_of_decryptNode_none {p : ℕ} {G₁ G₂ Attr VK SignSK Sig Time : Type}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq Attr] [DecidableEq Time]
    (bp : BilinearPairing p G₁ G₂)
    (sigScheme : Cslib.Crypto.Signature.Scheme VK SignSK (CiphertextBody p G₁ Attr) Sig)
    (pk : PublicKey G₁ G₂ Attr VK) (sk : SecretKey G₁ Attr Time)
    (ct : SignedCiphertext p G₁ Attr VK Sig) (currentTime : Time)
    (hnode : decryptNode bp sk ct.body.tree = none) :
    decrypt bp sigScheme pk sk ct currentTime = none := by
  simp [decrypt, hnode]

/-- When signature verification passes, `currentTime ∈ sk.validTimes`, and `decryptNode` returns
`some F_R`, `decrypt` outputs `some (recoverKey bp ct.body.C₁ sk.D A)`. -/
theorem decrypt_eq_some_of_valid {p : ℕ} {G₁ G₂ Attr VK SignSK Sig Time : Type}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq Attr] [DecidableEq Time]
    (bp : BilinearPairing p G₁ G₂)
    (sigScheme : Cslib.Crypto.Signature.Scheme VK SignSK (CiphertextBody p G₁ Attr) Sig)
    (pk : PublicKey G₁ G₂ Attr VK) (sk : SecretKey G₁ Attr Time)
    (ct : SignedCiphertext p G₁ Attr VK Sig) (currentTime : Time)
    (hsig : sigScheme.verify ct.vk ct.body ct.sig = true)
    (htime : currentTime ∈ sk.validTimes)
    {F_R : G₂} (hnode : decryptNode bp sk ct.body.tree = some F_R) :
    decrypt bp sigScheme pk sk ct currentTime =
      some (recoverKey bp ct.body.C₁ sk.D
        (combineRootAndVK ct.body.idxRoot ct.body.idxVK F_R
          (computeFvk bp pk sk.E ct.body.C_vk ct.body.C_vk' ct.vk))) := by
  simp [decrypt, hsig, htime, hnode]

end Decryption

section MessageSizes

/-- Total message size of Algorithm 1 outputs `(PK, MK)` in Section 5.2 (`paper.md:252`),
counting the 11 group/scalar components
`(|G₁|, |G₂|, |g₁|, |g₂|, |p|, |h₁|, |h₂|, |e(g₁, g₁)^α|, |β₁|, |β₂|, |g₁^α|)`
at uniform element size `elemSize` plus the hash representation size `hashSize`. -/
def setupMessageSize (elemSize hashSize : ℕ) : ℕ :=
  elemSize + elemSize + elemSize + elemSize + elemSize + hashSize +
    elemSize + elemSize + elemSize + elemSize + elemSize + elemSize

/-- Closed-form Algorithm 1 message size (`paper.md:252`): `11 |G₁| + |H|`. -/
theorem setupMessageSize_eq (elemSize hashSize : ℕ) :
    setupMessageSize elemSize hashSize = 11 * elemSize + hashSize := by
  unfold setupMessageSize
  omega

/-- Total message size of the Algorithm 2 secret key `SK = (D, E, {D_j, D_j'}_{j ∈ S})`
in Section 5.2 (`paper.md:252`): `|D| + |E| + |S| · (|D_j| + |D_j'|)`. -/
def secretKeyMessageSize {G₁ Attr Time : Type*} (sk : SecretKey G₁ Attr Time)
    (elemSize : ℕ) : ℕ :=
  elemSize + elemSize + sk.attrs.card * (elemSize + elemSize)

/-- Closed-form Algorithm 2 secret-key message size (`paper.md:252`): `(2 + 2 |S|) |G₁|`. -/
theorem secretKeyMessageSize_eq {G₁ Attr Time : Type*} (sk : SecretKey G₁ Attr Time)
    (elemSize : ℕ) :
    secretKeyMessageSize sk elemSize = (2 + 2 * sk.attrs.card) * elemSize := by
  unfold secretKeyMessageSize
  ring

/-- Total message size of the Algorithm 3 signed ciphertext `C = (CT, σ)` in Section 5.2
(`paper.md:252`): `|CT| + |σ|`. -/
def ciphertextMessageSize (ctSize sigSize : ℕ) : ℕ :=
  ctSize + sigSize

/-- Ciphertext message size equals `|CT| + |σ|` (`paper.md:252`, correcting typo `|α|` to `|σ|`). -/
theorem ciphertextMessageSize_eq (ctSize sigSize : ℕ) :
    ciphertextMessageSize ctSize sigSize = ctSize + sigSize := by
  rfl

end MessageSizes

end Papers.arxiv_2011_06211
