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

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle
public import Papers.arxiv_2012_10049.SecurityDiscrepancies
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.ZMod.Units

/-!
# Repaired IND-sAtt-CPA Security Proof under DBDH in the Random Oracle Model (`arXiv:2012.10049`)

This module formalizes Section 4.2–4.3 (`main.tex:97-116`) and the repaired Section 6 security
reduction (`main.tex:291-368`) of Puneet Bakshi and Sukumar Nandi,
*Privacy Enhanced DigiLocker using Ciphertext-Policy Attribute-Based Encryption*
(`arXiv:2012.10049`), together with concrete non-degenerate joint witnesses on a prime-order
pairing group (`p = 7`).

As demonstrated in `SecurityDiscrepancies.lean`, the literal standard-model reduction in
Section 6 has a key-distribution discrepancy (`D_j = g^{r/b} H(j)^{r_j}` instead of
`g^r H(j)^{r_j}`) and an arbitrary fixed hash `H` with known discrete logarithms admits a
complete key-extraction attack. Modeling `H : Attr → G` as a lazy **Random Oracle** yields a
**zero-loss, exact, perfect simulation** of the full adaptive Phase-I / Challenge / Phase-II
IND-sAtt-CPA game from any symmetric DBDH challenge `(g, g^a, g^b, g^c, Z_μ)`:

* **Setup**: set `α = a b + x'` (`x' ← Unif(ZMod p)`), `β ← Unif((ZMod p)ˣ)`, and
  `e(g, g)^α = e(g^a, g^b) + x' • gT`.
* **Programmed Lazy Random Oracle `H`**:
  - For `j ∈ T*.attrs`: `H(j) = u_j • g` (`u_j ← Unif(ZMod p)`).
  - For `j ∉ T*.attrs`: `H(j) = g^a + u_j • g = (a + u_j) • g` (`u_j ← Unif(ZMod p)`).
* **Phase I & Phase II Key Queries (`S` disjoint from `T*.attrs`)**:
  sample `r' ← Unif(ZMod p)` (implicitly `r = r' - a b`) and for each `j ∈ S` sample
  `r'_j ← Unif(ZMod p)` (implicitly `r_j = b + r'_j`), returning
  `D = ((x' + r') / β) • g`, `D'_j = g^b + r'_j • g`, and
  `D_j = (r' + u_j * r'_j) • g + r'_j • g^a + u_j • g^b`.
* **Challenge Phase**: implicitly set `r_s = c - r_i` (`r_i ← Unif(ZMod p)`), shift every
  subscriber leaf share by `+ c` via `encPartialShares_const_add`, and set
  `C1 = Z_μ + x' • e(g, g^c) + m_bit` and `C2 = β • g^c`.

We also prove `encryptWithReRand_pmf_eq_encryptDirect`: re-randomizing a fresh combined token by
any nonzero `r_{ie} : (ZMod p)ˣ` produces the exact same ciphertext distribution as `r_{ie} = 1`
(rigorously justifying `main.tex:338`).

## Main definitions

* `Papers.arxiv_2012_10049.KeyQueryReply`, `Papers.arxiv_2012_10049.IndSAttCpaOracleSpec`,
  `Papers.arxiv_2012_10049.IndSAttCpaAdversary`: full interactive Phase-I / Challenge / Phase-II
  IND-sAtt-CPA adversary model (`main.tex:100-116`) in the Random Oracle Model.
* `Papers.arxiv_2012_10049.indSAttCpaGame`,
  `Papers.arxiv_2012_10049.indSAttCpaGuessingAdvantage`: the IND-sAtt-CPA security game and
  guessing advantage `|Pr[b' = b] - 1/2|` (`main.tex:116`).
* `Papers.arxiv_2012_10049.simDistinguisher`: exact zero-loss DBDH distinguisher built from any
  IND-sAtt-CPA adversary `A`.
* `Papers.arxiv_2012_10049.dbdhCoinFlipGame`: the paper's coin-flip DBDH guessing
  game (`μ ← Unif(Bool)`, `main.tex:293-298, 355-366`).
* `Papers.arxiv_2012_10049.indSAttCpaFamilyGame`,
  `Papers.arxiv_2012_10049.familySimDistinguisher`: lift to any symmetric
  `Cslib.Crypto.PairingGroupFamily` (`P.G₁ = P.G₀.self`).

## Main results

* `Papers.arxiv_2012_10049.encryptWithReRand_pmf_eq_encryptDirect`: exact distributional
  equivalence between re-randomized token encryption (`r_{ie} ∈ (ZMod p)ˣ`) and `r_{ie} = 1`.
* `Papers.arxiv_2012_10049.sim_dbdhReal_eq_indSAttCpaGame`: exact `PMF` equality between
  `Cslib.Crypto.dbdhRealExperiment` on `simDistinguisher` and `indSAttCpaGame`.
* `Papers.arxiv_2012_10049.sim_dbdhRandom_succProbability`: in `dbdhRandomExperiment`,
  `simDistinguisher` succeeds with exact probability `1 / 2` (`main.tex:361`).
* `Papers.arxiv_2012_10049.indSAttCpa_advantage_eq_dbdhAdvantage`: exact equality
  `indSAttCpaGuessingAdvantage E A = dbdhAdvantage ... (simDistinguisher E A)`.
* `Papers.arxiv_2012_10049.dbdhCoinFlip_advantage_eq_half_indSAttCpa`: in the coin-flip DBDH
  game (`main.tex:365`), the simulator's guessing advantage equals `ε / 2` exactly.
* `Papers.arxiv_2012_10049.indSAttCpaFamily_advantage_eq_dbdh` and
  `Papers.arxiv_2012_10049.negligible_indSAttCpaFamily_of_decisionBDH`: lift to
  `Cslib.Crypto.PairingGroupFamily.DecisionBDH`.
* `Papers.arxiv_2012_10049.nonvacuity_digilocker_cpabe_witness`: joint non-degenerate witness
  on `zmodSymmetricPairing 7` with a 2-of-3 / 2-of-2 overlapping-attribute DigiLocker policy,
  hybrid one-time-pad decryption, discrepancy checks, and an interactive IND-sAtt-CPA adversary.
-/

public section

namespace Papers.arxiv_2012_10049

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.OracleComp (sumHandler)
open scoped NNReal ENNReal

/-! ### 1. Exact re-randomization invariance (`main.tex:226, 338`) -/

/-- Re-randomizing a fresh combined token by any nonzero `r_{ie} : (ZMod E.order)ˣ` produces the
exact same ciphertext distribution as direct encryption with `r_{ie} = 1` (`main.tex:338`). -/
theorem encryptWithReRand_pmf_eq_encryptDirect (E : SymmetricPairing) {Attr : Type*}
    (pk : PublicKey E) (H : Attr → E.G) (T : PolicyTree Attr)
    (rIe : (ZMod E.order)ˣ) (sk : E.GT) :
    ((PMF.uniformOfFintype (ZMod E.order)).bind fun rS =>
     (PMF.uniformOfFintype (ZMod E.order)).bind fun rI =>
     (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) T.subscriberTree)).bind fun coinsS =>
     (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) T.issuerTree)).bind fun coinsI =>
       PMF.pure <| encryptFromToken
         (combineTokens
           (genPartialToken E pk H T.subscriberTree rS coinsS)
           (genPartialToken E pk H T.issuerTree rI coinsI))
         (rIe : ZMod E.order) sk) =
    ((PMF.uniformOfFintype (ZMod E.order)).bind fun rS =>
     (PMF.uniformOfFintype (ZMod E.order)).bind fun rI =>
     (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) T.subscriberTree)).bind fun coinsS =>
     (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) T.issuerTree)).bind fun coinsI =>
       PMF.pure <| encryptDirect E pk H T rS rI coinsS coinsI sk) := by
  have hmul : Function.Bijective (fun x : ZMod E.order => (rIe : ZMod E.order) * x) :=
    (Units.mulLeft rIe).bijective
  have hcS := smulEncPartialCoins_bijective rIe T.subscriberTree
  have hcI := smulEncPartialCoins_bijective rIe T.issuerTree
  simp_rw [encryptFromToken_eq_encryptDirect_smul]
  refine PMF.uniformOfFintype_bind_bijective hmul fun rS => ?_
  refine PMF.uniformOfFintype_bind_bijective hmul fun rI => ?_
  refine PMF.uniformOfFintype_bind_bijective hcS fun coinsS => ?_
  exact PMF.uniformOfFintype_bind_bijective hcI fun coinsI => rfl

/-! ### 2. Interactive ROM IND-sAtt-CPA model (`main.tex:100-116`) -/

/-- Reply to a finite-list attribute key-generation query `KeyGen(S)`: the master element `D` and
the list of per-attribute pairs `(j, (D_j, D'_j))` (`main.tex:243-249, 336`). -/
abbrev KeyQueryReply (E : SymmetricPairing) (Attr : Type) : Type :=
  E.G × List (Attr × E.G × E.G)

/-- Oracle interface available to an IND-sAtt-CPA adversary in the Random Oracle Model:
- `.inl a`: query the random oracle `H(a) ∈ G`;
- `.inr S`: request a private key for finite attribute list `S`, receiving `none` if any `j ∈ S`
  appears in the challenge policy `T*` (`main.tex:108, 112`). -/
abbrev IndSAttCpaOracleSpec (E : SymmetricPairing) (Attr : Type) : Attr ⊕ List Attr → Type :=
  Sum.elim (fun _ => E.G) (fun _ => Option (KeyQueryReply E Attr))

/-- Full interactive 3-phase IND-sAtt-CPA adversary (`main.tex:100-116`) in the Random Oracle
Model: commits to a challenge policy `init` in Init Phase, interacts adaptively with `H` and
`KeyGen` in Phase I to output `(m₀, m₁)` and state `σ₁`, and interacts adaptively with `H` and
`KeyGen` in Phase II on the challenge ciphertext to output a guess bit `b'`. -/
structure IndSAttCpaAdversary (E : SymmetricPairing) (Attr : Type) (σ₁ : Type) where
  /-- Challenge access policy `T*` chosen in Init Phase (`main.tex:104`). -/
  init : PolicyTree Attr
  /-- Phase I (`main.tex:108-110`): given `APK`, outputs challenge pair `(m₀, m₁)` and state. -/
  phase1 : PublicKey E → ProbOracleComp (IndSAttCpaOracleSpec E Attr) ((E.GT × E.GT) × σ₁)
  /-- Phase II (`main.tex:112-114`): given saved state and challenge ciphertext, outputs `b'`. -/
  phase2 : σ₁ → Ciphertext E init → ProbOracleComp (IndSAttCpaOracleSpec E Attr) Bool

/-- Lazy random-oracle cache storing `(attribute, discrete-log)` pairs in `List (Attr × ZMod p)`. -/
abbrev Cache (E : SymmetricPairing) (Attr : Type) : Type :=
  List (Attr × ZMod E.order)

/-- Lazy sampling of a single attribute's discrete logarithm in `Cache`: returns the cached
exponent if present, otherwise samples uniformly from `ZMod E.order` and prepends `(a, u)`. -/
noncomputable def lookupOrSample (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (a : Attr) : StateT (Cache E Attr) ProbComp (ZMod E.order) := fun cache =>
  match cache.lookup a with
  | some u => pure (u, cache)
  | none => do
      let u ← ProbComp.uniform (ZMod E.order)
      pure (u, (a, u) :: cache)

/-- Populate a list of attributes into the lazy random-oracle cache. -/
noncomputable def populateAttrs (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr] :
    List Attr → StateT (Cache E Attr) ProbComp PUnit
  | [] => pure PUnit.unit
  | a :: rest => do
      let _ ← lookupOrSample E a
      populateAttrs E rest

/-- Extract the hash function `H(a) = (cache.lookup a).getD 0 • g` represented by `cache`. -/
def hashFromCache (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (cache : Cache E Attr) (a : Attr) : E.G :=
  (cache.lookup a).getD 0 • E.gen

/-- Check whether every attribute in `S` is disjoint from `T.attrs` (`main.tex:108, 112`). -/
def isAdmissibleQuery {Attr : Type} [DecidableEq Attr] (T : PolicyTree Attr)
    (S : List Attr) : Bool :=
  S.all fun j => decide (j ∉ T.attrs)

/-- Build the real key-component list `[(j, (r • g + r_j • H(j), r_j • g)) | j ∈ S]` using the
lazy random oracle `cache`. -/
noncomputable def buildRealKeyList (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (r : ZMod E.order) :
    List Attr → StateT (Cache E Attr) ProbComp (List (Attr × E.G × E.G))
  | [] => pure []
  | j :: rest => do
      let hJ ← lookupOrSample E j
      let rJ ← StateT.lift (ProbComp.uniform (ZMod E.order))
      let tail ← buildRealKeyList E r rest
      pure ((j, (r • E.gen + rJ • (hJ • E.gen), rJ • E.gen)) :: tail)

/-- Real IND-sAtt-CPA oracle handler for `H` and `KeyGen` (`main.tex:108, 112, 239-249`). -/
noncomputable def realOracleHandler (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (T : PolicyTree Attr) (α : ZMod E.order) (β : (ZMod E.order)ˣ) :
    (q : Attr ⊕ List Attr) → StateT (Cache E Attr) ProbComp (IndSAttCpaOracleSpec E Attr q)
  | .inl j => do
      let hJ ← lookupOrSample E j
      pure (hJ • E.gen)
  | .inr S =>
      if isAdmissibleQuery T S then do
        let r ← StateT.lift (ProbComp.uniform (ZMod E.order))
        let dComp := ((α + r) * ((β⁻¹ : (ZMod E.order)ˣ) : ZMod E.order)) • E.gen
        let comps ← buildRealKeyList E r S
        pure (some (dComp, comps))
      else
        pure none

/-- Execute an oracle program with a stateful `ProbComp` handler starting from `cache`. -/
noncomputable def runOracleProg {Query α State : Type} {spec : Query → Type}
    (handler : (q : Query) → StateT State ProbComp (spec q))
    (prog : ProbOracleComp spec α) (s : State) : ProbComp (α × State) :=
  (OracleComp.interpret (sumHandler (fun n => StateT.lift (ProbComp.unifFin n)) handler) prog).run s

/-- The real IND-sAtt-CPA game in the Random Oracle Model (`main.tex:100-116`): returns `true`
iff the adversary's guess `b'` equals the secret challenge bit `bit`. -/
noncomputable def indSAttCpaProg (E : SymmetricPairing) {Attr σ₁ : Type} [DecidableEq Attr]
    (A : IndSAttCpaAdversary E Attr σ₁) : ProbComp Bool := do
  let α ← ProbComp.uniform (ZMod E.order)
  let β ← ProbComp.uniform (ZMod E.order)ˣ
  let pk := (setupDet E α β).1
  let handler := realOracleHandler E A.init α β
  let (((m₀, m₁), st₁), cache₁) ← runOracleProg handler (A.phase1 pk) []
  let (_, cache₂) ← populateAttrs E A.init.attrsList cache₁
  let bit ← ProbComp.uniform Bool
  let rS ← ProbComp.uniform (ZMod E.order)
  let rI ← ProbComp.uniform (ZMod E.order)
  let coinsS ← ProbComp.uniform (EncPartialCoins (ZMod E.order) A.init.subscriberTree)
  let coinsI ← ProbComp.uniform (EncPartialCoins (ZMod E.order) A.init.issuerTree)
  let ct := encryptDirect E pk (hashFromCache E cache₂) A.init rS rI coinsS coinsI
    (if bit then m₁ else m₀)
  let (guess, _) ← runOracleProg handler (A.phase2 st₁ ct) cache₂
  pure (guess == bit)

/-- Probability-distribution form of the IND-sAtt-CPA game (`Game = PMF Bool`). -/
noncomputable def indSAttCpaGame (E : SymmetricPairing) {Attr σ₁ : Type} [DecidableEq Attr]
    (A : IndSAttCpaAdversary E Attr σ₁) : Game :=
  ProbComp.eval (indSAttCpaProg E A)

/-- IND-sAtt-CPA guessing advantage `ε = |Pr[b' = b] - 1/2|` (`main.tex:116`). -/
noncomputable def indSAttCpaGuessingAdvantage (E : SymmetricPairing) {Attr σ₁ : Type}
    [DecidableEq Attr] (A : IndSAttCpaAdversary E Attr σ₁) : ℝ≥0 :=
  Game.guessingAdvantage (indSAttCpaGame E A)

/-! ### 3. Repaired zero-loss DBDH simulator in the Random Oracle Model -/

/-- Build the simulated key-component list for `S` disjoint from `T*.attrs`, using only
`u_a = a • g` and `u_b = b • g`: for each `j ∈ S` with programmed `H(j) = u_a + u_j • g`,
sets `D_j = (r' + u_j * r'_j) • g + r'_j • u_a + u_j • u_b` and `D'_j = u_b + r'_j • g`. -/
noncomputable def buildSimKeyList (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (uA uB : E.G) (r' : ZMod E.order) :
    List Attr → StateT (Cache E Attr) ProbComp (List (Attr × E.G × E.G))
  | [] => pure []
  | j :: rest => do
      let uJ ← lookupOrSample E j
      let r'J ← StateT.lift (ProbComp.uniform (ZMod E.order))
      let tail ← buildSimKeyList E uA uB r' rest
      let dj := (r' + uJ * r'J) • E.gen + r'J • uA + uJ • uB
      let dj' := uB + r'J • E.gen
      pure ((j, (dj, dj')) :: tail)

/-- Simulated IND-sAtt-CPA oracle handler using ONLY `(u_a, u_b)` from the DBDH tuple, `x'`,
and `β` (never knowing `a, b, α`). -/
noncomputable def simOracleHandler (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (T : PolicyTree Attr) (x' : ZMod E.order) (β : (ZMod E.order)ˣ) (uA uB : E.G) :
    (q : Attr ⊕ List Attr) → StateT (Cache E Attr) ProbComp (IndSAttCpaOracleSpec E Attr q)
  | .inl j => do
      let uJ ← lookupOrSample E j
      pure (if j ∈ T.attrs then uJ • E.gen else uA + uJ • E.gen)
  | .inr S =>
      if isAdmissibleQuery T S then do
        let r' ← StateT.lift (ProbComp.uniform (ZMod E.order))
        let dComp := ((x' + r') * ((β⁻¹ : (ZMod E.order)ˣ) : ZMod E.order)) • E.gen
        let comps ← buildSimKeyList E uA uB r' S
        pure (some (dComp, comps))
      else
        pure none

/-- Build the simulated challenge ciphertext from `(x', β, u_c, z)` and populated cache `cache₂`,
with implicit subscriber root secret `r_s = c - r_i` (`c` unknown to the simulator!). -/
noncomputable def buildSimChallengeCiphertext (E : SymmetricPairing) {Attr : Type}
    [DecidableEq Attr] (T : PolicyTree Attr) (x' : ZMod E.order) (β : (ZMod E.order)ˣ)
    (uC : E.G) (z : E.GT) (cache : Cache E Attr) (rI : ZMod E.order)
    (coinsS : EncPartialCoins (ZMod E.order) T.subscriberTree)
    (coinsI : EncPartialCoins (ZMod E.order) T.issuerTree) (m : E.GT) : Ciphertext E T :=
  have : Fact E.order.Prime := ⟨E.prime_order⟩
  { c1 := z + x' • E.pair E.gen uC + m
    c2 := (β : ZMod E.order) • uC
    subLeaves := LeafShares.mapWithAttr
      (fun a qTilde =>
        let c3 := uC + qTilde • E.gen
        let hA := (cache.lookup a).getD 0
        (c3, hA • c3))
      (encPartialShares T.subscriberTree (-rI) coinsS)
    issLeaves := LeafShares.mapWithAttr
      (fun a q =>
        let hA := (cache.lookup a).getD 0
        (q • E.gen, (q * hA) • E.gen))
      (encPartialShares T.issuerTree rI coinsI) }

/-- Concrete DBDH distinguisher built from any IND-sAtt-CPA adversary `A` (`main.tex:292-368`,
repaired in the ROM): accepts a DBDH tuple `(u₀, u₁, v₀, w₁, z)` representing
`(a • g, a • g, b • g, c • g, z)` and outputs `true` iff `A`'s guess `b'` matches `bit`. -/
noncomputable def simDistinguisher (E : SymmetricPairing) {Attr σ₁ : Type} [DecidableEq Attr]
    (A : IndSAttCpaAdversary E Attr σ₁) :
    E.G → E.G → E.G → E.G → E.GT → ProbComp Bool :=
  fun u₀ _ v₀ w₁ z => do
    let x' ← ProbComp.uniform (ZMod E.order)
    let β ← ProbComp.uniform (ZMod E.order)ˣ
    let pk : PublicKey E := ⟨(β : ZMod E.order) • E.gen, E.pair u₀ v₀ + x' • E.genT⟩
    let handler := simOracleHandler E A.init x' β u₀ v₀
    let (((m₀, m₁), st₁), cache₁) ← runOracleProg handler (A.phase1 pk) []
    let (_, cache₂) ← populateAttrs E A.init.attrsList cache₁
    let bit ← ProbComp.uniform Bool
    let rI ← ProbComp.uniform (ZMod E.order)
    let coinsS ← ProbComp.uniform (EncPartialCoins (ZMod E.order) A.init.subscriberTree)
    let coinsI ← ProbComp.uniform (EncPartialCoins (ZMod E.order) A.init.issuerTree)
    let ct := buildSimChallengeCiphertext E A.init x' β w₁ z cache₂ rI coinsS coinsI
      (if bit then m₁ else m₀)
    let (guess, _) ← runOracleProg handler (A.phase2 st₁ ct) cache₂
    pure (guess == bit)

/-! ### 4. State-simulation proofs for exact real-world equality -/

/-- State representation mapping the simulator's cache `cache` to the real random oracle's cache:
leaves entries `j ∈ T.attrs` unchanged and shifts entries `j ∉ T.attrs` by `+ a`. -/
def representCache (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (a : ZMod E.order) (T : PolicyTree Attr) : Cache E Attr → Cache E Attr :=
  List.map fun p => (p.1, if p.1 ∈ T.attrs then p.2 else a + p.2)

private theorem lookup_representCache (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (a : ZMod E.order) (T : PolicyTree Attr) (cache : Cache E Attr) (j : Attr) :
    (representCache E a T cache).lookup j =
      (cache.lookup j).map (fun u => if j ∈ T.attrs then u else a + u) := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    simp only [representCache, List.map_cons, List.lookup_cons]
    by_cases hjk : j == k
    · have heq : j = k := eq_of_beq hjk
      subst heq
      simp only [beq_self_eq_true, Option.map_some]
    · simp only [hjk]
      exact ih

private theorem lookupOrSample_sim_in (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (a : ZMod E.order) (T : PolicyTree Attr) (j : Attr) (hj : j ∈ T.attrs)
    (cache : Cache E Attr) :
    (ProbComp.eval (lookupOrSample E j cache)).map
        (fun p => (p.1, representCache E a T p.2)) =
      ProbComp.eval (lookupOrSample E j (representCache E a T cache)) := by
  unfold lookupOrSample
  rw [lookup_representCache]
  cases h : cache.lookup j with
  | some u =>
    simp [hj, ProbComp.eval_pure]
  | none =>
    simp only [Option.map_none, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, representCache, List.map_cons, hj, ↓reduceIte]

private theorem lookupOrSample_sim_notMem (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (a : ZMod E.order) (T : PolicyTree Attr) (j : Attr) (hj : j ∉ T.attrs)
    (cache : Cache E Attr) :
    (ProbComp.eval (lookupOrSample E j cache)).map
        (fun p => (a + p.1, representCache E a T p.2)) =
      ProbComp.eval (lookupOrSample E j (representCache E a T cache)) := by
  unfold lookupOrSample
  rw [lookup_representCache]
  cases h : cache.lookup j with
  | some u =>
    simp [hj, ProbComp.eval_pure]
  | none =>
    simp only [Option.map_none, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, representCache, List.map_cons, hj, ↓reduceIte]
    exact PMF.uniformOfFintype_bind_add_left a
      (fun u => PMF.pure (u, (j, u) :: representCache E a T cache))

private theorem eval_freeM_pure {α : Type} (a : α) :
    ProbComp.eval (PFunctor.FreeM.pure a) = PMF.pure a :=
  ProbComp.eval_pure a

private theorem eval_freeM_bind {α β : Type} (p : ProbComp α) (f : α → ProbComp β) :
    ProbComp.eval (PFunctor.FreeM.bind p f) =
      (ProbComp.eval p).bind (fun a => ProbComp.eval (f a)) :=
  ProbComp.eval_bind p f

private theorem populateAttrs_sim (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (a : ZMod E.order) (T : PolicyTree Attr) :
    ∀ (L : List Attr), (∀ j ∈ L, j ∈ T.attrs) → ∀ (cache : Cache E Attr),
      (ProbComp.eval (populateAttrs E L cache)).map
          (fun p => (p.1, representCache E a T p.2)) =
        ProbComp.eval (populateAttrs E L (representCache E a T cache))
  | [], _, cache => by
    simp only [populateAttrs, Pure.pure, StateT.pure, eval_freeM_pure, PMF.pure_map]
  | j :: rest, hL, cache => by
    have hj : j ∈ T.attrs := hL j (by simp)
    have hrest : ∀ k ∈ rest, k ∈ T.attrs := fun k hk => hL k (by simp [hk])
    simp only [populateAttrs, Bind.bind, StateT.bind, eval_freeM_bind, PMF.map_bind]
    have hstep := lookupOrSample_sim_in E a T j hj cache
    rw [← hstep, PMF.bind_map]
    congr 1
    funext ⟨u, cache'⟩
    exact populateAttrs_sim E a T rest hrest cache'

private theorem buildSimKeyList_sim (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (a b r' : ZMod E.order) (T : PolicyTree Attr) :
    ∀ (S : List Attr), (∀ j ∈ S, j ∉ T.attrs) → ∀ (cache : Cache E Attr),
      (ProbComp.eval (buildSimKeyList E (a • E.gen) (b • E.gen) r' S cache)).map
          (fun p => (p.1, representCache E a T p.2)) =
        ProbComp.eval (buildRealKeyList E (r' - a * b) S (representCache E a T cache))
  | [], _, cache => by
    simp only [buildSimKeyList, buildRealKeyList, Pure.pure, StateT.pure,
      eval_freeM_pure, PMF.pure_map]
  | j :: rest, hS, cache => by
    have hj : j ∉ T.attrs := hS j (by simp)
    have hrest : ∀ k ∈ rest, k ∉ T.attrs := fun k hk => hS k (by simp [hk])
    have hstep := lookupOrSample_sim_notMem E a T j hj cache
    simp only [buildSimKeyList, buildRealKeyList, Bind.bind, StateT.bind, StateT.lift,
      Pure.pure, StateT.pure, eval_freeM_bind, ProbComp.eval_uniform, eval_freeM_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
    rw [← hstep, PMF.bind_map]
    congr 1
    funext ⟨uJ, cache₁⟩
    dsimp only [Function.comp_apply]
    refine Eq.trans ?_ (PMF.uniformOfFintype_bind_add_left b _)
    congr 1
    funext r'J
    have hkey :
        ((r' + uJ * r'J) • E.gen + r'J • (a • E.gen) + uJ • (b • E.gen),
          b • E.gen + r'J • E.gen) =
        ((r' - a * b) • E.gen + (b + r'J) • ((a + uJ) • E.gen), (b + r'J) • E.gen) := by
      refine Prod.ext ?_ (add_smul b r'J E.gen).symm
      simp only [smul_smul, ← add_smul]
      congr 1
      ring
    rw [hkey]
    have hih := buildSimKeyList_sim E a b r' T rest hrest cache₁
    calc
      ((ProbComp.eval (buildSimKeyList E (a • E.gen) (b • E.gen) r' rest cache₁)).bind fun q =>
          (PMF.pure ((j, ((r' - a * b) • E.gen + (b + r'J) • ((a + uJ) • E.gen),
            (b + r'J) • E.gen)) :: q.1, q.2)).map
            (fun p => (p.1, representCache E a T p.2)))
        = ((ProbComp.eval (buildSimKeyList E (a • E.gen) (b • E.gen) r' rest cache₁)).map
            (fun p => (p.1, representCache E a T p.2))).bind fun q =>
            PMF.pure ((j, ((r' - a * b) • E.gen + (b + r'J) • ((a + uJ) • E.gen),
              (b + r'J) • E.gen)) :: q.1, q.2) := by
          simp only [PMF.pure_map, PMF.bind_map]
          rfl
      _ = _ := by rw [hih]

private theorem simOracleHandler_step (E : SymmetricPairing) {Attr : Type} [DecidableEq Attr]
    (T : PolicyTree Attr) (a b x' : ZMod E.order) (β : (ZMod E.order)ˣ)
    (q : Attr ⊕ List Attr) (cache : Cache E Attr) :
    (ProbComp.eval (simOracleHandler E T x' β (a • E.gen) (b • E.gen) q cache)).map
        (fun p => (p.1, representCache E a T p.2)) =
      ProbComp.eval (realOracleHandler E T (a * b + x') β q (representCache E a T cache)) := by
  cases q with
  | inl j =>
    simp only [simOracleHandler, realOracleHandler, Bind.bind, StateT.bind,
      Pure.pure, StateT.pure, eval_freeM_bind, eval_freeM_pure, PMF.map_bind, PMF.pure_map]
    by_cases hj : j ∈ T.attrs
    · simp only [hj, ↓reduceIte]
      rw [← lookupOrSample_sim_in E a T j hj cache, PMF.bind_map]
      rfl
    · simp only [hj, ↓reduceIte]
      rw [← lookupOrSample_sim_notMem E a T j hj cache, PMF.bind_map]
      congr 1
      funext ⟨uJ, cache'⟩
      dsimp only [Function.comp_apply]
      rw [add_smul]
  | inr S =>
    unfold simOracleHandler realOracleHandler
    by_cases hadm : isAdmissibleQuery T S = true
    · simp only [hadm, ↓reduceIte]
      have hS : ∀ j ∈ S, j ∉ T.attrs := by
        intro j hj
        have hall := List.all_eq_true.mp hadm j hj
        exact of_decide_eq_true hall
      simp only [Bind.bind, StateT.bind, StateT.lift, Pure.pure, StateT.pure,
        eval_freeM_bind, ProbComp.eval_uniform, eval_freeM_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      have hbij : Function.Bijective (fun r' : ZMod E.order => r' - a * b) :=
        (Equiv.subRight (a * b)).bijective
      refine PMF.uniformOfFintype_bind_bijective hbij fun r' => ?_
      have hd :
          ((x' + r') * ((β⁻¹ : (ZMod E.order)ˣ) : ZMod E.order)) • E.gen =
          ((a * b + x' + (r' - a * b)) * ((β⁻¹ : (ZMod E.order)ˣ) : ZMod E.order)) • E.gen := by
        congr 2
        ring
      rw [hd, ← buildSimKeyList_sim E a b r' T S hS cache, PMF.bind_map]
      rfl
    · simp only [hadm, Bool.false_eq_true, ↓reduceIte, Pure.pure, StateT.pure,
        eval_freeM_pure, PMF.pure_map]

private theorem runOracleProg_sim (E : SymmetricPairing) {Attr α : Type} [DecidableEq Attr]
    (T : PolicyTree Attr) (a b x' : ZMod E.order) (β : (ZMod E.order)ˣ)
    (prog : ProbOracleComp (IndSAttCpaOracleSpec E Attr) α) (cache : Cache E Attr) :
    (ProbComp.eval (runOracleProg (simOracleHandler E T x' β (a • E.gen) (b • E.gen)) prog
        cache)).map (fun p => (p.1, representCache E a T p.2)) =
      ProbComp.eval (runOracleProg (realOracleHandler E T (a * b + x') β) prog
        (representCache E a T cache)) := by
  unfold runOracleProg
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.eval_run_interpret]
  exact ProbOracleComp.run_interpret_map_state _ _ (representCache E a T)
    (simOracleHandler_step E T a b x' β) prog cache

private theorem buildSimChallengeCiphertext_eq_encryptDirect (E : SymmetricPairing) {Attr : Type}
    [DecidableEq Attr] (T : PolicyTree Attr) (a b c x' rI : ZMod E.order) (β : (ZMod E.order)ˣ)
    (cache : Cache E Attr)
    (coinsS : EncPartialCoins (ZMod E.order) T.subscriberTree)
    (coinsI : EncPartialCoins (ZMod E.order) T.issuerTree) (m : E.GT) :
    buildSimChallengeCiphertext E T x' β (c • E.gen) ((a * b * c) • E.genT) cache rI
        coinsS coinsI m =
      encryptDirect E (setupDet E (a * b + x') β).1
        (hashFromCache E (representCache E a T cache)) T (c - rI) rI coinsS coinsI m := by
  have : Fact E.order.Prime := ⟨E.prime_order⟩
  ext
  · unfold buildSimChallengeCiphertext
    dsimp only
    rw [encryptDirect_eq_encryptFromToken, encryptFromToken_c1, combineTokens_c1, one_smul,
      map_smul, E.pair_gen, smul_smul, ← add_smul]
    congr 2
    ring
  · unfold buildSimChallengeCiphertext
    dsimp only
    rw [encryptDirect_eq_encryptFromToken, encryptFromToken_c2, combineTokens_c2, one_smul,
      smul_smul]
    congr 1
    ring
  · unfold buildSimChallengeCiphertext
    dsimp only
    rw [encryptDirect_eq_encryptFromToken, encryptFromToken_subLeaves, combineTokens_subLeaves,
      genPartialToken_leafPairs, LeafShares.map_mapWithAttr]
    have hshift :
        encPartialShares T.subscriberTree (c - rI) coinsS =
        LeafShares.map (c + ·) (encPartialShares T.subscriberTree (-rI) coinsS) := by
      rw [sub_eq_add_neg, encPartialShares_const_add]
    rw [hshift, LeafShares.mapWithAttr_map]
    refine LeafShares.mapWithAttr_congr_on_attrs (fun attr hattr qTilde => ?_) _
    have hT : attr ∈ T.attrs := (PolicyTree.mem_attrs_iff T attr).mpr (Or.inl hattr)
    have hlk : ((representCache E a T cache).lookup attr).getD 0 =
        (cache.lookup attr).getD 0 := by
      rw [lookup_representCache]
      cases cache.lookup attr <;> simp [hT]
    dsimp only [hashFromCache]
    rw [hlk, one_smul, one_smul, ← add_smul, smul_smul, smul_smul, mul_comm]
  · unfold buildSimChallengeCiphertext
    dsimp only
    rw [encryptDirect_eq_encryptFromToken, encryptFromToken_issLeaves, combineTokens_issLeaves,
      genPartialToken_leafPairs, LeafShares.map_mapWithAttr]
    refine LeafShares.mapWithAttr_congr_on_attrs (fun attr hattr q => ?_) _
    have hT : attr ∈ T.attrs := (PolicyTree.mem_attrs_iff T attr).mpr (Or.inr hattr)
    have hlk : ((representCache E a T cache).lookup attr).getD 0 =
        (cache.lookup attr).getD 0 := by
      rw [lookup_representCache]
      cases cache.lookup attr <;> simp [hT]
    dsimp only [hashFromCache]
    rw [hlk, one_smul, one_smul, smul_smul]

/-! ### 5. Exact main security reduction theorems (`main.tex:291-368`) -/

/-- **Exact real-world simulation equality (`main.tex:355-358`, repaired in the ROM)**:
running `Cslib.Crypto.dbdhRealExperiment` on `simDistinguisher E A` yields the **exact** same
`PMF Bool` distribution as `indSAttCpaGame E A` (zero simulation loss!). -/
theorem sim_dbdhReal_eq_indSAttCpaGame (E : SymmetricPairing) {Attr σ₁ : Type} [DecidableEq Attr]
    (A : IndSAttCpaAdversary E Attr σ₁) :
    ProbComp.eval (dbdhRealExperiment E.order E.gen E.gen E.genT (simDistinguisher E A)) =
      indSAttCpaGame E A := by
  rw [eval_dbdhRealExperiment]
  unfold simDistinguisher indSAttCpaGame indSAttCpaProg
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  have hinner (a b : ZMod E.order) :
      ((PMF.uniformOfFintype (ZMod E.order)).bind fun c =>
       (PMF.uniformOfFintype (ZMod E.order)).bind fun x' =>
       (PMF.uniformOfFintype (ZMod E.order)ˣ).bind fun β =>
       (ProbComp.eval (runOracleProg
         (simOracleHandler E A.init x' β (a • E.gen) (b • E.gen))
         (A.phase1 ⟨(β : ZMod E.order) • E.gen, E.pair (a • E.gen) (b • E.gen) + x' • E.genT⟩)
         [])).bind fun p₁ =>
       (ProbComp.eval (populateAttrs E A.init.attrsList p₁.2)).bind fun p₂ =>
       (PMF.uniformOfFintype Bool).bind fun bit =>
       (PMF.uniformOfFintype (ZMod E.order)).bind fun rI =>
       (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) A.init.subscriberTree)).bind
         fun coinsS =>
       (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) A.init.issuerTree)).bind
         fun coinsI =>
       (ProbComp.eval (runOracleProg
         (simOracleHandler E A.init x' β (a • E.gen) (b • E.gen))
         (A.phase2 p₁.1.2 (buildSimChallengeCiphertext E A.init x' β (c • E.gen)
           ((a * b * c) • E.genT) p₂.2 rI coinsS coinsI (if bit then p₁.1.1.2 else p₁.1.1.1)))
         p₂.2)).bind fun p₃ =>
       PMF.pure (p₃.1 == bit)) =
      ((PMF.uniformOfFintype (ZMod E.order)).bind fun α =>
       (PMF.uniformOfFintype (ZMod E.order)ˣ).bind fun β =>
       (ProbComp.eval (runOracleProg
         (realOracleHandler E A.init α β)
         (A.phase1 (setupDet E α β).1) [])).bind fun p₁ =>
       (ProbComp.eval (populateAttrs E A.init.attrsList p₁.2)).bind fun p₂ =>
       (PMF.uniformOfFintype Bool).bind fun bit =>
       (PMF.uniformOfFintype (ZMod E.order)).bind fun rS =>
       (PMF.uniformOfFintype (ZMod E.order)).bind fun rI =>
       (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) A.init.subscriberTree)).bind
         fun coinsS =>
       (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) A.init.issuerTree)).bind
         fun coinsI =>
       (ProbComp.eval (runOracleProg
         (realOracleHandler E A.init α β)
         (A.phase2 p₁.1.2 (encryptDirect E (setupDet E α β).1 (hashFromCache E p₂.2)
           A.init rS rI coinsS coinsI (if bit then p₁.1.1.2 else p₁.1.1.1)))
         p₂.2)).bind fun p₃ =>
       PMF.pure (p₃.1 == bit)) := by
    -- Push `c` past `x'`, `β`, `phase1`, `populateAttrs`, and `bit`, and shift `x' ↦ a * b + x'`.
    rw [PMF.bind_comm]
    refine Eq.trans ?_ (PMF.uniformOfFintype_bind_add_left (a * b) _)
    congr 1
    funext x'
    rw [PMF.bind_comm]
    congr 1
    funext β
    have hpkβ :
        (⟨(β : ZMod E.order) • E.gen, E.pair (a • E.gen) (b • E.gen) + x' • E.genT⟩ : PublicKey E) =
        (setupDet E (a * b + x') β).1 := by
      ext
      · rw [setupDet_pk_gBeta]
      · rw [setupDet_pk_eggAlpha, E.pair_smul_gen_smul_gen, add_smul]
    rw [hpkβ]
    rw [PMF.bind_comm]
    have hph1 := runOracleProg_sim E A.init a b x' β (A.phase1 (setupDet E (a * b + x') β).1) []
    have hrep0 : representCache E a A.init [] = [] := rfl
    rw [hrep0] at hph1
    rw [← hph1, PMF.bind_map]
    congr 1
    funext p₁
    dsimp only [Function.comp_apply]
    rw [PMF.bind_comm]
    have hpop := populateAttrs_sim E a A.init A.init.attrsList
      (fun j hj => (PolicyTree.mem_attrsList_iff A.init j).mp hj) p₁.2
    rw [← hpop, PMF.bind_map]
    congr 1
    funext p₂
    dsimp only [Function.comp_apply]
    rw [PMF.bind_comm]
    congr 1
    funext bit
    rw [PMF.bind_comm]
    refine Eq.trans ?_ (PMF.bind_comm _ _ _)
    congr 1
    funext rI
    have hbij : Function.Bijective (fun c : ZMod E.order => c - rI) :=
      (Equiv.subRight rI).bijective
    refine PMF.uniformOfFintype_bind_bijective hbij fun c => ?_
    congr 1
    funext coinsS
    congr 1
    funext coinsI
    rw [buildSimChallengeCiphertext_eq_encryptDirect]
    have hph2 := runOracleProg_sim E A.init a b x' β
      (A.phase2 p₁.1.2 (encryptDirect E (setupDet E (a * b + x') β).1
        (hashFromCache E (representCache E a A.init p₂.2)) A.init (c - rI) rI coinsS coinsI
        (if bit then p₁.1.1.2 else p₁.1.1.1))) p₂.2
    rw [← hph2, PMF.bind_map]
    rfl
  simp_rw [hinner, PMF.bind_const]

/-- **Exact random-world independence (`main.tex:359-362`)**: in `dbdhRandomExperiment`,
`C1` is an independent uniform element of `GT`, so `A`'s guess `b'` is independent of `bit` and
`simDistinguisher E A` outputs `true` with exact probability `1 / 2`. -/
theorem sim_dbdhRandom_succProbability (E : SymmetricPairing) {Attr σ₁ : Type} [DecidableEq Attr]
    (A : IndSAttCpaAdversary E Attr σ₁) :
    Game.succProbability
      (ProbComp.eval (dbdhRandomExperiment E.order E.gen E.gen E.genT (simDistinguisher E A))) =
      1 / 2 := by
  have hbit_indep (p : PMF Bool) :
      ((PMF.uniformOfFintype Bool).bind fun bit => p.bind fun g => PMF.pure (g == bit)) true =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hT : (p.bind fun g => PMF.pure (g == true)) true = p true := by
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp
    have hF : (p.bind fun g => PMF.pure (g == false)) true = p false := by
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp
    rw [hT, hF, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
      ← mul_add]
    have hsum : p true + p false = 1 := by
      simpa only [tsum_fintype, Fintype.sum_bool] using p.tsum_coe
    rw [hsum, mul_one]
    norm_num
  have hshift (v : E.GT) {β : Type} (f : E.GT → PMF β) :
      ((PMF.uniformOfFintype (ZMod E.order)).bind fun d => f (d • E.genT + v)) =
      ((PMF.uniformOfFintype (ZMod E.order)).bind fun d => f (d • E.genT)) := by
    obtain ⟨k, rfl⟩ := E.smul_genT_surjective v
    have hbij : Function.Bijective (fun d : ZMod E.order => d + k) :=
      (Equiv.addRight k).bijective
    exact PMF.uniformOfFintype_bind_bijective hbij fun d => by rw [add_smul]
  have htrue :
      (ProbComp.eval (dbdhRandomExperiment E.order E.gen E.gen E.genT
        (simDistinguisher E A))) true = (2 : ℝ≥0∞)⁻¹ := by
    rw [eval_dbdhRandomExperiment]
    unfold simDistinguisher
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hconst {α : Type} (μ : PMF α) (f : α → PMF Bool) (hf : ∀ x, f x true = (2 : ℝ≥0∞)⁻¹) :
        (μ.bind f) true = (2 : ℝ≥0∞)⁻¹ := by
      rw [PMF.bind_apply]
      simp_rw [hf, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    refine hconst _ _ fun a => hconst _ _ fun b => hconst _ _ fun c => ?_
    rw [PMF.bind_comm]
    refine hconst _ _ fun x' => ?_
    rw [PMF.bind_comm]
    refine hconst _ _ fun β => ?_
    rw [PMF.bind_comm]
    refine hconst _ _ fun p₁ => ?_
    rw [PMF.bind_comm]
    refine hconst _ _ fun p₂ => ?_
    rw [PMF.bind_comm]
    have hct_shift (bit : Bool) (rI : ZMod E.order)
        (coinsS : EncPartialCoins (ZMod E.order) A.init.subscriberTree)
        (coinsI : EncPartialCoins (ZMod E.order) A.init.issuerTree) :
        ((PMF.uniformOfFintype (ZMod E.order)).bind fun d =>
          (ProbComp.eval (runOracleProg
            (simOracleHandler E A.init x' β (a • E.gen) (b • E.gen))
            (A.phase2 p₁.1.2 (buildSimChallengeCiphertext E A.init x' β (c • E.gen)
              (d • E.genT) p₂.2 rI coinsS coinsI (if bit then p₁.1.1.2 else p₁.1.1.1)))
            p₂.2)).bind fun p₃ => PMF.pure (p₃.1 == bit)) =
        ((PMF.uniformOfFintype (ZMod E.order)).bind fun d =>
          (ProbComp.eval (runOracleProg
            (simOracleHandler E A.init x' β (a • E.gen) (b • E.gen))
            (A.phase2 p₁.1.2 (buildSimChallengeCiphertext E A.init x' β (c • E.gen)
              (d • E.genT) p₂.2 rI coinsS coinsI 0))
            p₂.2)).bind fun p₃ => PMF.pure (p₃.1 == bit)) := by
      let ctWith (c1Val : E.GT) : Ciphertext E A.init :=
        { c1 := c1Val
          c2 := (buildSimChallengeCiphertext E A.init x' β (c • E.gen) 0 p₂.2 rI coinsS coinsI 0).c2
          subLeaves := (buildSimChallengeCiphertext E A.init x' β (c • E.gen) 0 p₂.2 rI coinsS
            coinsI 0).subLeaves
          issLeaves := (buildSimChallengeCiphertext E A.init x' β (c • E.gen) 0 p₂.2 rI coinsS
            coinsI 0).issLeaves }
      have hL (d : ZMod E.order) :
          buildSimChallengeCiphertext E A.init x' β (c • E.gen) (d • E.genT) p₂.2 rI coinsS coinsI
            (if bit then p₁.1.1.2 else p₁.1.1.1) =
          ctWith (d • E.genT + (x' • E.pair E.gen (c • E.gen) +
            if bit then p₁.1.1.2 else p₁.1.1.1)) := by
        ext <;> simp [ctWith, buildSimChallengeCiphertext, add_assoc]
      have hR (d : ZMod E.order) :
          buildSimChallengeCiphertext E A.init x' β (c • E.gen) (d • E.genT) p₂.2 rI coinsS coinsI
            0 =
          ctWith (d • E.genT + (x' • E.pair E.gen (c • E.gen) + 0)) := by
        ext <;> simp [ctWith, buildSimChallengeCiphertext]
      simp_rw [hL, hR]
      rw [hshift (x' • E.pair E.gen (c • E.gen) + if bit then p₁.1.1.2 else p₁.1.1.1)
          (fun c1Val => (ProbComp.eval (runOracleProg
            (simOracleHandler E A.init x' β (a • E.gen) (b • E.gen))
            (A.phase2 p₁.1.2 (ctWith c1Val)) p₂.2)).bind fun p₃ => PMF.pure (p₃.1 == bit)),
        hshift (x' • E.pair E.gen (c • E.gen) + 0)
          (fun c1Val => (ProbComp.eval (runOracleProg
            (simOracleHandler E A.init x' β (a • E.gen) (b • E.gen))
            (A.phase2 p₁.1.2 (ctWith c1Val)) p₂.2)).bind fun p₃ => PMF.pure (p₃.1 == bit))]
    have hstep :
        ((PMF.uniformOfFintype Bool).bind fun bit =>
         (PMF.uniformOfFintype (ZMod E.order)).bind fun d =>
         (PMF.uniformOfFintype (ZMod E.order)).bind fun rI =>
         (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) A.init.subscriberTree)).bind
           fun coinsS =>
         (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) A.init.issuerTree)).bind
           fun coinsI =>
         (ProbComp.eval (runOracleProg
           (simOracleHandler E A.init x' β (a • E.gen) (b • E.gen))
           (A.phase2 p₁.1.2 (buildSimChallengeCiphertext E A.init x' β (c • E.gen)
             (d • E.genT) p₂.2 rI coinsS coinsI (if bit then p₁.1.1.2 else p₁.1.1.1)))
           p₂.2)).bind fun p₃ => PMF.pure (p₃.1 == bit)) =
        ((PMF.uniformOfFintype (ZMod E.order)).bind fun rI =>
         (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) A.init.subscriberTree)).bind
           fun coinsS =>
         (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) A.init.issuerTree)).bind
           fun coinsI =>
         (PMF.uniformOfFintype (ZMod E.order)).bind fun d =>
         (PMF.uniformOfFintype Bool).bind fun bit =>
         ((ProbComp.eval (runOracleProg
           (simOracleHandler E A.init x' β (a • E.gen) (b • E.gen))
           (A.phase2 p₁.1.2 (buildSimChallengeCiphertext E A.init x' β (c • E.gen)
             (d • E.genT) p₂.2 rI coinsS coinsI 0))
           p₂.2)).map Prod.fst).bind fun g => PMF.pure (g == bit)) := by
      have hcomm1 :
          ((PMF.uniformOfFintype Bool).bind fun bit =>
           (PMF.uniformOfFintype (ZMod E.order)).bind fun d =>
           (PMF.uniformOfFintype (ZMod E.order)).bind fun rI =>
           (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) A.init.subscriberTree)).bind
             fun coinsS =>
           (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) A.init.issuerTree)).bind
             fun coinsI =>
           (ProbComp.eval (runOracleProg
             (simOracleHandler E A.init x' β (a • E.gen) (b • E.gen))
             (A.phase2 p₁.1.2 (buildSimChallengeCiphertext E A.init x' β (c • E.gen)
               (d • E.genT) p₂.2 rI coinsS coinsI (if bit then p₁.1.1.2 else p₁.1.1.1)))
             p₂.2)).bind fun p₃ => PMF.pure (p₃.1 == bit)) =
          ((PMF.uniformOfFintype Bool).bind fun bit =>
           (PMF.uniformOfFintype (ZMod E.order)).bind fun rI =>
           (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) A.init.subscriberTree)).bind
             fun coinsS =>
           (PMF.uniformOfFintype (EncPartialCoins (ZMod E.order) A.init.issuerTree)).bind
             fun coinsI =>
           (PMF.uniformOfFintype (ZMod E.order)).bind fun d =>
           (ProbComp.eval (runOracleProg
             (simOracleHandler E A.init x' β (a • E.gen) (b • E.gen))
             (A.phase2 p₁.1.2 (buildSimChallengeCiphertext E A.init x' β (c • E.gen)
               (d • E.genT) p₂.2 rI coinsS coinsI 0))
             p₂.2)).bind fun p₃ => PMF.pure (p₃.1 == bit)) := by
        congr 1
        funext bit
        rw [PMF.bind_comm]
        congr 1
        funext rI
        rw [PMF.bind_comm]
        congr 1
        funext coinsS
        rw [PMF.bind_comm]
        congr 1
        funext coinsI
        exact hct_shift bit rI coinsS coinsI
      rw [hcomm1]
      rw [PMF.bind_comm]
      congr 1; funext rI
      rw [PMF.bind_comm]
      congr 1; funext coinsS
      rw [PMF.bind_comm]
      congr 1; funext coinsI
      rw [PMF.bind_comm]
      congr 1; funext d
      congr 1; funext bit
      rw [PMF.bind_map]
      rfl
    rw [hstep]
    refine hconst _ _ fun rI => hconst _ _ fun coinsS => hconst _ _ fun coinsI =>
      hconst _ _ fun d => hbit_indep _
  change ((ProbComp.eval (dbdhRandomExperiment E.order E.gen E.gen E.genT
    (simDistinguisher E A))) true).toNNReal = 1 / 2
  rw [htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  simp [one_div]

/-- **Exact IND-sAtt-CPA to DBDH Security Reduction (`main.tex:291-368`, repaired in the ROM)**:
for EVERY interactive adversary `A`, `A`'s IND-sAtt-CPA guessing advantage `|Pr[b' = b] - 1/2|`
equals `Cslib.Crypto.dbdhAdvantage` of `simDistinguisher E A` exactly (zero loss!). -/
theorem indSAttCpa_advantage_eq_dbdhAdvantage (E : SymmetricPairing) {Attr σ₁ : Type}
    [DecidableEq Attr] (A : IndSAttCpaAdversary E Attr σ₁) :
    indSAttCpaGuessingAdvantage E A =
      dbdhAdvantage E.order E.gen E.gen E.genT (simDistinguisher E A) := by
  apply NNReal.coe_injective
  unfold indSAttCpaGuessingAdvantage dbdhAdvantage Experiment.advantage
  rw [Game.coe_guessingAdvantage, Game.coe_advantage,
    sim_dbdhReal_eq_indSAttCpaGame, sim_dbdhRandom_succProbability]
  push_cast
  rfl

/-- The paper's single-coin-flip DBDH guessing game (`main.tex:293-298, 355-366`): picks
`μ ← Unif(Bool)`, runs `D` on `dbdhRealExperiment` if `μ = false` (`μ = 0`) and on
`dbdhRandomExperiment` if `μ = true` (`μ = 1`), and accepts when `D` outputs `true` for `μ = 0`
or `false` for `μ = 1` (i.e., `(!D_out) == μ`). -/
noncomputable def dbdhCoinFlipGame (E : SymmetricPairing)
    (D : E.G → E.G → E.G → E.G → E.GT → ProbComp Bool) : Game :=
  (PMF.uniformOfFintype Bool).bind fun μ =>
    if μ then
      (ProbComp.eval (dbdhRandomExperiment E.order E.gen E.gen E.genT D)).map Bool.not
    else
      ProbComp.eval (dbdhRealExperiment E.order E.gen E.gen E.genT D)

/-- **Exact `ε / 2` coin-flip DBDH guessing advantage (`main.tex:365`)**: in the paper's coin-flip
DBDH game (`μ ∈_R {0, 1}`), `simDistinguisher E A` achieves guessing advantage literally equal to
`ε / 2` where `ε = indSAttCpaGuessingAdvantage E A`. -/
theorem dbdhCoinFlip_advantage_eq_half_indSAttCpa (E : SymmetricPairing) {Attr σ₁ : Type}
    [DecidableEq Attr] (A : IndSAttCpaAdversary E Attr σ₁) :
    Game.guessingAdvantage (dbdhCoinFlipGame E (simDistinguisher E A)) =
      indSAttCpaGuessingAdvantage E A / 2 := by
  have hsucc :
      (Game.succProbability (dbdhCoinFlipGame E (simDistinguisher E A)) : ℝ) =
        ((Game.succProbability (indSAttCpaGame E A) : ℝ) + 1 / 2) / 2 := by
    have htrue :
        (dbdhCoinFlipGame E (simDistinguisher E A)) true =
          (2 : ℝ≥0∞)⁻¹ * (indSAttCpaGame E A) true +
          (2 : ℝ≥0∞)⁻¹ *
            ((ProbComp.eval (dbdhRandomExperiment E.order E.gen E.gen E.genT
              (simDistinguisher E A))).map Bool.not) true := by
      unfold dbdhCoinFlipGame
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply, Fintype.card_bool, sim_dbdhReal_eq_indSAttCpaGame]
      simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat]
      ring
    have hnot :
        Game.succProbability ((ProbComp.eval (dbdhRandomExperiment E.order E.gen E.gen E.genT
          (simDistinguisher E A))).map Bool.not) = 1 / 2 := by
      rw [Game.succProbability_not, Game.failProbability_eq, sim_dbdhRandom_succProbability]
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (by norm_num)]
      push_cast
      norm_num
    have h1 : (indSAttCpaGame E A) true ≠ ⊤ := PMF.apply_ne_top _ _
    have h2 :
        ((ProbComp.eval (dbdhRandomExperiment E.order E.gen E.gen E.genT
          (simDistinguisher E A))).map Bool.not) true ≠ ⊤ := PMF.apply_ne_top _ _
    have hnn :
        Game.succProbability (dbdhCoinFlipGame E (simDistinguisher E A)) =
          (1 / 2 : ℝ≥0) * Game.succProbability (indSAttCpaGame E A) + (1 / 2 : ℝ≥0) * (1 / 2) := by
      change ((dbdhCoinFlipGame E (simDistinguisher E A)) true).toNNReal = _
      rw [htrue, ENNReal.toNNReal_add (ENNReal.mul_ne_top (by simp) h1)
        (ENNReal.mul_ne_top (by simp) h2), ENNReal.toNNReal_mul, ENNReal.toNNReal_mul,
        ENNReal.toNNReal_inv]
      have h2nn : (2 : ℝ≥0∞).toNNReal⁻¹ = (1 / 2 : ℝ≥0) := by
        rw [ENNReal.toNNReal_ofNat, one_div]
      rw [h2nn]
      change (1 / 2 : ℝ≥0) * Game.succProbability (indSAttCpaGame E A) +
        (1 / 2 : ℝ≥0) * Game.succProbability ((ProbComp.eval (dbdhRandomExperiment E.order E.gen
          E.gen E.genT (simDistinguisher E A))).map Bool.not) = _
      rw [hnot]
    have hR := congrArg (fun x : ℝ≥0 => (x : ℝ)) hnn
    push_cast at hR ⊢
    linarith
  apply NNReal.coe_injective
  unfold indSAttCpaGuessingAdvantage
  rw [Game.coe_guessingAdvantage, NNReal.coe_div, Game.coe_guessingAdvantage, hsucc]
  push_cast
  have harg (x : ℝ) : (x + 1 / 2) / 2 - 1 / 2 = (x - 1 / 2) / 2 := by ring
  rw [harg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-! ### 6. Lift to `Cslib.Crypto.PairingGroupFamily.DecisionBDH` -/

/-- Family-level IND-sAtt-CPA game over a symmetric `Cslib.Crypto.PairingGroupFamily`
(`hsym : P.G₁ = P.G₀.self`) and parameter generator `setup : ℕ → PMF P.G₀.Desc`. -/
noncomputable def indSAttCpaFamilyGame (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    {Attr : Type} [DecidableEq Attr] {σ₁ : ℕ → P.G₀.Desc → Type}
    (setup : ℕ → PMF P.G₀.Desc)
    (A : ∀ n d, IndSAttCpaAdversary (SymmetricPairing.ofPairingGroupFamily P hsym d) Attr (σ₁ n d))
    (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    indSAttCpaProg (SymmetricPairing.ofPairingGroupFamily P hsym d) (A n d)

/-- Lift `simDistinguisher` to a `P.DBDHDistinguisher` over any symmetric `PairingGroupFamily`. -/
noncomputable def familySimDistinguisher (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    {Attr : Type} [DecidableEq Attr] {σ₁ : ℕ → P.G₀.Desc → Type}
    (A : ∀ n d,
      IndSAttCpaAdversary (SymmetricPairing.ofPairingGroupFamily P hsym d) Attr (σ₁ n d)) :
    P.DBDHDistinguisher := by
  cases P with
  | mk G₀ G₁ GT pair pair_gen pairEnc pairEnc_eq pairPPT =>
    dsimp only at hsym
    subst hsym
    exact fun n d =>
      simDistinguisher
        (SymmetricPairing.ofPairingGroupFamily
          ⟨G₀, G₀.self, GT, pair, pair_gen, pairEnc, pairEnc_eq, pairPPT⟩ rfl d)
        (A n d)

/-- Exact family-level real-game equality: `P.dbdhRealGame` on `familySimDistinguisher` equals
`indSAttCpaFamilyGame` at every security parameter `n`. -/
theorem familySim_dbdhRealGame_eq (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    {Attr : Type} [DecidableEq Attr] {σ₁ : ℕ → P.G₀.Desc → Type}
    (setup : ℕ → PMF P.G₀.Desc)
    (A : ∀ n d, IndSAttCpaAdversary (SymmetricPairing.ofPairingGroupFamily P hsym d) Attr (σ₁ n d))
    (n : ℕ) :
    P.dbdhRealGame setup (familySimDistinguisher P hsym A) n =
      indSAttCpaFamilyGame P hsym setup A n := by
  cases P with
  | mk G₀ G₁ GT pair pair_gen pairEnc pairEnc_eq pairPPT =>
    dsimp only at hsym
    subst hsym
    unfold PairingGroupFamily.dbdhRealGame indSAttCpaFamilyGame Game.withSetup
    congr 1
    funext d
    exact sim_dbdhReal_eq_indSAttCpaGame _ (A n d)

/-- Exact family-level random-game success probability: `1 / 2` at every security parameter `n`. -/
theorem familySim_dbdhRandomGame_succProbability (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    {Attr : Type} [DecidableEq Attr] {σ₁ : ℕ → P.G₀.Desc → Type}
    (setup : ℕ → PMF P.G₀.Desc)
    (A : ∀ n d, IndSAttCpaAdversary (SymmetricPairing.ofPairingGroupFamily P hsym d) Attr (σ₁ n d))
    (n : ℕ) :
    Game.succProbability (P.dbdhRandomGame setup (familySimDistinguisher P hsym A) n) = 1 / 2 := by
  cases P with
  | mk G₀ G₁ GT pair pair_gen pairEnc pairEnc_eq pairPPT =>
    dsimp only at hsym
    subst hsym
    have htrue :
        (PairingGroupFamily.dbdhRandomGame
          ⟨G₀, G₀.self, GT, pair, pair_gen, pairEnc, pairEnc_eq, pairPPT⟩ setup
          (familySimDistinguisher _ rfl A) n) true = (2 : ℝ≥0∞)⁻¹ := by
      unfold PairingGroupFamily.dbdhRandomGame Game.withSetup
      rw [PMF.bind_apply]
      have hpt (d : G₀.Desc) :
          let E := SymmetricPairing.ofPairingGroupFamily
            ⟨G₀, G₀.self, GT, pair, pair_gen, pairEnc, pairEnc_eq, pairPPT⟩ rfl d
          (ProbComp.eval (dbdhRandomExperiment E.order E.gen E.gen E.genT
            (simDistinguisher E (A n d)))) true = (2 : ℝ≥0∞)⁻¹ := by
        intro E
        have hs := sim_dbdhRandom_succProbability E (A n d)
        have hne : (ProbComp.eval (dbdhRandomExperiment E.order E.gen E.gen E.genT
          (simDistinguisher E (A n d)))) true ≠ ⊤ := PMF.apply_ne_top _ _
        rw [← ENNReal.coe_toNNReal hne]
        change ((Game.succProbability (ProbComp.eval (dbdhRandomExperiment E.order E.gen E.gen
          E.genT (simDistinguisher E (A n d)))) : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹
        rw [hs]
        norm_num
      change (∑' d, setup n d *
        (ProbComp.eval (dbdhRandomExperiment (G₀.order d) (G₀.generator d) (G₀.generator d)
          (GT.generator d) (simDistinguisher
            (SymmetricPairing.ofPairingGroupFamily
              ⟨G₀, G₀.self, GT, pair, pair_gen, pairEnc, pairEnc_eq, pairPPT⟩ rfl d)
            (A n d)))) true) = (2 : ℝ≥0∞)⁻¹
      have hpt' (d : G₀.Desc) :
          (ProbComp.eval (dbdhRandomExperiment (G₀.order d) (G₀.generator d) (G₀.generator d)
            (GT.generator d) (simDistinguisher
              (SymmetricPairing.ofPairingGroupFamily
                ⟨G₀, G₀.self, GT, pair, pair_gen, pairEnc, pairEnc_eq, pairPPT⟩ rfl d)
              (A n d)))) true = (2 : ℝ≥0∞)⁻¹ := hpt d
      simp_rw [hpt', ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    change ((PairingGroupFamily.dbdhRandomGame _ setup _ n) true).toNNReal = 1 / 2
    rw [htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    simp [one_div]

/-- **Family-level exact advantage equality**: at every security parameter `n`, the IND-sAtt-CPA
guessing advantage equals the DBDH distinguishing advantage of `familySimDistinguisher`. -/
theorem indSAttCpaFamily_advantage_eq_dbdh (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    {Attr : Type} [DecidableEq Attr] {σ₁ : ℕ → P.G₀.Desc → Type}
    (setup : ℕ → PMF P.G₀.Desc)
    (A : ∀ n d, IndSAttCpaAdversary (SymmetricPairing.ofPairingGroupFamily P hsym d) Attr (σ₁ n d))
    (n : ℕ) :
    Game.guessingAdvantage (indSAttCpaFamilyGame P hsym setup A n) =
      Game.advantage
        (P.dbdhRealGame setup (familySimDistinguisher P hsym A) n)
        (P.dbdhRandomGame setup (familySimDistinguisher P hsym A) n) := by
  apply NNReal.coe_injective
  rw [Game.coe_guessingAdvantage, Game.coe_advantage, familySim_dbdhRealGame_eq,
    familySim_dbdhRandomGame_succProbability]
  push_cast
  rfl

/-- **Asymptotic IND-sAtt-CPA security under `Cslib.Crypto.PairingGroupFamily.DecisionBDH`**:
if `P.DecisionBDH setup` holds, then every adversary `A` whose induced DBDH distinguisher
`familySimDistinguisher P hsym A` is uniform strict PPT has negligible IND-sAtt-CPA advantage. -/
theorem negligible_indSAttCpaFamily_of_decisionBDH (P : PairingGroupFamily)
    (hsym : P.G₁ = P.G₀.self) {Attr : Type} [DecidableEq Attr] {σ₁ : ℕ → P.G₀.Desc → Type}
    (setup : ℕ → PMF P.G₀.Desc) (hDBDH : P.DecisionBDH setup)
    (A : ∀ n d, IndSAttCpaAdversary (SymmetricPairing.ofPairingGroupFamily P hsym d) Attr (σ₁ n d))
    (hPPT : (familySimDistinguisher P hsym A).IsPPT) :
    Negligible fun n => Game.guessingAdvantage (indSAttCpaFamilyGame P hsym setup A n) := by
  have hneg := hDBDH (familySimDistinguisher P hsym A) hPPT
  simpa only [indSAttCpaFamily_advantage_eq_dbdh] using hneg

/-! ### 7. Concrete non-degenerate joint witnesses (`p = 7`, overlapping Figure-1 policy) -/

/-- Concrete prime-order symmetric pairing on `ZMod 7` (`p = 7`). -/
@[expose] def witnessPairing7 : SymmetricPairing :=
  zmodSymmetricPairing 7 (by decide)

/-- Concrete Figure-1-style DigiLocker policy over `Fin 5`:
- Subscriber subtree `T_S`: 2-of-3 threshold gate over attributes `{0, 1, 2}`;
- Issuer subtree `T_I`: 2-of-2 AND gate over attributes `{1, 3}` (overlapping on attribute `1`,
  matching Figure 1 in `main.tex:159-168`);
- Attribute `4` lies outside `T.attrs` (available for admissible Phase-1 key queries). -/
def witnessPolicy : PolicyTree (Fin 5) where
  subscriberTree := .node 2 3 ![.leaf 0, .leaf 1, .leaf 2]
  issuerTree := AccessTree.andGate 2 ![.leaf 1, .leaf 3]

/-- Concrete additive one-time-pad symmetric cipher on `ZMod 7` (`Cslib.Crypto.Cipher.Correct`). -/
def witnessOtpCipher : Cipher (ZMod 7) (ZMod 7) (ZMod 7) where
  encrypt k m := pure (k + m)
  decrypt k c := some (c - k)

/-- Concrete interactive IND-sAtt-CPA adversary over `witnessPairing7` and `witnessPolicy` that
makes an adaptive Phase-1 hash query (`H(4)`), an admissible Phase-1 key query (`KeyGen([4])`),
and a Phase-2 hash query (`H(0)`). -/
noncomputable def witnessAdversary : IndSAttCpaAdversary witnessPairing7 (Fin 5) Unit where
  init := witnessPolicy
  phase1 _ := do
    let _ ← ProbOracleComp.query (spec := IndSAttCpaOracleSpec witnessPairing7 (Fin 5))
      (Sum.inl 4)
    let _ ← ProbOracleComp.query (spec := IndSAttCpaOracleSpec witnessPairing7 (Fin 5))
      (Sum.inr [4])
    pure (((0 : ZMod 7), (1 : ZMod 7)), ())
  phase2 _ _ := do
    let _ ← ProbOracleComp.query (spec := IndSAttCpaOracleSpec witnessPairing7 (Fin 5))
      (Sum.inl 0)
    pure false

/-- Concrete unit `β = 2 ∈ (ZMod 7)ˣ` with inverse `4` (`2 * 4 = 8 ≡ 1 mod 7`). -/
def witnessBeta7 : (ZMod 7)ˣ :=
  ⟨2, 4, by decide, by decide⟩

/-- Concrete attribute hash function `H(a) = (a + 1) • g` on `witnessPairing7`. -/
def witnessHash7 : Fin 5 → witnessPairing7.G :=
  fun a => ((a.1 + 1 : ℕ) : ZMod witnessPairing7.order) • witnessPairing7.gen

/-- **Joint non-degenerate intended-domain witness theorem**: over `ZMod 7` (`p = 7`) with
`witnessPolicy` (2-of-3 subscriber gate + 2-of-2 issuer gate sharing attribute `1`),
simultaneously inhabits:
1. Policy well-formedness and order bound (`WellFormed`, `FitsOrder 7`),
2. Authorized (`{0, 1, 3}`) satisfaction and unauthorized (`{0, 2, 3}`) non-satisfaction,
3. Hybrid symmetric cipher correctness (`witnessOtpCipher.Correct`) plus end-to-end CP-ABE
   key recovery (`some (5 : ZMod 7)`) for `{0, 1, 3}` and rejection (`none`) for `{0, 2, 3}`,
4. Section 6 literal-simulator distinguishing advantage `5 / 7` (`main.tex:313, 333-335, 355`),
5. Exact ROM DBDH security reduction for the interactive adversary `witnessAdversary`. -/
theorem nonvacuity_digilocker_cpabe_witness :
    witnessPolicy.WellFormed ∧
    witnessPolicy.FitsOrder witnessPairing7.order ∧
    witnessPolicy.satisfies ({0, 1, 3} : Set (Fin 5)) ∧
    ¬ witnessPolicy.satisfies ({0, 2, 3} : Set (Fin 5)) ∧
    witnessOtpCipher.Correct ∧
    (∀ (coinsS : EncPartialCoins (ZMod 7) witnessPolicy.subscriberTree)
       (coinsI : EncPartialCoins (ZMod 7) witnessPolicy.issuerTree),
      let pk := (setupDet witnessPairing7 3 witnessBeta7).1
      let tok := combineTokens
        (genPartialToken witnessPairing7 pk witnessHash7 witnessPolicy.subscriberTree 4 coinsS)
        (genPartialToken witnessPairing7 pk witnessHash7 witnessPolicy.issuerTree 5 coinsI)
      let ct := encryptFromToken tok 6 (5 : ZMod 7)
      let askAuth := keyGenDet witnessPairing7 3 witnessBeta7 witnessHash7
        ({0, 1, 3} : Set (Fin 5)) 2 (fun a => (a.1 : ZMod 7))
      let askUnauth := keyGenDet witnessPairing7 3 witnessBeta7 witnessHash7
        ({0, 2, 3} : Set (Fin 5)) 2 (fun a => (a.1 : ZMod 7))
      decryptKey witnessPairing7 askAuth ct = some (5 : ZMod 7) ∧
      decryptKey witnessPairing7 askUnauth ct = none) ∧
    Game.advantage
      (realKeyCheckGame witnessPairing7 witnessHash7 4)
      (literalSimCheckGame witnessPairing7 witnessHash7 4) = 5 / 7 ∧
    indSAttCpaGuessingAdvantage witnessPairing7 witnessAdversary =
      dbdhAdvantage witnessPairing7.order witnessPairing7.gen witnessPairing7.gen
        witnessPairing7.genT (simDistinguisher witnessPairing7 witnessAdversary) := by
  have hwf : witnessPolicy.WellFormed := by
    rw [PolicyTree.wellFormed_iff]
    unfold witnessPolicy
    refine ⟨?_, ?_⟩
    · rw [AccessTree.wellFormed_node_iff]
      refine ⟨by omega, by omega, fun i => by fin_cases i <;> exact AccessTree.wellFormed_leaf _⟩
    · rw [AccessTree.wellFormed_andGate_iff]
      refine ⟨by omega, fun i => by fin_cases i <;> exact AccessTree.wellFormed_leaf _⟩
  have hfit : witnessPolicy.FitsOrder witnessPairing7.order := by
    rw [PolicyTree.fitsOrder_iff]
    unfold witnessPolicy
    refine ⟨?_, ?_⟩
    · rw [AccessTree.fitsOrder_node_iff]
      refine ⟨by decide, fun i => by fin_cases i <;> exact AccessTree.fitsOrder_leaf _ _⟩
    · rw [AccessTree.fitsOrder_andGate_iff]
      refine ⟨by decide, fun i => by fin_cases i <;> exact AccessTree.fitsOrder_leaf _ _⟩
  have hsat : witnessPolicy.satisfies ({0, 1, 3} : Set (Fin 5)) := by
    rw [PolicyTree.satisfies_iff]
    unfold witnessPolicy
    refine ⟨?_, ?_⟩
    · rw [AccessTree.satisfies_node_iff]
      refine ⟨({0, 1} : Finset (Fin 3)), by decide, fun i hi => ?_⟩
      fin_cases i <;> simp_all
    · rw [AccessTree.satisfies_andGate_iff]
      intro i
      fin_cases i <;> simp
  have hunsat : ¬ witnessPolicy.satisfies ({0, 2, 3} : Set (Fin 5)) := by
    rw [PolicyTree.satisfies_iff]
    unfold witnessPolicy
    intro h
    have hI := (AccessTree.satisfies_andGate_iff _ _ _).mp h.2 0
    simp at hI
  refine ⟨hwf, hfit, hsat, hunsat, ?_, ?_, ?_, ?_⟩
  · intro k m c hc
    simp only [witnessOtpCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    subst hc
    simp [witnessOtpCipher]
  · intro coinsS coinsI
    refine ⟨?_, ?_⟩
    · exact decryptKey_correct witnessPairing7 witnessHash7
        witnessPolicy hwf hfit 3 witnessBeta7 ({0, 1, 3} : Set (Fin 5))
        hsat 2 (fun a => (a.1 : ZMod 7)) 4 5 6 coinsS coinsI (5 : ZMod 7)
    · exact decryptKey_none_of_not_satisfies witnessPairing7
        witnessHash7 witnessPolicy hwf hfit 3
        witnessBeta7 ({0, 2, 3} : Set (Fin 5)) hunsat 2
        (fun a => (a.1 : ZMod 7)) 4 5 6 coinsS coinsI (5 : ZMod 7)
  · rw [literalSim_pairingTest_advantage_eq]
    change (((7 - 2 : ℕ) : ℝ≥0) / (7 : ℝ≥0)) = 5 / 7
    norm_num
  · exact indSAttCpa_advantage_eq_dbdhAdvantage witnessPairing7 witnessAdversary

end Papers.arxiv_2012_10049
