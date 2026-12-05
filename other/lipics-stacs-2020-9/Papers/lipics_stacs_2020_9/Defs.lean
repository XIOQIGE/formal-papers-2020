module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titus Dose and Christian Glaßer,
   "NP-Completeness, Proof Systems, and Disjoint NP-Pairs", lipics-stacs-2020-9, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.9. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TQBF
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
public import CslibFrontier.Computability.Complexity.Classes.Tally
public import CslibFrontier.Computability.Complexity.Problems.Tautology
public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Reduction.ManyOne
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Complexity.Problems.TQBF.QuantifierFree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Definitions for NP-Completeness, Proof Systems, and Disjoint NP-Pairs

Core complexity-theoretic definitions used in Titus Dose and Christian Glaßer,
*NP-Completeness, Proof Systems, and Disjoint NP-Pairs* (LIPIcs STACS 2020, Article 9),
built directly on the multi-tape oracle Turing machine, `ProofSystem`, `PromiseProblem`,
and complexity-class infrastructure of `CslibFrontier`.

## Main definitions

* Length-increasing polynomial-time many-one reductions (`PolyTimeLengthIncreasingReducible`)
  and completeness (`NPCompleteLengthIncreasing`).
* Relativized `coNP`, polynomial-time many-one reductions (`PolyTimeReducibleWithOracle`),
  hardness and completeness (`NPCompleteWithOracle`, `coNPCompleteWithOracle`),
  disjoint NP-pairs (`DisjNP`, `DisjNPWithOracle`), promise reductions
  (`PromiseReducibleWithOracle`), and completeness (`HasCompleteDisjNPWithOracle`, `H_cpair`).
* Relativized Cook–Reckhow proof systems (`ProofSystemWithOracle`), simulation,
  p-simulation, optimal and p-optimal proof systems (`IsOptimalWithOracle`,
  `IsPOptimalWithOracle`), and the relativized optimal propositional proof system hypotheses
  (`HasOptimalPPSWithOracle`, `HasPOptimalPPSWithOracle`, `H_opps`).
* Hard formulas of a proof system (`hardSet`, Definition 5), p-producibility (`IsPProducible`,
  Definition 7), `FPPoly`, infinitely often agreement (`AgreesInfinitelyOften`), `IoFPPoly`,
  and infinitely often `P/poly` reducibility (`IoPPolyReducible`, Definition 6).
* Total binary-word propositional formula encodings (`BoolSAT`, `BoolTAUT`) via quantifier-free
  `QBF ℕ` formulas and polynomial-time connectives (`negWord`, `orWord`, `andNegWord`).
* Double-exponential oracle complexity classes `EEWithOracle`, `NEEWithOracle`, and
  `coNEEWithOracle` (`DTIME^O(2^{O(2^n)})`, `NTIME^O(2^{O(2^n)})`).
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM Probability

/-! ### Length-increasing polynomial-time many-one reductions -/

/-- Length-increasing polynomial-time many-one reducibility (`A ≤_{m,li}^p B`): a polynomial-time
reduction `f` satisfying `(encA a).length < (encB (f a)).length` for every input `a`. -/
@[expose] def PolyTimeLengthIncreasingReducible {α β : Type} (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) (A : Set α) (B : Set β) : Prop :=
  ∃ f : α → β, ComputableInPolyTime f encA encB ∧
    (∀ a, (encA a).length < (encB (f a)).length) ∧ ∀ a, a ∈ A ↔ f a ∈ B

/-- `B` is hard for `NP` under length-increasing polynomial-time many-one reductions. -/
@[expose] def NPHardLengthIncreasing {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  HardUnder (fun enc A B => PolyTimeLengthIncreasingReducible enc encB A B) @NP B

/-- `B` is complete for `NP` under length-increasing polynomial-time many-one reductions
(`NPC_{m,li}^p`). -/
@[expose] def NPCompleteLengthIncreasing {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  CompleteUnder (fun enc A B => PolyTimeLengthIncreasingReducible enc encB A B) @NP encB B

/-- Length-increasing reductions compose. -/
theorem PolyTimeLengthIncreasingReducible.trans {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {A : Set α} {B : Set β} {C : Set γ}
    (hAB : PolyTimeLengthIncreasingReducible encA encB A B)
    (hBC : PolyTimeLengthIncreasingReducible encB encC B C) :
    PolyTimeLengthIncreasingReducible encA encC A C := by
  obtain ⟨f, hf, hflen, hfmem⟩ := hAB
  obtain ⟨g, hg, hglen, hgmem⟩ := hBC
  exact ⟨g ∘ f, hg.comp hf, fun a => (hflen a).trans (hglen (f a)),
    fun a => (hfmem a).trans (hgmem (f a))⟩

/-- Every length-increasing polynomial-time reduction is an ordinary polynomial-time reduction. -/
theorem PolyTimeLengthIncreasingReducible.polyTimeReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (h : PolyTimeLengthIncreasingReducible encA encB A B) :
    PolyTimeReducible encA encB A B :=
  let ⟨f, hf, _, hmem⟩ := h
  ⟨f, hf, hmem⟩

/-- Length-increasing `NP`-hardness transfers along length-increasing reductions. -/
theorem NPHardLengthIncreasing.trans {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hA : NPHardLengthIncreasing encA A)
    (hAB : PolyTimeLengthIncreasingReducible encA encB A B) :
    NPHardLengthIncreasing encB B :=
  fun _ enc C hC => (hA enc C hC).trans hAB

/-! ### Relativized complexity classes, reductions, and disjoint NP-pairs -/

/-- Relativized `coNP`: languages whose complement is in `NPWithOracle O enc`. -/
@[expose] def coNPWithOracle (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | Lᶜ ∈ NPWithOracle O enc}

/-- Membership in `coNPWithOracle`. -/
theorem mem_coNPWithOracle {O : Set (List Bool)} {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ coNPWithOracle O enc ↔ Lᶜ ∈ NPWithOracle O enc := Iff.rfl

/-- Relativized polynomial-time many-one reducibility (`A ≤_m^{p,O} B`). -/
@[expose] def PolyTimeReducibleWithOracle (O : Set (List Bool)) {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) (A : Set α) (B : Set β) : Prop :=
  ∃ f : α → β, ComputableInPolyTimeWithOracle O f encA encB ∧ ∀ a, a ∈ A ↔ f a ∈ B

/-- Every unrelativized polynomial-time reduction is a relativized reduction for any oracle `O`. -/
theorem PolyTimeReducible.withOracle {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (h : PolyTimeReducible encA encB A B) (O : Set (List Bool)) :
    PolyTimeReducibleWithOracle O encA encB A B :=
  let ⟨f, hf, hmem⟩ := h
  ⟨f, hf.computableInPolyTimeWithOracle O, hmem⟩

/-- Identity is a relativized polynomial-time reduction. -/
theorem PolyTimeReducibleWithOracle.refl (O : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) (A : Set α) :
    PolyTimeReducibleWithOracle O enc enc A A :=
  ⟨id, ComputableInPolyTime.id'.computableInPolyTimeWithOracle O, fun _ => Iff.rfl⟩

/-- A relativized reduction between sets is a relativized reduction between their complements. -/
theorem PolyTimeReducibleWithOracle.compl {O : Set (List Bool)} {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (h : PolyTimeReducibleWithOracle O encA encB A B) :
    PolyTimeReducibleWithOracle O encA encB Aᶜ Bᶜ :=
  let ⟨f, hf, hmem⟩ := h
  ⟨f, hf, fun a => not_congr (hmem a)⟩

/-- Relativized `NP`-hardness (`≤_m^{p,O}`-hard for `NP^O`). -/
@[expose] def NPHardWithOracle (O : Set (List Bool)) {β : Type} (encB : β ↪ List Bool)
    (B : Set β) : Prop :=
  HardUnder (fun enc A B => PolyTimeReducibleWithOracle O enc encB A B) (NPWithOracle O) B

/-- Relativized `NP`-completeness (`≤_m^{p,O}`-complete for `NP^O`). -/
@[expose] def NPCompleteWithOracle (O : Set (List Bool)) {β : Type} (encB : β ↪ List Bool)
    (B : Set β) : Prop :=
  CompleteUnder (fun enc A B => PolyTimeReducibleWithOracle O enc encB A B) (NPWithOracle O) encB B

/-- Relativized `coNP`-hardness (`≤_m^{p,O}`-hard for `coNP^O`). -/
@[expose] def coNPHardWithOracle (O : Set (List Bool)) {β : Type} (encB : β ↪ List Bool)
    (B : Set β) : Prop :=
  HardUnder (fun enc A B => PolyTimeReducibleWithOracle O enc encB A B) (coNPWithOracle O) B

/-- Relativized `coNP`-completeness (`≤_m^{p,O}`-complete for `coNP^O`). -/
@[expose] def coNPCompleteWithOracle (O : Set (List Bool)) {β : Type} (encB : β ↪ List Bool)
    (B : Set β) : Prop :=
  CompleteUnder (fun enc A B => PolyTimeReducibleWithOracle O enc encB A B)
    (coNPWithOracle O) encB B

/-- Complements exchange relativized `NP`-completeness and `coNP`-completeness. -/
theorem NPCompleteWithOracle.compl {O : Set (List Bool)} {β : Type}
    {encB : β ↪ List Bool} {B : Set β} (hB : NPCompleteWithOracle O encB B) :
    coNPCompleteWithOracle O encB Bᶜ :=
  CompleteUnder.compl (fun _ _ h => h.compl) (fun _ _ => Iff.rfl) hB

/-- Complements exchange relativized `coNP`-completeness and `NP`-completeness. -/
theorem coNPCompleteWithOracle.compl {O : Set (List Bool)} {β : Type}
    {encB : β ↪ List Bool} {B : Set β} (hB : coNPCompleteWithOracle O encB B) :
    NPCompleteWithOracle O encB Bᶜ := by
  have h : CompleteUnder (fun enc A B => PolyTimeReducibleWithOracle O enc encB A B)
      (NPWithOracle O) encB Bᶜ :=
    CompleteUnder.compl (fun _ _ h => h.compl)
      (fun _ A => by simp only [mem_coNPWithOracle, compl_compl]) hB
  exact h

/-- Disjoint `NP`-pairs over `List Bool` (`DisjNP`). -/
@[expose] def DisjNP : Set (PromiseProblem (List Bool)) :=
  {P | P.yes ∈ NP encBits ∧ P.no ∈ NP encBits}

/-- Relativized disjoint `NP`-pairs (`DisjNP^O`) over `α` with encoding `enc`. -/
@[expose] def DisjNPWithOracle (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) :
    Set (PromiseProblem α) :=
  {P | P.yes ∈ NPWithOracle O enc ∧ P.no ∈ NPWithOracle O enc}

/-- Relativized polynomial-time many-one reducibility between disjoint NP-pairs
(`(A, B) ≤_m^{pp,O} (C, D)`). -/
@[expose] def PromiseReducibleWithOracle (O : Set (List Bool)) {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (X : PromiseProblem α) (Y : PromiseProblem β) : Prop :=
  ∃ f : α → β, ComputableInPolyTimeWithOracle O f encA encB ∧
    Set.MapsTo f X.yes Y.yes ∧ Set.MapsTo f X.no Y.no

/-- Relativized `≤_m^{pp,O}`-completeness for `DisjNP^O`. -/
@[expose] def DisjNPCompleteWithOracle (O : Set (List Bool)) {β : Type} (encB : β ↪ List Bool)
    (Y : PromiseProblem β) : Prop :=
  Y ∈ DisjNPWithOracle O encB ∧
    ∀ X : PromiseProblem (List Bool),
      X ∈ DisjNPWithOracle O encBits → PromiseReducibleWithOracle O encBits encB X Y

/-- Relativized hypothesis `H_cpair^O`: there exists a `≤_m^{pp,O}`-complete disjoint `NP^O`-pair
over binary strings. -/
@[expose] def HasCompleteDisjNPWithOracle (O : Set (List Bool)) : Prop :=
  ∃ P : PromiseProblem (List Bool), DisjNPCompleteWithOracle O encBits P

/-- Relativized hypothesis that `NP^O ∩ coNP^O` has a `≤_m^{p,O}`-complete set. -/
@[expose] def HasCompleteNPInterCoNPWithOracle (O : Set (List Bool)) : Prop :=
  ∃ C : Set (List Bool), C ∈ NPWithOracle O encBits ∩ coNPWithOracle O encBits ∧
    ∀ L ∈ NPWithOracle O encBits ∩ coNPWithOracle O encBits,
      PolyTimeReducibleWithOracle O encBits encBits L C

/-- Relativized hypothesis that `UP^O` has a `≤_m^{p,O}`-complete set. -/
@[expose] def HasCompleteUPWithOracle (O : Set (List Bool)) : Prop :=
  ∃ C : Set (List Bool), C ∈ UPWithOracle O encBits ∧
    ∀ L ∈ UPWithOracle O encBits, PolyTimeReducibleWithOracle O encBits encBits L C

/-- Relativized hypothesis `H_union^O`: the union of any `≤_m^{p,O}`-complete `NP^O`-set with a
disjoint `NP^O`-set is `≤_m^{p,O}`-complete for `NP^O`. -/
@[expose] def UnionClosedNPCWithOracle (O : Set (List Bool)) : Prop :=
  ∀ A B : Set (List Bool), NPCompleteWithOracle O encBits A → B ∈ NPWithOracle O encBits →
    Disjoint A B → NPCompleteWithOracle O encBits (A ∪ B)

/-! ### Relativized Cook–Reckhow proof systems and optimality (Definition 1 & Remark 2) -/

/-- A relativized Cook–Reckhow proof system for `L` relative to oracle `O` (Definition 1):
a function in `FP^O` from binary strings onto `L`. -/
structure ProofSystemWithOracle (O : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) (L : Set α) where
  /-- The member of `L` proved by a word. -/
  toFun : List Bool → α
  /-- Computing the proved member is polynomial-time relative to `O`. -/
  computable : ComputableInPolyTimeWithOracle O toFun encBits enc
  /-- The range of `toFun` is exactly `L`. -/
  range_eq : Set.range toFun = L

namespace ProofSystemWithOracle

variable {O : Set (List Bool)} {α : Type} {enc : α ↪ List Bool} {L : Set α}

/-- Every word proves a member of `L`. -/
theorem mem (P : ProofSystemWithOracle O enc L) (π : List Bool) : P.toFun π ∈ L :=
  P.range_eq.subset ⟨π, rfl⟩

/-- Every member of `L` has a proof. -/
theorem exists_eq (P : ProofSystemWithOracle O enc L) {a : α} (ha : a ∈ L) :
    ∃ π, P.toFun π = a :=
  P.range_eq.symm.subset ha

/-- `Q` simulates `P` (Definition 1): proofs in `P` translate to proofs in `Q` of at most
polynomially larger length. -/
@[expose] def Simulates (Q P : ProofSystemWithOracle O enc L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ π, ∃ π', Q.toFun π' = P.toFun π ∧ π'.length ≤ p.eval π.length

/-- `Q` `P^O`-simulates `P` (Definition 1): a function in `FP^O` translates every proof for `P`
into a proof for `Q` of the same member. -/
@[expose] def PSimulates (Q P : ProofSystemWithOracle O enc L) : Prop :=
  ∃ t : List Bool → List Bool, ComputableInPolyTimeWithOracle O t encBits encBits ∧
    ∀ π, Q.toFun (t π) = P.toFun π

/-- `P^O`-simulation implies simulation. -/
theorem PSimulates.simulates {P Q : ProofSystemWithOracle O enc L} (h : Q.PSimulates P) :
    Q.Simulates P := by
  obtain ⟨t, ht, htQP⟩ := h
  obtain ⟨c, d, hle⟩ := ht.polyBounded_length.exists_le
  exact ⟨.C c * (.X + 1) ^ d, fun π => ⟨t π, htQP π, by simpa using hle π⟩⟩

/-- `Q` is an optimal proof system for `L` relative to `O` (Definition 1). -/
@[expose] def IsOptimal (Q : ProofSystemWithOracle O enc L) : Prop :=
  ∀ P : ProofSystemWithOracle O enc L, Q.Simulates P

/-- `Q` is a `P^O`-optimal proof system for `L` relative to `O` (Definition 1). -/
@[expose] def IsPOptimal (Q : ProofSystemWithOracle O enc L) : Prop :=
  ∀ P : ProofSystemWithOracle O enc L, Q.PSimulates P

/-- Every `P^O`-optimal proof system is optimal. -/
theorem IsPOptimal.isOptimal {Q : ProofSystemWithOracle O enc L} (h : Q.IsPOptimal) :
    Q.IsOptimal :=
  fun P => (h P).simulates

end ProofSystemWithOracle

/-- `L` has an optimal proof system relative to `O`. -/
@[expose] def HasOptimalProofSystem (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool)
    (L : Set α) : Prop :=
  ∃ Q : ProofSystemWithOracle O enc L, Q.IsOptimal

/-- `L` has a `P^O`-optimal proof system relative to `O`. -/
@[expose] def HasPOptimalProofSystem (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool)
    (L : Set α) : Prop :=
  ∃ Q : ProofSystemWithOracle O enc L, Q.IsPOptimal

/-- Relativized hypothesis `H_opps^O` (Remark 2): some `≤_m^{p,O}`-complete set in `coNP^O`
has an optimal proof system relative to `O`. -/
@[expose] def HasOptimalPPSWithOracle (O : Set (List Bool)) : Prop :=
  ∃ A : Set (List Bool), coNPCompleteWithOracle O encBits A ∧ HasOptimalProofSystem O encBits A

/-- Existence of a `P^O`-optimal propositional proof system relative to `O` (Remark 2):
some `≤_m^{p,O}`-complete set in `coNP^O` has a `P^O`-optimal proof system relative to `O`. -/
@[expose] def HasPOptimalPPSWithOracle (O : Set (List Bool)) : Prop :=
  ∃ A : Set (List Bool), coNPCompleteWithOracle O encBits A ∧ HasPOptimalProofSystem O encBits A

/-- Having a `P^O`-optimal propositional proof system implies having an optimal one. -/
theorem HasPOptimalPPSWithOracle.hasOptimal {O : Set (List Bool)}
    (h : HasPOptimalPPSWithOracle O) : HasOptimalPPSWithOracle O :=
  let ⟨A, hA, Q, hQ⟩ := h
  ⟨A, hA, Q, hQ.isOptimal⟩

/-! ### Hard formulas, p-producibility, and `≤_m^{io-p/poly}` (Definitions 5, 6, 7) -/

/-- The set `f_q` of `q`-hard words with respect to a proof system `f` (Definition 5):
elements `y ∈ L` with no `f`-proof of length at most `q(|enc y|)`. -/
@[expose] def hardSet {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (f : ProofSystem enc L) (q : Polynomial ℕ) : Set α :=
  {y ∈ L | ∀ x : List Bool, x.length ≤ q.eval (enc y).length → f x ≠ y}

/-- Membership in `hardSet`. -/
theorem mem_hardSet {α : Type} {enc : α ↪ List Bool} {L : Set α}
    {f : ProofSystem enc L} {q : Polynomial ℕ} {y : α} :
    y ∈ hardSet f q ↔ y ∈ L ∧ ∀ x : List Bool, x.length ≤ q.eval (enc y).length → f x ≠ y :=
  Iff.rfl

/-- A set `A` is p-producible (Definition 7, Hemaspaandra–Hemaspaandra–Hempel) if there is
`f ∈ FP` such that `(enc (f x)).length ≥ x.length` and `f x ∈ A` for every `x : List Bool`. -/
@[expose] def IsPProducible {α : Type} (enc : α ↪ List Bool) (A : Set α) : Prop :=
  ∃ f : List Bool → α, ComputableInPolyTime f encBits enc ∧
    ∀ x : List Bool, x.length ≤ (enc (f x)).length ∧ f x ∈ A

/-- `FP/poly` for functions `α → β`: computable in polynomial time with polynomially long advice
depending only on `(encA a).length`. -/
@[expose] def FPPoly {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) : Set (α → β) :=
  {f | ∃ (g : α × List Bool → β) (h : ℕ → List Bool) (p : Polynomial ℕ),
    ComputableInPolyTime g (encPair encA encBits) encB ∧
    (∀ n, (h n).length ≤ p.eval n) ∧
    ∀ a, f a = g (a, h (encA a).length)}

/-- Two functions on encoded instances agree infinitely often (`f =^{io} g`): for infinitely many
input lengths `n`, they agree on all instances whose encoding has length `n`. -/
@[expose] def AgreesInfinitelyOften {α β : Type} (encA : α ↪ List Bool) (f g : α → β) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∀ a : α, (encA a).length = n → f a = g a

/-- `io-FP/poly`: functions agreeing infinitely often with a function in `FP/poly`. -/
@[expose] def IoFPPoly {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) : Set (α → β) :=
  {f | ∃ g ∈ FPPoly encA encB, AgreesInfinitelyOften encA f g}

/-- Infinitely often `P/poly` many-one reducibility (`A ≤_m^{io-p/poly} B`, Definition 6). -/
@[expose] def IoPPolyReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (B : Set β) : Prop :=
  ∃ f ∈ IoFPPoly encA encB, ∀ a, a ∈ A ↔ f a ∈ B

/-- `B` is hard for `NP` under `≤_m^{io-p/poly}`-reductions. -/
@[expose] def NPHardIoPPoly {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  HardUnder (fun enc A B => IoPPolyReducible enc encB A B) @NP B

/-- `B` is complete for `NP` under `≤_m^{io-p/poly}`-reductions (`NPC_m^{io-p/poly}`). -/
@[expose] def NPCompleteIoPPoly {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  CompleteUnder (fun enc A B => IoPPolyReducible enc encB A B) @NP encB B

/-- Right-composition of `≤_m^{io-p/poly}` with `≤_m^p` yields `≤_m^{io-p/poly}`. -/
theorem IoPPolyReducible.trans_polyTime {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {A : Set α} {B : Set β} {C : Set γ}
    (hAB : IoPPolyReducible encA encB A B) (hBC : PolyTimeReducible encB encC B C) :
    IoPPolyReducible encA encC A C := by
  obtain ⟨f, ⟨f', ⟨g, h, p, hg, hplen, hf'⟩, hio⟩, hfab⟩ := hAB
  obtain ⟨k, hk, hkbc⟩ := hBC
  refine ⟨k ∘ f, ⟨k ∘ f', ⟨k ∘ g, h, p, hk.comp hg, hplen, fun a => by
    simp only [Function.comp_apply, hf' a]⟩, fun N => ?_⟩,
    fun a => (hfab a).trans (hkbc (f a))⟩
  obtain ⟨n, hn, hagree⟩ := hio N
  exact ⟨n, hn, fun a ha => congrArg k (hagree a ha)⟩

/-! ### Propositional formulas over binary words (`BoolSAT` and `BoolTAUT`) -/

/-- Conjunction of `n` copies of `⊥` with `⊥` at the base, giving an unsatisfiable quantifier-free
formula of encoded length strictly exceeding `n`. -/
@[expose] def padBot : ℕ → QBF ℕ
  | 0 => .bot
  | n + 1 => .and .bot (padBot n)

/-- Recursive step of `padBot`. -/
theorem padBot_succ (n : ℕ) : padBot (n + 1) = .and .bot (padBot n) := rfl

/-- Conjunction of `n` copies of `⊤` with `φ`, preserving satisfiability while strictly
increasing encoded length by more than `n`. -/
@[expose] def padTop (φ : QBF ℕ) : ℕ → QBF ℕ
  | 0 => φ
  | n + 1 => .and .top (padTop φ n)

/-- Base case of `padTop`. -/
theorem padTop_zero (φ : QBF ℕ) : padTop φ 0 = φ := rfl

/-- Recursive step of `padTop`. -/
theorem padTop_succ (φ : QBF ℕ) (n : ℕ) : padTop φ (n + 1) = .and .top (padTop φ n) := rfl

/-- `padBot n` is quantifier-free. -/
theorem quantifierFree_padBot (n : ℕ) : (padBot n).QuantifierFree := by
  induction n with
  | zero => simp [padBot]
  | succ n ih => simp [padBot, ih]

/-- `padBot n` always evaluates to `false`. -/
theorem eval_padBot (n : ℕ) (σ : ℕ → Bool) : (padBot n).eval σ = false := by
  induction n with
  | zero => rfl
  | succ _ _ => rfl

/-- `padTop φ n` is quantifier-free whenever `φ` is. -/
theorem quantifierFree_padTop {φ : QBF ℕ} (hφ : φ.QuantifierFree) (n : ℕ) :
    (padTop φ n).QuantifierFree := by
  induction n with
  | zero => exact hφ
  | succ n ih => simp [padTop, ih]

/-- `padTop φ n` has the same truth value as `φ`. -/
theorem eval_padTop (φ : QBF ℕ) (n : ℕ) (σ : ℕ → Bool) :
    (padTop φ n).eval σ = φ.eval σ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [padTop, ih]

private def padBotTokens : ℕ → List (QBF.Kind × ℕ)
  | 0 => [(QBF.Kind.bot, 0)]
  | n + 1 => (QBF.Kind.and, 0) :: (QBF.Kind.bot, 0) :: padBotTokens n

private theorem tokens_padBot_eq (n : ℕ) : (padBot n).tokens = padBotTokens n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [padBot, padBotTokens, QBF.tokens, ih]

/-- Token list of `padTop φ n`. -/
private def padTopTokens (ts : List (QBF.Kind × ℕ)) : ℕ → List (QBF.Kind × ℕ)
  | 0 => ts
  | n + 1 => (QBF.Kind.and, 0) :: (QBF.Kind.top, 0) :: padTopTokens ts n

private theorem tokens_padTop_eq (φ : QBF ℕ) (n : ℕ) :
    (padTop φ n).tokens = padTopTokens φ.tokens n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [padTop, padTopTokens, QBF.tokens, ih]

/-- The encoded length of `padBot n` is strictly greater than `n`. -/
theorem lt_length_encQBF_padBot (n : ℕ) : n < (encQBF (padBot n)).length := by
  have hlen : n < (padBot n).tokens.length := by
    rw [tokens_padBot_eq]
    induction n with
    | zero => simp [padBotTokens]
    | succ n ih => simp [padBotTokens]; omega
  exact hlen.trans_le (by
    rw [encQBF_apply]
    exact length_le_length_encList _ _)

/-- The encoded length of `padTop φ n` is at least `(encQBF φ).length + n`. -/
theorem length_encQBF_add_le_padTop (φ : QBF ℕ) (n : ℕ) :
    (encQBF φ).length + n ≤ (encQBF (padTop φ n)).length := by
  induction n with
  | zero => simp [padTop]
  | succ n ih =>
    have hstep : (encQBF (padTop φ n)).length + 1 ≤
        (encQBF (padTop φ (n + 1))).length := by
      rw [encQBF_apply, encQBF_apply, padTop, QBF.tokens, QBF.tokens, List.singleton_append]
      simp only [encList_cons, List.length_append]
      have hpos : 0 < (frame (TQBF.encToken (QBF.Kind.and, 0))).length := by
        simp [frame]
      omega
    omega

/-- The binary-word encoding of satisfiable quantifier-free Boolean formulas (`SAT ⊆ Σ*`). -/
@[expose] def BoolSAT : Set (List Bool) :=
  {w | ∃ φ : QBF ℕ, φ.QuantifierFree ∧ (∃ σ, φ.eval σ = true) ∧ encQBF φ = w}

/-- The binary-word encoding of quantifier-free propositional tautologies (`TAUT ⊆ Σ*`). -/
@[expose] def BoolTAUT : Set (List Bool) :=
  {w | ∃ φ : QBF ℕ, φ ∈ TAUTOLOGY ∧ encQBF φ = w}

/-- Whether a binary word is a valid encoding of a quantifier-free Boolean formula. -/
@[expose] noncomputable def isBoolFormulaWord (w : List Bool) : Bool :=
  TQBF.isCode w && decide (TQBF.decodeQBF w).QuantifierFree

/-- Characterizing equation for `isBoolFormulaWord`. -/
theorem isBoolFormulaWord_eq (w : List Bool) :
    isBoolFormulaWord w = (TQBF.isCode w && decide (TQBF.decodeQBF w).QuantifierFree) := rfl

/-- Decode any binary word to a quantifier-free Boolean formula, mapping invalid words to the
unsatisfiable padded formula `padBot w.length`. -/
@[expose] noncomputable def decodeBoolFormula (w : List Bool) : QBF ℕ :=
  if isBoolFormulaWord w then TQBF.decodeQBF w else padBot w.length

/-- Characterizing equation for `decodeBoolFormula`. -/
theorem decodeBoolFormula_eq (w : List Bool) :
    decodeBoolFormula w = if isBoolFormulaWord w then TQBF.decodeQBF w else padBot w.length := rfl

/-- `decodeBoolFormula w` is always quantifier-free. -/
theorem quantifierFree_decodeBoolFormula (w : List Bool) :
    (decodeBoolFormula w).QuantifierFree := by
  unfold decodeBoolFormula isBoolFormulaWord
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  · exact quantifierFree_padBot w.length

/-- On a valid quantifier-free formula encoding, `decodeBoolFormula` recovers the formula. -/
theorem decodeBoolFormula_encQBF {φ : QBF ℕ} (hφ : φ.QuantifierFree) :
    decodeBoolFormula (encQBF φ) = φ := by
  have hcode : TQBF.isCode (encQBF φ) = true := (TQBF.isCode_iff _).mpr ⟨φ, rfl⟩
  have hvalid : isBoolFormulaWord (encQBF φ) = true := by
    simp [isBoolFormulaWord, hcode, TQBF.decodeQBF_encQBF, hφ]
  simp [decodeBoolFormula, hvalid, TQBF.decodeQBF_encQBF]

/-- A binary word lies in `BoolSAT` iff its decoded quantifier-free formula is satisfiable. -/
theorem mem_BoolSAT_iff {w : List Bool} :
    w ∈ BoolSAT ↔ ∃ σ, (decodeBoolFormula w).eval σ = true := by
  constructor
  · rintro ⟨φ, hφ, hsat, rfl⟩
    rwa [decodeBoolFormula_encQBF hφ]
  · intro ⟨σ, hσ⟩
    unfold decodeBoolFormula at hσ
    split_ifs at hσ with h
    · simp only [isBoolFormulaWord, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨φ, rfl⟩ := (TQBF.isCode_iff w).mp h.1
      rw [TQBF.decodeQBF_encQBF] at h hσ
      exact ⟨φ, h.2, ⟨σ, hσ⟩, rfl⟩
    · rw [eval_padBot] at hσ
      exact absurd hσ Bool.false_ne_true

/-- The encoded length of `decodeBoolFormula w` is at least `w.length`. -/
theorem length_le_length_encQBF_decodeBoolFormula (w : List Bool) :
    w.length ≤ (encQBF (decodeBoolFormula w)).length := by
  unfold decodeBoolFormula
  split_ifs with h
  · simp only [isBoolFormulaWord, Bool.and_eq_true] at h
    obtain ⟨φ, rfl⟩ := (TQBF.isCode_iff w).mp h.1
    rw [TQBF.decodeQBF_encQBF]
  · exact (lt_length_encQBF_padBot w.length).le

/-- Negation on binary-word formulas: `w ↦ encQBF (decodeBoolFormula w).not`. -/
@[expose] noncomputable def negWord (w : List Bool) : List Bool :=
  encQBF (decodeBoolFormula w).not

/-- Disjunction on binary-word formulas:
`(u, v) ↦ encQBF ((decodeBoolFormula u).or (decodeBoolFormula v))`. -/
@[expose] noncomputable def orWord (u v : List Bool) : List Bool :=
  encQBF ((decodeBoolFormula u).or (decodeBoolFormula v))

/-- Unsatisfiable formula `w ∧ ¬w` on binary-word formulas. -/
@[expose] noncomputable def andNegWord (w : List Bool) : List Bool :=
  encQBF ((decodeBoolFormula w).and (decodeBoolFormula w).not)

/-- `negWord w` is a tautology iff `w ∉ BoolSAT`. -/
theorem negWord_mem_BoolTAUT_iff {w : List Bool} :
    negWord w ∈ BoolTAUT ↔ w ∉ BoolSAT := by
  rw [mem_BoolSAT_iff]
  constructor
  · rintro ⟨ψ, hψ, heq⟩ ⟨σ, hσ⟩
    rw [mem_TAUTOLOGY] at hψ
    have hq := encQBF.injective heq
    have hev := hψ.2 σ
    rw [hq] at hev
    simp [hσ] at hev
  · intro hnsat
    refine ⟨(decodeBoolFormula w).not, ?_, rfl⟩
    rw [mem_TAUTOLOGY]
    refine ⟨QBF.quantifierFree_not.mpr (quantifierFree_decodeBoolFormula w), fun σ => ?_⟩
    have hfalse : (decodeBoolFormula w).eval σ = false := by
      by_contra h
      exact hnsat ⟨σ, by simpa using h⟩
    simp [hfalse]

/-- `negWord w` is strictly longer than `w`. -/
theorem length_lt_negWord (w : List Bool) : w.length < (negWord w).length := by
  have h1 := length_le_length_encQBF_decodeBoolFormula w
  have h2 : (encQBF (decodeBoolFormula w)).length < (negWord w).length := by
    unfold negWord
    rw [encQBF_apply, encQBF_apply, QBF.tokens, encList_cons, List.length_append]
    have hpos : 0 < (frame (TQBF.encToken (QBF.Kind.not, 0))).length := by simp [frame]
    omega
  omega

/-- `orWord u v ∈ BoolSAT ↔ u ∈ BoolSAT ∨ v ∈ BoolSAT`. -/
theorem orWord_mem_BoolSAT_iff {u v : List Bool} :
    orWord u v ∈ BoolSAT ↔ u ∈ BoolSAT ∨ v ∈ BoolSAT := by
  rw [mem_BoolSAT_iff, mem_BoolSAT_iff, mem_BoolSAT_iff]
  have hqf : ((decodeBoolFormula u).or (decodeBoolFormula v)).QuantifierFree :=
    QBF.quantifierFree_or.mpr
      ⟨quantifierFree_decodeBoolFormula u, quantifierFree_decodeBoolFormula v⟩
  rw [orWord, decodeBoolFormula_encQBF hqf]
  simp only [QBF.eval_or, Bool.or_eq_true, exists_or]

/-- `orWord u v` is strictly longer than `u` and strictly longer than `v`. -/
theorem length_lt_orWord_left (u v : List Bool) : u.length < (orWord u v).length := by
  have hu := length_le_length_encQBF_decodeBoolFormula u
  have h2 : (encQBF (decodeBoolFormula u)).length < (orWord u v).length := by
    unfold orWord
    rw [encQBF_apply, encQBF_apply, QBF.tokens, encList_cons, encList_append,
      List.length_append, List.length_append]
    have hpos : 0 < (frame (TQBF.encToken (QBF.Kind.or, 0))).length := by simp [frame]
    omega
  omega

/-- `orWord u v` is strictly longer than `v`. -/
theorem length_lt_orWord_right (u v : List Bool) : v.length < (orWord u v).length := by
  have hv := length_le_length_encQBF_decodeBoolFormula v
  have h2 : (encQBF (decodeBoolFormula v)).length < (orWord u v).length := by
    unfold orWord
    rw [encQBF_apply, encQBF_apply, QBF.tokens, encList_cons, encList_append,
      List.length_append, List.length_append]
    have hpos : 0 < (frame (TQBF.encToken (QBF.Kind.or, 0))).length := by simp [frame]
    omega
  omega

/-- `andNegWord w` is never in `BoolSAT`. -/
theorem andNegWord_notMem_BoolSAT (w : List Bool) : andNegWord w ∉ BoolSAT := by
  rw [mem_BoolSAT_iff]
  have hqf : ((decodeBoolFormula w).and (decodeBoolFormula w).not).QuantifierFree :=
    QBF.quantifierFree_and.mpr
      ⟨quantifierFree_decodeBoolFormula w,
        QBF.quantifierFree_not.mpr (quantifierFree_decodeBoolFormula w)⟩
  rw [andNegWord, decodeBoolFormula_encQBF hqf]
  rintro ⟨σ, hσ⟩
  simp at hσ

/-- `andNegWord w` is strictly longer than `w`. -/
theorem length_lt_andNegWord (w : List Bool) : w.length < (andNegWord w).length := by
  have hw := length_le_length_encQBF_decodeBoolFormula w
  have h2 : (encQBF (decodeBoolFormula w)).length < (andNegWord w).length := by
    unfold andNegWord
    rw [encQBF_apply, encQBF_apply, QBF.tokens, encList_cons, encList_append,
      List.length_append, List.length_append]
    have hpos : 0 < (frame (TQBF.encToken (QBF.Kind.and, 0))).length := by simp [frame]
    omega
  omega

/-- `negWord x ∉ BoolSAT` implies `x ∈ BoolTAUT`. -/
theorem mem_BoolTAUT_of_negWord_notMem_BoolSAT {x : List Bool}
    (h : negWord x ∉ BoolSAT) : x ∈ BoolTAUT := by
  rw [mem_BoolSAT_iff] at h
  have hqf : (decodeBoolFormula x).not.QuantifierFree :=
    QBF.quantifierFree_not.mpr (quantifierFree_decodeBoolFormula x)
  rw [negWord, decodeBoolFormula_encQBF hqf] at h
  have hvalid : isBoolFormulaWord x = true := by
    by_contra hnv
    apply h
    refine ⟨fun _ => false, ?_⟩
    simp [decodeBoolFormula, hnv, eval_padBot]
  simp only [isBoolFormulaWord, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨φ, rfl⟩ := (TQBF.isCode_iff x).mp hvalid.1
  rw [TQBF.decodeQBF_encQBF] at hvalid
  refine ⟨φ, ?_, rfl⟩
  rw [mem_TAUTOLOGY]
  refine ⟨hvalid.2, fun σ => ?_⟩
  by_contra hf
  apply h
  refine ⟨σ, ?_⟩
  rw [decodeBoolFormula_encQBF hvalid.2]
  simp [Bool.eq_false_iff.mpr hf]

/-- `x ∈ BoolTAUT` implies `negWord x ∉ BoolSAT`. -/
theorem negWord_notMem_BoolSAT_of_mem_BoolTAUT {x : List Bool}
    (hx : x ∈ BoolTAUT) : negWord x ∉ BoolSAT := by
  obtain ⟨φ, hφ, rfl⟩ := hx
  rw [mem_TAUTOLOGY] at hφ
  rw [mem_BoolSAT_iff, negWord, decodeBoolFormula_encQBF hφ.1,
    decodeBoolFormula_encQBF (QBF.quantifierFree_not.mpr hφ.1)]
  rintro ⟨σ, hσ⟩
  simp [hφ.2 σ] at hσ

/-! ### Double-exponential oracle complexity classes (`EE^O`, `NEE^O`, `coNEE^O`) -/

/-- The output of a finite oracle machine `machine` run with all coins fixed to `false` for
`fuel` steps on input `x` against oracle `O`. -/
@[expose] noncomputable def runOracleMachine (O : Set (List Bool)) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (fuel : ℕ) (x : List Bool) : List Bool :=
  OracleComp.interpret (m := Id) (languageOracle O)
    (machine.run (pure false) (fun op word => OracleComp.query (op, word)) fuel x)

/-- Characterizing equation for `runOracleMachine`. -/
theorem runOracleMachine_eq (O : Set (List Bool)) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (fuel : ℕ) (x : List Bool) :
    runOracleMachine O machine fuel x =
      OracleComp.interpret (m := Id) (languageOracle O)
        (machine.run (pure false) (fun op word => OracleComp.query (op, word)) fuel x) := rfl

/-- Nondeterministic double-exponential time relative to an oracle `O`:
`NEE^O = NTIME^O(2^{O(2^n)})`, with unbounded query length within the clock.
A language `L` belongs to `NEEWithOracle O enc` when a finite deterministic oracle verifier
accepts witnesses of length at most `cW * 2 ^ (dW * 2 ^ n)` within `cT * 2 ^ (dT * 2 ^ n)`
steps on input `encPair enc encBits (a, w)`. -/
@[expose] def NEEWithOracle (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (k m cW dW cT dT : ℕ) (machine : MultiTapePTM k Bool (Fin m) Unit),
    ∀ a : α, a ∈ L ↔
      ∃ w : List Bool, w.length ≤ cW * 2 ^ (dW * 2 ^ (enc a).length) ∧
        runOracleMachine O machine (cT * 2 ^ (dT * 2 ^ (enc a).length))
          (encPair enc encBits (a, w)) = [true]}

/-- Complement of `NEEWithOracle O enc`: `coNEE^O`. -/
@[expose] def coNEEWithOracle (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | Lᶜ ∈ NEEWithOracle O enc}

/-- Deterministic double-exponential time relative to an oracle `O`:
`EE^O = DTIME^O(2^{O(2^n)})`, with unbounded query length within the clock. -/
@[expose] def EEWithOracle (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (k m c d : ℕ) (machine : MultiTapePTM k Bool (Fin m) Unit),
    ∀ a : α, a ∈ L ↔
      runOracleMachine O machine (c * 2 ^ (d * 2 ^ (enc a).length)) (enc a) = [true]}

end Papers.lipics_stacs_2020_9
