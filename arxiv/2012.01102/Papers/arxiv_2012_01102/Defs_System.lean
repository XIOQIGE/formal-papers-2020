module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Defs

/-!
# Shared Proof System, Connector, and MLL Definitions

Shared Section 4, 8, and 9 proof-system, connector, and multiplicative linear logic definitions
for Acclavio, Horne, and Straßburger (2022), *An Analytic Propositional Proof System on Graphs*.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### Graphical inference rules, derivations, and systems (§4) -/

/-- A graphical inference rule (`def:derivation`, §4). -/
public abbrev Rule := LinearLogic.GraphRule Atom

/-- A graphical proof system (set of inference rules, `def:derivation`). -/
public abbrev System := LinearLogic.RuleSystem Atom

/-- Dual rule `r̄` of an inference rule `r` (`sec:system`). -/
@[expose] public def Rule.dual (r : Rule) : Rule := LinearLogic.GraphRule.dual atomDual r

public theorem Rule.dual_def (r : Rule) : r.dual = LinearLogic.GraphRule.dual atomDual r := rfl
@[simp] public theorem Rule.dual_iff (r : Rule) (G H : Graph) :
    r.dual G H ↔ r (dualGraph H) (dualGraph G) := Iff.rfl
@[simp] public theorem Rule.dual_dual (r : Rule) : r.dual.dual = r :=
  LinearLogic.GraphRule.dual_dual atomDual_involutive r

/-- Open-deduction derivation from `G` to `H` in system `S` (`def:derivation`). -/
public abbrev Derivation (S : System) (G H : Graph) := LinearLogic.OpenDeriv S G H

/-- Length `|𝒟|` of an open-deduction derivation (`def:derivation`). -/
public abbrev Derivation.length {S : System} {G H : Graph} (d : Derivation S G H) : ℕ :=
  LinearLogic.OpenDeriv.length d

/-- Universal graph predicate over all graphs occurring in `d` (`thm:anaCon`). -/
public abbrev Derivation.AllGraphs {S : System} (P : Graph → Prop) {G H : Graph}
    (d : Derivation S G H) : Prop :=
  LinearLogic.OpenDeriv.AllGraphs P d

/-- Propositional derivability `G ⊢_S H` in system `S`. -/
public abbrev Derives (S : System) (G H : Graph) : Prop := LinearLogic.OpenDerives S G H

/-- Propositional provability `⊢_S G` in system `S` (`def:derivation`). -/
public abbrev Proves (S : System) (G : Graph) : Prop := LinearLogic.OpenProves S G

/-- Rule derivability in system `S` (`sec:system`). -/
public abbrev IsDerivable (S : System) (r : Rule) : Prop := LinearLogic.RuleDerivable S r

/-- Rule admissibility in system `S` (`sec:system`). -/
public abbrev IsAdmissible (S : System) (r : Rule) : Prop := LinearLogic.RuleAdmissible S r

/-- Atomic identity down-rule `ai↓`: `◦ ⊢ ā ⅋ a`. -/
@[expose] public def aidr : Rule := LinearLogic.ruleAidr atomDual

public theorem aidr_def : aidr = LinearLogic.ruleAidr atomDual := rfl
@[simp] public theorem aidr_iff {G H : Graph} :
    aidr G H ↔ ∃ a : Atom, G = unitGraph ∧ H = parGraph (atomGraph (atomDual a)) (atomGraph a) :=
  Iff.rfl

/-- Atomic identity up-rule `ai↑` (atomic cut): `a ⊗ ā ⊢ ◦`. -/
@[expose] public def aiur : Rule := LinearLogic.ruleAiur atomDual

public theorem aiur_def : aiur = LinearLogic.ruleAiur atomDual := rfl
@[simp] public theorem aiur_iff {G H : Graph} :
    aiur G H ↔ ∃ a : Atom, G = tensGraph (atomGraph a) (atomGraph (atomDual a)) ∧ H = unitGraph :=
  Iff.rfl

/-- General identity down-rule `i↓`: `◦ ⊢ Ā ⅋ A` (`eq:id-ssu`). -/
@[expose] public def idr : Rule := LinearLogic.ruleIdr atomDual

public theorem idr_def : idr = LinearLogic.ruleIdr atomDual := rfl
@[simp] public theorem idr_iff {G H : Graph} :
    idr G H ↔ ∃ A : Graph, G = unitGraph ∧ H = parGraph (dualGraph A) A :=
  Iff.rfl

/-- General identity up-rule `i↑` (general cut): `A ⊗ Ā ⊢ ◦` (`eq:iu-ssd`). -/
@[expose] public def iur : Rule := LinearLogic.ruleIur atomDual

public theorem iur_def : iur = LinearLogic.ruleIur atomDual := rfl
@[simp] public theorem iur_iff {G H : Graph} :
    iur G H ↔ ∃ A : Graph, G = tensGraph A (dualGraph A) ∧ H = unitGraph :=
  Iff.rfl

/-- Super-switch down-rule `ss↓`: `B[A]_S ⊢ B ⅋ A` for nonempty `S` and `A` (`eq:iu-ssd`). -/
@[expose] public def ssdr : Rule := LinearLogic.ruleSsdr

public theorem ssdr_def : ssdr = (LinearLogic.ruleSsdr : Rule) := rfl
@[simp] public theorem ssdr_iff {G H : Graph} :
    ssdr G H ↔ ∃ (B : Graph) (S : Set (Fin B.card)) (A : Graph),
      S.Nonempty ∧ 0 < A.card ∧ G = contextPlug B S A ∧ H = parGraph B A :=
  Iff.rfl

/-- Super-switch up-rule `ss↑`: `B ⊗ A ⊢ B[A]_S` for `S ≠ V_B` and nonempty `A`
(`eq:id-ssu`). -/
@[expose] public def ssur : Rule := LinearLogic.ruleSsur

public theorem ssur_def : ssur = (LinearLogic.ruleSsur : Rule) := rfl
@[simp] public theorem ssur_iff {G H : Graph} :
    ssur G H ↔ ∃ (B : Graph) (S : Set (Fin B.card)) (A : Graph),
      S ≠ Set.univ ∧ 0 < A.card ∧ G = tensGraph B A ∧ H = contextPlug B S A :=
  Iff.rfl

/-- Classical switch rule `s`: `(A ⅋ B) ⊗ C ⊢ A ⅋ (B ⊗ C)` (`eq:switch`). -/
@[expose] public def swir : Rule := LinearLogic.ruleSwir

public theorem swir_def : swir = (LinearLogic.ruleSwir : Rule) := rfl
@[simp] public theorem swir_iff {G H : Graph} :
    swir G H ↔ ∃ A B C : Graph, G = tensGraph (parGraph A B) C ∧ H = parGraph A (tensGraph B C) :=
  Iff.rfl

/-- Prime down-rule `p↓` (`fig:SGS`). -/
@[expose] public def pdr : Rule := LinearLogic.rulePdr

public theorem pdr_def : pdr = (LinearLogic.rulePdr : Rule) := rfl
@[simp] public theorem pdr_iff {G H : Graph} :
    pdr G H ↔ ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → Graph),
      4 ≤ n ∧ P.IsPrimeGraph ∧ (∀ i, 0 < (M i).card) ∧
        G = bigTensGraph (fun i ↦ parGraph (M i) (N i)) ∧
        H = parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N) :=
  Iff.rfl

/-- Prime up-rule `p↑` (`fig:SGS`). -/
@[expose] public def pur : Rule := LinearLogic.rulePur

public theorem pur_def : pur = (LinearLogic.rulePur : Rule) := rfl
@[simp] public theorem pur_iff {G H : Graph} :
    pur G H ↔ ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → Graph),
      4 ≤ n ∧ P.IsPrimeGraph ∧ (∀ i, 0 < (M i).card) ∧
        G = tensGraph (skeletonCompose P M) (skeletonCompose Pᶜ N) ∧
        H = bigParGraph (fun i ↦ tensGraph (M i) (N i)) :=
  Iff.rfl

/-- General graph down-rule `g↓` without side conditions (`lem:g`). -/
@[expose] public def gdr : Rule := LinearLogic.ruleGdr

public theorem gdr_def : gdr = (LinearLogic.ruleGdr : Rule) := rfl
@[simp] public theorem gdr_iff {G H : Graph} :
    gdr G H ↔ ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → Graph),
      G = bigTensGraph (fun i ↦ parGraph (M i) (N i)) ∧
      H = parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N) :=
  Iff.rfl

/-- General graph up-rule `g↑` without side conditions (`lem:g`). -/
@[expose] public def gur : Rule := LinearLogic.ruleGur

public theorem gur_def : gur = (LinearLogic.ruleGur : Rule) := rfl
@[simp] public theorem gur_iff {G H : Graph} :
    gur G H ↔ ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → Graph),
      G = tensGraph (skeletonCompose P M) (skeletonCompose Pᶜ N) ∧
      H = bigParGraph (fun i ↦ tensGraph (M i) (N i)) :=
  Iff.rfl

/-- Cut-free graphical proof system `GS = {ai↓, ss↓, p↓}` (`def:system`, `fig:SGS`). -/
@[expose] public def GS : System := LinearLogic.systemGS atomDual

public theorem GS_def : GS = LinearLogic.systemGS atomDual := rfl
@[simp] public theorem GS_eq : GS = {aidr, ssdr, pdr} := rfl

/-- Down-fragment `SGS↓` of `SGS`, equal to `GS` (`def:system`). -/
@[expose] public def SGSd : System := LinearLogic.systemSGSd atomDual

public theorem SGSd_def : SGSd = LinearLogic.systemSGSd atomDual := rfl
@[simp] public theorem SGSd_eq : SGSd = GS := rfl

/-- Up-fragment `SGS↑ = {ai↑, ss↑, p↑}` of `SGS` (`def:system`). -/
@[expose] public def SGSu : System := LinearLogic.systemSGSu atomDual

public theorem SGSu_def : SGSu = LinearLogic.systemSGSu atomDual := rfl
@[simp] public theorem SGSu_eq : SGSu = {aiur, ssur, pur} := rfl

/-- Symmetric graphical proof system `SGS = {ai↓, ss↓, p↓, p↑, ss↑, ai↑}` (`def:system`). -/
@[expose] public def SGS : System := LinearLogic.systemSGS atomDual

public theorem SGS_def : SGS = LinearLogic.systemSGS atomDual := rfl
@[simp] public theorem SGS_eq : SGS = {aidr, ssdr, pdr, pur, ssur, aiur} := rfl

/-- Intermediate system `GS+ = GS ∪ {ss↑}` (`thm:anaCon`, §8). -/
@[expose] public def GSplus : System := LinearLogic.systemGSplus atomDual

public theorem GSplus_def : GSplus = LinearLogic.systemGSplus atomDual := rfl
@[simp] public theorem GSplus_eq : GSplus = GS ∪ {ssur} := rfl

/-! ### Connectors, subconnectors, and unit-free MLL with mix (§8–§9) -/

/-- A prime graph `P` on `n` vertices is a *connector* of `G` if `P` occurs as a skeleton
node in the modular decomposition tree of `G` (§8). -/
public inductive IsConnector : {n : ℕ} → SimpleGraph (Fin n) → Graph → Prop
  | par_root {G A B : Graph} (hA : 0 < A.card) (hB : 0 < B.card)
      (e : Nonempty (G.Iso (parGraph A B))) :
      IsConnector (⊥ : SimpleGraph (Fin 2)) G
  | par_left {n : ℕ} {P : SimpleGraph (Fin n)} {G A B : Graph}
      (hA : 0 < A.card) (hB : 0 < B.card) (e : Nonempty (G.Iso (parGraph A B))) :
      IsConnector P A → IsConnector P G
  | par_right {n : ℕ} {P : SimpleGraph (Fin n)} {G A B : Graph}
      (hA : 0 < A.card) (hB : 0 < B.card) (e : Nonempty (G.Iso (parGraph A B))) :
      IsConnector P B → IsConnector P G
  | tens_root {G A B : Graph} (hA : 0 < A.card) (hB : 0 < B.card)
      (e : Nonempty (G.Iso (tensGraph A B))) :
      IsConnector (⊤ : SimpleGraph (Fin 2)) G
  | tens_left {n : ℕ} {P : SimpleGraph (Fin n)} {G A B : Graph}
      (hA : 0 < A.card) (hB : 0 < B.card) (e : Nonempty (G.Iso (tensGraph A B))) :
      IsConnector P A → IsConnector P G
  | tens_right {n : ℕ} {P : SimpleGraph (Fin n)} {G A B : Graph}
      (hA : 0 < A.card) (hB : 0 < B.card) (e : Nonempty (G.Iso (tensGraph A B))) :
      IsConnector P B → IsConnector P G
  | prime_root {n : ℕ} {P Q : SimpleGraph (Fin n)} {G : Graph}
      {A : Fin n → Graph} (hn : 4 ≤ n) (hP : P.IsPrimeGraph)
      (hA : ∀ i, 0 < (A i).card) (e : Nonempty (G.Iso (skeletonCompose P A)))
      (hPQ : Nonempty (Q ≃g P)) :
      IsConnector Q G
  | prime_child {m n : ℕ} {Q : SimpleGraph (Fin m)} {P : SimpleGraph (Fin n)}
      {G : Graph} {A : Fin n → Graph} (hn : 4 ≤ n) (hP : P.IsPrimeGraph)
      (hA : ∀ i, 0 < (A i).card) (e : Nonempty (G.Iso (skeletonCompose P A)))
      (i : Fin n) :
      IsConnector Q (A i) → IsConnector Q G

/-- A prime graph `Q` on `m` vertices (`2 ≤ m`) is a *subconnector* of `G` if `Q` is an
induced subgraph of some connector `P` of `G` (§8). -/
@[expose] public def IsSubconnector {m : ℕ} (Q : SimpleGraph (Fin m)) (G : Graph) : Prop :=
  2 ≤ m ∧ Q.IsPrimeGraph ∧
    ∃ (n : ℕ) (P : SimpleGraph (Fin n)), IsConnector P G ∧ Nonempty (Q ↪g P)

public theorem IsSubconnector_def {m : ℕ} (Q : SimpleGraph (Fin m)) (G : Graph) :
    IsSubconnector Q G = (2 ≤ m ∧ Q.IsPrimeGraph ∧
      ∃ (n : ℕ) (P : SimpleGraph (Fin n)), IsConnector P G ∧ Nonempty (Q ↪g P)) := rfl

@[simp] public theorem isSubconnector_iff {m : ℕ} (Q : SimpleGraph (Fin m)) (G : Graph) :
    IsSubconnector Q G ↔ 2 ≤ m ∧ Q.IsPrimeGraph ∧
      ∃ (n : ℕ) (P : SimpleGraph (Fin n)), IsConnector P G ∧ Nonempty (Q ↪g P) :=
  Iff.rfl

/-- Unit-free multiplicative linear logic formulas (`MLL-`, §8). -/
public inductive MLLFormula : Type
  | atom (a : Atom) : MLLFormula
  | par (φ ψ : MLLFormula) : MLLFormula
  | tens (φ ψ : MLLFormula) : MLLFormula
  deriving DecidableEq

/-- De Morgan negation on unit-free `MLL-` formulas. -/
@[expose] public def MLLFormula.neg : MLLFormula → MLLFormula
  | .atom a => .atom (atomDual a)
  | .par φ ψ => .tens φ.neg ψ.neg
  | .tens φ ψ => .par φ.neg ψ.neg

@[simp] public theorem MLLFormula.neg_atom (a : Atom) :
    MLLFormula.neg (.atom a) = .atom (atomDual a) := rfl
@[simp] public theorem MLLFormula.neg_par (φ ψ : MLLFormula) :
    MLLFormula.neg (.par φ ψ) = .tens φ.neg ψ.neg := rfl
@[simp] public theorem MLLFormula.neg_tens (φ ψ : MLLFormula) :
    MLLFormula.neg (.tens φ ψ) = .par φ.neg ψ.neg := rfl

public theorem MLLFormula.neg_def : MLLFormula.neg = fun
    | .atom a => .atom (atomDual a)
    | .par φ ψ => .tens φ.neg ψ.neg
    | .tens φ ψ => .par φ.neg ψ.neg := by
  funext x; cases x <;> rfl

/-- Embedding of unit-free `MLL-` formulas into general cograph formulas. -/
@[expose] public def MLLFormula.toFormula : MLLFormula → Formula
  | .atom a => .atom a
  | .par φ ψ => .par φ.toFormula ψ.toFormula
  | .tens φ ψ => .tens φ.toFormula ψ.toFormula

@[simp] public theorem MLLFormula.toFormula_atom (a : Atom) :
    MLLFormula.toFormula (.atom a) = .atom a := rfl
@[simp] public theorem MLLFormula.toFormula_par (φ ψ : MLLFormula) :
    MLLFormula.toFormula (.par φ ψ) = .par φ.toFormula ψ.toFormula := rfl
@[simp] public theorem MLLFormula.toFormula_tens (φ ψ : MLLFormula) :
    MLLFormula.toFormula (.tens φ ψ) = .tens φ.toFormula ψ.toFormula := rfl

public theorem MLLFormula.toFormula_def : MLLFormula.toFormula = fun
    | .atom a => .atom a
    | .par φ ψ => .par φ.toFormula ψ.toFormula
    | .tens φ ψ => .tens φ.toFormula ψ.toFormula := by
  funext x; cases x <;> rfl

/-- Graph `⟦ϕ⟧` associated to a unit-free `MLL-` formula `ϕ` (`cor:MLL`). -/
@[expose] public def MLLFormula.toGraph (φ : MLLFormula) : Graph := φ.toFormula.toGraph

public theorem MLLFormula.toGraph_def (φ : MLLFormula) :
    φ.toGraph = φ.toFormula.toGraph := rfl

/-- One-sided sequent in unit-free multiplicative linear logic with mix (`MLL-`, `fig:mll`). -/
public abbrev MLLSequent := Multiset MLLFormula

/-- Provability `⊢_{MLL-} Γ` in unit-free multiplicative linear logic with mix (`fig:mll`). -/
public inductive MLLProves : MLLSequent → Prop
  | ax (a : Atom) : MLLProves {.atom a, .atom (atomDual a)}
  | tens {Γ Δ : MLLSequent} {φ ψ : MLLFormula} :
      MLLProves (φ ::ₘ Γ) → MLLProves (ψ ::ₘ Δ) →
      MLLProves (.tens φ ψ ::ₘ (Γ + Δ))
  | par {Γ : MLLSequent} {φ ψ : MLLFormula} :
      MLLProves (φ ::ₘ ψ ::ₘ Γ) → MLLProves (.par φ ψ ::ₘ Γ)
  | mix {Γ Δ : MLLSequent} :
      MLLProves Γ → MLLProves Δ → MLLProves (Γ + Δ)

@[simp] public theorem Rule.dual_aidr : aidr.dual = aiur :=
  LinearLogic.dual_ruleAidr atomDual_involutive

@[simp] public theorem Rule.dual_aiur : aiur.dual = aidr :=
  LinearLogic.dual_ruleAiur atomDual_involutive

@[simp] public theorem Rule.dual_idr : idr.dual = iur :=
  LinearLogic.dual_ruleIdr atomDual_involutive

@[simp] public theorem Rule.dual_iur : iur.dual = idr :=
  LinearLogic.dual_ruleIur atomDual_involutive

@[simp] public theorem Rule.dual_ssdr : ssdr.dual = ssur :=
  LinearLogic.dual_ruleSsdr atomDual_involutive

@[simp] public theorem Rule.dual_ssur : ssur.dual = ssdr :=
  LinearLogic.dual_ruleSsur atomDual_involutive

@[simp] public theorem Rule.dual_pdr : pdr.dual = pur :=
  LinearLogic.dual_rulePdr atomDual_involutive

@[simp] public theorem Rule.dual_pur : pur.dual = pdr :=
  LinearLogic.dual_rulePur atomDual_involutive

@[simp] public theorem Rule.dual_gdr : gdr.dual = gur :=
  LinearLogic.dual_ruleGdr atomDual_involutive

@[simp] public theorem Rule.dual_gur : gur.dual = gdr :=
  LinearLogic.dual_ruleGur atomDual_involutive

@[simp] public theorem MLLFormula.neg_neg (φ : MLLFormula) : φ.neg.neg = φ := by
  induction φ <;> simp [*]

@[simp] public theorem MLLFormula.toFormula_neg (φ : MLLFormula) :
    φ.neg.toFormula = φ.toFormula.neg := by
  induction φ <;> simp [*]

end

end Papers.arxiv_2012_01102
