module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Thomas
   Watson, "Nondeterministic and Randomized Boolean Hierarchies in Communication Complexity",
   lipics-icalp-2020-92, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.92. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_92.Models
import CslibFrontier.Foundations.Data.ENat.IInf

/-!
# Oracle-Query Models, Decision Lists, and Complexity Classes

Parallel-query and single-oracle-query models, general and `q`-alternating decision lists, and
total/partial communication and query complexity classes for `lipics-icalp-2020-92`
(*Nondeterministic and Randomized Boolean Hierarchies in Communication Complexity*, Toniann
Pitassi, Morgan Shirley, and Thomas Watson, LIPIcs ICALP 2020, DOI:
`10.4230/LIPIcs.ICALP.2020.92`).

Re-exports all base models and `NP(q)`/`RP(q)` definitions from
`Papers.lipics_icalp_2020_92.Models`.

## Main definitions

* Definitions 9–10: parallel-query models `PParNPcc`, `PParRPcc`, `PParNPdt`, `PParRPdt` and
  single-oracle-query models `POneNPqCc`, `POneRPqCc`, `POneNPqDt`, `POneRPqDt`, with semantic
  evaluation, cost, and infimum API lemmas.
* Definitions 15–18: general and `q`-alternating rectangle/conjunction decision lists (`RectDL`,
  `ConjDL`, `AltRectDL`, `AltConjDL`).
* Total and partial communication and query complexity classes (`NP_cc_total`, `coNP_cc_total`,
  `RP_cc_total`, `coRP_cc_total`, `PPar_NP_cc_total`, `PPar_RP_cc_total`, and their `*_partial`
  and `DL*` counterparts).
-/

public section

namespace Papers.lipics_icalp_2020_92

open Cslib Cslib.Communication Cslib.Logic.PL Cslib.Probability

/-! ### Definitions 9 & 10: Parallel-query and single-`C(q)`-query models (§2.2) -/

/-- Leaf output of a `P_‖^{NP[q]cc}` protocol: a truth table `out` and `q` `NP^cc` queries. -/
structure PParNPccLeaf (q : ℕ) (X Y : Type*) where
  /-- Post-processing Boolean function on the `q` oracle answers. -/
  out : (Fin q → Bool) → Bool
  /-- The `q` nonadaptive `NP^cc` protocols queried at this leaf. -/
  queries : NPqCc q X Y

/-- Definition 9 (`C = NP`): a `P_‖^{NP[q]cc}` protocol. -/
abbrev PParNPcc (q : ℕ) (X Y : Type*) : Type _ :=
  Protocol X Y (PParNPccLeaf q X Y)

/-- Evaluation of a `P_‖^{NP[q]cc}` protocol. -/
@[expose]
noncomputable def PParNPcc.eval {q : ℕ} {X Y : Type*} (P : PParNPcc q X Y) (x : X) (y : Y) : Bool :=
  let leaf := Protocol.run P x y
  leaf.out (fun i => NPcc.eval (leaf.queries i) x y)

/-- Formula for `PParNPcc.eval` via the reached leaf. -/
theorem PParNPcc.eval_eq_run {q : ℕ} {X Y : Type*} (P : PParNPcc q X Y) (x : X) (y : Y) :
    PParNPcc.eval P x y =
      (Protocol.run P x y).out (fun i => NPcc.eval ((Protocol.run P x y).queries i) x y) :=
  rfl

/-- Cost of a `P_‖^{NP[q]cc}` protocol: depth of deterministic phase plus supremum over `(x, y)`
of the sum of query costs at the reached leaf. -/
@[expose] noncomputable def PParNPcc.cost {q : ℕ} {X Y : Type*} (P : PParNPcc q X Y) : ℕ∞ :=
  (P.depth : ℕ∞) + ⨆ x : X, ⨆ y : Y, (NPqCc.cost (Protocol.run P x y).queries : ℕ∞)

/-- Formula for `PParNPcc.cost` as deterministic depth plus supremum leaf query cost. -/
theorem PParNPcc.cost_eq_add_iSup {q : ℕ} {X Y : Type*} (P : PParNPcc q X Y) :
    PParNPcc.cost P =
      (P.depth : ℕ∞) + ⨆ x : X, ⨆ y : Y, (NPqCc.cost (Protocol.run P x y).queries : ℕ∞) :=
  rfl

/-- `P` computes `F` as a `P_‖^{NP[q]cc}` protocol. -/
@[expose]
def PParNPcc.Computes {q : ℕ} {X Y : Type*} (P : PParNPcc q X Y) (F : PartialCommFun X Y) : Prop :=
  ∀ x y b, F x y = some b → PParNPcc.eval P x y = b

/-- The `P_‖^{NP[q]cc}` communication complexity of `F`. -/
@[expose]
noncomputable def pParNpCcComplexity (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    ℕ∞ :=
  ⨅ P : {P : PParNPcc q X Y // PParNPcc.Computes P F}, PParNPcc.cost P.1

theorem pParNpCcComplexity_le_of_computes {q : ℕ} {X Y : Type*} {P : PParNPcc q X Y}
    {F : PartialCommFun X Y} (h : PParNPcc.Computes P F) :
    pParNpCcComplexity q F ≤ PParNPcc.cost P :=
  iInf_le_of_le ⟨P, h⟩ le_rfl

theorem pParNpCcComplexity_le_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {k : ℕ} :
    pParNpCcComplexity q F ≤ k ↔
      ∃ P : PParNPcc q X Y, PParNPcc.Computes P F ∧ PParNPcc.cost P ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_pParNpCcComplexity_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {c : ℕ∞} :
    c ≤ pParNpCcComplexity q F ↔
      ∀ P : PParNPcc q X Y, PParNPcc.Computes P F → c ≤ PParNPcc.cost P :=
  ENat.le_iInf_subtype_iff

theorem le_natCast_mul_pParNpCcComplexity {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ P : PParNPcc q X Y, PParNPcc.Computes P F → a ≤ (c : ℕ∞) * PParNPcc.cost P) :
    a ≤ (c : ℕ∞) * pParNpCcComplexity q F :=
  le_natCast_mul_iInf_subtype hc h

/-- Leaf output of a `P_‖^{RP[q]cc}` protocol: `out` and `q` `RP^cc` queries. -/
structure PParRPccLeaf (q : ℕ) (X Y : Type*) where
  /-- Post-processing Boolean function on the `q` oracle answers. -/
  out : (Fin q → Bool) → Bool
  /-- The `q` nonadaptive `RP^cc` protocols queried at this leaf. -/
  queries : RPqCc q X Y

/-- Definition 9 (`C = RP`): a `P_‖^{RP[q]cc}` protocol. -/
abbrev PParRPcc (q : ℕ) (X Y : Type*) : Type _ :=
  Protocol X Y (PParRPccLeaf q X Y)

/-- Cost of a `P_‖^{RP[q]cc}` protocol. -/
@[expose] noncomputable def PParRPcc.cost {q : ℕ} {X Y : Type*} (P : PParRPcc q X Y) : ℕ∞ :=
  (P.depth : ℕ∞) + ⨆ x : X, ⨆ y : Y, RPqCc.cost (Protocol.run P x y).queries

/-- Formula for `PParRPcc.cost` as deterministic depth plus supremum leaf query cost. -/
theorem PParRPcc.cost_eq_add_iSup {q : ℕ} {X Y : Type*} (P : PParRPcc q X Y) :
    PParRPcc.cost P =
      (P.depth : ℕ∞) + ⨆ x : X, ⨆ y : Y, RPqCc.cost (Protocol.run P x y).queries :=
  rfl

/-- `P` computes `F` as a `P_‖^{RP[q]cc}` protocol. -/
@[expose]
def PParRPcc.Computes {q : ℕ} {X Y : Type*} (P : PParRPcc q X Y) (F : PartialCommFun X Y) : Prop :=
  ∀ x y b, F x y = some b →
    ∃ v : Fin q → Bool,
      (∀ i, RPcc.ValidAt ((Protocol.run P x y).queries i) x y (v i)) ∧
        (Protocol.run P x y).out v = b

/-- The `P_‖^{RP[q]cc}` communication complexity of `F`. -/
@[expose]
noncomputable def pParRpCcComplexity (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    ℕ∞ :=
  ⨅ P : {P : PParRPcc q X Y // PParRPcc.Computes P F}, PParRPcc.cost P.1

theorem pParRpCcComplexity_le_of_computes {q : ℕ} {X Y : Type*} {P : PParRPcc q X Y}
    {F : PartialCommFun X Y} (h : PParRPcc.Computes P F) :
    pParRpCcComplexity q F ≤ PParRPcc.cost P :=
  iInf_le_of_le ⟨P, h⟩ le_rfl

theorem pParRpCcComplexity_le_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {k : ℕ} :
    pParRpCcComplexity q F ≤ k ↔
      ∃ P : PParRPcc q X Y, PParRPcc.Computes P F ∧ PParRPcc.cost P ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_pParRpCcComplexity_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {c : ℕ∞} :
    c ≤ pParRpCcComplexity q F ↔
      ∀ P : PParRPcc q X Y, PParRPcc.Computes P F → c ≤ PParRPcc.cost P :=
  ENat.le_iInf_subtype_iff

theorem le_natCast_mul_pParRpCcComplexity {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ P : PParRPcc q X Y, PParRPcc.Computes P F → a ≤ (c : ℕ∞) * PParRPcc.cost P) :
    a ≤ (c : ℕ∞) * pParRpCcComplexity q F :=
  le_natCast_mul_iInf_subtype hc h

theorem le_pParRpCcComplexity_add {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {a d : ℕ∞}
    (h : ∀ P : PParRPcc q X Y, PParRPcc.Computes P F → a ≤ PParRPcc.cost P + d) :
    a ≤ pParRpCcComplexity q F + d :=
  le_iInf_subtype_add h

/-- Leaf output of a `P_‖^{NP[q]dt}` decision tree. -/
structure PParNPdtLeaf (q : ℕ) (ι : Type*) where
  /-- Post-processing Boolean function on the `q` oracle answers. -/
  out : (Fin q → Bool) → Bool
  /-- The `q` nonadaptive DNF queries at this leaf. -/
  queries : NPqDt q ι

/-- Definition 10 (`C = NP`): a `P_‖^{NP[q]dt}` decision tree. -/
abbrev PParNPdt (q : ℕ) (ι : Type*) : Type _ :=
  DecisionTree ι (PParNPdtLeaf q ι)

/-- Evaluation of a `P_‖^{NP[q]dt}` decision tree. -/
@[expose] def PParNPdt.eval {q : ℕ} {ι : Type*} (T : PParNPdt q ι) (z : ι → Bool) : Bool :=
  let leaf := DecisionTree.eval T z
  leaf.out (fun i => (leaf.queries i).eval z)

/-- Formula for `PParNPdt.eval` via the reached leaf. -/
theorem PParNPdt.eval_eq_eval {q : ℕ} {ι : Type*} (T : PParNPdt q ι) (z : ι → Bool) :
    PParNPdt.eval T z =
      (DecisionTree.eval T z).out (fun i => ((DecisionTree.eval T z).queries i).eval z) :=
  rfl

/-- Cost of a `P_‖^{NP[q]dt}` decision tree. -/
@[expose] noncomputable def PParNPdt.cost {q : ℕ} {ι : Type*} (T : PParNPdt q ι) : ℕ∞ :=
  (T.depth : ℕ∞) + ⨆ z : ι → Bool, (NPqDt.cost (DecisionTree.eval T z).queries : ℕ∞)

/-- Formula for `PParNPdt.cost` as tree depth plus supremum leaf query cost. -/
theorem PParNPdt.cost_eq_add_iSup {q : ℕ} {ι : Type*} (T : PParNPdt q ι) :
    PParNPdt.cost T =
      (T.depth : ℕ∞) + ⨆ z : ι → Bool, (NPqDt.cost (DecisionTree.eval T z).queries : ℕ∞) :=
  rfl

/-- `T` computes `f` as a `P_‖^{NP[q]dt}` decision tree. -/
@[expose]
def PParNPdt.Computes {q : ℕ} {ι : Type*} (T : PParNPdt q ι) (f : PartialQueryFun ι) : Prop :=
  ∀ z b, f z = some b → PParNPdt.eval T z = b

/-- The `P_‖^{NP[q]dt}` query complexity of `f`. -/
@[expose] noncomputable def pParNpDtComplexity (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) : ℕ∞ :=
  ⨅ T : {T : PParNPdt q ι // PParNPdt.Computes T f}, PParNPdt.cost T.1

theorem pParNpDtComplexity_le_of_computes {q : ℕ} {ι : Type*} {T : PParNPdt q ι}
    {f : PartialQueryFun ι} (h : PParNPdt.Computes T f) :
    pParNpDtComplexity q f ≤ PParNPdt.cost T :=
  iInf_le_of_le ⟨T, h⟩ le_rfl

theorem pParNpDtComplexity_le_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {k : ℕ} :
    pParNpDtComplexity q f ≤ k ↔ ∃ T : PParNPdt q ι, PParNPdt.Computes T f ∧ PParNPdt.cost T ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_pParNpDtComplexity_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {c : ℕ∞} :
    c ≤ pParNpDtComplexity q f ↔ ∀ T : PParNPdt q ι, PParNPdt.Computes T f → c ≤ PParNPdt.cost T :=
  ENat.le_iInf_subtype_iff

theorem le_natCast_mul_pParNpDtComplexity {q : ℕ} {ι : Type*} {f : PartialQueryFun ι}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ T : PParNPdt q ι, PParNPdt.Computes T f → a ≤ (c : ℕ∞) * PParNPdt.cost T) :
    a ≤ (c : ℕ∞) * pParNpDtComplexity q f :=
  le_natCast_mul_iInf_subtype hc h

theorem le_natCast_mul_add_pParNpDtComplexity {q : ℕ} {ι : Type*} {f : PartialQueryFun ι}
    {a d : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ T : PParNPdt q ι, PParNPdt.Computes T f → a ≤ (c : ℕ∞) * PParNPdt.cost T + d) :
    a ≤ (c : ℕ∞) * pParNpDtComplexity q f + d :=
  le_natCast_mul_add_iInf_subtype hc h

/-- Leaf output of a `P_‖^{RP[q]dt}` decision tree. -/
structure PParRPdtLeaf (q : ℕ) (ι : Type*) where
  /-- Post-processing Boolean function on the `q` oracle answers. -/
  out : (Fin q → Bool) → Bool
  /-- The `q` nonadaptive `RP^dt` queries at this leaf. -/
  queries : RPqDt q ι

/-- Definition 10 (`C = RP`): a `P_‖^{RP[q]dt}` decision tree. -/
abbrev PParRPdt (q : ℕ) (ι : Type*) : Type _ :=
  DecisionTree ι (PParRPdtLeaf q ι)

/-- Cost of a `P_‖^{RP[q]dt}` decision tree. -/
@[expose] noncomputable def PParRPdt.cost {q : ℕ} {ι : Type*} (T : PParRPdt q ι) : ℕ∞ :=
  (T.depth : ℕ∞) + ⨆ z : ι → Bool, RPqDt.cost (DecisionTree.eval T z).queries

/-- Formula for `PParRPdt.cost` as tree depth plus supremum leaf query cost. -/
theorem PParRPdt.cost_eq_add_iSup {q : ℕ} {ι : Type*} (T : PParRPdt q ι) :
    PParRPdt.cost T =
      (T.depth : ℕ∞) + ⨆ z : ι → Bool, RPqDt.cost (DecisionTree.eval T z).queries :=
  rfl

/-- `T` computes `f` as a `P_‖^{RP[q]dt}` decision tree. -/
@[expose]
def PParRPdt.Computes {q : ℕ} {ι : Type*} (T : PParRPdt q ι) (f : PartialQueryFun ι) : Prop :=
  ∀ z b, f z = some b →
    ∃ v : Fin q → Bool,
      (∀ i, RPdt.ValidAt ((DecisionTree.eval T z).queries i) z (v i)) ∧
        (DecisionTree.eval T z).out v = b

/-- The `P_‖^{RP[q]dt}` query complexity of `f`. -/
@[expose] noncomputable def pParRpDtComplexity (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) : ℕ∞ :=
  ⨅ T : {T : PParRPdt q ι // PParRPdt.Computes T f}, PParRPdt.cost T.1

theorem pParRpDtComplexity_le_of_computes {q : ℕ} {ι : Type*} {T : PParRPdt q ι}
    {f : PartialQueryFun ι} (h : PParRPdt.Computes T f) :
    pParRpDtComplexity q f ≤ PParRPdt.cost T :=
  iInf_le_of_le ⟨T, h⟩ le_rfl

theorem pParRpDtComplexity_le_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {k : ℕ} :
    pParRpDtComplexity q f ≤ k ↔ ∃ T : PParRPdt q ι, PParRPdt.Computes T f ∧ PParRPdt.cost T ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_pParRpDtComplexity_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {c : ℕ∞} :
    c ≤ pParRpDtComplexity q f ↔ ∀ T : PParRPdt q ι, PParRPdt.Computes T f → c ≤ PParRPdt.cost T :=
  ENat.le_iInf_subtype_iff

theorem le_natCast_mul_pParRpDtComplexity {q : ℕ} {ι : Type*} {f : PartialQueryFun ι}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ T : PParRPdt q ι, PParRPdt.Computes T f → a ≤ (c : ℕ∞) * PParRPdt.cost T) :
    a ≤ (c : ℕ∞) * pParRpDtComplexity q f :=
  le_natCast_mul_iInf_subtype hc h

/-! ### Single `C(q)` oracle query models `P^{C(q)[1]}` (Lemma 11) -/

/-- Leaf output of a `P^{NP(q)[1]cc}` protocol: a sign bit `negate` and one `NP(q)^cc` query. -/
structure POneNPqCcLeaf (q : ℕ) (X Y : Type*) where
  /-- Whether to negate the oracle answer (`false` = identity, `true` = negate). -/
  negate : Bool
  /-- The single `NP(q)^cc` oracle protocol at this leaf. -/
  query : NPqCc q X Y

/-- A `P^{NP(q)[1]cc}` protocol (deterministic phase + 1 query to `NP(q)^cc`). -/
abbrev POneNPqCc (q : ℕ) (X Y : Type*) : Type _ :=
  Protocol X Y (POneNPqCcLeaf q X Y)

/-- Evaluation of a `P^{NP(q)[1]cc}` protocol. -/
@[expose]
noncomputable def POneNPqCc.eval {q : ℕ} {X Y : Type*} (P : POneNPqCc q X Y) (x : X) (y : Y) :
    Bool :=
  let leaf := Protocol.run P x y
  xor leaf.negate (NPqCc.eval leaf.query x y)

/-- Formula for `POneNPqCc.eval` via the reached leaf. -/
theorem POneNPqCc.eval_eq_xor {q : ℕ} {X Y : Type*} (P : POneNPqCc q X Y) (x : X) (y : Y) :
    POneNPqCc.eval P x y =
      xor (Protocol.run P x y).negate (NPqCc.eval (Protocol.run P x y).query x y) :=
  rfl

/-- Cost of a `P^{NP(q)[1]cc}` protocol. -/
@[expose] noncomputable def POneNPqCc.cost {q : ℕ} {X Y : Type*} (P : POneNPqCc q X Y) : ℕ∞ :=
  (P.depth : ℕ∞) + ⨆ x : X, ⨆ y : Y, (NPqCc.cost (Protocol.run P x y).query : ℕ∞)

/-- Formula for `POneNPqCc.cost` as deterministic depth plus supremum leaf query cost. -/
theorem POneNPqCc.cost_eq_add_iSup {q : ℕ} {X Y : Type*} (P : POneNPqCc q X Y) :
    POneNPqCc.cost P =
      (P.depth : ℕ∞) + ⨆ x : X, ⨆ y : Y, (NPqCc.cost (Protocol.run P x y).query : ℕ∞) :=
  rfl

/-- `P` computes `F` as a `P^{NP(q)[1]cc}` protocol. -/
@[expose]
def POneNPqCc.Computes {q : ℕ} {X Y : Type*} (P : POneNPqCc q X Y) (F : PartialCommFun X Y) :
    Prop :=
  ∀ x y b, F x y = some b → POneNPqCc.eval P x y = b

/-- The `P^{NP(q)[1]cc}` communication complexity of `F`. -/
@[expose]
noncomputable def pOneNpqCcComplexity (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    ℕ∞ :=
  ⨅ P : {P : POneNPqCc q X Y // POneNPqCc.Computes P F}, POneNPqCc.cost P.1

theorem pOneNpqCcComplexity_le_of_computes {q : ℕ} {X Y : Type*} {P : POneNPqCc q X Y}
    {F : PartialCommFun X Y} (h : POneNPqCc.Computes P F) :
    pOneNpqCcComplexity q F ≤ POneNPqCc.cost P :=
  iInf_le_of_le ⟨P, h⟩ le_rfl

theorem pOneNpqCcComplexity_le_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {k : ℕ} :
    pOneNpqCcComplexity q F ≤ k ↔
      ∃ P : POneNPqCc q X Y, POneNPqCc.Computes P F ∧ POneNPqCc.cost P ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_pOneNpqCcComplexity_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {c : ℕ∞} :
    c ≤ pOneNpqCcComplexity q F ↔
      ∀ P : POneNPqCc q X Y, POneNPqCc.Computes P F → c ≤ POneNPqCc.cost P :=
  ENat.le_iInf_subtype_iff

theorem le_natCast_mul_pOneNpqCcComplexity {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ P : POneNPqCc q X Y, POneNPqCc.Computes P F → a ≤ (c : ℕ∞) * POneNPqCc.cost P) :
    a ≤ (c : ℕ∞) * pOneNpqCcComplexity q F :=
  le_natCast_mul_iInf_subtype hc h

theorem le_natCast_mul_pOneNpqCcComplexity_add {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y}
    {a d : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ P : POneNPqCc q X Y, POneNPqCc.Computes P F → a ≤ (c : ℕ∞) * (POneNPqCc.cost P + d)) :
    a ≤ (c : ℕ∞) * (pOneNpqCcComplexity q F + d) :=
  le_natCast_mul_iInf_subtype_add hc h

/-- Leaf output of a `P^{RP(q)[1]cc}` protocol. -/
structure POneRPqCcLeaf (q : ℕ) (X Y : Type*) where
  /-- Whether to negate the oracle answer. -/
  negate : Bool
  /-- The single `RP(q)^cc` oracle protocol at this leaf. -/
  query : RPqCc q X Y

/-- A `P^{RP(q)[1]cc}` protocol. -/
abbrev POneRPqCc (q : ℕ) (X Y : Type*) : Type _ :=
  Protocol X Y (POneRPqCcLeaf q X Y)

/-- Cost of a `P^{RP(q)[1]cc}` protocol. -/
@[expose] noncomputable def POneRPqCc.cost {q : ℕ} {X Y : Type*} (P : POneRPqCc q X Y) : ℕ∞ :=
  (P.depth : ℕ∞) + ⨆ x : X, ⨆ y : Y, RPqCc.cost (Protocol.run P x y).query

/-- Formula for `POneRPqCc.cost` as deterministic depth plus supremum leaf query cost. -/
theorem POneRPqCc.cost_eq_add_iSup {q : ℕ} {X Y : Type*} (P : POneRPqCc q X Y) :
    POneRPqCc.cost P =
      (P.depth : ℕ∞) + ⨆ x : X, ⨆ y : Y, RPqCc.cost (Protocol.run P x y).query :=
  rfl

/-- `P` computes `F` as a `P^{RP(q)[1]cc}` protocol. -/
@[expose]
def POneRPqCc.Computes {q : ℕ} {X Y : Type*} (P : POneRPqCc q X Y) (F : PartialCommFun X Y) :
    Prop :=
  ∀ x y b, F x y = some b →
    ∃ v : Fin q → Bool,
      (∀ i, RPcc.ValidAt ((Protocol.run P x y).query i) x y (v i)) ∧
        xor (Protocol.run P x y).negate (delta q v) = b

/-- The `P^{RP(q)[1]cc}` communication complexity of `F`. -/
@[expose]
noncomputable def pOneRpqCcComplexity (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    ℕ∞ :=
  ⨅ P : {P : POneRPqCc q X Y // POneRPqCc.Computes P F}, POneRPqCc.cost P.1

theorem pOneRpqCcComplexity_le_of_computes {q : ℕ} {X Y : Type*} {P : POneRPqCc q X Y}
    {F : PartialCommFun X Y} (h : POneRPqCc.Computes P F) :
    pOneRpqCcComplexity q F ≤ POneRPqCc.cost P :=
  iInf_le_of_le ⟨P, h⟩ le_rfl

theorem pOneRpqCcComplexity_le_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {k : ℕ} :
    pOneRpqCcComplexity q F ≤ k ↔
      ∃ P : POneRPqCc q X Y, POneRPqCc.Computes P F ∧ POneRPqCc.cost P ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_pOneRpqCcComplexity_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {c : ℕ∞} :
    c ≤ pOneRpqCcComplexity q F ↔
      ∀ P : POneRPqCc q X Y, POneRPqCc.Computes P F → c ≤ POneRPqCc.cost P :=
  ENat.le_iInf_subtype_iff

theorem le_natCast_mul_pOneRpqCcComplexity {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ P : POneRPqCc q X Y, POneRPqCc.Computes P F → a ≤ (c : ℕ∞) * POneRPqCc.cost P) :
    a ≤ (c : ℕ∞) * pOneRpqCcComplexity q F :=
  le_natCast_mul_iInf_subtype hc h

/-- Leaf output of a `P^{NP(q)[1]dt}` decision tree. -/
structure POneNPqDtLeaf (q : ℕ) (ι : Type*) where
  /-- Whether to negate the oracle answer. -/
  negate : Bool
  /-- The single `NP(q)^dt` oracle query at this leaf. -/
  query : NPqDt q ι

/-- A `P^{NP(q)[1]dt}` decision tree. -/
abbrev POneNPqDt (q : ℕ) (ι : Type*) : Type _ :=
  DecisionTree ι (POneNPqDtLeaf q ι)

/-- Evaluation of a `P^{NP(q)[1]dt}` decision tree. -/
@[expose] def POneNPqDt.eval {q : ℕ} {ι : Type*} (T : POneNPqDt q ι) (z : ι → Bool) : Bool :=
  let leaf := DecisionTree.eval T z
  xor leaf.negate (NPqDt.eval leaf.query z)

/-- Formula for `POneNPqDt.eval` via the reached leaf. -/
theorem POneNPqDt.eval_eq_xor {q : ℕ} {ι : Type*} (T : POneNPqDt q ι) (z : ι → Bool) :
    POneNPqDt.eval T z =
      xor (DecisionTree.eval T z).negate (NPqDt.eval (DecisionTree.eval T z).query z) :=
  rfl

/-- Cost of a `P^{NP(q)[1]dt}` decision tree. -/
@[expose] noncomputable def POneNPqDt.cost {q : ℕ} {ι : Type*} (T : POneNPqDt q ι) : ℕ∞ :=
  (T.depth : ℕ∞) + ⨆ z : ι → Bool, (NPqDt.cost (DecisionTree.eval T z).query : ℕ∞)

/-- Formula for `POneNPqDt.cost` as tree depth plus supremum leaf query cost. -/
theorem POneNPqDt.cost_eq_add_iSup {q : ℕ} {ι : Type*} (T : POneNPqDt q ι) :
    POneNPqDt.cost T =
      (T.depth : ℕ∞) + ⨆ z : ι → Bool, (NPqDt.cost (DecisionTree.eval T z).query : ℕ∞) :=
  rfl

/-- `T` computes `f` as a `P^{NP(q)[1]dt}` decision tree. -/
@[expose]
def POneNPqDt.Computes {q : ℕ} {ι : Type*} (T : POneNPqDt q ι) (f : PartialQueryFun ι) : Prop :=
  ∀ z b, f z = some b → POneNPqDt.eval T z = b

/-- The `P^{NP(q)[1]dt}` query complexity of `f`. -/
@[expose] noncomputable def pOneNpqDtComplexity (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) : ℕ∞ :=
  ⨅ T : {T : POneNPqDt q ι // POneNPqDt.Computes T f}, POneNPqDt.cost T.1

theorem pOneNpqDtComplexity_le_of_computes {q : ℕ} {ι : Type*} {T : POneNPqDt q ι}
    {f : PartialQueryFun ι} (h : POneNPqDt.Computes T f) :
    pOneNpqDtComplexity q f ≤ POneNPqDt.cost T :=
  iInf_le_of_le ⟨T, h⟩ le_rfl

theorem pOneNpqDtComplexity_le_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {k : ℕ} :
    pOneNpqDtComplexity q f ≤ k ↔
      ∃ T : POneNPqDt q ι, POneNPqDt.Computes T f ∧ POneNPqDt.cost T ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_pOneNpqDtComplexity_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {c : ℕ∞} :
    c ≤ pOneNpqDtComplexity q f ↔
      ∀ T : POneNPqDt q ι, POneNPqDt.Computes T f → c ≤ POneNPqDt.cost T :=
  ENat.le_iInf_subtype_iff

theorem le_natCast_mul_pOneNpqDtComplexity {q : ℕ} {ι : Type*} {f : PartialQueryFun ι}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ T : POneNPqDt q ι, POneNPqDt.Computes T f → a ≤ (c : ℕ∞) * POneNPqDt.cost T) :
    a ≤ (c : ℕ∞) * pOneNpqDtComplexity q f :=
  le_natCast_mul_iInf_subtype hc h

/-- Leaf output of a `P^{RP(q)[1]dt}` decision tree. -/
structure POneRPqDtLeaf (q : ℕ) (ι : Type*) where
  /-- Whether to negate the oracle answer. -/
  negate : Bool
  /-- The single `RP(q)^dt` oracle query at this leaf. -/
  query : RPqDt q ι

/-- A `P^{RP(q)[1]dt}` decision tree. -/
abbrev POneRPqDt (q : ℕ) (ι : Type*) : Type _ :=
  DecisionTree ι (POneRPqDtLeaf q ι)

/-- Cost of a `P^{RP(q)[1]dt}` decision tree. -/
@[expose] noncomputable def POneRPqDt.cost {q : ℕ} {ι : Type*} (T : POneRPqDt q ι) : ℕ∞ :=
  (T.depth : ℕ∞) + ⨆ z : ι → Bool, RPqDt.cost (DecisionTree.eval T z).query

/-- Formula for `POneRPqDt.cost` as tree depth plus supremum leaf query cost. -/
theorem POneRPqDt.cost_eq_add_iSup {q : ℕ} {ι : Type*} (T : POneRPqDt q ι) :
    POneRPqDt.cost T =
      (T.depth : ℕ∞) + ⨆ z : ι → Bool, RPqDt.cost (DecisionTree.eval T z).query :=
  rfl

/-- `T` computes `f` as a `P^{RP(q)[1]dt}` decision tree. -/
@[expose]
def POneRPqDt.Computes {q : ℕ} {ι : Type*} (T : POneRPqDt q ι) (f : PartialQueryFun ι) : Prop :=
  ∀ z b, f z = some b →
    ∃ v : Fin q → Bool,
      (∀ i, RPdt.ValidAt ((DecisionTree.eval T z).query i) z (v i)) ∧
        xor (DecisionTree.eval T z).negate (delta q v) = b

/-- The `P^{RP(q)[1]dt}` query complexity of `f`. -/
@[expose] noncomputable def pOneRpqDtComplexity (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) : ℕ∞ :=
  ⨅ T : {T : POneRPqDt q ι // POneRPqDt.Computes T f}, POneRPqDt.cost T.1

theorem pOneRpqDtComplexity_le_of_computes {q : ℕ} {ι : Type*} {T : POneRPqDt q ι}
    {f : PartialQueryFun ι} (h : POneRPqDt.Computes T f) :
    pOneRpqDtComplexity q f ≤ POneRPqDt.cost T :=
  iInf_le_of_le ⟨T, h⟩ le_rfl

theorem pOneRpqDtComplexity_le_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {k : ℕ} :
    pOneRpqDtComplexity q f ≤ k ↔
      ∃ T : POneRPqDt q ι, POneRPqDt.Computes T f ∧ POneRPqDt.cost T ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_pOneRpqDtComplexity_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {c : ℕ∞} :
    c ≤ pOneRpqDtComplexity q f ↔
      ∀ T : POneRPqDt q ι, POneRPqDt.Computes T f → c ≤ POneRPqDt.cost T :=
  ENat.le_iInf_subtype_iff

/-! ### Definitions 15–18: Decision lists and `q`-alternating decision lists (§5.1) -/

/-- Definition 15: a rectangle decision list is an ordered list of `(rectangle, label)` pairs
whose final rectangle contains all inputs (represented by `entries` followed by the final
catch-all label `defaultLabel`). -/
structure RectDL (X Y : Type*) where
  /-- Prefix entries before the final catch-all rectangle. -/
  entries : List ((Set X × Set Y) × Bool)
  /-- Label of the final catch-all rectangle containing all inputs. -/
  defaultLabel : Bool

/-- Evaluate a rectangle decision list by finding the first matching rectangle. -/
@[expose] noncomputable def RectDL.evalAux {X Y : Type*} :
    List ((Set X × Set Y) × Bool) → Bool → X → Y → Bool
  | [], d, _, _ => d
  | (r, l) :: rest, d, x, y =>
    @ite _ (x ∈ r.1 ∧ y ∈ r.2) (Classical.dec _) l (RectDL.evalAux rest d x y)

/-- Output of a rectangle decision list on `(x, y)`. -/
@[expose] noncomputable def RectDL.eval {X Y : Type*} (L : RectDL X Y) (x : X) (y : Y) : Bool :=
  RectDL.evalAux L.entries L.defaultLabel x y

/-- Total length of a rectangle decision list (including the final catch-all entry). -/
@[expose] def RectDL.length {X Y : Type*} (L : RectDL X Y) : ℕ :=
  L.entries.length + 1

/-- Cost `⌈log₂(length)⌉` of a rectangle decision list. -/
@[expose] def RectDL.cost {X Y : Type*} (L : RectDL X Y) : ℕ :=
  Nat.clog 2 L.length

/-- `L` computes `F` on all inputs in the domain of `F`. -/
@[expose] def RectDL.Computes {X Y : Type*} (L : RectDL X Y) (F : PartialCommFun X Y) : Prop :=
  ∀ x y b, F x y = some b → L.eval x y = b

/-- The `DL^cc` communication complexity of `F`. -/
@[expose] noncomputable def dlCcComplexity {X Y : Type*} (F : PartialCommFun X Y) : ℕ∞ :=
  ⨅ L : {L : RectDL X Y // L.Computes F}, (L.1.cost : ℕ∞)

/-- Definition 16: a conjunction decision list is an ordered list of `(conjunction, label)` pairs
followed by a catch-all conjunction with label `defaultLabel`. -/
structure ConjDL (ι : Type*) where
  /-- Prefix entries before the final catch-all conjunction. -/
  entries : List (Term ι × Bool)
  /-- Label of the final catch-all conjunction accepting all inputs. -/
  defaultLabel : Bool

/-- Evaluate a conjunction decision list by finding the first accepting conjunction. -/
@[expose] def ConjDL.evalAux {ι : Type*} : List (Term ι × Bool) → Bool → (ι → Bool) → Bool
  | [], d, _ => d
  | (c, l) :: rest, d, z => if c.eval z then l else ConjDL.evalAux rest d z

/-- Output of a conjunction decision list on `z`. -/
@[expose] def ConjDL.eval {ι : Type*} (L : ConjDL ι) (z : ι → Bool) : Bool :=
  ConjDL.evalAux L.entries L.defaultLabel z

/-- Cost (maximum conjunction width) of a conjunction decision list. -/
@[expose] def ConjDL.cost {ι : Type*} (L : ConjDL ι) : ℕ :=
  dnfWidth (L.entries.map Prod.fst)

/-- `L` computes `f` on all inputs in the domain of `f`. -/
@[expose] def ConjDL.Computes {ι : Type*} (L : ConjDL ι) (f : PartialQueryFun ι) : Prop :=
  ∀ z b, f z = some b → L.eval z = b

/-- The `DL^dt` query complexity of `f`. -/
@[expose] noncomputable def dlDtComplexity {ι : Type*} (f : PartialQueryFun ι) : ℕ∞ :=
  ⨅ L : {L : ConjDL ι // L.Computes f}, (L.1.cost : ℕ∞)

/-- Definition 17: a `q`-alternating rectangle decision list. Its prefix entries carry levels in
`{1, ..., q}` in non-increasing order, followed by the unique level-0 catch-all rectangle. -/
structure AltRectDL (q : ℕ) (X Y : Type*) where
  /-- Prefix entries `(R_i, ℓ_i)` with `1 ≤ ℓ_i ≤ q`. -/
  entries : List ((Set X × Set Y) × Fin (q + 1))
  /-- All prefix entries have positive level (the catch-all is the unique level-0 entry). -/
  pos_level : ∀ e ∈ entries, 0 < (e.2 : ℕ)
  /-- Levels are non-increasing down the list. -/
  antitone_level : entries.Pairwise (fun e₁ e₂ => (e₂.2 : ℕ) ≤ (e₁.2 : ℕ))

/-- Level returned by a `q`-alternating rectangle decision list on `(x, y)`. -/
@[expose] noncomputable def AltRectDL.evalLevelAux {q : ℕ} {X Y : Type*} :
    List ((Set X × Set Y) × Fin (q + 1)) → X → Y → Fin (q + 1)
  | [], _, _ => 0
  | (r, l) :: rest, x, y =>
    @ite _ (x ∈ r.1 ∧ y ∈ r.2) (Classical.dec _) l (AltRectDL.evalLevelAux rest x y)

@[simp] theorem AltRectDL.evalLevelAux_nil {q : ℕ} {X Y : Type*} (x : X) (y : Y) :
    AltRectDL.evalLevelAux ([] : List ((Set X × Set Y) × Fin (q + 1))) x y = 0 :=
  rfl

@[simp] theorem AltRectDL.evalLevelAux_cons {q : ℕ} {X Y : Type*}
    (r : Set X × Set Y) (l : Fin (q + 1)) (rest : List ((Set X × Set Y) × Fin (q + 1)))
    (x : X) (y : Y) :
    AltRectDL.evalLevelAux ((r, l) :: rest) x y =
      @ite _ (x ∈ r.1 ∧ y ∈ r.2) (Classical.dec _) l (AltRectDL.evalLevelAux rest x y) :=
  rfl

/-- Output bit `⊕(ℓ_i)` of a `q`-alternating rectangle decision list on `(x, y)`. -/
@[expose]
noncomputable def AltRectDL.eval {q : ℕ} {X Y : Type*} (L : AltRectDL q X Y) (x : X) (y : Y) :
    Bool :=
  decide (Odd ((AltRectDL.evalLevelAux L.entries x y : Fin (q + 1)) : ℕ))

/-- Formula for `AltRectDL.eval` as parity of the matched level. -/
theorem AltRectDL.eval_eq_decide_odd {q : ℕ} {X Y : Type*} (L : AltRectDL q X Y) (x : X) (y : Y) :
    L.eval x y = decide (Odd ((AltRectDL.evalLevelAux L.entries x y : Fin (q + 1)) : ℕ)) :=
  rfl

/-- Total length of a `q`-alternating rectangle decision list (including the level-0 catch-all). -/
@[expose] def AltRectDL.length {q : ℕ} {X Y : Type*} (L : AltRectDL q X Y) : ℕ :=
  L.entries.length + 1

/-- Formula for `AltRectDL.length` in terms of `L.entries.length`. -/
theorem AltRectDL.length_eq_succ {q : ℕ} {X Y : Type*} (L : AltRectDL q X Y) :
    L.length = L.entries.length + 1 :=
  rfl

/-- Cost `⌈log₂(length)⌉` of a `q`-alternating rectangle decision list. -/
@[expose] def AltRectDL.cost {q : ℕ} {X Y : Type*} (L : AltRectDL q X Y) : ℕ :=
  Nat.clog 2 L.length

theorem AltRectDL.length_le_two_pow_cost {q : ℕ} {X Y : Type*} (L : AltRectDL q X Y) :
    L.length ≤ 2 ^ L.cost :=
  Nat.le_pow_clog (by norm_num) L.length

/-- `L` computes `F` on a subrectangle `A × B` (restricted to `dom(F)`). -/
@[expose]
def AltRectDL.ComputesOn {q : ℕ} {X Y : Type*} (L : AltRectDL q X Y) (F : PartialCommFun X Y)
    (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ b, F x y = some b → L.eval x y = b

/-- `L` computes `F` on all inputs in the domain of `F`. -/
@[expose]
def AltRectDL.Computes {q : ℕ} {X Y : Type*} (L : AltRectDL q X Y) (F : PartialCommFun X Y) :
    Prop :=
  L.ComputesOn F Set.univ Set.univ

/-- The `DL(q)^cc` communication complexity of `F`. -/
@[expose] noncomputable def dlqCcComplexity (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) : ℕ∞ :=
  ⨅ L : {L : AltRectDL q X Y // L.Computes F}, (L.1.cost : ℕ∞)

theorem dlqCcComplexity_le_of_computes {q : ℕ} {X Y : Type*} {L : AltRectDL q X Y}
    {F : PartialCommFun X Y} (h : L.Computes F) : dlqCcComplexity q F ≤ L.cost :=
  iInf_le_of_le ⟨L, h⟩ le_rfl

theorem dlqCcComplexity_le_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {k : ℕ} :
    dlqCcComplexity q F ≤ k ↔ ∃ L : AltRectDL q X Y, L.Computes F ∧ L.cost ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_dlqCcComplexity_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {c : ℕ∞} :
    c ≤ dlqCcComplexity q F ↔ ∀ L : AltRectDL q X Y, L.Computes F → c ≤ L.cost :=
  ENat.le_iInf_subtype_natCast_iff

theorem le_natCast_mul_dlqCcComplexity {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ L : AltRectDL q X Y, L.Computes F → a ≤ (c : ℕ∞) * L.cost) :
    a ≤ (c : ℕ∞) * dlqCcComplexity q F :=
  le_natCast_mul_iInf_subtype hc h

/-- Definition 18: a `q`-alternating conjunction decision list. -/
structure AltConjDL (q : ℕ) (ι : Type*) where
  /-- Prefix entries `(C_i, ℓ_i)` with `1 ≤ ℓ_i ≤ q`. -/
  entries : List (Term ι × Fin (q + 1))
  /-- All prefix entries have positive level. -/
  pos_level : ∀ e ∈ entries, 0 < (e.2 : ℕ)
  /-- Levels are non-increasing down the list. -/
  antitone_level : entries.Pairwise (fun e₁ e₂ => (e₂.2 : ℕ) ≤ (e₁.2 : ℕ))

/-- Level returned by a `q`-alternating conjunction decision list on `z`. -/
@[expose] def AltConjDL.evalLevelAux {q : ℕ} {ι : Type*} :
    List (Term ι × Fin (q + 1)) → (ι → Bool) → Fin (q + 1)
  | [], _ => 0
  | (c, l) :: rest, z => if c.eval z then l else AltConjDL.evalLevelAux rest z

@[simp] theorem AltConjDL.evalLevelAux_nil {q : ℕ} {ι : Type*} (z : ι → Bool) :
    AltConjDL.evalLevelAux ([] : List (Term ι × Fin (q + 1))) z = 0 :=
  rfl

@[simp] theorem AltConjDL.evalLevelAux_cons {q : ℕ} {ι : Type*} (c : Term ι) (l : Fin (q + 1))
    (rest : List (Term ι × Fin (q + 1))) (z : ι → Bool) :
    AltConjDL.evalLevelAux ((c, l) :: rest) z =
      if c.eval z then l else AltConjDL.evalLevelAux rest z :=
  rfl

/-- Output bit `⊕(ℓ_i)` of a `q`-alternating conjunction decision list on `z`. -/
@[expose] def AltConjDL.eval {q : ℕ} {ι : Type*} (L : AltConjDL q ι) (z : ι → Bool) : Bool :=
  decide (Odd ((AltConjDL.evalLevelAux L.entries z : Fin (q + 1)) : ℕ))

/-- Formula for `AltConjDL.eval` as parity of the matched level. -/
theorem AltConjDL.eval_eq_decide_odd {q : ℕ} {ι : Type*} (L : AltConjDL q ι) (z : ι → Bool) :
    L.eval z = decide (Odd ((AltConjDL.evalLevelAux L.entries z : Fin (q + 1)) : ℕ)) :=
  rfl

/-- Cost (maximum conjunction width) of a `q`-alternating conjunction decision list. -/
@[expose] def AltConjDL.cost {q : ℕ} {ι : Type*} (L : AltConjDL q ι) : ℕ :=
  dnfWidth (L.entries.map Prod.fst)

/-- Formula for `AltConjDL.cost` in terms of `dnfWidth`. -/
theorem AltConjDL.cost_eq_dnfWidth {q : ℕ} {ι : Type*} (L : AltConjDL q ι) :
    L.cost = dnfWidth (L.entries.map Prod.fst) :=
  rfl

theorem AltConjDL.cost_le_iff {q : ℕ} {ι : Type*} {L : AltConjDL q ι} {k : ℕ} :
    L.cost ≤ k ↔ ∀ e ∈ L.entries, e.1.length ≤ k := by
  simp [AltConjDL.cost, dnfWidth_le_iff]

/-- `L` computes `f` on all inputs in the domain of `f`. -/
@[expose]
def AltConjDL.Computes {q : ℕ} {ι : Type*} (L : AltConjDL q ι) (f : PartialQueryFun ι) : Prop :=
  ∀ z b, f z = some b → L.eval z = b

/-- The `DL(q)^dt` query complexity of `f`. -/
@[expose] noncomputable def dlqDtComplexity (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) : ℕ∞ :=
  ⨅ L : {L : AltConjDL q ι // L.Computes f}, (L.1.cost : ℕ∞)

theorem dlqDtComplexity_le_of_computes {q : ℕ} {ι : Type*} {L : AltConjDL q ι}
    {f : PartialQueryFun ι} (h : L.Computes f) : dlqDtComplexity q f ≤ L.cost :=
  iInf_le_of_le ⟨L, h⟩ le_rfl

theorem dlqDtComplexity_le_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {k : ℕ} :
    dlqDtComplexity q f ≤ k ↔ ∃ L : AltConjDL q ι, L.Computes f ∧ L.cost ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_dlqDtComplexity_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {c : ℕ∞} :
    c ≤ dlqDtComplexity q f ↔ ∀ L : AltConjDL q ι, L.Computes f → c ≤ L.cost :=
  ENat.le_iInf_subtype_natCast_iff

theorem le_natCast_mul_dlqDtComplexity {q : ℕ} {ι : Type*} {f : PartialQueryFun ι}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ L : AltConjDL q ι, L.Computes f → a ≤ (c : ℕ∞) * L.cost) :
    a ≤ (c : ℕ∞) * dlqDtComplexity q f :=
  le_natCast_mul_iInf_subtype hc h

/-! ### Communication and query complexity classes (total and partial) -/

/-- `NP(q)^cc` for total functions. -/
@[expose] def NP_cc_total (q : ℕ) : Set TotalCommFamily :=
  {F | IsPolyLog fun n => npqCcComplexity q (ofTotalComm (F n))}

/-- `coNP(q)^cc = co(NP(q)^cc)` for total functions. -/
@[expose] def coNP_cc_total (q : ℕ) : Set TotalCommFamily :=
  {F | negTotalFamily F ∈ NP_cc_total q}

/-- `RP(q)^cc` for total functions. -/
@[expose] def RP_cc_total (q : ℕ) : Set TotalCommFamily :=
  {F | IsPolyLog fun n => rpqCcComplexity q (ofTotalComm (F n))}

/-- `coRP(q)^cc = co(RP(q)^cc)` for total functions. -/
@[expose] def coRP_cc_total (q : ℕ) : Set TotalCommFamily :=
  {F | negTotalFamily F ∈ RP_cc_total q}

/-- `P_‖^{NP[q]cc}` for total functions. -/
@[expose] def PPar_NP_cc_total (q : ℕ) : Set TotalCommFamily :=
  {F | IsPolyLog fun n => pParNpCcComplexity q (ofTotalComm (F n))}

/-- `P_‖^{RP[q]cc}` for total functions. -/
@[expose] def PPar_RP_cc_total (q : ℕ) : Set TotalCommFamily :=
  {F | IsPolyLog fun n => pParRpCcComplexity q (ofTotalComm (F n))}

/-- `NP(q)^cc` for partial functions. -/
@[expose] def NP_cc_partial (q : ℕ) : Set PartialCommFamily :=
  {F | IsPolyLog fun n => npqCcComplexity q (F n)}

/-- `coNP(q)^cc = co(NP(q)^cc)` for partial functions. -/
@[expose] def coNP_cc_partial (q : ℕ) : Set PartialCommFamily :=
  {F | negPartialFamily F ∈ NP_cc_partial q}

/-- `RP(q)^cc` for partial functions. -/
@[expose] def RP_cc_partial (q : ℕ) : Set PartialCommFamily :=
  {F | IsPolyLog fun n => rpqCcComplexity q (F n)}

/-- `coRP(q)^cc = co(RP(q)^cc)` for partial functions. -/
@[expose] def coRP_cc_partial (q : ℕ) : Set PartialCommFamily :=
  {F | negPartialFamily F ∈ RP_cc_partial q}

/-- `P_‖^{NP[q]cc}` for partial functions. -/
@[expose] def PPar_NP_cc_partial (q : ℕ) : Set PartialCommFamily :=
  {F | IsPolyLog fun n => pParNpCcComplexity q (F n)}

/-- `P_‖^{RP[q]cc}` for partial functions. -/
@[expose] def PPar_RP_cc_partial (q : ℕ) : Set PartialCommFamily :=
  {F | IsPolyLog fun n => pParRpCcComplexity q (F n)}

/-- `DL(q)^cc` for partial functions. -/
@[expose] def DLq_cc_partial (q : ℕ) : Set PartialCommFamily :=
  {F | IsPolyLog fun n => dlqCcComplexity q (F n)}

/-- `NP(q)^dt` for partial functions. -/
@[expose] def NPq_dt_partial (q : ℕ) : Set PartialQueryFamily :=
  {f | IsPolyLog fun n => npqDtComplexity q (f n)}

/-- `DL(q)^dt` for partial functions. -/
@[expose] def DLq_dt_partial (q : ℕ) : Set PartialQueryFamily :=
  {f | IsPolyLog fun n => dlqDtComplexity q (f n)}

end Papers.lipics_icalp_2020_92
