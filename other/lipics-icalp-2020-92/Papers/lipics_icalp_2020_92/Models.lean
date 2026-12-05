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

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Communication.Lifting.Gadget
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Base Models and Boolean-Hierarchy Definitions

Base query and communication complexity models, Boolean-hierarchy combiners `Δ_q` and `⊕_q`, and
the `NP(q)` / `RP(q)` protocols and decision trees for `lipics-icalp-2020-92` (*Nondeterministic and
Randomized Boolean Hierarchies in Communication Complexity*, Toniann Pitassi, Morgan Shirley, and
Thomas Watson, LIPIcs ICALP 2020, DOI: `10.4230/LIPIcs.ICALP.2020.92`).

Built directly on `Cslib.Communication.Protocol`, `Cslib.Communication.PublicCoin`,
`Cslib.Communication.Lifting.ind`, `Cslib.DecisionTree`, `Cslib.Logic.PL.DNF`, and
`Cslib.Logic.PL.Term`.

## Main definitions

* Partial Boolean functions (`PartialQueryFun`, `PartialCommFun`), complementation, index-gadget
  lifting (`liftPartial`), and polylogarithmic growth (`IsPolyLog`).
* Base nondeterministic and one-sided-error randomized models (`NPdt`/`dnfWidth`, `NPcc`, `RPdt`,
  `RPcc`) and their `ℕ∞`-valued complexity measures.
* Definition 5: the odd-max-bit combiner `delta` (`Δ_q`) and parity combiner `parityVec` (`⊕_q`).
* Definitions 6–7: Boolean-hierarchy models `NPqCc`, `NPqDt`, `RPqCc`, `RPqDt` and their `Δ_q` and
  `⊕_q` complexity measures, together with semantic evaluation, cost, and infimum API lemmas.
-/

public section

namespace Papers.lipics_icalp_2020_92

open Cslib Cslib.Communication Cslib.Logic.PL Cslib.Probability

/-- Helper: lower-bounding a nonzero natural multiple of an `ENat` infimum over a subtype. -/
theorem le_natCast_mul_iInf_subtype {α : Type*} {P : α → Prop} {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    {f : α → ℕ∞} (h : ∀ x, P x → a ≤ (c : ℕ∞) * f x) :
    a ≤ (c : ℕ∞) * ⨅ x : {x // P x}, f x.1 := by
  by_cases hne : Nonempty {x // P x}
  · rw [ENat.mul_iInf]
    exact le_iInf fun ⟨x, hx⟩ => h x hx
  · have htop : (⨅ x : {x // P x}, f x.1) = ⊤ := by simp [iInf, not_nonempty_iff.mp hne]
    rw [htop, ENat.mul_top (by exact_mod_cast hc)]
    exact le_top

/-- Helper: lower-bounding `c * (⨅ x, f x) + d` over a subtype for `c ≠ 0`. -/
theorem le_natCast_mul_add_iInf_subtype {α : Type*} {P : α → Prop} {a d : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    {f : α → ℕ∞} (h : ∀ x, P x → a ≤ (c : ℕ∞) * f x + d) :
    a ≤ (c : ℕ∞) * (⨅ x : {x // P x}, f x.1) + d := by
  by_cases hne : Nonempty {x // P x}
  · rw [ENat.mul_iInf, ENat.iInf_add]
    exact le_iInf fun ⟨x, hx⟩ => h x hx
  · have htop : (⨅ x : {x // P x}, f x.1) = ⊤ := by simp [iInf, not_nonempty_iff.mp hne]
    rw [htop, ENat.mul_top (by exact_mod_cast hc), top_add]
    exact le_top

/-- Helper: lower-bounding `(⨅ x, f x) + d` over a subtype. -/
theorem le_iInf_subtype_add {α : Type*} {P : α → Prop} {a d : ℕ∞} {f : α → ℕ∞}
    (h : ∀ x, P x → a ≤ f x + d) : a ≤ (⨅ x : {x // P x}, f x.1) + d := by
  by_cases hne : Nonempty {x // P x}
  · rw [ENat.iInf_add]
    exact le_iInf fun ⟨x, hx⟩ => h x hx
  · have htop : (⨅ x : {x // P x}, f x.1) = ⊤ := by simp [iInf, not_nonempty_iff.mp hne]
    rw [htop, top_add]
    exact le_top

/-- Helper: lower-bounding `c * ((⨅ x, f x) + d)` over a subtype for `c ≠ 0`. -/
theorem le_natCast_mul_iInf_subtype_add {α : Type*} {P : α → Prop} {a d : ℕ∞} {c : ℕ}
    (hc : c ≠ 0) {f : α → ℕ∞} (h : ∀ x, P x → a ≤ (c : ℕ∞) * (f x + d)) :
    a ≤ (c : ℕ∞) * ((⨅ x : {x // P x}, f x.1) + d) := by
  by_cases hne : Nonempty {x // P x}
  · rw [ENat.iInf_add, ENat.mul_iInf]
    exact le_iInf fun ⟨x, hx⟩ => h x hx
  · have htop : (⨅ x : {x // P x}, f x.1) = ⊤ := by simp [iInf, not_nonempty_iff.mp hne]
    rw [htop, top_add, ENat.mul_top (by exact_mod_cast hc)]
    exact le_top

/-! ### Partial Boolean functions and asymptotic polylog classes -/

/-- A partial Boolean query function on variables indexed by `ι`. -/
abbrev PartialQueryFun (ι : Type*) : Type _ :=
  (ι → Bool) → Option Bool

/-- A partial two-party Boolean function on inputs `X × Y`. -/
abbrev PartialCommFun (X Y : Type*) : Type _ :=
  X → Y → Option Bool

/-- A family of total two-party Boolean functions indexed by input bit-length `n`. -/
abbrev TotalCommFamily : Type :=
  (n : ℕ) → BitString n → BitString n → Bool

/-- A family of partial two-party Boolean functions indexed by input bit-length `n`. -/
abbrev PartialCommFamily : Type :=
  (n : ℕ) → PartialCommFun (BitString n) (BitString n)

/-- A family of partial Boolean query functions indexed by input bit-length `n`. -/
abbrev PartialQueryFamily : Type :=
  (n : ℕ) → PartialQueryFun (Fin n)

/-- Embed a total query function as a partial query function. -/
@[expose] def ofTotalQuery {ι : Type*} (f : (ι → Bool) → Bool) : PartialQueryFun ι :=
  fun z => some (f z)

/-- Embed a total two-party function as a partial two-party function. -/
@[expose] def ofTotalComm {X Y : Type*} (F : X → Y → Bool) : PartialCommFun X Y :=
  fun x y => some (F x y)

/-- Pointwise evaluation of `ofTotalComm`. -/
theorem ofTotalComm_eq_some {X Y : Type*} (F : X → Y → Bool) (x : X) (y : Y) :
    ofTotalComm F x y = some (F x y) :=
  rfl

/-- Negate the outputs of a partial query function while preserving its domain. -/
@[expose] def negPartialQuery {ι : Type*} (f : PartialQueryFun ι) : PartialQueryFun ι :=
  fun z => (f z).map (!·)

/-- Pointwise evaluation of `negPartialQuery`. -/
theorem negPartialQuery_eq_map {ι : Type*} (f : PartialQueryFun ι) (z : ι → Bool) :
    negPartialQuery f z = (f z).map (!·) :=
  rfl

/-- Characterization of defined outputs of `negPartialQuery`. -/
theorem negPartialQuery_eq_some_iff {ι : Type*} (f : PartialQueryFun ι) (z : ι → Bool)
    (b : Bool) : negPartialQuery f z = some b ↔ f z = some (!b) := by
  simp only [negPartialQuery]
  cases h : f z with
  | none => simp
  | some c => cases b <;> cases c <;> simp

/-- Negate the outputs of a partial two-party function while preserving its domain. -/
@[expose] def negPartialComm {X Y : Type*} (F : PartialCommFun X Y) : PartialCommFun X Y :=
  fun x y => (F x y).map (!·)

/-- Pointwise evaluation of `negPartialComm`. -/
theorem negPartialComm_eq_map {X Y : Type*} (F : PartialCommFun X Y) (x : X) (y : Y) :
    negPartialComm F x y = (F x y).map (!·) :=
  rfl

/-- Characterization of defined outputs of `negPartialComm`. -/
theorem negPartialComm_eq_some_iff {X Y : Type*} (F : PartialCommFun X Y) (x : X) (y : Y)
    (b : Bool) : negPartialComm F x y = some b ↔ F x y = some (!b) := by
  simp only [negPartialComm]
  cases h : F x y with
  | none => simp
  | some c => cases b <;> cases c <;> simp

/-- Negate a total two-party function family. -/
@[expose] def negTotalFamily (F : TotalCommFamily) : TotalCommFamily :=
  fun n x y => !F n x y

/-- Pointwise evaluation of `negTotalFamily`. -/
theorem negTotalFamily_eq_not (F : TotalCommFamily) (n : ℕ) (x y : BitString n) :
    negTotalFamily F n x y = !F n x y :=
  rfl

/-- Negate a partial two-party function family. -/
@[expose] def negPartialFamily (F : PartialCommFamily) : PartialCommFamily :=
  fun n => negPartialComm (F n)

/-- Slicewise evaluation of `negPartialFamily`. -/
theorem negPartialFamily_eq_neg (F : PartialCommFamily) (n : ℕ) :
    negPartialFamily F n = negPartialComm (F n) :=
  rfl

/-- Embed a total two-party family as a partial two-party family. -/
@[expose] def ofTotalFamily (F : TotalCommFamily) : PartialCommFamily :=
  fun n => ofTotalComm (F n)

/-- Compose a partial query function `f` on `n` bits with `n` copies of the `m`-pointer index
gadget `Cslib.Communication.Lifting.ind`. -/
@[expose] def liftPartial {n : ℕ} (f : PartialQueryFun (Fin n)) (m : ℕ) :
    PartialCommFun (Fin n → Fin m) (Fin n → Fin m → Bool) :=
  fun x y => f (Lifting.ind x y)

/-- Pointwise evaluation of `liftPartial`. -/
theorem liftPartial_eq_ind {n m : ℕ} (f : PartialQueryFun (Fin n)) (x : Fin n → Fin m)
    (y : Fin n → Fin m → Bool) : liftPartial f m x y = f (Lifting.ind x y) :=
  rfl

@[simp] theorem negPartialQuery_neg {ι : Type*} (f : PartialQueryFun ι) :
    negPartialQuery (negPartialQuery f) = f := by
  funext z
  simp only [negPartialQuery]
  cases f z <;> simp

@[simp] theorem negPartialComm_neg {X Y : Type*} (F : PartialCommFun X Y) :
    negPartialComm (negPartialComm F) = F := by
  funext x y
  simp only [negPartialComm]
  cases F x y <;> simp

@[simp] theorem negPartialComm_ofTotalComm {X Y : Type*} (F : X → Y → Bool) :
    negPartialComm (ofTotalComm F) = ofTotalComm (fun x y => !F x y) :=
  rfl

@[simp] theorem liftPartial_neg {n m : ℕ} (f : PartialQueryFun (Fin n)) :
    liftPartial (negPartialQuery f) m = negPartialComm (liftPartial f m) :=
  rfl

/-- A cost sequence `c : ℕ → ℕ∞` is polylogarithmic in `n`. -/
@[expose] def IsPolyLog (c : ℕ → ℕ∞) : Prop :=
  ∃ C d : ℕ, ∀ n, c n ≤ (C * (Nat.log 2 (n + 2)) ^ d : ℕ)

/-- A pointwise dominated cost sequence is polylogarithmic. -/
theorem IsPolyLog.mono {c c' : ℕ → ℕ∞} (hc : IsPolyLog c) (hle : ∀ n, c' n ≤ c n) :
    IsPolyLog c' := by
  obtain ⟨C, d, h⟩ := hc
  exact ⟨C, d, fun n => (hle n).trans (h n)⟩

/-- Constant finite bounds are polylogarithmic. -/
theorem isPolyLog_const (C : ℕ) : IsPolyLog (fun _ => (C : ℕ∞)) :=
  ⟨C, 0, fun _ => by simp⟩

/-- `O(log n)` bounds are polylogarithmic. -/
theorem isPolyLog_log : IsPolyLog (fun n => (Nat.log 2 (n + 2) : ℕ∞)) :=
  ⟨1, 1, fun _ => by simp⟩

/-- Multiplying a polylogarithmic sequence by a constant preserves `IsPolyLog`. -/
theorem IsPolyLog.const_mul {c : ℕ → ℕ∞} (a : ℕ) (hc : IsPolyLog c) :
    IsPolyLog (fun n => (a : ℕ∞) * c n) := by
  obtain ⟨C, d, h⟩ := hc
  refine ⟨a * C, d, fun n => ?_⟩
  have h1 : (a : ℕ∞) * c n ≤ (a : ℕ∞) * ((C * (Nat.log 2 (n + 2)) ^ d : ℕ) : ℕ∞) :=
    mul_le_mul_right (h n) _
  exact h1.trans_eq (by push_cast; ring)

/-- Adding two polylogarithmic sequences preserves `IsPolyLog`. -/
theorem IsPolyLog.add {c₁ c₂ : ℕ → ℕ∞} (h₁ : IsPolyLog c₁) (h₂ : IsPolyLog c₂) :
    IsPolyLog (fun n => c₁ n + c₂ n) := by
  obtain ⟨C₁, d₁, hc₁⟩ := h₁
  obtain ⟨C₂, d₂, hc₂⟩ := h₂
  refine ⟨C₁ + C₂, max d₁ d₂, fun n => ?_⟩
  have hL : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
  have hd₁ : (Nat.log 2 (n + 2)) ^ d₁ ≤ (Nat.log 2 (n + 2)) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right hL (le_max_left _ _)
  have hd₂ : (Nat.log 2 (n + 2)) ^ d₂ ≤ (Nat.log 2 (n + 2)) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right hL (le_max_right _ _)
  calc c₁ n + c₂ n
      ≤ ((C₁ * (Nat.log 2 (n + 2)) ^ d₁ : ℕ) : ℕ∞) +
          ((C₂ * (Nat.log 2 (n + 2)) ^ d₂ : ℕ) : ℕ∞) := add_le_add (hc₁ n) (hc₂ n)
    _ ≤ ((C₁ * (Nat.log 2 (n + 2)) ^ max d₁ d₂ : ℕ) : ℕ∞) +
          ((C₂ * (Nat.log 2 (n + 2)) ^ max d₁ d₂ : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left _ hd₁) (Nat.mul_le_mul_left _ hd₂)
    _ = (((C₁ + C₂) * (Nat.log 2 (n + 2)) ^ max d₁ d₂ : ℕ) : ℕ∞) := by
        push_cast; ring

/-- Multiplying two polylogarithmic sequences preserves `IsPolyLog`. -/
theorem IsPolyLog.mul {c₁ c₂ : ℕ → ℕ∞} (h₁ : IsPolyLog c₁) (h₂ : IsPolyLog c₂) :
    IsPolyLog (fun n => c₁ n * c₂ n) := by
  obtain ⟨C₁, d₁, hc₁⟩ := h₁
  obtain ⟨C₂, d₂, hc₂⟩ := h₂
  refine ⟨C₁ * C₂, d₁ + d₂, fun n => ?_⟩
  calc c₁ n * c₂ n
      ≤ ((C₁ * (Nat.log 2 (n + 2)) ^ d₁ : ℕ) : ℕ∞) *
          ((C₂ * (Nat.log 2 (n + 2)) ^ d₂ : ℕ) : ℕ∞) := mul_le_mul' (hc₁ n) (hc₂ n)
    _ = (((C₁ * C₂) * (Nat.log 2 (n + 2)) ^ (d₁ + d₂) : ℕ) : ℕ∞) := by
        push_cast [pow_add]; ring

/-! ### Base nondeterministic and one-sided-error randomized models (§2) -/

/-- The width (maximum conjunction length) of a DNF formula, i.e., the cost of an `NP^dt`
decision tree. -/
@[expose] def dnfWidth {ι : Type*} (Φ : DNF ι) : ℕ :=
  Φ.foldl (fun acc t => max acc t.length) 0

private theorem foldl_max_length_eq {ι : Type*} (Φ : DNF ι) (init : ℕ) :
    Φ.foldl (fun acc t => max acc t.length) init =
      max init (Φ.foldl (fun acc t => max acc t.length) 0) := by
  induction Φ generalizing init with
  | nil => simp
  | cons t Φ ih =>
    simp only [List.foldl_cons, Nat.zero_max]
    rw [ih (max init t.length), ih t.length, max_assoc]

@[simp] theorem dnfWidth_nil {ι : Type*} : dnfWidth ([] : DNF ι) = 0 := by
  unfold dnfWidth; rfl

@[simp] theorem dnfWidth_cons {ι : Type*} (t : Term ι) (Φ : DNF ι) :
    dnfWidth (t :: Φ) = max t.length (dnfWidth Φ) := by
  simp only [dnfWidth, List.foldl_cons, Nat.zero_max]
  exact foldl_max_length_eq Φ t.length

theorem dnfWidth_singleton {ι : Type*} (t : Term ι) : dnfWidth [t] = t.length := by
  simp

@[simp] theorem dnfWidth_append {ι : Type*} (Φ Ψ : DNF ι) :
    dnfWidth (Φ ++ Ψ) = max (dnfWidth Φ) (dnfWidth Ψ) := by
  induction Φ with
  | nil => simp
  | cons t Φ ih => simp [ih, max_assoc]

/-- `dnfWidth Φ ≤ k` holds iff every conjunction in `Φ` has at most `k` literals. -/
theorem dnfWidth_le_iff {ι : Type*} {Φ : DNF ι} {k : ℕ} :
    dnfWidth Φ ≤ k ↔ ∀ t ∈ Φ, t.length ≤ k := by
  induction Φ with
  | nil => simp
  | cons t Φ ih =>
    simp only [dnfWidth_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- A DNF formula computes a partial query function `f` when it agrees with `f` on its domain. -/
@[expose] def DNFComputes {ι : Type*} (Φ : DNF ι) (f : PartialQueryFun ι) : Prop :=
  ∀ z b, f z = some b → Φ.eval z = b

/-- The `NP^dt` query complexity of a partial Boolean function `f`. -/
@[expose] noncomputable def npDtComplexity {ι : Type*} (f : PartialQueryFun ι) : ℕ∞ :=
  ⨅ Φ : {Φ : DNF ι // DNFComputes Φ f}, (dnfWidth Φ.1 : ℕ∞)

theorem npDtComplexity_le_of_computes {ι : Type*} {Φ : DNF ι} {f : PartialQueryFun ι}
    (h : DNFComputes Φ f) : npDtComplexity f ≤ dnfWidth Φ :=
  iInf_le_of_le ⟨Φ, h⟩ le_rfl

theorem npDtComplexity_le_iff {ι : Type*} {f : PartialQueryFun ι} {k : ℕ} :
    npDtComplexity f ≤ k ↔ ∃ Φ : DNF ι, DNFComputes Φ f ∧ dnfWidth Φ ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_npDtComplexity_iff {ι : Type*} {f : PartialQueryFun ι} {c : ℕ∞} :
    c ≤ npDtComplexity f ↔ ∀ Φ : DNF ι, DNFComputes Φ f → c ≤ dnfWidth Φ :=
  ENat.le_iInf_subtype_natCast_iff

/-- An `NP^cc` protocol is a finite list of combinatorial rectangles `A × B`. -/
abbrev NPcc (X Y : Type*) : Type _ :=
  List (Set X × Set Y)

/-- A pair `(x, y)` is accepted by an `NP^cc` protocol iff it lies in some rectangle in the list. -/
@[expose] def NPcc.Accepts {X Y : Type*} (R : NPcc X Y) (x : X) (y : Y) : Prop :=
  ∃ r ∈ R, x ∈ r.1 ∧ y ∈ r.2

/-- Membership characterization of `NPcc.Accepts`. -/
theorem NPcc.accepts_iff {X Y : Type*} (R : NPcc X Y) (x : X) (y : Y) :
    NPcc.Accepts R x y ↔ ∃ r ∈ R, x ∈ r.1 ∧ y ∈ r.2 :=
  Iff.rfl

/-- Classical Boolean evaluation of an `NP^cc` protocol. -/
@[expose] noncomputable def NPcc.eval {X Y : Type*} (R : NPcc X Y) (x : X) (y : Y) : Bool :=
  @decide (NPcc.Accepts R x y) (Classical.dec _)

theorem NPcc.eval_eq_true_iff {X Y : Type*} (R : NPcc X Y) (x : X) (y : Y) :
    NPcc.eval R x y = true ↔ NPcc.Accepts R x y := by
  simp [NPcc.eval]

theorem NPcc.eval_eq_false_iff {X Y : Type*} (R : NPcc X Y) (x : X) (y : Y) :
    NPcc.eval R x y = false ↔ ¬NPcc.Accepts R x y := by
  simp [NPcc.eval]

/-- The cost of an `NP^cc` protocol `R` is `⌈log₂(|R| + 1)⌉` (Section 2). -/
@[expose] def NPcc.cost {X Y : Type*} (R : NPcc X Y) : ℕ :=
  Nat.clog 2 (R.length + 1)

/-- Formula for `NPcc.cost` in terms of rectangle count. -/
theorem NPcc.cost_eq_clog {X Y : Type*} (R : NPcc X Y) :
    NPcc.cost R = Nat.clog 2 (R.length + 1) :=
  rfl

@[simp] theorem NPcc.cost_nil {X Y : Type*} : NPcc.cost ([] : NPcc X Y) = 0 := by
  simp [NPcc.cost]

theorem NPcc.length_add_one_le_two_pow_cost {X Y : Type*} (R : NPcc X Y) :
    R.length + 1 ≤ 2 ^ NPcc.cost R :=
  Nat.le_pow_clog (by norm_num) (R.length + 1)

theorem NPcc.cost_le_iff {X Y : Type*} {R : NPcc X Y} {k : ℕ} :
    NPcc.cost R ≤ k ↔ R.length + 1 ≤ 2 ^ k := by
  constructor
  · intro h
    exact (NPcc.length_add_one_le_two_pow_cost R).trans (Nat.pow_le_pow_right (by norm_num) h)
  · intro h
    exact Nat.clog_le_of_le_pow h

/-- An `NP^cc` protocol computes `F` when `NPcc.eval R x y = b` whenever `F x y = some b`. -/
@[expose] def NPcc.Computes {X Y : Type*} (R : NPcc X Y) (F : PartialCommFun X Y) : Prop :=
  ∀ x y b, F x y = some b → NPcc.eval R x y = b

/-- The `NP^cc` communication complexity of a partial two-party function `F`. -/
@[expose] noncomputable def npCcComplexity {X Y : Type*} (F : PartialCommFun X Y) : ℕ∞ :=
  ⨅ R : {R : NPcc X Y // NPcc.Computes R F}, (NPcc.cost R.1 : ℕ∞)

theorem npCcComplexity_le_of_computes {X Y : Type*} {R : NPcc X Y} {F : PartialCommFun X Y}
    (h : NPcc.Computes R F) : npCcComplexity F ≤ NPcc.cost R :=
  iInf_le_of_le ⟨R, h⟩ le_rfl

theorem npCcComplexity_le_iff {X Y : Type*} {F : PartialCommFun X Y} {k : ℕ} :
    npCcComplexity F ≤ k ↔ ∃ R : NPcc X Y, NPcc.Computes R F ∧ NPcc.cost R ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_npCcComplexity_iff {X Y : Type*} {F : PartialCommFun X Y} {c : ℕ∞} :
    c ≤ npCcComplexity F ↔ ∀ R : NPcc X Y, NPcc.Computes R F → c ≤ NPcc.cost R :=
  ENat.le_iInf_subtype_natCast_iff

/-- An `RP^dt` decision tree is a distribution (`PMF`) over deterministic decision trees. -/
abbrev RPdt (ι : Type*) : Type _ :=
  PMF (DecisionTree ι Bool)

/-- The worst-case query cost of an `RP^dt` decision tree over its support. -/
@[expose] noncomputable def RPdt.cost {ι : Type*} (μ : RPdt ι) : ℕ∞ :=
  PMF.maxCost DecisionTree.depth μ

/-- Formula for `RPdt.cost` via `PMF.maxCost`. -/
theorem RPdt.cost_eq_maxCost {ι : Type*} (μ : RPdt ι) :
    RPdt.cost μ = PMF.maxCost DecisionTree.depth μ :=
  rfl

theorem RPdt.cost_le_iff {ι : Type*} {μ : RPdt ι} {k : ℕ∞} :
    RPdt.cost μ ≤ k ↔ ∀ t ∈ μ.support, (t.depth : ℕ∞) ≤ k :=
  PMF.maxCost_le_iff

/-- Acceptance probability of an `RP^dt` decision tree on input `z`. -/
@[expose] noncomputable def RPdt.acceptProb {ι : Type*} (μ : RPdt ι) (z : ι → Bool) : ℝ :=
  (μ.toOuterMeasure {t | t.eval z = true}).toReal

/-- Formula for `RPdt.acceptProb` via `PMF.toOuterMeasure`. -/
theorem RPdt.acceptProb_eq_toReal {ι : Type*} (μ : RPdt ι) (z : ι → Bool) :
    RPdt.acceptProb μ z = (μ.toOuterMeasure {t | t.eval z = true}).toReal :=
  rfl

/-- One-sided-error RP condition at a single input `z` for target bit `b`. -/
@[expose] def RPdt.ValidAt {ι : Type*} (μ : RPdt ι) (z : ι → Bool) (b : Bool) : Prop :=
  match b with
  | false => ∀ t ∈ μ.support, t.eval z = false
  | true => (1 / 2 : ℝ) ≤ RPdt.acceptProb μ z

/-- Characterization of `RPdt.ValidAt` for `false`. -/
theorem RPdt.validAt_false_iff {ι : Type*} (μ : RPdt ι) (z : ι → Bool) :
    RPdt.ValidAt μ z false ↔ ∀ t ∈ μ.support, t.eval z = false :=
  Iff.rfl

/-- Characterization of `RPdt.ValidAt` for `true`. -/
theorem RPdt.validAt_true_iff {ι : Type*} (μ : RPdt ι) (z : ι → Bool) :
    RPdt.ValidAt μ z true ↔ (1 / 2 : ℝ) ≤ RPdt.acceptProb μ z :=
  Iff.rfl

/-- An `RP^dt` decision tree computes a partial query function `f` with one-sided error `≤ 1/2`. -/
@[expose] def RPdt.Computes {ι : Type*} (μ : RPdt ι) (f : PartialQueryFun ι) : Prop :=
  ∀ z b, f z = some b → RPdt.ValidAt μ z b

/-- The `RP^dt` query complexity of a partial Boolean function `f`. -/
@[expose] noncomputable def rpDtComplexity {ι : Type*} (f : PartialQueryFun ι) : ℕ∞ :=
  ⨅ μ : {μ : RPdt ι // RPdt.Computes μ f}, RPdt.cost μ.1

theorem rpDtComplexity_le_of_computes {ι : Type*} {μ : RPdt ι} {f : PartialQueryFun ι}
    (h : RPdt.Computes μ f) : rpDtComplexity f ≤ RPdt.cost μ :=
  iInf_le_of_le ⟨μ, h⟩ le_rfl

theorem rpDtComplexity_le_iff {ι : Type*} {f : PartialQueryFun ι} {k : ℕ} :
    rpDtComplexity f ≤ k ↔ ∃ μ : RPdt ι, RPdt.Computes μ f ∧ RPdt.cost μ ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_rpDtComplexity_iff {ι : Type*} {f : PartialQueryFun ι} {c : ℕ∞} :
    c ≤ rpDtComplexity f ↔ ∀ μ : RPdt ι, RPdt.Computes μ f → c ≤ RPdt.cost μ :=
  ENat.le_iInf_subtype_iff

/-- An `RP^cc` protocol is a public-coin randomized protocol (`Cslib.Communication.PublicCoin`). -/
abbrev RPcc (X Y : Type*) : Type _ :=
  PublicCoin X Y Bool

/-- Acceptance probability of a public-coin protocol `μ` on input `(x, y)`. -/
@[expose] noncomputable def RPcc.acceptProb {X Y : Type*} (μ : RPcc X Y) (x : X) (y : Y) : ℝ :=
  (μ.toOuterMeasure {p | p.run x y = true}).toReal

/-- One-sided-error RP condition at a single input `(x, y)` for target bit `b`. -/
@[expose] def RPcc.ValidAt {X Y : Type*} (μ : RPcc X Y) (x : X) (y : Y) : Bool → Prop
  | false => ∀ p ∈ μ.support, p.run x y = false
  | true => (1 / 2 : ℝ) ≤ RPcc.acceptProb μ x y

/-- Characterization of `RPcc.ValidAt` for `false`. -/
theorem RPcc.validAt_false_iff {X Y : Type*} (μ : RPcc X Y) (x : X) (y : Y) :
    RPcc.ValidAt μ x y false ↔ ∀ p ∈ μ.support, p.run x y = false :=
  Iff.rfl

/-- Characterization of `RPcc.ValidAt` for `true`. -/
theorem RPcc.validAt_true_iff {X Y : Type*} (μ : RPcc X Y) (x : X) (y : Y) :
    RPcc.ValidAt μ x y true ↔ (1 / 2 : ℝ) ≤ RPcc.acceptProb μ x y :=
  Iff.rfl

/-- An `RP^cc` protocol computes a partial two-party function `F` with one-sided error `≤ 1/2`. -/
@[expose] def RPcc.Computes {X Y : Type*} (μ : RPcc X Y) (F : PartialCommFun X Y) : Prop :=
  ∀ x y b, F x y = some b → RPcc.ValidAt μ x y b

/-- The `RP^cc` communication complexity of a partial two-party function `F`. -/
@[expose] noncomputable def rpCcComplexity {X Y : Type*} (F : PartialCommFun X Y) : ℕ∞ :=
  ⨅ μ : {μ : RPcc X Y // RPcc.Computes μ F}, PublicCoin.depth μ.1

theorem rpCcComplexity_le_of_computes {X Y : Type*} {μ : RPcc X Y} {F : PartialCommFun X Y}
    (h : RPcc.Computes μ F) : rpCcComplexity F ≤ PublicCoin.depth μ :=
  iInf_le_of_le ⟨μ, h⟩ le_rfl

theorem rpCcComplexity_le_iff {X Y : Type*} {F : PartialCommFun X Y} {k : ℕ} :
    rpCcComplexity F ≤ k ↔ ∃ μ : RPcc X Y, RPcc.Computes μ F ∧ PublicCoin.depth μ ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_rpCcComplexity_iff {X Y : Type*} {F : PartialCommFun X Y} {c : ℕ∞} :
    c ≤ rpCcComplexity F ↔ ∀ μ : RPcc X Y, RPcc.Computes μ F → c ≤ PublicCoin.depth μ :=
  ENat.le_iInf_subtype_iff

theorem le_natCast_mul_rpCcComplexity {X Y : Type*} {F : PartialCommFun X Y} {a : ℕ∞} {c : ℕ}
    (hc : c ≠ 0) (h : ∀ μ : RPcc X Y, RPcc.Computes μ F → a ≤ (c : ℕ∞) * PublicCoin.depth μ) :
    a ≤ (c : ℕ∞) * rpCcComplexity F :=
  le_natCast_mul_iInf_subtype hc h

theorem le_rpCcComplexity_add {X Y : Type*} {F : PartialCommFun X Y} {a d : ℕ∞}
    (h : ∀ μ : RPcc X Y, RPcc.Computes μ F → a ≤ PublicCoin.depth μ + d) :
    a ≤ rpCcComplexity F + d :=
  le_iInf_subtype_add h

private theorem pmf_toOuterMeasure_eq_zero_of_forall_support {α : Type*} (μ : PMF α)
    {s : Set α} (hs : ∀ a ∈ μ.support, a ∉ s) : μ.toOuterMeasure s = 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
  intro a
  by_cases ha : a ∈ μ.support
  · simp [Set.indicator, hs a ha]
  · have hzero : μ a = 0 := (μ.apply_eq_zero_iff a).mpr ha
    simp [Set.indicator, hzero]

/-- An `RP^dt` decision tree cannot simultaneously be valid for `false` and `true` at `z`. -/
theorem RPdt.validAt_unique {ι : Type*} {μ : RPdt ι} {z : ι → Bool} {b₁ b₂ : Bool}
    (h₁ : RPdt.ValidAt μ z b₁) (h₂ : RPdt.ValidAt μ z b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    have hzero : μ.toOuterMeasure {t | t.eval z = true} = 0 :=
      pmf_toOuterMeasure_eq_zero_of_forall_support μ fun t ht htrue =>
        Bool.false_ne_true ((h₁ t ht).symm.trans htrue)
    have hap : RPdt.acceptProb μ z = 0 := by simp [RPdt.acceptProb, hzero]
    linarith [show (1 / 2 : ℝ) ≤ RPdt.acceptProb μ z from h₂]
  · exfalso
    have hzero : μ.toOuterMeasure {t | t.eval z = true} = 0 :=
      pmf_toOuterMeasure_eq_zero_of_forall_support μ fun t ht htrue =>
        Bool.false_ne_true ((h₂ t ht).symm.trans htrue)
    have hap : RPdt.acceptProb μ z = 0 := by simp [RPdt.acceptProb, hzero]
    linarith [show (1 / 2 : ℝ) ≤ RPdt.acceptProb μ z from h₁]
  · rfl

/-- An `RP^cc` protocol cannot simultaneously be valid for `false` and `true` at `(x, y)`. -/
theorem RPcc.validAt_unique {X Y : Type*} {μ : RPcc X Y} {x : X} {y : Y} {b₁ b₂ : Bool}
    (h₁ : RPcc.ValidAt μ x y b₁) (h₂ : RPcc.ValidAt μ x y b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    have hzero : μ.toOuterMeasure {p | p.run x y = true} = 0 :=
      pmf_toOuterMeasure_eq_zero_of_forall_support μ fun p hp htrue =>
        Bool.false_ne_true ((h₁ p hp).symm.trans htrue)
    have hap : RPcc.acceptProb μ x y = 0 := by simp [RPcc.acceptProb, hzero]
    linarith [show (1 / 2 : ℝ) ≤ RPcc.acceptProb μ x y from h₂]
  · exfalso
    have hzero : μ.toOuterMeasure {p | p.run x y = true} = 0 :=
      pmf_toOuterMeasure_eq_zero_of_forall_support μ fun p hp htrue =>
        Bool.false_ne_true ((h₂ p hp).symm.trans htrue)
    have hap : RPcc.acceptProb μ x y = 0 := by simp [RPcc.acceptProb, hzero]
    linarith [show (1 / 2 : ℝ) ≤ RPcc.acceptProb μ x y from h₁]
  · rfl

/-! ### Definition 5: Decision-list function `Δ_q` and parity function `⊕_q` -/

/-- Definition 5: the odd-max-bit / decision-list Boolean function `Δ_q : {0,1}^q → {0,1}`.
Inductively: `Δ_0 = false`, `Δ_{q+1}(z, b) = Δ_q(z) ∨ b` when `q + 1` is odd, and
`Δ_{q+1}(z, b) = Δ_q(z) ∧ ¬b` when `q + 1` is even. -/
@[expose] def delta : (q : ℕ) → (Fin q → Bool) → Bool
  | 0, _ => false
  | q + 1, z =>
    if Odd (q + 1) then
      delta q (Fin.init z) || z (Fin.last q)
    else
      delta q (Fin.init z) && !z (Fin.last q)

@[simp] theorem delta_zero (z : Fin 0 → Bool) : delta 0 z = false := by
  unfold delta; rfl

@[simp] theorem delta_one (z : Fin 1 → Bool) : delta 1 z = z 0 := by
  simp [delta]

/-- Recursive equation for `delta (q + 1)`. -/
theorem delta_succ_eq {q : ℕ} (z : Fin (q + 1) → Bool) :
    delta (q + 1) z =
      if Odd (q + 1) then
        delta q (Fin.init z) || z (Fin.last q)
      else
        delta q (Fin.init z) && !z (Fin.last q) :=
  rfl

/-- Appending `false` to the input of `Δ_{q+1}` leaves the value equal to `Δ_q`. -/
@[simp] theorem delta_snoc_false {q : ℕ} (z : Fin q → Bool) :
    delta (q + 1) (Fin.snoc z false) = delta q z := by
  rw [delta]
  simp only [Fin.init_snoc, Fin.snoc_last]
  split_ifs <;> simp

/-- Appending `true` to the input of `Δ_{q+1}` forces output `decide (Odd (q + 1))`. -/
@[simp] theorem delta_snoc_true {q : ℕ} (z : Fin q → Bool) :
    delta (q + 1) (Fin.snoc z true) = decide (Odd (q + 1)) := by
  rw [delta]
  simp only [Fin.init_snoc, Fin.snoc_last]
  split_ifs with h <;> simp [h]

/-- Prepending `true` to the input of `Δ_{q+1}` negates `Δ_q`. -/
@[simp] theorem delta_cons_true {q : ℕ} (z : Fin q → Bool) :
    delta (q + 1) (Fin.cons true z) = !delta q z := by
  induction q with
  | zero => simp [delta]
  | succ q ih =>
    have hinit : Fin.init (Fin.cons true z : Fin (q + 2) → Bool) =
        Fin.cons true (Fin.init z) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    have hlast : (Fin.cons true z : Fin (q + 2) → Bool) (Fin.last (q + 1)) = z (Fin.last q) := rfl
    conv_lhs => rw [delta]
    rw [hinit, hlast, ih (Fin.init z)]
    conv_rhs => rw [delta]
    by_cases h : Odd (q + 1)
    · have h2 : ¬Odd (q + 2) := by
        rw [Nat.odd_add_one]
        exact not_not.mpr h
      simp [h, h2, Bool.not_or]
    · have h2 : Odd (q + 2) := by
        rw [Nat.odd_add_one]
        exact h
      simp [h, h2, Bool.not_and]

/-- `Δ_q(z)` equals the parity of the greatest 1-based index `i` with `z_i = 1` (or `0` if none). -/
theorem delta_eq_odd_maxIndex {q : ℕ} (z : Fin q → Bool) :
    delta q z =
      decide (Odd (Finset.sup (Finset.univ.filter fun i : Fin q => z i = true)
        (fun i => (i : ℕ) + 1))) := by
  induction q with
  | zero => simp [delta]
  | succ q ih =>
    have hlast_eq : z = Fin.snoc (Fin.init z) (z (Fin.last q)) := (Fin.snoc_init_self z).symm
    cases hz : z (Fin.last q)
    · have hsub : (Finset.univ.filter fun i : Fin (q + 1) => z i = true) =
          (Finset.univ.filter fun j : Fin q => Fin.init z j = true).map Fin.castSuccEmb := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hz]
        · simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right,
            Finset.mem_filter, Finset.mem_univ, true_and]
          rfl
      rw [hsub, Finset.sup_map]
      have hsup : (Finset.univ.filter fun j : Fin q => Fin.init z j = true).sup
            ((fun i : Fin (q + 1) => (i : ℕ) + 1) ∘ Fin.castSuccEmb) =
          (Finset.univ.filter fun j : Fin q => Fin.init z j = true).sup
            (fun j : Fin q => (j : ℕ) + 1) := rfl
      rw [hsup, ← ih (Fin.init z)]
      conv_lhs => rw [hlast_eq, hz, delta_snoc_false]
    · have hmem : Fin.last q ∈ Finset.univ.filter (fun i : Fin (q + 1) => z i = true) := by
        simp [hz]
      have hsup : (Finset.univ.filter fun i : Fin (q + 1) => z i = true).sup
            (fun i : Fin (q + 1) => (i : ℕ) + 1) = q + 1 := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup_le fun i _ => by omega
        · exact Finset.le_sup (f := fun i : Fin (q + 1) => (i : ℕ) + 1) hmem
      rw [hsup, hlast_eq, hz, delta_snoc_true]

/-- The parity function `⊕_q : {0,1}^q → {0,1}`, outputting `true` iff an odd number of
coordinates are `true`. -/
@[expose] def parityVec (q : ℕ) (z : Fin q → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i : Fin q => z i = true).card)

/-- Explicit cardinality-parity formula for `parityVec`. -/
theorem parityVec_eq_decide_odd (q : ℕ) (z : Fin q → Bool) :
    parityVec q z = decide (Odd (Finset.univ.filter fun i : Fin q => z i = true).card) :=
  rfl

@[simp] theorem parityVec_zero (z : Fin 0 → Bool) : parityVec 0 z = false := by
  simp [parityVec]

theorem parityVec_succ {q : ℕ} (z : Fin (q + 1) → Bool) :
    parityVec (q + 1) z = xor (parityVec q (Fin.init z)) (z (Fin.last q)) := by
  have hsplit : (Finset.univ.filter fun i : Fin (q + 1) => z i = true).card =
      (Finset.univ.filter fun j : Fin q => Fin.init z j = true).card +
        (if z (Fin.last q) = true then 1 else 0) := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    rfl
  simp only [parityVec, hsplit]
  cases hz : z (Fin.last q)
  · simp
  · simp only [ite_true, Bool.xor_true, Nat.odd_add_one]
    by_cases ho : Odd (Finset.univ.filter fun j : Fin q => Fin.init z j = true).card
    · simp [ho]
    · simp [ho]

/-- On monotone-decreasing (prefix-of-ones) Boolean vectors, `Δ_q` agrees with `⊕_q`. -/
theorem delta_eq_parityVec_of_antitone {q : ℕ} {z : Fin q → Bool}
    (hanti : ∀ i j : Fin q, i ≤ j → z j = true → z i = true) :
    delta q z = parityVec q z := by
  rw [delta_eq_odd_maxIndex, parityVec]
  congr 1
  set S := Finset.univ.filter fun i : Fin q => z i = true
  by_cases hS : S.Nonempty
  · have hcard : S.card = S.sup (fun i : Fin q => (i : ℕ) + 1) := by
      obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S (fun i : Fin q => (i : ℕ)) hS
      have hsup_eq : S.sup (fun i : Fin q => (i : ℕ) + 1) = (m : ℕ) + 1 := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup_le fun i hi => Nat.add_le_add_right (hmax i hi) 1
        · exact Finset.le_sup (f := fun i : Fin q => (i : ℕ) + 1) hmS
      have hS_eq : S = Finset.univ.filter fun i : Fin q => (i : ℕ) ≤ (m : ℕ) := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hi => hmax i (by simpa [S] using hi),
          fun hle => hanti i m hle (by simpa [S] using hmS)⟩
      rw [hsup_eq, hS_eq]
      have hbij : (Finset.univ.filter fun i : Fin q => (i : ℕ) ≤ (m : ℕ)).card =
          (Finset.range ((m : ℕ) + 1)).card := by
        refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_range]
          omega
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      simpa using hbij
    rw [hcard]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-! ### Definitions 6 & 7: Boolean-hierarchy protocols and decision trees -/

/-- Definition 6 (`C = NP`): an `NP(q)^cc` protocol is an ordered list of `q` `NP^cc` protocols. -/
abbrev NPqCc (q : ℕ) (X Y : Type*) : Type _ :=
  Fin q → NPcc X Y

/-- Cost of an `NP(q)^cc` protocol: sum of the costs of its `q` components. -/
@[expose] def NPqCc.cost {q : ℕ} {X Y : Type*} (P : NPqCc q X Y) : ℕ :=
  ∑ i : Fin q, NPcc.cost (P i)

/-- Sum formula for `NPqCc.cost`. -/
theorem NPqCc.cost_eq_sum {q : ℕ} {X Y : Type*} (P : NPqCc q X Y) :
    NPqCc.cost P = ∑ i : Fin q, NPcc.cost (P i) :=
  rfl

/-- Evaluation of an `NP(q)^cc` protocol using the official `Δ_q` combiner. -/
@[expose]
noncomputable def NPqCc.eval {q : ℕ} {X Y : Type*} (P : NPqCc q X Y) (x : X) (y : Y) : Bool :=
  delta q (fun i => NPcc.eval (P i) x y)

/-- Formula for `NPqCc.eval` in terms of `delta`. -/
theorem NPqCc.eval_eq_delta {q : ℕ} {X Y : Type*} (P : NPqCc q X Y) (x : X) (y : Y) :
    NPqCc.eval P x y = delta q (fun i => NPcc.eval (P i) x y) :=
  rfl

/-- Evaluation of an `NP(q)^cc` protocol using the alternative parity combiner `⊕_q`. -/
@[expose]
noncomputable def NPqCc.evalParity {q : ℕ} {X Y : Type*} (P : NPqCc q X Y) (x : X) (y : Y) : Bool :=
  parityVec q (fun i => NPcc.eval (P i) x y)

/-- Formula for `NPqCc.evalParity` in terms of `parityVec`. -/
theorem NPqCc.evalParity_eq_parityVec {q : ℕ} {X Y : Type*} (P : NPqCc q X Y) (x : X) (y : Y) :
    NPqCc.evalParity P x y = parityVec q (fun i => NPcc.eval (P i) x y) :=
  rfl

/-- `P` computes `F` under `Δ_q`. -/
@[expose]
def NPqCc.Computes {q : ℕ} {X Y : Type*} (P : NPqCc q X Y) (F : PartialCommFun X Y) : Prop :=
  ∀ x y b, F x y = some b → NPqCc.eval P x y = b

/-- `P` computes `F` under `⊕_q`. -/
@[expose]
def NPqCc.ComputesParity {q : ℕ} {X Y : Type*} (P : NPqCc q X Y) (F : PartialCommFun X Y) : Prop :=
  ∀ x y b, F x y = some b → NPqCc.evalParity P x y = b

/-- The `NP(q)^cc` communication complexity (official `Δ_q` definition). -/
@[expose] noncomputable def npqCcComplexity (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) : ℕ∞ :=
  ⨅ P : {P : NPqCc q X Y // NPqCc.Computes P F}, (NPqCc.cost P.1 : ℕ∞)

/-- The `NP(q)^cc` communication complexity under the parity combiner `⊕_q`. -/
@[expose]
noncomputable def npqCcParityComplexity (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    ℕ∞ :=
  ⨅ P : {P : NPqCc q X Y // NPqCc.ComputesParity P F}, (NPqCc.cost P.1 : ℕ∞)

theorem npqCcComplexity_le_of_computes {q : ℕ} {X Y : Type*} {P : NPqCc q X Y}
    {F : PartialCommFun X Y} (h : NPqCc.Computes P F) : npqCcComplexity q F ≤ NPqCc.cost P :=
  iInf_le_of_le ⟨P, h⟩ le_rfl

theorem npqCcComplexity_le_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {k : ℕ} :
    npqCcComplexity q F ≤ k ↔ ∃ P : NPqCc q X Y, NPqCc.Computes P F ∧ NPqCc.cost P ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_npqCcComplexity_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {c : ℕ∞} :
    c ≤ npqCcComplexity q F ↔ ∀ P : NPqCc q X Y, NPqCc.Computes P F → c ≤ NPqCc.cost P :=
  ENat.le_iInf_subtype_natCast_iff

theorem le_natCast_mul_npqCcComplexity {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {a : ℕ∞}
    {c : ℕ} (hc : c ≠ 0)
    (h : ∀ P : NPqCc q X Y, NPqCc.Computes P F → a ≤ (c : ℕ∞) * NPqCc.cost P) :
    a ≤ (c : ℕ∞) * npqCcComplexity q F :=
  le_natCast_mul_iInf_subtype hc h

theorem npqCcParityComplexity_le_of_computes {q : ℕ} {X Y : Type*} {P : NPqCc q X Y}
    {F : PartialCommFun X Y} (h : NPqCc.ComputesParity P F) :
    npqCcParityComplexity q F ≤ NPqCc.cost P :=
  iInf_le_of_le ⟨P, h⟩ le_rfl

theorem npqCcParityComplexity_le_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {k : ℕ} :
    npqCcParityComplexity q F ≤ k ↔
      ∃ P : NPqCc q X Y, NPqCc.ComputesParity P F ∧ NPqCc.cost P ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_npqCcParityComplexity_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {c : ℕ∞} :
    c ≤ npqCcParityComplexity q F ↔
      ∀ P : NPqCc q X Y, NPqCc.ComputesParity P F → c ≤ NPqCc.cost P :=
  ENat.le_iInf_subtype_natCast_iff

theorem le_natCast_mul_npqCcParityComplexity {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ P : NPqCc q X Y, NPqCc.ComputesParity P F → a ≤ (c : ℕ∞) * NPqCc.cost P) :
    a ≤ (c : ℕ∞) * npqCcParityComplexity q F :=
  le_natCast_mul_iInf_subtype hc h

/-- Definition 7 (`C = NP`): an `NP(q)^dt` decision tree is a list of `q` DNF formulas. -/
abbrev NPqDt (q : ℕ) (ι : Type*) : Type _ :=
  Fin q → DNF ι

/-- Cost of an `NP(q)^dt` decision tree: sum of widths of its `q` DNF components. -/
@[expose] def NPqDt.cost {q : ℕ} {ι : Type*} (T : NPqDt q ι) : ℕ :=
  ∑ i : Fin q, dnfWidth (T i)

/-- Sum formula for `NPqDt.cost`. -/
theorem NPqDt.cost_eq_sum {q : ℕ} {ι : Type*} (T : NPqDt q ι) :
    NPqDt.cost T = ∑ i : Fin q, dnfWidth (T i) :=
  rfl

/-- Evaluation of an `NP(q)^dt` decision tree under `Δ_q`. -/
@[expose] def NPqDt.eval {q : ℕ} {ι : Type*} (T : NPqDt q ι) (z : ι → Bool) : Bool :=
  delta q (fun i => (T i).eval z)

/-- Formula for `NPqDt.eval` in terms of `delta`. -/
theorem NPqDt.eval_eq_delta {q : ℕ} {ι : Type*} (T : NPqDt q ι) (z : ι → Bool) :
    NPqDt.eval T z = delta q (fun i => (T i).eval z) :=
  rfl

/-- Evaluation of an `NP(q)^dt` decision tree under `⊕_q`. -/
@[expose] def NPqDt.evalParity {q : ℕ} {ι : Type*} (T : NPqDt q ι) (z : ι → Bool) : Bool :=
  parityVec q (fun i => (T i).eval z)

/-- Formula for `NPqDt.evalParity` in terms of `parityVec`. -/
theorem NPqDt.evalParity_eq_parityVec {q : ℕ} {ι : Type*} (T : NPqDt q ι) (z : ι → Bool) :
    NPqDt.evalParity T z = parityVec q (fun i => (T i).eval z) :=
  rfl

/-- `T` computes `f` under `Δ_q`. -/
@[expose] def NPqDt.Computes {q : ℕ} {ι : Type*} (T : NPqDt q ι) (f : PartialQueryFun ι) : Prop :=
  ∀ z b, f z = some b → NPqDt.eval T z = b

/-- `T` computes `f` under `⊕_q`. -/
@[expose]
def NPqDt.ComputesParity {q : ℕ} {ι : Type*} (T : NPqDt q ι) (f : PartialQueryFun ι) : Prop :=
  ∀ z b, f z = some b → NPqDt.evalParity T z = b

/-- The `NP(q)^dt` query complexity (official `Δ_q` definition). -/
@[expose] noncomputable def npqDtComplexity (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) : ℕ∞ :=
  ⨅ T : {T : NPqDt q ι // NPqDt.Computes T f}, (NPqDt.cost T.1 : ℕ∞)

/-- The `NP(q)^dt` query complexity under the parity combiner `⊕_q`. -/
@[expose]
noncomputable def npqDtParityComplexity (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) :
    ℕ∞ :=
  ⨅ T : {T : NPqDt q ι // NPqDt.ComputesParity T f}, (NPqDt.cost T.1 : ℕ∞)

theorem npqDtComplexity_le_of_computes {q : ℕ} {ι : Type*} {T : NPqDt q ι}
    {f : PartialQueryFun ι} (h : NPqDt.Computes T f) : npqDtComplexity q f ≤ NPqDt.cost T :=
  iInf_le_of_le ⟨T, h⟩ le_rfl

theorem npqDtComplexity_le_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {k : ℕ} :
    npqDtComplexity q f ≤ k ↔ ∃ T : NPqDt q ι, NPqDt.Computes T f ∧ NPqDt.cost T ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_npqDtComplexity_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {c : ℕ∞} :
    c ≤ npqDtComplexity q f ↔ ∀ T : NPqDt q ι, NPqDt.Computes T f → c ≤ NPqDt.cost T :=
  ENat.le_iInf_subtype_natCast_iff

theorem le_natCast_mul_add_npqDtComplexity {q : ℕ} {ι : Type*} {f : PartialQueryFun ι}
    {a d : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ T : NPqDt q ι, NPqDt.Computes T f → a ≤ (c : ℕ∞) * NPqDt.cost T + d) :
    a ≤ (c : ℕ∞) * npqDtComplexity q f + d :=
  le_natCast_mul_add_iInf_subtype hc h

theorem le_natCast_mul_npqDtComplexity {q : ℕ} {ι : Type*} {f : PartialQueryFun ι}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ T : NPqDt q ι, NPqDt.Computes T f → a ≤ (c : ℕ∞) * NPqDt.cost T) :
    a ≤ (c : ℕ∞) * npqDtComplexity q f :=
  le_natCast_mul_iInf_subtype hc h

theorem npqDtParityComplexity_le_of_computes {q : ℕ} {ι : Type*} {T : NPqDt q ι}
    {f : PartialQueryFun ι} (h : NPqDt.ComputesParity T f) :
    npqDtParityComplexity q f ≤ NPqDt.cost T :=
  iInf_le_of_le ⟨T, h⟩ le_rfl

theorem npqDtParityComplexity_le_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {k : ℕ} :
    npqDtParityComplexity q f ≤ k ↔
      ∃ T : NPqDt q ι, NPqDt.ComputesParity T f ∧ NPqDt.cost T ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_npqDtParityComplexity_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {c : ℕ∞} :
    c ≤ npqDtParityComplexity q f ↔
      ∀ T : NPqDt q ι, NPqDt.ComputesParity T f → c ≤ NPqDt.cost T :=
  ENat.le_iInf_subtype_natCast_iff

theorem le_natCast_mul_npqDtParityComplexity {q : ℕ} {ι : Type*} {f : PartialQueryFun ι}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ T : NPqDt q ι, NPqDt.ComputesParity T f → a ≤ (c : ℕ∞) * NPqDt.cost T) :
    a ≤ (c : ℕ∞) * npqDtParityComplexity q f :=
  le_natCast_mul_iInf_subtype hc h

/-- Definition 6 (`C = RP`): an `RP(q)^cc` protocol is a list of `q` `RP^cc` protocols. -/
abbrev RPqCc (q : ℕ) (X Y : Type*) : Type _ :=
  Fin q → RPcc X Y

/-- Cost of an `RP(q)^cc` protocol: sum of depths of its `q` components. -/
@[expose] noncomputable def RPqCc.cost {q : ℕ} {X Y : Type*} (P : RPqCc q X Y) : ℕ∞ :=
  ∑ i : Fin q, PublicCoin.depth (P i)

/-- Sum formula for `RPqCc.cost`. -/
theorem RPqCc.cost_eq_sum {q : ℕ} {X Y : Type*} (P : RPqCc q X Y) :
    RPqCc.cost P = ∑ i : Fin q, PublicCoin.depth (P i) :=
  rfl

/-- `P` computes `F` under a combiner `comb : (Fin q → Bool) → Bool`: on every `(x, y)` in the
domain of `F`, each component `P i` satisfies the one-sided-error RP condition for a Boolean
value `v i`, and `comb v = b`. -/
@[expose] def RPqCc.ComputesWith {q : ℕ} {X Y : Type*} (comb : (Fin q → Bool) → Bool)
    (P : RPqCc q X Y) (F : PartialCommFun X Y) : Prop :=
  ∀ x y b, F x y = some b → ∃ v : Fin q → Bool, (∀ i, RPcc.ValidAt (P i) x y (v i)) ∧ comb v = b

/-- `P` computes `F` under `Δ_q`. -/
@[expose]
def RPqCc.Computes {q : ℕ} {X Y : Type*} (P : RPqCc q X Y) (F : PartialCommFun X Y) : Prop :=
  RPqCc.ComputesWith (delta q) P F

/-- `P` computes `F` under `⊕_q`. -/
@[expose]
def RPqCc.ComputesParity {q : ℕ} {X Y : Type*} (P : RPqCc q X Y) (F : PartialCommFun X Y) : Prop :=
  RPqCc.ComputesWith (parityVec q) P F

/-- The `RP(q)^cc` communication complexity (official `Δ_q` definition). -/
@[expose] noncomputable def rpqCcComplexity (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) : ℕ∞ :=
  ⨅ P : {P : RPqCc q X Y // RPqCc.Computes P F}, RPqCc.cost P.1

/-- The `RP(q)^cc` communication complexity under the parity combiner `⊕_q`. -/
@[expose]
noncomputable def rpqCcParityComplexity (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    ℕ∞ :=
  ⨅ P : {P : RPqCc q X Y // RPqCc.ComputesParity P F}, RPqCc.cost P.1

theorem rpqCcComplexity_le_of_computes {q : ℕ} {X Y : Type*} {P : RPqCc q X Y}
    {F : PartialCommFun X Y} (h : RPqCc.Computes P F) : rpqCcComplexity q F ≤ RPqCc.cost P :=
  iInf_le_of_le ⟨P, h⟩ le_rfl

theorem rpqCcComplexity_le_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {k : ℕ} :
    rpqCcComplexity q F ≤ k ↔ ∃ P : RPqCc q X Y, RPqCc.Computes P F ∧ RPqCc.cost P ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_rpqCcComplexity_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {c : ℕ∞} :
    c ≤ rpqCcComplexity q F ↔ ∀ P : RPqCc q X Y, RPqCc.Computes P F → c ≤ RPqCc.cost P :=
  ENat.le_iInf_subtype_iff

theorem le_natCast_mul_rpqCcComplexity {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {a : ℕ∞}
    {c : ℕ} (hc : c ≠ 0)
    (h : ∀ P : RPqCc q X Y, RPqCc.Computes P F → a ≤ (c : ℕ∞) * RPqCc.cost P) :
    a ≤ (c : ℕ∞) * rpqCcComplexity q F :=
  le_natCast_mul_iInf_subtype hc h

theorem le_rpqCcComplexity_add {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {a d : ℕ∞}
    (h : ∀ P : RPqCc q X Y, RPqCc.Computes P F → a ≤ RPqCc.cost P + d) :
    a ≤ rpqCcComplexity q F + d :=
  le_iInf_subtype_add h

theorem rpqCcParityComplexity_le_of_computes {q : ℕ} {X Y : Type*} {P : RPqCc q X Y}
    {F : PartialCommFun X Y} (h : RPqCc.ComputesParity P F) :
    rpqCcParityComplexity q F ≤ RPqCc.cost P :=
  iInf_le_of_le ⟨P, h⟩ le_rfl

theorem rpqCcParityComplexity_le_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {k : ℕ} :
    rpqCcParityComplexity q F ≤ k ↔
      ∃ P : RPqCc q X Y, RPqCc.ComputesParity P F ∧ RPqCc.cost P ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_rpqCcParityComplexity_iff {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y} {c : ℕ∞} :
    c ≤ rpqCcParityComplexity q F ↔
      ∀ P : RPqCc q X Y, RPqCc.ComputesParity P F → c ≤ RPqCc.cost P :=
  ENat.le_iInf_subtype_iff

theorem le_natCast_mul_rpqCcParityComplexity {q : ℕ} {X Y : Type*} {F : PartialCommFun X Y}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ P : RPqCc q X Y, RPqCc.ComputesParity P F → a ≤ (c : ℕ∞) * RPqCc.cost P) :
    a ≤ (c : ℕ∞) * rpqCcParityComplexity q F :=
  le_natCast_mul_iInf_subtype hc h

/-- Definition 7 (`C = RP`): an `RP(q)^dt` decision tree is a list of `q` `RP^dt` trees. -/
abbrev RPqDt (q : ℕ) (ι : Type*) : Type _ :=
  Fin q → RPdt ι

/-- Cost of an `RP(q)^dt` decision tree: sum of costs of its `q` components. -/
@[expose] noncomputable def RPqDt.cost {q : ℕ} {ι : Type*} (T : RPqDt q ι) : ℕ∞ :=
  ∑ i : Fin q, RPdt.cost (T i)

/-- Sum formula for `RPqDt.cost`. -/
theorem RPqDt.cost_eq_sum {q : ℕ} {ι : Type*} (T : RPqDt q ι) :
    RPqDt.cost T = ∑ i : Fin q, RPdt.cost (T i) :=
  rfl

/-- `T` computes `f` under a combiner `comb : (Fin q → Bool) → Bool`. -/
@[expose] def RPqDt.ComputesWith {q : ℕ} {ι : Type*} (comb : (Fin q → Bool) → Bool)
    (T : RPqDt q ι) (f : PartialQueryFun ι) : Prop :=
  ∀ z b, f z = some b → ∃ v : Fin q → Bool, (∀ i, RPdt.ValidAt (T i) z (v i)) ∧ comb v = b

/-- `T` computes `f` under `Δ_q`. -/
@[expose] def RPqDt.Computes {q : ℕ} {ι : Type*} (T : RPqDt q ι) (f : PartialQueryFun ι) : Prop :=
  RPqDt.ComputesWith (delta q) T f

/-- `T` computes `f` under `⊕_q`. -/
@[expose]
def RPqDt.ComputesParity {q : ℕ} {ι : Type*} (T : RPqDt q ι) (f : PartialQueryFun ι) : Prop :=
  RPqDt.ComputesWith (parityVec q) T f

/-- The `RP(q)^dt` query complexity (official `Δ_q` definition). -/
@[expose] noncomputable def rpqDtComplexity (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) : ℕ∞ :=
  ⨅ T : {T : RPqDt q ι // RPqDt.Computes T f}, RPqDt.cost T.1

/-- The `RP(q)^dt` query complexity under the parity combiner `⊕_q`. -/
@[expose]
noncomputable def rpqDtParityComplexity (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) :
    ℕ∞ :=
  ⨅ T : {T : RPqDt q ι // RPqDt.ComputesParity T f}, RPqDt.cost T.1

theorem rpqDtComplexity_le_of_computes {q : ℕ} {ι : Type*} {T : RPqDt q ι}
    {f : PartialQueryFun ι} (h : RPqDt.Computes T f) : rpqDtComplexity q f ≤ RPqDt.cost T :=
  iInf_le_of_le ⟨T, h⟩ le_rfl

theorem rpqDtComplexity_le_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {k : ℕ} :
    rpqDtComplexity q f ≤ k ↔ ∃ T : RPqDt q ι, RPqDt.Computes T f ∧ RPqDt.cost T ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_rpqDtComplexity_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {c : ℕ∞} :
    c ≤ rpqDtComplexity q f ↔ ∀ T : RPqDt q ι, RPqDt.Computes T f → c ≤ RPqDt.cost T :=
  ENat.le_iInf_subtype_iff

theorem le_natCast_mul_rpqDtComplexity {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {a : ℕ∞}
    {c : ℕ} (hc : c ≠ 0)
    (h : ∀ T : RPqDt q ι, RPqDt.Computes T f → a ≤ (c : ℕ∞) * RPqDt.cost T) :
    a ≤ (c : ℕ∞) * rpqDtComplexity q f :=
  le_natCast_mul_iInf_subtype hc h

theorem rpqDtParityComplexity_le_of_computes {q : ℕ} {ι : Type*} {T : RPqDt q ι}
    {f : PartialQueryFun ι} (h : RPqDt.ComputesParity T f) :
    rpqDtParityComplexity q f ≤ RPqDt.cost T :=
  iInf_le_of_le ⟨T, h⟩ le_rfl

theorem rpqDtParityComplexity_le_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {k : ℕ} :
    rpqDtParityComplexity q f ≤ k ↔
      ∃ T : RPqDt q ι, RPqDt.ComputesParity T f ∧ RPqDt.cost T ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_rpqDtParityComplexity_iff {q : ℕ} {ι : Type*} {f : PartialQueryFun ι} {c : ℕ∞} :
    c ≤ rpqDtParityComplexity q f ↔
      ∀ T : RPqDt q ι, RPqDt.ComputesParity T f → c ≤ RPqDt.cost T :=
  ENat.le_iInf_subtype_iff

theorem le_natCast_mul_rpqDtParityComplexity {q : ℕ} {ι : Type*} {f : PartialQueryFun ι}
    {a : ℕ∞} {c : ℕ} (hc : c ≠ 0)
    (h : ∀ T : RPqDt q ι, RPqDt.ComputesParity T f → a ≤ (c : ℕ∞) * RPqDt.cost T) :
    a ≤ (c : ℕ∞) * rpqDtParityComplexity q f :=
  le_natCast_mul_iInf_subtype hc h

end Papers.lipics_icalp_2020_92
