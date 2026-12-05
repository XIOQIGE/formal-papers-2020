module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salwa Faour, Fabian Kuhn, "Approximate
   Bipartite Vertex Cover in the CONGEST Model", arXiv:2011.10014,
   https://arxiv.org/abs/2011.10014. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10014.CongestChunk
public import Papers.arxiv_2011_10014.Deg2Rounding
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.MaximalMatchingDetCore
public import Papers.arxiv_2011_10014.Model

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Bipartite Maximal Matching: Single Bit-Level Rounding

Lifts `deg2RoundingProtocol B C q` via `liftSplitProtocol` onto the degree-`≤ 2` virtual split
graph of bit-level `k` (`oneRoundLevelProtocol n c_id`) and proves `oneRoundLevel_spec`:
symmetry, `2 ^ (k + 1) ∣ val`, bounded load `≤ 2 ^ b`, and weighted potential decay
`(q - 1) * Φ ≤ q * Φ'`.

## Main definitions

* `Papers.arxiv_2011_10014.bitLevelMask`, `roundLevelLiftInput`, `roundLevelStepOut`,
  `oneRoundLevelProtocol`: bit-level virtual-split rounding protocol.

## Main results

* `Papers.arxiv_2011_10014.oneRoundLevel_spec`: full specification of one bit-level rounding step.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph

/-! ### Single Bit-Level Rounding via `liftSplitProtocol` + `deg2RoundingProtocol` -/

/-- Active bit-mask at rounding level `k`: active edges whose `k`-th bit of `val` is `1`. -/
@[expose] def bitLevelMask (s : RoundLevelState) (p : ℕ) : Bool :=
  s.base.activeEdge p && decide ((s.val p / 2 ^ s.level) % 2 = 1)

/-- Construct the `SplitLiftInput Deg2RoundInput` for rounding bit-level `s.level`. -/
@[expose] def roundLevelLiftInput (n : ℕ) (s : RoundLevelState) :
    SplitLiftInput Deg2RoundInput :=
  let em := bitLevelMask s
  let L := splitActiveList s.base.deg em
  { edgeMask := em
    copyInput := fun j ↦
      let cp := splitCopyPorts L j
      { uid := s.base.uid * (n + 2) + j
        wt := fun slot ↦ if h : slot < cp.length then s.wt (cp[slot]).val else 0 } }

/-- Update `RoundLevelState` from the virtual matching output `copyOut : ℕ → ℕ → Bool`. -/
@[expose] def roundLevelStepOut (s : RoundLevelState) (copyOut : ℕ → ℕ → Bool) :
    RoundLevelState :=
  let em := bitLevelMask s
  let L := splitActiveList s.base.deg em
  let k := s.level
  { s with
    val := fun p ↦
      if hp : p < s.base.deg then
        if em p then
          let sel : Bool :=
            match splitPortRank L ⟨p, hp⟩ with
            | none => false
            | some idx => copyOut (idx / 2) (idx % 2)
          if sel then s.val p + 2 ^ k else s.val p - 2 ^ k
        else s.val p
      else 0
    level := k + 1 }

/-- One bit-level rounding `CONGEST` protocol of duration `deg2RoundingRounds C q`, where
`C = (n + 2) ^ (c_id + 1)` and `q = 4 * Nat.clog 2 (n + 2)`. -/
@[expose] def oneRoundLevelProtocol (n c_id : ℕ) :=
  let B := diameterApproxBandwidth n c_id
  let C := (n + 2) ^ (c_id + 1)
  let q := 4 * Nat.clog 2 (n + 2)
  portMapOutput (fun p : RoundLevelState × (ℕ → ℕ → Bool) ↦ roundLevelStepOut p.1 p.2)
    (portComapInput (fun s : RoundLevelState ↦ (s, roundLevelLiftInput n s))
      (portCarry (liftSplitProtocol (⟨0, Nat.two_pow_pos B⟩ : Fin (2 ^ B))
        (deg2RoundingProtocol B C q))))

private theorem liftCarry_run_eq {V S : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {B : ℕ} (n : ℕ)
    (P : CongestProtocol B Deg2RoundInput S (ℕ → Bool))
    (x : V → RoundLevelState) (T : ℕ) (u : V) :
    (portMapOutput (fun p : RoundLevelState × (ℕ → ℕ → Bool) ↦ roundLevelStepOut p.1 p.2)
      (portComapInput (fun s : RoundLevelState ↦ (s, roundLevelLiftInput n s))
        (portCarry (liftSplitProtocol (⟨0, Nat.two_pow_pos B⟩ : Fin (2 ^ B)) P)))).run N x T u =
      roundLevelStepOut (x u)
        ((liftSplitProtocol (⟨0, Nat.two_pow_pos B⟩ : Fin (2 ^ B)) P).run N
          (fun v ↦ roundLevelLiftInput n (x v)) T u) := by
  rw [portMapOutput_run, portComapInput_run, portCarry_run]
  rfl

private theorem oneRoundLevel_run_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (n c_id : ℕ) (x : V → RoundLevelState) (T : ℕ) (u : V) :
    (oneRoundLevelProtocol n c_id).run N x T u =
      roundLevelStepOut (x u)
        ((liftSplitProtocol (⟨0, Nat.two_pow_pos (diameterApproxBandwidth n c_id)⟩ :
          Fin (2 ^ diameterApproxBandwidth n c_id))
          (deg2RoundingProtocol (diameterApproxBandwidth n c_id) ((n + 2) ^ (c_id + 1))
            (4 * Nat.clog 2 (n + 2)))).run N
          (fun v ↦ roundLevelLiftInput n (x v)) T u) := by
  unfold oneRoundLevelProtocol
  exact liftCarry_run_eq N n _ x T u

private theorem liftSplit_run_eq_of_input_eq {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {em : V → ℕ → Bool} (hsymm : SymmEdgeMask N em)
    {B : ℕ} {I S O : Type} (msg0 : Fin (2 ^ B)) (P : CongestProtocol B I S O) (T : ℕ)
    (inFull : V → SplitLiftInput I) (copyIn : V → ℕ → I) (xS : SplitNode G em → I)
    (hin : ∀ u, inFull u = { edgeMask := em u, copyInput := copyIn u })
    (hxS : ∀ a : SplitNode G em, copyIn a.1 a.2.val = xS a)
    (a : SplitNode G em) :
    let _ := splitGraphLocallyFinite N hsymm
    (liftSplitProtocol msg0 P).run N inFull T a.1 a.2.val =
      P.run (splitPortNumbering N hsymm) xS T a := by
  let _ := splitGraphLocallyFinite N hsymm
  have h1 : inFull = fun u ↦ { edgeMask := em u, copyInput := copyIn u } := funext hin
  have h2 : (fun b : SplitNode G em ↦ copyIn b.1 b.2.val) = xS := funext hxS
  rw [h1, ← h2]
  exact liftSplitProtocol_run N hsymm msg0 P copyIn T a

private def splitPhysPort {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {em : V → ℕ → Bool} (hsymm : SymmEdgeMask N em)
    (a : SplitNode G em)
    (slot : Fin ((let _ := splitGraphLocallyFinite N hsymm; (splitGraph N em).degree a))) :
    Fin (G.degree a.1) :=
  (splitCopyPorts (splitActiveList (G.degree a.1) (em a.1)) a.2.val)[slot.val]'(
    lt_of_lt_of_eq slot.isLt (splitGraph_degree_eq N hsymm a))

private theorem oneRoundLevel_combine {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {b q k : ℕ} (hk : k < b) (hq_ge2 : 2 ≤ q)
    (x : V → RoundLevelState)
    (hbase_deg : ∀ u, (x u).base.deg = G.degree u)
    (hlvl : ∀ u, (x u).level = k)
    (hval_symm : SymmPortWeight N (fun u ↦ (x u).val))
    (hval_zero : ∀ u (p : Fin (G.degree u)), (x u).base.activeEdge p.val = false →
      (x u).val p.val = 0)
    (hval_div : ∀ u (p : Fin (G.degree u)), 2 ^ k ∣ (x u).val p.val)
    (hload_le : ∀ u, localLoad (G.degree u) (x u).base.activeEdge (x u).val ≤ 2 ^ b)
    (hsymm_em : SymmEdgeMask N (fun u ↦ bitLevelMask (x u)))
    (wtS : SplitNode G (fun u ↦ bitLevelMask (x u)) → ℕ → ℕ)
    (outS : SplitNode G (fun u ↦ bitLevelMask (x u)) → ℕ → Bool)
    (liftedOut : V → ℕ → ℕ → Bool)
    (out : V → RoundLevelState)
    (hphys_rank : ∀ a slot,
      splitPortRank (splitActiveList (G.degree a.1) (bitLevelMask (x a.1)))
        (splitPhysPort N hsymm_em a slot) = some (2 * a.2.val + slot.val))
    (hphys_rev : ∀ a slot,
      let _ := splitGraphLocallyFinite N hsymm_em
      let S := splitGraph N (fun u ↦ bitLevelMask (x u))
      let NS := splitPortNumbering N hsymm_em
      let nb := (NS.port a).symm slot
      let hba : S.Adj nb.1 a := ((SimpleGraph.mem_neighborSet S a nb.1).1 nb.2).symm
      let qp := NS.port nb.1 ⟨a, (SimpleGraph.mem_neighborSet S nb.1 a).2 hba⟩
      nb.1.1 = ((N.port a.1).symm (splitPhysPort N hsymm_em a slot)).1 ∧
      (splitPhysPort N hsymm_em nb.1 qp).val =
        (N.port ((N.port a.1).symm (splitPhysPort N hsymm_em a slot)).1
          ⟨a.1, ((N.port a.1).symm (splitPhysPort N hsymm_em a slot)).2.symm⟩).val)
    (hwtS_eq : ∀ a slot, wtS a slot.val = (x a.1).wt (splitPhysPort N hsymm_em a slot).val)
    (hsum_split_eq :
      let _ := splitGraphLocallyFinite N hsymm_em
      let S := splitGraph N (fun u ↦ bitLevelMask (x u))
      ∀ (fS : (Σ a : SplitNode G (fun u ↦ bitLevelMask (x u)), Fin (S.degree a)) → ℕ)
        (fG : (Σ u : V, Fin (G.degree u)) → ℕ),
        (∀ e, fS e = fG ⟨e.1.1, splitPhysPort N hsymm_em e.1 e.2⟩) →
        (∑ a : SplitNode G (fun u ↦ bitLevelMask (x u)), ∑ slot : Fin (S.degree a), fS ⟨a, slot⟩) =
          ∑ u : V, ∑ p : Fin (G.degree u), if bitLevelMask (x u) p.val then fG ⟨u, p⟩ else 0)
    (houtS_symm :
      let _ := splitGraphLocallyFinite N hsymm_em
      SymmEdgeMask (splitPortNumbering N hsymm_em) outS)
    (houtS_match :
      let _ := splitGraphLocallyFinite N hsymm_em
      let S := splitGraph N (fun u ↦ bitLevelMask (x u))
      ∀ a, (Finset.univ.filter fun p : Fin (S.degree a) ↦ outS a p.val = true).card ≤ 1)
    (houtS_wt :
      let _ := splitGraphLocallyFinite N hsymm_em
      let S := splitGraph N (fun u ↦ bitLevelMask (x u))
      (q - 1) * (∑ a : SplitNode G (fun u ↦ bitLevelMask (x u)),
          ∑ p : Fin (S.degree a), wtS a p.val) ≤
        2 * q * (∑ a : SplitNode G (fun u ↦ bitLevelMask (x u)),
          ∑ p : Fin (S.degree a), if outS a p.val then wtS a p.val else 0))
    (hlifted_eq : ∀ a : SplitNode G (fun u ↦ bitLevelMask (x u)), liftedOut a.1 a.2.val = outS a)
    (hout_eq : ∀ u, out u = roundLevelStepOut (x u) (liftedOut u)) :
    (∀ u, (out u).base = (x u).base ∧ (out u).wt = (x u).wt ∧ (out u).level = k + 1) ∧
    SymmPortWeight N (fun u ↦ (out u).val) ∧
    (∀ u (p : Fin (G.degree u)), (x u).base.activeEdge p.val = false → (out u).val p.val = 0) ∧
    (∀ u (p : Fin (G.degree u)), 2 ^ (k + 1) ∣ (out u).val p.val) ∧
    (∀ u, localLoad (G.degree u) (x u).base.activeEdge (out u).val ≤ 2 ^ b) ∧
    (q - 1) * roundPotential G x ≤ q * roundPotential G out := by
  classical
  let em : V → ℕ → Bool := fun u ↦ bitLevelMask (x u)
  let _ := splitGraphLocallyFinite N hsymm_em
  let S := splitGraph N em
  let NS := splitPortNumbering N hsymm_em
  let physPort := splitPhysPort N hsymm_em
  have hdegS : ∀ a : SplitNode G em, S.degree a ≤ 2 := splitGraph_degree_le_two N hsymm_em
  -- Define physical selection `sel u p` on `em`-active edges.
  let sel (u : V) (p : Fin (G.degree u)) : Bool :=
    match splitPortRank (splitActiveList (G.degree u) (em u)) p with
    | none => false
    | some idx => liftedOut u (idx / 2) (idx % 2)
  have hout_val : ∀ u (p : Fin (G.degree u)), (out u).val p.val =
      if em u p.val then
        if sel u p then (x u).val p.val + 2 ^ k else (x u).val p.val - 2 ^ k
      else (x u).val p.val := by
    intro u p
    rw [hout_eq u]
    dsimp only [roundLevelStepOut]
    rw [hlvl u]
    have hp_lt : p.val < (x u).base.deg := (hbase_deg u).symm ▸ p.isLt
    rw [dite_eq_left hp_lt]
    by_cases hem : em u p.val = true
    · rw [ite_eq_left hem, ite_eq_left hem]
      have hrank_eq : splitPortRank (splitActiveList (x u).base.deg (em u)) ⟨p.val, hp_lt⟩ =
          splitPortRank (splitActiveList (G.degree u) (em u)) p := by
        have hgen : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (q₁ : Fin d₁) (q₂ : Fin d₂),
            q₁.val = q₂.val →
            splitPortRank (splitActiveList d₁ (em u)) q₁ =
              splitPortRank (splitActiveList d₂ (em u)) q₂ := by
          rintro d _ rfl q₁ q₂ hq; exact congrArg _ (Fin.ext hq)
        exact hgen _ _ (hbase_deg u) ⟨p.val, hp_lt⟩ p rfl
      dsimp only [sel]; rw [hrank_eq]
    · rw [ite_eq_right hem, ite_eq_right hem]
  have hsel_eq_outS : ∀ a (slot : Fin (S.degree a)),
      sel a.1 (physPort a slot) = outS a slot.val := by
    intro a slot
    dsimp only [sel]
    rw [hphys_rank a slot]
    dsimp only
    have hs_lt : slot.val < 2 := lt_of_lt_of_le slot.isLt (hdegS a)
    rw [Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt hs_lt, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hs_lt, hlifted_eq a]
  have hsel_symm : ∀ u (p : Fin (G.degree u)), em u p.val = true →
      let w := (N.port u).symm p
      sel u p = sel w.1 (N.port w.1 ⟨u, w.2.symm⟩) := by
    intro u p hem w
    set L := splitActiveList (G.degree u) (em u)
    have hmem : p ∈ L := List.mem_filter.2 ⟨List.mem_finRange p, hem⟩
    set idx := L.idxOf p
    have hidx_lt : idx < L.length := List.idxOf_lt_length_of_mem hmem
    let a : SplitNode G em := ⟨u, ⟨idx / 2, by
      change idx / 2 < (L.length + 1) / 2; omega⟩⟩
    have hdeg_a := splitGraph_degree_eq N hsymm_em a
    have hslot_lt : idx % 2 < S.degree a := by
      rw [hdeg_a]
      simp only [splitCopyPorts_eq, List.length_take, List.length_drop, a]
      change idx % 2 < min 2 (L.length - 2 * (idx / 2))
      omega
    let slot : Fin (S.degree a) := ⟨idx % 2, hslot_lt⟩
    have hp_eq : physPort a slot = p := by
      dsimp only [physPort, splitPhysPort, a, slot]
      have hlt_cp : idx % 2 < (splitCopyPorts L (idx / 2)).length := lt_of_lt_of_eq hslot_lt hdeg_a
      have hget : (splitCopyPorts L (idx / 2))[idx % 2]'hlt_cp =
          L[2 * (idx / 2) + idx % 2]'(by omega) := by simp [splitCopyPorts_eq]
      rw [hget]
      have hdiv : 2 * (idx / 2) + idx % 2 = idx := by omega
      simp_rw [hdiv]
      exact List.getElem_idxOf _
    obtain ⟨hnb1, hnbp⟩ := hphys_rev a slot
    set nb := (NS.port a).symm slot
    have hba : S.Adj nb.1 a := ((SimpleGraph.mem_neighborSet S a nb.1).1 nb.2).symm
    set qp := NS.port nb.1 ⟨a, (SimpleGraph.mem_neighborSet S nb.1 a).2 hba⟩
    have hsel_a : sel u p = outS a slot.val := by rw [← hp_eq]; exact hsel_eq_outS a slot
    have hsel_b : sel w.1 (N.port w.1 ⟨u, w.2.symm⟩) = outS nb.1 qp.val := by
      have hgen : ∀ (p' : Fin (G.degree u)) (_hp' : p' = p) (b : SplitNode G em)
          (_hb1 : b.1 = ((N.port u).symm p').1) (q' : Fin (S.degree b)),
          (physPort b q').val =
            (N.port ((N.port u).symm p').1 ⟨u, ((N.port u).symm p').2.symm⟩).val →
          sel w.1 (N.port w.1 ⟨u, w.2.symm⟩) = outS b q'.val := by
        rintro _ rfl b hb1 q' hqv
        have hgen2 : ∀ (z : V) (hz : z = w.1) (r1 : Fin (G.degree z)),
            r1.val = (N.port w.1 ⟨u, w.2.symm⟩).val →
            sel w.1 (N.port w.1 ⟨u, w.2.symm⟩) = sel z r1 := by
          rintro _ rfl r1 hr1; exact congrArg (sel w.1) (Fin.ext hr1.symm)
        rw [hgen2 b.1 hb1 (physPort b q') hqv]
        exact hsel_eq_outS b q'
      exact hgen (physPort a slot) hp_eq nb.1 hnb1 qp hnbp
    rw [hsel_a, hsel_b]
    by_cases h1 : outS a slot.val = true
    · rw [h1, (houtS_symm a slot h1).symm]
    · have h2 : outS nb.1 qp.val ≠ true :=
        fun ht ↦ h1 ((symmEdgeMask_iff NS houtS_symm a slot).2 ht)
      rw [Bool.eq_false_iff.2 h1, Bool.eq_false_iff.2 h2]
  -- Now verify all 6 postconditions of `oneRoundLevel_spec`!
  refine ⟨fun u ↦ by rw [hout_eq u]; exact ⟨rfl, rfl, by dsimp [roundLevelStepOut]; rw [hlvl u]⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- Symmetry of `out.val`.
    intro u p
    dsimp only
    set w := (N.port u).symm p
    set q := N.port w.1 ⟨u, w.2.symm⟩
    have hvs : (x u).val p.val = (x w.1).val q.val := hval_symm u p
    rw [hout_val u p, hout_val w.1 q]
    by_cases hem : em u p.val = true
    · rw [ite_eq_left hem, ite_eq_left (hsymm_em u p hem), ← hsel_symm u p hem, hvs]
    · have hf : em w.1 q.val ≠ true := fun ht ↦ hem ((symmEdgeMask_iff N hsymm_em u p).2 ht)
      rw [ite_eq_right hem, ite_eq_right hf, hvs]
  · -- `out.val = 0` on inactive ports.
    intro u p hf
    rw [hout_val u p]
    have hemf : em u p.val ≠ true := by simp [em, bitLevelMask, hf]
    rw [ite_eq_right hemf]
    exact hval_zero u p hf
  · -- Divisibility `2 ^ (k + 1) ∣ out.val`.
    intro u p
    rw [hout_val u p]
    obtain ⟨m, hm⟩ := hval_div u p
    have hdiv_eq : (x u).val p.val / 2 ^ k = m := by
      rw [hm, Nat.mul_div_cancel_left m (Nat.two_pow_pos k)]
    by_cases hem : em u p.val = true
    · rw [ite_eq_left hem]
      have hodd : m % 2 = 1 := by
        simp only [em, bitLevelMask, Bool.and_eq_true, decide_eq_true_eq, hlvl u, hdiv_eq] at hem
        exact hem.2
      by_cases hs : sel u p = true
      · rw [ite_eq_left hs, hm]
        refine ⟨(m + 1) / 2, ?_⟩
        rw [Nat.pow_succ]
        calc 2 ^ k * m + 2 ^ k = 2 ^ k * (m + 1) := by ring
          _ = 2 ^ k * (2 * ((m + 1) / 2)) := by congr 1; omega
          _ = 2 ^ k * 2 * ((m + 1) / 2) := by ring
      · rw [ite_eq_right hs, hm]
        refine ⟨m / 2, ?_⟩
        rw [Nat.pow_succ]
        calc 2 ^ k * m - 2 ^ k = 2 ^ k * (m - 1) := by rw [Nat.mul_sub_one]
          _ = 2 ^ k * (2 * (m / 2)) := by congr 1; omega
          _ = 2 ^ k * 2 * (m / 2) := by ring
    · rw [ite_eq_right hem]
      by_cases ha : (x u).base.activeEdge p.val = true
      · have heven : m % 2 = 0 := by
          have : ¬ (m % 2 = 1) := fun h1 ↦ hem (by
            simp [em, bitLevelMask, ha, hlvl u, hdiv_eq, h1])
          omega
        refine ⟨m / 2, ?_⟩
        rw [hm, Nat.pow_succ]
        calc 2 ^ k * m = 2 ^ k * (2 * (m / 2)) := by congr 1; omega
          _ = 2 ^ k * 2 * (m / 2) := by ring
      · have h0 : (x u).val p.val = 0 := hval_zero u p (Bool.eq_false_iff.2 ha)
        rw [h0]; exact dvd_zero _
  · -- Load bound `localLoad (out u).val ≤ 2 ^ b`.
    intro u
    let oddSet : Finset (Fin (G.degree u)) := Finset.univ.filter fun p ↦ em u p.val = true
    let incSet : Finset (Fin (G.degree u)) :=
      Finset.univ.filter fun p ↦ em u p.val = true ∧ sel u p = true
    have hinc_sub : incSet ⊆ oddSet := fun p hp ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2.1⟩
    -- At most `splitCopyCount oddSet.card` edges at `u` are incremented!
    have hodd_card : oddSet.card = (splitActiveList (G.degree u) (em u)).length := by
      dsimp only [oddSet]
      rw [splitActiveList_eq]
      have hnd : ((List.finRange (G.degree u)).filter fun p ↦ em u p.val).Nodup :=
        (List.nodup_finRange _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext p; simp
    have hinc_le : incSet.card ≤ splitCopyCount oddSet.card := by
      rw [hodd_card]
      set L := splitActiveList (G.degree u) (em u)
      rcases Finset.eq_empty_or_nonempty incSet with he | ⟨p0, hp0⟩
      · rw [he, Finset.card_empty]; exact Nat.zero_le _
      · have hL_pos : 0 < splitCopyCount L.length := by
          have : 0 < L.length := List.length_pos_of_mem
            (List.mem_filter.2 ⟨List.mem_finRange p0, (Finset.mem_filter.1 hp0).2.1⟩)
          rw [splitCopyCount_eq]; omega
        let g : Fin (G.degree u) → Fin (splitCopyCount L.length) := fun p ↦
          if h : p ∈ L then ⟨L.idxOf p / 2, by
            have := List.idxOf_lt_length_of_mem h; rw [splitCopyCount_eq]; omega⟩
          else ⟨0, hL_pos⟩
        have hinj : Set.InjOn g (incSet : Set (Fin (G.degree u))) := by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
          have hm1 : p₁ ∈ L := List.mem_filter.2 ⟨List.mem_finRange p₁, hp₁.2.1⟩
          have hm2 : p₂ ∈ L := List.mem_filter.2 ⟨List.mem_finRange p₂, hp₂.2.1⟩
          dsimp only [g] at heq
          rw [dite_eq_left hm1, dite_eq_left hm2] at heq
          have hj_eq : L.idxOf p₁ / 2 = L.idxOf p₂ / 2 := congrArg Fin.val heq
          let j : Fin (splitCopyCount L.length) := ⟨L.idxOf p₁ / 2, by
            have := List.idxOf_lt_length_of_mem hm1; rw [splitCopyCount_eq]; omega⟩
          let a : SplitNode G em := ⟨u, j⟩
          have hdeg_a := splitGraph_degree_eq N hsymm_em a
          have hs1_lt : L.idxOf p₁ % 2 < S.degree a := by
            rw [hdeg_a]; simp only [splitCopyPorts_eq, List.length_take, List.length_drop, a, j]
            change L.idxOf p₁ % 2 < min 2 (L.length - 2 * (L.idxOf p₁ / 2))
            have := List.idxOf_lt_length_of_mem hm1; omega
          have hs2_lt : L.idxOf p₂ % 2 < S.degree a := by
            rw [hdeg_a]; simp only [splitCopyPorts_eq, List.length_take, List.length_drop, a, j]
            change L.idxOf p₂ % 2 < min 2 (L.length - 2 * (L.idxOf p₁ / 2))
            rw [hj_eq]
            have := List.idxOf_lt_length_of_mem hm2; omega
          let s1 : Fin (S.degree a) := ⟨L.idxOf p₁ % 2, hs1_lt⟩
          let s2 : Fin (S.degree a) := ⟨L.idxOf p₂ % 2, hs2_lt⟩
          have hnd : L.Nodup := (List.nodup_finRange _).filter _
          have hr1 : splitPortRank L p₁ = some (L.idxOf p₁) := by
            rw [splitPortRank_eq, List.idxOf?_eq_some_iff]
            have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)
            exact ⟨List.idxOf_lt_length_of_mem hm1, h1, fun i hi hget ↦
              absurd ((List.Nodup.getElem_inj_iff hnd).1 (hget.trans h1.symm)) (Nat.ne_of_lt hi)⟩
          have hr2 : splitPortRank L p₂ = some (L.idxOf p₂) := by
            rw [splitPortRank_eq, List.idxOf?_eq_some_iff]
            have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)
            exact ⟨List.idxOf_lt_length_of_mem hm2, h2, fun i hi hget ↦
              absurd ((List.Nodup.getElem_inj_iff hnd).1 (hget.trans h2.symm)) (Nat.ne_of_lt hi)⟩
          have ho1 : outS a s1.val = true := by
            have hs := hp₁.2.2
            dsimp only [sel] at hs; rw [hr1] at hs
            rw [← hlifted_eq a]; exact hs
          have ho2 : outS a s2.val = true := by
            have hs := hp₂.2.2
            dsimp only [sel] at hs; rw [hr2] at hs
            have : outS a s2.val = liftedOut u (L.idxOf p₂ / 2) (L.idxOf p₂ % 2) := by
              rw [← hlifted_eq a]; dsimp only [a, j, s2]; rw [hj_eq]
            rw [this]; exact hs
          have hs_eq : s1 = s2 := by
            by_contra hne
            have hcard2 :
                1 < (Finset.univ.filter fun s : Fin (S.degree a) ↦ outS a s.val = true).card :=
              Finset.one_lt_card.2 ⟨s1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ho1⟩,
                s2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ho2⟩, hne⟩
            have hle1 :
                (Finset.univ.filter fun s : Fin (S.degree a) ↦ outS a s.val = true).card ≤ 1 :=
              houtS_match a
            omega
          have hmod_eq : L.idxOf p₁ % 2 = L.idxOf p₂ % 2 := congrArg Fin.val hs_eq
          have hidx_eq : L.idxOf p₁ = L.idxOf p₂ := by
            have := Nat.div_add_mod (L.idxOf p₁) 2
            have := Nat.div_add_mod (L.idxOf p₂) 2
            omega
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)
          rw [← h1, ← h2]; simp_rw [hidx_eq]
        calc incSet.card ≤ (Finset.univ : Finset (Fin (splitCopyCount L.length))).card :=
              Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hinj
          _ = splitCopyCount L.length := Fintype.card_fin _
    -- Relate `localLoad (out u)` to `localLoad (x u)` via `oddSet` and `incSet`.
    have hload_rel :
        localLoad (G.degree u) (x u).base.activeEdge (out u).val +
            (oddSet.card - incSet.card) * 2 ^ k =
          localLoad (G.degree u) (x u).base.activeEdge (x u).val + incSet.card * 2 ^ k := by
      have hsub_card : oddSet.card - incSet.card = (oddSet \ incSet).card := by
        rw [Finset.card_sdiff_of_subset hinc_sub]
      rw [hsub_card]
      have hterm : ∀ p : Fin (G.degree u),
          (if (x u).base.activeEdge p.val then (out u).val p.val else 0) +
            (if p ∈ oddSet \ incSet then 2 ^ k else 0) =
          (if (x u).base.activeEdge p.val then (x u).val p.val else 0) +
            (if p ∈ incSet then 2 ^ k else 0) := by
        intro p
        rw [hout_val u p]
        by_cases ha : (x u).base.activeEdge p.val = true
        · rw [ite_eq_left ha, ite_eq_left ha]
          by_cases hem : em u p.val = true
          · rw [ite_eq_left hem]
            have hge : 2 ^ k ≤ (x u).val p.val := by
              have hodd : ((x u).val p.val / 2 ^ k) % 2 = 1 := by
                simp only [em, bitLevelMask, Bool.and_eq_true, decide_eq_true_eq, hlvl u] at hem
                exact hem.2
              have hpos : 0 < (x u).val p.val / 2 ^ k :=
                Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hodd; exact absurd hodd (by decide)
              have h1 := Nat.div_mul_le_self ((x u).val p.val) (2 ^ k)
              calc 2 ^ k = 1 * 2 ^ k := (Nat.one_mul _).symm
                _ ≤ ((x u).val p.val / 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right _ hpos
                _ ≤ (x u).val p.val := h1
            by_cases hs : sel u p = true
            · have hmem : p ∈ incSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, hem, hs⟩
              have hnmem : p ∉ oddSet \ incSet := fun h ↦ (Finset.mem_sdiff.1 h).2 hmem
              rw [ite_eq_left hs, ite_eq_right hnmem, ite_eq_left hmem, Nat.add_zero]
            · have hnmem : p ∉ incSet := fun h ↦ hs (Finset.mem_filter.1 h).2.2
              have hmem : p ∈ oddSet \ incSet :=
                Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hem⟩, hnmem⟩
              rw [ite_eq_right hs, ite_eq_left hmem, ite_eq_right hnmem, Nat.add_zero,
                Nat.sub_add_cancel hge]
          · have hno : p ∉ oddSet := fun h ↦ hem (Finset.mem_filter.1 h).2
            have hni : p ∉ incSet := fun h ↦ hem (Finset.mem_filter.1 h).2.1
            have hnd : p ∉ oddSet \ incSet := fun h ↦ hno (Finset.mem_sdiff.1 h).1
            rw [ite_eq_right hem, ite_eq_right hnd, ite_eq_right hni]
        · have hem : em u p.val ≠ true := by simp [em, bitLevelMask, ha]
          have hno : p ∉ oddSet := fun h ↦ hem (Finset.mem_filter.1 h).2
          have hni : p ∉ incSet := fun h ↦ hem (Finset.mem_filter.1 h).2.1
          have hnd : p ∉ oddSet \ incSet := fun h ↦ hno (Finset.mem_sdiff.1 h).1
          rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right hnd, ite_eq_right hni]
      have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun p _ ↦ hterm p
      simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul] at hsum
      exact hsum
    have hinc_le_odd : incSet.card ≤ oddSet.card := Finset.card_le_card hinc_sub
    have hsplit_le : incSet.card ≤ (oddSet.card + 1) / 2 := hinc_le
    by_cases heven : oddSet.card % 2 = 0
    · have : incSet.card ≤ oddSet.card - incSet.card := by omega
      have hmul : incSet.card * 2 ^ k ≤ (oddSet.card - incSet.card) * 2 ^ k :=
        Nat.mul_le_mul_right _ this
      have hld := hload_le u
      omega
    · have : incSet.card ≤ (oddSet.card - incSet.card) + 1 := by omega
      have hmul : incSet.card * 2 ^ k ≤ (oddSet.card - incSet.card) * 2 ^ k + 2 ^ k := by
        calc incSet.card * 2 ^ k
            ≤ ((oddSet.card - incSet.card) + 1) * 2 ^ k := Nat.mul_le_mul_right _ this
          _ = (oddSet.card - incSet.card) * 2 ^ k + 2 ^ k := by ring
      -- Since `oddSet.card` is odd, `localLoad (x u)` is an odd multiple of `2 ^ k`!
      have hld_div : 2 ^ k ∣ localLoad (G.degree u) (x u).base.activeEdge (x u).val := by
        refine Finset.dvd_sum fun p _ ↦ ?_
        split_ifs
        · exact hval_div u p
        · exact dvd_zero _
      have hld_mod : (localLoad (G.degree u) (x u).base.activeEdge (x u).val / 2 ^ k) % 2 = 1 := by
        have hdiv_sum : localLoad (G.degree u) (x u).base.activeEdge (x u).val / 2 ^ k =
            ∑ p : Fin (G.degree u),
              if (x u).base.activeEdge p.val then (x u).val p.val / 2 ^ k else 0 := by
          have hmul_eq : localLoad (G.degree u) (x u).base.activeEdge (x u).val =
              2 ^ k * ∑ p : Fin (G.degree u),
                if (x u).base.activeEdge p.val then (x u).val p.val / 2 ^ k else 0 := by
            rw [localLoad_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            split_ifs
            · exact (Nat.mul_div_cancel' (hval_div u p)).symm
            · simp
          rw [hmul_eq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
        rw [hdiv_sum]
        have hsum_mod : (∑ p : Fin (G.degree u),
              if (x u).base.activeEdge p.val then (x u).val p.val / 2 ^ k else 0) % 2 =
            oddSet.card % 2 := by
          have h1 : ∀ (S0 : Finset (Fin (G.degree u))),
              (∑ p ∈ S0, if (x u).base.activeEdge p.val then (x u).val p.val / 2 ^ k else 0) % 2 =
              (∑ p ∈ S0, if em u p.val then 1 else 0) % 2 := by
            intro S0
            induction S0 using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons, Nat.add_mod, ih, ← Nat.add_mod]
              have hbit : (if (x u).base.activeEdge a.val then (x u).val a.val / 2 ^ k else 0) % 2 =
                  (if em u a.val then 1 else 0) % 2 := by
                by_cases hact : (x u).base.activeEdge a.val = true
                · simp only [em, bitLevelMask, hact, hlvl u, Bool.true_and, ↓reduceIte]
                  by_cases hodd : ((x u).val a.val / 2 ^ k) % 2 = 1
                  · simp [hodd]
                  · have : ((x u).val a.val / 2 ^ k) % 2 = 0 := by omega
                    simp [this]
                · simp [em, bitLevelMask, hact]
              rw [Nat.add_mod, hbit, ← Nat.add_mod]
          have h2 := h1 Finset.univ
          have h3 : (∑ p : Fin (G.degree u), if em u p.val then 1 else 0) = oddSet.card := by
            simp [oddSet, Finset.sum_boole]
          rwa [h3] at h2
        rw [hsum_mod]; omega
      have hld_strict : localLoad (G.degree u) (x u).base.activeEdge (x u).val + 2 ^ k ≤ 2 ^ b := by
        obtain ⟨m, hm⟩ := hld_div
        have hm_odd : m % 2 = 1 := by
          rw [hm, Nat.mul_div_cancel_left m (Nat.two_pow_pos k)] at hld_mod; exact hld_mod
        have h2b_eq : 2 ^ b = 2 ^ k * (2 * 2 ^ (b - (k + 1))) := by
          have heq : b = k + (1 + (b - (k + 1))) := by omega
          conv_lhs => rw [heq, Nat.pow_add, Nat.pow_add, pow_one]
        have hle := hload_le u
        rw [hm, h2b_eq] at hle ⊢
        have hm_le : m ≤ 2 * 2 ^ (b - (k + 1)) :=
          Nat.le_of_mul_le_mul_left hle (Nat.two_pow_pos k)
        have hm_lt : m + 1 ≤ 2 * 2 ^ (b - (k + 1)) := by omega
        calc 2 ^ k * m + 2 ^ k = 2 ^ k * (m + 1) := by ring
          _ ≤ 2 ^ k * (2 * 2 ^ (b - (k + 1))) := Nat.mul_le_mul_left _ hm_lt
      omega
  · -- Potential decay: `(q - 1) * roundPotential G x ≤ q * roundPotential G out`.
    set Wk := ∑ u : V, ∑ p : Fin (G.degree u), if em u p.val then (x u).wt p.val else 0
    set Wsel := ∑ u : V, ∑ p : Fin (G.degree u),
      if em u p.val = true ∧ sel u p = true then (x u).wt p.val else 0
    have hWk_eq : (∑ a : SplitNode G em, ∑ slot : Fin (S.degree a), wtS a slot.val) = Wk :=
      hsum_split_eq (fun e ↦ wtS e.1 e.2.val) (fun e ↦ (x e.1).wt e.2.val) (fun e ↦ hwtS_eq e.1 e.2)
    have hWsel_eq : (∑ a : SplitNode G em, ∑ slot : Fin (S.degree a),
          if outS a slot.val then wtS a slot.val else 0) = Wsel := by
      have h1 := hsum_split_eq
        (fun e ↦ if outS e.1 e.2.val then wtS e.1 e.2.val else 0)
        (fun e ↦ if sel e.1 e.2 then (x e.1).wt e.2.val else 0)
        (fun e ↦ by rw [← hsel_eq_outS e.1 e.2, hwtS_eq e.1 e.2])
      rw [h1]
      dsimp only [Wsel]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : em u p.val = true <;> by_cases h2 : sel u p = true <;> simp [em, h1, h2]
    have hround_ineq : (q - 1) * Wk ≤ 2 * q * Wsel := by
      rwa [← hWk_eq, ← hWsel_eq]
    have hWk_le_phi : 2 ^ k * Wk ≤ roundPotential G x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hem : em u p.val = true
      · have ha : (x u).base.activeEdge p.val = true := by
          simp only [em, bitLevelMask, Bool.and_eq_true] at hem; exact hem.1
        have hge : 2 ^ k ≤ (x u).val p.val := by
          have hodd : ((x u).val p.val / 2 ^ k) % 2 = 1 := by
            simp only [em, bitLevelMask, Bool.and_eq_true, decide_eq_true_eq, hlvl u] at hem
            exact hem.2
          have hpos : 0 < (x u).val p.val / 2 ^ k :=
            Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hodd; exact absurd hodd (by decide)
          calc 2 ^ k = 1 * 2 ^ k := (Nat.one_mul _).symm
            _ ≤ ((x u).val p.val / 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right _ hpos
            _ ≤ (x u).val p.val := Nat.div_mul_le_self _ _
        rw [ite_eq_left hem, ite_eq_left ha]
        exact Nat.mul_le_mul_right _ hge
      · rw [ite_eq_right hem, Nat.mul_zero]; exact Nat.zero_le _
    have hphi_rel : roundPotential G out + 2 ^ k * Wk = roundPotential G x + 2 * 2 ^ k * Wsel := by
      have hterm : ∀ u (p : Fin (G.degree u)),
          (if (out u).base.activeEdge p.val then (out u).val p.val * (out u).wt p.val else 0) +
            2 ^ k * (if em u p.val then (x u).wt p.val else 0) =
          (if (x u).base.activeEdge p.val then (x u).val p.val * (x u).wt p.val else 0) +
            2 * 2 ^ k * (if em u p.val = true ∧ sel u p = true then (x u).wt p.val else 0) := by
        intro u p
        have hbase_out : (out u).base = (x u).base := by rw [hout_eq u]; rfl
        have hwt_out : (out u).wt = (x u).wt := by rw [hout_eq u]; rfl
        rw [hbase_out, hwt_out, hout_val u p]
        by_cases hem : em u p.val = true
        · have ha : (x u).base.activeEdge p.val = true := by
            simp only [em, bitLevelMask, Bool.and_eq_true] at hem; exact hem.1
          have hge : 2 ^ k ≤ (x u).val p.val := by
            have hodd : ((x u).val p.val / 2 ^ k) % 2 = 1 := by
              simp only [em, bitLevelMask, Bool.and_eq_true, decide_eq_true_eq, hlvl u] at hem
              exact hem.2
            have hpos : 0 < (x u).val p.val / 2 ^ k :=
              Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hodd; exact absurd hodd (by decide)
            calc 2 ^ k = 1 * 2 ^ k := (Nat.one_mul _).symm
              _ ≤ ((x u).val p.val / 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right _ hpos
              _ ≤ (x u).val p.val := Nat.div_mul_le_self _ _
          by_cases hs : sel u p = true
          · suffices ((x u).val p.val + 2 ^ k) * (x u).wt p.val + 2 ^ k * (x u).wt p.val =
                (x u).val p.val * (x u).wt p.val + 2 * 2 ^ k * (x u).wt p.val by
              simpa [ha, hem, hs] using this
            ring
          · suffices ((x u).val p.val - 2 ^ k) * (x u).wt p.val + 2 ^ k * (x u).wt p.val =
                (x u).val p.val * (x u).wt p.val by
              simpa [ha, hem, hs] using this
            rw [← Nat.add_mul, Nat.sub_add_cancel hge]
        · simp [hem]
      dsimp only [Wk, Wsel]
      rw [roundPotential_eq_sum, roundPotential_eq_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ hterm u p
    have h1 : q * roundPotential G out + q * (2 ^ k * Wk) =
        q * roundPotential G x + 2 ^ k * (2 * q * Wsel) := by
      calc q * roundPotential G out + q * (2 ^ k * Wk)
          = q * (roundPotential G out + 2 ^ k * Wk) := (Nat.mul_add _ _ _).symm
        _ = q * (roundPotential G x + 2 * 2 ^ k * Wsel) := by rw [hphi_rel]
        _ = q * roundPotential G x + 2 ^ k * (2 * q * Wsel) := by ring
    have h2 : 2 ^ k * ((q - 1) * Wk) ≤ 2 ^ k * (2 * q * Wsel) :=
      Nat.mul_le_mul_left _ hround_ineq
    have h3 : (q - 1) * (2 ^ k * Wk) + 2 ^ k * Wk = q * (2 ^ k * Wk) := by
      have : (q - 1) + 1 = q := by omega
      calc (q - 1) * (2 ^ k * Wk) + 2 ^ k * Wk = ((q - 1) + 1) * (2 ^ k * Wk) := by ring
        _ = q * (2 ^ k * Wk) := by rw [this]
    have h4 : (q - 1) * roundPotential G x + roundPotential G x = q * roundPotential G x := by
      have : (q - 1) + 1 = q := by omega
      calc (q - 1) * roundPotential G x + roundPotential G x
          = ((q - 1) + 1) * roundPotential G x := by ring
        _ = q * roundPotential G x := by rw [this]
    have h5 : 2 ^ k * ((q - 1) * Wk) = (q - 1) * (2 ^ k * Wk) := by ring
    omega

private theorem clog_four_mul_add_three_lt {b : ℕ} (hb : 2 ≤ b) :
    Nat.clog 2 (4 * b) + 3 < 4 * b := by
  have hle : 4 * b ≤ 2 ^ (b + 1) := by
    have hpow : b ≤ 2 ^ (b - 1) := by
      have : ∀ m, 1 ≤ m → m + 1 ≤ 2 ^ m := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ih =>
          intro _
          cases m with
          | zero => decide
          | succ m' =>
            have h1 := ih (by omega)
            rw [Nat.pow_succ]; omega
      have h1 := this (b - 1) (by omega)
      have h2 : b - 1 + 1 = b := by omega
      omega
    have hmul : 2 ^ (b + 1) = 4 * 2 ^ (b - 1) := by
      have heq : b + 1 = (b - 1) + 2 := by omega
      rw [heq, Nat.pow_succ, Nat.pow_succ]; ring
    omega
  have hclog : Nat.clog 2 (4 * b) ≤ b + 1 := Nat.clog_le_of_le_pow hle
  omega

/-- Specification of `oneRoundLevelProtocol n c_id` for a single bit level `k < b` on any
`n ≥ 1`-vertex bipartite graph `G`. -/
theorem oneRoundLevel_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {n c_id k : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V ≤ n)
    (hbip : G.IsBipartite) {uid : V → ℕ} (huid_inj : Function.Injective uid)
    (huid_lt : ∀ u, uid u < (n + 2) ^ c_id)
    (hk : k < Nat.clog 2 (n + 2)) (x : V → RoundLevelState)
    (hbase_uid : ∀ u, (x u).base.uid = uid u)
    (hbase_deg : ∀ u, (x u).base.deg = G.degree u)
    (hlvl : ∀ u, (x u).level = k)
    (hsymm_act : SymmEdgeMask N (fun u ↦ (x u).base.activeEdge))
    (hwt_symm : SymmPortWeight N (fun u ↦ (x u).wt))
    (hwt_le : ∀ u p, (x u).wt p ≤ 2 * n)
    (hval_symm : SymmPortWeight N (fun u ↦ (x u).val))
    (hval_zero : ∀ u (p : Fin (G.degree u)), (x u).base.activeEdge p.val = false →
      (x u).val p.val = 0)
    (hval_div : ∀ u (p : Fin (G.degree u)), 2 ^ k ∣ (x u).val p.val)
    (hload_le : ∀ u, localLoad (G.degree u) (x u).base.activeEdge (x u).val ≤
      2 ^ Nat.clog 2 (n + 2)) :
    let b := Nat.clog 2 (n + 2)
    let C := (n + 2) ^ (c_id + 1)
    let q := 4 * b
    let out := (oneRoundLevelProtocol n c_id).run N x (deg2RoundingRounds C q)
    (∀ u, (out u).base = (x u).base ∧ (out u).wt = (x u).wt ∧ (out u).level = k + 1) ∧
    SymmPortWeight N (fun u ↦ (out u).val) ∧
    (∀ u (p : Fin (G.degree u)), (x u).base.activeEdge p.val = false → (out u).val p.val = 0) ∧
    (∀ u (p : Fin (G.degree u)), 2 ^ (k + 1) ∣ (out u).val p.val) ∧
    (∀ u, localLoad (G.degree u) (x u).base.activeEdge (out u).val ≤ 2 ^ b) ∧
    (q - 1) * roundPotential G x ≤ q * roundPotential G out := by
  classical
  intro b C q out
  let B := diameterApproxBandwidth n c_id
  have hb_ge2 : 2 ≤ b := by
    have : 2 < n + 2 := by omega
    have hgt1 : 1 < Nat.clog 2 (n + 2) := by
      have h1 : 2 ^ 1 < n + 2 := by omega
      exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 h1
    exact hgt1
  have hB_ge3 : 3 ≤ B := by
    dsimp only [B]; rw [diameterApproxBandwidth_eq]; nlinarith
  have hCB : C ≤ 2 ^ B := by
    dsimp only [C, B]; rw [diameterApproxBandwidth_eq]
    calc (n + 2) ^ (c_id + 1)
        ≤ 2 ^ ((c_id + 1) * b) := pow_le_two_pow_mul_clog n (c_id + 1)
      _ ≤ 2 ^ ((c_id + 4) * b) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hq_ge2 : 2 ≤ q := by dsimp only [q]; omega
  have hDB : 2 ^ (Nat.clog 2 q + 3) < 2 ^ B := by
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    have h1 := clog_four_mul_add_three_lt hb_ge2
    have h2 : 4 * b ≤ B := by dsimp only [B]; rw [diameterApproxBandwidth_eq]; nlinarith
    dsimp only [q]; omega
  have hpow4_le_B : (n + 2) ^ 4 ≤ 2 ^ B := by
    dsimp only [B]; rw [diameterApproxBandwidth_eq]
    calc (n + 2) ^ 4 ≤ 2 ^ (4 * b) := pow_le_two_pow_mul_clog n 4
      _ ≤ 2 ^ ((c_id + 4) * b) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  let em : V → ℕ → Bool := fun u ↦ bitLevelMask (x u)
  have hsymm_em : SymmEdgeMask N em := by
    intro u p hp
    simp only [em, bitLevelMask, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    set w := (N.port u).symm p
    set qp := N.port w.1 ⟨u, w.2.symm⟩
    refine ⟨hsymm_act u p hp.1, ?_⟩
    have hvs : (x u).val p.val = (x w.1).val qp.val := hval_symm u p
    rw [hlvl w.1, ← hvs, ← hlvl u]; exact hp.2
  -- Set up the virtual split graph `S = splitGraph N em`.
  let S := splitGraph N em
  let _ := splitGraphLocallyFinite N hsymm_em
  let NS := splitPortNumbering N hsymm_em
  have hdegS : ∀ a : SplitNode G em, S.degree a ≤ 2 := splitGraph_degree_le_two N hsymm_em
  let copyIn : ∀ u : V, ℕ → Deg2RoundInput := fun u ↦ (roundLevelLiftInput n (x u)).copyInput
  let uidS : SplitNode G em → ℕ := fun a ↦ (copyIn a.1 a.2.val).uid
  let wtS : SplitNode G em → ℕ → ℕ := fun a ↦ (copyIn a.1 a.2.val).wt
  have hj_lt : ∀ a : SplitNode G em, a.2.val < n + 2 := by
    intro a
    have h1 : a.2.val < splitCopyCount (splitActiveList (G.degree a.1) (em a.1)).length := a.2.isLt
    have h2 : (splitActiveList (G.degree a.1) (em a.1)).length ≤ G.degree a.1 := by
      rw [splitActiveList_eq]
      exact (List.length_filter_le _ _).trans (by simp)
    have h3 : G.degree a.1 ≤ n := by
      rw [← SimpleGraph.card_neighborSet_eq_degree]
      exact (Fintype.card_subtype_le _).trans hcard
    have h1' : a.2.val < ((splitActiveList (G.degree a.1) (em a.1)).length + 1) / 2 := by
      simpa only [splitCopyCount_eq] using h1
    omega
  have huidS_eq : ∀ a : SplitNode G em, uidS a = uid a.1 * (n + 2) + a.2.val := fun a ↦ by
    dsimp only [uidS, copyIn, roundLevelLiftInput]; rw [hbase_uid a.1]
  have huidS_inj : Function.Injective uidS := by
    intro a₁ a₂ heq
    rw [huidS_eq a₁, huidS_eq a₂] at heq
    have h1 := hj_lt a₁; have h2 := hj_lt a₂
    have hmod : a₁.2.val = a₂.2.val := by
      have hm := congrArg (· % (n + 2)) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
      exact hm
    have hdiv : uid a₁.1 = uid a₂.1 := by
      have hd := congrArg (· / (n + 2)) heq
      rw [Nat.mul_comm (uid a₁.1), Nat.mul_comm (uid a₂.1),
        Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.add_zero, Nat.add_zero] at hd
      exact hd
    have hu_eq : a₁.1 = a₂.1 := huid_inj hdiv
    refine Sigma.ext hu_eq ?_
    have hgen : ∀ (u₁ u₂ : V) (hu : u₁ = u₂)
        (j₁ : Fin (splitCopyCount (splitActiveList (G.degree u₁) (em u₁)).length))
        (j₂ : Fin (splitCopyCount (splitActiveList (G.degree u₂) (em u₂)).length)),
        j₁.val = j₂.val → HEq j₁ j₂ := by
      rintro u _ rfl j₁ j₂ hj; exact heq_of_eq (Fin.ext hj)
    exact hgen a₁.1 a₂.1 hu_eq a₁.2 a₂.2 hmod
  have huidS_lt : ∀ a : SplitNode G em, uidS a < C := by
    intro a
    rw [huidS_eq a]
    have h1 : uid a.1 < (n + 2) ^ c_id := huid_lt a.1
    have h2 : a.2.val < n + 2 := hj_lt a
    dsimp only [C]
    calc uid a.1 * (n + 2) + a.2.val
        < uid a.1 * (n + 2) + (n + 2) := Nat.add_lt_add_left h2 _
      _ = (uid a.1 + 1) * (n + 2) := by ring
      _ ≤ (n + 2) ^ c_id * (n + 2) := Nat.mul_le_mul_right _ h1
      _ = (n + 2) ^ (c_id + 1) := (Nat.pow_succ _ _).symm
  -- Helper translating virtual port `(a, slot)` on `S` to its physical port `p` on `G`.
  have hcopy_eq : ∀ u j,
      splitCopyPorts (splitActiveList (x u).base.deg (em u)) j =
      (splitCopyPorts (splitActiveList (G.degree u) (em u)) j).map
        (Fin.cast (hbase_deg u).symm) := by
    intro u j
    have hgen : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂),
        splitCopyPorts (splitActiveList d₁ (em u)) j =
        (splitCopyPorts (splitActiveList d₂ (em u)) j).map (Fin.cast hd.symm) := by
      rintro d _ rfl; simp
    exact hgen _ _ (hbase_deg u)
  let physPort := splitPhysPort N hsymm_em
  have hphys_em : ∀ a slot, em a.1 (physPort a slot).val = true := by
    intro a slot
    set L := splitActiveList (G.degree a.1) (em a.1)
    have hlt : slot.val < (splitCopyPorts L a.2.val).length :=
      lt_of_lt_of_eq slot.isLt (splitGraph_degree_eq N hsymm_em a)
    have hmem : (splitCopyPorts L a.2.val)[slot.val]'hlt ∈ L := by
      have h1 : (splitCopyPorts L a.2.val)[slot.val]'hlt =
          L[2 * a.2.val + slot.val]'(by
            simp only [splitCopyPorts_eq, List.length_take, List.length_drop] at hlt; omega) := by
        simp [splitCopyPorts_eq]
      rw [h1]; exact List.getElem_mem _
    exact (List.mem_filter.1 hmem).2
  have hphys_rank : ∀ a slot,
      splitPortRank (splitActiveList (G.degree a.1) (em a.1)) (physPort a slot) =
        some (2 * a.2.val + slot.val) := by
    intro a slot
    set L := splitActiveList (G.degree a.1) (em a.1)
    have hnd : L.Nodup := (List.nodup_finRange _).filter _
    have hlt : slot.val < (splitCopyPorts L a.2.val).length :=
      lt_of_lt_of_eq slot.isLt (splitGraph_degree_eq N hsymm_em a)
    have hidx_lt : 2 * a.2.val + slot.val < L.length := by
      simp only [splitCopyPorts_eq, List.length_take, List.length_drop] at hlt; omega
    have hget : L[2 * a.2.val + slot.val]'hidx_lt = physPort a slot := by
      dsimp only [physPort, splitPhysPort]; simp [splitCopyPorts_eq, L]
    rw [splitPortRank_eq, List.idxOf?_eq_some_iff]
    refine ⟨hidx_lt, hget, fun j hj heq ↦ ?_⟩
    rw [← hget] at heq
    exact absurd ((List.Nodup.getElem_inj_iff hnd).1 heq) (Nat.ne_of_lt hj)
  have hwtS_eq : ∀ a (slot : Fin (S.degree a)),
      wtS a slot.val = (x a.1).wt (physPort a slot).val := by
    intro a slot
    have hlt : slot.val <
        (splitCopyPorts (splitActiveList (G.degree a.1) (em a.1)) a.2.val).length :=
      lt_of_lt_of_eq slot.isLt (splitGraph_degree_eq N hsymm_em a)
    dsimp only [wtS, copyIn, roundLevelLiftInput, physPort, splitPhysPort]
    have hlen : (splitCopyPorts (splitActiveList (x a.1).base.deg (em a.1)) a.2.val).length =
        (splitCopyPorts (splitActiveList (G.degree a.1) (em a.1)) a.2.val).length := by
      rw [hcopy_eq a.1 a.2.val, List.length_map]
    rw [dite_eq_left (hlt.trans_eq hlen.symm)]
    have hgen : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂)
        (h1 : slot.val < (splitCopyPorts (splitActiveList d₁ (em a.1)) a.2.val).length)
        (h2 : slot.val < (splitCopyPorts (splitActiveList d₂ (em a.1)) a.2.val).length),
        ((splitCopyPorts (splitActiveList d₁ (em a.1)) a.2.val)[slot.val]'h1).val =
        ((splitCopyPorts (splitActiveList d₂ (em a.1)) a.2.val)[slot.val]'h2).val := by
      rintro d _ rfl _ _; rfl
    exact congrArg (x a.1).wt (hgen _ _ (hbase_deg a.1) _ hlt)
  have hphys_rev : ∀ a (slot : Fin (S.degree a)),
      let nb := (NS.port a).symm slot
      let hba : S.Adj nb.1 a := ((SimpleGraph.mem_neighborSet S a nb.1).1 nb.2).symm
      let qp := NS.port nb.1 ⟨a, (SimpleGraph.mem_neighborSet S nb.1 a).2 hba⟩
      nb.1.1 = ((N.port a.1).symm (physPort a slot)).1 ∧
      (physPort nb.1 qp).val =
        (N.port ((N.port a.1).symm (physPort a slot)).1
          ⟨a.1, ((N.port a.1).symm (physPort a slot)).2.symm⟩).val := by
    intro a slot nb hba qp
    obtain ⟨hnb1, hnb2, hqp_val⟩ := splitPortNumbering_symm_spec N hsymm_em a slot
    refine ⟨hnb1, ?_⟩
    set w := (N.port a.1).symm (physPort a slot)
    set qw := N.port w.1 ⟨a.1, w.2.symm⟩
    set Lw := splitActiveList (G.degree w.1) (em w.1)
    have hmb : em w.1 qw.val = true := hsymm_em a.1 (physPort a slot) (hphys_em a slot)
    have hqw_mem : qw ∈ Lw := List.mem_filter.2 ⟨List.mem_finRange qw, hmb⟩
    set rw_idx := Lw.idxOf qw
    have hgen_p : ∀ (b : SplitNode G em) (hb1 : b.1 = w.1) (hb2 : b.2.val = rw_idx / 2)
        (q' : Fin (S.degree b)), q'.val = rw_idx % 2 → (physPort b q').val = qw.val := by
      rintro ⟨u', j'⟩ rfl hb2 q' hqv
      dsimp only [physPort, splitPhysPort] at hb2 ⊢
      have hlt_q : q'.val < (splitCopyPorts Lw j'.val).length :=
        lt_of_lt_of_eq q'.isLt (splitGraph_degree_eq N hsymm_em ⟨w.1, j'⟩)
      have hidx : 2 * j'.val + q'.val = rw_idx := by omega
      have hget : (splitCopyPorts Lw j'.val)[q'.val]'hlt_q =
          Lw[2 * j'.val + q'.val]'(by
            simp only [splitCopyPorts_eq, List.length_take, List.length_drop] at hlt_q; omega) := by
        simp [splitCopyPorts_eq]
      rw [hget]
      simp_rw [hidx]
      exact congrArg Fin.val (List.getElem_idxOf _)
    exact hgen_p nb.1 hnb1 hnb2 qp hqp_val
  have hwtS_symm : SymmPortWeight NS wtS := by
    intro a slot
    dsimp only
    set nb := (NS.port a).symm slot
    have hba : S.Adj nb.1 a := ((SimpleGraph.mem_neighborSet S a nb.1).1 nb.2).symm
    set qp := NS.port nb.1 ⟨a, (SimpleGraph.mem_neighborSet S nb.1 a).2 hba⟩
    have h1 : wtS a slot.val = (x a.1).wt (physPort a slot).val := hwtS_eq a slot
    have h2 : wtS nb.1 qp.val = (x nb.1.1).wt (physPort nb.1 qp).val := hwtS_eq nb.1 qp
    rw [h1, h2]
    obtain ⟨hnb1, hnbp⟩ := hphys_rev a slot
    have hgen : ∀ (z : V), z = ((N.port a.1).symm (physPort a slot)).1 →
        (x z).wt (physPort nb.1 qp).val =
        (x ((N.port a.1).symm (physPort a slot)).1).wt
          (N.port ((N.port a.1).symm (physPort a slot)).1
            ⟨a.1, ((N.port a.1).symm (physPort a slot)).2.symm⟩).val := by
      rintro _ rfl; exact congrArg _ hnbp
    rw [hgen _ hnb1]
    exact hwt_symm a.1 (physPort a slot)
  have hwtS_lt : ∀ a p, wtS a p < 2 ^ B := by
    intro a p
    dsimp only [wtS, copyIn, roundLevelLiftInput]
    split_ifs
    · have h2 : 2 * n < (n + 2) ^ 4 := by
        have : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
        omega
      exact lt_of_le_of_lt (hwt_le a.1 _) (lt_of_lt_of_le h2 hpow4_le_B)
    · exact Nat.two_pow_pos B
  -- Directed-edge bijection between `S` and `em`-active directed edges of `G`.
  let DirS := Σ a : SplitNode G em, Fin (S.degree a)
  let DirG := Σ u : V, Fin (G.degree u)
  let activeG : Finset DirG := Finset.univ.filter fun e ↦ em e.1 e.2.val = true
  have hsum_split_eq : ∀ (fS : DirS → ℕ) (fG : DirG → ℕ),
      (∀ e : DirS, fS e = fG ⟨e.1.1, physPort e.1 e.2⟩) →
      (∑ a : SplitNode G em, ∑ slot : Fin (S.degree a), fS ⟨a, slot⟩) =
        ∑ u : V, ∑ p : Fin (G.degree u), if em u p.val then fG ⟨u, p⟩ else 0 := by
    intro fS fG hf
    rw [← Fintype.sum_sigma fS]
    have hrhs : (∑ u : V, ∑ p : Fin (G.degree u), if em u p.val then fG ⟨u, p⟩ else 0) =
        ∑ e ∈ activeG, fG e := by
      rw [← Fintype.sum_sigma (fun e : DirG ↦ if em e.1 e.2.val then fG e else 0),
        ← Finset.sum_filter]
    rw [hrhs]
    refine Finset.sum_bij (fun e _ ↦ ⟨e.1.1, physPort e.1 e.2⟩)
      (fun e _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hphys_em e.1 e.2⟩) ?_ ?_ (fun e _ ↦ hf e)
    · intro e₁ _ e₂ _ heq
      have hu : e₁.1.1 = e₂.1.1 := congrArg (fun z : DirG ↦ z.1) heq
      have hgen : ∀ (a₁ a₂ : SplitNode G em) (s₁ : Fin (S.degree a₁)) (s₂ : Fin (S.degree a₂)),
          a₁.1 = a₂.1 →
          (⟨a₁.1, physPort a₁ s₁⟩ : DirG) = ⟨a₂.1, physPort a₂ s₂⟩ →
          (⟨a₁, s₁⟩ : DirS) = ⟨a₂, s₂⟩ := by
        rintro ⟨u, j₁⟩ ⟨u', j₂⟩ s₁ s₂ rfl hp
        have hp' : physPort ⟨u, j₁⟩ s₁ = physPort ⟨u, j₂⟩ s₂ := eq_of_heq (Sigma.mk.inj hp).2
        have hr1 := hphys_rank ⟨u, j₁⟩ s₁
        have hr2 := hphys_rank ⟨u, j₂⟩ s₂
        rw [hp'] at hr1
        have hidx : 2 * j₁.val + s₁.val = 2 * j₂.val + s₂.val :=
          Option.some.inj (hr1.symm.trans hr2)
        have hs1 : s₁.val < 2 := lt_of_lt_of_le s₁.isLt (hdegS ⟨u, j₁⟩)
        have hs2 : s₂.val < 2 := lt_of_lt_of_le s₂.isLt (hdegS ⟨u, j₂⟩)
        have hj : j₁ = j₂ := Fin.ext (by omega)
        subst hj
        have hs_eq : s₁ = s₂ := Fin.ext (by omega)
        exact Sigma.ext rfl (heq_of_eq hs_eq)
      exact hgen e₁.1 e₂.1 e₁.2 e₂.2 hu heq
    · intro e he
      have hem : em e.1 e.2.val = true := (Finset.mem_filter.1 he).2
      set L := splitActiveList (G.degree e.1) (em e.1)
      have hmem : e.2 ∈ L := List.mem_filter.2 ⟨List.mem_finRange e.2, hem⟩
      set idx := L.idxOf e.2
      have hidx_lt : idx < L.length := List.idxOf_lt_length_of_mem hmem
      let j : Fin (splitCopyCount L.length) := ⟨idx / 2, by rw [splitCopyCount_eq]; omega⟩
      let a : SplitNode G em := ⟨e.1, j⟩
      have hdeg_a := splitGraph_degree_eq N hsymm_em a
      have hslot_lt : idx % 2 < S.degree a := by
        rw [hdeg_a]
        simp only [splitCopyPorts_eq, List.length_take, List.length_drop, a, j]
        change idx % 2 < min 2 (L.length - 2 * (idx / 2))
        omega
      let slot : Fin (S.degree a) := ⟨idx % 2, hslot_lt⟩
      refine ⟨⟨a, slot⟩, Finset.mem_univ _, Sigma.ext rfl (heq_of_eq ?_)⟩
      dsimp only [physPort, splitPhysPort, a, j, slot]
      have hlt_cp : idx % 2 < (splitCopyPorts L (idx / 2)).length :=
        lt_of_lt_of_eq hslot_lt hdeg_a
      have hget : (splitCopyPorts L (idx / 2))[idx % 2]'hlt_cp =
          L[2 * (idx / 2) + idx % 2]'(by omega) := by simp [splitCopyPorts_eq]
      rw [hget]
      have hdiv : 2 * (idx / 2) + idx % 2 = idx := by omega
      simp_rw [hdiv]
      exact List.getElem_idxOf _
  have hwtS_sum : (∑ a : SplitNode G em, ∑ slot : Fin (S.degree a), wtS a slot.val) < 2 ^ B := by
    have hsum_eq := hsum_split_eq (fun e ↦ wtS e.1 e.2.val) (fun e ↦ (x e.1).wt e.2.val)
      (fun e ↦ hwtS_eq e.1 e.2)
    rw [hsum_eq]
    have hle : (∑ u : V, ∑ p : Fin (G.degree u), if em u p.val then (x u).wt p.val else 0) ≤
        2 * n ^ 3 := by
      calc (∑ u : V, ∑ p : Fin (G.degree u), if em u p.val then (x u).wt p.val else 0)
          ≤ ∑ u : V, ∑ _p : Fin (G.degree u), 2 * n :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun p _ ↦ by
              split_ifs
              · exact hwt_le u p.val
              · omega
        _ = ∑ u : V, G.degree u * (2 * n) := by simp
        _ ≤ ∑ _u : V, n * (2 * n) := Finset.sum_le_sum fun u _ ↦
            Nat.mul_le_mul_right _ (by
              rw [← SimpleGraph.card_neighborSet_eq_degree]
              exact (Fintype.card_subtype_le _).trans hcard)
        _ = Fintype.card V * (n * (2 * n)) := by simp
        _ ≤ n * (n * (2 * n)) := Nat.mul_le_mul_right _ hcard
        _ = 2 * n ^ 3 := by ring
    have hlt4 : 2 * n ^ 3 < (n + 2) ^ 4 := by
      have : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
      omega
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt4 hpow4_le_B)
  have hbipS : ∃ c : SplitNode G em → Bool, ∀ a b, S.Adj a b → c a ≠ c b := by
    obtain ⟨c⟩ := splitGraph_isBipartite N em hbip
    exact ⟨fun a ↦ decide ((c a).val = 1), fun a b hab heq ↦ by
      have hne := c.valid hab
      have h1 := (c a).isLt; have h2 := (c b).isLt
      have hveq : (c a).val = (c b).val := by
        by_contra hnv
        have : ((c a).val = 0 ∧ (c b).val = 1) ∨ ((c a).val = 1 ∧ (c b).val = 0) := by omega
        rcases this with ⟨h0, h1'⟩ | ⟨h0, h1'⟩ <;> simp [h0, h1'] at heq
      exact hne (Fin.ext hveq)⟩
  -- Invoke `deg2Rounding_spec` on `(S, NS)` and hand off to opaque `oneRoundLevel_combine`.
  have hdeg_out :=
    deg2Rounding_spec NS hdegS hB_ge3 hCB hq_ge2 hDB huidS_inj huidS_lt hwtS_symm hwtS_lt
      hwtS_sum hbipS
  exact oneRoundLevel_combine N hk hq_ge2 x hbase_deg hlvl hval_symm hval_zero hval_div hload_le
    hsymm_em wtS _ _ out hphys_rank hphys_rev hwtS_eq hsum_split_eq
    hdeg_out.1 hdeg_out.2.1 hdeg_out.2.2
    (fun a ↦ liftSplit_run_eq_of_input_eq N hsymm_em (⟨0, Nat.two_pow_pos B⟩ : Fin (2 ^ B))
      (deg2RoundingProtocol B C q) (deg2RoundingRounds C q)
      (fun u ↦ roundLevelLiftInput n (x u)) copyIn (fun b ↦ { uid := uidS b, wt := wtS b })
      (fun _ ↦ rfl) (fun _ ↦ rfl) a)
    (fun u ↦ oneRoundLevel_run_eq N n c_id x (deg2RoundingRounds C q) u)

end Papers.arxiv_2011_10014
