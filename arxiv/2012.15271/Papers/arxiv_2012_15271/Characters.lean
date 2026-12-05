module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Knospe, "A note on regularized
   Bernoulli distributions and p-adic Dirichlet expansions", arXiv:2012.15271
   (arXiv:2012.15271v1), https://arxiv.org/abs/2012.15271v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.BinomialPowerSeries
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Papers.arxiv_2012_15271.AlternatingMeasure
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Basic
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.RingTheory.PowerSeries.Exp
import TauCeti.RingTheory.PowerSeries.Restricted.Taylor

/-!
# Teichmüller Decomposition, Dirichlet Characters, and $p$-adic Powers $\langle u \rangle^s$

For an odd prime $p \neq 2$, this file sets up the multiplicative decomposition
$u = \omega_{\mathrm{unit}}(u) \langle u \rangle \in \mu_{p-1}(\mathbb{Z}_p) \times
(1 + p\mathbb{Z}_p)$ of $\mathbb{Z}_p^\times$, the Teichmüller character
$\omega : (\mathbb{Z}/p\mathbb{Z})^\times \to K^\times$ (and its level-$p^1$ copy
`teichmullerCharLevelOne`), lifts of Dirichlet characters $\chi \pmod{p^m}$ ($m \ge 0$) to
continuous characters $\mathbb{Z}_p^\times \toₜ^* K$, the $p$-adic power map
$(u, s) \mapsto \langle u \rangle^s$ via Cassels' restricted binomial power series, and the
weight character $\psi_{\chi, s}(u) = \chi(u)\langle u \rangle^{1-s}$.

## Main declarations

* `Papers.arxiv_2012_15271.teichmullerUnit`,
  `Papers.arxiv_2012_15271.principalUnit`,
  `Papers.arxiv_2012_15271.teichmullerUnit_mul_principalUnit`: decomposition
  $u = \omega_{\mathrm{unit}}(u) \langle u \rangle$ on $\mathbb{Z}_p^\times$.
* `Papers.arxiv_2012_15271.teichmullerChar`,
  `Papers.arxiv_2012_15271.teichmullerCharLevelOne`,
  `Papers.arxiv_2012_15271.teichmullerChar_neg_one`,
  `Papers.arxiv_2012_15271.teichmullerChar_ne_one`: the Teichmüller character $\omega$ modulo
  $p$ and $p^1$.
* `Papers.arxiv_2012_15271.liftDirichletChar`,
  `Papers.arxiv_2012_15271.liftDirichletChar_eq_one_iff`,
  `Papers.arxiv_2012_15271.liftDirichletChar_changeLevel`: continuous lift of a Dirichlet
  character modulo $p^m$ to $\mathbb{Z}_p^\times \toₜ^* K$.
* `Papers.arxiv_2012_15271.principalPow`,
  `Papers.arxiv_2012_15271.principalPowPadic`,
  `Papers.arxiv_2012_15271.analyticOnNhd_principalPowPadic`: $p$-adic exponentiation
  $\langle u \rangle^s$ on $\mathbb{Z}_p$ and its local analyticity on the closed unit disc.
* `Papers.arxiv_2012_15271.weightCharacter`,
  `Papers.arxiv_2012_15271.weightCharacter_changeLevel`,
  `Papers.arxiv_2012_15271.weightCharacter_eq_teichmuller_twist`,
  `Papers.arxiv_2012_15271.weightCharacter_one_sub_nat`,
  `Papers.arxiv_2012_15271.weightCharacter_eq_one_iff`: the continuous weight character
  $\psi_{\chi, s}(u) = \chi(u)\langle u \rangle^{1-s}$ for all $m \ge 0$ and its triviality
  criterion $\psi_{\chi, s} = 1 \iff \chi = 1 \land s = 1$.

## Source correspondence

- `Bernoulli-p-adic-Dirichlet.tex` (`arXiv:2012.15271v1`,
  Section 1, lines 94–96, and Section 3, Remark 3.2, line 146):
  - Teichmüller character $\omega$ and $\langle a \rangle = a / \omega(a) \in 1 + p\mathbb{Z}_p$:
    `teichmullerUnit`, `principalUnit`, `teichmullerChar`, `teichmullerCharLevelOne`,
    `principalPow`, `norm_principalPow_eq_one`.
  - Integrand character $\chi\omega^{-1}(a)\langle a \rangle^{-s} = \psi_{\chi,s}(a) a^{-1}$:
    `weightCharacter`, `weightCharacter_eq_teichmuller_twist`, `weightCharacter_one_sub_nat`.

## Formalization Notes

None in the character and $p$-adic power setup (`p > 2` and $m \ge 0$ are preserved in full).
-/

public noncomputable section

open ContinuousMap Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2012_15271

/-! ### 1. Teichmüller decomposition of $\mathbb{Z}_p^\times$ -/

section TeichmullerDecomposition

variable (p : ℕ) [hp : Fact p.Prime]

/-- The $(p-1)$-st root of unity component $\omega_{\mathrm{unit}}(u) \in \mathbb{Z}_p^\times$
in the decomposition $\mathbb{Z}_p^\times \cong \mu_{p-1}(\mathbb{Z}_p) \times (1 + p\mathbb{Z}_p)$.
-/
@[expose] def teichmullerUnit (u : ℤ_[p]ˣ) : ℤ_[p]ˣ :=
  ((TauCeti.padicIntUnitsEquivProd p u).1 : ℤ_[p]ˣ)

/-- Definitional unfolding of `teichmullerUnit`. -/
theorem teichmullerUnit_def (u : ℤ_[p]ˣ) :
    teichmullerUnit p u = ((TauCeti.padicIntUnitsEquivProd p u).1 : ℤ_[p]ˣ) := rfl

/-- The principal-unit component $\langle u \rangle = u / \omega_{\mathrm{unit}}(u) \in
1 + p\mathbb{Z}_p$ in the decomposition $\mathbb{Z}_p^\times \cong \mu_{p-1}(\mathbb{Z}_p)
\times (1 + p\mathbb{Z}_p)$. -/
@[expose] def principalUnit (u : ℤ_[p]ˣ) : ℤ_[p]ˣ :=
  ((TauCeti.padicIntUnitsEquivProd p u).2 : ℤ_[p]ˣ)

/-- Definitional unfolding of `principalUnit`. -/
theorem principalUnit_def (u : ℤ_[p]ˣ) :
    principalUnit p u = ((TauCeti.padicIntUnitsEquivProd p u).2 : ℤ_[p]ˣ) := rfl

variable {p}

@[simp]
theorem teichmullerUnit_one : teichmullerUnit p 1 = 1 := by
  simp [teichmullerUnit_def]

@[simp]
theorem teichmullerUnit_mul (u v : ℤ_[p]ˣ) :
    teichmullerUnit p (u * v) = teichmullerUnit p u * teichmullerUnit p v := by
  simp [teichmullerUnit_def]

@[simp]
theorem teichmullerUnit_inv (u : ℤ_[p]ˣ) :
    teichmullerUnit p u⁻¹ = (teichmullerUnit p u)⁻¹ := by
  simp [teichmullerUnit_def]

@[simp]
theorem principalUnit_one : principalUnit p 1 = 1 := by
  simp [principalUnit_def]

@[simp]
theorem principalUnit_mul (u v : ℤ_[p]ˣ) :
    principalUnit p (u * v) = principalUnit p u * principalUnit p v := by
  simp [principalUnit_def]

@[simp]
theorem principalUnit_inv (u : ℤ_[p]ˣ) :
    principalUnit p u⁻¹ = (principalUnit p u)⁻¹ := by
  simp [principalUnit_def]

/-- Continuity of the Teichmüller component map $u \mapsto \omega_{\mathrm{unit}}(u)$. -/
theorem continuous_teichmullerUnit : Continuous (teichmullerUnit p) :=
  continuous_subtype_val.comp (continuous_fst.comp (TauCeti.padicIntUnitsEquivProd p).continuous)

/-- Continuity of the principal-unit projection $u \mapsto \langle u \rangle$. -/
theorem continuous_principalUnit : Continuous (principalUnit p) :=
  continuous_subtype_val.comp (continuous_snd.comp (TauCeti.padicIntUnitsEquivProd p).continuous)

/-- Every $p$-adic unit factors as $u = \omega_{\mathrm{unit}}(u) \langle u \rangle$. -/
theorem teichmullerUnit_mul_principalUnit (u : ℤ_[p]ˣ) :
    teichmullerUnit p u * principalUnit p u = u := by
  have h := TauCeti.padicIntUnitsEquivProd_symm_apply (p := p) (TauCeti.padicIntUnitsEquivProd p u)
  rw [(TauCeti.padicIntUnitsEquivProd p).symm_apply_apply] at h
  exact h.symm

/-- Formula $\langle u \rangle = \omega_{\mathrm{unit}}(u)^{-1} u$. -/
theorem principalUnit_eq_inv_mul (u : ℤ_[p]ˣ) :
    principalUnit p u = (teichmullerUnit p u)⁻¹ * u :=
  eq_inv_mul_of_mul_eq (teichmullerUnit_mul_principalUnit u)

/-- $\langle u \rangle$ lies in the principal unit group $1 + p\mathbb{Z}_p$. -/
theorem principalUnit_mem_unitsPrincipal_one (u : ℤ_[p]ˣ) :
    principalUnit p u ∈ TauCeti.unitsPrincipal p 1 :=
  (TauCeti.padicIntUnitsEquivProd p u).2.2

/-- Ultrametric bound $|\langle u \rangle - 1|_p \le p^{-1}$. -/
theorem norm_principalUnit_sub_one_le (u : ℤ_[p]ˣ) :
    ‖((principalUnit p u : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ := by
  have h := (TauCeti.mem_unitsPrincipal_iff_norm (p := p) (f := 1)).mp
    (principalUnit_mem_unitsPrincipal_one u)
  simpa using h

/-- $\omega_{\mathrm{unit}}(u)^{p-1} = 1$. -/
theorem teichmullerUnit_pow_sub_one (u : ℤ_[p]ˣ) :
    teichmullerUnit p u ^ (p - 1) = 1 := by
  have hmem := (TauCeti.padicIntUnitsEquivProd p u).1.2
  rw [mem_rootsOfUnity] at hmem
  rw [teichmullerUnit_def]
  exact_mod_cast hmem

/-- $\omega_{\mathrm{unit}}(u) \equiv u \pmod{p}$. -/
theorem toZMod_teichmullerUnit (u : ℤ_[p]ˣ) :
    PadicInt.toZMod ((teichmullerUnit p u : ℤ_[p]ˣ) : ℤ_[p]) = PadicInt.toZMod (u : ℤ_[p]) :=
  TauCeti.toZMod_padicIntUnitsEquivProd_apply_fst u

/-- If $u \in 1 + p\mathbb{Z}_p$, then $\omega_{\mathrm{unit}}(u) = 1$. -/
theorem teichmullerUnit_of_mem_unitsPrincipal_one {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) :
    teichmullerUnit p u = 1 := by
  have hsymm : (TauCeti.padicIntUnitsEquivProd p).symm (1, ⟨u, hu⟩) = u := by
    rw [TauCeti.padicIntUnitsEquivProd_symm_apply]
    simp
  have happly : TauCeti.padicIntUnitsEquivProd p u = (1, ⟨u, hu⟩) :=
    (TauCeti.padicIntUnitsEquivProd p).eq_symm_apply.mp hsymm.symm
  simp [teichmullerUnit_def, happly]

/-- If $u \in 1 + p\mathbb{Z}_p$, then $\langle u \rangle = u$. -/
theorem principalUnit_of_mem_unitsPrincipal_one {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) :
    principalUnit p u = u := by
  have h := teichmullerUnit_mul_principalUnit u
  rw [teichmullerUnit_of_mem_unitsPrincipal_one hu, one_mul] at h
  exact h

/-- For an odd prime $p \neq 2$, $\omega_{\mathrm{unit}}(-1) = -1$. -/
theorem teichmullerUnit_neg_one (hp2 : p ≠ 2) :
    teichmullerUnit p (-1 : ℤ_[p]ˣ) = -1 := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  have hdvd : 2 ∣ p - 1 := even_iff_two_dvd.mp (Nat.Odd.sub_odd hp_odd odd_one)
  have hpow : (-1 : ℤ_[p]ˣ) ^ (p - 1) = 1 := by
    rcases hdvd with ⟨k, hk⟩
    rw [hk, pow_mul]
    norm_num
  have hmem : (-1 : ℤ_[p]ˣ) ∈ rootsOfUnity (p - 1) ℤ_[p] := by
    rw [mem_rootsOfUnity]
    exact_mod_cast hpow
  have hsymm : (TauCeti.padicIntUnitsEquivProd p).symm (⟨-1, hmem⟩, 1) = (-1 : ℤ_[p]ˣ) := by
    rw [TauCeti.padicIntUnitsEquivProd_symm_apply]
    simp
  have happly : TauCeti.padicIntUnitsEquivProd p (-1 : ℤ_[p]ˣ) = (⟨-1, hmem⟩, 1) :=
    (TauCeti.padicIntUnitsEquivProd p).eq_symm_apply.mp hsymm.symm
  simp [teichmullerUnit_def, happly]

end TeichmullerDecomposition

/-! ### 2. The Teichmüller character $\omega$ and lifted Dirichlet characters -/

section Characters

/-- Section $(\mathbb{Z}/p\mathbb{Z})^\times \to^* \mathbb{Z}_p^\times$ lifting each residue
modulo $p$ to its $(p-1)$-st Teichmüller root of unity for an odd prime $p \neq 2$. -/
@[expose] def teichmullerZModUnits (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (ZMod p)ˣ →* ℤ_[p]ˣ :=
  (TauCeti.padicUnitsSection p).comp
    (ZMod.unitsMap (by rw [TauCeti.padicUnitsDepth_of_ne_two hp2, pow_one]))

/-- Reducing `teichmullerZModUnits p hp2 d` modulo $p$ recovers
$d \in (\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem unitsToZModPow_one_teichmullerZModUnits {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (d : (ZMod p)ˣ) :
    ZMod.unitsMap (by rw [pow_one]) (PadicInt.unitsToZModPow 1 (teichmullerZModUnits p hp2 d)) =
      d := by
  have hdepth : TauCeti.padicUnitsDepth p = 1 := TauCeti.padicUnitsDepth_of_ne_two hp2
  have hsec := TauCeti.unitsToZModPow_padicUnitsSection (p := p)
    (ZMod.unitsMap (by rw [hdepth, pow_one]) d)
  have hmap := PadicInt.unitsMap_unitsToZModPow (p := p)
    (by rw [hdepth] : p ^ 1 ∣ p ^ TauCeti.padicUnitsDepth p)
    (TauCeti.padicUnitsSection p (ZMod.unitsMap (by rw [hdepth, pow_one]) d))
  rw [hsec] at hmap
  ext
  have hval := congrArg Units.val hmap
  simp only [ZMod.unitsMap_val] at hval
  change ZMod.cast (PadicInt.unitsToZModPow 1
    (TauCeti.padicUnitsSection p (ZMod.unitsMap (by rw [hdepth, pow_one]) d)) : ZMod (p ^ 1)) =
    (d : ZMod p)
  rw [← hval, ZMod.cast_eq_val]
  have h1 : ((d : ZMod p).cast : ZMod (p ^ TauCeti.padicUnitsDepth p)) = ↑((d : ZMod p).val) :=
    ZMod.cast_eq_val _
  have h2 : ((↑((d : ZMod p).val) : ZMod (p ^ TauCeti.padicUnitsDepth p)).cast : ZMod (p ^ 1)) =
      ↑((↑((d : ZMod p).val) : ZMod (p ^ TauCeti.padicUnitsDepth p)).val) :=
    ZMod.cast_eq_val _
  rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast, hdepth, pow_one, ZMod.natCast_mod,
    ZMod.natCast_mod, ZMod.natCast_zmod_val]

/-- Applying `teichmullerZModUnits` to $u \bmod p$ yields `teichmullerUnit p u`. -/
theorem teichmullerZModUnits_unitsToZModPow_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (u : ℤ_[p]ˣ) :
    teichmullerZModUnits p hp2 (ZMod.unitsMap (by rw [pow_one]) (PadicInt.unitsToZModPow 1 u)) =
      teichmullerUnit p u := by
  have hdepth : TauCeti.padicUnitsDepth p = 1 := TauCeti.padicUnitsDepth_of_ne_two hp2
  set d0 : (ZMod p)ˣ := ZMod.unitsMap (by rw [pow_one]) (PadicInt.unitsToZModPow 1 u)
  set t : ℤ_[p]ˣ := teichmullerZModUnits p hp2 d0
  have ht_pow : t ^ (p - 1) = 1 := by
    have htot := TauCeti.padicUnitsSection_pow_totient (p := p)
      (ZMod.unitsMap (by rw [hdepth, pow_one]) d0)
    have hcard : (p ^ TauCeti.padicUnitsDepth p).totient = p - 1 := by
      rw [hdepth, pow_one, Nat.totient_prime Fact.out]
    rwa [hcard] at htot
  have ht_mem : t ∈ rootsOfUnity (p - 1) ℤ_[p] := by
    rw [mem_rootsOfUnity]
    exact_mod_cast ht_pow
  have hquot : t⁻¹ * u ∈ TauCeti.unitsPrincipal p 1 := by
    rw [← TauCeti.unitsToZModPow_eq_one_iff, map_mul, map_inv, inv_mul_eq_one]
    ext
    have h1 := congrArg Units.val (unitsToZModPow_one_teichmullerZModUnits hp2 d0)
    simp only [ZMod.unitsMap_val, d0] at h1
    rw [ZMod.cast_eq_val, ZMod.cast_eq_val] at h1
    have hval_mod := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_of_lt_of_eq (ZMod.val_lt _) (pow_one p)),
      Nat.mod_eq_of_lt (lt_of_lt_of_eq (ZMod.val_lt _) (pow_one p))] at hval_mod
    exact ZMod.val_injective (p ^ 1) hval_mod
  have hsymm : (TauCeti.padicIntUnitsEquivProd p).symm (⟨t, ht_mem⟩, ⟨t⁻¹ * u, hquot⟩) = u := by
    rw [TauCeti.padicIntUnitsEquivProd_symm_apply]
    exact mul_inv_cancel_left t u
  have happly : TauCeti.padicIntUnitsEquivProd p u = (⟨t, ht_mem⟩, ⟨t⁻¹ * u, hquot⟩) :=
    (TauCeti.padicIntUnitsEquivProd p).eq_symm_apply.mp hsymm.symm
  simp [teichmullerUnit_def, happly, t]

/-- The Teichmüller character $\omega : \mathrm{DirichletCharacter}\ K\ p$ for an odd prime
$p \neq 2$ and a normed field $K$ over $\mathbb{Q}_p$. -/
@[expose] def teichmullerChar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] : DirichletCharacter K p :=
  MulChar.ofUnitHom
    ((Units.map (TauCeti.padicIntAlgebraMap p K).toMonoidHom).comp (teichmullerZModUnits p hp2))

/-- Level-$1$ Teichmüller character modulo $p^1$, matching the prime-power modulus convention
`p ^ m`. -/
def teichmullerCharLevelOne (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] : DirichletCharacter K (p ^ 1) :=
  DirichletCharacter.changeLevel (by rw [pow_one]) (teichmullerChar p hp2 K)

/-- Unfolding of `teichmullerCharLevelOne`. -/
theorem teichmullerCharLevelOne_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] :
    teichmullerCharLevelOne p hp2 K =
      DirichletCharacter.changeLevel (by rw [pow_one]) (teichmullerChar p hp2 K) := by
  unfold teichmullerCharLevelOne
  rfl

/-- Value of `teichmullerChar` on the modulo-$p$ reduction of $u \in \mathbb{Z}_p^\times$. -/
theorem teichmullerChar_unit {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] (u : ℤ_[p]ˣ) :
    teichmullerChar p hp2 K
        ((ZMod.unitsMap (by rw [pow_one]) (PadicInt.unitsToZModPow 1 u) : (ZMod p)ˣ) : ZMod p) =
      TauCeti.padicIntAlgebraMap p K (teichmullerUnit p u : ℤ_[p]) := by
  rw [teichmullerChar, MulChar.ofUnitHom_coe]
  simp [teichmullerZModUnits_unitsToZModPow_one hp2 u]

/-- For an odd prime $p \neq 2$, the Teichmüller character $\omega$ is odd: $\omega(-1) = -1$. -/
theorem teichmullerChar_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] :
    teichmullerChar p hp2 K (-1 : ZMod p) = -1 := by
  have h1 : ((ZMod.unitsMap (by rw [pow_one]) (PadicInt.unitsToZModPow 1 (-1 : ℤ_[p]ˣ)) :
      (ZMod p)ˣ) : ZMod p) = (-1 : ZMod p) := by
    rw [ZMod.unitsMap_val, PadicInt.coe_unitsToZModPow_apply]
    simp
  rw [← h1, teichmullerChar_unit, teichmullerUnit_neg_one hp2, Units.val_neg, Units.val_one,
    map_neg, map_one]

/-- For an odd prime $p \neq 2$, `teichmullerCharLevelOne` is odd: $\omega(-1) = -1$. -/
theorem teichmullerCharLevelOne_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] :
    teichmullerCharLevelOne p hp2 K (-1 : ZMod (p ^ 1)) = -1 := by
  rw [teichmullerCharLevelOne_def]
  change DirichletCharacter.changeLevel (by rw [pow_one] : p ∣ p ^ 1)
    (teichmullerChar p hp2 K) ((-1 : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) = -1
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, Units.val_neg, Units.val_one,
    ZMod.cast_neg (by rw [pow_one]), ZMod.cast_one (by rw [pow_one]), teichmullerChar_neg_one]

/-- For an odd prime $p \neq 2$, the Teichmüller character $\omega$ satisfies $\omega \neq 1$. -/
theorem teichmullerChar_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] :
    teichmullerChar p hp2 K ≠ 1 := by
  intro h
  have hneg := congrArg (fun χ : DirichletCharacter K p ↦ χ (-1 : ZMod p)) h
  rw [teichmullerChar_neg_one, MulChar.one_apply isUnit_one.neg] at hneg
  have h2 : algebraMap ℚ_[p] K (2 : ℚ_[p]) = algebraMap ℚ_[p] K 0 := by
    rw [map_ofNat, map_zero]
    linear_combination -hneg
  exact (by norm_num : (2 : ℚ_[p]) ≠ 0) ((algebraMap ℚ_[p] K).injective h2)

/-- Continuous lift of a Dirichlet character $\chi \pmod{p^m}$ to a continuous character
$\mathbb{Z}_p^\times \toₜ^* K$. -/
@[expose] def liftDirichletChar {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type*}
    [Field K] [TopologicalSpace K] (χ : DirichletCharacter K (p ^ m)) : ℤ_[p]ˣ →ₜ* K where
  toMonoidHom := (Units.coeHom K).comp (χ.toUnitHom.comp (PadicInt.unitsToZModPow m).toMonoidHom)
  continuous_toFun := by
    change Continuous ((fun x : (ZMod (p ^ m))ˣ ↦ ((χ.toUnitHom x : Kˣ) : K)) ∘
      PadicInt.unitsToZModPow m)
    exact (continuous_of_discreteTopology (α := (ZMod (p ^ m))ˣ)).comp
      (PadicInt.unitsToZModPow m).continuous

theorem liftDirichletChar_apply {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type*}
    [Field K] [TopologicalSpace K] (χ : DirichletCharacter K (p ^ m)) (u : ℤ_[p]ˣ) :
    liftDirichletChar χ u = χ (PadicInt.unitsToZModPow m u : ZMod (p ^ m)) := by
  change ((Units.coeHom K) (χ.toUnitHom (PadicInt.unitsToZModPow m u)) : K) = _
  rw [Units.coeHom_apply, MulChar.coe_toUnitHom]

@[simp]
theorem liftDirichletChar_one {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type*}
    [Field K] [TopologicalSpace K] (u : ℤ_[p]ˣ) :
    liftDirichletChar (1 : DirichletCharacter K (p ^ m)) u = 1 := by
  rw [liftDirichletChar_apply, MulChar.one_apply (Units.isUnit _)]

/-- Multiplicativity of `liftDirichletChar` in the character argument. -/
theorem liftDirichletChar_mul_apply {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type*}
    [Field K] [TopologicalSpace K] (χ₁ χ₂ : DirichletCharacter K (p ^ m)) (u : ℤ_[p]ˣ) :
    liftDirichletChar (χ₁ * χ₂) u = liftDirichletChar χ₁ u * liftDirichletChar χ₂ u := by
  simp [liftDirichletChar_apply]

/-- Inversion compatibility of `liftDirichletChar` in the character argument. -/
theorem liftDirichletChar_inv_apply {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type*}
    [Field K] [TopologicalSpace K] (χ : DirichletCharacter K (p ^ m)) (u : ℤ_[p]ˣ) :
    liftDirichletChar χ⁻¹ u = (liftDirichletChar χ u)⁻¹ := by
  rw [liftDirichletChar_apply, liftDirichletChar_apply, MulChar.inv_apply,
    Ring.inverse_unit, ← MulChar.coe_toUnitHom, map_inv, Units.val_inv_eq_inv_val,
    MulChar.coe_toUnitHom]

/-- `liftDirichletChar χ` is the trivial character on $\mathbb{Z}_p^\times$ iff $\chi = 1$. -/
theorem liftDirichletChar_eq_one_iff {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type*}
    [Field K] [TopologicalSpace K] (χ : DirichletCharacter K (p ^ m)) :
    liftDirichletChar χ = 1 ↔ χ = 1 := by
  constructor
  · intro h
    ext d
    rcases PadicInt.unitsToZModPow_surjective (p := p) m d with ⟨u, rfl⟩
    have hu := congrArg (fun f : ℤ_[p]ˣ →ₜ* K ↦ f u) h
    simp only [liftDirichletChar_apply, ContinuousMonoidHom.coe_one, Pi.one_apply] at hu
    rw [hu, MulChar.one_apply (Units.isUnit _)]
  · rintro rfl
    ext u
    exact liftDirichletChar_one u

/-- Evaluation of `liftDirichletChar χ` on a natural number $a$ coprime to $p$. -/
theorem liftDirichletChar_natUnit {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type*}
    [Field K] [TopologicalSpace K] (χ : DirichletCharacter K (p ^ m))
    {a : ℕ} (ha : ¬ p ∣ a) :
    liftDirichletChar χ (natUnit ha) = χ (a : ZMod (p ^ m)) := by
  rw [liftDirichletChar_apply, PadicInt.coe_unitsToZModPow_apply, val_natUnit]
  simp

/-- Evaluation of `liftDirichletChar χ` on an integer $c$ not divisible by $p$. -/
theorem liftDirichletChar_intUnit {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type*}
    [Field K] [TopologicalSpace K] (χ : DirichletCharacter K (p ^ m))
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    liftDirichletChar χ (PadicInt.intUnit hc) = χ (c : ZMod (p ^ m)) := by
  rw [liftDirichletChar_apply, PadicInt.coe_unitsToZModPow_apply, PadicInt.val_intUnit]
  simp

/-- Evaluation of `liftDirichletChar χ` at $-1 \in \mathbb{Z}_p^\times$. -/
theorem liftDirichletChar_neg_one {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type*}
    [Field K] [TopologicalSpace K] (χ : DirichletCharacter K (p ^ m)) :
    liftDirichletChar χ (-1 : ℤ_[p]ˣ) = χ (-1 : ZMod (p ^ m)) := by
  rw [liftDirichletChar_apply, PadicInt.coe_unitsToZModPow_apply]
  simp

/-- Lifting a Dirichlet character to $\mathbb{Z}_p^\times$ is invariant under `changeLevel`
along $p^{m_1} \mid p^{m_2}$. -/
theorem liftDirichletChar_changeLevel {p : ℕ} [Fact p.Prime] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {K : Type*} [Field K] [TopologicalSpace K] (χ : DirichletCharacter K (p ^ m₁)) :
    liftDirichletChar (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hm) χ) =
      liftDirichletChar χ := by
  ext u
  rw [liftDirichletChar_apply, liftDirichletChar_apply,
    DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have hmap := congrArg Units.val (PadicInt.unitsMap_unitsToZModPow (Nat.pow_dvd_pow p hm) u)
  simp only [ZMod.unitsMap_val] at hmap
  rw [hmap]

/-- Evaluation of the lifted level-$1$ Teichmüller character on $u \in \mathbb{Z}_p^\times$ equals
the image of `teichmullerUnit p u` in $K$. -/
theorem liftDirichletChar_teichmullerCharLevelOne {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] (u : ℤ_[p]ˣ) :
    liftDirichletChar (teichmullerCharLevelOne p hp2 K) u =
      TauCeti.padicIntAlgebraMap p K (teichmullerUnit p u : ℤ_[p]) := by
  have hdvd : p ∣ p ^ 1 := by rw [pow_one]
  rw [teichmullerCharLevelOne, liftDirichletChar_apply,
    DirichletCharacter.changeLevel_eq_cast_of_dvd (χ := teichmullerChar p hp2 K) hdvd
      (PadicInt.unitsToZModPow 1 u)]
  have hcast :
      (ZMod.cast ((PadicInt.unitsToZModPow 1 u : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) : ZMod p) =
        ((ZMod.unitsMap (by rw [pow_one]) (PadicInt.unitsToZModPow 1 u) : (ZMod p)ˣ) : ZMod p) := by
    rw [ZMod.unitsMap_val]
  rw [hcast, teichmullerChar_unit]

/-- Evaluation of `teichmullerChar` lifted to modulus $p^m$ ($m \ge 1$) on
$u \in \mathbb{Z}_p^\times$. -/
theorem liftDirichletChar_teichmullerChar_changeLevel {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℕ} (hm : 1 ≤ m) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] (u : ℤ_[p]ˣ) :
    liftDirichletChar
        (DirichletCharacter.changeLevel
          (dvd_trans (by rw [pow_one]) (Nat.pow_dvd_pow p hm) : p ∣ p ^ m)
          (teichmullerChar p hp2 K)) u =
      TauCeti.padicIntAlgebraMap p K (teichmullerUnit p u : ℤ_[p]) := by
  have htr :
      DirichletCharacter.changeLevel
          (dvd_trans (by rw [pow_one]) (Nat.pow_dvd_pow p hm) : p ∣ p ^ m)
          (teichmullerChar p hp2 K) =
        DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hm)
          (teichmullerCharLevelOne p hp2 K) := by
    rw [teichmullerCharLevelOne, ← DirichletCharacter.changeLevel_trans]
  rw [htr, liftDirichletChar_changeLevel hm, liftDirichletChar_teichmullerCharLevelOne hp2]

end Characters

/-! ### 3. The $p$-adic power map $\langle u \rangle^s$ and weight character $\psi_{\chi, s}$ -/

section PrincipalPow

variable (p : ℕ) [hp : Fact p.Prime]

variable {p}

private lemma isLogExpConvergent_principalUnit_sub_one (hp2 : p ≠ 2)
    (u : ℤ_[p]ˣ) :
    Padic.IsLogExpConvergent (((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - 1) := by
  refine Padic.isLogExpConvergent_of_norm_le_inv hp2 ?_
  have h := norm_principalUnit_sub_one_le u
  simpa [PadicInt.norm_def] using h

private lemma isRestricted_rescale_exp {x : ℚ_[p]}
    (hx : Padic.IsLogExpConvergent x) :
    (PowerSeries.rescale x (PowerSeries.exp ℚ_[p])).IsRestricted 1 := by
  rw [PowerSeries.isRestricted_iff']
  have hr_lt : (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1))) < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (Fact.out : p.Prime).one_lt) ?_
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      linarith
    exact neg_lt_zero.mpr (div_pos zero_lt_one hp1)
  refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt)
  have hcoeff : PowerSeries.coeff k (PowerSeries.rescale x (PowerSeries.exp ℚ_[p])) =
      x ^ k / (k.factorial : ℚ_[p]) := by
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]
  rw [hcoeff, one_pow, mul_one]
  exact Padic.norm_pow_div_factorial_le_geometric hx k

private lemma evalAt_oneAddPowSeries_add_log
    {au av : ℚ_[p]} (hu : Padic.IsLogExpConvergent au) (hv : Padic.IsLogExpConvergent av)
    (s : ℤ_[p]) :
    (PowerSeries.rescale
        ((Padic.padicLogOneAdd au + Padic.padicLogOneAdd av) * (s : ℚ_[p]))
        (PowerSeries.exp ℚ_[p])).evalAt (1 : ℚ_[p]) =
      (Padic.oneAddPowSeries au).evalAt (s : ℚ_[p]) *
        (Padic.oneAddPowSeries av).evalAt (s : ℚ_[p]) := by
  have hlu : Padic.IsLogExpConvergent (Padic.padicLogOneAdd au * (s : ℚ_[p])) :=
    (Padic.isLogExpConvergent_padicLogOneAdd hu).mul_of_norm_le_one (PadicInt.norm_le_one s)
  have hlv : Padic.IsLogExpConvergent (Padic.padicLogOneAdd av * (s : ℚ_[p])) :=
    (Padic.isLogExpConvergent_padicLogOneAdd hv).mul_of_norm_le_one (PadicInt.norm_le_one s)
  have hmul : PowerSeries.rescale
        ((Padic.padicLogOneAdd au + Padic.padicLogOneAdd av) * (s : ℚ_[p]))
        (PowerSeries.exp ℚ_[p]) =
      PowerSeries.rescale (Padic.padicLogOneAdd au * (s : ℚ_[p])) (PowerSeries.exp ℚ_[p]) *
        PowerSeries.rescale (Padic.padicLogOneAdd av * (s : ℚ_[p])) (PowerSeries.exp ℚ_[p]) := by
    rw [add_mul, PowerSeries.exp_mul_exp_eq_exp_add]
  have heval := (isRestricted_rescale_exp hlu).evalAt_mul (isRestricted_rescale_exp hlv)
    (b := (1 : ℚ_[p])) (by simp)
  rw [← hmul] at heval
  have hres (a : ℚ_[p]) :
      (PowerSeries.rescale (Padic.padicLogOneAdd a * (s : ℚ_[p]))
        (PowerSeries.exp ℚ_[p])).evalAt (1 : ℚ_[p]) =
      (Padic.oneAddPowSeries a).evalAt (s : ℚ_[p]) := by
    have hser : PowerSeries.rescale (Padic.padicLogOneAdd a * (s : ℚ_[p]))
        (PowerSeries.exp ℚ_[p]) =
        PowerSeries.rescale (s : ℚ_[p]) (Padic.oneAddPowSeries a) := by
      ext k
      simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Padic.coeff_oneAddPowSeries,
        mul_pow, div_eq_mul_inv]
      ring
    rw [hser, PowerSeries.evalAt_rescale, smul_eq_mul, mul_one]
  rw [heval, hres au, hres av]

variable (p)

/-- $p$-adic exponentiation $\langle u \rangle^s \in K$ for $u \in \mathbb{Z}_p^\times$ and
$s \in \mathbb{Q}_p$ (convergent and locally analytic on the closed unit disc $|s|_p \le 1$),
defined via Cassels' restricted binomial power series
`(Padic.oneAddPowSeries (⟨u⟩ - 1)).evalAt s`. -/
def principalPowPadic {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (u : ℤ_[p]ˣ) (s : ℚ_[p]) : K :=
  algebraMap ℚ_[p] K
    ((Padic.oneAddPowSeries (((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - 1)).evalAt s)

/-- $p$-adic exponentiation $\langle u \rangle^s \in K$ for $u \in \mathbb{Z}_p^\times$ and
$s \in \mathbb{Z}_p$. -/
def principalPow {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (u : ℤ_[p]ˣ) (s : ℤ_[p]) : K :=
  principalPowPadic p u (s : ℚ_[p])

variable {p}

theorem principalPowPadic_def {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (u : ℤ_[p]ˣ) (s : ℚ_[p]) :
    principalPowPadic p (K := K) u s =
      algebraMap ℚ_[p] K
        ((Padic.oneAddPowSeries (((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - 1)).evalAt s) := by
  rfl

theorem principalPow_eq_principalPowPadic {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (u : ℤ_[p]ˣ) (s : ℤ_[p]) :
    principalPow p (K := K) u s = principalPowPadic p u (s : ℚ_[p]) := by
  rfl

@[simp]
theorem principalPow_zero {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] (u : ℤ_[p]ˣ) :
    principalPow p (K := K) u 0 = 1 := by
  rw [principalPow, principalPowPadic, PadicInt.coe_zero, Padic.evalAt_oneAddPowSeries_zero,
    map_one]

/-- At $s = 1$, $\langle u \rangle^1 = \langle u \rangle$ in $K$. -/
theorem principalPow_one (hp2 : p ≠ 2) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (u : ℤ_[p]ˣ) :
    principalPow p (K := K) u 1 =
      TauCeti.padicIntAlgebraMap p K ((principalUnit p u : ℤ_[p]ˣ) : ℤ_[p]) := by
  have ha := isLogExpConvergent_principalUnit_sub_one hp2 u
  rw [principalPow, principalPowPadic, PadicInt.coe_one, Padic.evalAt_oneAddPowSeries_one ha,
    add_sub_cancel, TauCeti.padicIntAlgebraMap_apply]

/-- Additivity in the exponent:
$\langle u \rangle^{s + t} = \langle u \rangle^s \langle u \rangle^t$. -/
theorem principalPow_add (hp2 : p ≠ 2) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (u : ℤ_[p]ˣ) (s t : ℤ_[p]) :
    principalPow p (K := K) u (s + t) = principalPow p u s * principalPow p u t := by
  have ha := isLogExpConvergent_principalUnit_sub_one hp2 u
  rw [principalPow, principalPowPadic, PadicInt.coe_add,
    Padic.evalAt_oneAddPowSeries_add ha (PadicInt.norm_le_one s) (PadicInt.norm_le_one t),
    map_mul]
  rfl

/-- Negation in the exponent: $\langle u \rangle^{-s} = (\langle u \rangle^s)^{-1}$. -/
theorem principalPow_neg (hp2 : p ≠ 2) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (u : ℤ_[p]ˣ) (s : ℤ_[p]) :
    principalPow p (K := K) u (-s) = (principalPow p u s)⁻¹ := by
  have ha := isLogExpConvergent_principalUnit_sub_one hp2 u
  rw [principalPow, principalPowPadic, PadicInt.coe_neg,
    Padic.evalAt_oneAddPowSeries_neg ha (PadicInt.norm_le_one s), map_inv₀]
  rfl

/-- Compatibility of `principalPow` with integer powers $n \in \mathbb{Z}$. -/
theorem principalPow_zpow (hp2 : p ≠ 2) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (u : ℤ_[p]ˣ) (n : ℤ) :
    principalPow p (K := K) u (n : ℤ_[p]) =
      (TauCeti.padicIntAlgebraMap p K ((principalUnit p u : ℤ_[p]ˣ) : ℤ_[p])) ^ n := by
  have ha := isLogExpConvergent_principalUnit_sub_one hp2 u
  rw [principalPow, principalPowPadic, PadicInt.coe_intCast,
    Padic.evalAt_oneAddPowSeries_zpow ha n, add_sub_cancel, map_zpow₀,
    TauCeti.padicIntAlgebraMap_apply]

/-- Compatibility of `principalPow` with natural-number powers $n \in \mathbb{N}$. -/
theorem principalPow_natCast (hp2 : p ≠ 2) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (u : ℤ_[p]ˣ) (n : ℕ) :
    principalPow p (K := K) u (n : ℤ_[p]) =
      (TauCeti.padicIntAlgebraMap p K ((principalUnit p u : ℤ_[p]ˣ) : ℤ_[p])) ^ n := by
  simpa using principalPow_zpow hp2 (K := K) u (n : ℤ)

/-- Every $p$-adic power $\langle u \rangle^s$ ($u \in \mathbb{Z}_p^\times$, $s \in \mathbb{Z}_p$)
has unit norm $\|\langle u \rangle^s\| = 1$. -/
theorem norm_principalPow_eq_one (hp2 : p ≠ 2) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (u : ℤ_[p]ˣ) (s : ℤ_[p]) :
    ‖principalPow p (K := K) u s‖ = 1 := by
  have ha := isLogExpConvergent_principalUnit_sub_one hp2 u
  rw [principalPow, principalPowPadic, norm_algebraMap',
    Padic.norm_evalAt_oneAddPowSeries_eq_one ha (PadicInt.norm_le_one s)]

/-- Exact ultrametric distance to $1$:
$\|\langle u \rangle^s - 1\| = \|\langle u \rangle - 1\|_p \cdot \|s\|_p$. -/
theorem norm_principalPow_sub_one_eq (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (u : ℤ_[p]ˣ) (s : ℤ_[p]) :
    ‖principalPow p (K := K) u s - 1‖ =
      ‖((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - 1‖ * ‖(s : ℚ_[p])‖ := by
  have ha := isLogExpConvergent_principalUnit_sub_one hp2 u
  have h1 : principalPow p (K := K) u s - 1 = algebraMap ℚ_[p] K
      ((Padic.oneAddPowSeries (((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - 1)).evalAt (s : ℚ_[p]) -
        1) := by
    rw [map_sub, map_one]
    rfl
  rw [h1, norm_algebraMap',
    Padic.norm_evalAt_oneAddPowSeries_sub_one_eq ha (PadicInt.norm_le_one s)]

/-- Multiplicativity in the base unit:
$\langle u v \rangle^s = \langle u \rangle^s \langle v \rangle^s$. -/
theorem principalPow_mul (hp2 : p ≠ 2) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (u v : ℤ_[p]ˣ) (s : ℤ_[p]) :
    principalPow p (K := K) (u * v) s = principalPow p u s * principalPow p v s := by
  have hu := isLogExpConvergent_principalUnit_sub_one hp2 u
  have hv := isLogExpConvergent_principalUnit_sub_one hp2 v
  set au : ℚ_[p] := ((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - 1
  set av : ℚ_[p] := ((principalUnit p v : ℤ_[p]ˣ) : ℚ_[p]) - 1
  have huv_eq : ((principalUnit p (u * v) : ℤ_[p]ˣ) : ℚ_[p]) - 1 = au + av + au * av := by
    rw [principalUnit_mul, Units.val_mul, PadicInt.coe_mul]
    dsimp only [au, av]
    ring
  have hlog : Padic.padicLogOneAdd (au + av + au * av) =
      Padic.padicLogOneAdd au + Padic.padicLogOneAdd av :=
    Padic.padicLogOneAdd_add_mul hu hv
  rw [principalPow, principalPowPadic, principalPow, principalPowPadic, principalPow,
    principalPowPadic, ← map_mul]
  congr 1
  have heval1 : (Padic.oneAddPowSeries (au + av + au * av)).evalAt (s : ℚ_[p]) =
      (PowerSeries.rescale (s : ℚ_[p]) (Padic.oneAddPowSeries (au + av + au * av))).evalAt
        (1 : ℚ_[p]) := by
    rw [PowerSeries.evalAt_rescale, smul_eq_mul, mul_one]
  have hser2 : PowerSeries.rescale (s : ℚ_[p]) (Padic.oneAddPowSeries (au + av + au * av)) =
      PowerSeries.rescale ((Padic.padicLogOneAdd au + Padic.padicLogOneAdd av) * (s : ℚ_[p]))
        (PowerSeries.exp ℚ_[p]) := by
    ext k
    simp [Padic.coeff_oneAddPowSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, hlog,
      mul_pow, div_eq_mul_inv]
    ring
  rw [huv_eq, heval1, hser2, evalAt_oneAddPowSeries_add_log hu hv s]

/-- At the identity unit $1 \in \mathbb{Z}_p^\times$, $\langle 1 \rangle^s = 1$. -/
theorem principalPow_one_unit (hp2 : p ≠ 2) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (s : ℤ_[p]) :
    principalPow p (K := K) 1 s = 1 := by
  have h := principalPow_mul hp2 (K := K) 1 1 s
  rw [one_mul] at h
  have hne : principalPow p (K := K) 1 s ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_principalPow_eq_one hp2]
    exact one_ne_zero
  exact mul_right_cancel₀ hne (by simpa [one_mul] using h.symm)

/-- Continuity of $u \mapsto \langle u \rangle^s$ on $\mathbb{Z}_p^\times$ for fixed
$s \in \mathbb{Z}_p$. -/
theorem continuous_principalPow (hp2 : p ≠ 2) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (s : ℤ_[p]) :
    Continuous fun u : ℤ_[p]ˣ ↦ principalPow p (K := K) u s := by
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀
    (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p))
  have hopen : IsOpen ((fun u : ℤ_[p]ˣ ↦ u₀⁻¹ * u) ⁻¹' (TauCeti.unitsPrincipal p (N + 1))) :=
    (TauCeti.isOpen_unitsPrincipal p (N + 1)).preimage (continuous_const.mul continuous_id)
  have hmem : u₀ ∈ (fun u : ℤ_[p]ˣ ↦ u₀⁻¹ * u) ⁻¹' (TauCeti.unitsPrincipal p (N + 1)) := by
    simp
  rw [eventually_nhds_iff]
  refine ⟨(fun u : ℤ_[p]ˣ ↦ u₀⁻¹ * u) ⁻¹' (TauCeti.unitsPrincipal p (N + 1)),
    fun u hquot_mem ↦ ?_, hopen, hmem⟩
  have hquot_one : u₀⁻¹ * u ∈ TauCeti.unitsPrincipal p 1 :=
    TauCeti.unitsPrincipal_antitone p (by omega : 1 ≤ N + 1) hquot_mem
  have hprin_eq : principalUnit p (u₀⁻¹ * u) = u₀⁻¹ * u :=
    principalUnit_of_mem_unitsPrincipal_one hquot_one
  have hnorm_quot : ‖((principalUnit p (u₀⁻¹ * u) : ℤ_[p]ˣ) : ℚ_[p]) - 1‖ ≤
      (p : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) := by
    have hnorm' := (TauCeti.mem_unitsPrincipal_iff_norm (p := p) (f := N + 1)).mp hquot_mem
    rw [hprin_eq]
    simpa [PadicInt.norm_def] using hnorm'
  have hdiff : principalPow p (K := K) u s - principalPow p u₀ s =
      principalPow p u₀ s * (principalPow p (u₀⁻¹ * u) s - 1) := by
    have hmul := principalPow_mul hp2 (K := K) u₀ (u₀⁻¹ * u) s
    rw [mul_inv_cancel_left] at hmul
    rw [hmul, mul_sub, mul_one]
  rw [dist_eq_norm, hdiff, norm_mul, norm_principalPow_eq_one hp2, one_mul,
    norm_principalPow_sub_one_eq hp2]
  calc
    ‖((principalUnit p (u₀⁻¹ * u) : ℤ_[p]ˣ) : ℚ_[p]) - 1‖ * ‖(s : ℚ_[p])‖
      ≤ (p : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) * 1 :=
        mul_le_mul hnorm_quot (PadicInt.norm_le_one s) (norm_nonneg _) (by positivity)
    _ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
        rw [mul_one]
        exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)
    _ = ((p : ℝ)⁻¹) ^ N := by
        rw [zpow_neg, zpow_natCast, inv_pow]
    _ < ε := hN

/-- Continuous character $u \mapsto \langle u \rangle^s$ in $\mathbb{Z}_p^\times \toₜ^* K$. -/
@[expose] def principalPowHom (hp2 : p ≠ 2) (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]
    (s : ℤ_[p]) : ℤ_[p]ˣ →ₜ* K where
  toFun u := principalPow p u s
  map_one' := principalPow_one_unit hp2 s
  map_mul' u v := principalPow_mul hp2 u v s
  continuous_toFun := continuous_principalPow hp2 s

theorem principalPowHom_apply (hp2 : p ≠ 2) (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]
    (s : ℤ_[p]) (u : ℤ_[p]ˣ) :
    principalPowHom hp2 K s u = principalPow p u s := rfl

/-- For any restricted power series $f \in \mathbb{Q}_p\llbracket X \rrbracket$ of radius $1$,
evaluation $s \mapsto f(s)$ is analytic on the closed unit disc $\mathbb{Z}_p \subset \mathbb{Q}_p$.
-/
theorem analyticOnNhd_evalAt_of_isRestricted {f : PowerSeries ℚ_[p]}
    (hf : f.IsRestricted 1) :
    AnalyticOnNhd ℚ_[p] f.evalAt (Metric.closedBall (0 : ℚ_[p]) 1) := by
  intro s₀ hs₀
  have hs₀' : ‖s₀‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hs₀
  set c : ℕ → ℚ_[p] := fun k ↦ (PowerSeries.hasseDeriv k f).evalAt s₀
  set P : FormalMultilinearSeries ℚ_[p] ℚ_[p] ℚ_[p] :=
    FormalMultilinearSeries.ofScalars ℚ_[p] c
  have hball : HasFPowerSeriesOnBall f.evalAt P s₀ 1 := by
    refine
      { r_le := ?_
        r_pos := zero_lt_one
        hasSum := ?_ }
    · refine P.le_radius_of_tendsto (r := 1) (l := 0) ?_
      have htaylor : (PowerSeries.taylor s₀ f).IsRestricted 1 := hf.taylor hs₀'
      have htend := htaylor.tendsto_smul_pow (b := (1 : ℚ_[p])) (by simp)
      rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero] at htend
      refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) htend
      have hpi : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[p] k ℚ_[p]‖ ≤ 1 := by
        refine (ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[p] k ℚ_[p]).opNorm_le_bound
          (zero_le_one : (0 : ℝ) ≤ 1) fun m ↦ ?_
        rw [ContinuousMultilinearMap.mkPiAlgebraFin_apply, one_mul]
        have hprod : ‖∏ i : Fin k, m i‖ = ∏ i : Fin k, ‖m i‖ := by
          induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.prod_insert ha, norm_mul, ih]
        rw [← hprod]
        exact le_of_eq (congrArg norm List.prod_ofFn)
      have hnormP : ‖P k‖ ≤ ‖c k‖ := by
        dsimp only [P, FormalMultilinearSeries.ofScalars]
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) hpi
      simpa [c, PowerSeries.coeff_taylor] using hnormP
    · intro y hy
      have hy' : ‖y‖ ≤ 1 := by
        have h1 : ENNReal.ofReal ‖y‖ ≤ 1 :=
          (ofReal_norm y).trans_le (by simpa using (Metric.mem_eball.mp hy).le)
        exact ENNReal.ofReal_le_one.mp h1
      simpa [P, c, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_comm,
        mul_comm] using hf.hasSum_taylor hs₀' hy'
  exact hball.analyticAt

/-- For each $u \in \mathbb{Z}_p^\times$, the map $s \mapsto \langle u \rangle^s \in K$ is
analytic on the closed unit disc $\mathbb{Z}_p \subset \mathbb{Q}_p$. -/
theorem analyticOnNhd_principalPowPadic (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (u : ℤ_[p]ˣ) :
    AnalyticOnNhd ℚ_[p] (principalPowPadic p (K := K) u) (Metric.closedBall (0 : ℚ_[p]) 1) := by
  have ha := isLogExpConvergent_principalUnit_sub_one hp2 u
  have hbase := analyticOnNhd_evalAt_of_isRestricted (Padic.isRestricted_one_oneAddPowSeries ha)
  let L : ℚ_[p] →L[ℚ_[p]] K :=
    (Algebra.linearMap ℚ_[p] K).mkContinuous 1 fun x ↦ by
      simp [norm_algebraMap']
  intro s₀ hs₀
  exact (L.analyticAt _).comp (hbase s₀ hs₀)

end PrincipalPow

/-! ### 4. The weight character $\psi_{\chi, s}(u) = \chi(u)\langle u \rangle^{1-s}$ -/

section WeightCharacter

/-- The continuous character $\psi_{\chi, s}(u) = \chi(u)\langle u \rangle^{1-s}$ in
$\mathbb{Z}_p^\times \toₜ^* K$, related to the integrand character by
$\psi_{\chi, s}(u) u^{-1} = \chi\omega^{-1}(u)\langle u \rangle^{-s}$. -/
@[expose] def weightCharacter (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) : ℤ_[p]ˣ →ₜ* K where
  toFun u := liftDirichletChar χ u * principalPow p u (1 - s)
  map_one' := by
    rw [map_one, principalPow_one_unit hp2, mul_one]
  map_mul' u v := by
    rw [map_mul, principalPow_mul hp2]
    ring
  continuous_toFun :=
    (liftDirichletChar χ).continuous.mul (continuous_principalPow hp2 (1 - s))

theorem weightCharacter_apply {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) (u : ℤ_[p]ˣ) :
    weightCharacter p hp2 χ s u = liftDirichletChar χ u * principalPow p u (1 - s) := rfl

/-- `weightCharacter` is invariant under `DirichletCharacter.changeLevel` along
$p^{m_1} \mid p^{m_2}$. -/
theorem weightCharacter_changeLevel {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m₁)) (s : ℤ_[p]) :
    weightCharacter p hp2 (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hm) χ) s =
      weightCharacter p hp2 χ s := by
  ext u
  rw [weightCharacter_apply, weightCharacter_apply, liftDirichletChar_changeLevel hm]

/-- Decomposition $\psi_{\chi, s}(u) = \chi(u)\omega(u)^{-1}\langle u \rangle^{-s} \cdot u$
for any Dirichlet character $\chi$ modulo $p^m$ ($m \ge 0$). -/
theorem weightCharacter_eq_teichmuller_twist {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) (u : ℤ_[p]ˣ) :
    weightCharacter p hp2 χ s u =
      liftDirichletChar χ u *
        (liftDirichletChar (teichmullerCharLevelOne p hp2 K) u)⁻¹ *
        principalPow p u (-s) *
        TauCeti.padicIntAlgebraMap p K (u : ℤ_[p]) := by
  have h1s : (1 - s : ℤ_[p]) = 1 + (-s) := sub_eq_add_neg 1 s
  rw [weightCharacter_apply, h1s, principalPow_add hp2, principalPow_one hp2]
  have hdecomp : TauCeti.padicIntAlgebraMap p K (u : ℤ_[p]) =
      TauCeti.padicIntAlgebraMap p K (teichmullerUnit p u : ℤ_[p]) *
        TauCeti.padicIntAlgebraMap p K ((principalUnit p u : ℤ_[p]ˣ) : ℤ_[p]) := by
    rw [← map_mul, ← Units.val_mul, teichmullerUnit_mul_principalUnit]
  have hne : TauCeti.padicIntAlgebraMap p K (teichmullerUnit p u : ℤ_[p]) ≠ 0 := by
    rw [TauCeti.padicIntAlgebraMap_apply, map_ne_zero]
    exact PadicInt.coe_ne_zero.mpr (Units.ne_zero _)
  rw [liftDirichletChar_teichmullerCharLevelOne hp2 u, hdecomp]
  field_simp [hne]

/-- Specialization at $s = 1 - k$ ($k \in \mathbb{N}$) for any $m \ge 0$:
$\psi_{\chi, 1-k}(u) = \chi(u)\omega(u)^{-k} u^k$. -/
theorem weightCharacter_one_sub_nat {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (k : ℕ) (u : ℤ_[p]ˣ) :
    weightCharacter p hp2 χ (1 - (k : ℤ_[p])) u =
      liftDirichletChar χ u *
        ((liftDirichletChar (teichmullerCharLevelOne p hp2 K) u)⁻¹) ^ k *
        TauCeti.padicIntAlgebraMap p K ((u : ℤ_[p]) ^ k) := by
  rw [weightCharacter_apply, sub_sub_cancel, principalPow_natCast hp2,
    liftDirichletChar_teichmullerCharLevelOne hp2 u]
  have hdecomp : TauCeti.padicIntAlgebraMap p K ((u : ℤ_[p]) ^ k) =
      (TauCeti.padicIntAlgebraMap p K (teichmullerUnit p u : ℤ_[p])) ^ k *
        (TauCeti.padicIntAlgebraMap p K ((principalUnit p u : ℤ_[p]ˣ) : ℤ_[p])) ^ k := by
    rw [map_pow, ← mul_pow, ← map_mul, ← Units.val_mul, teichmullerUnit_mul_principalUnit]
  have hne : TauCeti.padicIntAlgebraMap p K (teichmullerUnit p u : ℤ_[p]) ≠ 0 := by
    rw [TauCeti.padicIntAlgebraMap_apply, map_ne_zero]
    exact PadicInt.coe_ne_zero.mpr (Units.ne_zero _)
  rw [hdecomp]
  calc
    liftDirichletChar χ u *
        (TauCeti.padicIntAlgebraMap p K ((principalUnit p u : ℤ_[p]ˣ) : ℤ_[p])) ^ k =
      liftDirichletChar χ u *
        (((TauCeti.padicIntAlgebraMap p K (teichmullerUnit p u : ℤ_[p]))⁻¹ *
          TauCeti.padicIntAlgebraMap p K (teichmullerUnit p u : ℤ_[p])) ^ k) *
        (TauCeti.padicIntAlgebraMap p K ((principalUnit p u : ℤ_[p]ˣ) : ℤ_[p])) ^ k := by
      rw [inv_mul_cancel₀ hne, one_pow, mul_one]
    _ = liftDirichletChar χ u *
          ((TauCeti.padicIntAlgebraMap p K (teichmullerUnit p u : ℤ_[p]))⁻¹) ^ k *
          ((TauCeti.padicIntAlgebraMap p K (teichmullerUnit p u : ℤ_[p])) ^ k *
            (TauCeti.padicIntAlgebraMap p K ((principalUnit p u : ℤ_[p]ˣ) : ℤ_[p])) ^ k) := by
      rw [mul_pow]
      ring

/-- Triviality criterion: $\psi_{\chi, s} = 1$ if and only if $\chi = 1$ and $s = 1$. -/
theorem weightCharacter_eq_one_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) :
    weightCharacter p hp2 χ s = 1 ↔ χ = 1 ∧ s = 1 := by
  constructor
  · intro h
    let c : ℤ_[p]ˣ := AbstractMeasure.oneAddPUnit p
    have hc_mem : c ∈ TauCeti.unitsPrincipal p 1 := by
      rw [TauCeti.mem_unitsPrincipal_iff_norm]
      have hval : ((c : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (p : ℤ_[p]) := by
        rw [AbstractMeasure.val_oneAddPUnit]
        ring
      rw [hval]
      simp
    have hc_prin : principalUnit p c = c := principalUnit_of_mem_unitsPrincipal_one hc_mem
    have hc_ord : (PadicInt.unitsToZModPow m c) ^ (p ^ m) = 1 := by
      have hpow_mem : c ^ (p ^ m) ∈ TauCeti.unitsPrincipal p m :=
        TauCeti.unitsPrincipal_antitone p (by omega : m ≤ 1 + m)
          (TauCeti.pow_pow_mem_unitsPrincipal (p := p) zero_lt_one hc_mem m)
      rw [← map_pow, TauCeti.unitsToZModPow_eq_one_iff]
      exact hpow_mem
    have hpow_c : principalPow p (K := K) c ((p ^ m : ℕ) * (1 - s)) = 1 := by
      have hc_val := congrArg (fun f : ℤ_[p]ˣ →ₜ* K ↦ f c) h
      rw [weightCharacter_apply] at hc_val
      change liftDirichletChar χ c * principalPow p c (1 - s) = 1 at hc_val
      have hpow1 := congrArg (fun x : K ↦ x ^ (p ^ m)) hc_val
      rw [mul_pow, one_pow] at hpow1
      have hchi_pow : (liftDirichletChar χ c) ^ (p ^ m) = 1 := by
        rw [liftDirichletChar_apply, ← map_pow, ← Units.val_pow_eq_pow_val, hc_ord,
          Units.val_one, map_one]
      rw [hchi_pow, one_mul] at hpow1
      have hpow2 : (principalPow p (K := K) c (1 - s)) ^ (p ^ m) =
          principalPow p (K := K) c ((p ^ m : ℕ) * (1 - s)) := by
        induction p ^ m with
        | zero => simp [principalPow_zero]
        | succ n ih =>
          rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, principalPow_add hp2]
      rwa [hpow2] at hpow1
    have hnorm0 : ‖principalPow p (K := K) c ((p ^ m : ℕ) * (1 - s)) - 1‖ = 0 := by
      rw [hpow_c, sub_self, norm_zero]
    have hp_val : ((c : ℤ_[p]ˣ) : ℚ_[p]) - 1 = (p : ℚ_[p]) := by
      have hval : ((c : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (p : ℤ_[p]) := by
        rw [AbstractMeasure.val_oneAddPUnit]
        ring
      have hq := congrArg (algebraMap ℤ_[p] ℚ_[p]) hval
      simpa using hq
    rw [norm_principalPow_sub_one_eq hp2, hc_prin, hp_val, PadicInt.coe_mul,
      PadicInt.coe_natCast, norm_mul] at hnorm0
    have hp_ne : ‖(p : ℚ_[p])‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hpm_ne : ‖((p ^ m : ℕ) : ℚ_[p])‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero m (Fact.out : p.Prime).ne_zero))
    have h1s_norm : ‖((1 - s : ℤ_[p]) : ℚ_[p])‖ = 0 := by
      rcases mul_eq_zero.mp hnorm0 with h1 | h23
      · exact absurd h1 hp_ne
      · rcases mul_eq_zero.mp h23 with h2 | h3
        · exact absurd h2 hpm_ne
        · exact h3
    have hs1 : s = 1 := by
      have h1s0 : (1 - s : ℤ_[p]) = 0 :=
        PadicInt.coe_eq_zero.mp (norm_eq_zero.mp h1s_norm)
      exact (sub_eq_zero.mp h1s0).symm
    refine ⟨?_, hs1⟩
    rw [← liftDirichletChar_eq_one_iff]
    ext u
    have hu := congrArg (fun f : ℤ_[p]ˣ →ₜ* K ↦ f u) h
    rw [weightCharacter_apply, hs1, sub_self, principalPow_zero, mul_one] at hu
    exact hu
  · rintro ⟨rfl, rfl⟩
    ext u
    rw [weightCharacter_apply, sub_self, principalPow_zero, mul_one, liftDirichletChar_one]
    rfl

end WeightCharacter

end Papers.arxiv_2012_15271
