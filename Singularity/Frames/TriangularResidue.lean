/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CodimWitness
import Singularity.Frames.CubeRegionExpansion

/-!
# Triangular witnesses of residue independence

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. It gives three general facts for the witnesses of a ball tube where the amount of the ball is a unit (`Singularity.LinkFrame.BallTube.codimLEAtPoint_of_isUnit`).

## Main results

* `Singularity.MvPowerSeries.homResidueIndep_of_triangular`: series with a unit coefficient at their own variable, and coefficients in the maximal ideal at the variables of the earlier series, give residue independent quotients.
* `Singularity.LinkFrame.residueIndep_of_triangular`: the same at a point of a link frame.
* `Singularity.LinkFrame.iterCoeff_mem_of_fixed`: an element moved by one flow of a chain has iterated coefficient `0` at every index with a positive entry at another flow.
* `Singularity.LinkFrame.coeff_normalizedExpansion`: the coefficient of a normalized expansion.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R] [IsLocalRing R]

/-- **Triangular quotients.** Let `H_l` have a unit coefficient at the variable `v_l`, and for `l < l'` let the coefficients of `H_l'` at the monomials in `v_l` lie in the maximal ideal. Then the quotients `H_l / 1` are residue independent. -/
theorem homResidueIndep_of_triangular : ∀ {s : ℕ} (H : Fin s → _root_.MvPowerSeries σ R)
    (v : Fin s → σ), (∀ l, IsUnit (_root_.MvPowerSeries.coeff (Finsupp.single (v l) 1) (H l))) →
    (∀ l l', l < l' → ∀ d : σ →₀ ℕ, d (v l) ≠ 0 →
      _root_.MvPowerSeries.coeff d (H l') ∈ maximalIdeal R) →
    HomResidueIndep H (fun _ => 1)
  | 0, H, _, _, _ => HomResidueIndep.zero H _
  | s + 1, H, v, hu, ht => by
    classical
    have hG : ∀ (i : Fin s) (d : σ →₀ ℕ), d (v 0) ≠ 0 →
        _root_.MvPowerSeries.coeff d ((fun _ => 1 : Fin s → _root_.MvPowerSeries σ R) i) ∈
          maximalIdeal R := fun _ d hd => by
      have hd0 : d ≠ 0 := fun h0 => hd (by rw [h0, Finsupp.coe_zero, Pi.zero_apply])
      rw [_root_.MvPowerSeries.coeff_one, ite_eq_right hd0]
      exact zero_mem _
    have h := (homResidueIndep_of_triangular (Fin.tail H) (Fin.tail v) (fun l => hu l.succ)
      fun l l' hl => ht l.succ l'.succ (Fin.succ_lt_succ_iff.2 hl)).cons (V := (· = v 0))
      (fun i d ⟨s', hs', hd⟩ => by
        obtain rfl : s' = v 0 := hs'
        exact ⟨ht 0 i.succ (Fin.succ_pos i) d hd, hG i d hd⟩)
      ⟨Finsupp.single (v 0) 1, ⟨v 0, rfl, by simp⟩, hu 0⟩
    have h1 : (Fin.cons 1 (fun _ => 1) : Fin (s + 1) → _root_.MvPowerSeries σ R) = fun _ => 1 :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    rwa [Fin.cons_self_tail, h1] at h

end MvPowerSeries

namespace LinkFrame

section Fixed

variable {K : Type*} [CommRing K]

/-- **An element moved by one flow.** Let the flows `θ_i`, `i ≠ j`, fix every element of a set `S` containing `0`, and let `x ∈ S` have `θ_j(x)` with coefficients in `S`. Then the iterated coefficients of `x` lie in `S`, and vanish at every index with a positive entry off `j`. -/
theorem iterCoeff_mem_of_fixed {S : Set K} (hS : (0 : K) ∈ S) :
    ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)) (j : Fin r),
    (∀ i, i ≠ j → ∀ v ∈ S, θ i v = PowerSeries.C v) → ∀ {x : K}, x ∈ S →
    (∀ m, PowerSeries.coeff m (θ j x) ∈ S) → ∀ β : Fin r → ℕ,
    iterCoeff θ β x ∈ S ∧ ((∃ i, i ≠ j ∧ β i ≠ 0) → iterCoeff θ β x = 0)
  | 0, _, j, _, _, _, _, _ => j.elim0
  | r + 1, θ, j, hfix, x, hx, hj, β => by
    show PowerSeries.coeff (β 0) (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail β) x)) ∈ S ∧
      ((∃ i, i ≠ j ∧ β i ≠ 0) →
        PowerSeries.coeff (β 0) (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail β) x)) = 0)
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · rw [iterCoeff_of_forall_eq_C (Fin.tail θ) (fun i => hfix i.succ (Fin.succ_ne_zero i) x hx)
        (Fin.tail β)]
      by_cases ht : Fin.tail β = 0
      · rw [ite_eq_left ht]
        refine ⟨hj _, fun ⟨i, hi, hβ⟩ => absurd ?_ hβ⟩
        obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
        · exact absurd rfl hi
        · exact congrFun ht i
      · rw [ite_eq_right ht, map_zero, map_zero]
        exact ⟨hS, fun _ => rfl⟩
    · obtain ⟨hv, hz⟩ := iterCoeff_mem_of_fixed hS (Fin.tail θ) j
        (fun i hi => hfix i.succ fun h => hi (Fin.succ_injective _ h)) hx hj (Fin.tail β)
      rw [hfix 0 (Fin.succ_ne_zero j).symm _ hv, PowerSeries.coeff_C]
      refine ⟨by split_ifs; exacts [hv, hS], fun ⟨i, hi, hβ⟩ => ?_⟩
      obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · exact ite_eq_right hβ
      · rw [hz ⟨i, fun h => hi (congrArg Fin.succ h), hβ⟩, ite_self]

end Fixed

variable {k : Type u} [Field k]

/-- **Triangular quotients at a point.** Let the series `F_l` have coefficients in `𝒪_{X,z}`, a unit of `𝒪_{X,z}` as coefficient at the variable `v_l`, and coefficient `0` at every monomial in the variable `v_l'` of an earlier series. Then the quotients `F_l / 1` are residue independent at `z`. -/
theorem residueIndep_of_triangular {B : LinkFrame.{u} k} {z : B.X} {ρ : ℕ}
    (F : Fin ρ → MvPowerSeries (Fin B.rank ⊕ Fin B.chainLength) B.X.functionField)
    (v : Fin ρ → Fin B.rank ⊕ Fin B.chainLength)
    (hF : ∀ l d, ∃ g : B.X.presheaf.stalk z, algebraMap _ _ g = MvPowerSeries.coeff d (F l))
    (hu : ∀ l, ∃ g : B.X.presheaf.stalk z, IsUnit g ∧
      algebraMap _ _ g = MvPowerSeries.coeff (Finsupp.single (v l) 1) (F l))
    (ht : ∀ l l', l < l' → ∀ d : Fin B.rank ⊕ Fin B.chainLength →₀ ℕ, d (v l) ≠ 0 →
      MvPowerSeries.coeff d (F l') = 0) :
    B.ResidueIndep z F fun _ => 1 := by
  choose F' hF' using hF
  have hinj := IsFractionRing.injective (B.X.presheaf.stalk z) B.X.functionField
  have hc : ∀ l d, algebraMap _ B.X.functionField
      (MvPowerSeries.coeff d (F' l : MvPowerSeries _ (B.X.presheaf.stalk z))) =
        MvPowerSeries.coeff d (F l) := hF'
  refine (residueIndep_iff (F' := fun l => (F' l : MvPowerSeries _ (B.X.presheaf.stalk z)))
    (G' := fun _ => 1) (fun l => MvPowerSeries.ext fun d => hc l d)
    fun _ => map_one _).2
    (MvPowerSeries.homResidueIndep_of_triangular _ v (fun l => ?_) fun l l' hl d hd => ?_)
  · obtain ⟨g, hg, e⟩ := hu l
    rwa [hinj ((hc l _).trans e.symm)]
  · rw [hinj ((hc l' d).trans ((ht l l' hl d hd).trans (map_zero _).symm))]
    exact zero_mem _

/-- **The coefficient of a normalized expansion**: `n⁻¹ a^(∑ N_i α_i)` times the coefficient `β` of the torus expansion of the iterated coefficient of `n u` at `α` along the chain read at `z`. -/
theorem coeff_normalizedExpansion {B : LinkFrame.{u} k}
    (τ : B.X.functionField →+* MvPowerSeries (Fin B.rank) B.X.functionField) {z : B.X}
    (a n u : B.X.presheaf.stalk z) (d : Fin B.rank ⊕ Fin B.chainLength →₀ ℕ) :
    MvPowerSeries.coeff d (B.normalizedExpansion τ a n u) =
      (algebraMap _ B.X.functionField n)⁻¹ * (algebraMap _ B.X.functionField a ^
        (∑ i, B.level i * (Finsupp.sumFinsuppEquivProdFinsupp d).2 i) *
        MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
          (τ (iterCoeff (B.chainAt z) (Finsupp.sumFinsuppEquivProdFinsupp d).2
            (algebraMap _ B.X.functionField (n * u))))) := by
  unfold normalizedExpansion
  rw [MvPowerSeries.coeff_C_mul]
  rfl

/-- A check of the statement: one series with a unit coefficient at its variable has a residue independent quotient. -/
example {σ R : Type*} [CommRing R] [IsLocalRing R] (H : _root_.MvPowerSeries σ R) (v : σ)
    (h : IsUnit (_root_.MvPowerSeries.coeff (Finsupp.single v 1) H)) :
    MvPowerSeries.HomResidueIndep (fun _ : Fin 1 => H) fun _ => 1 :=
  MvPowerSeries.homResidueIndep_of_triangular _ (fun _ => v) (fun _ => h)
    fun l l' hl => absurd hl (by rw [Subsingleton.elim l l']; exact lt_irrefl _)

end LinkFrame

end Singularity
