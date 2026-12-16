/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.ArtinSchreierDivision

/-!
# Division along a tower of Artin-Schreier steps

This file is item F26-7d-2a of the plan for Statement F (issue #1434), following Section 19.3,
subsection "The descent on levels". It proves parts (W'1) and (W'2) of Lemma W' for an abstract
tower of substitutions of the closed unit polydisc in the variables `X_0, ..., X_(j-1)`.

A tower is a list of steps, each an Artin-Schreier step `X_a ↦ X_a^p - π^(p-1) X_a` with `|π| < 1`
(where `π = 0` is allowed, which gives the Frobenius step `X_a ↦ X_a^p`), or an automorphism `V` of
the closed unit polydisc fixing the origin. The head of the list is the last step. Write `Z^(k)`
for the composed family after `k` steps, `Ω` for the full composite, and, for `ρ` with entries
below `p` indexed by the Artin-Schreier steps, `β_ρ = ∏_k (Z^(k-1)_(a_k))^(ρ_k)`, the product over
the Artin-Schreier steps `k` on the variable `a_k`.

## Main definitions

* `Singularity.Polydisc.TowerStep`: a step of a tower.
* `Singularity.Polydisc.towerSubst`: the composite `Ω` of a tower.
* `Singularity.Polydisc.towerDegree`: the number of Artin-Schreier steps of a tower.
* `Singularity.Polydisc.towerMonomial`: the monomials `β_ρ`.
* `Singularity.Polydisc.IsAdmissibleTower`: every step is admissible: `|π| < 1` for an
  Artin-Schreier step, and an automorphism of the closed unit polydisc fixing the origin otherwise.

## Main results

* `Singularity.Polydisc.unitNorm_le_unitNorm_sum_X_pow_mul_subst_artinSchreierSubst`: for bounded
  `H_r`, the sup norm of `∑_(r < p) X_a^r H_r(AS)` is at least the sup norm of each `H_r`.
* `Singularity.Polydisc.unitNorm_subst_towerSubst`: (W'1), `|g(Ω)| = |g|` for bounded `g`.
* `Singularity.Polydisc.exists_eq_sum_towerMonomial`: (W'2), over a spherically complete field
  every bounded `h` is `∑_ρ g_ρ(Ω) β_ρ` with bounded `g_ρ`.
* `Singularity.Polydisc.unitNorm_sum_towerMonomial`: (W'2), `|∑_ρ g_ρ(Ω) β_ρ| = sup_ρ |g_ρ|`.
* `Singularity.Polydisc.IsArtinSchreierTower.exists_towerSubst`: an Artin-Schreier tower of
  height `r` is the composite of an admissible tower with `r` Artin-Schreier steps.

## Proof

For one Artin-Schreier step, compare `G = ∑_r X_a^r H_r(AS)` with `G_F = ∑_r X_a^r H_r(X_a^p)`.
The residue parts of `G_F` are the `H_r`, so the coefficients of the `H_r` are coefficients of
`G_F`. The coefficients of `G_F - G` are at most `M |π|^(p-1)` with `M = max_r |H_r|`, so
`M ≤ max(|G|, M |π|^(p-1))`, hence `M ≤ |G|`. With `H_0 = g` and `H_r = 0` otherwise this gives
`|g(AS)| = |g|`, and an automorphism keeps sup norms since its inverse has integral coefficients.

For a tower, induct on the list. Substituting `Ω = s(Z)` is substituting `s` and then `Z`, which
gives (W'1). For (W'2), write `h = ∑_ρ' g'_ρ'(Z) β'_ρ'` by induction. For an Artin-Schreier step,
divide each `g'_ρ'` as `∑_r X_a^r H_(r,ρ')(AS)`, so that `g'_ρ'(Z) = ∑_r Z_a^r H_(r,ρ')(Ω)`. For an
automorphism `V` with inverse `c`, `g'_ρ'(Z) = g'_ρ'(c)(Ω)`. The upper bound of the sup norm comes
from the ultrametric inequality, since the `β_ρ` have integral coefficients. For the lower bound,
the sum is `∑_ρ' G_ρ'(Z) β'_ρ'` with `G_ρ' = ∑_r X_a^r g_(r,ρ')(AS)`, and the bound for one step
gives `|g_(r,ρ')| ≤ |G_ρ'|`, which is at most the sup norm of the sum by induction.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

section Step

private theorem not_dvd_add_sub {A r s : ℕ} (hr : r < p) (hs : s < p) (hsr : s ≠ r)
    (hA : p ∣ A) (hle : s ≤ A + r) : ¬p ∣ A + r - s := by
  intro h
  rcases le_or_gt s r with hsr' | hsr'
  · have h1 : p ∣ r - s := by
      rw [show A + r - s = A + (r - s) by omega] at h
      exact (Nat.dvd_add_right hA).1 h
    have := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
    omega
  · have hpA : p ≤ A := by
      obtain ⟨c, rfl⟩ := hA
      rcases c with _ | c
      · simp only [mul_zero, zero_add] at hle
        omega
      · exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
    rw [show A + r - s = (A - p) + (p + r - s) by omega] at h
    have hAp : p ∣ A - p := (Nat.dvd_add_left (dvd_refl p)).1 (by rwa [Nat.sub_add_cancel hpA])
    have h2 : p ∣ p + r - s := (Nat.dvd_add_right hAp).1 h
    have := Nat.le_of_dvd (by omega) h2
    omega

/-- The coefficients of `X_a^s F(X_a^p)` at the exponents with `X_a`-exponent `p e + r`, for `r` and
`s` below `p`: the coefficient of `F` at the exponent with `X_a`-exponent `e` when `s = r`, and `0`
otherwise. -/
theorem coeff_update_X_pow_mul_subst_powSubst (hp : p ≠ 0) (a : Fin j) {r s : ℕ} (hr : r < p)
    (hs : s < p) (f : MvPowerSeries (Fin j) P) (u : Fin j →₀ ℕ) :
    coeff (Finsupp.update u a (p * u a + r)) (X a ^ s * subst (powSubst P p a) f) =
      if s = r then coeff u f else 0 := by
  classical
  have hva : (Finsupp.update u a (p * u a + r) - Finsupp.single a s) a = p * u a + r - s := by
    simp
  rw [X_pow_eq, coeff_monomial_mul, coeff_subst_powSubst hp]
  by_cases hsr : s = r
  · subst hsr
    have hle : Finsupp.single a s ≤ Finsupp.update u a (p * u a + s) :=
      Finsupp.single_le_iff.2 (by simp)
    rw [ite_eq_left hle, hva, Nat.add_sub_cancel, ite_eq_left (dvd_mul_right p (u a)),
      ite_eq_left rfl, one_mul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
    have hu :
        (Finsupp.update u a (p * u a + s) - Finsupp.single a s).update a (u a) = u := by
      ext t
      by_cases ht : t = a
      · subst ht
        simp
      · simp [ht, Finsupp.update_apply]
    rw [hu]
  · rw [ite_eq_right hsr]
    split_ifs with h1 h2
    · exfalso
      rw [hva] at h2
      have hsle : s ≤ p * u a + r := by simpa using Finsupp.single_le_iff.1 h1
      exact not_dvd_add_sub hr hs hsr (dvd_mul_right p (u a)) hsle h2
    all_goals simp

/-- The residue parts of `∑_(s < p) X_a^s H_s(X_a^p)` are the `H_s`. -/
theorem coeff_update_sum_X_pow_mul_subst_powSubst [NeZero p] (a : Fin j)
    (H : Fin p → MvPowerSeries (Fin j) P) (r : Fin p) (u : Fin j →₀ ℕ) :
    coeff (Finsupp.update u a (p * u a + r))
      (∑ s : Fin p, X a ^ (s : ℕ) * subst (powSubst P p a) (H s)) = coeff u (H r) := by
  have hp : p ≠ 0 := NeZero.ne p
  rw [map_sum, Finset.sum_eq_single r]
  · rw [coeff_update_X_pow_mul_subst_powSubst hp a r.2 r.2, ite_eq_left rfl]
  · intro s _ hs
    rw [coeff_update_X_pow_mul_subst_powSubst hp a r.2 s.2, ite_eq_right fun h => hs (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ r) h

/-- **The sup norm of a division by an Artin-Schreier substitution.** For `|π| < 1` and bounded
series `H_r`, the series `∑_(r < p) X_a^r H_r(AS)` is bounded with sup norm at least that of each
`H_r`. -/
theorem unitNorm_le_unitNorm_sum_X_pow_mul_subst_artinSchreierSubst [Fact p.Prime] {π : P}
    (hπ : w π < 1) (a : Fin j) {H : Fin p → MvPowerSeries (Fin j) P}
    (hH : ∀ r, IsUnitBounded w (H r)) :
    IsUnitBounded w (∑ s : Fin p, X a ^ (s : ℕ) * subst (artinSchreierSubst p a π) (H s)) ∧
      ∀ r, unitNorm w (H r) ≤
        unitNorm w (∑ s : Fin p, X a ^ (s : ℕ) * subst (artinSchreierSubst p a π) (H s)) := by
  classical
  have hpp : p.Prime := Fact.out
  have hp : p ≠ 0 := hpp.ne_zero
  have : NeZero p := ⟨hp⟩
  have hX : ∀ m, HasIntegralCoeffs w (X m : MvPowerSeries (Fin j) P) := fun m u =>
    LineFlows.valuation_coeff_X_le_one w m u
  have hc : w π ^ (p - 1) < 1 := pow_lt_one₀ zero_le hπ (by have := hpp.two_le; omega)
  let B : Fin p → ℝ≥0 := fun s => ⟨unitNorm w (H s), (hH s).unitNorm_nonneg⟩
  set M : ℝ≥0 := Finset.univ.sup B with hM_def
  have hHM : ∀ s u, w (coeff u (H s)) ≤ M := fun s u => by
    have h1 : w (coeff u (H s)) ≤ B s := NNReal.coe_le_coe.1 ((hH s).valuation_coeff_le u)
    exact h1.trans (Finset.le_sup (f := B) (Finset.mem_univ s))
  set G := ∑ s : Fin p, X a ^ (s : ℕ) * subst (artinSchreierSubst p a π) (H s) with hG_def
  set GF := ∑ s : Fin p, X a ^ (s : ℕ) * subst (powSubst P p a) (H s) with hGF_def
  have hGM : ∀ u, w (coeff u G) ≤ M := fun u => by
    rw [hG_def, map_sum]
    refine w.map_sum_le fun s _ => ?_
    exact (valuation_coeff_mul_le ((hX a).pow (s : ℕ)) (fun v => LineFlows.coeff_subst_le w
      (constantCoeff_artinSchreierSubst hp a π) (hasIntegralCoeffs_artinSchreierSubst a hπ.le)
      (hHM s) v) u).trans_eq (one_mul _)
  have hGb : IsUnitBounded w G := isUnitBounded_of_le hGM
  refine ⟨hGb, fun r => ?_⟩
  set N : ℝ≥0 := ⟨unitNorm w G, hGb.unitNorm_nonneg⟩ with hN_def
  have hGN : ∀ u, w (coeff u G) ≤ N := fun u => NNReal.coe_le_coe.1 (hGb.valuation_coeff_le u)
  have hdiff : ∀ v, w (coeff v (GF - G)) ≤ M * w π ^ (p - 1) := fun v => by
    rw [hGF_def, hG_def, ← Finset.sum_sub_distrib, map_sum]
    refine w.map_sum_le fun s _ => ?_
    rw [← mul_sub]
    have hd := valuation_coeff_subst_sub_le (w := w) (U := powSubst P p a)
      (V := artinSchreierSubst p a π)
      (fun m => by
        simp only [powSubst, map_pow, constantCoeff_X]
        split_ifs
        · exact zero_pow hp
        · exact zero_pow one_ne_zero)
      (constantCoeff_artinSchreierSubst hp a π)
      (fun m => (hX m).pow _) (hasIntegralCoeffs_artinSchreierSubst a hπ.le)
      (c := w π ^ (p - 1))
      (fun m v => by
        by_cases hm : m = a
        · have hdiff : powSubst P p a m - artinSchreierSubst p a π m =
              C (π ^ (p - 1)) * X m := by
            simp [powSubst, artinSchreierSubst, hm]
          rw [hdiff, coeff_C_mul, map_mul, map_pow]
          exact mul_le_of_le_one_right zero_le (hX m v)
        · simp [powSubst, artinSchreierSubst, hm])
      (f := H s) (B := M) (hHM s)
    exact (valuation_coeff_mul_le ((hX a).pow (s : ℕ)) hd v).trans_eq (one_mul _)
  have hcoef : ∀ s u, w (coeff u (H s)) ≤ max N (M * w π ^ (p - 1)) := fun s u => by
    rw [← coeff_update_sum_X_pow_mul_subst_powSubst a H s u, ← hGF_def, ← sub_add_cancel GF G,
      map_add]
    exact (w.map_add _ _).trans
      (max_le ((hdiff _).trans (le_max_right _ _)) ((hGN _).trans (le_max_left _ _)))
  have hM : M ≤ max N (M * w π ^ (p - 1)) := Finset.sup_le fun s _ => by
    rw [← NNReal.coe_le_coe]
    exact unitNorm_le_of_forall_le (NNReal.coe_nonneg _) fun u =>
      NNReal.coe_le_coe.2 (hcoef s u)
  have hMN : M ≤ N := by
    rcases le_max_iff.1 hM with h | h
    · exact h
    · have hM0 : M = 0 := by
        by_contra h0
        exact absurd h (not_le.2 (mul_lt_of_lt_one_right (pos_iff_ne_zero.2 h0) hc))
      rw [hM0]
      exact zero_le
  exact NNReal.coe_le_coe.2 ((Finset.le_sup (f := B) (Finset.mem_univ r)).trans hMN)

/-- **(W'1) for an Artin-Schreier step.** For `|π| < 1`, substituting the Artin-Schreier
substitution keeps the sup norm of a bounded series. -/
theorem unitNorm_subst_artinSchreierSubst [Fact p.Prime] {π : P} (hπ : w π < 1) (a : Fin j)
    {g : MvPowerSeries (Fin j) P} (hg : IsUnitBounded w g) :
    unitNorm w (subst (artinSchreierSubst p a π) g) = unitNorm w g := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  have hAS : HasSubst (artinSchreierSubst p a π) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst hp a π)
  refine le_antisymm (unitNorm_subst_le (fun m => ⟨hasIntegralCoeffs_artinSchreierSubst a hπ.le m,
    constantCoeff_artinSchreierSubst hp a π m⟩) hg).2 ?_
  have hH : ∀ r : Fin p,
      IsUnitBounded w ((Pi.single (0 : Fin p) g : Fin p → MvPowerSeries (Fin j) P) r) := fun r => by
    by_cases hr : r = 0
    · subst hr
      simpa using hg
    · rw [Pi.single_eq_of_ne hr]
      exact isUnitBounded_of_le (C := 0) fun u => by simp
  have hsum : ∑ s : Fin p, X a ^ (s : ℕ) *
      subst (artinSchreierSubst p a π)
        ((Pi.single (0 : Fin p) g : Fin p → MvPowerSeries (Fin j) P) s) =
      subst (artinSchreierSubst p a π) g := by
    rw [Finset.sum_eq_single (0 : Fin p)]
    · simp
    · intro s _ hs
      rw [Pi.single_eq_of_ne hs, ← substAlgHom_apply (R := P) hAS, map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have := (unitNorm_le_unitNorm_sum_X_pow_mul_subst_artinSchreierSubst hπ a hH).2 0
  rw [hsum] at this
  simpa using this

/-- The substitution `X` is the identity. -/
theorem subst_X_self (f : MvPowerSeries (Fin j) P) :
    subst (X : Fin j → MvPowerSeries (Fin j) P) f = f := by
  rw [subst_self]
  rfl

/-- **(W'1) for an automorphism.** Substituting an automorphism of the closed unit polydisc fixing
the origin keeps the sup norm of a bounded series. -/
theorem unitNorm_subst_of_isUnitPolydiscAutomorphism {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : σ → MvPowerSeries σ P} (hV : IsUnitPolydiscAutomorphism w V)
    (hV0 : ∀ m, constantCoeff (V m) = 0) {g : MvPowerSeries σ P} (hg : IsUnitBounded w g) :
    unitNorm w (subst V g) = unitNorm w g := by
  obtain ⟨c, hci, hc0, hcV, -⟩ := hV.exists_inverse hV0
  have h1 := unitNorm_subst_le (fun m => ⟨fun u => hV.1 m u, hV0 m⟩) hg
  refine le_antisymm h1.2 ?_
  have h2 := (unitNorm_subst_le (fun m => ⟨hci m, hc0 m⟩) h1.1).2
  rwa [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hV0)
    (hasSubst_of_constantCoeff_zero hc0), show (fun m => subst c (V m)) = X from funext hcV,
    subst_self, id_eq] at h2

end Step

section Tower

variable (P j) in
/-- A step of a tower of substitutions in the variables `X_0, ..., X_(j-1)`: the Artin-Schreier
substitution `X_a ↦ X_a^p - π^(p-1) X_a`, or a substitution `V`. -/
inductive TowerStep
  | artinSchreier (a : Fin j) (π : P)
  | aut (V : Fin j → MvPowerSeries (Fin j) P)

namespace TowerStep

/-- The family of series substituted by a step. -/
def family (p : ℕ) : TowerStep P j → Fin j → MvPowerSeries (Fin j) P
  | artinSchreier a π => artinSchreierSubst p a π
  | aut V => V

variable (w) in
/-- A step is admissible: `|π| < 1` for an Artin-Schreier step (`π = 0` is allowed), and an
automorphism of the closed unit polydisc fixing the origin otherwise. -/
def IsAdmissible : TowerStep P j → Prop
  | artinSchreier _ π => w π < 1
  | aut V => IsUnitPolydiscAutomorphism w V ∧ ∀ m, constantCoeff (V m) = 0

/-- The family of an admissible step has integral coefficients and constant terms `0`. -/
theorem hasIntegralCoeffs_family (hp : p ≠ 0) {s : TowerStep P j} (hs : s.IsAdmissible w)
    (m : Fin j) : HasIntegralCoeffs w (s.family p m) ∧ constantCoeff (s.family p m) = 0 := by
  cases s with
  | artinSchreier a π =>
    have hπ : w π < 1 := hs
    exact ⟨hasIntegralCoeffs_artinSchreierSubst a hπ.le m,
      constantCoeff_artinSchreierSubst hp a π m⟩
  | aut V =>
    have hV : IsUnitPolydiscAutomorphism w V ∧ ∀ m, constantCoeff (V m) = 0 := hs
    exact ⟨fun u => hV.1.1 m u, hV.2 m⟩

/-- **(W'1) for a step.** Substituting the family of an admissible step keeps the sup norm of a
bounded series. -/
theorem unitNorm_subst_family [Fact p.Prime] {s : TowerStep P j} (hs : s.IsAdmissible w)
    {g : MvPowerSeries (Fin j) P} (hg : IsUnitBounded w g) :
    unitNorm w (subst (s.family p) g) = unitNorm w g := by
  cases s with
  | artinSchreier a π => exact unitNorm_subst_artinSchreierSubst hs a hg
  | aut V =>
    have hV : IsUnitPolydiscAutomorphism w V ∧ ∀ m, constantCoeff (V m) = 0 := hs
    exact unitNorm_subst_of_isUnitPolydiscAutomorphism hV.1 hV.2 hg

end TowerStep

open TowerStep

variable (p) in
/-- The composite `Ω` of a tower, given as a list of steps with the last step at the head:
`X` for the empty tower, and `s(Z)` for a step `s` after a tower with composite `Z`. -/
def towerSubst : List (TowerStep P j) → Fin j → MvPowerSeries (Fin j) P
  | [] => X
  | s :: l => fun m => subst (towerSubst l) (s.family p m)

/-- The number of Artin-Schreier steps of a tower. -/
def towerDegree : List (TowerStep P j) → ℕ
  | [] => 0
  | artinSchreier _ _ :: l => towerDegree l + 1
  | aut _ :: l => towerDegree l

variable (p) in
/-- The monomials `β_ρ = ∏_k (Z^(k-1)_(a_k))^(ρ_k)` of a tower, over its Artin-Schreier steps
`k`, on the variable `a_k`, with `Z^(k-1)` the composite of the steps before `k`. -/
def towerMonomial : (l : List (TowerStep P j)) → (Fin (towerDegree l) → Fin p) →
    MvPowerSeries (Fin j) P
  | [], _ => 1
  | artinSchreier a _ :: l, ρ => towerSubst p l a ^
      (((ρ : Fin (towerDegree l + 1) → Fin p) (0 : Fin (towerDegree l + 1)) : Fin p) : ℕ) *
        towerMonomial l (Fin.tail (ρ : Fin (towerDegree l + 1) → Fin p))
  | aut _ :: l, ρ => towerMonomial l ρ

variable (w) in
/-- Every step of the tower is admissible. -/
def IsAdmissibleTower (l : List (TowerStep P j)) : Prop :=
  ∀ s ∈ l, s.IsAdmissible w

theorem IsAdmissibleTower.head {s : TowerStep P j} {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w (s :: l)) : s.IsAdmissible w :=
  hl s (List.mem_cons.2 (Or.inl rfl))

theorem IsAdmissibleTower.tail {s : TowerStep P j} {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w (s :: l)) : IsAdmissibleTower w l :=
  fun t ht => hl t (List.mem_cons.2 (Or.inr ht))

/-- The composite of an admissible tower has integral coefficients and constant terms `0`. -/
theorem hasIntegralCoeffs_towerSubst (hp : p ≠ 0) {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) (m : Fin j) :
    HasIntegralCoeffs w (towerSubst p l m) ∧ constantCoeff (towerSubst p l m) = 0 := by
  induction l generalizing m with
  | nil => exact ⟨fun u => LineFlows.valuation_coeff_X_le_one w m u, constantCoeff_X m⟩
  | cons s l ih =>
    have hZ := ih hl.tail
    have hs := hasIntegralCoeffs_family hp hl.head m
    exact ⟨fun u => LineFlows.coeff_subst_le w (fun i => (hZ i).2) (fun i => (hZ i).1) hs.1 u,
      constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun i => (hZ i).2)
        (fun i => (hZ i).2) hs.2⟩

theorem hasSubst_towerSubst (hp : p ≠ 0) {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) : HasSubst (towerSubst p l) :=
  hasSubst_of_constantCoeff_zero fun m => (hasIntegralCoeffs_towerSubst hp hl m).2

/-- The monomials of an admissible tower have integral coefficients. -/
theorem hasIntegralCoeffs_towerMonomial (hp : p ≠ 0) {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) (ρ : Fin (towerDegree l) → Fin p) :
    HasIntegralCoeffs w (towerMonomial p l ρ) := by
  induction l with
  | nil => exact HasIntegralCoeffs.one
  | cons s l ih =>
    cases s with
    | artinSchreier a π =>
      exact ((hasIntegralCoeffs_towerSubst hp hl.tail a).1.pow _).mul (ih hl.tail _)
    | aut V => exact ih hl.tail ρ

/-- **(W'1).** Substituting the composite of an admissible tower keeps the sup norm of a bounded
series. -/
theorem unitNorm_subst_towerSubst [Fact p.Prime] {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) {g : MvPowerSeries (Fin j) P} (hg : IsUnitBounded w g) :
    unitNorm w (subst (towerSubst p l) g) = unitNorm w g := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction l generalizing g with
  | nil => exact congrArg (unitNorm w) (subst_X_self g)
  | cons s l ih =>
    have hF := hasIntegralCoeffs_family hp hl.head
    have hb := (unitNorm_subst_le hF hg).1
    show unitNorm w (subst (fun m => subst (towerSubst p l) (s.family p m)) g) = _
    rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => (hF m).2)
      (hasSubst_towerSubst hp hl.tail), ih hl.tail (g := subst (s.family p) g) hb,
      unitNorm_subst_family hl.head hg]

/-- The sum `∑_ρ g_ρ(Ω) β_ρ` for a tower with an Artin-Schreier step at the head is
`∑_ρ' G_ρ'(Z) β'_ρ'` for the tower `Z` below, with `G_ρ' = ∑_(r < p) X_a^r g_(r,ρ')(AS)`. -/
theorem sum_towerMonomial_cons_artinSchreier (hp : p ≠ 0) {l : List (TowerStep P j)}
    (hZ : HasSubst (towerSubst p l)) (a : Fin j) (π : P)
    (g : (Fin (towerDegree (artinSchreier a π :: l)) → Fin p) → MvPowerSeries (Fin j) P) :
    ∑ ρ, subst (towerSubst p (artinSchreier a π :: l)) (g ρ) *
        towerMonomial p (artinSchreier a π :: l) ρ =
      ∑ ρ' : Fin (towerDegree l) → Fin p, subst (towerSubst p l) (∑ r : Fin p, X a ^ (r : ℕ) *
        subst (artinSchreierSubst p a π) (g (Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p))) *
          towerMonomial p l ρ' := by
  have hAS : HasSubst (artinSchreierSubst p a π) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst hp a π)
  have e : ∀ (ρ' : Fin (towerDegree l) → Fin p) (r : Fin p),
      subst (towerSubst p l) (X a ^ (r : ℕ) * subst (artinSchreierSubst p a π)
        (g (Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p))) * towerMonomial p l ρ' =
      subst (towerSubst p (artinSchreier a π :: l))
        (g (Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p)) *
          towerMonomial p (artinSchreier a π :: l)
            (Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p) := fun ρ' r => by
    rw [← substAlgHom_apply (R := P) hZ, map_mul, map_pow, substAlgHom_apply, substAlgHom_apply,
      subst_X hZ, subst_comp_subst_apply hAS hZ]
    show _ = subst (fun m => subst (towerSubst p l) (artinSchreierSubst p a π m)) _ *
      (towerSubst p l a ^ (((Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p) 0 : Fin p) : ℕ) *
        towerMonomial p l (Fin.tail (Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p)))
    rw [Fin.cons_zero, Fin.tail_cons]
    ring
  simp_rw [← substAlgHom_apply (R := P) hZ, map_sum, substAlgHom_apply, Finset.sum_mul, e]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin p) _ _ fun _ => rfl).symm

/-- **(W'2), the division.** Over a spherically complete field, every bounded series `h` is
`∑_ρ g_ρ(Ω) β_ρ` for bounded series `g_ρ`, where `Ω` is the composite and `β_ρ` are the monomials
of an admissible tower. -/
theorem exists_eq_sum_towerMonomial [Fact p.Prime] (hsc : IsSphericallyComplete w)
    {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l) {h : MvPowerSeries (Fin j) P}
    (hh : IsUnitBounded w h) :
    ∃ g : (Fin (towerDegree l) → Fin p) → MvPowerSeries (Fin j) P,
      (∀ ρ, IsUnitBounded w (g ρ)) ∧
        h = ∑ ρ, subst (towerSubst p l) (g ρ) * towerMonomial p l ρ := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction l with
  | nil =>
    refine ⟨fun _ => h, fun _ => hh, ?_⟩
    show h = ∑ ρ : Fin 0 → Fin p, subst X h * 1
    rw [Fintype.sum_unique, mul_one, subst_X_self]
  | cons s l ih =>
    obtain ⟨g', hg', hh'⟩ := ih hl.tail
    have hZ := hasSubst_towerSubst hp hl.tail
    cases s with
    | artinSchreier a π =>
      have hπ : w π < 1 := hl.head
      choose H hH hHeq using fun ρ' =>
        exists_eq_sum_X_pow_mul_subst_artinSchreierSubst (p := p) hsc hπ a (hg' ρ')
      refine ⟨fun ρ => H (Fin.tail (ρ : Fin (towerDegree l + 1) → Fin p))
        ((ρ : Fin (towerDegree l + 1) → Fin p) (0 : Fin (towerDegree l + 1))),
        fun ρ => (hH _ _).1, ?_⟩
      rw [sum_towerMonomial_cons_artinSchreier hp hZ a π, hh']
      refine Finset.sum_congr rfl fun ρ' _ => ?_
      simp only [Fin.cons_zero]
      rw [hHeq ρ']
      rfl
    | aut V =>
      have hV : IsUnitPolydiscAutomorphism w V ∧ ∀ m, constantCoeff (V m) = 0 := hl.head
      obtain ⟨c, hci, hc0, -, hVc⟩ := hV.1.exists_inverse hV.2
      refine ⟨fun ρ => subst c (g' ρ), fun ρ => (unitNorm_subst_le (fun m => ⟨hci m, hc0 m⟩)
        (hg' ρ)).1, ?_⟩
      show h = ∑ ρ : Fin (towerDegree l) → Fin p,
        subst (fun m => subst (towerSubst p l) (V m)) (subst c (g' ρ)) * towerMonomial p l ρ
      rw [hh']
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hV.2) hZ,
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hc0)
          (hasSubst_of_constantCoeff_zero hV.2),
        show (fun m => subst V (c m)) = X from funext hVc, subst_X_self]

/-- **The lower bound of (W'2).** For an admissible tower and bounded series `g_ρ`, the sup norm
of `∑_ρ g_ρ(Ω) β_ρ` is at least the sup norm of each `g_ρ`. -/
theorem unitNorm_le_unitNorm_sum_towerMonomial [Fact p.Prime] {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) {g : (Fin (towerDegree l) → Fin p) → MvPowerSeries (Fin j) P}
    (hg : ∀ ρ, IsUnitBounded w (g ρ)) (ρ : Fin (towerDegree l) → Fin p) :
    unitNorm w (g ρ) ≤ unitNorm w (∑ ρ, subst (towerSubst p l) (g ρ) * towerMonomial p l ρ) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction l with
  | nil =>
    show unitNorm w (g ρ) ≤ unitNorm w (∑ ρ' : Fin 0 → Fin p, subst X (g ρ') * 1)
    rw [Fintype.sum_unique, mul_one, subst_X_self]
    exact le_of_eq (congrArg (fun ρ => unitNorm w (g ρ)) (funext fun i => Fin.elim0 i))
  | cons s l ih =>
    have hZ := hasSubst_towerSubst hp hl.tail
    cases s with
    | artinSchreier a π =>
      have hπ : w π < 1 := hl.head
      rw [sum_towerMonomial_cons_artinSchreier hp hZ a π]
      have hk := fun ρ' : Fin (towerDegree l) → Fin p =>
        unitNorm_le_unitNorm_sum_X_pow_mul_subst_artinSchreierSubst hπ a
          (H := fun r => g (Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p)) fun r => hg _
      have hρ : (Fin.cons ((ρ : Fin (towerDegree l + 1) → Fin p) (0 : Fin (towerDegree l + 1)))
          (Fin.tail (ρ : Fin (towerDegree l + 1) → Fin p)) : Fin (towerDegree l + 1) → Fin p) =
            ρ := Fin.cons_self_tail _
      have h1 := (hk (Fin.tail (ρ : Fin (towerDegree l + 1) → Fin p))).2
        ((ρ : Fin (towerDegree l + 1) → Fin p) (0 : Fin (towerDegree l + 1)))
      simp only [hρ] at h1
      exact h1.trans (ih hl.tail (g := fun ρ' => ∑ r : Fin p, X a ^ (r : ℕ) *
        subst (artinSchreierSubst p a π) (g (Fin.cons r ρ' : Fin (towerDegree l + 1) → Fin p)))
        (fun ρ' => (hk ρ').1) _)
    | aut V =>
      have hV : IsUnitPolydiscAutomorphism w V ∧ ∀ m, constantCoeff (V m) = 0 := hl.head
      show unitNorm w (g ρ) ≤ unitNorm w (∑ ρ : Fin (towerDegree l) → Fin p,
        subst (fun m => subst (towerSubst p l) (V m)) (g ρ) * towerMonomial p l ρ)
      simp_rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hV.2) hZ]
      rw [← unitNorm_subst_of_isUnitPolydiscAutomorphism hV.1 hV.2 (hg ρ)]
      exact ih hl.tail (g := fun ρ => subst V (g ρ))
        (fun ρ => (unitNorm_subst_le (fun m => ⟨fun u => hV.1.1 m u, hV.2 m⟩) (hg ρ)).1) ρ

/-- **(W'2), the sup norm.** For an admissible tower and bounded series `g_ρ`, the series
`∑_ρ g_ρ(Ω) β_ρ` is bounded with sup norm the supremum of the sup norms of the `g_ρ`. -/
theorem unitNorm_sum_towerMonomial [Fact p.Prime] {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) {g : (Fin (towerDegree l) → Fin p) → MvPowerSeries (Fin j) P}
    (hg : ∀ ρ, IsUnitBounded w (g ρ)) :
    IsUnitBounded w (∑ ρ, subst (towerSubst p l) (g ρ) * towerMonomial p l ρ) ∧
      unitNorm w (∑ ρ, subst (towerSubst p l) (g ρ) * towerMonomial p l ρ) =
        ⨆ ρ, unitNorm w (g ρ) := by
  have hpp : p.Prime := Fact.out
  have hp : p ≠ 0 := hpp.ne_zero
  have : Nonempty (Fin (towerDegree l) → Fin p) := ⟨fun _ => ⟨0, hpp.pos⟩⟩
  have hZ := hasIntegralCoeffs_towerSubst hp hl
  set B : ℝ≥0 := ⟨⨆ ρ, unitNorm w (g ρ), Real.iSup_nonneg fun ρ => (hg ρ).unitNorm_nonneg⟩
    with hB_def
  have hgB : ∀ ρ u, w (coeff u (g ρ)) ≤ B := fun ρ u => NNReal.coe_le_coe.1
    (((hg ρ).valuation_coeff_le u).trans
      (le_ciSup (f := fun ρ => unitNorm w (g ρ)) (Finite.bddAbove_range _) ρ))
  have hcoef : ∀ u, w (coeff u (∑ ρ, subst (towerSubst p l) (g ρ) * towerMonomial p l ρ)) ≤ B :=
    fun u => by
      rw [map_sum]
      refine w.map_sum_le fun ρ _ => ?_
      exact (valuation_coeff_mul_le (fun v => LineFlows.coeff_subst_le w (fun i => (hZ i).2)
        (fun i => (hZ i).1) (hgB ρ) v) (hasIntegralCoeffs_towerMonomial hp hl ρ) u).trans_eq
          (mul_one _)
  refine ⟨isUnitBounded_of_le hcoef, le_antisymm ?_ ?_⟩
  · exact unitNorm_le_of_forall_le B.2 fun u => NNReal.coe_le_coe.2 (hcoef u)
  · exact ciSup_le fun ρ => unitNorm_le_unitNorm_sum_towerMonomial hl hg ρ

/-- An Artin-Schreier tower of height `r` is the composite of an admissible tower with `r`
Artin-Schreier steps. -/
theorem IsArtinSchreierTower.exists_towerSubst (hp : p ≠ 0) {r : ℕ}
    {W : Fin j → MvPowerSeries (Fin j) P} (hW : IsArtinSchreierTower w p r W) :
    ∃ l : List (TowerStep P j),
      IsAdmissibleTower w l ∧ towerDegree l = r ∧ towerSubst p l = W := by
  induction hW with
  | base V hV hV0 =>
    refine ⟨[aut V], fun s hs => ?_, rfl, funext fun m => subst_X_self (V m)⟩
    rw [List.mem_singleton] at hs
    subst hs
    exact (⟨hV, hV0⟩ : IsUnitPolydiscAutomorphism w V ∧ ∀ m, constantCoeff (V m) = 0)
  | step r W a π V _ _ hπ hV hV0 ih =>
    obtain ⟨l, hl, hdeg, hlW⟩ := ih
    refine ⟨aut V :: artinSchreier a π :: l, fun s hs => ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact (⟨hV, hV0⟩ : IsUnitPolydiscAutomorphism w V ∧ ∀ m, constantCoeff (V m) = 0)
      rcases List.mem_cons.1 hs with rfl | hs
      · exact hπ
      · exact hl s hs
    · show towerDegree l + 1 = r + 1
      rw [hdeg]
    · funext m
      show subst (fun m' => subst (towerSubst p l) (artinSchreierSubst p a π m')) (V m) = _
      rw [← subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst hp a π))
        (hasSubst_towerSubst hp hl), hlW]

end Tower

end Polydisc

end Singularity
