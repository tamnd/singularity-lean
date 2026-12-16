/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import Singularity.Flows.Proof.Level.Isometric.Finite
import Singularity.Flows.Proof.Wound.TowerOrbitPairs

/-!
# The fields of the levels of a tower

Part of item F41 of the plan for Statement F (issue #1434). This file proves the step FIN of the
input `Singularity.Model.TowerFiniteOrbits` of `Proof/Wound/LeafTower.lean`. Let `O` be the ring of
bounded series in `j` variables over a spherically complete field `P` of characteristic `p`, and
`K` its field of fractions. The bounded series in a family `Z`, that is the series `h(Z)` with `h`
bounded, generate a subfield `K(Z)` of `K`. For an admissible tower `l` whose Artin-Schreier steps
have `π ≠ 0`, with composite `W`, the field `K` is a finite separable extension of `K(W)`, so it has
only finitely many intermediate fields, and a bounded series whose image lies in the field of a
level `Z` is a series in `Z`.

## Main results

* `Singularity.Polydisc.mem_separableClosure_of_pow_sub_mul_eq`: a root of `T^p - cT - z` with
  `c ≠ 0`, in characteristic `p`, lies in the separable closure of every subfield containing `c`
  and `z` in its separable closure.
* `Singularity.Polydisc.exists_eq_subst_of_algebraMap_mem_substField`: (FIN2) a bounded series
  whose image lies in the field `K(Z)` of a level `Z` of an admissible tower is a series in `Z`.
* `Singularity.Polydisc.isSeparable_substField_towerSubst`,
  `Singularity.Polydisc.finiteDimensional_substField_towerSubst` and
  `Singularity.Polydisc.finite_intermediateField_substField_towerSubst`: (FIN1) `K` is a finite
  separable extension of `K(W)`, with finitely many intermediate fields.

## Proof

For FIN2, write the element as `u / v` with `u` and `v` series in `Z`, and expand `f` along the
tower as `∑_ρ c_ρ(Z) β_ρ`. Then `f v = u`, and the uniqueness of the expansion gives
`c_ρ v' = 0` for `ρ ≠ 0`, where `v = v'(Z)`, so `f = c_0(Z)`.

For FIN1, let `S` be the separable closure of `K(W)` in `K`. Going down the tower, the series in
each level lie in `S`. An automorphism step does not change the series. At an Artin-Schreier step
with `π ≠ 0`, every series in the lower level `Z` is `∑_(r < p) Z_a^r H_r(Z')` with `Z'` the upper
level, and `y = Z_a` is a root of `T^p - π^(p-1) T - Z'_a`, whose derivative is the unit
`-π^(p-1)`. So `y` lies in `S`. At the bottom, every bounded series lies in `S`, so `S = K`. The
expansion along the tower shows that `K` is generated over `K(W)` by the finitely many monomials
`β_ρ`, which are separable, hence integral, so `K` is finite over `K(W)`. By the primitive element
theorem, `K` has finitely many intermediate fields over `K(W)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal IntermediateField

namespace Singularity

namespace Polydisc

section Root

/-- **Separable roots.** In characteristic `p`, a root `y` of `T^p - cT - z` with `c ≠ 0`, where
`c` and `z` lie in the separable closure of `F`, lies in the separable closure of `F`.

Not vacuous: for `p = 2`, `c = 1` and `z = 0` over `F = 𝔽_2(t)`, the root `y = 1` qualifies, and
the condition `c ≠ 0` cannot be dropped, since `T^p - z` is inseparable for `z = t`. -/
theorem mem_separableClosure_of_pow_sub_mul_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    {p : ℕ} (hp : (p : K) = 0) {c z y : K} (hc : c ∈ separableClosure F K) (hc0 : c ≠ 0)
    (hz : z ∈ separableClosure F K) (hy : y ^ p - c * y = z) : y ∈ separableClosure F K := by
  set S := separableClosure F K
  let c' : S := ⟨c, hc⟩
  let Q : Polynomial S := Polynomial.X ^ p - Polynomial.C c' * Polynomial.X - Polynomial.C ⟨z, hz⟩
  have hp' : (p : S) = 0 := Subtype.ext (by simpa using hp)
  have hc' : c' ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
  have hQ : Q.Separable := by
    refine ⟨0, Polynomial.C (-c'⁻¹), ?_⟩
    have hd : Polynomial.derivative Q = Polynomial.C (-c') := by
      simp [Q, Polynomial.derivative_X_pow, hp']
    rw [hd, zero_mul, zero_add, ← Polynomial.C_mul, neg_mul_neg, inv_mul_cancel₀ hc',
      Polynomial.C_1]
  have hQy : Polynomial.aeval y Q = 0 := by
    simp only [Q, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    show y ^ p - c * y - z = 0
    rw [hy, sub_self]
  have hs : IsSeparable S y := hQ.of_dvd (minpoly.dvd S y hQy)
  exact mem_separableClosure_iff.2 (IsSeparable.of_algebra_isSeparable_of_isSeparable F hs)

end Root

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

section Field

variable (K : Type*) [Field K] [Algebra (unitBounded (Fin j) w) K]

/-- A bounded series is a series in `W` exactly when it is in the range of the substitution of
`W` on bounded series. -/
theorem mem_range_substBounded {W : Fin j → MvPowerSeries (Fin j) P}
    (hW : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0)
    {f : unitBounded (Fin j) w} :
    f ∈ (Model.substBounded hW).range ↔ ∃ h, IsUnitBounded w h ∧ f.1 = subst W h := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.1, g.2, Model.coe_substBounded hW g⟩
  · rintro ⟨h, hh, hf⟩
    exact ⟨⟨h, hh⟩, Subtype.ext ((Model.coe_substBounded hW _).trans hf.symm)⟩

/-- The subfield `K(W)` of the field of fractions `K` of the bounded series, generated by the
series in `W`.

Not vacuous: for `W = X` it is `K`, since every bounded series is a series in `X`. -/
def substField {W : Fin j → MvPowerSeries (Fin j) P}
    (hW : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0) : Subfield K :=
  Subfield.closure (algebraMap (unitBounded (Fin j) w) K '' (Model.substBounded hW).range)

variable {K}

/-- The image of a series in `W` lies in `K(W)`. -/
theorem algebraMap_mem_substField {W : Fin j → MvPowerSeries (Fin j) P}
    (hW : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0) {f : unitBounded (Fin j) w}
    {h : MvPowerSeries (Fin j) P} (hh : IsUnitBounded w h) (hf : f.1 = subst W h) :
    algebraMap (unitBounded (Fin j) w) K f ∈ substField K hW :=
  Subfield.subset_closure ⟨f, (mem_range_substBounded hW).2 ⟨h, hh, hf⟩, rfl⟩

/-- Every element of `K(W)` is a quotient `u / v` of series in `W`. -/
theorem exists_eq_div_of_mem_substField {W : Fin j → MvPowerSeries (Fin j) P}
    (hW : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0) {x : K}
    (hx : x ∈ substField K hW) :
    ∃ u v : unitBounded (Fin j) w, u ∈ (Model.substBounded hW).range ∧
      v ∈ (Model.substBounded hW).range ∧
        x = algebraMap (unitBounded (Fin j) w) K u / algebraMap (unitBounded (Fin j) w) K v := by
  have hs : algebraMap (unitBounded (Fin j) w) K '' (Model.substBounded hW).range =
      (((Model.substBounded hW).range.map (algebraMap (unitBounded (Fin j) w) K) :
        Subring K) : Set K) := (Subring.coe_map _ _).symm
  rw [substField, Subfield.mem_closure_iff, hs, Subring.closure_eq] at hx
  obtain ⟨y, ⟨u, hu, rfl⟩, z, ⟨v, hv, rfl⟩, rfl⟩ := hx
  exact ⟨u, v, hu, hv, rfl⟩

/-- `K(W) ≤ K(W')` when every series in `W` is a series in `W'`. -/
theorem substField_mono {W W' : Fin j → MvPowerSeries (Fin j) P}
    (hW : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0)
    (hW' : ∀ m, HasIntegralCoeffs w (W' m) ∧ constantCoeff (W' m) = 0)
    (h : (Model.substBounded hW).range ≤ (Model.substBounded hW').range) :
    substField K hW ≤ substField K hW' :=
  Subfield.closure_mono (Set.image_mono h)

end Field

section Tower

variable [Fact p.Prime]

/-- The monomial of a tower at the exponent `0` is `1`. -/
theorem towerMonomial_zero (l : List (TowerStep P j)) :
    towerMonomial p l (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩) = 1 := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | artinSchreier a π =>
      show towerSubst p l a ^ 0 * towerMonomial p l (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩) = 1
      rw [pow_zero, one_mul, ih]
    | aut V => exact ih

/-- **Uniqueness of the expansion along a tower.** Two expansions `∑_ρ g_ρ(Ω) β_ρ` with bounded
coefficients that agree have the same coefficients. -/
theorem eq_of_sum_towerMonomial_eq {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l)
    {g g' : (Fin (towerDegree l) → Fin p) → MvPowerSeries (Fin j) P}
    (hg : ∀ ρ, IsUnitBounded w (g ρ)) (hg' : ∀ ρ, IsUnitBounded w (g' ρ))
    (h : ∑ ρ, subst (towerSubst p l) (g ρ) * towerMonomial p l ρ =
      ∑ ρ, subst (towerSubst p l) (g' ρ) * towerMonomial p l ρ)
    (ρ : Fin (towerDegree l) → Fin p) : g ρ = g' ρ := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hs := hasSubst_towerSubst hp hl
  refine sub_eq_zero.1 (eq_zero_of_sum_towerMonomial_eq_zero hl
    (fun ρ => (unitBounded (Fin j) w).sub_mem (hg ρ) (hg' ρ)) ?_ ρ)
  simp_rw [subst_sub hs, sub_mul, Finset.sum_sub_distrib, h, sub_self]

/-- A series in a level is a series in every lower level. -/
theorem range_substBounded_cons_le {s : TowerStep P j} {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w (s :: l)) :
    (Model.substBounded (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero hl)).range ≤
      (Model.substBounded (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero
        hl.tail)).range := fun f hf => by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨h, hh, hf⟩ := (mem_range_substBounded _).1 hf
  have hF := TowerStep.hasIntegralCoeffs_family hp hl.head
  refine (mem_range_substBounded _).2 ⟨subst (s.family p) h, (unitNorm_subst_le hF hh).1, ?_⟩
  rw [hf]
  exact (subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => (hF m).2)
    (hasSubst_towerSubst hp hl.tail) h).symm

/-- A series in the composite of a tower is a series in the composite of every tail. -/
theorem range_substBounded_le_of_mem_tails {l l' : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) (hl' : l' ∈ l.tails) :
    (Model.substBounded (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero hl)).range ≤
      (Model.substBounded (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero
        (hl.of_mem_tails hl'))).range := by
  induction l with
  | nil =>
    obtain rfl := List.suffix_nil.1 ((List.mem_tails _ _).1 hl')
    exact le_rfl
  | cons s l ih =>
    rcases List.suffix_cons_iff.1 ((List.mem_tails _ _).1 hl') with rfl | hl'
    · exact le_rfl
    · exact (range_substBounded_cons_le hl).trans (ih hl.tail ((List.mem_tails _ _).2 hl'))

/-- At an automorphism step, a series in the lower level is a series in the upper level. -/
theorem range_substBounded_le_aut {V : Fin j → MvPowerSeries (Fin j) P}
    {l : List (TowerStep P j)} (hl : IsAdmissibleTower w (TowerStep.aut V :: l)) :
    (Model.substBounded (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero
      hl.tail)).range ≤
      (Model.substBounded (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero hl)).range :=
  fun f hf => by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨h, hh, hf⟩ := (mem_range_substBounded _).1 hf
  have hV : IsUnitPolydiscAutomorphism w V ∧ ∀ m, constantCoeff (V m) = 0 := hl.head
  obtain ⟨c, hci, hc0, -, hVc⟩ := hV.1.exists_inverse hV.2
  refine (mem_range_substBounded _).2 ⟨subst c h,
    (unitNorm_subst_le (fun m => ⟨hci m, hc0 m⟩) hh).1, ?_⟩
  show f.1 = subst (fun m => subst (towerSubst p l) (V m)) (subst c h)
  rw [hf, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hV.2)
      (hasSubst_towerSubst hp hl.tail),
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hc0)
      (hasSubst_of_constantCoeff_zero hV.2),
    show (fun m => subst V (c m)) = X from funext hVc, subst_X_self]

variable (K : Type*) [Field K] [Algebra (unitBounded (Fin j) w) K]
  [IsFractionRing (unitBounded (Fin j) w) K]

/-- **(FIN2) Series in a level.** Over a spherically complete field, a bounded series whose image
lies in the field `K(Z)` of the composite `Z` of an admissible tower is a series in `Z`. -/
theorem exists_eq_subst_of_algebraMap_mem_substField (hsc : IsSphericallyComplete w)
    {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l) {f : unitBounded (Fin j) w}
    (hf : algebraMap (unitBounded (Fin j) w) K f ∈
      substField K (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero hl)) :
    ∃ h, IsUnitBounded w h ∧ f.1 = subst (towerSubst p l) h := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hs := hasSubst_towerSubst hp hl
  have hsub0 : subst (towerSubst p l) (0 : MvPowerSeries (Fin j) P) = 0 := by
    rw [← coe_substAlgHom hs, map_zero]
  have h0 : IsUnitBounded w (0 : MvPowerSeries (Fin j) P) := (unitBounded (Fin j) w).zero_mem
  obtain ⟨u, v, hu, hv, hx⟩ := exists_eq_div_of_mem_substField _ hf
  obtain ⟨u', hu', hu⟩ := (mem_range_substBounded _).1 hu
  obtain ⟨v', hv', hv⟩ := (mem_range_substBounded _).1 hv
  have hinj := IsFractionRing.injective (unitBounded (Fin j) w) K
  by_cases hv0 : v = 0
  · rw [hv0, map_zero, div_zero, ← map_zero (algebraMap (unitBounded (Fin j) w) K)] at hx
    refine ⟨0, h0, ?_⟩
    rw [hinj hx, hsub0]
    rfl
  have hv'0 : v' ≠ 0 := by
    rintro rfl
    exact hv0 (Subtype.ext (hv.trans hsub0))
  have hfv : f * v = u := hinj (by
    rw [map_mul, hx, div_mul_cancel₀ _ ((map_ne_zero_iff _ hinj).2 hv0)])
  -- expand `f` along the tower
  obtain ⟨c, hc, hfc⟩ := exists_eq_sum_towerMonomial (p := p) hsc hl f.2
  set ρ₀ : Fin (towerDegree l) → Fin p := fun _ => ⟨0, (Fact.out : p.Prime).pos⟩
  have hm0 : towerMonomial p l ρ₀ = 1 := towerMonomial_zero l
  have he : ∑ ρ, subst (towerSubst p l) (c ρ * v') * towerMonomial p l ρ =
      ∑ ρ, subst (towerSubst p l) (if ρ = ρ₀ then u' else 0) * towerMonomial p l ρ := by
    have hR : ∑ ρ, subst (towerSubst p l) (if ρ = ρ₀ then u' else 0) * towerMonomial p l ρ =
        u.1 := by
      rw [Finset.sum_eq_single ρ₀
        (fun ρ _ hρ => by rw [ite_eq_right hρ, hsub0, zero_mul])
        (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl, hm0, mul_one,
        ← hu]
    rw [hR, ← hfv]
    show _ = f.1 * v.1
    rw [hfc, Finset.sum_mul, hv]
    exact Finset.sum_congr rfl fun ρ _ => by
      rw [subst_mul hs]
      ring
  have hcρ : ∀ ρ, ρ ≠ ρ₀ → c ρ = 0 := fun ρ hρ => by
    have := eq_of_sum_towerMonomial_eq hl (fun ρ => (unitBounded (Fin j) w).mul_mem (hc ρ) hv')
      (fun ρ => by split_ifs; exacts [hu', h0]) he ρ
    rw [ite_eq_right hρ] at this
    exact (mul_eq_zero.1 this).resolve_right hv'0
  refine ⟨c ρ₀, hc ρ₀, ?_⟩
  rw [hfc, Finset.sum_eq_single ρ₀ (fun ρ _ hρ => by rw [hcρ ρ hρ, hsub0, zero_mul])
    (fun h => (h (Finset.mem_univ _)).elim), hm0, mul_one]

variable [CharP P p]

/-- **The descent through a step.** Over a spherically complete field, let `S` be the separable
closure in `K` of a subfield `F`. If the images of the series in the upper level of an admissible
step lie in `S`, so do the images of the series in the lower level, provided that an
Artin-Schreier step has `π ≠ 0`. -/
theorem algebraMap_mem_separableClosure_of_cons (hsc : IsSphericallyComplete w) (F : Subfield K)
    {s : TowerStep P j} {l : List (TowerStep P j)} (hl : IsAdmissibleTower w (s :: l))
    (hπ : ∀ a π, s = TowerStep.artinSchreier a π → π ≠ 0)
    (h : ∀ f ∈ (Model.substBounded (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero
      hl)).range, algebraMap (unitBounded (Fin j) w) K f ∈ separableClosure F K)
    {f : unitBounded (Fin j) w}
    (hf : f ∈ (Model.substBounded (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero
      hl.tail)).range) :
    algebraMap (unitBounded (Fin j) w) K f ∈ separableClosure F K := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpK : (p : K) = 0 := by
    have h : (p : unitBounded (Fin j) w) = 0 := Subtype.ext (by
      rw [SubringClass.coe_natCast,
        ← map_natCast (MvPowerSeries.C : P →+* MvPowerSeries (Fin j) P) p, CharP.cast_eq_zero,
        map_zero]
      rfl)
    rw [← map_natCast (algebraMap (unitBounded (Fin j) w) K) p, h, map_zero]
  have hZ := hasIntegralCoeffs_towerSubst hp hl.tail
  have hZs := hasSubst_towerSubst hp hl.tail
  cases s with
  | aut V => exact h f (range_substBounded_le_aut hl hf)
  | artinSchreier a π =>
    have hπ1 : w π < 1 := hl.head
    have hπ0 : π ≠ 0 := hπ a π rfl
    have hAS : HasSubst (artinSchreierSubst p a π) :=
      hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst hp a π)
    have hmem := fun {g : unitBounded (Fin j) w} {g' : MvPowerSeries (Fin j) P}
        (hg' : IsUnitBounded w g') (hg : g.1 = subst (towerSubst p (.artinSchreier a π :: l)) g') =>
      h g ((mem_range_substBounded _).2 ⟨g', hg', hg⟩)
    obtain ⟨g, hg, hfg⟩ := (mem_range_substBounded _).1 hf
    obtain ⟨H, hH, hHeq⟩ := exists_eq_sum_X_pow_mul_subst_artinSchreierSubst (p := p) hsc hπ1 a hg
    -- the generator `y = Z_a` of the lower level
    let y : unitBounded (Fin j) w := ⟨towerSubst p l a, (hZ a).1.isUnitBounded⟩
    let z : unitBounded (Fin j) w :=
      ⟨towerSubst p (.artinSchreier a π :: l) a,
        (hasIntegralCoeffs_towerSubst hp hl a).1.isUnitBounded⟩
    let c : unitBounded (Fin j) w := ⟨C (π ^ (p - 1)), isUnitBounded_C _⟩
    let Hb : Fin p → unitBounded (Fin j) w := fun r =>
      ⟨subst (towerSubst p (.artinSchreier a π :: l)) (H r),
        (unitNorm_subst_le (hasIntegralCoeffs_towerSubst hp hl) (hH r).1).1⟩
    have hfy : f = ∑ r : Fin p, y ^ (r : ℕ) * Hb r := Subtype.ext (by
      rw [hfg, hHeq]
      simp_rw [← substAlgHom_apply (R := P) hZs, map_sum, map_mul, map_pow, substAlgHom_apply,
        subst_X hZs, subst_comp_subst_apply hAS hZs]
      push_cast
      rfl)
    have hyz : y ^ p - c * y = z := Subtype.ext (by
      push_cast
      show _ = subst (towerSubst p l) (artinSchreierSubst p a π a)
      rw [artinSchreierSubst, ite_eq_left rfl, subst_sub hZs, subst_mul hZs, subst_pow hZs,
        subst_X hZs, subst_C])
    have hc : algebraMap (unitBounded (Fin j) w) K c ∈ separableClosure F K :=
      hmem (isUnitBounded_C _) (subst_C _).symm
    have hc0 : algebraMap (unitBounded (Fin j) w) K c ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (unitBounded (Fin j) w) K)).2 fun h0 => by
        have h1 := congrArg (fun x : unitBounded (Fin j) w => constantCoeff x.1) h0
        simp [c, hπ0] at h1
    have hz : algebraMap (unitBounded (Fin j) w) K z ∈ separableClosure F K :=
      hmem (isUnitBounded_X _) (subst_X (hasSubst_towerSubst hp hl) a).symm
    have hy := mem_separableClosure_of_pow_sub_mul_eq (y := algebraMap _ K y) hpK hc hc0 hz
      (by rw [← map_pow, ← map_mul, ← map_sub, hyz])
    rw [hfy, map_sum]
    exact sum_mem fun r _ => by
      rw [map_mul, map_pow]
      exact mul_mem (pow_mem hy _) (hmem (hH r).1 rfl)

/-- **(FIN1) Separability.** Over a spherically complete field, the field of fractions `K` of the
bounded series is separable over the field `K(W)` of the composite `W` of an admissible tower
whose Artin-Schreier steps have `π ≠ 0`. -/
theorem isSeparable_substField_towerSubst (hsc : IsSphericallyComplete w)
    {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l)
    (hπ : ∀ a π, TowerStep.artinSchreier a π ∈ l → π ≠ 0) :
    Algebra.IsSeparable (substField K (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero
      hl)) K := by
  set F := substField K (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero hl)
  -- going down the tower
  have key : ∀ (l₁ l' : List (TowerStep P j)) (hl₁ : IsAdmissibleTower w (l₁ ++ l')),
      (∀ a π, TowerStep.artinSchreier a π ∈ l₁ ++ l' → π ≠ 0) →
      (∀ f ∈ (Model.substBounded (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero
        hl₁)).range, algebraMap (unitBounded (Fin j) w) K f ∈ separableClosure F K) →
      ∀ f ∈ (Model.substBounded (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero
        (hl₁.of_mem_tails ((List.mem_tails _ _).2 (List.suffix_append l₁ l'))))).range,
        algebraMap (unitBounded (Fin j) w) K f ∈ separableClosure F K := by
    intro l₁
    induction l₁ with
    | nil => exact fun l' hl₁ _ h => h
    | cons s l₁ ih =>
      intro l' hl₁ hπ' h
      exact ih l' hl₁.tail (fun a π ha => hπ' a π (List.mem_cons_of_mem _ ha))
        (fun f hf => algebraMap_mem_separableClosure_of_cons K hsc F hl₁
          (fun a π hs => hπ' a π (hs ▸ List.mem_cons_self)) h hf)
  have hl' : IsAdmissibleTower w (l ++ []) := by rwa [List.append_nil]
  have hall : ∀ f : unitBounded (Fin j) w,
      algebraMap (unitBounded (Fin j) w) K f ∈ separableClosure F K := fun f =>
    key l [] hl' (by rwa [List.append_nil])
      (fun g hg => by
        have hg' : g ∈ (Model.substBounded (hasIntegralCoeffs_towerSubst
            (Fact.out : p.Prime).ne_zero hl)).range := by
          simp only [List.append_nil] at hg
          exact hg
        exact IntermediateField.algebraMap_mem (separableClosure F K)
          ⟨_, Subfield.subset_closure ⟨g, hg', rfl⟩⟩)
      f ((mem_range_substBounded _).2 ⟨f.1, f.2, (subst_X_self f.1).symm⟩)
  refine (separableClosure.eq_top_iff _ _).1 (eq_top_iff.2 fun x _ => ?_)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := unitBounded (Fin j) w) x
  exact div_mem (hall a) (hall b)

/-- **(FIN1) Finiteness.** Over a spherically complete field, the field of fractions `K` of the
bounded series is finite over the field `K(W)` of the composite `W` of an admissible tower whose
Artin-Schreier steps have `π ≠ 0`. -/
theorem finiteDimensional_substField_towerSubst (hsc : IsSphericallyComplete w)
    {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l)
    (hπ : ∀ a π, TowerStep.artinSchreier a π ∈ l → π ≠ 0) :
    FiniteDimensional (substField K (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero
      hl)) K := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set F := substField K (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero hl)
  have := isSeparable_substField_towerSubst K hsc hl hπ
  let β : (Fin (towerDegree l) → Fin p) → K := fun ρ =>
    algebraMap (unitBounded (Fin j) w) K
      ⟨towerMonomial p l ρ, (hasIntegralCoeffs_towerMonomial hp hl ρ).isUnitBounded⟩
  have : Finite (Set.range β) := Set.finite_range β |>.to_subtype
  have hfin : FiniteDimensional F (adjoin F (Set.range β)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsSeparable.isIntegral F x
  have hmem : ∀ f : unitBounded (Fin j) w,
      algebraMap (unitBounded (Fin j) w) K f ∈ adjoin F (Set.range β) := fun f => by
    obtain ⟨c, hc, hfc⟩ := exists_eq_sum_towerMonomial (p := p) hsc hl f.2
    have hcb := fun ρ => (unitNorm_subst_le (hasIntegralCoeffs_towerSubst hp hl) (hc ρ)).1
    have hf : f = ∑ ρ, (⟨subst (towerSubst p l) (c ρ), hcb ρ⟩ : unitBounded (Fin j) w) *
        ⟨towerMonomial p l ρ, (hasIntegralCoeffs_towerMonomial hp hl ρ).isUnitBounded⟩ :=
      Subtype.ext (by
        rw [hfc]
        push_cast
        rfl)
    rw [hf, map_sum]
    exact sum_mem fun ρ _ => by
      rw [map_mul]
      refine mul_mem ?_ (subset_adjoin F _ ⟨ρ, rfl⟩)
      exact IntermediateField.algebraMap_mem (adjoin F (Set.range β))
        ⟨_, algebraMap_mem_substField _ (hc ρ) rfl⟩
  have htop : adjoin F (Set.range β) = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := unitBounded (Fin j) w) x
    exact div_mem (hmem a) (hmem b)
  rw [htop] at hfin
  exact topEquiv.toLinearEquiv.finiteDimensional

/-- **(FIN1) Finitely many intermediate fields.** Over a spherically complete field, the field of
fractions `K` of the bounded series has only finitely many intermediate fields over the field
`K(W)` of the composite `W` of an admissible tower whose Artin-Schreier steps have `π ≠ 0`. -/
theorem finite_intermediateField_substField_towerSubst (hsc : IsSphericallyComplete w)
    {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l)
    (hπ : ∀ a π, TowerStep.artinSchreier a π ∈ l → π ≠ 0) :
    Finite (IntermediateField (substField K (hasIntegralCoeffs_towerSubst
      (Fact.out : p.Prime).ne_zero hl)) K) := by
  have := isSeparable_substField_towerSubst K hsc hl hπ
  have := finiteDimensional_substField_towerSubst K hsc hl hπ
  exact Field.finite_intermediateField_of_exists_primitive_element _ _
    (Field.exists_primitive_element _ _)

end Tower

end Polydisc

end Singularity
