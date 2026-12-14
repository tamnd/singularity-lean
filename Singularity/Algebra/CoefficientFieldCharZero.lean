/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Henselian
import Singularity.Algebra.CohenRegular

/-!
# Coefficient fields in characteristic zero

This file proves Volume 1, Theorem 4.4.4 of the handbook when the residue field has characteristic `0`. Let `(R, m, κ)` be a local ring that is complete and separated for the `m`-adic topology, and let `char κ = 0`. Then `R` has a coefficient field: a subring `K` of `R` that is a field and maps onto `κ`.

The proof takes a subring `K` of `R` that is maximal among the subrings on which the residue map is injective. Zorn's lemma gives `K`, because the union of a chain of such subrings is again such a subring. Each nonzero `x ∈ K` is a unit of `R`, and the elements `r` with `y * r ∈ K` for some `y ∈ K` with `y ∉ m` form a larger such subring. So `x⁻¹ ∈ K` and `K` is a field. Let `b ∈ κ`. If `b` is transcendental over `K`, then for each lift `a` of `b` the subring `K[a]` is such a subring, so `a ∈ K`. If `b` is algebraic over `K`, then its minimal polynomial `f` is separable because `char K = 0`. The lemma of Hensel gives a root `a` of `f` in `R` that lifts `b`. Each polynomial `p` with `p (b) = 0` is a multiple of `f`, so `p (a) = 0`, and again `K[a]` is such a subring. So `a ∈ K` and `K → κ` is surjective.

With the results of `Singularity.Algebra.CohenRegular`, this gives the Cohen structure theorem (Volume 1, Theorem 4.4.7 of the handbook) when `char κ = 0`.

## Main results

* `exists_mul_eq_one_of_maximal`: a maximal subring on which the residue map is injective is a field.
* `mem_of_maximal_of_eval₂_eq_zero`: such a maximal subring contains each element `a` whose polynomial relations over `K` are the same as those of its residue.
* `exists_coefficientField_of_charZero`: a complete local ring with residue field of characteristic `0` has a coefficient field.
* `exists_field_algebra_of_charZero`: the same result in the form of a field `K` with a `K`-algebra structure on `R`.
* `nonempty_ringEquiv_mvPowerSeries_of_charZero`: the Cohen structure theorem `R ≃ κ[[X_1, ..., X_d]]` for a complete regular local ring with residue field of characteristic `0`.

## References

* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings, Trans. Amer. Math. Soc. 59 (1946).
-/

universe u

open IsLocalRing Polynomial

namespace Singularity.Algebra

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Let `K` be a subring of `R` that is maximal among the subrings on which the residue map is injective. Then each nonzero element of `K` has an inverse in `K`. -/
theorem exists_mul_eq_one_of_maximal {K : Subring R}
    (hK : Maximal (fun L : Subring R => ∀ x ∈ L, residue R x = 0 → x = 0) K)
    {x : R} (hx : x ∈ K) (hx0 : x ≠ 0) : ∃ y ∈ K, x * y = 1 := by
  let T : Subring R :=
    { carrier := {r | ∃ y ∈ K, residue R y ≠ 0 ∧ y * r ∈ K}
      mul_mem' := by
        rintro a b ⟨y, hy, hy0, hya⟩ ⟨z, hz, hz0, hzb⟩
        refine ⟨y * z, K.mul_mem hy hz, by rw [map_mul]; exact mul_ne_zero hy0 hz0, ?_⟩
        have e : y * z * (a * b) = (y * a) * (z * b) := by ring
        rw [e]
        exact K.mul_mem hya hzb
      one_mem' := ⟨1, K.one_mem, by rw [map_one]; exact one_ne_zero, by
        rw [mul_one]; exact K.one_mem⟩
      add_mem' := by
        rintro a b ⟨y, hy, hy0, hya⟩ ⟨z, hz, hz0, hzb⟩
        refine ⟨y * z, K.mul_mem hy hz, by rw [map_mul]; exact mul_ne_zero hy0 hz0, ?_⟩
        have e : y * z * (a + b) = z * (y * a) + y * (z * b) := by ring
        rw [e]
        exact K.add_mem (K.mul_mem hz hya) (K.mul_mem hy hzb)
      zero_mem' := ⟨1, K.one_mem, by rw [map_one]; exact one_ne_zero, by
        rw [mul_zero]; exact K.zero_mem⟩
      neg_mem' := by
        rintro a ⟨y, hy, hy0, hya⟩
        refine ⟨y, hy, hy0, ?_⟩
        rw [mul_neg]
        exact K.neg_mem hya }
  have hKT : K ≤ T := fun r hr =>
    ⟨1, K.one_mem, by rw [map_one]; exact one_ne_zero, by rw [one_mul]; exact hr⟩
  have hT : ∀ r ∈ T, residue R r = 0 → r = 0 := by
    rintro r ⟨y, hy, hy0, hyr⟩ hr
    have h1 : y * r = 0 := hK.1 _ hyr (by rw [map_mul, hr, mul_zero])
    exact ((residue_ne_zero_iff_isUnit y).mp hy0).mul_right_eq_zero.mp h1
  have hx1 : residue R x ≠ 0 := fun h => hx0 (hK.1 x hx h)
  obtain ⟨u, hu⟩ := ((residue_ne_zero_iff_isUnit x).mp hx1).exists_right_inv
  have huT : u ∈ T := ⟨x, hx, hx1, by rw [hu]; exact K.one_mem⟩
  exact ⟨u, hK.2 hT hKT huT, hu⟩

/-- Let `K` be a subring of `R` that is maximal among the subrings on which the residue map is injective. Let `a ∈ R` be such that each polynomial `p` over `K` with `p (residue a) = 0` also has `p (a) = 0`. Then `a ∈ K`. -/
theorem mem_of_maximal_of_eval₂_eq_zero {K : Subring R}
    (hK : Maximal (fun L : Subring R => ∀ x ∈ L, residue R x = 0 → x = 0) K) {a : R}
    (ha : ∀ p : K[X], p.eval₂ ((residue R).comp K.subtype) (residue R a) = 0 →
      p.eval₂ K.subtype a = 0) : a ∈ K := by
  let L : Subring R := (eval₂RingHom K.subtype a).range
  have hKL : K ≤ L := fun r hr => ⟨C ⟨r, hr⟩, by simp⟩
  have hL : ∀ r ∈ L, residue R r = 0 → r = 0 := by
    intro r hr h
    obtain ⟨p, rfl⟩ := RingHom.mem_range.mp hr
    rw [coe_eval₂RingHom] at h ⊢
    exact ha p (by rw [← hom_eval₂]; exact h)
  exact hK.2 hL hKL ⟨X, by simp⟩

/-- Volume 1, Theorem 4.4.4 of the handbook, in the case of characteristic `0`. Let `R` be a local ring that is complete and separated for the `m`-adic topology, and let the residue field `κ` have characteristic `0`. Then `R` has a coefficient field: a subring `K` in which each nonzero element is a unit, such that the residue map `K → κ` is surjective. -/
theorem exists_coefficientField_of_charZero [IsAdicComplete (maximalIdeal R) R]
    [CharZero (ResidueField R)] :
    ∃ K : Subring R, (∀ x : K, x ≠ 0 → IsUnit x) ∧
      Function.Surjective fun k : K => residue R k := by
  let P : Subring R → Prop := fun L => ∀ x ∈ L, residue R x = 0 → x = 0
  have hbot : P ⊥ := by
    intro x hx h
    obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hx
    rw [map_intCast, Int.cast_eq_zero] at h
    rw [h, Int.cast_zero]
  have hchain : ∀ c ⊆ {L | P L}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {L | P L}, ∀ z ∈ c, z ≤ ub := by
    intro c hcP hc y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro x hx h
    obtain ⟨L, hL, hxL⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn).mp hx
    exact hcP hL x hxL h
  obtain ⟨K, -, hK⟩ := zorn_le_nonempty₀ {L | P L} hchain ⊥ hbot
  have hK' : Maximal P K := hK
  have hinv : ∀ x : K, x ≠ 0 → ∃ y : K, x * y = 1 := by
    rintro ⟨x, hx⟩ hx0
    obtain ⟨y, hy, hxy⟩ :=
      exists_mul_eq_one_of_maximal hK' hx (fun h => hx0 (Subtype.ext h))
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  refine ⟨K, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hinv x hx
    exact IsUnit.of_mul_eq_one y hy
  have hfield : IsField K := ⟨exists_pair_ne K, mul_comm, fun ha => hinv _ ha⟩
  intro b
  obtain ⟨a₀, rfl⟩ := residue_surjective b
  suffices h : ∃ a : R, residue R a = residue R a₀ ∧ ∀ p : K[X],
      p.eval₂ ((residue R).comp K.subtype) (residue R a) = 0 → p.eval₂ K.subtype a = 0 by
    obtain ⟨a, ha, hp⟩ := h
    exact ⟨⟨a, mem_of_maximal_of_eval₂_eq_zero hK' hp⟩, ha⟩
  let _ : Field K := hfield.toField
  let φ : K →+* ResidueField R := (residue R).comp K.subtype
  let _ : Algebra K (ResidueField R) := φ.toAlgebra
  have _ : CharZero K := φ.charZero
  by_cases hint : IsIntegral K (residue R a₀)
  · have hf0 : (minpoly K (residue R a₀)).eval₂ φ (residue R a₀) = 0 := by
      have h := minpoly.aeval K (residue R a₀)
      rw [aeval_def] at h
      exact h
    have hsep : (minpoly K (residue R a₀)).Separable := (minpoly.irreducible hint).separable
    have hd : (derivative (minpoly K (residue R a₀))).eval₂ φ (residue R a₀) ≠ 0 :=
      hsep.eval₂_derivative_ne_zero φ hf0
    have hmon : ((minpoly K (residue R a₀)).map K.subtype).Monic :=
      (minpoly.monic hint).map _
    have h1 : ((minpoly K (residue R a₀)).map K.subtype).eval a₀ ∈ maximalIdeal R := by
      rw [eval_map, ← residue_eq_zero_iff, hom_eval₂]
      exact hf0
    have h2 : IsUnit (Ideal.Quotient.mk (maximalIdeal R)
        ((derivative ((minpoly K (residue R a₀)).map K.subtype)).eval a₀)) := by
      change IsUnit (residue R _)
      rw [derivative_map, eval_map, hom_eval₂]
      exact isUnit_iff_ne_zero.mpr hd
    obtain ⟨a, ha, ha'⟩ :=
      HenselianRing.is_henselian (I := maximalIdeal R) _ hmon a₀ h1 h2
    have hres : residue R a = residue R a₀ := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      exact ha'
    have hroot : (minpoly K (residue R a₀)).eval₂ K.subtype a = 0 := by
      rw [← eval_map]
      exact ha
    refine ⟨a, hres, fun p hp => ?_⟩
    rw [hres] at hp
    have hp' : aeval (residue R a₀) p = 0 := by
      rw [aeval_def]
      exact hp
    obtain ⟨q, rfl⟩ := minpoly.dvd K (residue R a₀) hp'
    rw [eval₂_mul, hroot, zero_mul]
  · refine ⟨a₀, rfl, fun p hp => ?_⟩
    have hp0 : p = 0 := by
      by_contra hp0
      exact hint (IsAlgebraic.isIntegral ⟨p, hp0, by rw [aeval_def]; exact hp⟩)
    rw [hp0, eval₂_zero]

/-- Volume 1, Theorem 4.4.4 of the handbook, in the case of characteristic `0`, in the form used by `nonempty_algEquiv_mvPowerSeries_of_isRegularLocalRing`. Let `R` be a local ring that is complete and separated for the `m`-adic topology, and let the residue field have characteristic `0`. Then there is a field `K` with a `K`-algebra structure on `R` such that the map `K → κ` is surjective. -/
theorem exists_field_algebra_of_charZero [IsAdicComplete (maximalIdeal R) R]
    [CharZero (ResidueField R)] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra K R),
      Function.Surjective fun k : K => residue R (algebraMap K R k) := by
  obtain ⟨K, hunit, hsurj⟩ := exists_coefficientField_of_charZero (R := R)
  have hfield : IsField K :=
    ⟨exists_pair_ne K, mul_comm, fun ha => (hunit _ ha).exists_right_inv⟩
  let _ : Field K := hfield.toField
  exact ⟨K, inferInstance, K.subtype.toAlgebra, hsurj⟩

/-- The Cohen structure theorem in characteristic `0` (Volume 1, Theorem 4.4.7 of the handbook). Let `R` be a regular local ring that is complete and separated for the `m`-adic topology, and let the residue field `κ` have characteristic `0`. Let `d = spanFinrank m`. Then `R` is isomorphic to `κ[[X_1, ..., X_d]]`. -/
theorem nonempty_ringEquiv_mvPowerSeries_of_charZero {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R] [CharZero (ResidueField R)] :
    Nonempty (MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃+* R) := by
  obtain ⟨K, _, _, hK⟩ := exists_field_algebra_of_charZero (R := R)
  obtain ⟨e⟩ := nonempty_algEquiv_mvPowerSeries_of_isRegularLocalRing hK
  let c := coefficientFieldEquivResidue hK
  let m : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃+*
      MvPowerSeries (Fin (maximalIdeal R).spanFinrank) K :=
    RingEquiv.ofRingHom (MvPowerSeries.map (c.symm : ResidueField R →+* K))
      (MvPowerSeries.map (c : K →+* ResidueField R))
      (RingHom.ext fun f => MvPowerSeries.ext fun n => by simp)
      (RingHom.ext fun f => MvPowerSeries.ext fun n => by simp)
  exact ⟨m.trans e.toRingEquiv⟩

end Singularity.Algebra
