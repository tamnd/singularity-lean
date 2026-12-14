/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Teichmuller
import Singularity.Algebra.CohenRegular

/-!
# Coefficient fields in characteristic `p` with a perfect residue field

This file proves the existence of a coefficient field for a complete local ring of characteristic `p` whose residue field is perfect. It then proves the Cohen structure theorem in this case.

Let `(R, m, κ)` be a local ring of characteristic `p` that is complete and separated for the `m`-adic topology, and let `κ` be perfect. For `a ∈ κ`, let `a_e ∈ R` lift `a^(1/p^e)`. The elements `a_e^(p^e)` form a Cauchy sequence, and its limit `τ a` does not depend on the lifts. This is the Teichmüller map of Mathlib, `Perfection.teichmuller`, which is multiplicative. In characteristic `p` the Frobenius map is additive, so `τ` is also additive. Thus `τ` is a ring map `κ → R` with `residue (τ a) = a`, and its image is a coefficient field.

With this coefficient field, `Singularity.Algebra.nonempty_algEquiv_mvPowerSeries_of_isRegularLocalRing` shows that a complete regular local ring `R` of this kind is isomorphic to `κ[[X_1, ..., X_d]]`, where `d = spanFinrank m`.

## Main results

* `charP_residueField`: the residue field of a local ring of characteristic `p` has characteristic `p`.
* `teichmuller_add`: in characteristic `p`, the Teichmüller map is additive.
* `teichmullerRingHom`: the Teichmüller map as a ring map `Perfection (R ⧸ I) p →+* R`.
* `exists_ringHom_residue_section_of_perfectRing`: a ring section `κ → R` of the residue map (Volume 1, Theorem 4.4.4 of the handbook, in the case of a perfect residue field).
* `nonempty_ringEquiv_mvPowerSeries_of_perfectRing`: the Cohen structure theorem `R ≅ κ[[X_1, ..., X_d]]` in this case (Volume 1, Theorem 4.4.7 of the handbook).

## References

* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings, Trans. Amer. Math. Soc. 59 (1946).
-/

universe u

namespace Singularity.Algebra

open IsLocalRing

/-- The residue field of a local ring of characteristic `p` has characteristic `p`. -/
theorem charP_residueField (R : Type*) [CommRing R] [IsLocalRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] : CharP (ResidueField R) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (residue R), CharP.cast_eq_zero, map_zero])

section Teichmuller

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (I : Ideal R)
  [CharP (R ⧸ I) p] [IsAdicComplete I R]

/-- Let `R` be a ring of characteristic `p` that is complete and separated for the `I`-adic topology. Then the Teichmüller map `Perfection (R ⧸ I) p → R` is additive. -/
theorem teichmuller_add (x y : Perfection (R ⧸ I) p) :
    Perfection.teichmuller p I (x + y) =
      Perfection.teichmuller p I x + Perfection.teichmuller p I y := by
  refine Perfection.teichmuller_spec fun n => ?_
  refine ⟨(Perfection.coeff _ p n x).out + (Perfection.coeff _ p n y).out, by simp, ?_⟩
  rw [add_pow_char_pow]
  exact (Perfection.teichmuller_sModEq (by simp)).symm.add
    (Perfection.teichmuller_sModEq (by simp)).symm

/-- Let `R` be a ring of characteristic `p` that is complete and separated for the `I`-adic topology. This is the Teichmüller map as a ring map `Perfection (R ⧸ I) p →+* R`. -/
noncomputable def teichmullerRingHom : Perfection (R ⧸ I) p →+* R where
  toMonoidHom := Perfection.teichmuller p I
  map_zero' := Perfection.teichmuller_zero
  map_add' := teichmuller_add p I

/-- The Teichmüller ring map composed with the quotient map `R → R ⧸ I` is the coefficient of index `0`. -/
theorem mk_teichmullerRingHom (x : Perfection (R ⧸ I) p) :
    Ideal.Quotient.mk I (teichmullerRingHom p I x) = Perfection.coeff _ p 0 x :=
  Perfection.mk_teichmuller x

end Teichmuller

/-- Volume 1, Theorem 4.4.4 of the handbook, in the case of a perfect residue field. Let `(R, m, κ)` be a local ring of characteristic `p` that is complete and separated for the `m`-adic topology, and let `κ` be perfect. Then the residue map `R → κ` has a section `τ : κ → R` that is a ring map. The map `τ` is the Teichmüller map, and its image is a coefficient field of `R`. -/
theorem exists_ringHom_residue_section_of_perfectRing {R : Type u} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime] [CharP R p]
    [PerfectRing (ResidueField R) p] :
    ∃ τ : ResidueField R →+* R, ∀ a, residue R (τ a) = a := by
  have hκ : CharP (ResidueField R) p := charP_residueField R p
  have : CharP (R ⧸ maximalIdeal R) p := hκ
  let σ : ResidueField R →+* Perfection (ResidueField R) p :=
    Perfection.lift p (ResidueField R) (ResidueField R) (RingHom.id _)
  let τ : ResidueField R →+* R := (teichmullerRingHom p (maximalIdeal R)).comp σ
  refine ⟨τ, fun a => ?_⟩
  exact (mk_teichmullerRingHom p (maximalIdeal R) (σ a)).trans rfl

/-- Volume 1, Theorem 4.4.7 of the handbook, the Cohen structure theorem, in the case of characteristic `p` and a perfect residue field. Let `(R, m, κ)` be a regular local ring of characteristic `p` that is complete and separated for the `m`-adic topology, and let `κ` be perfect. Let `d = spanFinrank m`. Then `R` is isomorphic to the power series ring `κ[[X_1, ..., X_d]]`. -/
theorem nonempty_ringEquiv_mvPowerSeries_of_perfectRing {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime]
    [CharP R p] [PerfectRing (ResidueField R) p] :
    Nonempty (MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃+* R) := by
  obtain ⟨τ, hτ⟩ := exists_ringHom_residue_section_of_perfectRing (R := R) p
  let : Algebra (ResidueField R) R := τ.toAlgebra
  obtain ⟨e⟩ := nonempty_algEquiv_mvPowerSeries_of_isRegularLocalRing (R := R)
    (K := ResidueField R) fun a => ⟨a, hτ a⟩
  exact ⟨e.toRingEquiv⟩

end Singularity.Algebra
