/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FFiniteCatenary
import Singularity.Algebra.FFiniteGRing
import Singularity.Algebra.KunzExcellence

/-!
# F-finite Noetherian rings are excellent

This file proves Theorem 3.4.5 of Volume 10 of the handbook, the theorem of Kunz that every F-finite Noetherian ring of characteristic `p` is excellent ([Kunz76, Theorem 2.5]). So the named input `Singularity.Algebra.KunzExcellence` of Appendix A.1.2 holds.

## Main results

* `Singularity.Algebra.isUniversallyCatenary_of_isFFinite`: an F-finite Noetherian ring of characteristic `p` is universally catenary.
* `Singularity.Algebra.isExcellent_of_isFFinite`: an F-finite Noetherian ring of characteristic `p` is excellent.
* `Singularity.Algebra.kunzExcellence`: the named input `KunzExcellence p` holds.

## The proof

The ring is quasi-excellent: it is a G-ring because the relative Frobenius of each completion of a local ring is bijective (`Singularity.Algebra.isGRing_of_isFFinite`), and it is J-2 because its regular locus is the free locus of `F_* A` (`Singularity.Algebra.isJ2_of_isFFinite`). It is catenary because the `p`-degree of the residue fields drops by one along each step of a saturated chain of primes (`Singularity.Algebra.isCatenary_of_isFFinite`). A finitely generated algebra over it is Noetherian, of characteristic `p` or zero, and F-finite (`Singularity.IsFFinite.of_finiteType`), so it is catenary too, and the ring is universally catenary.

## References

* [Kunz76] E. Kunz, On Noetherian rings of characteristic p, Amer. J. Math. 98 (1976).
-/

universe u

namespace Singularity.Algebra

/-- **Theorem 3.4.5, the universally catenary part (Kunz [Kunz76, Proposition 2.3]).** An F-finite Noetherian ring of characteristic `p` is universally catenary. A finitely generated algebra `B` over it is Noetherian and F-finite. If `B` is zero it has no primes, and otherwise it has characteristic `p`, so it is catenary. -/
theorem isUniversallyCatenary_of_isFFinite {A : Type u} [CommRing A] [IsNoetherianRing A]
    {p : ℕ} [Fact p.Prime] [CharP A p] (hA : IsFFinite A p) : IsUniversallyCatenary A := by
  intro B _ _ _
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  rcases subsingleton_or_nontrivial B with hB | hB
  · intro s
    exact (s.head.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (Subsingleton.elim (0 : B) 1 ▸ s.head.asIdeal.zero_mem))).elim
  · have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rw [← map_natCast (algebraMap A B), CharP.cast_eq_zero, map_zero])
    exact isCatenary_of_isFFinite (p := p) (hA.of_finiteType (B := B))

/-- **Theorem 3.4.5 (Kunz [Kunz76, Theorem 2.5]).** An F-finite Noetherian ring of characteristic `p` is excellent. -/
theorem isExcellent_of_isFFinite {A : Type u} [CommRing A] [IsNoetherianRing A] {p : ℕ}
    [Fact p.Prime] [CharP A p] (hA : IsFFinite A p) : IsExcellent A :=
  ⟨isQuasiExcellent_of_isFFinite hA, isUniversallyCatenary_of_isFFinite hA⟩

/-- **Theorem 3.4.5 (Kunz [Kunz76, Theorem 2.5])**: the named input `KunzExcellence p` of Appendix A.1.2 holds. -/
theorem kunzExcellence (p : ℕ) [Fact p.Prime] : KunzExcellence.{u} p :=
  fun _ _ _ _ hA => isExcellent_of_isFFinite hA

end Singularity.Algebra
