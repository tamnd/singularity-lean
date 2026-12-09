/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.Lifting
import Singularity.Control.ToricMonoidNormal
import Singularity.Scheme.LogRegularNormal

/-!
# Proposition 9.1.2(b): log regular local rings are normal and Cohen-Macaulay

This file states Proposition 9.1.2(b) of Volume 10 of the handbook (node SG0V100902) as one result: a log regular local ring is a normal domain and Cohen-Macaulay. The book states it for the local rings of a scheme `W` of finite type over an F-finite field `k`, so these rings have characteristic `p`.

The domain and normality parts are proved in characteristic `p`: `LogChart.isDomain` (`Singularity/Control/LogCompletionFlat.lean`) and `LogChart.isIntegrallyClosed` (`Singularity/Control/ToricMonoidNormal.lean`). The Cohen-Macaulay part is Kato's theorem [Kat94, Theorem 4.1], through Hochster's theorem that normal monoid algebras are Cohen-Macaulay. It stays the cited input `KatoLogRegularNormal` (Theorem 6.3.5(1), item A.3.1(a) of Appendix A), which is a hypothesis here, and only its Cohen-Macaulay part is used.

## Main results

* `IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay`: Proposition 9.1.2(b) for a Noetherian local ring of characteristic `p`.
* `isDomain_isIntegrallyClosed_isCohenMacaulay_of_isLogRegularAt`: Proposition 9.1.2(b) at the local rings of a scheme locally of finite type over a field of characteristic `p`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

/-- **Proposition 9.1.2(b)** of Volume 10 of the handbook (Kato [Kat94, Theorem 4.1]). A Noetherian local ring `R` of characteristic `p` that is log regular for an ideal `P` is a normal domain and Cohen-Macaulay. The domain and normality parts are proved (`LogChart.isDomain`, `LogChart.isIntegrallyClosed`). The Cohen-Macaulay part is taken from the cited input `KatoLogRegularNormal`, the hypothesis `hK`. -/
theorem IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay (hK : KatoLogRegularNormal.{u})
    (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CharP R p] {P : Ideal R} (h : IsLogRegular R P) :
    IsDomain R ∧ IsIntegrallyClosed R ∧ Algebra.IsCohenMacaulayLocalRing R := by
  obtain ⟨C⟩ := h
  exact ⟨C.isDomain p, C.isIntegrallyClosed p, (hK R P ⟨C⟩).2.2⟩

/-- **Proposition 9.1.2(b)** of Volume 10 of the handbook at the points of a scheme. Let `W` be a scheme locally of finite type over a field `k` of characteristic `p` and `π` an ideal sheaf on `W`. If the local ring of `W` at `x` is log regular for `π`, it is a normal domain and Cohen-Macaulay. The Cohen-Macaulay part is taken from the cited input `KatoLogRegularNormal`, the hypothesis `hK`. -/
theorem isDomain_isIntegrallyClosed_isCohenMacaulay_of_isLogRegularAt
    (hK : KatoLogRegularNormal.{u}) {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] {π : W.IdealSheafData}
    {x : W} (hx : IsLogRegularAt π x) :
    IsDomain (W.presheaf.stalk x) ∧ IsIntegrallyClosed (W.presheaf.stalk x) ∧
      Algebra.IsCohenMacaulayLocalRing (W.presheaf.stalk x) := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  have : CharP (W.presheaf.stalk x) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (natCast_eq_zero_stalk k f x)
  exact IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay hK p hx

end Singularity
