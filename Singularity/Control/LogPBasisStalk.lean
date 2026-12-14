/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogCompletionFlat
import Singularity.Algebra.FrobeniusPushforward
import Singularity.Monomialization.PBasis.LocalDegree
import Singularity.Scheme.StalkFiniteType

/-!
# Log `p`-bases of the local rings of a scheme of finite type over an F-finite field

This file proves Step 2 of the proof of Theorem 9.1.4 of Volume 10 of the handbook. Let `R` be a local domain of characteristic `p`, essentially of finite type over an F-finite field `k`, with a log chart `C` and elements `b_1, …, b_s` of `R` that lift an absolute `p`-basis of the residue field `κ`. Then the `e^a`, the `y_l` and the `b_m` form a log `p`-basis of `R`: the relative Frobenius `F_*A ⊗_A R → R` is bijective, where `A = 𝔽_p[Q][Y, B]`.

The map is onto by Nakayama's lemma (`LogChart.surjective_relativeFrobenius`), since `R` is Noetherian and `F_*R` is finite over `R`. It is one to one by a rank count (`LogChart.injective_relativeFrobenius`): `R` is flat over `𝔽_p[Q]` by Step 1 (`LogChart.flat_coordMap_comp_C`), and the fraction field `K` of `R` has `[K : K^p] = p^(r + c + s)` by Theorem 3.2.4(d), `pdeg K = dim R + pdeg κ`, with `dim R = r + c` and `pdeg κ = s`.

With Step 3 (`LogChart.hasLogLifting_of_isLogPBasis`) this gives the lifting property and Theorem 9.1.4 at the local rings of a scheme of finite type over `k`.

## Main results

* `LogChart.isLogPBasis_of_essFiniteType`: Theorem 9.1.4, Step 2.
* `LogChart.isLogPBasis_stalk`: the same at the local rings of a scheme of finite type over `k`.
* `hasLogLifting_stalk`, `existsUnique_isLogTaylorMap_stalk`: the lifting property and Theorem 9.1.4, the existence and uniqueness of log Taylor maps, at the local rings of a scheme of finite type over an F-finite field.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

namespace LogChart

variable {p : ℕ}

/-- **Theorem 9.1.4, Step 2** (Volume 10 of the handbook). Let `R` be a local domain of characteristic `p`, essentially of finite type over an F-finite field `k`, with a log chart `C`, and let `b_1, …, b_s` lift an absolute `p`-basis of the residue field. Then the `e^a`, the `y_l` and the `b_m` form a log `p`-basis of `R`. The relative Frobenius is onto by Nakayama's lemma, and one to one because `R` is flat over `𝔽_p[Q]` (Step 1) and `[K : K^p] = p^(r + c + s)` (Theorem 3.2.4(d)). -/
theorem isLogPBasis_of_essFiniteType [Fact p.Prime] {k R : Type u} [Field k] [CharP k p]
    (hk : IsFFiniteField k p) [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra k R]
    [Algebra.EssFiniteType k R] [CharP R p] {P : Ideal R} (C : LogChart R P) {s : ℕ}
    {b : Fin s → R} [ExpChar (ResidueField R) p]
    (hb : IsAbsolutePBasis p fun m => residue R (b m)) : C.IsLogPBasis p b := by
  have : IsNoetherianRing R := Algebra.EssFiniteType.isNoetherianRing k R
  have : Module.Finite R (Algebra.FrobeniusPushforward R p) :=
    Algebra.finite_frobeniusPushforward_of_isFFiniteField k hk
  have hsurj := C.surjective_relativeFrobenius hb
  have hrank : Module.finrank (frobenius (FractionRing R) p).fieldRange (FractionRing R) =
      p ^ (C.rank + C.dim + s) := by
    rw [finrank_frobenius_fractionRing_eq_pow hk C.ringKrullDim_eq.symm b hb, add_comm C.rank]
  exact ⟨C.injective_relativeFrobenius (C.flat_coordMap_comp_C p b) hrank hsurj, hsurj⟩

/-- **Theorem 9.1.4, Step 2**, at the local rings of a scheme. Let `W` be a scheme locally of finite type over an F-finite field `k` of characteristic `p` and `R` the local ring of `W` at `x`, a domain. For every log chart `C` of `R` and every family `b` of elements of `R` that lift an absolute `p`-basis of the residue field, the `e^a`, the `y_l` and the `b_m` form a log `p`-basis of `R`. -/
theorem isLogPBasis_stalk [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (x : W) [IsDomain (W.presheaf.stalk x)] [CharP (W.presheaf.stalk x) p] {P : Ideal _}
    (C : LogChart (W.presheaf.stalk x) P) {s : ℕ} (b : Fin s → W.presheaf.stalk x)
    (hb : ∃ _ : ExpChar (ResidueField (W.presheaf.stalk x)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m))) : C.IsLogPBasis p b := by
  obtain ⟨_, hb⟩ := hb
  let _ := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ W.presheaf.germ ⊤ x trivial).hom.toAlgebra
  have : Algebra.EssFiniteType k (W.presheaf.stalk x) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact essFiniteType_stalk k f x
  exact isLogPBasis_of_essFiniteType hk C hb

end LogChart

/-- **Theorem 9.1.4, Step 3**, at the local rings of a scheme: the local ring `R` of a scheme of finite type over an F-finite field at a point where it is a domain, with a log chart `C` and lifts `b` of an absolute `p`-basis of the residue field, has the lifting property for `C` and `b`. -/
theorem hasLogLifting_stalk {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (x : W) [IsDomain (W.presheaf.stalk x)] {P : Ideal _}
    (C : LogChart (W.presheaf.stalk x) P) {s : ℕ} (b : Fin s → W.presheaf.stalk x)
    (hb : ∃ _ : ExpChar (ResidueField (W.presheaf.stalk x)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m))) : C.HasLogLifting p b := by
  have : CharP (W.presheaf.stalk x) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (natCast_eq_zero_stalk k f x)
  exact LogChart.hasLogLifting_of_isLogPBasis (LogChart.isLogPBasis_stalk k hk f x C b hb)

/-- **Theorem 9.1.4** (Volume 10 of the handbook) at the local rings of a scheme: the local ring `R` of a scheme of finite type over an F-finite field at a point where it is a domain, with a log chart `C` and lifts `b` of an absolute `p`-basis of the residue field, has exactly one log Taylor map for `C` and `b`. -/
theorem existsUnique_isLogTaylorMap_stalk {p : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] (hk : IsFFiniteField k p) {W : Scheme.{u}} (f : W ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (x : W) [IsDomain (W.presheaf.stalk x)] {P : Ideal _}
    (C : LogChart (W.presheaf.stalk x) P) {s : ℕ} (b : Fin s → W.presheaf.stalk x)
    (hb : ∃ _ : ExpChar (ResidueField (W.presheaf.stalk x)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m))) :
    ∃! τ : W.presheaf.stalk x →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) _,
      IsLogTaylorMap C b τ :=
  C.existsUnique_isLogTaylorMap (hasLogLifting_stalk k hk f x C b hb)
    (natCast_eq_zero_stalk k f x)

end Singularity
