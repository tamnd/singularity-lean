/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.RegularPBasis
import Singularity.Valuation.T7MonomialJacobianStep
import Singularity.Valuation.T7MonomialJacobian

/-!
# The regular parameters are a `p`-basis (Target T7)

This file is part of the work on Target T7 (tamnd/singularity-lean#685, item B3.1). It proves the statement `Singularity.RegularParametersArePBasis` of `Singularity/Valuation/T7Coordinates.lean`. Let `k` be a perfect field of characteristic `p`, and let `R` be a regular local ring that is essentially of finite type over `k`, with residue field `k`. Then each regular system of parameters of `R` is a `p`-basis of `R`. The proof is in `Singularity/Algebra/RegularPBasis.lean`. It uses the theorem of Kunz of `Singularity/Algebra/KunzRegular.lean`.

Then the file removes the hypothesis `RegularParametersArePBasis` from the theorems that use it.

## Main results

* `Singularity.regularParametersArePBasis`: the statement `RegularParametersArePBasis` holds.
* `Singularity.exists_isCoordinateFamily_of_isRegularSystemOfParameters`: each regular system of parameters of `R` has derivations that make it a family of coordinates.
* `Singularity.isMonomialModPow_of_isRegularSystemOfParameters`: Proposition 2.8.10 of Volume 9 of the handbook, the last claim, for a regular local domain `R` (item B3.1).
* `Singularity.hasRegularCenter_of_derivLogJacobian_eq_span_of_isRegularSystemOfParameters`: Corollary 2.8.11 of Volume 9 for each regular system of parameters of `R = T_A` (item B4.4), with no hypothesis on coordinates.
* `Singularity.monomialJacobian_of_forall_ringKrullDim_eq_one`: `MJ(F, ν)` in dimension one (Proposition 2.8.14, box B6), if the local ring `T_A` at the center of each regular affine model `A` along `ν` has dimension one and residue field `k`. The coordinate of `T_A` is not a hypothesis now.

## What is not proved

* The statement that `T_A` has dimension one and residue field `k` for the pairs of the class `C(1, k)` (Volume 9, Lemma 2.8.2, part 3, box B1.3) is a hypothesis of `Singularity.monomialJacobian_of_forall_ringKrullDim_eq_one`. `Singularity/Valuation/T7MonomialJacobianOne.lean` proves it and gives `MJ(1, k)`.

## References

* Volume 9, Section 2.8 of the handbook: Proposition 2.8.10, Corollary 2.8.11 and Proposition 2.8.14.
* [Kun69] E. Kunz, Characterizations of regular local rings of characteristic p, Amer. J. Math. 91 (1969).
-/

open IsLocalRing Finset Module Singularity.Algebra

universe u v

namespace Singularity

section RegularParameters

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

variable (p k) in
/-- **The regular parameters are a `p`-basis.** Let `k` be a perfect field of characteristic `p`, and let `R` be a regular local ring that is essentially of finite type over `k`, with residue field `k`. Then each regular system of parameters `z_1, …, z_n` of `R` is a `p`-basis of `R`. -/
theorem regularParametersArePBasis : RegularParametersArePBasis.{u, v} p k := by
  intro R _ _ _ _ _ _ hres n z hz hs
  refine isRingPBasis_of_isRegularLocalRing k hres.2 z ?_ ?_
  · rw [← hs.1, coe_image, coe_univ, Set.image_univ]
  · rw [← hs.2, card_image_of_injective _ hz, card_univ, Fintype.card_fin]

variable {R : Type v} [CommRing R] [IsRegularLocalRing R] [Algebra k R] [Algebra.EssFiniteType k R]
  [CharP R p] [DecidableEq R]

/-- **The regular parameters give a family of coordinates.** Let `R` be a regular local ring that is essentially of finite type over a perfect field `k`, with residue field `k`. Then each regular system of parameters `z` of `R` has derivations `D` such that `D` and `z` are a family of coordinates. -/
theorem exists_isCoordinateFamily_of_isRegularSystemOfParameters
    (hres : Function.Bijective (algebraMap k (ResidueField R)))
    {n : ℕ} {z : Fin n → R} (hz : Function.Injective z)
    (hs : IsRegularSystemOfParameters (univ.image z)) :
    ∃ D : Fin n → Derivation k R R, IsCoordinateFamily p D z :=
  (regularParametersArePBasis p k).exists_isCoordinateFamily hres hz hs

/-- **Proposition 2.8.10, the last claim, for a regular local ring** (Volume 9 of the handbook). Let `R` be a regular local domain that is essentially of finite type over a perfect field `k`, with residue field `k`, and let `z` be a regular system of parameters. Then there are derivations `D` such that `D` and `z` are a family of coordinates, and each `f` with `J_D(f) = z^α R` is monomial modulo `p`-th powers. -/
theorem isMonomialModPow_of_isRegularSystemOfParameters [IsDomain R]
    (hres : Function.Bijective (algebraMap k (ResidueField R)))
    {n : ℕ} {z : Fin n → R} (hz : Function.Injective z)
    (hs : IsRegularSystemOfParameters (univ.image z)) :
    ∃ D : Fin n → Derivation k R R, IsCoordinateFamily p D z ∧
      ∀ {Δ : Finset (Fin n)} {α : Fin n → ℕ} {f : R},
        derivLogJacobian D z Δ f = Ideal.span {∏ i ∈ Δ, z i ^ α i} → IsMonomialModPow p f :=
  (regularParametersArePBasis p k).isMonomialModPow hres hz hs

end RegularParameters

section Corollary

variable {p : ℕ} [Fact p.Prime] {k : Type v} [Field k] [CharP k p]
  {E E' : Type u} [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
  [IsScalarTower k E E']

/-- **Corollary 2.8.11 for each regular system of parameters** (Volume 9 of the handbook). Let `k` be perfect, and let the residue field of the regular local ring `R = T_A` be `k`. Let `z` be a regular system of parameters of `R`. Then there are derivations `D` such that `D` and `z` are a family of coordinates, and for each `θ ∈ E' \ E` with `θ ^ p = f ∈ R` and `J_D(f) = z^α R`, `W` has a regular center on an affine model of `E'/k` that contains `A`. This is `Singularity.RegularParametersArePBasis.hasRegularCenter_of_derivLogJacobian_eq_span` with no hypothesis. -/
theorem hasRegularCenter_of_derivLogJacobian_eq_span_of_isRegularSystemOfParameters
    [PerfectRing k p] (hfin : finrank E E' = p)
    (W : ValuationSubring E') {A : Subalgebra k E} (hAV : ∀ a ∈ A, a ∈ W.comap (algebraMap E E'))
    (hA : IsAffineModel A)
    [IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring)]
    [DecidableEq (centerSubring (W.comap (algebraMap E E')) A.toSubring)]
    (hκ : Function.Bijective
      (algebraMap k (ResidueField (centerSubring (W.comap (algebraMap E E')) A.toSubring))))
    {n : ℕ} {z : Fin n → centerSubring (W.comap (algebraMap E E')) A.toSubring}
    (hz : Function.Injective z) (hs : IsRegularSystemOfParameters (univ.image z)) :
    ∃ D : Fin n → Derivation k (centerSubring (W.comap (algebraMap E E')) A.toSubring)
        (centerSubring (W.comap (algebraMap E E')) A.toSubring),
      IsCoordinateFamily p D z ∧
        ∀ {θ : E'}, θ ∉ Set.range (algebraMap E E') →
          ∀ {f : centerSubring (W.comap (algebraMap E E')) A.toSubring},
            algebraMap E E' (f : E) = θ ^ p → ∀ {Δ : Finset (Fin n)} {α : Fin n → ℕ},
              derivLogJacobian D z Δ f = Ideal.span {∏ i ∈ Δ, z i ^ α i} →
                HasRegularCenter k W (algebraMap E E' '' (A : Set E)) :=
  (regularParametersArePBasis p k).hasRegularCenter_of_derivLogJacobian_eq_span hfin W hAV hA hκ
    hz hs

end Corollary

section Pair

variable (p : ℕ) [Fact p.Prime] (k : Type v) [Field k] [CharP k p] [PerfectRing k p]
  {F : Type u} [Field F] [Algebra k F]

/-- **`MJ(F, ν)` in dimension one** (Volume 9, Proposition 2.8.14 of the handbook, Proposition 11.6.3 of the textbook). Let `k` be a perfect field of characteristic `p`, and let `V` be a valuation subring of `F`. Assume that for each intermediate field `M` of `F/k` with `[F : M] < ∞` and each affine model `A ⊆ V ∩ M` of `M/k` whose local ring `T_A` at the center is regular, `T_A` has dimension one and residue field `k`. Then `MJ(F, V)` holds, with `A' = A`.

A generator `x` of the maximal ideal of `T_A` is a regular system of parameters, so it is a `p`-basis (`Singularity.regularParametersArePBasis`). The derivation `∂_x` of the `p`-basis and `x` are a family of coordinates, and `Singularity.monomialJacobian_of_forall_exists_coordinate` applies. -/
theorem monomialJacobian_of_forall_ringKrullDim_eq_one (V : ValuationSubring F)
    (hdim : ∀ (M : Type u) [Field M] [Algebra k M] [Algebra M F] [IsScalarTower k M F],
      FiniteDimensional M F → ∀ A : Subalgebra k M,
      (∀ a ∈ A, a ∈ V.comap (algebraMap M F)) → IsAffineModel A →
        ∀ [IsRegularLocalRing (centerSubring (V.comap (algebraMap M F)) A.toSubring)],
          ringKrullDim (centerSubring (V.comap (algebraMap M F)) A.toSubring) = 1 ∧
            Function.Surjective
              (algebraMap k (ResidueField (centerSubring (V.comap (algebraMap M F)) A.toSubring)))) :
    MonomialJacobian p k V := by
  classical
  refine monomialJacobian_of_forall_exists_coordinate p k V ?_
  intro M _ _ _ _ hfin A hAV hA _
  obtain ⟨hd, hκ⟩ := hdim M hfin A hAV hA
  set T := centerSubring (V.comap (algebraMap M F)) A.toSubring
  have := essFiniteType_centerSubring (V := V.comap (algebraMap M F)) hA.1
  have : CharP T p := charP_of_injective_algebraMap (algebraMap k T).injective p
  obtain ⟨s, hs⟩ := exists_isRegularSystemOfParameters (R := T)
  have hcard : s.card = 1 := by
    have h2 := hs.2
    rw [hd] at h2
    exact_mod_cast h2
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hcard
  let z : Fin 1 → T := fun _ => y
  have hz : Ideal.span (Set.range z) = maximalIdeal T := by
    rw [← hs.1, Finset.coe_singleton]
    exact congrArg Ideal.span Set.range_const
  have hB := isRingPBasis_of_isRegularLocalRing k hκ z hz (by rw [hd, Nat.cast_one])
  have hk : ∀ a : k, ∃ b : T, b ^ p = algebraMap k T a := exists_pow_eq_algebraMap p
  refine ⟨fun i => ((hB.derivation hk) i).restrictScalars ℤ, z,
    (hB.isCoordinateFamily hk).restrictScalars, ?_⟩
  rw [← hz]
  exact congrArg Ideal.span Set.range_const

end Pair

end Singularity
