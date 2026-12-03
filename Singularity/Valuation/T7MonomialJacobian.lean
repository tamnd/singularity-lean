/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Subring
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Singularity.Valuation.T7Coordinates
import Singularity.Valuation.RegularCenterTowers
import Singularity.Valuation.ToricChartRegularProof

/-!
# The monomial Jacobian statement (Target T7)

This file is part of Level 5 of the milestone of Target T7 (tamnd/singularity-lean#685, boxes B6 and A4 and the statement of Level 5). It states the monomial Jacobian statement `MJ(F, ν)` of Volume 9, Definition 2.8.12 of the handbook (Definition 11.6.1 of the textbook). It proves Proposition 2.8.14 (Proposition 11.6.3 of the textbook): in dimension one the log Jacobian ideal of each element that is not a `p`-th power is a monomial, and case (A) of the normal form holds. It also proves Proposition 2.8.13 (Proposition 11.6.2 of the textbook): `MJ(F, ν)` and the theorem of Temkin give local uniformization of `ν`.

## The setting

The log Jacobian ideal `J_D(f)` of the handbook uses the derivations `∂_{z_j}` dual to a family of coordinates `z` of a regular local ring `R`. The library has it as `Singularity.derivLogJacobian D x Δ f` for a family of coordinates `Singularity.IsCoordinateFamily p D x` (`Singularity/Valuation/T7NormalForm.lean`). The library does not construct a family of coordinates for each regular local ring that is essentially of finite type over `k`. This is the statement `Singularity.RegularParametersArePBasis`, which `Singularity/Valuation/T7RegularPBasis.lean` proves. So the statement `Singularity.HasMonomialLogJacobian p f` asks for a family of coordinates whose values are a regular system of parameters, a set `Δ` of indices (the normal crossings divisor) and exponents `α` with `J_Δ(f) = x^α R`.

The derivations are derivations over `ℤ`. If `k` is perfect of characteristic `p`, a derivation `δ` over `ℤ` is `k`-linear: each `c ∈ k` is `e ^ p`, so `δ c = p e ^ (p - 1) δ e = 0`. So for the class of Target T7 this is the same as the `k`-derivations of the handbook.

The local ring at the center of `ν` on an affine model `A` is the subring `T_A` of `Singularity.centerSubring`. The statement `Singularity.MonomialJacobian p k V` is `MJ(F, ν)` for the valuation subring `V` of `F`. A field `M` with `k ⊆ M ⊆ F` and `[F : M] < ∞` is a field `M` with maps `k → M → F` that commute, and the valuation of `M` is the restriction of `V`. The statement `Singularity.MonomialJacobianInDim p n k` is `MJ(n, k)`: `MJ(F, ν)` for each function field `F/k` of transcendence degree `n` and each valuation `ν` of `F/k` of rank one with residue field `k`. The class `C(n, k)` of Level 1 is `Singularity.IsInT7Class` in `Singularity/Valuation/T7ClassGeneral.lean`. This file does not import it, so the conditions of the class are written out.

## Main definitions

* `Singularity.HasMonomialLogJacobian p f`: the log Jacobian ideal of `f` is a monomial for some family of coordinates of `R`.
* `Singularity.MonomialJacobian p k V`: the statement `MJ(F, ν)` (Definition 2.8.12).
* `Singularity.MonomialJacobianInDim p n k`: the statement `MJ(n, k)`.

## Main results

* `Singularity.IsCoordinateFamily.restrictScalars`: a family of coordinates stays a family of coordinates over a smaller base ring.
* `Singularity.IsCoordinateFamily.derivLogJacobian_eq_span_pow_of_unique`: in a noetherian local domain with one coordinate `x` that generates the maximal ideal, `J_{x}(f) = x^m R` with `m ≥ 1` for each `f` that is not a `p`-th power.
* `Singularity.IsCoordinateFamily.monomialJacobian_dim_one`: **Proposition 2.8.14** for a local ring with one coordinate. Then `f = B^p + u x^m` with a unit `u` and `p ∤ m`. That is, case (A) of the normal form always holds.
* `Singularity.IsCoordinateFamily.hasMonomialLogJacobian_of_unique`: then `f` has a monomial log Jacobian ideal.
* `Singularity.monomialJacobian_dim_one_originLocalRing` and `Singularity.hasMonomialLogJacobian_originLocalRing`: Proposition 2.8.14 with no hypothesis for the local ring `k[x]_{(x)}` of the affine line at the origin over a perfect field `k`.
* `Singularity.monomialJacobian_of_forall_exists_coordinate`: **`MJ(F, ν)` in dimension one** (Proposition 2.8.14). If the local ring `T_A` at the center of `ν` of each regular affine model `A` along `ν` has one coordinate that generates its maximal ideal, then `MJ(F, ν)` holds, with `A' = A`.
* `Singularity.HasMonomialLogJacobian.isMonomialModPow`: a monomial log Jacobian ideal makes `f` monomial modulo `p`-th powers.
* `Singularity.hasRegularCenter_step_of_monomialJacobian` and `Singularity.hasRegularCenter_of_monomialJacobian`: `MJ(F, ν)` moves a regular center up one step of degree `p`, and up a purely inseparable tower inside `F`.
* `Singularity.hasLocalUniformization_of_monomialJacobian`: **Proposition 2.8.13** (box A4). Let `k` be perfect of characteristic `p`, let `F/k` be a function field, and let `ν` be a valuation of `F/k`. Then the theorem of Temkin and `MJ(F, ν)` give local uniformization of `ν`.

## The proof

Let `R` be a noetherian local domain with a family of coordinates `D`, `x` of one element, and let `x` generate the maximal ideal. Then `R` is a discrete valuation ring (`tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain`), and each nonzero ideal is a power of the maximal ideal. Let `f` not be a `p`-th power. The constants of `D` are the `p`-th powers, so `D f ≠ 0`. The ideal `J_{x}(f)` is generated by `x D f ≠ 0`, so it is `x^m R`. It lies in `x R`, so `m ≥ 1`. The residue classes are `p`-th powers (`Singularity.IsCoordinateFamily.exists_pow_eq_residue`), so the normal form `Singularity.IsCoordinateFamily.normalForm` applies. Case (B) needs a coordinate outside the divisor, and there is none. So case (A) holds.

For Proposition 2.8.13, let `s ⊆ V` be finite. The theorem of Temkin and the Frobenius descent (`Singularity.exists_intermediateField_hasRegularCenter_of_isPurelyInseparable`) give a field `K₀` between `k` and `F` with `F/K₀` finite and purely inseparable, and a regular center of `V ∩ K₀` that contains the elements `y ^ q` for `y ∈ s`. Go up from `K₀` to `F` in steps `K ⊆ M` of degree `p`. In each step choose `θ ∈ M` with `θ ∉ K` and `θ ^ p = f` in the model. Then `f` is not a `p`-th power in `K`, and `MJ(F, ν)` for `K` gives a model on which the log Jacobian ideal of `f` is a monomial. Then `f` is monomial modulo `p`-th powers (`Singularity.IsCoordinateFamily.isMonomialModPow_of_derivLogJacobian_eq_span`), and the monomial step `Singularity.monomialInseparableStep_of_prime` gives a regular center of `V ∩ M`. At the end the center also takes in `s`, because a regular local ring is integrally closed.

## What is not proved

* The file does not construct the coordinate of `T_A` in dimension one. It needs that `T_A` has dimension `n = 1` (Volume 9, Lemma 2.8.2, part 3, box B1.3 of Level 1) and a `p`-basis of `T_A`. `Singularity/Valuation/T7RegularPBasis.lean` gives the `p`-basis (`Singularity.monomialJacobian_of_forall_ringKrullDim_eq_one`). `Singularity/Valuation/T7MonomialJacobianOne.lean` proves that `T_A` has dimension one and residue field `k` for the pairs of the class `C(1, k)`, so `MJ(1, k)` holds (`Singularity.monomialJacobianInDim_one`).
* `MJ(n, k)` for `n ≥ 2` is not proved. It is open for `n ≥ 4` (Problem 2.8.16).
* The theorem of Temkin (`Singularity.localUniformization_inseparable`) is an explicit hypothesis of Proposition 2.8.13. The library does not prove it.

## References

* Volume 9, Section 2.8 of the handbook: Definition 2.8.12, Proposition 2.8.13 and Proposition 2.8.14.
* The textbook, Section 11.6: Definition 11.6.1, Proposition 11.6.2 and Proposition 11.6.3.
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013).
-/

open IsLocalRing Finset Module

universe u v

namespace Singularity

section Statement

/-- **The log Jacobian ideal is a monomial** (the conclusion of Volume 9, Definition 2.8.12 of the handbook). Let `R` be a local ring of characteristic `p`. There are a family of coordinates `D`, `x` of `R` with `m` elements whose values are a regular system of parameters, a set `Δ` of indices and exponents `α` such that `J_Δ(f) = x^α R`. The set `Δ` is the normal crossings divisor `{x_i : i ∈ Δ}`. -/
def HasMonomialLogJacobian (p : ℕ) {R : Type*} [CommRing R] [IsLocalRing R] (f : R) : Prop :=
  ∃ (m : ℕ) (D : Fin m → Derivation ℤ R R) (x : Fin m → R), IsCoordinateFamily p D x ∧
    Function.Injective x ∧
    (Ideal.span (Set.range x) = maximalIdeal R ∧ (m : WithBot ℕ∞) = ringKrullDim R) ∧
      ∃ (Δ : Finset (Fin m)) (α : Fin m → ℕ),
        derivLogJacobian D x Δ f = Ideal.span {∏ i ∈ Δ, x i ^ α i}

/-- **The monomial Jacobian statement `MJ(F, ν)`** (Volume 9, Definition 2.8.12 of the handbook, Definition 11.6.1 of the textbook). Let `V` be a valuation subring of the field `F` over `k`. Let `M` be a field with `k ⊆ M ⊆ F` and `[F : M] < ∞`, let `A ⊆ V ∩ M` be an affine model of `M/k` whose local ring `T_A` at the center of `V ∩ M` is regular, and let `f ∈ A` not be a `p`-th power in `M`. Then there is an affine model `A'` of `M/k` with `A ⊆ A' ⊆ V ∩ M` whose local ring `T_{A'}` at the center is regular, such that the log Jacobian ideal of `f` in `T_{A'}` is a monomial (`Singularity.HasMonomialLogJacobian`).

This is a definition of a proposition, not an axiom. -/
def MonomialJacobian (p : ℕ) (k : Type v) [Field k] {F : Type u} [Field F] [Algebra k F]
    (V : ValuationSubring F) : Prop :=
  ∀ (M : Type u) [Field M] [Algebra k M] [Algebra M F] [IsScalarTower k M F], FiniteDimensional M F →
    ∀ A : Subalgebra k M, (∀ a ∈ A, a ∈ V.comap (algebraMap M F)) → IsAffineModel A →
      IsRegularLocalRing (centerSubring (V.comap (algebraMap M F)) A.toSubring) →
        ∀ f ∈ A, (¬ ∃ g : M, g ^ p = f) →
          ∃ A' : Subalgebra k M, A ≤ A' ∧ (∀ a ∈ A', a ∈ V.comap (algebraMap M F)) ∧
            IsAffineModel A' ∧
              ∃ _ : IsRegularLocalRing (centerSubring (V.comap (algebraMap M F)) A'.toSubring),
                ∃ f' : centerSubring (V.comap (algebraMap M F)) A'.toSubring,
                  (f' : M) = f ∧ HasMonomialLogJacobian p f'

/-- **The monomial Jacobian statement `MJ(n, k)`** (Volume 9, Definition 2.8.12 of the handbook). For each function field `F/k` of transcendence degree `n` and each valuation `V` of `F/k` of rank one whose residue field is `k`, the statement `MJ(F, V)` holds (`Singularity.MonomialJacobian`). The class `C(n, k)` of the handbook also asks that `k` is algebraically closed of characteristic `p`. The theorems that use this statement assume it.

This is a definition of a proposition, not an axiom. It is open for `n ≥ 4`. -/
def MonomialJacobianInDim (p n : ℕ) (k : Type v) [Field k] : Prop :=
  ∀ (F : Type u) [Field F] [Algebra k F], IsFunctionField k F → Algebra.trdeg k F = n →
    ∀ (V : ValuationSubring F) [Algebra k V] [IsScalarTower k V F],
      ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
        MonomialJacobian p k V

end Statement

section Coordinates

variable {S R ι : Type*} [CommRing S] [CommRing R] [Algebra S R] [DecidableEq ι] {p : ℕ}
  {D : ι → Derivation S R R} {x : ι → R}

/-- **A family of coordinates over a smaller base ring.** If `D` and `x` are a family of coordinates with derivations over `S`, then the derivations over `ℤ` and `x` are a family of coordinates. -/
theorem IsCoordinateFamily.restrictScalars (hc : IsCoordinateFamily p D x) :
    IsCoordinateFamily p (fun i => (D i).restrictScalars ℤ) x where
  dual := hc.dual
  comm := hc.comm
  pow_eq_zero l := by
    ext a
    have h := LinearMap.congr_fun (hc.pow_eq_zero l) a
    rw [Module.End.pow_apply] at h ⊢
    exact h
  const := hc.const

end Coordinates

section DimensionOne

variable {S R ι : Type*} [CommRing S] [CommRing R] [Algebra S R] [IsDomain R] [IsLocalRing R]
  [IsNoetherianRing R] [Fintype ι] [DecidableEq ι] [Unique ι] {p : ℕ} [Fact p.Prime] [CharP R p]
  {D : ι → Derivation S R R} {x : ι → R}

omit [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [DecidableEq ι] [Fact p.Prime] [CharP R p] in
/-- With one coordinate, the log Jacobian ideal for the divisor `{x}` is generated by `x D f`. -/
theorem derivLogJacobian_univ_of_unique (f : R) :
    derivLogJacobian D x univ f = Ideal.span {x default * D default f} := by
  rw [derivLogJacobian, coe_univ, Set.compl_univ, Set.image_empty, Set.union_empty,
    Set.image_univ, Set.range_unique]

omit [Fact p.Prime] [CharP R p] in
/-- In a noetherian local domain whose maximal ideal is `x R`, each nonzero ideal is `x^n R`. -/
theorem exists_eq_span_pow_of_maximalIdeal_eq {y : R} (hm : maximalIdeal R = Ideal.span {y})
    {I : Ideal R} (hI : I ≠ ⊥) : ∃ n : ℕ, I = Ideal.span {y ^ n} := by
  have hprin : (maximalIdeal R).IsPrincipal := by
    rw [hm]
    exact ⟨⟨y, rfl⟩⟩
  have htfae := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := R)).out 5 7
  obtain ⟨n, hn⟩ := htfae.mp hprin I hI
  exact ⟨n, by rw [hn, hm, Ideal.span_singleton_pow]⟩

omit [Fact p.Prime] [CharP R p] in
/-- **The log Jacobian ideal in dimension one is a monomial** (Volume 9, Proposition 2.8.14 of the handbook, first part). Let `R` be a noetherian local domain of characteristic `p` with a family of coordinates of one element `x`, and let `x` generate the maximal ideal. Let `f ∈ R` not be a `p`-th power. Then `J_{x}(f) = x^m R` with `m ≥ 1`. -/
theorem IsCoordinateFamily.derivLogJacobian_eq_span_pow_of_unique (hc : IsCoordinateFamily p D x)
    (hm : maximalIdeal R = Ideal.span {x default}) {f : R} (hf : ¬ ∃ g, g ^ p = f) :
    ∃ m : ℕ, 1 ≤ m ∧ derivLogJacobian D x univ f = Ideal.span {x default ^ m} := by
  have hDf : D default f ≠ 0 := fun h0 =>
    hf (hc.const f fun j => by rw [Subsingleton.elim j default]; exact h0)
  have hx : x default ≠ 0 := coord_ne_zero_of_dual hc.dual default
  have hne : Ideal.span {x default * D default f} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero hx hDf
  obtain ⟨m, hmJ⟩ := exists_eq_span_pow_of_maximalIdeal_eq hm hne
  refine ⟨m, ?_, by rw [derivLogJacobian_univ_of_unique, hmJ]⟩
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exfalso
    rw [pow_zero, Ideal.span_singleton_one, Ideal.span_singleton_eq_top] at hmJ
    have hmem : x default * D default f ∈ maximalIdeal R := by
      rw [hm]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    exact (mem_maximalIdeal _).mp hmem hmJ
  · exact hpos

/-- **Proposition 2.8.14: the monomial Jacobian statement in dimension one** (Volume 9 of the handbook, Proposition 11.6.3 of the textbook). Let `R` be a noetherian local domain of characteristic `p` with a family of coordinates of one element `x`, and let `x` generate the maximal ideal. Let `f ∈ R` not be a `p`-th power. Then there is `m ≥ 1` with `p ∤ m` and `J_{x}(f) = x^m R`, and `f = B^p + u x^m` with a unit `u`. That is, case (A) of the normal form always holds. -/
theorem IsCoordinateFamily.monomialJacobian_dim_one (hc : IsCoordinateFamily p D x)
    (hm : maximalIdeal R = Ideal.span {x default}) {f : R} (hf : ¬ ∃ g, g ^ p = f) :
    ∃ m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧ derivLogJacobian D x univ f = Ideal.span {x default ^ m} ∧
      ∃ B u : R, IsUnit u ∧ f = B ^ p + u * x default ^ m := by
  obtain ⟨m, hm1, hJ⟩ := hc.derivLogJacobian_eq_span_pow_of_unique hm hf
  have hxm : ∀ i, x i ∈ maximalIdeal R := fun i => by
    rw [hm, Subsingleton.elim i default]
    exact Ideal.mem_span_singleton_self _
  have hprod : ∏ i ∈ (univ : Finset ι), x i ^ (fun _ => m) i = x default ^ m := by
    rw [Fintype.prod_unique]
  have hJ' : derivLogJacobian D x univ f =
      Ideal.span {∏ i ∈ (univ : Finset ι), x i ^ (fun _ => m) i} := by
    rw [hprod, hJ]
  rcases hc.normalForm (hc.exists_pow_eq_residue hxm) hxm hJ' with
    ⟨B, u, hu, hf', i, -, hpi⟩ | ⟨B, t, j, hj, -⟩
  · rw [hprod] at hf'
    exact ⟨m, hm1, hpi, hJ, B, u, hu, hf'⟩
  · exact absurd (mem_univ j) hj

end DimensionOne

section HasMonomial

variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] [IsDomain R] [IsLocalRing R]
  [IsNoetherianRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

omit [Fact p.Prime] [CharP R p] in
/-- **Proposition 2.8.14 in the form of Definition 2.8.12** (Volume 9 of the handbook). Let `R` be a noetherian local domain of characteristic `p` with a family of coordinates of one element `x` that generates the maximal ideal. Then each `f ∈ R` that is not a `p`-th power has a monomial log Jacobian ideal. -/
theorem IsCoordinateFamily.hasMonomialLogJacobian_of_unique {D : Fin 1 → Derivation S R R}
    {x : Fin 1 → R} (hc : IsCoordinateFamily p D x) (hm : maximalIdeal R = Ideal.span {x 0})
    {f : R} (hf : ¬ ∃ g, g ^ p = f) : HasMonomialLogJacobian p f := by
  obtain ⟨m, -, hJ⟩ := hc.derivLogJacobian_eq_span_pow_of_unique hm hf
  have hx : x 0 ≠ 0 := coord_ne_zero_of_dual hc.dual 0
  have hprin : (maximalIdeal R).IsPrincipal := by
    rw [hm]
    exact ⟨⟨x 0, rfl⟩⟩
  have htfae := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := R)).out 1 5
  have : IsDiscreteValuationRing R :=
    { (htfae.mpr hprin : IsPrincipalIdealRing R) with
      not_a_field' := by
        rw [hm, Ne, Ideal.span_singleton_eq_bot]
        exact hx }
  refine ⟨1, fun i => (D i).restrictScalars ℤ, x, hc.restrictScalars,
    Function.injective_of_subsingleton x, ⟨?_, ?_⟩, univ, fun _ => m, ?_⟩
  · rw [Set.range_unique, hm]
    rfl
  · rw [IsDiscreteValuationRing.ringKrullDim_eq_one]
    rfl
  · rw [Fintype.prod_unique]
    exact hJ

end HasMonomial

section Origin

open MvPolynomial Singularity.Algebra

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- **Proposition 2.8.14 for the affine line at the origin, with no hypothesis** (Volume 9 of the handbook). Let `k` be a perfect field of characteristic `p`, and let `L = k[x]_{(x)}` be the local ring of the affine line at the origin, with the derivation `∂/∂x`. Let `f ∈ L` not be a `p`-th power. Then there is `m ≥ 1` with `p ∤ m` and `J_{x}(f) = x^m L`, and `f = B^p + u x^m` with a unit `u`. Each point of the affine line over `k` is the origin after a translation. -/
theorem monomialJacobian_dim_one_originLocalRing {f : OriginLocalRing (Fin 1) k}
    (hf : ¬ ∃ g, g ^ p = f) :
    ∃ m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧
      derivLogJacobian (originPDeriv (Fin 1) k) (originCoord (Fin 1) k) univ f =
        Ideal.span {originCoord (Fin 1) k 0 ^ m} ∧
      ∃ B u : OriginLocalRing (Fin 1) k, IsUnit u ∧ f = B ^ p + u * originCoord (Fin 1) k 0 ^ m := by
  have : CharP (OriginLocalRing (Fin 1) k) p := charP_atPrime_mvPolynomial p (originIdeal (Fin 1) k)
  have hm : maximalIdeal (OriginLocalRing (Fin 1) k) = Ideal.span {originCoord (Fin 1) k 0} := by
    rw [maximalIdeal_originLocalRing, Set.range_unique]
    rfl
  exact (isCoordinateFamily_originLocalRing (Fin 1) k p).monomialJacobian_dim_one hm hf

/-- **The local ring of the affine line at the origin satisfies the conclusion of `MJ`.** Each element of `k[x]_{(x)}` that is not a `p`-th power has a monomial log Jacobian ideal. -/
theorem hasMonomialLogJacobian_originLocalRing {f : OriginLocalRing (Fin 1) k}
    (hf : ¬ ∃ g, g ^ p = f) : HasMonomialLogJacobian p f := by
  have : CharP (OriginLocalRing (Fin 1) k) p := charP_atPrime_mvPolynomial p (originIdeal (Fin 1) k)
  have hm : maximalIdeal (OriginLocalRing (Fin 1) k) = Ideal.span {originCoord (Fin 1) k 0} := by
    rw [maximalIdeal_originLocalRing, Set.range_unique]
    rfl
  exact (isCoordinateFamily_originLocalRing (Fin 1) k p).hasMonomialLogJacobian_of_unique hm hf

end Origin

section Pair

variable (p : ℕ) (k : Type v) [Field k] {F : Type u} [Field F] [Algebra k F]

/-- **`MJ(F, ν)` in dimension one** (Volume 9, Proposition 2.8.14 of the handbook, Proposition 11.6.3 of the textbook). Let `V` be a valuation subring of `F`. Assume that for each intermediate field `M` of `F/k` with `[F : M] < ∞` and each affine model `A ⊆ V ∩ M` of `M/k` whose local ring `T_A` at the center is regular, `T_A` has a family of coordinates of one element `x` that generates its maximal ideal. Then `MJ(F, V)` holds, with `A' = A`.

In the handbook the hypothesis holds for the pairs of the class `C(1, k)`: `T_A` is a regular local ring of dimension one with residue field `k` (Lemma 2.8.2, part 3), so it is a discrete valuation ring, and a parameter `x` with the derivation `∂_x` is a family of coordinates (Volume 5, Lemma 4.4.1). The library proves this for the local ring of the affine line at a point (`Singularity.monomialJacobian_dim_one_originLocalRing`). -/
theorem monomialJacobian_of_forall_exists_coordinate (V : ValuationSubring F)
    (hcoord : ∀ (M : Type u) [Field M] [Algebra k M] [Algebra M F] [IsScalarTower k M F],
      FiniteDimensional M F → ∀ A : Subalgebra k M,
      (∀ a ∈ A, a ∈ V.comap (algebraMap M F)) → IsAffineModel A →
        ∀ [IsRegularLocalRing (centerSubring (V.comap (algebraMap M F)) A.toSubring)],
          ∃ (D : Fin 1 → Derivation ℤ (centerSubring (V.comap (algebraMap M F)) A.toSubring)
              (centerSubring (V.comap (algebraMap M F)) A.toSubring))
            (x : Fin 1 → centerSubring (V.comap (algebraMap M F)) A.toSubring),
            IsCoordinateFamily p D x ∧
              maximalIdeal (centerSubring (V.comap (algebraMap M F)) A.toSubring) =
                Ideal.span {x 0}) :
    MonomialJacobian p k V := by
  intro M _ _ _ _ hfin A hAV hA hreg f hfA hf
  obtain ⟨D, x, hc, hm⟩ := hcoord M hfin A hAV hA
  set T := centerSubring (V.comap (algebraMap M F)) A.toSubring
  refine ⟨A, le_rfl, hAV, hA, hreg, ⟨f, le_centerSubring A.toSubring hfA⟩, rfl, ?_⟩
  refine hc.hasMonomialLogJacobian_of_unique hm fun ⟨g, hg⟩ => hf ⟨g, ?_⟩
  exact congrArg Subtype.val hg

end Pair

section Uniformization

attribute [local instance] isScalarTower_intermediateField

variable (p : ℕ) [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] {F : Type u} [Field F]
  [Algebra k F] (V : ValuationSubring F)

omit hp [CharP k p] in
/-- **A monomial log Jacobian ideal gives a monomial modulo `p`-th powers** (Volume 9, Corollary 2.8.11 of the handbook, the algebraic part). If the log Jacobian ideal of `f` is a monomial for a family of coordinates whose values are a regular system of parameters, then `f` is monomial modulo `p`-th powers (`Singularity.IsMonomialModPow`). -/
theorem HasMonomialLogJacobian.isMonomialModPow [Fact p.Prime] {R : Type*} [CommRing R]
    [IsLocalRing R] [IsDomain R] [CharP R p] {f : R} (h : HasMonomialLogJacobian p f) :
    IsMonomialModPow p f := by
  classical
  obtain ⟨m, D, x, hc, hxinj, ⟨hspan, hdim⟩, Δ, α, hJ⟩ := h
  have hxm : ∀ i, x i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  refine hc.isMonomialModPow_of_derivLogJacobian_eq_span (hc.exists_pow_eq_residue hxm)
    ⟨?_, ?_⟩ hxinj hJ
  · rw [coe_image, coe_univ, Set.image_univ, hspan]
  · rw [card_image_of_injective _ hxinj, card_univ, Fintype.card_fin, hdim]

/-- **One step of degree `p` from `MJ(F, ν)`** (Volume 9, Proposition 2.8.13 of the handbook, the step). Let `K ⊆ M` be fields between `k` and `F` with `[F : K] < ∞`, where `M/K` is purely inseparable of degree `p` and `trdeg_k K = n`. Assume `MJ(F, V)`. If `V ∩ K` has a regular center on an affine model of `K/k` that contains `s`, then `V ∩ M` has a regular center on an affine model of `M/k` that contains the image of `s`.

Choose `θ ∈ M` with `θ ∉ K` and `θ ^ p = f` in the model `A`. Then `f` is not a `p`-th power in `K`. The statement `MJ(F, V)` for `K` gives a model `A' ⊇ A` on which the log Jacobian ideal of `f` is a monomial. Then `f` is monomial modulo `p`-th powers (`Singularity.HasMonomialLogJacobian.isMonomialModPow`), and the monomial step `Singularity.monomialInseparableStep_of_prime` gives the regular center. -/
theorem hasRegularCenter_step_of_monomialJacobian (hMJ : MonomialJacobian p k V) {n : ℕ}
    {K M : Type u} [Field K] [Field M] [Algebra k K] [Algebra k M] [Algebra K M]
    [IsScalarTower k K M] [Algebra K F] [Algebra M F] [IsScalarTower k K F] [IsScalarTower K M F]
    [FiniteDimensional K F] (htr : Algebra.trdeg k K = n) (hfin : finrank K M = p)
    (hpi : IsPurelyInseparable K M) {s : Set K}
    (h : HasRegularCenter k (V.comap (algebraMap K F)) s) :
    HasRegularCenter k (V.comap (algebraMap M F)) (algebraMap K M '' s) := by
  obtain ⟨A, hAV, hA, hsA, hreg⟩ := (hasRegularCenter_iff_centerSubring _ _).1 h
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  have : ExpChar M p := ExpChar.prime hp.out
  obtain ⟨θ₀, hθ₀⟩ := exists_not_mem_range_of_finrank_eq_prime hp.out hfin
  obtain ⟨y, hy⟩ := pow_mem_range_of_finrank_eq hfin θ₀
  have : IsFractionRing A K := hA.2
  obtain ⟨θ, hθ, f, hfA, hf⟩ := exists_pow_eq_mem_subalgebra hp.out.ne_zero A hθ₀ hy
  obtain ⟨A', hAA', hA'V, hA', hreg', f', rfl, hmon⟩ :=
    hMJ K inferInstance A hAV hA hreg f hfA (not_exists_pow_eq_of_pow_eq hθ hf)
  have hW : (V.comap (algebraMap M F)).comap (algebraMap K M) = V.comap (algebraMap K F) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hstep : ∀ W₀ : ValuationSubring K, (V.comap (algebraMap M F)).comap (algebraMap K M) = W₀ →
      ∀ B : Subalgebra k K, (∀ a ∈ B, a ∈ W₀) → IsAffineModel B →
        ∀ _ : IsRegularLocalRing (centerSubring W₀ B.toSubring), ∀ θ : M,
          θ ∉ Set.range (algebraMap K M) → ∀ g : centerSubring W₀ B.toSubring,
            algebraMap K M (g : K) = θ ^ p → IsMonomialModPow p g →
              HasRegularCenter k (V.comap (algebraMap M F)) (algebraMap K M '' (B : Set K)) := by
    rintro W₀ rfl
    exact monomialInseparableStep_of_prime (p := p) (n := n) (k := k) K M htr hfin hpi _
  refine (hstep _ hW A' hA'V hA' hreg' θ hθ f' hf (hmon.isMonomialModPow p)).mono ?_
  exact Set.image_mono fun x hx => hAA' (hsA hx)

/-- **Regular centers along a purely inseparable tower inside `F`, from `MJ(F, ν)`.** Let `K` be a field between `k` and `F` with `trdeg_k K = n`, such that `F/K` is finite and purely inseparable. Assume `MJ(F, V)`. If `V ∩ K` has a regular center on an affine model of `K/k` that contains `s`, then `V` has a regular center on an affine model of `F/k` that contains the image of `s`. The proof is an induction on `[F : K]` with the steps of degree `p` of `Singularity.hasRegularCenter_step_of_monomialJacobian`. -/
theorem hasRegularCenter_of_monomialJacobian (hMJ : MonomialJacobian p k V) {n : ℕ} {K : Type u}
    [Field K] [Algebra k K] [Algebra K F] [IsScalarTower k K F] [FiniteDimensional K F]
    [IsPurelyInseparable K F] (hK : Algebra.trdeg k K = n) (s : Finset K)
    (h : HasRegularCenter k (V.comap (algebraMap K F)) (s : Set K)) :
    HasRegularCenter k V (algebraMap K F '' (s : Set K)) := by
  classical
  suffices H : ∀ d : ℕ, ∀ (K : Type u) [Field K] [Algebra k K] [Algebra K F]
      [IsScalarTower k K F] [FiniteDimensional K F] [IsPurelyInseparable K F], finrank K F = d →
        Algebra.trdeg k K = n → ∀ s : Finset K,
          HasRegularCenter k (V.comap (algebraMap K F)) (s : Set K) →
            HasRegularCenter k V (algebraMap K F '' (s : Set K)) from H _ K rfl hK s h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ _ _ _ _ hd hK s h
  by_cases hbot : (⊥ : IntermediateField K F) = ⊤
  · exact hasRegularCenter_of_bot_eq_top hbot V h
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨r, E, θ, hE0, hEr, hstepE⟩ := exists_purelyInseparable_tower_from (K := K) p V ⊥
  have hr : r ≠ 0 := by
    rintro rfl
    exact hbot (hE0.symm.trans hEr)
  set M := E 1
  have hM : finrank K M = p := by
    obtain ⟨-, -, -, hrel, -⟩ := hstepE 0 (by omega)
    rwa [hE0, IntermediateField.relfinrank_bot_left] at hrel
  have hmul : finrank K M * finrank M F = finrank K F := Module.finrank_mul_finrank K M F
  have hpos : 0 < finrank M F := Module.finrank_pos
  have hlt : finrank M F < d := by
    rw [← hd, ← hmul, hM]
    exact lt_mul_of_one_lt_left hpos hp.out.one_lt
  have hMtr : Algebra.trdeg k M = n := by rw [trdeg_eq_of_finiteDimensional (K := K), hK]
  have hWM : HasRegularCenter k (V.comap (algebraMap M F)) (algebraMap K M '' (s : Set K)) :=
    hasRegularCenter_step_of_monomialJacobian p V hMJ hK hM inferInstance h
  rw [← Finset.coe_image] at hWM
  have h' := ih _ hlt M rfl hMtr _ hWM
  have hcomp : (fun x => algebraMap M F (algebraMap K M x)) = algebraMap K F :=
    funext fun x => (IsScalarTower.algebraMap_apply K M F x).symm
  rwa [Finset.coe_image, Set.image_image, hcomp] at h'

/-- **Proposition 2.8.13: `MJ(F, ν)` and the theorem of Temkin give local uniformization** (Volume 9 of the handbook, Proposition 11.6.2 of the textbook, box A4). Let `k` be a perfect field of characteristic `p`, let `F` be a function field over `k`, and let `V` be a valuation of `F/k`. Assume the theorem of Temkin (`localUniformization_inseparable`) and `MJ(F, V)`. Then `V` has local uniformization over `k`.

The theorem of Temkin is an explicit hypothesis that the library does not prove. The monomial step of degree `p` is proved in the library (`Singularity.monomialInseparableStep_of_prime`). Let `s ⊆ V` be finite. The theorem of Temkin gives a regular center on a finite purely inseparable extension of `F`. The Frobenius descent gives a field `K₀` between `k` and `F` with `F/K₀` finite and purely inseparable, and a regular center of `V ∩ K₀` that contains the elements `y ^ q` for `y ∈ s`. The tower `Singularity.hasRegularCenter_of_monomialJacobian` gives a regular center of `V` that contains these elements. Then the center also takes in `s`, because a regular local ring is integrally closed. -/
theorem hasLocalUniformization_of_monomialJacobian [PerfectField k]
    (htem : localUniformization_inseparable.{u}) (hF : IsFunctionField k F) [Algebra k V]
    [IsScalarTower k V F] (hMJ : MonomialJacobian p k V) : HasLocalUniformization k V := by
  classical
  intro s hs
  obtain ⟨L, _, _, _, _, hfin, hpi, W, hWV, h⟩ := htem k F hF V s hs
  obtain ⟨N, K₀, hK₀, h₀⟩ := exists_intermediateField_hasRegularCenter_of_isPurelyInseparable p h
  rw [hWV] at h₀
  have : CharP K₀ p := charP_of_injective_algebraMap (algebraMap k K₀).injective p
  have : ExpChar K₀ p := ExpChar.prime hp.out
  have hpi₀ : IsPurelyInseparable K₀ F :=
    (isPurelyInseparable_iff_pow_mem K₀ p).2 fun x => ⟨N, ⟨⟨_, hK₀ x⟩, rfl⟩⟩
  have : FiniteDimensional K₀ F := finiteDimensional_of_isFunctionField hF K₀
  have : Algebra.EssFiniteType k F := IntermediateField.fg_top_iff.mp hF
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k F)
  have htr₀ : Algebra.trdeg k K₀ = n := by
    rw [← trdeg_eq_of_finiteDimensional (K := K₀) (M := F), hn]
  have h₁ := hasRegularCenter_of_monomialJacobian p V hMJ htr₀ _ h₀
  have h₂ := h₁.union_of_pow_mem s fun x hx => ⟨p ^ N, pow_ne_zero _ hp.out.ne_zero, by
    rw [Finset.coe_image, Set.image_image]
    exact ⟨x, hx, rfl⟩⟩
  exact h₂.mono Set.subset_union_right

end Uniformization

end Singularity
