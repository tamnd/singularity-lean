/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.StabRees
import Singularity.Algebra.NormalizationCharP

/-!
# Finite generation of the integral closure of the Rees ring

Let `A = κ[X_1, …, X_e]` with field of fractions `F`, let `ℓ` be a finite extension of `F`, and let `S ⊆ A[U]` be the
Rees ring of the filtration of `A` by total degree (`Large/StabRees.lean`). The elements of `ℓ[U]` that are integral
over `S` form a finitely generated `S`-module (`exists_rees_generators`). This is row B-2a of route B of the stability
step.

The ring `S` is a polynomial ring in `e + 1` variables, so the integral closure of `S` in a finite extension of
`Frac S` is a finite `S`-module (`Singularity.Algebra.finite_integralClosure_mvPolynomial`). The field `L = Frac ℓ[U]`
is such an extension. Indeed `Frac S` contains `U` and, since `C(a) U^d` lies in `S` for `d = deg a`, the image of `F`.
So `L` is generated over `Frac S` by a basis of `ℓ` over `F`, and these elements are integral over `Frac S`. Then
`S` is Noetherian, and the integral closure of `S` in `ℓ[U]` embeds into the one in `L`.

## Source

The idea of bounding the residue degree through the integral closure of the Rees ring of the degree filtration follows
the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János Kollár
(https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity.LargeField.Stab

attribute [local instance] FractionRing.liftAlgebra

variable {κ F ℓ : Type*} [Field κ] [Field F] [Field ℓ] {e : ℕ}
  [Algebra (MvPolynomial (Fin e) κ) F] [IsFractionRing (MvPolynomial (Fin e) κ) F] [Algebra F ℓ]
  [Algebra (MvPolynomial (Fin e) κ) ℓ] [IsScalarTower (MvPolynomial (Fin e) κ) F ℓ]

/-- Let `P` be a domain with a map to `ℓ[U]` whose image contains `U` and, for each `a` in `A`, some `C(a) U^d`. If
`P` embeds into a field of fractions `L` of `ℓ[U]`, then `L` is a finite extension of `Frac P`. -/
private theorem finiteDimensional_of_rees [FiniteDimensional F ℓ] {P L : Type*} [CommRing P] [IsDomain P]
    [Field L] [Algebra ℓ[X] L] [IsFractionRing ℓ[X] L] [Algebra P ℓ[X]] [Algebra P L] [IsScalarTower P ℓ[X] L]
    [FaithfulSMul P L] (hU : ∃ u : P, algebraMap P ℓ[X] u = X)
    (hA : ∀ a : MvPolynomial (Fin e) κ, ∃ (p : P) (d : ℕ),
      algebraMap P ℓ[X] p = C (algebraMap (MvPolynomial (Fin e) κ) ℓ a) * X ^ d) :
    FiniteDimensional (FractionRing P) L := by
  classical
  set ι := algebraMap ℓ[X] L
  set R := (algebraMap (FractionRing P) L).fieldRange
  have hP : ∀ p : P, ι (algebraMap P ℓ[X] p) ∈ R := fun p => ⟨algebraMap P (FractionRing P) p,
    (IsScalarTower.algebraMap_apply P (FractionRing P) L p).symm.trans (IsScalarTower.algebraMap_apply P ℓ[X] L p)⟩
  obtain ⟨u, hu⟩ := hU
  have hXR : ι X ∈ R := hu ▸ hP u
  have hX0 : ι X ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective ℓ[X] L)).mpr X_ne_zero
  have hAR : ∀ a : MvPolynomial (Fin e) κ, ι (C (algebraMap _ ℓ a)) ∈ R := by
    intro a
    obtain ⟨p, d, hp⟩ := hA a
    have h := div_mem (hP p) (pow_mem hXR d)
    rwa [hp, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero d hX0)] at h
  set g : F →+* L := (ι.comp C).comp (algebraMap F ℓ)
  have hFR : ∀ f : F, g f ∈ R := by
    intro f
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin e) κ) f
    rw [map_div₀]
    refine div_mem ?_ ?_ <;>
      simpa only [g, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply] using hAR _
  let θ : F →+* FractionRing P :=
    (algebraMap (FractionRing P) L).rangeRestrictFieldEquiv.symm.toRingHom.comp (g.codRestrict R hFR)
  have hθ : (algebraMap (FractionRing P) L).comp θ = g := RingHom.ext fun f =>
    (algebraMap (FractionRing P) L).rangeRestrictFieldEquiv_apply_symm_apply _
  have hint : ∀ y : ℓ, IsIntegral (FractionRing P) (ι (C y)) := fun y =>
    ⟨(minpoly F y).map θ, (minpoly.monic (Algebra.IsIntegral.isIntegral y)).map θ, by
      rw [eval₂_map, hθ]
      have h := hom_eval₂ (minpoly F y) (algebraMap F ℓ) (ι.comp C) y
      rw [← aeval_def, minpoly.aeval, map_zero] at h
      exact h.symm⟩
  let b := Module.finBasis F ℓ
  let E := IntermediateField.adjoin (FractionRing P) (Set.range fun i => ι (C (b i)))
  have hFD : FiniteDimensional (FractionRing P) E :=
    IntermediateField.finiteDimensional_adjoin fun _ ⟨i, hi⟩ => hi ▸ hint (b i)
  have hRE : ∀ z ∈ R, z ∈ E := fun _ ⟨k, hk⟩ => hk ▸ E.algebraMap_mem k
  have hCE : ∀ y : ℓ, ι (C y) ∈ E := by
    intro y
    rw [← b.sum_repr y, map_sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_mul]
    exact mul_mem (hRE _ (hFR (b.repr y i))) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have hpE : ∀ q : ℓ[X], ι q ∈ E := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n y =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact mul_mem (hCE y) (pow_mem (hRE _ hXR) n)
  have htop : E = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := ℓ[X]) z
    exact div_mem (hpE p) (hpE q)
  exact Module.Finite.equiv ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv

/-- **Generators of the integral closure of the Rees ring (row B-2a).** Let `S` be the Rees ring of the degree
filtration of `A = κ[X_1, …, X_e]`, mapped into `ℓ[U]`. There are `w_1, …, w_r` in `ℓ[U]` such that every element of
`ℓ[U]` integral over `S` is `∑ σ_k w_k` with `σ_k` in `S`. -/
theorem exists_rees_generators [FiniteDimensional F ℓ] :
    ∃ (r : ℕ) (w : Fin r → ℓ[X]), ∀ y : ℓ[X],
      ((mapRingHom (algebraMap (MvPolynomial (Fin e) κ) ℓ)).comp (reesMap κ e).toRingHom).IsIntegralElem y →
      ∃ σ : Fin r → MvPolynomial (Option (Fin e)) κ,
        y = ∑ k, (reesMap κ e (σ k)).map (algebraMap (MvPolynomial (Fin e) κ) ℓ) * w k := by
  classical
  set φ := (mapRingHom (algebraMap (MvPolynomial (Fin e) κ) ℓ)).comp (reesMap κ e).toRingHom with hφ
  let ρ : MvPolynomial (Fin (e + 1)) κ ≃ₐ[κ] MvPolynomial (Option (Fin e)) κ :=
    MvPolynomial.renameEquiv κ (finSuccEquiv e)
  let : Algebra (MvPolynomial (Fin (e + 1)) κ) ℓ[X] := (φ.comp ρ.toAlgHom.toRingHom).toAlgebra
  have hAℓ : Function.Injective (algebraMap (MvPolynomial (Fin e) κ) ℓ) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin e) κ) F ℓ]
    exact (algebraMap F ℓ).injective.comp (IsFractionRing.injective _ F)
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (e + 1)) κ) ℓ[X]) :=
    ((map_injective _ hAℓ).comp reesMap_injective).comp ρ.injective
  have : FaithfulSMul (MvPolynomial (Fin (e + 1)) κ) (FractionRing ℓ[X]) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      rw [IsScalarTower.algebraMap_eq _ ℓ[X] (FractionRing ℓ[X])]
      exact (IsFractionRing.injective ℓ[X] _).comp hinj)
  have hU : ∃ u, algebraMap (MvPolynomial (Fin (e + 1)) κ) ℓ[X] u = X := by
    refine ⟨ρ.symm (MvPolynomial.X none), ?_⟩
    change φ (ρ (ρ.symm (MvPolynomial.X none))) = X
    simp [hφ, reesMap]
  have hA : ∀ a : MvPolynomial (Fin e) κ, ∃ (p : MvPolynomial (Fin (e + 1)) κ) (d : ℕ),
      algebraMap _ ℓ[X] p = C (algebraMap (MvPolynomial (Fin e) κ) ℓ a) * X ^ d := by
    intro a
    obtain ⟨σ, hσ⟩ := exists_reesMap_eq (f := C a * X ^ a.totalDegree) fun d => by
      rw [coeff_C_mul_X_pow]
      split_ifs with h
      · exact h.symm.le
      · simp
    refine ⟨ρ.symm σ, a.totalDegree, ?_⟩
    change φ (ρ (ρ.symm σ)) = _
    simp only [hφ, AlgEquiv.apply_symm_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hσ,
      coe_mapRingHom, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  have hFD : FiniteDimensional (FractionRing (MvPolynomial (Fin (e + 1)) κ)) (FractionRing ℓ[X]) :=
    finiteDimensional_of_rees (F := F) hU hA
  have hfin := Singularity.Algebra.finite_integralClosure_mvPolynomial κ (e + 1) (FractionRing ℓ[X])
  have : IsNoetherian (MvPolynomial (Fin (e + 1)) κ)
      (integralClosure (MvPolynomial (Fin (e + 1)) κ) (FractionRing ℓ[X])) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  let ψ := (IsScalarTower.toAlgHom (MvPolynomial (Fin (e + 1)) κ) ℓ[X] (FractionRing ℓ[X])).mapIntegralClosure
  have hfin' : Module.Finite (MvPolynomial (Fin (e + 1)) κ)
      (integralClosure (MvPolynomial (Fin (e + 1)) κ) ℓ[X]) :=
    Module.Finite.of_injective ψ.toLinearMap fun x y hxy =>
      Subtype.ext (IsFractionRing.injective ℓ[X] (FractionRing ℓ[X]) (congrArg Subtype.val hxy))
  obtain ⟨r, w, hw⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin (e + 1)) κ)
    (M := integralClosure (MvPolynomial (Fin (e + 1)) κ) ℓ[X])
  refine ⟨r, fun k => (w k : ℓ[X]), fun y hy => ?_⟩
  have hy' : IsIntegral (MvPolynomial (Fin (e + 1)) κ) y := by
    obtain ⟨q, hq, hqy⟩ := hy
    have hcomp : (algebraMap (MvPolynomial (Fin (e + 1)) κ) ℓ[X]).comp ρ.symm.toAlgHom.toRingHom = φ :=
      RingHom.ext fun z => congrArg φ (ρ.apply_symm_apply z)
    refine ⟨q.map ρ.symm.toAlgHom.toRingHom, hq.map _, ?_⟩
    rw [eval₂_map, hcomp]
    exact hqy
  have hmem : (⟨y, hy'⟩ : integralClosure (MvPolynomial (Fin (e + 1)) κ) ℓ[X]) ∈
      Submodule.span (MvPolynomial (Fin (e + 1)) κ) (Set.range w) := by
    rw [hw]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
  refine ⟨fun k => ρ (c k), ?_⟩
  have h := congrArg Subtype.val hc
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def]
  rfl

/-- A check of the binders, with `e = 0` and `ℓ = F`. -/
example := exists_rees_generators (κ := ℚ) (e := 0) (F := FractionRing (MvPolynomial (Fin 0) ℚ))
  (ℓ := FractionRing (MvPolynomial (Fin 0) ℚ))

end Singularity.LargeField.Stab
