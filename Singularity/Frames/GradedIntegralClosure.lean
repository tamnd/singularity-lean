/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Singularity.Algebra.IntegralClosurePow
import Singularity.Frames.WallIntegral

/-!
# The integral closure of a homogeneous ideal is homogeneous

This file proves the ring level half of Input 1 of (DS.4c) PR 8b2 of the plan for P2 (item DS.4c of
issue #1432): for a domain `R` graded by `ℤ^r` and a homogeneous ideal `I`, the integral closure
`integralClosurePow I m` of `I ^ m` is homogeneous (`isHomogeneous_integralClosurePow`).

For an additive map `ρ : ι → ℤ`, `coarseProj 𝒜 ρ n a` is the sum of the components `a_ℓ` of `a`
with `ρ ℓ = n`; homogeneous ideals are stable under it (`coarseProj_mem`). Let `K` be the fraction
field of `R[X]`. The ring map `coarseRees 𝒜 ρ : R[X] → K[t, t⁻¹]` sends `x X ^ j` with `x ∈ 𝒜 ℓ` to
`x X ^ j t ^ ρ ℓ`; the coefficient of `t ^ n` in the image of `a X ^ j` is
`coarseProj 𝒜 ρ n a X ^ j`, and evaluation at `t = 1` is the inclusion of `R[X]` in `K`. So the
image `D` of the Rees algebra `R[I X]` is graded in the sense of `WallQuotient.IsGraded`. If
`f X ^ m` is integral over the Rees algebra, its image is integral over `D`, so its components are
(`WallQuotient.IsGraded.isIntegral_component`), and evaluation at `t = 1` gives
`coarseProj_mem_integralClosurePow`. Finally a linear form `ρ` injective on the finite support of
`f` exists (`exists_addMonoidHom_injOn`), and for it `coarseProj 𝒜 ρ (ρ ℓ) f = f_ℓ`.

## Main results

* `Singularity.Algebra.exists_addMonoidHom_injOn`: a form `ℤ^r → ℤ` injective on a finite set.
* `Singularity.Algebra.coarseProj_mem_integralClosurePow`: the closure is stable under coarsening.
* `Singularity.Algebra.isHomogeneous_integralClosurePow`: the closure of `I ^ m` is homogeneous.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open LaurentPolynomial
open scoped Polynomial

namespace Singularity.Algebra

/-- **A linear form injective on a finite set.** For a finite set `s` of vectors of `ℤ^r` there is
an additive map `ρ : ℤ^r → ℤ` that is injective on `s`: the product of the linear forms `∑ δ_i X_i`
over the nonzero differences `δ` of `s` is a nonzero polynomial, so it has a nonzero value. -/
theorem exists_addMonoidHom_injOn {r : ℕ} (s : Finset (Fin r → ℤ)) :
    ∃ ρ : (Fin r → ℤ) →+ ℤ, Set.InjOn ρ s := by
  classical
  let L : (Fin r → ℤ) → MvPolynomial (Fin r) ℤ := fun δ =>
    ∑ i, MvPolynomial.C (δ i) * MvPolynomial.X i
  have hL : ∀ δ c, MvPolynomial.eval c (L δ) = ∑ i, δ i * c i := fun δ c => by
    simp [L]
  let P := ∏ p ∈ (s ×ˢ s).filter (fun p => p.1 ≠ p.2), L (p.1 - p.2)
  have hP : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp h0 => ?_
    have hne := (Finset.mem_filter.1 hp).2
    obtain ⟨i, hi⟩ : ∃ i, (p.1 - p.2) i ≠ 0 := by
      by_contra! h
      exact hne (sub_eq_zero.1 (funext h))
    have := hL (p.1 - p.2) (Pi.single i 1)
    rw [h0, map_zero] at this
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact hi this.symm
  obtain ⟨c, hc⟩ : ∃ c : Fin r → ℤ, MvPolynomial.eval c P ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun c => by rw [h c, map_zero])
  let ρ : (Fin r → ℤ) →+ ℤ :=
    { toFun := fun x => ∑ i, x i * c i
      map_zero' := by simp
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib] }
  refine ⟨ρ, fun a ha b hb hab => by_contra fun hne => hc ?_⟩
  rw [map_prod]
  refine Finset.prod_eq_zero (i := (a, b))
    (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hne⟩) ?_
  change ∑ i, a i * c i = ∑ i, b i * c i at hab
  rw [hL]
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hab, sub_self]

private theorem coeff_C_mul_T_apply {S : Type*} [Semiring S] (c : S) (k n : ℤ) :
    (C c * T k : S[T;T⁻¹]).coeff n = if k = n then c else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

section Graded

variable {R : Type*} [CommRing R] {ι : Type*} [AddCommMonoid ι] [DecidableEq ι]
  (𝒜 : ι → AddSubgroup R) [GradedRing 𝒜] (ρ : ι →+ ℤ)

/-- The coarsening of a grading along `ρ`: the sum of the components `a_ℓ` of `a` with
`ρ ℓ = n`. -/
noncomputable def coarseProj (n : ℤ) : R →+ R :=
  (DirectSum.toAddMonoid fun ℓ => if ρ ℓ = n then (𝒜 ℓ).subtype else 0).comp
    (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

theorem coarseProj_of_mem (n : ℤ) {ℓ : ι} {x : R} (hx : x ∈ 𝒜 ℓ) :
    coarseProj 𝒜 ρ n x = if ρ ℓ = n then x else 0 := by
  change DirectSum.toAddMonoid _ (DirectSum.decompose 𝒜 x) = _
  rw [DirectSum.decompose_of_mem 𝒜 hx, DirectSum.toAddMonoid_of]
  split_ifs <;> rfl

theorem coarseProj_eq_sum [∀ (ℓ : ι) (x : 𝒜 ℓ), Decidable (x ≠ 0)] (n : ℤ) (a : R) :
    coarseProj 𝒜 ρ n a = ∑ ℓ ∈ (DirectSum.decompose 𝒜 a).support,
      if ρ ℓ = n then (DirectSum.decompose 𝒜 a ℓ : R) else 0 := by
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
  rw [map_sum]
  exact Finset.sum_congr rfl fun ℓ _ => coarseProj_of_mem 𝒜 ρ n (SetLike.coe_mem _)

variable {𝒜} in
/-- A homogeneous ideal is stable under the coarsening. -/
theorem coarseProj_mem {J : Ideal R} (hJ : J.IsHomogeneous 𝒜) (n : ℤ) {a : R} (ha : a ∈ J) :
    coarseProj 𝒜 ρ n a ∈ J := by
  classical
  rw [coarseProj_eq_sum]
  exact J.sum_mem fun ℓ _ => by
    split_ifs
    exacts [hJ ℓ ha, J.zero_mem]

variable {𝒜} in
theorem isHomogeneous_pow {J : Ideal R} (hJ : J.IsHomogeneous 𝒜) (j : ℕ) :
    (J ^ j).IsHomogeneous 𝒜 := by
  induction j with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Ideal.IsHomogeneous.top 𝒜
  | succ j ih => rw [pow_succ]; exact ih.mul hJ

/-- The image of `x ∈ 𝒜 ℓ` under `coarseLaurent`: `x t ^ ρ ℓ`. -/
noncomputable def coarseTerm (ℓ : ι) : 𝒜 ℓ →+ (FractionRing R[X])[T;T⁻¹] :=
  (AddMonoidHom.mulRight (T (ρ ℓ))).comp
    ((C.comp ((algebraMap R[X] (FractionRing R[X])).comp Polynomial.C)).toAddMonoidHom.comp
      (𝒜 ℓ).subtype)

theorem coarseTerm_one : coarseTerm 𝒜 ρ 0 (GradedMonoid.GOne.one (A := fun i => 𝒜 i)) = 1 := by
  change C (algebraMap R[X] (FractionRing R[X]) (Polynomial.C 1)) * T (ρ 0) = 1
  rw [map_zero, T_zero, mul_one, map_one, map_one, map_one]

theorem coarseTerm_mul {i j : ι} (ai : 𝒜 i) (aj : 𝒜 j) :
    coarseTerm 𝒜 ρ (i + j) (GradedMonoid.GMul.mul (A := fun i => 𝒜 i) ai aj) =
      coarseTerm 𝒜 ρ i ai * coarseTerm 𝒜 ρ j aj := by
  change C (algebraMap R[X] (FractionRing R[X]) (Polynomial.C ((ai : R) * aj))) *
      T (ρ (i + j)) =
    C (algebraMap R[X] (FractionRing R[X]) (Polynomial.C (ai : R))) * T (ρ i) *
      (C (algebraMap R[X] (FractionRing R[X]) (Polynomial.C (aj : R))) * T (ρ j))
  rw [map_add, T_add, map_mul, map_mul, map_mul]
  ring

/-- The ring map `R → K[t, t⁻¹]` sending `x ∈ 𝒜 ℓ` to `x t ^ ρ ℓ`, with `K` the fraction field
of `R[X]`. -/
noncomputable def coarseLaurent : R →+* (FractionRing R[X])[T;T⁻¹] :=
  (DirectSum.toSemiring (coarseTerm 𝒜 ρ) (coarseTerm_one 𝒜 ρ)
      fun ai aj => coarseTerm_mul 𝒜 ρ ai aj).comp
    (DirectSum.decomposeRingEquiv 𝒜).toRingHom

theorem coarseLaurent_of_mem {ℓ : ι} {x : R} (hx : x ∈ 𝒜 ℓ) :
    coarseLaurent 𝒜 ρ x = C (algebraMap R[X] (FractionRing R[X]) (Polynomial.C x)) * T (ρ ℓ) := by
  change DirectSum.toSemiring (coarseTerm 𝒜 ρ) (coarseTerm_one 𝒜 ρ)
    (fun ai aj => coarseTerm_mul 𝒜 ρ ai aj) (DirectSum.decompose 𝒜 x) = _
  rw [DirectSum.decompose_of_mem 𝒜 hx, DirectSum.toSemiring_of]
  rfl

/-- The ring map `R[X] → K[t, t⁻¹]` sending `x X ^ j` with `x ∈ 𝒜 ℓ` to `x X ^ j t ^ ρ ℓ`. -/
noncomputable def coarseRees : R[X] →+* (FractionRing R[X])[T;T⁻¹] :=
  Polynomial.eval₂RingHom (coarseLaurent 𝒜 ρ) (C (algebraMap R[X] (FractionRing R[X]) Polynomial.X))

theorem coarseRees_monomial_of_mem (j : ℕ) {ℓ : ι} {x : R} (hx : x ∈ 𝒜 ℓ) :
    coarseRees 𝒜 ρ (Polynomial.monomial j x) =
      C (algebraMap R[X] (FractionRing R[X]) (Polynomial.monomial j x)) * T (ρ ℓ) := by
  rw [coarseRees, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    coarseLaurent_of_mem 𝒜 ρ hx, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul,
    map_pow]
  ring

/-- The coefficient of `t ^ n` in the image of `a X ^ j` is `coarseProj 𝒜 ρ n a X ^ j`. -/
theorem coeff_coarseRees_monomial (j : ℕ) (n : ℤ) (a : R) :
    (coarseRees 𝒜 ρ (Polynomial.monomial j a)).coeff n =
      algebraMap R[X] (FractionRing R[X]) (Polynomial.monomial j (coarseProj 𝒜 ρ n a)) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
    rw [coarseRees_monomial_of_mem 𝒜 ρ j x.2, coeff_C_mul_T_apply, coarseProj_of_mem 𝒜 ρ n x.2]
    split_ifs <;> simp
  | add a b ha hb =>
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, map_add, map_add,
      map_add]

/-- The image of `coarseProj 𝒜 ρ n a X ^ j` is homogeneous of degree `n` in `t`. -/
theorem coarseRees_monomial_coarseProj (j : ℕ) (n : ℤ) (a : R) :
    coarseRees 𝒜 ρ (Polynomial.monomial j (coarseProj 𝒜 ρ n a)) =
      C (algebraMap R[X] (FractionRing R[X]) (Polynomial.monomial j (coarseProj 𝒜 ρ n a))) *
        T n := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
    rw [coarseProj_of_mem 𝒜 ρ n x.2]
    split_ifs with h
    · rw [coarseRees_monomial_of_mem 𝒜 ρ j x.2, h]
    · simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ha, hb, map_add, map_add, add_mul]

theorem C_coeff_coarseRees_monomial_mul_T (j : ℕ) (n : ℤ) (a : R) :
    C ((coarseRees 𝒜 ρ (Polynomial.monomial j a)).coeff n) * T n =
      coarseRees 𝒜 ρ (Polynomial.monomial j (coarseProj 𝒜 ρ n a)) := by
  rw [coeff_coarseRees_monomial, coarseRees_monomial_coarseProj]

/-- Evaluation at `t = 1` after `coarseRees` is the inclusion of `R[X]` in its fraction field. -/
theorem evalOne_coarseRees (q : R[X]) :
    LaurentPolynomial.eval₂ (RingHom.id (FractionRing R[X])) 1 (coarseRees 𝒜 ρ q) =
      algebraMap R[X] (FractionRing R[X]) q := by
  have hC : ∀ c : FractionRing R[X], ∀ k : ℤ,
      LaurentPolynomial.eval₂ (RingHom.id (FractionRing R[X])) 1 (C c * T k) = c := fun c k => by
    rw [eval₂_C_mul_T, one_zpow, Units.val_one, mul_one, RingHom.id_apply]
  refine RingHom.congr_fun (Polynomial.ringHom_ext (f := (LaurentPolynomial.eval₂
    (RingHom.id (FractionRing R[X])) 1).comp (coarseRees 𝒜 ρ)) (fun a => ?_) ?_) q
  · rw [RingHom.comp_apply, ← Polynomial.monomial_zero_left]
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous x => rw [coarseRees_monomial_of_mem 𝒜 ρ 0 x.2, hC]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]
  · rw [RingHom.comp_apply, coarseRees, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      LaurentPolynomial.eval₂_C, RingHom.id_apply]

variable [IsDomain R]

variable {𝒜} in
/-- **The closure of a homogeneous ideal is stable under the coarsening.** If `I` is homogeneous
and `f` is integral over `I ^ m`, then so is `coarseProj 𝒜 ρ n f`. -/
theorem coarseProj_mem_integralClosurePow {I : Ideal R} (hI : I.IsHomogeneous 𝒜) {m : ℕ} {f : R}
    (hf : f ∈ integralClosurePow I m) (n : ℤ) :
    coarseProj 𝒜 ρ n f ∈ integralClosurePow I m := by
  set Φ := coarseRees 𝒜 ρ
  set ε := LaurentPolynomial.eval₂ (RingHom.id (FractionRing R[X])) 1
  let κ : reesAlgebra I →+* (FractionRing R[X])[T;T⁻¹] :=
    Φ.comp (algebraMap (reesAlgebra I) R[X])
  have hκ : Function.Injective κ := fun a b h => Subtype.ext <|
    IsFractionRing.injective R[X] (FractionRing R[X]) <| by
      rw [← evalOne_coarseRees 𝒜 ρ, ← evalOne_coarseRees 𝒜 ρ]
      exact congrArg ε h
  let D := κ.range
  have hD : WallQuotient.IsGraded D := by
    rintro _ ⟨⟨q, hq⟩, rfl⟩ k
    refine ⟨⟨∑ j ∈ q.support, Polynomial.monomial j (coarseProj 𝒜 ρ k (q.coeff j)),
      Subalgebra.sum_mem _ fun j _ => reesAlgebra.monomial_mem.2
        (coarseProj_mem ρ (isHomogeneous_pow hI j) k ((mem_reesAlgebra_iff I q).1 hq j))⟩, ?_⟩
    change Φ (∑ j ∈ q.support, Polynomial.monomial j (coarseProj 𝒜 ρ k (q.coeff j))) =
      C ((Φ q).coeff k) * T k
    conv_rhs => rw [q.as_sum_support]
    rw [map_sum, map_sum, ← WallQuotient.coeffHom_apply, map_sum, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [WallQuotient.coeffHom_apply, C_coeff_coarseRees_monomial_mul_T]
  have h1 : IsIntegral D (Φ (Polynomial.monomial m f)) :=
    IsIntegral.map_of_comp_eq κ.rangeRestrict Φ (RingHom.ext fun _ => rfl)
      (mem_integralClosurePow.1 hf)
  have h2 := WallQuotient.IsGraded.isIntegral_component hD h1 n
  rw [C_coeff_coarseRees_monomial_mul_T] at h2
  let e : reesAlgebra I ≃+* D :=
    RingEquiv.ofBijective κ.rangeRestrict
      ⟨fun a b h => hκ (congrArg Subtype.val h), κ.rangeRestrict_surjective⟩
  have h3 : IsIntegral (reesAlgebra I) (ε (Φ (Polynomial.monomial m (coarseProj 𝒜 ρ n f)))) :=
    IsIntegral.map_of_comp_eq e.symm.toRingHom ε (RingHom.ext fun d => by
      obtain ⟨q, rfl⟩ := e.surjective d
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.symm_apply_apply, RingHom.comp_apply]
      exact (evalOne_coarseRees 𝒜 ρ q.1).symm) h2
  rw [evalOne_coarseRees] at h3
  let ι' : R[X] →ₐ[reesAlgebra I] FractionRing R[X] :=
    { toRingHom := algebraMap R[X] (FractionRing R[X]), commutes' := fun _ => rfl }
  exact (isIntegral_algHom_iff ι' (IsFractionRing.injective R[X] (FractionRing R[X]))).1 h3

end Graded

/-- **The integral closure of a homogeneous ideal is homogeneous.** Let `R` be a domain graded by
`ℤ^r` and `I` a homogeneous ideal. Then the integral closure of `I ^ m` is homogeneous. -/
theorem isHomogeneous_integralClosurePow {R : Type*} [CommRing R] [IsDomain R] {r : ℕ}
    (𝒜 : (Fin r → ℤ) → AddSubgroup R) [GradedRing 𝒜] {I : Ideal R}
    (hI : I.IsHomogeneous 𝒜) (m : ℕ) :
    (integralClosurePow I m).IsHomogeneous 𝒜 := by
  classical
  intro ℓ f hf
  obtain ⟨ρ, hρ⟩ := exists_addMonoidHom_injOn (insert ℓ (DirectSum.decompose 𝒜 f).support)
  have key := coarseProj_mem_integralClosurePow ρ hI hf (ρ ℓ)
  rw [coarseProj_eq_sum] at key
  by_cases hℓ : ℓ ∈ (DirectSum.decompose 𝒜 f).support
  · rwa [Finset.sum_eq_single ℓ (fun ℓ' h' hne => ite_eq_right fun h => hne
      (hρ (Finset.mem_insert_of_mem h') (Finset.mem_insert_self _ _) h))
      (fun h => absurd hℓ h), ite_eq_left rfl] at key
  · rw [DFinsupp.notMem_support_iff.1 hℓ, ZeroMemClass.coe_zero]
    exact Submodule.zero_mem _

end Singularity.Algebra
