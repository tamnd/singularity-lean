/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Alteration.NodeBlowup.Cover
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# The degree 0 part of `S_{x t}` is the chart `A[I/x]`

Handbook: Volume 4, Section 1.1 (Blowups); Volume 8, Section 2.4 (The extension of the family and the end of the proof).

This file proves the algebraic core of Volume 4, Lemma 1.1.3, part 2 of the handbook, and applies it to the blowup of the node in Volume 8, Proposition 2.4.3. Let `A` be a commutative ring, let `I` be an ideal of `A` and let `x ∈ I`. Let `S = ⊕ I^n t^n` be the Rees algebra of `I`. The open set `D₊(x t)` of the blowup `Proj S` is `Spec S_(x t)`, where `S_(x t)` is the degree 0 part of the localization of `S` at `x t`. We prove that `S_(x t)` is isomorphic to the chart `A[I/x]` of `Singularity.idealChart`. We do not need that `x` is a nonzerodivisor.

We use the Rees algebra `reesAlgebra I` of Mathlib, a subalgebra of `A[t]`. Mathlib does not give it a grading, so we define the grading by the submodules `reesGrade I n` of monomials of degree `n`, and we prove that this is a graded ring. Then the degree 0 part of the localization is `HomogeneousLocalization.Away (reesGrade I) (x t)` of Mathlib.

## Main results

* `Singularity.Algebra.reesGrade I n`: the degree `n` part `I^n t^n` of the Rees algebra.
* `Singularity.Algebra.reesGrade_isInternal`: the Rees algebra is the direct sum of the `reesGrade I n`. With `Singularity.Algebra.reesGrade_gradedMonoid` this gives the instance `Singularity.Algebra.reesGrade_gradedRing`.
* `Singularity.Algebra.reesDegOne`: the element `x t` of degree 1, for `x ∈ I`.
* `Singularity.Algebra.reesAwayToLoc`: the ring map `S_(x t) → A_x` that sends `(a t^n)/(x t)^n` to `a/x^n`.
* `Singularity.Algebra.reesAwayToLoc_injective`: this map is injective.
* `Singularity.Algebra.reesAwayToLoc_mem` and `Singularity.Algebra.exists_reesAwayToLoc_eq`: its image is the chart `A[I/x]`.
* `Singularity.Algebra.reesAwayEquivIdealChart`: the ring isomorphism `S_(x t) ≃ A[I/x]`.
* `Singularity.Algebra.reesAwayEquivIdealChart_mk_of_eq`: it sends `(b t^n)/(x t)^n` to `b/x^n`.
* `Singularity.Algebra.reesAwayEquivIdealChart_fromZeroRingHom`: it is compatible with the maps from `A`, so it is an isomorphism of `A`-algebras.
* `Singularity.Algebra.nodeBlowupAwayEquiv`: for the node and `I = (u, v, t₁, t₂)`, the degree 0 part of `S_(x t)` is the chart `P[I/x]` for each `x ∈ {u, v, t₁, t₂}`. The file `Singularity/Alteration/NodeBlowup/Cover.lean` identifies these charts with the four charts of the node files.

## The proof

Let `ε : S → A_x` be the map that sends `a t^n` to `a/x^n`. It sends `x t` to `1`, so it extends to `S_(x t)`. An element of the degree 0 part is `(b t^n)/(x t)^n` with `b ∈ I^n`, and it goes to `b/x^n`. This is a product of `n` fractions `c/x` with `c ∈ I`, so it is in `A[I/x]`. The generators `a/x` and the elements of `A` are images. If `b/x^n = 0` in `A_x`, then `x^k b = 0` for some `k`. Then `(x t)^k (b t^n) = x^k b t^(n+k) = 0` in `S`, so `(b t^n)/(x t)^n = 0`. Thus the map is injective.

## What is not proved

We do not construct `Proj S` or the blowup as a scheme. So we do not prove that the open subscheme `D₊(x t)` is isomorphic to `Spec P[I/x]`, and we do not glue the four charts of the node. The isomorphism is a ring isomorphism. Its compatibility with `A` is the theorem `reesAwayEquivIdealChart_fromZeroRingHom`, because Mathlib gives `S_(x t)` an algebra structure only over the degree 0 part of `S`.

## References

* [Har77] R. Hartshorne, Algebraic Geometry, Graduate Texts in Mathematics 52, Springer, 1977, II.7.
* [dJ96] A. J. de Jong, Smoothness, semi-stability and alterations, Publications Mathématiques de l'IHÉS 83 (1996), 4.26.
-/

namespace Singularity.Algebra

open Polynomial

/-! ### The grading of the Rees algebra -/

section Grading

variable {A : Type*} [CommRing A] (I : Ideal A)

/-- The degree `n` part `I^n t^n` of the Rees algebra `S = ⊕ I^n t^n`: the elements of `S` that are monomials of degree `n` in `A[t]`. -/
noncomputable def reesGrade (n : ℕ) : Submodule A (reesAlgebra I) :=
  (LinearMap.range (monomial n : A →ₗ[A] A[X])).comap (reesAlgebra I).val.toLinearMap

variable {I}

theorem mem_reesGrade {n : ℕ} {z : reesAlgebra I} :
    z ∈ reesGrade I n ↔ ∃ b : A, monomial n b = (z : A[X]) := by
  rw [reesGrade, Submodule.mem_comap, LinearMap.mem_range]
  exact Iff.rfl

/-- The element `b t^n` with `b ∈ I^n` has degree `n`. -/
theorem monomial_mem_reesGrade {n : ℕ} {b : A} (hb : b ∈ I ^ n) :
    (⟨monomial n b, reesAlgebra.monomial_mem.mpr hb⟩ : reesAlgebra I) ∈ reesGrade I n :=
  mem_reesGrade.mpr ⟨b, rfl⟩

/-- The elements of `A` have degree 0 in the Rees algebra. -/
theorem algebraMap_mem_reesGrade_zero (a : A) :
    algebraMap A (reesAlgebra I) a ∈ reesGrade I 0 :=
  mem_reesGrade.mpr ⟨a, by
    rw [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, monomial_zero_left]⟩

instance reesGrade_gradedMonoid : SetLike.GradedMonoid (reesGrade I) where
  one_mem := mem_reesGrade.mpr ⟨1, by rw [Subalgebra.coe_one, monomial_zero_one]⟩
  mul_mem := by
    intro i j z w hz hw
    obtain ⟨b, hb⟩ := mem_reesGrade.mp hz
    obtain ⟨c, hc⟩ := mem_reesGrade.mp hw
    exact mem_reesGrade.mpr
      ⟨b * c, by rw [Subalgebra.coe_mul, ← hb, ← hc, monomial_mul_monomial]⟩

variable (I) in
/-- The Rees algebra is the internal direct sum of its parts `I^n t^n`. -/
theorem reesGrade_isInternal : DirectSum.IsInternal (reesGrade I) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro z hz hz'
    obtain ⟨b, hb⟩ := mem_reesGrade.mp hz
    have hle : (⨆ (j) (_ : j ≠ n), reesGrade I j) ≤
        LinearMap.ker ((lcoeff A n).comp (reesAlgebra I).val.toLinearMap) := by
      refine iSup₂_le fun j hj => ?_
      intro w hw
      obtain ⟨c, hc⟩ := mem_reesGrade.mp hw
      rw [LinearMap.mem_ker]
      change (w : A[X]).coeff n = 0
      rw [← hc]
      exact coeff_monomial_of_ne c (Ne.symm hj)
    have h0 := LinearMap.mem_ker.mp (hle hz')
    change (z : A[X]).coeff n = 0 at h0
    rw [← hb, coeff_monomial_same] at h0
    apply Subtype.ext
    change (z : A[X]) = 0
    rw [← hb, h0, map_zero]
  · rw [eq_top_iff]
    intro z _
    rw [reesAlgebra.as_sum_support z]
    exact sum_mem fun k _ => Submodule.mem_iSup_of_mem k (mem_reesGrade.mpr ⟨_, rfl⟩)

/-- The Rees algebra is a graded ring with the parts `I^n t^n`. -/
noncomputable instance reesGrade_gradedRing : GradedRing (reesGrade I) where
  __ := (reesGrade_isInternal I).chooseDecomposition
  one_mem := SetLike.GradedOne.one_mem
  mul_mem := SetLike.GradedMul.mul_mem

end Grading

/-! ### The map from the degree 0 part of `S_{x t}` to `A_x` -/

section Away

variable {A : Type*} [CommRing A] {I : Ideal A} {x : A}

/-- The element `x t` of degree 1 of the Rees algebra, for `x ∈ I`. -/
noncomputable def reesDegOne (hx : x ∈ I) : reesAlgebra I :=
  ⟨monomial 1 x, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hx)⟩

theorem coe_reesDegOne (hx : x ∈ I) : (reesDegOne hx : A[X]) = monomial 1 x :=
  rfl

theorem reesDegOne_mem (hx : x ∈ I) : reesDegOne hx ∈ reesGrade I 1 :=
  mem_reesGrade.mpr ⟨x, rfl⟩

variable (I x) in
/-- The map `S → A_x` that sends `a t^n` to `a/x^n`. -/
noncomputable def reesEval : reesAlgebra I →+* Localization.Away x :=
  (eval₂RingHom (algebraMap A (Localization.Away x))
    (IsLocalization.Away.invSelf x : Localization.Away x)).comp (reesAlgebra I).val.toRingHom

theorem reesEval_apply (z : reesAlgebra I) :
    reesEval I x z = (z : A[X]).eval₂ (algebraMap A (Localization.Away x))
      (IsLocalization.Away.invSelf x : Localization.Away x) :=
  rfl

theorem reesEval_monomial (n : ℕ) (b : A) (hb : b ∈ I ^ n) :
    reesEval I x ⟨monomial n b, reesAlgebra.monomial_mem.mpr hb⟩ =
      algebraMap A (Localization.Away x) b *
        (IsLocalization.Away.invSelf x : Localization.Away x) ^ n := by
  rw [reesEval_apply]
  exact eval₂_monomial _ _

theorem reesEval_reesDegOne_mul_one (hx : x ∈ I) : reesEval I x (reesDegOne hx) * 1 = 1 := by
  have h := reesEval_monomial (I := I) (x := x) 1 x (by rw [pow_one]; exact hx)
  rw [mul_one]
  refine h.trans ?_
  rw [pow_one, IsLocalization.Away.mul_invSelf]

/-- The map `S_{x t} → A_x` that extends `reesEval`. It exists because `reesEval` sends `x t` to `1`. -/
noncomputable def reesLift (hx : x ∈ I) : Localization.Away (reesDegOne hx) →+* Localization.Away x :=
  Localization.awayLift (reesEval I x) (reesDegOne hx)
    (isUnit_iff_exists_inv.mpr ⟨1, reesEval_reesDegOne_mul_one hx⟩)

theorem reesLift_mk (hx : x ∈ I) (a : reesAlgebra I) (s : Submonoid.powers (reesDegOne hx)) :
    reesLift hx (Localization.mk a s) = reesEval I x a := by
  obtain ⟨_, k, rfl⟩ := s
  have h := Localization.awayLift_mk (reesEval I x) (reesDegOne hx) a 1
    (reesEval_reesDegOne_mul_one hx) k
  rw [one_pow, mul_one] at h
  exact h

/-- The map from the degree 0 part `S_(x t)` of the localization `S_{x t}` to `A_x`. It sends `(a t^n)/(x t)^n` to `a/x^n`. -/
noncomputable def reesAwayToLoc (hx : x ∈ I) :
    HomogeneousLocalization.Away (reesGrade I) (reesDegOne hx) →+* Localization.Away x :=
  (reesLift hx).comp (algebraMap (HomogeneousLocalization.Away (reesGrade I) (reesDegOne hx))
    (Localization.Away (reesDegOne hx)))

theorem reesAwayToLoc_apply (hx : x ∈ I)
    (z : HomogeneousLocalization.Away (reesGrade I) (reesDegOne hx)) :
    reesAwayToLoc hx z = reesLift hx z.val :=
  rfl

theorem reesAwayToLoc_mk (hx : x ∈ I) (n : ℕ) (a : reesAlgebra I) (ha : a ∈ reesGrade I (n • 1)) :
    reesAwayToLoc hx (HomogeneousLocalization.Away.mk (reesGrade I) (reesDegOne_mem hx) n a ha) =
      reesEval I x a := by
  rw [reesAwayToLoc_apply, HomogeneousLocalization.Away.val_mk]
  exact reesLift_mk hx a _

/-- The map `S_(x t) → A_x` is injective. We do not need that `x` is a nonzerodivisor. -/
theorem reesAwayToLoc_injective (hx : x ∈ I) : Function.Injective (reesAwayToLoc hx) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (reesGrade I) (reesDegOne_mem hx) z
  obtain ⟨b, hb⟩ := mem_reesGrade.mp ha
  rw [reesAwayToLoc_mk, reesEval_apply, ← hb, eval₂_monomial] at hz
  have hu : IsUnit (IsLocalization.Away.invSelf x : Localization.Away x) :=
    IsUnit.of_mul_eq_one_right _ (IsLocalization.Away.mul_invSelf x)
  have hb0 : algebraMap A (Localization.Away x) b = 0 := ((hu.pow _).mul_left_eq_zero).mp hz
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers x) (Localization.Away x) b).mp hb0
  have hk' : x ^ k * b = 0 := hk
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨reesDegOne hx ^ k, k, rfl⟩, Subtype.ext ?_⟩
  change ((reesDegOne hx ^ k * a : reesAlgebra I) : A[X]) = 0
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_reesDegOne, ← hb, monomial_pow,
    monomial_mul_monomial, hk', map_zero]

/-- Let `b ∈ I^n`. Then `b/x^n` is in the chart `A[I/x]`. -/
theorem algebraMap_mul_invSelf_pow_mem_idealChart (n : ℕ) :
    ∀ b ∈ I ^ n, algebraMap A (Localization.Away x) b *
      (IsLocalization.Away.invSelf x : Localization.Away x) ^ n ∈ idealChart I x := by
  induction n with
  | zero =>
    intro b _
    rw [pow_zero, mul_one]
    exact Subalgebra.algebraMap_mem _ b
  | succ n ih =>
    intro b hb
    rw [pow_succ] at hb
    induction hb using Submodule.mul_induction_on' with
    | mem_mul_mem c hc d hd =>
      rw [map_mul, pow_succ, mul_mul_mul_comm]
      exact Subalgebra.mul_mem _ (ih c hc) (div_mem_idealChart hd)
    | add y _ w _ hy hw =>
      rw [map_add, add_mul]
      exact Subalgebra.add_mem _ hy hw

/-- The image of `S_(x t) → A_x` lies in the chart `A[I/x]`. -/
theorem reesAwayToLoc_mem (hx : x ∈ I)
    (z : HomogeneousLocalization.Away (reesGrade I) (reesDegOne hx)) :
    reesAwayToLoc hx z ∈ idealChart I x := by
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (reesGrade I) (reesDegOne_mem hx) z
  obtain ⟨b, hb⟩ := mem_reesGrade.mp ha
  have hbI : b ∈ I ^ (n • 1) := by
    have h := (mem_reesAlgebra_iff I _).mp a.2 (n • 1)
    rw [← hb, coeff_monomial_same] at h
    exact h
  rw [reesAwayToLoc_mk, reesEval_apply, ← hb, eval₂_monomial]
  exact algebraMap_mul_invSelf_pow_mem_idealChart (n • 1) b hbI

/-- Each element of the chart `A[I/x]` is in the image of `S_(x t) → A_x`. -/
theorem exists_reesAwayToLoc_eq (hx : x ∈ I) {y : Localization.Away x}
    (hy : y ∈ idealChart I x) : ∃ z, reesAwayToLoc hx z = y := by
  rw [idealChart] at hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have ha' : a ∈ I ^ 1 := by rw [pow_one]; exact ha
    refine ⟨HomogeneousLocalization.Away.mk (reesGrade I) (reesDegOne_mem hx) 1
      ⟨monomial 1 a, reesAlgebra.monomial_mem.mpr ha'⟩ (mem_reesGrade.mpr ⟨a, rfl⟩), ?_⟩
    rw [reesAwayToLoc_mk, reesEval_monomial, pow_one]
    exact ha'
  | algebraMap r =>
    have hr : r ∈ I ^ 0 := by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    refine ⟨HomogeneousLocalization.Away.mk (reesGrade I) (reesDegOne_mem hx) 0
      ⟨monomial 0 r, reesAlgebra.monomial_mem.mpr hr⟩ (mem_reesGrade.mpr ⟨r, rfl⟩), ?_⟩
    rw [reesAwayToLoc_mk, reesEval_monomial, pow_zero, mul_one]
    exact hr
  | add y w _ _ hy hw =>
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨v, rfl⟩ := hw
    exact ⟨u + v, map_add _ u v⟩
  | mul y w _ _ hy hw =>
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨v, rfl⟩ := hw
    exact ⟨u * v, map_mul _ u v⟩

/-- Volume 4, Lemma 1.1.3, part 2 of the handbook, in algebraic form. Let `x ∈ I`. The degree 0 part `S_(x t)` of the localization of the Rees algebra `S = ⊕ I^n t^n` at `x t` is isomorphic to the chart `A[I/x]`. -/
noncomputable def reesAwayEquivIdealChart (hx : x ∈ I) :
    HomogeneousLocalization.Away (reesGrade I) (reesDegOne hx) ≃+* idealChart I x :=
  RingEquiv.ofBijective ((reesAwayToLoc hx).codRestrict (idealChart I x) (reesAwayToLoc_mem hx))
    ⟨fun _ _ h => reesAwayToLoc_injective hx (congrArg Subtype.val h),
      fun y => (exists_reesAwayToLoc_eq hx y.2).elim fun z hz => ⟨z, Subtype.ext hz⟩⟩

theorem coe_reesAwayEquivIdealChart (hx : x ∈ I)
    (z : HomogeneousLocalization.Away (reesGrade I) (reesDegOne hx)) :
    (reesAwayEquivIdealChart hx z : Localization.Away x) = reesAwayToLoc hx z :=
  rfl

/-- The isomorphism `S_(x t) ≃ A[I/x]` sends `(b t^n)/(x t)^n` to `b/x^n`. -/
theorem reesAwayEquivIdealChart_mk_of_eq (hx : x ∈ I) (n : ℕ) (a : reesAlgebra I)
    (ha : a ∈ reesGrade I (n • 1)) (b : A) (hb : monomial (n • 1) b = (a : A[X])) :
    (reesAwayEquivIdealChart hx
        (HomogeneousLocalization.Away.mk (reesGrade I) (reesDegOne_mem hx) n a ha) :
          Localization.Away x) =
      algebraMap A (Localization.Away x) b *
        (IsLocalization.Away.invSelf x : Localization.Away x) ^ (n • 1) := by
  rw [coe_reesAwayEquivIdealChart, reesAwayToLoc_mk, reesEval_apply, ← hb, eval₂_monomial]

/-- The isomorphism `S_(x t) ≃ A[I/x]` is compatible with the maps from `A`. The map `A → S_(x t)` is the map `a ↦ a/1` of Mathlib from the degree 0 part of `S`. So the isomorphism is an isomorphism of `A`-algebras. -/
theorem reesAwayEquivIdealChart_fromZeroRingHom (hx : x ∈ I) (a : A) :
    reesAwayEquivIdealChart hx (HomogeneousLocalization.fromZeroRingHom (reesGrade I) _
      ⟨algebraMap A (reesAlgebra I) a, algebraMap_mem_reesGrade_zero a⟩) =
        algebraMap A (idealChart I x) a := by
  apply Subtype.ext
  have h : (reesAwayEquivIdealChart hx (HomogeneousLocalization.fromZeroRingHom (reesGrade I) _
      ⟨algebraMap A (reesAlgebra I) a, algebraMap_mem_reesGrade_zero a⟩) : Localization.Away x) =
        reesLift hx (Localization.mk (algebraMap A (reesAlgebra I) a) 1) :=
    rfl
  rw [h, Subalgebra.coe_algebraMap, reesLift_mk, reesEval_apply, Subalgebra.coe_algebraMap,
    Polynomial.algebraMap_eq, eval₂_C]

end Away

/-! ### The node -/

section Node

variable {R : Type*} [CommRing R] (c : R)

theorem nodeBlowupX_mem_center (i : NodeBlowupVar) : nodeBlowupX c i ∈ nodeBlowupCenter c :=
  Ideal.subset_span ⟨i, rfl⟩

/-- Volume 8, Proposition 2.4.3 of the handbook, the charts in algebraic form. Let `I = (u, v, t₁, t₂)` in `P = R[u, v, t₁, t₂] / (u v - t₁ t₂ c)` and let `x` be one of `u, v, t₁, t₂`. The degree 0 part of the localization of the Rees algebra of `I` at `x t` is isomorphic to the chart `P[I/x]`. The theorems `nodeBlowupChartU_eq_idealChart` and the three others identify these charts with the four charts of the node files. -/
noncomputable def nodeBlowupAwayEquiv (i : NodeBlowupVar) :
    HomogeneousLocalization.Away (reesGrade (nodeBlowupCenter c))
        (reesDegOne (nodeBlowupX_mem_center c i)) ≃+*
      idealChart (nodeBlowupCenter c) (nodeBlowupX c i) :=
  reesAwayEquivIdealChart (nodeBlowupX_mem_center c i)

end Node

end Singularity.Algebra
