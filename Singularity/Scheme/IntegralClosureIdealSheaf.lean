/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.IntegralClosureRees
import Singularity.Algebra.IntegralClosureInvertible
import Singularity.Scheme.StalkIdeal
import Singularity.Statements.Control

/-!
# The ideal sheaf of the integral closure of a power of an ideal sheaf

Handbook: Volume 10, Definition 6.2.1 and Proposition 6.2.9, Steps 2, 3 and 5 of the proof.

Let `J` be an ideal sheaf on a scheme `X` and `d` a natural number. The integral closure of `J ^ d` is the ideal sheaf whose ideal on an affine open `U` is the integral closure of `J(U) ^ d` (`integralClosurePowSheaf`). It is an ideal sheaf because the integral closure commutes with localization. For `d ≥ 1` it has the support of `J` (`support_integralClosurePowSheaf`), since it lies between `J ^ d` and the radical of `J`.

At a point `y` of a scheme over `X`:

* Step 2 (`pullbackIdealAt_integralClosurePowSheaf`): if the local ring at `y` is an integrally closed domain and `J` generates `(h)` there with `h ≠ 0`, the closure of `J ^ d` generates `(h ^ d)`.
* Step 5 (`exists_pullbackIdealAt_eq_of_integralClosurePowSheaf`): if the local ring at `y` is a domain and the closure of `J ^ d` generates a nonzero principal ideal, then `J` generates a principal ideal with a non-zero-divisor generator.

Step 3 on a scheme (`exists_integralClosurePow_succ_eq_of_isNowhereDense`): let `X` be an integral Noetherian scheme, locally of finite type over a field, and let the support of `J` be nowhere dense. There is `e ≥ 1` such that each point of `X` has an affine open neighbourhood `U` on which the closure of `J(U) ^ (n + 1)` is `J(U)` times the closure of `J(U) ^ n` for all `n ≥ e`. The bound is uniform because finitely many affine opens cover `X`.

## Main results

* `Singularity.integralClosurePowSheaf`: the integral closure of `J ^ d`.
* `Singularity.support_integralClosurePowSheaf`: its support is the support of `J` for `d ≥ 1`.
* `Singularity.pullbackIdealAt_integralClosurePowSheaf`: Step 2.
* `Singularity.exists_pullbackIdealAt_eq_of_integralClosurePowSheaf`: Step 5.
* `Singularity.exists_integralClosurePow_succ_eq_of_isNowhereDense`: Step 3 with a uniform bound.
-/

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

universe u

namespace Singularity

/-- The integral closure of `I ^ n` lies in the radical of `I` for `n ≠ 0`: an equation of integral dependence of `a` over `I ^ n` puts a power of `a` in `I`. -/
theorem Algebra.integralClosurePow_le_radical {A : Type*} [CommRing A] (I : Ideal A) {n : ℕ}
    (hn : n ≠ 0) : Algebra.integralClosurePow I n ≤ I.radical := by
  intro a ha
  obtain ⟨N, c, hc, h⟩ := Algebra.exists_eq_zero_of_mem_integralClosurePow ha
  refine ⟨N, ?_⟩
  rw [eq_neg_of_add_eq_zero_left h]
  refine neg_mem (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ ?_)
  exact Ideal.pow_le_self (mul_ne_zero hn (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)))
    (hc j)

/-- The integral closure of `I ^ n` has the radical of `I` for `n ≠ 0`. -/
theorem Algebra.radical_integralClosurePow {A : Type*} [CommRing A] (I : Ideal A) {n : ℕ}
    (hn : n ≠ 0) : (Algebra.integralClosurePow I n).radical = I.radical := by
  refine le_antisymm ?_ ?_
  · rw [← Ideal.radical_idem I]
    exact Ideal.radical_mono (Algebra.integralClosurePow_le_radical I hn)
  · rw [← Ideal.radical_pow I hn]
    exact Ideal.radical_mono (Algebra.pow_le_integralClosurePow I n)

variable {X : Scheme.{u}}

/-- The integral closure of the power `J ^ d` of an ideal sheaf (Volume 10, Definition 6.2.1 of the handbook): on an affine open `U` its ideal is the integral closure of `J(U) ^ d`. -/
noncomputable def integralClosurePowSheaf (J : X.IdealSheafData) (d : ℕ) : X.IdealSheafData where
  ideal U := Algebra.integralClosurePow (J.ideal U) d
  map_ideal_basicOpen U f :=
    letI : _root_.Algebra Γ(X, U) Γ(X, X.affineBasicOpen f) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
    have : IsLocalization.Away f Γ(X, X.basicOpen f) := U.2.isLocalization_of_eq_basicOpen _ _ rfl
    (Algebra.map_integralClosurePow (.powers f) Γ(X, X.basicOpen f) (J.ideal U) d).trans
      congr(Algebra.integralClosurePow $(J.map_ideal_basicOpen U f) d)

theorem integralClosurePowSheaf_ideal (J : X.IdealSheafData) (d : ℕ) (U : X.affineOpens) :
    (integralClosurePowSheaf J d).ideal U = Algebra.integralClosurePow (J.ideal U) d :=
  rfl

/-- The integral closure of `J ^ d` has the support of `J` for `d ≠ 0`. -/
theorem support_integralClosurePowSheaf (J : X.IdealSheafData) {d : ℕ} (hd : d ≠ 0) :
    (integralClosurePowSheaf J d).support = J.support := by
  refine SetLike.ext fun x => ?_
  obtain ⟨U, hU⟩ := exists_affineOpens_mem x
  rw [mem_support_iff_of_mem hU, mem_support_iff_of_mem hU, integralClosurePowSheaf_ideal,
    ← Scheme.zeroLocus_radical, Algebra.radical_integralClosurePow _ hd, Scheme.zeroLocus_radical]

/-- The stalk of the inverse image of `J` at `y` is generated by the image of the sections of `J` on one affine open `U` that contains the image of `y`. -/
theorem pullbackIdealAt_eq_map {Y : Scheme.{u}} (f : Y ⟶ X) (J : X.IdealSheafData) (y : Y)
    (U : X.affineOpens) (hU : f y ∈ U.1) :
    pullbackIdealAt f J y = (J.ideal U).map (X.presheaf.germ U.1 (f y) hU ≫ f.stalkMap y).hom := by
  rw [pullbackIdealAt, stalkIdeal_eq_map_germ J U hU, Ideal.map_map]
  rfl

/-- **Step 2 of the proof of Proposition 6.2.9 of Volume 10.** Let `f : Y ⟶ X` and let `y` be a point of `Y` whose local ring is an integrally closed domain. If `J` generates `(h)` at `y` with `h ≠ 0`, then the integral closure of `J ^ d` generates `(h ^ d)` at `y`. -/
theorem pullbackIdealAt_integralClosurePowSheaf {Y : Scheme.{u}} (f : Y ⟶ X)
    (J : X.IdealSheafData) (d : ℕ) (y : Y) [IsDomain (Y.presheaf.stalk y)]
    [IsIntegrallyClosed (Y.presheaf.stalk y)] {h : Y.presheaf.stalk y} (hh : h ≠ 0)
    (hJ : pullbackIdealAt f J y = Ideal.span {h}) :
    pullbackIdealAt f (integralClosurePowSheaf J d) y = Ideal.span {h ^ d} := by
  obtain ⟨U, hU⟩ := exists_affineOpens_mem (f y)
  rw [pullbackIdealAt_eq_map _ _ _ U hU] at hJ ⊢
  exact Algebra.map_integralClosurePow_eq_span_pow _ hh hJ d

/-- **Step 5 of the proof of Proposition 6.2.9 of Volume 10.** Let `f : Y ⟶ X`, let `d ≥ 1` and let `y` be a point of `Y` whose local ring is a domain. If the integral closure of `J ^ d` generates a nonzero principal ideal at `y`, then `J` generates a principal ideal at `y` with a non-zero-divisor generator. -/
theorem exists_pullbackIdealAt_eq_of_integralClosurePowSheaf {Y : Scheme.{u}} (f : Y ⟶ X)
    (J : X.IdealSheafData) {d : ℕ} (hd : 0 < d) (y : Y) [IsDomain (Y.presheaf.stalk y)]
    {g : Y.presheaf.stalk y} (hg : g ≠ 0)
    (h : pullbackIdealAt f (integralClosurePowSheaf J d) y = Ideal.span {g}) :
    ∃ a ∈ nonZeroDivisors (Y.presheaf.stalk y), pullbackIdealAt f J y = Ideal.span {a} := by
  obtain ⟨U, hU⟩ := exists_affineOpens_mem (f y)
  rw [pullbackIdealAt_eq_map _ _ _ U hU] at h ⊢
  exact Algebra.exists_map_eq_span_singleton_of_map_integralClosurePow _ hd hg h

/-- If the support of `J` is nowhere dense, the ideal of `J` on a nonempty affine open is not zero. -/
theorem ideal_ne_bot_of_isNowhereDense {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) (U : X.affineOpens) (hU : Nonempty U.1) :
    J.ideal U ≠ ⊥ := by
  intro h
  obtain ⟨⟨x, hx⟩⟩ := hU
  have hsub : (U.1 : Set X) ⊆ J.support := fun y hy => by
    rw [SetLike.mem_coe, mem_support_iff_of_mem hy, h, Scheme.mem_zeroLocus_iff]
    intro f hf
    rw [SetLike.mem_coe, Submodule.mem_bot] at hf
    rw [hf, Scheme.basicOpen_zero]
    exact fun h0 => h0
  have h2 : (U.1 : Set X) ⊆ interior (closure (J.support : Set X)) :=
    interior_maximal (hsub.trans subset_closure) U.1.isOpen
  rw [show interior (closure (J.support : Set X)) = ∅ from hJ] at h2
  exact h2 hx

/-- **Step 3 of the proof of Proposition 6.2.9 of Volume 10, with a uniform bound.** Let `X` be an integral Noetherian scheme, locally of finite type over a field `k`, and `J` an ideal sheaf with nowhere dense support. There is `e ≥ 1` such that each point of `X` lies in an affine open `U` on which the integral closure of `J(U) ^ (n + 1)` is `J(U)` times that of `J(U) ^ n` for every `n ≥ e`. -/
theorem exists_integralClosurePow_succ_eq_of_isNowhereDense {k : Type u} [Field k] [IsIntegral X]
    [IsNoetherian X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) :
    ∃ e ≥ 1, ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∀ n ≥ e,
      Algebra.integralClosurePow (J.ideal U) (n + 1) =
        J.ideal U * Algebra.integralClosurePow (J.ideal U) n := by
  have hloc : ∀ U : X.affineOpens, Nonempty U.1 → ∃ e ≥ 1, ∀ n ≥ e,
      Algebra.integralClosurePow (J.ideal U) (n + 1) =
        J.ideal U * Algebra.integralClosurePow (J.ideal U) n := by
    intro U hU
    let φ : k →+* Γ(X, U) := (s.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    have hφ : φ.FiniteType := by
      refine RingHom.FiniteType.comp (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) s
        ‹_› ⟨⊤, isAffineOpen_top _⟩ U le_top) ?_
      exact RingHom.FiniteType.of_surjective _ fun y => ⟨(Scheme.ΓSpecIso (.of k)).hom y, by simp⟩
    let _ : _root_.Algebra k Γ(X, U) := φ.toAlgebra
    have : _root_.Algebra.FiniteType k Γ(X, U) := hφ
    have : IsNoetherianRing Γ(X, U) := _root_.Algebra.FiniteType.isNoetherianRing k _
    have : IsDomain Γ(X, U) := IsIntegral.component_integral U.1
    have := Algebra.finite_integralClosure_reesAlgebra k (ideal_ne_bot_of_isNowhereDense hJ U hU)
    exact Algebra.exists_integralClosurePow_succ_eq (J.ideal U)
  choose U hxU using fun x : X => exists_affineOpens_mem x
  choose e he1 he using fun x => hloc (U x) ⟨⟨x, hxU x⟩⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x).1 : Set X))
    (fun x => (U x).1.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨1 + t.sup e, by omega, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  refine ⟨U y, hxy, fun n hn => he y n ?_⟩
  have := Finset.le_sup (f := e) hy
  omega

end Singularity
