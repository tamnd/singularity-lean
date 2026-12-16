/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CommonRefinement
import Singularity.Frames.ClassChain
import Singularity.Frames.ClassPartStable
import Singularity.Frames.ClassPartStalk
import Singularity.Frames.CoordIdealCentre
import Singularity.Frames.StableIntegralClosurePow
import Singularity.Frames.WallClassZero

/-!
# The class correction and its stalks at the centres

This file belongs to step (DS) of item DS.4c of the plan for Statement P(a) (issue #1432), PR 8d. Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, `t = t_v`, `c = (t) + π^(⌈N_v⌉)` the coordinate ideal, `𝔞` an ideal sheaf of `X_T` and `N` a positive natural number. Put `P j l = classPartOf_j (J̄_(l N))`, the twisted class part of class `j` of the integral closure of `𝔞^(l N)`, and let `Q j` be the class chain of `P j`. For a natural number `k₀` the class correction is `R' = ∏_{j ≠ 0} Q j k₀` (`classCorrection`).

`R'` is stable when `𝔞` is, under the chain conditions: every `P j l` is stable (`Restricts.isStable_classPartOf` and `LinkFrame.isStable_integralClosurePowSheaf`), and so are the class chains and their finite products (`LinkFrame.IsStable.classChain`, `LinkFrame.IsStable.prod`).

Let `𝔟` be stable, `𝔞 = 𝔟 c` and `ρ : Z ⟶ X_T` a normalized blowup along `𝔞`. There is one `k₀` such that at the centre `z` of every point of `Z` over `û`, for every `u` on the cube link graded in `t_v`, some wall model `(D, y, e)` of the stalk and a nonzero monomial `w ∈ D` with `𝔞 𝒪_z = (w)` give `R' 𝒪_z = w^((N - 1) k₀ N) 𝓘 𝒪_z`, where `𝓘` is the class product of `D` (`Restricts.exists_pullbackIdealAt_classCorrection_eq`). At `z` the coordinate ideal pulls back to `(t)` (`pullbackIdealAt_coordIdeal_eq_span`), so the twisted class parts have the stalks of the untwisted ones (`stalkIdeal_comap_classPartOf_of_eq_span`), which `Restricts.stalkIdeal_classPartOf_integralClosurePow` computes. Then `exists_pullbackIdealAt_classChain_eq` gives `k₀`, chosen before `z`.

## Main definitions

* `Singularity.classCorrection`: the class correction `R' = ∏_{j ≠ 0} Q j k₀`.

## Main results

* `Singularity.LinkFrame.CubeFrame.Restricts.isStable_classCorrection`: `R'` is stable.
* `Singularity.LinkFrame.CubeFrame.Restricts.exists_pullbackIdealAt_classCorrection_eq`: the stalks of `R'` at the centres over the cube link.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory
open scoped LaurentPolynomial

universe u

namespace Singularity

section ClassCorrection

variable {X Y : Scheme.{u}}

/-- The class correction `R' = ∏_{j ≠ 0} Q j k₀`, where `Q j` is the class chain of the class parts `P j l = classPartOf_j (J̄_(l N))` of the integral closures of the powers `𝔞^(l N)`. -/
noncomputable def classCorrection (q : X ⟶ Y) (t : Γ(X, ⊤)) (c 𝔞 : X.IdealSheafData) (N : ℕ)
    [NeZero N] (k₀ : ℕ) : X.IdealSheafData :=
  ∏ j ∈ Finset.univ.erase (0 : ZMod N),
    classChain (fun l => classPartOf q t c (integralClosurePowSheaf 𝔞 (l * N)) N j) 𝔞 N k₀

/-- If every class chain of the class correction pulls back at `z` to `w^(k₀ N) I j`, the class correction pulls back to `w^((N - 1) k₀ N) ∏_{j ≠ 0} I j`. -/
theorem pullbackIdealAt_classCorrection (q : X ⟶ Y) (t : Γ(X, ⊤)) (c 𝔞 : X.IdealSheafData)
    (N : ℕ) [NeZero N] (k₀ : ℕ) {Z : Scheme.{u}} (ρ : Z ⟶ X) (z : Z) (w : Z.presheaf.stalk z)
    (I : ZMod N → Ideal (Z.presheaf.stalk z))
    (h : ∀ j, pullbackIdealAt ρ (classChain (fun l => classPartOf q t c
      (integralClosurePowSheaf 𝔞 (l * N)) N j) 𝔞 N k₀) z = Ideal.span {w ^ (k₀ * N)} * I j) :
    pullbackIdealAt ρ (classCorrection q t c 𝔞 N k₀) z =
      Ideal.span {w ^ ((N - 1) * (k₀ * N))} * ∏ j ∈ Finset.univ.erase (0 : ZMod N), I j := by
  have hprod : pullbackIdealAt ρ (classCorrection q t c 𝔞 N k₀) z =
      ∏ j ∈ Finset.univ.erase (0 : ZMod N), pullbackIdealAt ρ (classChain (fun l => classPartOf q t
        c (integralClosurePowSheaf 𝔞 (l * N)) N j) 𝔞 N k₀) z := by
    unfold pullbackIdealAt
    rw [classCorrection, stalkIdeal_prod, ideal_map_prod]
  rw [hprod, Finset.prod_congr rfl fun j _ => h j, Finset.prod_mul_distrib, Finset.prod_const,
    Ideal.span_singleton_pow, ← pow_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, mul_comm (N - 1)]

end ClassCorrection

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- A finite product of stable ideal sheaves is stable. -/
theorem IsStable.prod {ι : Type*} (s : Finset ι) {I : ι → A.X.IdealSheafData}
    (hI : ∀ i ∈ s, A.IsStable (I i)) : A.IsStable (∏ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top]; exact A.isStable_top
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hI a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hI i (Finset.mem_insert_of_mem hi))

namespace CubeFrame

variable {S T : Finset Patching.Var} {C : A.CubeFrame T} {C₀ : A.CubeFrame S}
  {q : C.frame.X ⟶ C₀.frame.X} {κ : C₀.frame.X.functionField →+* C.frame.X.functionField}

/-- **The class correction is stable** (step (DS) of item DS.4c, PR 8d). Under the chain conditions, for a stable `𝔞` on `X_T` and every `k₀`, the class correction `R' = ∏_{j ≠ 0} Q j k₀` with the coordinate ideal `c = (t_v) + π^(⌈N_v⌉)` is stable. -/
theorem Restricts.isStable_classCorrection (hA : A.ChainConditions) (hq : C.Restricts C₀ q)
    {v : T} (hv : (v : Patching.Var) ∉ S)
    {𝔞 : C.frame.X.IdealSheafData} (h𝔞 : C.frame.IsStable 𝔞) (N : ℕ) [NeZero N] (k₀ : ℕ) :
    C.frame.IsStable (classCorrection q (C.coord v) (C.coordIdeal v) 𝔞 N k₀) :=
  IsStable.prod _ fun j _ => IsStable.classChain (fun l => hq.isStable_classPartOf hA hv
    (isStable_integralClosurePowSheaf h𝔞 (l * N))
    (fun x _ hf => mem_stalkIdeal_integralClosurePowSheaf_of_isIntegralOverIdeal _ _ x hf) N j)
    h𝔞 N k₀

/-- **The stalks of the class correction at the centres** (step (DS) of item DS.4c, PR 8d). Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, `𝔟` a stable ideal sheaf of `X_T`, `c` the coordinate ideal of `t_v` and `ρ : Z ⟶ X_T` a normalized blowup along `𝔟 c`. There is one `k₀` such that for every point `u` on the cube link graded in `t_v` and every point `w'` of `Z` over `û`, the stalk at the centre of `w'` has a wall model `(D, y, e)` and a nonzero monomial `w ∈ D` with `𝔟 c 𝒪_z = (w)` and `R' 𝒪_z = w^((N - 1) k₀ N) 𝓘 𝒪_z`, where `R'` is the class correction and `𝓘` the class product of `D`. -/
theorem Restricts.exists_pullbackIdealAt_classCorrection_eq (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {𝔟 : C.frame.X.IdealSheafData} (h𝔟 : C.frame.IsStable 𝔟) (N : ℕ) [NeZero N]
    {Z : Scheme.{u}} {ρ : Z ⟶ C.frame.X} (hρ : IsNormalizedBlowup ρ (𝔟 * C.coordIdeal v)) :
    ∃ k₀ : ℕ, ∀ ⦃u : C.frame.Link⦄, C.IsCoordGraded C₀ q v u → u ∈ C.cubeLink →
      ∀ w' : BethPoint Z, w'.LiesOver ρ (C.rescale u) →
      ∃ (D : Subring C₀.frame.X.functionField[T;T⁻¹]) (y : Ideal D) (_ : y.IsPrime)
        (e : Localization.AtPrime y ≃+* Z.presheaf.stalk w'.centre) (w : D),
        IsWallModel κ v ρ w'.centre D y e ∧ w ≠ 0 ∧
        (∃ (a : C₀.frame.X.functionField) (d : ℤ),
          (w : C₀.frame.X.functionField[T;T⁻¹]) = LaurentPolynomial.C a * LaurentPolynomial.T d) ∧
        pullbackIdealAt ρ (𝔟 * C.coordIdeal v) w'.centre = Ideal.span {e (algebraMap D _ w)} ∧
        pullbackIdealAt ρ (classCorrection q (C.coord v) (C.coordIdeal v)
          (𝔟 * C.coordIdeal v) N k₀) w'.centre =
          (Ideal.span {w ^ ((N - 1) * (k₀ * N))} * WallQuotient.classProduct D N).map
            (e.toRingHom.comp (algebraMap D (Localization.AtPrime y))) := by
  have h𝔞 : C.frame.IsStable (𝔟 * C.coordIdeal v) := h𝔟.mul (C.isStable_coordIdeal v)
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsNoetherian C.frame.X := Reduction.isNoetherian_of_isVariety C.frame.toBase
  have : LocallyOfFiniteType C₀.frame.toBase := IsVariety.finiteType
  have : IsNoetherian C₀.frame.X := Reduction.isNoetherian_of_isVariety C₀.frame.toBase
  have hπ : IsNowhereDense (C.frame.boundary.support : Set C.frame.X) :=
    isNowhereDense_support_of_invertible C.frame.boundary_invertible
  have : IsNoetherian Z := hρ.isNoetherian
  have : IsIntegral Z := hρ.isIntegral C.frame.isIntegrallyClosed (hπ.mono h𝔞.2.1)
  obtain ⟨K, hK⟩ := exists_forall_le_of_monotone
    (coeffIdeal_mono q (C.coord v) (𝔟 * C.coordIdeal v))
  obtain ⟨k₀, hk₀⟩ := exists_pullbackIdealAt_classChain_eq ρ
    (fun (j : ZMod N) l => classPartOf q (C.coord v) (C.coordIdeal v)
      (integralClosurePowSheaf (𝔟 * C.coordIdeal v) (l * N)) N j) (𝔟 * C.coordIdeal v) N
  refine ⟨k₀, fun u hu hul w' hw' => ?_⟩
  obtain ⟨D, y, _, e, hD, ξ, i0, -, hξ, hξ0, hgens⟩ :=
    hq.exists_isWallModel hκ hv hT h𝔞 hK hρ hu w' hw'
  have := hD.isNoetherianRing
  obtain ⟨w, hw0, hwm, hw, hle, hM⟩ := hq.stalkIdeal_classPartOf_integralClosurePow hκ hv hT h𝔞
    hK hρ w'.centre hD.isGraded hξ hξ0 hgens e hD.map_germ N
  set φ := e.toRingHom.comp (algebraMap D (Localization.AtPrime y)) with hφ
  have hφw : φ w ≠ 0 := (map_ne_zero_iff _ e.injective).2
    ((map_ne_zero_iff _ (IsLocalization.injective _ y.primeCompl_le_nonZeroDivisors)).2 hw0)
  -- At the centre the coordinate ideal pulls back to `(t)`, so the twist does not matter.
  have hc := pullbackIdealAt_coordIdeal_eq_span C v hul hw' hφw hw
  have htw (j : ZMod N) (m : ℕ) : pullbackIdealAt ρ (classPartOf q (C.coord v) (C.coordIdeal v)
      (integralClosurePowSheaf (𝔟 * C.coordIdeal v) m) N j) w'.centre =
      stalkIdeal ((classPartOf q (C.coord v)
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span {C.coord v}))
        (integralClosurePowSheaf (𝔟 * C.coordIdeal v) m) N j).comap ρ) w'.centre := by
    rw [← stalkIdeal_comap, stalkIdeal_comap_classPartOf_of_eq_span _ _ _ _ _ _ ρ _ hc]
  have hmap (j : ZMod N) (m : ℕ) :
      (Ideal.span {w ^ m} * WallQuotient.classIdeal D N j).map φ =
        Ideal.span {φ w ^ m} * (WallQuotient.classIdeal D N j).map φ := by
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow]
  have hchain := hk₀ w'.centre (φ w) (fun j => (WallQuotient.classIdeal D N j).map φ) hφw hw
    (fun j l => by rw [htw, ← hmap]; exact hle j (l * N) (dvd_mul_left N l))
    (fun j => by
      obtain ⟨M, hM⟩ := hM j
      exact ⟨M, by rw [htw, hM (M * N) (Nat.le_mul_of_pos_right M (NeZero.pos N))
        (dvd_mul_left N M), hmap]⟩)
  refine ⟨D, y, inferInstance, e, w, hD, hw0, hwm, hw, ?_⟩
  rw [pullbackIdealAt_classCorrection _ _ _ _ N k₀ ρ w'.centre (φ w) _ hchain, Ideal.map_mul,
    WallQuotient.classProduct, ideal_map_prod, Ideal.map_span, Set.image_singleton, map_pow]

end CubeFrame

end LinkFrame

end Singularity
