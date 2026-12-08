/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.RingTheory.Kaehler.Basic
import Singularity.AllFields.WeierstrassProj
import Singularity.Scheme.NormalizationIsBlowup

/-!
# Curves of genus one: the cited inputs of Proposition 23.3.5

Steps 2 to 4 of the proof of Proposition 23.3.5 in Section 23.3 of Volume 10 of the handbook use
facts on curves over an algebraically closed field (Appendix A.6.8) and on Weierstrass equations
(Appendix A.6.9). This file defines the genus and the point at infinity of a Weierstrass cubic,
and states the cited facts the proof uses as named inputs. The library proves none of them.

The genus of a scheme `D` over a field `k` is `dim_k H⁰(D, Ω¹_{D/k})`. Mathlib has no sheaf of
differentials on a scheme, so `oneForms f` is the space of its global sections, written out: a
family of Kähler differentials `ω_U ∈ Ω[Γ(D, U)⁄k]`, one for each affine open set `U`, with
`ω_U` restricting to `ω_V` when `V ⊆ U`. On an affine open set `U` the sheaf `Ω¹_{D/k}` is the
quasi-coherent sheaf of the module `Ω[Γ(D, U)⁄k]`, and the affine open sets form a basis of `D`,
so these families are the global sections of `Ω¹_{D/k}`.

## Main definitions

* `genus f`: the genus `dim_k H⁰(D, Ω¹_{D/k})` of `f : D ⟶ Spec k`.
* `weierstrassInfinity E`: the point at infinity `(0 : 1 : 0)` of `W(E)`, a section of
  `W(E) ⟶ Spec F`.
* `ConnectedRationalPointGeometricallyConnected`: Appendix A.6.8(a), cited.
* `ProperDimOneIsProjective`: Appendix A.6.8(b), cited.
* `GenusBaseChange`: Appendix A.6.8(c), first equality, cited.
* `WeierstrassGenusOneCurve`: Appendix A.6.9(c), cited.
* `GenusOneWeierstrassModel`: Appendix A.6.9(d), cited.
* `WeierstrassIsoVariableChange`: Appendix A.6.9(e), cited.
* `WeierstrassTranslation`: Appendix A.6.9(f), cited.

## Main results

* `weierstrassInfinity_comp`: the point at infinity is a section of `W(E) ⟶ Spec F`.

## Where the Lean statement differs from the book

The book defines the genus of a curve `D` over `k̄` as `dim H¹(D, 𝒪_D)` (Appendix A.6.8(d)).
Here the genus is `dim H⁰(D, Ω¹_{D/k})`, the genus of [Sil09, Theorem II.5.4(a)], since Mathlib
has no coherent cohomology. For a nonsingular projective curve over an algebraically closed field
the two agree by Serre duality, Appendix A.6.8(d). The cited inputs below that mention the
genus, A.6.8(c) and A.6.9(c) and (d), are stated with `H⁰(Ω¹)`, and each docstring says why the
statement is true in that form. The proof of Proposition 23.3.5 reaches `H¹(𝒪)` only through
A.6.8(d), to pass from `H⁰(Ω¹)` to the genus of A.6.9(d); with the genus as `H⁰(Ω¹)` that step
is not needed.

A curve in Appendix A.6.9(c) is an integral projective scheme of dimension `1`, so it is connected.
`WeierstrassGenusOneCurve` states integrality and dimension `1`, the parts the proof uses.

The point `O` of Appendix A.6.9(d) and the points of A.6.9(f) are `k`-rational points, written as
sections `Spec k ⟶ D` of the structure morphism. A translation in A.6.9(f) is used only to move a
rational point `P` to the point at infinity, so `WeierstrassTranslation` states the existence of an
automorphism over `F` carrying `P` to the point at infinity: the translation by `-P`.
-/

universe u

namespace Singularity

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

section Genus

variable {k : Type u} [Field k] {D : Scheme.{u}} (f : D ⟶ Spec (.of k))

/-- The ring of sections `Γ(D, U)` of a scheme `f : D ⟶ Spec k` over `k`, a `k`-algebra through
`f`. -/
def Sections (_f : D ⟶ Spec (.of k)) (U : D.Opens) : Type u := Γ(D, U)

noncomputable instance (U : D.Opens) : CommRing (Sections f U) :=
  inferInstanceAs (CommRing Γ(D, U))

private theorem le_preimage_top (U : D.Opens) : U ≤ f ⁻¹ᵁ ⊤ := le_top

noncomputable instance (U : D.Opens) : Algebra k (Sections f U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (le_preimage_top f U)).hom.toAlgebra

/-- The restriction `Γ(D, U) → Γ(D, V)` for `V ⊆ U`, a map of `k`-algebras. -/
noncomputable def Sections.res {U V : D.Opens} (h : V ≤ U) :
    Sections f U →ₐ[k] Sections f V where
  toRingHom := (D.presheaf.map (homOfLE h).op).hom
  commutes' r := congrArg (fun φ ↦ φ.hom r)
    (by rw [Category.assoc, Scheme.Hom.appLE_map] :
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (le_preimage_top f U)) ≫
          D.presheaf.map (homOfLE h).op =
        (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V (le_preimage_top f V))

/-- The restriction `Ω[Γ(D, U)⁄k] → Ω[Γ(D, V)⁄k]` of Kähler differentials, for `V ⊆ U`.
-/
noncomputable def kaehlerRes {U V : D.Opens} (h : V ≤ U) :
    Ω[Sections f U⁄k] →ₗ[k] Ω[Sections f V⁄k] :=
  letI := (Sections.res f h).toRingHom.toAlgebra
  haveI : IsScalarTower k (Sections f U) (Sections f V) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((Sections.res f h).commutes r).symm
  (KaehlerDifferential.map k k (Sections f U) (Sections f V)).restrictScalars k

/-- The global `1`-forms `H⁰(D, Ω¹_{D/k})`: the families of Kähler differentials
`ω_U ∈ Ω[Γ(D, U)⁄k]`, one on each affine open set `U` of `D`, that are compatible under
restriction. -/
noncomputable def oneForms : Submodule k (∀ U : D.affineOpens, Ω[Sections f U.1⁄k]) where
  carrier := {ω | ∀ (U V : D.affineOpens) (h : V.1 ≤ U.1), kaehlerRes f h (ω U) = ω V}
  add_mem' {a b} ha hb U V h := by
    change kaehlerRes f h (a U + b U) = a V + b V
    rw [map_add, ha U V h, hb U V h]
  zero_mem' U V h := by
    change kaehlerRes f h 0 = 0
    rw [map_zero]
  smul_mem' c ω hω U V h := by
    change kaehlerRes f h (c • ω U) = c • ω V
    rw [map_smul, hω U V h]

/-- The genus `dim_k H⁰(D, Ω¹_{D/k})` of a scheme `f : D ⟶ Spec k`. For a nonsingular
projective curve over an algebraically closed field it is the genus `dim H¹(D, 𝒪_D)` of the book,
by Serre duality (Appendix A.6.8(d)). -/
noncomputable def genus : ℕ := Module.finrank k (oneForms f)

end Genus

section Infinity

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type u} [Field F] (E : WeierstrassCurve F)

/-- The class of `X i` in `F[X, Y, Z] ⧸ (G)` has degree `1`. -/
private theorem mk_X_mem_one (i : Fin 3) :
    Ideal.Quotient.mk (weierstrassIdeal E).toIdeal (X i) ∈
      quotientGrading (homogeneousSubmodule (Fin 3) F) (weierstrassIdeal E) 1 :=
  quotientGrading.mk_mem _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X F i))

/-- Setting `Y = 1` and then `X = Z = 0` evaluates at the point `(0, 1, 0)`. -/
private theorem eval_projDehomogenize_one (q : MvPolynomial (Fin 3) F) :
    eval 0 (projDehomogenize 1 q) = eval ![0, 1, 0] q := by
  rw [eval₂_projDehomogenize]
  show _ = eval₂ (RingHom.id F) ![0, 1, 0] q
  congr 1
  · exact RingHom.ext fun r ↦ eval_C r
  · funext j
    fin_cases j <;> simp

/-- The ring map `F[X, Z] ⧸ (G(X, 1, Z)) → F` of the point `X = Z = 0` of the chart `Y ≠ 0`.
-/
private noncomputable def infinityHom :
    MvPolynomial {j // j ≠ (1 : Fin 3)} F ⧸
        (weierstrassIdeal E).toIdeal.map (projDehomogenize 1) →+* F :=
  Ideal.Quotient.lift _ (eval 0) fun a ha ↦ by
    have hle : (weierstrassIdeal E).toIdeal.map (projDehomogenize 1) ≤ RingHom.ker (eval 0) := by
      rw [Ideal.map_le_iff_le_comap]
      change Ideal.span {E.toProjective.polynomial} ≤ _
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
        RingHom.mem_ker, eval_projDehomogenize_one]
      simp [WeierstrassCurve.Projective.polynomial]
    exact RingHom.mem_ker.mp (hle ha)

/-- The point at infinity `(0 : 1 : 0)` of `W(E)`: the point `X = Z = 0` of the chart `Y ≠ 0`,
`Spec F[X, Z] ⧸ (G(X, 1, Z))`. -/
noncomputable def weierstrassInfinity : Spec (.of F) ⟶ weierstrassProj E :=
  Spec.map (CommRingCat.ofHom ((infinityHom E).comp
      (projDehomogenizeEquiv 1 (weierstrassIdeal E)).toRingHom)) ≫
    Proj.awayι _ (Ideal.Quotient.mk (weierstrassIdeal E).toIdeal (X 1)) (mk_X_mem_one E 1)
      one_pos

/-- The point at infinity is a section of `W(E) ⟶ Spec F`: it is an `F`-rational point. -/
theorem weierstrassInfinity_comp : weierstrassInfinity E ≫ weierstrassToSpec E = 𝟙 _ := by
  rw [weierstrassInfinity, Category.assoc, awayι_projToSpec, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext r
  change infinityHom E (projDehomogenizeEquiv 1 (weierstrassIdeal E)
    (HomogeneousLocalization.fromZeroRingHom _ _ (algebraMap F _ r))) = r
  rw [projDehomogenizeEquiv_algebraMap, ← Ideal.Quotient.mk_algebraMap,
    MvPolynomial.algebraMap_eq, infinityHom, Ideal.Quotient.lift_mk, eval_C]

end Infinity

/-- **Connected schemes with a rational point** (Appendix A.6.8(a), [Stacks, Tag 04KV]), a cited
result. A connected scheme over a field `k` with a `k`-rational point is geometrically connected.

True as stated: [Stacks, Tag 04KV] asks for a point `x` with `k` algebraically closed in `κ(x)`,
and a `k`-rational point has `κ(x) = k`. There are no finiteness hypotheses.

This is a definition of a proposition. The library does not prove it. -/
def ConnectedRationalPointGeometricallyConnected : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (x : Spec (.of k) ⟶ X),
    x ≫ f = 𝟙 _ → ConnectedSpace X → GeometricallyConnected f

/-- **Proper curves are projective** (Appendix A.6.8(b), [Stacks, Tag 0A26]), a cited result. A
proper scheme of dimension `1` over an algebraically closed field `k̄` is projective over `k̄`: a
closed immersion into `ℙⁿ_{k̄}` followed by the projection (`IsProjectiveHom`).

True as stated: [Stacks, Tag 0A26] shows that a proper scheme of dimension at most `1` over any
field `k` is H-projective, that is, has a closed immersion into `ℙⁿ_k` over `k`, and
`projectiveSpace n (Spec k)` is `ℙⁿ_k`.

This is a definition of a proposition. The library does not prove it. -/
def ProperDimOneIsProjective : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u}) (f : D ⟶ Spec (.of k)),
    IsProper f → topologicalKrullDim D = 1 → IsProjectiveHom f

/-- **The genus under field extension** (Appendix A.6.8(c), first equality, flat base change
[Har, Proposition III.9.3]), a cited result. Let `D` be a proper scheme over an algebraically
closed field `k̄`, `Ω / k̄` a field extension and `D_Ω = D ×_{k̄} Ω`. Then
`dim_Ω H⁰(D_Ω, Ω¹_{D_Ω/Ω}) = dim_{k̄} H⁰(D, Ω¹_{D/k̄})`.

True as stated with the genus `dim H⁰(Ω¹)` of `genus`, which is the quantity of A.6.8(c): the
pullback of `Ω¹_{D/k̄}` to `D_Ω` is `Ω¹_{D_Ω/Ω}`, flat base change for the quasi-compact
separated `D` gives `H⁰(D_Ω, Ω¹_{D_Ω/Ω}) = H⁰(D, Ω¹_{D/k̄}) ⊗_{k̄} Ω`, and both are finite
dimensional since `D` is proper. The equality holds for every pullback square, so it also says
that the genus is invariant under isomorphism over `k̄`, the case `Ω = k̄`.

This is a definition of a proposition. The library does not prove it. -/
def GenusBaseChange : Prop :=
  ∀ (k Ω : Type u) [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (D D' : Scheme.{u})
    (f : D ⟶ Spec (.of k)) (f' : D' ⟶ Spec (.of Ω)) (q : D' ⟶ D),
    IsProper f → IsPullback q f' f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) →
      genus f' = genus f

/-- **Nonsingular Weierstrass cubics are curves of genus one** (Appendix A.6.9(c),
[Sil09, Proposition III.3.1(c) and Theorem II.5.4(a)]), a cited result. Let `E` be a Weierstrass
equation with `Δ ≠ 0` over an algebraically closed field `F̄`. Then `W(E)` is integral of
dimension `1` and `dim_{F̄} H⁰(W(E), Ω¹_{W(E)/F̄}) = 1`.

True as stated with the genus `dim H⁰(Ω¹)` of `genus`, which is the genus of [Sil09] that
A.6.9(c) computes: the invariant differential `dx / (2y + a₁x + a₃)` spans it. The cubic is
irreducible since a reducible plane cubic is singular where its components meet, and it is reduced
since it is smooth (`smooth_weierstrassToSpec`).

This is a definition of a proposition. The library does not prove it. -/
def WeierstrassGenusOneCurve : Prop :=
  ∀ (F : Type u) [Field F] [IsAlgClosed F] (E : WeierstrassCurve F) [E.IsElliptic],
    IsIntegral (weierstrassProj E) ∧ topologicalKrullDim (weierstrassProj E) = 1 ∧
      genus (weierstrassToSpec E) = 1

/-- **Curves of genus one have Weierstrass equations** (Appendix A.6.9(d),
[Sil09, Proposition III.3.1(a)]), a cited result. Let `D` be a nonsingular projective curve of
genus `1` over an algebraically closed field `k̄`, and `O` a `k̄`-rational point of `D`. Then
there is a Weierstrass equation `E` over `k̄` with `Δ ≠ 0` and an isomorphism `D ≅ W(E)` over `k̄`
carrying `O` to the point at infinity.

True as stated with the genus `dim H⁰(Ω¹)` of `genus`: `D` is smooth, projective and integral of
dimension `1` over `k̄`, a nonsingular projective curve in the sense of A.6.8(d), and for it
`dim H⁰(D, Ω¹_{D/k̄}) = dim H¹(D, 𝒪_D)` by Serre duality, A.6.8(d). The Weierstrass equation of
[Sil09, Proposition III.3.1(a)] defines a nonsingular cubic, so its discriminant is nonzero.

This is a definition of a proposition. The library does not prove it. -/
def GenusOneWeierstrassModel : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u}) (f : D ⟶ Spec (.of k))
    (O : Spec (.of k) ⟶ D), O ≫ f = 𝟙 _ → Smooth f → IsProjectiveHom f → IsIntegral D →
    topologicalKrullDim D = 1 → genus f = 1 →
    ∃ E : WeierstrassCurve k, E.IsElliptic ∧ ∃ φ : D ≅ weierstrassProj E,
      φ.hom ≫ weierstrassToSpec E = f ∧ O ≫ φ.hom = weierstrassInfinity E

/-- **Isomorphisms fixing the point at infinity** (Appendix A.6.9(e),
[Sil09, Proposition III.3.1(b)]), a cited result. An isomorphism over an algebraically closed
field `F̄` between the curves of two Weierstrass equations with `Δ ≠ 0` that carries the point at
infinity to the point at infinity is a change of Weierstrass coordinates.

True as stated: such an isomorphism is an isomorphism of elliptic curves with base points the
points at infinity, and [Sil09, Proposition III.3.1(b)] shows that any two Weierstrass equations
of an elliptic curve differ by a change of coordinates.

This is a definition of a proposition. The library does not prove it. -/
def WeierstrassIsoVariableChange : Prop :=
  ∀ (F : Type u) [Field F] [IsAlgClosed F] (E E' : WeierstrassCurve F) [E.IsElliptic]
    [E'.IsElliptic] (φ : weierstrassProj E ≅ weierstrassProj E'),
    φ.hom ≫ weierstrassToSpec E' = weierstrassToSpec E →
    weierstrassInfinity E ≫ φ.hom = weierstrassInfinity E' →
    ∃ C : WeierstrassCurve.VariableChange F, C • E = E'

/-- **Translations are automorphisms** (Appendix A.6.9(f), [Sil09, Example III.4.7]), a cited
result, in the form the proof uses. Let `E` be a Weierstrass equation with `Δ ≠ 0` over a field
`F` and `P` an `F`-rational point of `W(E)`. Then some automorphism of `W(E)` over `F` carries `P`
to the point at infinity.

True as stated: the translation by `-P` is a morphism `W(E) ⟶ W(E)` over `F`, given by the
addition formulas with coefficients in `F`, with inverse the translation by `P`, and it carries
`P` to the zero of the group law, the point at infinity.

This is a definition of a proposition. The library does not prove it. -/
def WeierstrassTranslation : Prop :=
  ∀ (F : Type u) [Field F] (E : WeierstrassCurve F) [E.IsElliptic]
    (P : Spec (.of F) ⟶ weierstrassProj E), P ≫ weierstrassToSpec E = 𝟙 _ →
    ∃ τ : weierstrassProj E ≅ weierstrassProj E,
      τ.hom ≫ weierstrassToSpec E = weierstrassToSpec E ∧ P ≫ τ.hom = weierstrassInfinity E

end Singularity
